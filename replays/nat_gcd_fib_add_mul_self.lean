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
v n14
= 42 43
imp 44 8
all 45
imp 46 8
s 12
+ 48 2
v n4
* 40 50
s 51
= 49 52
imp 53 8
all 54
imp 55 8
v n5
* 2 52
+ 58 12
= 57 59
imp 60 8
all 61
imp 62 8
imp 63 8
imp 56 64
imp 65 8
s 4
+ 67 2
* 41 50
s 69
= 68 70
imp 71 8
all 72
imp 73 8
* 2 70
+ 75 4
= 57 76
imp 77 8
all 78
imp 79 8
imp 80 8
imp 74 81
imp 82 8
+ 12 4
s 84
+ 85 2
s 41
* 87 50
s 88
= 86 89
imp 90 8
all 91
imp 92 8
* 2 89
+ 94 84
= 57 95
imp 96 8
all 97
imp 98 8
imp 99 8
imp 93 100
imp 101 8
imp 83 102
imp 66 103
imp 47 104
all 105
all 106
all 107
v n8
s 109
+ 110 2
v n11
s 112
* 113 4
s 114
= 111 115
imp 116 8
all 117
imp 118 8
* 2 115
+ 120 109
= 12 121
imp 122 8
all 123
imp 124 8
imp 125 8
imp 119 126
imp 127 8
imp 128 8
imp 108 129
imp 130 8
imp 131 8
imp 38 132
imp 133 8
imp 134 8
imp 21 135
imp 136 8
imp 137 8
all 138
imp 139 8
imp 140 8
all 141
imp 142 8
v n13
v n12
* 145 43
+ 144 146
= 42 147
imp 148 8
all 149
imp 150 8
imp 151 104
all 152
all 153
all 154
v n7
s 156
+ 157 2
v n10
v n9
* 160 112
+ 159 161
s 162
* 163 4
s 164
= 158 165
imp 166 8
all 167
imp 168 8
* 2 165
+ 170 156
= 12 171
imp 172 8
all 173
imp 174 8
imp 175 8
imp 169 176
imp 177 8
imp 178 8
imp 155 179
imp 180 8
imp 181 8
imp 38 182
imp 183 8
imp 184 8
imp 21 185
imp 186 8
imp 187 8
all 188
imp 189 8
imp 190 8
all 191
imp 192 8
* 50 2
v n6
= 194 195
imp 196 8
all 197
imp 198 8
= 194 57
imp 200 8
all 201
imp 202 8
* 4 2
= 204 156
imp 205 8
all 206
imp 207 8
= 204 195
imp 209 8
all 210
imp 211 8
= 204 57
imp 213 8
all 214
imp 215 8
imp 212 216
imp 208 217
all 218
imp 219 8
imp 203 220
imp 221 8
imp 222 8
imp 199 223
imp 224 8
s 57
+ 226 2
= 227 115
imp 228 8
all 229
imp 230 8
+ 120 57
= 12 232
imp 233 8
all 234
imp 235 8
imp 236 8
imp 231 237
imp 238 8
imp 239 8
imp 108 240
imp 241 8
imp 242 8
imp 38 243
imp 244 8
imp 245 8
imp 21 246
imp 247 8
imp 248 8
all 249
imp 250 8
imp 251 8
all 252
imp 253 8
= 42 144
imp 255 8
all 256
imp 257 8
imp 258 104
all 259
all 260
all 261
s 50
+ 263 2
s 159
* 265 4
s 266
= 264 267
imp 268 8
all 269
imp 270 8
* 2 267
+ 272 50
= 12 273
imp 274 8
all 275
imp 276 8
imp 277 8
imp 271 278
imp 279 8
imp 280 8
imp 262 281
imp 282 8
imp 283 8
imp 38 284
imp 285 8
imp 286 8
imp 21 287
imp 288 8
imp 289 8
all 290
imp 291 8
imp 292 8
all 293
imp 294 8
= 204 39
imp 296 8
all 297
imp 298 8
= 204 12
imp 300 8
all 301
imp 302 8
= 204 50
imp 304 8
all 305
imp 306 8
imp 299 303
imp 307 308
all 309
imp 310 8
imp 303 311
imp 312 8
imp 313 8
imp 299 314
imp 315 8
= 39 2
imp 316 317
imp 295 318
imp 254 319
imp 225 320
imp 193 321
imp 143 322
all 323
all 324
all 325
all 326
all 327
all 328
all 329
all 330
all 331"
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
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
+ 51 1
= 246 5
imp 247 89
all 248
imp 249 89
= 25 69
imp 251 89
all 252
imp 253 89
imp 250 254
all 255
all 256
= 70 5
imp 258 89
all 259
imp 260 89
imp 207 123
imp 261 262
all 263
all 264
= 48 5
imp 266 89
all 267
imp 268 89
imp 269 206
all 270
= 59 17
imp 272 89
all 273
imp 274 89
imp 275 119
imp 261 276
all 277
all 278
= 70 142
imp 280 89
all 281
imp 282 89
= 70 127
imp 284 89
all 285
imp 286 89
v n5
= 59 288
imp 289 89
all 290
imp 291 89
= 59 142
imp 293 89
all 294
imp 295 89
= 59 127
imp 297 89
all 298
imp 299 89
imp 296 300
imp 292 301
all 302
imp 303 89
imp 287 304
imp 305 89
imp 306 89
imp 283 307
imp 308 89
imp 296 275
imp 292 310
all 311
imp 312 89
imp 300 313
imp 314 89
imp 315 89
imp 296 316
imp 317 89
imp 318 119
imp 309 319
all 320
all 321
all 322
all 323
= 7 17
imp 325 89
all 326
imp 327 89
imp 215 328
all 329
all 330
s 142
+ 332 1
s 288
= 333 334
imp 335 89
all 336
imp 337 89
* 332 5
+ 339 127
= 340 288
* 332 1
+ 342 17
= 343 288
imp 344 219
imp 341 345
imp 338 346
all 347
all 348
all 349
all 350
all 351
all 352
s 127
= 184 354
imp 355 89
all 356
imp 357 89
* 354 1
+ 359 17
= 360 142
imp 361 89
all 362
imp 363 89
imp 364 89
imp 358 365
imp 366 89
= 7 354
imp 368 89
all 369
imp 370 89
+ 359 5
= 372 142
imp 373 89
all 374
imp 375 89
imp 376 89
imp 371 377
imp 378 89
imp 379 119
imp 367 380
all 381
all 382
all 383
all 384
* 183 127
s 386
= 7 387
imp 388 89
all 389
imp 390 89
* 1 387
+ 392 5
= 142 393
imp 394 89
all 395
imp 396 89
imp 397 89
imp 391 398
imp 399 89
* 387 1
+ 401 5
= 402 142
imp 403 89
all 404
imp 405 89
imp 406 89
imp 391 407
imp 408 89
imp 400 409
all 410
all 411
all 412
all 413
* 354 142
s 415
= 184 416
imp 417 89
all 418
imp 419 89
* 1 416
+ 421 17
= 288 422
imp 423 89
all 424
imp 425 89
imp 426 89
imp 420 427
imp 428 89
= 7 416
imp 430 89
all 431
imp 432 89
+ 421 5
= 288 434
imp 435 89
all 436
imp 437 89
imp 438 89
imp 433 439
imp 440 89
imp 441 119
imp 429 442
all 443
all 444
all 445
all 446
all 447
* 51 5
s 449
= 246 450
imp 451 89
all 452
imp 453 89
* 1 450
+ 455 0
= 17 456
imp 457 89
all 458
imp 459 89
imp 460 89
imp 454 461
imp 462 89
s 51
+ 464 1
* 464 5
s 466
= 465 467
imp 468 89
all 469
imp 470 89
* 1 467
+ 472 51
= 17 473
imp 474 89
all 475
imp 476 89
imp 477 89
imp 471 478
imp 479 89
s 354
+ 481 1
= 482 0
imp 483 89
all 484
imp 485 89
* 481 142
s 487
= 7 488
imp 489 89
all 490
imp 491 89
* 1 488
+ 493 5
= 288 494
imp 495 89
all 496
imp 497 89
imp 498 89
imp 492 499
imp 500 89
s 18
+ 502 1
s 481
* 504 142
s 505
= 503 506
imp 507 89
all 508
imp 509 89
* 1 506
+ 511 18
= 288 512
imp 513 89
all 514
imp 515 89
imp 516 89
imp 510 517
imp 518 89
imp 501 519
imp 429 520
imp 486 521
all 522
all 523
all 524
+ 354 1
= 526 450
imp 527 89
all 528
imp 529 89
+ 455 127
= 17 531
imp 532 89
all 533
imp 534 89
imp 535 89
imp 530 536
imp 537 89
imp 538 89
imp 525 539
imp 540 89
imp 541 89
imp 480 542
imp 543 89
imp 544 89
imp 463 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 550 89
all 551
imp 552 89
imp 553 206
all 554
= 482 51
imp 556 89
all 557
imp 558 89
imp 559 521
all 560
all 561
all 562
= 526 467
imp 564 89
all 565
imp 566 89
+ 472 127
= 17 568
imp 569 89
all 570
imp 571 89
imp 572 89
imp 567 573
imp 574 89
imp 575 89
imp 563 576
imp 577 89
imp 578 89
imp 480 579
imp 580 89
imp 581 89
imp 463 582
imp 583 89
imp 584 89
all 585
imp 586 89
imp 587 89
all 588
imp 589 89
= 1 51
imp 590 591
all 592
= 246 6
imp 594 89
all 595
imp 596 89
all 597
= 372 17
imp 599 89
all 600
imp 601 89
imp 602 89
imp 371 603
imp 604 89
imp 605 89
all 606
imp 607 89
all 608
all 609
imp 409 400
all 611
all 612
all 613
all 614
imp 400 89
all 616
imp 617 89
all 618
all 619
all 620
v n7
s 622
s 623
= 482 624
imp 625 89
all 626
imp 627 89
imp 628 521
all 629
all 630
all 631
s 332
s 633
* 634 5
s 635
= 526 636
imp 637 89
all 638
imp 639 89
* 1 636
+ 641 127
= 17 642
imp 643 89
all 644
imp 645 89
imp 646 89
imp 640 647
imp 648 89
imp 649 89
imp 632 650
imp 651 89
imp 652 89
imp 480 653
imp 654 89
imp 655 89
imp 463 656
imp 657 89
imp 658 89
all 659
imp 660 89
imp 661 89
all 662
imp 663 89
v n9
= 482 665
imp 666 89
all 667
imp 668 89
imp 669 521
all 670
all 671
all 672
v n6
s 674
* 675 5
s 676
= 333 677
imp 678 89
all 679
imp 680 89
* 1 677
+ 682 142
= 17 683
imp 684 89
all 685
imp 686 89
imp 687 89
imp 681 688
imp 689 89
imp 690 89
imp 673 691
imp 692 89
imp 693 89
imp 480 694
imp 695 89
imp 696 89
imp 463 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 702 89
all 703
imp 704 89
s 665
= 482 706
imp 707 89
all 708
imp 709 89
imp 710 521
all 711
all 712
all 713
s 675
* 715 5
s 716
= 526 717
imp 718 89
all 719
imp 720 89
* 1 717
+ 722 127
= 17 723
imp 724 89
all 725
imp 726 89
imp 727 89
imp 721 728
imp 729 89
imp 730 89
imp 714 731
imp 732 89
imp 733 89
imp 480 734
imp 735 89
imp 736 89
imp 463 737
imp 738 89
imp 739 89
all 740
imp 741 89
imp 742 89
all 743
imp 744 89
= 17 8
imp 746 89
imp 745 747
imp 748 89
imp 749 89
imp 705 750
imp 751 89
imp 752 89
all 753
imp 754 89
imp 755 89
all 756
imp 757 89
imp 664 758
all 759
all 760
v n8
= 482 762
imp 763 89
all 764
imp 765 89
imp 766 521
all 767
all 768
all 769
* 334 5
s 771
= 333 772
imp 773 89
all 774
imp 775 89
* 1 772
+ 777 142
= 17 778
imp 779 89
all 780
imp 781 89
imp 782 89
imp 776 783
imp 784 89
imp 785 89
imp 770 786
imp 787 89
imp 788 89
imp 480 789
imp 790 89
imp 791 89
imp 463 792
imp 793 89
imp 794 89
all 795
imp 796 89
imp 797 89
all 798
imp 799 89
= 526 772
imp 801 89
all 802
imp 803 89
+ 777 127
= 17 805
imp 806 89
all 807
imp 808 89
imp 809 89
imp 804 810
imp 811 89
imp 812 89
imp 770 813
imp 814 89
imp 815 89
imp 480 816
imp 817 89
imp 818 89
imp 463 819
imp 820 89
imp 821 89
all 822
imp 823 89
imp 824 89
all 825
imp 826 89
imp 827 119
imp 800 828
all 829
all 830
s 762
= 482 832
imp 833 89
all 834
imp 835 89
imp 836 521
all 837
all 838
all 839
s 334
* 841 5
s 842
= 333 843
imp 844 89
all 845
imp 846 89
* 1 843
+ 848 142
= 17 849
imp 850 89
all 851
imp 852 89
imp 853 89
imp 847 854
imp 855 89
imp 856 89
imp 840 857
imp 858 89
imp 859 89
imp 480 860
imp 861 89
imp 862 89
imp 463 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 868 89
all 869
imp 870 89
= 526 843
imp 872 89
all 873
imp 874 89
+ 848 127
= 17 876
imp 877 89
all 878
imp 879 89
imp 880 89
imp 875 881
imp 882 89
imp 883 89
imp 840 884
imp 885 89
imp 886 89
imp 480 887
imp 888 89
imp 889 89
imp 463 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 898 119
imp 871 899
all 900
all 901
imp 902 89
imp 831 903
imp 904 89
all 905
all 831
imp 463 89
imp 525 908
imp 909 89
imp 910 89
imp 480 911
imp 912 89
imp 913 89
imp 463 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 480 89
imp 563 923
imp 924 89
imp 925 89
imp 480 926
imp 927 89
imp 928 89
imp 463 929
imp 930 89
imp 931 89
all 932
imp 933 89
imp 934 89
all 935
imp 936 89
= 246 17
imp 938 89
all 939
imp 940 89
= 246 69
imp 942 89
all 943
imp 944 89
imp 250 945
imp 941 946
all 947
all 948
* 127 1
= 950 17
imp 951 89
all 952
imp 953 89
= 950 69
imp 955 89
all 956
imp 957 89
imp 954 958
all 959
all 960
all 961
imp 188 123
all 963
all 964
= 8 127
imp 966 89
all 967
imp 968 89
imp 969 275
imp 250 970
all 971
imp 136 89
imp 972 973
imp 974 89
imp 975 89
imp 250 976
imp 977 89
imp 978 89
all 979
imp 980 89
all 981
all 982
imp 250 212
all 984
* 5 5
* 5 986
s 987
= 58 988
imp 989 89
all 990
imp 991 89
imp 250 992
all 993
* 127 17
* 995 59
* 163 70
= 996 997
all 998
all 999
all 1000
all 1001
= 246 142
imp 1003 89
all 1004
imp 1005 89
= 8 142
imp 1007 89
all 1008
imp 1009 89
imp 1010 292
imp 250 1011
all 1012
= 25 127
imp 1014 89
all 1015
imp 1016 89
* 183 288
s 1018
* 1019 5
* 354 288
s 1021
* 1022 1
s 1023
= 1020 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 328 1031
imp 1017 1032
imp 1013 1033
imp 1006 1034
all 1035
all 1036
all 1037
all 1038
s 70
* 5 1040
+ 1041 1
* 17 1042
s 1043
s 69
* 1045 1040
= 1044 1046
all 1047
all 1048
all 1049
imp 219 300
imp 250 1051
all 1052
= 7 127
imp 1054 89
all 1055
imp 1056 89
* 6 142
s 1058
* 1059 1
* 416 17
s 1061
= 1060 1062
imp 1063 89
all 1064
imp 1065 89
imp 1057 1066
all 1067
imp 1068 89
all 1069
imp 1070 89
imp 1053 1071
imp 941 1072
all 1073
all 1074
s 359
+ 995 5
* 1076 1077
+ 17 1078
* 1 1077
+ 1080 17
* 1081 354
+ 1082 5
= 1079 1083
all 1084
all 1085
all 1086
all 1087
* 416 1
= 1089 5
imp 1090 89
all 1091
imp 1092 89
+ 288 5
= 1094 422
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 420 1099
imp 1100 89
imp 1093 1101
imp 429 1102
all 1103
all 1104
all 1105
all 1106
all 1107
= 246 127
imp 1109 89
all 1110
imp 1111 89
imp 969 296
imp 250 1113
all 1114
= 5 422
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 420 1120
imp 1121 89
= 184 288
imp 1123 89
all 1124
imp 1125 89
* 183 674
s 1127
= 7 1128
imp 1129 89
all 1130
imp 1131 89
* 1 1128
+ 1133 5
= 622 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
imp 1132 1139
imp 1140 89
= 127 1134
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
imp 1132 1146
imp 1147 89
imp 1141 1148
imp 1126 1149
all 1150
all 1151
imp 1152 89
imp 1122 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 969 1158
imp 1115 1159
imp 1112 1160
all 1161
all 1162
all 1163
all 1164
imp 400 1010
all 1166
all 1167
all 1168
all 1169
= 143 5
imp 1171 89
all 1172
imp 1173 89
* 183 142
s 1175
= 7 1176
imp 1177 89
all 1178
imp 1179 89
* 1 1176
+ 1181 5
= 127 1182
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
imp 1180 1187
imp 1188 89
imp 1141 1189
imp 1126 1190
all 1191
all 1192
imp 1193 89
all 1194
imp 1195 89
imp 1174 1196
imp 972 1197
imp 250 1198
all 1199
all 1200
all 1201
all 1202
s 339
= 526 1204
imp 1205 89
all 1206
imp 1207 89
* 1 1204
+ 1209 127
= 17 1210
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
imp 1208 1215
imp 1216 89
= 184 674
imp 1218 89
all 1219
imp 1220 89
* 183 622
s 1222
= 7 1223
imp 1224 89
all 1225
imp 1226 89
* 1 1223
+ 1228 5
= 762 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1227 1234
imp 1235 89
imp 1236 400
imp 1221 1237
all 1238
all 1239
imp 1240 89
imp 1217 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
all 1249
all 1250
all 1251
all 1252
* 183 762
s 1254
= 7 1255
imp 1256 89
all 1257
imp 1258 89
* 1 1255
+ 1260 5
= 665 1261
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1259 1266
imp 1267 89
imp 1268 1141
imp 1126 1269
all 1270
all 1271
= 184 127
imp 1273 89
all 1274
imp 1275 89
= 288 1182
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
imp 1180 1281
imp 1282 89
imp 1283 1141
imp 1276 1284
imp 1272 1285
all 1286
all 1287
all 1288
all 1289
all 1290
all 1291
all 1292
= 482 623
imp 1294 89
all 1295
imp 1296 89
imp 1297 521
all 1298
all 1299
all 1300
* 633 5
s 1302
= 526 1303
imp 1304 89
all 1305
imp 1306 89
* 1 1303
+ 1308 127
= 17 1309
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 1307 1314
imp 1315 89
imp 1316 89
imp 1301 1317
imp 1318 89
imp 1319 89
imp 480 1320
imp 1321 89
imp 1322 89
imp 463 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
s 832
= 482 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 521
all 1337
all 1338
all 1339
+ 127 142
s 1341
+ 1342 1
s 841
* 1344 5
s 1345
= 1343 1346
imp 1347 89
all 1348
imp 1349 89
* 1 1346
+ 1351 1341
= 17 1352
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
imp 1350 1357
imp 1358 89
imp 1359 89
imp 1340 1360
imp 1361 89
imp 1362 89
imp 480 1363
imp 1364 89
imp 1365 89
imp 463 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 827 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1331 1380
all 1381
all 1382
imp 1331 89
all 1384
imp 1385 89
all 1386
= 482 622
imp 1388 89
all 1389
imp 1390 89
imp 1391 521
all 1392
all 1393
all 1394
imp 1217 89
imp 1395 1396
imp 1397 89
imp 1398 89
imp 480 1399
imp 1400 89
imp 1401 89
imp 463 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
all 1413
imp 300 275
imp 296 1415
all 1416
imp 1417 89
imp 275 1418
imp 1419 89
imp 1420 89
imp 300 1421
imp 1422 89
imp 300 310
all 1424
imp 1425 89
imp 300 1426
imp 1427 89
imp 1428 89
imp 275 1429
imp 1430 89
imp 1423 1431
all 1432
all 1433
all 1434
imp 231 89
all 1436
imp 1437 89
imp 1438 206
all 1439
= 950 18
imp 1441 89
all 1442
imp 1443 89
= 950 5
imp 1445 89
all 1446
imp 1447 89
imp 1444 1448
imp 954 1449
all 1450
all 1451
all 1452
imp 1444 954
imp 1448 1454
all 1455
all 1456
all 1457
+ 17 163
+ 0 950
= 1459 1460
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1467 261
all 1468
all 1469
* 288 5
+ 142 1471
* 288 1
+ 127 1473
= 1472 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
+ 127 1471
+ 17 1473
= 1482 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
= 1472 1483
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 1490 1497
imp 1481 1498
all 1499
all 1500
all 1501
all 1502
* 142 5
+ 127 1504
* 142 1
+ 17 1506
= 1505 1507
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
+ 17 1504
+ 127 1506
= 1515 1516
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1514 1523
all 1524
all 1525
all 1526
= 1506 127
imp 1528 89
all 1529
imp 1530 89
imp 1514 1490
imp 1531 1532
all 1533
all 1534
all 1535
all 1536
imp 261 1467
all 1538
all 1539
imp 292 275
imp 296 1541
all 1542
imp 1543 89
imp 296 1544
imp 1545 89
imp 1546 89
imp 300 1547
imp 1548 89
imp 300 1541
all 1550
imp 1551 89
imp 296 1552
imp 1553 89
imp 1554 89
imp 275 1555
imp 1556 89
imp 1549 1557
imp 1481 1558
all 1559
all 1560
all 1561
all 1562
+ 142 127
s 1564
+ 1565 1
= 1566 1346
imp 1567 89
all 1568
imp 1569 89
+ 1351 1564
= 17 1571
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
imp 1570 1576
imp 1577 89
imp 1578 89
imp 1340 1579
imp 1580 89
imp 1581 89
imp 480 1582
imp 1583 89
imp 1584 89
imp 463 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 898 1593
imp 800 1594
all 1595
all 1596
all 1597
+ 334 1
= 1599 677
imp 1600 89
all 1601
imp 1602 89
+ 682 288
= 17 1604
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
imp 1603 1609
imp 1610 89
imp 1611 89
imp 673 1612
imp 1613 89
imp 1614 89
imp 480 1615
imp 1616 89
imp 1617 89
imp 463 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
= 333 717
imp 1627 89
all 1628
imp 1629 89
+ 722 142
= 17 1631
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
imp 1630 1636
imp 1637 89
imp 1638 89
imp 714 1639
imp 1640 89
imp 1641 89
imp 480 1642
imp 1643 89
imp 1644 89
imp 463 1645
imp 1646 89
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
s 706
= 482 1654
imp 1655 89
all 1656
imp 1657 89
imp 1658 521
all 1659
all 1660
all 1661
s 715
* 1663 5
s 1664
= 526 1665
imp 1666 89
all 1667
imp 1668 89
* 1 1665
+ 1670 127
= 17 1671
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 1669 1676
imp 1677 89
imp 1678 89
imp 1662 1679
imp 1680 89
imp 1681 89
imp 480 1682
imp 1683 89
imp 1684 89
imp 463 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
= 1 18
imp 1693 1694
imp 1653 1695
imp 1626 1696
all 1697
all 1698
all 1699
all 1700
v n11
+ 1702 762
s 1703
= 482 1704
imp 1705 89
all 1706
imp 1707 89
imp 1708 521
all 1709
all 1710
all 1711
* 622 142
* 674 127
+ 1713 1714
s 1715
+ 1716 1
+ 762 288
s 1718
s 1719
* 1720 5
s 1721
= 1717 1722
imp 1723 89
all 1724
imp 1725 89
* 1 1722
+ 1727 1715
= 17 1728
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 1726 1733
imp 1734 89
imp 1735 89
imp 1712 1736
imp 1737 89
imp 1738 89
imp 480 1739
imp 1740 89
imp 1741 89
imp 463 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
s 1704
= 482 1751
imp 1752 89
all 1753
imp 1754 89
imp 1755 521
all 1756
all 1757
all 1758
* 622 127
* 674 1564
+ 1760 1761
s 1762
+ 1763 1
s 1720
* 1765 5
s 1766
= 1764 1767
imp 1768 89
all 1769
imp 1770 89
* 1 1767
+ 1772 1762
= 17 1773
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 1771 1778
imp 1779 89
imp 1780 89
imp 1759 1781
imp 1782 89
imp 1783 89
imp 480 1784
imp 1785 89
imp 1786 89
imp 463 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 1750 1796
imp 1797 89
imp 898 1798
imp 800 1799
all 1800
all 1801
all 1802
imp 898 1803
imp 800 1804
all 1805
all 1806
all 1807
imp 275 275
imp 102 1809
all 1810
imp 1811 89
imp 92 1812
imp 1813 89
imp 1814 89
imp 102 1815
imp 1816 89
all 1817
+ 69 1
= 1819 127
imp 1820 89
imp 1057 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
imp 250 1829
all 1830
all 1831
= 17 0
= 1 127
imp 1833 1834
+ 950 5
= 1836 142
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
imp 1057 1841
imp 1842 89
imp 1112 1843
imp 1844 89
imp 1835 1845
imp 1846 89
imp 1823 1847
all 1848
all 1849
all 1850
all 1851
= 5 0
= 1 17
imp 1853 1854
+ 70 5
= 1856 127
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 328 1861
imp 1862 89
imp 941 1863
imp 1864 89
imp 1855 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
all 1870
all 1871
imp 1833 1853
= 7 142
imp 1874 89
all 1875
imp 1876 89
+ 995 1
= 1878 142
imp 1879 89
imp 1877 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1112 1885
imp 1886 89
imp 1873 1887
imp 1888 89
imp 1823 1889
all 1890
all 1891
all 1892
all 1893
imp 1853 206
imp 941 1826
imp 1896 89
imp 1895 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
all 1902
all 1903
= 526 288
imp 1905 89
all 1906
imp 1907 89
* 142 127
+ 1909 17
= 1910 288
imp 1911 89
imp 1908 1912
imp 1913 89
= 7 288
imp 1915 89
all 1916
imp 1917 89
+ 1504 1
= 1919 288
imp 1920 89
imp 1918 1921
imp 1922 89
= 127 5
= 17 1
imp 1925 89
imp 1924 1926
imp 1927 89
imp 1923 1928
imp 1914 1929
all 1930
all 1931
all 1932
all 1933
all 1934
all 1935
imp 1847 1823
imp 1889 1937
imp 1112 1938
all 1939
all 1940
all 1941
all 1942
imp 1847 1820
imp 1889 1944
all 1945
all 1946
all 1947
all 1948
+ 142 950
= 1459 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1867 1957
all 1958
all 1959
all 1960
= 127 0
= 5 17
imp 1962 1963
= 184 142
imp 1965 89
all 1966
imp 1967 89
+ 1506 17
= 1969 127
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
imp 1968 1974
imp 1975 89
imp 1006 1976
imp 1977 89
imp 1964 1978
imp 1979 89
imp 1557 318
imp 1980 1981
all 1982
all 1983
all 1984
all 1985
imp 1423 89
all 1987
imp 1988 89
imp 1017 1989
all 1990
all 1991
all 1992
all 1989
all 1994
imp 261 1448
imp 954 1996
all 1997
all 1998
all 1999
* 995 1
= 2001 163
imp 2002 89
all 2003
imp 2004 89
imp 261 2005
all 2006
all 2007
all 2008
imp 1833 89
imp 2005 261
imp 2010 2011
all 2012
all 2013
all 2014
= 950 288
imp 2016 89
all 2017
imp 2018 89
= 950 142
imp 2020 89
all 2021
imp 2022 89
= 59 674
imp 2024 89
all 2025
imp 2026 89
imp 292 296
imp 2027 2028
all 2029
imp 2030 89
imp 2023 2031
imp 2032 89
imp 2033 89
imp 2019 2034
imp 2035 89
* 17 288
= 59 2037
imp 2038 89
all 2039
imp 2040 89
* 17 142
= 59 2042
imp 2043 89
all 2044
imp 2045 89
* 17 127
= 59 2047
imp 2048 89
all 2049
imp 2050 89
imp 2046 2051
imp 2041 2052
imp 2036 2053
all 2054
all 2055
all 2056
all 2057
all 2058
imp 119 261
all 2060
all 2061
imp 275 591
imp 300 2063
all 2064
= 55 17
imp 2066 89
all 2067
imp 2068 89
= 59 51
imp 2070 89
all 2071
imp 2072 89
imp 275 2073
imp 300 2074
all 2075
imp 2076 89
imp 97 2077
imp 2078 89
imp 2079 89
imp 2069 2080
imp 2081 89
imp 2065 2082
all 2083
all 2084
imp 300 591
imp 275 2086
all 2087
= 59 995
imp 2089 89
all 2090
imp 2091 89
imp 2092 300
imp 300 2092
imp 2094 89
imp 2093 2095
imp 2096 89
imp 2088 2097
all 2098
all 2099
all 2100
imp 296 2063
all 2102
imp 2065 2103
imp 954 2104
all 2105
all 2106
all 2107
imp 292 2086
all 2109
= 59 1909
imp 2111 89
all 2112
imp 2113 89
imp 2114 275
imp 292 2115
all 2116
imp 2117 89
imp 2092 2118
imp 2119 89
imp 2120 89
imp 296 2121
imp 2122 89
imp 318 2123
imp 2110 2124
all 2125
all 2126
all 2127
all 2128
imp 2073 591
all 2130
imp 2065 2088
all 2132
all 2133
imp 296 591
imp 300 2135
all 2136
imp 275 2135
all 2138
imp 2137 2139
imp 1514 2140
all 2141
all 2142
all 2143
imp 898 2065
imp 800 2145
all 2146
all 2147
all 2148
= 482 1702
imp 2150 89
all 2151
imp 2152 89
imp 2153 521
all 2154
all 2155
all 2156
+ 675 1
* 832 5
s 2159
= 2158 2160
imp 2161 89
all 2162
imp 2163 89
* 1 2160
+ 2165 674
= 17 2166
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
imp 2164 2171
imp 2172 89
imp 2173 89
imp 2157 2174
imp 2175 89
imp 2176 89
imp 480 2177
imp 2178 89
imp 2179 89
imp 463 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
v n10
= 482 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 521
all 2194
all 2195
all 2196
* 623 5
s 2198
= 1599 2199
imp 2200 89
all 2201
imp 2202 89
* 1 2199
+ 2204 288
= 17 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 2203 2210
imp 2211 89
imp 2212 89
imp 2197 2213
imp 2214 89
imp 2215 89
imp 480 2216
imp 2217 89
imp 2218 89
imp 463 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
+ 2189 1702
= 482 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 521
all 2233
all 2234
all 2235
+ 622 762
s 2237
* 2238 5
s 2239
= 333 2240
imp 2241 89
all 2242
imp 2243 89
* 1 2240
+ 2245 142
= 17 2246
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
imp 2244 2251
imp 2252 89
imp 2253 89
imp 2236 2254
imp 2255 89
imp 2256 89
imp 480 2257
imp 2258 89
imp 2259 89
imp 463 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 292 1415
all 2269
imp 2270 89
imp 275 2271
imp 2272 89
imp 2273 89
imp 296 2274
imp 2275 89
imp 318 2276
imp 2268 2277
imp 2227 2278
imp 2188 2279
all 2280
all 2281
all 2282
all 2283
all 2284
all 2285
v n12
* 622 2287
+ 1702 2288
= 482 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 521
all 2294
all 2295
all 2296
* 142 665
+ 762 2298
s 2299
* 2300 5
s 2301
= 526 2302
imp 2303 89
all 2304
imp 2305 89
* 1 2302
+ 2307 127
= 17 2308
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
imp 2306 2313
imp 2314 89
imp 2315 89
imp 2297 2316
imp 2317 89
imp 2318 89
imp 480 2319
imp 2320 89
imp 2321 89
imp 463 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 275 296
imp 2027 2331
all 2332
imp 2333 89
imp 1448 2334
imp 2335 89
imp 2336 89
imp 2019 2337
imp 2338 89
imp 2330 2339
all 2340
all 2341
imp 1423 2342
imp 705 2343
imp 2227 2344
all 2345
all 2346
all 2347
all 2348
all 2349
= 59 622
imp 2351 89
all 2352
imp 2353 89
imp 2027 275
imp 2354 2355
all 2356
imp 2357 89
imp 292 2358
imp 2359 89
imp 2360 89
imp 2027 2361
imp 2362 89
= 1506 674
imp 2364 89
all 2365
imp 2366 89
= 1506 288
imp 2368 89
all 2369
imp 2370 89
imp 2027 292
imp 2354 2372
all 2373
imp 2374 89
imp 2371 2375
imp 2376 89
imp 2377 89
imp 2367 2378
imp 2379 89
= 1473 622
imp 2381 89
all 2382
imp 2383 89
= 1473 674
imp 2385 89
all 2386
imp 2387 89
= 59 762
imp 2389 89
all 2390
imp 2391 89
imp 2354 2027
imp 2392 2393
all 2394
imp 2395 89
imp 2388 2396
imp 2397 89
imp 2398 89
imp 2384 2399
imp 2400 89
imp 2354 275
imp 2392 2402
all 2403
imp 2404 89
imp 2027 2405
imp 2406 89
imp 2407 89
imp 2354 2408
imp 2409 89
= 142 1
imp 2410 2411
imp 2401 2412
= 70 762
imp 2414 89
all 2415
imp 2416 89
= 70 622
imp 2418 89
all 2419
imp 2420 89
= 59 665
imp 2422 89
all 2423
imp 2424 89
imp 2392 300
imp 2425 2426
all 2427
imp 2428 89
imp 2421 2429
imp 2430 89
imp 2431 89
imp 2417 2432
imp 2433 89
imp 2392 275
imp 2425 2435
all 2436
imp 2437 89
imp 2354 2438
imp 2439 89
imp 2440 89
imp 2392 2441
imp 2442 89
imp 2443 119
imp 2434 2444
all 2445
= 70 665
imp 2447 89
all 2448
imp 2449 89
= 59 2189
imp 2451 89
all 2452
imp 2453 89
imp 2454 301
all 2455
imp 2456 89
imp 287 2457
imp 2458 89
imp 2459 89
imp 2450 2460
imp 2461 89
imp 2454 310
all 2463
imp 2464 89
imp 300 2465
imp 2466 89
imp 2467 89
imp 2425 2468
imp 2469 89
imp 2470 119
imp 2462 2471
all 2472
all 2473
hyp
spec 323 288 2475
spec 2474 142 2476
spec 2446 127 2477
spec 2413 1 2478
mp 2380 2479 2475
v n13
v n14
* 2287 2482
+ 2481 2483
= 482 2484
imp 2485 89
all 2486
imp 2487 89
imp 2488 521
all 2489
all 2490
all 2491
+ 623 1
* 665 1702
+ 2189 2494
s 2495
* 2496 5
s 2497
= 2493 2498
imp 2499 89
all 2500
imp 2501 89
* 1 2498
+ 2503 622
= 17 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2502 2509
imp 2510 89
imp 2511 89
imp 2492 2512
imp 2513 89
imp 2514 89
imp 480 2515
imp 2516 89
imp 2517 89
imp 463 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
v n15
* 2481 2527
+ 2482 2528
= 482 2529
imp 2530 89
all 2531
imp 2532 89
imp 2533 521
all 2534
all 2535
all 2536
* 2189 2287
+ 1702 2538
s 2539
* 2540 5
s 2541
= 526 2542
imp 2543 89
all 2544
imp 2545 89
* 1 2542
+ 2547 127
= 17 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 2546 2553
imp 2554 89
imp 2555 89
imp 2537 2556
imp 2557 89
imp 2558 89
imp 480 2559
imp 2560 89
imp 2561 89
imp 463 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 275 300
imp 2392 2571
all 2572
imp 2573 89
imp 261 2574
imp 2575 89
imp 2576 89
imp 2421 2577
imp 2578 89
imp 2570 2579
v n16
* 622 2581
+ 2527 2582
= 482 2583
imp 2584 89
all 2585
imp 2586 89
imp 2587 521
all 2588
all 2589
all 2590
* 142 2481
+ 2287 2592
s 2593
* 2594 5
s 2595
= 526 2596
imp 2597 89
all 2598
imp 2599 89
* 1 2596
+ 2601 127
= 17 2602
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 2600 2607
imp 2608 89
imp 2609 89
imp 2591 2610
imp 2611 89
imp 2612 89
imp 480 2613
imp 2614 89
imp 2615 89
imp 463 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
= 950 762
imp 2625 89
all 2626
imp 2627 89
imp 2425 2331
all 2629
imp 2630 89
imp 1448 2631
imp 2632 89
imp 2633 89
imp 2628 2634
imp 2635 89
imp 2624 2636
all 2637
imp 2354 1415
all 2639
imp 2640 89
imp 275 2641
imp 2642 89
imp 2643 89
imp 2027 2644
imp 2645 89
= 482 2481
imp 2647 89
all 2648
imp 2649 89
imp 2650 521
all 2651
all 2652
all 2653
s 2189
* 2655 5
s 2656
= 333 2657
imp 2658 89
all 2659
imp 2660 89
* 1 2657
+ 2662 142
= 17 2663
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
imp 2661 2668
imp 2669 89
imp 2670 89
imp 2654 2671
imp 2672 89
imp 2673 89
imp 480 2674
imp 2675 89
imp 2676 89
imp 463 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
= 482 2482
imp 2686 89
all 2687
imp 2688 89
imp 2689 521
all 2690
all 2691
all 2692
+ 832 1
s 1702
* 2695 5
s 2696
= 2694 2697
imp 2698 89
all 2699
imp 2700 89
* 1 2697
+ 2702 762
= 17 2703
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
imp 2701 2708
imp 2709 89
imp 2710 89
imp 2693 2711
imp 2712 89
imp 2713 89
imp 480 2714
imp 2715 89
imp 2716 89
imp 463 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
= 482 2527
imp 2726 89
all 2727
imp 2728 89
imp 2729 521
all 2730
all 2731
all 2732
+ 706 1
s 2287
* 2735 5
s 2736
= 2734 2737
imp 2738 89
all 2739
imp 2740 89
* 1 2737
+ 2742 665
= 17 2743
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 2741 2748
imp 2749 89
imp 2750 89
imp 2733 2751
imp 2752 89
imp 2753 89
imp 480 2754
imp 2755 89
imp 2756 89
imp 463 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
= 1599 2697
imp 2766 89
all 2767
imp 2768 89
+ 2702 288
= 17 2770
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
imp 2769 2775
imp 2776 89
imp 2777 89
imp 2693 2778
imp 2779 89
imp 2780 89
imp 480 2781
imp 2782 89
imp 2783 89
imp 463 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2392 310
all 2793
imp 2794 89
imp 300 2795
imp 2796 89
imp 2797 89
imp 2354 2798
imp 2799 89
v n17
* 622 2801
+ 2581 2802
= 482 2803
imp 2804 89
all 2805
imp 2806 89
imp 2807 521
all 2808
all 2809
all 2810
* 142 2482
+ 2481 2812
s 2813
* 2814 5
s 2815
= 526 2816
imp 2817 89
all 2818
imp 2819 89
* 1 2816
+ 2821 127
= 17 2822
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
imp 2820 2827
imp 2828 89
imp 2829 89
imp 2811 2830
imp 2831 89
imp 2832 89
imp 480 2833
imp 2834 89
imp 2835 89
imp 463 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
= 950 665
imp 2845 89
all 2846
imp 2847 89
imp 2454 2331
all 2849
imp 2850 89
imp 1448 2851
imp 2852 89
imp 2853 89
imp 2848 2854
imp 2855 89
imp 2844 2856
all 2857
all 2858
imp 2800 2859
imp 2792 2860
imp 2765 2861
= 482 2581
imp 2863 89
all 2864
imp 2865 89
imp 2866 521
all 2867
all 2868
all 2869
+ 2655 1
s 2481
* 2872 5
s 2873
= 2871 2874
imp 2875 89
all 2876
imp 2877 89
* 1 2874
+ 2879 2189
= 17 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
imp 2878 2885
imp 2886 89
imp 2887 89
imp 2870 2888
imp 2889 89
imp 2890 89
imp 480 2891
imp 2892 89
imp 2893 89
imp 463 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
= 333 2737
imp 2903 89
all 2904
imp 2905 89
+ 2742 142
= 17 2907
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
imp 2906 2912
imp 2913 89
imp 2914 89
imp 2733 2915
imp 2916 89
imp 2917 89
imp 480 2918
imp 2919 89
imp 2920 89
imp 463 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2425 1415
all 2930
imp 2931 89
imp 275 2932
imp 2933 89
imp 2934 89
imp 2392 2935
imp 2936 89
v n18
* 622 2938
+ 2801 2939
= 482 2940
imp 2941 89
all 2942
imp 2943 89
imp 2944 521
all 2945
all 2946
all 2947
* 142 2527
+ 2482 2949
s 2950
* 2951 5
s 2952
= 526 2953
imp 2954 89
all 2955
imp 2956 89
* 1 2953
+ 2958 127
= 17 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
imp 2957 2964
imp 2965 89
imp 2966 89
imp 2948 2967
imp 2968 89
imp 2969 89
imp 480 2970
imp 2971 89
imp 2972 89
imp 463 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
= 950 2189
imp 2982 89
all 2983
imp 2984 89
= 59 1702
imp 2986 89
all 2987
imp 2988 89
imp 2989 2331
all 2990
imp 2991 89
imp 1448 2992
imp 2993 89
imp 2994 89
imp 2985 2995
imp 2996 89
imp 2981 2997
all 2998
all 2999
imp 2937 3000
imp 2929 3001
imp 2902 3002
all 3003
= 482 2801
imp 3005 89
all 3006
imp 3007 89
imp 3008 521
all 3009
all 3010
all 3011
s 2482
* 3013 5
s 3014
= 1599 3015
imp 3016 89
all 3017
imp 3018 89
* 1 3015
+ 3020 288
= 17 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3019 3026
imp 3027 89
imp 3028 89
imp 3012 3029
imp 3030 89
imp 3031 89
imp 480 3032
imp 3033 89
imp 3034 89
imp 463 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
= 333 2874
imp 3044 89
all 3045
imp 3046 89
+ 2879 142
= 17 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 3047 3053
imp 3054 89
imp 3055 89
imp 2870 3056
imp 3057 89
imp 3058 89
imp 480 3059
imp 3060 89
imp 3061 89
imp 463 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
v n19
* 622 3071
+ 2938 3072
= 482 3073
imp 3074 89
all 3075
imp 3076 89
imp 3077 521
all 3078
all 3079
all 3080
* 142 2581
+ 2527 3082
s 3083
* 3084 5
s 3085
= 526 3086
imp 3087 89
all 3088
imp 3089 89
* 1 3086
+ 3091 127
= 17 3092
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
imp 3090 3097
imp 3098 89
imp 3099 89
imp 3081 3100
imp 3101 89
imp 3102 89
imp 480 3103
imp 3104 89
imp 3105 89
imp 463 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 2339
all 3115
all 3116
imp 1423 3117
imp 3070 3118
imp 3043 3119
all 3120
all 3121
= 482 2938
imp 3123 89
all 3124
imp 3125 89
imp 3126 521
all 3127
all 3128
all 3129
s 2527
* 3131 5
s 3132
= 1599 3133
imp 3134 89
all 3135
imp 3136 89
* 1 3133
+ 3138 288
= 17 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
imp 3137 3144
imp 3145 89
imp 3146 89
imp 3130 3147
imp 3148 89
imp 3149 89
imp 480 3150
imp 3151 89
imp 3152 89
imp 463 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
v n20
* 622 3162
+ 1702 3163
= 482 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 521
all 3169
all 3170
all 3171
* 142 2801
+ 762 3173
s 3174
* 3175 5
s 3176
= 526 3177
imp 3178 89
all 3179
imp 3180 89
* 1 3177
+ 3182 127
= 17 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
imp 3181 3188
imp 3189 89
imp 3190 89
imp 3172 3191
imp 3192 89
imp 3193 89
imp 480 3194
imp 3195 89
imp 3196 89
imp 463 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 2339
all 3206
all 3207
imp 1423 3208
imp 705 3209
imp 3161 3210
all 3211
all 3212
all 3213
spec 2349 762 2475
spec 3214 622 3215
spec 3122 288 3216
spec 3004 5 3217
spec 2862 1 3218
mp 2725 3219 2475
mp 2685 3220 2475
imp 275 301
all 3222
imp 3223 89
imp 287 3224
imp 3225 89
imp 3226 89
imp 261 3227
imp 3228 89
= 2158 2737
imp 3230 89
all 3231
imp 3232 89
+ 2742 674
= 17 3234
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
imp 3233 3239
imp 3240 89
imp 3241 89
imp 2733 3242
imp 3243 89
imp 3244 89
imp 480 3245
imp 3246 89
imp 3247 89
imp 463 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
= 526 2737
imp 3257 89
all 3258
imp 3259 89
+ 2742 127
= 17 3261
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
imp 3260 3266
imp 3267 89
imp 3268 89
imp 2733 3269
imp 3270 89
imp 3271 89
imp 480 3272
imp 3273 89
imp 3274 89
imp 463 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
= 127 1
imp 3283 3284
imp 3256 3285
= 526 2874
imp 3287 89
all 3288
imp 3289 89
+ 2879 127
= 17 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3290 3296
imp 3297 89
imp 3298 89
imp 2870 3299
imp 3300 89
imp 3301 89
imp 480 3302
imp 3303 89
imp 3304 89
imp 463 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 119
imp 3070 3314
all 3315
spec 831 762 2475
spec 3316 17 3317
spec 3286 288 3318
mp 2792 3319 2475
mp 2725 3320 2475
subst 3229 17 288 3321 2475
mp 2646 3221 3322
spec 2638 674 3323
spec 2580 142 3324
mp 2526 3325 2475
mp 2363 2480 3326
intro 3327
intro 3328
intro 3329
intro 3330
intro 3331
intro 3332
gen 3333
gen 3334
gen 3335
gen 3336
gen 3337
gen 3338
gen 3339
gen 3340
gen 3341
intro 3342
* 623 2287
+ 1702 3344
= 482 3345
imp 3346 89
all 3347
imp 3348 89
imp 3349 521
all 3350
all 3351
all 3352
* 332 665
+ 762 3354
s 3355
* 3356 5
s 3357
= 526 3358
imp 3359 89
all 3360
imp 3361 89
* 1 3358
+ 3363 127
= 17 3364
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
imp 3362 3369
imp 3370 89
imp 3371 89
imp 3353 3372
imp 3373 89
imp 3374 89
imp 480 3375
imp 3376 89
imp 3377 89
imp 463 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 2339
all 3387
imp 2341 3388
all 3389
* 0 1702
+ 2189 3391
= 482 3392
imp 3393 89
all 3394
imp 3395 89
imp 3396 521
all 3397
all 3398
all 3399
* 0 762
+ 622 3401
s 3402
* 3403 5
s 3404
= 526 3405
imp 3406 89
all 3407
imp 3408 89
* 1 3405
+ 3410 127
= 17 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 3409 3416
imp 3417 89
imp 3418 89
imp 3400 3419
imp 3420 89
imp 3421 89
imp 480 3422
imp 3423 89
imp 3424 89
imp 463 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 292 2571
all 3434
imp 3435 89
imp 261 3436
imp 3437 89
imp 3438 89
imp 283 3439
imp 3440 89
imp 3433 3441
all 3442
ind 2341
= 526 2199
imp 3445 89
all 3446
imp 3447 89
+ 2204 127
= 17 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
imp 3448 3454
imp 3455 89
imp 3456 89
imp 2197 3457
imp 3458 89
imp 3459 89
imp 480 3460
imp 3461 89
imp 3462 89
imp 463 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
= 526 2160
imp 3472 89
all 3473
imp 3474 89
+ 2165 127
= 17 3476
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
imp 3475 3481
imp 3482 89
imp 3483 89
imp 2157 3484
imp 3485 89
imp 3486 89
imp 480 3487
imp 3488 89
imp 3489 89
imp 463 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 3284
imp 2188 3499
= 482 2287
imp 3501 89
all 3502
imp 3503 89
imp 3504 521
all 3505
all 3506
all 3507
* 706 5
s 3509
= 333 3510
imp 3511 89
all 3512
imp 3513 89
* 1 3510
+ 3515 142
= 17 3516
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
imp 3514 3521
imp 3522 89
imp 3523 89
imp 3508 3524
imp 3525 89
imp 3526 89
imp 480 3527
imp 3528 89
imp 3529 89
imp 463 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
= 526 3510
imp 3539 89
all 3540
imp 3541 89
+ 3515 127
= 17 3543
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 3542 3548
imp 3549 89
imp 3550 89
imp 3508 3551
imp 3552 89
imp 3553 89
imp 480 3554
imp 3555 89
imp 3556 89
imp 463 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3565 119
imp 3538 3566
all 3567
spec 831 142 2475
spec 3568 17 3569
spec 3500 1 3570
mp 2227 3571 2475
= 482 674
imp 3573 89
all 3574
imp 3575 89
imp 3576 521
all 3577
all 3578
all 3579
* 354 5
s 3581
= 333 3582
imp 3583 89
all 3584
imp 3585 89
* 1 3582
+ 3587 142
= 17 3588
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
imp 3586 3593
imp 3594 89
imp 3595 89
imp 3580 3596
imp 3597 89
imp 3598 89
imp 480 3599
imp 3600 89
imp 3601 89
imp 463 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
* 0 288
+ 142 3611
* 0 674
+ 288 3613
= 3614 1
+ 142 0
add0 142
law 3617
+ 288 1
= 3614 3619
spec 49 288 2475
refl 3612
law 3622
subst 3620 3611 0 3621 3623
subst 3615 3616 142 3618 3624
subst 3610 3612 142 3625 2475
mp 3471 3572 3626
subst 2339 17 1 3627 2475
intro 3628
gen 3629
mp 3443 3444 3630
* 762 2481
+ 2287 3632
= 482 3633
imp 3634 89
all 3635
imp 3636 89
imp 3637 521
all 3638
all 3639
all 3640
* 288 2189
+ 665 3642
s 3643
* 3644 5
s 3645
= 526 3646
imp 3647 89
all 3648
imp 3649 89
* 1 3646
+ 3651 127
= 17 3652
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
imp 3650 3657
imp 3658 89
imp 3659 89
imp 3641 3660
imp 3661 89
imp 3662 89
imp 480 3663
imp 3664 89
imp 3665 89
imp 463 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
* 5 674
+ 288 3677
spec 1413 3678 2475
= 1506 17
imp 3680 89
all 3681
imp 3682 89
imp 300 292
imp 2354 3684
all 3685
imp 3686 89
imp 3683 3687
imp 3688 89
imp 3689 89
imp 2367 3690
imp 3691 89
= 1506 5
imp 3693 89
all 3694
imp 3695 89
imp 275 292
imp 2354 3697
all 3698
imp 3699 89
imp 3696 3700
imp 3701 89
imp 3702 89
imp 2367 3703
imp 3704 89
+ 3633 2481
= 482 3706
imp 3707 89
all 3708
imp 3709 89
imp 3710 521
all 3711
all 3712
all 3713
+ 3643 2189
s 3715
* 3716 5
s 3717
= 333 3718
imp 3719 89
all 3720
imp 3721 89
* 1 3718
+ 3723 142
= 17 3724
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
imp 3722 3729
imp 3730 89
imp 3731 89
imp 3714 3732
imp 3733 89
imp 3734 89
imp 480 3735
imp 3736 89
imp 3737 89
imp 463 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
= 2694 2657
imp 3747 89
all 3748
imp 3749 89
+ 2662 762
= 17 3751
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
imp 3750 3756
imp 3757 89
imp 3758 89
imp 2654 3759
imp 3760 89
imp 3761 89
imp 480 3762
imp 3763 89
imp 3764 89
imp 463 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
= 2734 2697
imp 3774 89
all 3775
imp 3776 89
+ 2702 665
= 17 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
imp 3777 3783
imp 3784 89
imp 3785 89
imp 2693 3786
imp 3787 89
imp 3788 89
imp 480 3789
imp 3790 89
imp 3791 89
imp 463 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
* 665 2482
+ 2481 3801
= 482 3802
imp 3803 89
all 3804
imp 3805 89
imp 3806 521
all 3807
all 3808
all 3809
* 674 1702
+ 2189 3811
s 3812
* 3813 5
s 3814
= 333 3815
imp 3816 89
all 3817
imp 3818 89
* 1 3815
+ 3820 142
= 17 3821
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
imp 3819 3826
imp 3827 89
imp 3828 89
imp 3810 3829
imp 3830 89
imp 3831 89
imp 480 3832
imp 3833 89
imp 3834 89
imp 463 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
+ 3802 2482
= 482 3844
imp 3845 89
all 3846
imp 3847 89
imp 3848 521
all 3849
all 3850
all 3851
+ 3812 1702
s 3853
* 3854 5
s 3855
= 1599 3856
imp 3857 89
all 3858
imp 3859 89
* 1 3856
+ 3861 288
= 17 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 3860 3867
imp 3868 89
imp 3869 89
imp 3852 3870
imp 3871 89
imp 3872 89
imp 480 3873
imp 3874 89
imp 3875 89
imp 463 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 2392 1415
all 3885
imp 3886 89
imp 275 3887
imp 3888 89
imp 3889 89
imp 2354 3890
imp 3891 89
imp 3892 2800
imp 3884 3893
imp 3843 3894
imp 3800 3895
= 2871 2737
imp 3897 89
all 3898
imp 3899 89
+ 2742 2189
= 17 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 3900 3906
imp 3907 89
imp 3908 89
imp 2733 3909
imp 3910 89
imp 3911 89
imp 480 3912
imp 3913 89
imp 3914 89
imp 463 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
* 2189 2527
+ 2482 3924
= 482 3925
imp 3926 89
all 3927
imp 3928 89
imp 3929 521
all 3930
all 3931
all 3932
s 2289
* 3934 5
s 3935
= 1599 3936
imp 3937 89
all 3938
imp 3939 89
* 1 3936
+ 3941 288
= 17 3942
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
imp 3940 3947
imp 3948 89
imp 3949 89
imp 3933 3950
imp 3951 89
imp 3952 89
imp 480 3953
imp 3954 89
imp 3955 89
imp 463 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
+ 3925 2527
= 482 3965
imp 3966 89
all 3967
imp 3968 89
imp 3969 521
all 3970
all 3971
all 3972
+ 2289 2287
s 3974
* 3975 5
s 3976
= 333 3977
imp 3978 89
all 3979
imp 3980 89
* 1 3977
+ 3982 142
= 17 3983
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
imp 3981 3988
imp 3989 89
imp 3990 89
imp 3973 3991
imp 3992 89
imp 3993 89
imp 480 3994
imp 3995 89
imp 3996 89
imp 463 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 2425 310
all 4006
imp 4007 89
imp 300 4008
imp 4009 89
imp 4010 89
imp 2392 4011
imp 4012 89
imp 4013 2937
imp 4005 4014
imp 3964 4015
imp 3923 4016
all 4017
+ 2695 1
= 4019 2874
imp 4020 89
all 4021
imp 4022 89
+ 2879 1702
= 17 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 4023 4029
imp 4030 89
imp 4031 89
imp 2870 4032
imp 4033 89
imp 4034 89
imp 480 4035
imp 4036 89
imp 4037 89
imp 463 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
* 1702 2581
+ 2527 4047
= 482 4048
imp 4049 89
all 4050
imp 4051 89
imp 4052 521
all 4053
all 4054
all 4055
s 3633
* 4057 5
s 4058
= 1599 4059
imp 4060 89
all 4061
imp 4062 89
* 1 4059
+ 4064 288
= 17 4065
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
imp 4063 4070
imp 4071 89
imp 4072 89
imp 4056 4073
imp 4074 89
imp 4075 89
imp 480 4076
imp 4077 89
imp 4078 89
imp 463 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
+ 4048 2581
= 482 4088
imp 4089 89
all 4090
imp 4091 89
imp 4092 521
all 4093
all 4094
all 4095
s 3706
* 4097 5
s 4098
= 333 4099
imp 4100 89
all 4101
imp 4102 89
* 1 4099
+ 4104 142
= 17 4105
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
imp 4103 4110
imp 4111 89
imp 4112 89
imp 4096 4113
imp 4114 89
imp 4115 89
imp 480 4116
imp 4117 89
imp 4118 89
imp 463 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 2454 1415
all 4128
imp 4129 89
imp 275 4130
imp 4131 89
imp 4132 89
imp 2425 4133
imp 4134 89
imp 2470 4135
imp 4127 4136
imp 4087 4137
imp 4046 4138
all 4139
all 4140
= 2158 3015
imp 4142 89
all 4143
imp 4144 89
+ 3020 674
= 17 4146
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
imp 4145 4151
imp 4152 89
imp 4153 89
imp 3012 4154
imp 4155 89
imp 4156 89
imp 480 4157
imp 4158 89
imp 4159 89
imp 463 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
* 2287 2801
+ 2581 4169
= 482 4170
imp 4171 89
all 4172
imp 4173 89
imp 4174 521
all 4175
all 4176
all 4177
s 3802
* 4179 5
s 4180
= 1599 4181
imp 4182 89
all 4183
imp 4184 89
* 1 4181
+ 4186 288
= 17 4187
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
imp 4185 4192
imp 4193 89
imp 4194 89
imp 4178 4195
imp 4196 89
imp 4197 89
imp 480 4198
imp 4199 89
imp 4200 89
imp 463 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
+ 4170 2801
= 482 4210
imp 4211 89
all 4212
imp 4213 89
imp 4214 521
all 4215
all 4216
all 4217
s 3844
* 4219 5
s 4220
= 333 4221
imp 4222 89
all 4223
imp 4224 89
* 1 4221
+ 4226 142
= 17 4227
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
imp 4225 4232
imp 4233 89
imp 4234 89
imp 4218 4235
imp 4236 89
imp 4237 89
imp 480 4238
imp 4239 89
imp 4240 89
imp 463 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 2277
imp 4209 4250
imp 4168 4251
all 4252
all 4253
all 4254
= 2158 3133
imp 4256 89
all 4257
imp 4258 89
+ 3138 674
= 17 4260
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
imp 4259 4265
imp 4266 89
imp 4267 89
imp 3130 4268
imp 4269 89
imp 4270 89
imp 480 4271
imp 4272 89
imp 4273 89
imp 463 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
+ 2189 2938
= 482 4283
imp 4284 89
all 4285
imp 4286 89
imp 4287 521
all 4288
all 4289
all 4290
+ 622 2527
s 4292
* 4293 5
s 4294
= 333 4295
imp 4296 89
all 4297
imp 4298 89
* 1 4295
+ 4300 142
= 17 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
imp 4299 4306
imp 4307 89
imp 4308 89
imp 4291 4309
imp 4310 89
imp 4311 89
imp 480 4312
imp 4313 89
imp 4314 89
imp 463 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4323 2277
imp 2227 4324
imp 4282 4325
all 4326
all 4327
all 4328
all 4329
* 17 622
+ 674 4331
spec 2285 622 2475
spec 4330 4332 4333
spec 4255 288 4334
spec 4141 1 4335
spec 4018 5 4336
spec 3896 127 4337
mp 3773 4338 2475
mp 3674 4339 2475
= 1599 3582
imp 4341 89
all 4342
imp 4343 89
+ 3587 288
= 17 4345
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
imp 4344 4350
imp 4351 89
imp 4352 89
imp 3580 4353
imp 4354 89
imp 4355 89
imp 480 4356
imp 4357 89
imp 4358 89
imp 463 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
+ 674 1222
+ 4332 622
* 354 762
+ 622 4370
= 4371 1
+ 674 622
+ 4331 4373
* 127 762
+ 622 4375
+ 4376 762
= 1 4377
= 4377 1
+ 4331 674
+ 4380 622
+ 4375 622
+ 4382 1
+ 622 1
+ 4375 4384
= 4383 4385
+ 2298 5
+ 4387 1
+ 2298 8
= 4388 4389
all 4390
spec 23 4331 2475
spec 4391 674 4392
spec 4386 622 4393
+ 1 762
= 4377 4395
+ 1 622
= 4384 4397
spec 15 674 2475
spec 4398 4331 4399
refl 4369
law 4401
subst 4396 4332 4380 4400 4402
subst 4379 4381 4374 4394 4403
subst 4378 4369 4374 4404 4402
+ 4331 622
+ 674 4406
+ 4375 1
+ 622 4408
= 4409 4385
+ 762 8
+ 762 1
+ 5 4412
= 4411 4413
all 4414
spec 34 674 2475
spec 4415 4331 4416
spec 4410 622 4417
= 4371 4384
= 4370 1
+ 51 17
* 4421 622
+ 51 127
* 4423 762
= 4424 1
+ 622 4331
= 4412 4395
spec 15 622 2475
spec 4427 4331 4428
* 51 622
+ 4430 4331
* 51 762
+ 4432 4375
+ 1 4375
= 4433 4434
spec 56 622 2475
refl 4431
law 4437
subst 4435 4430 622 4436 4438
* 4423 1
+ 55 950
= 4440 4441
+ 51 5
* 4443 1
+ 55 59
= 4444 4445
all 4446
spec 80 51 2475
spec 4447 17 4448
spec 4442 622 4449
subst 4425 4431 4426 4439 4450
subst 4425 4426 4406 4429 4451
* 1 762
= 4370 4453
= 354 1
+ 17 51
+ 1 127
= 128 4457
spec 15 17 2475
spec 4458 51 4459
+ 127 51
= 1 4461
= 4461 1
+ 17 0
s 4464
+ 127 0
s 4466
= 4467 208
add0 17
law 4469
refl 4465
law 4471
subst 4468 4464 17 4470 4472
addS 17 0
law 4474
subst 4463 4465 183 4473 4475
refl 4456
law 4477
subst 4462 4456 183 4476 4478
subst 4455 4456 4421 4460 4479
refl 1222
law 4481
subst 4454 183 4421 4480 4482
subst 4420 4422 4406 4452 4483
refl 4368
law 4485
subst 4419 1222 4406 4484 4486
subst 4372 4407 4374 4418 4487
subst 4372 4374 4369 4405 4488
subst 4367 4368 4369 4489 2475
mp 3746 4340 4490
= 526 3815
imp 4492 89
all 4493
imp 4494 89
+ 3820 127
= 17 4496
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
imp 4495 4501
imp 4502 89
imp 4503 89
imp 3810 4504
imp 4505 89
imp 4506 89
imp 480 4507
imp 4508 89
imp 4509 89
imp 463 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
= 1473 5
imp 4519 89
all 4520
imp 4521 89
imp 275 2027
imp 2392 4523
all 4524
imp 4525 89
imp 4522 4526
imp 4527 89
imp 4528 89
imp 2384 4529
imp 4530 89
imp 4518 4531
spec 4532 1 2475
mp 3674 4533 2475
mp 3705 4491 4534
mp 3692 2475 4535
intro 4536
gen 4537
mp 3676 3679 4538
intro 4539
dne 4540
intro 4541
gen 4542
intro 4543
gen 4544
mp 3390 3631 4545
intro 4546
intro 4547
intro 4548
gen 4549
gen 4550
gen 4551
gen 4552
gen 4553
mp 2350 3343 4554
intro 4555
= 142 0
imp 4557 89
= 288 208
imp 4559 89
all 4560
spec 213 142 2475
mp 4558 4562 2475
= 70 288
imp 4564 89
all 4565
imp 4566 89
imp 2027 301
all 4568
imp 4569 89
imp 287 4570
imp 4571 89
imp 4572 89
imp 4567 4573
imp 4574 89
spec 1413 1 2475
= 950 674
imp 4577 89
all 4578
imp 4579 89
imp 2354 2028
all 4581
imp 4582 89
imp 2023 4583
imp 4584 89
imp 4585 89
imp 4580 4586
imp 4587 89
= 482 3013
imp 4589 89
all 4590
imp 4591 89
imp 4592 521
all 4593
all 4594
all 4595
s 2695
* 4597 5
s 4598
= 526 4599
imp 4600 89
all 4601
imp 4602 89
* 1 4599
+ 4604 127
= 17 4605
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
imp 4603 4610
imp 4611 89
imp 4612 89
imp 4596 4613
imp 4614 89
imp 4615 89
imp 480 4616
imp 4617 89
imp 4618 89
imp 463 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
spec 1413 623 2475
= 1506 622
imp 4631 89
all 4632
imp 4633 89
imp 2392 2372
all 4635
imp 4636 89
imp 2371 4637
imp 4638 89
imp 4639 89
imp 4634 4640
imp 4641 89
imp 2392 292
imp 2027 4643
all 4644
imp 4645 89
imp 4634 4646
imp 4647 89
imp 4648 89
imp 2371 4649
imp 4650 89
imp 2425 275
imp 2354 4652
all 4653
imp 4654 89
imp 2392 4655
imp 4656 89
imp 4657 89
imp 2027 4658
imp 4659 89
imp 2425 2402
all 4661
imp 4662 89
imp 2027 4663
imp 4664 89
imp 4665 89
imp 2392 4666
imp 4667 89
imp 4660 4668
imp 300 2435
all 4670
imp 4671 89
imp 2354 4672
imp 4673 89
imp 4674 89
imp 275 4675
imp 4676 89
imp 3892 4677
all 4678
spec 1434 142 2475
spec 4679 674 4680
spec 4669 127 4681
* 674 5
= 1506 4683
imp 4684 89
all 4685
imp 4686 89
* 622 17
= 59 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 4643
all 4693
imp 4694 89
imp 4634 4695
imp 4696 89
imp 4697 89
imp 4687 4698
imp 4699 89
* 762 5
+ 4688 4701
* 762 1
+ 674 4703
= 4702 4704
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
* 762 127
* 665 5
+ 4712 4713
* 665 1
+ 622 4715
= 4714 4716
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
= 59 4712
imp 4724 89
all 4725
imp 4726 89
imp 4727 4652
all 4728
imp 4729 89
imp 2392 4730
imp 4731 89
imp 4732 89
imp 4692 4733
imp 4734 89
imp 4735 4660
imp 4723 4736
* 665 142
* 2189 5
+ 4738 4739
* 2189 1
+ 127 4741
= 4740 4742
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
= 59 4738
imp 4750 89
all 4751
imp 4752 89
imp 2454 275
imp 4753 4754
all 4755
imp 4756 89
imp 2425 4757
imp 4758 89
imp 4759 89
imp 4727 4760
imp 4761 89
imp 300 4754
all 4763
imp 4764 89
imp 2425 4765
imp 4766 89
imp 4767 89
imp 275 4768
imp 4769 89
imp 4762 4770
imp 4749 4771
all 4772
* 1702 5
+ 142 4774
* 1702 1
+ 127 4776
= 4775 4777
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 2989 275
imp 296 4785
all 4786
imp 4787 89
imp 2454 4788
imp 4789 89
imp 4790 89
imp 300 4791
imp 4792 89
imp 300 4785
all 4794
imp 4795 89
imp 2454 4796
imp 4797 89
imp 4798 89
imp 275 4799
imp 4800 89
imp 4793 4801
imp 4784 4802
all 4803
all 4804
spec 1562 674 2475
spec 4805 1473 4806
spec 4773 142 4807
spec 4737 127 4808
+ 4683 4688
* 622 1
+ 288 4811
= 4810 4812
imp 4813 89
all 4814
imp 4815 89
spec 4709 5 2475
+ 1473 4683
* 674 0
+ 142 4819
= 4818 4820
spec 4814 0 2475
* 622 0
+ 1 4823
= 4810 4824
* 1 288
+ 4683 4826
= 1 288
+ 2482 762
s 4829
= 482 4830
imp 4831 89
all 4832
imp 4833 89
imp 4834 521
all 4835
all 4836
all 4837
+ 4738 4375
s 4839
+ 4840 1
+ 1702 288
s 4842
s 4843
* 4844 5
s 4845
= 4841 4846
imp 4847 89
all 4848
imp 4849 89
* 1 4846
+ 4851 4839
= 17 4852
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
imp 4850 4857
imp 4858 89
imp 4859 89
imp 4838 4860
imp 4861 89
imp 4862 89
imp 480 4863
imp 4864 89
imp 4865 89
imp 463 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
= 2493 4846
imp 4875 89
all 4876
imp 4877 89
+ 4851 622
= 17 4879
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
imp 4878 4884
imp 4885 89
imp 4886 89
imp 4838 4887
imp 4888 89
imp 4889 89
imp 480 4890
imp 4891 89
imp 4892 89
imp 463 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
+ 2527 665
s 4902
= 482 4903
imp 4904 89
all 4905
imp 4906 89
imp 4907 521
all 4908
all 4909
all 4910
+ 2287 674
s 4912
s 4913
* 4914 5
s 4915
= 2694 4916
imp 4917 89
all 4918
imp 4919 89
* 1 4916
+ 4921 762
= 17 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 4920 4927
imp 4928 89
imp 4929 89
imp 4911 4930
imp 4931 89
imp 4932 89
imp 480 4933
imp 4934 89
imp 4935 89
imp 463 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
= 526 4916
imp 4945 89
all 4946
imp 4947 89
+ 4921 127
= 17 4949
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
imp 4948 4954
imp 4955 89
imp 4956 89
imp 4911 4957
imp 4958 89
imp 4959 89
imp 480 4960
imp 4961 89
imp 4962 89
imp 463 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
= 288 1
imp 4971 4972
imp 4944 4973
+ 2581 2189
s 4975
= 482 4976
imp 4977 89
all 4978
imp 4979 89
imp 4980 521
all 4981
all 4982
all 4983
+ 2481 622
s 4985
s 4986
* 4987 5
s 4988
= 333 4989
imp 4990 89
all 4991
imp 4992 89
* 1 4989
+ 4994 142
= 17 4995
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
imp 4993 5000
imp 5001 89
imp 5002 89
imp 4984 5003
imp 5004 89
imp 5005 89
imp 480 5006
imp 5007 89
imp 5008 89
imp 463 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
= 526 4989
imp 5018 89
all 5019
imp 5020 89
+ 4994 127
= 17 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5021 5027
imp 5028 89
imp 5029 89
imp 4984 5030
imp 5031 89
imp 5032 89
imp 480 5033
imp 5034 89
imp 5035 89
imp 463 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 119
imp 5017 5045
all 5046
+ 762 17
s 5048
spec 831 5049 2475
spec 5047 142 5050
spec 4974 4827 5051
= 2694 3582
imp 5053 89
all 5054
imp 5055 89
+ 3587 762
= 17 5057
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
imp 5056 5062
imp 5063 89
imp 5064 89
imp 3580 5065
imp 5066 89
imp 5067 89
imp 480 5068
imp 5069 89
imp 5070 89
imp 463 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
+ 1 665
+ 665 127
s 5081
= 5080 5082
= 1 762
refl 622
law 5085
subst 5084 622 183 2475 5086
+ 354 665
= 5088 1
+ 17 762
+ 51 5090
= 1 5082
= 5082 1
+ 5090 51
+ 127 665
+ 5095 51
= 5096 1
+ 51 762
+ 17 5098
+ 127 246
+ 51 128
= 5100 5101
+ 142 8
+ 5 143
= 5103 5104
all 5105
spec 34 17 2475
spec 5106 51 5107
spec 5102 762 5108
+ 762 51
+ 17 5110
+ 665 51
+ 127 5112
= 5113 128
+ 665 1
= 5115 5080
spec 15 762 2475
spec 5116 51 5117
refl 5111
law 5119
subst 5114 5110 5098 5118 5120
+ 5095 1
+ 127 5115
= 5122 5123
+ 142 5
+ 5125 1
= 5126 5103
all 5127
spec 23 17 2475
spec 5128 762 5129
spec 5124 51 5130
subst 5097 5111 5099 5121 5131
subst 5097 5099 5091 5109 5132
s 5090
= 1 5096
+ 5090 0
s 5136
+ 5095 0
s 5138
= 5139 208
add0 5090
law 5141
refl 5137
law 5143
subst 5140 5136 5090 5142 5144
addS 5090 0
law 5146
subst 5097 5137 5134 5145 5147
refl 5094
law 5149
subst 5135 5094 5134 5148 5150
= 5082 208
spec 5116 17 5117
refl 5049
law 5154
subst 5152 5048 5090 5153 5155
subst 5093 5134 5094 5151 5156
subst 5093 5094 5091 5133 5157
subst 5092 5049 5091 5158 5155
+ 4421 762
+ 4423 1
= 5161 5101
+ 4443 1
+ 51 8
= 5163 5164
all 5165
spec 23 51 2475
spec 5166 17 5167
spec 5162 762 5168
= 5088 5080
+ 183 762
refl 5171
law 5172
subst 5170 183 4421 4480 5173
subst 5089 5160 5091 5169 5174
subst 5089 5091 5049 5159 5175
subst 5083 183 622 5087 5176
subst 5079 2237 5049 5177 2475
mp 4901 5052 5178
s 4830
= 482 5180
imp 5181 89
all 5182
imp 5183 89
imp 5184 521
all 5185
all 5186
all 5187
* 665 762
+ 142 762
* 127 5190
+ 5189 5191
s 5192
+ 5193 1
s 4844
* 5195 5
s 5196
= 5194 5197
imp 5198 89
all 5199
imp 5200 89
* 1 5197
+ 5202 5192
= 17 5203
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
imp 5201 5208
imp 5209 89
imp 5210 89
imp 5188 5211
imp 5212 89
imp 5213 89
imp 480 5214
imp 5215 89
imp 5216 89
imp 463 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
imp 4874 5226
= 2694 843
imp 5228 89
all 5229
imp 5230 89
+ 848 762
= 17 5232
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
imp 5231 5237
imp 5238 89
imp 5239 89
imp 840 5240
imp 5241 89
imp 5242 89
imp 480 5243
imp 5244 89
imp 5245 89
imp 463 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
* 2189 288
+ 5255 1909
s 5256
+ 5257 1
= 5258 4916
imp 5259 89
all 5260
imp 5261 89
+ 4921 5256
= 17 5263
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
imp 5262 5268
imp 5269 89
imp 5270 89
imp 4911 5271
imp 5272 89
imp 5273 89
imp 480 5274
imp 5275 89
imp 5276 89
imp 463 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
s 4903
= 482 5286
imp 5287 89
all 5288
imp 5289 89
imp 5290 521
all 5291
all 5292
all 5293
* 2189 127
+ 288 127
* 142 5296
+ 5295 5297
s 5298
+ 5299 1
s 4914
* 5301 5
s 5302
= 5300 5303
imp 5304 89
all 5305
imp 5306 89
* 1 5303
+ 5308 5298
= 17 5309
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
imp 5307 5314
imp 5315 89
imp 5316 89
imp 5294 5317
imp 5318 89
imp 5319 89
imp 480 5320
imp 5321 89
imp 5322 89
imp 463 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 5285 5332
imp 5333 89
imp 745 5334
imp 1626 5335
= 333 2199
imp 5337 89
all 5338
imp 5339 89
+ 2204 142
= 17 5341
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 5340 5346
imp 5347 89
imp 5348 89
imp 2197 5349
imp 5350 89
imp 5351 89
imp 480 5352
imp 5353 89
imp 5354 89
imp 463 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
= 482 2655
imp 5364 89
all 5365
imp 5366 89
imp 5367 521
all 5368
all 5369
all 5370
* 624 5
s 5372
= 526 5373
imp 5374 89
all 5375
imp 5376 89
* 1 5373
+ 5378 127
= 17 5379
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
imp 5377 5384
imp 5385 89
imp 5386 89
imp 5371 5387
imp 5388 89
imp 5389 89
imp 480 5390
imp 5391 89
imp 5392 89
imp 463 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
* 1702 142
* 288 127
+ 5402 5403
s 5404
+ 5405 1
= 5406 4989
imp 5407 89
all 5408
imp 5409 89
+ 4994 5404
= 17 5411
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
imp 5410 5416
imp 5417 89
imp 5418 89
imp 4984 5419
imp 5420 89
imp 5421 89
imp 480 5422
imp 5423 89
imp 5424 89
imp 463 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
s 4976
= 482 5434
imp 5435 89
all 5436
imp 5437 89
imp 5438 521
all 5439
all 5440
all 5441
* 1702 127
* 288 1564
+ 5443 5444
s 5445
+ 5446 1
s 4987
* 5448 5
s 5449
= 5447 5450
imp 5451 89
all 5452
imp 5453 89
* 1 5450
+ 5455 5445
= 17 5456
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 5454 5461
imp 5462 89
imp 5463 89
imp 5442 5464
imp 5465 89
imp 5466 89
imp 480 5467
imp 5468 89
imp 5469 89
imp 463 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
imp 5433 5479
imp 5480 89
imp 5401 5481
imp 5363 5482
all 5483
+ 2801 762
s 5485
= 482 5486
imp 5487 89
all 5488
imp 5489 89
imp 5490 521
all 5491
all 5492
all 5493
* 2287 142
+ 5495 1714
s 5496
+ 5497 1
+ 2482 288
s 5499
s 5500
* 5501 5
s 5502
= 5498 5503
imp 5504 89
all 5505
imp 5506 89
* 1 5503
+ 5508 5496
= 17 5509
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
imp 5507 5514
imp 5515 89
imp 5516 89
imp 5494 5517
imp 5518 89
imp 5519 89
imp 480 5520
imp 5521 89
imp 5522 89
imp 463 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
s 5486
= 482 5532
imp 5533 89
all 5534
imp 5535 89
imp 5536 521
all 5537
all 5538
all 5539
* 2287 127
+ 5541 1761
s 5542
+ 5543 1
s 5501
* 5545 5
s 5546
= 5544 5547
imp 5548 89
all 5549
imp 5550 89
* 1 5547
+ 5552 5542
= 17 5553
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 5551 5558
imp 5559 89
imp 5560 89
imp 5540 5561
imp 5562 89
imp 5563 89
imp 480 5564
imp 5565 89
imp 5566 89
imp 463 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 5531 5576
imp 5577 89
imp 898 5578
imp 800 5579
all 5580
all 5581
= 482 3131
imp 5583 89
all 5584
imp 5585 89
imp 5586 521
all 5587
all 5588
all 5589
s 2735
* 5591 5
s 5592
= 526 5593
imp 5594 89
all 5595
imp 5596 89
* 1 5593
+ 5598 127
= 17 5599
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
imp 5597 5604
imp 5605 89
imp 5606 89
imp 5590 5607
imp 5608 89
imp 5609 89
imp 480 5610
imp 5611 89
imp 5612 89
imp 463 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
+ 2938 762
s 5622
= 482 5623
imp 5624 89
all 5625
imp 5626 89
imp 5627 521
all 5628
all 5629
all 5630
* 2481 142
+ 5632 1714
s 5633
+ 5634 1
+ 2527 288
s 5636
s 5637
* 5638 5
s 5639
= 5635 5640
imp 5641 89
all 5642
imp 5643 89
* 1 5640
+ 5645 5633
= 17 5646
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
imp 5644 5651
imp 5652 89
imp 5653 89
imp 5631 5654
imp 5655 89
imp 5656 89
imp 480 5657
imp 5658 89
imp 5659 89
imp 463 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
s 5623
= 482 5669
imp 5670 89
all 5671
imp 5672 89
imp 5673 521
all 5674
all 5675
all 5676
* 2481 127
+ 5678 1761
s 5679
+ 5680 1
s 5638
* 5682 5
s 5683
= 5681 5684
imp 5685 89
all 5686
imp 5687 89
* 1 5684
+ 5689 5679
= 17 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5688 5695
imp 5696 89
imp 5697 89
imp 5677 5698
imp 5699 89
imp 5700 89
imp 480 5701
imp 5702 89
imp 5703 89
imp 463 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 5668 5713
imp 5714 89
imp 898 5715
imp 800 5716
all 5717
all 5718
all 5719
imp 5621 5720
imp 3923 5721
s 2581
= 482 5723
imp 5724 89
all 5725
imp 5726 89
imp 5727 521
all 5728
all 5729
all 5730
s 2872
* 5732 5
s 5733
= 526 5734
imp 5735 89
all 5736
imp 5737 89
* 1 5734
+ 5739 127
= 17 5740
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
imp 5738 5745
imp 5746 89
imp 5747 89
imp 5731 5748
imp 5749 89
imp 5750 89
imp 480 5751
imp 5752 89
imp 5753 89
imp 463 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
+ 3071 762
s 5763
= 482 5764
imp 5765 89
all 5766
imp 5767 89
imp 5768 521
all 5769
all 5770
all 5771
+ 2581 288
s 5773
s 5774
* 5775 5
s 5776
= 1717 5777
imp 5778 89
all 5779
imp 5780 89
* 1 5777
+ 5782 1715
= 17 5783
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
imp 5781 5788
imp 5789 89
imp 5790 89
imp 5772 5791
imp 5792 89
imp 5793 89
imp 480 5794
imp 5795 89
imp 5796 89
imp 463 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
s 5764
= 482 5806
imp 5807 89
all 5808
imp 5809 89
imp 5810 521
all 5811
all 5812
all 5813
s 5775
* 5815 5
s 5816
= 1764 5817
imp 5818 89
all 5819
imp 5820 89
* 1 5817
+ 5822 1762
= 17 5823
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
imp 5821 5828
imp 5829 89
imp 5830 89
imp 5814 5831
imp 5832 89
imp 5833 89
imp 480 5834
imp 5835 89
imp 5836 89
imp 463 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
imp 5805 5846
imp 5847 89
imp 898 5848
imp 800 5849
all 5850
all 5851
all 5852
imp 5762 5853
imp 3070 5854
all 5855
spec 1807 762 2475
spec 5856 674 5857
spec 5722 1 5858
mp 3800 5859 2475
mp 4627 5860 2475
spec 5582 17 5861
spec 5484 5 5862
spec 5336 288 5863
mp 800 5864 2475
= 2734 3582
imp 5866 89
all 5867
imp 5868 89
+ 3587 665
= 17 5870
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
imp 5869 5875
imp 5876 89
imp 5877 89
imp 3580 5878
imp 5879 89
imp 5880 89
imp 480 5881
imp 5882 89
imp 5883 89
imp 463 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
subst 5892 622 183 2475 2475
mp 5254 5865 5893
mp 4874 2475 2475
intro 5895
intro 5896
mp 5227 5894 5897
intro 5898
dne 5899
mp 4874 5179 5900
refl 142
law 5902
subst 4828 142 4827 5901 5903
= 4810 1
+ 4826 3677
+ 4827 4819
+ 4688 3677
+ 5908 4823
= 1 5909
= 5909 1
+ 5906 0
add0 5906
law 5913
+ 5906 4819
+ 3677 4331
+ 5916 4823
+ 5916 1
= 5917 5918
mul0 674
law 5920
refl 5915
law 5922
subst 5919 4819 0 5921 5923
= 5909 4824
= 5908 1
+ 3677 4826
+ 4331 1
+ 1 4331
= 5928 5929
spec 15 3677 2475
spec 5930 4826 5931
+ 1 3677
= 5908 5933
* 1 622
= 4811 5935
spec 66 674 2475
spec 5936 5 5937
refl 4827
law 5939
subst 5934 4683 3677 5938 5940
subst 5926 5927 5906 5932 5941
refl 5907
law 5943
subst 5925 4827 5906 5942 5944
subst 5911 5915 5912 5924 5945
subst 5911 5912 5906 5914 5946
subst 5910 5907 5906 5947 5944
+ 4826 4683
+ 3677 4688
+ 3677 1
= 5950 5951
refl 5949
law 5953
subst 5952 4683 3677 5938 5954
+ 1 4688
= 4810 5956
* 674 1
* 1 674
= 5958 5959
spec 66 288 2475
spec 5960 1 5961
refl 4818
law 5963
subst 5957 1473 4826 5962 5964
subst 5905 5949 5906 5955 5965
subst 5905 5906 5907 5948 5966
subst 4825 4827 142 5904 5967
mp 4821 4822 5968
intro 5969
mp 4816 4817 5970
intro 5971
mp 4711 4809 5972
imp 4692 292
imp 2392 5974
all 5975
imp 5976 89
imp 4687 5977
imp 5978 89
imp 5979 89
imp 4634 5980
imp 5981 89
imp 4727 275
imp 2425 5983
all 5984
imp 5985 89
imp 4692 5986
imp 5987 89
imp 5988 89
imp 2392 5989
imp 5990 89
imp 5991 4735
imp 4135 4770
all 5993
spec 1434 674 2475
spec 5994 1473 5995
spec 5992 127 5996
imp 2354 292
imp 2392 5998
all 5999
imp 6000 89
imp 2367 6001
imp 6002 89
imp 6003 89
imp 4634 6004
imp 6005 89
imp 2392 2063
all 6007
imp 2425 2086
all 6009
imp 2443 5991
imp 6010 6011
imp 2454 2086
all 6013
imp 2454 4652
all 6015
imp 6016 89
imp 2392 6017
imp 6018 89
imp 6019 89
imp 2425 6020
imp 6021 89
* 762 17
= 59 6023
imp 6024 89
all 6025
imp 6026 89
* 665 127
= 59 6028
imp 6029 89
all 6030
imp 6031 89
imp 6032 275
imp 2454 6033
all 6034
imp 6035 89
imp 6027 6036
imp 6037 89
imp 6038 89
imp 2425 6039
imp 6040 89
imp 6022 6041
imp 6014 6042
all 6043
imp 2989 2086
all 6045
imp 2989 310
all 6047
imp 6048 89
imp 300 6049
imp 6050 89
imp 6051 89
imp 2454 6052
imp 6053 89
imp 2989 2115
all 6055
imp 6056 89
imp 2092 6057
imp 6058 89
imp 6059 89
imp 2454 6060
imp 6061 89
imp 6054 6062
imp 6046 6063
all 6064
all 6065
spec 2128 674 2475
spec 6066 288 6067
spec 6044 1 6068
spec 6012 127 6069
imp 2425 2063
all 6071
imp 5621 6072
imp 3923 6073
imp 5762 2065
imp 3070 6075
all 6076
spec 2148 762 2475
spec 6077 674 6078
spec 6074 1 6079
mp 3800 6080 2475
mp 4627 6081 2475
mp 6008 6070 6082
mp 6006 6083 2475
mp 5982 5997 6084
mp 4700 5973 6085
mp 4651 4682 6086
mp 4642 2475 6087
intro 6088
gen 6089
mp 4629 4630 6090
intro 6091
dne 6092
mp 4588 2475 6093
intro 6094
gen 6095
mp 1412 4576 6096
intro 6097
dne 6098
mp 4575 2475 6099
intro 6100
gen 6101
mp 4561 4563 6102
intro 6103
dne 6104
mp 2276 2475 6105
intro 6106
imp 296 2355
all 6108
imp 6109 89
imp 292 6110
imp 6111 89
imp 6112 89
imp 300 6113
imp 6114 89
imp 2027 310
all 6116
imp 6117 89
imp 300 6118
imp 6119 89
imp 6120 89
imp 292 6121
imp 6122 89
imp 6115 6123
imp 2276 1557
all 6125
spec 1434 5 2475
spec 6126 127 6127
spec 6124 1 6128
+ 288 4683
+ 142 5958
= 6130 6131
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 292 2355
all 6139
imp 6140 89
imp 292 6141
imp 6142 89
imp 6143 89
imp 296 6144
imp 6145 89
imp 6146 6115
imp 6138 6147
* 622 5
+ 674 6149
+ 127 4811
= 6150 6151
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 2027 2402
all 6159
imp 6160 89
imp 2027 6161
imp 6162 89
imp 6163 89
imp 292 6164
imp 6165 89
imp 300 2402
all 6167
imp 6168 89
imp 2027 6169
imp 6170 89
imp 6171 89
imp 275 6172
imp 6173 89
imp 6166 6174
imp 6158 6175
all 6176
+ 142 4701
+ 127 4703
= 6178 6179
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 296 2435
all 6187
imp 6188 89
imp 2354 6189
imp 6190 89
imp 6191 89
imp 300 6192
imp 6193 89
imp 6194 4677
imp 6186 6195
all 6196
all 6197
spec 1562 127 2475
spec 6198 17 6199
spec 6177 5 6200
spec 6148 1 6201
* 142 51
+ 127 6203
= 6204 1507
imp 6205 89
all 6206
imp 6207 89
spec 1479 51 2475
* 127 51
+ 17 6210
* 127 0
+ 5 6212
= 6211 6213
spec 6206 0 2475
+ 1 6203
* 142 0
+ 17 6217
= 6216 6218
= 1599 450
imp 6220 89
all 6221
imp 6222 89
+ 455 288
= 17 6224
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
imp 6223 6229
imp 6230 89
imp 6231 89
imp 525 6232
imp 6233 89
imp 6234 89
imp 480 6235
imp 6236 89
imp 6237 89
imp 463 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
spec 554 17 2475
= 2158 3582
imp 6248 89
all 6249
imp 6250 89
+ 3587 674
= 17 6252
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
imp 6251 6257
imp 6258 89
imp 6259 89
imp 3580 6260
imp 6261 89
imp 6262 89
imp 480 6263
imp 6264 89
imp 6265 89
imp 463 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
subst 6274 142 0 2475 2475
mp 6246 6247 6275
refl 17
law 6277
subst 1834 17 0 6276 6278
+ 0 6203
+ 1 6217
= 6280 6281
= 333 2160
imp 6283 89
all 6284
imp 6285 89
+ 2165 142
= 17 6287
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
imp 6286 6292
imp 6293 89
imp 6294 89
imp 2157 6295
imp 6296 89
imp 6297 89
imp 480 6298
imp 6299 89
imp 6300 89
imp 463 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
= 1599 3510
imp 6310 89
all 6311
imp 6312 89
+ 3515 288
= 17 6314
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
imp 6313 6319
imp 6320 89
imp 6321 89
imp 3508 6322
imp 6323 89
imp 6324 89
imp 480 6325
imp 6326 89
imp 6327 89
imp 463 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 3565 1925
imp 6336 6337
= 526 2657
imp 6339 89
all 6340
imp 6341 89
+ 2662 127
= 17 6343
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
imp 6342 6348
imp 6349 89
imp 6350 89
imp 2654 6351
imp 6352 89
imp 6353 89
imp 480 6354
imp 6355 89
imp 6356 89
imp 463 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
all 6363
imp 6364 89
imp 6365 119
imp 2685 6366
all 6367
spec 831 288 2475
spec 6368 5 6369
spec 6338 127 6370
+ 142 288
+ 1 674
= 6373 674
subst 4828 142 0 2475 5903
spec 3 288 2475
subst 6374 0 142 6375 6376
subst 4367 6372 288 6377 2475
mp 6309 6371 6378
mp 2188 6379 2475
refl 5
law 6381
subst 1854 5 127 6380 6382
= 6280 1
+ 127 6212
+ 142 6217
= 1 6386
= 6386 1
add0 127
law 6389
= 6386 143
mul0 127
law 6392
refl 6385
law 6394
subst 6391 6212 0 6393 6395
subst 6388 4466 127 6390 6396
subst 6387 6385 127 6397 6395
+ 0 127
spec 3 127 2475
= 6280 2
spec 53 127 2475
+ 0 6210
refl 6403
law 6404
subst 6401 6210 127 6402 6405
subst 6384 6399 127 6400 6406
subst 6384 127 6385 6398 6407
subst 6282 127 5 6383 6408
subst 6219 0 17 6279 6409
mp 6214 6215 6410
intro 6411
mp 6208 6209 6412
intro 6413
mp 1481 6202 6414
imp 2027 1541
all 6416
imp 6417 89
imp 296 6418
imp 6419 89
imp 6420 89
imp 292 6421
imp 6422 89
imp 6423 6146
imp 2646 6174
all 6425
spec 1434 127 2475
spec 6426 17 6427
spec 6424 1 6428
mp 318 6429 2475
mp 1549 6415 6430
mp 1557 6129 6431
mp 2276 2475 6432
intro 6433
mp 4558 6107 6434
intro 6435
dne 6436
intro 6437
intro 6438
intro 6439
intro 6440
gen 6441
gen 6442
gen 6443
gen 6444
gen 6445
gen 6446
mp 2286 4556 6447
intro 6448
= 526 1346
imp 6450 89
all 6451
imp 6452 89
+ 1351 127
= 17 6454
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
imp 6453 6459
imp 6460 89
imp 6461 89
imp 1340 6462
imp 6463 89
imp 6464 89
imp 480 6465
imp 6466 89
imp 6467 89
imp 463 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 6476 2065
imp 871 6477
all 6478
all 6479
imp 2148 6480
all 6481
= 333 450
imp 6483 89
all 6484
imp 6485 89
+ 455 142
= 17 6487
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
imp 6486 6492
imp 6493 89
imp 6494 89
imp 525 6495
imp 6496 89
imp 6497 89
imp 480 6498
imp 6499 89
imp 6500 89
imp 463 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 590 2065
imp 6509 6510
all 6511
all 6512
ind 2148
= 1 5
spec 592 1 2475
mp 590 6516 2475
refl 1
law 6518
subst 6515 1 51 6517 6519
spec 2130 1 2475
mp 2073 6521 2475
intro 6522
intro 6523
gen 6524
subst 2103 51 1 6520 6525
intro 6526
intro 6527
gen 6528
gen 6529
mp 6513 6514 6530
= 526 677
imp 6532 89
all 6533
imp 6534 89
+ 682 127
= 17 6536
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
imp 6535 6541
imp 6542 89
imp 6543 89
imp 673 6544
imp 6545 89
imp 6546 89
imp 480 6547
imp 6548 89
imp 6549 89
imp 463 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
all 6559
spec 1413 17 2475
imp 296 2086
all 6562
imp 2103 2139
spec 2133 5 2475
spec 6564 17 6565
imp 292 591
imp 300 6567
all 6568
imp 275 6567
all 6570
imp 6569 6571
imp 1490 6572
+ 127 4683
+ 17 5958
= 6574 6575
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
imp 2027 591
imp 300 6583
all 6584
imp 275 6583
all 6586
imp 6585 6587
imp 6582 6588
all 6589
spec 2143 17 2475
spec 6590 1 6591
spec 6573 5 6592
+ 5 6210
+ 17 950
= 6594 6595
imp 6596 89
all 6597
imp 6598 89
spec 1521 51 2475
* 17 51
+ 1 6601
* 17 0
+ 5 6603
= 6602 6604
spec 6597 0 2475
= 6594 1
+ 5 127
= 6608 1
+ 17 6212
= 1 6610
= 6610 1
+ 5 0
add0 5
law 6614
= 6610 25
mul0 17
law 6617
refl 6604
law 6619
subst 6616 6603 0 6618 6620
subst 6612 6613 5 6615 6621
subst 6611 6604 5 6622 6620
= 333 1665
imp 6624 89
all 6625
imp 6626 89
+ 1670 142
= 17 6628
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
imp 6627 6633
imp 6634 89
imp 6635 89
imp 1662 6636
imp 6637 89
imp 6638 89
imp 480 6639
imp 6640 89
imp 6641 89
imp 463 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
= 1599 717
imp 6651 89
all 6652
imp 6653 89
+ 722 288
= 17 6655
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
imp 6654 6660
imp 6661 89
imp 6662 89
imp 714 6663
imp 6664 89
imp 6665 89
imp 480 6666
imp 6667 89
imp 6668 89
imp 463 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
= 2158 5373
imp 6678 89
all 6679
imp 6680 89
+ 5378 674
= 17 6682
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
imp 6681 6687
imp 6688 89
imp 6689 89
imp 5371 6690
imp 6691 89
imp 6692 89
imp 480 6693
imp 6694 89
imp 6695 89
imp 463 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
s 2655
= 482 6705
imp 6706 89
all 6707
imp 6708 89
imp 6709 521
all 6710
all 6711
all 6712
s 624
* 6714 5
s 6715
= 526 6716
imp 6717 89
all 6718
imp 6719 89
* 1 6716
+ 6721 127
= 17 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
imp 6720 6727
imp 6728 89
imp 6729 89
imp 6713 6730
imp 6731 89
imp 6732 89
imp 480 6733
imp 6734 89
imp 6735 89
imp 463 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
= 1 6608
imp 6744 6745
imp 6704 6746
imp 5363 6747
= 1599 2160
imp 6749 89
all 6750
imp 6751 89
+ 2165 288
= 17 6753
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
imp 6752 6758
imp 6759 89
imp 6760 89
imp 2157 6761
imp 6762 89
imp 6763 89
imp 480 6764
imp 6765 89
imp 6766 89
imp 463 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
= 482 2695
imp 6776 89
all 6777
imp 6778 89
imp 6779 521
all 6780
all 6781
all 6782
* 1332 5
s 6784
= 333 6785
imp 6786 89
all 6787
imp 6788 89
* 1 6785
+ 6790 142
= 17 6791
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
imp 6789 6796
imp 6797 89
imp 6798 89
imp 6783 6799
imp 6800 89
imp 6801 89
imp 480 6802
imp 6803 89
imp 6804 89
imp 463 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
= 482 4597
imp 6814 89
all 6815
imp 6816 89
imp 6817 521
all 6818
all 6819
all 6820
s 1332
* 6822 5
s 6823
= 526 6824
imp 6825 89
all 6826
imp 6827 89
* 1 6824
+ 6829 127
= 17 6830
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
imp 6828 6835
imp 6836 89
imp 6837 89
imp 6821 6838
imp 6839 89
imp 6840 89
imp 480 6841
imp 6842 89
imp 6843 89
imp 463 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
imp 6852 1694
imp 6813 6853
imp 6775 6854
all 6855
= 482 2735
imp 6857 89
all 6858
imp 6859 89
imp 6860 521
all 6861
all 6862
all 6863
* 1654 5
s 6865
= 333 6866
imp 6867 89
all 6868
imp 6869 89
* 1 6866
+ 6871 142
= 17 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
imp 6870 6877
imp 6878 89
imp 6879 89
imp 6864 6880
imp 6881 89
imp 6882 89
imp 480 6883
imp 6884 89
imp 6885 89
imp 463 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
= 482 5591
imp 6895 89
all 6896
imp 6897 89
imp 6898 521
all 6899
all 6900
all 6901
s 1654
* 6903 5
s 6904
= 526 6905
imp 6906 89
all 6907
imp 6908 89
* 1 6905
+ 6910 127
= 17 6911
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
imp 6909 6916
imp 6917 89
imp 6918 89
imp 6902 6919
imp 6920 89
imp 6921 89
imp 480 6922
imp 6923 89
imp 6924 89
imp 463 6925
imp 6926 89
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
imp 6933 1694
imp 6894 6934
imp 6336 6935
all 6936
all 6937
spec 1700 127 2475
spec 6938 1 6939
spec 6856 17 6940
spec 6748 5 6941
mp 6558 6942 2475
mp 6677 6943 2475
mp 6650 6944 2475
subst 1854 5 42 6945 6382
subst 6609 5 6604 6623 6946
= 6594 8
spec 53 17 2475
refl 6602
law 6950
subst 6948 6601 17 6949 6951
subst 6607 42 6604 6947 6952
mp 6605 6606 6953
intro 6954
mp 6599 6600 6955
intro 6956
mp 1523 6593 6957
imp 5401 2065
imp 5363 6959
= 526 6785
imp 6961 89
all 6962
imp 6963 89
+ 6790 127
= 17 6965
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
imp 6964 6970
imp 6971 89
imp 6972 89
imp 6783 6973
imp 6974 89
imp 6975 89
imp 480 6976
imp 6977 89
imp 6978 89
imp 463 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 6987 2065
imp 6309 6988
all 6989
spec 6990 1 2475
spec 6960 17 6991
mp 6558 6992 2475
mp 6677 6993 2475
mp 2139 6958 6994
mp 2137 6566 6995
mp 6563 2475 6996
intro 6997
gen 6998
mp 6560 6561 6999
intro 7000
dne 7001
intro 7002
intro 7003
gen 7004
gen 7005
intro 7006
gen 7007
mp 6482 6531 7008
mp 2149 6449 7009
intro 7010
imp 296 6567
spec 7012 1 2475
+ 142 69
+ 0 70
= 7014 7015
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
spec 1469 1 2475
spec 1468 17 7023
+ 127 69
= 7025 7015
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
+ 127 70
= 7014 7033
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
+ 288 163
= 7041 1950
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
+ 142 163
= 7049 6595
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
= 7041 6595
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
imp 7056 7063
imp 7048 7064
+ 674 1504
= 7066 1516
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
= 7066 1507
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
imp 1514 7080
imp 7073 7081
all 7082
spec 1502 1 2475
spec 1501 17 7084
spec 7083 5 7085
spec 7065 0 7086
+ 142 70
= 7025 7088
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7056 1957
spec 1526 1 2475
spec 1525 5 7097
spec 7096 17 7098
+ 142 1473
= 1482 7100
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
+ 142 4683
= 7108 6575
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 7115 7056
imp 4567 7116
+ 127 6149
+ 17 4811
= 7118 7119
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
imp 7126 1514
imp 4580 7127
all 7128
spec 1536 1 2475
spec 1535 127 7130
spec 7129 5 7131
spec 7117 17 7132
mp 296 7133 2475
= 6130 6575
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
+ 17 4683
+ 288 5958
= 7142 7143
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 7141 7150
+ 17 6149
= 7152 6151
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 7126 7159
all 7160
spec 1526 127 2475
spec 7161 17 7162
spec 7151 5 7163
mp 1481 7164 2475
mp 7107 7134 7165
mp 7095 7099 7166
mp 7040 7087 7167
spec 1539 1 2475
spec 1538 5 7169
mp 275 7170 2475
mp 7032 7168 7171
mp 7022 7024 7172
mp 300 7013 7173
mp 296 7174 2475
intro 7175
intro 7176
gen 7177
intro 7178
intro 7179
gen 7180
gen 7181
gen 7182
mp 2144 7011 7183
intro 7184
spec 6562 1 2475
mp 300 7186 2475
mp 275 7187 2475
intro 7188
intro 7189
gen 7190
intro 7191
gen 7192
gen 7193
mp 2134 7185 7194
intro 7195
spec 278 1 2475
spec 277 51 7197
mp 2073 7198 2475
spec 97 1 2475
mp 97 7199 7200
intro 7201
gen 7202
mp 2131 7196 7203
intro 7204
mp 296 2475 2475
intro 7206
intro 7207
mp 317 2475 7208
intro 7209
dne 7210
mp 296 2475 7211
= 70 1504
imp 7213 89
all 7214
imp 7215 89
imp 283 7216
spec 961 1 2475
spec 960 17 7218
spec 7217 5 7219
mp 315 2475 2475
intro 7221
intro 7222
mp 317 2475 7223
intro 7224
dne 7225
mp 300 2475 2475
intro 7227
intro 7228
mp 314 7226 7229
intro 7230
dne 7231
mp 300 7220 7232
mp 2092 2475 7233
imp 292 300
imp 2027 7235
all 7236
imp 7237 89
imp 283 7238
imp 7239 89
imp 7240 89
imp 4567 7241
mp 7240 2475 2475
intro 7243
intro 7244
mp 7242 2475 7245
intro 7246
dne 7247
mp 7237 2475 2475
intro 7249
intro 7250
mp 7239 7248 7251
intro 7252
dne 7253
spec 7236 1 7254
mp 292 7255 2475
imp 2114 296
imp 296 2114
imp 7258 89
imp 7257 7259
* 288 142
= 59 7261
imp 7262 89
all 7263
imp 7264 89
imp 7265 292
imp 292 7265
imp 7267 89
imp 7266 7268
imp 7269 89
imp 6571 7270
* 674 17
= 59 7272
imp 7273 89
all 7274
imp 7275 89
imp 7276 2027
imp 2027 7276
imp 7278 89
imp 7277 7279
imp 7280 89
imp 2088 7281
all 7282
spec 2100 127 2475
spec 7283 17 7284
spec 7271 1 7285
imp 2027 2135
all 7287
= 70 674
imp 7289 89
all 7290
imp 7291 89
imp 2354 2063
all 7293
imp 7294 2065
imp 7292 7295
spec 2107 1 2475
spec 2106 142 7297
spec 7296 17 7298
mp 292 7299 2475
mp 7288 7300 2475
mp 2139 7286 7301
mp 7257 2475 2475
intro 7303
intro 7304
mp 7260 7302 7305
intro 7306
dne 7307
mp 2114 7308 2475
mp 296 7256 7309
intro 7310
intro 7311
gen 7312
mp 2117 7234 7313
intro 7314
mp 2120 7212 7315
intro 7316
intro 7317
intro 7318
gen 7319
gen 7320
gen 7321
gen 7322
mp 2129 7205 7323
intro 7324
imp 4522 261
imp 4567 7326
spec 1999 1 2475
spec 1998 127 7328
spec 7327 17 7329
mp 296 7330 2475
mp 1531 7331 2475
mp 300 7186 7332
mp 275 7333 2475
intro 7334
intro 7335
gen 7336
intro 7337
intro 7338
gen 7339
gen 7340
gen 7341
mp 2108 7325 7342
intro 7343
= 59 163
imp 7345 89
all 7346
imp 7347 89
imp 300 2073
imp 275 7349
all 7350
imp 7351 89
imp 2069 7352
imp 7353 89
imp 7354 89
imp 97 7355
imp 7356 89
= 55 127
imp 7358 89
all 7359
imp 7360 89
imp 296 2073
imp 300 7362
all 7363
imp 7364 89
imp 7361 7365
imp 7366 89
imp 7367 89
imp 2069 7368
imp 7369 89
= 59 161
imp 7371 89
all 7372
imp 7373 89
= 59 6203
imp 7375 89
all 7376
imp 7377 89
imp 2114 7378
imp 7374 7379
imp 7370 7380
= 55 142
imp 7382 89
all 7383
imp 7384 89
imp 292 2073
imp 296 7386
all 7387
imp 7388 89
imp 7385 7389
imp 7390 89
imp 7391 89
imp 7361 7392
imp 7393 89
= 59 6601
imp 7395 89
all 7396
imp 7397 89
imp 2046 7398
imp 2051 7399
imp 7394 7400
all 7401
imp 2027 296
imp 292 7403
all 7404
imp 7405 89
imp 2019 7406
imp 7407 89
imp 7408 89
imp 2023 7409
imp 7410 89
imp 2041 2051
imp 2046 7412
imp 7411 7413
all 7414
all 7415
spec 2058 1 2475
spec 2057 5 7417
spec 7416 51 7418
spec 7402 17 7419
spec 7381 1 7420
spec 2084 1 2475
spec 2083 5 7422
mp 2088 7423 2475
mp 7357 7421 7424
* 1 17
= 7426 70
spec 7346 17 2475
= 1 163
* 1 127
= 950 7430
spec 66 17 2475
spec 7431 1 7432
refl 70
law 7434
subst 7429 70 7426 7433 7435
mp 7427 7428 7436
intro 7437
mp 7348 7425 7438
mp 2092 7439 2475
subst 261 6601 17 6949 7440
intro 7441
mp 2093 2475 7442
mp 300 7220 2475
intro 7444
mp 2094 7443 7445
intro 7446
intro 7447
gen 7448
gen 7449
gen 7450
mp 2101 7344 7451
intro 7452
spec 97 5 2475
mp 2069 2475 7454
mp 97 2475 7200
spec 2061 1 2475
spec 2060 51 7457
mp 591 7458 7188
intro 7459
intro 7460
gen 7461
mp 2076 7456 7462
intro 7463
mp 2079 7455 7464
intro 7465
intro 7466
gen 7467
gen 7468
mp 2085 7453 7469
intro 7470
spec 92 5 2475
subst 1448 5 1 2475 7472
intro 7473
gen 7474
gen 7475
mp 2062 7471 7476
intro 7477
imp 1853 89
* 127 674
= 59 7480
imp 7481 89
all 7482
imp 7483 89
* 127 288
= 59 7485
imp 7486 89
all 7487
imp 7488 89
* 142 622
= 59 7490
imp 7491 89
all 7492
imp 7493 89
* 142 674
= 59 7495
imp 7496 89
all 7497
imp 7498 89
imp 7499 275
imp 7494 7500
all 7501
imp 7502 89
imp 7489 7503
imp 7504 89
imp 7505 89
imp 7484 7506
imp 7507 89
imp 7508 89
all 7509
* 288 762
= 59 7511
imp 7512 89
all 7513
imp 7514 89
imp 7515 1415
all 7516
imp 7517 89
imp 275 7518
imp 7519 89
imp 7520 89
imp 7494 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
* 5 127
* 5 142
spec 1994 7528 2475
spec 7526 7527 7529
* 127 142
= 70 7531
imp 7532 89
all 7533
imp 7534 89
= 950 7485
imp 7536 89
all 7537
imp 7538 89
= 950 7480
imp 7540 89
all 7541
imp 7542 89
mp 7505 2475 2475
intro 7544
intro 7545
mp 7507 2475 7546
intro 7547
dne 7548
mp 7502 2475 2475
intro 7550
intro 7551
mp 7504 7549 7552
intro 7553
dne 7554
spec 7501 17 7555
= 2037 2037
spec 7541 288 2475
refl 2037
law 7559
mp 7557 7558 7560
intro 7561
mp 7543 7556 7562
= 2042 2042
spec 7537 142 2475
refl 2042
law 7566
mp 7564 7565 7567
intro 7568
mp 7539 7563 7569
* 142 288
= 950 7571
imp 7572 89
all 7573
imp 7574 89
= 70 7571
imp 7576 89
all 7577
imp 7578 89
imp 1448 3696
imp 1531 7580
= 1473 17
imp 7582 89
all 7583
imp 7584 89
imp 261 4522
imp 7585 7586
all 7587
spec 1999 17 2475
spec 7588 5 7589
spec 7581 7531 7590
= 950 7495
imp 7592 89
all 7593
imp 7594 89
= 950 7490
imp 7596 89
all 7597
imp 7598 89
* 288 622
= 59 7600
imp 7601 89
all 7602
imp 7603 89
imp 7604 300
imp 7515 7605
= 70 7495
imp 7607 89
all 7608
imp 7609 89
all 7606
imp 7611 89
imp 7610 7612
= 70 7490
imp 7614 89
all 7615
imp 7616 89
imp 7613 89
imp 7618 89
imp 7617 7619
mp 7618 2475 2475
intro 7621
intro 7622
mp 7620 2475 7623
intro 7624
dne 7625
mp 7611 2475 2475
intro 7627
intro 7628
mp 7613 7626 7629
intro 7630
dne 7631
spec 7606 17 7632
mp 7599 7633 2475
mp 7595 7634 2475
mp 954 7591 7635
* 288 674
= 59 7637
imp 7638 89
all 7639
imp 7640 89
* 288 17
* 7642 1
= 7643 1471
imp 7644 89
all 7645
imp 7646 89
imp 261 7647
* 7272 1
= 7649 4683
imp 7650 89
all 7651
imp 7652 89
imp 261 7653
all 7654
spec 2008 127 2475
spec 7655 1 7656
spec 7648 142 7657
mp 2398 2475 2475
intro 7659
intro 7660
mp 2400 2475 7661
intro 7662
dne 7663
mp 2395 2475 2475
intro 7665
intro 7666
mp 2397 7664 7667
intro 7668
dne 7669
spec 2394 1 7670
* 1504 1
= 7672 7490
imp 7673 89
all 7674
imp 7675 89
imp 1962 89
imp 7647 261
imp 4558 7678
= 288 0
imp 7680 89
imp 7653 261
imp 7681 7682
all 7683
spec 2014 127 2475
spec 7684 1 7685
spec 7679 674 7686
mp 7677 7687 2475
= 1 1504
refl 950
law 7690
subst 7689 950 5 2475 7691
mp 7617 2475 2475
intro 7693
intro 7694
mp 7620 2475 7695
intro 7696
dne 7697
subst 7515 5 950 7692 7698
mp 7676 7688 7699
mp 2354 7671 7700
= 7672 7495
imp 7702 89
all 7703
imp 7704 89
spec 7679 288 7686
mp 7677 7706 2475
mp 7610 2475 2475
intro 7708
intro 7709
mp 7613 7626 7710
intro 7711
dne 7712
subst 7604 5 950 7692 7713
mp 7705 7707 7714
mp 2027 7701 7715
mp 292 7658 7716
subst 7641 950 5 2475 7717
mp 7579 7636 7718
mp 7575 2475 7719
intro 7720
gen 7721
mp 1447 7570 7722
intro 7723
dne 7724
mp 7535 2475 7725
intro 7726
gen 7727
mp 7510 7530 7728
intro 7729
dne 7730
mp 2051 2475 7731
intro 7732
* 5 17
= 1 2047
= 7430 0
subst 1854 5 0 2475 6382
spec 49 17 2475
subst 7736 0 5 7737 7738
refl 7734
law 7740
subst 7735 7734 0 7739 7741
spec 102 1 2475
subst 261 0 7734 7742 7743
mp 2051 2475 7744
intro 7745
mp 7479 7733 7746
intro 7747
dne 7748
intro 7749
intro 7750
intro 7751
gen 7752
gen 7753
gen 7754
gen 7755
gen 7756
mp 2059 7478 7757
intro 7758
spec 952 1 2475
= 142 208
imp 7761 89
all 7762
spec 213 127 2475
mp 7677 7764 2475
= 163 17
* 163 208
= 7767 235
* 161 208
* 127 208
= 7769 7770
= 161 127
imp 7771 7772
* 5403 208
= 7774 236
= 5403 5
imp 7775 7776
all 7777
spec 244 163 2475
spec 7778 17 7779
spec 7773 1 7780
* 161 1
= 7782 950
* 161 288
= 7784 1
* 1909 5
* 7261 17
= 7787 1
= 1473 4826
spec 66 142 2475
spec 7789 17 7790
subst 7788 161 2042 7791 2475
* 5 7531
= 1 7787
* 7531 5
* 7571 17
= 7796 1
* 127 7528
* 142 2037
= 7799 1
* 7527 142
* 2042 1
* 17 1506
= 7802 7803
* 163 1
* 127 59
= 7805 7806
all 7807
spec 86 5 2475
spec 7808 127 7809
spec 7804 142 7810
* 163 142
= 7784 4826
* 1 142
= 1506 7814
spec 66 127 2475
spec 7815 5 7816
refl 7812
law 7818
subst 7813 163 7527 7817 7819
= 1 7784
* 142 70
= 7782 7822
* 1471 1
* 288 59
= 7824 7825
all 7826
spec 86 127 2475
spec 7827 5 7828
spec 7823 142 7829
subst 7821 7812 7798 7830 7819
subst 7800 7812 7801 7820 7831
subst 7800 7801 7793 7811 7832
* 127 1504
* 142 7642
= 7835 1506
spec 7789 5 7790
refl 7834
law 7838
subst 7836 1504 7528 7837 7839
* 7571 1
* 142 1473
= 7841 7842
spec 7827 142 7828
spec 7843 5 7844
subst 7797 7834 7798 7840 7845
subst 7797 7798 7793 7833 7846
= 7787 7426
spec 7789 127 7790
refl 7786
law 7850
subst 7848 1909 7531 7849 7851
subst 7788 7795 7793 7847 7852
subst 7794 7786 7793 7853 7851
subst 7785 7801 7793 7811 7820
subst 7785 7793 7786 7854 7855
subst 7785 7786 2042 7792 7856
subst 7783 142 208 2475 7857
mp 7768 7781 7858
mp 7766 2475 7859
intro 7860
gen 7861
mp 7763 7765 7862
intro 7863
dne 7864
mp 258 7760 7865
intro 7866
mp 954 2475 7867
intro 7868
gen 7869
mp 2004 2475 7870
intro 7871
dne 7872
intro 7873
intro 7874
gen 7875
gen 7876
gen 7877
mp 2015 7759 7878
intro 7879
* 1909 1
= 7881 161
imp 7882 89
all 7883
imp 7884 89
spec 7883 1 2475
= 7786 1
* 127 70
* 142 163
= 7889 1506
refl 7888
law 7891
subst 7890 70 5 2475 7892
* 1 2047
= 1 7889
= 7889 1
* 127 7426
* 142 7527
= 7898 1
* 1 995
* 5 1909
= 7901 59
spec 7815 17 7816
refl 7900
law 7904
subst 7902 995 2047 7903 7905
* 7430 17
* 7528 1
* 5 1506
= 7908 7909
spec 86 1 2475
spec 85 127 7911
spec 7910 17 7912
* 950 17
* 1504 127
= 7915 7430
spec 7815 1 7816
refl 7914
law 7918
subst 7916 950 7430 7917 7919
= 1 7915
* 142 59
= 7672 7922
spec 7827 1 7828
spec 7923 17 7924
subst 7921 7914 7897 7925 7919
subst 7899 7914 7907 7920 7926
subst 7899 7907 7900 7913 7927
subst 7899 7900 7894 7906 7928
subst 7890 70 7426 7433 7892
subst 7896 7897 7894 7929 7930
subst 7895 7888 7894 7931 7892
* 2047 1
= 7795 1
* 17 7430
= 7798 1
* 7426 127
* 7527 1
* 5 950
= 7938 7939
spec 85 17 7911
spec 7940 127 7941
* 70 127
= 7812 7814
refl 7943
law 7945
subst 7944 70 7426 7433 7946
= 1 7812
all 7923
spec 86 17 2475
spec 7949 1 7950
spec 7807 127 7951
subst 7948 7943 7935 7952 7946
subst 7936 7943 7937 7947 7953
subst 7936 7937 7894 7942 7954
* 17 950
= 7834 950
refl 7956
law 7958
subst 7957 950 7430 7917 7959
* 7531 1
* 127 1506
= 7961 7962
spec 7949 127 7950
spec 7963 1 7964
subst 7934 7956 7935 7960 7965
subst 7934 7935 7894 7955 7966
= 7786 64
refl 2001
law 7969
subst 7968 995 2047 7903 7970
subst 7887 7933 7894 7967 7971
subst 7887 7894 7888 7932 7972
subst 7887 7888 163 7893 7973
mp 2002 7886 7974
intro 7975
mp 7885 2475 7976
intro 7977
gen 7978
mp 260 2475 7979
intro 7980
dne 7981
intro 7982
gen 7983
gen 7984
gen 7985
mp 2009 7880 7986
intro 7987
= 1473 127
imp 7989 89
all 7990
imp 7991 89
= 7922 17
spec 7990 59 2475
* 288 69
= 7995 1
* 7642 5
= 7997 1
= 7997 64
refl 7672
law 8000
subst 7999 1504 127 2475 8001
subst 7998 950 17 2475 8002
= 1 7997
* 288 70
= 7643 8005
* 4683 1
* 674 59
= 8007 8008
all 8009
spec 86 142 2475
spec 8010 5 8011
spec 8006 1 8012
subst 8004 7672 7922 8013 8001
subst 7996 7672 17 8003 8014
mp 7993 7994 8015
intro 8016
mp 7992 2475 8017
intro 8018
gen 8019
mp 953 2475 8020
intro 8021
dne 8022
mp 3683 2475 8023
intro 8024
gen 8025
mp 953 2475 8026
intro 8027
dne 8028
intro 8029
intro 8030
gen 8031
gen 8032
gen 8033
mp 2000 7988 8034
intro 8035
= 25 17
imp 8037 89
all 8038
imp 8039 89
= 128 127
imp 8041 89
all 8042
imp 8043 89
imp 2276 89
all 8045
imp 8046 89
imp 8044 8047
= 25 142
imp 8049 89
all 8050
imp 8051 89
imp 8052 1989
all 8053
spec 1992 5 2475
spec 8054 5 8055
spec 8048 1 8056
spec 107 5 2475
mp 8040 8057 8058
gen 8059
gen 8060
mp 1995 8036 8061
intro 8062
= 25 354
imp 8064 89
all 8065
imp 8066 89
imp 8067 1989
all 8068
all 8069
imp 1992 8070
all 8071
= 25 0
imp 8073 89
all 8074
imp 8075 89
imp 8076 1989
all 8077
all 8078
ind 1992
imp 300 1809
all 8081
imp 8082 89
imp 92 8083
imp 8084 89
imp 8085 89
imp 275 8086
imp 8087 89
spec 1987 1 2475
= 70 17
imp 8090 89
all 8091
imp 8092 89
imp 300 300
imp 275 8094
all 8095
imp 8096 89
imp 8093 8097
imp 8098 89
imp 8099 89
imp 261 8100
imp 8101 89
spec 1439 5 2475
mp 8076 8103 2475
subst 1854 5 0 8104 6382
spec 1817 1 2475
subst 8102 0 5 8105 8106
mp 8088 8089 8107
intro 8108
intro 8109
gen 8110
gen 8111
mp 8079 8080 8112
imp 1833 6515
= 1836 17
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
imp 1057 8119
imp 8120 89
imp 1112 8121
imp 8122 89
imp 8114 8123
imp 8124 89
imp 8125 89
all 8126
spec 1871 1 2475
spec 1870 5 8128
imp 318 89
all 8130
imp 8131 89
imp 1557 89
all 8133
= 25 288
imp 8135 89
all 8136
imp 8137 89
imp 8138 1989
= 25 674
imp 8140 89
all 8141
imp 8142 89
imp 8143 1989
all 8144
spec 8145 1 2475
spec 8139 17 8146
= 7 332
imp 8148 89
all 8149
imp 8150 89
spec 964 1 2475
spec 963 127 8152
= 128 332
imp 8154 89
all 8155
imp 8156 89
imp 1174 201
imp 1968 8158
= 526 17
imp 8160 89
all 8161
imp 8162 89
= 526 5
imp 8164 89
all 8165
imp 8166 89
imp 123 8167
imp 8163 8168
all 8169
spec 140 208 2475
spec 8170 17 8171
spec 8159 354 8172
mp 8122 2475 2475
intro 8174
intro 8175
mp 8124 2475 8176
intro 8177
dne 8178
= 0 17
imp 8180 89
= 2 127
imp 8182 89
all 8183
imp 8184 89
= 0 1
imp 8186 89
imp 8187 250
imp 112 8188
spec 225 0 2475
spec 8189 17 8190
spec 112 17 2475
mp 8185 8191 8192
refl 0
law 8194
subst 206 0 17 2475 8195
mp 1833 2475 8196
intro 8197
mp 8181 8193 8198
mp 1112 8179 8199
mp 1057 2475 2475
intro 8201
intro 8202
mp 8120 8200 8203
intro 8204
dne 8205
mp 1057 8173 8206
mp 8157 8207 2475
mp 8151 8153 8208
mp 1010 8147 8209
imp 6423 89
all 8211
imp 8212 89
spec 8211 1 2475
= 17 127
imp 4557 8215
= 246 288
imp 8217 89
all 8218
imp 8219 89
+ 1473 127
= 8221 142
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
imp 1908 8226
imp 8227 89
imp 8220 8228
imp 8229 89
imp 8216 8230
imp 8231 89
imp 6115 6423
imp 8232 8233
= 5 142
imp 7680 8235
= 246 674
imp 8237 89
all 8238
imp 8239 89
+ 5958 17
= 8241 288
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 1221 8246
imp 8247 89
imp 8240 8248
imp 8249 89
imp 8236 8250
imp 8251 89
imp 6174 2363
imp 8252 8253
all 8254
= 674 0
imp 8256 1963
= 246 622
imp 8258 89
all 8259
imp 8260 89
= 184 622
imp 8262 89
all 8263
imp 8264 89
+ 4811 17
= 8266 127
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
imp 8265 8271
imp 8272 89
imp 8261 8273
imp 8274 89
imp 8257 8275
imp 8276 89
imp 4677 2800
imp 8277 8278
all 8279
all 8280
spec 1985 127 2475
spec 8281 17 8282
spec 8255 5 8283
spec 8234 1 8284
mp 1980 8285 2475
mp 1557 8286 2475
mp 318 8214 8287
intro 8288
mp 8213 2475 8289
intro 8290
gen 8291
mp 8134 8210 8292
intro 8293
dne 8294
mp 8132 2475 8295
intro 8296
gen 8297
mp 8127 8129 8298
intro 8299
dne 8300
mp 1989 2475 8301
intro 8302
subst 8102 0 5 7737 8106
mp 8088 8089 8304
intro 8305
mp 1989 2475 8306
intro 8307
mp 7479 8303 8308
intro 8309
dne 8310
intro 8311
gen 8312
gen 8313
intro 8314
gen 8315
mp 8072 8113 8316
mp 1993 8063 8317
intro 8318
imp 6146 6423
imp 2027 1415
all 8321
imp 8322 89
imp 275 8323
imp 8324 89
imp 8325 89
imp 292 8326
imp 8327 89
imp 300 2355
all 8329
imp 8330 89
imp 292 8331
imp 8332 89
imp 8333 89
imp 275 8334
imp 8335 89
imp 8328 8336
all 8337
spec 1434 17 2475
spec 8338 127 8339
spec 8320 1 8340
= 7108 7143
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 6115 6146
imp 8348 8349
+ 288 6149
= 8351 6151
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
imp 292 2402
all 8359
imp 8360 89
imp 2027 8361
imp 8362 89
imp 8363 89
imp 296 8364
imp 8365 89
imp 8366 6174
imp 8358 8367
all 8368
spec 6198 5 6199
spec 8369 17 8370
spec 8350 1 8371
imp 4557 1834
+ 1473 5
= 8374 142
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
imp 1918 8379
imp 8380 89
imp 8220 8381
imp 8382 89
imp 8373 8383
imp 8384 89
imp 8385 7150
= 1 142
imp 1853 8387
= 1856 288
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
imp 328 8393
imp 8394 89
imp 941 8395
imp 8396 89
imp 8388 8397
imp 8398 89
+ 674 950
= 1459 8400
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
all 8405
imp 8406 89
imp 8399 8407
all 8408
spec 1960 17 2475
spec 8409 127 8410
spec 8386 5 8411
mp 1980 8412 2475
mp 7107 8372 8413
mp 1557 8414 2475
mp 1549 8341 8415
intro 8416
intro 8417
gen 8418
gen 8419
gen 8420
gen 8421
mp 1986 8319 8422
intro 8423
imp 1833 206
+ 163 1
= 8426 142
imp 8427 89
imp 1877 8428
imp 8429 89
imp 8430 89
all 8431
imp 8432 89
imp 1112 8433
imp 8434 89
imp 8425 8435
imp 8436 89
imp 8437 89
all 8438
= 1819 288
imp 8440 89
imp 1057 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
imp 941 8446
imp 8447 89
imp 1895 8448
imp 8449 89
imp 8450 89
all 8451
imp 8452 89
spec 1903 17 2475
spec 8453 5 8454
+ 288 1506
= 1505 8456
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
all 8461
imp 8462 89
spec 8461 1 2475
+ 5 70
+ 127 6603
= 8465 8466
spec 1952 0 2475
= 1459 1
+ 163 17
= 8470 1
+ 142 6212
= 1 8472
= 8472 1
= 8472 143
refl 8466
law 8476
subst 8475 6603 0 6618 8477
subst 8474 4466 127 6390 8478
subst 8473 8466 127 8479 8477
= 5 127
imp 1833 8481
+ 950 17
= 8483 142
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
imp 1276 8488
imp 8489 89
imp 1112 8490
imp 8491 89
imp 8482 8492
imp 8493 89
imp 1962 1853
= 162 288
imp 8496 89
imp 1918 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
imp 1006 8502
imp 8503 89
imp 8495 8504
imp 8505 89
imp 1962 8387
+ 1506 5
= 8508 288
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
imp 1877 8513
imp 8514 89
imp 1006 8515
imp 8516 89
imp 8507 8517
imp 8518 89
imp 8519 8427
imp 8506 8520
imp 4557 1853
= 7 674
imp 8523 89
all 8524
imp 8525 89
+ 7642 1
= 8527 674
imp 8528 89
imp 8526 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 8220 8534
imp 8535 89
imp 8522 8536
imp 8537 89
imp 4557 4828
= 8374 674
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
imp 1918 8544
imp 8545 89
imp 8220 8546
imp 8547 89
imp 8539 8548
imp 8549 89
imp 8550 1920
imp 8538 8551
all 8552
= 1878 622
imp 8554 89
imp 1877 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
imp 1112 8560
imp 8561 89
imp 1873 8562
imp 8563 89
= 1 674
imp 1833 8565
= 1836 622
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
imp 1057 8571
imp 8572 89
imp 1112 8573
imp 8574 89
imp 8566 8575
imp 8576 89
= 1819 674
imp 8577 8578
imp 8564 8579
all 8580
all 8581
spec 1948 127 2475
spec 8582 17 8583
spec 8553 1 8584
spec 8521 5 8585
mp 8437 8586 2475
mp 8494 8587 2475
subst 8471 127 8466 8480 8588
+ 7426 5
= 1 8470
= 8470 42
refl 1856
law 8593
subst 8592 70 7426 7433 8594
subst 8591 1856 8590 8595 8594
+ 5 7426
= 25 42
spec 15 5 2475
spec 8598 7426 8599
= 1459 25
refl 8465
law 8602
subst 8601 70 7426 7433 8603
subst 8469 8597 8590 8600 8604
subst 8469 8590 1856 8596 8605
subst 8469 1856 8466 8589 8606
mp 8467 8468 8607
intro 8608
mp 1954 8464 8609
intro 8610
mp 8463 2475 8611
intro 8612
gen 8613
mp 8439 8455 8614
intro 8615
dne 8616
intro 8617
gen 8618
gen 8619
gen 8620
mp 1961 8424 8621
intro 8622
imp 1962 1833
+ 1909 1
= 8625 288
imp 8626 89
imp 1918 8627
imp 8628 89
imp 8629 89
all 8630
imp 8631 89
imp 1006 8632
imp 8633 89
imp 8624 8634
imp 8635 89
imp 8519 1882
imp 8636 8637
imp 1006 8638
imp 8550 1923
imp 8538 8640
imp 8220 8641
all 8642
imp 8578 89
imp 1057 8644
imp 8645 89
imp 8577 8646
imp 8564 8647
imp 1112 8648
all 8649
all 8650
spec 1942 127 2475
spec 8651 17 8652
spec 8643 5 8653
spec 8639 1 8654
mp 1112 8655 8199
mp 1889 8656 2475
mp 1847 8657 2475
mp 1820 2475 2475
intro 8659
intro 8660
mp 1822 8658 8661
intro 8662
dne 8663
mp 1820 2475 8664
intro 8665
= 1077 1
mp 1835 2475 2475
intro 8668
intro 8669
mp 1846 2475 8670
intro 8671
dne 8672
mp 1833 8673 2475
spec 3 1 2475
= 1077 13
= 995 1
* 0 5
spec 49 5 2475
= 995 7426
refl 69
law 8681
subst 8680 17 0 2475 8682
subst 8677 8678 0 8679 8683
refl 1819
law 8685
subst 8676 69 0 8684 8686
subst 8667 2 1 8675 8687
subst 8667 1 127 8674 8688
mp 1820 2475 8689
intro 8690
mp 2010 8666 8691
intro 8692
dne 8693
intro 8694
intro 8695
gen 8696
gen 8697
gen 8698
gen 8699
mp 1949 8623 8700
intro 8701
mp 1886 2475 2475
intro 8703
intro 8704
mp 1888 2475 8705
intro 8706
dne 8707
mp 1112 8708 2475
= 1077 142
imp 8710 89
imp 1968 8711
imp 8712 89
= 1969 288
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
imp 1968 8718
imp 8719 89
imp 1908 8715
imp 8721 89
+ 7261 1
= 8723 674
imp 8724 89
imp 8526 8725
imp 8726 89
imp 1963 89
imp 3284 8728
+ 1909 5
= 8730 288
imp 8731 89
imp 1126 8732
imp 8733 89
= 526 674
imp 8735 89
all 8736
imp 8737 89
+ 7261 17
= 8739 674
imp 8740 89
imp 8738 8741
imp 8742 89
+ 1471 1
= 8744 674
imp 8745 89
imp 8526 8746
imp 8747 89
= 142 5
imp 8749 1926
imp 8750 89
imp 8748 8751
imp 8743 8752
= 333 622
imp 8754 89
all 8755
imp 8756 89
* 674 288
+ 8758 127
= 8759 622
imp 8760 89
imp 8757 8761
imp 8762 89
= 7 622
imp 8764 89
all 8765
imp 8766 89
+ 4683 1
= 8768 622
imp 8769 89
imp 8767 8770
imp 8771 89
= 288 5
imp 3284 89
imp 8773 8774
imp 8775 89
imp 8772 8776
imp 8763 8777
all 8778
= 526 762
imp 8780 89
all 8781
imp 8782 89
* 622 674
+ 8784 17
= 8785 762
imp 8786 89
imp 8783 8787
imp 8788 89
= 7 762
imp 8790 89
all 8791
imp 8792 89
+ 6149 1
= 8794 762
imp 8795 89
imp 8793 8796
imp 8797 89
= 674 5
imp 8799 1926
imp 8800 89
imp 8798 8801
imp 8789 8802
all 8803
all 8804
= 526 665
imp 8806 89
all 8807
imp 8808 89
+ 4712 17
= 8810 665
imp 8811 89
imp 8809 8812
imp 8813 89
= 7 665
imp 8815 89
all 8816
imp 8817 89
+ 4701 1
= 8819 665
imp 8820 89
imp 8818 8821
imp 8822 89
imp 8823 1928
imp 8814 8824
all 8825
all 8826
all 8827
= 1910 2189
imp 8829 89
imp 1908 8830
imp 8831 89
= 1919 2189
imp 8833 89
imp 1918 8834
imp 8835 89
imp 8836 1928
imp 8832 8837
all 8838
all 8839
all 8840
all 8841
spec 1935 288 2475
spec 8842 142 8843
spec 8828 127 8844
spec 8805 5 8845
spec 8779 1 8846
spec 8753 17 8847
mp 8734 8848 2475
mp 8722 8849 2475
mp 1963 2475 2475
intro 8851
intro 8852
mp 8729 8850 8853
intro 8854
dne 8855
subst 8727 5 17 8856 2475
intro 8857
mp 1908 2475 2475
mp 8714 8859 2475
intro 8860
mp 8722 8858 8861
mp 1914 2475 8862
intro 8863
gen 8864
mp 8716 2475 8865
intro 8866
dne 8867
intro 8868
mp 8717 2475 2475
intro 8870
intro 8871
mp 8719 2475 8872
intro 8873
dne 8874
mp 8717 8869 8875
intro 8876
mp 1968 2475 2475
intro 8878
intro 8879
mp 8719 2475 8880
intro 8881
dne 8882
mp 1968 8877 8883
intro 8884
imp 1962 8235
imp 1006 8720
imp 8887 89
imp 8886 8888
mp 8887 2475 2475
intro 8890
intro 8891
mp 8889 2475 8892
intro 8893
dne 8894
mp 1006 8895 2475
mp 8720 8885 8896
intro 8897
mp 1879 2475 2475
intro 8899
intro 8900
mp 1881 2475 8901
intro 8902
dne 8903
mp 1879 8898 8904
intro 8905
mp 1877 2475 2475
intro 8907
intro 8908
mp 1881 2475 8909
intro 8910
dne 8911
mp 1877 8906 8912
intro 8913
mp 1882 8914 2475
mp 8713 2475 8915
intro 8916
gen 8917
mp 1884 8709 8918
intro 8919
dne 8920
intro 8921
intro 8922
intro 8923
gen 8924
gen 8925
gen 8926
gen 8927
mp 1943 8702 8928
intro 8929
spec 984 142 2475
= 246 354
imp 8932 89
all 8933
imp 8934 89
= 246 332
imp 8936 89
all 8937
imp 8938 89
= 333 5
imp 8940 89
all 8941
imp 8942 89
imp 8943 250
imp 8939 8944
imp 123 250
imp 941 8946
all 8947
spec 140 51 2475
spec 8948 183 8949
spec 8945 142 8950
imp 112 597
spec 190 0 2475
spec 8952 17 8953
mp 8185 8954 8192
mp 8935 8951 8955
intro 8859
intro 8957
mp 1913 2475 8958
intro 8959
dne 8960
mp 1908 8956 8961
mp 8220 8931 8962
= 142 17
imp 1924 89
imp 8964 8965
imp 8966 89
= 333 6
imp 8968 89
all 8969
imp 8970 89
* 208 142
+ 8972 127
= 8973 674
imp 8974 89
imp 8971 8975
imp 8976 89
* 208 17
+ 8978 5
= 8979 674
imp 8980 89
imp 188 8981
imp 8982 89
= 128 288
imp 8984 89
all 8985
imp 8986 89
= 3619 127
imp 8988 89
all 8989
imp 8990 89
+ 674 1
= 8992 5
imp 8993 89
all 8994
imp 8995 89
= 8 674
imp 8997 89
all 8998
imp 8999 89
imp 9000 4972
imp 8996 9001
spec 229 142 2475
spec 9002 17 9003
= 526 183
imp 9005 89
all 9006
imp 9007 89
* 6 127
+ 9009 17
= 9010 622
+ 58 142
= 9012 622
imp 9013 1010
imp 9011 9014
imp 9008 9015
= 333 354
imp 9017 89
all 9018
imp 9019 89
* 183 5
+ 9021 127
= 9022 762
* 183 1
+ 9024 288
= 9025 762
imp 9026 219
imp 9023 9027
imp 9020 9028
all 9029
= 1599 332
imp 9031 89
all 9032
imp 9033 89
+ 3581 142
= 9035 665
= 360 665
imp 9037 219
imp 9036 9038
imp 9034 9039
all 9040
all 9041
= 340 2189
= 343 2189
imp 9044 219
imp 9043 9045
imp 338 9046
all 9047
all 9048
all 9049
= 340 1702
= 343 1702
imp 9052 219
imp 9051 9053
imp 338 9054
all 9055
all 9056
all 9057
all 9058
spec 352 674 2475
spec 9059 1 9060
spec 9050 5 9061
spec 9042 127 9062
spec 9030 17 9063
spec 9016 142 9064
mp 188 9065 2475
mp 8980 9066 2475
mp 8974 9067 2475
mp 8991 9004 9068
= 1599 183
imp 9070 89
all 9071
imp 9072 89
* 6 288
+ 9074 142
= 9075 622
+ 58 17
= 9077 622
imp 9078 9000
imp 9076 9079
imp 9073 9080
= 2158 354
imp 9082 89
all 9083
imp 9084 89
+ 9021 288
= 9086 762
+ 9024 127
= 9088 762
imp 9089 219
imp 9087 9090
imp 9085 9091
all 9092
= 2493 332
imp 9094 89
all 9095
imp 9096 89
+ 3581 674
= 9098 665
imp 9099 9038
imp 9097 9100
all 9101
all 9102
spec 9050 127 9061
spec 9103 5 9104
spec 9093 142 9105
spec 9081 17 9106
mp 8971 9107 2475
mp 8974 9108 2475
mp 8980 9109 2475
mp 8987 9069 9110
mp 8964 2475 9111
+ 8972 5
= 8973 9113
+ 1 142
= 9115 42
imp 9116 8964
+ 1 288
= 9118 13
imp 9119 8773
all 9120
spec 46 127 2475
spec 9121 5 9122
spec 9117 8972 9123
= 9075 1
= 622 1
= 9010 9077
subst 4828 142 17 9111 5903
refl 8979
law 9129
subst 9127 17 142 9128 9130
= 1 9010
subst 9132 8979 674 2475 9130
subst 9126 8979 9113 9131 9133
subst 9125 674 9113 9134 2475
mp 9114 9124 9135
mp 1924 9112 9136
intro 9137
intro 9138
mp 8980 2475 2475
intro 9140
intro 9141
mp 8982 2475 9142
intro 9143
dne 9144
mp 8980 9139 9145
intro 9146
mp 188 2475 2475
intro 9148
intro 9149
mp 8982 2475 9150
intro 9151
dne 9152
mp 188 9147 9153
intro 9154
+ 7430 17
= 9156 622
imp 9157 89
imp 8167 9158
imp 9159 89
subst 9160 288 208 2475 2475
mp 8983 9155 9161
intro 9162
mp 8974 2475 2475
intro 9164
intro 9165
mp 8976 2475 9166
intro 9167
dne 9168
mp 8974 9163 9169
intro 9170
mp 8971 2475 2475
intro 9172
intro 9173
mp 8976 2475 9174
intro 9175
dne 9176
mp 8971 9171 9177
intro 9178
= 1599 5
imp 9180 89
all 9181
imp 9182 89
+ 4826 142
= 9184 622
imp 9185 89
imp 9183 9186
imp 9187 89
subst 9188 288 208 2475 2475
mp 8977 9179 9189
mp 8967 2475 9190
intro 9191
gen 9192
mp 4561 8963 9193
intro 9194
dne 9195
intro 9196
intro 9197
gen 9198
gen 9199
gen 9200
gen 9201
gen 9202
gen 9203
mp 1936 8930 9204
intro 9205
= 1819 142
imp 9207 89
imp 1057 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
all 9214
imp 9215 89
imp 250 9216
spec 1831 5 2475
spec 9217 1 9218
spec 8189 1 8190
spec 112 1 2475
mp 112 9220 9221
subst 206 0 1 2475 8195
mp 206 2475 9223
intro 9224
mp 8187 9222 9225
mp 250 9219 9226
imp 8439 89
imp 1962 206
imp 1923 89
all 9230
imp 9231 89
imp 1006 9232
imp 9233 89
imp 9229 9234
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
spec 9237 5 2475
imp 1882 8636
imp 1923 8538
all 9242
imp 8646 8564
all 9244
all 9245
spec 1893 127 2475
spec 9246 17 9247
spec 9243 5 9248
spec 9241 1 9249
mp 1823 9250 2475
mp 1889 9240 9251
intro 9252
mp 9239 2475 9253
intro 9254
gen 9255
mp 1825 2475 9256
intro 9257
dne 9258
mp 9228 2475 9259
intro 9260
gen 9261
mp 1828 9227 9262
intro 9263
dne 9264
mp 1902 2475 9265
intro 9266
= 0 0
imp 206 9268
* 5 0
+ 9270 1
= 9271 17
imp 9272 89
imp 328 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 250 9278
imp 9279 89
imp 9269 9280
imp 9281 89
spec 1900 0 2475
intro 8195
mp 9269 2475 9284
imp 250 8187
spec 204 0 2475
spec 9286 1 9287
mp 250 9288 2475
subst 6515 1 0 2475 6519
mp 8186 9289 9290
intro 9291
dne 9292
intro 9293
mp 9279 9285 9294
intro 9295
mp 9282 9283 9296
intro 9297
mp 1902 2475 9298
intro 9299
mp 207 9267 9300
intro 9301
dne 9302
gen 9303
gen 9304
mp 1904 9206 9305
intro 9306
spec 9286 17 9287
= 246 183
imp 9309 89
all 9310
imp 9311 89
imp 201 250
imp 9312 9313
spec 8948 208 8949
spec 9314 17 9315
spec 8952 1 8953
mp 112 9317 9221
mp 597 9316 9318
mp 1822 2475 8203
intro 9320
dne 9321
mp 1057 9319 9322
mp 1112 9308 9323
subst 1834 17 0 2475 6278
mp 8180 9324 9325
intro 9326
dne 9327
intro 9328
mp 1873 2475 9329
spec 1883 1 2475
mp 1823 9331 2475
intro 9332
intro 9333
mp 1886 9330 9334
intro 9335
intro 9336
gen 9337
gen 9338
gen 9339
gen 9340
mp 1894 9307 9341
intro 9342
imp 1847 89
all 9344
imp 9345 89
imp 8519 89
all 9347
imp 9348 89
spec 9347 1 2475
imp 1882 8519
imp 1923 8550
all 9352
imp 8646 8577
all 9354
all 9355
spec 1851 127 2475
spec 9356 17 9357
spec 9353 5 9358
spec 9351 1 9359
mp 1823 9360 2475
mp 1847 9350 9361
intro 9362
mp 9349 2475 9363
intro 9364
gen 9365
mp 1825 2475 9366
intro 9367
dne 9368
mp 9346 2475 9369
intro 9370
gen 9371
mp 1828 9227 9372
intro 9373
dne 9374
mp 1870 2475 9375
intro 9376
= 5 5
imp 206 9378
+ 59 17
= 9380 17
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
imp 201 9385
imp 9386 89
imp 250 9387
imp 9388 89
imp 9379 9389
imp 9390 89
spec 1868 5 2475
intro 6382
mp 9379 2475 9393
mp 9388 9394 9294
intro 9395
mp 9391 9392 9396
intro 9397
mp 1870 2475 9398
intro 9399
mp 207 9377 9400
intro 9401
dne 9402
gen 9403
gen 9404
mp 1872 9343 9405
intro 9406
mp 1835 2475 9329
mp 1057 2475 9322
spec 1838 5 2475
mp 1822 2475 8661
intro 9411
dne 9412
mp 1820 9410 9413
intro 9414
mp 1840 9409 9415
intro 9416
intro 9417
mp 1844 9408 9418
intro 9419
intro 9420
gen 9421
gen 9422
gen 9423
gen 9424
mp 1852 9407 9425
intro 9426
spec 984 1 2475
mp 250 9428 2475
imp 8433 89
all 9430
imp 9431 89
imp 8446 89
all 9433
imp 9434 89
subst 1854 5 208 2475 6382
= 7 183
imp 9437 89
all 9438
imp 9439 89
+ 9024 5
= 9441 142
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
imp 9440 9446
imp 9447 89
imp 9448 89
all 9449
spec 609 1 2475
spec 608 17 9451
+ 3581 1
= 9453 288
imp 9454 89
imp 8151 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
all 9461
imp 9462 89
= 7 334
imp 9464 89
all 9465
imp 9466 89
+ 339 1
= 9468 674
imp 9469 89
imp 9467 9470
imp 9471 89
imp 9472 89
all 9473
imp 9474 89
imp 9475 89
all 9476
imp 9477 89
spec 9476 1 2475
imp 358 9443
imp 9480 89
spec 9458 5 2475
mp 358 2475 2475
mp 9442 9483 2475
intro 9484
mp 9481 9482 9485
intro 9486
mp 9460 9479 9487
intro 9488
mp 9478 2475 9489
intro 9490
gen 9491
mp 9444 2475 9492
intro 9493
dne 9494
intro 9495
mp 9445 2475 2475
intro 9497
intro 9498
mp 9447 2475 9499
intro 9500
dne 9501
mp 9445 9496 9502
intro 9503
mp 9440 2475 2475
intro 9505
intro 9506
mp 9447 2475 9507
intro 9508
dne 9509
mp 9440 9504 9510
intro 9511
mp 9448 9512 2475
mp 9463 2475 9513
intro 9514
gen 9515
mp 9450 9452 9516
intro 9517
dne 9518
subst 9435 208 5 9436 9519
mp 9432 2475 9520
intro 9521
gen 9522
mp 211 9429 9523
intro 9524
dne 9525
intro 9526
gen 9527
gen 9528
mp 1832 9427 9529
intro 9530
mp 102 2475 7743
spec 92 1 2475
mp 92 2475 9533
intro 2475
intro 9535
gen 9536
mp 1811 9534 9537
intro 9538
mp 1814 9532 9539
intro 9540
gen 9541
mp 1818 9531 9542
intro 9543
+ 1702 832
s 9545
= 482 9546
imp 9547 89
all 9548
imp 9549 89
imp 9550 521
all 9551
all 9552
all 9553
+ 762 334
s 9555
s 9556
* 9557 5
s 9558
= 1717 9559
imp 9560 89
all 9561
imp 9562 89
* 1 9559
+ 9564 1715
= 17 9565
imp 9566 89
all 9567
imp 9568 89
imp 9569 89
imp 9563 9570
imp 9571 89
imp 9572 89
imp 9554 9573
imp 9574 89
imp 9575 89
imp 480 9576
imp 9577 89
imp 9578 89
imp 463 9579
imp 9580 89
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
s 9546
= 482 9588
imp 9589 89
all 9590
imp 9591 89
imp 9592 521
all 9593
all 9594
all 9595
s 9557
* 9597 5
s 9598
= 1764 9599
imp 9600 89
all 9601
imp 9602 89
* 1 9599
+ 9604 1762
= 17 9605
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
imp 9603 9610
imp 9611 89
imp 9612 89
imp 9596 9613
imp 9614 89
imp 9615 89
imp 480 9616
imp 9617 89
imp 9618 89
imp 463 9619
imp 9620 89
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
all 9625
imp 9626 89
imp 9627 89
imp 9587 9628
imp 9629 89
imp 6476 9630
imp 871 9631
all 9632
all 9633
imp 1802 9634
all 9635
+ 2189 0
s 9637
= 482 9638
imp 9639 89
all 9640
imp 9641 89
imp 9642 521
all 9643
all 9644
all 9645
* 674 142
+ 9647 5403
s 9648
+ 9649 1
+ 622 0
s 9651
s 9652
* 9653 5
s 9654
= 9650 9655
imp 9656 89
all 9657
imp 9658 89
* 1 9655
+ 9660 9648
= 17 9661
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
imp 9659 9666
imp 9667 89
imp 9668 89
imp 9646 9669
imp 9670 89
imp 9671 89
imp 480 9672
imp 9673 89
imp 9674 89
imp 463 9675
imp 9676 89
imp 9677 89
all 9678
imp 9679 89
imp 9680 89
all 9681
imp 9682 89
s 9638
= 482 9684
imp 9685 89
all 9686
imp 9687 89
imp 9688 521
all 9689
all 9690
all 9691
+ 1714 5444
s 9693
+ 9694 1
s 9653
* 9696 5
s 9697
= 9695 9698
imp 9699 89
all 9700
imp 9701 89
* 1 9698
+ 9703 9693
= 17 9704
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
imp 9702 9709
imp 9710 89
imp 9711 89
imp 9692 9712
imp 9713 89
imp 9714 89
imp 480 9715
imp 9716 89
imp 9717 89
imp 463 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
imp 9683 9727
imp 9728 89
imp 590 9729
imp 6509 9730
all 9731
all 9732
ind 1802
+ 1702 0
s 9735
= 482 9736
imp 9737 89
all 9738
imp 9739 89
imp 9740 521
all 9741
all 9742
all 9743
+ 762 0
s 9745
s 9746
* 9747 5
s 9748
= 526 9749
imp 9750 89
all 9751
imp 9752 89
* 1 9749
+ 9754 127
= 17 9755
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
imp 9753 9760
imp 9761 89
imp 9762 89
imp 9744 9763
imp 9764 89
imp 9765 89
imp 480 9766
imp 9767 89
imp 9768 89
imp 463 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
all 9775
imp 9776 89
+ 163 70
+ 161 163
= 1 9779
+ 1506 163
= 9781 127
spec 554 5 2475
mp 6509 9783 2475
subst 1854 5 0 9784 6382
+ 6217 950
= 9786 127
+ 6217 6210
= 9788 1
+ 0 17
spec 3 17 2475
+ 0 6601
= 6403 2
refl 9792
law 9794
subst 9793 6601 17 6949 9795
+ 1 6210
= 9788 9797
+ 6212 6601
refl 9799
law 9800
subst 9798 6212 0 6393 9801
subst 9789 9792 9790 9796 9802
subst 9789 9790 17 9791 9803
subst 9787 51 1 6520 9804
subst 9782 0 5 9785 9805
refl 9778
law 9807
subst 9780 9778 17 9806 9808
s 3616
= 334 1
+ 51 142
+ 288 0
s 9813
= 1 9814
= 9814 1
+ 142 51
= 3619 9118
spec 15 142 2475
spec 9818 51 9819
+ 288 51
= 1 9821
= 9821 1
= 9814 208
refl 9810
law 9825
subst 9824 3616 142 3618 9826
addS 142 0
law 9828
subst 9823 9810 332 9827 9829
refl 9817
law 9831
subst 9822 9817 332 9830 9832
subst 9816 332 9817 9833 9827
subst 9816 9817 9812 9820 9834
subst 9815 9810 9812 9835 9826
subst 9811 9817 9812 9820 9833
subst 9811 9812 9810 9836 9837
subst 6274 332 9810 9838 2475
subst 9777 17 9778 9809 9839
mp 9683 2475 9840
s 9736
= 482 9842
imp 9843 89
all 9844
imp 9845 89
imp 9846 521
all 9847
all 9848
all 9849
s 9747
* 9851 5
s 9852
= 526 9853
imp 9854 89
all 9855
imp 9856 89
* 1 9853
+ 9858 127
= 17 9859
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
imp 9857 9864
imp 9865 89
imp 9866 89
imp 9850 9867
imp 9868 89
imp 9869 89
imp 480 9870
imp 9871 89
imp 9872 89
imp 463 9873
imp 9874 89
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
+ 127 17
+ 950 68
* 127 18
+ 1504 9884
= 1 9885
* 127 13
+ 1504 9887
= 9888 1564
* 127 2
+ 1506 9890
= 9891 1564
+ 0 51
* 127 9893
+ 6203 9894
= 9895 1
+ 17 127
= 1 1564
= 143 9115
spec 15 127 2475
spec 9899 17 9900
refl 9882
law 9902
subst 9898 9882 9897 9901 9903
* 17 9893
+ 127 9905
+ 142 9894
= 9907 143
= 9894 1
= 9894 950
spec 3 51 2475
refl 9905
law 9912
subst 9910 9893 51 9911 9913
subst 9909 6601 17 6949 9914
refl 9906
law 9916
subst 9908 9905 17 9915 9917
+ 1 9894
= 9895 9919
+ 6210 9905
refl 9921
law 9922
subst 9920 6210 127 6402 9923
subst 9896 9906 9882 9918 9924
subst 9896 9882 9897 9901 9925
subst 9896 9897 9882 9904 9926
subst 9892 51 1 6520 9927
subst 9889 0 5 9785 9928
refl 9883
law 9930
subst 9886 9883 9882 9929 9931
+ 622 674
s 9933
+ 9934 1
= 9935 3582
imp 9936 89
all 9937
imp 9938 89
+ 3587 9933
= 17 9940
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
imp 9939 9945
imp 9946 89
imp 9947 89
imp 3580 9948
imp 9949 89
imp 9950 89
imp 480 9951
imp 9952 89
imp 9953 89
imp 463 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
s 9810
= 841 1
+ 51 9812
s 9814
= 1 9966
= 9966 1
+ 9812 51
+ 51 288
+ 9970 51
= 9971 1
+ 51 9817
+ 51 9821
= 9974 246
refl 9973
law 9976
subst 9975 9817 9812 9820 9977
+ 9970 1
+ 51 3619
= 9979 9980
spec 5166 142 5167
spec 9981 51 9982
subst 9972 9973 9965 9978 9983
s 9812
= 1 9971
+ 9812 0
s 9987
+ 9970 0
s 9989
= 9990 208
add0 9812
law 9992
refl 9988
law 9994
subst 9991 9987 9812 9993 9995
addS 9812 0
law 9997
subst 9972 9988 9985 9996 9998
refl 9969
law 10000
subst 9986 9969 9985 9999 10001
= 9966 208
refl 9963
law 10004
subst 10003 9810 9812 9835 10005
subst 9968 9985 9969 10002 10006
subst 9968 9969 9965 9984 10007
subst 9967 9963 9965 10008 10005
= 841 208
refl 633
law 10011
subst 10010 332 9812 9837 10012
subst 9964 9985 9969 10002 10013
subst 9964 9969 9965 9984 10014
subst 9964 9965 9963 10009 10015
= 1599 5373
imp 10017 89
all 10018
imp 10019 89
+ 5378 288
= 17 10021
imp 10022 89
all 10023
imp 10024 89
imp 10025 89
imp 10020 10026
imp 10027 89
imp 10028 89
imp 5371 10029
imp 10030 89
imp 10031 89
imp 480 10032
imp 10033 89
imp 10034 89
imp 463 10035
imp 10036 89
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
all 10041
imp 10042 89
= 2158 2199
imp 10044 89
all 10045
imp 10046 89
+ 2204 674
= 17 10048
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
imp 10047 10053
imp 10054 89
imp 10055 89
imp 2197 10056
imp 10057 89
imp 10058 89
imp 480 10059
imp 10060 89
imp 10061 89
imp 463 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
all 10068
imp 10069 89
= 2493 2160
imp 10071 89
all 10072
imp 10073 89
+ 2165 622
= 17 10075
imp 10076 89
all 10077
imp 10078 89
imp 10079 89
imp 10074 10080
imp 10081 89
imp 10082 89
imp 2157 10083
imp 10084 89
imp 10085 89
imp 480 10086
imp 10087 89
imp 10088 89
imp 463 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
+ 622 127
s 10098
+ 10099 1
= 10100 6824
imp 10101 89
all 10102
imp 10103 89
+ 6829 10098
= 17 10105
imp 10106 89
all 10107
imp 10108 89
imp 10109 89
imp 10104 10110
imp 10111 89
imp 10112 89
imp 6821 10113
imp 10114 89
imp 10115 89
imp 480 10116
imp 10117 89
imp 10118 89
imp 463 10119
imp 10120 89
imp 10121 89
all 10122
imp 10123 89
imp 10124 89
all 10125
imp 10126 89
imp 6987 10127
imp 10097 10128
= 526 6866
imp 10130 89
all 10131
imp 10132 89
+ 6871 127
= 17 10134
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
imp 10133 10139
imp 10140 89
imp 10141 89
imp 6864 10142
imp 10143 89
imp 10144 89
imp 480 10145
imp 10146 89
imp 10147 89
imp 463 10148
imp 10149 89
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
= 1566 6905
imp 10157 89
all 10158
imp 10159 89
+ 6910 1564
= 17 10161
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
imp 10160 10166
imp 10167 89
imp 10168 89
imp 6902 10169
imp 10170 89
imp 10171 89
imp 480 10172
imp 10173 89
imp 10174 89
imp 463 10175
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
all 10181
imp 10182 89
imp 10156 10183
imp 3538 10184
all 10185
spec 1597 142 2475
spec 10186 127 10187
spec 10129 17 10188
mp 10070 10189 2475
mp 10043 10190 2475
subst 9962 633 9963 10016 10191
subst 9881 9882 9883 9932 10192
mp 9726 9841 10193
intro 10194
intro 10195
intro 10196
gen 10197
gen 10198
mp 9733 9734 10199
+ 2287 706
s 10201
= 482 10202
imp 10203 89
all 10204
imp 10205 89
imp 10206 521
all 10207
all 10208
all 10209
* 762 288
+ 10211 1713
s 10212
+ 10213 1
+ 665 675
s 10215
s 10216
* 10217 5
s 10218
= 10214 10219
imp 10220 89
all 10221
imp 10222 89
* 1 10219
+ 10224 10212
= 17 10225
imp 10226 89
all 10227
imp 10228 89
imp 10229 89
imp 10223 10230
imp 10231 89
imp 10232 89
imp 10210 10233
imp 10234 89
imp 10235 89
imp 480 10236
imp 10237 89
imp 10238 89
imp 463 10239
imp 10240 89
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
s 10202
= 482 10248
imp 10249 89
all 10250
imp 10251 89
imp 10252 521
all 10253
all 10254
all 10255
* 762 142
+ 288 142
* 622 10258
+ 10257 10259
s 10260
+ 10261 1
s 10217
* 10263 5
s 10264
= 10262 10265
imp 10266 89
all 10267
imp 10268 89
* 1 10265
+ 10270 10260
= 17 10271
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
imp 10269 10276
imp 10277 89
imp 10278 89
imp 10256 10279
imp 10280 89
imp 10281 89
imp 480 10282
imp 10283 89
imp 10284 89
imp 463 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
imp 10247 10294
imp 10295 89
+ 2287 665
s 10297
= 482 10298
imp 10299 89
all 10300
imp 10301 89
imp 10302 521
all 10303
all 10304
all 10305
* 622 288
+ 4712 10307
s 10308
+ 10309 1
+ 665 674
s 10311
s 10312
* 10313 5
s 10314
= 10310 10315
imp 10316 89
all 10317
imp 10318 89
* 1 10315
+ 10320 10308
= 17 10321
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
imp 10319 10326
imp 10327 89
imp 10328 89
imp 10306 10329
imp 10330 89
imp 10331 89
imp 480 10332
imp 10333 89
imp 10334 89
imp 463 10335
imp 10336 89
imp 10337 89
all 10338
imp 10339 89
imp 10340 89
all 10341
imp 10342 89
s 10298
= 482 10344
imp 10345 89
all 10346
imp 10347 89
imp 10348 521
all 10349
all 10350
all 10351
+ 127 288
* 622 10353
+ 10211 10354
s 10355
+ 10356 1
s 10313
* 10358 5
s 10359
= 10357 10360
imp 10361 89
all 10362
imp 10363 89
* 1 10360
+ 10365 10355
= 17 10366
imp 10367 89
all 10368
imp 10369 89
imp 10370 89
imp 10364 10371
imp 10372 89
imp 10373 89
imp 10352 10374
imp 10375 89
imp 10376 89
imp 480 10377
imp 10378 89
imp 10379 89
imp 463 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
imp 10388 89
imp 10343 10389
imp 10390 89
+ 2481 2655
s 10392
= 482 10393
imp 10394 89
all 10395
imp 10396 89
imp 10397 521
all 10398
all 10399
all 10400
+ 2189 623
s 10402
s 10403
* 10404 5
s 10405
= 526 10406
imp 10407 89
all 10408
imp 10409 89
* 1 10406
+ 10411 127
= 17 10412
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
imp 10410 10417
imp 10418 89
imp 10419 89
imp 10401 10420
imp 10421 89
imp 10422 89
imp 480 10423
imp 10424 89
imp 10425 89
imp 463 10426
imp 10427 89
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
* 142 42
+ 7642 10435
+ 7642 1504
+ 1714 7642
= 1 10438
+ 1714 1473
* 288 6608
+ 1714 10441
= 10440 10442
refl 10436
law 10444
subst 10443 42 5 6946 10445
refl 10437
law 10447
subst 10439 10437 10436 10446 10448
* 665 674
+ 142 674
* 762 10451
+ 10450 10452
s 10453
+ 10454 1
= 10455 3582
imp 10456 89
all 10457
imp 10458 89
+ 3587 10453
= 17 10460
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
imp 10459 10465
imp 10466 89
imp 10467 89
imp 3580 10468
imp 10469 89
imp 10470 89
imp 480 10471
imp 10472 89
imp 10473 89
imp 463 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
+ 674 127
s 10483
s 10484
+ 674 354
s 10486
+ 622 142
s 10488
s 10489
= 10490 1
+ 127 674
+ 51 10492
+ 51 10493
+ 622 332
s 10495
= 1 10496
= 10496 1
+ 10493 51
+ 142 622
+ 51 10500
+ 10501 51
= 10502 1
+ 10492 51
+ 51 10504
+ 10500 51
+ 51 10506
= 10507 246
= 10506 1
+ 51 674
+ 127 10510
+ 142 246
+ 51 143
= 10512 10513
+ 288 8
+ 5 3619
= 10515 10516
all 10517
spec 34 127 2475
spec 10518 51 10519
spec 10514 674 10520
+ 674 51
+ 127 10522
+ 622 51
+ 142 10524
= 10525 143
spec 4398 51 4399
refl 10523
law 10528
subst 10526 10522 10510 10527 10529
+ 10500 1
+ 142 4384
= 10531 10532
+ 1094 1
= 10534 10515
all 10535
spec 23 127 2475
spec 10536 674 10537
spec 10533 51 10538
subst 10509 10523 10511 10530 10539
subst 10509 10511 10493 10521 10540
refl 10505
law 10542
subst 10508 10504 10493 10541 10543
+ 10501 1
+ 51 10531
= 10545 10546
spec 5166 10492 5167
spec 10547 51 10548
subst 10503 10505 10494 10544 10549
s 10493
= 1 10502
+ 10493 0
s 10553
+ 10501 0
s 10555
= 10556 208
add0 10493
law 10558
refl 10554
law 10560
subst 10557 10553 10493 10559 10561
addS 10493 0
law 10563
subst 10503 10554 10551 10562 10564
refl 10499
law 10566
subst 10552 10499 10551 10565 10567
= 10496 208
= 10495 1
+ 674 4423
+ 622 9812
= 10572 1
+ 51 10483
+ 51 10488
= 10575 246
spec 4398 127 4399
refl 10574
law 10578
subst 10576 10483 10492 10577 10579
+ 622 246
+ 51 4384
= 10581 10582
spec 4415 51 4416
spec 10583 127 10584
subst 10573 10574 10493 10580 10585
= 10495 4384
= 332 1
spec 9899 51 9900
= 1 9817
= 9817 1
= 9810 208
refl 4467
law 10593
subst 10592 4466 127 6390 10594
addS 127 0
law 10596
subst 10591 4467 354 10595 10597
refl 4461
law 10599
subst 10590 4461 354 10598 10600
subst 10588 4461 4423 10589 10601
refl 10486
law 10603
subst 10587 354 4423 10602 10604
subst 10570 10571 10493 10586 10605
refl 10487
law 10607
subst 10569 10486 10493 10606 10608
subst 10498 10551 10499 10568 10609
subst 10498 10499 10494 10550 10610
subst 10497 10487 10494 10611 10608
= 10490 208
= 10489 1
s 10492
= 1 10506
+ 10492 0
s 10617
+ 10500 0
s 10619
= 10620 208
add0 10492
law 10622
refl 10618
law 10624
subst 10621 10617 10492 10623 10625
addS 10492 0
law 10627
subst 10509 10618 10615 10626 10628
refl 10504
law 10630
subst 10616 10504 10615 10629 10631
= 10489 208
refl 10484
law 10634
subst 10633 10483 10492 10577 10635
subst 10614 10615 10504 10632 10636
subst 10614 10504 10493 10541 10637
refl 10485
law 10639
subst 10613 10484 10493 10638 10640
subst 10491 10551 10499 10568 10641
subst 10491 10499 10494 10550 10642
subst 10491 10494 10487 10612 10643
mp 10388 2475 2475
intro 10645
intro 10646
mp 10390 2475 10647
intro 10648
dne 10649
subst 10482 10485 10487 10644 10650
subst 10434 10436 10437 10449 10651
mp 10247 2475 10652
s 10393
= 482 10654
imp 10655 89
all 10656
imp 10657 89
imp 10658 521
all 10659
all 10660
all 10661
s 10404
* 10663 5
s 10664
= 526 10665
imp 10666 89
all 10667
imp 10668 89
* 1 10665
+ 10670 127
= 17 10671
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
imp 10669 10676
imp 10677 89
imp 10678 89
imp 10662 10679
imp 10680 89
imp 10681 89
imp 480 10682
imp 10683 89
imp 10684 89
imp 463 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
+ 1473 161
+ 10694 10436
* 142 18
+ 1471 10696
* 288 9882
+ 7272 10698
= 1 10699
* 288 128
+ 5958 10701
+ 4683 5403
+ 10703 10442
= 10702 10704
* 674 6608
+ 127 6608
* 288 10707
+ 10706 10708
= 10709 1
+ 2042 2037
+ 2042 10711
+ 4826 10712
+ 7814 10713
= 1 10704
= 10704 1
+ 4826 2042
+ 7814 10711
+ 10717 10718
+ 3677 7485
* 5 288
+ 7485 7480
+ 10721 10722
+ 10720 10723
= 10724 1
+ 7814 10712
+ 4826 10726
+ 10721 1
+ 3677 10728
+ 10721 5951
= 10729 10730
+ 4331 8
+ 5 5928
= 10732 10733
all 10734
spec 34 4826 2475
spec 10735 7814 10736
spec 10731 10712 10737
+ 2042 10718
+ 4826 10739
+ 7485 10723
+ 3677 10741
= 10742 5951
+ 7485 10728
+ 7485 1
+ 10721 10745
= 10744 10746
+ 7495 8
+ 7495 1
+ 5 10749
= 10748 10750
all 10751
spec 34 2042 2475
spec 10752 7814 10753
spec 10747 10711 10754
refl 10740
law 10756
subst 10743 10739 10726 10755 10757
+ 10720 1
+ 3677 10745
= 10759 10760
+ 4331 5
+ 10762 1
= 10763 10732
all 10764
spec 23 4826 2475
spec 10765 2042 10766
spec 10761 10718 10767
subst 10725 10740 10727 10758 10768
subst 10725 10727 10714 10738 10769
+ 10717 10436
+ 10720 10442
= 10772 10759
= 10442 1
+ 7814 2042
+ 2037 10775
+ 10721 7485
+ 7480 10777
= 10778 1
+ 2037 2042
+ 7814 10780
+ 7480 7485
+ 10721 10782
= 10783 10728
+ 7480 1
+ 1 7480
= 10785 10786
spec 15 2037 2475
spec 10787 2042 10788
refl 10781
law 10790
subst 10784 10780 10711 10789 10791
+ 7480 10728
+ 10721 10785
= 10793 10794
+ 7490 8
+ 7490 1
+ 5 10797
= 10796 10798
all 10799
spec 34 2037 2475
spec 10800 7814 10801
spec 10795 2042 10802
subst 10779 10781 10718 10792 10803
+ 2037 10435
+ 7480 10441
= 10806 10785
= 10441 1
+ 1506 161
+ 1471 5403
= 10810 1
+ 7814 161
+ 10721 5403
= 10813 10728
refl 10812
law 10815
subst 10814 161 2042 7791 10816
+ 1 5403
= 10810 10818
spec 7789 1 7790
refl 10809
law 10821
subst 10819 1506 7814 10820 10822
subst 10811 10812 10775 10817 10823
* 288 8
+ 1471 1473
= 10825 10826
* 674 8
+ 4683 5958
= 10828 10829
all 10830
spec 74 142 2475
spec 10831 1 10832
spec 10827 17 10833
subst 10808 10809 10775 10824 10834
refl 10805
law 10836
subst 10807 10435 10775 10835 10837
+ 1 10441
= 10442 10839
spec 5960 17 5961
subst 10840 7642 2037 10841 10445
subst 10774 10805 10776 10838 10842
subst 10774 10776 10718 10804 10843
refl 10771
law 10845
subst 10773 10436 10718 10844 10846
+ 1 10442
= 10704 10848
= 10703 1
+ 4826 161
+ 3677 5403
= 10852 5951
refl 10851
law 10854
subst 10853 161 2042 7791 10855
= 10703 10818
refl 10694
law 10858
subst 10857 1473 4826 5962 10859
subst 10850 10851 10717 10856 10860
refl 10695
law 10862
subst 10849 10694 10717 10861 10863
subst 10716 10771 10719 10847 10864
subst 10716 10719 10714 10770 10865
subst 10715 10695 10714 10866 10863
+ 4826 2037
+ 2042 2042
+ 7814 10869
+ 10868 10870
+ 3677 7480
+ 7485 7485
+ 10721 10873
+ 10872 10874
= 10875 1
+ 2037 10870
+ 4826 10877
+ 7480 10874
+ 3677 10879
= 10880 5951
= 10879 1
+ 2037 10869
+ 7814 10883
+ 7480 10873
+ 10721 10885
= 10886 10728
= 10885 1
+ 2042 10780
+ 7485 10782
= 10890 10745
refl 10889
law 10892
subst 10891 10780 10711 10789 10893
+ 7480 10745
+ 7485 10785
= 10895 10896
spec 10800 2042 10801
spec 10897 2042 10898
subst 10888 10889 10712 10894 10899
refl 10884
law 10901
subst 10887 10883 10712 10900 10902
spec 10795 10869 10802
subst 10882 10884 10726 10903 10904
refl 10878
law 10906
subst 10881 10877 10726 10905 10907
+ 10872 1
+ 3677 10785
= 10909 10910
spec 10765 2037 10766
spec 10911 10870 10912
subst 10876 10878 10727 10908 10913
subst 10876 10727 10714 10738 10914
+ 17 42
* 142 10916
+ 10868 10917
+ 10872 10708
= 10919 10909
= 10708 1
+ 17 17
+ 1 10922
* 142 10923
+ 127 127
+ 5 10925
* 288 10926
= 10927 1
* 142 10922
+ 1506 10929
* 288 10925
+ 1471 10931
= 10932 1
+ 7814 10929
+ 10721 10931
= 10935 10728
= 10931 1
+ 161 161
+ 5403 5403
= 10939 1
+ 2042 161
+ 7485 5403
= 10942 10745
refl 10941
law 10944
subst 10943 161 2042 7791 10945
= 10939 10818
refl 10938
law 10948
subst 10947 161 2042 7791 10949
subst 10940 10941 10869 10946 10950
+ 5403 1473
= 10701 10952
spec 10831 17 10832
spec 10953 17 10954
subst 10937 10938 10869 10951 10955
refl 10934
law 10957
subst 10936 10929 10869 10956 10958
+ 1 10931
= 10932 10960
refl 10930
law 10962
subst 10961 1506 7814 10820 10963
subst 10933 10934 10870 10959 10964
spec 10827 10922 10833
subst 10928 10930 10870 10965 10966
= 10708 1473
+ 127 8
+ 5 128
= 10969 10970
spec 5106 1 5107
spec 10971 17 10972
refl 10917
law 10974
subst 10968 10916 10923 10973 10975
subst 10921 10924 10870 10967 10976
refl 10918
law 10978
subst 10920 10917 10870 10977 10979
+ 1 10708
= 10709 10981
* 288 42
= 10706 1
+ 1473 7642
+ 4683 1714
= 10986 1
+ 4826 7642
+ 3677 1714
= 10989 5951
refl 10988
law 10991
subst 10990 7642 2037 10841 10992
+ 1 1714
= 10986 10994
refl 10985
law 10996
subst 10995 1473 4826 5962 10997
subst 10987 10988 10868 10993 10998
* 622 8
+ 6149 4811
= 11000 11001
all 11002
spec 74 288 2475
spec 11003 1 11004
spec 10830 17 11005
subst 10984 10985 10868 10999 11006
+ 10983 10917
refl 11008
law 11009
subst 10982 10983 10868 11007 11010
subst 10710 10918 10871 10980 11011
subst 10710 10871 10714 10915 11012
subst 10710 10714 10695 10867 11013
subst 10705 42 5 6946 11014
refl 10697
law 11016
subst 10700 10697 10695 11015 11017
* 762 674
+ 4738 11019
+ 11020 10453
s 11021
+ 11022 1
= 11023 3582
imp 11024 89
all 11025
imp 11026 89
+ 3587 11021
= 17 11028
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
imp 11027 11033
imp 11034 89
imp 11035 89
imp 3580 11036
imp 11037 89
imp 11038 89
imp 480 11039
imp 11040 89
imp 11041 89
imp 463 11042
imp 11043 89
imp 11044 89
all 11045
imp 11046 89
imp 11047 89
all 11048
imp 11049 89
s 10485
s 10487
s 10490
= 11053 1
+ 51 10494
s 10496
= 1 11056
= 11056 1
+ 10494 51
+ 51 10501
+ 11060 51
= 11061 1
+ 51 10499
+ 51 10502
= 11064 246
refl 11063
law 11066
subst 11065 10499 10494 10550 11067
+ 11060 1
+ 51 10545
= 11069 11070
spec 5166 10493 5167
spec 11071 51 11072
subst 11062 11063 11055 11068 11073
s 10494
= 1 11061
+ 10494 0
s 11077
+ 11060 0
s 11079
= 11080 208
add0 10494
law 11082
refl 11078
law 11084
subst 11081 11077 10494 11083 11085
addS 10494 0
law 11087
subst 11062 11078 11075 11086 11088
refl 11059
law 11090
subst 11076 11059 11075 11089 11091
= 11056 208
refl 11052
law 11094
subst 11093 10487 10494 10611 11095
subst 11058 11075 11059 11092 11096
subst 11058 11059 11055 11074 11097
subst 11057 11052 11055 11098 11095
= 11053 208
refl 11051
law 11101
subst 11100 10485 10494 10643 11102
subst 11054 11075 11059 11092 11103
subst 11054 11059 11055 11074 11104
subst 11054 11055 11052 11099 11105
+ 2481 2189
s 11107
= 482 11108
imp 11109 89
all 11110
imp 11111 89
imp 11112 521
all 11113
all 11114
all 11115
s 11020
+ 11117 1
+ 2189 622
s 11119
s 11120
* 11121 5
s 11122
= 11118 11123
imp 11124 89
all 11125
imp 11126 89
* 1 11123
+ 11128 11020
= 17 11129
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
imp 11127 11134
imp 11135 89
imp 11136 89
imp 11116 11137
imp 11138 89
imp 11139 89
imp 480 11140
imp 11141 89
imp 11142 89
imp 463 11143
imp 11144 89
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
all 11149
imp 11150 89
s 11108
= 482 11152
imp 11153 89
all 11154
imp 11155 89
imp 11156 521
all 11157
all 11158
all 11159
s 11121
* 11161 5
s 11162
= 526 11163
imp 11164 89
all 11165
imp 11166 89
* 1 11163
+ 11168 127
= 17 11169
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
imp 11167 11174
imp 11175 89
imp 11176 89
imp 11160 11177
imp 11178 89
imp 11179 89
imp 480 11180
imp 11181 89
imp 11182 89
imp 463 11183
imp 11184 89
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
all 11189
imp 11190 89
s 11152
= 482 11192
imp 11193 89
all 11194
imp 11195 89
imp 11196 521
all 11197
all 11198
all 11199
+ 11020 127
s 11201
+ 11202 1
s 11161
* 11204 5
s 11205
= 11203 11206
imp 11207 89
all 11208
imp 11209 89
* 1 11206
+ 11211 11201
= 17 11212
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
imp 11210 11217
imp 11218 89
imp 11219 89
imp 11200 11220
imp 11221 89
imp 11222 89
imp 480 11223
imp 11224 89
imp 11225 89
imp 463 11226
imp 11227 89
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 11191 11234
imp 11151 11235
+ 2482 1702
s 11237
= 482 11238
imp 11239 89
all 11240
imp 11241 89
imp 11242 521
all 11243
all 11244
all 11245
* 1751 5
s 11247
= 333 11248
imp 11249 89
all 11250
imp 11251 89
* 1 11248
+ 11253 142
= 17 11254
imp 11255 89
all 11256
imp 11257 89
imp 11258 89
imp 11252 11259
imp 11260 89
imp 11261 89
imp 11246 11262
imp 11263 89
imp 11264 89
imp 480 11265
imp 11266 89
imp 11267 89
imp 463 11268
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
all 11274
imp 11275 89
s 11238
= 482 11277
imp 11278 89
all 11279
imp 11280 89
imp 11281 521
all 11282
all 11283
all 11284
s 1751
* 11286 5
s 11287
= 526 11288
imp 11289 89
all 11290
imp 11291 89
* 1 11288
+ 11293 127
= 17 11294
imp 11295 89
all 11296
imp 11297 89
imp 11298 89
imp 11292 11299
imp 11300 89
imp 11301 89
imp 11285 11302
imp 11303 89
imp 11304 89
imp 480 11305
imp 11306 89
imp 11307 89
imp 463 11308
imp 11309 89
imp 11310 89
all 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
s 11277
= 482 11317
imp 11318 89
all 11319
imp 11320 89
imp 11321 521
all 11322
all 11323
all 11324
s 11286
* 11326 5
s 11327
= 1566 11328
imp 11329 89
all 11330
imp 11331 89
* 1 11328
+ 11333 1564
= 17 11334
imp 11335 89
all 11336
imp 11337 89
imp 11338 89
imp 11332 11339
imp 11340 89
imp 11341 89
imp 11325 11342
imp 11343 89
imp 11344 89
imp 480 11345
imp 11346 89
imp 11347 89
imp 463 11348
imp 11349 89
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
all 11354
imp 11355 89
imp 11316 11356
imp 11276 11357
all 11358
spec 1597 10484 2475
spec 11359 10694 11360
spec 11236 10436 11361
mp 10343 2475 2475
intro 11363
intro 11364
mp 10390 2475 11365
intro 11366
dne 11367
mp 10343 11362 11368
mp 10388 11369 10650
subst 11050 11051 11052 11106 11370
subst 10693 10695 10697 11018 11371
mp 10293 10653 11372
intro 11373
intro 11374
+ 4738 4712
s 11376
+ 11377 1
= 11378 11123
imp 11379 89
all 11380
imp 11381 89
+ 11128 11376
= 17 11383
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
imp 11382 11388
imp 11389 89
imp 11390 89
imp 11116 11391
imp 11392 89
imp 11393 89
imp 480 11394
imp 11395 89
imp 11396 89
imp 463 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
all 11403
imp 11404 89
* 762 1564
+ 6028 11406
s 11407
+ 11408 1
= 11409 11163
imp 11410 89
all 11411
imp 11412 89
+ 11168 11407
= 17 11414
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
imp 11413 11419
imp 11420 89
imp 11421 89
imp 11160 11422
imp 11423 89
imp 11424 89
imp 480 11425
imp 11426 89
imp 11427 89
imp 463 11428
imp 11429 89
imp 11430 89
all 11431
imp 11432 89
imp 11433 89
all 11434
imp 11435 89
imp 11436 89
imp 11405 11437
imp 11438 89
imp 5401 11439
imp 5363 11440
* 2189 142
+ 11442 6028
s 11443
+ 11444 1
= 11445 11248
imp 11446 89
all 11447
imp 11448 89
+ 11253 11443
= 17 11450
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
imp 11449 11455
imp 11456 89
imp 11457 89
imp 11246 11458
imp 11459 89
imp 11460 89
imp 480 11461
imp 11462 89
imp 11463 89
imp 463 11464
imp 11465 89
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
all 11470
imp 11471 89
* 665 1564
+ 5295 11473
s 11474
+ 11475 1
= 11476 11288
imp 11477 89
all 11478
imp 11479 89
+ 11293 11474
= 17 11481
imp 11482 89
all 11483
imp 11484 89
imp 11485 89
imp 11480 11486
imp 11487 89
imp 11488 89
imp 11285 11489
imp 11490 89
imp 11491 89
imp 480 11492
imp 11493 89
imp 11494 89
imp 463 11495
imp 11496 89
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
all 11501
imp 11502 89
imp 11503 89
imp 11472 11504
imp 11505 89
imp 6987 11506
imp 6309 11507
all 11508
spec 11509 1 2475
spec 11441 17 11510
mp 6558 11511 2475
mp 6677 11512 2475
mp 10391 11375 11513
mp 10296 2475 11514
intro 11515
gen 11516
mp 6560 6561 11517
intro 11518
dne 11519
intro 11520
intro 11521
gen 11522
gen 11523
intro 11524
gen 11525
mp 9636 10200 11526
intro 11527
intro 11528
gen 11529
gen 11530
gen 11531
mp 1808 9544 11532
intro 11533
s 10258
+ 11535 1
= 11536 1665
imp 11537 89
all 11538
imp 11539 89
+ 1670 10258
= 17 11541
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
imp 11540 11546
imp 11547 89
imp 11548 89
imp 1662 11549
imp 11550 89
imp 11551 89
imp 480 11552
imp 11553 89
imp 11554 89
imp 463 11555
imp 11556 89
imp 11557 89
all 11558
imp 11559 89
imp 11560 89
all 11561
imp 11562 89
= 333 6716
imp 11564 89
all 11565
imp 11566 89
+ 6721 142
= 17 11568
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
imp 11567 11573
imp 11574 89
imp 11575 89
imp 6713 11576
imp 11577 89
imp 11578 89
imp 480 11579
imp 11580 89
imp 11581 89
imp 463 11582
imp 11583 89
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
imp 6744 119
imp 11590 11591
= 333 6824
imp 11593 89
all 11594
imp 11595 89
+ 6829 142
= 17 11597
imp 11598 89
all 11599
imp 11600 89
imp 11601 89
imp 11596 11602
imp 11603 89
imp 11604 89
imp 6821 11605
imp 11606 89
imp 11607 89
imp 480 11608
imp 11609 89
imp 11610 89
imp 463 11611
imp 11612 89
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
all 11617
imp 11618 89
imp 6852 119
imp 11619 11620
all 11621
spec 831 481 2475
spec 11622 1 11623
spec 11592 18 11624
mp 1693 11625 2475
+ 10484 1
= 11627 6716
imp 11628 89
all 11629
imp 11630 89
+ 6721 10483
= 17 11632
imp 11633 89
all 11634
imp 11635 89
imp 11636 89
imp 11631 11637
imp 11638 89
imp 11639 89
imp 6713 11640
imp 11641 89
imp 11642 89
imp 480 11643
imp 11644 89
imp 11645 89
imp 463 11646
imp 11647 89
imp 11648 89
all 11649
imp 11650 89
imp 11651 89
all 11652
imp 11653 89
imp 5401 11654
imp 10070 11655
= 1566 6824
imp 11657 89
all 11658
imp 11659 89
+ 6829 1564
= 17 11661
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
imp 11660 11666
imp 11667 89
imp 11668 89
imp 6821 11669
imp 11670 89
imp 11671 89
imp 480 11672
imp 11673 89
imp 11674 89
imp 463 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
imp 6987 11683
imp 6309 11684
all 11685
spec 1597 127 2475
spec 11686 17 11687
spec 11656 5 11688
mp 1626 11689 2475
mp 1653 11690 2475
mp 11563 11626 11691
intro 11692
intro 11693
intro 11694
gen 11695
gen 11696
gen 11697
gen 11698
mp 1701 11534 11699
intro 11700
= 1343 1665
imp 11702 89
all 11703
imp 11704 89
+ 1670 1341
= 17 11706
imp 11707 89
all 11708
imp 11709 89
imp 11710 89
imp 11705 11711
imp 11712 89
imp 11713 89
imp 1662 11714
imp 11715 89
imp 11716 89
imp 480 11717
imp 11718 89
imp 11719 89
imp 463 11720
imp 11721 89
imp 11722 89
all 11723
imp 11724 89
imp 11725 89
all 11726
imp 11727 89
imp 11728 89
imp 6558 11729
imp 11730 89
imp 11731 89
all 11732
= 1343 6716
imp 11734 89
all 11735
imp 11736 89
+ 6721 1341
= 17 11738
imp 11739 89
all 11740
imp 11741 89
imp 11742 89
imp 11737 11743
imp 11744 89
imp 11745 89
imp 6713 11746
imp 11747 89
imp 11748 89
imp 480 11749
imp 11750 89
imp 11751 89
imp 463 11752
imp 11753 89
imp 11754 89
all 11755
imp 11756 89
imp 11757 89
all 11758
imp 11759 89
imp 11760 89
imp 3471 11761
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
imp 745 11766
spec 1382 17 2475
spec 11767 1 11768
mp 898 11769 2475
s 10353
+ 11771 1
= 11772 6716
imp 11773 89
all 11774
imp 11775 89
+ 6721 10353
= 17 11777
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
imp 11776 11782
imp 11783 89
imp 11784 89
imp 6713 11785
imp 11786 89
imp 11787 89
imp 480 11788
imp 11789 89
imp 11790 89
imp 463 11791
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
imp 11796 89
all 11797
imp 11798 89
imp 3471 119
imp 5363 11800
imp 3498 119
imp 6309 11802
all 11803
spec 831 127 2475
spec 11804 1 11805
spec 11801 17 11806
mp 6558 2475 2475
intro 11808
intro 11809
mp 11730 2475 11810
intro 11811
dne 11812
mp 6558 11807 11813
mp 1626 11814 2475
mp 11728 2475 2475
intro 11816
intro 11817
mp 11730 2475 11818
intro 11819
dne 11820
subst 11799 1 17 11815 11821
mp 11563 2475 11822
intro 11823
gen 11824
mp 11733 11770 11825
intro 11826
dne 11827
intro 11828
intro 11829
gen 11830
gen 11831
gen 11832
mp 1598 11701 11833
intro 11834
spec 1468 5 7023
+ 288 950
= 7049 11837
imp 11838 89
all 11839
imp 11840 89
imp 11841 89
all 11842
imp 11843 89
imp 7063 7056
imp 11844 11845
+ 288 1504
= 11847 1516
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
all 11852
imp 11853 89
= 11847 1507
imp 11855 89
all 11856
imp 11857 89
imp 11858 89
all 11859
imp 11860 89
imp 1514 11861
imp 11854 11862
all 11863
spec 1501 5 7084
spec 11864 17 11865
spec 11846 0 11866
= 1459 11837
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
all 11872
imp 11873 89
imp 7063 11874
spec 1525 17 7097
spec 11875 5 11876
imp 7141 7063
imp 4567 11878
spec 7129 17 7131
spec 11879 5 11880
mp 1546 2475 2475
intro 11882
intro 11883
mp 1548 2475 11884
intro 11885
dne 11886
mp 1545 11887 7208
intro 11888
dne 11889
mp 296 11881 11890
mp 1481 11891 2475
mp 7040 11877 11892
mp 7095 11867 11893
spec 1538 17 7169
mp 1548 2475 7229
intro 11896
dne 11897
mp 300 11895 11898
mp 7022 11894 11899
mp 7032 11836 11900
mp 275 2475 11901
mp 296 2475 11890
imp 2027 300
imp 292 11904
all 11905
imp 11906 89
imp 4567 11907
imp 11908 89
imp 11909 89
imp 283 11910
mp 11909 2475 2475
intro 11912
intro 11913
mp 11911 2475 11914
intro 11915
dne 11916
mp 11906 2475 2475
intro 11918
intro 11919
mp 11908 11917 11920
intro 11921
dne 11922
spec 11905 1 11923
+ 288 69
= 11925 7015
imp 11926 89
all 11927
imp 11928 89
imp 11929 89
all 11930
imp 11931 89
spec 1468 127 7023
= 11925 7088
imp 11934 89
all 11935
imp 11936 89
imp 11937 89
all 11938
imp 11939 89
+ 674 163
= 11941 11837
imp 11942 89
all 11943
imp 11944 89
imp 11945 89
all 11946
imp 11947 89
= 11941 6595
imp 11949 89
all 11950
imp 11951 89
imp 11952 89
all 11953
imp 11954 89
imp 7063 11955
imp 11948 11956
+ 622 1504
= 11958 1516
imp 11959 89
all 11960
imp 11961 89
imp 11962 89
all 11963
imp 11964 89
= 11958 1507
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
all 11970
imp 11971 89
imp 1514 11972
imp 11965 11973
all 11974
spec 1501 127 7084
spec 11975 17 11976
spec 11957 0 11977
+ 288 70
= 7014 11979
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
all 11984
imp 11985 89
spec 11875 127 11876
= 8351 7119
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
imp 11994 7063
imp 7292 11995
= 950 622
imp 11997 89
all 11998
imp 11999 89
+ 127 4701
+ 17 4703
= 12001 12002
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
all 12007
imp 12008 89
imp 12009 1514
imp 12000 12010
all 12011
spec 1535 142 7130
spec 12012 17 12013
spec 11996 127 12014
mp 292 12015 2475
= 6150 7119
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
+ 674 4811
= 7152 12024
imp 12025 89
all 12026
imp 12027 89
imp 12028 89
all 12029
imp 12030 89
imp 12023 12031
+ 17 4701
= 12033 6179
imp 12034 89
all 12035
imp 12036 89
imp 12037 89
all 12038
imp 12039 89
imp 12009 12040
all 12041
spec 1526 142 2475
spec 12042 127 12043
spec 12032 17 12044
mp 6138 12045 2475
mp 8348 12016 12046
mp 11986 11987 12047
mp 11940 11978 12048
mp 300 11895 2475
mp 7022 12049 12050
mp 11932 11933 12051
mp 296 11924 12052
mp 292 12053 2475
intro 12054
intro 12055
gen 12056
mp 1551 11903 12057
intro 12058
mp 1554 11902 12059
intro 12060
intro 12061
intro 12062
gen 12063
gen 12064
gen 12065
gen 12066
mp 1563 11835 12067
intro 12068
+ 0 1506
= 1505 12070
imp 12071 89
all 12072
imp 12073 89
imp 12074 89
all 12075
imp 12076 89
= 6610 1460
imp 12078 89
all 12079
imp 12080 89
spec 12075 0 2475
= 6604 7015
spec 12079 1 2475
= 163 1
+ 0 163
= 1 12086
= 12086 1
+ 0 7426
spec 3 7426 2475
= 12086 2
refl 7015
law 12092
subst 12091 70 7426 7433 12093
subst 12088 12089 7426 12090 12094
subst 12087 7015 7426 12095 12093
subst 12085 7426 7015 12096 7433
subst 7429 70 5 2475 7435
subst 1925 70 7015 12097 12098
subst 6612 5 7015 12099 6622
mp 12083 12084 12100
intro 12101
mp 12081 12082 12102
intro 12103
mp 12077 2475 12104
intro 12105
gen 12106
mp 260 2475 12107
intro 12108
dne 12109
intro 12110
gen 12111
gen 12112
mp 1540 12069 12113
intro 12114
+ 127 5958
= 7108 12116
imp 12117 89
all 12118
imp 12119 89
imp 12120 89
all 12121
imp 12122 89
+ 142 4811
= 8351 12124
imp 12125 89
all 12126
imp 12127 89
imp 12128 89
all 12129
imp 12130 89
+ 674 4701
+ 288 4703
= 12132 12133
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
* 622 995
+ 288 12141
= 12142 12124
imp 12143 89
all 12144
imp 12145 89
spec 12138 69 2475
* 674 69
+ 142 12148
* 674 70
+ 127 12150
= 12149 12151
spec 12144 70 2475
= 12142 1
* 7272 5
+ 142 12155
* 1760 17
+ 288 12157
= 12158 1
+ 288 7272
= 12160 1
= 7108 1
+ 127 7649
* 1760 5
+ 142 12164
= 12165 1
* 17 674
* 1 12167
+ 12168 127
* 622 163
+ 142 12170
= 1 12171
= 12171 1
+ 127 12168
spec 9899 12168 9900
= 12171 143
= 12170 1
* 674 7426
* 622 7527
= 12179 1
* 1 7272
* 5 1760
= 12182 59
spec 5936 17 5937
refl 12181
law 12185
subst 12183 7272 12167 12184 12186
* 5959 17
* 5 622
* 12189 1
* 5 4811
= 12190 12191
spec 85 674 7911
spec 12192 17 12193
* 5958 17
* 6149 127
= 12196 7430
spec 5936 1 5937
refl 12195
law 12199
subst 12197 5958 5959 12198 12200
= 1 12196
* 6149 1
* 622 59
= 12203 12204
* 4701 1
* 762 59
= 12206 12207
all 12208
spec 86 674 2475
spec 12209 1 12210
spec 12205 17 12211
subst 12202 12195 12178 12212 12200
subst 12180 12195 12188 12201 12213
subst 12180 12188 12181 12194 12214
subst 12180 12181 12168 12187 12215
= 12170 4811
refl 12150
law 12218
subst 12217 70 7426 7433 12219
subst 12177 12178 12168 12216 12220
refl 12151
law 12222
subst 12176 12150 12168 12221 12223
subst 12173 12174 12169 12175 12224
subst 12172 12151 12169 12225 12223
= 12165 143
= 12164 1
* 12167 1
* 127 622
* 12230 5
= 12231 1
* 17 5959
* 127 12189
= 12234 1
* 7426 674
spec 7940 674 7941
* 70 674
* 163 622
= 12239 5935
refl 12238
law 12241
subst 12240 70 7426 7433 12242
= 1 12239
spec 7807 674 7951
subst 12244 12238 12233 12245 12242
subst 12235 12238 12236 12243 12246
subst 12235 12236 12168 12237 12247
* 17 5958
* 127 6149
= 12250 950
refl 12249
law 12252
subst 12251 5958 5959 12198 12253
* 12230 1
* 127 4811
= 12255 12256
spec 7949 674 7950
spec 12257 1 12258
subst 12232 12249 12233 12254 12259
subst 12232 12233 12168 12248 12260
= 12164 64
refl 7649
law 12263
subst 12262 7272 12167 12184 12264
subst 12228 12229 12168 12261 12265
refl 12163
law 12267
subst 12227 7649 12168 12266 12268
subst 12166 12174 12169 12175 12269
subst 12166 12169 12151 12226 12270
+ 142 64
= 7108 12272
= 1 1760
refl 7272
law 12275
subst 12274 7272 288 2475 12276
refl 1474
law 12278
subst 12273 288 7272 12277 12279
subst 12162 12163 12151 12271 12280
subst 12161 1474 12151 12281 2475
+ 288 7426
= 12158 12283
refl 12156
law 12285
subst 12284 7272 288 2475 12286
subst 12159 1472 12151 12282 12287
* 5 12167
+ 12289 142
= 1 12158
+ 142 12289
spec 9818 12289 9819
= 12158 3619
= 12157 1
* 12167 5
* 12230 17
= 12297 1
* 17 3677
* 127 4331
= 12300 1
* 7734 674
= 7933 7956
spec 7808 17 7809
spec 12303 674 12304
* 69 674
* 995 622
= 12307 5935
spec 7431 5 7432
refl 12306
law 12310
subst 12308 69 7734 12309 12311
= 1 12307
= 2001 7888
spec 7949 5 7950
spec 12314 674 12315
subst 12313 12306 12299 12316 12311
subst 12301 12306 12302 12312 12317
subst 12301 12302 12289 12305 12318
* 17 4683
* 127 4688
= 12321 950
refl 12320
law 12323
subst 12322 4683 3677 5938 12324
spec 12257 5 12258
subst 12298 12320 12299 12325 12326
subst 12298 12299 12289 12319 12327
= 12157 7426
refl 12155
law 12330
subst 12329 7272 12167 12184 12331
subst 12295 12296 12289 12328 12332
subst 12294 12155 12289 12333 12286
subst 12159 12292 12290 12293 12334
subst 12291 12156 12290 12335 12286
= 12142 3619
= 12141 1
* 674 7734
* 622 2047
= 12340 1
* 5 7272
* 17 1760
= 12343 70
refl 12342
law 12345
subst 12344 7272 12167 12184 12346
* 3677 17
* 4331 1
* 17 4811
= 12349 12350
spec 7808 674 7809
spec 12351 17 12352
* 4683 17
* 4688 127
= 12355 7430
refl 12354
law 12357
subst 12356 4683 3677 5938 12358
= 1 12355
* 4688 1
* 622 70
= 12361 12362
spec 12209 5 12210
spec 12363 17 12364
subst 12360 12354 12339 12365 12358
subst 12341 12354 12348 12359 12366
subst 12341 12348 12342 12353 12367
subst 12341 12342 12289 12347 12368
= 12141 4811
refl 12148
law 12371
subst 12370 69 7734 12309 12372
subst 12338 12339 12289 12369 12373
refl 12149
law 12375
subst 12337 12148 12289 12374 12376
subst 12154 12292 12290 12293 12377
subst 12154 12290 12156 12336 12378
subst 12154 12156 12151 12288 12379
mp 12152 12153 12380
intro 12381
mp 12146 12147 12382
intro 12383
mp 12140 2475 12384
intro 12385
gen 12386
mp 1477 2475 12387
intro 12388
dne 12389
mp 12131 2475 12390
intro 12391
gen 12392
mp 1480 2475 12393
intro 12394
dne 12395
mp 12123 2475 12396
intro 12397
gen 12398
mp 1530 2475 12399
intro 12400
dne 12401
intro 12402
intro 12403
gen 12404
gen 12405
gen 12406
gen 12407
mp 1537 12115 12408
intro 12409
spec 8346 1 2475
= 1507 1505
spec 7102 5 2475
+ 142 7642
= 1 12414
refl 1505
law 12416
subst 12415 1505 1507 2475 12417
mp 12412 12413 12418
intro 12419
mp 7104 12411 12420
intro 12421
mp 8348 2475 12422
intro 12423
gen 12424
mp 1510 2475 12425
intro 12426
dne 12427
mp 7107 2475 12428
intro 12429
gen 12430
mp 1513 2475 12431
intro 12432
dne 12433
intro 12434
gen 12435
gen 12436
gen 12437
mp 1527 12410 12438
intro 12439
= 6130 12116
imp 12441 89
all 12442
imp 12443 89
imp 12444 89
all 12445
imp 12446 89
= 6150 12124
imp 12448 89
all 12449
imp 12450 89
imp 12451 89
all 12452
imp 12453 89
+ 622 4701
= 12455 12133
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
+ 762 4713
+ 674 4715
= 12463 12464
imp 12465 89
all 12466
imp 12467 89
imp 12468 89
all 12469
imp 12470 89
* 762 148
+ 622 12472
= 12473 12133
imp 12474 89
all 12475
imp 12476 89
spec 12469 150 2475
* 622 150
+ 674 12479
* 622 25
+ 142 12481
= 12480 12482
spec 12475 25 2475
= 12473 1
+ 674 1760
+ 12486 6149
+ 622 10257
+ 12488 6023
= 12489 1
+ 288 4688
+ 12491 6149
+ 674 4712
+ 12493 6023
= 12494 1
+ 8351 4688
+ 674 6023
+ 12497 4712
= 12498 1
+ 12124 4688
+ 288 4701
+ 12501 4712
= 12502 1
+ 4331 142
+ 5935 12504
* 762 150
+ 288 12506
= 1 12507
= 12507 1
+ 5935 4331
+ 142 12510
* 5 762
+ 12512 4375
+ 288 12513
= 12514 1
+ 142 4331
+ 5935 12516
+ 288 4375
+ 12512 12518
+ 12512 1
= 12519 12520
spec 9818 4331 9819
refl 12517
law 12523
subst 12521 12516 12504 12522 12524
+ 288 12520
+ 12512 3619
= 12526 12527
+ 674 8
+ 5 8992
= 12529 12530
all 12531
spec 34 142 2475
spec 12532 5935 12533
spec 12528 4331 12534
subst 12515 12517 12505 12525 12535
= 12507 3619
= 12506 1
* 622 42
* 762 6608
= 12540 1
+ 4811 4688
+ 4701 4712
= 12543 1
+ 5935 4688
+ 12512 4712
= 12546 12520
= 4703 4453
spec 66 622 2475
spec 12548 17 12549
refl 12545
law 12551
subst 12547 4688 4331 12550 12552
+ 1 4712
= 12543 12554
spec 12548 1 12549
refl 12542
law 12557
subst 12555 4811 5935 12556 12558
subst 12544 12545 12510 12553 12559
* 762 8
+ 4701 4703
= 12561 12562
* 665 8
+ 4713 4715
= 12564 12565
all 12566
spec 74 622 2475
spec 12567 1 12568
spec 12563 17 12569
subst 12541 12542 12510 12560 12570
= 12506 4703
spec 4458 1 4459
refl 12481
law 12574
subst 12572 25 42 12573 12575
subst 12538 12539 12510 12571 12576
refl 12482
law 12578
subst 12537 12481 12510 12577 12579
subst 12509 12511 12505 12536 12580
subst 12508 12482 12505 12581 12579
+ 5935 142
+ 12583 4331
+ 12512 288
+ 12585 4375
= 12586 1
+ 12585 1
= 12588 12527
* 17 665
+ 12590 5
+ 12591 1
+ 12590 8
= 12592 12593
all 12594
spec 23 5935 2475
spec 12595 142 12596
spec 12589 4331 12597
subst 12587 12517 12505 12525 12598
+ 12583 4688
+ 12585 4712
= 12601 12588
refl 12600
law 12603
subst 12602 4688 4331 12550 12604
= 12502 12554
= 12501 1
+ 142 5935
spec 9818 5935 9819
= 12501 3619
refl 12124
law 12611
subst 12610 4811 5935 12556 12612
subst 12607 12608 12583 12609 12613
refl 12500
law 12615
subst 12606 12124 12583 12614 12616
subst 12503 12600 12584 12605 12617
subst 12503 12584 12505 12599 12618
subst 12503 12505 12482 12582 12619
= 12498 12554
refl 12496
law 12622
subst 12621 8351 12124 2475 12623
subst 12499 12500 12482 12620 12624
+ 4331 288
+ 12189 12626
= 1 12498
+ 12189 288
+ 12629 4331
* 17 762
+ 12631 674
+ 12632 4375
= 12633 1
+ 288 4331
+ 12189 12635
+ 674 4375
+ 12631 12637
+ 12631 1
= 12638 12639
= 8992 6373
spec 15 288 2475
spec 12641 4331 12642
refl 12636
law 12644
subst 12640 12635 12626 12643 12645
+ 12632 1
+ 12631 8992
= 12647 12648
* 127 665
+ 12650 5
+ 12651 1
+ 12650 8
= 12652 12653
all 12654
spec 23 12189 2475
spec 12655 288 12656
spec 12649 4331 12657
subst 12634 12636 12627 12646 12658
+ 12629 4688
+ 12632 4712
= 12661 12647
refl 12660
law 12663
subst 12662 4688 4331 12550 12664
= 12497 1
+ 288 12189
spec 12641 12189 12642
= 12497 8992
spec 12548 5 12549
refl 8351
law 12671
subst 12669 6149 12189 12670 12672
subst 12666 12667 12629 12668 12673
subst 12621 8351 12629 12674 12623
subst 12499 12660 12630 12665 12675
subst 12499 12630 12627 12659 12676
subst 12628 12496 12627 12677 12623
+ 12626 12189
+ 4375 674
+ 12680 12631
= 12681 1
+ 4331 12629
+ 4375 12639
+ 12631 4408
= 12684 12685
+ 2298 1
+ 5 12687
= 4389 12688
all 12689
spec 34 4331 2475
spec 12690 12189 12691
spec 12686 288 12692
+ 4331 12667
+ 674 12631
+ 4375 12695
= 12696 4408
refl 12694
law 12698
subst 12697 12667 12629 12668 12699
+ 12680 1
+ 4375 8992
= 12701 12702
spec 4391 288 4392
spec 12703 12189 12704
subst 12682 12694 12683 12700 12705
subst 12682 12683 12627 12693 12706
+ 12626 6149
+ 12680 6023
= 12709 12701
refl 12708
law 12711
subst 12710 6149 12189 12670 12712
+ 1 6023
= 12494 12714
= 12493 1
= 12493 8992
refl 12491
law 12718
subst 12717 4688 4331 12550 12719
subst 12716 12635 12626 12643 12720
refl 12492
law 12722
subst 12715 12491 12626 12721 12723
subst 12495 12708 12679 12713 12724
subst 12495 12679 12627 12707 12725
subst 12495 12627 12496 12678 12726
subst 12495 12496 12482 12625 12727
= 12489 12714
refl 12487
law 12730
subst 12729 12486 12491 2475 12731
subst 12490 12492 12482 12728 12732
+ 12230 674
+ 12189 12734
= 1 12489
+ 12734 12189
* 142 762
+ 12738 622
+ 12739 12631
= 12740 1
+ 12189 674
+ 12230 12742
+ 12738 12639
+ 12738 1
+ 12631 12745
= 12744 12746
* 288 665
+ 12748 8
+ 12748 1
+ 5 12750
= 12749 12751
all 12752
spec 34 12230 2475
spec 12753 12189 12754
spec 12747 674 12755
+ 674 12189
+ 12230 12757
+ 622 12631
+ 12738 12759
= 12760 12745
spec 4398 12189 4399
refl 12758
law 12763
subst 12761 12757 12742 12762 12764
+ 12739 1
+ 12738 4384
= 12766 12767
+ 12748 5
+ 12769 1
= 12770 12749
all 12771
spec 23 12230 2475
spec 12772 674 12773
spec 12768 12189 12774
subst 12741 12758 12743 12765 12775
subst 12741 12743 12735 12756 12776
+ 12734 6149
+ 12739 6023
= 12779 12766
refl 12778
law 12781
subst 12780 6149 12189 12670 12782
= 12488 1
+ 674 12230
spec 4398 12230 4399
= 12488 4384
spec 12548 127 12549
refl 12486
law 12789
subst 12787 1760 12230 12788 12790
subst 12784 12785 12734 12786 12791
subst 12729 12486 12734 12792 12731
subst 12490 12778 12737 12783 12793
subst 12490 12737 12735 12777 12794
subst 12736 12487 12735 12795 12731
+ 12189 12230
+ 674 12797
+ 12631 12738
+ 622 12799
= 12800 1
+ 12189 12785
+ 622 12738
+ 12631 12803
= 12804 12639
refl 12802
law 12806
subst 12805 12785 12734 12786 12807
+ 622 12639
+ 12631 4384
= 12809 12810
spec 4415 12189 4416
spec 12811 12230 12812
subst 12801 12802 12735 12808 12813
= 12473 4384
= 12472 1
* 622 6608
+ 17 142
* 762 12818
= 12819 1
+ 6149 1760
+ 6023 10257
= 12822 1
+ 12189 1760
+ 12631 10257
= 12825 12639
refl 12824
law 12827
subst 12826 1760 12230 12788 12828
+ 1 10257
= 12822 12830
refl 12821
law 12832
subst 12831 6149 12189 12670 12833
subst 12823 12824 12797 12829 12834
* 762 25
+ 6023 4703
= 12836 12837
spec 12567 5 12568
spec 12838 127 12839
subst 12820 12821 12797 12835 12840
= 12472 4703
spec 9899 5 9900
refl 12479
law 12844
subst 12842 150 6608 12843 12845
subst 12816 12817 12797 12841 12846
refl 12480
law 12848
subst 12815 12479 12797 12847 12849
subst 12485 12798 12735 12814 12850
subst 12485 12735 12487 12796 12851
subst 12485 12487 12482 12733 12852
mp 12483 12484 12853
intro 12854
mp 12477 12478 12855
intro 12856
mp 12471 2475 12857
intro 12858
gen 12859
mp 12127 2475 12860
intro 12861
dne 12862
mp 12462 2475 12863
intro 12864
gen 12865
mp 12130 2475 12866
intro 12867
dne 12868
mp 12454 2475 12869
intro 12870
gen 12871
mp 1477 2475 12872
intro 12873
dne 12874
mp 12447 2475 12875
intro 12876
gen 12877
mp 1480 2475 12878
intro 12879
dne 12880
intro 12881
intro 12882
gen 12883
gen 12884
gen 12885
gen 12886
mp 1503 12440 12887
intro 12888
+ 127 161
= 1506 12890
imp 12891 89
all 12892
imp 12893 89
= 1506 161
imp 12895 89
all 12896
imp 12897 89
= 1473 5125
imp 12899 89
all 12900
imp 12901 89
= 1473 142
imp 12903 89
all 12904
imp 12905 89
imp 12902 12906
imp 4522 12907
= 5958 5
imp 12909 89
all 12910
imp 12911 89
= 5958 18
imp 12913 89
all 12914
imp 12915 89
= 5958 17
imp 12917 89
all 12918
imp 12919 89
imp 12916 12920
imp 12912 12921
all 12922
spec 1457 127 2475
spec 12923 17 12924
spec 12908 163 12925
= 163 163
spec 12896 5 2475
refl 163
law 12929
mp 12927 12928 12930
intro 12931
mp 12898 12926 12932
= 950 1459
spec 12892 1 2475
= 1504 1
= 1 12890
refl 1459
law 12938
subst 12937 1459 1460 2475 12939
+ 0 1504
= 1 12941
= 12941 1
+ 0 7430
spec 3 7430 2475
= 12941 2
refl 1460
law 12947
subst 12946 950 7430 7917 12948
subst 12943 12944 7430 12945 12949
subst 12942 1460 7430 12950 12948
subst 12936 7430 1460 12951 7917
subst 12936 1460 1459 12940 12952
mp 12934 12935 12953
intro 12954
mp 12894 12933 12955
mp 1531 2475 12956
intro 12957
gen 12958
mp 1463 2475 12959
intro 12960
dne 12961
mp 954 2475 12962
intro 12963
gen 12964
mp 1466 2475 12965
intro 12966
dne 12967
intro 12968
gen 12969
gen 12970
mp 1470 12889 12971
intro 12972
+ 5 17
= 950 12974
imp 12975 89
all 12976
imp 12977 89
= 1506 18
imp 12979 89
all 12980
imp 12981 89
imp 12982 3696
imp 3683 12983
= 1473 18
imp 12985 89
all 12986
imp 12987 89
imp 12988 4522
imp 7585 12989
all 12990
spec 1452 17 2475
spec 12991 1 12992
spec 12984 5 12993
mp 1448 12994 2475
spec 8598 1 8599
subst 3696 8 13 12996 2475
mp 12978 12995 12997
intro 12998
intro 12999
gen 13000
gen 13001
gen 13002
mp 1458 12973 13003
intro 13004
= 1506 9882
imp 13006 89
all 13007
+ 1564 1
= 13009 142
imp 13010 89
all 13011
imp 13012 89
spec 102 142 2475
subst 12912 0 17 9325 13014
intro 13015
= 128 0
imp 13017 89
all 13018
imp 13019 89
spec 1439 17 2475
+ 1341 1
+ 0 142
= 13022 13023
imp 13024 89
all 13025
imp 13026 89
+ 0 5
= 5126 13028
imp 13029 89
all 13030
imp 13031 89
= 143 0
imp 13033 89
all 13034
imp 13035 89
imp 13032 13036
= 10534 18
imp 13038 89
all 13039
imp 13040 89
= 3619 17
imp 13042 89
all 13043
imp 13044 89
imp 13041 13045
all 13046
spec 181 17 2475
spec 13047 0 13048
spec 13037 127 13049
= 13009 13023
imp 13051 89
all 13052
imp 13053 89
= 13022 1564
imp 13055 89
all 13056
imp 13057 89
+ 6372 1
= 13059 10258
imp 13060 89
all 13061
imp 13062 89
+ 10258 1
= 13064 5
imp 13065 89
all 13066
imp 13067 89
= 13059 5
imp 13069 89
all 13070
imp 13071 89
imp 13068 13072
imp 13063 13073
+ 288 674
+ 13075 1
= 13076 17
imp 13077 89
all 13078
imp 13079 89
= 13076 5
imp 13081 89
all 13082
imp 13083 89
imp 123 13084
imp 13080 13085
all 13086
spec 140 9897 2475
spec 13087 9882 13088
spec 13074 6399 13089
= 9897 9882
= 1341 1
imp 13092 13072
spec 125 9897 2475
spec 13093 9882 13094
mp 13091 13095 9904
mp 13058 13090 13096
= 143 13023
imp 13098 89
all 13099
imp 13100 89
= 13064 288
imp 13102 89
all 13103
imp 13104 89
= 3619 5
imp 13106 89
all 13107
imp 13108 89
imp 13109 13068
imp 13105 13110
+ 674 288
+ 13112 1
= 13113 17
imp 13114 89
all 13115
imp 13116 89
= 13113 5
imp 13118 89
all 13119
imp 13120 89
imp 123 13121
imp 13117 13122
all 13123
spec 140 9882 2475
spec 13124 127 13125
spec 13111 6399 13126
mp 13013 13127 2475
= 127 6399
imp 2411 13109
spec 125 127 2475
spec 13130 6399 13131
= 1 13023
refl 6399
law 13134
subst 13133 6399 127 6400 13135
mp 13129 13132 13136
mp 13101 13128 13137
mp 13054 13097 13138
mp 13027 13050 13139
mp 13020 13021 13140
mp 1833 13016 13141
intro 13142
= 8744 142
imp 13144 89
all 13145
imp 13146 89
= 13009 1471
imp 13148 89
all 13149
imp 13150 89
= 13064 7272
imp 13152 89
all 13153
imp 13154 89
+ 7272 1
= 13156 5
imp 13157 89
all 13158
imp 13159 89
imp 13160 13068
imp 13155 13161
spec 13124 1506 13125
spec 13162 127 13163
= 9882 1506
= 1564 1
imp 13166 13068
spec 125 9882 2475
spec 13167 1506 13168
= 1 1471
refl 1506
law 13171
subst 13170 1506 9882 2475 13172
mp 13165 13169 13173
mp 13151 13164 13174
= 8527 142
imp 13176 89
all 13177
imp 13178 89
= 8744 7642
imp 13180 89
all 13181
imp 13182 89
= 13156 1714
imp 13184 89
all 13185
imp 13186 89
+ 1714 1
= 13188 5
imp 13189 89
all 13190
imp 13191 89
imp 13192 13160
imp 13187 13193
+ 1760 1
= 13195 17
imp 13196 89
all 13197
imp 13198 89
= 13195 5
imp 13200 89
all 13201
imp 13202 89
imp 123 13203
imp 13199 13204
all 13205
spec 140 1506 2475
spec 13206 1504 13207
spec 13194 127 13208
= 3619 288
imp 13210 89
all 13211
imp 13212 89
= 8992 674
imp 13214 89
all 13215
imp 13216 89
= 13156 4683
imp 13218 89
all 13219
imp 13220 89
imp 123 13221
imp 13217 13222
= 4384 622
imp 13224 89
all 13225
imp 13226 89
+ 4688 1
= 13228 6149
imp 13229 89
all 13230
imp 13231 89
imp 123 13232
imp 13227 13233
all 13234
= 4412 127
imp 13236 89
all 13237
imp 13238 89
+ 6023 1
= 13240 163
imp 13241 89
all 13242
imp 13243 89
imp 123 13244
imp 13239 13245
all 13246
all 13247
spec 172 142 2475
spec 13248 142 13249
spec 13235 1 13250
spec 13223 5 13251
spec 107 142 2475
mp 13213 13252 13253
imp 973 969
spec 221 5 2475
spec 13255 1 13256
mp 215 13257 2475
mp 219 13254 13258
mp 13183 13209 13259
= 1504 127
= 7642 1
imp 13262 13192
spec 125 1504 2475
spec 13263 127 13264
mp 13261 13265 2475
mp 13179 13260 13266
mp 13147 13175 13267
mp 13013 13143 13268
mp 7992 2475 13269
intro 13270
= 5958 142
imp 13272 89
all 13273
imp 13274 89
spec 13273 1 2475
= 7100 1564
+ 1 4683
= 13278 9115
= 4683 142
imp 13279 13280
= 5956 13
= 4688 5
imp 13282 13283
all 13284
spec 46 1473 2475
spec 13285 127 13286
spec 13281 142 13287
= 6130 1
+ 7642 1473
+ 1714 4683
= 13291 1
* 288 25
* 674 150
= 13294 1
= 13294 5958
refl 13293
law 13297
subst 13296 25 5 2475 13298
subst 13295 1471 1564 2475 13299
= 1 13294
* 674 128
+ 1714 5958
= 13302 13303
spec 11003 17 11004
spec 13304 1 13305
subst 13301 13293 13290 13306 13298
subst 13292 13293 1564 13300 13307
= 6130 13278
= 1 1714
refl 7642
law 13311
subst 13310 7642 142 2475 13312
refl 7100
law 13314
subst 13309 142 7642 13313 13315
subst 13289 13290 1564 13308 13316
mp 13277 13288 13317
mp 7989 13276 13318
intro 13319
mp 13275 2475 13320
intro 13321
gen 13322
mp 122 2475 13323
intro 13324
dne 13325
mp 7992 2475 13326
intro 13327
mp 215 13271 13328
intro 13329
dne 13330
mp 7992 2475 13331
intro 13332
gen 13333
mp 13008 2475 13334
intro 13335
dne 13336
mp 3683 2475 13337
intro 13338
gen 13339
mp 953 2475 13340
intro 13341
dne 13342
intro 13343
intro 13344
gen 13345
gen 13346
gen 13347
mp 1453 13005 13348
intro 13349
spec 229 1 2475
spec 228 0 13351
mp 1438 13352 2475
mp 112 13353 9221
intro 13354
gen 13355
mp 1440 13350 13356
intro 13357
mp 1420 2475 2475
intro 13359
intro 13360
mp 1422 2475 13361
intro 13362
dne 13363
mp 275 2475 2475
intro 13365
intro 13366
mp 1419 13364 13367
intro 13368
dne 13369
mp 275 2475 13370
mp 1422 2475 7229
intro 13372
dne 13373
mp 300 2475 13374
mp 306 2475 2475
intro 13376
intro 13377
mp 308 2475 13378
intro 13379
dne 13380
mp 303 2475 2475
intro 13382
intro 13383
mp 305 13381 13384
intro 13385
dne 13386
spec 302 1 13387
mp 296 13388 2475
mp 300 13389 2475
intro 13390
intro 13391
gen 13392
mp 1425 13375 13393
intro 13394
mp 1428 13371 13395
intro 13396
intro 13397
gen 13398
gen 13399
gen 13400
mp 1435 13358 13401
intro 13402
imp 1413 1386
all 13404
imp 553 89
all 13406
imp 13407 89
ind 1413
spec 13406 0 2475
mp 922 13410 2475
intro 13411
mp 13408 13409 13412
spec 1386 1 2475
intro 13414
gen 13415
mp 13405 13413 13416
mp 1414 13403 13417
intro 13418
imp 664 89
all 13420
imp 13421 89
imp 1386 13422
all 13423
imp 590 89
all 13425
imp 13426 89
ind 1386
spec 13425 51 2475
mp 937 13429 2475
intro 13430
mp 13427 13428 13431
imp 6476 89
all 13433
imp 13434 89
imp 11733 89
imp 898 13436
spec 1382 5 2475
spec 13437 1 13438
mp 1331 13439 2475
imp 1693 89
all 13441
imp 13442 89
spec 13441 13 2475
mp 1374 2475 2475
intro 13445
intro 13446
mp 1376 2475 13447
intro 13448
dne 13449
mp 1374 13444 13450
intro 13451
mp 13443 2475 13452
intro 13453
gen 13454
mp 1379 13440 13455
intro 13456
dne 13457
mp 13435 2475 13458
intro 13459
gen 13460
mp 1385 2475 13461
intro 13462
dne 13463
intro 13464
gen 13465
mp 13424 13432 13466
mp 1387 13419 13467
intro 13468
= 11772 1665
imp 13470 89
all 13471
imp 13472 89
+ 1670 10353
= 17 13474
imp 13475 89
all 13476
imp 13477 89
imp 13478 89
imp 13473 13479
imp 13480 89
imp 13481 89
imp 1662 13482
imp 13483 89
imp 13484 89
imp 480 13485
imp 13486 89
imp 13487 89
imp 463 13488
imp 13489 89
imp 13490 89
all 13491
imp 13492 89
imp 13493 89
all 13494
imp 13495 89
imp 13496 89
imp 6558 13497
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
+ 10615 1
= 13503 6716
imp 13504 89
all 13505
imp 13506 89
+ 6721 10492
= 17 13508
imp 13509 89
all 13510
imp 13511 89
imp 13512 89
imp 13507 13513
imp 13514 89
imp 13515 89
imp 6713 13516
imp 13517 89
imp 13518 89
imp 480 13519
imp 13520 89
imp 13521 89
imp 463 13522
imp 13523 89
imp 13524 89
all 13525
imp 13526 89
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
imp 3471 13531
imp 13532 89
imp 13533 89
all 13534
imp 13535 89
* 334 17
s 13537
= 7 13538
imp 13539 89
all 13540
imp 13541 89
* 1 13538
+ 13543 5
= 127 13544
imp 13545 89
all 13546
imp 13547 89
imp 13548 89
imp 13542 13549
imp 13550 89
imp 13551 89
all 13552
= 288 393
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
imp 391 13558
imp 13559 89
imp 13560 89
all 13561
imp 13562 89
all 13563
spec 620 5 2475
spec 13564 1 13565
spec 618 127 13566
+ 127 622
s 13568
+ 13569 1
= 13570 6824
imp 13571 89
all 13572
imp 13573 89
+ 6829 13568
= 17 13575
imp 13576 89
all 13577
imp 13578 89
imp 13579 89
imp 13574 13580
imp 13581 89
imp 13582 89
imp 6821 13583
imp 13584 89
imp 13585 89
imp 480 13586
imp 13587 89
imp 13588 89
imp 463 13589
imp 13590 89
imp 13591 89
all 13592
imp 13593 89
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
imp 3498 13598
imp 13599 89
imp 13600 89
all 13601
imp 13602 89
spec 13601 1 2475
= 142 456
imp 13605 89
all 13606
imp 13607 89
imp 13608 89
imp 454 13609
imp 13610 89
= 142 473
imp 13612 89
all 13613
imp 13614 89
imp 13615 89
imp 471 13616
imp 13617 89
= 622 422
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
imp 420 13623
imp 13624 89
= 622 494
imp 13626 89
all 13627
imp 13628 89
imp 13629 89
imp 492 13630
imp 13631 89
= 622 512
imp 13633 89
all 13634
imp 13635 89
imp 13636 89
imp 510 13637
imp 13638 89
imp 13632 13639
imp 13625 13640
imp 669 13641
all 13642
all 13643
all 13644
= 184 677
imp 13646 89
all 13647
imp 13648 89
+ 682 17
= 142 13650
imp 13651 89
all 13652
imp 13653 89
imp 13654 89
imp 13649 13655
imp 13656 89
imp 13657 89
imp 13645 13658
imp 13659 89
imp 13660 89
imp 13618 13661
imp 13662 89
imp 13663 89
imp 13611 13664
imp 13665 89
imp 13666 89
all 13667
imp 13668 89
spec 3469 17 2475
* 51 17
s 13671
= 246 13672
imp 13673 89
all 13674
imp 13675 89
* 1 13672
+ 13677 0
= 127 13678
imp 13679 89
all 13680
imp 13681 89
imp 13682 89
imp 13676 13683
imp 13684 89
* 464 17
s 13686
= 465 13687
imp 13688 89
all 13689
imp 13690 89
* 1 13687
+ 13692 51
= 127 13693
imp 13694 89
all 13695
imp 13696 89
imp 13697 89
imp 13691 13698
imp 13699 89
= 184 1022
imp 13701 89
all 13702
imp 13703 89
* 1 1022
+ 13705 17
= 674 13706
imp 13707 89
all 13708
imp 13709 89
imp 13710 89
imp 13704 13711
imp 13712 89
* 481 288
s 13714
= 7 13715
imp 13716 89
all 13717
imp 13718 89
* 1 13715
+ 13720 5
= 674 13721
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
imp 13719 13726
imp 13727 89
* 504 288
s 13729
= 503 13730
imp 13731 89
all 13732
imp 13733 89
* 1 13730
+ 13735 18
= 674 13736
imp 13737 89
all 13738
imp 13739 89
imp 13740 89
imp 13734 13741
imp 13742 89
imp 13728 13743
imp 13713 13744
imp 766 13745
all 13746
all 13747
all 13748
imp 13749 13552
imp 13750 89
imp 13751 89
imp 13700 13752
imp 13753 89
imp 13754 89
imp 13685 13755
imp 13756 89
spec 13667 5 2475
mp 13685 2475 2475
mp 13700 2475 2475
+ 633 1
= 13761 706
imp 13762 89
all 13763
imp 13764 89
* 332 674
s 13766
= 526 13767
imp 13768 89
all 13769
imp 13770 89
* 1 13767
+ 13772 127
= 622 13773
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
imp 13771 13778
imp 13779 89
* 633 674
s 13781
= 7 13782
imp 13783 89
all 13784
imp 13785 89
* 1 13782
+ 13787 5
= 622 13788
imp 13789 89
all 13790
imp 13791 89
imp 13792 89
imp 13786 13793
imp 13794 89
s 150
+ 13796 1
* 634 674
s 13798
= 13797 13799
imp 13800 89
all 13801
imp 13802 89
* 1 13799
+ 13804 150
= 622 13805
imp 13806 89
all 13807
imp 13808 89
imp 13809 89
imp 13803 13810
imp 13811 89
imp 13795 13812
imp 13780 13813
imp 13765 13814
+ 841 1
= 13816 2655
imp 13817 89
all 13818
imp 13819 89
* 334 622
s 13821
= 184 13822
imp 13823 89
all 13824
imp 13825 89
* 1 13822
+ 13827 17
= 762 13828
imp 13829 89
all 13830
imp 13831 89
imp 13832 89
imp 13826 13833
imp 13834 89
* 841 622
s 13836
= 7 13837
imp 13838 89
all 13839
imp 13840 89
* 1 13837
+ 13842 5
= 762 13843
imp 13844 89
all 13845
imp 13846 89
imp 13847 89
imp 13841 13848
imp 13849 89
* 1344 622
s 13851
= 503 13852
imp 13853 89
all 13854
imp 13855 89
* 1 13852
+ 13857 18
= 762 13858
imp 13859 89
all 13860
imp 13861 89
imp 13862 89
imp 13856 13863
imp 13864 89
imp 13850 13865
imp 13835 13866
imp 13820 13867
all 13868
s 4370
= 184 13870
imp 13871 89
all 13872
imp 13873 89
* 1 13870
+ 13875 17
= 665 13876
imp 13877 89
all 13878
imp 13879 89
imp 13880 89
imp 13874 13881
imp 13882 89
* 481 762
s 13884
= 7 13885
imp 13886 89
all 13887
imp 13888 89
* 1 13885
+ 13890 5
= 665 13891
imp 13892 89
all 13893
imp 13894 89
imp 13895 89
imp 13889 13896
imp 13897 89
* 504 762
s 13899
= 503 13900
imp 13901 89
all 13902
imp 13903 89
* 1 13900
+ 13905 18
= 665 13906
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
imp 13904 13911
imp 13912 89
imp 13898 13913
imp 13883 13914
imp 6779 13915
all 13916
all 13917
spec 13918 17 2475
spec 13869 5 13919
spec 13815 1 13920
= 4412 832
imp 13922 89
all 13923
imp 13924 89
= 13761 665
imp 13926 89
all 13927
imp 13928 89
= 5115 5
imp 13930 89
all 13931
imp 13932 89
= 13761 5
imp 13934 89
all 13935
imp 13936 89
imp 13933 13937
imp 13929 13938
= 13816 17
imp 13940 89
all 13941
imp 13942 89
= 13816 5
imp 13944 89
all 13945
imp 13946 89
imp 123 13947
imp 13943 13948
all 13949
s 183
spec 140 13951 2475
spec 13950 622 13952
spec 13939 623 13953
mp 766 13954 2475
spec 117 622 2475
mp 13925 13955 13956
mp 836 13921 13957
mp 13713 13958 2475
mp 13728 13959 2475
intro 13960
intro 13961
intro 13962
gen 13963
gen 13964
gen 13965
mp 13749 2475 13966
mp 13551 13967 2475
intro 13968
mp 13751 13760 13969
intro 13970
mp 13754 13759 13971
intro 13972
mp 13757 13758 13973
intro 13974
mp 13669 13670 13975
intro 13976
mp 3471 2475 13977
= 184 1654
imp 13979 89
all 13980
imp 13981 89
imp 1141 400
imp 13982 13983
all 13984
all 13985
imp 13986 89
imp 13515 13987
imp 13988 89
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
all 13993
= 184 6705
imp 13995 89
all 13996
imp 13997 89
imp 13998 1237
all 13999
all 14000
imp 14001 89
imp 6837 14002
imp 14003 89
imp 14004 89
all 14005
imp 14006 89
imp 14007 89
all 14008
imp 14009 89
imp 1268 400
imp 1221 14011
all 14012
all 14013
imp 14014 89
imp 1217 14015
imp 14016 89
imp 14017 89
all 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
all 14023
= 2189 1229
imp 14025 89
all 14026
imp 14027 89
imp 14028 89
imp 1227 14029
imp 14030 89
imp 14031 400
imp 1221 14032
all 14033
all 14034
imp 14035 89
imp 1217 14036
imp 14037 89
imp 14038 89
all 14039
imp 14040 89
imp 14041 89
all 14042
imp 14043 89
all 14044
all 14045
spec 1252 17 2475
spec 14046 5 14047
spec 14024 633 14048
spec 14010 4457 14049
s 10500
+ 14051 1
= 14052 6824
imp 14053 89
all 14054
imp 14055 89
+ 6829 10500
= 17 14057
imp 14058 89
all 14059
imp 14060 89
imp 14061 89
imp 14056 14062
imp 14063 89
imp 14064 89
imp 6821 14065
imp 14066 89
imp 14067 89
imp 480 14068
imp 14069 89
imp 14070 89
imp 463 14071
imp 14072 89
imp 14073 89
all 14074
imp 14075 89
imp 14076 89
all 14077
imp 14078 89
+ 288 762
s 14080
+ 14081 1
= 14082 6905
imp 14083 89
all 14084
imp 14085 89
+ 6910 14080
= 17 14087
imp 14088 89
all 14089
imp 14090 89
imp 14091 89
imp 14086 14092
imp 14093 89
imp 14094 89
imp 6902 14095
imp 14096 89
imp 14097 89
imp 480 14098
imp 14099 89
imp 14100 89
imp 463 14101
imp 14102 89
imp 14103 89
all 14104
imp 14105 89
imp 14106 89
all 14107
imp 14108 89
= 127 456
imp 14110 89
all 14111
imp 14112 89
imp 14113 89
imp 454 14114
imp 14115 89
= 127 473
imp 14117 89
all 14118
imp 14119 89
imp 14120 89
imp 471 14121
imp 14122 89
= 674 422
imp 14124 89
all 14125
imp 14126 89
imp 14127 89
imp 420 14128
imp 14129 89
= 674 494
imp 14131 89
all 14132
imp 14133 89
imp 14134 89
imp 492 14135
imp 14136 89
= 674 512
imp 14138 89
all 14139
imp 14140 89
imp 14141 89
imp 510 14142
imp 14143 89
imp 14137 14144
imp 14130 14145
imp 6817 14146
all 14147
all 14148
all 14149
= 127 14057
imp 14151 89
all 14152
imp 14153 89
imp 14154 89
imp 14056 14155
imp 14156 89
imp 14157 89
imp 14150 14158
imp 14159 89
imp 14160 89
imp 14123 14161
imp 14162 89
imp 14163 89
imp 14116 14164
imp 14165 89
imp 14166 89
all 14167
imp 14168 89
spec 14107 5 2475
spec 14167 1 2475
* 51 142
s 14172
= 246 14173
imp 14174 89
all 14175
imp 14176 89
* 1 14173
+ 14178 0
= 288 14179
imp 14180 89
all 14181
imp 14182 89
imp 14183 89
imp 14177 14184
imp 14185 89
= 246 624
imp 14187 89
all 14188
imp 14189 89
= 246 1332
imp 14191 89
all 14192
imp 14193 89
* 51 288
s 14195
= 7 14196
imp 14197 89
all 14198
imp 14199 89
* 1 14196
+ 14201 5
= 674 14202
imp 14203 89
all 14204
imp 14205 89
imp 14206 89
imp 14200 14207
imp 14208 89
= 7 13672
imp 14210 89
all 14211
imp 14212 89
+ 13677 5
= 127 14214
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
imp 14213 14219
imp 14220 89
imp 14209 14221
imp 14194 14222
spec 13985 0 2475
spec 14223 0 14224
spec 597 675 2475
mp 14190 14225 14226
mp 14186 14227 2475
mp 463 2475 14228
* 464 142
s 14230
= 465 14231
imp 14232 89
all 14233
imp 14234 89
* 1 14231
+ 14236 51
= 288 14237
imp 14238 89
all 14239
imp 14240 89
imp 14241 89
imp 14235 14242
imp 14243 89
= 465 624
imp 14245 89
all 14246
imp 14247 89
= 465 1332
imp 14249 89
all 14250
imp 14251 89
* 464 288
s 14253
= 7 14254
imp 14255 89
all 14256
imp 14257 89
* 1 14254
+ 14259 5
= 674 14260
imp 14261 89
all 14262
imp 14263 89
imp 14264 89
imp 14258 14265
imp 14266 89
= 7 13687
imp 14268 89
all 14269
imp 14270 89
+ 13692 5
= 127 14272
imp 14273 89
all 14274
imp 14275 89
imp 14276 89
imp 14271 14277
imp 14278 89
imp 14267 14279
imp 14252 14280
spec 13985 51 2475
spec 14281 51 14282
= 246 623
imp 14284 89
all 14285
imp 14286 89
= 465 6
imp 14288 89
all 14289
imp 14290 89
imp 250 14291
spec 190 51 2475
spec 14292 675 14293
spec 597 674 2475
mp 14287 14294 14295
mp 14248 14283 14296
mp 14244 14297 2475
mp 480 2475 14298
= 17 665
imp 14300 89
* 504 622
s 14302
= 503 14303
imp 14304 89
all 14305
imp 14306 89
* 1 14303
+ 14308 18
= 762 14309
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
imp 14307 14314
imp 14315 89
+ 504 1
= 14317 6705
imp 14318 89
all 14319
imp 14320 89
+ 634 1
= 14322 4597
imp 14323 89
all 14324
imp 14325 89
* 634 762
s 14327
= 7 14328
imp 14329 89
all 14330
imp 14331 89
* 1 14328
+ 14333 5
= 665 14334
imp 14335 89
all 14336
imp 14337 89
imp 14338 89
imp 14332 14339
imp 14340 89
* 634 288
s 14342
= 7 14343
imp 14344 89
all 14345
imp 14346 89
* 1 14343
+ 14348 5
= 674 14349
imp 14350 89
all 14351
imp 14352 89
imp 14353 89
imp 14347 14354
imp 14355 89
imp 14341 14356
imp 14326 14357
= 184 5591
imp 14359 89
all 14360
imp 14361 89
* 183 665
s 14363
= 7 14364
imp 14365 89
all 14366
imp 14367 89
* 1 14364
+ 14369 5
= 2189 14370
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
imp 14368 14375
imp 14376 89
imp 14377 1141
imp 14362 14378
all 14379
spec 14380 13951 2475
spec 14358 8 14381
= 14322 6
imp 14383 89
all 14384
imp 14385 89
imp 13937 14386
spec 190 13951 2475
spec 14387 706 14388
mp 5367 14389 2475
mp 14321 14382 14390
* 481 622
s 14392
= 7 14393
imp 14394 89
all 14395
imp 14396 89
* 1 14393
+ 14398 5
= 762 14399
imp 14400 89
all 14401
imp 14402 89
imp 14403 89
imp 14397 14404
imp 14405 89
* 354 622
s 14407
= 184 14408
imp 14409 89
all 14410
imp 14411 89
* 1 14408
+ 14413 17
= 762 14414
imp 14415 89
all 14416
imp 14417 89
imp 14418 89
imp 14412 14419
imp 14420 89
= 13761 2695
imp 14422 89
all 14423
imp 14424 89
* 332 762
s 14426
= 526 14427
imp 14428 89
all 14429
imp 14430 89
* 1 14427
+ 14432 127
= 665 14433
imp 14434 89
all 14435
imp 14436 89
imp 14437 89
imp 14431 14438
imp 14439 89
* 633 762
s 14441
= 7 14442
imp 14443 89
all 14444
imp 14445 89
* 1 14442
+ 14447 5
= 665 14448
imp 14449 89
all 14450
imp 14451 89
imp 14452 89
imp 14446 14453
imp 14454 89
= 13797 14328
imp 14456 89
all 14457
imp 14458 89
+ 14333 150
= 665 14460
imp 14461 89
all 14462
imp 14463 89
imp 14464 89
imp 14459 14465
imp 14466 89
imp 14455 14467
imp 14440 14468
imp 14425 14469
= 13816 2735
imp 14471 89
all 14472
imp 14473 89
* 334 665
s 14475
= 184 14476
imp 14477 89
all 14478
imp 14479 89
* 1 14476
+ 14481 17
= 2189 14482
imp 14483 89
all 14484
imp 14485 89
imp 14486 89
imp 14480 14487
imp 14488 89
* 841 665
s 14490
= 7 14491
imp 14492 89
all 14493
imp 14494 89
* 1 14491
+ 14496 5
= 2189 14497
imp 14498 89
all 14499
imp 14500 89
imp 14501 89
imp 14495 14502
imp 14503 89
* 1344 665
s 14505
= 503 14506
imp 14507 89
all 14508
imp 14509 89
* 1 14506
+ 14511 18
= 2189 14512
imp 14513 89
all 14514
imp 14515 89
imp 14516 89
imp 14510 14517
imp 14518 89
imp 14504 14519
imp 14489 14520
imp 14474 14521
all 14522
= 482 2872
imp 14524 89
all 14525
imp 14526 89
* 354 2189
s 14528
= 184 14529
imp 14530 89
all 14531
imp 14532 89
* 1 14529
+ 14534 17
= 1702 14535
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
imp 14533 14540
imp 14541 89
* 481 2189
s 14543
= 7 14544
imp 14545 89
all 14546
imp 14547 89
* 1 14544
+ 14549 5
= 1702 14550
imp 14551 89
all 14552
imp 14553 89
imp 14554 89
imp 14548 14555
imp 14556 89
* 504 2189
s 14558
= 503 14559
imp 14560 89
all 14561
imp 14562 89
* 1 14559
+ 14564 18
= 1702 14565
imp 14566 89
all 14567
imp 14568 89
imp 14569 89
imp 14563 14570
imp 14571 89
imp 14557 14572
imp 14542 14573
imp 14527 14574
all 14575
all 14576
spec 14577 17 2475
spec 14523 5 14578
spec 14470 1 14579
mp 5367 14580 2475
= 526 6705
imp 14582 89
all 14583
imp 14584 89
all 14380
= 184 5732
imp 14587 89
all 14588
imp 14589 89
* 183 2189
s 14591
= 7 14592
imp 14593 89
all 14594
imp 14595 89
* 1 14592
+ 14597 5
= 1702 14598
imp 14599 89
all 14600
imp 14601 89
imp 14602 89
imp 14596 14603
imp 14604 89
imp 14605 1236
imp 14590 14606
all 14607
all 14608
= 333 4597
imp 14610 89
all 14611
imp 14612 89
* 332 288
s 14614
= 7 14615
imp 14616 89
all 14617
imp 14618 89
* 1 14615
+ 14620 5
= 674 14621
imp 14622 89
all 14623
imp 14624 89
imp 14625 89
imp 14619 14626
imp 14627 89
= 7 14427
imp 14629 89
all 14630
imp 14631 89
+ 14432 5
= 665 14633
imp 14634 89
all 14635
imp 14636 89
imp 14637 89
imp 14632 14638
imp 14639 89
imp 14628 14640
imp 14613 14641
imp 14609 14642
s 3013
= 184 14644
imp 14645 89
all 14646
imp 14647 89
* 183 1702
s 14649
= 7 14650
imp 14651 89
all 14652
imp 14653 89
* 1 14650
+ 14655 5
= 2287 14656
imp 14657 89
all 14658
imp 14659 89
imp 14660 89
imp 14654 14661
imp 14662 89
imp 14663 1268
imp 14648 14664
all 14665
all 14666
imp 1141 14377
imp 14362 14668
imp 14667 14669
all 14670
* 183 2287
s 14672
= 7 14673
imp 14674 89
all 14675
imp 14676 89
* 1 14673
+ 14678 5
= 2481 14679
imp 14680 89
all 14681
imp 14682 89
imp 14683 89
imp 14677 14684
imp 14685 89
imp 14686 14377
imp 1126 14687
all 14688
all 14689
imp 1236 14605
imp 1276 14691
imp 14690 14692
all 14693
all 14694
* 183 2481
s 14696
= 7 14697
imp 14698 89
all 14699
imp 14700 89
* 1 14697
+ 14702 5
= 2482 14703
imp 14704 89
all 14705
imp 14706 89
imp 14707 89
imp 14701 14708
imp 14709 89
= 1702 1134
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
imp 1132 14715
imp 14716 89
imp 14710 14717
imp 1126 14718
all 14719
all 14720
= 665 1182
imp 14722 89
all 14723
imp 14724 89
imp 14725 89
imp 1180 14726
imp 14727 89
imp 14728 14663
imp 1276 14729
imp 14721 14730
all 14731
all 14732
all 14733
* 183 2482
s 14735
= 7 14736
imp 14737 89
all 14738
imp 14739 89
* 1 14736
+ 14741 5
= 2527 14742
imp 14743 89
all 14744
imp 14745 89
imp 14746 89
imp 14740 14747
imp 14748 89
imp 14749 1141
imp 1126 14750
all 14751
all 14752
imp 1283 14686
imp 1276 14754
imp 14753 14755
all 14756
all 14757
all 14758
all 14759
= 2581 1261
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
imp 1259 14765
imp 14766 89
imp 14767 1141
imp 1126 14768
all 14769
all 14770
= 2482 1134
imp 14772 89
all 14773
imp 14774 89
imp 14775 89
imp 1132 14776
imp 14777 89
imp 1283 14778
imp 1276 14779
imp 14771 14780
all 14781
all 14782
all 14783
all 14784
all 14785
spec 1292 622 2475
spec 14786 674 14787
spec 14760 142 14788
spec 14734 127 14789
spec 14695 1654 14790
spec 14671 17 14791
spec 14643 5 14792
mp 14586 14793 2475
= 526 481
imp 14795 89
all 14796
imp 14797 89
= 333 633
imp 14799 89
all 14800
imp 14801 89
imp 13937 8943
imp 14802 14803
= 1599 17
imp 14805 89
all 14806
imp 14807 89
imp 123 9183
imp 14808 14809
all 14810
spec 140 183 2475
spec 14811 13951 14812
spec 14804 1654 14813
spec 117 183 2475
mp 14798 14814 14815
mp 6709 14816 2475
mp 14585 14794 14817
mp 429 14818 2475
mp 14421 14581 14819
= 13761 4597
imp 14821 89
all 14822
imp 14823 89
* 633 288
s 14825
= 7 14826
imp 14827 89
all 14828
imp 14829 89
* 1 14826
+ 14831 5
= 674 14832
imp 14833 89
all 14834
imp 14835 89
imp 14836 89
imp 14830 14837
imp 14838 89
imp 14839 14455
imp 14824 14840
imp 14609 14841
spec 14671 183 14791
spec 14842 1 14843
mp 14586 14844 2475
mp 6709 14845 2475
mp 501 14846 2475
mp 14406 14820 14847
mp 14316 14391 14848
intro 14849
= 526 2189
imp 14851 89
all 14852
imp 14853 89
= 13761 6
imp 14855 89
all 14856
imp 14857 89
imp 8943 14858
spec 190 183 2475
spec 14859 665 14860
= 128 2189
imp 14862 89
all 14863
imp 14864 89
imp 8774 8943
imp 1174 14866
spec 225 17 2475
spec 14867 665 14868
= 526 2655
imp 14870 89
all 14871
imp 14872 89
imp 8971 1174
spec 964 17 2475
spec 14874 665 14875
imp 14858 8943
spec 964 183 2475
spec 14877 706 14878
mp 6709 14879 2475
mp 14873 14876 14880
mp 14865 14869 14881
mp 14301 14882 2475
mp 14854 14861 14883
mp 5367 14850 14884
mp 519 2475 14885
intro 14886
s 9882
+ 14888 1
s 6
s 14890
* 14891 288
s 14892
= 14889 14893
imp 14894 89
all 14895
imp 14896 89
* 1 14893
+ 14898 9882
= 674 14899
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
imp 14897 14904
imp 14905 89
subst 1834 17 665 2475 6278
s 12974
+ 14908 1
s 4597
* 14910 288
s 14911
= 14909 14912
imp 14913 89
all 14914
imp 14915 89
* 1 14912
+ 14917 12974
= 674 14918
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
imp 14916 14923
imp 14924 89
* 2655 142
s 14926
= 184 14927
imp 14928 89
all 14929
imp 14930 89
* 1 14927
+ 14932 17
= 288 14933
imp 14934 89
all 14935
imp 14936 89
imp 14937 89
imp 14931 14938
imp 14939 89
= 2158 14927
imp 14941 89
all 14942
imp 14943 89
+ 14932 674
= 288 14945
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
imp 14944 14950
imp 14951 89
* 2695 288
s 14953
= 2493 14954
imp 14955 89
all 14956
imp 14957 89
* 1 14954
+ 14959 622
= 674 14960
imp 14961 89
all 14962
imp 14963 89
imp 14964 89
imp 14958 14965
imp 14966 89
= 7 14954
imp 14968 89
all 14969
imp 14970 89
+ 14959 5
= 674 14972
imp 14973 89
all 14974
imp 14975 89
imp 14976 89
imp 14971 14977
imp 14978 89
= 674 1
imp 14979 14980
imp 14967 14981
* 2735 674
s 14983
= 184 14984
imp 14985 89
all 14986
imp 14987 89
* 1 14984
+ 14989 17
= 622 14990
imp 14991 89
all 14992
imp 14993 89
imp 14994 89
imp 14988 14995
imp 14996 89
= 7 14984
imp 14998 89
all 14999
imp 15000 89
+ 14989 5
= 622 15002
imp 15003 89
all 15004
imp 15005 89
imp 15006 89
imp 15001 15007
imp 15008 89
imp 15009 119
imp 14997 15010
all 15011
= 7 14408
imp 15013 89
all 15014
imp 15015 89
+ 14413 5
= 762 15017
imp 15018 89
all 15019
imp 15020 89
imp 15021 89
imp 15016 15022
imp 15023 89
imp 15024 119
imp 14421 15025
all 15026
all 15027
= 665 422
imp 15029 89
all 15030
imp 15031 89
imp 15032 89
imp 420 15033
imp 15034 89
= 665 434
imp 15036 89
all 15037
imp 15038 89
imp 15039 89
imp 433 15040
imp 15041 89
imp 15042 119
imp 15035 15043
all 15044
all 15045
all 15046
spec 447 142 2475
spec 15047 127 15048
spec 15028 665 15049
spec 15012 288 15050
spec 14982 5 15051
* 2655 622
s 15053
= 2158 15054
imp 15055 89
all 15056
imp 15057 89
* 1 15054
+ 15059 674
= 762 15060
imp 15061 89
all 15062
imp 15063 89
imp 15064 89
imp 15058 15065
imp 15066 89
= 2871 6705
imp 15068 89
all 15069
imp 15070 89
= 4019 4597
imp 15072 89
all 15073
imp 15074 89
* 2695 762
s 15076
= 7 15077
imp 15078 89
all 15079
imp 15080 89
* 1 15077
+ 15082 5
= 665 15083
imp 15084 89
all 15085
imp 15086 89
imp 15087 89
imp 15081 15088
imp 15089 89
imp 15090 14979
imp 15075 15091
spec 14380 665 2475
spec 15092 288 15093
= 2871 2655
imp 15095 89
all 15096
imp 15097 89
= 4019 2695
imp 15099 89
all 15100
imp 15101 89
= 4019 5
imp 15103 89
all 15104
imp 15105 89
imp 15106 15106
imp 15102 15107
+ 2735 1
= 15109 17
imp 15110 89
all 15111
imp 15112 89
= 15109 5
imp 15114 89
all 15115
imp 15116 89
imp 123 15117
imp 15113 15118
all 15119
spec 140 706 2475
spec 15120 706 15121
spec 15108 1654 15122
spec 107 706 2475
mp 15098 15123 15124
spec 117 706 2475
mp 15071 15125 15126
mp 15071 15094 15127
mp 15067 15128 2475
mp 14952 15052 15129
s 9074
= 526 15131
imp 15132 89
all 15133
imp 15134 89
* 1 15131
+ 15136 127
= 674 15137
imp 15138 89
all 15139
imp 15140 89
imp 15141 89
imp 15135 15142
imp 15143 89
subst 15144 17 665 2475 2475
mp 14940 15130 15145
+ 622 5
s 15147
+ 15148 1
= 15149 14912
imp 15150 89
all 15151
imp 15152 89
+ 14917 15147
= 674 15154
imp 15155 89
all 15156
imp 15157 89
imp 15158 89
imp 15153 15159
imp 15160 89
* 6705 142
s 15162
= 7 15163
imp 15164 89
all 15165
imp 15166 89
* 1 15163
+ 15168 5
= 288 15169
imp 15170 89
all 15171
imp 15172 89
imp 15173 89
imp 15167 15174
imp 15175 89
= 2734 15163
imp 15177 89
all 15178
imp 15179 89
+ 15168 665
= 288 15181
imp 15182 89
all 15183
imp 15184 89
imp 15185 89
imp 15180 15186
imp 15187 89
* 4597 288
s 15189
= 2871 15190
imp 15191 89
all 15192
imp 15193 89
* 1 15190
+ 15195 2189
= 674 15196
imp 15197 89
all 15198
imp 15199 89
imp 15200 89
imp 15194 15201
imp 15202 89
= 7 15190
imp 15204 89
all 15205
imp 15206 89
+ 15195 5
= 674 15208
imp 15209 89
all 15210
imp 15211 89
imp 15212 89
imp 15207 15213
imp 15214 89
= 665 1
imp 15215 15216
imp 15203 15217
* 5591 674
s 15219
= 184 15220
imp 15221 89
all 15222
imp 15223 89
* 1 15220
+ 15225 17
= 622 15226
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
imp 15224 15231
imp 15232 89
= 7 15220
imp 15234 89
all 15235
imp 15236 89
+ 15225 5
= 622 15238
imp 15239 89
all 15240
imp 15241 89
imp 15242 89
imp 15237 15243
imp 15244 89
imp 15245 119
imp 15233 15246
all 15247
spec 15028 706 15049
spec 15248 762 15249
spec 15218 1 15250
* 6705 622
s 15252
= 2734 15253
imp 15254 89
all 15255
imp 15256 89
* 1 15253
+ 15258 665
= 762 15259
imp 15260 89
all 15261
imp 15262 89
imp 15263 89
imp 15257 15264
imp 15265 89
+ 6705 1
= 15267 6705
imp 15268 89
all 15269
imp 15270 89
+ 4597 1
= 15272 4597
imp 15273 89
all 15274
imp 15275 89
* 4597 762
s 15277
= 7 15278
imp 15279 89
all 15280
imp 15281 89
* 1 15278
+ 15283 5
= 665 15284
imp 15285 89
all 15286
imp 15287 89
imp 15288 89
imp 15282 15289
imp 15290 89
imp 15291 15215
imp 15276 15292
spec 14380 706 2475
spec 15293 762 15294
spec 107 1654 2475
mp 15271 15295 15296
mp 15266 15297 2475
mp 15188 15251 15298
* 14890 288
s 15300
= 184 15301
imp 15302 89
all 15303
imp 15304 89
* 1 15301
+ 15306 17
= 674 15307
imp 15308 89
all 15309
imp 15310 89
imp 15311 89
imp 15305 15312
imp 15313 89
subst 15314 17 665 2475 2475
mp 15176 15299 15315
subst 15161 762 1 15316 2475
subst 14925 288 5 15146 15317
subst 14906 665 17 14907 15318
mp 519 2475 15319
intro 15320
mp 14301 14887 15321
intro 15322
dne 15323
intro 15324
intro 15325
intro 15326
gen 15327
gen 15328
gen 15329
mp 6713 2475 15330
mp 13515 15331 2475
intro 15332
mp 13518 14299 15333
intro 15334
mp 13521 14229 15335
intro 15336
mp 13524 14171 15337
intro 15338
mp 14169 14170 15339
intro 15340
intro 15341
mp 13986 2475 2475
intro 15343
intro 15344
mp 13988 2475 15345
intro 15346
dne 15347
mp 13986 15342 15348
intro 15349
mp 13515 2475 2475
intro 15351
intro 15352
mp 13988 2475 15353
intro 15354
dne 15355
mp 13515 15350 15356
intro 15357
mp 13989 15358 2475
mp 14109 2475 15359
intro 15360
gen 15361
mp 13991 2475 15362
intro 15363
dne 15364
mp 14079 2475 15365
intro 15366
gen 15367
mp 13994 14050 15368
intro 15369
dne 15370
mp 13530 13978 15371
intro 15372
mp 13533 13604 15373
intro 15374
mp 13603 2475 15375
intro 15376
gen 15377
mp 13553 13567 15378
intro 15379
dne 15380
intro 15381
mp 1316 2475 2475
intro 15383
intro 15384
mp 1318 2475 15385
intro 15386
dne 15387
mp 1316 15382 15388
intro 15389
mp 1301 2475 2475
intro 15391
intro 15392
mp 1318 2475 15393
intro 15394
dne 15395
mp 1301 15390 15396
intro 15397
mp 1319 2475 2475
intro 15399
intro 15400
mp 1321 2475 15401
intro 15402
dne 15403
mp 1319 15398 15404
intro 15405
mp 480 2475 2475
intro 15407
intro 15408
mp 1321 2475 15409
intro 15410
dne 15411
mp 480 15406 15412
intro 15413
mp 1322 2475 2475
intro 15415
intro 15416
mp 1324 2475 15417
intro 15418
dne 15419
mp 1322 15414 15420
intro 15421
mp 463 2475 2475
intro 15423
intro 15424
mp 1324 2475 15425
intro 15426
dne 15427
mp 463 15422 15428
intro 15429
mp 1325 15430 2475
mp 13536 2475 15431
intro 15432
gen 15433
mp 1327 2475 15434
intro 15435
dne 15436
mp 13502 2475 15437
intro 15438
gen 15439
mp 1330 2475 15440
intro 15441
dne 15442
intro 15443
gen 15444
gen 15445
mp 1383 13469 15446
intro 15447
imp 15024 89
all 15449
imp 1268 89
all 15451
imp 15452 89
= 2189 393
imp 15454 89
all 15455
imp 15456 89
imp 15457 89
imp 391 15458
imp 15459 89
imp 15460 89
all 15461
imp 15462 89
all 15463
spec 620 674 2475
spec 15464 288 15465
spec 15453 5 15466
= 7 1022
imp 15468 89
all 15469
imp 15470 89
+ 13705 5
= 674 15472
imp 15473 89
all 15474
imp 15475 89
imp 15476 89
imp 15471 15477
imp 15478 89
= 184 13767
imp 15480 89
all 15481
imp 15482 89
+ 13772 17
= 622 15484
imp 15485 89
all 15486
imp 15487 89
imp 15488 89
imp 15483 15489
imp 15490 89
= 7 13767
imp 15492 89
all 15493
imp 15494 89
+ 13772 5
= 622 15496
imp 15497 89
all 15498
imp 15499 89
imp 15500 89
imp 15495 15501
imp 15502 89
imp 15503 119
imp 15491 15504
= 7 13822
imp 15506 89
all 15507
imp 15508 89
+ 13827 5
= 762 15510
imp 15511 89
all 15512
imp 15513 89
imp 15514 89
imp 15509 15515
imp 15516 89
imp 15517 119
imp 13835 15518
all 15519
= 7 13870
imp 15521 89
all 15522
imp 15523 89
+ 13875 5
= 665 15525
imp 15526 89
all 15527
imp 15528 89
imp 15529 89
imp 15524 15530
imp 15531 89
imp 15532 119
imp 13883 15533
all 15534
all 15535
= 2189 422
imp 15537 89
all 15538
imp 15539 89
imp 15540 89
imp 420 15541
imp 15542 89
= 2189 434
imp 15544 89
all 15545
imp 15546 89
imp 15547 89
imp 433 15548
imp 15549 89
imp 15550 119
imp 15543 15551
all 15552
all 15553
all 15554
spec 447 288 2475
spec 15555 142 15556
spec 15536 17 15557
spec 15520 1 15558
spec 15505 5 15559
= 526 142
imp 15561 89
all 15562
imp 15563 89
= 333 288
imp 15565 89
all 15566
imp 15567 89
imp 14640 15503
imp 15568 15569
imp 14377 1236
imp 1221 15571
all 15572
spec 15573 17 2475
spec 15570 1 15574
mp 15564 15575 2475
mp 15024 15576 2475
mp 15479 15560 15577
mp 13713 15578 2475
subst 14640 1 5 15579 2475
mp 14421 2475 15580
intro 15581
gen 15582
mp 15450 15467 15583
intro 15584
dne 15585
intro 15586
intro 15587
intro 15588
gen 15589
gen 15590
gen 15591
gen 15592
gen 15593
gen 15594
gen 15595
mp 1293 15448 15596
intro 15597
imp 1010 275
imp 250 15599
all 15600
+ 288 17
+ 15602 1
= 15603 5
imp 15604 89
all 15605
imp 15606 89
imp 15607 89
imp 15601 15608
imp 15609 89
imp 15610 89
imp 250 15611
imp 15612 89
imp 15613 89
all 15614
+ 10483 1
= 15616 5
imp 15617 89
all 15618
imp 15619 89
imp 15620 89
imp 972 15621
imp 15622 89
imp 15623 89
imp 250 15624
imp 15625 89
imp 15626 89
all 15627
imp 15628 89
spec 982 128 2475
spec 15629 5 15630
imp 8265 14011
all 15632
all 15633
imp 15634 89
imp 785 15635
imp 15636 89
imp 15637 89
all 15638
imp 15639 89
imp 15640 89
all 15641
imp 15642 89
imp 1236 1189
imp 1221 15644
all 15645
all 15646
imp 15647 89
all 15648
= 8 288
imp 15650 89
all 15651
imp 15652 89
imp 15653 275
imp 250 15654
all 15655
imp 1268 1189
imp 8265 15657
all 15658
all 15659
imp 15660 89
all 15661
imp 15662 89
imp 8996 15663
imp 15656 15664
imp 250 15665
= 4384 5
imp 15667 89
all 15668
imp 15669 89
imp 14377 1189
imp 1126 15671
all 15672
all 15673
imp 15674 89
all 15675
imp 15676 89
imp 15670 15677
imp 972 15678
imp 250 15679
all 15680
= 4412 5
imp 15682 89
all 15683
imp 15684 89
imp 14717 1189
imp 1126 15686
all 15687
all 15688
imp 15689 89
all 15690
imp 15691 89
imp 15685 15692
imp 972 15693
imp 250 15694
all 15695
all 15696
spec 1202 142 2475
spec 15697 127 15698
spec 15681 17 15699
spec 15666 1 15700
mp 250 15701 2475
mp 15601 15702 2475
= 3619 15602
imp 15704 89
all 15705
imp 15706 89
= 8992 10483
imp 15708 89
all 15709
imp 15710 89
imp 15620 8996
imp 15711 15712
= 4384 17
imp 15714 89
all 15715
imp 15716 89
imp 123 15670
imp 15717 15718
all 15719
spec 140 142 2475
spec 15720 5125 15721
spec 15713 1 15722
= 5125 5125
spec 15705 5 2475
refl 5125
law 15726
mp 15724 15725 15727
intro 15728
mp 15707 15723 15729
mp 15607 15730 2475
mp 13109 15703 15731
= 184 762
imp 15733 89
all 15734
imp 15735 89
imp 14377 400
imp 15736 15737
all 15738
all 15739
imp 15740 89
imp 1611 15741
imp 15742 89
imp 15743 89
all 15744
imp 15745 89
imp 15746 89
all 15747
imp 15748 89
* 334 127
s 15750
= 333 15751
imp 15752 89
all 15753
imp 15754 89
* 1 15751
+ 15756 142
= 5 15757
imp 15758 89
all 15759
imp 15760 89
imp 15761 89
imp 15755 15762
imp 15763 89
= 7 1019
imp 15765 89
all 15766
imp 15767 89
* 1 1019
+ 15769 5
= 142 15770
imp 15771 89
all 15772
imp 15773 89
imp 15774 89
imp 15768 15775
imp 15776 89
= 127 15770
imp 15778 89
all 15779
imp 15780 89
imp 15781 89
imp 15768 15782
imp 15783 89
imp 15777 15784
imp 8265 15785
all 15786
all 15787
imp 15788 89
imp 15764 15789
imp 15790 89
imp 15791 89
all 15792
imp 15653 300
imp 250 15794
all 15795
imp 9000 296
imp 250 15797
all 15798
* 675 142
s 15800
= 184 15801
imp 15802 89
all 15803
imp 15804 89
* 1 15801
+ 15806 17
= 5 15807
imp 15808 89
all 15809
imp 15810 89
imp 15811 89
imp 15805 15812
imp 15813 89
= 288 1134
imp 15815 89
all 15816
imp 15817 89
imp 15818 89
imp 1132 15819
imp 15820 89
imp 15821 1148
imp 15736 15822
all 15823
all 15824
imp 15825 89
imp 15814 15826
imp 15827 89
imp 15828 89
all 15829
imp 15830 89
imp 969 15831
imp 15799 15832
imp 1112 15833
imp 969 292
imp 250 15835
all 15836
= 5 13706
imp 15838 89
all 15839
imp 15840 89
imp 15841 89
imp 13704 15842
imp 15843 89
= 674 1229
imp 15845 89
all 15846
imp 15847 89
imp 15848 89
imp 1227 15849
imp 15850 89
= 127 1229
imp 15852 89
all 15853
imp 15854 89
imp 15855 89
imp 1227 15856
imp 15857 89
imp 15851 15858
imp 1126 15859
all 15860
all 15861
imp 15862 89
imp 15844 15863
imp 15864 89
imp 15865 89
all 15866
imp 15867 89
imp 1010 15868
imp 15837 15869
imp 1006 15870
all 15871
spec 1164 1 2475
spec 1163 5 15873
spec 15872 127 15874
spec 15834 17 15875
mp 941 15876 2475
mp 15796 15877 2475
= 15616 17
imp 15879 89
all 15880
imp 15881 89
= 128 10483
imp 15883 89
all 15884
imp 15885 89
= 143 10488
imp 15887 89
all 15888
imp 15889 89
+ 10488 1
= 15891 5
imp 15892 89
all 15893
imp 15894 89
imp 15895 1174
imp 15890 15896
imp 123 13109
imp 13045 15898
all 15899
spec 140 17 2475
spec 15900 15602 15901
spec 15897 5 15902
+ 17 288
= 15904 15602
spec 15884 288 2475
spec 4458 288 4459
mp 15905 15906 15907
intro 15908
mp 15886 15903 15909
mp 15882 15910 2475
mp 132 15878 15911
= 184 665
imp 15913 89
all 15914
imp 15915 89
imp 14605 400
imp 15916 15917
all 15918
all 15919
imp 15920 89
imp 10055 15921
imp 15922 89
imp 15923 89
all 15924
imp 15925 89
imp 15926 89
all 15927
imp 15928 89
spec 15927 1 2475
imp 1268 15784
imp 8265 15931
all 15932
all 15933
imp 15934 89
imp 15764 15935
imp 15936 89
spec 15744 17 2475
mp 15764 2475 2475
* 354 674
s 15940
= 7 15941
imp 15942 89
all 15943
imp 15944 89
* 1 15941
+ 15946 5
= 288 15947
imp 15948 89
all 15949
imp 15950 89
imp 15951 89
imp 15945 15952
imp 15953 89
= 142 15947
imp 15955 89
all 15956
imp 15957 89
imp 15958 89
imp 15945 15959
imp 15960 89
imp 15954 15961
imp 8783 15962
= 288 1229
imp 15964 89
all 15965
imp 15966 89
imp 15967 89
imp 1227 15968
imp 15969 89
imp 15851 15970
imp 15916 15971
all 15972
spec 15973 5 2475
spec 15963 1 15974
mp 8265 15975 2475
* 354 665
s 15977
= 7 15978
imp 15979 89
all 15980
imp 15981 89
* 1 15978
+ 15983 5
= 2189 15984
imp 15985 89
all 15986
imp 15987 89
imp 15988 89
imp 15982 15989
imp 15990 89
imp 15991 15954
imp 8783 15992
imp 14605 15851
imp 15916 15994
all 15995
spec 15996 5 2475
spec 15993 1 15997
mp 8265 15998 2475
mp 1268 15999 2475
mp 15777 15976 16000
intro 16001
intro 16002
gen 16003
gen 16004
mp 15934 15939 16005
intro 16006
mp 15937 15938 16007
intro 16008
mp 15746 15930 16009
intro 16010
intro 16011
mp 15788 2475 2475
intro 16013
intro 16014
mp 15790 2475 16015
intro 16016
dne 16017
mp 15788 16012 16018
intro 16019
intro 15939
intro 16021
mp 15790 2475 16022
intro 16023
dne 16024
mp 15764 16020 16025
intro 16026
mp 15791 16027 2475
mp 15929 2475 16028
intro 16029
gen 16030
mp 15793 15912 16031
intro 16032
dne 16033
mp 15749 2475 16034
intro 16035
gen 16036
mp 15649 15732 16037
intro 16038
dne 16039
intro 16040
mp 15607 2475 2475
intro 16042
intro 16043
mp 15609 2475 16044
intro 16045
dne 16046
mp 15607 16041 16047
intro 16048
mp 15601 2475 2475
intro 16050
intro 16051
mp 15609 2475 16052
intro 16053
dne 16054
mp 15601 16049 16055
intro 16056
mp 15610 2475 2475
intro 16058
intro 16059
mp 15612 2475 16060
intro 16061
dne 16062
mp 15610 16057 16063
intro 16064
mp 250 2475 2475
intro 16066
intro 16067
mp 15612 2475 16068
intro 16069
dne 16070
mp 250 16065 16071
intro 16072
mp 15613 16073 2475
mp 15643 2475 16074
intro 16075
gen 16076
mp 15615 15631 16077
intro 16078
dne 16079
gen 16080
gen 16081
gen 16082
gen 16083
mp 1253 15598 16084
intro 16085
imp 1236 15784
imp 1968 16087
all 16088
all 16089
imp 16090 89
all 16091
imp 16092 89
imp 969 16093
all 16094
spec 16094 5 2475
mp 8040 16096 8058
intro 16097
= 184 332
imp 16099 89
all 16100
imp 16101 89
imp 16102 16087
all 16103
all 16104
imp 16105 89
all 16106
imp 16107 89
imp 1057 16108
imp 16094 16109
all 16110
= 2 17
imp 16112 89
all 16113
imp 16114 89
= 184 0
imp 16116 89
all 16117
imp 16118 89
imp 16119 1190
all 16120
all 16121
imp 16122 89
all 16123
imp 16124 89
imp 16115 16125
ind 16094
= 674 15770
imp 16128 89
all 16129
imp 16130 89
imp 16131 89
imp 15768 16132
imp 16133 89
= 0 393
imp 16135 89
all 16136
imp 16137 89
imp 16138 89
imp 391 16139
imp 16140 89
imp 16134 16141
imp 16119 16142
all 16143
all 16144
spec 16123 0 2475
= 184 17
imp 16147 89
all 16148
imp 16149 89
spec 196 5 2475
= 526 0
imp 16152 89
all 16153
imp 16154 89
imp 112 8167
imp 16155 16156
= 333 17
imp 16158 89
all 16159
imp 16160 89
imp 123 8943
imp 16161 16162
all 16163
spec 140 6 2475
spec 16164 0 16165
spec 16157 5 16166
mp 16119 16167 2475
spec 112 5 2475
mp 16115 16168 16169
mp 16150 16151 16170
intro 16171
dne 16172
intro 16173
intro 16174
gen 16175
gen 16176
mp 16145 16146 16177
intro 16178
intro 16179
mp 16126 16127 16180
mp 969 2475 2475
= 184 334
imp 16183 89
all 16184
imp 16185 89
imp 1268 1148
imp 16186 16187
all 16188
all 16189
imp 16190 89
all 16191
imp 16192 89
= 622 15947
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
imp 15945 16198
imp 16199 89
imp 16200 89
all 16201
imp 1236 89
all 16203
imp 16204 89
= 665 393
imp 16206 89
all 16207
imp 16208 89
imp 16209 89
imp 391 16210
imp 16211 89
imp 16212 89
all 16213
imp 16214 89
all 16215
spec 620 288 2475
spec 16216 142 16217
spec 16205 5 16218
= 184 675
imp 16220 89
all 16221
imp 16222 89
imp 14377 15858
imp 16223 16224
all 16225
all 16226
imp 16227 89
all 16228
imp 16229 89
= 184 14615
imp 16231 89
all 16232
imp 16233 89
+ 14620 17
= 5 16235
imp 16236 89
all 16237
imp 16238 89
imp 16239 89
imp 16234 16240
imp 16241 89
imp 15970 15858
imp 1221 16243
all 16244
all 16245
imp 16246 89
imp 16242 16247
imp 16248 89
imp 16249 89
all 16250
imp 15653 2027
imp 250 16252
all 16253
* 334 674
s 16255
= 184 16256
imp 16257 89
all 16258
imp 16259 89
* 1 16256
+ 16261 17
= 5 16262
imp 16263 89
all 16264
imp 16265 89
imp 16266 89
imp 16260 16267
imp 16268 89
= 674 1261
imp 16270 89
all 16271
imp 16272 89
imp 16273 89
imp 1259 16274
imp 16275 89
= 127 1261
imp 16277 89
all 16278
imp 16279 89
imp 16280 89
imp 1259 16281
imp 16282 89
imp 16276 16283
imp 8265 16284
all 16285
all 16286
imp 16287 89
imp 16269 16288
imp 16289 89
imp 16290 89
all 16291
imp 16292 89
imp 15653 16293
imp 16254 16294
imp 8220 16295
imp 969 2354
imp 250 16297
all 16298
= 5 14414
imp 16300 89
all 16301
imp 16302 89
imp 16303 89
imp 14412 16304
imp 16305 89
= 622 14370
imp 16307 89
all 16308
imp 16309 89
imp 16310 89
imp 14368 16311
imp 16312 89
= 127 14370
imp 16314 89
all 16315
imp 16316 89
imp 16317 89
imp 14368 16318
imp 16319 89
imp 16313 16320
imp 1126 16321
all 16322
all 16323
imp 16324 89
imp 16306 16325
imp 16326 89
imp 16327 89
all 16328
imp 16329 89
imp 9000 16330
imp 16299 16331
imp 8240 16332
all 16333
= 762 1134
imp 16335 89
all 16336
imp 16337 89
imp 16338 89
imp 1132 16339
imp 16340 89
imp 16341 1148
imp 1126 16342
all 16343
all 16344
imp 16345 89
imp 1122 16346
imp 16347 89
imp 16348 89
all 16349
imp 16350 89
imp 969 16351
imp 1115 16352
imp 1112 16353
all 16354
all 16355
spec 1164 5 2475
spec 16356 127 16357
spec 16334 17 16358
spec 16296 1 16359
mp 1006 16360 2475
= 8 622
imp 16362 89
all 16363
imp 16364 89
imp 16365 2027
imp 250 16366
spec 16367 1 2475
mp 250 16368 2475
= 143 674
imp 16370 89
all 16371
imp 16372 89
imp 13109 123
imp 8138 16374
spec 140 1 2475
spec 139 127 16376
spec 16375 288 16377
mp 1010 16378 2475
mp 16373 16379 2475
mp 9000 16369 16380
intro 16381
intro 16382
gen 16383
mp 1013 16361 16384
= 4384 142
imp 16386 89
all 16387
imp 16388 89
= 25 762
imp 16390 89
all 16391
imp 16392 89
imp 15685 123
imp 16393 16394
spec 139 674 16376
spec 16395 127 16396
* 332 622
s 16398
= 7 16399
imp 16400 89
all 16401
imp 16402 89
* 1 16399
+ 16404 5
= 762 16405
imp 16406 89
all 16407
imp 16408 89
imp 16409 89
imp 16403 16410
imp 16411 89
= 8 762
imp 16413 89
all 16414
imp 16415 89
imp 16412 16416
= 8 665
imp 16418 89
all 16419
imp 16420 89
imp 1268 16421
all 16422
= 8 2189
imp 16424 89
all 16425
imp 16426 89
imp 15460 16427
all 16428
all 16429
spec 1169 674 2475
spec 16430 288 16431
spec 16423 17 16432
spec 16417 1 16433
mp 16200 16434 2475
mp 16365 16397 16435
mp 16389 16436 2475
mp 1010 16385 16437
= 184 623
imp 16439 89
all 16440
imp 16441 89
imp 14605 16283
imp 16442 16443
all 16444
all 16445
imp 16446 89
all 16447
imp 16448 89
spec 16447 1 2475
= 5 288
imp 16451 89
= 526 622
imp 16453 89
all 16454
imp 16455 89
= 674 15525
imp 16457 89
all 16458
imp 16459 89
imp 16460 89
imp 15524 16461
imp 16462 89
= 142 15525
imp 16464 89
all 16465
imp 16466 89
imp 16467 89
imp 15524 16468
imp 16469 89
imp 16463 16470
imp 16456 16471
= 288 14370
imp 16473 89
all 16474
imp 16475 89
imp 16476 89
imp 14368 16477
imp 16478 89
imp 16313 16479
imp 15736 16480
all 16481
spec 16482 5 2475
spec 16472 1 16483
mp 1221 16484 2475
= 7 14529
imp 16486 89
all 16487
imp 16488 89
+ 14534 5
= 1702 16490
imp 16491 89
all 16492
imp 16493 89
imp 16494 89
imp 16489 16495
imp 16496 89
imp 16497 16463
imp 16456 16498
imp 14663 16313
imp 15736 16500
all 16501
spec 16502 5 2475
spec 16499 1 16503
mp 1221 16504 2475
mp 14377 16505 2475
mp 15970 16485 16506
intro 16507
imp 1926 8167
imp 136 16509
spec 225 5 2475
spec 16510 288 16511
= 526 6
imp 16513 89
all 16514
imp 16515 89
imp 16516 136
spec 964 5 2475
spec 16517 288 16518
mp 16223 16519 2475
mp 8143 16512 16520
mp 16452 16521 2475
mp 1221 16508 16522
mp 15858 2475 16523
intro 16524
* 6 762
s 16526
= 184 16527
imp 16528 89
all 16529
imp 16530 89
* 1 16527
+ 16532 17
= 142 16533
imp 16534 89
all 16535
imp 16536 89
imp 16537 89
imp 16531 16538
imp 16539 89
subst 1854 5 288 2475 6382
* 675 665
s 16542
= 7 16543
imp 16544 89
all 16545
imp 16546 89
* 1 16543
+ 16548 5
= 2189 16549
imp 16550 89
all 16551
imp 16552 89
imp 16553 89
imp 16547 16554
imp 16555 89
* 623 762
s 16557
= 7 16558
imp 16559 89
all 16560
imp 16561 89
* 1 16558
+ 16563 5
= 142 16564
imp 16565 89
all 16566
imp 16567 89
imp 16568 89
imp 16562 16569
imp 16570 89
= 333 16543
imp 16572 89
all 16573
imp 16574 89
+ 16548 142
= 2189 16576
imp 16577 89
all 16578
imp 16579 89
imp 16580 89
imp 16575 16581
imp 16582 89
* 623 2189
s 16584
= 1599 16585
imp 16586 89
all 16587
imp 16588 89
* 1 16585
+ 16590 288
= 1702 16591
imp 16592 89
all 16593
imp 16594 89
imp 16595 89
imp 16589 16596
imp 16597 89
= 7 16585
imp 16599 89
all 16600
imp 16601 89
+ 16590 5
= 1702 16603
imp 16604 89
all 16605
imp 16606 89
imp 16607 89
imp 16602 16608
imp 16609 89
imp 16610 2411
imp 16598 16611
* 832 1702
s 16613
= 184 16614
imp 16615 89
all 16616
imp 16617 89
* 1 16614
+ 16619 17
= 2287 16620
imp 16621 89
all 16622
imp 16623 89
imp 16624 89
imp 16618 16625
imp 16626 89
= 7 16614
imp 16628 89
all 16629
imp 16630 89
+ 16619 5
= 2287 16632
imp 16633 89
all 16634
imp 16635 89
imp 16636 89
imp 16631 16637
imp 16638 89
imp 16639 119
imp 16627 16640
all 16641
* 354 2287
s 16643
= 184 16644
imp 16645 89
all 16646
imp 16647 89
* 1 16644
+ 16649 17
= 2481 16650
imp 16651 89
all 16652
imp 16653 89
imp 16654 89
imp 16648 16655
imp 16656 89
= 7 16644
imp 16658 89
all 16659
imp 16660 89
+ 16649 5
= 2481 16662
imp 16663 89
all 16664
imp 16665 89
imp 16666 89
imp 16661 16667
imp 16668 89
imp 16669 119
imp 16657 16670
all 16671
all 16672
= 2482 422
imp 16674 89
all 16675
imp 16676 89
imp 16677 89
imp 420 16678
imp 16679 89
= 2482 434
imp 16681 89
all 16682
imp 16683 89
imp 16684 89
imp 433 16685
imp 16686 89
imp 16687 119
imp 16680 16688
all 16689
all 16690
all 16691
spec 447 665 2475
spec 16692 762 16693
spec 16673 288 16694
spec 16642 127 16695
spec 16612 1 16696
mp 16583 16697 2475
mp 16556 16698 2475
subst 16571 127 1 16699 2475
intro 16700
* 6 2189
s 16702
= 184 16703
imp 16704 89
all 16705
imp 16706 89
* 1 16703
+ 16708 17
= 1702 16709
imp 16710 89
all 16711
imp 16712 89
imp 16713 89
imp 16707 16714
imp 16715 89
refl 288
law 16717
subst 8565 288 5 16541 16718
subst 16716 5 288 16719 2475
mp 16556 16701 16720
subst 16540 288 5 16541 16721
mp 15858 2475 16722
intro 16723
mp 16452 16525 16724
intro 16725
dne 16726
intro 16727
intro 16728
gen 16729
gen 16730
mp 16227 16450 16731
intro 16732
intro 16733
mp 16246 2475 2475
intro 16735
intro 16736
mp 16248 2475 16737
intro 16738
dne 16739
mp 16246 16734 16740
intro 16741
mp 16242 2475 2475
intro 16743
intro 16744
mp 16248 2475 16745
intro 16746
dne 16747
mp 16242 16742 16748
intro 16749
mp 16249 16750 2475
mp 16449 2475 16751
intro 16752
gen 16753
mp 16251 16438 16754
intro 16755
dne 16756
mp 16230 2475 16757
intro 16758
gen 16759
mp 16202 16219 16760
intro 16761
dne 16762
mp 16193 2475 16763
intro 16764
gen 16765
mp 16092 16182 16766
intro 16767
dne 16768
intro 16769
= 25 183
imp 16771 89
all 16772
imp 16773 89
imp 201 123
imp 16774 16775
spec 139 208 16376
spec 16776 17 16777
spec 117 1 2475
mp 117 16778 16779
mp 1057 16780 2475
mp 969 16770 16781
intro 16782
intro 16783
gen 16784
mp 16111 16181 16785
mp 16095 16098 16786
intro 16787
intro 16788
intro 16789
gen 16790
gen 16791
gen 16792
gen 16793
mp 1203 16086 16794
intro 16795
mp 397 2475 2475
intro 16797
intro 16798
mp 399 2475 16799
intro 16800
dne 16801
+ 5 392
= 16803 142
spec 8136 392 2475
* 5 416
+ 17 16806
= 16807 1
subst 4828 142 393 2475 5903
spec 8598 392 8599
subst 16808 393 142 16809 16810
mp 16804 16805 16811
intro 16812
mp 8138 2475 16813
intro 16814
gen 16815
mp 396 16802 16816
intro 16817
dne 16818
intro 16819
gen 16820
gen 16821
gen 16822
gen 16823
mp 1170 16796 16824
intro 16825
* 15131 1
* 14615 17
s 16828
= 16827 16829
imp 16830 89
all 16831
imp 16832 89
imp 1877 16833
all 16834
imp 16835 89
all 16836
imp 219 292
imp 250 16838
all 16839
* 6 674
s 16841
* 16842 1
* 15941 17
s 16844
= 16843 16845
imp 16846 89
all 16847
imp 16848 89
imp 1057 16849
all 16850
imp 16851 89
all 16852
imp 16853 89
imp 16840 16854
imp 1006 16855
spec 1074 17 2475
spec 16856 5 16857
mp 1112 16858 2475
mp 1115 16859 2475
= 526 14615
imp 16861 89
all 16862
imp 16863 89
+ 14620 127
= 5 16865
imp 16866 89
all 16867
imp 16868 89
imp 16869 89
imp 16864 16870
imp 16871 89
imp 1236 15858
imp 1221 16873
all 16874
all 16875
imp 16876 89
imp 16872 16877
imp 16878 89
imp 16879 89
all 16880
imp 16881 89
* 416 5
s 16883
* 415 288
+ 16885 17
* 16884 16886
+ 288 16887
= 16888 422
imp 16889 89
all 16890
imp 16891 89
imp 16892 89
imp 420 16893
imp 16894 89
* 16256 127
s 16896
* 16255 622
+ 16898 142
* 16897 16899
+ 622 16900
= 16901 1134
imp 16902 89
all 16903
imp 16904 89
imp 16905 89
imp 1132 16906
imp 16907 89
imp 1141 16908
imp 1126 16909
all 16910
all 16911
imp 16912 89
imp 16895 16913
imp 16914 89
s 401
* 386 142
+ 16917 5
* 16916 16918
+ 142 16919
spec 16880 16920 2475
= 25 415
imp 16922 89
all 16923
imp 16924 89
imp 136 16516
spec 190 5 2475
spec 16926 386 16927
= 143 415
imp 16929 89
all 16930
imp 16931 89
imp 13109 136
imp 8987 16933
= 143 17
imp 16935 89
all 16936
imp 16937 89
imp 123 1174
imp 16938 16939
all 16940
spec 140 5 2475
spec 16941 127 16942
spec 16934 386 16943
mp 8052 16944 2475
+ 14172 1
= 16946 415
imp 16947 89
all 16948
imp 16949 89
= 143 14172
imp 16951 89
all 16952
imp 16953 89
= 3619 14195
imp 16955 89
all 16956
imp 16957 89
+ 14195 1
= 16959 5
imp 16960 89
all 16961
imp 16962 89
imp 16963 13109
imp 16958 16964
= 8992 17
imp 16966 89
all 16967
imp 16968 89
imp 123 8996
imp 16969 16970
all 16971
* 51 127
spec 140 127 2475
spec 16972 16973 16974
spec 16965 386 16975
= 127 16973
spec 13130 16973 13131
= 1 14172
spec 56 127 2475
refl 16973
law 16981
subst 16979 16973 127 16980 16982
mp 16977 16978 16983
mp 16954 16976 16984
= 143 142
imp 16986 89
all 16987
imp 16988 89
= 16959 339
imp 16990 89
all 16991
imp 16992 89
imp 13109 16993
imp 8939 16994
= 246 334
imp 16996 89
all 16997
imp 16998 89
+ 13671 1
= 17000 771
imp 17001 89
all 17002
imp 17003 89
imp 123 17004
imp 16999 17005
all 17006
= 17000 163
imp 17008 89
all 17009
imp 17010 89
imp 123 17011
imp 1112 17012
all 17013
all 17014
spec 172 51 2475
spec 17015 183 17016
spec 17007 127 17017
spec 16995 127 17018
spec 597 17 2475
mp 8935 17019 17020
spec 107 127 2475
mp 16989 17021 17022
mp 16950 16985 17023
mp 16932 16945 17024
mp 16925 16928 17025
mp 420 2475 17026
* 1 16918
+ 17028 142
* 17029 387
+ 17030 5
= 16920 17031
spec 16890 17029 2475
s 1089
* 17034 16886
+ 288 17035
* 1 16886
+ 17037 288
* 17038 416
+ 17039 17
= 17036 17040
* 14615 1
s 17042
* 14614 674
+ 17044 5
* 17043 17045
+ 674 17046
* 1 17045
+ 17048 674
* 17049 14615
+ 17050 5
= 17047 17051
all 17052
* 16256 1
s 17054
* 16255 17
+ 17056 5
* 17055 17057
+ 17 17058
* 1 17057
+ 17060 17
* 17061 16256
+ 17062 5
= 17059 17063
all 17064
all 17065
spec 1087 386 2475
spec 17066 142 17067
spec 17053 5 17068
spec 17041 1 17069
mp 17032 17033 17070
intro 17071
mp 16892 17027 17072
intro 17073
mp 16895 2475 17074
* 1128 1
= 17076 16900
imp 17077 89
all 17078
imp 17079 89
* 14408 1
= 17081 5
imp 17082 89
all 17083
imp 17084 89
+ 762 5
= 17086 14414
imp 17087 89
all 17088
imp 17089 89
imp 17090 89
imp 14412 17091
imp 17092 89
imp 17085 17093
imp 14421 17094
+ 17044 127
* 16829 17096
= 184 14427
imp 17098 89
all 17099
imp 17100 89
+ 14432 17
= 665 17102
imp 17103 89
all 17104
imp 17105 89
imp 17106 89
imp 17101 17107
imp 17108 89
* 14427 1
= 17110 5
imp 17111 89
all 17112
imp 17113 89
+ 665 5
= 17115 17102
imp 17116 89
all 17117
imp 17118 89
imp 17119 89
imp 17101 17120
imp 17121 89
imp 17114 17122
imp 17109 17123
all 17124
= 184 15978
imp 17126 89
all 17127
imp 17128 89
+ 15983 17
= 2189 17130
imp 17131 89
all 17132
imp 17133 89
imp 17134 89
imp 17129 17135
imp 17136 89
* 15978 1
= 17138 5
imp 17139 89
all 17140
imp 17141 89
+ 2189 5
= 17143 17130
imp 17144 89
all 17145
imp 17146 89
imp 17147 89
imp 17129 17148
imp 17149 89
imp 17142 17150
imp 17137 17151
all 17152
all 17153
= 1702 422
imp 17155 89
all 17156
imp 17157 89
imp 17158 89
imp 420 17159
imp 17160 89
+ 1702 5
= 17162 422
imp 17163 89
all 17164
imp 17165 89
imp 17166 89
imp 420 17167
imp 17168 89
imp 1093 17169
imp 17161 17170
all 17171
all 17172
all 17173
spec 1107 674 2475
spec 17174 288 17175
spec 17154 5 17176
spec 17125 1 17177
spec 17095 17097 17178
mp 1141 17179 2475
= 17076 16897
imp 17181 89
all 17182
imp 17183 89
* 675 622
s 17185
* 17186 142
s 17187
= 17081 17188
imp 17189 89
all 17190
imp 17191 89
* 17188 5
= 17081 17193
imp 17194 89
all 17195
imp 17196 89
imp 17192 17197
= 17110 17
imp 17199 89
all 17200
imp 17201 89
= 17110 69
imp 17203 89
all 17204
imp 17205 89
imp 17202 17206
all 17207
spec 961 15131 2475
spec 17208 16829 17209
spec 17198 17096 17210
* 6 622
s 17212
* 17213 1
= 17214 17188
imp 17215 89
all 17216
imp 17217 89
imp 8526 17218
spec 17219 5 2475
mp 1126 17220 2475
mp 17184 17211 17221
mp 17080 17180 17222
intro 17223
intro 17224
gen 17225
gen 17226
mp 16912 17075 17227
intro 17228
mp 16915 16921 17229
intro 17230
mp 16882 2475 17231
intro 17232
gen 17233
mp 16837 16860 17234
intro 17235
dne 17236
intro 17237
intro 17238
intro 17239
gen 17240
gen 17241
gen 17242
gen 17243
mp 1165 16826 17244
intro 17245
mp 420 2475 2475
intro 17247
intro 17248
mp 428 2475 17249
intro 17250
dne 17251
mp 420 2475 17252
mp 426 2475 2475
intro 17254
intro 17255
mp 428 2475 17256
intro 17257
dne 17258
+ 674 17
= 17260 16865
imp 17261 89
all 17262
imp 17263 89
= 17042 17
imp 17265 89
all 17266
+ 16261 142
= 10098 17268
imp 17269 89
all 17270
imp 17271 89
* 8 14615
+ 17273 127
= 17260 17274
spec 17270 8 2475
* 18 16256
+ 17277 142
= 4457 17278
* 5 14615
+ 17280 127
= 1 622
refl 674
law 17283
subst 17282 674 17281 2475 17284
* 17 16256
+ 17286 142
+ 17287 1
= 17288 17278
* 16256 5
= 1 17290
refl 17042
law 17292
subst 17291 17042 17 2475 17293
subst 1834 17 17042 17294 6278
+ 17287 17290
= 17296 1
* 1 7571
* 5 7571
+ 10721 127
+ 17299 17300
+ 5 17301
+ 4826 17302
+ 17298 17303
+ 1 17304
= 1 17278
= 17278 1
+ 17299 10721
+ 5 17308
+ 4826 17309
+ 17298 17310
+ 1 17311
+ 17312 127
* 5 7637
* 17 7637
+ 17315 12167
+ 17 17316
+ 3677 17317
+ 17314 17318
+ 5 17319
+ 17320 142
= 17321 1
+ 17311 127
+ 1 17323
+ 17319 142
+ 5 17325
= 17326 8
= 17325 1
+ 17310 127
+ 17298 17329
+ 17318 142
+ 17314 17331
+ 17314 1
= 17332 17333
= 17331 1
+ 17309 127
+ 4826 17336
+ 17317 142
+ 3677 17338
= 17339 5951
= 17338 1
+ 17308 127
+ 5 17342
+ 17316 142
+ 17 17344
= 17345 25
+ 17316 1
+ 12167 1
+ 17315 17348
= 17347 17349
* 674 622
* 127 17351
+ 17352 5
+ 17353 1
+ 17352 8
= 17354 17355
all 17356
spec 23 17299 2475
spec 17357 10721 17358
spec 17350 127 17359
refl 17343
law 17361
subst 17346 17342 17301 17360 17362
+ 17317 1
+ 17 17347
= 17364 17365
= 174 10969
all 17367
spec 23 5 2475
spec 17368 17308 17369
spec 17366 127 17370
subst 17341 17343 17302 17363 17371
refl 17337
law 17373
subst 17340 17336 17302 17372 17374
+ 17318 1
+ 3677 17364
= 17376 17377
spec 10765 17309 10766
spec 17378 127 17379
subst 17335 17337 17303 17375 17380
refl 17330
law 17382
subst 17334 17329 17303 17381 17383
+ 17319 1
+ 17314 17376
= 17385 17386
* 17 17351
+ 17388 5
+ 17389 1
+ 17388 8
= 17390 17391
all 17392
spec 23 17298 2475
spec 17393 17310 17394
spec 17387 127 17395
subst 17328 17330 17304 17384 17396
refl 17324
law 17398
subst 17327 17323 17304 17397 17399
+ 17320 1
+ 5 17385
= 17401 17402
spec 23 1 2475
spec 22 17311 17404
spec 17403 127 17405
subst 17322 17324 17305 17400 17406
= 17278 9115
= 17277 1
+ 7571 288
+ 51 17410
* 13 17411
+ 7637 674
+ 51 17413
* 12974 17414
= 17415 1
+ 17298 4826
+ 1 17417
+ 17418 17309
+ 17314 3677
+ 5 17420
+ 17421 17317
= 17422 1
+ 17417 17309
+ 1 17424
+ 17420 17317
+ 5 17426
= 17427 8
+ 17420 1
+ 17314 5951
= 17429 17430
spec 17393 4826 17394
spec 17431 17309 17432
refl 17425
law 17434
subst 17428 17424 17311 17433 17435
+ 17421 1
+ 5 17429
= 17437 17438
spec 22 17417 17404
spec 17439 17309 17440
subst 17423 17425 17312 17436 17441
* 1 17411
* 5 17411
+ 17443 17444
* 5 17414
* 17 17414
+ 17446 17447
= 17448 1
+ 17418 17444
+ 17421 17447
= 17451 17437
= 17447 1
* 5 51
* 5 17410
+ 17454 17455
* 17 17413
+ 6601 17457
= 17458 1
+ 5 17455
+ 17 17457
= 17461 25
+ 7637 1
* 17 17463
+ 17315 70
= 17464 17465
* 127 8
+ 163 950
= 17467 17468
all 17469
spec 74 5 2475
spec 17470 7571 17471
spec 17466 288 17472
refl 17460
law 17474
subst 17462 17455 17308 17473 17475
+ 1 17457
= 17458 17477
spec 53 5 2475
refl 17456
law 17480
subst 17478 17454 5 17479 17481
subst 17459 17460 17309 17476 17482
* 17 246
+ 6601 70
= 17484 17485
spec 17470 51 17471
spec 17486 17410 17487
subst 17453 17456 17309 17483 17488
refl 17450
law 17490
subst 17452 17444 17309 17489 17491
+ 1 17447
= 17448 17493
= 17446 1
* 1 17410
+ 52 17496
* 5 17413
+ 17454 17498
= 17499 1
+ 1 17496
+ 5 17498
= 17502 8
* 5 17463
+ 17314 59
= 17504 17505
spec 74 1 2475
spec 73 7571 17507
spec 17506 288 17508
refl 17501
law 17510
subst 17503 17496 17417 17509 17511
+ 1 17498
= 17499 17513
spec 53 1 2475
refl 17497
law 17516
subst 17514 52 1 17515 17517
subst 17500 17501 17418 17512 17518
* 5 246
+ 17454 59
= 17520 17521
spec 73 51 17507
spec 17522 17410 17523
subst 17495 17497 17418 17519 17524
refl 17445
law 17526
subst 17494 17443 17418 17525 17527
subst 17449 17450 17419 17492 17528
* 12974 1
+ 59 70
= 17530 17531
spec 80 1 2475
spec 79 5 17533
spec 17532 17411 17534
subst 17416 17445 17419 17529 17535
subst 17416 17419 17312 17442 17536
* 13 14615
* 12974 16256
= 17539 17530
= 16256 1
+ 17410 51
+ 17413 51
= 17543 1
+ 7571 9970
+ 7637 246
+ 51 17463
= 17546 17547
+ 17351 8
+ 17351 1
+ 5 17550
= 17549 17551
all 17552
spec 34 7571 2475
spec 17553 51 17554
spec 17548 288 17555
+ 7571 9821
+ 7637 10522
= 17558 17463
spec 12641 51 12642
refl 17557
law 17561
subst 17559 9821 9970 17560 17562
+ 17413 1
+ 7637 8992
= 17564 17565
+ 17351 5
+ 17567 1
= 17568 17549
all 17569
spec 23 7571 2475
spec 17570 288 17571
spec 17566 51 17572
subst 17544 17557 17545 17563 17573
subst 17544 17545 17411 17556 17574
s 17410
= 1 17543
+ 17410 0
s 17578
+ 17413 0
s 17580
= 17581 208
add0 17410
law 17583
refl 17579
law 17585
subst 17582 17578 17410 17584 17586
addS 17410 0
law 17588
subst 17544 17579 17576 17587 17589
refl 17542
law 17591
subst 17577 17542 17576 17590 17592
= 16256 208
= 16255 1
* 9812 288
* 9970 674
= 17597 1
+ 288 7571
spec 12641 7571 12642
+ 14195 7571
* 51 674
+ 17602 7637
+ 1 7637
= 17603 17604
spec 56 288 2475
refl 17601
law 17607
subst 17605 14195 288 17606 17608
* 9970 1
+ 55 1473
= 17610 17611
spec 4447 142 4448
spec 17612 288 17613
subst 17598 17601 17599 17609 17614
subst 17598 17599 17410 17600 17615
= 16255 5959
refl 14614
law 17618
subst 17617 332 9812 9837 17619
subst 17595 17596 17410 17616 17620
refl 14615
law 17622
subst 17594 14614 17410 17621 17623
subst 17541 17576 17542 17593 17624
subst 17541 17542 17411 17575 17625
refl 17538
law 17627
subst 17540 14615 17411 17626 17628
= 17277 16261
refl 17273
law 17631
subst 17630 8 13 12996 17632
subst 17409 17538 17412 17629 17633
subst 17409 17412 17312 17537 17634
refl 17274
law 17636
subst 17408 17273 17312 17635 17637
subst 17307 17313 17305 17407 17638
subst 17306 17274 17305 17639 17637
+ 17302 17418
+ 12167 142
+ 17315 17642
+ 17 17643
+ 17644 17421
= 17645 1
+ 4826 17301
+ 17298 17647
+ 1 17648
+ 5 17649
+ 3677 17643
+ 17314 17651
+ 5 17652
+ 17 17653
= 17654 1
+ 5 17648
+ 1 17656
+ 17 17652
+ 5 17658
= 17659 8
= 17658 1
+ 5 17647
+ 17298 17662
+ 17 17651
+ 17314 17664
= 17665 17333
+ 17 5951
+ 3677 25
= 17667 17668
all 10971
spec 34 5 2475
spec 17670 4826 17671
spec 17669 17301 17672
refl 17663
law 17674
subst 17666 17662 17303 17673 17675
+ 17 17333
+ 17314 25
= 17677 17678
spec 17670 17298 17671
spec 17679 17647 17680
subst 17661 17663 17304 17676 17681
refl 17657
law 17683
subst 17660 17656 17304 17682 17684
spec 17670 1 17671
spec 32 17648 17686
subst 17655 17657 17305 17685 17687
+ 17301 17418
+ 5 17689
+ 17643 17421
+ 17 17691
= 17692 25
= 17691 1
+ 4826 17300
+ 17298 17695
+ 1 17696
+ 17299 17697
+ 3677 17642
+ 17314 17699
+ 5 17700
+ 17315 17701
= 17702 1
+ 17299 17696
+ 1 17704
+ 17315 17700
+ 5 17706
= 17707 8
= 17706 1
+ 17299 17695
+ 17298 17710
+ 17315 17699
+ 17314 17712
= 17713 17333
+ 17315 5951
+ 17315 1
+ 3677 17716
= 17715 17717
+ 17352 1
+ 5 17719
= 17355 17720
all 17721
spec 34 17299 2475
spec 17722 4826 17723
spec 17718 17300 17724
refl 17711
law 17726
subst 17714 17710 17647 17725 17727
+ 17315 17333
+ 17314 17716
= 17729 17730
spec 17722 17298 17723
spec 17731 17695 17732
subst 17709 17711 17648 17728 17733
refl 17705
law 17735
subst 17708 17704 17648 17734 17736
+ 17315 8
+ 5 17716
= 17738 17739
spec 17722 1 17723
spec 17740 17696 17741
subst 17703 17705 17649 17737 17742
+ 17300 17418
+ 17299 17744
+ 17642 17421
+ 17315 17746
= 17747 17716
= 17746 1
+ 4826 127
+ 17298 17750
+ 1 17751
+ 10721 17752
+ 3677 142
+ 17314 17754
+ 5 17755
+ 12167 17756
= 17757 1
+ 10721 17751
+ 1 17759
+ 12167 17755
+ 5 17761
= 17762 8
= 17761 1
+ 10721 17750
+ 17298 17765
+ 12167 17754
+ 17314 17767
= 17768 17333
+ 12167 5951
+ 3677 17348
= 17770 17771
+ 12230 8
+ 12230 1
+ 5 17774
= 17773 17775
all 17776
spec 34 10721 2475
spec 17777 4826 17778
spec 17772 127 17779
refl 17766
law 17781
subst 17769 17765 17695 17780 17782
+ 12167 17333
+ 17314 17348
= 17784 17785
spec 17777 17298 17778
spec 17786 17750 17787
subst 17764 17766 17696 17783 17788
refl 17760
law 17790
subst 17763 17759 17696 17789 17791
+ 12167 8
+ 5 17348
= 17793 17794
spec 17777 1 17778
spec 17795 17751 17796
subst 17758 17760 17697 17792 17797
+ 127 17418
+ 10721 17799
+ 142 17421
+ 12167 17801
= 17802 17348
= 17801 1
+ 127 17417
+ 1 17805
+ 142 17420
+ 5 17807
= 17808 8
= 17807 1
+ 127 4826
+ 17298 17811
+ 142 3677
+ 17314 17813
= 17814 17333
spec 9899 4826 9900
refl 17812
law 17817
subst 17815 17811 17750 17816 17818
+ 142 17333
+ 17314 143
= 17820 17821
spec 10518 17298 10519
spec 17822 4826 17823
subst 17810 17812 17751 17819 17824
refl 17806
law 17826
subst 17809 17805 17751 17825 17827
spec 10518 1 10519
spec 5105 17417 17829
subst 17804 17806 17752 17828 17830
refl 17800
law 17832
subst 17803 17799 17752 17831 17833
+ 17642 1
+ 12167 143
= 17835 17836
+ 12230 5
+ 17838 1
= 17839 17773
all 17840
spec 23 10721 2475
spec 17841 127 17842
spec 17837 17418 17843
subst 17749 17800 17753 17834 17844
subst 17749 17753 17697 17798 17845
refl 17745
law 17847
subst 17748 17744 17697 17846 17848
+ 17643 1
+ 17315 17835
= 17850 17851
spec 17357 17300 17358
spec 17852 17418 17853
subst 17694 17745 17698 17849 17854
subst 17694 17698 17649 17743 17855
refl 17690
law 17857
subst 17693 17689 17649 17856 17858
+ 17644 1
+ 17 17850
= 17860 17861
spec 17368 17301 17369
spec 17862 17418 17863
subst 17646 17690 17650 17859 17864
subst 17646 17650 17305 17688 17865
+ 17302 17042
+ 17644 17290
= 17868 17860
= 17290 1
* 17411 1
* 17414 5
= 17872 1
* 17410 1
+ 55 17874
* 17413 5
+ 449 17876
= 17877 1
+ 1 17874
+ 5 17876
= 17880 8
= 17876 1
+ 7841 1473
* 7637 5
+ 17884 4683
= 17885 1
+ 17298 1473
+ 17314 4683
= 17888 17333
refl 17887
law 17890
subst 17889 1473 4826 5962 17891
= 17885 13278
= 17884 1
* 142 4826
* 288 3677
= 17896 1
* 7814 288
* 10721 1
* 5 1473
= 17899 17900
spec 85 142 7911
spec 17901 288 17902
* 1506 288
* 1471 674
= 17905 5959
refl 17904
law 17907
subst 17906 1506 7814 10820 17908
= 1 17905
spec 8010 1 8011
spec 7826 288 17911
subst 17910 17904 17895 17912 17908
subst 17897 17904 17898 17909 17913
subst 17897 17898 17298 17903 17914
* 288 4683
= 17916 1473
refl 7842
law 17918
subst 17917 1473 4826 5962 17919
* 7637 1
* 288 5958
= 17921 17922
spec 8010 288 8011
spec 17923 1 17924
subst 17894 7842 17895 17920 17925
subst 17894 17895 17298 17915 17926
refl 17883
law 17928
subst 17893 7841 17298 17927 17929
subst 17886 17887 17417 17892 17930
* 17413 1
+ 17921 5958
= 17932 17933
* 17567 1
* 17351 1
+ 17936 59
= 17935 17937
all 17938
spec 80 7571 2475
spec 17939 288 17940
spec 17934 1 17941
subst 17882 17883 17417 17931 17942
refl 17879
law 17944
subst 17881 17874 17417 17943 17945
+ 1 17876
= 17877 17947
spec 56 1 2475
refl 17875
law 17950
subst 17948 55 1 17949 17951
subst 17878 17879 17418 17946 17952
* 17414 1
+ 55 17932
= 17954 17955
spec 4447 17410 4448
spec 17956 1 17957
subst 17873 17875 17418 17953 17958
= 17290 64
subst 17960 14615 17411 17626 17293
subst 17870 17871 17418 17959 17961
refl 17867
law 17963
subst 17869 17042 17418 17962 17964
+ 1 17290
= 17296 17966
= 17287 1
= 17287 9115
= 17286 1
= 17286 70
refl 17280
law 17972
subst 17971 14615 17411 17626 17973
subst 17970 17444 17309 17489 17974
refl 17281
law 17976
subst 17969 17280 17309 17975 17977
subst 17968 17336 17302 17372 17978
+ 17281 17042
refl 17980
law 17981
subst 17967 17281 17302 17979 17982
subst 17297 17867 17641 17965 17983
subst 17297 17641 17305 17866 17984
subst 17297 17305 17274 17640 17985
subst 17289 17042 17 17295 17986
subst 17279 17281 674 17285 17987
mp 17275 17276 17988
intro 17989
mp 17272 2475 17990
intro 17991
gen 17992
mp 17267 2475 17993
intro 17994
dne 17995
mp 17264 2475 17996
intro 17997
gen 17998
mp 425 17259 17999
intro 18000
dne 18001
mp 1098 17253 18002
intro 18003
intro 18004
intro 18005
gen 18006
gen 18007
gen 18008
gen 18009
gen 18010
mp 1108 17246 18011
intro 18012
* 1204 1910
+ 127 18014
= 18015 1
* 1 7527
* 127 127
* 17 18018
* 1 18019
+ 17 2047
+ 5 18021
+ 18020 18022
+ 7894 18023
+ 18017 18024
+ 64 18025
* 5 1910
+ 18027 127
* 18028 332
+ 18029 17
= 1 18030
= 18030 1
+ 18020 18021
+ 7894 18033
+ 18017 18034
+ 64 18035
+ 18036 5
* 5 2042
* 142 142
* 127 18039
* 5 18040
+ 127 7531
+ 18041 18042
+ 7793 18043
+ 18038 18044
+ 7734 18045
+ 18046 17
= 18047 1
+ 18035 5
+ 64 18049
+ 18045 17
+ 7734 18051
+ 7734 1
= 18052 18053
= 18051 1
+ 18034 5
+ 18017 18056
+ 18044 17
+ 18038 18058
+ 18038 1
= 18059 18060
= 18058 1
+ 18033 5
+ 7894 18063
+ 18043 17
+ 7793 18065
+ 7793 1
= 18066 18067
= 18065 1
+ 18021 5
+ 18020 18070
+ 18042 17
+ 18041 18072
+ 18041 1
= 18073 18074
= 18072 1
+ 5 2047
+ 17 18077
+ 127 25
+ 17 128
= 18079 18080
spec 5106 5 5107
spec 18081 2047 18082
+ 2047 5
+ 17 18084
+ 7531 17
+ 127 18086
= 18087 128
+ 7531 1
+ 1 7531
= 18089 18090
spec 15 2047 2475
spec 18091 5 18092
refl 18085
law 18094
subst 18088 18084 18077 18093 18095
+ 18042 1
+ 127 18089
= 18097 18098
spec 5128 2047 5129
spec 18099 5 18100
subst 18076 18085 18078 18096 18101
subst 18076 18078 18022 18083 18102
refl 18071
law 18104
subst 18075 18070 18022 18103 18105
+ 18043 1
+ 18041 18097
= 18107 18108
* 288 288
* 142 18110
* 17 18111
+ 18112 5
+ 18113 1
+ 18112 8
= 18114 18115
all 18116
spec 23 18020 2475
spec 18117 18021 18118
spec 18109 5 18119
subst 18069 18071 18023 18106 18120
refl 18064
law 18122
subst 18068 18063 18023 18121 18123
+ 18044 1
+ 7793 18107
= 18125 18126
* 17 7571
+ 18128 5
+ 18129 1
+ 18128 8
= 18130 18131
all 18132
spec 23 7894 2475
spec 18133 18033 18134
spec 18127 5 18135
subst 18062 18064 18024 18124 18136
refl 18057
law 18138
subst 18061 18056 18024 18137 18139
+ 18045 1
+ 18038 18125
= 18141 18142
* 17 7485
+ 18144 5
+ 18145 1
+ 18144 8
= 18146 18147
all 18148
spec 23 18017 2475
spec 18149 18034 18150
spec 18143 5 18151
subst 18055 18057 18025 18140 18152
refl 18050
law 18154
subst 18054 18049 18025 18153 18155
+ 18046 1
+ 7734 18141
= 18157 18158
+ 18084 1
+ 2047 8
= 18160 18161
all 18162
spec 23 64 2475
spec 18163 18035 18164
spec 18159 5 18165
subst 18048 18050 18026 18156 18166
= 18030 42
= 18029 1
+ 7894 17
+ 64 18170
* 18171 4423
+ 7793 127
+ 7734 18173
* 18174 9812
= 18175 1
+ 64 18017
+ 18177 18034
+ 7734 18038
+ 18179 1
+ 7734 18060
= 18180 18181
spec 18163 18017 18164
spec 18182 18034 18183
* 64 4423
* 18170 4423
+ 18185 18186
* 7734 9812
* 18173 9812
+ 18188 18189
= 18190 1
+ 18177 18186
+ 18179 18189
= 18193 18180
= 18189 1
+ 7894 18020
+ 18196 18021
+ 7793 18041
+ 18198 1
+ 7793 18074
= 18199 18200
spec 18133 18020 18134
spec 18201 18021 18202
* 7894 4423
* 17 4423
+ 18204 18205
* 7793 9812
* 127 9812
+ 18207 18208
= 18209 1
+ 18196 18205
+ 18198 18208
= 18212 18199
= 18208 1
+ 6601 2047
+ 6210 7531
= 18216 18090
refl 18215
law 18218
subst 18217 6601 17 6949 18219
* 127 246
+ 6210 950
= 18221 18222
* 142 8
+ 1504 1506
= 18224 18225
all 18226
spec 74 17 2475
spec 18227 51 18228
spec 18223 127 18229
subst 18214 18215 18021 18220 18230
refl 18211
law 18232
subst 18213 18205 18021 18231 18233
+ 1 18208
= 18209 18235
= 18207 1
* 7894 51
* 7894 127
+ 18238 18239
* 7793 51
* 7793 142
+ 18241 18242
= 18243 1
+ 7894 18239
+ 7793 18242
= 18246 18067
= 18242 1
* 2047 127
* 1 18249
* 7531 142
* 5 18251
= 18252 59
spec 7963 127 7964
refl 18250
law 18255
subst 18253 18249 18019 18254 18256
* 7793 1
* 5 7961
= 18258 18259
spec 85 2047 7911
spec 18260 127 18261
subst 18248 18250 18020 18257 18262
refl 18245
law 18264
subst 18247 18239 18020 18263 18265
+ 1 18242
= 18243 18267
spec 53 7894 2475
refl 18240
law 18270
subst 18268 18238 7894 18269 18271
subst 18244 18245 18196 18266 18272
* 7793 246
+ 18241 18258
= 18274 18275
* 18128 8
* 18128 5
* 18128 1
+ 18278 18279
= 18277 18280
all 18281
spec 74 7894 2475
spec 18282 51 18283
spec 18276 127 18284
subst 18237 18240 18196 18273 18285
refl 18206
law 18287
subst 18236 18204 18196 18286 18288
subst 18210 18211 18197 18234 18289
* 18173 1
+ 18258 950
= 18291 18292
* 18129 1
+ 18279 59
= 18294 18295
all 18296
spec 80 7894 2475
spec 18297 17 18298
spec 18293 4423 18299
subst 18195 18206 18197 18290 18300
subst 18195 18197 18034 18203 18301
refl 18192
law 18303
subst 18194 18186 18034 18302 18304
+ 1 18189
= 18190 18306
= 18188 1
* 64 51
* 64 127
+ 18309 18310
* 7734 51
* 7734 142
+ 18312 18313
= 18314 1
+ 64 18310
+ 7734 18313
= 18317 18053
* 7734 1
* 5 70
= 18319 18320
spec 85 5 7911
spec 18321 127 18322
refl 18316
law 18324
subst 18318 18310 18017 18323 18325
+ 1 18313
= 18314 18327
spec 53 64 2475
refl 18311
law 18330
subst 18328 18309 64 18329 18331
subst 18315 18316 18177 18326 18332
* 7734 246
+ 18312 18319
= 18334 18335
* 2047 8
* 2047 5
+ 18338 7933
= 18337 18339
all 18340
spec 74 64 2475
spec 18341 51 18342
spec 18336 127 18343
subst 18308 18311 18177 18333 18344
refl 18187
law 18346
subst 18307 18185 18177 18345 18347
subst 18191 18192 18178 18305 18348
* 18174 1
+ 18319 18291
= 18350 18351
* 18084 1
+ 7933 59
= 18353 18354
all 18355
spec 80 64 2475
spec 18356 18170 18357
spec 18352 4423 18358
subst 18176 18187 18178 18349 18359
subst 18176 18178 18036 18184 18360
* 18171 354
* 18174 332
= 18363 18350
refl 18362
law 18365
subst 18364 354 4423 10602 18366
* 1 332
= 18029 18368
= 18028 1
+ 64 7894
+ 18371 17
+ 7734 7793
+ 18373 1
+ 7734 18067
= 18374 18375
spec 18163 7894 18164
spec 18376 17 18377
= 18028 4457
= 18027 1
* 1 18077
* 5 25
+ 7734 59
= 18382 18383
spec 73 5 17507
spec 18384 2047 18385
= 18027 59
= 1910 1
= 1910 42
refl 1077
law 18390
subst 18389 995 2047 7903 18391
subst 18388 18084 18077 18093 18392
refl 1080
law 18394
subst 18387 1077 18077 18393 18395
subst 18380 18381 18371 18386 18396
refl 1081
law 18398
subst 18379 1080 18371 18397 18399
subst 18370 18372 18171 18378 18400
refl 1082
law 18402
subst 18369 1081 18171 18401 18403
subst 18169 18362 18172 18367 18404
subst 18169 18172 18036 18361 18405
refl 1083
law 18407
subst 18168 1082 18036 18406 18408
subst 18032 18037 18026 18167 18409
subst 18031 1083 18026 18410 18408
+ 18020 18077
+ 7894 18412
+ 18017 18413
+ 64 18414
+ 17 18415
+ 17 7531
+ 18041 18417
+ 7793 18418
+ 18038 18419
+ 7734 18420
+ 127 18421
= 18422 1
+ 17 18414
+ 64 18424
+ 127 18420
+ 7734 18426
= 18427 18053
= 18426 1
+ 17 18413
+ 18017 18430
+ 127 18419
+ 18038 18432
= 18433 18060
= 18432 1
+ 17 18412
+ 7894 18436
+ 127 18418
+ 7793 18438
= 18439 18067
= 18438 1
+ 18020 18078
+ 127 18417
+ 18041 18443
= 18444 18074
refl 18442
law 18446
subst 18445 18078 18022 18083 18447
+ 127 18074
+ 18041 128
= 18449 18450
spec 5106 18020 5107
spec 18451 18077 18452
subst 18441 18442 18023 18448 18453
refl 18437
law 18455
subst 18440 18436 18023 18454 18456
+ 127 18067
+ 7793 128
= 18458 18459
spec 5106 7894 5107
spec 18460 18412 18461
subst 18435 18437 18024 18457 18462
refl 18431
law 18464
subst 18434 18430 18024 18463 18465
+ 127 18060
+ 18038 128
= 18467 18468
spec 5106 18017 5107
spec 18469 18413 18470
subst 18429 18431 18025 18466 18471
refl 18425
law 18473
subst 18428 18424 18025 18472 18474
+ 127 18053
+ 7734 128
= 18476 18477
spec 5106 64 5107
spec 18478 18414 18479
subst 18423 18425 18026 18475 18480
= 18015 128
= 18014 1
+ 1 7430
+ 51 18484
* 18485 18077
+ 5 7528
+ 51 18487
* 18488 18417
= 18489 1
+ 18017 18196
+ 64 18491
+ 18077 18492
+ 18038 18198
+ 7734 18494
+ 18417 18495
= 18496 1
+ 18020 2047
+ 7894 18498
+ 18017 18499
+ 64 18500
+ 5 18501
+ 18041 7531
+ 7793 18503
+ 18038 18504
+ 7734 18505
+ 17 18506
= 18507 1
+ 5 18500
+ 64 18509
+ 17 18505
+ 7734 18511
= 18512 18053
= 18511 1
+ 5 18499
+ 18017 18515
+ 17 18504
+ 18038 18517
= 18518 18060
= 18517 1
+ 5 18498
+ 7894 18521
+ 17 18503
+ 7793 18523
= 18524 18067
+ 17 18074
+ 18041 25
= 18526 18527
spec 17670 18020 17671
spec 18528 2047 18529
refl 18522
law 18531
subst 18525 18521 18412 18530 18532
+ 17 18067
+ 7793 25
= 18534 18535
spec 17670 7894 17671
spec 18536 18498 18537
subst 18520 18522 18413 18533 18538
refl 18516
law 18540
subst 18519 18515 18413 18539 18541
+ 17 18060
+ 18038 25
= 18543 18544
spec 17670 18017 17671
spec 18545 18499 18546
subst 18514 18516 18414 18542 18547
refl 18510
law 18549
subst 18513 18509 18414 18548 18550
+ 17 18053
+ 7734 25
= 18552 18553
spec 17670 64 17671
spec 18554 18500 18555
subst 18508 18510 18415 18551 18556
+ 2047 18492
+ 5 18558
+ 7531 18495
+ 17 18560
= 18561 25
= 18560 1
+ 2047 18491
+ 64 18564
+ 7531 18494
+ 7734 18566
= 18567 18053
= 18566 1
+ 2047 18196
+ 18017 18570
+ 7531 18198
+ 18038 18572
= 18573 18060
= 18572 1
+ 2047 18020
+ 7894 18576
+ 7531 18041
+ 7793 18578
= 18579 18067
spec 18091 18020 18092
refl 18577
law 18582
subst 18580 18576 18498 18581 18583
+ 7531 18067
+ 7793 18089
= 18585 18586
+ 7571 8
+ 7571 1
+ 5 18589
= 18588 18590
all 18591
spec 34 2047 2475
spec 18592 7894 18593
spec 18587 18020 18594
subst 18575 18577 18499 18584 18595
refl 18571
law 18597
subst 18574 18570 18499 18596 18598
+ 7531 18060
+ 18038 18089
= 18600 18601
spec 18592 18017 18593
spec 18602 18196 18603
subst 18569 18571 18500 18599 18604
refl 18565
law 18606
subst 18568 18564 18500 18605 18607
+ 7531 18053
+ 7734 18089
= 18609 18610
spec 18592 64 18593
spec 18611 18491 18612
subst 18563 18565 18501 18608 18613
refl 18559
law 18615
subst 18562 18558 18501 18614 18616
+ 18417 1
+ 17 18089
= 18618 18619
spec 17368 2047 17369
spec 18620 18492 18621
subst 18497 18559 18502 18617 18622
subst 18497 18502 18415 18557 18623
* 51 18077
* 18484 18077
+ 18625 18626
* 51 18417
* 18487 18417
+ 18628 18629
= 18630 1
+ 18077 18626
+ 18417 18629
= 18633 18618
= 18629 1
+ 18017 18020
+ 18371 18636
+ 18038 18041
+ 18373 18638
= 18639 1
+ 7894 18636
+ 64 18641
+ 7793 18638
+ 7734 18643
= 18644 18053
+ 7793 18060
+ 18038 18067
= 18646 18647
+ 18128 1
+ 5 18649
= 18131 18650
all 18651
spec 34 7894 2475
spec 18652 18017 18653
spec 18648 18020 18654
refl 18642
law 18656
subst 18645 18641 18491 18655 18657
spec 18376 18636 18377
subst 18640 18642 18492 18658 18659
* 7430 18077
+ 18381 18661
* 5 18417
* 7528 18417
+ 18663 18664
= 18665 1
+ 18371 18661
+ 18373 18664
= 18668 18374
= 18664 1
* 7430 5
* 7430 2047
+ 18671 18672
* 7528 17
* 7528 7531
+ 18674 18675
= 18676 1
+ 18017 18672
+ 18038 18675
= 18679 18060
= 18675 1
* 127 2047
* 1 18682
* 142 7531
* 5 18684
= 18685 59
= 18684 1
* 995 127
* 1909 142
= 18689 7814
refl 18688
law 18691
subst 18690 995 2047 7903 18692
= 1 18689
* 142 950
= 7881 18695
spec 7827 17 7828
spec 18696 127 18697
subst 18694 18688 18682 18698 18692
subst 18687 18688 18249 18693 18699
subst 18687 18249 18019 18254 18700
refl 18683
law 18702
subst 18686 18682 18019 18701 18703
spec 7910 2047 7912
subst 18681 18683 18020 18704 18705
refl 18678
law 18707
subst 18680 18672 18020 18706 18708
+ 1 18675
= 18676 18710
= 18674 1
* 1 163
* 5 161
= 18714 59
refl 18713
law 18716
subst 18715 163 7527 7817 18717
spec 7910 5 7912
subst 18712 18713 18017 18718 18719
refl 18673
law 18721
subst 18711 18671 18017 18720 18722
subst 18677 18678 18636 18709 18723
* 7528 25
+ 18674 7908
= 18725 18726
* 2037 8
* 2037 5
* 2037 1
+ 18729 18730
= 18728 18731
all 18732
spec 74 7430 2475
spec 18733 5 18734
spec 18727 2047 18735
subst 18670 18673 18636 18724 18736
refl 18667
law 18738
subst 18669 18661 18636 18737 18739
+ 1 18664
= 18665 18741
refl 18662
law 18743
subst 18742 18381 18371 18386 18744
subst 18666 18667 18637 18740 18745
* 18487 1
+ 59 7908
= 18747 18748
spec 79 7430 17533
spec 18749 18077 18750
subst 18635 18662 18637 18746 18751
subst 18635 18637 18492 18660 18752
refl 18632
law 18754
subst 18634 18626 18492 18753 18755
+ 1 18629
= 18630 18757
= 18628 1
* 51 2047
+ 449 18760
* 51 7531
+ 13671 18762
= 18763 1
+ 5 18760
+ 17 18762
= 18766 25
spec 56 2047 2475
refl 18765
law 18769
subst 18767 18760 2047 18768 18770
+ 1 18762
= 18763 18772
spec 56 5 2475
refl 18761
law 18775
subst 18773 449 5 18774 18776
subst 18764 18765 18077 18771 18777
* 51 25
+ 13671 55
= 18779 18780
* 51 8
+ 449 55
= 18782 18783
all 18784
spec 74 51 2475
spec 18785 5 18786
spec 18781 2047 18787
subst 18759 18761 18077 18778 18788
refl 18627
law 18790
subst 18758 18625 18077 18789 18791
subst 18631 18632 18493 18756 18792
* 18488 1
+ 55 18747
= 18794 18795
spec 4447 18484 4448
spec 18796 18077 18797
subst 18490 18627 18493 18793 18798
subst 18490 18493 18415 18624 18799
* 18485 1077
* 18488 1910
= 18802 18794
refl 18801
law 18804
subst 18803 1077 18077 18393 18805
* 1 1910
= 18014 18807
= 1204 1
+ 18484 51
+ 18487 51
= 18811 1
+ 51 7430
+ 1 18813
+ 5 246
= 18815 5164
spec 34 1 2475
spec 33 51 18817
spec 18816 7430 18818
+ 7430 51
+ 1 18820
+ 7528 51
+ 5 18822
= 18823 8
+ 7528 1
+ 1 7528
= 18825 18826
spec 15 7430 2475
spec 18827 51 18828
refl 18821
law 18830
subst 18824 18820 18813 18829 18831
+ 18487 1
+ 5 18825
= 18833 18834
spec 22 7430 17404
spec 18835 51 18836
subst 18812 18821 18814 18832 18837
subst 18812 18814 18485 18819 18838
s 18484
= 1 18811
+ 18484 0
s 18842
+ 18487 0
s 18844
= 18845 208
add0 18484
law 18847
refl 18843
law 18849
subst 18846 18842 18484 18848 18850
addS 18484 0
law 18852
subst 18812 18843 18840 18851 18853
refl 18810
law 18855
subst 18841 18810 18840 18854 18856
= 1204 208
= 339 1
* 9812 5
= 18860 1
+ 449 1504
= 18862 1
+ 1 950
+ 5 1504
= 18865 8
refl 18864
law 18867
subst 18866 950 7430 7917 18868
+ 1 1504
= 18862 18870
refl 4441
law 18872
subst 18871 55 1 17949 18873
subst 18863 18864 18484 18869 18874
* 9812 1
+ 55 1506
= 18876 18877
spec 4447 127 4448
spec 18878 1 18879
subst 18861 4441 18484 18875 18880
= 339 64
refl 359
law 18883
subst 18882 354 4423 10602 18884
subst 18859 4440 18484 18881 18885
refl 1076
law 18887
subst 18858 359 18484 18886 18888
subst 18809 18840 18810 18857 18889
subst 18809 18810 18485 18839 18890
refl 1078
law 18892
subst 18808 1076 18485 18891 18893
subst 18483 18801 18486 18806 18894
subst 18483 18486 18415 18800 18895
refl 1079
law 18897
subst 18482 1078 18415 18896 18898
subst 18016 18416 18026 18481 18899
subst 18016 18026 1083 18411 18900
gen 18901
gen 18902
gen 18903
gen 18904
mp 1088 18013 18905
intro 18906
imp 1057 16833
all 18908
imp 18909 89
all 18910
imp 18911 89
imp 219 18912
all 18913
spec 18913 1 2475
spec 107 1 2475
mp 107 18915 18916
intro 18917
imp 371 16833
all 18919
imp 18920 89
all 18921
imp 18922 89
imp 328 18923
imp 18913 18924
all 18925
= 7 0
imp 18927 89
all 18928
imp 18929 89
imp 18930 1066
all 18931
imp 18932 89
all 18933
imp 18934 89
imp 112 18935
ind 18913
s 9009
* 18938 1
* 387 0
s 18940
= 18939 18941
imp 18942 89
all 18943
imp 18944 89
imp 18930 18945
all 18946
spec 18933 0 2475
spec 196 1 2475
imp 112 201
imp 16119 18950
spec 8170 0 8171
spec 18951 1 18952
mp 18930 18953 2475
mp 112 18954 9221
mp 195 18949 18955
intro 18956
dne 18957
intro 18958
gen 18959
mp 18947 18948 18960
intro 18961
intro 18962
mp 18936 18937 18963
spec 16776 5 16777
mp 117 18965 16779
mp 328 18966 2475
mp 219 2475 18967
* 16256 17
s 18969
= 16843 18970
imp 18971 89
all 18972
imp 18973 89
imp 8151 18974
all 18975
imp 18976 89
all 18977
imp 18978 89
* 1022 5
= 18980 17043
imp 18981 89
all 18982
imp 18983 89
imp 18984 89
all 18985
* 1128 5
= 18987 17055
imp 18988 89
all 18989
imp 18990 89
imp 18991 89
all 18992
imp 18993 89
imp 1877 18994
imp 16989 18995
imp 16254 18996
imp 8220 18997
imp 9000 2354
imp 250 18999
all 19000
* 1223 5
s 17081
= 19002 19003
imp 19004 89
all 19005
imp 19006 89
imp 19007 89
all 19008
imp 19009 89
imp 328 19010
imp 8138 19011
imp 19001 19012
imp 8240 19013
all 19014
imp 1010 2392
imp 250 19016
all 19017
* 1255 5
* 13870 1
s 19020
= 19019 19021
imp 19022 89
all 19023
imp 19024 89
imp 19025 89
all 19026
imp 19027 89
imp 328 19028
imp 1017 19029
imp 19018 19030
imp 8261 19031
all 19032
all 19033
spec 1038 127 2475
spec 19034 17 19035
spec 19015 17 19036
spec 18998 5 19037
mp 1006 19038 2475
mp 1013 19039 2475
spec 107 17 2475
mp 8044 19040 19041
mp 1276 19042 2475
* 17186 17
s 19044
= 17214 19045
imp 19046 89
all 19047
imp 19048 89
imp 9467 19049
all 19050
imp 19051 89
all 19052
imp 19053 89
= 7 675
imp 19055 89
all 19056
imp 19057 89
* 16527 1
* 16558 17
s 19060
= 19059 19061
imp 19062 89
all 19063
imp 19064 89
imp 19058 19065
all 19066
imp 19067 89
all 19068
imp 19069 89
* 142 19045
+ 19071 17
* 17186 19072
s 19073
= 17214 19074
imp 19075 89
all 19076
imp 19077 89
imp 9467 19078
all 19079
* 17 17043
+ 19081 1
spec 19068 19082 2475
* 1255 1
= 19084 5
imp 19085 89
all 19086
imp 19087 89
s 17290
* 16897 19089
* 127 19089
+ 19091 5
* 16256 19092
s 19093
= 1 19074
* 17186 1
s 19096
* 142 19097
+ 19098 1
* 17186 19099
s 19100
* 17188 19097
= 19101 19102
* 16558 1
s 19104
* 5 19105
+ 19106 1
* 16558 19107
s 19108
* 16558 5
s 19110
* 19111 19105
= 19109 19112
all 19113
spec 1049 16256 2475
spec 19114 127 19115
spec 19103 5 19116
refl 19094
law 19118
subst 19095 19094 19090 19117 19119
imp 8387 89
* 17188 19045
= 17214 19122
imp 19123 89
all 19124
imp 19125 89
* 16558 288
s 19127
= 19084 19128
imp 19129 89
all 19130
imp 19131 89
* 19128 5
= 19084 19133
imp 19134 89
all 19135
imp 19136 89
imp 19132 19137
= 17138 17
imp 19139 89
all 19140
imp 19141 89
= 17138 69
imp 19143 89
all 19144
imp 19145 89
imp 19142 19146
all 19147
* 208 674
s 19149
spec 961 19150 2475
spec 19148 16897 19151
spec 19138 19089 19152
= 19059 19128
imp 19154 89
all 19155
imp 19156 89
imp 8526 19157
spec 19158 1 2475
spec 225 1 2475
spec 224 142 19160
spec 963 142 8152
mp 9467 19162 2475
mp 15653 19161 19163
mp 19121 19164 2475
mp 1918 19159 19165
mp 17218 19153 19166
mp 19126 2475 19167
intro 19168
* 16558 127
s 19170
* 19128 19171
= 19059 19172
imp 19173 89
all 19174
imp 19175 89
subst 6515 1 142 2475 6519
* 675 762
s 19178
* 19179 1
= 19180 5
imp 19181 89
all 19182
imp 19183 89
* 19089 16897
= 1 19122
* 17188 1
* 1 17188
= 19187 19188
spec 66 16897 2475
spec 19189 19089 19190
refl 19090
law 19192
subst 19186 19090 19185 19191 19193
* 13822 1
= 19195 19045
imp 19196 89
all 19197
imp 19198 89
= 19180 19171
imp 19200 89
all 19201
imp 19202 89
* 19171 5
= 19180 19204
imp 19205 89
all 19206
imp 19207 89
imp 19203 19208
* 623 665
s 19210
* 19211 1
= 19212 17
imp 19213 89
all 19214
imp 19215 89
= 19212 69
imp 19217 89
all 19218
imp 19219 89
imp 19216 19220
all 19221
spec 961 13767 2475
spec 19222 19089 19223
spec 19209 16897 19224
* 13767 17
= 19226 19089
spec 19197 17 2475
mp 19227 19228 2475
intro 19229
mp 19199 19225 19230
subst 19184 19185 19090 19194 19231
subst 19176 142 1 19177 19232
mp 19126 2475 19233
intro 19234
mp 19121 19169 19235
intro 19236
dne 19237
subst 19088 19090 19094 19120 19238
intro 19239
gen 19240
mp 19080 19083 19241
intro 19242
mp 19070 2475 19243
intro 19244
gen 19245
mp 18983 2475 19246
intro 19247
dne 19248
mp 19054 2475 19249
intro 19250
gen 19251
mp 18986 19043 19252
intro 19253
dne 19254
mp 18979 2475 19255
intro 19256
gen 19257
mp 18911 18968 19258
intro 19259
dne 19260
intro 19261
intro 19262
gen 19263
mp 18926 18964 19264
mp 18914 18918 19265
intro 19266
intro 19267
gen 19268
gen 19269
mp 1075 18907 19270
intro 19271
s 163
* 17 19273
+ 19274 5
* 127 19275
s 19276
= 19277 1
* 17 17
* 5 19279
* 1 19280
+ 7426 7734
+ 19281 19282
+ 51 19283
s 995
* 19285 19273
= 1 19286
= 19286 1
+ 51 7734
+ 51 7426
* 19289 19290
+ 51 2047
+ 51 7527
* 19292 19293
= 19294 1
+ 19281 7734
+ 19290 19296
* 5 18019
+ 19298 2047
+ 19293 19299
= 19300 1
+ 7426 19296
+ 51 19302
+ 7527 19299
+ 51 19304
= 19305 246
+ 19298 1
+ 7527 19307
+ 7527 1
+ 19298 19309
= 19308 19310
+ 2042 8
+ 2042 1
+ 5 19313
= 19312 19314
all 19315
spec 34 7426 2475
spec 19316 19281 19317
spec 19311 7734 19318
refl 19303
law 19320
subst 19306 19302 19283 19319 19321
+ 19293 1
+ 51 19309
= 19323 19324
spec 5166 7426 5167
spec 19325 19296 19326
subst 19301 19303 19284 19322 19327
* 51 19290
* 7734 19290
+ 19329 19330
* 51 19293
* 2047 19293
+ 19332 19333
= 19334 1
+ 19290 19330
+ 19293 19333
= 19337 19323
= 19333 1
+ 7734 19281
+ 2047 1
+ 1 2047
= 19341 19342
spec 15 7734 2475
spec 19343 19281 19344
* 7734 7426
+ 18312 19346
* 2047 51
* 2047 7527
+ 19348 19349
= 19350 1
+ 7734 19346
+ 2047 19349
= 19353 19341
= 19349 1
* 1 19279
* 5 19356
* 5 18018
* 17 19358
= 19359 1
* 64 19279
spec 18321 19279 18322
* 59 19279
* 69 18018
* 1 18018
= 19364 19365
= 70 7426
spec 66 5 2475
spec 19367 1 19368
refl 19363
law 19370
subst 19366 59 64 19369 19371
= 1 19364
spec 7808 1 7809
spec 84 19279 19374
subst 19373 19363 19357 19375 19371
subst 19360 19363 19361 19372 19376
subst 19360 19361 19281 19362 19377
* 17 7426
* 5 19379
* 127 7527
* 17 19381
= 19382 70
= 19381 1
* 7426 17
spec 7940 17 7941
* 70 17
* 163 127
= 19388 7430
refl 19387
law 19390
subst 19389 70 7426 7433 19391
= 1 19388
spec 7807 17 7951
subst 19393 19387 19379 19394 19391
subst 19384 19387 19385 19392 19395
subst 19384 19385 19356 19386 19396
refl 19380
law 19398
subst 19383 19379 19356 19397 19399
spec 12303 7426 12304
subst 19355 19380 19357 19400 19401
subst 19355 19357 19281 19378 19402
refl 19352
law 19404
subst 19354 19346 19281 19403 19405
+ 1 19349
= 19350 19407
spec 53 7734 2475
refl 19347
law 19410
subst 19408 18312 7734 19409 19411
subst 19351 19352 19340 19406 19412
* 2047 246
+ 19348 7933
= 19414 19415
* 7531 8
+ 7795 7961
= 19417 19418
all 19419
spec 74 7734 2475
spec 19420 51 19421
spec 19416 7426 19422
subst 19339 19347 19340 19413 19423
subst 19339 19340 19296 19345 19424
refl 19336
law 19426
subst 19338 19330 19296 19425 19427
+ 1 19333
= 19334 19429
= 19332 1
* 51 51
* 51 7426
+ 19432 19433
* 51 7527
+ 19432 19435
= 19436 1
+ 51 19433
+ 51 19435
= 19439 246
spec 56 7426 2475
refl 19438
law 19442
subst 19440 19433 7426 19441 19443
+ 1 19435
= 19436 19445
spec 56 51 2475
refl 19434
law 19448
subst 19446 19432 51 19447 19449
subst 19437 19438 19290 19444 19450
* 51 246
+ 19432 55
= 19452 19453
spec 18785 51 18786
spec 19454 7426 19455
subst 19431 19434 19290 19451 19456
refl 19331
law 19458
subst 19430 19329 19290 19457 19459
subst 19335 19336 19297 19428 19460
* 19292 1
+ 55 7933
= 19462 19463
spec 4447 7734 4448
spec 19464 19290 19465
subst 19295 19331 19297 19461 19466
subst 19295 19297 19284 19328 19467
* 19289 1040
* 19292 19273
= 19470 19462
= 19273 1
+ 7426 51
+ 1 7527
= 19309 19474
spec 15 7426 2475
spec 19475 51 19476
s 7426
+ 7527 51
= 1 19479
= 19479 1
+ 7426 0
s 19482
+ 7527 0
s 19484
= 19485 208
add0 7426
law 19487
refl 19483
law 19489
subst 19486 19482 7426 19488 19490
addS 7426 0
law 19492
subst 19481 19483 19478 19491 19493
refl 19473
law 19495
subst 19480 19473 19478 19494 19496
= 19273 208
refl 1040
law 19499
subst 19498 70 7426 7433 19500
subst 19472 19478 19473 19497 19501
subst 19472 19473 19290 19477 19502
refl 19469
law 19504
subst 19471 1040 19290 19503 19505
* 1 19273
= 19286 19507
= 19285 1
+ 7734 51
spec 19343 51 19344
s 7734
+ 2047 51
= 1 19513
= 19513 1
+ 7734 0
s 19516
+ 2047 0
s 19518
= 19519 208
add0 7734
law 19521
refl 19517
law 19523
subst 19520 19516 7734 19522 19524
addS 7734 0
law 19526
subst 19515 19517 19512 19525 19527
refl 19510
law 19529
subst 19514 19510 19512 19528 19530
= 19285 208
refl 1045
law 19533
subst 19532 69 7734 12309 19534
subst 19509 19512 19510 19531 19535
subst 19509 19510 19289 19511 19536
refl 1046
law 19538
subst 19508 1045 19289 19537 19539
subst 19288 19469 19291 19506 19540
subst 19288 19291 19284 19468 19541
subst 19287 1046 19284 19542 19539
+ 19283 51
+ 7527 2047
+ 19298 19545
+ 19546 51
= 19547 1
+ 51 19282
+ 19281 19549
+ 19298 246
+ 51 19307
= 19551 19552
* 17 18040
+ 19554 8
+ 19554 1
+ 5 19556
= 19555 19557
all 19558
spec 34 19281 2475
spec 19559 51 19560
spec 19553 19282 19561
+ 19282 51
+ 19281 19563
+ 19545 51
+ 19298 19565
= 19566 19307
= 19565 1
+ 7426 19289
+ 7527 246
= 19570 19324
spec 19316 51 19317
spec 19571 7734 19572
+ 7426 19510
+ 7527 19513
= 19575 19309
refl 19574
law 19577
subst 19576 19510 19289 19511 19578
+ 19545 1
+ 7527 19341
= 19580 19581
+ 2042 5
+ 19583 1
= 19584 19312
all 19585
spec 23 7426 2475
spec 19586 7734 19587
spec 19582 51 19588
subst 19568 19574 19569 19579 19589
subst 19568 19569 19549 19573 19590
refl 19564
law 19592
subst 19567 19563 19549 19591 19593
+ 19546 1
+ 19298 19580
= 19595 19596
+ 19554 5
+ 19598 1
= 19599 19555
all 19600
spec 23 19281 2475
spec 19601 19282 19602
spec 19597 51 19603
subst 19548 19564 19550 19594 19604
subst 19548 19550 19284 19562 19605
s 19283
= 1 19547
+ 19283 0
s 19609
+ 19546 0
s 19611
= 19612 208
add0 19283
law 19614
refl 19610
law 19616
subst 19613 19609 19283 19615 19617
addS 19283 0
law 19619
subst 19548 19610 19607 19618 19620
refl 19544
law 19622
subst 19608 19544 19607 19621 19623
= 19277 208
= 19276 1
* 1 7734
+ 19627 5
+ 1 19628
* 17 19629
* 5 2047
+ 19631 17
+ 5 19632
* 127 19633
= 19634 1
* 17 19628
+ 70 19636
* 127 19632
+ 163 19638
= 19639 1
+ 7426 19636
+ 7527 19638
= 19642 19309
= 19638 1
* 17 19627
+ 19645 69
* 127 19631
+ 19647 995
= 19648 1
+ 19281 69
+ 19298 995
= 19651 19307
refl 19650
law 19653
subst 19652 69 7734 12309 19654
+ 1 995
= 19648 19656
= 19647 1
* 17 7734
* 1 19659
* 5 18682
= 19661 59
= 18682 1
* 7734 17
spec 12303 17 12304
* 69 17
= 18688 7430
refl 19666
law 19668
subst 19667 69 7734 12309 19669
= 1 18688
spec 12314 17 12315
subst 19671 19666 19659 19672 19669
subst 19663 19666 19664 19670 19673
subst 19663 19664 19280 19665 19674
refl 19660
law 19676
subst 19662 19659 19280 19675 19677
* 7426 7734
spec 7940 7734 7941
* 70 7734
* 163 2047
= 19682 7894
refl 19681
law 19684
subst 19683 70 7426 7433 19685
= 1 19682
spec 7807 7734 7951
subst 19687 19681 19645 19688 19685
subst 19658 19681 19679 19686 19689
subst 19658 19679 19660 19680 19690
subst 19658 19660 19281 19678 19691
refl 19646
law 19693
subst 19657 19645 19281 19692 19694
subst 19649 19650 19296 19655 19695
+ 19631 1
* 127 19697
+ 19647 950
= 19698 19699
spec 18227 19627 18228
spec 19700 5 19701
subst 19644 19646 19296 19696 19702
refl 19641
law 19704
subst 19643 19636 19296 19703 19705
+ 1 19638
= 19639 19707
refl 19637
law 19709
subst 19708 70 7426 7433 19710
subst 19640 19641 19302 19706 19711
spec 18227 1 18228
spec 17469 19628 19713
subst 19635 19637 19302 19712 19714
subst 19635 19302 19283 19319 19715
= 19276 950
= 19275 1
+ 19628 1
+ 19632 5
= 19720 1
+ 19627 13
+ 19631 8
+ 5 19697
= 19723 19724
* 17 7531
+ 19726 8
+ 19726 1
+ 5 19728
= 19727 19729
all 19730
spec 34 19627 2475
spec 19731 1 19732
spec 19725 5 19733
+ 19627 8
+ 19631 18
= 19736 19697
refl 19735
law 19738
subst 19737 8 13 12996 19739
+ 19632 1
+ 19631 25
= 19741 19742
+ 19726 5
+ 19744 1
= 19745 19727
all 19746
spec 23 19627 2475
spec 19747 5 19748
spec 19743 1 19749
subst 19721 19735 19722 19740 19750
subst 19721 19722 19629 19734 19751
= 19275 13
= 19274 1
* 5 19290
* 17 19293
= 19756 1
+ 5 19627
spec 8598 19627 8599
* 5 7426
+ 17454 19760
* 17 7527
+ 6601 19762
= 19763 1
+ 5 19760
+ 17 19762
= 19766 25
= 19762 1
* 64 17
spec 18321 17 18322
* 59 17
* 69 127
= 19772 7430
refl 19771
law 19774
subst 19773 59 64 19369 19775
= 1 19772
spec 84 17 19374
subst 19777 19771 19760 19778 19775
subst 19768 19771 19769 19776 19779
subst 19768 19769 19627 19770 19780
refl 19765
law 19782
subst 19767 19760 19627 19781 19783
+ 1 19762
= 19763 19785
refl 19761
law 19787
subst 19786 17454 5 17479 19788
subst 19764 19765 19758 19784 19789
spec 17486 7426 17487
subst 19757 19761 19758 19790 19791
subst 19757 19758 19628 19759 19792
= 19274 70
refl 1041
law 19795
subst 19794 1040 19290 19503 19796
subst 19754 19755 19628 19793 19797
refl 1042
law 19799
subst 19753 1041 19628 19798 19800
subst 19718 19719 19629 19752 19801
refl 1043
law 19803
subst 19717 1042 19629 19802 19804
subst 19626 19630 19283 19716 19805
refl 1044
law 19807
subst 19625 1043 19283 19806 19808
subst 19278 19607 19544 19624 19809
subst 19278 19544 19284 19606 19810
subst 19278 19284 1046 19543 19811
gen 19812
gen 19813
gen 19814
mp 1050 19272 19815
intro 19816
* 15941 5
* 13767 1
s 19819
= 19818 19820
imp 19821 89
all 19822
imp 19823 89
imp 19824 89
all 19825
imp 19826 89
= 58 288
imp 19828 89
all 19829
spec 16253 208 2475
spec 597 1 2475
mp 597 19831 19832
= 128 142
imp 19834 89
all 19835
imp 19836 89
spec 8159 127 8172
+ 208 5
= 19839 17
spec 1055 5 2475
+ 6 17
= 19842 1
+ 51 13
+ 183 5
= 1 19845
= 19845 1
+ 4421 5
= 19848 1
+ 51 18
= 19850 246
refl 5164
law 19852
subst 19851 8 13 12996 19853
+ 4421 1
+ 51 25
= 19855 19856
spec 5166 5 5167
spec 19857 1 19858
subst 19849 5164 19844 19854 19859
= 19845 13
= 183 1
+ 5 51
spec 8598 51 8599
= 1 4456
= 4456 1
s 6613
= 4465 208
refl 19867
law 19869
subst 19868 6613 5 6615 19870
addS 5 0
law 19872
subst 19866 19867 6 19871 19873
refl 19863
law 19875
subst 19865 19863 6 19874 19876
subst 19862 19863 4443 19864 19877
refl 7
law 19879
subst 19861 6 4443 19878 19880
subst 19847 5163 19844 19860 19881
subst 19846 7 19844 19882 19880
+ 246 5
spec 5166 1 5167
spec 5165 5 19885
= 19842 42
= 6 1
+ 1 51
spec 15 1 2475
spec 14 51 19890
= 1 19863
= 19863 1
+ 1 0
s 19894
= 19867 208
add0 1
law 19897
refl 19895
law 19899
subst 19896 19894 1 19898 19900
addS 1 0
law 19902
subst 19893 19895 208 19901 19903
refl 19889
law 19905
subst 19892 19889 208 19904 19906
subst 19888 19889 246 19891 19907
refl 19839
law 19909
subst 19887 208 246 19908 19910
subst 19843 19884 19844 19886 19911
subst 19843 19844 7 19883 19912
subst 19843 7 17 2475 19913
mp 19840 19841 19914
intro 19915
mp 1057 19838 19916
mp 19837 19917 2475
mp 1877 19833 19918
* 16399 5
s 19195
= 19920 19921
imp 19922 89
all 19923
imp 19924 89
imp 19925 89
all 19926
imp 19927 89
* 15941 1
* 15940 15940
* 15940 19930
s 19931
= 19929 19932
imp 19933 89
all 19934
= 246 15940
imp 19936 89
all 19937
imp 19938 89
spec 993 1018 2475
= 246 339
imp 19941 89
all 19942
imp 19943 89
imp 250 19944
imp 8939 19945
spec 948 183 2475
spec 19946 288 19947
mp 8935 19948 17020
mp 8240 19949 2475
mp 19939 19940 19950
* 334 762
s 19952
* 19953 5
s 19180
= 19954 19955
imp 19956 89
all 19957
imp 19958 89
imp 19959 89
all 19960
imp 19961 89
* 332 17
* 332 16398
* 19963 19964
+ 19965 5
* 16399 19966
= 19967 19921
imp 19968 89
all 19969
imp 19970 89
* 354 15940
* 3581 19972
+ 19973 1
spec 19960 19974 2475
* 15941 19974
* 13767 19973
s 19977
= 19976 19978
spec 19969 19973 2475
= 19967 1
* 15941 19973
+ 19982 19929
* 16399 19965
+ 19984 19920
= 19985 1
+ 19982 19932
* 16398 16398
* 16398 19988
s 19989
+ 19984 19990
= 19991 1
* 1127 19973
s 19993
+ 19982 19994
* 14407 19965
s 19996
+ 19984 19997
= 19998 1
+ 15941 1127
* 20000 19973
s 20001
+ 16399 14407
* 20003 19965
s 20004
* 1 19965
s 20006
= 20005 20007
= 1 13822
= 13822 1
+ 354 183
* 20011 674
s 20012
+ 332 354
* 20014 622
s 20015
= 20016 1
+ 15940 1127
s 20018
= 1 20003
+ 16399 1
+ 16398 1
s 20022
= 20021 20023
spec 11 15940 2475
spec 20024 1127 20025
refl 20000
law 20027
subst 20020 20000 20019 20026 20028
= 20016 208
* 20014 1
+ 342 359
= 20031 20032
+ 334 5
* 20034 1
* 334 1
+ 20036 59
= 20035 20037
all 20038
spec 80 354 2475
spec 20039 183 20040
spec 20033 674 20041
refl 20013
law 20043
subst 20030 20012 20018 20042 20044
subst 20017 20019 20000 20029 20045
s 5935
= 13822 20047
+ 354 17
s 20049
= 1 20014
addS 354 17
law 20052
refl 20011
law 20054
subst 20051 20011 20050 20053 20055
= 334 208
+ 332 127
= 1 20058
refl 20049
law 20060
subst 20059 20049 142 2475 20061
refl 332
law 20063
subst 20057 142 20049 20062 20064
subst 9811 20050 20011 20056 20065
refl 13767
law 20067
subst 20048 332 20011 20066 20068
subst 20010 20013 20000 20046 20069
subst 20009 13767 20000 20070 20068
refl 20002
law 20072
subst 20008 20000 13767 20071 20073
+ 19982 19993
s 20075
+ 19984 19996
s 20077
= 20078 208
= 1 20004
* 20003 1
* 16399 1
* 14407 1
+ 20082 20083
= 20081 20084
+ 19953 5
* 20086 1
* 19953 1
+ 20088 59
= 20087 20089
all 20090
spec 80 15941 2475
spec 20091 1127 20092
spec 20085 19973 20093
refl 20001
law 20095
subst 20080 20001 20075 20094 20096
refl 20076
law 20098
subst 20079 20075 20001 20097 20099
addS 19982 19993
law 20101
subst 19999 20076 20002 20100 20102
subst 19999 20002 19978 20074 20103
+ 19984 208
= 19991 20105
= 1 19996
= 19996 1
* 183 3581
* 674 19972
* 20109 20110
* 622 19964
* 1 20112
= 20113 19989
* 354 19963
= 1 20115
= 20115 1
* 354 9021
* 354 17
* 332 20119
= 20120 342
refl 20118
law 20122
subst 20121 9021 674 2475 20123
+ 19631 7527
+ 7734 20125
+ 5 20126
= 1 20120
= 20120 1
+ 5 7734
* 4423 20130
* 9812 18021
= 20132 1
+ 20130 20125
+ 18021 1
+ 17 19341
= 20135 20136
spec 17368 7734 17369
spec 20137 20125 20138
* 51 20130
* 127 20130
+ 20140 20141
* 51 18021
* 142 18021
+ 20143 20144
= 20145 1
+ 20130 20141
+ 18021 20144
= 20148 20135
= 20144 1
+ 7527 19631
+ 1 2042
= 19313 20152
spec 15 7527 2475
spec 20153 19631 20154
* 127 7734
+ 163 20156
* 142 2047
+ 161 20158
= 20159 1
+ 7527 20156
+ 2042 20158
= 20162 19313
= 20158 1
* 5 995
* 17 1909
= 20166 70
refl 20165
law 20168
subst 20167 995 2047 7903 20169
* 7527 17
spec 7804 17 7810
* 163 17
* 161 127
= 20174 7430
refl 20173
law 20176
subst 20175 163 7527 7817 20177
= 1 20174
spec 7823 17 7829
subst 20179 20173 20156 20180 20177
subst 20164 20173 20171 20178 20181
subst 20164 20171 20165 20172 20182
subst 20164 20165 19631 20170 20183
refl 20161
law 20185
subst 20163 20156 19631 20184 20186
+ 1 20158
= 20159 20188
refl 20157
law 20190
subst 20189 163 7527 7817 20191
subst 20160 20161 20151 20187 20192
* 142 25
+ 161 1506
= 20194 20195
all 10827
spec 74 127 2475
spec 20197 5 20198
spec 20196 7734 20199
subst 20150 20157 20151 20193 20200
subst 20150 20151 20125 20155 20201
refl 20147
law 20203
subst 20149 20141 20125 20202 20204
+ 1 20144
= 20145 20206
= 20143 1
* 51 7734
+ 449 20209
+ 13671 18760
= 20211 1
+ 5 20209
+ 17 18760
= 20214 25
spec 56 7734 2475
refl 20213
law 20217
subst 20215 20209 7734 20216 20218
+ 1 18760
= 20211 20220
refl 20210
law 20222
subst 20221 449 5 18774 20223
subst 20212 20213 20130 20219 20224
spec 18781 7734 18787
subst 20208 20210 20130 20225 20226
refl 20142
law 20228
subst 20207 20140 20130 20227 20229
subst 20146 20147 20134 20205 20230
spec 18878 20130 18879
subst 20133 20142 20134 20231 20232
subst 20133 20134 20127 20139 20233
* 4423 9021
* 9812 20119
= 20236 18876
= 20119 1
* 4421 5
* 4423 17
= 20240 1
+ 449 69
+ 13671 995
= 20243 1
+ 5 69
+ 17 995
= 20246 25
refl 20245
law 20248
subst 20247 69 7734 12309 20249
= 20243 19656
refl 20242
law 20252
subst 20251 449 5 18774 20253
subst 20244 20245 20130 20250 20254
spec 4442 5 4449
subst 20241 20242 20130 20255 20256
= 20119 7426
refl 9021
law 20259
subst 20258 183 4421 4480 20260
subst 20238 20239 20130 20257 20261
refl 20235
law 20263
subst 20237 9021 20130 20262 20264
* 1 20119
= 20120 20266
subst 20267 354 4423 10602 20123
subst 20129 20235 20131 20265 20268
subst 20129 20131 20127 20234 20269
subst 20128 20118 20127 20270 20123
+ 5 7527
* 4421 20272
+ 17 2042
* 4423 20274
= 20275 1
+ 7734 19631
+ 20272 20277
+ 2047 19726
+ 20274 20279
= 20280 1
+ 7527 20277
+ 5 20282
+ 2042 20279
+ 17 20284
= 20285 25
= 20284 1
+ 7734 20151
+ 2042 19726
+ 2047 20289
= 20290 19341
refl 20288
law 20292
subst 20291 20151 20125 20155 20293
+ 2042 19341
+ 2047 19313
= 20295 20296
+ 7485 8
+ 5 10745
= 20298 20299
all 20300
spec 34 7527 2475
spec 20301 7734 20302
spec 20297 19631 20303
subst 20287 20288 20126 20294 20304
refl 20283
law 20306
subst 20286 20282 20126 20305 20307
+ 20274 1
+ 17 19313
= 20309 20310
spec 17368 7527 17369
spec 20311 20277 20312
subst 20281 20283 20127 20308 20313
* 51 20272
* 17 20272
+ 20315 20316
* 51 20274
* 127 20274
+ 20318 20319
= 20320 1
+ 20272 20316
+ 20274 20319
= 20323 20309
= 20319 1
+ 69 19762
* 127 2042
+ 995 20327
= 20328 1
+ 7734 19762
+ 2047 20327
= 20331 19341
= 20327 1
* 7734 127
spec 12303 127 12304
* 995 142
= 20336 7814
refl 19772
law 20338
subst 20337 69 7734 12309 20339
= 1 20336
spec 12314 127 12315
subst 20341 19772 19762 20342 20339
subst 20333 19772 20334 20340 20343
subst 20333 20334 19631 20335 20344
refl 20330
law 20346
subst 20332 19762 19631 20345 20347
+ 1 20327
= 20328 20349
refl 20326
law 20351
subst 20350 69 7734 12309 20352
subst 20329 20330 20277 20348 20353
* 127 25
+ 995 950
= 20355 20356
spec 18227 5 18228
spec 20357 7527 20358
subst 20325 20326 20277 20354 20359
refl 20322
law 20361
subst 20324 20316 20277 20360 20362
+ 1 20319
= 20320 20364
= 20318 1
+ 449 19435
* 51 2042
+ 13671 20368
= 20369 1
+ 5 19435
+ 17 20368
= 20372 25
spec 56 7527 2475
refl 20371
law 20375
subst 20373 19435 7527 20374 20376
+ 1 20368
= 20369 20378
refl 20367
law 20380
subst 20379 449 5 18774 20381
subst 20370 20371 20272 20377 20382
spec 18781 7527 18787
subst 20366 20367 20272 20383 20384
refl 20317
law 20386
subst 20365 20315 20272 20385 20387
subst 20321 20322 20278 20363 20388
spec 4442 20272 4449
subst 20276 20317 20278 20389 20390
subst 20276 20278 20127 20314 20391
* 4421 3581
* 4423 19963
= 20394 4440
= 19963 1
* 4423 5
* 9812 17
= 20398 1
+ 449 163
+ 13671 161
= 20401 1
+ 5 163
+ 17 161
= 20404 25
refl 20403
law 20406
subst 20405 163 7527 7817 20407
+ 1 161
= 20401 20409
refl 20400
law 20411
subst 20410 449 5 18774 20412
subst 20402 20403 20272 20408 20413
spec 18878 5 18879
subst 20399 20400 20272 20414 20415
= 19963 7426
refl 3581
law 20418
subst 20417 354 4423 10602 20419
subst 20396 20397 20272 20416 20420
refl 20393
law 20422
subst 20395 3581 20272 20421 20423
* 1 19963
= 20115 20425
refl 20109
law 20427
subst 20426 183 4421 4480 20428
subst 20117 20393 20273 20424 20429
subst 20117 20273 20127 20392 20430
subst 20117 20127 20118 20271 20431
subst 20117 20118 15940 20124 20432
subst 20116 20109 15940 20433 20428
* 16398 1
= 20435 19989
= 1 20112
= 20112 1
* 674 354
* 20439 15940
* 622 332
* 20441 16398
* 1 16398
= 20442 20443
spec 5936 354 5937
refl 20440
law 20446
subst 20444 20439 15940 20445 20447
= 1 20442
* 20441 1
* 622 342
= 20450 20451
spec 12209 354 12210
spec 20452 15940 20453
subst 20449 20440 20110 20454 20447
subst 20438 20440 19930 20448 20455
refl 20110
law 20457
subst 20437 20110 19930 20456 20458
refl 19931
law 20460
subst 20436 19930 20110 20459 20461
subst 20114 15940 20109 20434 20462
* 19963 1
* 14407 20464
* 20115 4811
= 20465 20466
* 14426 59
* 339 4703
= 20468 20469
all 20470
* 13537 59
* 771 70
= 20472 20473
all 20474
all 20475
spec 1001 183 2475
spec 20476 674 20477
spec 20471 3581 20478
spec 20467 19972 20479
subst 20108 20111 19931 20463 20480
refl 19993
law 20482
subst 20107 19993 19931 20481 20483
refl 19987
law 20485
subst 20106 19931 19993 20484 20486
subst 19992 19995 19978 20104 20487
+ 19984 1
= 19985 20489
refl 19983
law 20491
subst 20490 19929 19932 2475 20492
subst 19986 19987 19978 20488 20493
+ 19965 1
* 16399 20495
+ 19984 20082
= 20496 20497
* 19953 8
+ 19954 20088
= 20499 20500
all 20501
spec 74 15941 2475
spec 20502 19973 20503
spec 20498 1 20504
subst 19981 19983 19978 20494 20505
mp 19979 19980 20506
intro 20507
mp 19971 19975 20508
intro 20509
mp 19962 2475 20510
intro 20511
gen 20512
mp 19935 19951 20513
intro 20514
dne 20515
mp 19928 2475 20516
intro 20517
gen 20518
mp 19830 19919 20519
intro 20520
dne 20521
mp 19827 2475 20522
intro 20523
gen 20524
mp 327 2475 20525
intro 20526
dne 20527
intro 20528
intro 20529
intro 20530
intro 20531
gen 20532
gen 20533
gen 20534
gen 20535
mp 1039 19817 20536
intro 20537
* 1909 69
= 20539 1
* 127 83
* 127 69
* 142 20542
= 20543 1
* 127 18320
* 161 163
= 1 20546
spec 7823 70 7829
refl 997
law 20549
subst 20547 997 20545 20548 20550
= 20543 1506
= 20542 1
* 17 163
= 1 20554
= 20554 1
= 20554 70
refl 18320
law 20558
subst 20557 70 7426 7433 20559
subst 20556 19760 19627 19781 20560
subst 20555 18320 19627 20561 20559
* 17 64
= 20156 1
* 1 69
= 20165 59
refl 20565
law 20567
subst 20566 69 7734 12309 20568
* 7426 5
spec 7940 5 7941
* 70 5
= 20173 7426
refl 20572
law 20574
subst 20573 70 7426 7433 20575
= 1 20173
spec 7807 5 7951
subst 20577 20572 20563 20578 20575
subst 20564 20572 20570 20576 20579
subst 20564 20570 20565 20571 20580
subst 20564 20565 19627 20569 20581
= 20542 950
refl 83
law 20584
subst 20583 59 64 19369 20585
subst 20553 20563 19627 20582 20586
subst 20553 19627 18320 20562 20587
refl 20541
law 20589
subst 20552 83 18320 20588 20590
subst 20544 20545 997 20551 20591
spec 18696 59 18697
subst 20540 20541 997 20592 20593
gen 20594
gen 20595
gen 20596
gen 20597
mp 1002 20538 20598
intro 20599
* 17 19279
s 20601
= 9024 20602
imp 20603 89
all 20604
imp 20605 89
s 59
* 6 20607
= 20608 988
spec 20604 20607 2475
s 64
* 208 20611
* 1 1
* 1 20613
s 20614
= 20612 20615
* 6 5
s 20617
* 14890 20618
= 20619 1
+ 20613 20614
+ 20613 20621
+ 20613 20622
+ 1 20623
+ 1 20624
+ 1 20625
+ 51 20626
+ 51 20627
* 208 208
* 208 20629
s 20630
* 6 6
* 6 20632
s 20633
= 1 20634
= 20634 1
+ 20627 51
+ 986 987
+ 986 20638
+ 986 20639
+ 5 20640
+ 5 20641
+ 5 20642
+ 51 20643
+ 20644 51
= 20645 1
+ 20626 51
+ 51 20647
+ 20643 51
+ 51 20649
= 20650 246
= 20649 1
+ 51 20625
+ 1 20653
spec 18816 20625 18818
+ 20625 51
+ 1 20656
+ 20642 51
+ 5 20658
= 20659 8
= 20658 1
+ 51 20624
+ 1 20662
spec 18816 20624 18818
+ 20624 51
+ 1 20665
+ 20641 51
+ 5 20667
= 20668 8
= 20667 1
+ 51 20623
+ 1 20671
spec 18816 20623 18818
+ 20623 51
+ 1 20674
+ 20640 51
+ 5 20676
= 20677 8
= 20676 1
+ 51 20622
+ 20613 20680
+ 986 246
+ 986 1
+ 51 20683
= 20682 20684
+ 19279 8
+ 19279 1
+ 5 20687
= 20686 20688
all 20689
spec 34 20613 2475
spec 20690 51 20691
spec 20685 20622 20692
+ 20622 51
+ 20613 20694
+ 20639 51
+ 986 20696
= 20697 20683
= 20696 1
+ 51 20621
+ 20613 20700
spec 20685 20621 20692
+ 20621 51
+ 20613 20703
+ 20638 51
+ 986 20705
= 20706 20683
= 20705 1
+ 51 20614
+ 20613 20709
spec 20685 20614 20692
+ 20614 51
+ 20613 20712
+ 987 51
+ 986 20714
= 20715 20683
+ 987 1
+ 1 987
= 20717 20718
spec 15 20614 2475
spec 20719 51 20720
refl 20713
law 20722
subst 20716 20712 20709 20721 20723
+ 20638 1
+ 986 20717
= 20725 20726
+ 19279 5
+ 20728 1
= 20729 20686
all 20730
spec 23 20613 2475
spec 20731 20614 20732
spec 20727 51 20733
subst 20708 20713 20710 20724 20734
subst 20708 20710 20700 20711 20735
refl 20704
law 20737
subst 20707 20703 20700 20736 20738
+ 20639 1
+ 986 20725
= 20740 20741
spec 20731 20621 20732
spec 20742 51 20743
subst 20699 20704 20701 20739 20744
subst 20699 20701 20680 20702 20745
refl 20695
law 20747
subst 20698 20694 20680 20746 20748
+ 20640 1
+ 986 20740
= 20750 20751
spec 20731 20622 20732
spec 20752 51 20753
subst 20679 20695 20681 20749 20754
subst 20679 20681 20671 20693 20755
refl 20675
law 20757
subst 20678 20674 20671 20756 20758
+ 20641 1
+ 5 20750
= 20760 20761
spec 22 20623 17404
spec 20762 51 20763
subst 20670 20675 20672 20759 20764
subst 20670 20672 20662 20673 20765
refl 20666
law 20767
subst 20669 20665 20662 20766 20768
+ 20642 1
+ 5 20760
= 20770 20771
spec 22 20624 17404
spec 20772 51 20773
subst 20661 20666 20663 20769 20774
subst 20661 20663 20653 20664 20775
refl 20657
law 20777
subst 20660 20656 20653 20776 20778
+ 20643 1
+ 5 20770
= 20780 20781
spec 22 20625 17404
spec 20782 51 20783
subst 20652 20657 20654 20779 20784
subst 20652 20654 20627 20655 20785
refl 20648
law 20787
subst 20651 20647 20627 20786 20788
+ 20644 1
+ 51 20780
= 20790 20791
spec 5166 20626 5167
spec 20792 51 20793
subst 20646 20648 20628 20789 20794
s 20627
= 1 20645
+ 20627 0
s 20798
+ 20644 0
s 20800
= 20801 208
add0 20627
law 20803
refl 20799
law 20805
subst 20802 20798 20627 20804 20806
addS 20627 0
law 20808
subst 20646 20799 20796 20807 20809
refl 20637
law 20811
subst 20797 20637 20796 20810 20812
= 20634 208
= 20633 1
+ 1 20613
+ 1 20816
+ 51 20817
* 246 20818
+ 5 986
+ 5 20820
+ 51 20821
* 4443 20822
= 20823 1
+ 1 20622
+ 20818 20825
+ 5 20639
+ 20822 20827
= 20828 1
+ 20817 20825
+ 51 20830
+ 20821 20827
+ 51 20832
= 20833 246
= 20832 1
+ 20816 20825
+ 1 20836
+ 20820 20827
+ 5 20838
= 20839 8
= 20838 1
+ 20613 20825
+ 1 20842
+ 986 20827
+ 5 20844
= 20845 8
+ 986 8
+ 5 20683
= 20847 20848
spec 20690 1 20691
spec 20849 20622 20850
refl 20843
law 20852
subst 20846 20842 20624 20851 20853
+ 20820 1
= 20855 20848
spec 22 20613 17404
spec 20856 20825 20857
subst 20841 20843 20625 20854 20858
refl 20837
law 20860
subst 20840 20836 20625 20859 20861
+ 20821 1
+ 5 20855
= 20863 20864
spec 22 20816 17404
spec 20865 20825 20866
subst 20835 20837 20626 20862 20867
refl 20831
law 20869
subst 20834 20830 20626 20868 20870
+ 20822 1
+ 51 20863
= 20872 20873
spec 5166 20817 5167
spec 20874 20825 20875
subst 20829 20831 20627 20871 20876
* 51 20818
* 1 20818
+ 20878 20879
* 51 20822
* 5 20822
+ 20881 20882
= 20883 1
+ 20818 20879
+ 20822 20882
= 20886 20872
= 20882 1
* 1 20817
+ 52 20889
* 5 20821
+ 17454 20891
= 20892 1
+ 1 20889
+ 5 20891
= 20895 8
= 20891 1
* 1 20816
+ 20613 20898
* 5 20820
+ 986 20900
= 20901 20683
* 5 8
+ 986 59
= 20903 20904
spec 73 1 17507
spec 20905 20613 20906
refl 20899
law 20908
subst 20902 20898 20621 20907 20909
spec 20905 20816 20906
subst 20897 20899 20622 20910 20911
refl 20894
law 20913
subst 20896 20889 20622 20912 20914
+ 1 20891
= 20892 20916
refl 20890
law 20918
subst 20917 52 1 17515 20919
subst 20893 20894 20825 20915 20920
spec 17522 20817 17523
subst 20888 20890 20825 20921 20922
refl 20885
law 20924
subst 20887 20879 20825 20923 20925
+ 1 20882
= 20883 20927
= 20881 1
* 51 20817
+ 19432 20930
* 51 20821
+ 19432 20932
= 20933 1
+ 51 20930
+ 51 20932
= 20936 246
= 20932 1
* 51 20816
+ 55 20939
* 51 20820
+ 449 20941
= 20942 1
+ 1 20939
+ 5 20941
= 20945 8
= 20941 1
* 51 20613
+ 55 20948
* 51 986
+ 449 20950
= 20951 1
+ 1 20948
+ 5 20950
= 20954 8
spec 56 20613 2475
refl 20953
law 20957
subst 20955 20948 20613 20956 20958
+ 1 20950
= 20951 20960
refl 20949
law 20962
subst 20961 55 1 17949 20963
subst 20952 20953 20816 20959 20964
spec 18785 1 18786
spec 18784 20613 20966
subst 20947 20949 20816 20965 20967
refl 20944
law 20969
subst 20946 20939 20816 20968 20970
+ 1 20941
= 20942 20972
refl 20940
law 20974
subst 20973 55 1 17949 20975
subst 20943 20944 20817 20971 20976
spec 18784 20816 20966
subst 20938 20940 20817 20977 20978
refl 20935
law 20980
subst 20937 20930 20817 20979 20981
+ 1 20932
= 20933 20983
refl 20931
law 20985
subst 20984 19432 51 19447 20986
subst 20934 20935 20818 20982 20987
spec 19454 20817 19455
subst 20929 20931 20818 20988 20989
refl 20880
law 20991
subst 20928 20878 20818 20990 20992
subst 20884 20885 20826 20926 20993
spec 4447 1 4448
spec 4446 20818 20995
subst 20824 20880 20826 20994 20996
subst 20824 20826 20627 20877 20997
* 246 20629
* 4443 20632
= 21000 4444
= 20632 1
* 246 246
* 4443 4443
= 21004 1
+ 246 20816
spec 5165 20816 19885
* 1 246
+ 19452 21008
* 51 4443
* 5 4443
+ 21010 21011
= 21012 1
+ 246 21008
+ 4443 21011
= 21015 5163
= 21011 1
+ 52 20613
+ 17454 986
+ 1 986
= 21019 21020
refl 21018
law 21022
subst 21021 52 1 17515 21023
spec 17522 1 17523
subst 21017 21018 20816 21024 21025
refl 21014
law 21027
subst 21016 21008 20816 21026 21028
+ 1 21011
= 21012 21030
= 21010 1
+ 19432 449
= 21033 1
+ 51 55
+ 51 449
= 21036 246
refl 21035
law 21038
subst 21037 55 1 17949 21039
+ 1 449
= 21033 21041
refl 19453
law 21043
subst 21042 19432 51 19447 21044
subst 21034 21035 246 21040 21045
spec 19454 1 19455
subst 21032 19453 246 21046 21047
refl 21009
law 21049
subst 21031 19452 246 21048 21050
subst 21013 21014 21006 21029 21051
spec 4446 246 20995
subst 21005 21009 21006 21052 21053
subst 21005 21006 20818 21007 21054
* 246 208
* 4443 6
= 21057 4444
refl 21056
law 21059
subst 21058 208 246 19908 21060
* 1 6
= 20632 21062
refl 20629
law 21064
subst 21063 208 246 19908 21065
subst 21002 21056 21003 21061 21066
subst 21002 21003 20818 21055 21067
refl 20999
law 21069
subst 21001 20629 20818 21068 21070
* 1 20632
= 20633 21072
refl 20630
law 21074
subst 21073 208 246 19908 21075
subst 20815 20999 20819 21071 21076
subst 20815 20819 20627 20998 21077
refl 20631
law 21079
subst 20814 20630 20627 21078 21080
subst 20636 20796 20637 20813 21081
subst 20636 20637 20628 20795 21082
subst 20635 20631 20628 21083 21080
+ 51 246
+ 51 20816
* 21085 21086
+ 51 4443
+ 51 20820
* 21088 21089
= 21090 1
+ 1 20825
+ 51 21092
+ 21086 21093
+ 5 20827
+ 51 21095
+ 21089 21096
= 21097 1
+ 20816 21093
+ 51 21099
+ 20820 21096
+ 51 21101
= 21102 246
= 21101 1
+ 20613 21093
+ 1 21105
+ 986 21096
+ 5 21107
= 21108 8
= 21107 1
+ 20613 21092
+ 51 21111
+ 986 21095
+ 51 21113
= 21114 246
= 21113 1
spec 20849 20825 20850
subst 21116 20843 20625 20854 21117
refl 21112
law 21119
subst 21115 21111 20625 21118 21120
spec 20685 21092 20692
subst 21110 21112 20653 21121 21122
refl 21106
law 21124
subst 21109 21105 20653 21123 21125
spec 20856 21093 20857
subst 21104 21106 20654 21126 21127
subst 21104 20654 20627 20655 21128
refl 21100
law 21130
subst 21103 21099 20627 21129 21131
+ 21089 1
+ 51 20855
= 21133 21134
spec 5166 20816 5167
spec 21135 21093 21136
subst 21098 21100 20628 21132 21137
* 51 21086
* 246 21086
+ 21139 21140
* 51 21089
* 4443 21089
+ 21142 21143
= 21144 1
+ 21086 21140
+ 21089 21143
= 21147 21133
= 21143 1
+ 1 20621
+ 21086 21150
+ 5 20638
+ 21089 21152
= 21153 1
+ 20816 21150
+ 51 21155
+ 20820 21152
+ 51 21157
= 21158 246
= 21157 1
+ 20613 21150
+ 1 21161
+ 986 21152
+ 5 21163
= 21164 8
spec 20849 20621 20850
refl 21162
law 21167
subst 21165 21161 20825 21166 21168
spec 20856 21150 20857
subst 21160 21162 21092 21169 21170
refl 21156
law 21172
subst 21159 21155 21092 21171 21173
spec 21135 21150 21136
subst 21154 21156 21093 21174 21175
* 1 21086
+ 21139 21177
* 5 21089
+ 21142 21179
= 21180 1
+ 21086 21177
+ 21089 21179
= 21183 21133
= 21179 1
+ 52 20898
+ 17454 20900
= 21187 1
+ 1 20898
+ 5 20900
= 21190 8
refl 21189
law 21192
subst 21191 20898 20621 20907 21193
+ 1 20900
= 21187 21195
refl 21186
law 21197
subst 21196 52 1 17515 21198
subst 21188 21189 21150 21194 21199
spec 17522 20816 17523
subst 21185 21186 21150 21200 21201
refl 21182
law 21203
subst 21184 21177 21150 21202 21204
+ 1 21179
= 21180 21206
= 21142 1
+ 19432 20939
+ 19432 20941
= 21210 1
+ 51 20939
+ 51 20941
= 21213 246
refl 21212
law 21215
subst 21214 20939 20816 20968 21216
= 21210 20972
refl 21209
law 21219
subst 21218 19432 51 19447 21220
subst 21211 21212 21086 21217 21221
spec 19454 20816 19455
subst 21208 21209 21086 21222 21223
refl 21178
law 21225
subst 21207 21139 21086 21224 21226
subst 21181 21182 21151 21205 21227
spec 4446 21086 20995
subst 21149 21178 21151 21228 21229
subst 21149 21151 21093 21176 21230
refl 21146
law 21232
subst 21148 21140 21093 21231 21233
+ 1 21143
= 21144 21235
refl 21141
law 21237
subst 21236 21139 21086 21224 21238
subst 21145 21146 21094 21234 21239
* 21088 1
+ 55 4444
= 21241 21242
spec 4447 246 4448
spec 21243 21086 21244
subst 21091 21141 21094 21240 21245
subst 21091 21094 20628 21138 21246
* 208 1
s 21248
* 21085 21249
* 21088 20618
= 21251 21241
= 20618 1
+ 20816 51
+ 20820 51
= 21255 1
+ 51 20613
+ 1 21257
spec 18816 20613 18818
+ 20613 51
+ 1 21260
+ 986 51
+ 5 21262
= 21263 8
= 20683 21020
spec 15 20613 2475
spec 21265 51 21266
refl 21261
law 21268
subst 21264 21260 21257 21267 21269
spec 20856 51 20857
subst 21256 21261 21258 21270 21271
subst 21256 21258 21086 21259 21272
s 20816
= 1 21255
+ 20816 0
s 21276
+ 20820 0
s 21278
= 21279 208
add0 20816
law 21281
refl 21277
law 21283
subst 21280 21276 20816 21282 21284
addS 20816 0
law 21286
subst 21256 21277 21274 21285 21287
refl 21254
law 21289
subst 21275 21254 21274 21288 21290
= 20618 208
= 20617 1
* 246 1
* 4443 5
= 21295 1
+ 55 20613
+ 449 986
= 21298 21020
refl 21297
law 21300
subst 21299 55 1 17949 21301
spec 4446 1 20995
subst 21296 21297 20816 21302 21303
= 20617 64
refl 21248
law 21306
subst 21305 208 246 19908 21307
subst 21293 21294 20816 21304 21308
refl 21249
law 21310
subst 21292 21248 20816 21309 21311
subst 21253 21274 21254 21291 21312
subst 21253 21254 21086 21273 21313
refl 21250
law 21315
subst 21252 21249 21086 21314 21316
* 1 20618
= 20619 21318
s 208
= 14890 1
+ 246 51
+ 4443 51
= 21323 1
+ 51 19889
+ 51 19863
= 21326 246
refl 21325
law 21328
subst 21327 19889 246 19891 21329
spec 5165 51 19885
subst 21324 21325 21085 21330 21331
s 246
= 1 21323
+ 246 0
s 21335
+ 4443 0
s 21337
= 21338 208
add0 246
law 21340
refl 21336
law 21342
subst 21339 21335 246 21341 21343
addS 246 0
law 21345
subst 21324 21336 21333 21344 21346
refl 21322
law 21348
subst 21334 21322 21333 21347 21349
= 14890 208
refl 21320
law 21352
subst 21351 208 246 19908 21353
subst 21321 21333 21322 21350 21354
subst 21321 21322 21085 21332 21355
* 21320 21249
refl 21357
law 21358
subst 21319 21320 21085 21356 21359
subst 20620 21250 21087 21317 21360
subst 20620 21087 20628 21247 21361
subst 20620 20628 20631 21084 21362
subst 20616 208 5 9436 21363
mp 20609 20610 21364
intro 21365
mp 20606 2475 21366
intro 21367
gen 21368
mp 211 9429 21369
intro 21370
dne 21371
intro 21372
gen 21373
mp 994 20600 21374
intro 21375
spec 213 1 2475
mp 207 21377 9292
intro 21378
gen 21379
mp 985 21376 21380
intro 21381
= 8 354
imp 21383 89
all 21384
imp 21385 89
imp 21386 275
imp 250 21387
all 21388
imp 21389 973
imp 21390 89
imp 21391 89
imp 250 21392
imp 21393 89
imp 21394 89
all 21395
imp 21396 89
imp 981 21397
all 21398
imp 1438 275
imp 250 21400
all 21401
imp 21402 215
imp 21403 89
imp 21404 89
imp 250 21405
imp 21406 89
imp 21407 89
all 21408
imp 21409 89
ind 981
= 59 183
imp 21412 89
all 21413
imp 21414 89
imp 1438 21415
imp 250 21416
all 21417
imp 117 89
imp 21418 21419
imp 21420 89
imp 21421 89
imp 597 21422
imp 21423 89
spec 21408 208 2475
mp 597 2475 19832
= 246 0
imp 21427 89
all 21428
imp 21429 89
spec 196 0 2475
spec 8948 1 8949
spec 8947 0 21432
mp 250 21433 2475
mp 1438 21434 2475
mp 21430 21431 21435
intro 21436
dne 21437
intro 21438
intro 21439
gen 21440
mp 21418 2475 21441
mp 117 21442 16779
intro 21443
mp 21421 21426 21444
intro 21445
mp 21424 21425 21446
intro 21447
mp 21410 21411 21448
= 8 332
imp 21450 89
all 21451
imp 21452 89
imp 21453 275
imp 250 21454
all 21455
imp 1174 89
imp 21456 21457
imp 21458 89
imp 21459 89
imp 250 21460
imp 21461 89
imp 21462 89
all 21463
imp 21464 89
* 5 183
= 246 21466
imp 21467 89
all 21468
imp 21469 89
* 17 354
= 59 21471
imp 21472 89
all 21473
imp 21474 89
imp 21386 21475
imp 250 21476
all 21477
= 128 21466
imp 21479 89
all 21480
imp 21481 89
imp 21482 89
imp 21478 21483
imp 21484 89
imp 21485 89
imp 21470 21486
imp 21487 89
spec 21463 21062 2475
spec 948 1 2475
spec 947 6 21490
mp 250 21491 2475
spec 597 5 2475
mp 9312 21492 21493
mp 21470 2475 21494
= 1 183
imp 21496 89
= 70 163
imp 21498 89
all 21499
imp 21500 89
imp 287 21501
spec 960 5 7218
spec 21502 183 21503
imp 1010 300
imp 250 21505
spec 21506 1 2475
mp 250 21507 2475
spec 963 17 8152
spec 224 183 19160
mp 21386 21510 2475
mp 21497 21511 2475
mp 371 21509 21512
mp 969 21508 21513
mp 275 21504 21514
mp 21475 2475 21515
intro 21516
= 64 21466
spec 21473 5 2475
= 7426 21471
subst 6515 1 183 2475 6519
* 1 354
= 359 21522
spec 66 183 2475
spec 21523 5 21524
subst 21520 183 1 21521 21525
mp 21518 21519 21526
intro 21527
mp 21475 2475 21528
intro 21529
mp 21497 21517 21530
intro 21531
dne 21532
intro 21533
intro 21534
gen 21535
mp 21478 2475 21536
= 8 21466
imp 21538 89
all 21539
imp 21540 89
spec 15900 1 15901
spec 16940 21062 21542
mp 136 21543 2475
spec 256 1 2475
spec 255 6 21545
mp 9312 21546 21493
mp 21541 21544 21547
mp 21482 21537 21548
intro 21549
mp 21485 21495 21550
intro 21551
mp 21488 21489 21552
intro 21553
intro 21554
mp 136 2475 2475
intro 21556
intro 21557
mp 974 2475 21558
intro 21559
dne 21560
mp 136 21555 21561
intro 21562
mp 972 2475 2475
intro 21564
intro 21565
mp 974 2475 21566
intro 21567
dne 21568
mp 972 21563 21569
intro 21570
mp 975 2475 2475
intro 21572
intro 21573
mp 977 2475 21574
intro 21575
dne 21576
mp 975 21571 21577
intro 21578
mp 977 2475 16068
intro 21580
dne 21581
mp 250 21579 21582
intro 21583
mp 978 21584 2475
mp 21465 2475 21585
intro 21586
gen 21587
mp 980 2475 21588
intro 21589
dne 21590
intro 21591
gen 21592
mp 21399 21449 21593
gen 21594
mp 983 21382 21595
intro 21596
+ 4456 1
= 21598 19863
imp 21599 89
all 21600
imp 21601 89
= 5126 18
imp 21603 89
all 21604
imp 21605 89
imp 21606 16938
all 21607
spec 181 5 2475
spec 21608 1 21609
spec 179 51 21610
= 184 19863
imp 21612 89
all 21613
imp 21614 89
= 21598 183
imp 21616 89
all 21617
imp 21618 89
+ 4461 1
= 21620 354
imp 21621 89
all 21622
imp 21623 89
= 21620 5
imp 21625 89
all 21626
imp 21627 89
imp 8167 21628
imp 21624 21629
+ 9817 1
= 21631 17
imp 21632 89
all 21633
imp 21634 89
= 21631 5
imp 21636 89
all 21637
imp 21638 89
imp 123 21639
imp 21635 21640
all 21641
spec 140 19863 2475
spec 21642 6 21643
spec 21630 19889 21644
= 19863 6
imp 19866 21628
spec 125 19863 2475
spec 21647 6 21648
refl 6
law 21650
subst 21496 6 4443 19878 21651
subst 19866 4443 6 21652 19864
mp 21646 21649 21653
mp 21619 21645 21654
= 7 19863
imp 21656 89
all 21657
imp 21658 89
imp 201 8167
imp 9008 21660
spec 16164 208 16165
spec 21661 19889 21662
mp 188 21663 2475
= 208 19889
imp 19888 201
spec 125 208 2475
spec 21666 19889 21667
subst 19892 19889 246 19891 19906
subst 19888 246 19889 21669 19908
mp 21665 21668 21670
mp 21659 21664 21671
mp 21615 21655 21672
mp 21602 21611 21673
intro 21674
gen 21675
gen 21676
mp 965 21597 21677
intro 21678
= 1506 995
imp 21680 89
all 21681
imp 21682 89
* 127 64
= 21684 69
spec 21681 64 2475
* 142 7734
= 21687 1
* 950 5
* 1504 17
= 21690 7426
refl 21689
law 21692
subst 21691 950 17 2475 21693
= 1 21690
spec 7923 5 7924
subst 21695 21689 21684 21696 21693
subst 21688 21689 69 21694 21697
mp 21685 21686 21698
intro 21699
mp 21683 2475 21700
intro 21701
gen 21702
mp 953 2475 21703
intro 21704
dne 21705
intro 21706
gen 21707
gen 21708
gen 21709
mp 962 21679 21710
intro 21711
+ 19432 1
= 21713 69
imp 21714 89
all 21715
imp 21716 89
= 246 19432
imp 21718 89
all 21719
imp 21720 89
= 21713 5
imp 21722 89
all 21723
imp 21724 89
imp 21725 250
imp 21721 21726
spec 8948 19432 8949
spec 21727 59 21728
= 51 19432
= 51 1
imp 21731 250
spec 125 51 2475
spec 21732 19432 21733
= 1 19432
refl 19432
law 21736
subst 21735 19432 51 19447 21737
mp 21730 21734 21738
mp 21721 21729 21739
= 21713 163
imp 21741 89
all 21742
imp 21743 89
imp 250 21744
imp 1112 21745
= 17000 1504
imp 21747 89
all 21748
imp 21749 89
imp 123 21750
imp 1006 21751
all 21752
spec 17015 5 17016
spec 21753 51 21754
spec 21746 1 21755
mp 941 21756 2475
mp 250 21757 2475
mp 21717 21740 21758
intro 21759
intro 21760
gen 21761
gen 21762
mp 949 21712 21763
intro 21764
s 464
s 21766
= 21767 456
imp 21768 89
all 21769
imp 21770 89
imp 21771 89
imp 454 21772
imp 21773 89
= 21767 473
imp 21775 89
all 21776
imp 21777 89
imp 21778 89
imp 471 21779
imp 21780 89
= 21767 422
imp 21782 89
all 21783
imp 21784 89
imp 21785 89
imp 420 21786
imp 21787 89
= 21767 494
imp 21789 89
all 21790
imp 21791 89
imp 21792 89
imp 492 21793
imp 21794 89
= 21767 512
imp 21796 89
all 21797
imp 21798 89
imp 21799 89
imp 510 21800
imp 21801 89
imp 21795 21802
imp 21788 21803
imp 559 21804
all 21805
all 21806
all 21807
imp 21781 89
imp 21808 21809
imp 21810 89
imp 21811 89
imp 21781 21812
imp 21813 89
imp 21814 89
imp 21774 21815
imp 21816 89
imp 21817 89
all 21818
imp 21819 89
spec 935 21767 2475
s 19432
= 246 21822
imp 21823 89
all 21824
imp 21825 89
* 1 21822
+ 21827 0
= 21767 21828
imp 21829 89
all 21830
imp 21831 89
imp 21832 89
imp 21826 21833
imp 21834 89
* 464 51
s 21836
= 465 21837
imp 21838 89
all 21839
imp 21840 89
* 1 21837
+ 21842 51
= 21767 21843
imp 21844 89
all 21845
imp 21846 89
imp 21847 89
imp 21841 21848
imp 21849 89
* 354 51
s 21851
= 184 21852
imp 21853 89
all 21854
imp 21855 89
* 1 21852
+ 21857 17
= 21767 21858
imp 21859 89
all 21860
imp 21861 89
imp 21862 89
imp 21856 21863
imp 21864 89
* 481 51
s 21866
= 7 21867
imp 21868 89
all 21869
imp 21870 89
* 1 21867
+ 21872 5
= 21767 21873
imp 21874 89
all 21875
imp 21876 89
imp 21877 89
imp 21871 21878
imp 21879 89
* 504 51
s 21881
= 503 21882
imp 21883 89
all 21884
imp 21885 89
* 1 21882
+ 21887 18
= 21767 21888
imp 21889 89
all 21890
imp 21891 89
imp 21892 89
imp 21886 21893
imp 21894 89
imp 21880 21895
imp 21865 21896
imp 559 21897
all 21898
all 21899
all 21900
imp 21850 89
imp 21901 21902
imp 21903 89
imp 21904 89
imp 21850 21905
imp 21906 89
imp 21907 89
imp 21835 21908
imp 21909 89
spec 21818 51 2475
+ 51 51
= 21912 21822
spec 21824 51 2475
= 1 21822
= 21822 1
= 1 21912
= 21912 1
+ 51 0
s 21919
= 21920 208
add0 51
law 21922
refl 21920
law 21924
subst 21921 21919 51 21923 21925
addS 51 0
law 21927
subst 21918 21920 464 21926 21928
refl 21912
law 21930
subst 21917 21912 464 21929 21931
= 21822 208
refl 21822
law 21934
subst 21933 19432 51 19447 21935
subst 21916 464 21912 21932 21936
subst 21915 21822 21912 21937 21935
mp 21913 21914 21938
intro 21939
mp 21826 2475 21940
* 464 21822
+ 21942 0
= 21767 21943
spec 21830 464 2475
= 21767 1
+ 51 21912
+ 51 21947
= 1 21943
= 21943 1
+ 21948 0
add0 21948
law 21952
= 21943 19894
= 21942 1
* 21912 21912
= 21956 1
+ 21912 21912
+ 21912 1
= 21959 21085
spec 5166 51 5167
spec 21960 21912 21961
* 51 21912
+ 21963 21963
= 21964 1
+ 21912 21963
= 21966 21959
= 21963 1
+ 19432 19432
= 21969 1
+ 51 19432
= 21971 246
refl 21971
law 21973
subst 21972 19432 51 19447 21974
+ 1 19432
= 21969 21976
refl 21969
law 21978
subst 21977 19432 51 19447 21979
subst 21970 21971 21912 21975 21980
spec 19454 51 19455
subst 21968 21969 21912 21981 21982
refl 21966
law 21984
subst 21967 21963 21912 21983 21985
+ 1 21963
= 21964 21987
refl 21964
law 21989
subst 21988 21963 21912 21983 21990
subst 21965 21966 21958 21986 21991
* 21912 1
+ 55 55
= 21993 21994
spec 4447 51 4448
spec 21995 21912 21996
subst 21957 21964 21958 21992 21997
subst 21957 21958 21948 21962 21998
* 21912 21822
= 22000 21993
refl 22000
law 22002
subst 22001 21822 21912 21937 22003
= 21942 21827
refl 21942
law 22006
subst 22005 464 21912 21932 22007
subst 21955 22000 21956 22004 22008
subst 21955 21956 21948 21999 22009
refl 21943
law 22011
subst 21954 21942 21948 22010 22012
subst 21950 21951 21948 21953 22013
subst 21949 21943 21948 22014 22012
+ 21947 51
= 22016 1
+ 21912 51
+ 51 22018
= 22019 246
spec 21960 51 21961
refl 22019
law 22022
subst 22020 22018 21947 22021 22023
+ 21947 1
+ 51 21959
= 22025 22026
spec 5166 21912 5167
spec 22027 51 22028
subst 22017 22019 21948 22024 22029
s 21947
= 1 22016
+ 21947 0
s 22033
= 22034 208
add0 21947
law 22036
refl 22034
law 22038
subst 22035 22033 21947 22037 22039
addS 21947 0
law 22041
subst 22017 22034 22031 22040 22042
refl 22016
law 22044
subst 22032 22016 22031 22043 22045
= 21767 208
= 21766 1
s 21912
= 1 22018
= 22018 1
+ 21912 0
s 22052
= 22053 208
add0 21912
law 22055
refl 22053
law 22057
subst 22054 22052 21912 22056 22058
addS 21912 0
law 22060
subst 22051 22053 22049 22059 22061
refl 22018
law 22063
subst 22050 22018 22049 22062 22064
= 21766 208
refl 21766
law 22067
subst 22066 464 21912 21932 22068
subst 22048 22049 22018 22065 22069
subst 22048 22018 21947 22021 22070
refl 21767
law 22072
subst 22047 21766 21947 22071 22073
subst 21946 22031 22016 22046 22074
subst 21946 22016 21948 22030 22075
subst 21946 21948 21943 22015 22076
mp 21944 21945 22077
intro 22078
mp 21832 21941 22079
intro 22080
mp 21835 2475 22081
+ 464 51
= 22083 21837
spec 21839 51 2475
= 22083 1
= 1 21837
= 21837 1
= 21837 208
= 21836 1
* 21912 51
= 22091 1
spec 21995 51 21996
subst 22092 21969 21912 21981 22093
= 21836 52
refl 21836
law 22096
subst 22095 464 21912 21932 22097
subst 22090 22091 21912 22094 22098
refl 21837
law 22100
subst 22089 21836 21912 22099 22101
subst 22088 22049 22018 22065 22102
subst 22088 22018 21947 22021 22103
subst 22087 21837 21947 22104 22101
= 22083 19889
refl 22083
law 22107
subst 22106 464 21912 21932 22108
subst 22086 22018 21947 22021 22109
subst 22086 21947 21837 22105 22110
mp 22084 22085 22111
intro 22112
mp 21841 2475 22113
* 51 21837
+ 22115 51
= 21767 22116
spec 21845 51 2475
= 1 22116
= 22116 1
= 22116 19889
= 22115 1
* 51 21947
= 22123 1
+ 19432 21963
= 22125 1
+ 51 21963
= 22127 246
refl 22127
law 22129
subst 22128 21963 21912 21983 22130
= 22125 21987
refl 22125
law 22133
subst 22132 19432 51 19447 22134
subst 22126 22127 21947 22131 22135
spec 19454 21912 19455
subst 22124 22125 21947 22136 22137
= 22115 55
refl 22115
law 22140
subst 22139 21837 21947 22104 22141
subst 22122 22123 21947 22138 22142
refl 22116
law 22144
subst 22121 22115 21947 22143 22145
subst 22120 22016 21948 22030 22146
subst 22119 22116 21948 22147 22145
subst 21946 21948 22116 22148 22076
mp 22117 22118 22149
intro 22150
mp 21847 22114 22151
intro 22152
mp 21850 2475 22153
= 482 354
imp 22155 89
all 22156
imp 22157 89
spec 196 183 2475
= 13761 51
imp 22160 89
all 22161
imp 22162 89
imp 250 13937
imp 22163 22164
spec 13950 51 13952
spec 22165 183 22166
mp 559 22167 2475
mp 8935 22168 17020
mp 22158 22159 22169
intro 22170
dne 22171
intro 22172
intro 22173
intro 22174
gen 22175
gen 22176
gen 22177
mp 21901 2475 22178
mp 21850 22179 22153
intro 22180
mp 21904 22154 22181
intro 22182
mp 21907 22082 22183
intro 22184
mp 21910 21911 22185
intro 22186
mp 21820 21821 22187
intro 22188
mp 937 21765 22189
intro 22190
imp 486 21804
all 22192
all 22193
all 22194
imp 21774 89
imp 22195 22196
imp 22197 89
imp 22198 89
imp 21781 22199
imp 22200 89
imp 22201 89
imp 21774 22202
imp 22203 89
imp 22204 89
all 22205
imp 22206 89
spec 920 21767 2475
imp 486 21897
all 22209
all 22210
all 22211
imp 21835 89
imp 22212 22213
imp 22214 89
imp 22215 89
imp 21850 22216
imp 22217 89
imp 22218 89
imp 21835 22219
imp 22220 89
spec 22205 51 2475
= 2 354
imp 22223 89
all 22224
imp 22225 89
= 13761 0
imp 22227 89
all 22228
imp 22229 89
imp 112 13937
imp 22230 22231
spec 13950 0 13952
spec 22232 183 22233
mp 486 22234 2475
spec 112 183 2475
mp 22226 22235 22236
mp 22158 22159 22237
intro 22238
dne 22239
intro 22240
intro 22241
intro 22242
gen 22243
gen 22244
gen 22245
mp 22212 2475 22246
mp 21835 22247 22081
intro 22248
mp 22215 22154 22249
intro 22250
mp 22218 22082 22251
intro 22252
mp 22221 22222 22253
intro 22254
mp 22207 22208 22255
intro 22256
mp 922 22191 22257
intro 22258
spec 905 1 2475
mp 831 2475 2475
intro 22261
intro 22262
mp 904 22260 22263
intro 22264
dne 22265
gen 22266
mp 907 22259 22267
intro 22268
= 333 1346
imp 22270 89
all 22271
imp 22272 89
+ 1351 142
= 17 22274
imp 22275 89
all 22276
imp 22277 89
imp 22278 89
imp 22273 22279
imp 22280 89
imp 22281 89
imp 1340 22282
imp 22283 89
imp 22284 89
imp 480 22285
imp 22286 89
imp 22287 89
imp 463 22288
imp 22289 89
imp 22290 89
all 22291
imp 22292 89
imp 22293 89
all 22294
imp 22295 89
imp 6476 119
imp 22296 22297
all 22298
all 22299
imp 22300 89
imp 902 22301
imp 22302 89
imp 905 22303
all 22304
imp 553 119
imp 6509 22306
all 22307
all 22308
= 333 467
imp 22310 89
all 22311
imp 22312 89
+ 472 142
= 17 22314
imp 22315 89
all 22316
imp 22317 89
imp 22318 89
imp 22313 22319
imp 22320 89
imp 22321 89
imp 563 22322
imp 22323 89
imp 22324 89
imp 480 22325
imp 22326 89
imp 22327 89
imp 463 22328
imp 22329 89
imp 22330 89
all 22331
imp 22332 89
imp 22333 89
all 22334
imp 22335 89
imp 590 119
imp 22336 22337
all 22338
all 22339
imp 22340 89
imp 22309 22341
imp 22342 89
ind 905
spec 554 1 2475
mp 553 22345 2475
subst 6515 1 0 22346 6519
subst 1925 0 1 22347 9784
intro 22348
intro 22349
gen 22350
gen 22351
mp 22309 2475 22352
spec 592 5 2475
mp 22336 22354 2475
subst 1925 51 1 6520 22355
intro 22356
intro 22357
gen 22358
gen 22359
mp 22340 22353 22360
intro 22361
mp 22343 22344 22362
mp 902 2475 2475
intro 22364
intro 22365
mp 904 2475 22366
intro 22367
dne 22368
mp 902 2475 22369
= 127 8
imp 22371 89
imp 5401 22372
imp 22373 89
imp 22374 89
imp 5363 22375
imp 22376 89
imp 22377 89
all 22378
imp 22379 89
imp 22380 89
all 22381
imp 6987 747
imp 22383 89
imp 22384 89
imp 6309 22385
imp 22386 89
imp 22387 89
all 22388
imp 22389 89
imp 22390 89
all 22391
imp 22392 89
imp 1693 22393
spec 760 17 2475
spec 22394 5 22395
mp 22296 22396 2475
= 127 17
= 142 8
imp 22399 89
imp 10156 22400
imp 22401 89
imp 22402 89
imp 3538 22403
imp 22404 89
imp 22405 89
all 22406
imp 22407 89
imp 22408 89
all 22409
= 1599 6716
imp 22411 89
all 22412
imp 22413 89
+ 6721 288
= 17 22415
imp 22416 89
all 22417
imp 22418 89
imp 22419 89
imp 22414 22420
imp 22421 89
imp 22422 89
imp 6713 22423
imp 22424 89
imp 22425 89
imp 480 22426
imp 22427 89
imp 22428 89
imp 463 22429
imp 22430 89
imp 22431 89
all 22432
imp 22433 89
imp 22434 89
all 22435
imp 22436 89
imp 14527 521
all 22438
all 22439
all 22440
* 6705 5
s 22442
= 526 22443
imp 22444 89
all 22445
imp 22446 89
* 1 22443
+ 22448 127
= 17 22449
imp 22450 89
all 22451
imp 22452 89
imp 22453 89
imp 22447 22454
imp 22455 89
imp 22456 89
imp 22441 22457
imp 22458 89
imp 22459 89
imp 480 22460
imp 22461 89
imp 22462 89
imp 463 22463
imp 22464 89
imp 22465 89
all 22466
imp 22467 89
imp 22468 89
all 22469
imp 22470 89
imp 22471 747
imp 22472 89
imp 22473 89
imp 2685 22474
imp 22475 89
imp 22476 89
all 22477
imp 22478 89
imp 22479 89
all 22480
imp 22481 89
imp 6852 22482
spec 760 142 2475
spec 22483 17 22484
mp 22437 22485 2475
= 142 127
= 288 142
subst 4828 142 8 2475 5903
= 4457 18
= 2158 3510
imp 22491 89
all 22492
imp 22493 89
+ 3515 674
= 17 22495
imp 22496 89
all 22497
imp 22498 89
imp 22499 89
imp 22494 22500
imp 22501 89
imp 22502 89
imp 3508 22503
imp 22504 89
imp 22505 89
imp 480 22506
imp 22507 89
imp 22508 89
imp 463 22509
imp 22510 89
imp 22511 89
all 22512
imp 22513 89
imp 22514 89
all 22515
imp 22516 89
= 2493 2657
imp 22518 89
all 22519
imp 22520 89
+ 2662 622
= 17 22522
imp 22523 89
all 22524
imp 22525 89
imp 22526 89
imp 22521 22527
imp 22528 89
imp 22529 89
imp 2654 22530
imp 22531 89
imp 22532 89
imp 480 22533
imp 22534 89
imp 22535 89
imp 463 22536
imp 22537 89
imp 22538 89
all 22539
imp 22540 89
imp 22541 89
all 22542
imp 22543 89
imp 6365 2411
imp 22544 22545
= 333 2697
imp 22547 89
all 22548
imp 22549 89
+ 2702 142
= 17 22551
imp 22552 89
all 22553
imp 22554 89
imp 22555 89
imp 22550 22556
imp 22557 89
imp 22558 89
imp 2693 22559
imp 22560 89
imp 22561 89
imp 480 22562
imp 22563 89
imp 22564 89
imp 463 22565
imp 22566 89
imp 22567 89
all 22568
imp 22569 89
imp 22570 89
all 22571
imp 22572 89
= 526 2697
imp 22574 89
all 22575
imp 22576 89
+ 2702 127
= 17 22578
imp 22579 89
all 22580
imp 22581 89
imp 22582 89
imp 22577 22583
imp 22584 89
imp 22585 89
imp 2693 22586
imp 22587 89
imp 22588 89
imp 480 22589
imp 22590 89
imp 22591 89
imp 463 22592
imp 22593 89
imp 22594 89
all 22595
imp 22596 89
imp 22597 89
all 22598
imp 22599 89
imp 22600 119
imp 22573 22601
all 22602
all 22603
= 333 4599
imp 22605 89
all 22606
imp 22607 89
+ 4604 142
= 17 22609
imp 22610 89
all 22611
imp 22612 89
imp 22613 89
imp 22608 22614
imp 22615 89
imp 22616 89
imp 4596 22617
imp 22618 89
imp 22619 89
imp 480 22620
imp 22621 89
imp 22622 89
imp 463 22623
imp 22624 89
imp 22625 89
all 22626
imp 22627 89
imp 22628 89
all 22629
imp 22630 89
imp 4627 119
imp 22631 22632
all 22633
all 22634
imp 22635 89
imp 22604 22636
mp 22604 2475 2475
intro 22638
intro 22639
mp 22637 2475 22640
intro 22641
dne 22642
spec 22603 127 22643
spec 22546 5 22644
mp 22517 22645 2475
mp 3538 22646 2475
refl 127
law 22648
subst 8387 127 5 22647 22649
= 25 18
= 1599 6866
imp 22652 89
all 22653
imp 22654 89
+ 6871 288
= 17 22656
imp 22657 89
all 22658
imp 22659 89
imp 22660 89
imp 22655 22661
imp 22662 89
imp 22663 89
imp 6864 22664
imp 22665 89
imp 22666 89
imp 480 22667
imp 22668 89
imp 22669 89
imp 463 22670
imp 22671 89
imp 22672 89
all 22673
imp 22674 89
imp 22675 89
all 22676
imp 22677 89
= 2158 22443
imp 22679 89
all 22680
imp 22681 89
+ 22448 674
= 17 22683
imp 22684 89
all 22685
imp 22686 89
imp 22687 89
imp 22682 22688
imp 22689 89
imp 22690 89
imp 22441 22691
imp 22692 89
imp 22693 89
imp 480 22694
imp 22695 89
imp 22696 89
imp 463 22697
imp 22698 89
imp 22699 89
all 22700
imp 22701 89
imp 22702 89
all 22703
imp 22704 89
imp 22471 3284
imp 22705 22706
mp 22635 2475 2475
intro 22708
intro 22709
mp 22637 2475 22710
intro 22711
dne 22712
spec 22634 17 22713
spec 22707 1 22714
mp 22678 22715 2475
mp 10156 22716 2475
subst 1834 17 1 22717 6278
refl 8
law 22719
subst 22651 1 17 22718 22720
subst 22490 5 127 22650 22721
subst 13166 8 142 22489 22722
subst 14980 9882 142 22723 2475
intro 22724
mp 22399 2475 2475
intro 22726
intro 22727
mp 22401 2475 22728
intro 22729
dne 22730
mp 22399 22725 22731
intro 22732
mp 10156 2475 2475
intro 22734
intro 22735
mp 22401 2475 22736
intro 22737
dne 22738
mp 10156 22733 22739
intro 22740
mp 22402 2475 2475
intro 22742
intro 22743
mp 22404 2475 22744
intro 22745
dne 22746
mp 22402 22741 22747
intro 22748
mp 3538 2475 2475
intro 22750
intro 22751
mp 22404 2475 22752
intro 22753
dne 22754
mp 3538 22749 22755
intro 22756
mp 22405 22757 2475
mp 22488 2475 22758
intro 22759
gen 22760
mp 22407 2475 22761
intro 22762
dne 22763
mp 22487 2475 22764
intro 22765
gen 22766
mp 22410 22486 22767
intro 22768
dne 22769
intro 22770
mp 22371 2475 2475
intro 22772
intro 22773
mp 22373 2475 22774
intro 22775
dne 22776
mp 22371 22771 22777
intro 22778
mp 5401 2475 2475
intro 22780
intro 22781
mp 22373 2475 22782
intro 22783
dne 22784
mp 5401 22779 22785
intro 22786
mp 22374 2475 2475
intro 22788
intro 22789
mp 22376 2475 22790
intro 22791
dne 22792
mp 22374 22787 22793
intro 22794
mp 5363 2475 2475
intro 22796
intro 22797
mp 22376 2475 22798
intro 22799
dne 22800
mp 5363 22795 22801
intro 22802
mp 22377 22803 2475
mp 22398 2475 22804
intro 22805
gen 22806
mp 22379 2475 22807
intro 22808
dne 22809
mp 37 2475 22810
intro 22811
gen 22812
mp 22382 22397 22813
intro 22814
dne 22815
intro 22816
intro 22817
gen 22818
gen 22819
mp 22300 22370 22820
intro 22821
intro 22822
gen 22823
mp 22305 22363 22824
mp 906 22269 22825
intro 22826
imp 22382 89
imp 6987 22400
imp 22829 89
imp 22830 89
imp 6309 22831
imp 22832 89
imp 22833 89
all 22834
imp 22835 89
imp 22836 89
all 22837
imp 22838 89
= 288 8
imp 22840 89
imp 10156 22841
imp 22842 89
imp 22843 89
imp 3538 22844
imp 22845 89
imp 22846 89
all 22847
imp 22848 89
imp 22849 89
all 22850
imp 22851 89
* 715 127
s 22853
= 7 22854
imp 22855 89
all 22856
imp 22857 89
* 1 22854
+ 22859 5
= 142 22860
imp 22861 89
all 22862
imp 22863 89
imp 22864 89
imp 22858 22865
imp 22866 89
imp 22867 89
all 22868
imp 1283 89
all 22870
imp 22871 89
= 674 393
imp 22873 89
all 22874
imp 22875 89
imp 22876 89
imp 391 22877
imp 22878 89
imp 22879 89
all 22880
imp 22881 89
all 22882
spec 620 17 2475
spec 22883 5 22884
spec 22872 332 22885
= 674 8
imp 22887 89
imp 22471 22888
imp 22889 89
imp 22890 89
imp 2685 22891
imp 22892 89
imp 22893 89
all 22894
imp 22895 89
imp 22896 89
all 22897
imp 22898 89
= 288 25
imp 22900 89
imp 10156 22901
imp 22902 89
imp 22903 89
imp 6336 22904
imp 22905 89
imp 22906 89
all 22907
imp 22908 89
spec 22897 5 2475
spec 22907 1 2475
= 288 456
imp 22912 89
all 22913
imp 22914 89
imp 22915 89
imp 454 22916
imp 22917 89
= 288 473
imp 22919 89
all 22920
imp 22921 89
imp 22922 89
imp 471 22923
imp 22924 89
= 762 422
imp 22926 89
all 22927
imp 22928 89
imp 22929 89
imp 420 22930
imp 22931 89
= 762 494
imp 22933 89
all 22934
imp 22935 89
imp 22936 89
imp 492 22937
imp 22938 89
= 762 512
imp 22940 89
all 22941
imp 22942 89
imp 22943 89
imp 510 22944
imp 22945 89
imp 22939 22946
imp 22932 22947
imp 2193 22948
all 22949
all 22950
all 22951
= 288 3449
imp 22953 89
all 22954
imp 22955 89
imp 22956 89
imp 3448 22957
imp 22958 89
imp 22959 89
imp 22952 22960
imp 22961 89
imp 22962 89
imp 22925 22963
imp 22964 89
imp 22965 89
imp 22918 22966
imp 22967 89
imp 22968 89
all 22969
imp 22970 89
spec 6307 127 2475
s 16973
= 246 22973
imp 22974 89
all 22975
imp 22976 89
* 1 22973
+ 22978 0
= 142 22979
imp 22980 89
all 22981
imp 22982 89
imp 22983 89
imp 22977 22984
imp 22985 89
* 464 127
s 22987
= 465 22988
imp 22989 89
all 22990
imp 22991 89
* 1 22988
+ 22993 51
= 142 22994
imp 22995 89
all 22996
imp 22997 89
imp 22998 89
imp 22992 22999
imp 23000 89
= 184 15941
imp 23002 89
all 23003
imp 23004 89
+ 15946 17
= 622 23006
imp 23007 89
all 23008
imp 23009 89
imp 23010 89
imp 23005 23011
imp 23012 89
* 481 674
s 23014
= 7 23015
imp 23016 89
all 23017
imp 23018 89
* 1 23015
+ 23020 5
= 622 23021
imp 23022 89
all 23023
imp 23024 89
imp 23025 89
imp 23019 23026
imp 23027 89
* 504 674
s 23029
= 503 23030
imp 23031 89
all 23032
imp 23033 89
* 1 23030
+ 23035 18
= 622 23036
imp 23037 89
all 23038
imp 23039 89
imp 23040 89
imp 23034 23041
imp 23042 89
imp 23028 23043
imp 23013 23044
imp 669 23045
all 23046
all 23047
all 23048
* 675 127
s 23050
= 184 23051
imp 23052 89
all 23053
imp 23054 89
* 1 23051
+ 23056 17
= 142 23057
imp 23058 89
all 23059
imp 23060 89
imp 23061 89
imp 23055 23062
imp 23063 89
imp 23064 89
imp 23049 23065
imp 23066 89
imp 23067 89
imp 23001 23068
imp 23069 89
imp 23070 89
imp 22986 23071
imp 23072 89
spec 22969 17 2475
mp 22986 2475 2475
mp 23001 2475 2475
= 13761 6705
imp 23077 89
all 23078
imp 23079 89
= 526 16399
imp 23081 89
all 23082
imp 23083 89
+ 16404 127
= 762 23085
imp 23086 89
all 23087
imp 23088 89
imp 23089 89
imp 23084 23090
imp 23091 89
* 633 622
s 23093
= 7 23094
imp 23095 89
all 23096
imp 23097 89
* 1 23094
+ 23099 5
= 762 23100
imp 23101 89
all 23102
imp 23103 89
imp 23104 89
imp 23098 23105
imp 23106 89
* 634 622
s 23108
= 13797 23109
imp 23110 89
all 23111
imp 23112 89
* 1 23109
+ 23114 150
= 762 23115
imp 23116 89
all 23117
imp 23118 89
imp 23119 89
imp 23113 23120
imp 23121 89
imp 23107 23122
imp 23092 23123
imp 23080 23124
= 13816 4597
imp 23126 89
all 23127
imp 23128 89
= 184 19953
imp 23130 89
all 23131
imp 23132 89
* 1 19953
+ 23134 17
= 665 23135
imp 23136 89
all 23137
imp 23138 89
imp 23139 89
imp 23133 23140
imp 23141 89
* 841 762
s 23143
= 7 23144
imp 23145 89
all 23146
imp 23147 89
* 1 23144
+ 23149 5
= 665 23150
imp 23151 89
all 23152
imp 23153 89
imp 23154 89
imp 23148 23155
imp 23156 89
* 1344 762
s 23158
= 503 23159
imp 23160 89
all 23161
imp 23162 89
* 1 23159
+ 23164 18
= 665 23165
imp 23166 89
all 23167
imp 23168 89
imp 23169 89
imp 23163 23170
imp 23171 89
imp 23157 23172
imp 23142 23173
imp 23129 23174
all 23175
* 481 665
s 23177
= 7 23178
imp 23179 89
all 23180
imp 23181 89
* 1 23178
+ 23183 5
= 2189 23184
imp 23185 89
all 23186
imp 23187 89
imp 23188 89
imp 23182 23189
imp 23190 89
* 504 665
s 23192
= 503 23193
imp 23194 89
all 23195
imp 23196 89
* 1 23193
+ 23198 18
= 2189 23199
imp 23200 89
all 23201
imp 23202 89
imp 23203 89
imp 23197 23204
imp 23205 89
imp 23191 23206
imp 17137 23207
imp 6898 23208
all 23209
all 23210
spec 23211 17 2475
spec 23176 5 23212
spec 23125 1 23213
= 5115 1654
imp 23215 89
all 23216
imp 23217 89
= 13761 2189
imp 23219 89
all 23220
imp 23221 89
+ 2189 1
= 23223 5
imp 23224 89
all 23225
imp 23226 89
imp 23227 13937
imp 23222 23228
spec 13950 762 13952
spec 23229 1332 23230
mp 669 23231 2475
= 2734 1654
imp 23233 89
all 23234
imp 23235 89
= 5115 706
imp 23237 89
all 23238
imp 23239 89
= 23223 2655
imp 23241 89
all 23242
imp 23243 89
= 2871 5
imp 23245 89
all 23246
imp 23247 89
imp 23248 23227
imp 23244 23249
+ 1702 1
= 23251 17
imp 23252 89
all 23253
imp 23254 89
= 23251 5
imp 23256 89
all 23257
imp 23258 89
imp 123 23259
imp 23255 23260
all 23261
spec 140 762 2475
spec 23262 832 23263
spec 23250 1332 23264
spec 117 762 2475
mp 23240 23265 23266
= 2734 706
imp 23268 89
all 23269
imp 23270 89
imp 23248 23248
imp 15098 23272
= 4019 17
imp 23274 89
all 23275
imp 23276 89
imp 123 15106
imp 23277 23278
all 23279
spec 140 832 2475
spec 23280 832 23281
spec 23273 1332 23282
spec 107 832 2475
mp 23271 23283 23284
spec 117 832 2475
mp 23236 23285 23286
mp 23236 23267 23287
mp 23218 23232 23288
mp 1658 23214 23289
mp 23013 23290 2475
mp 23028 23291 2475
intro 23292
intro 23293
intro 23294
gen 23295
gen 23296
gen 23297
mp 23049 2475 23298
mp 23064 23299 2475
intro 23300
mp 23067 23076 23301
intro 23302
mp 23070 23075 23303
intro 23304
mp 23073 23074 23305
intro 23306
mp 22971 22972 23307
intro 23308
mp 6309 2475 23309
imp 5367 22948
all 23311
all 23312
all 23313
= 184 5373
imp 23315 89
all 23316
imp 23317 89
+ 5378 17
= 288 23319
imp 23320 89
all 23321
imp 23322 89
imp 23323 89
imp 23318 23324
imp 23325 89
imp 23326 89
imp 23314 23327
imp 23328 89
imp 23329 89
imp 22925 23330
imp 23331 89
imp 23332 89
imp 22918 23333
imp 23334 89
imp 23335 89
all 23336
imp 23337 89
spec 6985 127 2475
imp 710 23045
all 23340
all 23341
all 23342
imp 23343 22868
imp 23344 89
imp 23345 89
imp 23001 23346
imp 23347 89
imp 23348 89
imp 22986 23349
imp 23350 89
spec 23336 17 2475
= 13761 2655
imp 23353 89
all 23354
imp 23355 89
imp 23248 13937
imp 23356 23357
spec 13950 832 13952
spec 23358 1332 23359
mp 710 23360 2475
mp 23236 23361 23286
mp 1658 23214 23362
mp 23013 23363 2475
mp 23028 23364 2475
intro 23365
intro 23366
intro 23367
gen 23368
gen 23369
gen 23370
mp 23343 2475 23371
mp 22867 23372 2475
intro 23373
mp 23345 23076 23374
intro 23375
mp 23348 23075 23376
intro 23377
mp 23351 23352 23378
intro 23379
mp 23338 23339 23380
intro 23381
mp 6987 2475 23382
* 1663 127
s 23384
= 503 23385
imp 23386 89
all 23387
imp 23388 89
* 1 23385
+ 23390 18
= 142 23391
imp 23392 89
all 23393
imp 23394 89
imp 23395 89
imp 23389 23396
imp 23397 89
= 1599 23385
imp 23399 89
all 23400
imp 23401 89
+ 23390 288
= 142 23403
imp 23404 89
all 23405
imp 23406 89
imp 23407 89
imp 23402 23408
imp 23409 89
* 6714 142
s 23411
= 2158 23412
imp 23413 89
all 23414
imp 23415 89
* 1 23412
+ 23417 674
= 288 23418
imp 23419 89
all 23420
imp 23421 89
imp 23422 89
imp 23416 23423
imp 23424 89
= 7 23412
imp 23426 89
all 23427
imp 23428 89
+ 23417 5
= 288 23430
imp 23431 89
all 23432
imp 23433 89
imp 23434 89
imp 23429 23435
imp 23436 89
imp 23437 4972
imp 23425 23438
* 6822 288
s 23440
= 184 23441
imp 23442 89
all 23443
imp 23444 89
* 1 23441
+ 23446 17
= 674 23447
imp 23448 89
all 23449
imp 23450 89
imp 23451 89
imp 23445 23452
imp 23453 89
= 7 23441
imp 23455 89
all 23456
imp 23457 89
+ 23446 5
= 674 23459
imp 23460 89
all 23461
imp 23462 89
imp 23463 89
imp 23458 23464
imp 23465 89
imp 23466 119
imp 23454 23467
all 23468
imp 16200 119
imp 23013 23470
all 23471
all 23472
= 762 434
imp 23474 89
all 23475
imp 23476 89
imp 23477 89
imp 433 23478
imp 23479 89
imp 23480 119
imp 22932 23481
all 23482
all 23483
all 23484
spec 447 127 2475
spec 23485 17 23486
spec 23473 841 23487
spec 23469 142 23488
spec 23439 8 23489
mp 23410 23490 2475
+ 715 1
= 23492 715
imp 23493 89
all 23494
imp 23495 89
+ 624 1
= 23497 624
imp 23498 89
all 23499
imp 23500 89
* 623 142
s 23502
= 526 23503
imp 23504 89
all 23505
imp 23506 89
* 1 23503
+ 23508 127
= 288 23509
imp 23510 89
all 23511
imp 23512 89
imp 23513 89
imp 23507 23514
imp 23515 89
* 624 142
s 23517
= 7 23518
imp 23519 89
all 23520
imp 23521 89
* 1 23518
+ 23523 5
= 288 23524
imp 23525 89
all 23526
imp 23527 89
imp 23528 89
imp 23522 23529
imp 23530 89
= 13797 23412
imp 23532 89
all 23533
imp 23534 89
+ 23417 150
= 288 23536
imp 23537 89
all 23538
imp 23539 89
imp 23540 89
imp 23535 23541
imp 23542 89
imp 23531 23543
imp 23516 23544
imp 23501 23545
+ 1332 1
= 23547 1332
imp 23548 89
all 23549
imp 23550 89
* 832 288
s 23552
= 184 23553
imp 23554 89
all 23555
imp 23556 89
* 1 23553
+ 23558 17
= 674 23559
imp 23560 89
all 23561
imp 23562 89
imp 23563 89
imp 23557 23564
imp 23565 89
* 1332 288
s 23567
= 7 23568
imp 23569 89
all 23570
imp 23571 89
* 1 23568
+ 23573 5
= 674 23574
imp 23575 89
all 23576
imp 23577 89
imp 23578 89
imp 23572 23579
imp 23580 89
= 503 23441
imp 23582 89
all 23583
imp 23584 89
+ 23446 18
= 674 23586
imp 23587 89
all 23588
imp 23589 89
imp 23590 89
imp 23585 23591
imp 23592 89
imp 23581 23593
imp 23566 23594
imp 23551 23595
all 23596
imp 1658 23045
all 23598
all 23599
spec 23600 288 2475
spec 23597 5 23601
spec 23546 1 23602
spec 107 841 2475
mp 23496 23603 23604
mp 23064 23605 2475
mp 22867 23606 2475
mp 23398 23491 23607
mp 22399 23383 23608
intro 23609
mp 22830 23310 23610
intro 23611
mp 22833 22911 23612
intro 23613
mp 22909 22910 23614
intro 23615
mp 22899 2475 23616
intro 23617
gen 23618
mp 22869 22886 23619
intro 23620
dne 23621
mp 22852 2475 23622
intro 23623
gen 23624
mp 13553 13567 23625
intro 23626
dne 23627
intro 23628
mp 649 2475 2475
intro 23630
intro 23631
mp 651 2475 23632
intro 23633
dne 23634
mp 649 23629 23635
intro 23636
mp 632 2475 2475
intro 23638
intro 23639
mp 651 2475 23640
intro 23641
dne 23642
mp 632 23637 23643
intro 23644
mp 652 2475 2475
intro 23646
intro 23647
mp 654 2475 23648
intro 23649
dne 23650
mp 652 23645 23651
intro 23652
mp 654 2475 15409
intro 23654
dne 23655
mp 480 23653 23656
intro 23657
mp 655 2475 2475
intro 23659
intro 23660
mp 657 2475 23661
intro 23662
dne 23663
mp 655 23658 23664
intro 23665
mp 657 2475 15425
intro 23667
dne 23668
mp 463 23666 23669
intro 23670
mp 658 23671 2475
mp 22839 2475 23672
intro 23673
gen 23674
mp 660 2475 23675
intro 23676
dne 23677
mp 22828 2475 23678
intro 23679
gen 23680
mp 663 2475 23681
intro 23682
dne 23683
intro 23684
gen 23685
gen 23686
mp 761 22827 23687
intro 23688
imp 409 89
all 23690
+ 1089 5
= 23692 17
imp 23693 89
all 23694
imp 23695 89
imp 23696 89
imp 433 23697
imp 23698 89
imp 23699 89
all 23700
imp 23701 89
* 208 5
spec 609 23703 2475
spec 23702 17 23704
imp 441 89
all 23706
imp 23707 89
spec 23706 1 2475
= 23692 288
imp 23710 89
all 23711
imp 23712 89
imp 23713 89
imp 433 23714
imp 23715 89
imp 23716 441
* 1019 1
+ 23718 5
= 23719 674
imp 23720 89
all 23721
imp 23722 89
imp 23723 89
imp 15768 23724
imp 23725 89
imp 23726 16134
all 23727
= 402 622
imp 23729 89
all 23730
imp 23731 89
imp 23732 89
imp 391 23733
imp 23734 89
= 622 393
imp 23736 89
all 23737
imp 23738 89
imp 23739 89
imp 391 23740
imp 23741 89
imp 23735 23742
all 23743
all 23744
spec 614 127 2475
spec 23745 17 23746
spec 23728 5 23747
spec 23717 1 23748
mp 409 23749 2475
mp 400 23709 23750
intro 23751
mp 23708 2475 23752
intro 23753
gen 23754
mp 23691 23705 23755
intro 23756
dne 23757
gen 23758
gen 23759
gen 23760
mp 621 23689 23761
intro 23762
mp 391 2475 2475
intro 23764
intro 23765
mp 408 2475 23766
intro 23767
dne 23768
mp 391 2475 23769
mp 406 2475 2475
intro 23771
intro 23772
mp 408 2475 23773
intro 23774
dne 23775
spec 424 1 2475
+ 16883 17
= 23778 42
= 1089 421
spec 66 387 2475
spec 23780 1 23781
refl 402
law 23783
subst 23779 401 392 23782 23784
= 1 23778
subst 23786 402 142 2475 23784
subst 4972 402 393 23785 23787
mp 394 23777 23788
intro 23789
mp 426 2475 23790
intro 23791
gen 23792
mp 405 23776 23793
intro 23794
dne 23795
mp 397 23770 23796
intro 23797
intro 23798
gen 23799
gen 23800
gen 23801
gen 23802
mp 615 23763 23803
intro 23804
= 372 183
imp 23806 89
all 23807
imp 23808 89
imp 23809 89
imp 371 23810
imp 23811 89
imp 23812 89
all 23813
imp 23814 89
imp 608 23815
all 23816
= 9441 0
imp 23818 89
all 23819
imp 23820 89
imp 23821 89
imp 9440 23822
imp 23823 89
imp 23824 89
all 23825
imp 23826 89
ind 608
+ 58 0
= 23829 0
imp 23830 89
all 23831
imp 23832 89
imp 23833 89
imp 597 23834
imp 23835 89
spec 23825 0 2475
* 208 0
+ 23838 0
= 23839 0
spec 23831 0 2475
* 6 0
+ 23842 0
= 23843 1
mul0 208
law 23845
add0 23838
law 23847
subst 23844 23838 0 23846 23848
mp 23840 23841 23849
intro 23850
mp 23833 21426 23851
intro 23852
mp 23836 23837 23853
intro 23854
mp 23827 23828 23855
+ 342 5
= 23857 354
imp 23858 89
all 23859
imp 23860 89
imp 23861 89
imp 8151 23862
imp 23863 89
imp 23864 89
all 23865
imp 23866 89
mp 602 2475 2475
intro 23868
intro 23869
mp 604 2475 23870
intro 23871
dne 23872
+ 20036 5
= 23874 332
imp 23875 89
all 23876
imp 23877 89
imp 23878 89
imp 9467 23879
imp 23880 89
imp 23881 89
all 23882
imp 23883 89
= 6 354
imp 23885 89
+ 13951 1
= 23887 332
imp 23888 89
all 23889
imp 23890 89
+ 342 183
= 23892 354
imp 23893 89
all 23894
imp 23895 89
imp 23896 89
imp 23891 23897
imp 23898 89
spec 23882 6 2475
imp 19862 89
= 482 5
imp 23902 89
all 23903
imp 23904 89
imp 23901 23905
imp 8167 23906
spec 225 6 2475
spec 23907 354 23908
mp 16102 23909 2475
mp 23886 23910 2475
mp 23891 2475 23911
+ 359 6
= 23913 183
spec 23894 1 2475
+ 339 183
= 23916 1
s 372
+ 339 17
s 23919
= 23920 208
refl 23918
law 23922
subst 23921 372 17 2475 23923
addS 359 5
law 23925
subst 23917 23918 183 23924 23926
mp 23914 23915 23927
intro 23928
mp 23896 23912 23929
intro 23930
mp 23899 23900 23931
intro 23932
mp 23884 2475 23933
intro 23934
+ 342 0
= 23936 354
imp 23937 89
all 23938
imp 23939 89
imp 23940 89
imp 8939 23941
imp 23942 89
spec 23882 0 2475
spec 597 127 2475
mp 8939 2475 23945
* 354 208
+ 23947 0
= 23948 183
spec 23938 208 2475
* 332 6
+ 23951 0
= 23952 1
+ 359 354
+ 339 332
= 23955 1
+ 64 1
+ 64 183
= 23957 23958
= 1 332
subst 21496 6 354 2475 21651
refl 354
law 23962
subst 23960 354 6 23961 23963
+ 58 6
refl 23965
law 23966
subst 23959 6 354 23964 23967
subst 23956 23913 183 23927 23968
mulS 354 1
law 23970
add0 23947
law 23972
subst 23953 23947 23954 23971 23973
subst 23953 23954 183 23969 23974
mp 23949 23950 23975
intro 23976
mp 23940 23946 23977
intro 23978
mp 23943 23944 23979
intro 23980
mp 23884 2475 23981
intro 23982
mp 23886 23935 23983
intro 23984
dne 23985
mp 23884 2475 23986
intro 23987
gen 23988
mp 601 23873 23989
intro 23990
dne 23991
intro 23992
mp 371 2475 2475
intro 23994
intro 23995
mp 604 2475 23996
intro 23997
dne 23998
mp 371 23993 23999
mp 23867 2475 24000
intro 24001
gen 24002
mp 607 2475 24003
intro 24004
dne 24005
intro 24006
gen 24007
mp 23817 23856 24008
gen 24009
mp 610 23805 24010
intro 24011
gen 9318
mp 598 24012 24013
intro 24014
= 5 51
= 17 51
= 333 13687
imp 24018 89
all 24019
imp 24020 89
+ 13692 142
= 127 24022
imp 24023 89
all 24024
imp 24025 89
imp 24026 89
imp 24021 24027
imp 24028 89
imp 14279 3284
imp 24029 24030
= 184 22988
imp 24032 89
all 24033
imp 24034 89
+ 22993 17
= 142 24036
imp 24037 89
all 24038
imp 24039 89
imp 24040 89
imp 24035 24041
imp 24042 89
= 7 22988
imp 24044 89
all 24045
imp 24046 89
+ 22993 5
= 142 24048
imp 24049 89
all 24050
imp 24051 89
imp 24052 89
imp 24047 24053
imp 24054 89
imp 24055 119
imp 24043 24056
all 24057
= 674 434
imp 24059 89
all 24060
imp 24061 89
imp 24062 89
imp 433 24063
imp 24064 89
imp 24065 119
imp 14130 24066
all 24067
all 24068
all 24069
spec 447 5 2475
spec 24070 1 24071
spec 445 51 24072
spec 24058 17 24073
spec 24031 51 24074
mp 575 24075 2475
mp 480 24076 2475
intro 24077
mp 575 2475 2475
intro 24079
intro 24080
mp 577 2475 24081
intro 24082
dne 24083
mp 575 24078 24084
intro 24085
mp 563 2475 2475
intro 24087
intro 24088
mp 577 2475 24089
intro 24090
dne 24091
mp 563 24086 24092
intro 24093
mp 578 2475 2475
intro 24095
intro 24096
mp 580 2475 24097
intro 24098
dne 24099
mp 578 24094 24100
intro 24101
mp 580 2475 15409
intro 24103
dne 24104
mp 480 24102 24105
intro 24106
mp 581 2475 2475
intro 24108
intro 24109
mp 583 2475 24110
intro 24111
dne 24112
mp 581 24107 24113
intro 24114
mp 583 2475 15425
intro 24116
dne 24117
mp 463 24115 24118
intro 24119
mp 584 24120 2475
mp 24017 2475 24121
intro 24122
gen 24123
mp 586 2475 24124
intro 24125
dne 24126
mp 24016 2475 24127
intro 24128
gen 24129
mp 589 2475 24130
intro 24131
dne 24132
intro 24133
gen 24134
mp 593 24015 24135
intro 24136
= 333 13672
imp 24138 89
all 24139
imp 24140 89
+ 13677 142
= 127 24142
imp 24143 89
all 24144
imp 24145 89
imp 24146 89
imp 24141 24147
imp 24148 89
imp 14221 3284
imp 24149 24150
= 184 22973
imp 24152 89
all 24153
imp 24154 89
+ 22978 17
= 142 24156
imp 24157 89
all 24158
imp 24159 89
imp 24160 89
imp 24155 24161
imp 24162 89
= 7 22973
imp 24164 89
all 24165
imp 24166 89
+ 22978 5
= 142 24168
imp 24169 89
all 24170
imp 24171 89
imp 24172 89
imp 24167 24173
imp 24174 89
imp 24175 119
imp 24163 24176
all 24177
spec 445 0 24072
spec 24178 17 24179
spec 24151 0 24180
mp 538 24181 2475
mp 463 24182 2475
intro 24183
mp 538 2475 2475
intro 24185
intro 24186
mp 540 2475 24187
intro 24188
dne 24189
mp 538 24184 24190
intro 24191
mp 525 2475 2475
intro 24193
intro 24194
mp 540 2475 24195
intro 24196
dne 24197
mp 525 24192 24198
intro 24199
mp 541 2475 2475
intro 24201
intro 24202
mp 543 2475 24203
intro 24204
dne 24205
mp 541 24200 24206
intro 24207
mp 543 2475 15409
intro 24209
dne 24210
mp 480 24208 24211
intro 24212
mp 544 2475 2475
intro 24214
intro 24215
mp 546 2475 24216
intro 24217
dne 24218
mp 544 24213 24219
intro 24220
mp 546 2475 15425
intro 24222
dne 24223
mp 463 24221 24224
intro 24225
mp 547 24226 2475
mp 1833 2475 24227
intro 24228
gen 24229
mp 549 2475 24230
intro 24231
dne 24232
mp 1853 2475 24233
intro 24234
gen 24235
mp 552 2475 24236
intro 24237
dne 24238
intro 24239
gen 24240
mp 555 24137 24241
intro 24242
+ 1089 17
= 24244 288
imp 24245 89
all 24246
imp 24247 89
imp 24248 89
imp 420 24249
imp 24250 89
+ 17042 127
= 24252 674
imp 24253 89
all 24254
imp 24255 89
imp 24256 89
imp 16864 24257
imp 24258 89
+ 17042 5
= 24260 674
imp 24261 89
all 24262
imp 24263 89
imp 24264 89
imp 14619 24265
imp 24266 89
imp 24267 1925
imp 24259 24268
+ 17054 17
= 24270 622
imp 24271 89
all 24272
imp 24273 89
imp 24274 89
imp 16260 24275
imp 24276 89
= 7 16256
imp 24278 89
all 24279
imp 24280 89
+ 17054 5
= 24282 622
imp 24283 89
all 24284
imp 24285 89
imp 24286 89
imp 24281 24287
imp 24288 89
imp 24289 119
imp 24277 24290
all 24291
= 360 762
imp 24293 89
all 24294
imp 24295 89
imp 24296 89
imp 358 24297
imp 24298 89
= 372 762
imp 24300 89
all 24301
imp 24302 89
imp 24303 89
imp 371 24304
imp 24305 89
imp 24306 119
imp 24299 24307
all 24308
all 24309
spec 384 142 2475
spec 24310 386 24311
spec 24292 5 24312
spec 24269 1 24313
imp 14628 24267
+ 17076 5
= 24316 622
imp 24317 89
all 24318
imp 24319 89
imp 24320 89
imp 1132 24321
imp 24322 89
imp 1141 24323
all 24324
= 762 393
imp 24326 89
all 24327
imp 24328 89
imp 24329 89
imp 391 24330
imp 24331 89
= 402 762
imp 24333 89
all 24334
imp 24335 89
imp 24336 89
imp 391 24337
imp 24338 89
imp 24332 24339
all 24340
all 24341
spec 413 142 2475
spec 24342 127 24343
spec 24325 17 24344
spec 24315 5 24345
mp 429 24346 2475
mp 24251 24314 24347
spec 24315 1 24345
mp 441 24349 2475
mp 23716 24348 24350
intro 24351
intro 24352
gen 24353
gen 24354
gen 24355
gen 24356
gen 24357
mp 448 24243 24358
intro 24359
mp 399 2475 23766
intro 24361
dne 24362
mp 391 2475 24363
spec 24246 1 2475
= 23778 1
subst 24366 393 142 16809 23785
mp 403 24365 24367
intro 24368
mp 24248 2475 24369
intro 24370
gen 24371
mp 396 16802 24372
intro 24373
dne 24374
mp 406 24364 24375
intro 24376
intro 24377
gen 24378
gen 24379
gen 24380
gen 24381
mp 414 24360 24382
intro 24383
imp 344 89
all 24385
= 340 23919
= 9115 4457
imp 24388 22487
spec 9121 17 9122
spec 24389 339 24390
+ 13537 142
= 24392 1
+ 20036 127
+ 13537 127
= 24394 24395
imp 969 1925
imp 136 24397
spec 229 5 2475
spec 24398 1 24399
= 526 334
imp 24401 89
all 24402
imp 24403 89
= 333 675
imp 24405 89
all 24406
imp 24407 89
+ 771 127
= 24409 674
+ 20036 142
= 24411 674
imp 24412 219
imp 24410 24413
imp 24408 24414
= 1599 623
imp 24416 89
all 24417
imp 24418 89
+ 676 142
= 24420 622
* 675 1
+ 24422 288
= 24423 622
imp 24424 219
imp 24421 24425
imp 24419 24426
all 24427
= 2158 832
imp 24429 89
all 24430
imp 24431 89
+ 2198 288
= 24433 762
* 623 1
+ 24435 17
= 24436 762
imp 24437 219
imp 24434 24438
imp 24432 24439
all 24440
all 24441
= 333 706
imp 24443 89
all 24444
imp 24445 89
+ 2159 127
= 24447 665
* 832 1
+ 24449 17
= 24450 665
imp 24451 219
imp 24448 24452
imp 24446 24453
all 24454
all 24455
all 24456
all 9050
spec 352 288 2475
spec 24458 142 24459
spec 24457 17 24460
spec 24442 127 24461
spec 24428 1 24462
spec 24415 5 24463
mp 24404 24464 2475
mp 344 24465 2475
mp 341 24466 2475
mp 123 24400 24467
= 1599 675
imp 24469 89
all 24470
imp 24471 89
= 24392 674
= 24394 674
imp 24474 969
imp 24473 24475
imp 24472 24476
= 2158 623
imp 24478 89
all 24479
imp 24480 89
+ 676 288
= 24482 622
+ 24422 142
= 24484 622
imp 24485 219
imp 24483 24486
imp 24481 24487
all 24488
= 2493 832
imp 24490 89
all 24491
imp 24492 89
+ 2198 674
= 24494 762
imp 24495 24438
imp 24493 24496
all 24497
all 24498
spec 24457 127 24460
spec 24499 17 24500
spec 24489 5 24501
spec 24477 1 24502
mp 338 24503 2475
mp 341 24504 2475
mp 344 24505 2475
mp 219 24468 24506
subst 1854 5 1 24507 6382
subst 6515 1 5 24508 6519
refl 23919
law 24510
subst 24396 5 1 24509 24511
= 1 24409
refl 343
law 24514
subst 24513 343 288 2475 24515
subst 14980 343 23919 24512 24516
subst 24393 288 23919 24517 2475
mp 24387 24391 24518
mp 22398 2475 24519
intro 24520
gen 24521
mp 24386 2475 24522
intro 24523
dne 24524
mp 37 2475 24525
intro 24526
gen 24527
mp 363 2475 24528
intro 24529
dne 24530
intro 24531
mp 376 2475 2475
intro 24533
intro 24534
mp 378 2475 24535
intro 24536
dne 24537
mp 376 24532 24538
intro 24539
mp 378 2475 23996
intro 24541
dne 24542
mp 371 24540 24543
intro 24544
mp 379 24545 2475
intro 24546
mp 364 2475 2475
intro 24548
intro 24549
mp 366 2475 24550
intro 24551
dne 24552
mp 364 24547 24553
intro 24554
intro 9483
intro 24556
mp 366 2475 24557
intro 24558
dne 24559
mp 358 24555 24560
intro 24561
mp 367 24562 2475
intro 24563
intro 24564
gen 24565
gen 24566
gen 24567
gen 24568
mp 385 24384 24569
intro 24570
s 24392
+ 24572 1
= 24573 24392
imp 24574 89
all 24575
imp 24576 89
spec 196 340 2475
+ 24409 1
= 24579 24392
imp 24580 89
all 24581
imp 24582 89
= 24573 24409
imp 24584 89
all 24585
imp 24586 89
+ 23050 288
s 24588
+ 24589 1
* 675 17
+ 24591 142
= 24590 24592
imp 24593 89
all 24594
imp 24595 89
+ 24592 1
= 24597 5
imp 24598 89
all 24599
imp 24600 89
= 24590 5
imp 24602 89
all 24603
imp 24604 89
imp 24601 24605
imp 24596 24606
+ 23502 674
s 24608
+ 24609 1
= 24610 17
imp 24611 89
all 24612
imp 24613 89
= 24610 5
imp 24615 89
all 24616
imp 24617 89
imp 123 24618
imp 24614 24619
all 24620
s 340
spec 140 24622 2475
spec 24621 343 24623
spec 24607 340 24624
+ 13537 334
+ 24626 1
= 24627 24409
imp 24628 89
all 24629
imp 24630 89
= 24573 24626
imp 24632 89
all 24633
imp 24634 89
+ 23050 675
= 24590 24636
imp 24637 89
all 24638
imp 24639 89
+ 24636 1
= 24641 5
imp 24642 89
all 24643
imp 24644 89
imp 24645 24605
imp 24640 24646
spec 24621 23955 24623
spec 24647 343 24648
+ 13537 332
+ 24650 1
= 24651 24626
imp 24652 89
all 24653
imp 24654 89
= 24573 24650
imp 24656 89
all 24657
imp 24658 89
+ 23050 334
= 24590 24660
imp 24661 89
all 24662
imp 24663 89
+ 24660 1
= 24665 5
imp 24666 89
all 24667
imp 24668 89
imp 24669 24605
imp 24664 24670
+ 339 354
spec 24621 24672 24623
spec 24671 23955 24673
= 24622 24672
= 24572 1
imp 24676 24605
spec 125 24622 2475
spec 24677 24672 24678
= 1 24650
addS 339 127
law 24681
refl 24672
law 24683
subst 24680 24672 24622 24682 24684
mp 24675 24679 24685
mp 24659 24674 24686
+ 13537 1
= 24688 13537
imp 24689 89
all 24690
imp 24691 89
+ 23050 1
= 24693 23050
imp 24694 89
all 24695
imp 24696 89
+ 23050 5
= 24665 24698
imp 24699 89
all 24700
imp 24701 89
imp 9183 24702
imp 24697 24703
+ 23502 1
= 24705 23502
imp 24706 89
all 24707
imp 24708 89
+ 23502 17
+ 24710 1
+ 23502 5
= 24711 24712
imp 24713 89
all 24714
imp 24715 89
imp 123 24716
imp 24709 24717
all 24718
+ 23552 1
= 24720 127
imp 24721 89
all 24722
imp 24723 89
+ 23552 17
+ 24725 1
= 24726 150
imp 24727 89
all 24728
imp 24729 89
imp 123 24730
imp 24724 24731
all 24732
all 24733
spec 159 339 2475
spec 24734 339 24735
spec 24719 354 24736
spec 24704 332 24737
spec 107 339 2475
mp 24692 24738 24739
mp 338 24740 2475
mp 24655 24687 24741
mp 24635 24649 24742
+ 771 1
= 24744 24409
imp 24745 89
all 24746
imp 24747 89
= 24627 771
imp 24749 89
all 24750
imp 24751 89
= 24641 24591
imp 24753 89
all 24754
imp 24755 89
+ 24591 1
= 24757 5
imp 24758 89
all 24759
imp 24760 89
imp 24761 24645
imp 24756 24762
+ 23502 623
+ 24764 1
= 24765 17
imp 24766 89
all 24767
imp 24768 89
= 24765 5
imp 24770 89
all 24771
imp 24772 89
imp 123 24773
imp 24769 24774
all 24775
spec 140 23955 2475
spec 24776 342 24777
spec 24763 343 24778
* 334 183
+ 24780 1
= 24781 771
imp 24782 89
all 24783
imp 24784 89
= 24627 24780
imp 24786 89
all 24787
imp 24788 89
* 675 354
= 24641 24790
imp 24791 89
all 24792
imp 24793 89
+ 24790 1
= 24795 5
imp 24796 89
all 24797
imp 24798 89
imp 24799 24645
imp 24794 24800
spec 24776 23951 24777
spec 24801 342 24802
= 23955 23951
= 24626 1
imp 24805 24645
spec 125 23955 2475
spec 24806 23951 24807
= 1 24780
mulS 332 5
law 24810
refl 23951
law 24812
subst 24809 23951 23955 24811 24813
mp 24804 24808 24814
mp 24789 24803 24815
= 1599 334
imp 24817 89
all 24818
imp 24819 89
= 2158 675
imp 24821 89
all 24822
imp 24823 89
= 24795 676
imp 24825 89
all 24826
imp 24827 89
imp 8167 24828
imp 24824 24829
= 2493 623
imp 24831 89
all 24832
imp 24833 89
* 623 17
+ 24835 1
= 24836 2198
imp 24837 89
all 24838
imp 24839 89
imp 123 24840
imp 24834 24841
all 24842
= 2694 127
imp 24844 89
all 24845
imp 24846 89
* 832 17
+ 24848 1
= 24849 163
imp 24850 89
all 24851
imp 24852 89
imp 123 24853
imp 24847 24854
all 24855
all 24856
spec 172 332 2475
spec 24857 332 24858
spec 24843 6 24859
spec 24830 1 24860
spec 107 332 2475
mp 24820 24861 24862
mp 201 24863 2475
mp 24785 24816 24864
mp 24752 24779 24865
= 343 343
spec 24746 17 2475
mp 24867 24868 24515
intro 24869
mp 24748 24866 24870
mp 24631 24743 24871
mp 24587 24625 24872
= 343 340
= 24409 1
imp 24875 24601
spec 125 343 2475
spec 24876 340 24877
= 1 24392
refl 340
law 24880
subst 24879 340 288 2475 24881
subst 24875 288 340 24882 2475
mp 24874 24878 24883
mp 24583 24873 24884
mp 24577 24578 24885
intro 24886
imp 219 89
spec 330 1 2475
spec 329 5 24889
mp 24888 24890 2475
mp 201 24887 24891
intro 24892
dne 24893
intro 24894
intro 24895
intro 24896
gen 24897
gen 24898
gen 24899
gen 24900
gen 24901
gen 24902
mp 353 24571 24903
intro 24904
imp 6515 89
spec 224 5 19160
mp 219 24907 13258
imp 1925 136
spec 125 5 2475
spec 24909 1 24910
subst 6515 1 5 2475 6519
mp 119 24911 24912
mp 123 2475 24913
intro 24914
mp 24906 24908 24915
intro 24916
gen 24917
gen 24918
mp 331 24905 24919
intro 24920
imp 300 1925
imp 1448 24922
spec 278 5 2475
spec 24923 1 24924
mp 312 2475 2475
intro 24926
intro 24927
mp 314 7226 24928
intro 24929
dne 24930
spec 311 5 24931
mp 283 2475 2475
intro 24933
intro 24934
mp 308 2475 24935
intro 24936
dne 24937
mp 283 24932 24938
mp 287 2475 2475
intro 24940
intro 24941
mp 305 13381 24942
intro 24943
dne 24944
mp 287 24939 24945
mp 261 24925 24946
mp 296 13388 7211
mp 300 24948 7232
mp 275 24947 24949
intro 24950
intro 24951
gen 24952
gen 24953
gen 24954
gen 24955
mp 324 24921 24956
intro 24957
imp 207 136
imp 1448 24959
spec 264 5 2475
spec 24960 1 24961
mp 261 24962 2475
mp 207 24963 2475
mp 123 24400 24964
spec 264 1 2475
spec 263 5 24966
mp 275 24967 2475
mp 7479 24968 2475
mp 219 24965 24969
mp 119 2475 24970
intro 24971
subst 119 0 5 7737 2475
intro 24973
= 48 17
imp 24975 89
all 24976
imp 24977 89
spec 270 5 2475
subst 300 1 0 2475 2475
mp 24978 24979 24980
mp 1853 24974 24981
subst 6515 1 5 24982 6519
mp 119 2475 24983
intro 24984
mp 207 24972 24985
intro 24986
dne 24987
mp 119 2475 24988
intro 24989
subst 1925 0 1 9290 2475
intro 24991
spec 270 1 2475
subst 275 5 0 2475 2475
mp 269 24993 24994
mp 206 24992 24995
mp 119 2475 24996
intro 24997
mp 7479 24990 24998
intro 24999
dne 25000
intro 25001
intro 25002
gen 25003
gen 25004
mp 279 24958 25005
intro 25006
spec 49 1 2475
= 1 8678
refl 48
law 25010
subst 25009 48 5 2475 25011
subst 1925 48 0 25008 25012
mp 1853 2475 25013
intro 25014
gen 25015
mp 268 2475 25016
intro 25017
dne 25018
intro 25019
gen 25020
mp 271 25007 25021
intro 25022
= 8426 17
imp 25024 89
all 25025
imp 25026 89
= 128 163
imp 25028 89
all 25029
imp 25030 89
= 143 161
imp 25032 89
all 25033
imp 25034 89
= 162 5
imp 25036 89
all 25037
imp 25038 89
imp 25039 1174
imp 25035 25040
spec 15900 70 15901
spec 25041 5 25042
= 143 1504
imp 25044 89
all 25045
imp 25046 89
imp 250 25047
spec 256 17 2475
spec 25048 1 25049
mp 250 25050 9226
mp 25031 25043 25051
imp 12085 25039
spec 125 70 2475
spec 25053 5 25054
mp 258 25055 2475
mp 25027 25052 25056
intro 25057
= 163 950
subst 25059 1 0 2475 7435
subst 12085 6603 0 6618 25060
subst 1925 70 0 25061 12098
mp 1853 2475 25062
intro 25063
mp 207 25058 25064
mp 132 2475 25065
intro 25066
gen 25067
mp 260 2475 25068
intro 25069
dne 25070
intro 25071
intro 25072
gen 25073
gen 25074
mp 265 25023 25075
intro 25076
+ 6601 1
= 25078 69
imp 25079 89
all 25080
imp 25081 89
= 25 6601
imp 25083 89
all 25084
imp 25085 89
= 128 6210
imp 25087 89
all 25088
imp 25089 89
+ 6210 1
= 25091 5
imp 25092 89
all 25093
imp 25094 89
imp 25095 136
imp 25090 25096
spec 16941 17454 16942
spec 25097 59 25098
= 5 17454
spec 24909 17454 24910
= 1 6601
refl 17454
law 25103
subst 25102 17454 5 17479 25104
mp 25100 25101 25105
mp 25086 25099 25106
= 25091 163
imp 25108 89
all 25109
imp 25110 89
imp 250 25111
imp 8044 25112
= 162 1504
imp 25114 89
all 25115
imp 25116 89
imp 123 25117
imp 16989 25118
all 25119
= 8527 163
imp 25121 89
all 25122
imp 25123 89
imp 123 25124
imp 8991 25125
all 25126
all 25127
spec 172 5 2475
spec 25128 5 25129
spec 25120 51 25130
spec 25113 1 25131
mp 8040 25132 8058
mp 250 25133 2475
mp 25082 25107 25134
intro 25135
gen 25136
gen 25137
mp 257 25077 25138
intro 25139
imp 132 89
= 236 235
= 235 7770
imp 25143 8215
imp 19837 25144
= 7770 236
imp 25146 1924
imp 16938 25147
all 25148
spec 241 5 2475
spec 25149 17 25150
spec 25145 1 25151
imp 21457 1010
spec 221 17 2475
spec 25153 5 25154
mp 25141 25155 2475
mp 1017 25152 25156
* 127 6
= 1 25158
refl 235
law 25160
subst 25159 235 236 2475 25161
mp 25142 25157 25162
subst 1854 5 17 25163 6382
mp 37 2475 25164
intro 25165
= 7770 235
imp 25167 22398
imp 147 25168
* 142 208
= 25170 236
imp 25171 8749
imp 13045 25172
all 25173
spec 241 17 2475
spec 25174 5 25175
spec 25169 1 25176
mp 132 25177 2475
mp 237 25178 2475
mp 37 2475 25179
intro 25180
mp 25141 25166 25181
intro 25182
dne 25183
intro 25184
gen 25185
gen 25186
gen 25187
mp 245 25140 25188
intro 25189
= 21062 0
= 142 143
= 1 3616
refl 4466
law 25194
subst 25193 4466 127 6390 25195
subst 25192 0 1 9290 25196
subst 2411 128 17 2475 25197
intro 25198
= 23957 0
= 18053 0
imp 25201 206
spec 233 64 2475
spec 25202 1 25203
+ 7734 5
= 25205 1
= 1 21466
mulS 1 5
law 25208
refl 21062
law 25210
subst 25207 21062 23957 25209 25211
subst 25206 21062 0 2475 25212
mp 25200 25204 25213
mp 206 25199 25214
intro 25215
+ 25158 21062
+ 25158 0
= 25217 25218
+ 1 21466
= 25220 19894
= 21466 0
imp 25221 25222
+ 1 21471
= 25224 13
= 21471 5
imp 25225 25226
all 25227
spec 46 21062 2475
spec 25228 0 25229
spec 25223 25158 25230
* 142 183
+ 25232 21466
= 25233 1
* 128 6
* 5125 183
= 25236 1
* 17 6
* 127 183
= 25239 1
+ 25232 0
= 1 25241
add0 25158
law 25243
refl 25218
law 25245
subst 25242 25218 25158 25244 25246
= 1 25232
refl 25158
law 25249
subst 25248 25158 25238 2475 25250
subst 25240 25158 25218 25247 25251
* 1 183
= 25236 25253
refl 25235
law 25255
subst 25254 128 17 2475 25256
subst 25237 25238 25218 25252 25257
+ 7527 127
+ 64 25259
+ 1 25260
= 1 25236
* 4457 4443
+ 5 142
* 25264 4421
= 25265 1
+ 1 64
+ 25267 25259
+ 20130 1
+ 5 18053
= 25269 25270
spec 22 64 17404
spec 25271 25259 25272
* 1 4443
* 127 4443
+ 25274 25275
* 5 4421
* 142 4421
+ 25277 25278
= 25279 1
+ 25267 25275
+ 20130 25278
= 25282 25269
= 25278 1
+ 127 7527
spec 9899 7527 9900
+ 6210 163
+ 6203 161
= 25288 1
+ 127 163
+ 142 161
= 25291 143
refl 25290
law 25293
subst 25292 163 7527 7817 25294
= 25288 20409
refl 25287
law 25297
subst 25296 6210 127 6402 25298
subst 25289 25290 25285 25295 25299
* 142 246
+ 6203 1506
= 25301 25302
spec 20197 51 20198
spec 25303 5 25304
subst 25284 25287 25285 25300 25305
subst 25284 25285 25259 25286 25306
refl 25281
law 25308
subst 25283 25275 25259 25307 25309
+ 1 25278
= 25279 25311
= 25277 1
+ 52 64
+ 17454 7734
+ 1 7734
= 25315 25316
refl 25314
law 25318
subst 25317 52 1 17515 25319
spec 17522 5 17523
subst 25313 25314 25267 25320 25321
refl 25276
law 25323
subst 25312 25274 25267 25322 25324
subst 25280 25281 25268 25310 25325
* 25264 1
+ 59 1506
= 25327 25328
spec 79 127 17533
spec 25329 4443 25330
subst 25266 25276 25268 25326 25331
subst 25266 25268 25261 25273 25332
* 4457 6
* 25264 183
= 25335 25327
refl 25334
law 25337
subst 25336 6 4443 19878 25338
spec 9899 1 9900
subst 25254 128 4457 25340 25256
subst 25237 25334 25263 25339 25341
subst 25237 25263 25261 25333 25342
subst 25262 25235 25261 25343 25256
+ 25259 25267
+ 2042 142
+ 25346 20130
= 25347 1
+ 64 127
+ 1 25349
+ 7527 25350
+ 7734 142
+ 5 25352
+ 2042 25353
= 25354 1
+ 7527 25349
+ 1 25356
+ 2042 25352
+ 5 25358
= 25359 8
+ 2042 18053
+ 7734 19313
= 25361 25362
spec 20301 64 20302
spec 25363 127 25364
refl 25357
law 25366
subst 25360 25356 25260 25365 25367
spec 20301 1 20302
spec 19315 25349 25369
subst 25355 25357 25261 25368 25370
+ 127 25267
+ 7527 25372
+ 142 20130
+ 2042 25374
= 25375 19313
= 25374 1
+ 127 64
+ 1 25378
+ 142 7734
+ 5 25380
= 25381 8
spec 9899 64 9900
refl 25379
law 25384
subst 25382 25378 25349 25383 25385
spec 5105 64 17829
subst 25377 25379 25350 25386 25387
refl 25373
law 25389
subst 25376 25372 25350 25388 25390
+ 25346 1
+ 2042 143
= 25392 25393
+ 7485 5
+ 25395 1
= 25396 20298
all 25397
spec 23 7527 2475
spec 25398 127 25399
spec 25394 25267 25400
subst 25348 25373 25351 25391 25401
subst 25348 25351 25261 25371 25402
+ 25259 21062
+ 25346 21466
= 25405 25392
= 21466 1
= 21466 59
subst 25408 6 4443 19878 25211
subst 25407 25274 25267 25322 25409
refl 25404
law 25411
subst 25406 21062 25267 25410 25412
= 25233 25220
= 25232 1
= 25232 1506
subst 25416 6 4443 19878 25250
subst 25415 25275 25259 25307 25417
refl 25217
law 25419
subst 25414 25158 25259 25418 25420
subst 25234 25404 25345 25413 25421
subst 25234 25345 25261 25403 25422
subst 25234 25261 25235 25344 25423
subst 25234 25235 25218 25258 25424
mp 25219 25231 25425
mp 25191 25216 25426
mp 22398 2475 25427
intro 25428
gen 25429
mp 131 2475 25430
intro 25431
dne 25432
intro 25433
intro 25434
gen 25435
gen 25436
gen 25437
mp 242 25190 25438
intro 25439
+ 5 208
= 25441 0
= 208 0
imp 25442 25443
imp 232 25444
all 25445
= 19894 0
imp 25447 9268
ind 232
mp 25448 25449 9284
= 9 0
nz 8
law 25452
= 502 1
+ 17 6
= 1 25455
addS 5 1
law 25457
refl 25441
law 25459
subst 25456 25441 9 25458 25460
subst 25454 25441 0 2475 25461
mp 25451 25453 25462
intro 25463
dne 25464
intro 25465
intro 25466
gen 25467
mp 25446 25450 25468
gen 25469
mp 234 25440 25470
intro 25471
spec 16164 1 16165
spec 8169 5 25473
spec 16510 1 16511
mp 123 25475 2475
mp 202 25476 2475
mp 201 25474 25477
mp 219 25478 2475
mp 16150 16151 25479
intro 25480
dne 25481
intro 25482
intro 25483
gen 25484
gen 25485
mp 230 25472 25486
intro 25487
mp 207 21377 2475
= 333 127
imp 25490 89
all 25491
imp 25492 89
spec 25491 1 2475
+ 332 5
= 25495 1
= 1 148
refl 150
law 25498
subst 25497 150 17 2475 25499
subst 1834 17 150 25500 6278
= 25495 143
+ 51 4457
+ 127 208
+ 142 6
= 1 25505
= 25505 1
+ 142 4443
= 25508 1
+ 51 5125
= 25510 246
refl 5101
law 25512
subst 25511 128 4457 25340 25513
spec 10514 1 10520
subst 25509 5101 25503 25514 25515
= 25505 143
refl 25504
law 25518
subst 25517 208 246 19908 25519
subst 25507 5100 25503 25516 25520
subst 25506 25504 25503 25521 25519
+ 9812 5
= 25523 1
+ 9812 1
= 25525 10513
spec 5166 127 5167
spec 25526 1 25527
subst 25524 5101 25503 25514 25528
= 25495 13
refl 526
law 25531
subst 25530 354 4423 10602 25532
subst 25496 5161 25503 25529 25533
subst 25496 25503 25504 25522 25534
subst 25502 208 5 9436 25535
subst 25496 150 17 25501 25536
mp 8160 25494 25537
intro 25538
mp 25493 2475 25539
intro 25540
gen 25541
mp 211 25489 25542
intro 25543
dne 25544
mp 8163 2475 25545
intro 25546
= 127 128
= 1 4466
refl 4464
law 25550
subst 25549 4464 17 4470 25551
subst 25548 0 1 9290 25552
subst 3284 25 5 2475 25553
mp 37 2475 25554
intro 25555
dne 25556
mp 8163 2475 25557
intro 25558
mp 207 25547 25559
intro 25560
dne 25561
mp 8163 2475 25562
intro 25563
gen 25564
mp 122 2475 25565
intro 25566
dne 25567
intro 25568
intro 25569
gen 25570
gen 25571
mp 226 25488 25572
intro 25573
imp 201 89
= 8 183
imp 25576 89
all 25577
imp 25578 89
imp 25575 25579
all 25580
imp 221 25581
all 25582
imp 112 89
imp 25584 1438
all 25585
ind 221
mp 112 2475 9221
intro 25588
dne 25589
intro 25590
gen 25591
mp 25586 25587 25592
spec 190 1 2475
spec 189 17 25594
spec 25153 1 2475
imp 1174 8971
spec 190 17 2475
spec 25597 1 25598
mp 136 25599 2475
subst 8943 208 5 9436 25600
mp 8163 2475 25601
intro 25602
mp 973 25596 25603
mp 969 25595 25604
subst 21453 208 5 9436 25605
mp 8067 2475 25606
intro 25607
gen 25608
mp 211 25489 25609
intro 25610
dne 25611
mp 25579 2475 25612
intro 25613
spec 112 6 2475
subst 21386 0 1 9290 25615
mp 25579 2475 25616
intro 25617
mp 207 25614 25618
intro 25619
dne 25620
intro 25621
gen 25622
intro 25623
gen 25624
mp 25583 25593 25625
mp 222 25574 25626
intro 25627
imp 25443 89
= 6 208
imp 25630 89
all 25631
imp 25632 89
imp 25629 25633
imp 213 25634
all 25635
imp 9268 89
= 0 208
imp 25638 89
all 25639
imp 25640 89
imp 25637 25641
ind 213
mp 9268 2475 8195
intro 25644
dne 25645
intro 25646
mp 25642 25643 25647
= 208 208
spec 25631 1 2475
refl 208
law 25651
mp 25649 25650 25652
intro 25653
intro 25654
intro 25655
gen 25656
mp 25636 25648 25657
mp 214 25628 25658
intro 25659
mp 201 25474 2475
spec 125 1 2475
spec 124 5 25662
subst 1854 5 1 2475 6382
mp 6515 25663 25664
mp 219 25661 25665
mp 16150 16151 25666
intro 25667
intro 25668
gen 25669
gen 25670
mp 205 25660 25671
intro 25672
nz 1
law 25674
= 25441 6613
+ 1 6
= 25677 19894
= 6 0
imp 25678 25679
+ 1 183
= 25681 13
= 183 5
imp 25682 25683
all 25684
spec 46 208 2475
spec 25685 0 25686
spec 25680 5 25687
= 25455 1
= 1 4464
refl 6613
law 25691
subst 25690 6613 5 6615 25692
subst 19847 5 6613 25693 2475
+ 17 4443
= 25695 1
+ 17 246
= 25697 19856
spec 17670 51 17671
spec 25698 1 25699
subst 25696 5164 19844 19854 25700
= 25455 25
subst 25702 208 246 19908 25460
subst 25689 18815 19844 25701 25703
subst 25689 19844 7 19883 25704
subst 25689 7 6613 25694 25705
mp 25676 25688 25706
mp 25443 25675 25707
mp 89 2475 25708
intro 25709
gen 25710
mp 194 2475 25711
intro 25712
dne 25713
intro 25714
gen 25715
mp 197 25673 25716
intro 25717
spec 9006 1 2475
+ 354 5
= 25720 208
= 1 150
refl 25
law 25723
subst 25722 25 5 2475 25724
subst 1854 5 25 25725 6382
= 25720 1
+ 51 42
s 25
= 1 13796
= 13796 1
+ 42 51
+ 6608 51
= 25733 1
+ 1 4421
spec 18816 17 18818
+ 1 4456
+ 5 4461
= 25738 8
refl 25737
law 25740
subst 25739 4456 4421 4460 25741
+ 6608 1
= 25743 10970
spec 22 17 17404
spec 25744 51 25745
subst 25734 25737 25735 25742 25746
subst 25734 25735 25728 25736 25747
s 42
= 1 25733
+ 42 0
s 25751
+ 6608 0
s 25753
= 25754 208
add0 42
law 25756
refl 25752
law 25758
subst 25755 25751 42 25757 25759
addS 42 0
law 25761
subst 25734 25752 25749 25760 25762
refl 25732
law 25764
subst 25750 25732 25749 25763 25765
= 13796 208
refl 25729
law 25768
subst 25767 25 42 12573 25769
subst 25731 25749 25732 25766 25770
subst 25731 25732 25728 25748 25771
subst 25730 25729 25728 25772 25769
+ 4423 5
= 25774 1
+ 51 150
= 25776 246
refl 19856
law 25778
subst 25777 25 42 12573 25779
spec 5162 1 5168
subst 25775 19856 25728 25780 25781
= 25720 13
refl 184
law 25784
subst 25783 183 4421 4480 25785
subst 25727 19855 25728 25782 25786
subst 25727 25728 25729 25773 25787
subst 25721 25 5 25726 25788
mp 185 25719 25789
intro 25790
mp 9008 2475 25791
intro 25792
gen 25793
mp 122 2475 25794
intro 25795
dne 25796
intro 25797
gen 25798
gen 25799
mp 191 25718 25800
intro 25801
spec 145 1 2475
+ 128 5
= 25804 18
= 5126 128
= 5125 127
imp 25806 25807
= 15603 8
= 15602 5
imp 25809 25810
all 25811
spec 40 128 2475
spec 25812 17 25813
spec 25808 5 25814
+ 5125 17
= 25816 1
+ 1 6608
+ 148 5
= 1 25819
= 25819 1
+ 12818 5
= 25822 1
+ 5 4457
spec 32 127 17686
+ 17 5125
= 25826 25
refl 10970
law 25828
subst 25827 128 4457 25340 25829
+ 12818 1
+ 17 143
= 25831 25832
spec 17368 127 17369
spec 25833 1 25834
subst 25823 10970 25824 25830 25835
subst 25823 25824 25818 25825 25836
= 25819 13
refl 174
law 25839
subst 25838 150 6608 12843 25840
subst 25821 25743 25818 25837 25841
subst 25820 174 25818 25842 25840
+ 4457 5
+ 25264 17
= 25845 1
+ 1 150
+ 5 148
= 25848 8
refl 25847
law 25850
subst 25849 150 6608 12843 25851
+ 25264 1
= 25853 5104
spec 22 127 17404
spec 25854 5 25855
subst 25846 25847 25818 25852 25856
= 25816 42
refl 25804
law 25859
subst 25858 128 4457 25340 25860
subst 25817 25844 25818 25857 25861
subst 25817 25818 174 25843 25862
subst 25817 174 18 2475 25863
mp 25805 25815 25864
mp 129 25803 25865
intro 25866
mp 147 2475 25867
intro 25868
gen 25869
mp 177 2475 25870
intro 25871
dne 25872
intro 25873
gen 25874
gen 25875
gen 25876
mp 182 25802 25877
intro 25878
+ 5403 1
= 25880 161
imp 25881 89
all 25882
imp 25883 89
+ 9647 1
= 25885 5403
imp 25886 89
all 25887
imp 25888 89
+ 7527 1506
+ 5403 25890
= 25891 161
spec 25887 25890 2475
+ 2042 64
+ 9647 25894
= 25895 7430
= 1 17260
refl 1094
law 25898
subst 25897 1094 142 2475 25899
subst 4828 142 1094 25900 5903
* 17260 5
+ 2042 25902
+ 9647 25903
* 17260 1
= 25904 25905
= 1 5125
refl 128
law 25908
subst 25907 128 17 2475 25909
subst 1834 17 128 25910 6278
= 25904 1
+ 7527 7485
+ 4826 25913
+ 64 25914
* 1094 128
* 17260 5125
= 1 25917
= 25917 1
+ 5 288
* 25920 4457
+ 17 674
* 25922 25264
= 25923 1
+ 64 7527
+ 4826 7485
+ 25925 25926
+ 7734 2042
+ 3677 7495
+ 25928 25929
= 25930 1
+ 7527 25926
+ 64 25932
+ 2042 25929
+ 7734 25934
= 25935 18053
+ 2042 5951
+ 3677 19313
= 25937 25938
spec 20301 4826 20302
spec 25939 7485 25940
refl 25933
law 25942
subst 25936 25932 25914 25941 25943
+ 25928 1
= 25945 25362
spec 18163 7527 18164
spec 25946 25926 25947
subst 25931 25933 25915 25944 25948
* 5 4457
* 288 4457
+ 25950 25951
* 17 25264
* 674 25264
+ 25953 25954
= 25955 1
+ 25925 25951
+ 25928 25954
= 25958 25945
= 25954 1
+ 1473 5403
+ 4683 9647
= 25962 1
+ 4826 5403
+ 3677 9647
= 25965 5951
spec 5960 127 5961
refl 25964
law 25968
subst 25966 5403 7485 25967 25969
+ 1 9647
= 25962 25971
refl 25961
law 25973
subst 25972 1473 4826 5962 25974
subst 25963 25964 25926 25970 25975
spec 10830 127 11005
subst 25960 25961 25926 25976 25977
refl 25957
law 25979
subst 25959 25951 25926 25978 25980
+ 1 25954
= 25955 25982
= 25953 1
+ 59 7527
+ 69 2042
= 25986 20152
refl 25985
law 25988
subst 25987 59 64 19369 25989
spec 17470 1 17471
spec 72 127 25991
subst 25984 25985 25925 25990 25992
refl 25952
law 25994
subst 25983 25950 25925 25993 25995
subst 25956 25957 25927 25981 25996
* 25922 1
+ 70 5958
= 25998 25999
* 150 1
+ 950 59
= 26001 26002
all 26003
spec 80 5 2475
spec 26004 288 26005
spec 26000 4457 26006
subst 25924 25952 25927 25997 26007
subst 25924 25927 25915 25949 26008
* 25920 128
* 25922 5125
= 26011 25998
refl 26010
law 26013
subst 26012 128 4457 25340 26014
* 1 5125
= 25917 26016
spec 12641 5 12642
refl 25916
law 26019
subst 26017 1094 25920 26018 26020
subst 25919 26010 25921 26015 26021
subst 25919 25921 25915 26009 26022
subst 25918 25916 25915 26023 26020
+ 4826 7527
+ 64 26025
+ 7485 26026
+ 3677 2042
+ 7734 26028
+ 7495 26029
= 26030 1
+ 7485 26025
+ 64 26032
+ 7495 26028
+ 7734 26034
= 26035 18053
= 26034 1
+ 7485 7527
+ 4826 26038
+ 7495 2042
+ 3677 26040
= 26041 5951
+ 1 7495
= 10749 26043
spec 15 7485 2475
spec 26044 7527 26045
refl 26039
law 26047
subst 26042 26038 25913 26046 26048
+ 7495 5951
+ 3677 10749
= 26050 26051
+ 7600 8
+ 7600 1
+ 5 26054
= 26053 26055
all 26056
spec 34 7485 2475
spec 26057 4826 26058
spec 26052 7527 26059
subst 26037 26039 25914 26049 26060
refl 26033
law 26062
subst 26036 26032 25914 26061 26063
+ 7495 18053
+ 7734 10749
= 26065 26066
spec 26057 64 26058
spec 26067 26025 26068
subst 26031 26033 25915 26064 26069
* 1094 1
+ 7527 26071
+ 7485 26072
+ 7495 25903
= 26074 10749
= 25903 1
+ 64 4826
+ 7527 26077
+ 7734 3677
+ 2042 26079
= 26080 1
+ 7527 4826
+ 64 26082
+ 2042 3677
+ 7734 26084
= 26085 18053
spec 20153 4826 20154
refl 26083
law 26088
subst 26086 26082 26025 26087 26089
spec 25363 4826 25364
subst 26081 26083 26026 26090 26091
= 25903 19313
= 25902 1
* 25920 1
* 25922 5
= 26096 1
+ 59 1473
+ 69 4683
= 26099 1
+ 64 1473
+ 7734 4683
= 26102 18053
refl 26101
law 26104
subst 26103 1473 4826 5962 26105
= 26099 13278
refl 26098
law 26108
subst 26107 59 64 19369 26109
subst 26100 26101 26077 26106 26110
spec 26000 1 26006
subst 26097 26098 26077 26111 26112
= 25902 64
refl 26071
law 26115
subst 26114 1094 25920 26018 26116
subst 26094 26095 26077 26113 26117
refl 26072
law 26119
subst 26093 26071 26077 26118 26120
subst 26076 26078 26026 26092 26121
refl 26073
law 26123
subst 26075 26072 26026 26122 26124
+ 1 25903
= 25904 26126
+ 5403 26072
refl 26128
law 26129
subst 26127 5403 7485 25967 26130
subst 25912 26073 26027 26125 26131
subst 25912 26027 25915 26070 26132
subst 25912 25915 25916 26024 26133
subst 25906 128 17 25911 26134
subst 25896 1094 142 25901 26135
mp 25892 25893 26136
intro 26137
mp 25889 2475 26138
intro 26139
gen 26140
mp 131 2475 26141
intro 26142
dne 26143
mp 25884 2475 26144
intro 26145
gen 26146
mp 146 2475 26147
intro 26148
dne 26149
intro 26150
intro 26151
gen 26152
gen 26153
gen 26154
gen 26155
mp 173 25879 26156
intro 26157
+ 5296 1
= 26159 148
imp 26160 89
all 26161
imp 26162 89
+ 674 142
+ 26164 1
= 26165 5296
imp 26166 89
all 26167
imp 26168 89
+ 5296 8
= 26170 148
spec 26167 8 2475
+ 26164 18
= 26173 4457
+ 17260 1
= 26173 26175
= 26173 1
+ 5 10353
+ 1 26178
+ 1094 128
+ 17260 5125
= 1 26181
= 26181 1
+ 25920 4457
+ 25922 25264
= 26185 1
+ 1 10353
+ 5 26187
spec 32 10353 17686
+ 288 4457
+ 5 26190
+ 674 25264
+ 17 26192
= 26193 25
= 26192 1
+ 1 5296
+ 5 26164
= 26197 8
spec 12641 127 12642
refl 26196
law 26200
subst 26198 5296 10353 26199 26201
+ 622 8
+ 5 4384
= 26203 26204
all 26205
spec 34 288 2475
spec 26206 1 26207
spec 12531 127 26208
subst 26195 26196 26187 26202 26209
refl 26191
law 26211
subst 26194 26190 26187 26210 26212
+ 25922 1
+ 17 8992
= 26214 26215
spec 17368 288 17369
spec 26216 4457 26217
subst 26186 26191 26188 26213 26218
subst 26186 26188 26179 26189 26219
+ 25920 128
+ 25922 5125
= 26222 26214
refl 26221
law 26224
subst 26223 128 4457 25340 26225
+ 1 5125
= 26181 26227
refl 26180
law 26229
subst 26228 1094 25920 26018 26230
subst 26183 26221 26184 26226 26231
subst 26183 26184 26179 26220 26232
subst 26182 26180 26179 26233 26230
+ 10353 13
+ 10451 12974
= 26236 1
+ 1 25920
+ 127 26238
+ 5 25922
+ 142 26240
= 26241 1
+ 127 25920
+ 1 26243
+ 142 25922
+ 5 26245
= 26246 8
+ 142 25
= 26248 25832
spec 10518 5 10519
spec 26249 288 26250
refl 26244
law 26252
subst 26247 26243 26178 26251 26253
spec 5105 25920 17829
subst 26242 26244 26179 26254 26255
+ 288 13
+ 127 26257
+ 674 12974
+ 142 26259
= 26260 143
= 26259 1
+ 1 1094
+ 5 17260
= 26264 8
refl 26263
law 26266
subst 26265 1094 25920 26018 26267
spec 12531 5 26208
subst 26262 26263 26238 26268 26269
refl 26258
law 26271
subst 26261 26257 26238 26270 26272
+ 10451 1
+ 142 8992
= 26274 26275
spec 10536 288 10537
spec 26276 13 26277
subst 26237 26258 26239 26273 26278
subst 26237 26239 26179 26256 26279
+ 10353 8
+ 10451 18
= 26282 26274
refl 26281
law 26284
subst 26283 8 13 12996 26285
+ 1 18
= 26173 26287
refl 26170
law 26289
subst 26288 5296 10353 26199 26290
subst 26177 26281 26235 26286 26291
subst 26177 26235 26179 26280 26292
subst 26177 26179 26180 26234 26293
subst 26176 128 17 25911 26294
subst 26174 1094 142 25901 26295
mp 26171 26172 26296
intro 26297
mp 26169 2475 26298
intro 26299
gen 26300
mp 131 2475 26301
intro 26302
dne 26303
mp 26163 2475 26304
intro 26305
gen 26306
mp 146 2475 26307
intro 26308
dne 26309
intro 26310
intro 26311
gen 26312
gen 26313
gen 26314
gen 26315
mp 160 26158 26316
intro 26317
= 5103 17
spec 8989 8 2475
+ 288 18
= 26321 1
= 26321 13
= 1 15602
subst 26324 5125 127 2475 15727
subst 8387 127 5125 26325 22649
+ 1 25264
+ 15602 5
= 1 26328
= 26328 1
+ 15904 5
= 26331 1
+ 5 9115
spec 32 142 17686
+ 17 1094
= 26335 25
spec 9818 1 9819
refl 5104
law 26338
subst 26336 143 9115 26337 26339
+ 15904 1
+ 17 3619
= 26341 26342
spec 17368 142 17369
spec 26343 1 26344
subst 26332 5104 26333 26340 26345
subst 26332 26333 26327 26334 26346
= 26328 13
spec 9818 5 9819
refl 5126
law 26350
subst 26348 5125 25264 26349 26351
subst 26330 25853 26327 26347 26352
subst 26329 5126 26327 26353 26351
+ 142 13
+ 288 12974
= 26356 1
+ 5 15602
= 26358 8
refl 26227
law 26360
subst 26359 5125 25264 26349 26361
spec 12532 1 12533
spec 10517 5 26363
subst 26357 26227 26327 26362 26364
= 26321 3619
refl 5103
law 26367
subst 26366 8 13 12996 26368
subst 26322 26355 26327 26365 26369
subst 26322 26327 5126 26354 26370
subst 26323 5125 127 26326 26371
subst 26322 128 17 25911 26372
mp 26319 26320 26373
intro 26374
mp 8991 2475 26375
intro 26376
gen 26377
mp 131 2475 26378
intro 26379
dne 26380
mp 16938 2475 26381
intro 26382
gen 26383
mp 131 2475 26384
intro 26385
dne 26386
intro 26387
intro 26388
gen 26389
gen 26390
gen 26391
mp 141 26318 26392
intro 26393
= 6613 1
spec 121 0 2475
= 4464 1
subst 26397 5 1 2475 6615
mp 26395 26396 26398
intro 26399
intro 26400
gen 26401
gen 26402
mp 126 26394 26403
intro 26404
= 19889 208
spec 115 51 2475
= 1 6
subst 26408 208 246 19908 25652
subst 19893 246 208 26409 19891
mp 26406 26407 26410
intro 26411
gen 26412
mp 118 26405 26413
intro 26414
spec 110 1 2475
mp 3 26416 8675
intro 26417
gen 26418
mp 113 26415 26419
intro 26420
= 19894 1
spec 105 0 2475
mp 26422 26423 19898
intro 26424
gen 26425
mp 108 26421 26426
intro 26427
* 1 0
= 26429 0
spec 100 0 2475
mul0 1
law 26432
mp 26430 26431 26433
intro 26434
gen 26435
mp 103 26428 26436
intro 26437
spec 95 1 2475
mp 56 26439 17949
intro 26440
gen 26441
mp 98 26438 26442
intro 26443
spec 90 51 2475
mp 53 26445 17515
intro 26446
gen 26447
mp 93 26444 26448
intro 26449
* 69 208
* 17 236
= 26451 26452
imp 84 26453
all 26454
* 59 0
* 5 26429
= 26456 26457
ind 84
* 69 0
= 26460 1
= 6603 70
= 1 9270
refl 26429
law 26464
subst 26463 26429 0 26433 26465
refl 9270
law 26467
subst 26462 0 26429 26466 26468
= 1 6603
mul0 5
law 26471
subst 26470 9270 0 26472 26468
subst 8186 9270 26457 26469 26473
mul0 59
law 26475
subst 26461 0 26457 26474 26476
mp 26458 26459 26477
* 995 6
= 26479 1
+ 82 69
* 995 5
+ 26482 995
= 26483 1
+ 83 69
+ 20542 995
= 26486 1
+ 59 5
* 17 26488
+ 69 17
* 127 26490
= 26491 950
= 1 25238
mulS 5 1
law 26494
refl 236
law 26496
subst 26493 236 26488 26495 26497
refl 26489
law 26499
subst 26492 26488 236 26498 26500
= 1 26491
* 127 1819
+ 20542 950
= 26503 26504
spec 18227 59 18228
spec 26505 5 26506
subst 26502 26489 26485 26507 26500
subst 26487 26489 26452 26501 26508
= 26483 19656
refl 26481
law 26511
subst 26510 82 83 2475 26512
subst 26484 26485 26452 26509 26513
mulS 69 1
law 26515
subst 26480 26481 26452 26514 26516
intro 26517
gen 26518
mp 26455 26478 26519
gen 26520
gen 26521
mp 87 26450 26522
intro 26523
* 9882 5
= 26525 1
* 1 18
* 5 9882
= 26528 1
+ 7426 64
+ 7527 7734
= 26531 1
+ 70 64
+ 163 7734
= 26534 8426
spec 66 1 2475
spec 65 5 26536
refl 26533
law 26538
subst 26535 64 59 26537 26539
= 26531 25316
spec 65 17 26536
refl 26530
law 26543
subst 26541 7426 70 26542 26544
subst 26532 26533 77 26540 26545
* 5 128
+ 7527 59
= 26547 26548
spec 73 17 17507
spec 26549 5 26550
subst 26529 26530 77 26546 26551
* 9882 1
* 1 9882
= 26553 26554
spec 66 18 2475
spec 26555 1 26556
subst 26526 26527 77 26552 26557
gen 26558
gen 26559
gen 26560
mp 81 26524 26561
intro 26562
* 17 25441
+ 69 235
= 26564 26565
imp 72 26566
all 26567
* 5 19894
+ 59 9270
= 26569 26570
ind 72
* 17 6613
= 26573 1
= 69 1
+ 59 0
+ 69 0
= 26577 1819
refl 26576
law 26579
subst 26578 0 9270 26473 26580
= 1 26577
add0 59
law 26583
subst 26582 26576 59 26584 26580
subst 26575 26576 26570 26581 26585
= 26573 70
refl 26569
law 26588
subst 26587 19894 1 19898 26589
subst 26574 59 26570 26586 26590
mp 26571 26572 26591
* 127 25455
= 26593 1
* 17 9
* 127 502
= 26596 1
+ 68 17
+ 9884 127
= 26599 1
+ 71 17
+ 995 163
+ 26602 127
= 26603 1
+ 70 17
+ 69 26605
+ 163 127
+ 995 26607
= 26608 1878
mulS 17 1
law 26610
subst 25159 235 26605 26611 25161
refl 26606
law 26613
subst 26609 26605 235 26612 26614
+ 26602 1
+ 995 8426
= 26616 26617
+ 8730 1
+ 1909 8
= 26619 26620
all 26621
spec 23 69 2475
spec 26622 70 26623
spec 26618 17 26624
subst 26604 26606 26565 26615 26625
= 26599 4457
refl 26598
law 26628
subst 26627 68 71 2475 26629
subst 26600 26601 26565 26626 26630
mulS 17 8
law 26632
subst 26597 26598 26565 26631 26633
= 26593 950
refl 26564
law 26636
subst 26635 25441 9 25458 26637
subst 26594 26595 26565 26634 26638
intro 26639
gen 26640
mp 26568 26592 26641
gen 26642
gen 26643
mp 75 26563 26644
intro 26645
= 236 23703
imp 65 26647
all 26648
= 26429 48
ind 65
= 9270 1
subst 25009 48 0 25008 25011
subst 26652 0 48 26653 26433
mp 26650 26651 26654
= 25238 1
= 26490 1
+ 64 5
* 6 17
= 1 26659
spec 62 1 2475
spec 61 5 26661
refl 23703
law 26663
subst 26660 23703 26658 26662 26664
= 26490 42
refl 26488
law 26667
subst 26666 59 64 2475 26668
subst 26657 26658 23703 26665 26669
subst 26656 26488 23703 26670 26495
intro 26671
gen 26672
mp 26649 26655 26673
gen 26674
mp 67 26646 26675
intro 26676
* 6 208
+ 236 208
= 26678 26679
imp 61 26680
all 26681
+ 26429 0
= 23838 26683
ind 61
= 23842 1
+ 9270 0
= 1 26687
add0 26429
law 26689
refl 26683
law 26691
subst 26688 26683 26429 26690 26692
subst 8186 26429 26683 26693 26466
subst 26686 0 26683 26694 23846
mp 26684 26685 26695
* 183 6
= 26697 1
+ 9021 183
= 26699 1
+ 60 6
+ 69 5
+ 26702 183
= 26703 1
+ 60 5
s 26705
+ 26702 17
s 26707
= 26708 1
+ 26488 1
s 26710
+ 26490 5
s 26712
= 26713 1
+ 26488 208
+ 26490 6
= 26716 25677
refl 26715
law 26718
subst 26717 26488 236 26498 26719
= 1 26716
addS 26488 1
law 26722
subst 26721 26715 26711 26723 26719
subst 26714 26715 26679 26720 26724
= 26708 208
+ 26702 1
+ 1819 5
= 26727 26728
+ 1077 1
+ 1878 5
= 26730 26731
all 26732
spec 29 59 2475
spec 26733 1 26734
spec 26729 5 26735
refl 26706
law 26737
subst 26726 26705 26710 26736 26738
subst 26709 26711 26679 26725 26739
addS 60 5
law 26741
subst 26704 26706 26679 26740 26742
= 26699 25681
subst 26744 58 60 2475 23967
subst 26700 26701 26679 26743 26745
mulS 6 1
law 26747
subst 26698 23965 26679 26746 26748
intro 26749
gen 26750
mp 26682 26696 26751
gen 26752
mp 63 26677 26753
intro 26754
* 51 208
= 26756 208
imp 56 26757
all 26758
* 51 0
= 26760 0
ind 56
mul0 51
law 26763
mp 26761 26762 26764
* 51 6
= 26766 1
+ 55 51
+ 449 51
= 26769 1
+ 55 0
s 26771
+ 449 0
s 26773
= 26774 1
s 55
= 450 208
refl 26776
law 26778
subst 26777 55 1 2475 26779
= 26774 208
add0 55
law 26782
refl 26772
law 26784
subst 26781 26771 55 26783 26785
subst 26775 26776 208 26780 26786
addS 55 0
law 26788
subst 26770 26772 208 26787 26789
mulS 51 1
law 26791
subst 26767 26768 208 26790 26792
intro 26793
gen 26794
mp 26759 26765 26795
mp 57 26755 26796
intro 26797
= 17454 1
+ 26429 1
+ 9270 5
= 26801 1
= 26801 13
refl 26800
law 26804
subst 26803 26429 0 26433 26805
subst 26802 2 1 8675 26806
mulS 1 0
law 26808
subst 26799 26800 1 26807 26809
gen 26810
mp 54 26798 26811
intro 26812
* 0 208
= 26814 0
imp 49 26815
all 26816
* 0 0
= 26818 0
ind 49
mul0 0
law 26821
mp 26819 26820 26822
* 0 6
= 26824 1
+ 48 0
+ 8678 0
= 26827 1
add0 48
law 26829
subst 26828 48 0 2475 26830
mulS 0 1
law 26832
subst 26825 26826 0 26831 26833
intro 26834
gen 26835
mp 26817 26823 26836
mp 50 26813 26837
intro 26838
= 128 25
imp 26840 22398
= 143 8
imp 26842 8749
all 26843
spec 40 17 2475
spec 26844 5 26845
spec 26841 1 26846
= 150 1
spec 14 5 19890
subst 6609 13 8 26849 2475
subst 26848 42 8 26850 12573
mp 36 26847 26851
intro 26852
gen 26853
gen 26854
gen 26855
mp 47 26839 26856
intro 26857
+ 17 208
= 26859 25441
imp 26860 37
imp 38 26861
all 26862
= 6613 19894
imp 26864 119
ind 38
subst 26397 19894 1 19898 2475
subst 1925 6613 1 26867 25693
intro 26868
mp 26865 26866 26869
= 25729 9
inj 25 8
law 26872
+ 127 6
= 26874 1
subst 26875 25441 9 25458 2475
= 1 26874
addS 17 1
law 26878
refl 26859
law 26880
subst 26877 26859 25729 26879 26881
subst 25731 26859 9 26876 26882
mp 26871 26873 26883
mp 36 2475 26884
intro 26885
intro 26886
gen 26887
mp 26863 26870 26888
gen 26889
gen 26890
mp 41 26858 26891
intro 26892
+ 127 18
= 26894 1
+ 9882 5
= 26896 1
+ 12974 1
+ 9897 1
= 26899 18080
spec 17368 17 17369
spec 26900 1 26901
= 26896 13
spec 4458 5 4459
refl 19
law 26905
subst 26903 18 12974 26904 26906
subst 26897 26898 31 26902 26907
= 1 26896
+ 9882 1
= 26910 18079
spec 5128 5 5129
spec 26911 1 26912
subst 26909 19 20 26913 26906
subst 26895 19 31 26908 26914
gen 26915
gen 26916
gen 26917
mp 35 26893 26918
intro 26919
+ 17 13
+ 150 17
= 1 26922
spec 5128 1 5129
spec 17367 5 26924
refl 26
law 26926
subst 26923 26 26921 26925 26927
= 26894 128
refl 20
law 26930
subst 26929 8 13 12996 26931
subst 26895 26921 26 26928 26932
subst 26897 20 26 26933 26913
gen 26934
gen 26935
gen 26936
mp 30 26920 26937
intro 26938
+ 18 208
+ 17 25441
= 26940 26941
imp 21 26942
all 26943
+ 8 0
+ 5 19894
= 26945 26946
ind 21
+ 18 0
= 26949 1
= 18 25
= 1 6613
refl 19894
law 26953
subst 26952 19894 1 19898 26954
subst 26951 1 19894 26955 22720
add0 8
law 26957
subst 26950 8 26946 26956 26958
mp 26947 26948 26959
+ 9882 6
= 26961 1
s 19
s 26896
= 26964 1
s 20
s 26894
= 26967 1
+ 17 9
+ 127 502
= 26970 128
refl 26969
law 26972
subst 26971 9 25441 25461 26973
= 1 26970
addS 17 8
law 26976
subst 26975 26969 26966 26977 26973
subst 26968 26969 26941 26974 26978
= 26964 208
refl 26963
law 26981
subst 26980 19 20 2475 26982
subst 26965 26966 26941 26979 26983
addS 18 1
law 26985
subst 26962 26963 26941 26984 26986
intro 26987
gen 26988
mp 26944 26960 26989
gen 26990
gen 26991
mp 24 26939 26992
intro 26993
= 25441 19839
imp 14 26995
all 26996
= 19894 2
ind 14
= 1 13028
refl 2
law 27001
subst 27000 2 1 8675 27002
subst 26395 1 2 27003 19898
mp 26998 26999 27004
s 13
= 1 19842
spec 11 1 2475
spec 10 5 27008
subst 27007 19839 27006 27009 19910
= 502 208
refl 9
law 27012
subst 27011 8 13 2475 27013
subst 25454 27006 19839 27010 27014
subst 25689 9 19839 27015 25458
intro 27016
gen 27017
mp 26997 27005 27018
gen 27019
mp 16 26994 27020
intro 27021
+ 6 208
s 25441
= 27023 27024
imp 10 27025
all 27026
+ 208 0
= 27028 19895
ind 10
+ 6 0
= 27031 1
subst 25630 1 19894 26955 25652
add0 208
law 27034
subst 27032 208 19895 27033 27035
mp 27029 27030 27036
+ 183 6
= 27038 1
s 7
s 19845
= 27041 1
s 9
s 502
= 27044 208
refl 27043
law 27046
subst 27045 9 25441 25461 27047
= 27041 208
refl 27040
law 27050
subst 27049 7 9 2475 27051
subst 27042 27043 27024 27048 27052
addS 6 1
law 27054
subst 27039 27040 27024 27053 27055
intro 27056
gen 27057
mp 27027 27037 27058
gen 27059
mp 12 27022 27060
intro 27061
+ 0 208
= 27063 208
imp 3 27064
all 27065
+ 0 0
= 27067 0
ind 3
add0 0
law 27070
mp 27068 27069 27071
+ 0 6
= 27073 1
s 2
s 13028
= 27076 208
refl 27075
law 27078
subst 27077 2 1 2475 27079
addS 0 1
law 27081
subst 27074 27075 208 27080 27082
intro 27083
gen 27084
mp 27066 27072 27085
mp 4 27062 27086"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 3
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 4
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 3
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 2
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 10
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 14
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 3
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 3 result4
    (link Peanis.Theory.pa target part4.rest 4 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 2 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 3 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 7 result12
    (link Peanis.Theory.pa target part12.rest 2 result13
    (link Peanis.Theory.pa target part13.rest 10 result14
    (link Peanis.Theory.pa target part14.rest 14 result15
    (link Peanis.Theory.pa target part15.rest 3 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ (Nat.succ n11)) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n11))) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n11))) * n10))) + (n12 + n13))) → False)) → False) → False)) → False))))))) → (((((∀ n11 : Nat, ((((Nat.succ n3) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ (Nat.succ n11)) + n14) = (n1 + (n2 * n0))) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n11))) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n11))) * n10))) + (n12 + n13))) → False)) → False) → False)) → False))))))) → (((((∀ n11 : Nat, ((((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ (n1 + (n2 * n0))) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (n1 + (n2 * n0))) * n10))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((n5 * n9) = n3) → False)) → False) → (((((∀ n9 : Nat, (((n5 * n9) = n4) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n3) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n4) → False)) → False) → ((∀ n10 : Nat, (((n9 * n10) = n5) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ (Nat.succ n11)) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n11))) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n11))) * n10))) + (n12 + n13))) → False)) → False) → False)) → False))))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ (Nat.succ n11)) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n11))) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n11))) * n10))) + (n12 + n13))) → False)) → False) → False)) → False))))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((((∀ n9 : Nat, (((n8 * n9) = n7) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n6) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → ((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False)))) → False)) → False) → False)) → False) → (n5 = n8)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ (Nat.succ n11)) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n11))) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n11))) * n10))) + (n12 + n13))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n3) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n3))))))))) → ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ (Nat.succ n11)) + n14) = (n1 + (n2 * n0)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n11))) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n11))) * n10))) + (n12 + n13))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ (n1 + (n2 * n0))) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (n1 + (n2 * n0))) * n10))) + n4))))))))) → (((∃ n9 : Nat, ((n5 * n9) = n3)) ∧ ((∃ n9 : Nat, ((n5 * n9) = n4)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n3)) → ((∃ n10 : Nat, ((n9 * n10) = n4)) → (∃ n10 : Nat, ((n9 * n10) = n5))))))) → ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ (Nat.succ n11)) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n11))) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n11))) * n10))) + (n12 + n13))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6))))))))) → ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ (Nat.succ n11)) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n11))) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n11))) * n10))) + (n12 + n13))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7))))))))) → (((∃ n9 : Nat, ((n8 * n9) = n6)) ∧ ((∃ n9 : Nat, ((n8 * n9) = n7)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n6)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (∃ n10 : Nat, ((n9 * n10) = n8))))))) → (n5 = n8)))))))))))))))) :=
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
