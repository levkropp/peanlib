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
  peanis_table% "v n1
v n0
* 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
= 2 9
imp 10 5
all 11
imp 12 5
v n4
= 2 14
imp 15 5
all 16
imp 17 5
imp 8 13
imp 18 19
all 20
v n5
= 2 22
imp 23 5
all 24
imp 25 5
imp 18 13
imp 26 27
all 28
imp 29 5
imp 8 30
imp 31 5
imp 32 5
imp 18 33
imp 34 5
= 0 1
imp 35 36
all 37
imp 21 38
imp 13 39
imp 8 40
all 41
all 42
all 43"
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
* 122 17
+ 128 1
* 107 5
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
= 7 5
imp 141 89
all 142
imp 143 89
imp 144 89
all 145
= 1 0
imp 147 89
s 1
= 5 149
imp 150 89
all 151
imp 152 89
imp 148 153
all 154
imp 99 89
s 17
+ 157 1
= 158 5
imp 159 89
all 160
imp 161 89
imp 156 162
imp 103 163
all 164
all 165
= 8 17
imp 167 89
all 168
imp 169 89
imp 170 99
imp 103 171
all 172
all 173
+ 51 1
= 175 5
imp 176 89
all 177
imp 178 89
= 25 69
imp 180 89
all 181
imp 182 89
imp 179 183
all 184
all 185
= 70 5
imp 187 89
all 188
imp 189 89
imp 148 103
imp 190 191
all 192
all 193
= 48 5
imp 195 89
all 196
imp 197 89
imp 198 147
all 199
= 59 17
imp 201 89
all 202
imp 203 89
imp 204 99
imp 190 205
all 206
all 207
= 70 122
imp 209 89
all 210
imp 211 89
= 70 107
imp 213 89
all 214
imp 215 89
v n5
= 59 217
imp 218 89
all 219
imp 220 89
= 59 122
imp 222 89
all 223
imp 224 89
= 59 107
imp 226 89
all 227
imp 228 89
imp 225 229
imp 221 230
all 231
imp 232 89
imp 216 233
imp 234 89
imp 235 89
imp 212 236
imp 237 89
imp 225 204
imp 221 239
all 240
imp 241 89
imp 229 242
imp 243 89
imp 244 89
imp 225 245
imp 246 89
imp 247 99
imp 238 248
all 249
all 250
all 251
all 252
* 107 1
= 254 217
imp 255 89
all 256
imp 257 89
= 254 122
imp 259 89
all 260
imp 261 89
v n6
= 59 263
imp 264 89
all 265
imp 266 89
imp 221 225
imp 267 268
all 269
imp 270 89
imp 262 271
imp 272 89
imp 273 89
imp 258 274
imp 275 89
imp 221 204
imp 267 277
all 278
imp 279 89
imp 225 280
imp 281 89
imp 282 89
imp 221 283
imp 284 89
= 17 1
imp 285 286
imp 276 287
= 70 263
imp 289 89
all 290
imp 291 89
= 70 217
imp 293 89
all 294
imp 295 89
v n7
= 59 297
imp 298 89
all 299
imp 300 89
imp 267 229
imp 301 302
all 303
imp 304 89
imp 296 305
imp 306 89
imp 307 89
imp 292 308
imp 309 89
imp 267 204
imp 301 311
all 312
imp 313 89
imp 221 314
imp 315 89
imp 316 89
imp 267 317
imp 318 89
imp 319 99
imp 310 320
all 321
= 70 297
imp 323 89
all 324
imp 325 89
v n8
= 59 327
imp 328 89
all 329
imp 330 89
imp 331 230
all 332
imp 333 89
imp 216 334
imp 335 89
imp 336 89
imp 326 337
imp 338 89
imp 331 239
all 340
imp 341 89
imp 229 342
imp 343 89
imp 344 89
imp 301 345
imp 346 89
imp 347 99
imp 339 348
all 349
all 350
hyp
spec 252 107 352
spec 351 17 353
spec 322 5 354
spec 288 1 355
mp 212 352 352
mp 216 352 352
mp 232 358 352
intro 359
mp 235 357 360
intro 361
mp 238 356 362
mp 247 363 352
intro 364
gen 365
intro 366
intro 367
intro 368
gen 369
gen 370
gen 371
intro 372
= 254 5
imp 374 89
all 375
imp 376 89
imp 229 286
imp 377 378
spec 207 5 352
spec 379 1 380
mp 244 352 352
intro 382
intro 383
mp 246 352 384
intro 385
dne 386
mp 241 352 352
intro 388
intro 389
mp 243 387 390
intro 391
dne 392
spec 240 5 393
intro 357
intro 395
mp 237 352 396
intro 397
dne 398
mp 212 394 399
mp 235 352 352
intro 401
intro 402
mp 237 352 403
intro 404
dne 405
intro 358
intro 407
mp 234 406 408
intro 409
dne 410
mp 216 400 411
mp 190 381 412
mp 232 352 352
intro 414
intro 415
mp 234 406 416
intro 417
dne 418
spec 231 1 419
mp 225 352 352
intro 421
intro 422
mp 246 352 423
intro 424
dne 425
mp 225 420 426
mp 229 352 352
intro 428
intro 429
mp 243 387 430
intro 431
dne 432
mp 229 427 433
mp 204 413 434
intro 435
intro 436
gen 437
gen 438
gen 439
gen 440
mp 253 373 441
intro 442
= 5 0
imp 444 89
= 8 107
imp 446 89
all 447
imp 448 89
imp 449 286
imp 116 450
spec 173 5 352
spec 451 1 452
imp 148 116
imp 377 454
spec 193 5 352
spec 455 1 456
mp 190 457 352
mp 148 458 352
mp 103 453 459
spec 193 1 352
spec 192 5 461
mp 204 462 352
mp 445 463 352
mp 170 460 464
mp 99 352 465
intro 466
= 1 5
= 1 17
refl 5
law 470
subst 469 5 0 352 471
subst 99 0 5 472 352
intro 473
= 48 17
imp 475 89
all 476
imp 477 89
spec 199 5 352
subst 229 1 0 352 352
mp 478 479 480
mp 444 474 481
refl 1
law 483
subst 468 1 5 482 484
mp 99 352 485
intro 486
mp 148 467 487
intro 488
dne 489
mp 99 352 490
intro 491
subst 468 1 0 352 484
subst 286 0 1 493 352
intro 494
spec 199 1 352
subst 204 5 0 352 352
mp 198 496 497
mp 147 495 498
mp 99 352 499
intro 500
mp 445 492 501
intro 502
dne 503
intro 504
intro 505
gen 506
gen 507
mp 208 443 508
intro 509
spec 49 1 352
* 0 5
= 1 512
refl 48
law 514
subst 513 48 5 352 515
subst 286 48 0 511 516
mp 444 352 517
intro 518
gen 519
mp 197 352 520
intro 521
dne 522
intro 523
gen 524
mp 200 510 525
intro 526
+ 130 1
= 528 17
imp 529 89
all 530
imp 531 89
= 108 130
imp 533 89
all 534
imp 535 89
= 123 128
imp 537 89
all 538
imp 539 89
= 129 5
imp 541 89
all 542
imp 543 89
= 123 5
imp 545 89
all 546
imp 547 89
imp 544 548
imp 540 549
+ 217 1
= 551 17
imp 552 89
all 553
imp 554 89
= 551 5
imp 556 89
all 557
imp 558 89
imp 103 559
imp 555 560
all 561
spec 120 17 352
spec 562 70 563
spec 550 5 564
* 122 5
= 123 566
imp 567 89
all 568
imp 569 89
imp 179 570
spec 185 17 352
spec 571 1 572
= 0 1
imp 574 89
imp 575 179
imp 97 576
spec 165 0 352
spec 577 1 578
spec 97 1 352
mp 97 579 580
refl 0
law 582
subst 147 0 1 352 583
mp 147 352 584
intro 585
mp 575 581 586
mp 179 573 587
mp 536 565 588
= 130 1
imp 590 544
spec 105 70 352
spec 591 5 592
mp 187 593 352
mp 532 589 594
intro 595
* 17 0
mul0 17
law 598
= 130 254
refl 70
law 601
subst 600 1 0 352 602
subst 590 597 0 599 603
= 1 130
subst 605 70 5 352 602
subst 286 70 0 604 606
mp 444 352 607
intro 608
mp 148 596 609
mp 112 352 610
intro 611
gen 612
mp 189 352 613
intro 614
dne 615
intro 616
intro 617
gen 618
gen 619
mp 194 527 620
intro 621
* 17 51
+ 623 1
= 624 69
imp 625 89
all 626
imp 627 89
= 25 623
imp 629 89
all 630
imp 631 89
* 107 51
= 108 633
imp 634 89
all 635
imp 636 89
+ 633 1
= 638 5
imp 639 89
all 640
imp 641 89
imp 642 116
imp 637 643
= 123 17
imp 645 89
all 646
imp 647 89
imp 103 548
imp 648 649
all 650
* 5 51
spec 120 5 352
spec 651 652 653
spec 644 59 654
= 5 652
imp 286 116
spec 105 5 352
spec 657 652 658
= 1 623
spec 53 5 352
refl 652
law 662
subst 660 652 5 661 663
mp 656 659 664
mp 632 655 665
= 25 17
imp 667 89
all 668
imp 669 89
= 108 107
imp 671 89
all 672
imp 673 89
= 638 130
imp 675 89
all 676
imp 677 89
imp 179 678
imp 674 679
= 123 122
imp 681 89
all 682
imp 683 89
= 129 566
imp 685 89
all 686
imp 687 89
imp 103 688
imp 684 689
all 690
= 551 107
imp 692 89
all 693
imp 694 89
* 217 17
+ 696 1
= 697 130
imp 698 89
all 699
imp 700 89
imp 103 701
imp 695 702
all 703
all 704
spec 139 5 352
spec 705 5 706
spec 691 51 707
spec 680 1 708
spec 92 5 352
mp 670 709 710
mp 179 711 352
mp 628 666 712
intro 713
gen 714
gen 715
mp 186 622 716
intro 717
= 158 17
imp 719 89
all 720
imp 721 89
spec 145 5 352
s 107
+ 724 1
= 725 17
imp 726 89
all 727
imp 728 89
= 725 5
imp 730 89
all 731
imp 732 89
imp 103 733
imp 729 734
s 122
+ 736 1
= 737 17
imp 738 89
all 739
imp 740 89
= 737 5
imp 742 89
all 743
imp 744 89
imp 103 745
imp 741 746
all 747
spec 120 6 352
spec 748 1 749
spec 735 5 750
imp 286 89
imp 752 733
imp 116 753
spec 165 5 352
spec 754 1 755
mp 103 756 352
mp 156 757 352
mp 162 751 758
mp 170 759 352
mp 722 723 760
intro 761
dne 762
intro 763
intro 764
gen 765
gen 766
mp 174 718 767
intro 768
spec 154 1 352
mp 148 770 352
= 737 107
imp 772 89
all 773
imp 774 89
spec 773 1 352
+ 736 5
= 777 1
+ 107 5
= 1 107
+ 122 17
= 1 781
refl 779
law 783
subst 782 779 17 352 784
refl 17
law 786
subst 780 17 779 785 787
= 777 123
subst 469 5 149 352 471
+ 1 107
+ 51 791
+ 107 149
+ 122 6
= 1 794
= 794 1
+ 107 175
+ 51 5
+ 122 798
= 799 1
+ 51 108
+ 122 5
+ 51 802
= 803 175
+ 1 122
= 123 805
spec 15 107 352
spec 806 1 807
refl 801
law 809
subst 804 108 791 808 810
+ 122 175
+ 51 123
= 812 813
+ 217 8
+ 5 551
= 815 816
all 817
spec 34 107 352
spec 818 51 819
spec 814 1 820
subst 800 801 792 811 821
= 794 123
= 6 1
+ 1 51
spec 15 1 352
spec 14 51 826
+ 5 51
= 1 828
= 828 1
+ 1 0
s 831
+ 5 0
s 833
= 834 149
add0 1
law 836
refl 832
law 838
subst 835 831 1 837 839
addS 1 0
law 841
subst 830 832 149 840 842
refl 825
law 844
subst 829 825 149 843 845
subst 824 825 175 827 846
refl 793
law 848
subst 823 149 175 847 849
subst 796 797 792 822 850
subst 795 793 792 851 849
+ 51 107
+ 853 1
+ 51 122
+ 855 5
= 856 1
+ 855 1
= 858 813
+ 798 1
+ 51 8
= 860 861
all 862
spec 23 51 352
spec 863 107 864
spec 859 1 865
subst 857 801 792 811 866
= 777 13
= 736 1
+ 107 51
spec 806 51 807
+ 122 51
= 1 872
= 872 1
+ 107 0
s 875
+ 122 0
s 877
= 878 149
add0 107
law 880
refl 876
law 882
subst 879 875 107 881 883
addS 107 0
law 885
subst 874 876 724 884 886
refl 870
law 888
subst 873 870 724 887 889
subst 869 870 853 871 890
refl 725
law 892
subst 868 724 853 891 893
subst 778 854 792 867 894
subst 778 792 793 852 895
subst 789 149 5 790 896
subst 778 779 17 788 897
mp 726 776 898
intro 899
mp 775 352 900
intro 901
gen 902
mp 152 771 903
intro 904
dne 905
mp 729 352 906
intro 907
= 107 1
= 107 108
= 1 875
+ 17 0
add0 17
law 913
refl 912
law 915
subst 911 912 17 914 916
subst 910 0 1 493 917
subst 909 25 5 352 918
mp 37 352 919
intro 920
dne 921
mp 729 352 922
intro 923
mp 148 908 924
intro 925
dne 926
mp 729 352 927
intro 928
gen 929
mp 102 352 930
intro 931
dne 932
intro 933
intro 934
gen 935
gen 936
mp 166 769 937
intro 938
= 149 0
imp 940 89
= 6 149
imp 942 89
all 943
imp 944 89
imp 941 945
imp 154 946
all 947
= 0 0
imp 949 89
= 0 149
imp 951 89
all 952
imp 953 89
imp 950 954
ind 154
mp 949 352 583
intro 957
dne 958
intro 959
mp 955 956 960
= 149 149
spec 943 1 352
refl 149
law 964
mp 962 963 965
intro 966
intro 967
intro 968
gen 969
mp 948 961 970
mp 155 939 971
intro 972
nz 1
law 974
+ 5 149
= 976 833
+ 1 6
= 978 831
= 6 0
imp 979 980
+ 1 157
= 982 13
= 157 5
imp 983 984
all 985
spec 46 149 352
spec 986 0 987
spec 981 5 988
+ 17 6
= 990 1
+ 157 5
= 992 1
= 1 912
add0 5
law 995
refl 833
law 997
subst 994 833 5 996 998
subst 993 5 833 999 352
+ 51 13
= 1 992
+ 51 17
+ 1003 5
= 1004 1
+ 51 18
= 1006 175
= 25 42
spec 15 5 352
spec 1008 1 1009
refl 861
law 1011
subst 1007 8 13 1010 1012
+ 1003 1
+ 51 25
= 1014 1015
spec 863 5 864
spec 1016 1 1017
subst 1005 861 1001 1013 1018
= 992 13
= 157 1
spec 1008 51 1009
+ 17 51
= 1 1023
= 1023 1
s 912
= 1026 149
refl 834
law 1028
subst 1027 833 5 996 1029
addS 5 0
law 1031
subst 1025 834 6 1030 1032
refl 828
law 1034
subst 1024 828 6 1033 1035
subst 1021 828 798 1022 1036
refl 7
law 1038
subst 1020 6 798 1037 1039
subst 993 860 1001 1019 1040
subst 1002 7 1001 1041 1039
+ 5 175
+ 17 798
= 1044 1
+ 17 175
= 1046 1015
+ 107 8
+ 5 108
= 1048 1049
all 1050
spec 34 5 352
spec 1051 51 1052
spec 1047 1 1053
subst 1045 861 1001 1013 1054
= 990 25
refl 976
law 1057
subst 1056 149 175 847 1058
subst 991 1043 1001 1055 1059
subst 991 1001 7 1042 1060
subst 991 7 833 1000 1061
mp 977 989 1062
mp 940 975 1063
mp 89 352 1064
intro 1065
gen 1066
mp 143 352 1067
intro 1068
dne 1069
intro 1070
gen 1071
mp 146 973 1072
intro 1073
* 217 107
+ 1075 1
= 1076 128
imp 1077 89
all 1078
imp 1079 89
* 263 122
+ 1081 1
= 1082 1075
imp 1083 89
all 1084
imp 1085 89
* 5 107
* 122 1
+ 1087 1088
+ 1075 1089
= 1090 128
spec 1084 1089 352
* 17 122
+ 1093 64
+ 1081 1094
* 1 107
= 1095 1096
+ 217 5
= 1 217
+ 263 17
= 1 1100
refl 1098
law 1102
subst 1101 1098 122 352 1103
refl 122
law 1105
subst 1099 122 1098 1104 1106
* 1100 5
+ 1093 1108
+ 1081 1109
* 1100 1
= 1110 1111
= 1 802
refl 108
law 1114
subst 1113 108 17 352 1115
subst 780 17 108 1116 787
= 1110 1
* 1 217
* 107 217
+ 1087 1120
+ 1119 1121
+ 64 1122
* 1098 108
* 1100 802
= 1 1125
= 1125 1
+ 5 217
* 1128 791
+ 17 263
+ 5 122
* 1130 1131
= 1132 1
+ 64 1087
+ 1119 1120
+ 1134 1135
* 5 17
+ 1137 1093
* 5 263
* 122 263
+ 1139 1140
+ 1138 1141
= 1142 1
+ 1087 1135
+ 64 1144
+ 1093 1141
+ 1137 1146
+ 1137 1
= 1147 1148
+ 1139 1
+ 1093 1150
+ 1093 1
+ 1139 1152
= 1151 1153
+ 1120 8
+ 1120 1
+ 5 1156
= 1155 1157
all 1158
spec 34 1087 352
spec 1159 1119 1160
spec 1154 1120 1161
refl 1145
law 1163
subst 1149 1144 1122 1162 1164
+ 1138 1
+ 1137 1152
= 1166 1167
* 17 107
+ 1169 5
+ 1170 1
+ 1169 8
= 1171 1172
all 1173
spec 23 64 352
spec 1174 1087 1175
spec 1168 1135 1176
subst 1143 1145 1123 1165 1177
* 5 791
* 217 791
+ 1179 1180
* 17 1131
* 263 1131
+ 1182 1183
= 1184 1
+ 1134 1180
+ 1138 1183
= 1187 1166
= 1183 1
* 217 1
+ 1190 1075
* 263 5
+ 1192 1081
= 1193 1
+ 1119 1075
+ 1139 1081
= 1196 1150
* 263 1
* 1 263
= 1198 1199
spec 66 217 352
spec 1200 107 1201
refl 1195
law 1203
subst 1197 1075 1120 1202 1204
+ 1 1081
= 1193 1206
spec 1200 1 1201
refl 1191
law 1209
subst 1207 1190 1119 1208 1210
subst 1194 1195 1135 1205 1211
* 263 8
+ 1192 1198
= 1213 1214
* 297 8
* 297 5
* 297 1
+ 1217 1218
= 1216 1219
all 1220
spec 74 217 352
spec 1221 1 1222
spec 1215 107 1223
subst 1189 1191 1135 1212 1224
refl 1186
law 1226
subst 1188 1180 1135 1225 1227
+ 1 1183
= 1184 1229
= 1182 1
+ 59 1087
+ 69 1093
+ 1 1093
= 1233 1234
* 1 17
= 70 1236
spec 66 5 352
spec 1237 1 1238
refl 1232
law 1240
subst 1235 59 64 1239 1241
* 107 8
+ 130 254
= 1243 1244
all 1245
spec 74 5 352
spec 1246 1 1247
spec 72 107 1248
subst 1231 1232 1134 1242 1249
refl 1181
law 1251
subst 1230 1179 1134 1250 1252
subst 1185 1186 1136 1228 1253
* 1130 1
+ 70 1198
= 1255 1256
* 779 1
+ 254 59
= 1258 1259
all 1260
spec 80 5 352
spec 1261 217 1262
spec 1257 791 1263
subst 1133 1181 1136 1254 1264
subst 1133 1136 1123 1178 1265
* 1128 108
* 1130 802
= 1268 1255
refl 1267
law 1270
subst 1269 108 791 808 1271
* 1 802
= 1125 1273
+ 263 1
+ 1 263
= 1275 1276
spec 15 217 352
spec 1277 5 1278
refl 1124
law 1280
subst 1274 1098 1128 1279 1281
subst 1127 1267 1129 1272 1282
subst 1127 1129 1123 1266 1283
subst 1126 1124 1123 1284 1281
+ 1119 1087
+ 64 1286
+ 1120 1287
+ 1139 1093
+ 1137 1289
+ 1140 1290
= 1291 1
+ 1120 1286
+ 64 1293
+ 1140 1289
+ 1137 1295
= 1296 1148
= 1295 1
+ 1120 1087
+ 1119 1299
+ 1140 1093
+ 1139 1301
= 1302 1150
+ 1140 1
+ 1 1140
= 1304 1305
spec 15 1120 352
spec 1306 1087 1307
refl 1300
law 1309
subst 1303 1299 1121 1308 1310
+ 1140 1150
+ 1139 1304
= 1312 1313
* 217 297
+ 1315 8
+ 1315 1
+ 5 1317
= 1316 1318
all 1319
spec 34 1120 352
spec 1320 1119 1321
spec 1314 1087 1322
subst 1298 1300 1122 1311 1323
refl 1294
law 1325
subst 1297 1293 1122 1324 1326
+ 1140 1148
+ 1137 1304
= 1328 1329
spec 1320 64 1321
spec 1330 1286 1331
subst 1292 1294 1123 1327 1332
* 1098 1
+ 1087 1334
+ 1120 1335
+ 1140 1109
= 1337 1304
= 1109 1
+ 64 1119
+ 1087 1340
+ 1137 1139
+ 1093 1342
= 1343 1
+ 1087 1119
+ 64 1345
+ 1093 1139
+ 1137 1347
= 1348 1148
= 1152 1234
spec 15 1087 352
spec 1350 1119 1351
refl 1346
law 1353
subst 1349 1345 1286 1352 1354
+ 1093 1148
= 1356 1167
spec 1159 64 1160
spec 1357 1119 1358
subst 1344 1346 1287 1355 1359
= 1109 1152
= 1108 1
* 1128 1
* 1130 5
= 1364 1
+ 59 1190
+ 69 1192
= 1367 1
+ 64 1190
+ 1137 1192
= 1370 1148
refl 1369
law 1372
subst 1371 1190 1119 1208 1373
+ 1 1192
= 1367 1375
refl 1366
law 1377
subst 1376 59 64 1239 1378
subst 1368 1369 1340 1374 1379
spec 1257 1 1263
subst 1365 1366 1340 1380 1381
= 1108 64
refl 1334
law 1384
subst 1383 1098 1128 1279 1385
subst 1362 1363 1340 1382 1386
refl 1335
law 1388
subst 1361 1334 1340 1387 1389
subst 1339 1341 1287 1360 1390
refl 1336
law 1392
subst 1338 1335 1287 1391 1393
+ 1 1109
= 1110 1395
+ 1075 1335
refl 1397
law 1398
subst 1396 1075 1120 1202 1399
subst 1118 1336 1288 1394 1400
subst 1118 1288 1123 1333 1401
subst 1118 1123 1124 1285 1402
subst 1112 108 17 1117 1403
subst 1097 1098 122 1107 1404
mp 1091 1092 1405
intro 1406
mp 1086 352 1407
intro 1408
gen 1409
mp 111 352 1410
intro 1411
dne 1412
mp 1080 352 1413
intro 1414
gen 1415
mp 126 352 1416
intro 1417
dne 1418
intro 1419
intro 1420
gen 1421
gen 1422
gen 1423
gen 1424
mp 140 1074 1425
intro 1426
+ 122 8
= 1428 17
spec 693 8 352
+ 217 18
= 1431 1
= 1431 13
= 1 122
+ 217 17
= 1 1435
refl 802
law 1437
subst 1436 802 107 352 1438
refl 107
law 1440
subst 1434 107 802 1439 1441
+ 1 1131
+ 802 1
+ 1435 5
= 1 1445
= 1445 1
+ 1131 1
+ 17 217
+ 1449 5
= 1450 1
+ 5 805
spec 1051 1 1052
spec 32 122 1453
+ 5 123
+ 17 1098
= 1456 25
+ 1 217
= 551 1458
spec 15 122 352
spec 1459 1 1460
refl 1455
law 1462
subst 1457 123 805 1461 1463
+ 1449 1
+ 17 551
= 1465 1466
+ 779 1
= 1468 1048
all 1469
spec 23 5 352
spec 1470 122 1471
spec 1467 1 1472
subst 1451 1455 1452 1464 1473
subst 1451 1452 1443 1454 1474
= 1445 13
spec 1459 5 1460
refl 1444
law 1478
subst 1476 802 1131 1477 1479
subst 1447 1448 1443 1475 1480
subst 1446 1444 1443 1481 1479
+ 122 13
+ 5 17
+ 217 1484
= 1485 1
+ 1 802
+ 5 1435
= 1488 8
refl 1487
law 1490
subst 1489 802 1131 1477 1491
+ 263 8
+ 5 1275
= 1493 1494
all 1495
spec 34 122 352
spec 1496 1 1497
spec 817 5 1498
subst 1486 1487 1443 1492 1499
= 1431 551
refl 1428
law 1502
subst 1501 8 13 1010 1503
subst 1432 1483 1443 1500 1504
subst 1432 1443 1444 1482 1505
subst 1433 802 107 1442 1506
subst 1432 108 17 1117 1507
mp 1429 1430 1508
intro 1509
mp 695 352 1510
intro 1511
gen 1512
mp 111 352 1513
intro 1514
dne 1515
mp 648 352 1516
intro 1517
gen 1518
mp 111 352 1519
intro 1520
dne 1521
intro 1522
intro 1523
gen 1524
gen 1525
gen 1526
mp 121 1427 1527
intro 1528
= 833 1
spec 101 0 352
= 912 1
subst 1532 5 1 352 996
mp 1530 1531 1533
intro 1534
intro 1535
gen 1536
gen 1537
mp 106 1529 1538
intro 1539
spec 95 1 352
spec 3 1 352
mp 3 1541 1542
intro 1543
gen 1544
mp 98 1540 1545
intro 1546
= 831 1
spec 90 0 352
mp 1548 1549 837
intro 1550
gen 1551
mp 93 1547 1552
intro 1553
* 69 149
* 5 149
* 17 1556
= 1555 1557
imp 84 1558
all 1559
* 59 0
* 1 0
* 5 1562
= 1561 1563
ind 84
* 69 0
= 1566 1
* 5 0
= 597 70
= 1 1568
mul0 1
law 1571
refl 1562
law 1573
subst 1570 1562 0 1572 1574
refl 1568
law 1576
subst 1569 0 1562 1575 1577
= 1 597
mul0 5
law 1580
subst 1579 1568 0 1581 1577
subst 574 1568 1563 1578 1582
mul0 59
law 1584
subst 1567 0 1563 1583 1585
mp 1564 1565 1586
* 107 17
* 1588 6
= 1589 1
+ 82 69
* 1588 5
+ 1592 1588
= 1593 1
+ 83 69
* 107 69
+ 1596 1588
= 1597 1
+ 59 5
* 17 1599
+ 69 17
* 107 1601
= 1602 254
* 17 6
= 1 1604
mulS 5 1
law 1606
refl 1556
law 1608
subst 1605 1556 1599 1607 1609
refl 1600
law 1611
subst 1603 1599 1556 1610 1612
= 1 1602
+ 69 1
* 107 1615
+ 1596 254
= 1616 1617
* 122 8
+ 566 1088
= 1619 1620
all 1621
spec 74 17 352
spec 1622 59 1623
spec 1618 5 1624
subst 1614 1600 1595 1625 1612
subst 1598 1600 1557 1613 1626
+ 1 1588
= 1593 1628
refl 1591
law 1630
subst 1629 82 83 352 1631
subst 1594 1595 1557 1627 1632
mulS 69 1
law 1634
subst 1590 1591 1557 1633 1635
intro 1636
gen 1637
mp 1560 1587 1638
gen 1639
gen 1640
mp 87 1554 1641
intro 1642
+ 107 17
* 1644 5
= 1645 1
* 1 18
* 5 1644
= 1648 1
+ 1236 64
+ 1087 1137
= 1651 1
+ 70 64
+ 130 1137
= 1654 528
spec 66 1 352
spec 65 5 1656
refl 1653
law 1658
subst 1655 64 59 1657 1659
+ 1 1137
= 1651 1661
spec 65 17 1656
refl 1650
law 1664
subst 1662 1236 70 1663 1665
subst 1652 1653 77 1660 1666
* 5 108
+ 1087 59
= 1668 1669
spec 74 1 352
spec 73 17 1671
spec 1670 5 1672
subst 1649 1650 77 1667 1673
* 1644 1
* 1 1644
= 1675 1676
spec 66 18 352
spec 1677 1 1678
subst 1646 1647 77 1674 1679
gen 1680
gen 1681
gen 1682
mp 81 1643 1683
intro 1684
* 17 976
* 17 149
+ 69 1687
= 1686 1688
imp 72 1689
all 1690
* 5 831
+ 59 1568
= 1692 1693
ind 72
* 17 833
= 1696 1
= 69 1
+ 59 0
+ 69 0
= 1700 1615
refl 1699
law 1702
subst 1701 0 1568 1582 1703
= 1 1700
add0 59
law 1706
subst 1705 1699 59 1707 1703
subst 1698 1699 1693 1704 1708
= 1696 70
refl 1692
law 1711
subst 1710 831 1 837 1712
subst 1697 59 1693 1709 1713
mp 1694 1695 1714
* 107 990
= 1716 1
* 17 9
s 18
* 107 1719
= 1720 1
+ 68 17
* 107 18
+ 1723 107
= 1724 1
+ 71 17
+ 1588 130
+ 1727 107
= 1728 1
+ 70 17
+ 69 1730
+ 130 107
+ 1588 1732
+ 1588 1
= 1733 1734
* 107 6
= 1 1736
mulS 17 1
law 1738
refl 1687
law 1740
subst 1737 1687 1730 1739 1741
refl 1731
law 1743
subst 1735 1730 1687 1742 1744
+ 1727 1
+ 1588 528
= 1746 1747
* 122 107
+ 1749 5
+ 1750 1
+ 1749 8
= 1751 1752
all 1753
spec 23 69 352
spec 1754 70 1755
spec 1748 17 1756
subst 1729 1731 1688 1745 1757
= 1724 791
refl 1722
law 1760
subst 1759 68 71 352 1761
subst 1725 1726 1688 1758 1762
mulS 17 8
law 1764
subst 1721 1722 1688 1763 1765
= 1716 254
addS 5 1
law 1768
refl 1686
law 1770
subst 1767 976 9 1769 1771
subst 1717 1718 1688 1766 1772
intro 1773
gen 1774
mp 1691 1715 1775
gen 1776
gen 1777
mp 75 1685 1778
intro 1779
* 149 5
= 1556 1781
imp 65 1782
all 1783
= 1562 48
ind 65
= 1568 1
subst 513 48 0 511 515
subst 1787 0 48 1788 1572
mp 1785 1786 1789
= 1604 1
= 1601 1
+ 64 5
* 6 17
= 1 1794
spec 62 1 352
spec 61 5 1796
refl 1781
law 1798
subst 1795 1781 1793 1797 1799
= 1601 42
refl 1599
law 1802
subst 1801 59 64 352 1803
subst 1792 1793 1781 1800 1804
subst 1791 1599 1781 1805 1607
intro 1806
gen 1807
mp 1784 1790 1808
gen 1809
mp 67 1780 1810
intro 1811
* 6 149
+ 1556 149
= 1813 1814
imp 61 1815
all 1816
* 149 0
+ 1562 0
= 1818 1819
ind 61
* 6 0
= 1822 1
+ 1568 0
= 1 1824
add0 1562
law 1826
refl 1819
law 1828
subst 1825 1819 1562 1827 1829
subst 574 1562 1819 1830 1575
mul0 149
law 1832
subst 1823 0 1819 1831 1833
mp 1820 1821 1834
* 157 6
= 1836 1
+ 58 6
* 157 5
+ 1839 157
= 1840 1
+ 60 6
+ 69 5
+ 1843 157
= 1844 1
+ 60 5
s 1846
+ 1843 17
s 1848
= 1849 1
+ 1599 1
s 1851
+ 1601 5
s 1853
= 1854 1
+ 1599 149
+ 1601 6
= 1857 978
refl 1856
law 1859
subst 1858 1599 1556 1610 1860
= 1 1857
addS 1599 1
law 1863
subst 1862 1856 1852 1864 1860
subst 1855 1856 1814 1861 1865
= 1849 149
+ 1843 1
+ 1615 5
= 1868 1869
+ 1588 5
+ 1871 1
+ 1734 5
= 1872 1873
all 1874
spec 29 59 352
spec 1875 1 1876
spec 1870 5 1877
refl 1847
law 1879
subst 1867 1846 1851 1878 1880
subst 1850 1852 1814 1866 1881
addS 60 5
law 1883
subst 1845 1847 1814 1882 1884
= 1840 982
refl 1838
law 1887
subst 1886 58 60 352 1888
subst 1841 1842 1814 1885 1889
mulS 6 1
law 1891
subst 1837 1838 1814 1890 1892
intro 1893
gen 1894
mp 1817 1835 1895
gen 1896
mp 63 1812 1897
intro 1898
* 51 149
= 1900 149
imp 56 1901
all 1902
* 51 0
= 1904 0
ind 56
mul0 51
law 1907
mp 1905 1906 1908
* 51 6
= 1910 1
+ 55 51
* 51 5
+ 1913 51
= 1914 1
+ 55 0
s 1916
+ 1913 0
s 1918
= 1919 1
s 55
s 1913
= 1922 149
refl 1921
law 1924
subst 1923 55 1 352 1925
= 1919 149
add0 55
law 1928
refl 1917
law 1930
subst 1927 1916 55 1929 1931
subst 1920 1921 149 1926 1932
addS 55 0
law 1934
subst 1915 1917 149 1933 1935
mulS 51 1
law 1937
subst 1911 1912 149 1936 1938
intro 1939
gen 1940
mp 1903 1909 1941
mp 57 1899 1942
intro 1943
= 652 1
+ 1562 1
+ 1568 5
= 1947 1
= 1947 13
refl 1946
law 1950
subst 1949 1562 0 1572 1951
subst 1948 2 1 1542 1952
mulS 1 0
law 1954
subst 1945 1946 1 1953 1955
gen 1956
mp 54 1944 1957
intro 1958
* 0 149
= 1960 0
imp 49 1961
all 1962
* 0 0
= 1964 0
ind 49
mul0 0
law 1967
mp 1965 1966 1968
* 0 6
= 1970 1
+ 48 0
+ 512 0
= 1973 1
add0 48
law 1975
subst 1974 48 0 352 1976
mulS 0 1
law 1978
subst 1971 1972 0 1977 1979
intro 1980
gen 1981
mp 1963 1969 1982
mp 50 1959 1983
intro 1984
= 108 25
= 107 17
imp 1986 1987
= 123 8
= 122 5
imp 1989 1990
all 1991
spec 40 17 352
spec 1992 5 1993
spec 1988 1 1994
= 779 1
+ 5 107
= 1997 1
spec 14 5 826
subst 1998 13 8 1999 352
= 108 791
spec 15 17 352
spec 2001 1 2002
subst 1996 42 8 2000 2003
mp 36 1995 2004
intro 2005
gen 2006
gen 2007
gen 2008
mp 47 1985 2009
intro 2010
+ 17 149
= 2012 976
imp 2013 37
imp 38 2014
all 2015
= 833 831
imp 2017 99
ind 38
subst 1532 831 1 837 352
subst 286 833 1 2020 999
intro 2021
mp 2018 2019 2022
s 25
= 2024 9
inj 25 8
law 2026
s 779
= 2028 1
+ 107 6
= 2030 1
subst 2031 976 9 1769 352
= 1 2030
addS 17 1
law 2034
refl 2012
law 2036
subst 2033 2012 2024 2035 2037
subst 2029 2012 9 2032 2038
mp 2025 2027 2039
mp 36 352 2040
intro 2041
intro 2042
gen 2043
mp 2016 2023 2044
gen 2045
gen 2046
mp 41 2011 2047
intro 2048
+ 107 18
= 2050 1
+ 1644 5
= 2052 1
+ 1484 1
+ 17 107
+ 2055 1
+ 17 108
= 2056 2057
spec 1470 17 1471
spec 2058 1 2059
= 2052 13
spec 2001 5 2002
refl 19
law 2063
subst 2061 18 1484 2062 2064
subst 2053 2054 31 2060 2065
= 1 2052
+ 1644 1
+ 107 25
= 2068 2069
= 1444 1428
all 2071
spec 23 17 352
spec 2072 5 2073
spec 2070 1 2074
subst 2067 19 20 2075 2064
subst 2051 19 31 2066 2076
gen 2077
gen 2078
gen 2079
mp 35 2049 2080
intro 2081
+ 17 13
+ 779 17
= 1 2084
spec 2072 1 2073
spec 1469 5 2086
refl 26
law 2088
subst 2085 26 2083 2087 2089
= 2050 108
refl 20
law 2092
subst 2091 8 13 1010 2093
subst 2051 2083 26 2090 2094
subst 2053 20 26 2095 2075
gen 2096
gen 2097
gen 2098
mp 30 2082 2099
intro 2100
+ 18 149
+ 17 976
= 2102 2103
imp 21 2104
all 2105
+ 8 0
+ 5 831
= 2107 2108
ind 21
+ 18 0
= 2111 1
= 18 25
= 1 833
refl 831
law 2115
subst 2114 831 1 837 2116
refl 8
law 2118
subst 2113 1 831 2117 2119
add0 8
law 2121
subst 2112 8 2108 2120 2122
mp 2109 2110 2123
+ 1644 6
= 2125 1
s 19
s 2052
= 2128 1
s 20
s 2050
= 2131 1
+ 17 9
+ 107 1719
= 2134 108
= 1 990
subst 2136 976 9 1769 1058
refl 2133
law 2138
subst 2135 9 976 2137 2139
= 1 2134
addS 17 8
law 2142
subst 2141 2133 2130 2143 2139
subst 2132 2133 2103 2140 2144
= 2128 149
refl 2127
law 2147
subst 2146 19 20 352 2148
subst 2129 2130 2103 2145 2149
addS 18 1
law 2151
subst 2126 2127 2103 2150 2152
intro 2153
gen 2154
mp 2106 2124 2155
gen 2156
gen 2157
mp 24 2101 2158
intro 2159
+ 149 5
= 976 2161
imp 14 2162
all 2163
= 831 2
ind 14
+ 0 5
= 1 2167
refl 2
law 2169
subst 2168 2 1 1542 2170
subst 1530 1 2 2171 837
mp 2165 2166 2172
= 1719 1
s 13
+ 6 17
= 1 2176
spec 11 1 352
spec 10 5 2178
refl 2161
law 2180
subst 2177 2161 2175 2179 2181
= 1719 149
refl 9
law 2184
subst 2183 8 13 352 2185
subst 2174 2175 2161 2182 2186
subst 991 9 2161 2187 1769
intro 2188
gen 2189
mp 2164 2173 2190
gen 2191
mp 16 2160 2192
intro 2193
+ 6 149
s 976
= 2195 2196
imp 10 2197
all 2198
+ 149 0
= 2200 832
ind 10
+ 6 0
= 2203 1
subst 942 1 831 2117 965
add0 149
law 2206
subst 2204 149 832 2205 2207
mp 2201 2202 2208
+ 157 6
= 2210 1
s 7
s 992
= 2213 1
s 9
s 1719
= 2216 149
refl 2215
law 2218
subst 2217 9 976 2137 2219
= 2213 149
refl 2212
law 2222
subst 2221 7 9 352 2223
subst 2214 2215 2196 2220 2224
addS 6 1
law 2226
subst 2211 2212 2196 2225 2227
intro 2228
gen 2229
mp 2199 2209 2230
gen 2231
mp 12 2194 2232
intro 2233
+ 0 149
= 2235 149
imp 3 2236
all 2237
+ 0 0
= 2239 0
ind 3
add0 0
law 2242
mp 2240 2241 2243
+ 0 6
= 2245 1
s 2
s 2167
= 2248 149
refl 2247
law 2250
subst 2249 2 1 352 2251
addS 0 1
law 2253
subst 2246 2247 149 2252 2254
intro 2255
gen 2256
mp 2238 2244 2257
mp 4 2234 2258"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → (∀ n3 : Nat, (((((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)))) → False)) → False) → False)) → False) → (n2 = n3))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (∃ n4 : Nat, ((n3 * n4) = n2))))) → (∀ n3 : Nat, (((∃ n4 : Nat, ((n3 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (∃ n5 : Nat, ((n4 * n5) = n3))))))) → (n2 = n3))))))))) :=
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
