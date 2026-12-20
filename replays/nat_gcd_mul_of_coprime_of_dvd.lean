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
v n4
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
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
* 9 1
= 20 0
imp 21 5
all 22
imp 23 5
v n3
* 3 25
= 2 26
imp 27 5
all 28
imp 29 5
v n5
* 31 3
= 2 32
imp 33 5
all 34
imp 35 5
= 2 25
imp 37 5
all 38
imp 39 5
imp 40 13
imp 36 41
all 42
imp 43 5
imp 13 44
imp 45 5
imp 46 5
imp 30 47
imp 48 5
= 1 9
imp 49 50
all 51
imp 24 52
imp 19 53
all 54
all 55
all 56"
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
+ 51 1
= 241 5
imp 242 89
all 243
imp 244 89
= 25 69
imp 246 89
all 247
imp 248 89
imp 245 249
all 250
all 251
= 70 5
imp 253 89
all 254
imp 255 89
imp 202 118
imp 256 257
all 258
all 259
= 48 5
imp 261 89
all 262
imp 263 89
imp 264 201
all 265
= 59 17
imp 267 89
all 268
imp 269 89
imp 270 114
imp 256 271
all 272
all 273
= 70 137
imp 275 89
all 276
imp 277 89
= 70 122
imp 279 89
all 280
imp 281 89
v n5
= 59 283
imp 284 89
all 285
imp 286 89
= 59 137
imp 288 89
all 289
imp 290 89
= 59 122
imp 292 89
all 293
imp 294 89
imp 291 295
imp 287 296
all 297
imp 298 89
imp 282 299
imp 300 89
imp 301 89
imp 278 302
imp 303 89
imp 291 270
imp 287 305
all 306
imp 307 89
imp 295 308
imp 309 89
imp 310 89
imp 291 311
imp 312 89
imp 313 114
imp 304 314
all 315
all 316
all 317
all 318
imp 226 89
all 320
imp 321 89
imp 322 201
all 323
imp 270 270
imp 102 325
all 326
imp 327 89
imp 92 328
imp 329 89
imp 330 89
imp 102 331
imp 332 89
all 333
imp 245 207
all 335
= 241 6
imp 337 89
all 338
imp 339 89
all 340
s 122
= 7 342
imp 343 89
all 344
imp 345 89
* 342 1
+ 347 5
= 348 17
imp 349 89
all 350
imp 351 89
imp 352 89
imp 346 353
imp 354 89
imp 355 89
all 356
imp 357 89
all 358
all 359
= 7 122
imp 361 89
all 362
imp 363 89
+ 69 1
= 365 122
imp 366 89
imp 364 367
imp 368 89
imp 369 89
all 370
imp 371 89
imp 372 89
all 373
imp 374 89
imp 245 375
all 376
all 377
= 17 0
= 1 122
imp 379 380
= 241 122
imp 382 89
all 383
imp 384 89
* 122 1
+ 386 5
= 387 137
imp 388 89
all 389
imp 390 89
imp 391 89
imp 364 392
imp 393 89
imp 385 394
imp 395 89
imp 381 396
imp 397 89
imp 369 398
all 399
all 400
all 401
all 402
= 5 0
= 1 17
imp 404 405
= 241 17
imp 407 89
all 408
imp 409 89
= 7 17
imp 411 89
all 412
imp 413 89
+ 70 5
= 415 122
imp 416 89
all 417
imp 418 89
imp 419 89
imp 414 420
imp 421 89
imp 410 422
imp 423 89
imp 406 424
imp 425 89
imp 426 89
all 427
imp 428 89
all 429
all 430
imp 183 118
all 432
all 433
imp 295 270
imp 291 435
all 436
imp 437 89
imp 270 438
imp 439 89
imp 440 89
imp 295 441
imp 442 89
imp 295 305
all 444
imp 445 89
imp 295 446
imp 447 89
imp 448 89
imp 270 449
imp 450 89
imp 443 451
all 452
all 453
all 454
= 386 17
imp 456 89
all 457
imp 458 89
= 386 18
imp 460 89
all 461
imp 462 89
= 386 5
imp 464 89
all 465
imp 466 89
imp 463 467
imp 459 468
all 469
all 470
all 471
imp 463 459
imp 467 473
all 474
all 475
all 476
+ 17 158
+ 0 386
= 478 479
imp 480 89
all 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 486 256
all 487
all 488
* 283 5
+ 137 490
* 283 1
+ 122 492
= 491 493
imp 494 89
all 495
imp 496 89
imp 497 89
all 498
imp 499 89
+ 122 490
+ 17 492
= 501 502
imp 503 89
all 504
imp 505 89
imp 506 89
all 507
imp 508 89
= 491 502
imp 510 89
all 511
imp 512 89
imp 513 89
all 514
imp 515 89
imp 509 516
imp 500 517
all 518
all 519
all 520
all 521
* 137 5
+ 122 523
* 137 1
+ 17 525
= 524 526
imp 527 89
all 528
imp 529 89
imp 530 89
all 531
imp 532 89
+ 17 523
+ 122 525
= 534 535
imp 536 89
all 537
imp 538 89
imp 539 89
all 540
imp 541 89
imp 533 542
all 543
all 544
all 545
= 525 122
imp 547 89
all 548
imp 549 89
imp 533 509
imp 550 551
all 552
all 553
all 554
all 555
imp 256 486
all 557
all 558
imp 287 270
imp 291 560
all 561
imp 562 89
imp 291 563
imp 564 89
imp 565 89
imp 295 566
imp 567 89
imp 295 560
all 569
imp 570 89
imp 291 571
imp 572 89
imp 573 89
imp 270 574
imp 575 89
imp 568 576
imp 500 577
all 578
all 579
all 580
all 581
imp 379 404
= 7 137
imp 584 89
all 585
imp 586 89
* 122 17
+ 588 1
= 589 137
imp 590 89
imp 587 591
imp 592 89
imp 593 89
all 594
imp 595 89
imp 385 596
imp 597 89
imp 583 598
imp 599 89
imp 369 600
all 601
all 602
all 603
all 604
imp 404 201
imp 410 372
imp 607 89
imp 606 608
imp 609 89
imp 610 89
all 611
imp 612 89
all 613
all 614
imp 210 414
all 616
all 617
s 137
+ 619 1
s 283
= 620 621
imp 622 89
all 623
imp 624 89
* 619 5
+ 626 122
= 627 283
* 619 1
+ 629 17
= 630 283
imp 631 214
imp 628 632
imp 625 633
all 634
all 635
all 636
all 637
all 638
all 639
+ 342 1
= 641 283
imp 642 89
all 643
imp 644 89
* 137 122
+ 646 17
= 647 283
imp 648 89
imp 645 649
imp 650 89
= 7 283
imp 652 89
all 653
imp 654 89
+ 523 1
= 656 283
imp 657 89
imp 655 658
imp 659 89
= 122 5
= 17 1
imp 662 89
imp 661 663
imp 664 89
imp 660 665
imp 651 666
all 667
all 668
all 669
all 670
all 671
all 672
imp 398 369
imp 600 674
imp 385 675
all 676
all 677
all 678
all 679
imp 398 366
imp 600 681
all 682
all 683
all 684
all 685
+ 137 386
= 478 687
imp 688 89
all 689
imp 690 89
imp 691 89
all 692
imp 693 89
imp 426 694
all 695
all 696
all 697
= 122 0
= 5 17
imp 699 700
= 241 137
imp 702 89
all 703
imp 704 89
= 179 137
imp 706 89
all 707
imp 708 89
+ 525 17
= 710 122
imp 711 89
all 712
imp 713 89
imp 714 89
imp 709 715
imp 716 89
imp 705 717
imp 718 89
imp 701 719
imp 720 89
imp 576 313
imp 721 722
all 723
all 724
all 725
all 726
= 25 122
imp 728 89
all 729
imp 730 89
imp 443 89
all 732
imp 733 89
imp 731 734
all 735
all 736
all 737
all 734
all 739
imp 256 467
imp 459 741
all 742
all 743
all 744
* 588 1
= 746 158
imp 747 89
all 748
imp 749 89
imp 256 750
all 751
all 752
all 753
imp 379 89
imp 750 256
imp 755 756
all 757
all 758
all 759
= 386 283
imp 761 89
all 762
imp 763 89
= 386 137
imp 765 89
all 766
imp 767 89
v n6
= 59 769
imp 770 89
all 771
imp 772 89
imp 287 291
imp 773 774
all 775
imp 776 89
imp 768 777
imp 778 89
imp 779 89
imp 764 780
imp 781 89
* 17 283
= 59 783
imp 784 89
all 785
imp 786 89
* 17 137
= 59 788
imp 789 89
all 790
imp 791 89
* 17 122
= 59 793
imp 794 89
all 795
imp 796 89
imp 792 797
imp 787 798
imp 782 799
all 800
all 801
all 802
all 803
all 804
imp 114 256
all 806
all 807
= 1 51
imp 270 809
imp 295 810
all 811
= 55 17
imp 813 89
all 814
imp 815 89
= 59 51
imp 817 89
all 818
imp 819 89
imp 270 820
imp 295 821
all 822
imp 823 89
imp 97 824
imp 825 89
imp 826 89
imp 816 827
imp 828 89
imp 812 829
all 830
all 831
= 386 69
imp 833 89
all 834
imp 835 89
imp 459 836
all 837
all 838
all 839
imp 295 809
imp 270 841
all 842
= 59 588
imp 844 89
all 845
imp 846 89
imp 847 295
imp 295 847
imp 849 89
imp 848 850
imp 851 89
imp 843 852
all 853
all 854
all 855
imp 291 810
all 857
imp 812 858
imp 459 859
all 860
all 861
all 862
imp 812 843
all 864
all 865
= 386 646
imp 867 89
all 868
imp 869 89
* 283 137
= 59 871
imp 872 89
all 873
imp 874 89
imp 295 291
imp 875 876
all 877
imp 878 89
imp 459 879
imp 880 89
imp 881 89
imp 870 882
imp 883 89
= 59 646
imp 885 89
all 886
imp 887 89
imp 875 435
all 889
imp 890 89
imp 270 891
imp 892 89
imp 893 89
imp 888 894
imp 895 89
= 70 871
imp 897 89
all 898
imp 899 89
* 769 283
= 59 901
imp 902 89
all 903
imp 904 89
imp 905 296
all 906
imp 907 89
imp 282 908
imp 909 89
imp 910 89
imp 900 911
imp 912 89
imp 905 305
all 914
imp 915 89
imp 295 916
imp 917 89
imp 918 89
imp 875 919
imp 920 89
imp 921 114
imp 913 922
= 70 901
imp 924 89
all 925
imp 926 89
v n7
* 928 769
= 59 929
imp 930 89
all 931
imp 932 89
imp 287 295
imp 933 934
all 935
imp 936 89
imp 278 937
imp 938 89
imp 939 89
imp 927 940
imp 941 89
imp 933 560
all 943
imp 944 89
imp 291 945
imp 946 89
imp 947 89
imp 905 948
imp 949 89
imp 950 114
imp 942 951
all 952
= 70 929
imp 954 89
all 955
imp 956 89
v n8
* 958 928
= 59 959
imp 960 89
all 961
imp 962 89
imp 963 296
all 964
imp 965 89
imp 282 966
imp 967 89
imp 968 89
imp 957 969
imp 970 89
imp 963 305
all 972
imp 973 89
imp 295 974
imp 975 89
imp 976 89
imp 933 977
imp 978 89
imp 979 114
imp 971 980
all 981
all 982
hyp
spec 318 588 984
spec 983 5 985
spec 953 1 986
spec 923 17 987
mp 896 988 984
= 793 588
spec 868 122 984
= 1 646
* 1 137
= 525 993
spec 66 122 984
spec 994 17 995
refl 588
law 997
subst 992 588 793 996 998
mp 990 991 999
intro 1000
mp 870 984 1001
mp 459 984 984
* 137 283
= 59 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 291
imp 291 1008
imp 1010 89
imp 1009 1011
imp 773 809
imp 270 1013
all 1014
= 59 928
imp 1016 89
all 1017
imp 1018 89
imp 1019 809
imp 270 1020
all 1021
* 283 769
= 59 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 287
imp 287 1027
imp 1029 89
imp 1028 1030
imp 1031 89
imp 1022 1032
* 769 17
= 59 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 773
imp 773 1038
imp 1040 89
imp 1039 1041
imp 1042 89
imp 843 1043
all 1044
spec 855 122 984
spec 1045 137 1046
spec 1033 1 1047
imp 291 1013
all 1049
imp 287 810
all 1051
imp 1052 812
imp 278 1053
spec 862 1 984
spec 861 17 1055
spec 1054 137 1056
mp 295 1057 984
imp 291 809
imp 773 1059
all 1060
imp 1019 810
all 1062
imp 1063 1022
spec 865 137 984
spec 1064 17 1065
mp 1061 1066 984
mp 1050 1058 1067
mp 1015 1048 1068
mp 1009 984 984
intro 1070
intro 1071
mp 1012 1069 1072
intro 1073
dne 1074
* 122 137
* 1 283
= 492 1077
spec 66 137 984
spec 1078 122 1079
subst 256 646 1076 1080 984
mp 1008 1075 1081
intro 1082
intro 1083
gen 1084
mp 878 1003 1085
intro 1086
mp 881 1002 1087
intro 1088
mp 884 989 1089
intro 1090
gen 1091
intro 1092
intro 1093
gen 1094
gen 1095
gen 1096
intro 1097
imp 291 841
spec 1099 1 984
mp 295 1100 984
mp 270 1101 984
intro 1102
intro 1103
gen 1104
intro 1105
gen 1106
gen 1107
mp 866 1098 1108
intro 1109
= 70 283
imp 1111 89
all 1112
imp 1113 89
= 492 5
imp 1115 89
all 1116
imp 1117 89
imp 1118 256
imp 1114 1119
spec 744 1 984
spec 743 122 1121
spec 1120 17 1122
mp 291 1123 984
mp 550 1124 984
mp 295 1100 1125
mp 270 1126 984
intro 1127
intro 1128
gen 1129
intro 1130
intro 1131
gen 1132
gen 1133
gen 1134
mp 863 1110 1135
intro 1136
* 17 51
spec 53 17 984
= 59 158
imp 1140 89
all 1141
imp 1142 89
imp 295 820
imp 270 1144
all 1145
imp 1146 89
imp 816 1147
imp 1148 89
imp 1149 89
imp 97 1150
imp 1151 89
= 55 122
imp 1153 89
all 1154
imp 1155 89
imp 291 820
imp 295 1157
all 1158
imp 1159 89
imp 1156 1160
imp 1161 89
imp 1162 89
imp 816 1163
imp 1164 89
= 59 156
imp 1166 89
all 1167
imp 1168 89
* 137 51
= 59 1170
imp 1171 89
all 1172
imp 1173 89
imp 888 1174
imp 1169 1175
imp 1165 1176
= 55 137
imp 1178 89
all 1179
imp 1180 89
imp 287 820
imp 291 1182
all 1183
imp 1184 89
imp 1181 1185
imp 1186 89
imp 1187 89
imp 1156 1188
imp 1189 89
= 59 1138
imp 1191 89
all 1192
imp 1193 89
imp 792 1194
imp 797 1195
imp 1190 1196
all 1197
imp 773 291
imp 287 1199
all 1200
imp 1201 89
imp 764 1202
imp 1203 89
imp 1204 89
imp 768 1205
imp 1206 89
imp 787 797
imp 792 1208
imp 1207 1209
all 1210
all 1211
spec 804 1 984
spec 803 5 1213
spec 1212 51 1214
spec 1198 17 1215
spec 1177 1 1216
spec 831 1 984
spec 830 5 1218
mp 843 1219 984
mp 1152 1217 1220
* 1 17
= 1222 70
spec 1141 17 984
= 1 158
* 1 122
= 386 1226
spec 66 17 984
spec 1227 1 1228
refl 70
law 1230
subst 1225 70 1222 1229 1231
mp 1223 1224 1232
intro 1233
mp 1143 1221 1234
mp 847 1235 984
subst 256 1138 17 1139 1236
intro 1237
mp 848 984 1238
= 70 523
imp 1240 89
all 1241
imp 1242 89
imp 278 1243
spec 839 1 984
spec 838 17 1245
spec 1244 5 1246
mp 295 1247 984
intro 1248
mp 849 1239 1249
intro 1250
intro 1251
gen 1252
gen 1253
gen 1254
mp 856 1137 1255
intro 1256
= 525 588
imp 1258 89
all 1259
imp 1260 89
* 122 64
= 1262 69
spec 1259 64 984
* 5 17
* 137 1265
= 1266 1
* 386 5
* 523 17
= 1269 1222
refl 1268
law 1271
subst 1270 386 17 984 1272
= 1 1269
* 523 1
* 137 59
= 1275 1276
* 490 1
* 283 59
= 1278 1279
all 1280
spec 86 122 984
spec 1281 1 1282
spec 1277 5 1283
subst 1274 1268 1262 1284 1272
subst 1267 1268 69 1273 1285
mp 1263 1264 1286
intro 1287
mp 1261 984 1288
intro 1289
gen 1290
mp 458 984 1291
intro 1292
dne 1293
intro 1294
gen 1295
gen 1296
gen 1297
mp 840 1257 1298
intro 1299
spec 97 5 984
mp 816 984 1301
spec 97 1 984
mp 97 984 1303
spec 807 1 984
spec 806 51 1305
mp 809 1306 1102
intro 1307
intro 1308
gen 1309
mp 823 1304 1310
intro 1311
mp 826 1302 1312
intro 1313
intro 1314
gen 1315
gen 1316
mp 832 1300 1317
intro 1318
spec 92 5 984
subst 467 5 1 984 1320
intro 1321
gen 1322
gen 1323
mp 808 1319 1324
intro 1325
imp 404 89
* 122 769
= 59 1328
imp 1329 89
all 1330
imp 1331 89
* 122 283
= 59 1333
imp 1334 89
all 1335
imp 1336 89
* 137 928
= 59 1338
imp 1339 89
all 1340
imp 1341 89
* 137 769
= 59 1343
imp 1344 89
all 1345
imp 1346 89
imp 1347 270
imp 1342 1348
all 1349
imp 1350 89
imp 1337 1351
imp 1352 89
imp 1353 89
imp 1332 1354
imp 1355 89
imp 1356 89
all 1357
* 283 958
= 59 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 435
all 1364
imp 1365 89
imp 270 1366
imp 1367 89
imp 1368 89
imp 1342 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
* 5 122
* 5 137
spec 739 1376 984
spec 1374 1375 1377
= 70 1076
imp 1379 89
all 1380
imp 1381 89
= 386 1333
imp 1383 89
all 1384
imp 1385 89
= 386 1328
imp 1387 89
all 1388
imp 1389 89
mp 1353 984 984
intro 1391
intro 1392
mp 1355 984 1393
intro 1394
dne 1395
mp 1350 984 984
intro 1397
intro 1398
mp 1352 1396 1399
intro 1400
dne 1401
spec 1349 17 1402
= 783 783
spec 1388 283 984
refl 783
law 1406
mp 1404 1405 1407
intro 1408
mp 1390 1403 1409
= 788 788
spec 1384 137 984
refl 788
law 1413
mp 1411 1412 1414
intro 1415
mp 1386 1410 1416
= 386 1004
imp 1418 89
all 1419
imp 1420 89
= 70 1004
imp 1422 89
all 1423
imp 1424 89
= 525 5
imp 1426 89
all 1427
imp 1428 89
imp 467 1429
imp 550 1430
= 492 17
imp 1432 89
all 1433
imp 1434 89
imp 256 1118
imp 1435 1436
all 1437
spec 744 17 984
spec 1438 5 1439
spec 1431 1076 1440
= 386 1343
imp 1442 89
all 1443
imp 1444 89
= 386 1338
imp 1446 89
all 1447
imp 1448 89
* 283 928
= 59 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 295
imp 1363 1455
= 70 1343
imp 1457 89
all 1458
imp 1459 89
all 1456
imp 1461 89
imp 1460 1462
= 70 1338
imp 1464 89
all 1465
imp 1466 89
imp 1463 89
imp 1468 89
imp 1467 1469
mp 1468 984 984
intro 1471
intro 1472
mp 1470 984 1473
intro 1474
dne 1475
mp 1461 984 984
intro 1477
intro 1478
mp 1463 1476 1479
intro 1480
dne 1481
spec 1456 17 1482
mp 1449 1483 984
mp 1445 1484 984
mp 459 1441 1485
* 283 17
* 1487 1
= 1488 490
imp 1489 89
all 1490
imp 1491 89
imp 256 1492
* 1034 1
* 769 5
= 1494 1495
imp 1496 89
all 1497
imp 1498 89
imp 256 1499
all 1500
spec 753 122 984
spec 1501 1 1502
spec 1493 137 1503
= 59 958
imp 1505 89
all 1506
imp 1507 89
imp 1019 773
imp 1508 1509
= 492 769
imp 1511 89
all 1512
imp 1513 89
all 1510
imp 1515 89
imp 1514 1516
= 492 928
imp 1518 89
all 1519
imp 1520 89
imp 1517 89
imp 1522 89
imp 1521 1523
mp 1522 984 984
intro 1525
intro 1526
mp 1524 984 1527
intro 1528
dne 1529
mp 1515 984 984
intro 1531
intro 1532
mp 1517 1530 1533
intro 1534
dne 1535
spec 1510 1 1536
= 1275 1338
imp 1538 89
all 1539
imp 1540 89
imp 699 89
= 137 0
imp 1543 89
imp 1492 256
imp 1544 1545
= 283 0
imp 1547 89
imp 1499 256
imp 1548 1549
all 1550
spec 759 122 984
spec 1551 1 1552
spec 1546 769 1553
mp 1542 1554 984
= 1 523
refl 386
law 1557
subst 1556 386 5 984 1558
mp 1467 984 984
intro 1560
intro 1561
mp 1470 984 1562
intro 1563
dne 1564
subst 1363 5 386 1559 1565
mp 1541 1555 1566
mp 1019 1537 1567
= 1275 1343
imp 1569 89
all 1570
imp 1571 89
spec 1546 283 1553
mp 1542 1573 984
mp 1460 984 984
intro 1575
intro 1576
mp 1463 1476 1577
intro 1578
dne 1579
subst 1454 5 386 1559 1580
mp 1572 1574 1581
mp 773 1568 1582
mp 287 1504 1583
subst 1027 386 5 984 1584
mp 1425 1486 1585
mp 1421 984 1586
intro 1587
gen 1588
mp 466 1417 1589
intro 1590
dne 1591
mp 1382 984 1592
intro 1593
gen 1594
mp 1358 1378 1595
intro 1596
dne 1597
mp 797 984 1598
intro 1599
= 1 793
= 1226 0
refl 5
law 1603
subst 405 5 0 984 1604
spec 49 17 984
subst 1602 0 5 1605 1606
refl 1265
law 1608
subst 1601 1265 0 1607 1609
spec 102 1 984
subst 256 0 1265 1610 1611
mp 797 984 1612
intro 1613
mp 1327 1600 1614
intro 1615
dne 1616
intro 1617
intro 1618
intro 1619
gen 1620
gen 1621
gen 1622
gen 1623
gen 1624
mp 805 1326 1625
intro 1626
spec 457 1 984
= 137 203
imp 1629 89
all 1630
spec 208 122 984
mp 1542 1632 984
= 158 17
* 158 203
= 1635 230
* 156 203
* 122 203
= 1637 1638
= 156 122
imp 1639 1640
* 283 122
* 1642 203
= 1643 231
= 1642 5
imp 1644 1645
all 1646
spec 239 158 984
spec 1647 17 1648
spec 1641 1 1649
* 156 1
= 1651 386
* 156 283
= 1653 1
* 646 5
* 871 17
= 1656 1
spec 1078 17 1079
subst 1657 156 788 1658 984
* 5 1076
= 1 1656
* 1076 5
* 1004 17
= 1663 1
* 122 1376
* 137 783
= 1666 1
* 1375 137
* 788 1
* 17 525
= 1669 1670
* 158 1
* 122 59
= 1672 1673
all 1674
spec 86 5 984
spec 1675 122 1676
spec 1671 137 1677
* 158 137
= 1653 1077
spec 994 5 995
refl 1679
law 1682
subst 1680 158 1375 1681 1683
= 1 1653
* 137 70
= 1651 1686
spec 1281 5 1282
spec 1687 137 1688
subst 1685 1679 1665 1689 1683
subst 1667 1679 1668 1684 1690
subst 1667 1668 1660 1678 1691
* 122 523
* 137 1487
= 1694 525
spec 1078 5 1079
refl 1693
law 1697
subst 1695 523 1376 1696 1698
* 1004 1
* 137 492
= 1700 1701
spec 1281 137 1282
spec 1702 5 1703
subst 1664 1693 1665 1699 1704
subst 1664 1665 1660 1692 1705
= 1656 1222
refl 1655
law 1708
subst 1707 646 1076 1080 1709
subst 1657 1662 1660 1706 1710
subst 1661 1655 1660 1711 1709
subst 1654 1668 1660 1678 1684
subst 1654 1660 1655 1712 1713
subst 1654 1655 788 1659 1714
subst 1652 137 203 984 1715
mp 1636 1650 1716
mp 1634 984 1717
intro 1718
gen 1719
mp 1631 1633 1720
intro 1721
dne 1722
mp 253 1628 1723
intro 1724
mp 459 984 1725
intro 1726
gen 1727
mp 749 984 1728
intro 1729
dne 1730
intro 1731
intro 1732
gen 1733
gen 1734
gen 1735
mp 760 1627 1736
intro 1737
* 646 1
= 1739 156
imp 1740 89
all 1741
imp 1742 89
spec 1741 1 984
= 1655 1
* 122 70
* 137 158
= 1747 525
refl 1746
law 1749
subst 1748 70 5 984 1750
* 1 793
= 1 1747
= 1747 1
* 122 1222
* 137 1375
= 1756 1
* 1 588
* 5 646
= 1759 59
refl 1758
law 1761
subst 1760 588 793 996 1762
* 1226 17
* 1376 1
* 5 525
= 1765 1766
spec 86 1 984
spec 85 122 1768
spec 1767 17 1769
* 386 17
* 523 122
= 1772 1226
spec 994 1 995
refl 1771
law 1775
subst 1773 386 1226 1774 1776
= 1 1772
spec 1277 17 1283
subst 1778 1771 1755 1779 1776
subst 1757 1771 1764 1777 1780
subst 1757 1764 1758 1770 1781
subst 1757 1758 1752 1763 1782
subst 1748 70 1222 1229 1750
subst 1754 1755 1752 1783 1784
subst 1753 1746 1752 1785 1750
* 793 1
= 1662 1
* 17 1226
= 1665 1
* 1222 122
* 1375 1
* 5 386
= 1792 1793
spec 85 17 1768
spec 1794 122 1795
* 70 122
= 1679 993
refl 1797
law 1799
subst 1798 70 1222 1229 1800
= 1 1679
all 1277
spec 86 17 984
spec 1803 1 1804
spec 1674 122 1805
subst 1802 1797 1789 1806 1800
subst 1790 1797 1791 1801 1807
subst 1790 1791 1752 1796 1808
* 17 386
= 1693 386
refl 1810
law 1812
subst 1811 386 1226 1774 1813
* 1076 1
* 122 525
= 1815 1816
spec 1803 122 1804
spec 1817 1 1818
subst 1788 1810 1789 1814 1819
subst 1788 1789 1752 1809 1820
= 1655 64
refl 746
law 1823
subst 1822 588 793 996 1824
subst 1745 1787 1752 1821 1825
subst 1745 1752 1746 1786 1826
subst 1745 1746 158 1751 1827
mp 747 1744 1828
intro 1829
mp 1743 984 1830
intro 1831
gen 1832
mp 255 984 1833
intro 1834
dne 1835
intro 1836
gen 1837
gen 1838
gen 1839
mp 754 1738 1840
intro 1841
= 525 17
imp 1843 89
all 1844
imp 1845 89
= 492 122
imp 1847 89
all 1848
imp 1849 89
= 1276 17
spec 1848 59 984
* 283 69
= 1853 1
* 1487 5
= 1855 1
= 1855 64
refl 1275
law 1858
subst 1857 523 122 984 1859
subst 1856 386 17 984 1860
= 1 1855
* 283 70
= 1488 1863
* 1495 1
* 769 59
= 1865 1866
all 1867
spec 86 137 984
spec 1868 5 1869
spec 1864 1 1870
subst 1862 1275 1276 1871 1859
subst 1854 1275 17 1861 1872
mp 1851 1852 1873
intro 1874
mp 1850 984 1875
intro 1876
gen 1877
mp 458 984 1878
intro 1879
dne 1880
mp 1846 984 1881
intro 1882
gen 1883
mp 458 984 1884
intro 1885
dne 1886
intro 1887
intro 1888
gen 1889
gen 1890
gen 1891
mp 745 1842 1892
intro 1893
= 25 17
imp 1895 89
all 1896
imp 1897 89
= 123 122
imp 1899 89
all 1900
imp 1901 89
imp 287 435
all 1903
imp 1904 89
imp 270 1905
imp 1906 89
imp 1907 89
imp 291 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1902 1913
= 25 137
imp 1915 89
all 1916
imp 1917 89
imp 1918 734
all 1919
spec 737 5 984
spec 1920 5 1921
spec 1914 1 1922
spec 107 5 984
mp 1898 1923 1924
gen 1925
gen 1926
mp 740 1894 1927
intro 1928
= 25 342
imp 1930 89
all 1931
imp 1932 89
imp 1933 734
all 1934
all 1935
imp 737 1936
all 1937
= 25 0
imp 1939 89
all 1940
imp 1941 89
imp 1942 734
all 1943
all 1944
ind 737
imp 295 325
all 1947
imp 1948 89
imp 92 1949
imp 1950 89
imp 1951 89
imp 270 1952
imp 1953 89
spec 732 1 984
= 70 17
imp 1956 89
all 1957
imp 1958 89
imp 295 295
imp 270 1960
all 1961
imp 1962 89
imp 1959 1963
imp 1964 89
imp 1965 89
imp 256 1966
imp 1967 89
spec 323 5 984
mp 1942 1969 984
subst 405 5 0 1970 1604
spec 333 1 984
subst 1968 0 5 1971 1972
mp 1954 1955 1973
intro 1974
intro 1975
gen 1976
gen 1977
mp 1945 1946 1978
= 1 5
imp 379 1980
= 387 17
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
imp 364 1986
imp 1987 89
imp 385 1988
imp 1989 89
imp 1981 1990
imp 1991 89
imp 1992 89
all 1993
spec 430 1 984
spec 429 5 1995
imp 313 89
all 1997
imp 1998 89
imp 576 89
all 2000
= 8 137
imp 2002 89
all 2003
imp 2004 89
= 25 283
imp 2006 89
all 2007
imp 2008 89
imp 2009 734
= 25 769
imp 2011 89
all 2012
imp 2013 89
imp 2014 734
all 2015
spec 2016 1 984
spec 2010 17 2017
= 7 619
imp 2019 89
all 2020
imp 2021 89
spec 433 1 984
spec 432 122 2023
= 123 619
imp 2025 89
all 2026
imp 2027 89
= 138 5
imp 2029 89
all 2030
imp 2031 89
imp 2032 196
imp 709 2033
= 641 17
imp 2035 89
all 2036
imp 2037 89
= 641 5
imp 2039 89
all 2040
imp 2041 89
imp 118 2042
imp 2038 2043
all 2044
spec 135 203 984
spec 2045 17 2046
spec 2034 342 2047
mp 1989 984 984
intro 2049
intro 2050
mp 1991 984 2051
intro 2052
dne 2053
= 0 17
imp 2055 89
= 2 122
imp 2057 89
all 2058
imp 2059 89
= 0 1
imp 2061 89
imp 2062 245
imp 112 2063
spec 220 0 984
spec 2064 17 2065
spec 112 17 984
mp 2060 2066 2067
refl 0
law 2069
subst 201 0 17 984 2070
mp 379 984 2071
intro 2072
mp 2056 2068 2073
mp 385 2054 2074
mp 364 984 984
intro 2076
intro 2077
mp 1987 2075 2078
intro 2079
dne 2080
mp 364 2048 2081
mp 2028 2082 984
mp 2022 2024 2083
mp 2005 2018 2084
imp 773 560
all 2086
imp 2087 89
imp 291 2088
imp 2089 89
imp 2090 89
imp 287 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
spec 2094 1 984
= 17 122
imp 1543 2098
= 241 283
imp 2100 89
all 2101
imp 2102 89
+ 492 122
= 2104 137
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
imp 645 2109
imp 2110 89
imp 2103 2111
imp 2112 89
imp 2099 2113
imp 2114 89
imp 773 270
imp 291 2116
all 2117
imp 2118 89
imp 287 2119
imp 2120 89
imp 2121 89
imp 295 2122
imp 2123 89
imp 2124 2093
imp 2115 2125
= 5 137
imp 1547 2127
= 241 769
imp 2129 89
all 2130
imp 2131 89
= 179 769
imp 2133 89
all 2134
imp 2135 89
* 769 1
+ 2137 17
= 2138 283
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
imp 2136 2143
imp 2144 89
imp 2132 2145
imp 2146 89
imp 2128 2147
imp 2148 89
imp 1019 270
imp 295 2150
all 2151
imp 2152 89
imp 773 2153
imp 2154 89
imp 2155 89
imp 270 2156
imp 2157 89
imp 1019 2116
all 2159
imp 2160 89
imp 287 2161
imp 2162 89
imp 2163 89
imp 773 2164
imp 2165 89
imp 2158 2166
imp 2149 2167
all 2168
= 769 0
imp 2170 700
= 241 928
imp 2172 89
all 2173
imp 2174 89
= 179 928
imp 2176 89
all 2177
imp 2178 89
* 928 1
+ 2180 17
= 2181 122
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 2179 2186
imp 2187 89
imp 2175 2188
imp 2189 89
imp 2171 2190
imp 2191 89
imp 1508 270
imp 295 2193
all 2194
imp 2195 89
imp 1019 2196
imp 2197 89
imp 2198 89
imp 270 2199
imp 2200 89
imp 1508 305
all 2202
imp 2203 89
imp 295 2204
imp 2205 89
imp 2206 89
imp 1019 2207
imp 2208 89
imp 2201 2209
imp 2192 2210
all 2211
all 2212
spec 726 122 984
spec 2213 17 2214
spec 2169 5 2215
spec 2126 1 2216
mp 721 2217 984
mp 576 2218 984
mp 313 2097 2219
intro 2220
mp 2096 984 2221
intro 2222
gen 2223
mp 2001 2085 2224
intro 2225
dne 2226
mp 1999 984 2227
intro 2228
gen 2229
mp 1994 1996 2230
intro 2231
dne 2232
mp 734 984 2233
intro 2234
subst 1968 0 5 1605 1972
mp 1954 1955 2236
intro 2237
mp 734 984 2238
intro 2239
mp 1327 2235 2240
intro 2241
dne 2242
intro 2243
gen 2244
gen 2245
intro 2246
gen 2247
mp 1938 1979 2248
mp 738 1929 2249
intro 2250
imp 287 2116
all 2252
imp 2253 89
imp 287 2254
imp 2255 89
imp 2256 89
imp 291 2257
imp 2258 89
imp 2259 2093
imp 773 435
all 2261
imp 2262 89
imp 270 2263
imp 2264 89
imp 2265 89
imp 287 2266
imp 2267 89
imp 295 2116
all 2269
imp 2270 89
imp 287 2271
imp 2272 89
imp 2273 89
imp 270 2274
imp 2275 89
imp 2268 2276
all 2277
spec 454 17 984
spec 2278 122 2279
spec 2260 1 2280
+ 137 492
= 501 2282
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
+ 137 1495
+ 283 2137
= 2290 2291
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2124 2259
imp 2298 2299
* 928 5
+ 283 2301
+ 122 2180
= 2302 2303
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 287 2150
all 2311
imp 2312 89
imp 773 2313
imp 2314 89
imp 2315 89
imp 291 2316
imp 2317 89
imp 2318 2158
imp 2310 2319
all 2320
* 958 5
+ 137 2322
* 958 1
+ 122 2324
= 2323 2325
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 291 2193
all 2333
imp 2334 89
imp 1019 2335
imp 2336 89
imp 2337 89
imp 295 2338
imp 2339 89
imp 2340 2201
imp 2332 2341
all 2342
all 2343
spec 581 122 984
spec 2344 5 2345
spec 2321 17 2346
spec 2300 1 2347
imp 1543 380
+ 492 5
= 2350 137
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
imp 655 2355
imp 2356 89
imp 2103 2357
imp 2358 89
imp 2349 2359
imp 2360 89
+ 17 1495
= 2362 2291
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2361 2369
= 1 137
imp 404 2371
= 415 283
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
imp 414 2377
imp 2378 89
imp 410 2379
imp 2380 89
imp 2372 2381
imp 2382 89
+ 769 386
= 478 2384
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2383 2391
all 2392
spec 697 17 984
spec 2393 122 2394
spec 2370 5 2395
mp 721 2396 984
mp 2289 2348 2397
mp 576 2398 984
mp 568 2281 2399
intro 2400
intro 2401
gen 2402
gen 2403
gen 2404
gen 2405
mp 727 2251 2406
intro 2407
imp 379 201
+ 158 1
= 2410 137
imp 2411 89
imp 587 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 385 2417
imp 2418 89
imp 2409 2419
imp 2420 89
imp 2421 89
all 2422
= 365 283
imp 2424 89
imp 364 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 410 2430
imp 2431 89
imp 606 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
spec 614 17 984
spec 2437 5 2438
+ 283 525
= 524 2440
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
spec 2445 1 984
+ 5 70
* 17 0
+ 122 2450
= 2449 2451
spec 689 0 984
= 478 1
+ 158 17
= 2455 1
* 122 0
+ 137 2457
= 1 2458
= 2458 1
+ 122 0
add0 122
law 2462
= 2458 138
mul0 17
law 2465
refl 2451
law 2467
subst 2464 2450 0 2466 2468
subst 2460 2461 122 2463 2469
subst 2459 2451 122 2470 2468
= 5 122
imp 379 2472
= 179 122
imp 2474 89
all 2475
imp 2476 89
+ 386 17
= 2478 137
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
imp 2477 2483
imp 2484 89
imp 385 2485
imp 2486 89
imp 2473 2487
imp 2488 89
imp 699 404
= 157 283
imp 2491 89
imp 655 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 705 2497
imp 2498 89
imp 2490 2499
imp 2500 89
imp 699 2371
+ 525 5
= 2503 283
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
imp 587 2508
imp 2509 89
imp 705 2510
imp 2511 89
imp 2502 2512
imp 2513 89
imp 2514 2411
imp 2501 2515
imp 1543 404
= 7 769
imp 2518 89
all 2519
imp 2520 89
+ 1487 1
= 2522 769
imp 2523 89
imp 2521 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 2103 2529
imp 2530 89
imp 2517 2531
imp 2532 89
= 1 283
imp 1543 2534
= 2350 769
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 655 2540
imp 2541 89
imp 2103 2542
imp 2543 89
imp 2535 2544
imp 2545 89
imp 2546 657
imp 2533 2547
all 2548
= 589 928
imp 2550 89
imp 587 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 385 2556
imp 2557 89
imp 583 2558
imp 2559 89
= 1 769
imp 379 2561
= 387 928
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 364 2567
imp 2568 89
imp 385 2569
imp 2570 89
imp 2562 2571
imp 2572 89
= 365 769
imp 2573 2574
imp 2560 2575
all 2576
all 2577
spec 685 122 984
spec 2578 17 2579
spec 2549 1 2580
spec 2516 5 2581
mp 2421 2582 984
mp 2489 2583 984
subst 2456 122 2451 2471 2584
+ 1222 5
= 1 2455
= 2455 42
refl 415
law 2589
subst 2588 70 1222 1229 2590
subst 2587 415 2586 2591 2590
+ 5 1222
= 25 42
spec 15 5 984
spec 2594 1222 2595
= 478 25
refl 2449
law 2598
subst 2597 70 1222 1229 2599
subst 2454 2593 2586 2596 2600
subst 2454 2586 415 2592 2601
subst 2454 415 2451 2585 2602
mp 2452 2453 2603
intro 2604
mp 691 2448 2605
intro 2606
mp 2447 984 2607
intro 2608
gen 2609
mp 2423 2439 2610
intro 2611
dne 2612
intro 2613
gen 2614
gen 2615
gen 2616
mp 698 2408 2617
intro 2618
imp 699 379
+ 646 1
= 2621 283
imp 2622 89
imp 655 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 705 2628
imp 2629 89
imp 2620 2630
imp 2631 89
imp 2514 593
imp 2632 2633
imp 705 2634
imp 2546 660
imp 2533 2636
imp 2103 2637
all 2638
imp 2574 89
imp 364 2640
imp 2641 89
imp 2573 2642
imp 2560 2643
imp 385 2644
all 2645
all 2646
spec 679 122 984
spec 2647 17 2648
spec 2639 5 2649
spec 2635 1 2650
mp 385 2651 2074
mp 600 2652 984
mp 398 2653 984
mp 366 984 984
intro 2655
intro 2656
mp 368 2654 2657
intro 2658
dne 2659
mp 366 984 2660
intro 2661
+ 588 5
= 2663 1
mp 381 984 984
intro 2665
intro 2666
mp 397 984 2667
intro 2668
dne 2669
mp 379 2670 984
spec 3 1 984
= 2663 13
= 588 1
* 0 5
spec 49 5 984
= 588 1222
refl 69
law 2678
subst 2677 17 0 984 2679
subst 2674 2675 0 2676 2680
refl 365
law 2682
subst 2673 69 0 2681 2683
subst 2664 2 1 2672 2684
subst 2664 1 122 2671 2685
mp 366 984 2686
intro 2687
mp 755 2662 2688
intro 2689
dne 2690
intro 2691
intro 2692
gen 2693
gen 2694
gen 2695
gen 2696
mp 686 2619 2697
intro 2698
mp 597 984 984
intro 2700
intro 2701
mp 599 984 2702
intro 2703
dne 2704
mp 385 2705 984
= 2663 137
imp 2707 89
imp 709 2708
imp 2709 89
= 710 283
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 709 2715
imp 2716 89
imp 645 2712
imp 2718 89
+ 871 1
= 2720 769
imp 2721 89
imp 2521 2722
imp 2723 89
= 122 1
imp 700 89
imp 2725 2726
= 179 283
imp 2728 89
all 2729
imp 2730 89
+ 646 5
= 2732 283
imp 2733 89
imp 2731 2734
imp 2735 89
= 641 769
imp 2737 89
all 2738
imp 2739 89
+ 871 17
= 2741 769
imp 2742 89
imp 2740 2743
imp 2744 89
+ 490 1
= 2746 769
imp 2747 89
imp 2521 2748
imp 2749 89
= 137 5
imp 2751 663
imp 2752 89
imp 2750 2753
imp 2745 2754
= 620 928
imp 2756 89
all 2757
imp 2758 89
+ 901 122
= 2760 928
imp 2761 89
imp 2759 2762
imp 2763 89
= 7 928
imp 2765 89
all 2766
imp 2767 89
+ 1495 1
= 2769 928
imp 2770 89
imp 2768 2771
imp 2772 89
= 283 5
imp 2725 89
imp 2774 2775
imp 2776 89
imp 2773 2777
imp 2764 2778
all 2779
= 641 958
imp 2781 89
all 2782
imp 2783 89
+ 929 17
= 2785 958
imp 2786 89
imp 2784 2787
imp 2788 89
= 7 958
imp 2790 89
all 2791
imp 2792 89
+ 2301 1
= 2794 958
imp 2795 89
imp 2793 2796
imp 2797 89
= 769 5
imp 2799 663
imp 2800 89
imp 2798 2801
imp 2789 2802
all 2803
all 2804
v n9
= 641 2806
imp 2807 89
all 2808
imp 2809 89
* 958 122
+ 2811 17
= 2812 2806
imp 2813 89
imp 2810 2814
imp 2815 89
= 7 2806
imp 2817 89
all 2818
imp 2819 89
+ 2322 1
= 2821 2806
imp 2822 89
imp 2820 2823
imp 2824 89
imp 2825 665
imp 2816 2826
all 2827
all 2828
all 2829
v n10
= 647 2831
imp 2832 89
imp 645 2833
imp 2834 89
= 656 2831
imp 2836 89
imp 655 2837
imp 2838 89
imp 2839 665
imp 2835 2840
all 2841
all 2842
all 2843
all 2844
spec 672 283 984
spec 2845 137 2846
spec 2830 122 2847
spec 2805 5 2848
spec 2780 1 2849
spec 2755 17 2850
mp 2736 2851 984
mp 2719 2852 984
mp 700 984 984
intro 2854
intro 2855
mp 2727 2853 2856
intro 2857
dne 2858
subst 2724 5 17 2859 984
intro 2860
mp 645 984 984
mp 2711 2862 984
intro 2863
mp 2719 2861 2864
mp 651 984 2865
intro 2866
gen 2867
mp 2713 984 2868
intro 2869
dne 2870
intro 2871
mp 2714 984 984
intro 2873
intro 2874
mp 2716 984 2875
intro 2876
dne 2877
mp 2714 2872 2878
intro 2879
mp 709 984 984
intro 2881
intro 2882
mp 2716 984 2883
intro 2884
dne 2885
mp 709 2880 2886
intro 2887
imp 699 2127
imp 705 2717
imp 2890 89
imp 2889 2891
mp 2890 984 984
intro 2893
intro 2894
mp 2892 984 2895
intro 2896
dne 2897
mp 705 2898 984
mp 2717 2888 2899
intro 2900
mp 590 984 984
intro 2902
intro 2903
mp 592 984 2904
intro 2905
dne 2906
mp 590 2901 2907
intro 2908
mp 587 984 984
intro 2910
intro 2911
mp 592 984 2912
intro 2913
dne 2914
mp 587 2909 2915
intro 2916
mp 593 2917 984
mp 2710 984 2918
intro 2919
gen 2920
mp 595 2706 2921
intro 2922
dne 2923
intro 2924
intro 2925
intro 2926
gen 2927
gen 2928
gen 2929
gen 2930
mp 680 2699 2931
intro 2932
= 283 203
imp 2934 89
all 2935
spec 335 137 984
= 241 342
imp 2938 89
all 2939
imp 2940 89
= 241 619
imp 2942 89
all 2943
imp 2944 89
= 620 5
imp 2946 89
all 2947
imp 2948 89
imp 2949 245
imp 2945 2950
imp 118 245
imp 410 2952
all 2953
spec 135 51 984
spec 2954 178 2955
spec 2951 137 2956
imp 112 340
spec 185 0 984
spec 2958 17 2959
mp 2060 2960 2067
mp 2941 2957 2961
intro 2862
intro 2963
mp 650 984 2964
intro 2965
dne 2966
mp 645 2962 2967
mp 2103 2937 2968
= 137 17
imp 661 89
imp 2970 2971
imp 2972 89
= 620 6
imp 2974 89
all 2975
imp 2976 89
* 203 137
+ 2978 122
= 2979 769
imp 2980 89
imp 2977 2981
imp 2982 89
* 203 17
+ 2984 5
= 2985 769
imp 2986 89
imp 183 2987
imp 2988 89
= 123 283
imp 2990 89
all 2991
imp 2992 89
+ 283 1
= 2994 122
imp 2995 89
all 2996
imp 2997 89
+ 769 1
= 2999 5
imp 3000 89
all 3001
imp 3002 89
= 8 769
imp 3004 89
all 3005
imp 3006 89
= 283 1
imp 3007 3008
imp 3003 3009
spec 224 137 984
spec 3010 17 3011
= 641 178
imp 3013 89
all 3014
imp 3015 89
* 6 122
+ 3017 17
= 3018 928
+ 58 137
= 3020 928
imp 3021 2005
imp 3019 3022
imp 3016 3023
= 620 342
imp 3025 89
all 3026
imp 3027 89
* 178 5
+ 3029 122
= 3030 958
* 178 1
+ 3032 283
= 3033 958
imp 3034 214
imp 3031 3035
imp 3028 3036
all 3037
+ 621 1
= 3039 619
imp 3040 89
all 3041
imp 3042 89
* 342 5
+ 3044 137
= 3045 2806
+ 347 17
= 3047 2806
imp 3048 214
imp 3046 3049
imp 3043 3050
all 3051
all 3052
= 627 2831
= 630 2831
imp 3055 214
imp 3054 3056
imp 625 3057
all 3058
all 3059
all 3060
v n11
= 627 3062
= 630 3062
imp 3064 214
imp 3063 3065
imp 625 3066
all 3067
all 3068
all 3069
all 3070
spec 639 769 984
spec 3071 1 3072
spec 3061 5 3073
spec 3053 122 3074
spec 3038 17 3075
spec 3024 137 3076
mp 183 3077 984
mp 2986 3078 984
mp 2980 3079 984
mp 2998 3012 3080
= 3039 178
imp 3082 89
all 3083
imp 3084 89
* 6 283
+ 3086 137
= 3087 928
+ 58 17
= 3089 928
imp 3090 3007
imp 3088 3091
imp 3085 3092
s 769
+ 3094 1
= 3095 342
imp 3096 89
all 3097
imp 3098 89
+ 3029 283
= 3100 958
+ 3032 122
= 3102 958
imp 3103 214
imp 3101 3104
imp 3099 3105
all 3106
s 928
+ 3108 1
= 3109 619
imp 3110 89
all 3111
imp 3112 89
+ 3044 769
= 3114 2806
imp 3115 3049
imp 3113 3116
all 3117
all 3118
spec 3061 122 3073
spec 3119 5 3120
spec 3107 137 3121
spec 3093 17 3122
mp 2977 3123 984
mp 2980 3124 984
mp 2986 3125 984
mp 2993 3081 3126
mp 2970 984 3127
+ 2978 5
= 2979 3129
+ 1 137
= 3131 42
imp 3132 2970
+ 1 283
= 3134 13
imp 3135 2774
all 3136
spec 46 122 984
spec 3137 5 3138
spec 3133 2978 3139
= 3087 1
= 928 1
= 3018 3089
refl 137
law 3144
subst 2534 137 17 3127 3145
refl 2985
law 3147
subst 3143 17 137 3146 3148
= 1 3018
subst 3150 2985 769 984 3148
subst 3142 2985 3129 3149 3151
subst 3141 769 3129 3152 984
mp 3130 3140 3153
mp 661 3128 3154
intro 3155
intro 3156
mp 2986 984 984
intro 3158
intro 3159
mp 2988 984 3160
intro 3161
dne 3162
mp 2986 3157 3163
intro 3164
mp 183 984 984
intro 3166
intro 3167
mp 2988 984 3168
intro 3169
dne 3170
mp 183 3165 3171
intro 3172
+ 1226 17
= 3174 928
imp 3175 89
imp 2042 3176
imp 3177 89
subst 3178 283 203 984 984
mp 2989 3173 3179
intro 3180
mp 2980 984 984
intro 3182
intro 3183
mp 2982 984 3184
intro 3185
dne 3186
mp 2980 3181 3187
intro 3188
mp 2977 984 984
intro 3190
intro 3191
mp 2982 984 3192
intro 3193
dne 3194
mp 2977 3189 3195
intro 3196
= 3039 5
imp 3198 89
all 3199
imp 3200 89
+ 1077 137
= 3202 928
imp 3203 89
imp 3201 3204
imp 3205 89
subst 3206 283 203 984 984
mp 2983 3197 3207
mp 2973 984 3208
intro 3209
gen 3210
mp 2936 2969 3211
intro 3212
dne 3213
intro 3214
intro 3215
gen 3216
gen 3217
gen 3218
gen 3219
gen 3220
gen 3221
mp 673 2933 3222
intro 3223
* 621 17
+ 3225 137
s 3226
+ 3227 1
= 3228 3226
imp 3229 89
all 3230
imp 3231 89
spec 191 627 984
* 621 5
+ 3234 122
+ 3235 1
= 3236 3226
imp 3237 89
all 3238
imp 3239 89
= 3228 3235
imp 3241 89
all 3242
imp 3243 89
* 3094 122
+ 3245 283
s 3246
+ 3247 1
* 3094 17
+ 3249 137
= 3248 3250
imp 3251 89
all 3252
imp 3253 89
+ 3250 1
= 3255 5
imp 3256 89
all 3257
imp 3258 89
= 3248 5
imp 3260 89
all 3261
imp 3262 89
imp 3259 3263
imp 3254 3264
* 3108 137
+ 3266 769
s 3267
+ 3268 1
= 3269 17
imp 3270 89
all 3271
imp 3272 89
= 3269 5
imp 3274 89
all 3275
imp 3276 89
imp 118 3277
imp 3273 3278
all 3279
s 627
spec 135 3281 984
spec 3280 630 3282
spec 3265 627 3283
+ 3225 621
+ 3285 1
= 3286 3235
imp 3287 89
all 3288
imp 3289 89
= 3228 3285
imp 3291 89
all 3292
imp 3293 89
+ 3245 3094
= 3248 3295
imp 3296 89
all 3297
imp 3298 89
+ 3295 1
= 3300 5
imp 3301 89
all 3302
imp 3303 89
imp 3304 3263
imp 3299 3305
+ 626 619
spec 3280 3307 3282
spec 3306 630 3308
+ 3225 619
+ 3310 1
= 3311 3285
imp 3312 89
all 3313
imp 3314 89
= 3228 3310
imp 3316 89
all 3317
imp 3318 89
+ 3245 621
= 3248 3320
imp 3321 89
all 3322
imp 3323 89
+ 3320 1
= 3325 5
imp 3326 89
all 3327
imp 3328 89
imp 3329 3263
imp 3324 3330
+ 626 342
spec 3280 3332 3282
spec 3331 3307 3333
= 3281 3332
= 3227 1
imp 3336 3263
spec 120 3281 984
spec 3337 3332 3338
= 1 3310
addS 626 122
law 3341
refl 3332
law 3343
subst 3340 3332 3281 3342 3344
mp 3335 3339 3345
mp 3319 3334 3346
+ 3225 1
= 3348 3225
imp 3349 89
all 3350
imp 3351 89
+ 3245 1
= 3353 3245
imp 3354 89
all 3355
imp 3356 89
+ 3245 5
= 3325 3358
imp 3359 89
all 3360
imp 3361 89
imp 3201 3362
imp 3357 3363
+ 3266 1
= 3365 3266
imp 3366 89
all 3367
imp 3368 89
+ 3266 17
+ 3370 1
+ 3266 5
= 3371 3372
imp 3373 89
all 3374
imp 3375 89
imp 118 3376
imp 3369 3377
all 3378
s 958
* 3380 283
+ 3381 1
= 3382 122
imp 3383 89
all 3384
imp 3385 89
+ 3381 17
+ 3387 1
= 3388 145
imp 3389 89
all 3390
imp 3391 89
imp 118 3392
imp 3386 3393
all 3394
all 3395
spec 154 626 984
spec 3396 626 3397
spec 3379 342 3398
spec 3364 619 3399
spec 107 626 984
mp 3352 3400 3401
mp 625 3402 984
mp 3315 3347 3403
mp 3294 3309 3404
+ 3234 1
= 3406 3235
imp 3407 89
all 3408
imp 3409 89
= 3286 3234
imp 3411 89
all 3412
imp 3413 89
= 3300 3249
imp 3415 89
all 3416
imp 3417 89
+ 3249 1
= 3419 5
imp 3420 89
all 3421
imp 3422 89
imp 3423 3304
imp 3418 3424
+ 3266 3108
+ 3426 1
= 3427 17
imp 3428 89
all 3429
imp 3430 89
= 3427 5
imp 3432 89
all 3433
imp 3434 89
imp 118 3435
imp 3431 3436
all 3437
spec 135 3307 984
spec 3438 629 3439
spec 3425 630 3440
* 621 178
+ 3442 1
= 3443 3234
imp 3444 89
all 3445
imp 3446 89
= 3286 3442
imp 3448 89
all 3449
imp 3450 89
* 3094 342
= 3300 3452
imp 3453 89
all 3454
imp 3455 89
+ 3452 1
= 3457 5
imp 3458 89
all 3459
imp 3460 89
imp 3461 3304
imp 3456 3462
* 619 6
spec 3438 3464 3439
spec 3463 629 3465
= 3307 3464
= 3285 1
imp 3468 3304
spec 120 3307 984
spec 3469 3464 3470
= 1 3442
mulS 619 5
law 3473
refl 3464
law 3475
subst 3472 3464 3307 3474 3476
mp 3467 3471 3477
mp 3451 3466 3478
= 3039 621
imp 3480 89
all 3481
imp 3482 89
= 3095 3094
imp 3484 89
all 3485
imp 3486 89
* 3094 5
= 3457 3488
imp 3489 89
all 3490
imp 3491 89
imp 2042 3492
imp 3487 3493
= 3109 3108
imp 3495 89
all 3496
imp 3497 89
* 3108 17
+ 3499 1
* 3108 5
= 3500 3501
imp 3502 89
all 3503
imp 3504 89
imp 118 3505
imp 3498 3506
all 3507
+ 3380 1
= 3509 122
imp 3510 89
all 3511
imp 3512 89
* 3380 17
+ 3514 1
= 3515 158
imp 3516 89
all 3517
imp 3518 89
imp 118 3519
imp 3513 3520
all 3521
all 3522
spec 167 619 984
spec 3523 619 3524
spec 3508 6 3525
spec 3494 1 3526
spec 107 619 984
mp 3483 3527 3528
mp 196 3529 984
mp 3447 3479 3530
mp 3414 3441 3531
= 630 630
spec 3408 17 984
refl 630
law 3535
mp 3533 3534 3536
intro 3537
mp 3410 3532 3538
mp 3290 3405 3539
mp 3244 3284 3540
= 630 627
= 3235 1
imp 3543 3259
spec 120 630 984
spec 3544 627 3545
= 1 3226
refl 627
law 3548
subst 3547 627 283 984 3549
subst 3543 283 627 3550 984
mp 3542 3546 3551
mp 3240 3541 3552
mp 3232 3233 3553
intro 3554
imp 214 89
spec 617 1 984
spec 616 5 3557
mp 3556 3558 984
mp 196 3555 3559
intro 3560
dne 3561
intro 3562
intro 3563
intro 3564
gen 3565
gen 3566
gen 3567
gen 3568
gen 3569
gen 3570
mp 640 3224 3571
intro 3572
imp 1980 89
spec 220 1 984
spec 219 5 3575
imp 131 89
= 8 122
imp 3578 89
all 3579
imp 3580 89
imp 3577 3581
spec 216 5 984
spec 3582 1 3583
mp 210 3584 984
mp 214 3576 3585
imp 662 131
spec 120 5 984
spec 3587 1 3588
refl 1
law 3590
subst 1980 1 5 984 3591
mp 114 3589 3592
mp 118 984 3593
intro 3594
mp 3574 3586 3595
intro 3596
gen 3597
gen 3598
mp 618 3573 3599
intro 3600
= 365 137
imp 3602 89
imp 364 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 245 3611
spec 377 5 984
spec 3612 1 3613
spec 2064 1 2065
spec 112 1 984
mp 112 3615 3616
subst 201 0 1 984 2070
mp 201 984 3618
intro 3619
mp 2062 3617 3620
mp 245 3614 3621
imp 2423 89
imp 699 201
imp 660 89
all 3625
imp 3626 89
imp 705 3627
imp 3628 89
imp 3624 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
spec 3632 5 984
imp 593 2632
imp 660 2533
all 3637
imp 2642 2560
all 3639
all 3640
spec 604 122 984
spec 3641 17 3642
spec 3638 5 3643
spec 3636 1 3644
mp 369 3645 984
mp 600 3635 3646
intro 3647
mp 3634 984 3648
intro 3649
gen 3650
mp 371 984 3651
intro 3652
dne 3653
mp 3623 984 3654
intro 3655
gen 3656
mp 374 3622 3657
intro 3658
dne 3659
mp 613 984 3660
intro 3661
= 0 0
imp 201 3663
* 5 0
+ 3665 1
= 3666 17
imp 3667 89
imp 414 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 245 3673
imp 3674 89
imp 3664 3675
imp 3676 89
spec 611 0 984
intro 2070
mp 3664 984 3679
imp 245 2062
spec 199 0 984
spec 3681 1 3682
mp 245 3683 984
subst 1980 1 0 984 3591
mp 2061 3684 3685
intro 3686
dne 3687
intro 3688
mp 3674 3680 3689
intro 3690
mp 3677 3678 3691
intro 3692
mp 613 984 3693
intro 3694
mp 202 3662 3695
intro 3696
dne 3697
gen 3698
gen 3699
mp 615 3601 3700
intro 3701
spec 3681 17 3682
= 241 178
imp 3704 89
all 3705
imp 3706 89
imp 196 245
imp 3707 3708
spec 2954 203 2955
spec 3709 17 3710
spec 2958 1 2959
mp 112 3712 3616
mp 340 3711 3713
mp 368 984 2078
intro 3715
dne 3716
mp 364 3714 3717
mp 385 3703 3718
refl 17
law 3720
subst 380 17 0 984 3721
mp 2055 3719 3722
intro 3723
dne 3724
intro 3725
mp 583 984 3726
spec 594 1 984
mp 369 3728 984
intro 3729
intro 3730
mp 597 3727 3731
intro 3732
intro 3733
gen 3734
gen 3735
gen 3736
gen 3737
mp 605 3702 3738
intro 3739
+ 122 69
+ 0 70
= 3741 3742
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
spec 488 1 984
spec 487 5 3750
+ 137 69
= 3752 3742
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
+ 137 70
= 3741 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
+ 137 158
+ 283 386
= 3768 3769
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
+ 283 158
+ 17 386
= 3777 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
= 3768 3778
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3785 3792
imp 3776 3793
+ 283 523
= 3795 535
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
= 3795 526
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 533 3809
imp 3802 3810
all 3811
spec 521 1 984
spec 520 5 3813
spec 3812 17 3814
spec 3794 0 3815
+ 122 70
= 3752 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
= 478 3769
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3785 3831
spec 545 1 984
spec 544 17 3833
spec 3832 5 3834
+ 283 1495
+ 17 2137
= 3836 3837
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 3785
imp 1114 3845
= 386 769
imp 3847 89
all 3848
imp 3849 89
+ 122 2301
+ 17 2180
= 3851 3852
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 533
imp 3850 3860
all 3861
spec 555 1 984
spec 554 122 3863
spec 3862 17 3864
spec 3846 5 3865
mp 565 984 984
intro 3867
intro 3868
mp 567 984 3869
intro 3870
dne 3871
mp 291 984 984
intro 3873
intro 3874
mp 564 3872 3875
intro 3876
dne 3877
mp 291 3866 3878
mp 500 3879 984
mp 3824 3835 3880
mp 3767 3816 3881
spec 558 1 984
spec 557 17 3883
mp 295 984 984
intro 3885
intro 3886
mp 567 984 3887
intro 3888
dne 3889
mp 295 3884 3890
mp 3759 3882 3891
mp 3749 3751 3892
mp 270 984 3893
mp 291 984 3878
imp 773 295
imp 287 3896
all 3897
imp 3898 89
imp 1114 3899
imp 3900 89
imp 3901 89
imp 278 3902
mp 3901 984 984
intro 3904
intro 3905
mp 3903 984 3906
intro 3907
dne 3908
mp 3898 984 984
intro 3910
intro 3911
mp 3900 3909 3912
intro 3913
dne 3914
spec 3897 1 3915
+ 283 69
= 3917 3742
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
spec 487 122 3750
= 3917 3760
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
+ 769 158
= 3933 3769
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
= 3933 3778
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3785 3947
imp 3940 3948
+ 928 523
= 3950 535
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
= 3950 526
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 533 3964
imp 3957 3965
all 3966
spec 520 122 3813
spec 3967 17 3968
spec 3949 0 3969
+ 283 70
= 3752 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
spec 3832 122 3834
= 70 769
imp 3980 89
all 3981
imp 3982 89
= 2302 3852
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3990 3785
imp 3983 3991
= 386 928
imp 3993 89
all 3994
imp 3995 89
+ 122 2322
+ 17 2324
= 3997 3998
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 4005 533
imp 3996 4006
all 4007
spec 554 137 3863
spec 4008 17 4009
spec 3992 122 4010
mp 287 4011 984
+ 137 2137
= 3836 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
+ 769 2301
= 4021 3852
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
+ 17 2301
+ 769 2180
= 4029 4030
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4028 4037
+ 17 2322
= 4039 2325
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4005 4046
all 4047
spec 545 137 984
spec 4048 122 4049
spec 4038 17 4050
mp 4020 4051 984
mp 2298 4012 4052
mp 3978 3979 4053
mp 3932 3970 4054
mp 295 3884 984
mp 3759 4055 4056
mp 3924 3925 4057
mp 291 3916 4058
mp 287 4059 984
intro 4060
intro 4061
gen 4062
mp 570 3895 4063
intro 4064
mp 573 3894 4065
intro 4066
intro 4067
intro 4068
gen 4069
gen 4070
gen 4071
gen 4072
mp 582 3740 4073
intro 4074
+ 0 525
= 524 4076
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
+ 17 2457
= 4084 479
imp 4085 89
all 4086
imp 4087 89
spec 4081 0 984
+ 5 2450
= 4090 3742
spec 4086 1 984
= 4084 1
= 158 1
+ 0 158
= 1 4095
= 4095 1
+ 0 1222
spec 3 1222 984
= 4095 2
refl 3742
law 4101
subst 4100 70 1222 1229 4102
subst 4097 4098 1222 4099 4103
subst 4096 3742 1222 4104 4102
subst 4094 1222 3742 4105 1229
subst 1225 70 5 984 1231
subst 662 70 3742 4106 4107
+ 5 0
add0 5
law 4110
= 4084 25
refl 4090
law 4113
subst 4112 2450 0 2466 4114
subst 4093 4109 5 4111 4115
subst 4093 5 3742 4108 4116
mp 4091 4092 4117
intro 4118
mp 4088 4089 4119
intro 4120
mp 4083 984 4121
intro 4122
gen 4123
mp 255 984 4124
intro 4125
dne 4126
intro 4127
gen 4128
gen 4129
mp 559 4075 4130
intro 4131
+ 122 2137
= 2290 4133
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
+ 137 2180
= 2302 4141
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
+ 769 2322
+ 283 2324
= 4149 4150
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
* 928 588
+ 283 4158
= 4159 4141
imp 4160 89
all 4161
imp 4162 89
spec 4155 69 984
* 769 69
+ 137 4165
* 769 70
+ 122 4167
= 4166 4168
spec 4161 70 984
= 4159 1
* 1034 5
+ 137 4172
* 928 122
* 4174 17
+ 283 4175
= 4176 1
+ 283 1034
= 4178 1
= 2290 1
+ 122 1494
* 4174 5
+ 137 4182
= 4183 1
* 17 769
* 1 4185
+ 4186 122
* 928 158
+ 137 4188
= 1 4189
= 4189 1
+ 122 4186
= 138 3131
spec 15 122 984
spec 4193 4186 4194
= 4189 138
= 4188 1
* 769 1222
* 928 1375
= 4199 1
* 1 1034
* 5 4174
= 4202 59
* 1 928
= 2180 4204
spec 66 769 984
spec 4205 17 4206
refl 4201
law 4208
subst 4203 1034 4185 4207 4209
* 1 769
* 4211 17
* 5 928
* 4213 1
* 5 2180
= 4214 4215
spec 85 769 1768
spec 4216 17 4217
* 2137 17
* 2301 122
= 4220 1226
spec 4205 1 4206
refl 4219
law 4223
subst 4221 2137 4211 4222 4224
= 1 4220
* 2301 1
* 928 59
= 4227 4228
* 2322 1
* 958 59
= 4230 4231
all 4232
spec 86 769 984
spec 4233 1 4234
spec 4229 17 4235
subst 4226 4219 4198 4236 4224
subst 4200 4219 4212 4225 4237
subst 4200 4212 4201 4218 4238
subst 4200 4201 4186 4210 4239
= 4188 2180
refl 4167
law 4242
subst 4241 70 1222 1229 4243
subst 4197 4198 4186 4240 4244
refl 4168
law 4246
subst 4196 4167 4186 4245 4247
subst 4191 4192 4187 4195 4248
subst 4190 4168 4187 4249 4247
= 4183 138
= 4182 1
* 4185 1
* 122 928
* 4254 5
= 4255 1
* 17 4211
* 122 4213
= 4258 1
* 1222 769
spec 1794 769 1795
* 70 769
* 158 928
= 4263 4204
refl 4262
law 4265
subst 4264 70 1222 1229 4266
= 1 4263
spec 1674 769 1805
subst 4268 4262 4257 4269 4266
subst 4259 4262 4260 4267 4270
subst 4259 4260 4186 4261 4271
* 17 2137
* 122 2301
= 4274 386
refl 4273
law 4276
subst 4275 2137 4211 4222 4277
* 4254 1
* 122 2180
= 4279 4280
spec 1803 769 1804
spec 4281 1 4282
subst 4256 4273 4257 4278 4283
subst 4256 4257 4186 4272 4284
= 4182 64
refl 1494
law 4287
subst 4286 1034 4185 4207 4288
subst 4252 4253 4186 4285 4289
refl 4181
law 4291
subst 4251 1494 4186 4290 4292
subst 4184 4192 4187 4195 4293
subst 4184 4187 4168 4250 4294
+ 137 64
= 2290 4296
= 1 4174
refl 1034
law 4299
subst 4298 1034 283 984 4300
refl 493
law 4302
subst 4297 283 1034 4301 4303
subst 4180 4181 4168 4295 4304
subst 4179 493 4168 4305 984
+ 283 1222
= 4176 4307
refl 4173
law 4309
subst 4308 1034 283 984 4310
subst 4177 491 4168 4306 4311
* 5 4185
+ 4313 137
= 1 4176
+ 137 4313
= 2994 3134
spec 15 137 984
spec 4317 4313 4318
= 4176 2994
= 4175 1
* 4185 5
* 4254 17
= 4323 1
* 5 769
* 17 4325
* 17 928
* 122 4327
= 4328 1
* 1265 769
= 1787 1810
spec 1675 17 1676
spec 4331 769 4332
* 69 769
* 588 928
= 4335 4204
spec 1227 5 1228
refl 4334
law 4338
subst 4336 69 1265 4337 4339
= 1 4335
= 746 1746
spec 1803 5 1804
spec 4342 769 4343
subst 4341 4334 4326 4344 4339
subst 4329 4334 4330 4340 4345
subst 4329 4330 4313 4333 4346
* 17 1495
* 928 17
* 122 4349
= 4350 386
spec 4205 5 4206
refl 4348
law 4353
subst 4351 1495 4325 4352 4354
spec 4281 5 4282
subst 4324 4348 4326 4355 4356
subst 4324 4326 4313 4347 4357
= 4175 1222
refl 4172
law 4360
subst 4359 1034 4185 4207 4361
subst 4321 4322 4313 4358 4362
subst 4320 4172 4313 4363 4310
subst 4177 4316 4314 4319 4364
subst 4315 4173 4314 4365 4310
= 4159 2994
= 4158 1
* 769 1265
* 928 793
= 4370 1
* 5 1034
* 17 4174
= 4373 70
refl 4372
law 4375
subst 4374 1034 4185 4207 4376
* 4325 17
* 4327 1
* 17 2180
= 4379 4380
spec 1675 769 1676
spec 4381 17 4382
* 1495 17
* 4349 122
= 4385 1226
refl 4384
law 4387
subst 4386 1495 4325 4352 4388
= 1 4385
* 4349 1
* 928 70
= 4391 4392
spec 4233 5 4234
spec 4393 17 4394
subst 4390 4384 4369 4395 4388
subst 4371 4384 4378 4389 4396
subst 4371 4378 4372 4383 4397
subst 4371 4372 4313 4377 4398
= 4158 2180
refl 4165
law 4401
subst 4400 69 1265 4337 4402
subst 4368 4369 4313 4399 4403
refl 4166
law 4405
subst 4367 4165 4313 4404 4406
subst 4171 4316 4314 4319 4407
subst 4171 4314 4173 4366 4408
subst 4171 4173 4168 4312 4409
mp 4169 4170 4410
intro 4411
mp 4163 4164 4412
intro 4413
mp 4157 984 4414
intro 4415
gen 4416
mp 496 984 4417
intro 4418
dne 4419
mp 4148 984 4420
intro 4421
gen 4422
mp 499 984 4423
intro 4424
dne 4425
mp 4140 984 4426
intro 4427
gen 4428
mp 549 984 4429
intro 4430
dne 4431
intro 4432
intro 4433
gen 4434
gen 4435
gen 4436
gen 4437
mp 556 4132 4438
intro 4439
spec 2296 1 984
= 526 524
spec 2284 5 984
+ 137 1487
= 1 4444
refl 524
law 4446
subst 4445 524 526 984 4447
mp 4442 4443 4448
intro 4449
mp 2286 4441 4450
intro 4451
mp 2298 984 4452
intro 4453
gen 4454
mp 529 984 4455
intro 4456
dne 4457
mp 2289 984 4458
intro 4459
gen 4460
mp 532 984 4461
intro 4462
dne 4463
intro 4464
gen 4465
gen 4466
gen 4467
mp 546 4440 4468
intro 4469
= 3836 4133
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
= 4021 4141
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
+ 928 2322
= 4485 4150
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
* 2806 5
+ 958 4493
* 2806 1
+ 769 4495
= 4494 4496
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
* 958 143
+ 928 4504
= 4505 4150
imp 4506 89
all 4507
imp 4508 89
spec 4501 145 984
* 928 145
+ 769 4511
* 928 25
+ 137 4513
= 4512 4514
spec 4507 25 984
= 4505 1
+ 769 4174
+ 4518 2301
* 958 137
+ 928 4520
* 958 17
+ 4521 4522
= 4523 1
+ 283 4349
+ 4525 2301
+ 769 2811
+ 4527 4522
= 4528 1
+ 2302 4349
+ 769 4522
+ 4531 2811
= 4532 1
+ 4141 4349
+ 283 2322
+ 4535 2811
= 4536 1
+ 4327 137
+ 4204 4538
* 958 145
+ 283 4540
= 1 4541
= 4541 1
+ 4204 4327
+ 137 4544
* 5 958
* 122 958
+ 4546 4547
+ 283 4548
= 4549 1
+ 137 4327
+ 4204 4551
+ 283 4547
+ 4546 4553
+ 4546 1
= 4554 4555
spec 4317 4327 4318
refl 4552
law 4558
subst 4556 4551 4538 4557 4559
+ 283 4555
+ 4546 2994
= 4561 4562
+ 769 8
+ 5 2999
= 4564 4565
all 4566
spec 34 137 984
spec 4567 4204 4568
spec 4563 4327 4569
subst 4550 4552 4539 4560 4570
= 4541 2994
= 4540 1
* 928 42
+ 5 122
* 958 4575
= 4576 1
+ 2180 4349
+ 2322 2811
= 4579 1
+ 4204 4349
+ 4546 2811
= 4582 4555
* 1 958
= 2324 4584
spec 66 928 984
spec 4585 17 4586
refl 4581
law 4588
subst 4583 4349 4327 4587 4589
+ 1 2811
= 4579 4591
spec 4585 1 4586
refl 4578
law 4594
subst 4592 2180 4204 4593 4595
subst 4580 4581 4544 4590 4596
* 958 8
+ 2322 2324
= 4598 4599
* 2806 8
+ 4493 4495
= 4601 4602
all 4603
spec 74 928 984
spec 4604 1 4605
spec 4600 17 4606
subst 4577 4578 4544 4597 4607
= 4540 2324
+ 1 122
= 123 4610
spec 15 17 984
spec 4611 1 4612
refl 4513
law 4614
subst 4609 25 42 4613 4615
subst 4573 4574 4544 4608 4616
refl 4514
law 4618
subst 4572 4513 4544 4617 4619
subst 4543 4545 4539 4571 4620
subst 4542 4514 4539 4621 4619
+ 4204 137
+ 4623 4327
+ 4546 283
+ 4625 4547
= 4626 1
+ 4625 1
= 4628 4562
* 17 2806
+ 4630 5
+ 4631 1
+ 4630 8
= 4632 4633
all 4634
spec 23 4204 984
spec 4635 137 4636
spec 4629 4327 4637
subst 4627 4552 4539 4560 4638
+ 4623 4349
+ 4625 2811
= 4641 4628
refl 4640
law 4643
subst 4642 4349 4327 4587 4644
= 4536 4591
= 4535 1
+ 137 4204
spec 4317 4204 4318
= 4535 2994
refl 4141
law 4651
subst 4650 2180 4204 4593 4652
subst 4647 4648 4623 4649 4653
refl 4534
law 4655
subst 4646 4141 4623 4654 4656
subst 4537 4640 4624 4645 4657
subst 4537 4624 4539 4639 4658
subst 4537 4539 4514 4622 4659
= 4532 4591
refl 4530
law 4662
subst 4661 2302 4141 984 4663
subst 4533 4534 4514 4660 4664
+ 4327 283
+ 4213 4666
= 1 4532
+ 4213 283
+ 4669 4327
* 17 958
+ 4671 769
+ 4672 4547
= 4673 1
+ 283 4327
+ 4213 4675
+ 769 4547
+ 4671 4677
+ 4671 1
= 4678 4679
+ 1 769
= 2999 4681
spec 15 283 984
spec 4682 4327 4683
refl 4676
law 4685
subst 4680 4675 4666 4684 4686
+ 4672 1
+ 4671 2999
= 4688 4689
* 122 2806
+ 4691 5
+ 4692 1
+ 4691 8
= 4693 4694
all 4695
spec 23 4213 984
spec 4696 283 4697
spec 4690 4327 4698
subst 4674 4676 4667 4687 4699
+ 4669 4349
+ 4672 2811
= 4702 4688
refl 4701
law 4704
subst 4703 4349 4327 4587 4705
= 4531 1
+ 283 4213
spec 4682 4213 4683
= 4531 2999
spec 4585 5 4586
refl 2302
law 4712
subst 4710 2301 4213 4711 4713
subst 4707 4708 4669 4709 4714
subst 4661 2302 4669 4715 4663
subst 4533 4701 4670 4706 4716
subst 4533 4670 4667 4700 4717
subst 4668 4530 4667 4718 4663
+ 4666 4213
+ 4547 769
+ 4721 4671
= 4722 1
+ 4327 4669
+ 4547 4679
+ 4547 1
+ 4671 4726
= 4725 4727
* 137 2806
+ 4729 8
+ 4729 1
+ 5 4731
= 4730 4732
all 4733
spec 34 4327 984
spec 4734 4213 4735
spec 4728 283 4736
+ 4327 4708
+ 769 4671
+ 4547 4739
= 4740 4726
refl 4738
law 4742
subst 4741 4708 4669 4709 4743
+ 4721 1
+ 4547 2999
= 4745 4746
+ 4729 5
+ 4748 1
= 4749 4730
all 4750
spec 23 4327 984
spec 4751 283 4752
spec 4747 4213 4753
subst 4723 4738 4724 4744 4754
subst 4723 4724 4667 4737 4755
+ 4666 2301
+ 4721 4522
= 4758 4745
refl 4757
law 4760
subst 4759 2301 4213 4711 4761
+ 1 4522
= 4528 4763
= 4527 1
= 4527 2999
refl 4525
law 4767
subst 4766 4349 4327 4587 4768
subst 4765 4675 4666 4684 4769
refl 4526
law 4771
subst 4764 4525 4666 4770 4772
subst 4529 4757 4720 4762 4773
subst 4529 4720 4667 4756 4774
subst 4529 4667 4530 4719 4775
subst 4529 4530 4514 4665 4776
= 4523 4763
refl 4519
law 4779
subst 4778 4518 4525 984 4780
subst 4524 4526 4514 4777 4781
+ 4254 769
+ 4213 4783
= 1 4523
+ 4783 4213
* 137 958
+ 4787 928
+ 4788 4671
= 4789 1
+ 4213 769
+ 4254 4791
+ 4787 4679
+ 4787 1
+ 4671 4794
= 4793 4795
* 283 2806
+ 4797 8
+ 4797 1
+ 5 4799
= 4798 4800
all 4801
spec 34 4254 984
spec 4802 4213 4803
spec 4796 769 4804
+ 769 4213
+ 4254 4806
+ 928 4671
+ 4787 4808
= 4809 4794
+ 928 1
+ 1 928
= 4811 4812
spec 15 769 984
spec 4813 4213 4814
refl 4807
law 4816
subst 4810 4806 4791 4815 4817
+ 4788 1
+ 4787 4811
= 4819 4820
+ 4797 5
+ 4822 1
= 4823 4798
all 4824
spec 23 4254 984
spec 4825 769 4826
spec 4821 4213 4827
subst 4790 4807 4792 4818 4828
subst 4790 4792 4784 4805 4829
+ 4783 2301
+ 4788 4522
= 4832 4819
refl 4831
law 4834
subst 4833 2301 4213 4711 4835
= 4521 1
+ 769 4254
spec 4813 4254 4814
= 4521 4811
spec 4585 122 4586
refl 4518
law 4842
subst 4840 4174 4254 4841 4843
subst 4837 4838 4783 4839 4844
subst 4778 4518 4783 4845 4780
subst 4524 4831 4786 4836 4846
subst 4524 4786 4784 4830 4847
subst 4785 4519 4784 4848 4780
+ 4213 4254
+ 769 4850
+ 4671 4787
+ 928 4852
= 4853 1
+ 4213 4838
+ 928 4787
+ 4671 4856
= 4857 4679
refl 4855
law 4859
subst 4858 4838 4783 4839 4860
+ 928 4679
+ 4671 4811
= 4862 4863
+ 958 8
+ 958 1
+ 5 4866
= 4865 4867
all 4868
spec 34 769 984
spec 4869 4213 4870
spec 4864 4254 4871
subst 4854 4855 4784 4861 4872
= 4505 4811
= 4504 1
* 928 4575
+ 17 137
* 958 4877
= 4878 1
+ 2301 4174
+ 4522 4520
= 4881 1
+ 4213 4174
+ 4671 4520
= 4884 4679
refl 4883
law 4886
subst 4885 4174 4254 4841 4887
+ 1 4520
= 4881 4889
refl 4880
law 4891
subst 4890 2301 4213 4711 4892
subst 4882 4883 4850 4888 4893
* 958 25
+ 4522 2324
= 4895 4896
spec 4604 5 4605
spec 4897 122 4898
subst 4879 4880 4850 4894 4899
= 4504 2324
spec 4193 5 4194
refl 4511
law 4903
subst 4901 145 4575 4902 4904
subst 4875 4876 4850 4900 4905
refl 4512
law 4907
subst 4874 4511 4850 4906 4908
subst 4517 4851 4784 4873 4909
subst 4517 4784 4519 4849 4910
subst 4517 4519 4514 4782 4911
mp 4515 4516 4912
intro 4913
mp 4509 4510 4914
intro 4915
mp 4503 984 4916
intro 4917
gen 4918
mp 4144 984 4919
intro 4920
dne 4921
mp 4492 984 4922
intro 4923
gen 4924
mp 4147 984 4925
intro 4926
dne 4927
mp 4484 984 4928
intro 4929
gen 4930
mp 496 984 4931
intro 4932
dne 4933
mp 4477 984 4934
intro 4935
gen 4936
mp 499 984 4937
intro 4938
dne 4939
intro 4940
intro 4941
gen 4942
gen 4943
gen 4944
gen 4945
mp 522 4470 4946
intro 4947
+ 122 156
= 525 4949
imp 4950 89
all 4951
imp 4952 89
= 525 156
imp 4954 89
all 4955
imp 4956 89
+ 137 5
= 492 4958
imp 4959 89
all 4960
imp 4961 89
= 492 137
imp 4963 89
all 4964
imp 4965 89
imp 4962 4966
imp 1118 4967
= 2137 5
imp 4969 89
all 4970
imp 4971 89
= 2137 18
imp 4973 89
all 4974
imp 4975 89
= 2137 17
imp 4977 89
all 4978
imp 4979 89
imp 4976 4980
imp 4972 4981
all 4982
spec 476 122 984
spec 4983 17 4984
spec 4968 158 4985
= 158 158
spec 4955 5 984
refl 158
law 4989
mp 4987 4988 4990
intro 4991
mp 4957 4986 4992
= 386 478
spec 4951 1 984
= 523 1
= 1 4949
refl 478
law 4998
subst 4997 478 479 984 4999
+ 0 523
= 1 5001
= 5001 1
+ 0 1226
spec 3 1226 984
= 5001 2
refl 479
law 5007
subst 5006 386 1226 1774 5008
subst 5003 5004 1226 5005 5009
subst 5002 479 1226 5010 5008
subst 4996 1226 479 5011 1774
subst 4996 479 478 5000 5012
mp 4994 4995 5013
intro 5014
mp 4953 4993 5015
mp 550 984 5016
intro 5017
gen 5018
mp 482 984 5019
intro 5020
dne 5021
mp 459 984 5022
intro 5023
gen 5024
mp 485 984 5025
intro 5026
dne 5027
intro 5028
gen 5029
gen 5030
mp 489 4948 5031
intro 5032
+ 5 17
= 386 5034
imp 5035 89
all 5036
imp 5037 89
= 525 18
imp 5039 89
all 5040
imp 5041 89
imp 5042 1429
imp 1846 5043
= 492 18
imp 5045 89
all 5046
imp 5047 89
imp 5048 1118
imp 1435 5049
all 5050
spec 471 17 984
spec 5051 1 5052
spec 5044 5 5053
mp 467 5054 984
spec 2594 1 2595
subst 1429 8 13 5056 984
mp 5038 5055 5057
intro 5058
intro 5059
gen 5060
gen 5061
gen 5062
mp 477 5033 5063
intro 5064
+ 122 17
= 525 5066
imp 5067 89
all 5068
+ 137 122
+ 5070 1
= 5071 137
imp 5072 89
all 5073
imp 5074 89
spec 102 137 984
subst 4972 0 17 3722 5076
intro 5077
= 123 0
imp 5079 89
all 5080
imp 5081 89
spec 323 17 984
+ 122 137
+ 5084 1
+ 0 137
= 5085 5086
imp 5087 89
all 5088
imp 5089 89
+ 4958 1
+ 0 5
= 5091 5092
imp 5093 89
all 5094
imp 5095 89
= 138 0
imp 5097 89
all 5098
imp 5099 89
imp 5096 5100
+ 283 5
+ 5102 1
= 5103 18
imp 5104 89
all 5105
imp 5106 89
= 2994 17
imp 5108 89
all 5109
imp 5110 89
imp 5107 5111
all 5112
spec 176 17 984
spec 5113 0 5114
spec 5101 122 5115
= 5071 5086
imp 5117 89
all 5118
imp 5119 89
= 5085 5070
imp 5121 89
all 5122
imp 5123 89
+ 137 283
+ 5125 1
+ 283 137
= 5126 5127
imp 5128 89
all 5129
imp 5130 89
+ 5127 1
= 5132 5
imp 5133 89
all 5134
imp 5135 89
= 5126 5
imp 5137 89
all 5138
imp 5139 89
imp 5136 5140
imp 5131 5141
+ 0 122
+ 283 769
+ 5144 1
= 5145 17
imp 5146 89
all 5147
imp 5148 89
= 5145 5
imp 5150 89
all 5151
imp 5152 89
imp 118 5153
imp 5149 5154
all 5155
+ 17 122
spec 135 5157 984
spec 5156 5066 5158
spec 5142 5143 5159
= 5157 5066
= 5084 1
imp 5162 5140
spec 120 5157 984
spec 5163 5066 5164
= 1 5070
spec 4193 17 4194
refl 5066
law 5168
subst 5166 5066 5157 5167 5169
mp 5161 5165 5170
mp 5124 5160 5171
= 138 5086
imp 5173 89
all 5174
imp 5175 89
= 5132 283
imp 5177 89
all 5178
imp 5179 89
= 2994 5
imp 5181 89
all 5182
imp 5183 89
imp 5184 5136
imp 5180 5185
+ 769 283
+ 5187 1
= 5188 17
imp 5189 89
all 5190
imp 5191 89
= 5188 5
imp 5193 89
all 5194
imp 5195 89
imp 118 5196
imp 5192 5197
all 5198
spec 135 5066 984
spec 5199 122 5200
spec 5186 5143 5201
mp 5075 5202 984
= 122 5143
= 137 1
imp 5205 5184
spec 120 122 984
spec 5206 5143 5207
= 1 5086
spec 3 122 984
refl 5143
law 5211
subst 5209 5143 122 5210 5212
mp 5204 5208 5213
mp 5176 5203 5214
mp 5120 5172 5215
mp 5090 5116 5216
mp 5082 5083 5217
mp 379 5078 5218
intro 5219
= 2746 137
imp 5221 89
all 5222
imp 5223 89
= 5071 490
imp 5225 89
all 5226
imp 5227 89
= 5132 1034
imp 5229 89
all 5230
imp 5231 89
+ 1034 1
= 5233 5
imp 5234 89
all 5235
imp 5236 89
imp 5237 5136
imp 5232 5238
spec 5199 525 5200
spec 5239 122 5240
= 5066 525
= 5070 1
imp 5243 5136
spec 120 5066 984
spec 5244 525 5245
= 1 490
refl 525
law 5248
subst 5247 525 5066 984 5249
mp 5242 5246 5250
mp 5228 5241 5251
= 2522 137
imp 5253 89
all 5254
imp 5255 89
= 2746 1487
imp 5257 89
all 5258
imp 5259 89
* 769 122
= 5233 5261
imp 5262 89
all 5263
imp 5264 89
+ 5261 1
= 5266 5
imp 5267 89
all 5268
imp 5269 89
imp 5270 5237
imp 5265 5271
+ 4174 1
= 5273 17
imp 5274 89
all 5275
imp 5276 89
= 5273 5
imp 5278 89
all 5279
imp 5280 89
imp 118 5281
imp 5277 5282
all 5283
spec 135 525 984
spec 5284 523 5285
spec 5272 122 5286
= 2994 283
imp 5288 89
all 5289
imp 5290 89
= 2999 769
imp 5292 89
all 5293
imp 5294 89
= 5233 1495
imp 5296 89
all 5297
imp 5298 89
imp 118 5299
imp 5295 5300
= 4811 928
imp 5302 89
all 5303
imp 5304 89
+ 4349 1
= 5306 2301
imp 5307 89
all 5308
imp 5309 89
imp 118 5310
imp 5305 5311
all 5312
= 4866 122
imp 5314 89
all 5315
imp 5316 89
+ 4522 1
= 5318 158
imp 5319 89
all 5320
imp 5321 89
imp 118 5322
imp 5317 5323
all 5324
all 5325
spec 167 137 984
spec 5326 137 5327
spec 5313 1 5328
spec 5301 5 5329
spec 107 137 984
mp 5291 5330 5331
mp 214 5332 3585
mp 5260 5287 5333
= 523 122
= 1487 1
imp 5336 5270
spec 120 523 984
spec 5337 122 5338
mp 5335 5339 984
mp 5256 5334 5340
mp 5224 5252 5341
mp 5075 5220 5342
mp 1850 984 5343
intro 5344
= 2137 137
imp 5346 89
all 5347
imp 5348 89
spec 5347 1 984
= 2282 5070
+ 1 1495
= 5352 3131
= 1495 137
imp 5353 5354
+ 1 4349
= 5356 13
= 4349 5
imp 5357 5358
all 5359
spec 46 492 984
spec 5360 122 5361
spec 5355 137 5362
= 3836 1
+ 1487 492
+ 5261 1495
= 5366 1
* 283 25
* 769 145
= 5369 1
= 5369 2137
refl 5368
law 5372
subst 5371 25 5 984 5373
subst 5370 490 5070 984 5374
= 1 5369
* 769 123
+ 5261 2137
= 5377 5378
* 928 8
+ 2301 2180
= 5380 5381
all 5382
spec 74 283 984
spec 5383 17 5384
spec 5379 1 5385
subst 5376 5368 5365 5386 5373
subst 5367 5368 5070 5375 5387
= 3836 5352
= 1 5261
refl 1487
law 5391
subst 5390 1487 137 984 5392
refl 2282
law 5394
subst 5389 137 1487 5393 5395
subst 5364 5365 5070 5388 5396
mp 5351 5363 5397
mp 1847 5350 5398
intro 5399
mp 5349 984 5400
intro 5401
gen 5402
mp 117 984 5403
intro 5404
dne 5405
mp 1850 984 5406
intro 5407
mp 210 5345 5408
intro 5409
dne 5410
mp 1850 984 5411
intro 5412
gen 5413
mp 5069 984 5414
intro 5415
dne 5416
mp 1846 984 5417
intro 5418
gen 5419
mp 458 984 5420
intro 5421
dne 5422
intro 5423
intro 5424
gen 5425
gen 5426
gen 5427
mp 472 5065 5428
intro 5429
mp 440 984 984
intro 5431
intro 5432
mp 442 984 5433
intro 5434
dne 5435
mp 270 984 984
intro 5437
intro 5438
mp 439 5436 5439
intro 5440
dne 5441
mp 270 984 5442
mp 442 984 3887
intro 5444
dne 5445
mp 295 984 5446
mp 301 984 984
intro 5448
intro 5449
mp 303 984 5450
intro 5451
dne 5452
mp 298 984 984
intro 5454
intro 5455
mp 300 5453 5456
intro 5457
dne 5458
spec 297 1 5459
mp 291 5460 984
mp 295 5461 984
intro 5462
intro 5463
gen 5464
mp 445 5447 5465
intro 5466
mp 448 5443 5467
intro 5468
intro 5469
gen 5470
gen 5471
gen 5472
mp 455 5430 5473
intro 5474
+ 17 51
+ 5476 1
+ 5 51
= 5477 5478
imp 5479 89
all 5480
imp 5481 89
= 5091 18
imp 5483 89
all 5484
imp 5485 89
= 138 17
imp 5487 89
all 5488
imp 5489 89
imp 5486 5490
all 5491
spec 176 5 984
spec 5492 1 5493
spec 174 51 5494
= 179 5478
imp 5496 89
all 5497
imp 5498 89
= 5477 178
imp 5500 89
all 5501
imp 5502 89
+ 122 51
+ 5504 1
= 5505 342
imp 5506 89
all 5507
imp 5508 89
= 5505 5
imp 5510 89
all 5511
imp 5512 89
imp 2042 5513
imp 5509 5514
+ 1 51
+ 137 51
+ 5517 1
= 5518 17
imp 5519 89
all 5520
imp 5521 89
= 5518 5
imp 5523 89
all 5524
imp 5525 89
imp 118 5526
imp 5522 5527
all 5528
spec 135 5478 984
spec 5529 6 5530
spec 5515 5516 5531
= 5478 6
= 5476 1
imp 5534 5513
spec 120 5478 984
spec 5535 6 5536
+ 51 5
= 1 178
= 178 1
spec 2594 51 2595
= 1 5476
s 4109
+ 17 0
s 5544
= 5545 203
refl 5543
law 5547
subst 5546 4109 5 4111 5548
addS 5 0
law 5550
subst 5534 5543 6 5549 5551
refl 5478
law 5553
subst 5542 5478 6 5552 5554
subst 5540 5478 5538 5541 5555
refl 6
law 5557
subst 5539 6 5538 5556 5558
subst 5534 5538 6 5559 5541
mp 5533 5537 5560
mp 5503 5532 5561
= 7 5478
imp 5563 89
all 5564
imp 5565 89
imp 196 2042
imp 3016 5567
= 620 17
imp 5569 89
all 5570
imp 5571 89
imp 118 2949
imp 5572 5573
all 5574
spec 135 6 984
spec 5575 203 5576
spec 5568 5516 5577
mp 183 5578 984
= 203 5516
= 6 1
imp 5581 196
spec 120 203 984
spec 5582 5516 5583
= 1 5478
spec 15 1 984
spec 14 51 5586
refl 5516
law 5588
subst 5585 5516 241 5587 5589
= 5478 1
+ 1 0
s 5592
= 5543 203
add0 1
law 5595
refl 5593
law 5597
subst 5594 5592 1 5596 5598
addS 1 0
law 5600
subst 5591 5593 203 5599 5601
subst 5585 5516 203 5602 5589
subst 5581 5516 241 5587 5603
subst 5581 241 5516 5590 5604
mp 5580 5584 5605
mp 5566 5579 5606
mp 5499 5562 5607
mp 5482 5495 5608
intro 5609
gen 5610
gen 5611
mp 434 5475 5612
intro 5613
imp 398 89
all 5615
imp 5616 89
imp 2514 89
all 5618
imp 5619 89
spec 5618 1 984
imp 593 2514
imp 660 2546
all 5623
imp 2642 2573
all 5625
all 5626
spec 402 122 984
spec 5627 17 5628
spec 5624 5 5629
spec 5622 1 5630
mp 369 5631 984
mp 398 5621 5632
intro 5633
mp 5620 984 5634
intro 5635
gen 5636
mp 371 984 5637
intro 5638
dne 5639
mp 5617 984 5640
intro 5641
gen 5642
mp 374 3622 5643
intro 5644
dne 5645
mp 429 984 5646
intro 5647
= 5 5
imp 201 5649
+ 59 17
= 5651 17
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
imp 196 5656
imp 5657 89
imp 245 5658
imp 5659 89
imp 5650 5660
imp 5661 89
spec 427 5 984
intro 1604
mp 5650 984 5664
mp 5659 5665 3689
intro 5666
mp 5662 5663 5667
intro 5668
mp 429 984 5669
intro 5670
mp 202 5648 5671
intro 5672
dne 5673
gen 5674
gen 5675
mp 431 5614 5676
intro 5677
mp 381 984 3726
mp 364 984 3717
spec 389 5 984
mp 368 984 2657
intro 5682
dne 5683
mp 366 5681 5684
intro 5685
mp 391 5680 5686
intro 5687
intro 5688
mp 395 5679 5689
intro 5690
intro 5691
gen 5692
gen 5693
gen 5694
gen 5695
mp 403 5678 5696
intro 5697
spec 335 1 984
mp 245 5699 984
imp 2417 89
all 5701
imp 5702 89
imp 2430 89
all 5704
imp 5705 89
subst 405 5 203 984 1604
= 7 178
imp 5708 89
all 5709
imp 5710 89
+ 3032 5
= 5712 137
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
imp 5711 5717
imp 5718 89
imp 5719 89
all 5720
spec 359 1 984
spec 358 17 5722
+ 3044 1
= 5724 283
imp 5725 89
imp 2022 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
= 7 621
imp 5735 89
all 5736
imp 5737 89
+ 626 1
= 5739 769
imp 5740 89
imp 5738 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
spec 5747 1 984
= 179 342
imp 5751 89
all 5752
imp 5753 89
imp 5754 5714
imp 5755 89
spec 5729 5 984
mp 5754 984 984
mp 5713 5758 984
intro 5759
mp 5756 5757 5760
intro 5761
mp 5731 5750 5762
intro 5763
mp 5749 984 5764
intro 5765
gen 5766
mp 5715 984 5767
intro 5768
dne 5769
intro 5770
mp 5716 984 984
intro 5772
intro 5773
mp 5718 984 5774
intro 5775
dne 5776
mp 5716 5771 5777
intro 5778
mp 5711 984 984
intro 5780
intro 5781
mp 5718 984 5782
intro 5783
dne 5784
mp 5711 5779 5785
intro 5786
mp 5719 5787 984
mp 5734 984 5788
intro 5789
gen 5790
mp 5721 5723 5791
intro 5792
dne 5793
subst 5706 203 5 5707 5794
mp 5703 984 5795
intro 5796
gen 5797
mp 206 5700 5798
intro 5799
dne 5800
intro 5801
gen 5802
gen 5803
mp 378 5698 5804
intro 5805
= 348 178
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
imp 346 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 358 5816
all 5817
= 5712 0
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
imp 5711 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
ind 358
+ 58 0
= 5830 0
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
imp 340 5835
imp 5836 89
spec 5826 0 984
spec 340 1 984
mp 340 984 5839
* 203 0
+ 5841 0
= 5842 0
spec 5832 0 984
* 6 0
+ 5845 0
= 5846 1
mul0 203
law 5848
add0 5841
law 5850
subst 5847 5841 0 5849 5851
mp 5843 5844 5852
intro 5853
mp 5834 5840 5854
intro 5855
mp 5837 5838 5856
intro 5857
mp 5828 5829 5858
+ 629 5
= 5860 342
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
imp 2022 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
mp 352 984 984
intro 5871
intro 5872
mp 354 984 5873
intro 5874
dne 5875
* 621 1
+ 5877 5
= 5878 619
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
imp 5738 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
= 6 342
imp 5889 89
s 178
+ 5891 1
= 5892 619
imp 5893 89
all 5894
imp 5895 89
+ 629 178
= 5897 342
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
imp 5896 5902
imp 5903 89
spec 5886 6 984
= 179 619
imp 5906 89
all 5907
imp 5908 89
imp 5540 89
s 342
+ 5911 1
= 5912 5
imp 5913 89
all 5914
imp 5915 89
imp 5910 5916
imp 2042 5917
spec 220 6 984
spec 5918 342 5919
mp 5909 5920 984
mp 5890 5921 984
mp 5896 984 5922
+ 347 6
= 5924 178
spec 5899 1 984
+ 626 178
= 5927 1
s 348
+ 626 17
s 5930
= 5931 203
refl 5929
law 5933
subst 5932 348 17 984 5934
addS 347 5
law 5936
subst 5928 5929 178 5935 5937
mp 5925 5926 5938
intro 5939
mp 5901 5923 5940
intro 5941
mp 5904 5905 5942
intro 5943
mp 5888 984 5944
intro 5945
+ 629 0
= 5947 342
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
imp 2945 5952
imp 5953 89
spec 5886 0 984
spec 340 122 984
mp 2945 984 5956
* 342 203
+ 5958 0
= 5959 178
spec 5949 203 984
+ 3464 0
= 5962 1
+ 347 342
= 3307 1
+ 64 1
+ 64 178
= 5966 5967
= 1 619
subst 5539 6 342 984 5558
refl 342
law 5971
subst 5969 342 6 5970 5972
+ 58 6
refl 5974
law 5975
subst 5968 6 342 5973 5976
subst 5965 5924 178 5938 5977
mulS 342 1
law 5979
add0 5958
law 5981
subst 5963 5958 5964 5980 5982
subst 5963 5964 178 5978 5983
mp 5960 5961 5984
intro 5985
mp 5951 5957 5986
intro 5987
mp 5954 5955 5988
intro 5989
mp 5888 984 5990
intro 5991
mp 5890 5946 5992
intro 5993
dne 5994
mp 5888 984 5995
intro 5996
gen 5997
mp 351 5876 5998
intro 5999
dne 6000
intro 6001
mp 346 984 984
intro 6003
intro 6004
mp 354 984 6005
intro 6006
dne 6007
mp 346 6002 6008
mp 5870 984 6009
intro 6010
gen 6011
mp 357 984 6012
intro 6013
dne 6014
intro 6015
gen 6016
mp 5818 5859 6017
gen 6018
mp 360 5806 6019
intro 6020
gen 3713
mp 341 6021 6022
intro 6023
spec 208 1 984
mp 202 6025 3687
intro 6026
gen 6027
mp 336 6024 6028
intro 6029
mp 102 984 1611
spec 92 1 984
mp 92 984 6032
intro 984
intro 6034
gen 6035
mp 327 6033 6036
intro 6037
mp 330 6031 6038
intro 6039
gen 6040
mp 334 6030 6041
intro 6042
spec 224 1 984
spec 223 0 6044
mp 322 6045 984
mp 112 6046 3616
intro 6047
gen 6048
mp 324 6043 6049
intro 6050
imp 295 662
imp 467 6052
spec 273 5 984
spec 6053 1 6054
mp 310 984 984
intro 6056
intro 6057
mp 312 984 6058
intro 6059
dne 6060
mp 307 984 984
intro 6062
intro 6063
mp 309 6061 6064
intro 6065
dne 6066
spec 306 5 6067
mp 278 984 984
intro 6069
intro 6070
mp 303 984 6071
intro 6072
dne 6073
mp 278 6068 6074
mp 282 984 984
intro 6076
intro 6077
mp 300 5453 6078
intro 6079
dne 6080
mp 282 6075 6081
mp 256 6055 6082
mp 312 984 3875
intro 6084
dne 6085
mp 291 5460 6086
mp 309 6061 3887
intro 6088
dne 6089
mp 295 6087 6090
mp 270 6083 6091
intro 6092
intro 6093
gen 6094
gen 6095
gen 6096
gen 6097
mp 319 6051 6098
intro 6099
imp 3581 662
imp 131 6101
spec 224 5 984
spec 6102 1 6103
imp 202 131
imp 467 6105
spec 259 5 984
spec 6106 1 6107
mp 256 6108 984
mp 202 6109 984
mp 118 6104 6110
spec 259 1 984
spec 258 5 6112
mp 270 6113 984
mp 1327 6114 984
mp 214 6111 6115
mp 114 984 6116
intro 6117
subst 114 0 5 1605 984
intro 6119
= 48 17
imp 6121 89
all 6122
imp 6123 89
spec 265 5 984
subst 295 1 0 984 984
mp 6124 6125 6126
mp 404 6120 6127
subst 1980 1 5 6128 3591
mp 114 984 6129
intro 6130
mp 202 6118 6131
intro 6132
dne 6133
mp 114 984 6134
intro 6135
subst 662 0 1 3685 984
intro 6137
spec 265 1 984
subst 270 5 0 984 984
mp 264 6139 6140
mp 201 6138 6141
mp 114 984 6142
intro 6143
mp 1327 6136 6144
intro 6145
dne 6146
intro 6147
intro 6148
gen 6149
gen 6150
mp 274 6100 6151
intro 6152
spec 49 1 984
= 1 2675
refl 48
law 6156
subst 6155 48 5 984 6157
subst 662 48 0 6154 6158
mp 404 984 6159
intro 6160
gen 6161
mp 263 984 6162
intro 6163
dne 6164
intro 6165
gen 6166
mp 266 6153 6167
intro 6168
= 2410 17
imp 6170 89
all 6171
imp 6172 89
= 123 158
imp 6174 89
all 6175
imp 6176 89
= 138 156
imp 6178 89
all 6179
imp 6180 89
= 157 5
imp 6182 89
all 6183
imp 6184 89
imp 6185 2032
imp 6181 6186
imp 118 5184
imp 5111 6188
all 6189
spec 135 17 984
spec 6190 70 6191
spec 6187 5 6192
= 138 523
imp 6194 89
all 6195
imp 6196 89
imp 245 6197
spec 251 17 984
spec 6198 1 6199
mp 245 6200 3621
mp 6177 6193 6201
imp 4094 6185
spec 120 70 984
spec 6203 5 6204
mp 253 6205 984
mp 6173 6202 6206
intro 6207
= 158 386
subst 6209 1 0 984 1231
subst 4094 2450 0 2466 6210
subst 662 70 0 6211 4107
mp 404 984 6212
intro 6213
mp 202 6208 6214
mp 127 984 6215
intro 6216
gen 6217
mp 255 984 6218
intro 6219
dne 6220
intro 6221
intro 6222
gen 6223
gen 6224
mp 260 6169 6225
intro 6226
+ 1138 1
= 6228 69
imp 6229 89
all 6230
imp 6231 89
= 25 1138
imp 6233 89
all 6234
imp 6235 89
* 122 51
= 123 6237
imp 6238 89
all 6239
imp 6240 89
+ 6237 1
= 6242 5
imp 6243 89
all 6244
imp 6245 89
imp 6246 131
imp 6241 6247
imp 118 2032
imp 5490 6249
all 6250
* 5 51
spec 135 5 984
spec 6251 6252 6253
spec 6248 59 6254
= 5 6252
spec 3587 6252 3588
= 1 1138
spec 53 5 984
refl 6252
law 6260
subst 6258 6252 5 6259 6261
mp 6256 6257 6262
mp 6236 6255 6263
= 6242 158
imp 6265 89
all 6266
imp 6267 89
imp 245 6268
imp 1902 6269
= 138 137
imp 6271 89
all 6272
imp 6273 89
= 157 523
imp 6275 89
all 6276
imp 6277 89
imp 118 6278
imp 6274 6279
all 6280
= 2522 158
imp 6282 89
all 6283
imp 6284 89
imp 118 6285
imp 2998 6286
all 6287
all 6288
spec 167 5 984
spec 6289 5 6290
spec 6281 51 6291
spec 6270 1 6292
mp 1898 6293 1924
mp 245 6294 984
mp 6232 6264 6295
intro 6296
gen 6297
gen 6298
mp 252 6227 6299
intro 6300
imp 127 89
= 231 230
= 123 137
imp 6304 89
all 6305
imp 6306 89
= 230 1638
imp 6308 2098
imp 6307 6309
= 1638 231
imp 6311 661
imp 5490 6312
all 6313
spec 236 5 984
spec 6314 17 6315
spec 6310 1 6316
imp 2032 89
imp 6318 2005
spec 216 17 984
spec 6319 5 6320
mp 6302 6321 984
mp 731 6317 6322
* 122 6
= 1 6324
refl 230
law 6326
subst 6325 230 231 984 6327
mp 6303 6323 6328
subst 405 5 17 6329 1604
mp 37 984 6330
intro 6331
= 1638 230
= 122 17
imp 6333 6334
imp 142 6335
* 137 203
= 6337 231
imp 6338 2751
imp 5111 6339
all 6340
spec 236 17 984
spec 6341 5 6342
spec 6336 1 6343
mp 127 6344 984
mp 232 6345 984
mp 37 984 6346
intro 6347
mp 6302 6332 6348
intro 6349
dne 6350
intro 6351
gen 6352
gen 6353
gen 6354
mp 240 6301 6355
intro 6356
* 1 6
= 6358 0
= 137 138
+ 137 0
= 1 6361
refl 2461
law 6363
subst 6362 2461 122 2463 6364
subst 6360 0 1 3685 6365
subst 5205 123 17 984 6366
intro 6367
= 5966 0
+ 1265 1
= 6370 0
imp 6371 201
spec 228 64 984
spec 6372 1 6373
+ 1265 5
= 6375 1
* 5 178
= 1 6377
mulS 1 5
law 6379
refl 6358
law 6381
subst 6378 6358 5966 6380 6382
subst 6376 6358 0 984 6383
mp 6369 6374 6384
mp 201 6368 6385
intro 6386
+ 6324 6358
+ 6324 0
= 6388 6389
+ 1 6377
= 6391 5592
= 6377 0
imp 6392 6393
* 17 342
+ 1 6395
= 6396 13
= 6395 5
imp 6397 6398
all 6399
spec 46 6358 984
spec 6400 0 6401
spec 6394 6324 6402
* 137 178
+ 6404 6377
= 6405 1
* 123 6
* 4958 178
= 6408 1
* 17 6
* 122 178
= 6411 1
+ 6404 0
= 1 6413
add0 6324
law 6415
refl 6389
law 6417
subst 6414 6389 6324 6416 6418
= 1 6404
refl 6324
law 6421
subst 6420 6324 6410 984 6422
subst 6412 6324 6389 6419 6423
* 1 178
= 6408 6425
refl 6407
law 6427
subst 6426 123 17 984 6428
subst 6409 6410 6389 6424 6429
+ 1375 122
+ 64 6431
+ 1 6432
= 1 6408
* 4610 5538
+ 5 137
+ 51 17
* 6436 6437
= 6438 1
+ 1 64
+ 6440 6431
+ 5 1265
+ 6442 1
+ 5 6370
= 6443 6444
spec 23 1 984
spec 22 64 6446
spec 6445 6431 6447
* 1 5538
* 122 5538
+ 6449 6450
* 5 6437
* 137 6437
+ 6452 6453
= 6454 1
+ 6440 6450
+ 6442 6453
= 6457 6443
= 6453 1
+ 122 1375
spec 4193 1375 4194
+ 6237 158
+ 1170 156
= 6463 1
+ 122 158
+ 137 156
= 6466 138
refl 6465
law 6468
subst 6467 158 1375 1681 6469
+ 1 156
= 6463 6471
spec 53 122 984
refl 6462
law 6474
subst 6472 6237 122 6473 6475
subst 6464 6465 6460 6470 6476
* 137 241
+ 1170 525
= 6478 6479
* 283 8
+ 490 492
= 6481 6482
all 6483
spec 74 122 984
spec 6484 51 6485
spec 6480 5 6486
subst 6459 6462 6460 6477 6487
subst 6459 6460 6431 6461 6488
refl 6456
law 6490
subst 6458 6450 6431 6489 6491
+ 1 6453
= 6454 6493
= 6452 1
+ 52 64
+ 6252 1265
+ 1 1265
= 6497 6498
spec 53 1 984
refl 6496
law 6501
subst 6499 52 1 6500 6502
* 5 241
+ 6252 59
= 6504 6505
spec 74 1 984
spec 73 51 6507
spec 6506 5 6508
subst 6495 6496 6440 6503 6509
refl 6451
law 6511
subst 6494 6449 6440 6510 6512
subst 6455 6456 6441 6492 6513
* 6436 1
+ 59 525
= 6515 6516
spec 80 1 984
spec 79 122 6518
spec 6517 5538 6519
subst 6439 6451 6441 6514 6520
subst 6439 6441 6433 6448 6521
* 4610 6
* 6436 178
= 6524 6515
refl 6523
law 6526
subst 6525 6 5538 5556 6527
spec 4193 1 4194
subst 6426 123 4610 6529 6428
subst 6409 6523 6435 6528 6530
subst 6409 6435 6433 6522 6531
subst 6434 6407 6433 6532 6428
+ 6431 6440
+ 788 137
+ 6535 6442
= 6536 1
+ 64 122
+ 1 6538
+ 1375 6539
+ 1265 137
+ 5 6541
+ 788 6542
= 6543 1
+ 1375 6538
+ 1 6545
+ 788 6541
+ 5 6547
= 6548 8
+ 788 6370
+ 788 1
+ 1265 6551
= 6550 6552
+ 1333 8
+ 1333 1
+ 5 6555
= 6554 6556
all 6557
spec 34 1375 984
spec 6558 64 6559
spec 6553 122 6560
refl 6546
law 6562
subst 6549 6545 6432 6561 6563
+ 788 8
+ 5 6551
= 6565 6566
spec 6558 1 6559
spec 6567 6538 6568
subst 6544 6546 6433 6564 6569
+ 122 6440
+ 1375 6571
+ 137 6442
+ 788 6573
= 6574 6551
= 6573 1
+ 122 64
+ 1 6577
+ 137 1265
+ 5 6579
= 6580 8
spec 4193 64 4194
refl 6578
law 6583
subst 6581 6577 6538 6582 6584
+ 137 8
+ 5 138
= 6586 6587
+ 283 8
+ 5 2994
= 6589 6590
all 6591
spec 34 122 984
spec 6592 1 6593
spec 6588 64 6594
subst 6576 6578 6539 6585 6595
refl 6572
law 6597
subst 6575 6571 6539 6596 6598
+ 6535 1
+ 788 138
= 6600 6601
+ 1333 5
+ 6603 1
= 6604 6554
all 6605
spec 23 1375 984
spec 6606 122 6607
spec 6602 6440 6608
subst 6537 6572 6540 6599 6609
subst 6537 6540 6433 6570 6610
+ 6431 6358
+ 6535 6377
= 6613 6600
= 6377 1
= 6377 59
subst 6616 6 5538 5556 6382
subst 6615 6449 6440 6510 6617
refl 6612
law 6619
subst 6614 6358 6440 6618 6620
= 6405 6391
= 6404 1
= 6404 525
subst 6624 6 5538 5556 6422
subst 6623 6450 6431 6489 6625
refl 6388
law 6627
subst 6622 6324 6431 6626 6628
subst 6406 6612 6534 6621 6629
subst 6406 6534 6433 6611 6630
subst 6406 6433 6407 6533 6631
subst 6406 6407 6389 6430 6632
mp 6390 6403 6633
mp 6359 6387 6634
mp 6334 984 6635
intro 6636
gen 6637
mp 126 984 6638
intro 6639
dne 6640
intro 6641
intro 6642
gen 6643
gen 6644
gen 6645
mp 237 6357 6646
intro 6647
+ 5 203
= 6649 0
= 203 0
imp 6650 6651
imp 227 6652
all 6653
= 5592 0
imp 6655 3663
ind 227
mp 6656 6657 3679
= 9 0
nz 8
law 6660
s 18
= 6662 1
+ 17 6
= 1 6664
addS 5 1
law 6666
refl 6649
law 6668
subst 6665 6649 9 6667 6669
subst 6663 6649 0 984 6670
mp 6659 6661 6671
intro 6672
dne 6673
intro 6674
intro 6675
gen 6676
mp 6654 6658 6677
gen 6678
mp 229 6648 6679
intro 6680
= 179 17
imp 6682 89
all 6683
imp 6684 89
spec 191 5 984
spec 5575 1 5576
spec 2044 5 6687
imp 663 2042
imp 131 6689
spec 220 5 984
spec 6690 1 6691
mp 118 6692 984
mp 197 6693 984
mp 196 6688 6694
mp 214 6695 984
mp 6685 6686 6696
intro 6697
dne 6698
intro 6699
intro 6700
gen 6701
gen 6702
mp 225 6681 6703
intro 6704
mp 202 6025 984
= 620 122
imp 6707 89
all 6708
imp 6709 89
spec 6708 1 984
+ 619 5
= 6712 1
= 1 143
refl 145
law 6715
subst 6714 145 17 984 6716
subst 380 17 145 6717 3721
= 6712 138
+ 51 4610
+ 122 203
+ 137 6
= 1 6722
= 6722 1
+ 122 241
+ 137 5538
= 6726 1
+ 51 123
+ 51 4958
= 6729 241
refl 6728
law 6731
subst 6730 123 4610 6529 6732
+ 137 241
+ 51 138
= 6734 6735
spec 6592 51 6593
spec 6736 1 6737
subst 6727 6728 6720 6733 6738
= 6722 138
refl 6721
law 6741
subst 6740 203 241 5604 6742
subst 6724 6725 6720 6739 6743
subst 6723 6721 6720 6744 6742
+ 51 122
+ 6746 1
+ 51 137
+ 6748 5
= 6749 1
+ 6748 1
= 6751 6735
+ 5538 1
+ 51 8
= 6753 6754
all 6755
spec 23 51 984
spec 6756 122 6757
spec 6752 1 6758
subst 6750 6728 6720 6733 6759
= 6712 13
= 619 1
spec 4193 51 4194
= 1 5517
= 5517 1
s 2461
s 6361
= 6767 203
refl 6766
law 6769
subst 6768 2461 122 2463 6770
addS 122 0
law 6772
subst 6765 6766 342 6771 6773
refl 5504
law 6775
subst 6764 5504 342 6774 6776
subst 6762 5504 6746 6763 6777
refl 641
law 6779
subst 6761 342 6746 6778 6780
subst 6713 6747 6720 6760 6781
subst 6713 6720 6721 6745 6782
subst 6719 203 5 5707 6783
subst 6713 145 17 6718 6784
mp 2035 6711 6785
intro 6786
mp 6710 984 6787
intro 6788
gen 6789
mp 206 6706 6790
intro 6791
dne 6792
mp 2038 984 6793
intro 6794
= 122 123
= 1 2461
add0 17
law 6798
refl 5544
law 6800
subst 6797 5544 17 6799 6801
subst 6796 0 1 3685 6802
subst 2725 25 5 984 6803
mp 37 984 6804
intro 6805
dne 6806
mp 2038 984 6807
intro 6808
mp 202 6795 6809
intro 6810
dne 6811
mp 2038 984 6812
intro 6813
gen 6814
mp 117 984 6815
intro 6816
dne 6817
intro 6818
intro 6819
gen 6820
gen 6821
mp 221 6705 6822
intro 6823
imp 196 89
= 8 178
imp 6826 89
all 6827
imp 6828 89
imp 6825 6829
all 6830
imp 216 6831
all 6832
imp 112 89
imp 6834 322
all 6835
ind 216
mp 112 984 3616
intro 6838
dne 6839
intro 6840
gen 6841
mp 6836 6837 6842
= 8 619
imp 6844 89
all 6845
imp 6846 89
spec 185 1 984
spec 184 17 6848
spec 6319 1 984
imp 2032 2977
spec 185 17 984
spec 6851 1 6852
mp 131 6853 984
subst 2949 203 5 5707 6854
mp 2038 984 6855
intro 6856
mp 3577 6850 6857
mp 3581 6849 6858
subst 6847 203 5 5707 6859
mp 1933 984 6860
intro 6861
gen 6862
mp 206 6706 6863
intro 6864
dne 6865
mp 6829 984 6866
intro 6867
= 8 342
imp 6869 89
all 6870
imp 6871 89
spec 112 6 984
subst 6872 0 1 3685 6873
mp 6829 984 6874
intro 6875
mp 202 6868 6876
intro 6877
dne 6878
intro 6879
gen 6880
intro 6881
gen 6882
mp 6833 6843 6883
mp 217 6824 6884
intro 6885
imp 6651 89
= 6 203
imp 6888 89
all 6889
imp 6890 89
imp 6887 6891
imp 208 6892
all 6893
imp 3663 89
= 0 203
imp 6896 89
all 6897
imp 6898 89
imp 6895 6899
ind 208
mp 3663 984 2070
intro 6902
dne 6903
intro 6904
mp 6900 6901 6905
= 203 203
spec 6889 1 984
refl 203
law 6909
mp 6907 6908 6910
intro 6911
intro 6912
intro 6913
gen 6914
mp 6894 6906 6915
mp 209 6886 6916
intro 6917
mp 196 6688 984
spec 120 1 984
spec 119 5 6920
subst 405 5 1 984 1604
mp 1980 6921 6922
mp 214 6919 6923
mp 6685 6686 6924
intro 6925
intro 6926
gen 6927
gen 6928
mp 200 6918 6929
intro 6930
nz 1
law 6932
= 6649 4109
+ 1 6
= 6935 5592
= 6 0
imp 6936 6937
+ 1 178
= 6939 13
= 178 5
imp 6940 6941
all 6942
spec 46 203 984
spec 6943 0 6944
spec 6938 5 6945
= 6664 1
+ 178 5
= 6948 1
= 1 5544
refl 4109
law 6951
subst 6950 4109 5 4111 6952
subst 6949 5 4109 6953 984
+ 51 13
= 1 6948
+ 6437 5
= 6957 1
+ 51 18
= 6959 241
refl 6754
law 6961
subst 6960 8 13 5056 6962
+ 6437 1
+ 51 25
= 6964 6965
spec 6756 5 6757
spec 6966 1 6967
subst 6958 6754 6955 6963 6968
= 6948 13
refl 7
law 6971
subst 6970 6 5538 5556 6972
subst 6949 6753 6955 6969 6973
subst 6956 7 6955 6974 6972
+ 5 241
+ 17 5538
= 6977 1
+ 17 241
= 6979 6965
+ 122 8
+ 5 123
= 6981 6982
all 6983
spec 34 5 984
spec 6984 51 6985
spec 6980 1 6986
subst 6978 6754 6955 6963 6987
= 6664 25
subst 6989 203 241 5604 6669
subst 6947 6976 6955 6988 6990
subst 6947 6955 7 6975 6991
subst 6947 7 4109 6954 6992
mp 6934 6946 6993
mp 6651 6933 6994
mp 89 984 6995
intro 6996
gen 6997
mp 189 984 6998
intro 6999
dne 7000
intro 7001
gen 7002
mp 192 6931 7003
intro 7004
spec 3014 1 984
+ 342 5
= 7007 203
= 1 145
refl 25
law 7010
subst 7009 25 5 984 7011
subst 405 5 25 7012 1604
= 7007 1
+ 51 42
s 25
s 145
= 1 7017
= 7017 1
+ 42 51
+ 4575 51
= 7021 1
+ 1 6437
= 6976 6754
spec 34 1 984
spec 33 51 7025
spec 7024 17 7026
+ 1 5476
+ 5 5504
= 7029 8
spec 4611 51 4612
refl 7028
law 7032
subst 7030 5476 6437 7031 7033
+ 4575 1
= 7035 6982
spec 22 17 6446
spec 7036 51 7037
subst 7022 7028 7023 7034 7038
subst 7022 7023 7015 7027 7039
s 42
= 1 7021
+ 42 0
s 7043
+ 4575 0
s 7045
= 7046 203
add0 42
law 7048
refl 7044
law 7050
subst 7047 7043 42 7049 7051
addS 42 0
law 7053
subst 7022 7044 7041 7052 7054
refl 7020
law 7056
subst 7042 7020 7041 7055 7057
= 7017 203
refl 7016
law 7060
subst 7059 25 42 4613 7061
subst 7019 7041 7020 7058 7062
subst 7019 7020 7015 7040 7063
subst 7018 7016 7015 7064 7061
+ 6746 5
= 7066 1
+ 51 145
= 7068 241
refl 6965
law 7070
subst 7069 25 42 4613 7071
= 6747 6728
spec 6756 17 6757
spec 7073 1 7074
subst 7067 6965 7015 7072 7075
= 7007 13
= 342 1
= 1 5504
= 5504 1
= 6766 203
refl 5545
law 7082
subst 7081 5544 17 6799 7083
addS 17 0
law 7085
subst 7080 5545 178 7084 7086
refl 5476
law 7088
subst 7079 5476 178 7087 7089
subst 7078 5476 6437 7031 7090
refl 179
law 7092
subst 7077 178 6437 7091 7093
subst 7014 6964 7015 7076 7094
subst 7014 7015 7016 7065 7095
subst 7008 25 5 7013 7096
mp 180 7006 7097
intro 7098
mp 3016 984 7099
intro 7100
gen 7101
mp 117 984 7102
intro 7103
dne 7104
intro 7105
gen 7106
gen 7107
mp 186 7005 7108
intro 7109
spec 140 1 984
+ 123 5
= 7112 18
= 5091 123
= 4958 122
imp 7114 7115
+ 283 17
+ 7117 1
= 7118 8
= 7117 5
imp 7119 7120
all 7121
spec 40 123 984
spec 7122 17 7123
spec 7116 5 7124
+ 4958 17
= 7126 1
+ 1 4575
+ 143 5
= 1 7129
= 7129 1
+ 4877 5
= 7132 1
+ 5 4610
spec 6984 1 6985
spec 32 122 7135
+ 17 4958
= 7137 25
refl 6982
law 7139
subst 7138 123 4610 6529 7140
+ 4877 1
+ 17 138
= 7142 7143
= 169 6981
all 7145
spec 23 5 984
spec 7146 122 7147
spec 7144 1 7148
subst 7133 6982 7134 7141 7149
subst 7133 7134 7128 7136 7150
= 7129 13
refl 169
law 7153
subst 7152 145 4575 4902 7154
subst 7131 7035 7128 7151 7155
subst 7130 169 7128 7156 7154
+ 4610 5
+ 6436 17
= 7159 1
+ 1 145
+ 5 143
= 7162 8
refl 7161
law 7164
subst 7163 145 4575 4902 7165
+ 6436 1
= 7167 6587
spec 22 122 6446
spec 7168 5 7169
subst 7160 7161 7128 7166 7170
= 7126 42
refl 7112
law 7173
subst 7172 123 4610 6529 7174
subst 7127 7158 7128 7171 7175
subst 7127 7128 169 7157 7176
subst 7127 169 18 984 7177
mp 7113 7125 7178
mp 124 7111 7179
intro 7180
mp 142 984 7181
intro 7182
gen 7183
mp 172 984 7184
intro 7185
dne 7186
intro 7187
gen 7188
gen 7189
gen 7190
mp 177 7110 7191
intro 7192
+ 1642 1
= 7194 156
imp 7195 89
all 7196
imp 7197 89
* 769 137
+ 7199 1
= 7200 1642
imp 7201 89
all 7202
imp 7203 89
+ 1375 525
+ 1642 7205
= 7206 156
spec 7202 7205 984
+ 788 64
+ 7199 7209
= 7210 1226
+ 769 17
= 1 7212
refl 5102
law 7214
subst 7213 5102 137 984 7215
subst 2534 137 5102 7216 3145
* 7212 5
+ 788 7218
+ 7199 7219
* 7212 1
= 7220 7221
= 1 4958
refl 123
law 7224
subst 7223 123 17 984 7225
subst 380 17 123 7226 3721
= 7220 1
+ 1375 1333
+ 1077 7229
+ 64 7230
* 5102 123
* 7212 4958
= 1 7233
= 7233 1
+ 5 283
* 7236 4610
+ 17 769
* 7238 6436
= 7239 1
+ 64 1375
+ 1077 1333
+ 7241 7242
+ 1265 788
+ 4325 1343
+ 7244 7245
= 7246 1
+ 1375 7242
+ 64 7248
+ 788 7245
+ 1265 7250
= 7251 6370
+ 4325 1
+ 788 7253
+ 4325 6551
= 7254 7255
spec 6558 1077 6559
spec 7256 1333 7257
refl 7249
law 7259
subst 7252 7248 7230 7258 7260
+ 7244 1
= 7262 6552
+ 793 5
+ 7264 1
+ 793 8
= 7265 7266
all 7267
spec 23 64 984
spec 7268 1375 7269
spec 7263 7242 7270
subst 7247 7249 7231 7261 7271
* 5 4610
* 283 4610
+ 7273 7274
* 17 6436
* 769 6436
+ 7276 7277
= 7278 1
+ 7241 7274
+ 7244 7277
= 7281 7262
= 7277 1
+ 492 1642
+ 1495 7199
= 7285 1
+ 1077 1642
+ 4325 7199
= 7288 7253
= 2137 4211
spec 66 283 984
spec 7290 122 7291
refl 7287
law 7293
subst 7289 1642 1333 7292 7294
+ 1 7199
= 7285 7296
spec 7290 1 7291
refl 7284
law 7299
subst 7297 492 1077 7298 7300
subst 7286 7287 7242 7295 7301
* 769 8
+ 1495 2137
= 7303 7304
spec 5383 1 5384
spec 7305 122 7306
subst 7283 7284 7242 7302 7307
refl 7280
law 7309
subst 7282 7274 7242 7308 7310
+ 1 7277
= 7278 7312
= 7276 1
+ 59 1375
+ 69 788
+ 1 788
= 7316 7317
= 70 1222
spec 66 5 984
spec 7319 1 7320
refl 7315
law 7322
subst 7318 59 64 7321 7323
* 122 8
+ 158 386
= 7325 7326
all 7327
spec 74 5 984
spec 7328 1 7329
spec 72 122 7330
subst 7314 7315 7241 7324 7331
refl 7275
law 7333
subst 7313 7273 7241 7332 7334
subst 7279 7280 7243 7311 7335
* 7238 1
+ 70 2137
= 7337 7338
* 145 1
+ 386 59
= 7340 7341
all 7342
spec 80 5 984
spec 7343 283 7344
spec 7339 4610 7345
subst 7240 7275 7243 7336 7346
subst 7240 7243 7231 7272 7347
* 7236 123
* 7238 4958
= 7350 7337
refl 7349
law 7352
subst 7351 123 4610 6529 7353
* 1 4958
= 7233 7355
spec 4682 5 4683
refl 7232
law 7358
subst 7356 5102 7236 7357 7359
subst 7235 7349 7237 7354 7360
subst 7235 7237 7231 7348 7361
subst 7234 7232 7231 7362 7359
+ 1077 1375
+ 64 7364
+ 1333 7365
+ 4325 788
+ 1265 7367
+ 1343 7368
= 7369 1
+ 1333 7364
+ 64 7371
+ 1343 7367
+ 1265 7373
= 7374 6370
= 7373 1
+ 1333 1375
+ 1077 7377
+ 1343 788
+ 4325 7379
= 7380 7253
+ 1343 1
+ 1 1343
= 7382 7383
spec 15 1333 984
spec 7384 1375 7385
refl 7378
law 7387
subst 7381 7377 7229 7386 7388
+ 1343 7253
+ 4325 7382
= 7390 7391
+ 1450 8
+ 1450 1
+ 5 7394
= 7393 7395
all 7396
spec 34 1333 984
spec 7397 1077 7398
spec 7392 1375 7399
subst 7376 7378 7230 7389 7400
refl 7372
law 7402
subst 7375 7371 7230 7401 7403
+ 1343 6370
+ 1265 7382
= 7405 7406
spec 7397 64 7398
spec 7407 7364 7408
subst 7370 7372 7231 7404 7409
* 5102 1
+ 1375 7411
+ 1333 7412
+ 1343 7219
= 7414 7382
= 7219 1
+ 64 1077
+ 1375 7417
+ 1265 4325
+ 788 7419
= 7420 1
+ 1375 1077
+ 64 7422
+ 788 4325
+ 1265 7424
= 7425 6370
= 6551 7317
spec 15 1375 984
spec 7427 1077 7428
refl 7423
law 7430
subst 7426 7422 7364 7429 7431
spec 6553 1077 6560
subst 7421 7423 7365 7432 7433
= 7219 6551
= 7218 1
* 7236 1
* 7238 5
= 7438 1
+ 59 492
+ 69 1495
= 7441 1
+ 64 492
+ 1265 1495
= 7444 6370
refl 7443
law 7446
subst 7445 492 1077 7298 7447
= 7441 5352
refl 7440
law 7450
subst 7449 59 64 7321 7451
subst 7442 7443 7417 7448 7452
spec 7339 1 7345
subst 7439 7440 7417 7453 7454
= 7218 64
refl 7411
law 7457
subst 7456 5102 7236 7357 7458
subst 7436 7437 7417 7455 7459
refl 7412
law 7461
subst 7435 7411 7417 7460 7462
subst 7416 7418 7365 7434 7463
refl 7413
law 7465
subst 7415 7412 7365 7464 7466
+ 1 7219
= 7220 7468
+ 1642 7412
refl 7470
law 7471
subst 7469 1642 1333 7292 7472
subst 7228 7413 7366 7467 7473
subst 7228 7366 7231 7410 7474
subst 7228 7231 7232 7363 7475
subst 7222 123 17 7227 7476
subst 7211 5102 137 7217 7477
mp 7207 7208 7478
intro 7479
mp 7204 984 7480
intro 7481
gen 7482
mp 126 984 7483
intro 7484
dne 7485
mp 7198 984 7486
intro 7487
gen 7488
mp 141 984 7489
intro 7490
dne 7491
intro 7492
intro 7493
gen 7494
gen 7495
gen 7496
gen 7497
mp 168 7193 7498
intro 7499
+ 283 122
+ 7501 1
= 7502 143
imp 7503 89
all 7504
imp 7505 89
+ 769 137
+ 7507 1
= 7508 7501
imp 7509 89
all 7510
imp 7511 89
+ 7501 8
= 7513 143
spec 7510 8 984
+ 7507 18
= 7516 4610
+ 7212 1
= 7516 7518
= 7516 1
+ 122 283
+ 5 7521
+ 1 7522
+ 5102 123
+ 7212 4958
= 1 7525
= 7525 1
+ 7236 4610
+ 7238 6436
= 7529 1
+ 1 7521
+ 5 7531
spec 32 7521 7135
+ 283 4610
+ 5 7534
+ 769 6436
+ 17 7536
= 7537 25
= 7536 1
+ 1 7501
+ 5 7507
= 7541 8
spec 4682 122 4683
refl 7540
law 7544
subst 7542 7501 7521 7543 7545
+ 928 8
+ 5 4811
= 7547 7548
all 7549
spec 34 283 984
spec 7550 1 7551
spec 4566 122 7552
subst 7539 7540 7531 7546 7553
refl 7535
law 7555
subst 7538 7534 7531 7554 7556
+ 7238 1
+ 17 2999
= 7558 7559
spec 7146 283 7147
spec 7560 4610 7561
subst 7530 7535 7532 7557 7562
subst 7530 7532 7523 7533 7563
+ 7236 123
+ 7238 4958
= 7566 7558
refl 7565
law 7568
subst 7567 123 4610 6529 7569
+ 1 4958
= 7525 7571
refl 7524
law 7573
subst 7572 5102 7236 7357 7574
subst 7527 7565 7528 7570 7575
subst 7527 7528 7523 7564 7576
subst 7526 7524 7523 7577 7574
+ 7521 13
+ 137 769
+ 7580 5034
= 7581 1
+ 1 7236
+ 122 7583
+ 5 7238
+ 137 7585
= 7586 1
+ 122 7236
+ 1 7588
+ 137 7238
+ 5 7590
= 7591 8
+ 137 25
= 7593 7143
spec 6592 5 6593
spec 7594 283 7595
refl 7589
law 7597
subst 7592 7588 7522 7596 7598
spec 6588 7236 6594
subst 7587 7589 7523 7599 7600
+ 283 13
+ 122 7602
+ 769 5034
+ 137 7604
= 7605 138
= 7604 1
+ 1 5102
+ 5 7212
= 7609 8
refl 7608
law 7611
subst 7610 5102 7236 7357 7612
spec 4566 5 7552
subst 7607 7608 7583 7613 7614
refl 7603
law 7616
subst 7606 7602 7583 7615 7617
+ 7580 1
+ 137 2999
= 7619 7620
= 5103 6589
all 7622
spec 23 122 984
spec 7623 283 7624
spec 7621 13 7625
subst 7582 7603 7584 7618 7626
subst 7582 7584 7523 7601 7627
+ 7521 8
+ 7580 18
= 7630 7619
refl 7629
law 7632
subst 7631 8 13 5056 7633
+ 1 18
= 7516 7635
refl 7513
law 7637
subst 7636 7501 7521 7543 7638
subst 7520 7629 7579 7634 7639
subst 7520 7579 7523 7628 7640
subst 7520 7523 7524 7578 7641
subst 7519 123 17 7227 7642
subst 7517 5102 137 7217 7643
mp 7514 7515 7644
intro 7645
mp 7512 984 7646
intro 7647
gen 7648
mp 126 984 7649
intro 7650
dne 7651
mp 7506 984 7652
intro 7653
gen 7654
mp 141 984 7655
intro 7656
dne 7657
intro 7658
intro 7659
gen 7660
gen 7661
gen 7662
gen 7663
mp 155 7500 7664
intro 7665
= 6586 17
spec 2996 8 984
+ 283 18
= 7669 1
= 7669 13
= 1 7117
refl 4958
law 7673
subst 7672 4958 122 984 7674
refl 122
law 7676
subst 2371 122 4958 7675 7677
+ 1 6436
+ 7117 5
= 1 7680
= 7680 1
+ 17 283
+ 7683 5
= 7684 1
+ 5 3131
spec 32 137 7135
+ 17 5102
= 7688 25
spec 4317 1 4318
refl 6587
law 7691
subst 7689 138 3131 7690 7692
+ 7683 1
+ 17 2994
= 7694 7695
spec 7146 137 7147
spec 7696 1 7697
subst 7685 6587 7686 7693 7698
subst 7685 7686 7679 7687 7699
= 7680 13
spec 4317 5 4318
refl 5091
law 7703
subst 7701 4958 6436 7702 7704
subst 7682 7167 7679 7700 7705
subst 7681 5091 7679 7706 7704
+ 137 13
+ 283 5034
= 7709 1
+ 5 7117
= 7711 8
refl 7571
law 7713
subst 7712 4958 6436 7702 7714
spec 4567 1 4568
spec 6591 5 7716
subst 7710 7571 7679 7715 7717
= 7669 2994
refl 6586
law 7720
subst 7719 8 13 5056 7721
subst 7670 7708 7679 7718 7722
subst 7670 7679 5091 7707 7723
subst 7671 4958 122 7678 7724
subst 7670 123 17 7227 7725
mp 7667 7668 7726
intro 7727
mp 2998 984 7728
intro 7729
gen 7730
mp 126 984 7731
intro 7732
dne 7733
mp 5490 984 7734
intro 7735
gen 7736
mp 126 984 7737
intro 7738
dne 7739
intro 7740
intro 7741
gen 7742
gen 7743
gen 7744
mp 136 7666 7745
intro 7746
= 4109 1
spec 116 0 984
= 5544 1
subst 7750 5 1 984 4111
mp 7748 7749 7751
intro 7752
intro 7753
gen 7754
gen 7755
mp 121 7747 7756
intro 7757
spec 110 1 984
mp 3 7759 2672
intro 7760
gen 7761
mp 113 7758 7762
intro 7763
= 5592 1
spec 105 0 984
mp 7765 7766 5596
intro 7767
gen 7768
mp 108 7764 7769
intro 7770
* 1 0
= 7772 0
spec 100 0 984
mul0 1
law 7775
mp 7773 7774 7776
intro 7777
gen 7778
mp 103 7771 7779
intro 7780
spec 95 1 984
spec 56 1 984
mp 56 7782 7783
intro 7784
gen 7785
mp 98 7781 7786
intro 7787
spec 90 51 984
mp 53 7789 6500
intro 7790
gen 7791
mp 93 7788 7792
intro 7793
* 69 203
* 17 231
= 7795 7796
imp 84 7797
all 7798
* 59 0
* 5 7772
= 7800 7801
ind 84
* 69 0
= 7804 1
= 2450 70
= 1 3665
refl 7772
law 7808
subst 7807 7772 0 7776 7809
refl 3665
law 7811
subst 7806 0 7772 7810 7812
= 1 2450
mul0 5
law 7815
subst 7814 3665 0 7816 7812
subst 2061 3665 7801 7813 7817
mul0 59
law 7819
subst 7805 0 7801 7818 7820
mp 7802 7803 7821
* 588 6
= 7823 1
+ 82 69
* 588 5
+ 7826 588
= 7827 1
+ 83 69
* 122 69
+ 7830 588
= 7831 1
+ 59 5
* 17 7833
+ 69 17
* 122 7835
= 7836 386
= 1 6410
mulS 5 1
law 7839
refl 231
law 7841
subst 7838 231 7833 7840 7842
refl 7834
law 7844
subst 7837 7833 231 7843 7845
= 1 7836
* 122 365
+ 7830 386
= 7848 7849
* 137 8
+ 523 525
= 7851 7852
all 7853
spec 74 17 984
spec 7854 59 7855
spec 7850 5 7856
subst 7847 7834 7829 7857 7845
subst 7832 7834 7796 7846 7858
+ 1 588
= 7827 7860
refl 7825
law 7862
subst 7861 82 83 984 7863
subst 7828 7829 7796 7859 7864
mulS 69 1
law 7866
subst 7824 7825 7796 7865 7867
intro 7868
gen 7869
mp 7799 7822 7870
gen 7871
gen 7872
mp 87 7794 7873
intro 7874
* 5066 5
= 7876 1
* 1 18
* 5 5066
= 7879 1
+ 1222 64
+ 1375 1265
= 7882 1
+ 70 64
+ 158 1265
= 7885 2410
spec 66 1 984
spec 65 5 7887
refl 7884
law 7889
subst 7886 64 59 7888 7890
= 7882 6498
spec 65 17 7887
refl 7881
law 7894
subst 7892 1222 70 7893 7895
subst 7883 7884 77 7891 7896
* 5 123
+ 1375 59
= 7898 7899
spec 73 17 6507
spec 7900 5 7901
subst 7880 7881 77 7897 7902
* 5066 1
* 1 5066
= 7904 7905
spec 66 18 984
spec 7906 1 7907
subst 7877 7878 77 7903 7908
gen 7909
gen 7910
gen 7911
mp 81 7875 7912
intro 7913
* 17 6649
+ 69 230
= 7915 7916
imp 72 7917
all 7918
* 5 5592
+ 59 3665
= 7920 7921
ind 72
* 17 4109
= 7924 1
= 69 1
+ 59 0
+ 69 0
= 7928 365
refl 7927
law 7930
subst 7929 0 3665 7817 7931
= 1 7928
add0 59
law 7934
subst 7933 7927 59 7935 7931
subst 7926 7927 7921 7932 7936
= 7924 70
refl 7920
law 7939
subst 7938 5592 1 5596 7940
subst 7925 59 7921 7937 7941
mp 7922 7923 7942
* 122 6664
= 7944 1
* 17 9
* 122 6662
= 7947 1
+ 68 17
* 122 18
+ 7950 122
= 7951 1
+ 71 17
+ 588 158
+ 7954 122
= 7955 1
+ 70 17
+ 69 7957
+ 158 122
+ 588 7959
= 7960 589
mulS 17 1
law 7962
subst 6325 230 7957 7963 6327
refl 7958
law 7965
subst 7961 7957 230 7964 7966
+ 7954 1
+ 588 2410
= 7968 7969
+ 2732 1
+ 646 8
= 7971 7972
all 7973
spec 23 69 984
spec 7974 70 7975
spec 7970 17 7976
subst 7956 7958 7916 7967 7977
= 7951 4610
refl 7949
law 7980
subst 7979 68 71 984 7981
subst 7952 7953 7916 7978 7982
mulS 17 8
law 7984
subst 7948 7949 7916 7983 7985
= 7944 386
refl 7915
law 7988
subst 7987 6649 9 6667 7989
subst 7945 7946 7916 7986 7990
intro 7991
gen 7992
mp 7919 7943 7993
gen 7994
gen 7995
mp 75 7914 7996
intro 7997
* 203 5
= 231 7999
imp 65 8000
all 8001
= 7772 48
ind 65
= 3665 1
subst 6155 48 0 6154 6157
subst 8005 0 48 8006 7776
mp 8003 8004 8007
= 6410 1
= 7835 1
+ 64 5
* 6 17
= 1 8012
spec 62 1 984
spec 61 5 8014
refl 7999
law 8016
subst 8013 7999 8011 8015 8017
= 7835 42
refl 7833
law 8020
subst 8019 59 64 984 8021
subst 8010 8011 7999 8018 8022
subst 8009 7833 7999 8023 7840
intro 8024
gen 8025
mp 8002 8008 8026
gen 8027
mp 67 7998 8028
intro 8029
* 6 203
+ 231 203
= 8031 8032
imp 61 8033
all 8034
+ 7772 0
= 5841 8036
ind 61
= 5845 1
+ 3665 0
= 1 8040
add0 7772
law 8042
refl 8036
law 8044
subst 8041 8036 7772 8043 8045
subst 2061 7772 8036 8046 7810
subst 8039 0 8036 8047 5849
mp 8037 8038 8048
* 178 6
= 8050 1
+ 3029 178
= 8052 1
+ 60 6
+ 69 5
+ 8055 178
= 8056 1
+ 60 5
s 8058
+ 8055 17
s 8060
= 8061 1
+ 7833 1
s 8063
+ 7835 5
s 8065
= 8066 1
+ 7833 203
+ 7835 6
= 8069 6935
refl 8068
law 8071
subst 8070 7833 231 7843 8072
= 1 8069
addS 7833 1
law 8075
subst 8074 8068 8064 8076 8072
subst 8067 8068 8032 8073 8077
= 8061 203
+ 8055 1
+ 365 5
= 8080 8081
+ 2663 1
+ 589 5
= 8083 8084
all 8085
spec 29 59 984
spec 8086 1 8087
spec 8082 5 8088
refl 8059
law 8090
subst 8079 8058 8063 8089 8091
subst 8062 8064 8032 8078 8092
addS 60 5
law 8094
subst 8057 8059 8032 8093 8095
= 8052 6939
subst 8097 58 60 984 5976
subst 8053 8054 8032 8096 8098
mulS 6 1
law 8100
subst 8051 5974 8032 8099 8101
intro 8102
gen 8103
mp 8035 8049 8104
gen 8105
mp 63 8030 8106
intro 8107
* 51 203
= 8109 203
imp 56 8110
all 8111
* 51 0
= 8113 0
ind 56
mul0 51
law 8116
mp 8114 8115 8117
* 51 6
= 8119 1
+ 55 51
* 51 5
+ 8122 51
= 8123 1
+ 55 0
s 8125
+ 8122 0
s 8127
= 8128 1
s 55
s 8122
= 8131 203
refl 8130
law 8133
subst 8132 55 1 984 8134
= 8128 203
add0 55
law 8137
refl 8126
law 8139
subst 8136 8125 55 8138 8140
subst 8129 8130 203 8135 8141
addS 55 0
law 8143
subst 8124 8126 203 8142 8144
mulS 51 1
law 8146
subst 8120 8121 203 8145 8147
intro 8148
gen 8149
mp 8112 8118 8150
mp 57 8108 8151
intro 8152
= 6252 1
+ 7772 1
+ 3665 5
= 8156 1
= 8156 13
refl 8155
law 8159
subst 8158 7772 0 7776 8160
subst 8157 2 1 2672 8161
mulS 1 0
law 8163
subst 8154 8155 1 8162 8164
gen 8165
mp 54 8153 8166
intro 8167
* 0 203
= 8169 0
imp 49 8170
all 8171
* 0 0
= 8173 0
ind 49
mul0 0
law 8176
mp 8174 8175 8177
* 0 6
= 8179 1
+ 48 0
+ 2675 0
= 8182 1
add0 48
law 8184
subst 8183 48 0 984 8185
mulS 0 1
law 8187
subst 8180 8181 0 8186 8188
intro 8189
gen 8190
mp 8172 8178 8191
mp 50 8168 8192
intro 8193
= 123 25
imp 8195 6334
= 138 8
imp 8197 2751
all 8198
spec 40 17 984
spec 8199 5 8200
spec 8196 1 8201
= 145 1
= 4575 1
spec 14 5 5586
subst 8204 13 8 8205 984
subst 8203 42 8 8206 4613
mp 36 8202 8207
intro 8208
gen 8209
gen 8210
gen 8211
mp 47 8194 8212
intro 8213
+ 17 203
= 8215 6649
imp 8216 37
imp 38 8217
all 8218
= 4109 5592
imp 8220 114
ind 38
subst 7750 5592 1 5596 984
subst 662 4109 1 8223 6953
intro 8224
mp 8221 8222 8225
= 7016 9
inj 25 8
law 8228
+ 122 6
= 8230 1
subst 8231 6649 9 6667 984
= 1 8230
addS 17 1
law 8234
refl 8215
law 8236
subst 8233 8215 7016 8235 8237
subst 7019 8215 9 8232 8238
mp 8227 8229 8239
mp 36 984 8240
intro 8241
intro 8242
gen 8243
mp 8219 8226 8244
gen 8245
gen 8246
mp 41 8214 8247
intro 8248
+ 122 18
= 8250 1
+ 5066 5
= 8252 1
+ 5034 1
+ 5157 1
+ 17 123
= 8255 8256
spec 7146 17 7147
spec 8257 1 8258
= 8252 13
spec 4611 5 4612
refl 19
law 8262
subst 8260 18 5034 8261 8263
subst 8253 8254 31 8259 8264
= 1 8252
+ 5066 1
+ 122 25
= 8267 8268
= 5091 6586
all 8270
spec 23 17 984
spec 8271 5 8272
spec 8269 1 8273
subst 8266 19 20 8274 8263
subst 8251 19 31 8265 8275
gen 8276
gen 8277
gen 8278
mp 35 8249 8279
intro 8280
+ 17 13
+ 145 17
= 1 8283
spec 8271 1 8272
spec 7145 5 8285
refl 26
law 8287
subst 8284 26 8282 8286 8288
= 8250 123
refl 20
law 8291
subst 8290 8 13 5056 8292
subst 8251 8282 26 8289 8293
subst 8253 20 26 8294 8274
gen 8295
gen 8296
gen 8297
mp 30 8281 8298
intro 8299
+ 18 203
+ 17 6649
= 8301 8302
imp 21 8303
all 8304
+ 8 0
+ 5 5592
= 8306 8307
ind 21
+ 18 0
= 8310 1
= 18 25
= 1 4109
refl 5592
law 8314
subst 8313 5592 1 5596 8315
refl 8
law 8317
subst 8312 1 5592 8316 8318
add0 8
law 8320
subst 8311 8 8307 8319 8321
mp 8308 8309 8322
+ 5066 6
= 8324 1
s 19
s 8252
= 8327 1
s 20
s 8250
= 8330 1
+ 17 9
+ 122 6662
= 8333 123
refl 8332
law 8335
subst 8334 9 6649 6670 8336
= 1 8333
addS 17 8
law 8339
subst 8338 8332 8329 8340 8336
subst 8331 8332 8302 8337 8341
= 8327 203
refl 8326
law 8344
subst 8343 19 20 984 8345
subst 8328 8329 8302 8342 8346
addS 18 1
law 8348
subst 8325 8326 8302 8347 8349
intro 8350
gen 8351
mp 8305 8323 8352
gen 8353
gen 8354
mp 24 8300 8355
intro 8356
+ 203 5
= 6649 8358
imp 14 8359
all 8360
= 5592 2
ind 14
= 1 5092
refl 2
law 8365
subst 8364 2 1 2672 8366
subst 7748 1 2 8367 5596
mp 8362 8363 8368
s 13
+ 6 17
= 1 8371
spec 11 1 984
spec 10 5 8373
refl 8358
law 8375
subst 8372 8358 8370 8374 8376
= 6662 203
refl 9
law 8379
subst 8378 8 13 984 8380
subst 6663 8370 8358 8377 8381
subst 6947 9 8358 8382 6667
intro 8383
gen 8384
mp 8361 8369 8385
gen 8386
mp 16 8357 8387
intro 8388
+ 6 203
s 6649
= 8390 8391
imp 10 8392
all 8393
+ 203 0
= 8395 5593
ind 10
+ 6 0
= 8398 1
subst 6888 1 5592 8316 6910
add0 203
law 8401
subst 8399 203 5593 8400 8402
mp 8396 8397 8403
+ 178 6
= 8405 1
s 7
s 6948
= 8408 1
s 9
s 6662
= 8411 203
refl 8410
law 8413
subst 8412 9 6649 6670 8414
= 8408 203
refl 8407
law 8417
subst 8416 7 9 984 8418
subst 8409 8410 8391 8415 8419
addS 6 1
law 8421
subst 8406 8407 8391 8420 8422
intro 8423
gen 8424
mp 8394 8404 8425
gen 8426
mp 12 8389 8427
intro 8428
+ 0 203
= 8430 203
imp 3 8431
all 8432
+ 0 0
= 8434 0
ind 3
add0 0
law 8437
mp 8435 8436 8438
+ 0 6
= 8440 1
s 2
s 5092
= 8443 203
refl 8442
law 8445
subst 8444 2 1 984 8446
addS 0 1
law 8448
subst 8441 8442 203 8447 8449
intro 8450
gen 8451
mp 8433 8439 8452
mp 4 8429 8453"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 10
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 7
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 10 result5
    (link Peanis.Theory.pa target part5.rest 7 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → (((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → (∀ n3 : Nat, (((((∀ n4 : Nat, (((n3 * n4) = (n0 * n1)) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = (n0 * n1)) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)))) → False)) → False) → False)) → False) → (n3 = n1)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → ((∃ n3 : Nat, ((n1 * n3) = n2)) → (∀ n3 : Nat, (((∃ n4 : Nat, ((n3 * n4) = (n0 * n1))) ∧ ((∃ n4 : Nat, ((n3 * n4) = n2)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = (n0 * n1))) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (∃ n5 : Nat, ((n4 * n5) = n3))))))) → (n3 = n1)))))))) :=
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
