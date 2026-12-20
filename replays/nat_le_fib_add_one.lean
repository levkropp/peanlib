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
v n7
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
+ 40 2
s 50
* 110 4
s 111
= 109 112
imp 113 8
all 114
imp 115 8
* 2 112
+ 117 39
= 12 118
imp 119 8
all 120
imp 121 8
imp 122 8
imp 116 123
imp 124 8
imp 125 8
imp 108 126
imp 127 8
imp 128 8
imp 38 129
imp 130 8
imp 131 8
imp 21 132
imp 133 8
imp 134 8
all 135
imp 136 8
imp 137 8
all 138
imp 139 8
+ 12 2
+ 4 1
= 141 142
imp 143 8
all 144
imp 145 8
imp 140 146
all 147
all 148"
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
+ 51 1
* 51 5
s 217
= 216 218
imp 219 89
all 220
imp 221 89
* 1 218
+ 223 0
= 17 224
imp 225 89
all 226
imp 227 89
imp 228 89
imp 222 229
imp 230 89
s 51
+ 232 1
* 232 5
s 234
= 233 235
imp 236 89
all 237
imp 238 89
* 1 235
+ 240 51
= 17 241
imp 242 89
all 243
imp 244 89
imp 245 89
imp 239 246
imp 247 89
s 112
s 249
+ 250 1
= 251 0
imp 252 89
all 253
imp 254 89
* 249 127
s 256
= 169 257
imp 258 89
all 259
imp 260 89
v n5
* 1 257
+ 263 17
= 262 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 261 269
imp 270 89
* 250 127
s 272
= 7 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 5
= 262 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
s 18
+ 287 1
s 250
* 289 127
s 290
= 288 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 18
= 262 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
imp 286 304
imp 271 305
imp 255 306
all 307
all 308
all 309
imp 231 89
imp 310 311
imp 312 89
imp 313 89
imp 248 314
imp 315 89
imp 316 89
imp 231 317
imp 318 89
imp 319 89
all 320
imp 321 89
imp 322 89
all 323
imp 324 89
= 216 6
imp 326 89
all 327
imp 328 89
all 329
= 251 51
imp 331 89
all 332
imp 333 89
imp 334 306
all 335
all 336
all 337
imp 248 89
imp 338 339
imp 340 89
imp 341 89
imp 248 342
imp 343 89
imp 344 89
imp 231 345
imp 346 89
imp 347 89
all 348
imp 349 89
imp 350 89
all 351
imp 352 89
= 7 249
imp 354 89
all 355
imp 356 89
* 249 1
+ 358 5
= 359 17
imp 360 89
all 361
imp 362 89
imp 363 89
imp 357 364
imp 365 89
imp 366 89
all 367
imp 368 89
all 369
all 370
* 168 112
s 372
= 7 373
imp 374 89
all 375
imp 376 89
* 373 1
+ 378 5
= 379 127
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
* 1 373
+ 387 5
= 127 388
imp 389 89
all 390
imp 391 89
imp 392 89
imp 377 393
imp 394 89
imp 386 395
all 396
all 397
all 398
all 399
imp 395 89
all 401
imp 402 89
all 403
all 404
all 405
= 216 17
imp 407 89
all 408
imp 409 89
= 216 5
imp 411 89
all 412
imp 413 89
= 216 69
imp 415 89
all 416
imp 417 89
imp 414 418
imp 410 419
all 420
all 421
* 112 1
= 423 17
imp 424 89
all 425
imp 426 89
= 423 69
imp 428 89
all 429
imp 430 89
imp 427 431
all 432
all 433
all 434
imp 173 108
all 436
all 437
= 25 69
imp 439 89
all 440
imp 441 89
imp 414 442
all 443
all 444
= 8 112
imp 446 89
all 447
imp 448 89
= 59 17
imp 450 89
all 451
imp 452 89
imp 449 453
imp 414 454
all 455
imp 121 89
imp 456 457
imp 458 89
imp 459 89
imp 414 460
imp 461 89
imp 462 89
all 463
imp 464 89
all 465
all 466
imp 414 197
all 468
* 5 5
* 5 470
s 471
= 58 472
imp 473 89
all 474
imp 475 89
imp 414 476
all 477
* 112 17
* 479 59
* 148 70
= 480 481
all 482
all 483
all 484
all 485
= 216 127
imp 487 89
all 488
imp 489 89
= 8 127
imp 491 89
all 492
imp 493 89
= 59 262
imp 495 89
all 496
imp 497 89
imp 494 498
imp 414 499
all 500
= 25 112
imp 502 89
all 503
imp 504 89
= 7 17
imp 506 89
all 507
imp 508 89
* 168 262
s 510
* 511 5
* 249 262
s 513
* 514 1
s 515
= 512 516
imp 517 89
all 518
imp 519 89
imp 520 89
all 521
imp 522 89
imp 509 523
imp 505 524
imp 501 525
imp 490 526
all 527
all 528
all 529
all 530
s 70
* 5 532
+ 533 1
* 17 534
s 535
s 69
* 537 532
= 536 538
all 539
all 540
all 541
= 59 112
imp 543 89
all 544
imp 545 89
imp 204 546
imp 414 547
all 548
= 7 112
imp 550 89
all 551
imp 552 89
* 6 127
s 554
* 555 1
* 257 17
s 557
= 556 558
imp 559 89
all 560
imp 561 89
imp 553 562
all 563
imp 564 89
all 565
imp 566 89
imp 549 567
imp 410 568
all 569
all 570
s 358
+ 479 5
* 572 573
+ 17 574
* 1 573
+ 576 17
* 577 249
+ 578 5
= 575 579
all 580
all 581
all 582
all 583
* 257 1
= 585 5
imp 586 89
all 587
imp 588 89
+ 262 5
= 590 264
imp 591 89
all 592
imp 593 89
imp 594 89
imp 261 595
imp 596 89
imp 589 597
imp 271 598
all 599
all 600
all 601
all 602
all 603
= 216 112
imp 605 89
all 606
imp 607 89
= 59 127
imp 609 89
all 610
imp 611 89
imp 449 612
imp 414 613
all 614
= 5 264
imp 616 89
all 617
imp 618 89
imp 619 89
imp 261 620
imp 621 89
= 169 262
imp 623 89
all 624
imp 625 89
v n6
* 168 627
s 628
= 7 629
imp 630 89
all 631
imp 632 89
v n7
* 1 629
+ 635 5
= 634 636
imp 637 89
all 638
imp 639 89
imp 640 89
imp 633 641
imp 642 89
= 112 636
imp 644 89
all 645
imp 646 89
imp 647 89
imp 633 648
imp 649 89
imp 643 650
imp 626 651
all 652
all 653
imp 654 89
imp 622 655
imp 656 89
imp 657 89
all 658
imp 659 89
imp 449 660
imp 615 661
imp 608 662
all 663
all 664
all 665
all 666
imp 395 494
all 668
all 669
all 670
all 671
imp 200 509
all 673
all 674
s 127
+ 676 1
s 262
= 677 678
imp 679 89
all 680
imp 681 89
* 676 5
+ 683 112
= 684 262
* 676 1
+ 686 17
= 687 262
imp 688 204
imp 685 689
imp 682 690
all 691
all 692
all 693
all 694
all 695
all 696
= 169 249
imp 698 89
all 699
imp 700 89
+ 358 17
= 702 127
imp 703 89
all 704
imp 705 89
imp 706 89
imp 701 707
imp 708 89
= 359 127
imp 710 89
all 711
imp 712 89
imp 713 89
imp 357 714
imp 715 89
imp 716 104
imp 709 717
all 718
all 719
all 720
all 721
imp 395 386
all 723
all 724
all 725
all 726
= 7 257
imp 728 89
all 729
imp 730 89
+ 263 5
= 262 732
imp 733 89
all 734
imp 735 89
imp 736 89
imp 731 737
imp 738 89
imp 739 104
imp 271 740
all 741
all 742
all 743
all 744
all 745
= 128 5
imp 747 89
all 748
imp 749 89
* 168 127
s 751
= 7 752
imp 753 89
all 754
imp 755 89
* 1 752
+ 757 5
= 112 758
imp 759 89
all 760
imp 761 89
imp 762 89
imp 756 763
imp 764 89
imp 643 765
imp 626 766
all 767
all 768
imp 769 89
all 770
imp 771 89
imp 750 772
imp 456 773
imp 414 774
all 775
all 776
all 777
all 778
+ 249 1
s 683
= 780 781
imp 782 89
all 783
imp 784 89
* 1 781
+ 786 112
= 17 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 785 792
imp 793 89
= 169 627
imp 795 89
all 796
imp 797 89
* 168 634
s 799
= 7 800
imp 801 89
all 802
imp 803 89
v n8
* 1 800
+ 806 5
= 805 807
imp 808 89
all 809
imp 810 89
imp 811 89
imp 804 812
imp 813 89
imp 814 395
imp 798 815
all 816
all 817
imp 818 89
imp 794 819
imp 820 89
imp 821 89
all 822
imp 823 89
imp 824 89
all 825
imp 826 89
all 827
all 828
all 829
all 830
* 168 805
s 832
= 7 833
imp 834 89
all 835
imp 836 89
v n9
* 1 833
+ 839 5
= 838 840
imp 841 89
all 842
imp 843 89
imp 844 89
imp 837 845
imp 846 89
imp 847 643
imp 626 848
all 849
all 850
= 169 112
imp 852 89
all 853
imp 854 89
= 262 758
imp 856 89
all 857
imp 858 89
imp 859 89
imp 756 860
imp 861 89
imp 862 643
imp 855 863
imp 851 864
all 865
all 866
all 867
all 868
all 869
all 870
all 871
s 634
= 251 873
imp 874 89
all 875
imp 876 89
imp 877 306
all 878
all 879
all 880
s 676
* 882 5
s 883
= 780 884
imp 885 89
all 886
imp 887 89
* 1 884
+ 889 112
= 17 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 888 895
imp 896 89
imp 897 89
imp 881 898
imp 899 89
imp 900 89
imp 248 901
imp 902 89
imp 903 89
imp 231 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 909 89
all 910
imp 911 89
= 251 805
imp 913 89
all 914
imp 915 89
imp 916 306
all 917
all 918
all 919
* 678 5
s 921
= 780 922
imp 923 89
all 924
imp 925 89
* 1 922
+ 927 112
= 17 928
imp 929 89
all 930
imp 931 89
imp 932 89
imp 926 933
imp 934 89
imp 935 89
imp 920 936
imp 937 89
imp 938 89
imp 248 939
imp 940 89
imp 941 89
imp 231 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
s 805
s 951
= 251 952
imp 953 89
all 954
imp 955 89
imp 956 306
all 957
all 958
all 959
+ 112 127
s 961
+ 962 1
s 678
s 964
* 965 5
s 966
= 963 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 961
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
imp 980 89
imp 960 981
imp 982 89
imp 983 89
imp 248 984
imp 985 89
imp 986 89
imp 231 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 995 89
imp 950 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 912 1001
all 1002
all 1003
imp 912 89
all 1005
imp 1006 89
all 1007
= 251 634
imp 1009 89
all 1010
imp 1011 89
imp 1012 306
all 1013
all 1014
all 1015
imp 794 89
imp 1016 1017
imp 1018 89
imp 1019 89
imp 248 1020
imp 1021 89
imp 1022 89
imp 231 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
all 1034
= 677 112
imp 1036 89
all 1037
imp 1038 89
s 133
+ 1040 1
= 1041 135
imp 1042 89
all 1043
imp 1044 89
imp 108 1045
imp 1039 1046
all 1047
all 1048
all 1049
all 1050
= 780 235
imp 1052 89
all 1053
imp 1054 89
+ 240 112
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1055 1061
imp 1062 89
imp 1063 89
imp 338 1064
imp 1065 89
imp 1066 89
imp 248 1067
imp 1068 89
imp 1069 89
imp 231 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
= 1 51
imp 1078 1079
all 1080
= 780 218
imp 1082 89
all 1083
imp 1084 89
+ 223 112
= 17 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1085 1091
imp 1092 89
imp 1093 89
imp 310 1094
imp 1095 89
imp 1096 89
imp 248 1097
imp 1098 89
imp 1099 89
imp 231 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 191
all 1109
s 873
= 251 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 306
all 1116
all 1117
all 1118
s 882
* 1120 5
s 1121
= 780 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 112
= 17 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1126 1133
imp 1134 89
imp 1135 89
imp 1119 1136
imp 1137 89
imp 1138 89
imp 248 1139
imp 1140 89
imp 1141 89
imp 231 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
= 251 838
imp 1151 89
all 1152
imp 1153 89
imp 1154 306
all 1155
all 1156
all 1157
s 627
* 1159 5
s 1160
= 677 1161
imp 1162 89
all 1163
imp 1164 89
* 1 1161
+ 1166 127
= 17 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1165 1172
imp 1173 89
imp 1174 89
imp 1158 1175
imp 1176 89
imp 1177 89
imp 248 1178
imp 1179 89
imp 1180 89
imp 231 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
s 838
= 251 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 306
all 1195
all 1196
all 1197
s 1159
* 1199 5
s 1200
= 780 1201
imp 1202 89
all 1203
imp 1204 89
* 1 1201
+ 1206 112
= 17 1207
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
imp 1205 1212
imp 1213 89
imp 1214 89
imp 1198 1215
imp 1216 89
imp 1217 89
imp 248 1218
imp 1219 89
imp 1220 89
imp 231 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
= 17 8
imp 1230 89
imp 1229 1231
imp 1232 89
imp 1233 89
imp 1189 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1150 1242
all 1243
all 1244
= 677 922
imp 1246 89
all 1247
imp 1248 89
+ 927 127
= 17 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
imp 1249 1255
imp 1256 89
imp 1257 89
imp 920 1258
imp 1259 89
imp 1260 89
imp 248 1261
imp 1262 89
imp 1263 89
imp 231 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 950 104
imp 1272 1273
all 1274
all 1275
= 251 951
imp 1277 89
all 1278
imp 1279 89
imp 1280 306
all 1281
all 1282
all 1283
* 964 5
s 1285
= 677 1286
imp 1287 89
all 1288
imp 1289 89
* 1 1286
+ 1291 127
= 17 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 1290 1297
imp 1298 89
imp 1299 89
imp 1284 1300
imp 1301 89
imp 1302 89
imp 248 1303
imp 1304 89
imp 1305 89
imp 231 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
= 780 1286
imp 1315 89
all 1316
imp 1317 89
+ 1291 112
= 17 1319
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
imp 1318 1324
imp 1325 89
imp 1326 89
imp 1284 1327
imp 1328 89
imp 1329 89
imp 248 1330
imp 1331 89
imp 1332 89
imp 231 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1341 104
imp 1314 1342
all 1343
all 1344
imp 1345 89
imp 1276 1346
imp 1347 89
all 1348
all 1276
+ 127 112
s 1351
+ 1352 1
= 1353 967
imp 1354 89
all 1355
imp 1356 89
+ 972 1351
= 17 1358
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
imp 1357 1363
imp 1364 89
imp 1365 89
imp 960 1366
imp 1367 89
imp 1368 89
imp 248 1369
imp 1370 89
imp 1371 89
imp 231 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1341 1380
imp 1272 1381
all 1382
all 1383
all 1384
+ 678 1
= 1386 1161
imp 1387 89
all 1388
imp 1389 89
+ 1166 262
= 17 1391
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 1390 1396
imp 1397 89
imp 1398 89
imp 1158 1399
imp 1400 89
imp 1401 89
imp 248 1402
imp 1403 89
imp 1404 89
imp 231 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
= 677 1201
imp 1414 89
all 1415
imp 1416 89
+ 1206 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1198 1426
imp 1427 89
imp 1428 89
imp 248 1429
imp 1430 89
imp 1431 89
imp 231 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
s 1190
= 251 1441
imp 1442 89
all 1443
imp 1444 89
imp 1445 306
all 1446
all 1447
all 1448
s 1199
* 1450 5
s 1451
= 780 1452
imp 1453 89
all 1454
imp 1455 89
* 1 1452
+ 1457 112
= 17 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 1456 1463
imp 1464 89
imp 1465 89
imp 1449 1466
imp 1467 89
imp 1468 89
imp 248 1469
imp 1470 89
imp 1471 89
imp 231 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
= 1 18
imp 1480 1481
imp 1440 1482
imp 1413 1483
all 1484
all 1485
all 1486
all 1487
imp 1341 108
imp 1272 1489
all 1490
all 1491
all 1492
imp 912 414
all 1494
all 1495
imp 1031 414
imp 410 1497
all 1498
all 1499
= 233 112
imp 1501 89
all 1502
imp 1503 89
imp 1341 186
imp 1272 1505
imp 1504 1506
all 1507
all 1508
all 1509
+ 5 51
= 25 1511
imp 1512 89
all 1513
imp 1514 89
imp 1031 1515
all 1516
= 169 1511
imp 1518 89
all 1519
imp 1520 89
imp 912 1521
all 1522
imp 1517 1523
all 1524
= 2 1511
imp 1526 89
all 1527
imp 1528 89
imp 1108 1529
all 1530
ind 1517
+ 1 51
hyp
spec 97 1533 1534
intro 1535
gen 1536
mp 1531 1532 1537
= 780 5
imp 1539 89
all 1540
imp 1541 89
= 6 1
= 1 1511
spec 15 1 1534
spec 14 51 1545
refl 1533
law 1547
subst 1544 1533 216 1546 1548
= 1511 1
+ 1 0
s 1551
+ 5 0
s 1553
= 1554 193
add0 1
law 1556
refl 1552
law 1558
subst 1555 1551 1 1557 1559
addS 1 0
law 1561
subst 1550 1552 193 1560 1562
subst 1544 1533 193 1563 1548
subst 1543 1533 216 1546 1564
subst 1543 216 1533 1549 1565
= 780 6
imp 1567 89
all 1568
imp 1569 89
imp 121 1570
spec 175 5 1534
spec 1571 1 1572
= 25 51
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
imp 950 89
all 1579
spec 1034 5 1534
+ 1511 1
= 1582 17
imp 1583 89
all 1584
imp 1585 89
= 113 1511
imp 1587 89
all 1588
imp 1589 89
+ 17 51
= 128 1591
imp 1592 89
all 1593
imp 1594 89
+ 1591 1
= 1596 5
imp 1597 89
all 1598
imp 1599 89
imp 1600 750
imp 1595 1601
+ 262 1
= 1603 17
imp 1604 89
all 1605
imp 1606 89
= 1603 5
imp 1608 89
all 1609
imp 1610 89
imp 108 1611
imp 1607 1612
all 1613
spec 125 17 1534
spec 1614 1533 1615
spec 1602 5 1616
= 780 1161
imp 1618 89
all 1619
imp 1620 89
+ 1166 112
= 17 1622
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1621 1627
imp 1628 89
imp 1629 89
imp 1158 1630
imp 1631 89
imp 1632 89
imp 248 1633
imp 1634 89
imp 1635 89
imp 231 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
= 128 1511
imp 1645 89
all 1646
imp 1647 89
imp 1644 1648
spec 1649 1 1534
mp 950 1650 1534
mp 1590 1617 1651
= 233 127
imp 1653 89
all 1654
imp 1655 89
imp 1229 186
imp 1189 1657
imp 1656 1658
= 233 262
imp 1660 89
all 1661
imp 1662 89
v n10
= 251 1664
imp 1665 89
all 1666
imp 1667 89
imp 1668 306
all 1669
all 1670
all 1671
* 873 5
s 1673
= 677 1674
imp 1675 89
all 1676
imp 1677 89
* 1 1674
+ 1679 127
= 17 1680
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 1678 1685
imp 1686 89
imp 1687 89
imp 1672 1688
imp 1689 89
imp 1690 89
imp 248 1691
imp 1692 89
imp 1693 89
imp 231 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
s 1664
= 251 1703
imp 1704 89
all 1705
imp 1706 89
imp 1707 306
all 1708
all 1709
all 1710
* 1111 5
s 1712
= 780 1713
imp 1714 89
all 1715
imp 1716 89
* 1 1713
+ 1718 112
= 17 1719
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
imp 1717 1724
imp 1725 89
imp 1726 89
imp 1711 1727
imp 1728 89
imp 1729 89
imp 248 1730
imp 1731 89
imp 1732 89
imp 231 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1741 186
imp 1702 1742
imp 1663 1743
all 1744
spec 1509 17 1534
spec 1745 1 1746
spec 1659 5 1747
= 113 51
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 750 89
= 7 127
imp 1755 89
all 1756
imp 1757 89
imp 1754 1758
spec 674 17 1534
spec 1759 51 1760
mp 1753 1761 1534
mp 1504 1748 1762
mp 950 1763 1534
mp 1314 1764 1534
subst 449 193 1533 1566 1765
mp 1586 1652 1766
mp 117 1534 1767
intro 1768
gen 1769
mp 1580 1581 1770
intro 1771
dne 1772
mp 108 1534 1773
intro 1774
imp 414 121
imp 1752 1776
= 128 17
imp 1778 89
all 1779
imp 1780 89
imp 108 750
imp 1781 1782
all 1783
spec 125 5 1534
spec 1784 51 1785
spec 1777 1 1786
mp 1577 1787 1534
= 216 168
imp 1789 89
all 1790
imp 1791 89
= 216 249
imp 1793 89
all 1794
imp 1795 89
imp 1341 414
imp 1796 1797
spec 1499 6 1534
spec 1798 1 1799
spec 329 5 1534
mp 1792 1800 1801
mp 912 1802 1534
mp 414 1788 1803
mp 108 1534 1804
intro 1805
mp 1578 1775 1806
intro 1807
dne 1808
mp 108 1573 1809
subst 1542 193 1533 1566 1810
intro 1811
gen 1812
intro 1813
gen 1814
mp 1525 1538 1815
intro 1816
= 112 193
imp 1818 89
all 1819
spec 468 17 1534
= 216 232
imp 1822 89
all 1823
imp 1824 89
= 233 5
imp 1826 89
all 1827
imp 1828 89
imp 1829 414
imp 1825 1830
imp 108 414
imp 410 1832
all 1833
spec 125 51 1534
spec 1834 232 1835
spec 1831 17 1836
spec 102 51 1534
mp 1825 1837 1838
mp 1504 1839 1534
mp 608 1821 1840
= 780 17
imp 1842 89
all 1843
imp 1844 89
spec 1034 1 1534
+ 0 127
s 1847
+ 1848 1
= 1849 112
imp 1850 89
all 1851
imp 1852 89
= 677 1848
imp 1854 89
all 1855
imp 1856 89
+ 0 262
s 1858
= 1386 1859
imp 1860 89
all 1861
imp 1862 89
+ 1859 1
= 1864 5
imp 1865 89
all 1866
imp 1867 89
= 1386 5
imp 1869 89
all 1870
imp 1871 89
imp 1868 1872
imp 1863 1873
+ 1159 1
= 1875 17
imp 1876 89
all 1877
imp 1878 89
= 1875 5
imp 1880 89
all 1881
imp 1882 89
imp 108 1883
imp 1879 1884
all 1885
+ 0 112
s 1887
spec 125 249 1534
spec 1886 1888 1889
spec 1874 17 1890
= 249 1888
= 676 1
imp 1893 1872
spec 110 249 1534
spec 1894 1888 1895
+ 51 112
= 1 1848
= 1848 1
+ 112 51
+ 1 127
= 128 1901
spec 15 112 1534
spec 1902 51 1903
+ 127 51
= 1 1905
= 1905 1
+ 112 0
s 1908
+ 127 0
s 1910
= 1911 193
add0 112
law 1913
refl 1909
law 1915
subst 1912 1908 112 1914 1916
addS 112 0
law 1918
subst 1907 1909 249 1917 1919
refl 1900
law 1921
subst 1906 1900 249 1920 1922
= 1848 193
spec 3 112 1534
refl 1888
law 1926
subst 1924 1887 112 1925 1927
subst 1899 249 1900 1923 1928
subst 1899 1900 1897 1904 1929
subst 1898 1888 1897 1930 1927
subst 1893 1900 1897 1904 1923
subst 1893 1897 1888 1931 1932
mp 1892 1896 1933
mp 1857 1891 1934
+ 5 127
+ 1936 1
= 1937 112
imp 1938 89
all 1939
imp 1940 89
= 1849 1936
imp 1942 89
all 1943
imp 1944 89
+ 17 262
= 1864 1946
imp 1947 89
all 1948
imp 1949 89
+ 1946 1
= 1951 5
imp 1952 89
all 1953
imp 1954 89
imp 1955 1868
imp 1950 1956
+ 0 627
s 1958
+ 1959 1
= 1960 17
imp 1961 89
all 1962
imp 1963 89
= 1960 5
imp 1965 89
all 1966
imp 1967 89
imp 108 1968
imp 1964 1969
all 1970
+ 1 112
spec 125 1888 1534
spec 1971 1972 1973
spec 1957 17 1974
= 128 127
imp 1976 89
all 1977
imp 1978 89
= 1864 18
imp 1980 89
all 1981
imp 1982 89
imp 1611 1983
imp 410 1984
+ 0 17
s 1986
+ 1987 1
= 1988 135
imp 1989 89
all 1990
imp 1991 89
imp 108 1992
imp 608 1993
all 1994
all 1995
spec 1050 0 1534
spec 1996 1 1997
spec 1995 112 1998
spec 1985 112 1999
imp 950 414
imp 608 2001
spec 1499 5 1534
spec 2002 1 2003
= 233 168
imp 2005 89
all 2006
imp 2007 89
= 233 6
imp 2009 89
all 2010
imp 2011 89
imp 2012 414
spec 437 51 1534
spec 2013 5 2014
subst 1829 127 6 1534 1534
mp 2008 2015 2016
mp 410 2004 2017
mp 1031 2018 1534
mp 414 2000 2019
spec 92 112 1534
mp 1979 2020 2021
mp 1945 1975 2022
= 1972 17
= 1936 1
imp 2025 1955
spec 110 1972 1534
spec 2026 17 2027
= 1 112
= 1386 1122
imp 2030 89
all 2031
imp 2032 89
+ 1127 262
= 17 2034
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
imp 2033 2039
imp 2040 89
imp 2041 89
imp 1119 2042
imp 2043 89
imp 2044 89
imp 248 2045
imp 2046 89
imp 2047 89
imp 231 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
= 1875 884
imp 2057 89
all 2058
imp 2059 89
+ 889 627
= 17 2061
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
imp 2060 2066
imp 2067 89
imp 2068 89
imp 881 2069
imp 2070 89
imp 2071 89
imp 248 2072
imp 2073 89
imp 2074 89
imp 231 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
+ 873 1
= 2084 1286
imp 2085 89
all 2086
imp 2087 89
+ 1291 634
= 17 2089
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
imp 2088 2094
imp 2095 89
imp 2096 89
imp 1284 2097
imp 2098 89
imp 2099 89
imp 248 2100
imp 2101 89
imp 2102 89
imp 231 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
= 780 967
imp 2112 89
all 2113
imp 2114 89
+ 972 112
= 17 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2115 2121
imp 2122 89
imp 2123 89
imp 960 2124
imp 2125 89
imp 2126 89
imp 248 2127
imp 2128 89
imp 2129 89
imp 231 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
= 1 1936
imp 2138 2139
imp 2111 2140
imp 1272 2141
= 1386 1674
imp 2143 89
all 2144
imp 2145 89
+ 1679 262
= 17 2147
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
imp 2146 2152
imp 2153 89
imp 2154 89
imp 1672 2155
imp 2156 89
imp 2157 89
imp 248 2158
imp 2159 89
imp 2160 89
imp 231 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
= 677 1713
imp 2170 89
all 2171
imp 2172 89
+ 1718 127
= 17 2174
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 2173 2179
imp 2180 89
imp 2181 89
imp 1711 2182
imp 2183 89
imp 2184 89
imp 248 2185
imp 2186 89
imp 2187 89
imp 231 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
s 1703
= 251 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 306
all 2202
all 2203
all 2204
s 1111
* 2206 5
s 2207
= 780 2208
imp 2209 89
all 2210
imp 2211 89
* 1 2208
+ 2213 112
= 17 2214
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
imp 2212 2219
imp 2220 89
imp 2221 89
imp 2205 2222
imp 2223 89
imp 2224 89
imp 248 2225
imp 2226 89
imp 2227 89
imp 231 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2236 1481
imp 2196 2237
imp 2169 2238
all 2239
all 2240
spec 1487 5 1534
spec 2241 1 2242
spec 1485 112 2243
spec 2142 17 2244
mp 1031 2245 1534
= 251 627
imp 2247 89
all 2248
imp 2249 89
imp 2250 306
all 2251
all 2252
all 2253
* 249 5
s 2255
= 2084 2256
imp 2257 89
all 2258
imp 2259 89
* 1 2256
+ 2261 634
= 17 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2260 2267
imp 2268 89
imp 2269 89
imp 2254 2270
imp 2271 89
imp 2272 89
imp 248 2273
imp 2274 89
imp 2275 89
imp 231 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
subst 2284 127 6 1534 1534
mp 2083 2246 2285
= 1875 2256
imp 2287 89
all 2288
imp 2289 89
+ 2261 627
= 17 2291
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
imp 2290 2296
imp 2297 89
imp 2298 89
imp 2254 2299
imp 2300 89
imp 2301 89
imp 248 2302
imp 2303 89
imp 2304 89
imp 231 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
s 6
= 678 193
refl 676
law 2316
subst 2315 127 6 1534 2317
subst 2313 676 2314 2318 1534
mp 2056 2286 2319
refl 17
law 2321
subst 2029 17 1972 2320 2322
mp 2024 2028 2323
mp 1941 2023 2324
mp 1853 1935 2325
mp 1039 1534 2326
intro 2327
gen 2328
mp 1033 1846 2329
intro 2330
dne 2331
mp 1845 1534 2332
intro 2333
gen 2334
mp 1820 1841 2335
intro 2336
dne 2337
intro 2338
intro 2339
intro 2340
gen 2341
gen 2342
gen 2343
mp 1510 1817 2344
intro 2345
= 17 193
imp 2347 89
all 2348
spec 468 5 1534
mp 410 2350 1534
= 251 1159
imp 2352 89
all 2353
imp 2354 89
imp 2355 306
all 2356
all 2357
all 2358
* 250 5
s 2360
= 677 2361
imp 2362 89
all 2363
imp 2364 89
* 1 2361
+ 2366 127
= 17 2367
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
imp 2365 2372
imp 2373 89
imp 2374 89
imp 2359 2375
imp 2376 89
imp 2377 89
imp 248 2378
imp 2379 89
imp 2380 89
imp 231 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
spec 1495 1 1534
spec 1494 5 2390
= 1386 2256
imp 2392 89
all 2393
imp 2394 89
+ 2261 262
= 17 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
imp 2395 2401
imp 2402 89
imp 2403 89
imp 2254 2404
imp 2405 89
imp 2406 89
imp 248 2407
imp 2408 89
imp 2409 89
imp 231 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
subst 2418 17 193 1534 1534
mp 2389 2391 2419
mp 410 1534 2420
intro 2421
gen 2422
mp 2349 2351 2423
intro 2424
dne 2425
intro 2426
intro 2427
gen 2428
gen 2429
mp 1500 2346 2430
intro 2431
imp 1150 414
all 2433
imp 1495 2434
all 2435
imp 1078 414
all 2437
ind 1495
= 1 5
spec 1080 1 1534
mp 1078 2441 1534
refl 1
law 2443
subst 2440 1 51 2442 2444
spec 92 51 1534
subst 414 51 1 2445 2446
intro 2447
gen 2448
mp 2438 2439 2449
imp 1341 89
all 2451
spec 1034 6 1534
spec 1834 1 1835
spec 1833 5 2454
imp 1229 414
spec 2456 1 1534
mp 1341 2457 1534
mp 414 2455 2458
= 677 967
imp 2460 89
all 2461
imp 2462 89
+ 972 127
= 17 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 2463 2469
imp 2470 89
imp 2471 89
imp 960 2472
imp 2473 89
imp 2474 89
imp 248 2475
imp 2476 89
imp 2477 89
imp 231 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 1480 108
imp 1440 2487
imp 2236 108
imp 2196 2489
all 2490
spec 1492 168 1534
spec 2491 1 2492
spec 2488 5 2493
mp 1341 2494 1534
mp 2486 2495 1534
mp 204 2459 2496
mp 410 1534 2497
intro 2498
gen 2499
mp 2452 2453 2500
intro 2501
dne 2502
intro 2503
gen 2504
intro 2505
gen 2506
mp 2436 2450 2507
mp 1496 2432 2508
intro 2509
= 17 0
imp 2511 89
spec 198 17 1534
mp 2512 2513 1534
spec 130 1 1534
+ 127 5
= 2516 1
spec 1902 1 1903
subst 2517 1972 17 2323 2518
mp 114 2515 2519
intro 2520
mp 132 1534 2521
intro 2522
gen 2523
mp 1033 1846 2524
intro 2525
dne 2526
mp 117 1534 2527
intro 2528
gen 2529
mp 1820 2514 2530
intro 2531
dne 2532
mp 108 1534 2533
intro 2534
= 1 17
= 677 218
imp 2537 89
all 2538
imp 2539 89
+ 223 127
= 17 2541
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 2540 2546
imp 2547 89
imp 2548 89
imp 310 2549
imp 2550 89
imp 2551 89
imp 248 2552
imp 2553 89
imp 2554 89
imp 231 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
spec 1109 5 1534
subst 2418 17 0 1534 1534
mp 2563 2564 2565
refl 5
law 2567
subst 2536 5 0 2566 2568
spec 97 1 1534
subst 204 0 5 2569 2570
mp 108 1534 2571
intro 2572
mp 2512 2535 2573
intro 2574
dne 2575
intro 2576
intro 2577
gen 2578
gen 2579
gen 2580
mp 1493 2510 2581
intro 2582
+ 262 127
s 2584
+ 2585 1
= 2586 1452
imp 2587 89
all 2588
imp 2589 89
+ 1457 2584
= 17 2591
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 2590 2596
imp 2597 89
imp 2598 89
imp 1449 2599
imp 2600 89
imp 2601 89
imp 248 2602
imp 2603 89
imp 2604 89
imp 231 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
= 677 2208
imp 2614 89
all 2615
imp 2616 89
+ 2213 127
= 17 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2617 2623
imp 2624 89
imp 2625 89
imp 2205 2626
imp 2627 89
imp 2628 89
imp 248 2629
imp 2630 89
imp 2631 89
imp 231 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2236 104
imp 2640 2641
v n11
s 2643
s 2644
= 251 2645
imp 2646 89
all 2647
imp 2648 89
imp 2649 306
all 2650
all 2651
all 2652
s 952
* 2654 5
s 2655
= 677 2656
imp 2657 89
all 2658
imp 2659 89
* 1 2656
+ 2661 127
= 17 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 2660 2667
imp 2668 89
imp 2669 89
imp 2653 2670
imp 2671 89
imp 2672 89
imp 248 2673
imp 2674 89
imp 2675 89
imp 231 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
= 780 2656
imp 2685 89
all 2686
imp 2687 89
+ 2661 112
= 17 2689
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
imp 2688 2694
imp 2695 89
imp 2696 89
imp 2653 2697
imp 2698 89
imp 2699 89
imp 248 2700
imp 2701 89
imp 2702 89
imp 231 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 104
imp 2684 2712
all 2713
spec 1276 250 1534
spec 2714 1 2715
spec 2642 18 2716
mp 1480 2717 1534
= 1875 1674
imp 2719 89
all 2720
imp 2721 89
+ 1679 627
= 17 2723
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
imp 2722 2728
imp 2729 89
imp 2730 89
imp 1672 2731
imp 2732 89
imp 2733 89
imp 248 2734
imp 2735 89
imp 2736 89
imp 231 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
+ 627 112
s 2746
+ 2747 1
= 2748 2208
imp 2749 89
all 2750
imp 2751 89
+ 2213 2746
= 17 2753
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
imp 2752 2758
imp 2759 89
imp 2760 89
imp 2205 2761
imp 2762 89
imp 2763 89
imp 248 2764
imp 2765 89
imp 2766 89
imp 231 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 1741 2775
imp 2745 2776
= 251 2643
imp 2778 89
all 2779
imp 2780 89
imp 2781 306
all 2782
all 2783
all 2784
* 951 5
s 2786
= 677 2787
imp 2788 89
all 2789
imp 2790 89
* 1 2787
+ 2792 127
= 17 2793
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 2791 2798
imp 2799 89
imp 2800 89
imp 2785 2801
imp 2802 89
imp 2803 89
imp 248 2804
imp 2805 89
imp 2806 89
imp 231 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
= 251 2644
imp 2816 89
all 2817
imp 2818 89
imp 2819 306
all 2820
all 2821
all 2822
* 952 5
s 2824
= 780 2825
imp 2826 89
all 2827
imp 2828 89
* 1 2825
+ 2830 112
= 17 2831
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
imp 2829 2836
imp 2837 89
imp 2838 89
imp 2823 2839
imp 2840 89
imp 2841 89
imp 248 2842
imp 2843 89
imp 2844 89
imp 231 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
= 1353 2656
imp 2854 89
all 2855
imp 2856 89
+ 2661 1351
= 17 2858
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
imp 2857 2863
imp 2864 89
imp 2865 89
imp 2653 2866
imp 2867 89
imp 2868 89
imp 248 2869
imp 2870 89
imp 2871 89
imp 231 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2853 2880
imp 2815 2881
all 2882
spec 1384 112 1534
spec 2883 17 2884
spec 2777 5 2885
mp 1413 2886 1534
mp 1440 2887 1534
mp 2613 2718 2888
intro 2889
intro 2890
intro 2891
gen 2892
gen 2893
gen 2894
gen 2895
mp 1488 2583 2896
intro 2897
= 963 1452
imp 2899 89
all 2900
imp 2901 89
+ 1457 961
= 17 2903
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
imp 2902 2908
imp 2909 89
imp 2910 89
imp 1449 2911
imp 2912 89
imp 2913 89
imp 248 2914
imp 2915 89
imp 2916 89
imp 231 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
imp 1644 2926
imp 2927 89
imp 2928 89
all 2929
= 780 1674
imp 2931 89
all 2932
imp 2933 89
+ 1679 112
= 17 2935
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 2934 2940
imp 2941 89
imp 2942 89
imp 1672 2943
imp 2944 89
imp 2945 89
imp 248 2946
imp 2947 89
imp 2948 89
imp 231 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
= 963 2208
imp 2958 89
all 2959
imp 2960 89
+ 2213 961
= 17 2962
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
imp 2961 2967
imp 2968 89
imp 2969 89
imp 2205 2970
imp 2971 89
imp 2972 89
imp 248 2973
imp 2974 89
imp 2975 89
imp 231 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 2957 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 1229 2990
spec 1003 17 1534
spec 2991 1 2992
mp 1341 2993 1534
+ 112 262
s 2995
+ 2996 1
= 2997 2208
imp 2998 89
all 2999
imp 3000 89
+ 2213 2995
= 17 3002
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
imp 3001 3007
imp 3008 89
imp 3009 89
imp 2205 3010
imp 3011 89
imp 3012 89
imp 248 3013
imp 3014 89
imp 3015 89
imp 231 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 2957 104
imp 1702 3025
= 780 2787
imp 3027 89
all 3028
imp 3029 89
+ 2792 112
= 17 3031
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 3030 3036
imp 3037 89
imp 3038 89
imp 2785 3039
imp 3040 89
imp 3041 89
imp 248 3042
imp 3043 89
imp 3044 89
imp 231 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 104
imp 2815 3054
all 3055
spec 1276 112 1534
spec 3056 1 3057
spec 3026 17 3058
mp 1644 1534 1534
intro 3060
intro 3061
mp 2927 1534 3062
intro 3063
dne 3064
mp 1644 3059 3065
mp 1413 3066 1534
mp 2925 1534 1534
intro 3068
intro 3069
mp 2927 1534 3070
intro 3071
dne 3072
subst 3024 1 17 3067 3073
mp 2613 1534 3074
intro 3075
gen 3076
mp 2930 2994 3077
intro 3078
dne 3079
intro 3080
intro 3081
gen 3082
gen 3083
gen 3084
mp 1385 2898 3085
intro 3086
spec 1348 1 1534
mp 1276 1534 1534
intro 3089
intro 3090
mp 1347 3088 3091
intro 3092
dne 3093
gen 3094
mp 1350 3087 3095
intro 3096
imp 2138 104
imp 2486 3098
all 3099
all 3100
imp 3101 89
imp 1345 3102
imp 3103 89
imp 1348 3104
all 3105
imp 1108 104
imp 2563 3107
all 3108
all 3109
= 677 235
imp 3111 89
all 3112
imp 3113 89
+ 240 127
= 17 3115
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 3114 3120
imp 3121 89
imp 3122 89
imp 338 3123
imp 3124 89
imp 3125 89
imp 248 3126
imp 3127 89
imp 3128 89
imp 231 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 1078 104
imp 3137 3138
all 3139
all 3140
imp 3141 89
imp 3110 3142
imp 3143 89
ind 1348
= 17 1
spec 1109 1 1534
mp 1108 3147 1534
subst 2440 1 0 3148 2444
mp 2563 2564 1534
subst 3146 0 1 3149 3150
intro 3151
intro 3152
gen 3153
gen 3154
mp 3110 1534 3155
spec 1080 5 1534
mp 3137 3157 1534
subst 3146 51 1 2445 3158
intro 3159
intro 3160
gen 3161
gen 3162
mp 3141 3156 3163
intro 3164
mp 3144 3145 3165
mp 1345 1534 1534
intro 3167
intro 3168
mp 1347 1534 3169
intro 3170
dne 3171
mp 1345 1534 3172
= 112 8
imp 3174 89
imp 1741 3175
imp 3176 89
imp 3177 89
imp 1702 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
all 3184
imp 2853 1231
imp 3186 89
imp 3187 89
imp 2815 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 1480 3196
spec 1244 17 1534
spec 3197 5 3198
mp 2486 3199 1534
= 112 17
v n12
= 251 3202
imp 3203 89
all 3204
imp 3205 89
imp 3206 306
all 3207
all 3208
all 3209
* 1190 5
s 3211
= 677 3212
imp 3213 89
all 3214
imp 3215 89
* 1 3212
+ 3217 127
= 17 3218
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
imp 3216 3223
imp 3224 89
imp 3225 89
imp 3210 3226
imp 3227 89
imp 3228 89
imp 248 3229
imp 3230 89
imp 3231 89
imp 231 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
s 3202
= 251 3241
imp 3242 89
all 3243
imp 3244 89
imp 3245 306
all 3246
all 3247
all 3248
* 1441 5
s 3250
= 780 3251
imp 3252 89
all 3253
imp 3254 89
* 1 3251
+ 3256 112
= 17 3257
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
imp 3255 3262
imp 3263 89
imp 3264 89
imp 3249 3265
imp 3266 89
imp 3267 89
imp 248 3268
imp 3269 89
imp 3270 89
imp 231 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
= 127 8
imp 3280 89
imp 3279 3281
imp 3282 89
imp 3283 89
imp 3240 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
all 3290
= 1386 2208
imp 3292 89
all 3293
imp 3294 89
+ 2213 262
= 17 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 3295 3301
imp 3302 89
imp 3303 89
imp 2205 3304
imp 3305 89
imp 3306 89
imp 248 3307
imp 3308 89
imp 3309 89
imp 231 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
v n13
= 251 3319
imp 3320 89
all 3321
imp 3322 89
imp 3323 306
all 3324
all 3325
all 3326
* 1703 5
s 3328
= 677 3329
imp 3330 89
all 3331
imp 3332 89
* 1 3329
+ 3334 127
= 17 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 3333 3340
imp 3341 89
imp 3342 89
imp 3327 3343
imp 3344 89
imp 3345 89
imp 248 3346
imp 3347 89
imp 3348 89
imp 231 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
s 3319
= 251 3358
imp 3359 89
all 3360
imp 3361 89
imp 3362 306
all 3363
all 3364
all 3365
* 2197 5
s 3367
= 780 3368
imp 3369 89
all 3370
imp 3371 89
* 1 3368
+ 3373 112
= 17 3374
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
imp 3372 3379
imp 3380 89
imp 3381 89
imp 3366 3382
imp 3383 89
imp 3384 89
imp 248 3385
imp 3386 89
imp 3387 89
imp 231 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 1231
imp 3397 89
imp 3398 89
imp 3357 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 2711 3407
spec 1244 127 1534
spec 3408 17 3409
mp 3318 3410 1534
= 127 112
= 262 127
= 627 1
+ 112 17
= 1351 1
= 1 262
refl 127
law 3418
subst 3417 127 8 1534 3419
= 1972 18
= 1 127
= 1875 3212
imp 3423 89
all 3424
imp 3425 89
+ 3217 627
= 17 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 3426 3432
imp 3433 89
imp 3434 89
imp 3210 3435
imp 3436 89
imp 3437 89
imp 248 3438
imp 3439 89
imp 3440 89
imp 231 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
= 2084 3329
imp 3450 89
all 3451
imp 3452 89
+ 3334 634
= 17 3454
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
imp 3453 3459
imp 3460 89
imp 3461 89
imp 3327 3462
imp 3463 89
imp 3464 89
imp 248 3465
imp 3466 89
imp 3467 89
imp 231 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
= 780 3329
imp 3477 89
all 3478
imp 3479 89
+ 3334 112
= 17 3481
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
imp 3480 3486
imp 3487 89
imp 3488 89
imp 3327 3489
imp 3490 89
imp 3491 89
imp 248 3492
imp 3493 89
imp 3494 89
imp 231 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
= 127 1
imp 3503 3504
imp 3476 3505
v n14
= 251 3507
imp 3508 89
all 3509
imp 3510 89
imp 3511 306
all 3512
all 3513
all 3514
* 2644 5
s 3516
= 677 3517
imp 3518 89
all 3519
imp 3520 89
* 1 3517
+ 3522 127
= 17 3523
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
imp 3521 3528
imp 3529 89
imp 3530 89
imp 3515 3531
imp 3532 89
imp 3533 89
imp 248 3534
imp 3535 89
imp 3536 89
imp 231 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
= 780 3517
imp 3546 89
all 3547
imp 3548 89
+ 3522 112
= 17 3550
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
imp 3549 3555
imp 3556 89
imp 3557 89
imp 3515 3558
imp 3559 89
imp 3560 89
imp 248 3561
imp 3562 89
imp 3563 89
imp 231 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 104
imp 3545 3573
all 3574
all 3575
s 3507
= 251 3577
imp 3578 89
all 3579
imp 3580 89
imp 3581 306
all 3582
all 3583
all 3584
* 2645 5
s 3586
= 677 3587
imp 3588 89
all 3589
imp 3590 89
* 1 3587
+ 3592 127
= 17 3593
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
imp 3591 3598
imp 3599 89
imp 3600 89
imp 3585 3601
imp 3602 89
imp 3603 89
imp 248 3604
imp 3605 89
imp 3606 89
imp 231 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
= 780 3587
imp 3616 89
all 3617
imp 3618 89
+ 3592 112
= 17 3620
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 3619 3625
imp 3626 89
imp 3627 89
imp 3585 3628
imp 3629 89
imp 3630 89
imp 248 3631
imp 3632 89
imp 3633 89
imp 231 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 104
imp 3615 3643
all 3644
all 3645
imp 3646 89
imp 3576 3647
mp 3576 1534 1534
intro 3649
intro 3650
mp 3648 1534 3651
intro 3652
dne 3653
spec 3575 112 3654
spec 3506 5 3655
mp 3449 3656 1534
mp 3240 3657 1534
refl 112
law 3659
subst 3422 112 5 3658 3660
= 25 18
= 1386 3251
imp 3663 89
all 3664
imp 3665 89
+ 3256 262
= 17 3667
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
imp 3666 3672
imp 3673 89
imp 3674 89
imp 3249 3675
imp 3676 89
imp 3677 89
imp 248 3678
imp 3679 89
imp 3680 89
imp 231 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
= 1875 3368
imp 3690 89
all 3691
imp 3692 89
+ 3373 627
= 17 3694
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
imp 3693 3699
imp 3700 89
imp 3701 89
imp 3366 3702
imp 3703 89
imp 3704 89
imp 248 3705
imp 3706 89
imp 3707 89
imp 231 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
= 112 1
imp 3396 3717
imp 3716 3718
mp 3646 1534 1534
intro 3720
intro 3721
mp 3648 1534 3722
intro 3723
dne 3724
spec 3645 17 3725
spec 3719 1 3726
mp 3689 3727 1534
mp 3279 3728 1534
subst 2029 17 1 3729 2322
refl 8
law 3731
subst 3662 1 17 3730 3732
subst 3421 5 112 3661 3733
subst 3416 8 127 3420 3734
subst 3414 3415 127 3735 1534
intro 3736
mp 3280 1534 1534
intro 3738
intro 3739
mp 3282 1534 3740
intro 3741
dne 3742
mp 3280 3737 3743
intro 3744
mp 3279 1534 1534
intro 3746
intro 3747
mp 3282 1534 3748
intro 3749
dne 3750
mp 3279 3745 3751
intro 3752
mp 3283 1534 1534
intro 3754
intro 3755
mp 3285 1534 3756
intro 3757
dne 3758
mp 3283 3753 3759
intro 3760
mp 3240 1534 1534
intro 3762
intro 3763
mp 3285 1534 3764
intro 3765
dne 3766
mp 3240 3761 3767
intro 3768
mp 3286 3769 1534
mp 3413 1534 3770
intro 3771
gen 3772
mp 3288 1534 3773
intro 3774
dne 3775
mp 3412 1534 3776
intro 3777
gen 3778
mp 3291 3411 3779
intro 3780
dne 3781
intro 3782
mp 3174 1534 1534
intro 3784
intro 3785
mp 3176 1534 3786
intro 3787
dne 3788
mp 3174 3783 3789
intro 3790
mp 1741 1534 1534
intro 3792
intro 3793
mp 3176 1534 3794
intro 3795
dne 3796
mp 1741 3791 3797
intro 3798
mp 3177 1534 1534
intro 3800
intro 3801
mp 3179 1534 3802
intro 3803
dne 3804
mp 3177 3799 3805
intro 3806
mp 1702 1534 1534
intro 3808
intro 3809
mp 3179 1534 3810
intro 3811
dne 3812
mp 1702 3807 3813
intro 3814
mp 3180 3815 1534
mp 3201 1534 3816
intro 3817
gen 3818
mp 3182 1534 3819
intro 3820
dne 3821
mp 37 1534 3822
intro 3823
gen 3824
mp 3185 3200 3825
intro 3826
dne 3827
intro 3828
intro 3829
gen 3830
gen 3831
mp 3101 3173 3832
intro 3833
intro 3834
gen 3835
mp 3106 3166 3836
mp 1349 3097 3837
intro 3838
imp 3185 89
imp 2853 3281
imp 3841 89
imp 3842 89
imp 2815 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
* 678 17
s 3852
= 7 3853
imp 3854 89
all 3855
imp 3856 89
* 1 3853
+ 3858 5
= 112 3859
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
imp 3857 3864
imp 3865 89
imp 3866 89
all 3867
= 262 388
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
imp 377 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
all 3878
spec 405 5 1534
spec 3879 1 3880
spec 403 112 3881
= 262 8
imp 3883 89
imp 3279 3884
imp 3885 89
imp 3886 89
imp 3240 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
* 1199 112
s 3896
= 7 3897
imp 3898 89
all 3899
imp 3900 89
* 1 3897
+ 3902 5
= 127 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
imp 3901 3908
imp 3909 89
imp 3910 89
all 3911
imp 862 89
all 3913
imp 3914 89
= 627 388
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
imp 377 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
all 3925
spec 405 17 1534
spec 3926 5 3927
spec 3915 676 3928
= 627 8
imp 3930 89
imp 3396 3931
imp 3932 89
imp 3933 89
imp 3357 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
= 1386 3212
imp 3943 89
all 3944
imp 3945 89
+ 3217 262
= 17 3947
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
imp 3946 3952
imp 3953 89
imp 3954 89
imp 3210 3955
imp 3956 89
imp 3957 89
imp 248 3958
imp 3959 89
imp 3960 89
imp 231 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
= 262 25
imp 3970 89
imp 3279 3971
imp 3972 89
imp 3973 89
imp 3969 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
spec 3940 5 1534
spec 3977 1 1534
= 262 224
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 222 3986
imp 3987 89
= 262 241
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 239 3993
imp 3994 89
= 805 264
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
imp 261 4000
imp 4001 89
= 805 279
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 277 4007
imp 4008 89
= 805 297
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 295 4014
imp 4015 89
imp 4009 4016
imp 4002 4017
imp 1668 4018
all 4019
all 4020
all 4021
= 262 2935
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
imp 2934 4027
imp 4028 89
imp 4029 89
imp 4022 4030
imp 4031 89
imp 4032 89
imp 3995 4033
imp 4034 89
imp 4035 89
imp 3988 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
spec 2813 112 1534
* 51 112
s 4043
= 216 4044
imp 4045 89
all 4046
imp 4047 89
* 1 4044
+ 4049 0
= 127 4050
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
imp 4048 4055
imp 4056 89
* 232 112
s 4058
= 233 4059
imp 4060 89
all 4061
imp 4062 89
* 1 4059
+ 4064 51
= 127 4065
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
imp 4063 4070
imp 4071 89
* 249 627
s 4073
= 169 4074
imp 4075 89
all 4076
imp 4077 89
* 1 4074
+ 4079 17
= 634 4080
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
imp 4078 4085
imp 4086 89
* 250 627
s 4088
= 7 4089
imp 4090 89
all 4091
imp 4092 89
* 1 4089
+ 4094 5
= 634 4095
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 4093 4100
imp 4101 89
* 289 627
s 4103
= 288 4104
imp 4105 89
all 4106
imp 4107 89
* 1 4104
+ 4109 18
= 634 4110
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
imp 4108 4115
imp 4116 89
imp 4102 4117
imp 4087 4118
imp 1154 4119
all 4120
all 4121
all 4122
* 1159 112
s 4124
= 169 4125
imp 4126 89
all 4127
imp 4128 89
* 1 4125
+ 4130 17
= 127 4131
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
imp 4129 4136
imp 4137 89
imp 4138 89
imp 4123 4139
imp 4140 89
imp 4141 89
imp 4072 4142
imp 4143 89
imp 4144 89
imp 4057 4145
imp 4146 89
spec 4039 17 1534
mp 4057 1534 1534
mp 4072 1534 1534
+ 882 1
= 4151 2197
imp 4152 89
all 4153
imp 4154 89
* 676 634
s 4156
= 780 4157
imp 4158 89
all 4159
imp 4160 89
* 1 4157
+ 4162 112
= 805 4163
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
imp 4161 4168
imp 4169 89
* 882 634
s 4171
= 7 4172
imp 4173 89
all 4174
imp 4175 89
* 1 4172
+ 4177 5
= 805 4178
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
imp 4176 4183
imp 4184 89
s 135
+ 4186 1
* 1120 634
s 4188
= 4187 4189
imp 4190 89
all 4191
imp 4192 89
* 1 4189
+ 4194 135
= 805 4195
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 4193 4200
imp 4201 89
imp 4185 4202
imp 4170 4203
imp 4155 4204
+ 964 1
= 4206 2645
imp 4207 89
all 4208
imp 4209 89
* 678 805
s 4211
= 169 4212
imp 4213 89
all 4214
imp 4215 89
* 1 4212
+ 4217 17
= 838 4218
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 4216 4223
imp 4224 89
* 964 805
s 4226
= 7 4227
imp 4228 89
all 4229
imp 4230 89
* 1 4227
+ 4232 5
= 838 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
imp 4231 4238
imp 4239 89
* 965 805
s 4241
= 288 4242
imp 4243 89
all 4244
imp 4245 89
* 1 4242
+ 4247 18
= 838 4248
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
imp 4246 4253
imp 4254 89
imp 4240 4255
imp 4225 4256
imp 4210 4257
all 4258
s 3241
= 251 4260
imp 4261 89
all 4262
imp 4263 89
* 249 838
s 4265
= 169 4266
imp 4267 89
all 4268
imp 4269 89
* 1 4266
+ 4271 17
= 1664 4272
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
imp 4270 4277
imp 4278 89
* 250 838
s 4280
= 7 4281
imp 4282 89
all 4283
imp 4284 89
* 1 4281
+ 4286 5
= 1664 4287
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
imp 4285 4292
imp 4293 89
* 289 838
s 4295
= 288 4296
imp 4297 89
all 4298
imp 4299 89
* 1 4296
+ 4301 18
= 1664 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 4300 4307
imp 4308 89
imp 4294 4309
imp 4279 4310
imp 4264 4311
all 4312
all 4313
spec 4314 17 1534
spec 4259 5 4315
spec 4205 1 4316
+ 838 1
= 4318 1441
imp 4319 89
all 4320
imp 4321 89
= 4151 1664
imp 4323 89
all 4324
imp 4325 89
+ 1664 1
= 4327 5
imp 4328 89
all 4329
imp 4330 89
= 4151 5
imp 4332 89
all 4333
imp 4334 89
imp 4331 4335
imp 4326 4336
= 4206 17
imp 4338 89
all 4339
imp 4340 89
= 4206 5
imp 4342 89
all 4343
imp 4344 89
imp 108 4345
imp 4341 4346
all 4347
s 168
spec 125 4349 1534
spec 4348 805 4350
spec 4337 952 4351
mp 1154 4352 1534
+ 1190 1
= 4354 1441
imp 4355 89
all 4356
imp 4357 89
= 4318 1190
imp 4359 89
all 4360
imp 4361 89
= 4327 1703
imp 4363 89
all 4364
imp 4365 89
+ 1703 1
= 4367 5
imp 4368 89
all 4369
imp 4370 89
imp 4371 4331
imp 4366 4372
+ 2643 1
= 4374 17
imp 4375 89
all 4376
imp 4377 89
= 4374 5
imp 4379 89
all 4380
imp 4381 89
imp 108 4382
imp 4378 4383
all 4384
spec 125 805 1534
spec 4385 951 4386
spec 4373 952 4387
spec 102 805 1534
mp 4362 4388 4389
= 4354 1190
imp 4391 89
all 4392
imp 4393 89
= 4367 1703
imp 4395 89
all 4396
imp 4397 89
imp 4371 4371
imp 4398 4399
+ 2644 1
= 4401 17
imp 4402 89
all 4403
imp 4404 89
= 4401 5
imp 4406 89
all 4407
imp 4408 89
imp 108 4409
imp 4405 4410
all 4411
spec 125 951 1534
spec 4412 951 4413
spec 4400 952 4414
spec 92 951 1534
mp 4394 4415 4416
spec 102 951 1534
mp 4358 4417 4418
mp 4358 4390 4419
mp 4322 4353 4420
mp 1445 4317 4421
mp 4087 4422 1534
mp 4102 4423 1534
intro 4424
intro 4425
intro 4426
gen 4427
gen 4428
gen 4429
mp 4123 1534 4430
mp 4138 4431 1534
intro 4432
mp 4141 4150 4433
intro 4434
mp 4144 4149 4435
intro 4436
mp 4147 4148 4437
intro 4438
mp 4041 4042 4439
intro 4440
mp 2815 1534 4441
imp 1707 4018
all 4443
all 4444
all 4445
= 169 1713
imp 4447 89
all 4448
imp 4449 89
+ 1718 17
= 262 4451
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
imp 4450 4456
imp 4457 89
imp 4458 89
imp 4446 4459
imp 4460 89
imp 4461 89
imp 3995 4462
imp 4463 89
imp 4464 89
imp 3988 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
spec 2851 112 1534
imp 1194 4119
all 4472
all 4473
all 4474
imp 4475 3911
imp 4476 89
imp 4477 89
imp 4072 4478
imp 4479 89
imp 4480 89
imp 4057 4481
imp 4482 89
spec 4468 17 1534
= 4151 1703
imp 4485 89
all 4486
imp 4487 89
imp 4371 4335
imp 4488 4489
spec 4348 951 4350
spec 4490 952 4491
mp 1194 4492 1534
mp 4358 4493 4418
mp 1445 4317 4494
mp 4087 4495 1534
mp 4102 4496 1534
intro 4497
intro 4498
intro 4499
gen 4500
gen 4501
gen 4502
mp 4475 1534 4503
mp 3910 4504 1534
intro 4505
mp 4477 4150 4506
intro 4507
mp 4480 4149 4508
intro 4509
mp 4483 4484 4510
intro 4511
mp 4470 4471 4512
intro 4513
mp 2853 1534 4514
* 1450 112
s 4516
= 288 4517
imp 4518 89
all 4519
imp 4520 89
* 1 4517
+ 4522 18
= 127 4523
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
imp 4521 4528
imp 4529 89
= 1386 4517
imp 4531 89
all 4532
imp 4533 89
+ 4522 262
= 127 4535
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
imp 4534 4540
imp 4541 89
* 2206 127
s 4543
= 1875 4544
imp 4545 89
all 4546
imp 4547 89
* 1 4544
+ 4549 627
= 262 4550
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 4548 4555
imp 4556 89
= 7 4544
imp 4558 89
all 4559
imp 4560 89
+ 4549 5
= 262 4562
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
imp 4561 4567
imp 4568 89
= 262 1
imp 4569 4570
imp 4557 4571
* 2654 262
s 4573
= 169 4574
imp 4575 89
all 4576
imp 4577 89
* 1 4574
+ 4579 17
= 627 4580
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 4578 4585
imp 4586 89
= 7 4574
imp 4588 89
all 4589
imp 4590 89
+ 4579 5
= 627 4592
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
imp 4591 4597
imp 4598 89
imp 4599 104
imp 4587 4600
all 4601
= 7 4074
imp 4603 89
all 4604
imp 4605 89
+ 4079 5
= 634 4607
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
imp 4606 4612
imp 4613 89
imp 4614 104
imp 4087 4615
all 4616
all 4617
= 805 732
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
imp 731 4623
imp 4624 89
imp 4625 104
imp 4002 4626
all 4627
all 4628
all 4629
spec 745 112 1534
spec 4630 17 4631
spec 4618 964 4632
spec 4602 127 4633
spec 4572 8 4634
mp 4542 4635 1534
+ 1199 1
= 4637 1199
imp 4638 89
all 4639
imp 4640 89
+ 1111 1
= 4642 1111
imp 4643 89
all 4644
imp 4645 89
* 873 127
s 4647
= 780 4648
imp 4649 89
all 4650
imp 4651 89
* 1 4648
+ 4653 112
= 262 4654
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
imp 4652 4659
imp 4660 89
* 1111 127
s 4662
= 7 4663
imp 4664 89
all 4665
imp 4666 89
* 1 4663
+ 4668 5
= 262 4669
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 4667 4674
imp 4675 89
= 4187 4544
imp 4677 89
all 4678
imp 4679 89
+ 4549 135
= 262 4681
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
imp 4680 4686
imp 4687 89
imp 4676 4688
imp 4661 4689
imp 4646 4690
+ 952 1
= 4692 952
imp 4693 89
all 4694
imp 4695 89
* 951 262
s 4697
= 169 4698
imp 4699 89
all 4700
imp 4701 89
* 1 4698
+ 4703 17
= 627 4704
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
imp 4702 4709
imp 4710 89
* 952 262
s 4712
= 7 4713
imp 4714 89
all 4715
imp 4716 89
* 1 4713
+ 4718 5
= 627 4719
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
imp 4717 4724
imp 4725 89
= 288 4574
imp 4727 89
all 4728
imp 4729 89
+ 4579 18
= 627 4731
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
imp 4730 4736
imp 4737 89
imp 4726 4738
imp 4711 4739
imp 4696 4740
all 4741
imp 1445 4119
all 4743
all 4744
spec 4745 262 1534
spec 4742 5 4746
spec 4691 1 4747
spec 92 964 1534
mp 4641 4748 4749
mp 4138 4750 1534
mp 3910 4751 1534
mp 4530 4636 4752
mp 3280 4515 4753
intro 4754
mp 3842 4442 4755
intro 4756
mp 3845 3981 4757
intro 4758
mp 3979 3980 4759
intro 4760
mp 3942 1534 4761
intro 4762
gen 4763
mp 3912 3929 4764
intro 4765
dne 4766
mp 3895 1534 4767
intro 4768
gen 4769
mp 3868 3882 4770
intro 4771
dne 4772
intro 4773
mp 1135 1534 1534
intro 4775
intro 4776
mp 1137 1534 4777
intro 4778
dne 4779
mp 1135 4774 4780
intro 4781
mp 1119 1534 1534
intro 4783
intro 4784
mp 1137 1534 4785
intro 4786
dne 4787
mp 1119 4782 4788
intro 4789
mp 1138 1534 1534
intro 4791
intro 4792
mp 1140 1534 4793
intro 4794
dne 4795
mp 1138 4790 4796
intro 4797
mp 248 1534 1534
intro 4799
intro 4800
mp 1140 1534 4801
intro 4802
dne 4803
mp 248 4798 4804
intro 4805
mp 1141 1534 1534
intro 4807
intro 4808
mp 1143 1534 4809
intro 4810
dne 4811
mp 1141 4806 4812
intro 4813
mp 231 1534 1534
intro 4815
intro 4816
mp 1143 1534 4817
intro 4818
dne 4819
mp 231 4814 4820
intro 4821
mp 1144 4822 1534
mp 3851 1534 4823
intro 4824
gen 4825
mp 1146 1534 4826
intro 4827
dne 4828
mp 3840 1534 4829
intro 4830
gen 4831
mp 1149 1534 4832
intro 4833
dne 4834
intro 4835
gen 4836
gen 4837
mp 1245 3839 4838
intro 4839
= 5 0
* 51 17
s 4842
= 677 4843
imp 4844 89
all 4845
imp 4846 89
* 1 4843
+ 4848 127
= 112 4849
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 4847 4854
imp 4855 89
= 7 4843
imp 4857 89
all 4858
imp 4859 89
+ 4848 5
= 112 4861
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 4860 4866
imp 4867 89
imp 4868 3717
imp 4856 4869
= 169 4044
imp 4871 89
all 4872
imp 4873 89
+ 4049 17
= 127 4875
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
imp 4874 4880
imp 4881 89
= 7 4044
imp 4883 89
all 4884
imp 4885 89
+ 4049 5
= 127 4887
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
imp 4886 4892
imp 4893 89
imp 4894 104
imp 4882 4895
all 4896
= 627 264
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
imp 261 4902
imp 4903 89
= 627 732
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
imp 731 4909
imp 4910 89
imp 4911 104
imp 4904 4912
all 4913
all 4914
all 4915
spec 745 5 1534
spec 4916 1 4917
spec 743 0 4918
spec 4897 17 4919
spec 4870 0 4920
mp 1093 4921 1534
mp 231 4922 1534
intro 4923
mp 1093 1534 1534
intro 4925
intro 4926
mp 1095 1534 4927
intro 4928
dne 4929
mp 1093 4924 4930
intro 4931
mp 310 1534 1534
intro 4933
intro 4934
mp 1095 1534 4935
intro 4936
dne 4937
mp 310 4932 4938
intro 4939
mp 1096 1534 1534
intro 4941
intro 4942
mp 1098 1534 4943
intro 4944
dne 4945
mp 1096 4940 4946
intro 4947
mp 1098 1534 4801
intro 4949
dne 4950
mp 248 4948 4951
intro 4952
mp 1099 1534 1534
intro 4954
intro 4955
mp 1101 1534 4956
intro 4957
dne 4958
mp 1099 4953 4959
intro 4960
mp 1101 1534 4817
intro 4962
dne 4963
mp 231 4961 4964
intro 4965
mp 1102 4966 1534
mp 2511 1534 4967
intro 4968
gen 4969
mp 1104 1534 4970
intro 4971
dne 4972
mp 4841 1534 4973
intro 4974
gen 4975
mp 1107 1534 4976
intro 4977
dne 4978
intro 4979
gen 4980
mp 1110 4840 4981
intro 4982
= 5 51
= 17 51
* 232 17
s 4986
= 677 4987
imp 4988 89
all 4989
imp 4990 89
* 1 4987
+ 4992 127
= 112 4993
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
imp 4991 4998
imp 4999 89
= 7 4987
imp 5001 89
all 5002
imp 5003 89
+ 4992 5
= 112 5005
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
imp 5004 5010
imp 5011 89
imp 5012 3717
imp 5000 5013
= 169 4059
imp 5015 89
all 5016
imp 5017 89
+ 4064 17
= 127 5019
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
imp 5018 5024
imp 5025 89
= 7 4059
imp 5027 89
all 5028
imp 5029 89
+ 4064 5
= 127 5031
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 5030 5036
imp 5037 89
imp 5038 104
imp 5026 5039
all 5040
spec 743 51 4918
spec 5041 17 5042
spec 5014 51 5043
mp 1063 5044 1534
mp 248 5045 1534
intro 5046
mp 1063 1534 1534
intro 5048
intro 5049
mp 1065 1534 5050
intro 5051
dne 5052
mp 1063 5047 5053
intro 5054
mp 338 1534 1534
intro 5056
intro 5057
mp 1065 1534 5058
intro 5059
dne 5060
mp 338 5055 5061
intro 5062
mp 1066 1534 1534
intro 5064
intro 5065
mp 1068 1534 5066
intro 5067
dne 5068
mp 1066 5063 5069
intro 5070
mp 1068 1534 4801
intro 5072
dne 5073
mp 248 5071 5074
intro 5075
mp 1069 1534 1534
intro 5077
intro 5078
mp 1071 1534 5079
intro 5080
dne 5081
mp 1069 5076 5082
intro 5083
mp 1071 1534 4817
intro 5085
dne 5086
mp 231 5084 5087
intro 5088
mp 1072 5089 1534
mp 4985 1534 5090
intro 5091
gen 5092
mp 1074 1534 5093
intro 5094
dne 5095
mp 4984 1534 5096
intro 5097
gen 5098
mp 1077 1534 5099
intro 5100
dne 5101
intro 5102
gen 5103
mp 1081 4983 5104
intro 5105
+ 676 17
+ 5107 1
= 5108 135
imp 5109 89
all 5110
imp 5111 89
= 1041 5107
imp 5113 89
all 5114
imp 5115 89
+ 262 112
s 5117
+ 5118 1
+ 678 112
= 5119 5120
imp 5121 89
all 5122
imp 5123 89
+ 5120 1
= 5125 5
imp 5126 89
all 5127
imp 5128 89
= 5119 5
imp 5130 89
all 5131
imp 5132 89
imp 5129 5133
imp 5124 5134
+ 627 127
s 5136
+ 5137 1
= 5138 17
imp 5139 89
all 5140
imp 5141 89
= 5138 5
imp 5143 89
all 5144
imp 5145 89
imp 108 5146
imp 5142 5147
all 5148
+ 249 5
spec 125 4186 1534
spec 5149 5150 5151
spec 5135 25 5152
= 4186 5150
= 1040 1
imp 5155 5133
spec 110 4186 1534
spec 5156 5150 5157
= 1 5107
s 128
= 677 5160
spec 11 112 1534
spec 5161 5 5162
refl 5150
law 5164
subst 5159 5150 4186 5163 5165
mp 5154 5158 5166
mp 5116 5153 5167
= 1386 127
imp 5169 89
all 5170
imp 5171 89
= 5125 2516
imp 5173 89
all 5174
imp 5175 89
imp 121 5176
imp 5172 5177
= 1875 262
imp 5179 89
all 5180
imp 5181 89
+ 1159 17
+ 5183 1
= 5184 590
imp 5185 89
all 5186
imp 5187 89
imp 108 5188
imp 5182 5189
all 5190
= 2084 112
imp 5192 89
all 5193
imp 5194 89
+ 873 17
+ 5196 1
= 5197 135
imp 5198 89
all 5199
imp 5200 89
imp 108 5201
imp 5195 5202
all 5203
all 5204
spec 144 249 1534
spec 5205 17 5206
spec 5191 5 5207
spec 5178 1 5208
mp 1039 5209 1534
mp 108 5210 1534
mp 5112 5168 5211
intro 5212
intro 5213
gen 5214
gen 5215
gen 5216
gen 5217
mp 1051 5106 5218
intro 5219
imp 1034 1007
all 5221
imp 1108 89
all 5223
imp 5224 89
ind 1034
spec 5223 0 1534
mp 325 5227 1534
intro 5228
mp 5225 5226 5229
spec 1007 1 1534
intro 5231
gen 5232
mp 5222 5230 5233
mp 1035 5220 5234
intro 5235
imp 1150 89
all 5237
imp 5238 89
imp 1007 5239
all 5240
imp 1078 89
all 5242
imp 5243 89
ind 1007
spec 5242 51 1534
mp 353 5246 1534
intro 5247
mp 5244 5245 5248
imp 2138 89
all 5250
imp 5251 89
imp 2930 89
imp 1341 5253
spec 1003 5 1534
spec 5254 1 5255
mp 912 5256 1534
imp 1480 89
all 5258
imp 5259 89
spec 5258 13 1534
mp 995 1534 1534
intro 5262
intro 5263
mp 997 1534 5264
intro 5265
dne 5266
mp 995 5261 5267
intro 5268
mp 5260 1534 5269
intro 5270
gen 5271
mp 1000 5257 5272
intro 5273
dne 5274
mp 5252 1534 5275
intro 5276
gen 5277
mp 1006 1534 5278
intro 5279
dne 5280
intro 5281
gen 5282
mp 5241 5249 5283
mp 1008 5236 5284
intro 5285
= 2997 1452
imp 5287 89
all 5288
imp 5289 89
+ 1457 2995
= 17 5291
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
imp 5290 5296
imp 5297 89
imp 5298 89
imp 1449 5299
imp 5300 89
imp 5301 89
imp 248 5302
imp 5303 89
imp 5304 89
imp 231 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
imp 1644 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
+ 112 627
s 5320
+ 5321 1
= 5322 2208
imp 5323 89
all 5324
imp 5325 89
+ 2213 5320
= 17 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 5326 5332
imp 5333 89
imp 5334 89
imp 2205 5335
imp 5336 89
imp 5337 89
imp 248 5338
imp 5339 89
imp 5340 89
imp 231 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
imp 2957 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
+ 112 634
s 5356
+ 5357 1
= 5358 2656
imp 5359 89
all 5360
imp 5361 89
+ 2661 5356
= 17 5363
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
imp 5362 5368
imp 5369 89
imp 5370 89
imp 2653 5371
imp 5372 89
imp 5373 89
imp 248 5374
imp 5375 89
imp 5376 89
imp 231 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
imp 3053 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
spec 5389 1 1534
= 127 224
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
imp 222 5397
imp 5398 89
= 127 241
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
imp 239 5404
imp 5405 89
= 634 264
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
imp 261 5411
imp 5412 89
= 634 279
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
imp 277 5418
imp 5419 89
= 634 297
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
imp 295 5425
imp 5426 89
imp 5420 5427
imp 5413 5428
imp 1154 5429
all 5430
all 5431
all 5432
= 169 1161
imp 5434 89
all 5435
imp 5436 89
+ 1166 17
= 127 5438
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
imp 5437 5443
imp 5444 89
imp 5445 89
imp 5433 5446
imp 5447 89
imp 5448 89
imp 5406 5449
imp 5450 89
imp 5451 89
imp 5399 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
spec 2955 17 1534
= 216 4843
imp 5459 89
all 5460
imp 5461 89
+ 4848 0
= 112 5463
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
imp 5462 5468
imp 5469 89
= 233 4987
imp 5471 89
all 5472
imp 5473 89
+ 4992 51
= 112 5475
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 5474 5480
imp 5481 89
= 169 514
imp 5483 89
all 5484
imp 5485 89
* 1 514
+ 5487 17
= 627 5488
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
imp 5486 5493
imp 5494 89
* 250 262
s 5496
= 7 5497
imp 5498 89
all 5499
imp 5500 89
* 1 5497
+ 5502 5
= 627 5503
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
imp 5501 5508
imp 5509 89
* 289 262
s 5511
= 288 5512
imp 5513 89
all 5514
imp 5515 89
* 1 5512
+ 5517 18
= 627 5518
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
imp 5516 5523
imp 5524 89
imp 5510 5525
imp 5495 5526
imp 916 5527
all 5528
all 5529
all 5530
imp 5531 3867
imp 5532 89
imp 5533 89
imp 5482 5534
imp 5535 89
imp 5536 89
imp 5470 5537
imp 5538 89
spec 5455 5 1534
mp 5470 1534 1534
mp 5482 1534 1534
= 4151 1190
imp 5543 89
all 5544
imp 5545 89
* 676 627
s 5547
= 780 5548
imp 5549 89
all 5550
imp 5551 89
* 1 5548
+ 5553 112
= 634 5554
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
imp 5552 5559
imp 5560 89
* 882 627
s 5562
= 7 5563
imp 5564 89
all 5565
imp 5566 89
* 1 5563
+ 5568 5
= 634 5569
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
imp 5567 5574
imp 5575 89
* 1120 627
s 5577
= 4187 5578
imp 5579 89
all 5580
imp 5581 89
* 1 5578
+ 5583 135
= 634 5584
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 5582 5589
imp 5590 89
imp 5576 5591
imp 5561 5592
imp 5546 5593
= 4206 1703
imp 5595 89
all 5596
imp 5597 89
* 678 634
s 5599
= 169 5600
imp 5601 89
all 5602
imp 5603 89
* 1 5600
+ 5605 17
= 805 5606
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
imp 5604 5611
imp 5612 89
* 964 634
s 5614
= 7 5615
imp 5616 89
all 5617
imp 5618 89
* 1 5615
+ 5620 5
= 805 5621
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
imp 5619 5626
imp 5627 89
* 965 634
s 5629
= 288 5630
imp 5631 89
all 5632
imp 5633 89
* 1 5630
+ 5635 18
= 805 5636
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 5634 5641
imp 5642 89
imp 5628 5643
imp 5613 5644
imp 5598 5645
all 5646
* 249 805
s 5648
= 169 5649
imp 5650 89
all 5651
imp 5652 89
* 1 5649
+ 5654 17
= 838 5655
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
imp 5653 5660
imp 5661 89
* 250 805
s 5663
= 7 5664
imp 5665 89
all 5666
imp 5667 89
* 1 5664
+ 5669 5
= 838 5670
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
imp 5668 5675
imp 5676 89
* 289 805
s 5678
= 288 5679
imp 5680 89
all 5681
imp 5682 89
* 1 5679
+ 5684 18
= 838 5685
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
imp 5683 5690
imp 5691 89
imp 5677 5692
imp 5662 5693
imp 2819 5694
all 5695
all 5696
spec 5697 17 1534
spec 5647 5 5698
spec 5594 1 5699
+ 805 1
= 5701 951
imp 5702 89
all 5703
imp 5704 89
= 4151 838
imp 5706 89
all 5707
imp 5708 89
= 4318 5
imp 5710 89
all 5711
imp 5712 89
imp 5713 4335
imp 5709 5714
spec 4348 634 4350
spec 5715 873 5716
mp 916 5717 1534
spec 102 634 1534
mp 5705 5718 5719
mp 1280 5700 5720
mp 5495 5721 1534
mp 5510 5722 1534
intro 5723
intro 5724
intro 5725
gen 5726
gen 5727
gen 5728
mp 5531 1534 5729
mp 3866 5730 1534
intro 5731
mp 5533 5542 5732
intro 5733
mp 5536 5541 5734
intro 5735
mp 5539 5540 5736
intro 5737
mp 5457 5458 5738
intro 5739
mp 2957 1534 5740
= 169 1441
imp 5742 89
all 5743
imp 5744 89
imp 643 395
imp 5745 5746
all 5747
all 5748
imp 5749 89
imp 5334 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
all 5756
= 169 2197
imp 5758 89
all 5759
imp 5760 89
imp 5761 815
all 5762
all 5763
imp 5764 89
imp 2696 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 847 395
imp 798 5774
all 5775
all 5776
imp 5777 89
imp 794 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
all 5786
= 1664 807
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
imp 804 5792
imp 5793 89
imp 5794 395
imp 798 5795
all 5796
all 5797
imp 5798 89
imp 794 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
all 5807
all 5808
spec 830 17 1534
spec 5809 5 5810
spec 5787 882 5811
spec 5773 1972 5812
+ 127 634
s 5814
+ 5815 1
= 5816 2656
imp 5817 89
all 5818
imp 5819 89
+ 2661 5814
= 17 5821
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
imp 5820 5826
imp 5827 89
imp 5828 89
imp 2653 5829
imp 5830 89
imp 5831 89
imp 248 5832
imp 5833 89
imp 5834 89
imp 231 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 4264 306
all 5844
all 5845
all 5846
+ 262 805
s 5848
+ 5849 1
s 1441
* 5851 5
s 5852
= 5850 5853
imp 5854 89
all 5855
imp 5856 89
* 1 5853
+ 5858 5848
= 17 5859
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
imp 5857 5864
imp 5865 89
imp 5866 89
imp 5847 5867
imp 5868 89
imp 5869 89
imp 248 5870
imp 5871 89
imp 5872 89
imp 231 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
= 112 224
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 222 5886
imp 5887 89
= 112 241
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 239 5893
imp 5894 89
= 627 279
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 277 5900
imp 5901 89
= 627 297
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
imp 295 5907
imp 5908 89
imp 5902 5909
imp 4904 5910
imp 2649 5911
all 5912
all 5913
all 5914
= 112 5821
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
imp 5820 5920
imp 5921 89
imp 5922 89
imp 5915 5923
imp 5924 89
imp 5925 89
imp 5895 5926
imp 5927 89
imp 5928 89
imp 5888 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
spec 5879 5 1534
spec 5932 1 1534
* 51 127
s 5937
= 216 5938
imp 5939 89
all 5940
imp 5941 89
* 1 5938
+ 5943 0
= 262 5944
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
imp 5942 5949
imp 5950 89
= 216 1111
imp 5952 89
all 5953
imp 5954 89
= 216 952
imp 5956 89
all 5957
imp 5958 89
* 51 262
s 5960
= 7 5961
imp 5962 89
all 5963
imp 5964 89
* 1 5961
+ 5966 5
= 627 5967
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
imp 5965 5972
imp 5973 89
imp 5974 4868
imp 5959 5975
spec 5748 0 1534
spec 5976 0 5977
spec 329 1159 1534
mp 5955 5978 5979
mp 5951 5980 1534
mp 231 1534 5981
* 232 127
s 5983
= 233 5984
imp 5985 89
all 5986
imp 5987 89
* 1 5984
+ 5989 51
= 262 5990
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
imp 5988 5995
imp 5996 89
= 233 1111
imp 5998 89
all 5999
imp 6000 89
= 233 952
imp 6002 89
all 6003
imp 6004 89
* 232 262
s 6006
= 7 6007
imp 6008 89
all 6009
imp 6010 89
* 1 6007
+ 6012 5
= 627 6013
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
imp 6011 6018
imp 6019 89
imp 6020 5012
imp 6005 6021
spec 5748 51 1534
spec 6022 51 6023
= 216 873
imp 6025 89
all 6026
imp 6027 89
imp 414 2012
spec 175 51 1534
spec 6029 1159 6030
spec 329 627 1534
mp 6028 6031 6032
mp 6001 6024 6033
mp 5997 6034 1534
mp 248 1534 6035
= 17 838
imp 6037 89
* 289 634
s 6039
= 288 6040
imp 6041 89
all 6042
imp 6043 89
* 1 6040
+ 6045 18
= 805 6046
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
imp 6044 6051
imp 6052 89
+ 289 1
= 6054 2197
imp 6055 89
all 6056
imp 6057 89
+ 1120 1
= 6059 2645
imp 6060 89
all 6061
imp 6062 89
* 1120 805
s 6064
= 7 6065
imp 6066 89
all 6067
imp 6068 89
* 1 6065
+ 6070 5
= 838 6071
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
imp 6069 6076
imp 6077 89
* 1120 262
s 6079
= 7 6080
imp 6081 89
all 6082
imp 6083 89
* 1 6080
+ 6085 5
= 627 6086
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
imp 6084 6091
imp 6092 89
imp 6078 6093
imp 6063 6094
= 169 4260
imp 6096 89
all 6097
imp 6098 89
* 168 838
s 6100
= 7 6101
imp 6102 89
all 6103
imp 6104 89
* 1 6101
+ 6106 5
= 1664 6107
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
imp 6105 6112
imp 6113 89
imp 6114 643
imp 6099 6115
all 6116
spec 6117 4349 1534
spec 6095 8 6118
= 6059 6
imp 6120 89
all 6121
imp 6122 89
imp 4335 6123
spec 175 4349 1534
spec 6124 1190 6125
mp 1707 6126 1534
mp 6058 6119 6127
* 250 634
s 6129
= 7 6130
imp 6131 89
all 6132
imp 6133 89
* 1 6130
+ 6135 5
= 805 6136
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 6134 6141
imp 6142 89
* 249 634
s 6144
= 169 6145
imp 6146 89
all 6147
imp 6148 89
* 1 6145
+ 6150 17
= 805 6151
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
imp 6149 6156
imp 6157 89
= 4151 2644
imp 6159 89
all 6160
imp 6161 89
* 676 805
s 6163
= 780 6164
imp 6165 89
all 6166
imp 6167 89
* 1 6164
+ 6169 112
= 838 6170
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
imp 6168 6175
imp 6176 89
* 882 805
s 6178
= 7 6179
imp 6180 89
all 6181
imp 6182 89
* 1 6179
+ 6184 5
= 838 6185
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
imp 6183 6190
imp 6191 89
= 4187 6065
imp 6193 89
all 6194
imp 6195 89
+ 6070 135
= 838 6197
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
imp 6196 6202
imp 6203 89
imp 6192 6204
imp 6177 6205
imp 6162 6206
= 4206 3241
imp 6208 89
all 6209
imp 6210 89
* 678 838
s 6212
= 169 6213
imp 6214 89
all 6215
imp 6216 89
* 1 6213
+ 6218 17
= 1664 6219
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
imp 6217 6224
imp 6225 89
* 964 838
s 6227
= 7 6228
imp 6229 89
all 6230
imp 6231 89
* 1 6228
+ 6233 5
= 1664 6234
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
imp 6232 6239
imp 6240 89
* 965 838
s 6242
= 288 6243
imp 6244 89
all 6245
imp 6246 89
* 1 6243
+ 6248 18
= 1664 6249
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
imp 6247 6254
imp 6255 89
imp 6241 6256
imp 6226 6257
imp 6211 6258
all 6259
* 249 1664
s 6261
= 169 6262
imp 6263 89
all 6264
imp 6265 89
* 1 6262
+ 6267 17
= 2643 6268
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
imp 6266 6273
imp 6274 89
* 250 1664
s 6276
= 7 6277
imp 6278 89
all 6279
imp 6280 89
* 1 6277
+ 6282 5
= 2643 6283
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 6281 6288
imp 6289 89
* 289 1664
s 6291
= 288 6292
imp 6293 89
all 6294
imp 6295 89
* 1 6292
+ 6297 18
= 2643 6298
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
imp 6296 6303
imp 6304 89
imp 6290 6305
imp 6275 6306
imp 3362 6307
all 6308
all 6309
spec 6310 17 1534
spec 6260 5 6311
spec 6207 1 6312
mp 1707 6313 1534
= 780 2197
imp 6315 89
all 6316
imp 6317 89
all 6117
s 3358
= 169 6320
imp 6321 89
all 6322
imp 6323 89
* 168 1664
s 6325
= 7 6326
imp 6327 89
all 6328
imp 6329 89
* 1 6326
+ 6331 5
= 2643 6332
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
imp 6330 6337
imp 6338 89
imp 6339 814
imp 6324 6340
all 6341
all 6342
= 677 2645
imp 6344 89
all 6345
imp 6346 89
* 676 262
s 6348
= 7 6349
imp 6350 89
all 6351
imp 6352 89
* 1 6349
+ 6354 5
= 627 6355
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
imp 6353 6360
imp 6361 89
= 7 6164
imp 6363 89
all 6364
imp 6365 89
+ 6169 5
= 838 6367
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
imp 6366 6372
imp 6373 89
imp 6362 6374
imp 6347 6375
imp 6343 6376
s 3577
= 169 6378
imp 6379 89
all 6380
imp 6381 89
* 168 2643
s 6383
= 7 6384
imp 6385 89
all 6386
imp 6387 89
* 1 6384
+ 6389 5
= 3202 6390
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
imp 6388 6395
imp 6396 89
imp 6397 847
imp 6382 6398
all 6399
all 6400
imp 643 6114
imp 6099 6402
imp 6401 6403
all 6404
* 168 3202
s 6406
= 7 6407
imp 6408 89
all 6409
imp 6410 89
* 1 6407
+ 6412 5
= 3319 6413
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
imp 6411 6418
imp 6419 89
imp 6420 6114
imp 626 6421
all 6422
all 6423
imp 814 6339
imp 855 6425
imp 6424 6426
all 6427
all 6428
* 168 3319
s 6430
= 7 6431
imp 6432 89
all 6433
imp 6434 89
* 1 6431
+ 6436 5
= 3507 6437
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 6435 6442
imp 6443 89
= 2643 636
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
imp 633 6449
imp 6450 89
imp 6444 6451
imp 626 6452
all 6453
all 6454
= 838 758
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 756 6460
imp 6461 89
imp 6462 6397
imp 855 6463
imp 6455 6464
all 6465
all 6466
all 6467
* 168 3507
s 6469
= 7 6470
imp 6471 89
all 6472
imp 6473 89
v n15
* 1 6470
+ 6476 5
= 6475 6477
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 6474 6482
imp 6483 89
imp 6484 643
imp 626 6485
all 6486
all 6487
imp 862 6420
imp 855 6489
imp 6488 6490
all 6491
all 6492
all 6493
all 6494
v n16
= 6496 840
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
imp 837 6501
imp 6502 89
imp 6503 643
imp 626 6504
all 6505
all 6506
= 3507 636
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 633 6512
imp 6513 89
imp 862 6514
imp 855 6515
imp 6507 6516
all 6517
all 6518
all 6519
all 6520
all 6521
spec 871 634 1534
spec 6522 627 6523
spec 6495 127 6524
spec 6468 112 6525
spec 6429 1441 6526
spec 6405 17 6527
spec 6377 5 6528
mp 6319 6529 1534
= 780 250
imp 6531 89
all 6532
imp 6533 89
= 677 882
imp 6535 89
all 6536
imp 6537 89
= 677 5
imp 6539 89
all 6540
imp 6541 89
imp 4335 6542
imp 6538 6543
= 1386 17
imp 6545 89
all 6546
imp 6547 89
imp 108 1872
imp 6548 6549
all 6550
spec 125 168 1534
spec 6551 4349 6552
spec 6544 1441 6553
spec 102 168 1534
mp 6534 6554 6555
mp 2201 6556 1534
mp 6318 6530 6557
mp 271 6558 1534
mp 6158 6314 6559
= 4151 2645
imp 6561 89
all 6562
imp 6563 89
* 882 262
s 6565
= 7 6566
imp 6567 89
all 6568
imp 6569 89
* 1 6566
+ 6571 5
= 627 6572
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
imp 6570 6577
imp 6578 89
imp 6579 6192
imp 6564 6580
imp 6343 6581
spec 6405 168 6527
spec 6582 1 6583
mp 6319 6584 1534
mp 2201 6585 1534
mp 286 6586 1534
mp 6143 6560 6587
mp 6053 6128 6588
intro 6589
= 780 1664
imp 6591 89
all 6592
imp 6593 89
= 4151 6
imp 6595 89
all 6596
imp 6597 89
imp 6542 6598
spec 175 168 1534
spec 6599 838 6600
= 113 1664
imp 6602 89
all 6603
imp 6604 89
imp 3717 89
imp 6606 6542
imp 750 6607
spec 210 17 1534
spec 6608 838 6609
= 780 1703
imp 6611 89
all 6612
imp 6613 89
= 677 6
imp 6615 89
all 6616
imp 6617 89
imp 6618 750
spec 437 17 1534
spec 6619 838 6620
imp 6598 6542
spec 437 168 1534
spec 6622 1190 6623
mp 2201 6624 1534
mp 6614 6621 6625
mp 6605 6610 6626
mp 6038 6627 1534
mp 6594 6601 6628
mp 1707 6590 6629
mp 304 1534 6630
intro 6631
s 3415
+ 6633 1
s 2314
* 6635 262
s 6636
= 6634 6637
imp 6638 89
all 6639
imp 6640 89
* 1 6637
+ 6642 3415
= 627 6643
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
imp 6641 6648
imp 6649 89
subst 2029 17 838 1534 2322
+ 5 17
s 6652
+ 6653 1
s 2645
* 6655 262
s 6656
= 6654 6657
imp 6658 89
all 6659
imp 6660 89
* 1 6657
+ 6662 6652
= 627 6663
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
imp 6661 6668
imp 6669 89
* 1703 127
s 6671
= 169 6672
imp 6673 89
all 6674
imp 6675 89
* 1 6672
+ 6677 17
= 262 6678
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
imp 6676 6683
imp 6684 89
= 1875 6672
imp 6686 89
all 6687
imp 6688 89
+ 6677 627
= 262 6690
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
imp 6689 6695
imp 6696 89
* 2644 262
s 6698
= 2084 6699
imp 6700 89
all 6701
imp 6702 89
* 1 6699
+ 6704 634
= 627 6705
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
imp 6703 6710
imp 6711 89
= 7 6699
imp 6713 89
all 6714
imp 6715 89
+ 6704 5
= 627 6717
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
imp 6716 6722
imp 6723 89
imp 6724 3414
imp 6712 6725
* 3241 627
s 6727
= 169 6728
imp 6729 89
all 6730
imp 6731 89
* 1 6728
+ 6733 17
= 634 6734
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
imp 6732 6739
imp 6740 89
= 7 6728
imp 6742 89
all 6743
imp 6744 89
+ 6733 5
= 634 6746
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
imp 6745 6751
imp 6752 89
imp 6753 104
imp 6741 6754
all 6755
= 7 6145
imp 6757 89
all 6758
imp 6759 89
+ 6150 5
= 805 6761
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
imp 6760 6766
imp 6767 89
imp 6768 104
imp 6158 6769
all 6770
all 6771
= 838 264
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
imp 261 6777
imp 6778 89
= 838 732
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
imp 731 6784
imp 6785 89
imp 6786 104
imp 6779 6787
all 6788
all 6789
all 6790
spec 745 127 1534
spec 6791 112 6792
spec 6772 838 6793
spec 6756 262 6794
spec 6726 5 6795
* 1703 634
s 6797
= 1875 6798
imp 6799 89
all 6800
imp 6801 89
* 1 6798
+ 6803 627
= 805 6804
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
imp 6802 6809
imp 6810 89
= 4367 2197
imp 6812 89
all 6813
imp 6814 89
= 4401 2645
imp 6816 89
all 6817
imp 6818 89
* 2644 805
s 6820
= 7 6821
imp 6822 89
all 6823
imp 6824 89
* 1 6821
+ 6826 5
= 838 6827
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
imp 6825 6832
imp 6833 89
imp 6834 6724
imp 6819 6835
spec 6117 838 1534
spec 6836 262 6837
= 4401 2644
imp 6839 89
all 6840
imp 6841 89
imp 4409 4409
imp 6842 6843
+ 3241 1
= 6845 17
imp 6846 89
all 6847
imp 6848 89
= 6845 5
imp 6850 89
all 6851
imp 6852 89
imp 108 6853
imp 6849 6854
all 6855
spec 125 1190 1534
spec 6856 1190 6857
spec 6844 1441 6858
spec 92 1190 1534
mp 4398 6859 6860
spec 102 1190 1534
mp 6815 6861 6862
mp 6815 6838 6863
mp 6811 6864 1534
mp 6697 6796 6865
* 6 262
s 6867
= 780 6868
imp 6869 89
all 6870
imp 6871 89
* 1 6868
+ 6873 112
= 627 6874
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
imp 6872 6879
imp 6880 89
subst 6881 17 838 1534 1534
mp 6685 6866 6882
+ 634 5
s 6884
+ 6885 1
= 6886 6657
imp 6887 89
all 6888
imp 6889 89
+ 6662 6884
= 627 6891
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
imp 6890 6896
imp 6897 89
* 2197 127
s 6899
= 7 6900
imp 6901 89
all 6902
imp 6903 89
* 1 6900
+ 6905 5
= 262 6906
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
imp 6904 6911
imp 6912 89
= 4354 6900
imp 6914 89
all 6915
imp 6916 89
+ 6905 838
= 262 6918
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
imp 6917 6923
imp 6924 89
* 2645 262
s 6926
= 4367 6927
imp 6928 89
all 6929
imp 6930 89
* 1 6927
+ 6932 1664
= 627 6933
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
imp 6931 6938
imp 6939 89
= 7 6927
imp 6941 89
all 6942
imp 6943 89
+ 6932 5
= 627 6945
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
imp 6944 6950
imp 6951 89
= 838 1
imp 6952 6953
imp 6940 6954
* 4260 627
s 6956
= 169 6957
imp 6958 89
all 6959
imp 6960 89
* 1 6957
+ 6962 17
= 634 6963
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
imp 6961 6968
imp 6969 89
= 7 6957
imp 6971 89
all 6972
imp 6973 89
+ 6962 5
= 634 6975
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 6974 6980
imp 6981 89
imp 6982 104
imp 6970 6983
all 6984
spec 6772 1190 6793
spec 6985 805 6986
spec 6955 1 6987
* 2197 634
s 6989
= 4354 6990
imp 6991 89
all 6992
imp 6993 89
* 1 6990
+ 6995 838
= 805 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 6994 7001
imp 7002 89
+ 2197 1
= 7004 2197
imp 7005 89
all 7006
imp 7007 89
+ 2645 1
= 7009 2645
imp 7010 89
all 7011
imp 7012 89
* 2645 805
s 7014
= 7 7015
imp 7016 89
all 7017
imp 7018 89
* 1 7015
+ 7020 5
= 838 7021
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
imp 7019 7026
imp 7027 89
imp 7028 6952
imp 7013 7029
spec 6117 1190 1534
spec 7030 805 7031
spec 92 1441 1534
mp 7008 7032 7033
mp 7003 7034 1534
mp 6925 6988 7035
* 2314 262
s 7037
= 169 7038
imp 7039 89
all 7040
imp 7041 89
* 1 7038
+ 7043 17
= 627 7044
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 7042 7049
imp 7050 89
subst 7051 17 838 1534 1534
mp 6913 7036 7052
subst 6898 805 1 7053 1534
subst 6670 262 5 6883 7054
subst 6650 838 17 6651 7055
mp 304 1534 7056
intro 7057
mp 6038 6632 7058
intro 7059
dne 7060
intro 7061
intro 7062
intro 7063
gen 7064
gen 7065
gen 7066
mp 2205 1534 7067
mp 5334 7068 1534
intro 7069
mp 5337 6036 7070
intro 7071
mp 5340 5982 7072
intro 7073
mp 5343 5936 7074
intro 7075
mp 5934 5935 7076
intro 7077
intro 7078
mp 5749 1534 1534
intro 7080
intro 7081
mp 5751 1534 7082
intro 7083
dne 7084
mp 5749 7079 7085
intro 7086
mp 5334 1534 1534
intro 7088
intro 7089
mp 5751 1534 7090
intro 7091
dne 7092
mp 5334 7087 7093
intro 7094
mp 5752 7095 1534
mp 5881 1534 7096
intro 7097
gen 7098
mp 5754 1534 7099
intro 7100
dne 7101
mp 5843 1534 7102
intro 7103
gen 7104
mp 5757 5813 7105
intro 7106
dne 7107
mp 5349 5741 7108
intro 7109
mp 5352 5392 7110
intro 7111
mp 5391 1534 7112
intro 7113
gen 7114
mp 3868 3882 7115
intro 7116
dne 7117
intro 7118
mp 897 1534 1534
intro 7120
intro 7121
mp 899 1534 7122
intro 7123
dne 7124
mp 897 7119 7125
intro 7126
mp 881 1534 1534
intro 7128
intro 7129
mp 899 1534 7130
intro 7131
dne 7132
mp 881 7127 7133
intro 7134
mp 900 1534 1534
intro 7136
intro 7137
mp 902 1534 7138
intro 7139
dne 7140
mp 900 7135 7141
intro 7142
mp 902 1534 4801
intro 7144
dne 7145
mp 248 7143 7146
intro 7147
mp 903 1534 1534
intro 7149
intro 7150
mp 905 1534 7151
intro 7152
dne 7153
mp 903 7148 7154
intro 7155
mp 905 1534 4817
intro 7157
dne 7158
mp 231 7156 7159
intro 7160
mp 906 7161 1534
mp 5355 1534 7162
intro 7163
gen 7164
mp 908 1534 7165
intro 7166
dne 7167
mp 5319 1534 7168
intro 7169
gen 7170
mp 911 1534 7171
intro 7172
dne 7173
intro 7174
gen 7175
gen 7176
mp 1004 5286 7177
intro 7178
imp 6768 89
all 7180
imp 847 89
all 7182
imp 7183 89
= 1664 388
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
imp 377 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
all 7194
spec 405 627 1534
spec 7195 262 7196
spec 7184 5 7197
= 7 514
imp 7199 89
all 7200
imp 7201 89
+ 5487 5
= 627 7203
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 7202 7208
imp 7209 89
= 169 5548
imp 7211 89
all 7212
imp 7213 89
+ 5553 17
= 634 7215
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 7214 7220
imp 7221 89
= 7 5548
imp 7223 89
all 7224
imp 7225 89
+ 5553 5
= 634 7227
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
imp 7226 7232
imp 7233 89
imp 7234 104
imp 7222 7235
= 7 5600
imp 7237 89
all 7238
imp 7239 89
+ 5605 5
= 805 7241
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
imp 7240 7246
imp 7247 89
imp 7248 104
imp 5613 7249
all 7250
= 7 5649
imp 7252 89
all 7253
imp 7254 89
+ 5654 5
= 838 7256
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
imp 7255 7261
imp 7262 89
imp 7263 104
imp 5662 7264
all 7265
all 7266
= 1664 264
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
imp 261 7272
imp 7273 89
= 1664 732
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
imp 731 7279
imp 7280 89
imp 7281 104
imp 7274 7282
all 7283
all 7284
all 7285
spec 745 262 1534
spec 7286 127 7287
spec 7267 17 7288
spec 7251 1 7289
spec 7236 5 7290
= 780 127
imp 7292 89
all 7293
imp 7294 89
= 677 262
imp 7296 89
all 7297
imp 7298 89
imp 6374 7234
imp 7299 7300
imp 6114 814
imp 798 7302
all 7303
spec 7304 17 1534
spec 7301 1 7305
mp 7295 7306 1534
mp 6768 7307 1534
mp 7210 7291 7308
mp 5495 7309 1534
subst 6374 1 5 7310 1534
mp 6158 1534 7311
intro 7312
gen 7313
mp 7181 7198 7314
intro 7315
dne 7316
intro 7317
intro 7318
intro 7319
gen 7320
gen 7321
gen 7322
gen 7323
gen 7324
gen 7325
gen 7326
mp 872 7179 7327
intro 7328
imp 494 453
imp 414 7330
all 7331
+ 262 17
+ 7333 1
= 7334 5
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 7332 7339
imp 7340 89
imp 7341 89
imp 414 7342
imp 7343 89
imp 7344 89
all 7345
+ 2746 1
= 7347 5
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
imp 456 7352
imp 7353 89
imp 7354 89
imp 414 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
spec 466 113 1534
spec 7360 5 7361
= 169 634
imp 7363 89
all 7364
imp 7365 89
imp 7366 5774
all 7367
all 7368
imp 7369 89
imp 1257 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
imp 814 765
imp 798 7379
all 7380
all 7381
imp 7382 89
all 7383
= 8 262
imp 7385 89
all 7386
imp 7387 89
imp 7388 453
imp 414 7389
all 7390
+ 627 1
= 7392 5
imp 7393 89
all 7394
imp 7395 89
imp 847 765
imp 7366 7397
all 7398
all 7399
imp 7400 89
all 7401
imp 7402 89
imp 7396 7403
imp 7391 7404
imp 414 7405
+ 634 1
= 7407 5
imp 7408 89
all 7409
imp 7410 89
imp 6114 765
imp 626 7412
all 7413
all 7414
imp 7415 89
all 7416
imp 7417 89
imp 7411 7418
imp 456 7419
imp 414 7420
all 7421
= 5701 5
imp 7423 89
all 7424
imp 7425 89
imp 6451 765
imp 626 7427
all 7428
all 7429
imp 7430 89
all 7431
imp 7432 89
imp 7426 7433
imp 456 7434
imp 414 7435
all 7436
all 7437
spec 778 127 1534
spec 7438 112 7439
spec 7422 17 7440
spec 7406 1 7441
mp 414 7442 1534
mp 7332 7443 1534
= 1603 7333
imp 7445 89
all 7446
imp 7447 89
= 7392 2746
imp 7449 89
all 7450
imp 7451 89
imp 7351 7396
imp 7452 7453
= 7407 17
imp 7455 89
all 7456
imp 7457 89
imp 108 7411
imp 7458 7459
all 7460
spec 125 127 1534
spec 7461 2516 7462
spec 7454 1 7463
= 2516 2516
spec 7446 5 1534
refl 2516
law 7467
mp 7465 7466 7468
intro 7469
mp 7448 7464 7470
mp 7338 7471 1534
mp 1611 7444 7472
= 169 805
imp 7474 89
all 7475
imp 7476 89
imp 6114 395
imp 7477 7478
all 7479
all 7480
imp 7481 89
imp 1398 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
* 678 112
s 7491
= 677 7492
imp 7493 89
all 7494
imp 7495 89
* 1 7492
+ 7497 127
= 5 7498
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
imp 7496 7503
imp 7504 89
= 7 511
imp 7506 89
all 7507
imp 7508 89
* 1 511
+ 7510 5
= 127 7511
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
imp 7509 7516
imp 7517 89
= 112 7511
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 7509 7523
imp 7524 89
imp 7518 7525
imp 7366 7526
all 7527
all 7528
imp 7529 89
imp 7505 7530
imp 7531 89
imp 7532 89
all 7533
imp 7388 546
imp 414 7535
all 7536
= 8 627
imp 7538 89
all 7539
imp 7540 89
imp 7541 612
imp 414 7542
all 7543
* 1159 127
s 7545
= 169 7546
imp 7547 89
all 7548
imp 7549 89
* 1 7546
+ 7551 17
= 5 7552
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
imp 7550 7557
imp 7558 89
= 262 636
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 633 7564
imp 7565 89
imp 7566 650
imp 7477 7567
all 7568
all 7569
imp 7570 89
imp 7559 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 449 7576
imp 7544 7577
imp 608 7578
imp 449 498
imp 414 7580
all 7581
= 5 5488
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
imp 5486 7587
imp 7588 89
= 627 807
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
imp 804 7594
imp 7595 89
= 112 807
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
imp 804 7601
imp 7602 89
imp 7596 7603
imp 626 7604
all 7605
all 7606
imp 7607 89
imp 7589 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
imp 494 7613
imp 7582 7614
imp 490 7615
all 7616
spec 666 1 1534
spec 665 5 7618
spec 7617 112 7619
spec 7579 17 7620
mp 410 7621 1534
mp 7537 7622 1534
= 7347 17
imp 7624 89
all 7625
imp 7626 89
= 113 2746
imp 7628 89
all 7629
imp 7630 89
+ 634 127
= 128 7632
imp 7633 89
all 7634
imp 7635 89
+ 7632 1
= 7637 5
imp 7638 89
all 7639
imp 7640 89
imp 7641 750
imp 7636 7642
spec 1614 7333 1615
spec 7643 5 7644
= 1946 7333
spec 7629 262 1534
= 113 1972
spec 15 17 1534
spec 7648 262 7649
mp 7646 7647 7650
intro 7651
mp 7631 7645 7652
mp 7627 7653 1534
mp 117 7623 7654
= 169 838
imp 7656 89
all 7657
imp 7658 89
imp 6339 395
imp 7659 7660
all 7661
all 7662
imp 7663 89
imp 2730 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
spec 7670 1 1534
imp 847 7525
imp 7366 7674
all 7675
all 7676
imp 7677 89
imp 7505 7678
imp 7679 89
spec 7485 17 1534
mp 7505 1534 1534
= 780 805
imp 7683 89
all 7684
imp 7685 89
= 262 4607
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
imp 4606 7691
imp 7692 89
= 127 4607
imp 7694 89
all 7695
imp 7696 89
imp 7697 89
imp 4606 7698
imp 7699 89
imp 7693 7700
imp 7686 7701
= 262 807
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
imp 804 7707
imp 7708 89
imp 7596 7709
imp 7659 7710
all 7711
spec 7712 5 1534
spec 7702 1 7713
mp 7366 7714 1534
= 7 4266
imp 7716 89
all 7717
imp 7718 89
+ 4271 5
= 1664 7720
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
imp 7719 7725
imp 7726 89
imp 7727 7693
imp 7686 7728
imp 6339 7596
imp 7659 7730
all 7731
spec 7732 5 1534
spec 7729 1 7733
mp 7366 7734 1534
mp 847 7735 1534
mp 7518 7715 7736
intro 7737
intro 7738
gen 7739
gen 7740
mp 7677 7682 7741
intro 7742
mp 7680 7681 7743
intro 7744
mp 7487 7673 7745
intro 7746
intro 7747
mp 7529 1534 1534
intro 7749
intro 7750
mp 7531 1534 7751
intro 7752
dne 7753
mp 7529 7748 7754
intro 7755
intro 7682
intro 7757
mp 7531 1534 7758
intro 7759
dne 7760
mp 7505 7756 7761
intro 7762
mp 7532 7763 1534
mp 7672 1534 7764
intro 7765
gen 7766
mp 7534 7655 7767
intro 7768
dne 7769
mp 7490 1534 7770
intro 7771
gen 7772
mp 7384 7473 7773
intro 7774
dne 7775
intro 7776
mp 7338 1534 1534
intro 7778
intro 7779
mp 7340 1534 7780
intro 7781
dne 7782
mp 7338 7777 7783
intro 7784
mp 7332 1534 1534
intro 7786
intro 7787
mp 7340 1534 7788
intro 7789
dne 7790
mp 7332 7785 7791
intro 7792
mp 7341 1534 1534
intro 7794
intro 7795
mp 7343 1534 7796
intro 7797
dne 7798
mp 7341 7793 7799
intro 7800
mp 414 1534 1534
intro 7802
intro 7803
mp 7343 1534 7804
intro 7805
dne 7806
mp 414 7801 7807
intro 7808
mp 7344 7809 1534
mp 7378 1534 7810
intro 7811
gen 7812
mp 7346 7362 7813
intro 7814
dne 7815
gen 7816
gen 7817
gen 7818
gen 7819
mp 831 7329 7820
intro 7821
= 169 127
imp 7823 89
all 7824
imp 7825 89
imp 814 7525
imp 7826 7827
all 7828
all 7829
imp 7830 89
all 7831
imp 7832 89
imp 449 7833
all 7834
= 25 17
imp 7836 89
all 7837
imp 7838 89
spec 7834 5 1534
spec 92 5 1534
mp 7839 7840 7841
intro 7842
= 169 676
imp 7844 89
all 7845
imp 7846 89
imp 7847 7827
all 7848
all 7849
imp 7850 89
all 7851
imp 7852 89
imp 553 7853
imp 7834 7854
all 7855
= 2 17
imp 7857 89
all 7858
imp 7859 89
= 169 0
imp 7861 89
all 7862
imp 7863 89
imp 7864 766
all 7865
all 7866
imp 7867 89
all 7868
imp 7869 89
imp 7860 7870
ind 7834
= 627 7511
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
imp 7509 7877
imp 7878 89
= 0 388
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
imp 377 7884
imp 7885 89
imp 7879 7886
imp 7864 7887
all 7888
all 7889
spec 7868 0 1534
= 169 17
imp 7892 89
all 7893
imp 7894 89
spec 181 5 1534
= 780 0
imp 7897 89
all 7898
imp 7899 89
imp 97 1542
imp 7900 7901
= 677 17
imp 7903 89
all 7904
imp 7905 89
imp 108 6542
imp 7906 7907
all 7908
spec 125 6 1534
spec 7909 0 7910
spec 7902 5 7911
mp 7864 7912 1534
spec 97 5 1534
mp 7860 7913 7914
mp 7895 7896 7915
intro 7916
dne 7917
intro 7918
intro 7919
gen 7920
gen 7921
mp 7890 7891 7922
intro 7923
intro 7924
mp 7871 7872 7925
mp 449 1534 1534
= 169 678
imp 7928 89
all 7929
imp 7930 89
imp 847 650
imp 7931 7932
all 7933
all 7934
imp 7935 89
all 7936
imp 7937 89
imp 4614 89
all 7939
imp 814 89
all 7941
imp 7942 89
= 838 388
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
imp 377 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
all 7953
spec 405 262 1534
spec 7954 127 7955
spec 7943 5 7956
= 169 1159
imp 7958 89
all 7959
imp 7960 89
imp 6114 7603
imp 7961 7962
all 7963
all 7964
imp 7965 89
all 7966
imp 7967 89
= 169 6349
imp 7969 89
all 7970
imp 7971 89
+ 6354 17
= 5 7973
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
imp 7972 7978
imp 7979 89
imp 7709 7603
imp 798 7981
all 7982
all 7983
imp 7984 89
imp 7980 7985
imp 7986 89
imp 7987 89
all 7988
= 216 262
imp 7990 89
all 7991
imp 7992 89
= 59 627
imp 7994 89
all 7995
imp 7996 89
imp 7388 7997
imp 414 7998
all 7999
* 678 627
s 8001
= 169 8002
imp 8003 89
all 8004
imp 8005 89
* 1 8002
+ 8007 17
= 5 8008
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
imp 8006 8013
imp 8014 89
= 627 840
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
imp 837 8020
imp 8021 89
= 112 840
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
imp 837 8027
imp 8028 89
imp 8022 8029
imp 7366 8030
all 8031
all 8032
imp 8033 89
imp 8015 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
imp 7388 8039
imp 8000 8040
imp 7993 8041
= 216 627
imp 8043 89
all 8044
imp 8045 89
= 59 634
imp 8047 89
all 8048
imp 8049 89
imp 449 8050
imp 414 8051
all 8052
= 5 6151
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
imp 6149 8058
imp 8059 89
= 634 6107
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
imp 6105 8065
imp 8066 89
= 112 6107
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
imp 6105 8072
imp 8073 89
imp 8067 8074
imp 626 8075
all 8076
all 8077
imp 8078 89
imp 8060 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 7541 8084
imp 8053 8085
imp 8046 8086
all 8087
= 805 636
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
imp 633 8093
imp 8094 89
imp 8095 650
imp 626 8096
all 8097
all 8098
imp 8099 89
imp 622 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
imp 449 8105
imp 615 8106
imp 608 8107
all 8108
all 8109
spec 666 5 1534
spec 8110 112 8111
spec 8088 17 8112
spec 8042 1 8113
mp 490 8114 1534
= 8 634
imp 8116 89
all 8117
imp 8118 89
imp 8119 7997
imp 414 8120
spec 8121 1 1534
mp 414 8122 1534
= 128 627
imp 8124 89
all 8125
imp 8126 89
= 25 262
imp 8128 89
all 8129
imp 8130 89
imp 1611 108
imp 8131 8132
spec 125 1 1534
spec 124 112 8134
spec 8133 262 8135
mp 494 8136 1534
mp 8127 8137 1534
mp 7541 8123 8138
intro 8139
intro 8140
gen 8141
mp 501 8115 8142
= 7407 127
imp 8144 89
all 8145
imp 8146 89
= 25 805
imp 8148 89
all 8149
imp 8150 89
imp 7426 108
imp 8151 8152
spec 124 627 8134
spec 8153 112 8154
= 7 4157
imp 8156 89
all 8157
imp 8158 89
+ 4162 5
= 805 8160
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
imp 8159 8165
imp 8166 89
= 8 805
imp 8168 89
all 8169
imp 8170 89
imp 8167 8171
= 8 838
imp 8173 89
all 8174
imp 8175 89
imp 847 8176
all 8177
= 8 1664
imp 8179 89
all 8180
imp 8181 89
imp 7191 8182
all 8183
all 8184
spec 671 627 1534
spec 8185 262 8186
spec 8178 17 8187
spec 8172 1 8188
mp 4614 8189 1534
mp 8119 8155 8190
mp 8147 8191 1534
mp 494 8143 8192
= 169 873
imp 8194 89
all 8195
imp 8196 89
imp 6339 8029
imp 8197 8198
all 8199
all 8200
imp 8201 89
all 8202
imp 8203 89
spec 8202 1 1534
= 5 262
imp 8206 89
= 780 634
imp 8208 89
all 8209
imp 8210 89
= 627 7256
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
imp 7255 8216
imp 8217 89
= 127 7256
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
imp 7255 8223
imp 8224 89
imp 8218 8225
imp 8211 8226
= 262 6107
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
imp 6105 8232
imp 8233 89
imp 8067 8234
imp 7477 8235
all 8236
spec 8237 5 1534
spec 8227 1 8238
mp 798 8239 1534
= 7 6262
imp 8241 89
all 8242
imp 8243 89
+ 6267 5
= 2643 8245
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
imp 8244 8250
imp 8251 89
imp 8252 8218
imp 8211 8253
imp 6397 8067
imp 7477 8255
all 8256
spec 8257 5 1534
spec 8254 1 8258
mp 798 8259 1534
mp 6114 8260 1534
mp 7709 8240 8261
intro 8262
= 25 627
imp 8264 89
all 8265
imp 8266 89
imp 3146 89
imp 8268 1542
imp 121 8269
spec 210 5 1534
spec 8270 262 8271
imp 1570 121
spec 437 5 1534
spec 8273 262 8274
mp 7961 8275 1534
mp 8267 8272 8276
mp 8207 8277 1534
mp 798 8263 8278
mp 7603 1534 8279
intro 8280
* 6 805
s 8282
= 169 8283
imp 8284 89
all 8285
imp 8286 89
* 1 8283
+ 8288 17
= 127 8289
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
imp 8287 8294
imp 8295 89
subst 2536 5 262 1534 2568
* 1159 838
s 8298
= 7 8299
imp 8300 89
all 8301
imp 8302 89
* 1 8299
+ 8304 5
= 1664 8305
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
imp 8303 8310
imp 8311 89
* 873 805
s 8313
= 7 8314
imp 8315 89
all 8316
imp 8317 89
* 1 8314
+ 8319 5
= 127 8320
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 8318 8325
imp 8326 89
= 677 8299
imp 8328 89
all 8329
imp 8330 89
+ 8304 127
= 1664 8332
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
imp 8331 8337
imp 8338 89
* 873 1664
s 8340
= 1386 8341
imp 8342 89
all 8343
imp 8344 89
* 1 8341
+ 8346 262
= 2643 8347
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
imp 8345 8352
imp 8353 89
= 7 8341
imp 8355 89
all 8356
imp 8357 89
+ 8346 5
= 2643 8359
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
imp 8358 8364
imp 8365 89
imp 8366 3504
imp 8354 8367
* 951 2643
s 8369
= 169 8370
imp 8371 89
all 8372
imp 8373 89
* 1 8370
+ 8375 17
= 3202 8376
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
imp 8374 8381
imp 8382 89
= 7 8370
imp 8384 89
all 8385
imp 8386 89
+ 8375 5
= 3202 8388
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
imp 8387 8393
imp 8394 89
imp 8395 104
imp 8383 8396
all 8397
* 249 3202
s 8399
= 169 8400
imp 8401 89
all 8402
imp 8403 89
* 1 8400
+ 8405 17
= 3319 8406
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
imp 8404 8411
imp 8412 89
= 7 8400
imp 8414 89
all 8415
imp 8416 89
+ 8405 5
= 3319 8418
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
imp 8417 8423
imp 8424 89
imp 8425 104
imp 8413 8426
all 8427
all 8428
= 3507 264
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
imp 261 8434
imp 8435 89
= 3507 732
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
imp 731 8441
imp 8442 89
imp 8443 104
imp 8436 8444
all 8445
all 8446
all 8447
spec 745 838 1534
spec 8448 805 8449
spec 8429 262 8450
spec 8398 112 8451
spec 8368 1 8452
mp 8339 8453 1534
mp 8312 8454 1534
subst 8327 112 1 8455 1534
intro 8456
* 6 1664
s 8458
= 169 8459
imp 8460 89
all 8461
imp 8462 89
* 1 8459
+ 8464 17
= 2643 8465
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
imp 8463 8470
imp 8471 89
= 1 627
refl 262
law 8474
subst 8473 262 5 8297 8475
subst 8472 5 262 8476 1534
mp 8312 8457 8477
subst 8296 262 5 8297 8478
mp 7603 1534 8479
intro 8480
mp 8207 8281 8481
intro 8482
dne 8483
intro 8484
intro 8485
gen 8486
gen 8487
mp 7965 8205 8488
intro 8489
intro 8490
mp 7984 1534 1534
intro 8492
intro 8493
mp 7986 1534 8494
intro 8495
dne 8496
mp 7984 8491 8497
intro 8498
mp 7980 1534 1534
intro 8500
intro 8501
mp 7986 1534 8502
intro 8503
dne 8504
mp 7980 8499 8505
intro 8506
mp 7987 8507 1534
mp 8204 1534 8508
intro 8509
gen 8510
mp 7989 8193 8511
intro 8512
dne 8513
mp 7968 1534 8514
intro 8515
gen 8516
mp 7940 7957 8517
intro 8518
dne 8519
mp 7938 1534 8520
intro 8521
gen 8522
mp 7832 7927 8523
intro 8524
dne 8525
intro 8526
= 25 168
imp 8528 89
all 8529
imp 8530 89
imp 186 108
imp 8531 8532
spec 124 193 8134
spec 8533 17 8534
spec 102 1 1534
mp 102 8535 8536
mp 553 8537 1534
mp 449 8527 8538
intro 8539
intro 8540
gen 8541
mp 7856 7926 8542
mp 7835 7843 8543
intro 8544
intro 8545
intro 8546
gen 8547
gen 8548
gen 8549
gen 8550
mp 779 7822 8551
intro 8552
+ 585 5
= 8554 262
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
imp 731 8559
imp 8560 89
+ 585 17
= 8562 262
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
imp 261 8567
imp 8568 89
= 780 6349
imp 8570 89
all 8571
imp 8572 89
* 6349 1
+ 8574 112
= 8575 627
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
imp 8573 8580
imp 8581 89
+ 8574 5
= 8583 627
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
imp 6353 8588
imp 8589 89
imp 8590 3146
imp 8582 8591
* 8002 1
+ 8593 17
= 8594 634
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
imp 8006 8599
imp 8600 89
= 7 8002
imp 8602 89
all 8603
imp 8604 89
+ 8593 5
= 8606 634
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
imp 8605 8611
imp 8612 89
imp 8613 104
imp 8601 8614
all 8615
= 702 805
imp 8617 89
all 8618
imp 8619 89
imp 8620 89
imp 701 8621
imp 8622 89
= 359 805
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
imp 357 8628
imp 8629 89
imp 8630 104
imp 8623 8631
all 8632
all 8633
spec 721 127 1534
spec 8634 372 8635
spec 8616 5 8636
spec 8592 1 8637
imp 6362 8590
* 629 1
+ 8640 5
= 8641 634
imp 8642 89
all 8643
imp 8644 89
imp 8645 89
imp 633 8646
imp 8647 89
imp 643 8648
all 8649
= 805 388
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
imp 377 8655
imp 8656 89
= 379 805
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
imp 377 8662
imp 8663 89
imp 8657 8664
all 8665
all 8666
spec 726 127 1534
spec 8667 112 8668
spec 8650 17 8669
spec 8639 5 8670
mp 271 8671 1534
mp 8569 8638 8672
spec 8639 1 8670
mp 739 8674 1534
mp 8561 8673 8675
intro 8676
intro 8677
gen 8678
gen 8679
gen 8680
gen 8681
gen 8682
mp 746 8553 8683
intro 8684
mp 377 1534 1534
intro 8686
intro 8687
mp 394 1534 8688
intro 8689
dne 8690
mp 377 1534 8691
mp 392 1534 1534
intro 8693
intro 8694
mp 394 1534 8695
intro 8696
dne 8697
spec 8564 1 1534
* 257 5
+ 8700 17
= 8701 1
subst 3417 127 388 1534 3419
= 8701 42
= 585 263
spec 66 373 1534
spec 8705 1 8706
refl 379
law 8708
subst 8704 378 387 8707 8709
subst 8702 388 127 8703 8710
mp 380 8699 8711
intro 8712
mp 8566 1534 8713
intro 8714
gen 8715
mp 391 8698 8716
intro 8717
dne 8718
mp 383 8692 8719
intro 8720
intro 8721
gen 8722
gen 8723
gen 8724
gen 8725
mp 727 8685 8726
intro 8727
imp 688 89
all 8729
+ 683 17
= 684 8731
= 1901 1972
imp 8733 3412
+ 1 262
= 8735 13
= 262 5
imp 8736 8737
all 8738
spec 46 112 1534
spec 8739 17 8740
spec 8734 683 8741
+ 3852 127
= 8743 1
* 678 1
+ 8745 112
+ 3852 112
= 8746 8747
imp 449 3146
imp 121 8749
spec 214 5 1534
spec 8750 1 8751
= 780 678
imp 8753 89
all 8754
imp 8755 89
= 677 1159
imp 8757 89
all 8758
imp 8759 89
+ 921 112
= 8761 627
+ 8745 127
= 8763 627
imp 8764 204
imp 8762 8765
imp 8760 8766
= 1386 873
imp 8768 89
all 8769
imp 8770 89
+ 1160 127
= 8772 634
* 1159 1
+ 8774 262
= 8775 634
imp 8776 204
imp 8773 8777
imp 8771 8778
all 8779
= 1875 951
imp 8781 89
all 8782
imp 8783 89
+ 1673 262
= 8785 805
* 873 1
+ 8787 17
= 8788 805
imp 8789 204
imp 8786 8790
imp 8784 8791
all 8792
all 8793
= 677 1190
imp 8795 89
all 8796
imp 8797 89
+ 2786 112
= 8799 838
* 951 1
+ 8801 17
= 8802 838
imp 8803 204
imp 8800 8804
imp 8798 8805
all 8806
all 8807
all 8808
= 684 1664
= 687 1664
imp 8811 204
imp 8810 8812
imp 682 8813
all 8814
all 8815
all 8816
all 8817
spec 696 262 1534
spec 8818 127 8819
spec 8809 17 8820
spec 8794 112 8821
spec 8780 1 8822
spec 8767 5 8823
mp 8756 8824 1534
mp 688 8825 1534
mp 685 8826 1534
mp 108 8752 8827
= 1386 1159
imp 8829 89
all 8830
imp 8831 89
= 8743 627
= 8746 627
imp 8834 449
imp 8833 8835
imp 8832 8836
= 1875 873
imp 8838 89
all 8839
imp 8840 89
+ 1160 262
= 8842 634
+ 8774 127
= 8844 634
imp 8845 204
imp 8843 8846
imp 8841 8847
all 8848
= 2084 951
imp 8850 89
all 8851
imp 8852 89
+ 1673 627
= 8854 805
imp 8855 8790
imp 8853 8856
all 8857
all 8858
spec 8809 112 8820
spec 8859 17 8860
spec 8849 5 8861
spec 8837 1 8862
mp 682 8863 1534
mp 685 8864 1534
mp 688 8865 1534
mp 204 8828 8866
subst 2536 5 1 8867 2568
subst 2440 1 5 8868 2444
refl 8731
law 8870
subst 8748 5 1 8869 8871
= 1 8761
refl 687
law 8874
subst 8873 687 262 1534 8875
subst 3414 687 8731 8872 8876
subst 8744 262 8731 8877 1534
mp 8732 8742 8878
mp 3201 1534 8879
intro 8880
gen 8881
mp 8730 1534 8882
intro 8883
dne 8884
mp 37 1534 8885
intro 8886
gen 8887
mp 705 1534 8888
intro 8889
dne 8890
intro 8891
mp 713 1534 1534
intro 8893
intro 8894
mp 715 1534 8895
intro 8896
dne 8897
mp 713 8892 8898
intro 8899
mp 357 1534 1534
intro 8901
intro 8902
mp 715 1534 8903
intro 8904
dne 8905
mp 357 8900 8906
intro 8907
mp 716 8908 1534
intro 8909
mp 706 1534 1534
intro 8911
intro 8912
mp 708 1534 8913
intro 8914
dne 8915
mp 706 8910 8916
intro 8917
mp 701 1534 1534
intro 8919
intro 8920
mp 708 1534 8921
intro 8922
dne 8923
mp 701 8918 8924
intro 8925
mp 709 8926 1534
intro 8927
intro 8928
gen 8929
gen 8930
gen 8931
gen 8932
mp 722 8728 8933
intro 8934
s 8743
+ 8936 1
= 8937 8743
imp 8938 89
all 8939
imp 8940 89
spec 181 684 1534
+ 8761 1
= 8943 8743
imp 8944 89
all 8945
imp 8946 89
= 8937 8761
imp 8948 89
all 8949
imp 8950 89
+ 4124 262
s 8952
+ 8953 1
* 1159 17
+ 8955 127
= 8954 8956
imp 8957 89
all 8958
imp 8959 89
+ 8956 1
= 8961 5
imp 8962 89
all 8963
imp 8964 89
= 8954 5
imp 8966 89
all 8967
imp 8968 89
imp 8965 8969
imp 8960 8970
+ 4647 627
s 8972
+ 8973 1
= 8974 17
imp 8975 89
all 8976
imp 8977 89
= 8974 5
imp 8979 89
all 8980
imp 8981 89
imp 108 8982
imp 8978 8983
all 8984
s 684
spec 125 8986 1534
spec 8985 687 8987
spec 8971 684 8988
+ 3852 678
+ 8990 1
= 8991 8761
imp 8992 89
all 8993
imp 8994 89
= 8937 8990
imp 8996 89
all 8997
imp 8998 89
+ 4124 1159
= 8954 9000
imp 9001 89
all 9002
imp 9003 89
+ 9000 1
= 9005 5
imp 9006 89
all 9007
imp 9008 89
imp 9009 8969
imp 9004 9010
+ 683 676
spec 8985 9012 8987
spec 9011 687 9013
+ 3852 676
+ 9015 1
= 9016 8990
imp 9017 89
all 9018
imp 9019 89
= 8937 9015
imp 9021 89
all 9022
imp 9023 89
+ 4124 678
= 8954 9025
imp 9026 89
all 9027
imp 9028 89
+ 9025 1
= 9030 5
imp 9031 89
all 9032
imp 9033 89
imp 9034 8969
imp 9029 9035
+ 683 249
spec 8985 9037 8987
spec 9036 9012 9038
= 8986 9037
= 8936 1
imp 9041 8969
spec 110 8986 1534
spec 9042 9037 9043
= 1 9015
addS 683 112
law 9046
refl 9037
law 9048
subst 9045 9037 8986 9047 9049
mp 9040 9044 9050
mp 9024 9039 9051
+ 3852 1
= 9053 3852
imp 9054 89
all 9055
imp 9056 89
+ 4124 1
= 9058 4124
imp 9059 89
all 9060
imp 9061 89
+ 4124 5
= 9030 9063
imp 9064 89
all 9065
imp 9066 89
imp 1872 9067
imp 9062 9068
+ 4647 1
= 9070 4647
imp 9071 89
all 9072
imp 9073 89
+ 4647 17
+ 9075 1
+ 4647 5
= 9076 9077
imp 9078 89
all 9079
imp 9080 89
imp 108 9081
imp 9074 9082
all 9083
+ 4697 1
= 9085 112
imp 9086 89
all 9087
imp 9088 89
+ 4697 17
+ 9090 1
= 9091 135
imp 9092 89
all 9093
imp 9094 89
imp 108 9095
imp 9089 9096
all 9097
all 9098
spec 144 683 1534
spec 9099 683 9100
spec 9084 249 9101
spec 9069 676 9102
spec 92 683 1534
mp 9057 9103 9104
mp 682 9105 1534
mp 9020 9052 9106
mp 8999 9014 9107
+ 921 1
= 9109 8761
imp 9110 89
all 9111
imp 9112 89
= 8991 921
imp 9114 89
all 9115
imp 9116 89
= 9005 8955
imp 9118 89
all 9119
imp 9120 89
+ 8955 1
= 9122 5
imp 9123 89
all 9124
imp 9125 89
imp 9126 9009
imp 9121 9127
+ 4647 873
+ 9129 1
= 9130 17
imp 9131 89
all 9132
imp 9133 89
= 9130 5
imp 9135 89
all 9136
imp 9137 89
imp 108 9138
imp 9134 9139
all 9140
spec 125 9012 1534
spec 9141 686 9142
spec 9128 687 9143
* 678 168
+ 9145 1
= 9146 921
imp 9147 89
all 9148
imp 9149 89
= 8991 9145
imp 9151 89
all 9152
imp 9153 89
* 1159 249
= 9005 9155
imp 9156 89
all 9157
imp 9158 89
+ 9155 1
= 9160 5
imp 9161 89
all 9162
imp 9163 89
imp 9164 9009
imp 9159 9165
* 676 6
spec 9141 9167 9142
spec 9166 686 9168
= 9012 9167
= 8990 1
imp 9171 9009
spec 110 9012 1534
spec 9172 9167 9173
= 1 9145
mulS 676 5
law 9176
refl 9167
law 9178
subst 9175 9167 9012 9177 9179
mp 9170 9174 9180
mp 9154 9169 9181
= 1386 678
imp 9183 89
all 9184
imp 9185 89
= 1875 1159
imp 9187 89
all 9188
imp 9189 89
= 9160 1160
imp 9191 89
all 9192
imp 9193 89
imp 1542 9194
imp 9190 9195
= 2084 873
imp 9197 89
all 9198
imp 9199 89
* 873 17
+ 9201 1
= 9202 1673
imp 9203 89
all 9204
imp 9205 89
imp 108 9206
imp 9200 9207
all 9208
+ 951 1
= 9210 112
imp 9211 89
all 9212
imp 9213 89
* 951 17
+ 9215 1
= 9216 148
imp 9217 89
all 9218
imp 9219 89
imp 108 9220
imp 9214 9221
all 9222
all 9223
spec 157 676 1534
spec 9224 676 9225
spec 9209 6 9226
spec 9196 1 9227
spec 92 676 1534
mp 9186 9228 9229
mp 186 9230 1534
mp 9150 9182 9231
mp 9117 9144 9232
= 687 687
spec 9111 17 1534
mp 9234 9235 8875
intro 9236
mp 9113 9233 9237
mp 8995 9108 9238
mp 8951 8989 9239
= 687 684
= 8761 1
imp 9242 8965
spec 110 687 1534
spec 9243 684 9244
= 1 8743
refl 684
law 9247
subst 9246 684 262 1534 9248
subst 9242 262 684 9249 1534
mp 9241 9245 9250
mp 8947 9240 9251
mp 8941 8942 9252
intro 9253
imp 204 89
spec 674 1 1534
spec 673 5 9256
mp 9255 9257 1534
mp 186 9254 9258
intro 9259
dne 9260
intro 9261
intro 9262
intro 9263
gen 9264
gen 9265
gen 9266
gen 9267
gen 9268
gen 9269
mp 697 8935 9270
intro 9271
imp 2440 89
spec 210 1 1534
spec 209 5 9274
imp 457 449
spec 206 5 1534
spec 9276 1 9277
mp 200 9278 1534
mp 204 9275 9279
imp 3146 121
spec 110 5 1534
spec 9281 1 9282
subst 2440 1 5 1534 2444
mp 104 9283 9284
mp 108 1534 9285
intro 9286
mp 9273 9280 9287
intro 9288
gen 9289
gen 9290
mp 675 9272 9291
intro 9292
+ 5 387
= 9294 127
spec 8129 387 1534
* 5 257
+ 17 9297
= 9298 1
= 25 42
spec 15 5 1534
spec 9300 387 9301
subst 9299 388 127 8703 9302
mp 9295 9296 9303
intro 9304
mp 8131 1534 9305
intro 9306
gen 9307
mp 391 8698 9308
intro 9309
dne 9310
intro 9311
gen 9312
gen 9313
gen 9314
gen 9315
mp 672 9293 9316
intro 9317
* 6868 1
* 6349 17
s 9320
= 9319 9321
imp 9322 89
all 9323
imp 9324 89
imp 1758 9325
all 9326
imp 9327 89
all 9328
imp 204 498
imp 414 9330
all 9331
* 6 627
s 9333
* 9334 1
* 4074 17
s 9336
= 9335 9337
imp 9338 89
all 9339
imp 9340 89
imp 553 9341
all 9342
imp 9343 89
all 9344
imp 9345 89
imp 9332 9346
imp 490 9347
spec 570 17 1534
spec 9348 5 9349
mp 608 9350 1534
mp 615 9351 1534
+ 6354 112
= 5 9353
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
imp 8573 9358
imp 9359 89
imp 814 7603
imp 798 9361
all 9362
all 9363
imp 9364 89
imp 9360 9365
imp 9366 89
imp 9367 89
all 9368
imp 9369 89
s 8700
* 256 262
+ 9372 17
* 9371 9373
+ 262 9374
= 9375 264
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
imp 261 9380
imp 9381 89
* 8002 112
s 9383
* 8001 634
+ 9385 127
* 9384 9386
+ 634 9387
= 9388 636
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
imp 633 9393
imp 9394 89
imp 643 9395
imp 626 9396
all 9397
all 9398
imp 9399 89
imp 9382 9400
imp 9401 89
s 378
* 372 127
+ 9404 5
* 9403 9405
+ 127 9406
spec 9368 9407 1534
= 25 256
imp 9409 89
all 9410
imp 9411 89
spec 1571 372 1572
= 128 256
imp 9414 89
all 9415
imp 9416 89
= 25 127
imp 9418 89
all 9419
imp 9420 89
= 113 262
imp 9422 89
all 9423
imp 9424 89
imp 1611 121
imp 9425 9426
spec 1784 112 1785
spec 9427 372 9428
mp 9421 9429 1534
+ 5937 1
= 9431 256
imp 9432 89
all 9433
imp 9434 89
= 128 5937
imp 9436 89
all 9437
imp 9438 89
= 1603 5960
imp 9440 89
all 9441
imp 9442 89
+ 5960 1
= 9444 5
imp 9445 89
all 9446
imp 9447 89
imp 9448 1611
imp 9443 9449
= 7392 17
imp 9451 89
all 9452
imp 9453 89
imp 108 7396
imp 9454 9455
all 9456
spec 125 112 1534
spec 9457 4043 9458
spec 9450 372 9459
= 112 4043
imp 3504 1611
spec 110 112 1534
spec 9462 4043 9463
= 1 5937
spec 56 112 1534
refl 4043
law 9467
subst 9465 4043 112 9466 9468
mp 9461 9464 9469
mp 9439 9460 9470
= 216 676
imp 9472 89
all 9473
imp 9474 89
= 9444 683
imp 9476 89
all 9477
imp 9478 89
imp 1611 9479
imp 9475 9480
= 216 678
imp 9482 89
all 9483
imp 9484 89
+ 4842 1
= 9486 921
imp 9487 89
all 9488
imp 9489 89
imp 108 9490
imp 9485 9491
all 9492
= 9486 148
imp 9494 89
all 9495
imp 9496 89
imp 108 9497
imp 608 9498
all 9499
all 9500
spec 157 51 1534
spec 9501 168 9502
spec 9493 112 9503
spec 9481 112 9504
spec 329 17 1534
mp 1796 9505 9506
mp 1979 9507 2021
mp 9435 9471 9508
mp 9417 9430 9509
mp 9412 9413 9510
mp 261 1534 9511
* 1 9405
+ 9513 127
* 9514 373
+ 9515 5
= 9407 9516
spec 9377 9514 1534
s 585
* 9519 9373
+ 262 9520
* 1 9373
+ 9522 262
* 9523 257
+ 9524 17
= 9521 9525
s 8574
* 6348 627
+ 9528 5
* 9527 9529
+ 627 9530
* 1 9529
+ 9532 627
* 9533 6349
+ 9534 5
= 9531 9535
all 9536
s 8593
* 8001 17
+ 9539 5
* 9538 9540
+ 17 9541
* 1 9540
+ 9543 17
* 9544 8002
+ 9545 5
= 9542 9546
all 9547
all 9548
spec 583 372 1534
spec 9549 127 9550
spec 9537 5 9551
spec 9526 1 9552
mp 9517 9518 9553
intro 9554
mp 9379 9512 9555
intro 9556
mp 9382 1534 9557
= 8640 9387
imp 9559 89
all 9560
imp 9561 89
* 6145 1
= 9563 5
imp 9564 89
all 9565
imp 9566 89
+ 805 5
= 9568 6151
imp 9569 89
all 9570
imp 9571 89
imp 9572 89
imp 6149 9573
imp 9574 89
imp 9567 9575
imp 6158 9576
+ 9528 112
* 9321 9578
= 169 6164
imp 9580 89
all 9581
imp 9582 89
+ 6169 17
= 838 9584
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
imp 9583 9589
imp 9590 89
* 6164 1
= 9592 5
imp 9593 89
all 9594
imp 9595 89
+ 838 5
= 9597 9584
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
imp 9583 9602
imp 9603 89
imp 9596 9604
imp 9591 9605
all 9606
* 4266 1
= 9608 5
imp 9609 89
all 9610
imp 9611 89
+ 1664 5
= 9613 4272
imp 9614 89
all 9615
imp 9616 89
imp 9617 89
imp 4270 9618
imp 9619 89
imp 9612 9620
imp 4279 9621
all 9622
all 9623
= 2643 264
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
imp 261 9629
imp 9630 89
+ 2643 5
= 9632 264
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
imp 261 9637
imp 9638 89
imp 589 9639
imp 9631 9640
all 9641
all 9642
all 9643
spec 603 627 1534
spec 9644 262 9645
spec 9624 5 9646
spec 9607 1 9647
spec 9577 9579 9648
mp 643 9649 1534
= 8640 9384
imp 9651 89
all 9652
imp 9653 89
* 1159 634
s 9655
* 9656 127
s 9657
= 9563 9658
imp 9659 89
all 9660
imp 9661 89
* 9658 5
= 9563 9663
imp 9664 89
all 9665
imp 9666 89
imp 9662 9667
= 9592 17
imp 9669 89
all 9670
imp 9671 89
= 9592 69
imp 9673 89
all 9674
imp 9675 89
imp 9672 9676
all 9677
spec 434 6868 1534
spec 9678 9321 9679
spec 9668 9578 9680
= 7 627
imp 9682 89
all 9683
imp 9684 89
* 6 634
s 9686
* 9687 1
= 9688 9658
imp 9689 89
all 9690
imp 9691 89
imp 9685 9692
spec 9693 5 1534
mp 626 9694 1534
mp 9654 9681 9695
mp 9562 9650 9696
intro 9697
intro 9698
gen 9699
gen 9700
mp 9399 9558 9701
intro 9702
mp 9402 9408 9703
intro 9704
mp 9370 1534 9705
intro 9706
gen 9707
mp 9329 9352 9708
intro 9709
dne 9710
intro 9711
intro 9712
intro 9713
gen 9714
gen 9715
gen 9716
gen 9717
mp 667 9318 9718
intro 9719
mp 261 1534 1534
intro 9721
intro 9722
mp 270 1534 9723
intro 9724
dne 9725
mp 261 1534 9726
mp 268 1534 1534
intro 9728
intro 9729
mp 270 1534 9730
intro 9731
dne 9732
+ 627 17
= 9734 9353
imp 9735 89
all 9736
imp 9737 89
= 8574 17
imp 9739 89
all 9740
+ 634 112
+ 8007 127
= 9742 9743
imp 9744 89
all 9745
imp 9746 89
* 8 6349
+ 9748 112
= 9734 9749
spec 9745 8 1534
* 18 8002
+ 9752 127
= 1972 9753
* 5 6349
+ 9755 112
= 1 634
refl 627
law 9758
subst 9757 627 9756 1534 9759
* 17 8002
+ 9761 127
+ 9762 1
= 9763 9753
* 8002 5
= 1 9765
refl 8574
law 9767
subst 9766 8574 17 1534 9768
subst 2029 17 8574 9769 2322
+ 9762 9765
= 9771 1
* 127 262
* 1 9773
* 1 262
* 5 9773
* 5 262
+ 9777 112
+ 9776 9778
+ 5 9779
+ 9775 9780
+ 9774 9781
+ 1 9782
= 1 9753
= 9753 1
+ 9776 9777
+ 5 9786
+ 9775 9787
+ 9774 9788
+ 1 9789
+ 9790 112
* 262 627
* 5 9792
* 5 627
* 17 9792
* 17 627
+ 9795 9796
+ 17 9797
+ 9794 9798
+ 9793 9799
+ 5 9800
+ 9801 127
= 9802 1
+ 9789 112
+ 1 9804
+ 9800 127
+ 5 9806
= 9807 8
= 9806 1
+ 9788 112
+ 9774 9810
+ 9799 127
+ 9793 9812
+ 9793 1
= 9813 9814
= 9812 1
+ 9787 112
+ 9775 9817
+ 9798 127
+ 9794 9819
+ 9794 1
= 9820 9821
= 9819 1
+ 9786 112
+ 5 9824
+ 9797 127
+ 17 9826
= 9827 25
+ 9797 1
+ 9796 1
+ 9795 9830
= 9829 9831
* 627 634
* 112 9833
+ 9834 5
+ 9835 1
+ 9834 8
= 9836 9837
all 9838
spec 23 9776 1534
spec 9839 9777 9840
spec 9832 112 9841
refl 9825
law 9843
subst 9828 9824 9779 9842 9844
+ 9798 1
+ 17 9829
= 9846 9847
+ 112 8
= 159 9849
all 9850
spec 23 5 1534
spec 9851 9786 9852
spec 9848 112 9853
subst 9823 9825 9780 9845 9854
refl 9818
law 9856
subst 9822 9817 9780 9855 9857
+ 9799 1
+ 9794 9846
= 9859 9860
* 17 634
+ 9862 5
+ 9863 1
+ 9862 8
= 9864 9865
all 9866
spec 23 9775 1534
spec 9867 9787 9868
spec 9861 112 9869
subst 9816 9818 9781 9858 9870
refl 9811
law 9872
subst 9815 9810 9781 9871 9873
+ 9800 1
+ 9793 9859
= 9875 9876
* 17 9833
+ 9878 5
+ 9879 1
+ 9878 8
= 9880 9881
all 9882
spec 23 9774 1534
spec 9883 9788 9884
spec 9877 112 9885
subst 9809 9811 9782 9874 9886
refl 9805
law 9888
subst 9808 9804 9782 9887 9889
+ 9801 1
+ 5 9875
= 9891 9892
spec 23 1 1534
spec 22 9789 9894
spec 9893 112 9895
subst 9803 9805 9783 9890 9896
= 9753 1901
= 9752 1
+ 9773 262
+ 51 9900
* 13 9901
+ 9792 627
+ 51 9903
* 6652 9904
= 9905 1
+ 9774 9775
+ 1 9907
+ 9908 9787
+ 9793 9794
+ 5 9910
+ 9911 9798
= 9912 1
+ 9907 9787
+ 1 9914
+ 9910 9798
+ 5 9916
= 9917 8
+ 9910 1
+ 9793 9821
= 9919 9920
spec 9883 9775 9884
spec 9921 9787 9922
refl 9915
law 9924
subst 9918 9914 9789 9923 9925
+ 9911 1
+ 5 9919
= 9927 9928
spec 22 9907 9894
spec 9929 9787 9930
subst 9913 9915 9790 9926 9931
* 1 9901
* 5 9901
+ 9933 9934
* 5 9904
* 17 9904
+ 9936 9937
= 9938 1
+ 9908 9934
+ 9911 9937
= 9941 9927
= 9937 1
* 5 51
* 5 9900
+ 9944 9945
* 17 51
* 17 9903
+ 9947 9948
= 9949 1
+ 5 9945
+ 17 9948
= 9952 25
+ 9792 1
* 17 9954
+ 9795 70
= 9955 9956
* 112 8
+ 148 423
= 9958 9959
all 9960
spec 74 5 1534
spec 9961 9773 9962
spec 9957 262 9963
refl 9951
law 9965
subst 9953 9945 9786 9964 9966
+ 1 9948
= 9949 9968
spec 53 5 1534
refl 9946
law 9971
subst 9969 9944 5 9970 9972
subst 9950 9951 9787 9967 9973
* 17 216
+ 9947 70
= 9975 9976
spec 9961 51 9962
spec 9977 9900 9978
subst 9943 9946 9787 9974 9979
refl 9940
law 9981
subst 9942 9934 9787 9980 9982
+ 1 9937
= 9938 9984
= 9936 1
* 1 9900
+ 52 9987
* 5 9903
+ 9944 9989
= 9990 1
+ 1 9987
+ 5 9989
= 9993 8
* 5 9954
+ 9793 59
= 9995 9996
spec 74 1 1534
spec 73 9773 9998
spec 9997 262 9999
refl 9992
law 10001
subst 9994 9987 9907 10000 10002
+ 1 9989
= 9990 10004
spec 53 1 1534
refl 9988
law 10007
subst 10005 52 1 10006 10008
subst 9991 9992 9908 10003 10009
* 5 216
+ 9944 59
= 10011 10012
spec 73 51 9998
spec 10013 9900 10014
subst 9986 9988 9908 10010 10015
refl 9935
law 10017
subst 9985 9933 9908 10016 10018
subst 9939 9940 9909 9983 10019
* 6652 1
+ 59 70
= 10021 10022
spec 80 1 1534
spec 79 5 10024
spec 10023 9901 10025
subst 9906 9935 9909 10020 10026
subst 9906 9909 9790 9932 10027
* 13 6349
* 6652 8002
= 10030 10021
= 8002 1
+ 9900 51
+ 9903 51
= 10034 1
+ 51 262
+ 9773 10036
+ 9792 216
+ 51 9954
= 10038 10039
+ 9833 8
+ 9833 1
+ 5 10042
= 10041 10043
all 10044
spec 34 9773 1534
spec 10045 51 10046
spec 10040 262 10047
+ 262 51
+ 9773 10049
+ 627 51
+ 9792 10051
= 10052 9954
+ 1 627
= 7392 10054
spec 15 262 1534
spec 10055 51 10056
refl 10050
law 10058
subst 10053 10049 10036 10057 10059
+ 9903 1
+ 9792 7392
= 10061 10062
+ 9833 5
+ 10064 1
= 10065 10041
all 10066
spec 23 9773 1534
spec 10067 262 10068
spec 10063 51 10069
subst 10035 10050 10037 10060 10070
subst 10035 10037 9901 10048 10071
s 9900
= 1 10034
+ 9900 0
s 10075
+ 9903 0
s 10077
= 10078 193
add0 9900
law 10080
refl 10076
law 10082
subst 10079 10075 9900 10081 10083
addS 9900 0
law 10085
subst 10035 10076 10073 10084 10086
refl 10033
law 10088
subst 10074 10033 10073 10087 10089
= 8002 193
= 8001 1
+ 51 127
* 10093 262
* 10036 627
= 10095 1
+ 262 9773
spec 10055 9773 10056
+ 5960 9773
* 51 627
+ 10100 9792
+ 1 9792
= 10101 10102
spec 56 262 1534
refl 10099
law 10105
subst 10103 5960 262 10104 10106
* 10036 1
* 262 1
+ 55 10109
= 10108 10110
+ 51 5
* 10112 1
+ 55 59
= 10113 10114
all 10115
spec 80 51 1534
spec 10116 127 10117
spec 10111 262 10118
subst 10096 10099 10097 10107 10119
subst 10096 10097 9900 10098 10120
* 1 627
= 8001 10122
= 678 1
= 1603 8735
spec 15 127 1534
spec 10125 51 10126
= 1 10049
= 10049 1
+ 262 0
s 10130
= 10131 193
add0 127
law 10133
refl 1911
law 10135
subst 10132 1910 127 10134 10136
addS 127 0
law 10138
subst 10129 1911 676 10137 10139
refl 1905
law 10141
subst 10128 1905 676 10140 10142
subst 10124 1905 10093 10127 10143
refl 6348
law 10145
subst 10123 676 10093 10144 10146
subst 10092 10094 9900 10121 10147
refl 6349
law 10149
subst 10091 6348 9900 10148 10150
subst 10032 10073 10033 10090 10151
subst 10032 10033 9901 10072 10152
refl 10029
law 10154
subst 10031 6349 9901 10153 10155
= 9752 8007
spec 9300 1 9301
refl 9748
law 10159
subst 10157 8 13 10158 10160
subst 9899 10029 9902 10156 10161
subst 9899 9902 9790 10028 10162
refl 9749
law 10164
subst 9898 9748 9790 10163 10165
subst 9785 9791 9783 9897 10166
subst 9784 9749 9783 10167 10165
+ 9780 9908
+ 9796 127
+ 9795 10170
+ 17 10171
+ 10172 9911
= 10173 1
+ 9775 9779
+ 9774 10175
+ 1 10176
+ 5 10177
+ 9794 10171
+ 9793 10179
+ 5 10180
+ 17 10181
= 10182 1
+ 5 10176
+ 1 10184
+ 17 10180
+ 5 10186
= 10187 8
= 10186 1
+ 5 10175
+ 9774 10190
+ 17 10179
+ 9793 10192
= 10193 9814
+ 17 9821
+ 9794 25
= 10195 10196
+ 5 113
= 9849 10198
all 10199
spec 34 5 1534
spec 10200 9775 10201
spec 10197 9779 10202
refl 10191
law 10204
subst 10194 10190 9781 10203 10205
+ 17 9814
+ 9793 25
= 10207 10208
spec 10200 9774 10201
spec 10209 10175 10210
subst 10189 10191 9782 10206 10211
refl 10185
law 10213
subst 10188 10184 9782 10212 10214
spec 10200 1 10201
spec 32 10176 10216
subst 10183 10185 9783 10215 10217
+ 9779 9908
+ 5 10219
+ 10171 9911
+ 17 10221
= 10222 25
= 10221 1
+ 9775 9778
+ 9774 10225
+ 1 10226
+ 9776 10227
+ 9794 10170
+ 9793 10229
+ 5 10230
+ 9795 10231
= 10232 1
+ 9776 10226
+ 1 10234
+ 9795 10230
+ 5 10236
= 10237 8
= 10236 1
+ 9776 10225
+ 9774 10240
+ 9795 10229
+ 9793 10242
= 10243 9814
+ 9795 9821
+ 9795 1
+ 9794 10246
= 10245 10247
+ 9834 1
+ 5 10249
= 9837 10250
all 10251
spec 34 9776 1534
spec 10252 9775 10253
spec 10248 9778 10254
refl 10241
law 10256
subst 10244 10240 10175 10255 10257
+ 9795 9814
+ 9793 10246
= 10259 10260
spec 10252 9774 10253
spec 10261 10225 10262
subst 10239 10241 10176 10258 10263
refl 10235
law 10265
subst 10238 10234 10176 10264 10266
+ 9795 8
+ 5 10246
= 10268 10269
spec 10252 1 10253
spec 10270 10226 10271
subst 10233 10235 10177 10267 10272
+ 9778 9908
+ 9776 10274
+ 10170 9911
+ 9795 10276
= 10277 10246
= 10276 1
+ 9775 112
+ 9774 10280
+ 1 10281
+ 9777 10282
+ 9794 127
+ 9793 10284
+ 5 10285
+ 9796 10286
= 10287 1
+ 9777 10281
+ 1 10289
+ 9796 10285
+ 5 10291
= 10292 8
= 10291 1
+ 9777 10280
+ 9774 10295
+ 9796 10284
+ 9793 10297
= 10298 9814
+ 9796 9821
+ 9794 9830
= 10300 10301
* 112 634
+ 10303 8
+ 10303 1
+ 5 10305
= 10304 10306
all 10307
spec 34 9777 1534
spec 10308 9775 10309
spec 10302 112 10310
refl 10296
law 10312
subst 10299 10295 10225 10311 10313
+ 9796 9814
+ 9793 9830
= 10315 10316
spec 10308 9774 10309
spec 10317 10280 10318
subst 10294 10296 10226 10314 10319
refl 10290
law 10321
subst 10293 10289 10226 10320 10322
+ 9796 8
+ 5 9830
= 10324 10325
spec 10308 1 10309
spec 10326 10281 10327
subst 10288 10290 10227 10323 10328
+ 112 9908
+ 9777 10330
+ 127 9911
+ 9796 10332
= 10333 9830
= 10332 1
+ 112 9907
+ 1 10336
+ 127 9910
+ 5 10338
= 10339 8
= 10338 1
+ 112 9775
+ 9774 10342
+ 127 9794
+ 9793 10344
= 10345 9814
spec 1902 9775 1903
refl 10343
law 10348
subst 10346 10342 10280 10347 10349
+ 127 9814
+ 9793 128
= 10351 10352
+ 262 8
+ 5 1603
= 10354 10355
all 10356
spec 34 112 1534
spec 10357 9774 10358
spec 10353 9775 10359
subst 10341 10343 10281 10350 10360
refl 10337
law 10362
subst 10340 10336 10281 10361 10363
+ 127 8
+ 5 128
= 10365 10366
spec 10357 1 10358
spec 10367 9907 10368
subst 10335 10337 10282 10364 10369
refl 10331
law 10371
subst 10334 10330 10282 10370 10372
+ 10170 1
+ 9796 128
= 10374 10375
+ 10303 5
+ 10377 1
= 10378 10304
all 10379
spec 23 9777 1534
spec 10380 112 10381
spec 10376 9908 10382
subst 10279 10331 10283 10373 10383
subst 10279 10283 10227 10329 10384
refl 10275
law 10386
subst 10278 10274 10227 10385 10387
+ 10171 1
+ 9795 10374
= 10389 10390
spec 9839 9778 9840
spec 10391 9908 10392
subst 10224 10275 10228 10388 10393
subst 10224 10228 10177 10273 10394
refl 10220
law 10396
subst 10223 10219 10177 10395 10397
+ 10172 1
+ 17 10389
= 10399 10400
spec 9851 9779 9852
spec 10401 9908 10402
subst 10174 10220 10178 10398 10403
subst 10174 10178 9783 10218 10404
+ 9780 8574
+ 10172 9765
= 10407 10399
= 9765 1
* 9901 1
* 9904 5
= 10411 1
* 9900 1
+ 55 10413
* 9903 5
+ 217 10415
= 10416 1
+ 1 10413
+ 5 10415
= 10419 8
= 10415 1
* 9773 1
+ 10422 10109
* 9792 5
* 627 5
+ 10424 10425
= 10426 1
+ 9774 10109
+ 9793 10425
= 10429 9814
* 627 1
= 10431 10122
spec 66 262 1534
spec 10432 1 10433
refl 10428
law 10435
subst 10430 10109 9775 10434 10436
+ 1 10425
= 10426 10438
= 10424 1
* 127 9775
* 262 9794
= 10442 1
* 1 127
* 10444 262
* 9777 1
* 5 10109
= 10446 10447
spec 86 1 1534
spec 85 127 10449
spec 10448 262 10450
* 127 1
* 10452 262
* 262 5
* 10454 627
= 10455 10122
= 10109 9775
spec 66 127 1534
spec 10457 1 10458
refl 10453
law 10460
subst 10456 10452 10444 10459 10461
= 1 10455
* 10454 1
* 262 59
= 10464 10465
* 10425 1
* 627 59
= 10467 10468
all 10469
spec 86 127 1534
spec 10470 1 10471
spec 10466 262 10472
subst 10463 10453 10441 10473 10461
subst 10443 10453 10445 10462 10474
subst 10443 10445 9774 10451 10475
* 127 10109
* 262 10425
= 10478 10109
refl 10477
law 10480
subst 10479 10109 9775 10434 10481
* 9792 1
* 262 10431
= 10483 10484
spec 10470 262 10471
spec 10485 1 10486
subst 10440 10477 10441 10482 10487
subst 10440 10441 9774 10476 10488
refl 10423
law 10490
subst 10439 10422 9774 10489 10491
subst 10427 10428 9907 10437 10492
* 9903 1
+ 10483 10431
= 10494 10495
* 10064 1
* 9833 1
+ 10498 59
= 10497 10499
all 10500
spec 80 9773 1534
spec 10501 262 10502
spec 10496 1 10503
subst 10421 10423 9907 10493 10504
refl 10418
law 10506
subst 10420 10413 9907 10505 10507
+ 1 10415
= 10416 10509
spec 56 1 1534
refl 10414
law 10512
subst 10510 55 1 10511 10513
subst 10417 10418 9908 10508 10514
* 9904 1
+ 55 10494
= 10516 10517
spec 10116 9900 10117
spec 10518 1 10519
subst 10412 10414 9908 10515 10520
= 9765 64
subst 10522 6349 9901 10153 9768
subst 10409 10410 9908 10521 10523
refl 10406
law 10525
subst 10408 8574 9908 10524 10526
+ 1 9765
= 9771 10528
= 9762 1
= 9762 1901
= 9761 1
= 9761 70
refl 9755
law 10534
subst 10533 6349 9901 10153 10535
subst 10532 9934 9787 9980 10536
refl 9756
law 10538
subst 10531 9755 9787 10537 10539
subst 10530 9817 9780 9855 10540
+ 9756 8574
refl 10542
law 10543
subst 10529 9756 9780 10541 10544
subst 9772 10406 10169 10527 10545
subst 9772 10169 9783 10405 10546
subst 9772 9783 9749 10168 10547
subst 9764 8574 17 9770 10548
subst 9754 9756 627 9760 10549
mp 9750 9751 10550
intro 10551
mp 9747 1534 10552
intro 10553
gen 10554
mp 9741 1534 10555
intro 10556
dne 10557
mp 9738 1534 10558
intro 10559
gen 10560
mp 267 9733 10561
intro 10562
dne 10563
mp 594 9727 10564
intro 10565
intro 10566
intro 10567
gen 10568
gen 10569
gen 10570
gen 10571
gen 10572
mp 604 9720 10573
intro 10574
* 127 112
+ 10576 17
* 781 10577
+ 112 10578
= 10579 1
* 5 112
* 1 10581
* 17 112
* 1 10583
* 112 112
* 17 10585
* 1 10586
+ 17 10583
+ 5 10588
+ 10587 10589
+ 10584 10590
+ 10582 10591
+ 64 10592
* 5 10577
+ 10594 112
* 10595 676
+ 10596 17
= 1 10597
= 10597 1
+ 10587 10588
+ 10584 10600
+ 10582 10601
+ 64 10602
+ 10603 5
* 5 17
* 17 127
* 5 10606
* 112 127
* 5 10608
* 127 127
* 112 10610
* 5 10611
+ 112 10608
+ 10612 10613
+ 10609 10614
+ 10607 10615
+ 10605 10616
+ 10617 17
= 10618 1
+ 10602 5
+ 64 10620
+ 10616 17
+ 10605 10622
+ 10605 1
= 10623 10624
= 10622 1
+ 10601 5
+ 10582 10627
+ 10615 17
+ 10607 10629
+ 10607 1
= 10630 10631
= 10629 1
+ 10600 5
+ 10584 10634
+ 10614 17
+ 10609 10636
+ 10609 1
= 10637 10638
= 10636 1
+ 10588 5
+ 10587 10641
+ 10613 17
+ 10612 10643
+ 10612 1
= 10644 10645
= 10643 1
+ 5 10583
+ 17 10648
+ 112 25
+ 17 113
= 10650 10651
all 10367
spec 34 17 1534
spec 10653 5 10654
spec 10652 10583 10655
+ 10583 5
+ 17 10657
+ 10608 17
+ 112 10659
= 10660 113
+ 10608 1
+ 1 10608
= 10662 10663
spec 15 10583 1534
spec 10664 5 10665
refl 10658
law 10667
subst 10661 10657 10648 10666 10668
+ 10613 1
+ 112 10662
= 10670 10671
+ 2516 1
= 10673 10365
all 10674
spec 23 17 1534
spec 10675 10583 10676
spec 10672 5 10677
subst 10647 10658 10649 10669 10678
subst 10647 10649 10589 10656 10679
refl 10642
law 10681
subst 10646 10641 10589 10680 10682
+ 10614 1
+ 10612 10670
= 10684 10685
* 262 262
* 127 10687
* 17 10688
+ 10689 5
+ 10690 1
+ 10689 8
= 10691 10692
all 10693
spec 23 10587 1534
spec 10694 10588 10695
spec 10686 5 10696
subst 10640 10642 10590 10683 10697
refl 10635
law 10699
subst 10639 10634 10590 10698 10700
+ 10615 1
+ 10609 10684
= 10702 10703
* 17 9773
+ 10705 5
+ 10706 1
+ 10705 8
= 10707 10708
all 10709
spec 23 10584 1534
spec 10710 10600 10711
spec 10704 5 10712
subst 10633 10635 10591 10701 10713
refl 10628
law 10715
subst 10632 10627 10591 10714 10716
+ 10616 1
+ 10607 10702
= 10718 10719
* 112 262
* 17 10721
+ 10722 5
+ 10723 1
+ 10722 8
= 10724 10725
all 10726
spec 23 10582 1534
spec 10727 10601 10728
spec 10720 5 10729
subst 10626 10628 10592 10717 10730
refl 10621
law 10732
subst 10625 10620 10592 10731 10733
+ 10617 1
+ 10605 10718
= 10735 10736
+ 10657 1
+ 10583 8
= 10738 10739
all 10740
spec 23 64 1534
spec 10741 10602 10742
spec 10737 5 10743
subst 10619 10621 10593 10734 10744
= 10597 42
= 10596 1
+ 10584 17
+ 64 10748
* 10749 1897
+ 10609 112
+ 10605 10751
* 10752 10093
= 10753 1
+ 64 10582
+ 10755 10601
+ 10605 10607
+ 10757 1
+ 10605 10631
= 10758 10759
spec 10741 10582 10742
spec 10760 10601 10761
* 64 1897
* 10748 1897
+ 10763 10764
* 10605 10093
* 10751 10093
+ 10766 10767
= 10768 1
+ 10755 10764
+ 10757 10767
= 10771 10758
= 10767 1
+ 10584 10587
+ 10774 10588
+ 10609 10612
+ 10776 1
+ 10609 10645
= 10777 10778
spec 10710 10587 10711
spec 10779 10588 10780
* 10584 1897
* 17 1897
+ 10782 10783
* 10609 10093
* 112 10093
+ 10785 10786
= 10787 1
+ 10774 10783
+ 10776 10786
= 10790 10777
= 10786 1
+ 9947 10583
* 112 51
+ 10794 10608
= 10795 10663
spec 53 17 1534
refl 10793
law 10798
subst 10796 9947 17 10797 10799
* 112 216
+ 10794 423
= 10801 10802
* 127 8
* 127 5
+ 10805 10452
= 10804 10806
all 10807
spec 74 17 1534
spec 10808 51 10809
spec 10803 112 10810
subst 10792 10793 10588 10800 10811
refl 10789
law 10813
subst 10791 10783 10588 10812 10814
+ 1 10786
= 10787 10816
= 10785 1
* 10584 51
* 10584 112
+ 10819 10820
* 10609 51
* 10609 127
+ 10822 10823
= 10824 1
+ 10584 10820
+ 10609 10823
= 10827 10638
= 10823 1
* 10583 112
* 1 10830
* 10608 127
* 5 10832
= 10833 59
* 10608 1
* 112 10452
= 10835 10836
* 10805 1
* 127 59
= 10838 10839
all 10840
spec 86 17 1534
spec 10841 112 10842
spec 10837 112 10843
refl 10831
law 10845
subst 10834 10830 10586 10844 10846
* 10609 1
* 5 10835
= 10848 10849
spec 85 10583 10449
spec 10850 112 10851
subst 10829 10831 10587 10847 10852
refl 10826
law 10854
subst 10828 10820 10587 10853 10855
+ 1 10823
= 10824 10857
spec 53 10584 1534
refl 10821
law 10860
subst 10858 10819 10584 10859 10861
subst 10825 10826 10774 10856 10862
* 10609 216
+ 10822 10848
= 10864 10865
* 10705 8
* 10705 5
* 10705 1
+ 10868 10869
= 10867 10870
all 10871
spec 74 10584 1534
spec 10872 51 10873
spec 10866 112 10874
subst 10818 10821 10774 10863 10875
refl 10784
law 10877
subst 10817 10782 10774 10876 10878
subst 10788 10789 10775 10815 10879
* 10751 1
+ 10848 423
= 10881 10882
* 10706 1
+ 10869 59
= 10884 10885
all 10886
spec 80 10584 1534
spec 10887 17 10888
spec 10883 1897 10889
subst 10773 10784 10775 10880 10890
subst 10773 10775 10601 10781 10891
refl 10770
law 10893
subst 10772 10764 10601 10892 10894
+ 1 10767
= 10768 10896
= 10766 1
* 64 51
* 64 112
+ 10899 10900
* 10605 51
* 10605 127
+ 10902 10903
= 10904 1
+ 64 10900
+ 10605 10903
= 10907 10624
* 10605 1
* 5 70
= 10909 10910
spec 85 5 10449
spec 10911 112 10912
refl 10906
law 10914
subst 10908 10900 10582 10913 10915
+ 1 10903
= 10904 10917
spec 53 64 1534
refl 10901
law 10920
subst 10918 10899 64 10919 10921
subst 10905 10906 10755 10916 10922
* 10605 216
+ 10902 10909
= 10924 10925
* 10583 8
* 10583 5
* 10583 1
+ 10928 10929
= 10927 10930
all 10931
spec 74 64 1534
spec 10932 51 10933
spec 10926 112 10934
subst 10898 10901 10755 10923 10935
refl 10765
law 10937
subst 10897 10763 10755 10936 10938
subst 10769 10770 10756 10895 10939
* 10752 1
+ 10909 10881
= 10941 10942
* 10657 1
+ 10929 59
= 10944 10945
all 10946
spec 80 64 1534
spec 10947 10748 10948
spec 10943 1897 10949
subst 10754 10765 10756 10940 10950
subst 10754 10756 10603 10762 10951
* 10749 249
* 10752 676
= 10954 10941
refl 10953
law 10956
subst 10955 249 1897 1932 10957
* 1 676
= 10596 10959
= 10595 1
+ 64 10584
+ 10962 17
+ 10605 10609
+ 10964 1
+ 10605 10638
= 10965 10966
spec 10741 10584 10742
spec 10967 17 10968
= 10595 1972
= 10594 1
* 1 10648
* 5 25
+ 10605 59
= 10973 10974
spec 73 5 9998
spec 10975 10583 10976
= 10594 59
= 10577 1
= 10577 42
= 10452 10444
spec 66 112 1534
spec 10981 17 10982
refl 573
law 10984
subst 10980 479 10583 10983 10985
subst 10979 10657 10648 10666 10986
refl 576
law 10988
subst 10978 573 10648 10987 10989
subst 10971 10972 10962 10977 10990
refl 577
law 10992
subst 10970 576 10962 10991 10993
subst 10961 10963 10749 10969 10994
refl 578
law 10996
subst 10960 577 10749 10995 10997
subst 10747 10953 10750 10958 10998
subst 10747 10750 10603 10952 10999
refl 579
law 11001
subst 10746 578 10603 11000 11002
subst 10599 10604 10593 10745 11003
subst 10598 579 10593 11004 11002
+ 10587 10648
+ 10584 11006
+ 10582 11007
+ 64 11008
+ 17 11009
+ 17 10608
+ 10612 11011
+ 10609 11012
+ 10607 11013
+ 10605 11014
+ 112 11015
= 11016 1
+ 17 11008
+ 64 11018
+ 112 11014
+ 10605 11020
= 11021 10624
= 11020 1
+ 17 11007
+ 10582 11024
+ 112 11013
+ 10607 11026
= 11027 10631
= 11026 1
+ 17 11006
+ 10584 11030
+ 112 11012
+ 10609 11032
= 11033 10638
= 11032 1
+ 10587 10649
+ 112 11011
+ 10612 11037
= 11038 10645
refl 11036
law 11040
subst 11039 10649 10589 10656 11041
+ 112 10645
+ 10612 113
= 11043 11044
spec 10653 10587 10654
spec 11045 10648 11046
subst 11035 11036 10590 11042 11047
refl 11031
law 11049
subst 11034 11030 10590 11048 11050
+ 112 10638
+ 10609 113
= 11052 11053
spec 10653 10584 10654
spec 11054 11006 11055
subst 11029 11031 10591 11051 11056
refl 11025
law 11058
subst 11028 11024 10591 11057 11059
+ 112 10631
+ 10607 113
= 11061 11062
spec 10653 10582 10654
spec 11063 11007 11064
subst 11023 11025 10592 11060 11065
refl 11019
law 11067
subst 11022 11018 10592 11066 11068
+ 112 10624
+ 10605 113
= 11070 11071
spec 10653 64 10654
spec 11072 11008 11073
subst 11017 11019 10593 11069 11074
= 10579 113
= 10578 1
* 1 112
+ 1 11078
+ 51 11079
* 11080 10648
* 5 127
+ 5 11082
+ 51 11083
* 11084 11011
= 11085 1
+ 10582 10774
+ 64 11087
+ 10648 11088
+ 10607 10776
+ 10605 11090
+ 11011 11091
= 11092 1
+ 10587 10583
+ 10584 11094
+ 10582 11095
+ 64 11096
+ 5 11097
+ 10612 10608
+ 10609 11099
+ 10607 11100
+ 10605 11101
+ 17 11102
= 11103 1
+ 5 11096
+ 64 11105
+ 17 11101
+ 10605 11107
= 11108 10624
= 11107 1
+ 5 11095
+ 10582 11111
+ 17 11100
+ 10607 11113
= 11114 10631
= 11113 1
+ 5 11094
+ 10584 11117
+ 17 11099
+ 10609 11119
= 11120 10638
+ 17 10645
+ 10612 25
= 11122 11123
spec 10200 10587 10201
spec 11124 10583 11125
refl 11118
law 11127
subst 11121 11117 11006 11126 11128
+ 17 10638
+ 10609 25
= 11130 11131
spec 10200 10584 10201
spec 11132 11094 11133
subst 11116 11118 11007 11129 11134
refl 11112
law 11136
subst 11115 11111 11007 11135 11137
+ 17 10631
+ 10607 25
= 11139 11140
spec 10200 10582 10201
spec 11141 11095 11142
subst 11110 11112 11008 11138 11143
refl 11106
law 11145
subst 11109 11105 11008 11144 11146
+ 17 10624
+ 10605 25
= 11148 11149
spec 10200 64 10201
spec 11150 11096 11151
subst 11104 11106 11009 11147 11152
+ 10583 11088
+ 5 11154
+ 10608 11091
+ 17 11156
= 11157 25
= 11156 1
+ 10583 11087
+ 64 11160
+ 10608 11090
+ 10605 11162
= 11163 10624
= 11162 1
+ 10583 10774
+ 10582 11166
+ 10608 10776
+ 10607 11168
= 11169 10631
= 11168 1
+ 10583 10587
+ 10584 11172
+ 10608 10612
+ 10609 11174
= 11175 10638
spec 10664 10587 10665
refl 11173
law 11178
subst 11176 11172 11094 11177 11179
+ 10608 10638
+ 10609 10662
= 11181 11182
+ 9773 8
+ 9773 1
+ 5 11185
= 11184 11186
all 11187
spec 34 10583 1534
spec 11188 10584 11189
spec 11183 10587 11190
subst 11171 11173 11095 11180 11191
refl 11167
law 11193
subst 11170 11166 11095 11192 11194
+ 10608 10631
+ 10607 10662
= 11196 11197
spec 11188 10582 11189
spec 11198 10774 11199
subst 11165 11167 11096 11195 11200
refl 11161
law 11202
subst 11164 11160 11096 11201 11203
+ 10608 10624
+ 10605 10662
= 11205 11206
spec 11188 64 11189
spec 11207 11087 11208
subst 11159 11161 11097 11204 11209
refl 11155
law 11211
subst 11158 11154 11097 11210 11212
+ 11011 1
+ 17 10662
= 11214 11215
spec 9851 10583 9852
spec 11216 11088 11217
subst 11093 11155 11098 11213 11218
subst 11093 11098 11009 11153 11219
* 51 10648
* 11079 10648
+ 11221 11222
* 51 11011
* 11083 11011
+ 11224 11225
= 11226 1
+ 10648 11222
+ 11011 11225
= 11229 11214
= 11225 1
+ 10582 10587
+ 10962 11232
+ 10607 10612
+ 10964 11234
= 11235 1
+ 10584 11232
+ 64 11237
+ 10609 11234
+ 10605 11239
= 11240 10624
+ 10609 10631
+ 10607 10638
= 11242 11243
+ 10705 1
+ 5 11245
= 10708 11246
all 11247
spec 34 10584 1534
spec 11248 10582 11249
spec 11244 10587 11250
refl 11238
law 11252
subst 11241 11237 11087 11251 11253
spec 10967 11232 10968
subst 11236 11238 11088 11254 11255
* 11078 10648
+ 10972 11257
* 5 11011
* 11082 11011
+ 11259 11260
= 11261 1
+ 10962 11257
+ 10964 11260
= 11264 10965
= 11260 1
* 11078 5
* 11078 10583
+ 11267 11268
* 11082 17
* 11082 10608
+ 11270 11271
= 11272 1
+ 10582 11268
+ 10607 11271
= 11275 10631
= 11271 1
* 112 10583
* 1 11278
* 127 10608
* 5 11280
= 11281 59
= 11280 1
* 479 112
* 10576 127
= 11285 10444
refl 11284
law 11287
subst 11286 479 10583 10983 11288
= 1 11285
* 10576 1
* 127 423
= 11291 11292
all 10466
spec 86 112 1534
spec 11294 17 11295
spec 11293 112 11296
subst 11290 11284 11278 11297 11288
subst 11283 11284 10830 11289 11298
subst 11283 10830 10586 10844 11299
refl 11279
law 11301
subst 11282 11278 10586 11300 11302
* 11082 1
* 5 10452
= 11304 11305
spec 85 112 10449
spec 11306 10583 11307
subst 11277 11279 10587 11303 11308
refl 11274
law 11310
subst 11276 11268 10587 11309 11311
+ 1 11271
= 11272 11313
= 11270 1
* 1 148
* 5 146
= 11317 59
spec 10981 5 10982
refl 11316
law 11320
subst 11318 148 10581 11319 11321
spec 11306 5 11307
subst 11315 11316 10582 11322 11323
refl 11269
law 11325
subst 11314 11267 10582 11324 11326
subst 11273 11274 11232 11312 11327
* 11082 25
+ 11270 11304
= 11329 11330
* 17 262
* 11332 8
* 11332 5
* 11332 1
+ 11334 11335
= 11333 11336
all 11337
spec 74 11078 1534
spec 11338 5 11339
spec 11331 10583 11340
subst 11266 11269 11232 11328 11341
refl 11263
law 11343
subst 11265 11257 11232 11342 11344
+ 1 11260
= 11261 11346
refl 11258
law 11348
subst 11347 10972 10962 10977 11349
subst 11262 11263 11233 11345 11350
* 11083 1
+ 59 11304
= 11352 11353
spec 79 11078 10024
spec 11354 10648 11355
subst 11231 11258 11233 11351 11356
subst 11231 11233 11088 11256 11357
refl 11228
law 11359
subst 11230 11222 11088 11358 11360
+ 1 11225
= 11226 11362
= 11224 1
* 51 10583
+ 217 11365
* 51 10608
+ 4842 11367
= 11368 1
+ 5 11365
+ 17 11367
= 11371 25
spec 56 10583 1534
refl 11370
law 11374
subst 11372 11365 10583 11373 11375
+ 1 11367
= 11368 11377
spec 56 5 1534
refl 11366
law 11380
subst 11378 217 5 11379 11381
subst 11369 11370 10648 11376 11382
* 51 25
+ 4842 55
= 11384 11385
* 51 8
+ 217 55
= 11387 11388
all 11389
spec 74 51 1534
spec 11390 5 11391
spec 11386 10583 11392
subst 11364 11366 10648 11383 11393
refl 11223
law 11395
subst 11363 11221 10648 11394 11396
subst 11227 11228 11089 11361 11397
* 11084 1
+ 55 11352
= 11399 11400
spec 10116 11079 10117
spec 11401 10648 11402
subst 11086 11223 11089 11398 11403
subst 11086 11089 11009 11220 11404
* 11080 573
* 11084 10577
= 11407 11399
refl 11406
law 11409
subst 11408 573 10648 10987 11410
* 1 10577
= 10578 11412
= 781 1
+ 11079 51
+ 11083 51
= 11416 1
+ 51 11078
+ 1 11418
+ 5 216
+ 51 8
= 11420 11421
spec 34 1 1534
spec 33 51 11423
spec 11422 11078 11424
+ 11078 51
+ 1 11426
+ 11082 51
+ 5 11428
= 11429 8
+ 11082 1
+ 1 11082
= 11431 11432
spec 15 11078 1534
spec 11433 51 11434
refl 11427
law 11436
subst 11430 11426 11418 11435 11437
+ 11083 1
+ 5 11431
= 11439 11440
spec 22 11078 9894
spec 11441 51 11442
subst 11417 11427 11419 11438 11443
subst 11417 11419 11080 11425 11444
s 11079
= 1 11416
+ 11079 0
s 11448
+ 11083 0
s 11450
= 11451 193
add0 11079
law 11453
refl 11449
law 11455
subst 11452 11448 11079 11454 11456
addS 11079 0
law 11458
subst 11417 11449 11446 11457 11459
refl 11415
law 11461
subst 11447 11415 11446 11460 11462
= 781 193
= 683 1
* 1897 1
* 10093 5
= 11467 1
+ 55 423
+ 217 10805
= 11470 1
+ 1 423
+ 5 10805
= 11473 8
spec 10981 1 10982
refl 11472
law 11476
subst 11474 423 11078 11475 11477
+ 1 10805
= 11470 11479
refl 11469
law 11481
subst 11480 55 1 10511 11482
subst 11471 11472 11079 11478 11483
* 10093 1
+ 55 10452
= 11485 11486
spec 10116 112 10117
spec 11487 1 11488
subst 11468 11469 11079 11484 11489
= 683 64
refl 358
law 11492
subst 11491 249 1897 1932 11493
subst 11465 11466 11079 11490 11494
refl 572
law 11496
subst 11464 358 11079 11495 11497
subst 11414 11446 11415 11463 11498
subst 11414 11415 11080 11445 11499
refl 574
law 11501
subst 11413 572 11080 11500 11502
subst 11077 11406 11081 11411 11503
subst 11077 11081 11009 11405 11504
refl 575
law 11506
subst 11076 574 11009 11505 11507
subst 10580 11010 10593 11075 11508
subst 10580 10593 579 11005 11509
gen 11510
gen 11511
gen 11512
gen 11513
mp 584 10575 11514
intro 11515
imp 553 9325
all 11517
imp 11518 89
all 11519
imp 11520 89
imp 204 11521
all 11522
spec 11522 1 1534
spec 92 1 1534
mp 92 11524 11525
intro 11526
imp 357 9325
all 11528
imp 11529 89
all 11530
imp 11531 89
imp 509 11532
imp 11522 11533
all 11534
= 7 0
imp 11536 89
all 11537
imp 11538 89
imp 11539 562
all 11540
imp 11541 89
all 11542
imp 11543 89
imp 97 11544
ind 11522
* 6 112
s 11547
* 11548 1
* 373 0
s 11550
= 11549 11551
imp 11552 89
all 11553
imp 11554 89
imp 11539 11555
all 11556
spec 11542 0 1534
spec 181 1 1534
imp 97 186
imp 7864 11560
imp 108 1542
imp 1845 11562
all 11563
spec 125 193 1534
spec 11564 0 11565
spec 11561 1 11566
mp 11539 11567 1534
mp 97 11568 2570
mp 180 11559 11569
intro 11570
dne 11571
intro 11572
gen 11573
mp 11557 11558 11574
intro 11575
intro 11576
mp 11545 11546 11577
spec 8533 5 8534
mp 102 11579 8536
mp 509 11580 1534
mp 204 1534 11581
= 7 676
imp 11583 89
all 11584
imp 11585 89
* 8002 17
s 11587
= 9335 11588
imp 11589 89
all 11590
imp 11591 89
imp 11586 11592
all 11593
imp 11594 89
all 11595
imp 11596 89
* 514 5
= 11598 9527
imp 11599 89
all 11600
imp 11601 89
imp 11602 89
all 11603
= 113 112
imp 11605 89
all 11606
imp 11607 89
* 629 5
= 11609 9538
imp 11610 89
all 11611
imp 11612 89
imp 11613 89
all 11614
imp 11615 89
imp 1758 11616
imp 1979 11617
imp 8000 11618
imp 7993 11619
imp 7541 8050
imp 414 11621
all 11622
* 800 5
s 9563
= 11624 11625
imp 11626 89
all 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
imp 509 11632
imp 8131 11633
imp 11623 11634
imp 8046 11635
all 11636
= 216 634
imp 11638 89
all 11639
imp 11640 89
= 59 805
imp 11642 89
all 11643
imp 11644 89
imp 494 11645
imp 414 11646
all 11647
* 833 5
* 5649 1
s 11650
= 11649 11651
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
imp 509 11658
imp 505 11659
imp 11648 11660
imp 11641 11661
all 11662
all 11663
spec 530 112 1534
spec 11664 17 11665
spec 11637 17 11666
spec 11620 5 11667
mp 490 11668 1534
mp 501 11669 1534
spec 92 17 1534
mp 11608 11670 11671
mp 855 11672 1534
= 7 678
imp 11674 89
all 11675
imp 11676 89
* 9656 17
s 11678
= 9688 11679
imp 11680 89
all 11681
imp 11682 89
imp 11677 11683
all 11684
imp 11685 89
all 11686
imp 11687 89
= 7 1159
imp 11689 89
all 11690
imp 11691 89
* 8283 1
* 8314 17
s 11694
= 11693 11695
imp 11696 89
all 11697
imp 11698 89
imp 11692 11699
all 11700
imp 11701 89
all 11702
imp 11703 89
* 127 11679
+ 11705 17
* 9656 11706
s 11707
= 9688 11708
imp 11709 89
all 11710
imp 11711 89
imp 11677 11712
all 11713
* 17 9527
+ 11715 1
spec 11702 11716 1534
* 833 1
= 11718 5
imp 11719 89
all 11720
imp 11721 89
s 9765
* 9384 11723
* 112 11723
+ 11725 5
* 8002 11726
s 11727
= 1 11708
* 9656 1
s 11730
* 127 11731
+ 11732 1
* 9656 11733
s 11734
* 9658 11731
= 11735 11736
* 8314 1
s 11738
* 5 11739
+ 11740 1
* 8314 11741
s 11742
* 8314 5
s 11744
* 11745 11739
= 11743 11746
all 11747
spec 541 8002 1534
spec 11748 112 11749
spec 11737 5 11750
refl 11728
law 11752
subst 11729 11728 11724 11751 11753
imp 3422 89
* 9658 11679
= 9688 11756
imp 11757 89
all 11758
imp 11759 89
* 8314 262
s 11761
= 11718 11762
imp 11763 89
all 11764
imp 11765 89
* 11762 5
= 11718 11767
imp 11768 89
all 11769
imp 11770 89
imp 11766 11771
= 9608 17
imp 11773 89
all 11774
imp 11775 89
= 9608 69
imp 11777 89
all 11778
imp 11779 89
imp 11776 11780
all 11781
* 193 627
s 11783
spec 434 11784 1534
spec 11782 9384 11785
spec 11772 11723 11786
= 7 262
imp 11788 89
all 11789
imp 11790 89
= 11693 11762
imp 11792 89
all 11793
imp 11794 89
imp 9685 11795
spec 11796 1 1534
spec 209 127 9274
spec 437 1 1534
spec 436 127 11799
mp 11677 11800 1534
mp 7388 11798 11801
mp 11755 11802 1534
mp 11791 11797 11803
mp 9692 11787 11804
mp 11760 1534 11805
intro 11806
* 8314 112
s 11808
* 11762 11809
= 11693 11810
imp 11811 89
all 11812
imp 11813 89
subst 2440 1 127 1534 2444
* 1159 805
s 11816
* 11817 1
= 11818 5
imp 11819 89
all 11820
imp 11821 89
* 11723 9384
= 1 11756
* 9658 1
* 1 9658
= 11825 11826
spec 66 9384 1534
spec 11827 11723 11828
refl 11724
law 11830
subst 11824 11724 11823 11829 11831
* 5600 1
= 11833 11679
imp 11834 89
all 11835
imp 11836 89
= 11818 11809
imp 11838 89
all 11839
imp 11840 89
* 11809 5
= 11818 11842
imp 11843 89
all 11844
imp 11845 89
imp 11841 11846
* 873 838
s 11848
* 11849 1
= 11850 17
imp 11851 89
all 11852
imp 11853 89
= 11850 69
imp 11855 89
all 11856
imp 11857 89
imp 11854 11858
all 11859
spec 434 5548 1534
spec 11860 11723 11861
spec 11847 9384 11862
* 5548 17
= 11864 11723
spec 11835 17 1534
mp 11865 11866 1534
intro 11867
mp 11837 11863 11868
subst 11822 11823 11724 11832 11869
subst 11814 127 1 11815 11870
mp 11760 1534 11871
intro 11872
mp 11755 11807 11873
intro 11874
dne 11875
subst 11722 11724 11728 11754 11876
intro 11877
gen 11878
mp 11714 11717 11879
intro 11880
mp 11704 1534 11881
intro 11882
gen 11883
mp 11601 1534 11884
intro 11885
dne 11886
mp 11688 1534 11887
intro 11888
gen 11889
mp 11604 11673 11890
intro 11891
dne 11892
mp 11597 1534 11893
intro 11894
gen 11895
mp 11520 11582 11896
intro 11897
dne 11898
intro 11899
intro 11900
gen 11901
mp 11535 11578 11902
mp 11523 11527 11903
intro 11904
intro 11905
gen 11906
gen 11907
mp 571 11516 11908
intro 11909
s 148
* 17 11911
+ 11912 5
* 112 11913
s 11914
= 11915 1
* 17 17
* 5 11917
* 1 11918
* 1 17
+ 11920 10605
+ 11919 11921
+ 51 11922
s 479
* 11924 11911
= 1 11925
= 11925 1
+ 51 10605
+ 51 11920
* 11928 11929
+ 51 10583
+ 51 10581
* 11931 11932
= 11933 1
+ 11919 10605
+ 11929 11935
* 5 10586
+ 11937 10583
+ 11932 11938
= 11939 1
+ 11920 11935
+ 51 11941
+ 10581 11938
+ 51 11943
= 11944 216
+ 11937 1
+ 10581 11946
+ 10581 1
+ 11937 11948
= 11947 11949
+ 10606 8
+ 10606 1
+ 5 11952
= 11951 11953
all 11954
spec 34 11920 1534
spec 11955 11919 11956
spec 11950 10605 11957
refl 11942
law 11959
subst 11945 11941 11922 11958 11960
+ 11932 1
+ 51 11948
= 11962 11963
+ 10112 1
= 11965 11421
all 11966
spec 23 51 1534
spec 11967 11920 11968
spec 11964 11935 11969
subst 11940 11942 11923 11961 11970
* 51 11929
* 10605 11929
+ 11972 11973
* 51 11932
* 10583 11932
+ 11975 11976
= 11977 1
+ 11929 11973
+ 11932 11976
= 11980 11962
= 11976 1
+ 10605 11919
+ 10583 1
+ 1 10583
= 11984 11985
spec 15 10605 1534
spec 11986 11919 11987
* 10605 11920
+ 10902 11989
* 10583 51
* 10583 10581
+ 11991 11992
= 11993 1
+ 10605 11989
+ 10583 11992
= 11996 11984
= 11992 1
* 1 11917
* 5 11999
* 5 10585
* 17 12001
= 12002 1
* 64 11917
spec 10911 11917 10912
* 59 11917
* 69 10585
* 1 10585
= 12007 12008
= 70 11920
spec 66 5 1534
spec 12010 1 12011
refl 12006
law 12013
subst 12009 59 64 12012 12014
= 1 12007
* 148 1
* 112 59
= 12017 12018
all 12019
spec 86 5 1534
spec 12020 1 12021
spec 84 11917 12022
subst 12016 12006 12000 12023 12014
subst 12003 12006 12004 12015 12024
subst 12003 12004 11919 12005 12025
* 17 11920
* 5 12027
* 112 10581
* 17 12029
= 12030 70
= 12029 1
* 11920 17
* 10581 1
* 5 423
= 12034 12035
spec 85 17 10449
spec 12036 17 12037
* 70 17
* 148 112
= 12040 11078
= 423 11078
spec 66 17 1534
spec 12042 1 12043
refl 12039
law 12045
subst 12041 70 11920 12044 12046
= 1 12040
spec 10841 1 10842
spec 12019 17 12049
subst 12048 12039 12027 12050 12046
subst 12032 12039 12033 12047 12051
subst 12032 12033 11999 12038 12052
refl 12028
law 12054
subst 12031 12027 11999 12053 12055
* 17 423
= 10929 12057
spec 12020 17 12021
spec 12058 11920 12059
subst 11998 12028 12000 12056 12060
subst 11998 12000 11919 12026 12061
refl 11995
law 12063
subst 11997 11989 11919 12062 12064
+ 1 11992
= 11993 12066
spec 53 10605 1534
refl 11990
law 12069
subst 12067 10902 10605 12068 12070
subst 11994 11995 11983 12065 12071
* 10583 216
+ 11991 10929
= 12073 12074
* 10608 8
* 10608 5
+ 12077 10835
= 12076 12078
all 12079
spec 74 10605 1534
spec 12080 51 12081
spec 12075 11920 12082
subst 11982 11990 11983 12072 12083
subst 11982 11983 11935 11988 12084
refl 11979
law 12086
subst 11981 11973 11935 12085 12087
+ 1 11976
= 11977 12089
= 11975 1
* 51 51
* 51 11920
+ 12092 12093
* 51 10581
+ 12092 12095
= 12096 1
+ 51 12093
+ 51 12095
= 12099 216
spec 56 11920 1534
refl 12098
law 12102
subst 12100 12093 11920 12101 12103
+ 1 12095
= 12096 12105
spec 56 51 1534
refl 12094
law 12108
subst 12106 12092 51 12107 12109
subst 12097 12098 11929 12104 12110
* 51 216
+ 12092 55
= 12112 12113
spec 11390 51 11391
spec 12114 11920 12115
subst 12091 12094 11929 12111 12116
refl 11974
law 12118
subst 12090 11972 11929 12117 12119
subst 11978 11979 11936 12088 12120
* 11931 1
+ 55 10929
= 12122 12123
spec 10116 10605 10117
spec 12124 11929 12125
subst 11934 11974 11936 12121 12126
subst 11934 11936 11923 11971 12127
* 11928 532
* 11931 11911
= 12130 12122
= 11911 1
+ 11920 51
+ 1 10581
= 11948 12134
spec 15 11920 1534
spec 12135 51 12136
s 11920
+ 10581 51
= 1 12139
= 12139 1
+ 11920 0
s 12142
+ 10581 0
s 12144
= 12145 193
add0 11920
law 12147
refl 12143
law 12149
subst 12146 12142 11920 12148 12150
addS 11920 0
law 12152
subst 12141 12143 12138 12151 12153
refl 12133
law 12155
subst 12140 12133 12138 12154 12156
= 11911 193
refl 532
law 12159
subst 12158 70 11920 12044 12160
subst 12132 12138 12133 12157 12161
subst 12132 12133 11929 12137 12162
refl 12129
law 12164
subst 12131 532 11929 12163 12165
* 1 11911
= 11925 12167
= 11924 1
+ 10605 51
spec 11986 51 11987
s 10605
+ 10583 51
= 1 12173
= 12173 1
+ 10605 0
s 12176
+ 10583 0
s 12178
= 12179 193
add0 10605
law 12181
refl 12177
law 12183
subst 12180 12176 10605 12182 12184
addS 10605 0
law 12186
subst 12175 12177 12172 12185 12187
refl 12170
law 12189
subst 12174 12170 12172 12188 12190
= 11924 193
spec 12042 5 12043
refl 537
law 12194
subst 12192 69 10605 12193 12195
subst 12169 12172 12170 12191 12196
subst 12169 12170 11928 12171 12197
refl 538
law 12199
subst 12168 537 11928 12198 12200
subst 11927 12129 11930 12166 12201
subst 11927 11930 11923 12128 12202
subst 11926 538 11923 12203 12200
+ 11922 51
+ 10581 10583
+ 11937 12206
+ 12207 51
= 12208 1
+ 51 11921
+ 11919 12210
+ 11937 216
+ 51 11946
= 12212 12213
* 17 10611
+ 12215 8
+ 12215 1
+ 5 12217
= 12216 12218
all 12219
spec 34 11919 1534
spec 12220 51 12221
spec 12214 11921 12222
+ 11921 51
+ 11919 12224
+ 12206 51
+ 11937 12226
= 12227 11946
= 12226 1
+ 11920 11928
+ 10581 216
= 12231 11963
spec 11955 51 11956
spec 12232 10605 12233
+ 11920 12170
+ 10581 12173
= 12236 11948
refl 12235
law 12238
subst 12237 12170 11928 12171 12239
+ 12206 1
+ 10581 11984
= 12241 12242
+ 10606 5
+ 12244 1
= 12245 11951
all 12246
spec 23 11920 1534
spec 12247 10605 12248
spec 12243 51 12249
subst 12229 12235 12230 12240 12250
subst 12229 12230 12210 12234 12251
refl 12225
law 12253
subst 12228 12224 12210 12252 12254
+ 12207 1
+ 11937 12241
= 12256 12257
+ 12215 5
+ 12259 1
= 12260 12216
all 12261
spec 23 11919 1534
spec 12262 11921 12263
spec 12258 51 12264
subst 12209 12225 12211 12255 12265
subst 12209 12211 11923 12223 12266
s 11922
= 1 12208
+ 11922 0
s 12270
+ 12207 0
s 12272
= 12273 193
add0 11922
law 12275
refl 12271
law 12277
subst 12274 12270 11922 12276 12278
addS 11922 0
law 12280
subst 12209 12271 12268 12279 12281
refl 12205
law 12283
subst 12269 12205 12268 12282 12284
= 11915 193
= 11914 1
* 1 10605
+ 12288 5
+ 1 12289
* 17 12290
* 5 10583
+ 12292 17
+ 5 12293
* 112 12294
= 12295 1
* 17 12289
+ 70 12297
* 112 12293
+ 148 12299
= 12300 1
+ 11920 12297
+ 10581 12299
= 12303 11948
= 12299 1
* 17 12288
+ 12306 69
* 112 12292
+ 12308 479
= 12309 1
+ 11919 69
+ 11937 479
= 12312 11946
refl 12311
law 12314
subst 12313 69 10605 12193 12315
+ 1 479
= 12309 12317
= 12308 1
* 17 10605
* 1 12320
* 5 11278
= 12322 59
= 11278 1
* 10605 17
spec 12058 17 12059
* 69 17
= 11284 11078
refl 12327
law 12329
subst 12328 69 10605 12193 12330
= 1 11284
* 479 1
* 112 70
= 12333 12334
spec 10841 5 10842
spec 12335 17 12336
subst 12332 12327 12320 12337 12330
subst 12324 12327 12325 12331 12338
subst 12324 12325 11918 12326 12339
refl 12321
law 12341
subst 12323 12320 11918 12340 12342
* 11920 10605
spec 12036 10605 12037
* 70 10605
* 148 10583
= 12347 10584
refl 12346
law 12349
subst 12348 70 11920 12044 12350
= 1 12347
spec 12019 10605 12049
subst 12352 12346 12306 12353 12350
subst 12319 12346 12344 12351 12354
subst 12319 12344 12321 12345 12355
subst 12319 12321 11919 12343 12356
refl 12307
law 12358
subst 12318 12306 11919 12357 12359
subst 12310 12311 11935 12316 12360
+ 12292 1
* 112 12362
+ 12308 423
= 12363 12364
spec 10808 12288 10809
spec 12365 5 12366
subst 12305 12307 11935 12361 12367
refl 12302
law 12369
subst 12304 12297 11935 12368 12370
+ 1 12299
= 12300 12372
refl 12298
law 12374
subst 12373 70 11920 12044 12375
subst 12301 12302 11941 12371 12376
spec 10808 1 10809
spec 9960 12289 12378
subst 12296 12298 11941 12377 12379
subst 12296 11941 11922 11958 12380
= 11914 423
= 11913 1
+ 12289 1
+ 12293 5
= 12385 1
+ 12288 13
+ 12292 8
+ 5 12362
= 12388 12389
* 17 10608
+ 12391 8
+ 12391 1
+ 5 12393
= 12392 12394
all 12395
spec 34 12288 1534
spec 12396 1 12397
spec 12390 5 12398
+ 12288 8
+ 12292 18
= 12401 12362
refl 12400
law 12403
subst 12402 8 13 10158 12404
+ 12293 1
+ 12292 25
= 12406 12407
+ 12391 5
+ 12409 1
= 12410 12392
all 12411
spec 23 12288 1534
spec 12412 5 12413
spec 12408 1 12414
subst 12386 12400 12387 12405 12415
subst 12386 12387 12290 12399 12416
= 11913 13
= 11912 1
* 5 11929
* 17 11932
= 12421 1
+ 5 12288
spec 9300 12288 9301
* 5 11920
+ 9944 12425
* 17 10581
+ 9947 12427
= 12428 1
+ 5 12425
+ 17 12427
= 12431 25
= 12427 1
* 64 17
spec 10911 17 10912
* 59 17
* 69 112
= 12437 11078
refl 12436
law 12439
subst 12438 59 64 12012 12440
= 1 12437
spec 84 17 12022
subst 12442 12436 12425 12443 12440
subst 12433 12436 12434 12441 12444
subst 12433 12434 12288 12435 12445
refl 12430
law 12447
subst 12432 12425 12288 12446 12448
+ 1 12427
= 12428 12450
refl 12426
law 12452
subst 12451 9944 5 9970 12453
subst 12429 12430 12423 12449 12454
spec 9977 11920 9978
subst 12422 12426 12423 12455 12456
subst 12422 12423 12289 12424 12457
= 11912 70
refl 533
law 12460
subst 12459 532 11929 12163 12461
subst 12419 12420 12289 12458 12462
refl 534
law 12464
subst 12418 533 12289 12463 12465
subst 12383 12384 12290 12417 12466
refl 535
law 12468
subst 12382 534 12290 12467 12469
subst 12287 12291 11922 12381 12470
refl 536
law 12472
subst 12286 535 11922 12471 12473
subst 11916 12268 12205 12285 12474
subst 11916 12205 11923 12267 12475
subst 11916 11923 538 12204 12476
gen 12477
gen 12478
gen 12479
mp 542 11910 12480
intro 12481
* 4074 5
* 5548 1
s 12484
= 12483 12485
imp 12486 89
all 12487
imp 12488 89
imp 12489 89
all 12490
imp 12491 89
= 58 262
imp 12493 89
all 12494
spec 7999 193 1534
spec 329 1 1534
mp 329 12496 12497
= 113 127
imp 12499 89
all 12500
imp 12501 89
imp 750 186
imp 7826 12503
spec 11564 17 11565
spec 12504 112 12505
+ 193 5
= 12507 17
spec 551 5 1534
+ 6 17
= 12510 1
+ 51 13
+ 168 5
= 1 12513
= 12513 1
+ 51 17
+ 12516 5
= 12517 1
+ 51 18
= 12519 216
refl 11421
law 12521
subst 12520 8 13 10158 12522
+ 12516 1
+ 51 25
= 12524 12525
spec 11967 5 11968
spec 12526 1 12527
subst 12518 11421 12512 12523 12528
= 12513 13
= 168 1
spec 9300 51 9301
= 1 1591
= 1591 1
+ 17 0
s 12535
= 12536 193
add0 5
law 12538
refl 1554
law 12540
subst 12537 1553 5 12539 12541
addS 5 0
law 12543
subst 12534 1554 6 12542 12544
refl 1511
law 12546
subst 12533 1511 6 12545 12547
subst 12531 1511 10112 12532 12548
refl 7
law 12550
subst 12530 6 10112 12549 12551
subst 12515 11965 12512 12529 12552
subst 12514 7 12512 12553 12551
+ 216 5
spec 11967 1 11968
spec 11966 5 12556
= 12510 42
refl 12507
law 12559
subst 12558 193 216 1565 12560
subst 12511 12555 12512 12557 12561
subst 12511 12512 7 12554 12562
subst 12511 7 17 1534 12563
mp 12508 12509 12564
intro 12565
mp 553 12506 12566
mp 12502 12567 1534
mp 1758 12498 12568
* 4157 5
s 11833
= 12570 12571
imp 12572 89
all 12573
imp 12574 89
imp 12575 89
all 12576
imp 12577 89
* 4074 1
* 4073 4073
* 4073 12580
s 12581
= 12579 12582
imp 12583 89
all 12584
= 216 4073
imp 12586 89
all 12587
imp 12588 89
spec 477 510 1534
= 216 683
imp 12591 89
all 12592
imp 12593 89
imp 414 12594
imp 9475 12595
spec 421 168 1534
spec 12596 262 12597
mp 1796 12598 9506
mp 8046 12599 1534
mp 12589 12590 12600
* 4212 5
s 11818
= 12602 12603
imp 12604 89
all 12605
imp 12606 89
imp 12607 89
all 12608
imp 12609 89
* 676 17
* 676 4156
* 12611 12612
+ 12613 5
* 4157 12614
= 12615 12571
imp 12616 89
all 12617
imp 12618 89
* 249 4073
* 2255 12620
+ 12621 1
spec 12608 12622 1534
* 4074 12622
* 5548 12621
s 12625
= 12624 12626
spec 12617 12621 1534
= 12615 1
* 4074 12621
+ 12630 12579
* 4157 12613
+ 12632 12570
= 12633 1
+ 12630 12582
* 4156 4156
* 4156 12636
s 12637
+ 12632 12638
= 12639 1
* 628 12621
s 12641
+ 12630 12642
* 6144 12613
s 12644
+ 12632 12645
= 12646 1
+ 4074 628
* 12648 12621
s 12649
+ 4157 6144
* 12651 12613
s 12652
* 1 12613
s 12654
= 12653 12655
= 1 5600
= 5600 1
+ 249 168
* 12659 627
s 12660
+ 676 249
* 12662 634
s 12663
= 12664 1
+ 4073 628
s 12666
= 1 12651
+ 4157 1
+ 4156 1
s 12670
= 12669 12671
spec 11 4073 1534
spec 12672 628 12673
refl 12648
law 12675
subst 12668 12648 12667 12674 12676
= 12664 193
* 12662 1
+ 686 358
= 12679 12680
+ 678 5
* 12682 1
+ 8745 59
= 12683 12684
all 12685
spec 80 249 1534
spec 12686 168 12687
spec 12681 627 12688
refl 12661
law 12690
subst 12678 12660 12666 12689 12691
subst 12665 12667 12648 12677 12692
* 1 634
s 12694
= 5600 12695
+ 249 17
s 12697
= 1 12662
addS 249 17
law 12700
refl 12659
law 12702
subst 12699 12659 12698 12701 12703
+ 676 112
= 1 12705
refl 12697
law 12707
subst 12706 12697 127 1534 12708
subst 2315 127 12697 12709 2317
subst 10124 12698 12659 12704 12710
refl 5548
law 12712
subst 12696 676 12659 12711 12713
subst 12658 12661 12648 12693 12714
subst 12657 5548 12648 12715 12713
refl 12650
law 12717
subst 12656 12648 5548 12716 12718
+ 12630 12641
s 12720
+ 12632 12644
s 12722
= 12723 193
= 1 12652
* 12651 1
* 4157 1
* 6144 1
+ 12727 12728
= 12726 12729
+ 4212 5
* 12731 1
* 4212 1
+ 12733 59
= 12732 12734
all 12735
spec 80 4074 1534
spec 12736 628 12737
spec 12730 12621 12738
refl 12649
law 12740
subst 12725 12649 12720 12739 12741
refl 12721
law 12743
subst 12724 12720 12649 12742 12744
addS 12630 12641
law 12746
subst 12647 12721 12650 12745 12747
subst 12647 12650 12626 12719 12748
+ 12632 193
= 12639 12750
= 1 12644
= 12644 1
* 168 2255
* 627 12620
* 12754 12755
* 634 12612
* 1 12757
= 12758 12637
* 249 12611
= 1 12760
= 12760 1
* 168 5
* 249 12763
* 249 17
* 676 12765
= 12766 686
refl 12764
law 12768
subst 12767 12763 627 1534 12769
+ 12292 10581
+ 10605 12771
+ 5 12772
= 1 12766
= 12766 1
+ 5 10605
* 1897 12776
* 10093 10588
= 12778 1
+ 12776 12771
+ 10588 1
+ 17 11984
= 12781 12782
spec 9851 10605 9852
spec 12783 12771 12784
* 51 12776
* 112 12776
+ 12786 12787
* 51 10588
* 127 10588
+ 12789 12790
= 12791 1
+ 12776 12787
+ 10588 12790
= 12794 12781
= 12790 1
+ 10581 12292
+ 1 10606
= 11952 12798
spec 15 10581 1534
spec 12799 12292 12800
* 112 10605
+ 148 12802
* 127 10583
+ 146 12804
= 12805 1
+ 10581 12802
+ 10606 12804
= 12808 11952
= 12804 1
* 5 479
* 17 10576
= 12812 70
refl 12811
law 12814
subst 12813 479 10583 10983 12815
* 10581 17
* 10606 1
* 17 10452
= 12818 12819
spec 12020 112 12021
spec 12820 17 12821
* 148 17
* 146 112
= 12824 11078
refl 12823
law 12826
subst 12825 148 10581 11319 12827
= 1 12824
* 146 1
* 127 70
= 12830 12831
spec 11294 5 11295
spec 12832 17 12833
subst 12829 12823 12802 12834 12827
subst 12810 12823 12817 12828 12835
subst 12810 12817 12811 12822 12836
subst 12810 12811 12292 12816 12837
refl 12807
law 12839
subst 12809 12802 12292 12838 12840
+ 1 12804
= 12805 12842
refl 12803
law 12844
subst 12843 148 10581 11319 12845
subst 12806 12807 12797 12841 12846
* 127 25
+ 146 10452
= 12848 12849
* 262 8
+ 10454 10109
= 12851 12852
all 12853
spec 74 112 1534
spec 12854 5 12855
spec 12850 10605 12856
subst 12796 12803 12797 12847 12857
subst 12796 12797 12771 12801 12858
refl 12793
law 12860
subst 12795 12787 12771 12859 12861
+ 1 12790
= 12791 12863
= 12789 1
* 51 10605
+ 217 12866
+ 4842 11365
= 12868 1
+ 5 12866
+ 17 11365
= 12871 25
spec 56 10605 1534
refl 12870
law 12874
subst 12872 12866 10605 12873 12875
+ 1 11365
= 12868 12877
refl 12867
law 12879
subst 12878 217 5 11379 12880
subst 12869 12870 12776 12876 12881
spec 11386 10605 11392
subst 12865 12867 12776 12882 12883
refl 12788
law 12885
subst 12864 12786 12776 12884 12886
subst 12792 12793 12780 12862 12887
spec 11487 12776 11488
subst 12779 12788 12780 12888 12889
subst 12779 12780 12773 12785 12890
* 1897 12763
* 10093 12765
= 12893 11485
= 12765 1
* 12516 5
* 1897 17
= 12897 1
+ 217 69
+ 4842 479
= 12900 1
+ 5 69
+ 17 479
= 12903 25
refl 12902
law 12905
subst 12904 69 10605 12193 12906
= 12900 12317
refl 12899
law 12909
subst 12908 217 5 11379 12910
subst 12901 12902 12776 12907 12911
= 11466 11469
spec 10116 17 10117
spec 12913 5 12914
subst 12898 12899 12776 12912 12915
= 12765 11920
= 249 1
spec 7648 51 7649
= 1 1900
= 1900 1
= 1909 193
add0 17
law 12923
refl 12536
law 12925
subst 12922 12535 17 12924 12926
addS 17 0
law 12928
subst 12921 12536 168 12927 12929
refl 1591
law 12931
subst 12920 1591 168 12930 12932
subst 12918 1591 12516 12919 12933
refl 12763
law 12935
subst 12917 168 12516 12934 12936
subst 12895 12896 12776 12916 12937
refl 12892
law 12939
subst 12894 12763 12776 12938 12940
* 1 12765
= 12766 12942
subst 12943 249 1897 1932 12769
subst 12775 12892 12777 12941 12944
subst 12775 12777 12773 12891 12945
subst 12774 12764 12773 12946 12769
+ 5 10581
* 12516 12948
+ 17 10606
* 1897 12950
= 12951 1
+ 10605 12292
+ 12948 12953
+ 10583 12391
+ 12950 12955
= 12956 1
+ 10581 12953
+ 5 12958
+ 10606 12955
+ 17 12960
= 12961 25
= 12960 1
+ 10605 12797
+ 10606 12391
+ 10583 12965
= 12966 11984
refl 12964
law 12968
subst 12967 12797 12771 12801 12969
+ 10606 11984
+ 10583 11952
= 12971 12972
+ 10721 8
+ 10721 1
+ 5 12975
= 12974 12976
all 12977
spec 34 10581 1534
spec 12978 10605 12979
spec 12973 12292 12980
subst 12963 12964 12772 12970 12981
refl 12959
law 12983
subst 12962 12958 12772 12982 12984
+ 12950 1
+ 17 11952
= 12986 12987
spec 9851 10581 9852
spec 12988 12953 12989
subst 12957 12959 12773 12985 12990
* 51 12948
* 17 12948
+ 12992 12993
* 51 12950
* 112 12950
+ 12995 12996
= 12997 1
+ 12948 12993
+ 12950 12996
= 13000 12986
= 12996 1
+ 69 12427
* 112 10606
+ 479 13004
= 13005 1
+ 10605 12427
+ 10583 13004
= 13008 11984
= 13004 1
* 10605 112
spec 12058 112 12059
* 479 127
= 13013 10444
refl 12437
law 13015
subst 13014 69 10605 12193 13016
= 1 13013
spec 12335 112 12336
subst 13018 12437 12427 13019 13016
subst 13010 12437 13011 13017 13020
subst 13010 13011 12292 13012 13021
refl 13007
law 13023
subst 13009 12427 12292 13022 13024
+ 1 13004
= 13005 13026
refl 13003
law 13028
subst 13027 69 10605 12193 13029
subst 13006 13007 12953 13025 13030
* 112 25
+ 479 423
= 13032 13033
spec 10808 5 10809
spec 13034 10581 13035
subst 13002 13003 12953 13031 13036
refl 12999
law 13038
subst 13001 12993 12953 13037 13039
+ 1 12996
= 12997 13041
= 12995 1
+ 217 12095
* 51 10606
+ 4842 13045
= 13046 1
+ 5 12095
+ 17 13045
= 13049 25
spec 56 10581 1534
refl 13048
law 13052
subst 13050 12095 10581 13051 13053
+ 1 13045
= 13046 13055
refl 13044
law 13057
subst 13056 217 5 11379 13058
subst 13047 13048 12948 13054 13059
spec 11386 10581 11392
subst 13043 13044 12948 13060 13061
refl 12994
law 13063
subst 13042 12992 12948 13062 13064
subst 12998 12999 12954 13040 13065
spec 12913 12948 12914
subst 12952 12994 12954 13066 13067
subst 12952 12954 12773 12991 13068
* 12516 2255
* 1897 12611
= 13071 11466
= 12611 1
* 1897 5
* 10093 17
= 13075 1
+ 217 148
+ 4842 146
= 13078 1
+ 5 148
+ 17 146
= 13081 25
refl 13080
law 13083
subst 13082 148 10581 11319 13084
+ 1 146
= 13078 13086
refl 13077
law 13088
subst 13087 217 5 11379 13089
subst 13079 13080 12948 13085 13090
spec 11487 5 11488
subst 13076 13077 12948 13091 13092
= 12611 11920
refl 2255
law 13095
subst 13094 249 1897 1932 13096
subst 13073 13074 12948 13093 13097
refl 13070
law 13099
subst 13072 2255 12948 13098 13100
* 1 12611
= 12760 13102
refl 12754
law 13104
subst 13103 168 12516 12934 13105
subst 12762 13070 12949 13101 13106
subst 12762 12949 12773 13069 13107
subst 12762 12773 12764 12947 13108
subst 12762 12764 4073 12770 13109
subst 12761 12754 4073 13110 13105
* 4156 1
= 13112 12637
= 1 12757
= 12757 1
* 627 249
* 13116 4073
* 634 676
* 13118 4156
* 1 4156
= 13119 13120
* 634 1
= 13122 12694
spec 66 627 1534
spec 13123 249 13124
refl 13117
law 13126
subst 13121 13116 4073 13125 13127
= 1 13119
* 13118 1
* 634 686
= 13130 13131
* 805 5
* 13133 1
* 805 59
= 13134 13135
all 13136
spec 86 627 1534
spec 13137 249 13138
spec 13132 4073 13139
subst 13129 13117 12755 13140 13127
subst 13115 13117 12580 13128 13141
refl 12755
law 13143
subst 13114 12755 12580 13142 13144
refl 12581
law 13146
subst 13113 12580 12755 13145 13147
subst 12759 4073 12754 13111 13148
* 12611 1
* 6144 13150
* 12760 13122
= 13151 13152
* 6163 59
* 805 1
* 683 13155
= 13154 13156
all 13157
* 3852 59
* 921 70
= 13159 13160
all 13161
all 13162
spec 485 168 1534
spec 13163 627 13164
spec 13158 2255 13165
spec 13153 12620 13166
subst 12753 12756 12581 13149 13167
refl 12641
law 13169
subst 12752 12641 12581 13168 13170
refl 12635
law 13172
subst 12751 12581 12641 13171 13173
subst 12640 12643 12626 12749 13174
+ 12632 1
= 12633 13176
refl 12631
law 13178
subst 13177 12579 12582 1534 13179
subst 12634 12635 12626 13175 13180
+ 12613 1
* 4157 13182
+ 12632 12727
= 13183 13184
* 4212 8
+ 12602 12733
= 13186 13187
all 13188
spec 74 4074 1534
spec 13189 12621 13190
spec 13185 1 13191
subst 12629 12631 12626 13181 13192
mp 12627 12628 13193
intro 13194
mp 12619 12623 13195
intro 13196
mp 12610 1534 13197
intro 13198
gen 13199
mp 12585 12601 13200
intro 13201
dne 13202
mp 12578 1534 13203
intro 13204
gen 13205
mp 12495 12569 13206
intro 13207
dne 13208
mp 12492 1534 13209
intro 13210
gen 13211
mp 508 1534 13212
intro 13213
dne 13214
intro 13215
intro 13216
intro 13217
intro 13218
gen 13219
gen 13220
gen 13221
gen 13222
mp 531 12482 13223
intro 13224
* 10576 69
= 13226 1
* 112 83
* 112 69
* 127 13229
= 13230 1
* 112 10910
* 146 148
= 1 13233
spec 12832 70 12833
refl 481
law 13236
subst 13234 481 13232 13235 13237
= 13230 10452
= 13229 1
* 17 148
= 1 13241
= 13241 1
= 13241 70
refl 10910
law 13245
subst 13244 70 11920 12044 13246
subst 13243 12425 12288 12446 13247
subst 13242 10910 12288 13248 13246
* 17 64
= 12802 1
* 1 69
= 12811 59
refl 13252
law 13254
subst 13253 69 10605 12193 13255
* 11920 5
spec 12036 5 12037
* 70 5
= 12823 11920
refl 13259
law 13261
subst 13260 70 11920 12044 13262
= 1 12823
spec 12019 5 12049
subst 13264 13259 13250 13265 13262
subst 13251 13259 13257 13263 13266
subst 13251 13257 13252 13258 13267
subst 13251 13252 12288 13256 13268
= 13229 423
refl 83
law 13271
subst 13270 59 64 12012 13272
subst 13240 13250 12288 13269 13273
subst 13240 12288 10910 13249 13274
refl 13228
law 13276
subst 13239 83 10910 13275 13277
subst 13231 13232 481 13238 13278
spec 11293 59 11296
subst 13227 13228 481 13279 13280
gen 13281
gen 13282
gen 13283
gen 13284
mp 486 13225 13285
intro 13286
spec 468 1 1534
mp 414 13288 1534
* 168 1
* 17 11917
s 13291
= 13290 13292
imp 13293 89
all 13294
imp 13295 89
s 59
* 6 13297
= 13298 472
spec 13294 13297 1534
s 64
* 193 13301
* 1 1
* 1 13303
s 13304
= 13302 13305
subst 2536 5 193 1534 2568
* 6 5
s 13308
* 2314 13309
= 13310 1
+ 13303 13304
+ 13303 13312
+ 13303 13313
+ 1 13314
+ 1 13315
+ 1 13316
+ 51 13317
+ 51 13318
* 193 193
* 193 13320
s 13321
* 6 6
* 6 13323
s 13324
= 1 13325
= 13325 1
+ 13318 51
+ 470 471
+ 470 13329
+ 470 13330
+ 5 13331
+ 5 13332
+ 5 13333
+ 51 13334
+ 13335 51
= 13336 1
+ 13317 51
+ 51 13338
+ 13334 51
+ 51 13340
= 13341 216
= 13340 1
+ 51 13316
+ 1 13344
spec 11422 13316 11424
+ 13316 51
+ 1 13347
+ 13333 51
+ 5 13349
= 13350 8
= 13349 1
+ 51 13315
+ 1 13353
spec 11422 13315 11424
+ 13315 51
+ 1 13356
+ 13332 51
+ 5 13358
= 13359 8
= 13358 1
+ 51 13314
+ 1 13362
spec 11422 13314 11424
+ 13314 51
+ 1 13365
+ 13331 51
+ 5 13367
= 13368 8
= 13367 1
+ 51 13313
+ 13303 13371
+ 470 216
+ 470 1
+ 51 13374
= 13373 13375
+ 11917 8
+ 11917 1
+ 5 13378
= 13377 13379
all 13380
spec 34 13303 1534
spec 13381 51 13382
spec 13376 13313 13383
+ 13313 51
+ 13303 13385
+ 13330 51
+ 470 13387
= 13388 13374
= 13387 1
+ 51 13312
+ 13303 13391
spec 13376 13312 13383
+ 13312 51
+ 13303 13394
+ 13329 51
+ 470 13396
= 13397 13374
= 13396 1
+ 51 13304
+ 13303 13400
spec 13376 13304 13383
+ 13304 51
+ 13303 13403
+ 471 51
+ 470 13405
= 13406 13374
+ 471 1
+ 1 471
= 13408 13409
spec 15 13304 1534
spec 13410 51 13411
refl 13404
law 13413
subst 13407 13403 13400 13412 13414
+ 13329 1
+ 470 13408
= 13416 13417
+ 11917 5
+ 13419 1
= 13420 13377
all 13421
spec 23 13303 1534
spec 13422 13304 13423
spec 13418 51 13424
subst 13399 13404 13401 13415 13425
subst 13399 13401 13391 13402 13426
refl 13395
law 13428
subst 13398 13394 13391 13427 13429
+ 13330 1
+ 470 13416
= 13431 13432
spec 13422 13312 13423
spec 13433 51 13434
subst 13390 13395 13392 13430 13435
subst 13390 13392 13371 13393 13436
refl 13386
law 13438
subst 13389 13385 13371 13437 13439
+ 13331 1
+ 470 13431
= 13441 13442
spec 13422 13313 13423
spec 13443 51 13444
subst 13370 13386 13372 13440 13445
subst 13370 13372 13362 13384 13446
refl 13366
law 13448
subst 13369 13365 13362 13447 13449
+ 13332 1
+ 5 13441
= 13451 13452
spec 22 13314 9894
spec 13453 51 13454
subst 13361 13366 13363 13450 13455
subst 13361 13363 13353 13364 13456
refl 13357
law 13458
subst 13360 13356 13353 13457 13459
+ 13333 1
+ 5 13451
= 13461 13462
spec 22 13315 9894
spec 13463 51 13464
subst 13352 13357 13354 13460 13465
subst 13352 13354 13344 13355 13466
refl 13348
law 13468
subst 13351 13347 13344 13467 13469
+ 13334 1
+ 5 13461
= 13471 13472
spec 22 13316 9894
spec 13473 51 13474
subst 13343 13348 13345 13470 13475
subst 13343 13345 13318 13346 13476
refl 13339
law 13478
subst 13342 13338 13318 13477 13479
+ 13335 1
+ 51 13471
= 13481 13482
spec 11967 13317 11968
spec 13483 51 13484
subst 13337 13339 13319 13480 13485
s 13318
= 1 13336
+ 13318 0
s 13489
+ 13335 0
s 13491
= 13492 193
add0 13318
law 13494
refl 13490
law 13496
subst 13493 13489 13318 13495 13497
addS 13318 0
law 13499
subst 13337 13490 13487 13498 13500
refl 13328
law 13502
subst 13488 13328 13487 13501 13503
= 13325 193
= 13324 1
+ 1 13303
+ 1 13507
+ 51 13508
* 216 13509
+ 5 470
+ 5 13511
+ 51 13512
* 10112 13513
= 13514 1
+ 1 13313
+ 13509 13516
+ 5 13330
+ 13513 13518
= 13519 1
+ 13508 13516
+ 51 13521
+ 13512 13518
+ 51 13523
= 13524 216
= 13523 1
+ 13507 13516
+ 1 13527
+ 13511 13518
+ 5 13529
= 13530 8
= 13529 1
+ 13303 13516
+ 1 13533
+ 470 13518
+ 5 13535
= 13536 8
+ 470 8
+ 5 13374
= 13538 13539
spec 13381 1 13382
spec 13540 13313 13541
refl 13534
law 13543
subst 13537 13533 13315 13542 13544
+ 13511 1
= 13546 13539
spec 22 13303 9894
spec 13547 13516 13548
subst 13532 13534 13316 13545 13549
refl 13528
law 13551
subst 13531 13527 13316 13550 13552
+ 13512 1
+ 5 13546
= 13554 13555
spec 22 13507 9894
spec 13556 13516 13557
subst 13526 13528 13317 13553 13558
refl 13522
law 13560
subst 13525 13521 13317 13559 13561
+ 13513 1
+ 51 13554
= 13563 13564
spec 11967 13508 11968
spec 13565 13516 13566
subst 13520 13522 13318 13562 13567
* 51 13509
* 1 13509
+ 13569 13570
* 51 13513
* 5 13513
+ 13572 13573
= 13574 1
+ 13509 13570
+ 13513 13573
= 13577 13563
= 13573 1
* 1 13508
+ 52 13580
* 5 13512
+ 9944 13582
= 13583 1
+ 1 13580
+ 5 13582
= 13586 8
= 13582 1
* 1 13507
+ 13303 13589
* 5 13511
+ 470 13591
= 13592 13374
* 5 8
+ 470 59
= 13594 13595
spec 73 1 9998
spec 13596 13303 13597
refl 13590
law 13599
subst 13593 13589 13312 13598 13600
spec 13596 13507 13597
subst 13588 13590 13313 13601 13602
refl 13585
law 13604
subst 13587 13580 13313 13603 13605
+ 1 13582
= 13583 13607
refl 13581
law 13609
subst 13608 52 1 10006 13610
subst 13584 13585 13516 13606 13611
spec 10013 13508 10014
subst 13579 13581 13516 13612 13613
refl 13576
law 13615
subst 13578 13570 13516 13614 13616
+ 1 13573
= 13574 13618
= 13572 1
* 51 13508
+ 12092 13621
* 51 13512
+ 12092 13623
= 13624 1
+ 51 13621
+ 51 13623
= 13627 216
= 13623 1
* 51 13507
+ 55 13630
* 51 13511
+ 217 13632
= 13633 1
+ 1 13630
+ 5 13632
= 13636 8
= 13632 1
* 51 13303
+ 55 13639
* 51 470
+ 217 13641
= 13642 1
+ 1 13639
+ 5 13641
= 13645 8
spec 56 13303 1534
refl 13644
law 13648
subst 13646 13639 13303 13647 13649
+ 1 13641
= 13642 13651
refl 13640
law 13653
subst 13652 55 1 10511 13654
subst 13643 13644 13507 13650 13655
spec 11390 1 11391
spec 11389 13303 13657
subst 13638 13640 13507 13656 13658
refl 13635
law 13660
subst 13637 13630 13507 13659 13661
+ 1 13632
= 13633 13663
refl 13631
law 13665
subst 13664 55 1 10511 13666
subst 13634 13635 13508 13662 13667
spec 11389 13507 13657
subst 13629 13631 13508 13668 13669
refl 13626
law 13671
subst 13628 13621 13508 13670 13672
+ 1 13623
= 13624 13674
refl 13622
law 13676
subst 13675 12092 51 12107 13677
subst 13625 13626 13509 13673 13678
spec 12114 13508 12115
subst 13620 13622 13509 13679 13680
refl 13571
law 13682
subst 13619 13569 13509 13681 13683
subst 13575 13576 13517 13617 13684
spec 10116 1 10117
spec 10115 13509 13686
subst 13515 13571 13517 13685 13687
subst 13515 13517 13318 13568 13688
* 216 13320
* 10112 13323
= 13691 10113
= 13323 1
* 216 216
* 10112 10112
= 13695 1
+ 216 13507
spec 11966 13507 12556
* 1 216
+ 12112 13699
* 51 10112
* 5 10112
+ 13701 13702
= 13703 1
+ 216 13699
+ 10112 13702
= 13706 11965
= 13702 1
+ 52 13303
+ 9944 470
+ 1 470
= 13710 13711
refl 13709
law 13713
subst 13712 52 1 10006 13714
spec 10013 1 10014
subst 13708 13709 13507 13715 13716
refl 13705
law 13718
subst 13707 13699 13507 13717 13719
+ 1 13702
= 13703 13721
= 13701 1
+ 12092 217
= 13724 1
+ 51 55
+ 51 217
= 13727 216
refl 13726
law 13729
subst 13728 55 1 10511 13730
+ 1 217
= 13724 13732
refl 12113
law 13734
subst 13733 12092 51 12107 13735
subst 13725 13726 216 13731 13736
spec 12114 1 12115
subst 13723 12113 216 13737 13738
refl 13700
law 13740
subst 13722 12112 216 13739 13741
subst 13704 13705 13697 13720 13742
spec 10115 216 13686
subst 13696 13700 13697 13743 13744
subst 13696 13697 13509 13698 13745
* 216 193
* 10112 6
= 13748 10113
refl 13747
law 13750
subst 13749 193 216 1565 13751
* 1 6
= 13323 13753
refl 13320
law 13755
subst 13754 193 216 1565 13756
subst 13693 13747 13694 13752 13757
subst 13693 13694 13509 13746 13758
refl 13690
law 13760
subst 13692 13320 13509 13759 13761
* 1 13323
= 13324 13763
refl 13321
law 13765
subst 13764 193 216 1565 13766
subst 13506 13690 13510 13762 13767
subst 13506 13510 13318 13689 13768
refl 13322
law 13770
subst 13505 13321 13318 13769 13771
subst 13327 13487 13328 13504 13772
subst 13327 13328 13319 13486 13773
subst 13326 13322 13319 13774 13771
+ 51 216
+ 51 13507
* 13776 13777
+ 51 10112
+ 51 13511
* 13779 13780
= 13781 1
+ 1 13516
+ 51 13783
+ 13777 13784
+ 5 13518
+ 51 13786
+ 13780 13787
= 13788 1
+ 13507 13784
+ 51 13790
+ 13511 13787
+ 51 13792
= 13793 216
= 13792 1
+ 13303 13784
+ 1 13796
+ 470 13787
+ 5 13798
= 13799 8
= 13798 1
+ 13303 13783
+ 51 13802
+ 470 13786
+ 51 13804
= 13805 216
= 13804 1
spec 13540 13516 13541
subst 13807 13534 13316 13545 13808
refl 13803
law 13810
subst 13806 13802 13316 13809 13811
spec 13376 13783 13383
subst 13801 13803 13344 13812 13813
refl 13797
law 13815
subst 13800 13796 13344 13814 13816
spec 13547 13784 13548
subst 13795 13797 13345 13817 13818
subst 13795 13345 13318 13346 13819
refl 13791
law 13821
subst 13794 13790 13318 13820 13822
+ 13780 1
+ 51 13546
= 13824 13825
spec 11967 13507 11968
spec 13826 13784 13827
subst 13789 13791 13319 13823 13828
* 51 13777
* 216 13777
+ 13830 13831
* 51 13780
* 10112 13780
+ 13833 13834
= 13835 1
+ 13777 13831
+ 13780 13834
= 13838 13824
= 13834 1
+ 1 13312
+ 13777 13841
+ 5 13329
+ 13780 13843
= 13844 1
+ 13507 13841
+ 51 13846
+ 13511 13843
+ 51 13848
= 13849 216
= 13848 1
+ 13303 13841
+ 1 13852
+ 470 13843
+ 5 13854
= 13855 8
spec 13540 13312 13541
refl 13853
law 13858
subst 13856 13852 13516 13857 13859
spec 13547 13841 13548
subst 13851 13853 13783 13860 13861
refl 13847
law 13863
subst 13850 13846 13783 13862 13864
spec 13826 13841 13827
subst 13845 13847 13784 13865 13866
* 1 13777
+ 13830 13868
* 5 13780
+ 13833 13870
= 13871 1
+ 13777 13868
+ 13780 13870
= 13874 13824
= 13870 1
+ 52 13589
+ 9944 13591
= 13878 1
+ 1 13589
+ 5 13591
= 13881 8
refl 13880
law 13883
subst 13882 13589 13312 13598 13884
+ 1 13591
= 13878 13886
refl 13877
law 13888
subst 13887 52 1 10006 13889
subst 13879 13880 13841 13885 13890
spec 10013 13507 10014
subst 13876 13877 13841 13891 13892
refl 13873
law 13894
subst 13875 13868 13841 13893 13895
+ 1 13870
= 13871 13897
= 13833 1
+ 12092 13630
+ 12092 13632
= 13901 1
+ 51 13630
+ 51 13632
= 13904 216
refl 13903
law 13906
subst 13905 13630 13507 13659 13907
= 13901 13663
refl 13900
law 13910
subst 13909 12092 51 12107 13911
subst 13902 13903 13777 13908 13912
spec 12114 13507 12115
subst 13899 13900 13777 13913 13914
refl 13869
law 13916
subst 13898 13830 13777 13915 13917
subst 13872 13873 13842 13896 13918
spec 10115 13777 13686
subst 13840 13869 13842 13919 13920
subst 13840 13842 13784 13867 13921
refl 13837
law 13923
subst 13839 13831 13784 13922 13924
+ 1 13834
= 13835 13926
refl 13832
law 13928
subst 13927 13830 13777 13915 13929
subst 13836 13837 13785 13925 13930
* 13779 1
+ 55 10113
= 13932 13933
spec 10116 216 10117
spec 13934 13777 13935
subst 13782 13832 13785 13931 13936
subst 13782 13785 13319 13829 13937
* 193 1
s 13939
* 13776 13940
* 13779 13309
= 13942 13932
= 13309 1
+ 13507 51
+ 13511 51
= 13946 1
+ 51 13303
+ 1 13948
spec 11422 13303 11424
+ 13303 51
+ 1 13951
+ 470 51
+ 5 13953
= 13954 8
= 13374 13711
spec 15 13303 1534
spec 13956 51 13957
refl 13952
law 13959
subst 13955 13951 13948 13958 13960
spec 13547 51 13548
subst 13947 13952 13949 13961 13962
subst 13947 13949 13777 13950 13963
s 13507
= 1 13946
+ 13507 0
s 13967
+ 13511 0
s 13969
= 13970 193
add0 13507
law 13972
refl 13968
law 13974
subst 13971 13967 13507 13973 13975
addS 13507 0
law 13977
subst 13947 13968 13965 13976 13978
refl 13945
law 13980
subst 13966 13945 13965 13979 13981
= 13309 193
= 13308 1
* 216 1
* 10112 5
= 13986 1
+ 55 13303
+ 217 470
= 13989 13711
refl 13988
law 13991
subst 13990 55 1 10511 13992
spec 10115 1 13686
subst 13987 13988 13507 13993 13994
= 13308 64
refl 13939
law 13997
subst 13996 193 216 1565 13998
subst 13984 13985 13507 13995 13999
refl 13940
law 14001
subst 13983 13939 13507 14000 14002
subst 13944 13965 13945 13982 14003
subst 13944 13945 13777 13964 14004
refl 13941
law 14006
subst 13943 13940 13777 14005 14007
* 1 13309
= 13310 14009
s 193
= 2314 1
+ 216 51
+ 10112 51
= 14014 1
+ 51 1533
+ 51 1511
= 14017 216
refl 14016
law 14019
subst 14018 1533 216 1546 14020
spec 11966 51 12556
subst 14015 14016 13776 14021 14022
s 216
= 1 14014
+ 216 0
s 14026
+ 10112 0
s 14028
= 14029 193
add0 216
law 14031
refl 14027
law 14033
subst 14030 14026 216 14032 14034
addS 216 0
law 14036
subst 14015 14027 14024 14035 14037
refl 14013
law 14039
subst 14025 14013 14024 14038 14040
= 2314 193
refl 14011
law 14043
subst 14042 193 216 1565 14044
subst 14012 14024 14013 14041 14045
subst 14012 14013 13776 14023 14046
* 14011 13940
refl 14048
law 14049
subst 14010 14011 13776 14047 14050
subst 13311 13941 13778 14008 14051
subst 13311 13778 13319 13938 14052
subst 13311 13319 13322 13775 14053
subst 13306 193 5 13307 14054
mp 13299 13300 14055
intro 14056
mp 13296 1534 14057
intro 14058
gen 14059
mp 196 13289 14060
intro 14061
dne 14062
intro 14063
gen 14064
mp 478 13287 14065
intro 14066
spec 198 1 1534
= 0 1
imp 14069 89
imp 414 14070
spec 189 0 1534
spec 14071 1 14072
mp 414 14073 1534
subst 2440 1 0 1534 2444
mp 14069 14074 14075
intro 14076
mp 192 14068 14077
intro 14078
gen 14079
mp 469 14067 14080
intro 14081
= 8 249
imp 14083 89
all 14084
imp 14085 89
imp 14086 453
imp 414 14087
all 14088
imp 14089 457
imp 14090 89
imp 14091 89
imp 414 14092
imp 14093 89
imp 14094 89
all 14095
imp 14096 89
imp 465 14097
all 14098
= 8 0
imp 14100 89
all 14101
imp 14102 89
imp 14103 453
imp 414 14104
all 14105
imp 14106 200
imp 14107 89
imp 14108 89
imp 414 14109
imp 14110 89
imp 14111 89
all 14112
imp 14113 89
ind 465
= 59 168
imp 14116 89
all 14117
imp 14118 89
imp 14103 14119
imp 414 14120
all 14121
imp 102 89
imp 14122 14123
imp 14124 89
imp 14125 89
imp 329 14126
imp 14127 89
spec 14112 193 1534
mp 329 1534 12497
= 216 0
imp 14131 89
all 14132
imp 14133 89
spec 181 0 1534
spec 1833 0 2454
mp 414 14136 1534
mp 14103 14137 1534
mp 14134 14135 14138
intro 14139
dne 14140
intro 14141
intro 14142
gen 14143
mp 14122 1534 14144
mp 102 14145 8536
intro 14146
mp 14125 14130 14147
intro 14148
mp 14128 14129 14149
intro 14150
mp 14114 14115 14151
= 8 676
imp 14153 89
all 14154
imp 14155 89
imp 14156 453
imp 414 14157
all 14158
imp 14159 1754
imp 14160 89
imp 14161 89
imp 414 14162
imp 14163 89
imp 14164 89
all 14165
imp 14166 89
* 5 168
= 216 14168
imp 14169 89
all 14170
imp 14171 89
* 17 249
= 59 14173
imp 14174 89
all 14175
imp 14176 89
imp 14086 14177
imp 414 14178
all 14179
= 113 14168
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
imp 14180 14185
imp 14186 89
imp 14187 89
imp 14172 14188
imp 14189 89
spec 14165 13753 1534
spec 421 1 1534
spec 420 6 14192
mp 414 14193 1534
mp 1792 14194 1801
mp 14172 1534 14195
= 1 168
imp 14197 89
= 70 112
imp 14199 89
all 14200
imp 14201 89
= 70 148
imp 14203 89
all 14204
imp 14205 89
imp 14202 14206
spec 434 1 1534
spec 433 5 14208
spec 14207 168 14209
imp 494 546
imp 414 14211
spec 14212 1 1534
mp 414 14213 1534
spec 436 17 11799
spec 209 168 9274
mp 14086 14216 1534
mp 14198 14217 1534
mp 357 14215 14218
mp 449 14214 14219
mp 453 14210 14220
mp 14177 1534 14221
intro 14222
= 64 14168
spec 14175 5 1534
= 11920 14173
subst 2440 1 168 1534 2444
* 1 249
= 358 14228
spec 66 168 1534
spec 14229 5 14230
subst 14226 168 1 14227 14231
mp 14224 14225 14232
intro 14233
mp 14177 1534 14234
intro 14235
mp 14198 14223 14236
intro 14237
dne 14238
intro 14239
intro 14240
gen 14241
mp 14180 1534 14242
= 8 14168
imp 14244 89
all 14245
imp 14246 89
spec 1614 1 1615
spec 1783 13753 14248
mp 121 14249 1534
spec 444 1 1534
spec 443 6 14251
mp 1792 14252 1801
mp 14247 14250 14253
mp 14184 14243 14254
intro 14255
mp 14187 14196 14256
intro 14257
mp 14190 14191 14258
intro 14259
intro 14260
mp 121 1534 1534
intro 14262
intro 14263
mp 458 1534 14264
intro 14265
dne 14266
mp 121 14261 14267
intro 14268
mp 456 1534 1534
intro 14270
intro 14271
mp 458 1534 14272
intro 14273
dne 14274
mp 456 14269 14275
intro 14276
mp 459 1534 1534
intro 14278
intro 14279
mp 461 1534 14280
intro 14281
dne 14282
mp 459 14277 14283
intro 14284
mp 461 1534 7804
intro 14286
dne 14287
mp 414 14285 14288
intro 14289
mp 462 14290 1534
mp 14167 1534 14291
intro 14292
gen 14293
mp 464 1534 14294
intro 14295
dne 14296
intro 14297
gen 14298
mp 14099 14152 14299
gen 14300
mp 467 14082 14301
intro 14302
+ 9947 1
= 14304 69
imp 14305 89
all 14306
imp 14307 89
= 25 9947
imp 14309 89
all 14310
imp 14311 89
= 113 10794
imp 14313 89
all 14314
imp 14315 89
+ 10794 1
= 14317 5
imp 14318 89
all 14319
imp 14320 89
imp 14321 121
imp 14316 14322
spec 1784 9944 1785
spec 14323 59 14324
= 5 9944
spec 9281 9944 9282
= 1 9947
refl 9944
law 14329
subst 14328 9944 5 9970 14330
mp 14326 14327 14331
mp 14312 14325 14332
= 14317 148
imp 14334 89
all 14335
imp 14336 89
imp 414 14337
imp 11608 14338
= 147 10805
imp 14340 89
all 14341
imp 14342 89
imp 108 14343
imp 1979 14344
all 14345
= 1603 112
imp 14347 89
all 14348
imp 14349 89
* 262 17
+ 14351 1
= 14352 148
imp 14353 89
all 14354
imp 14355 89
imp 108 14356
imp 14350 14357
all 14358
all 14359
spec 157 5 1534
spec 14360 5 14361
spec 14346 51 14362
spec 14339 1 14363
mp 7839 14364 7841
mp 414 14365 1534
mp 14308 14333 14366
intro 14367
gen 14368
gen 14369
mp 445 14303 14370
intro 14371
= 1596 1511
imp 14373 89
all 14374
imp 14375 89
= 10673 18
imp 14377 89
all 14378
imp 14379 89
imp 14380 1781
all 14381
spec 166 5 1534
spec 14382 1 14383
spec 164 51 14384
= 1596 168
imp 14386 89
all 14387
imp 14388 89
+ 1900 1
= 14390 249
imp 14391 89
all 14392
imp 14393 89
= 14390 5
imp 14395 89
all 14396
imp 14397 89
imp 1542 14398
imp 14394 14399
+ 1905 1
= 14401 17
imp 14402 89
all 14403
imp 14404 89
= 14401 5
imp 14406 89
all 14407
imp 14408 89
imp 108 14409
imp 14405 14410
all 14411
spec 125 1511 1534
spec 14412 6 14413
spec 14400 1533 14414
= 1511 6
imp 12534 14398
spec 110 1511 1534
spec 14417 6 14418
refl 6
law 14420
subst 14197 6 10112 12549 14421
subst 12534 10112 6 14422 12532
mp 14416 14419 14423
mp 14389 14415 14424
= 7 1511
imp 14426 89
all 14427
imp 14428 89
= 780 168
imp 14430 89
all 14431
imp 14432 89
imp 186 1542
imp 14433 14434
spec 7909 193 7910
spec 14435 1533 14436
mp 173 14437 1534
= 193 1533
imp 1543 186
spec 110 193 1534
spec 14440 1533 14441
mp 14439 14442 1566
mp 14429 14438 14443
mp 1521 14425 14444
mp 14376 14385 14445
intro 14446
gen 14447
gen 14448
mp 438 14372 14449
intro 14450
= 10452 479
imp 14452 89
all 14453
imp 14454 89
* 112 64
= 14456 69
spec 14453 64 1534
* 127 10605
= 14459 1
* 423 5
* 10805 17
= 14462 11920
refl 14461
law 14464
subst 14463 423 17 1534 14465
= 1 14462
spec 11294 1 11295
spec 10840 5 14468
subst 14467 14461 14456 14469 14465
subst 14460 14461 69 14466 14470
mp 14457 14458 14471
intro 14472
mp 14455 1534 14473
intro 14474
gen 14475
mp 426 1534 14476
intro 14477
dne 14478
intro 14479
gen 14480
gen 14481
gen 14482
mp 435 14451 14483
intro 14484
+ 12092 1
= 14486 69
imp 14487 89
all 14488
imp 14489 89
= 216 12092
imp 14491 89
all 14492
imp 14493 89
= 14486 5
imp 14495 89
all 14496
imp 14497 89
imp 14498 414
imp 14494 14499
spec 1834 12092 1835
spec 14500 59 14501
= 51 12092
= 51 1
imp 14504 414
spec 110 51 1534
spec 14505 12092 14506
= 1 12092
refl 12092
law 14509
subst 14508 12092 51 12107 14510
mp 14503 14507 14511
mp 14494 14502 14512
= 14486 148
imp 14514 89
all 14515
imp 14516 89
imp 414 14517
imp 608 14518
= 9486 10805
imp 14520 89
all 14521
imp 14522 89
imp 108 14523
imp 490 14524
all 14525
spec 9501 5 9502
spec 14526 51 14527
spec 14519 1 14528
mp 410 14529 1534
mp 414 14530 1534
mp 14490 14513 14531
intro 14532
intro 14533
gen 14534
gen 14535
mp 422 14485 14536
intro 14537
imp 386 89
all 14539
= 8554 17
imp 14541 89
all 14542
imp 14543 89
imp 14544 89
imp 731 14545
imp 14546 89
imp 14547 89
all 14548
imp 14549 89
* 193 5
spec 370 14551 1534
spec 14550 17 14552
imp 739 89
all 14554
imp 14555 89
spec 14554 1 1534
imp 8561 739
* 511 1
+ 14559 5
= 14560 627
imp 14561 89
all 14562
imp 14563 89
imp 14564 89
imp 7509 14565
imp 14566 89
imp 14567 7879
all 14568
= 379 634
imp 14570 89
all 14571
imp 14572 89
imp 14573 89
imp 377 14574
imp 14575 89
= 634 388
imp 14577 89
all 14578
imp 14579 89
imp 14580 89
imp 377 14581
imp 14582 89
imp 14576 14583
all 14584
all 14585
spec 399 112 1534
spec 14586 17 14587
spec 14569 5 14588
spec 14558 1 14589
mp 386 14590 1534
mp 395 14557 14591
intro 14592
mp 14556 1534 14593
intro 14594
gen 14595
mp 14540 14553 14596
intro 14597
dne 14598
gen 14599
gen 14600
gen 14601
mp 406 14538 14602
intro 14603
mp 385 1534 8688
intro 14605
dne 14606
mp 377 1534 14607
mp 383 1534 1534
intro 14609
intro 14610
mp 385 1534 14611
intro 14612
dne 14613
spec 266 1 1534
= 1 8701
subst 14616 379 127 1534 8709
subst 4570 379 388 8710 14617
mp 389 14615 14618
intro 14619
mp 268 1534 14620
intro 14621
gen 14622
mp 382 14614 14623
intro 14624
dne 14625
mp 392 14608 14626
intro 14627
intro 14628
gen 14629
gen 14630
gen 14631
gen 14632
mp 400 14604 14633
intro 14634
= 359 168
imp 14636 89
all 14637
imp 14638 89
imp 14639 89
imp 357 14640
imp 14641 89
imp 14642 89
all 14643
imp 14644 89
imp 369 14645
all 14646
= 7 168
imp 14648 89
all 14649
imp 14650 89
+ 13290 5
= 14652 0
imp 14653 89
all 14654
imp 14655 89
imp 14656 89
imp 14651 14657
imp 14658 89
imp 14659 89
all 14660
imp 14661 89
ind 369
+ 58 0
= 14664 0
imp 14665 89
all 14666
imp 14667 89
imp 14668 89
imp 329 14669
imp 14670 89
spec 14660 0 1534
* 193 0
+ 14673 0
= 14674 0
spec 14666 0 1534
* 6 0
+ 14677 0
= 14678 1
mul0 193
law 14680
add0 14673
law 14682
subst 14679 14673 0 14681 14683
mp 14675 14676 14684
intro 14685
mp 14668 14130 14686
intro 14687
mp 14671 14672 14688
intro 14689
mp 14662 14663 14690
+ 686 5
= 14692 249
imp 14693 89
all 14694
imp 14695 89
imp 14696 89
imp 11586 14697
imp 14698 89
imp 14699 89
all 14700
imp 14701 89
mp 363 1534 1534
intro 14703
intro 14704
mp 365 1534 14705
intro 14706
dne 14707
+ 8745 5
= 14709 676
imp 14710 89
all 14711
imp 14712 89
imp 14713 89
imp 11677 14714
imp 14715 89
imp 14716 89
all 14717
imp 14718 89
= 6 249
imp 14720 89
+ 4349 1
= 14722 676
imp 14723 89
all 14724
imp 14725 89
+ 686 168
= 14727 249
imp 14728 89
all 14729
imp 14730 89
imp 14731 89
imp 14726 14732
imp 14733 89
spec 14717 6 1534
imp 12531 89
= 251 5
imp 14737 89
all 14738
imp 14739 89
imp 14736 14740
imp 1542 14741
spec 210 6 1534
spec 14742 249 14743
mp 7847 14744 1534
mp 14721 14745 1534
mp 14726 1534 14746
+ 358 6
= 14748 168
spec 14729 1 1534
+ 683 168
= 14751 1
s 359
s 8731
= 14754 193
refl 14753
law 14756
subst 14755 359 17 1534 14757
addS 358 5
law 14759
subst 14752 14753 168 14758 14760
mp 14749 14750 14761
intro 14762
mp 14731 14747 14763
intro 14764
mp 14734 14735 14765
intro 14766
mp 14719 1534 14767
intro 14768
+ 686 0
= 14770 249
imp 14771 89
all 14772
imp 14773 89
imp 14774 89
imp 9475 14775
imp 14776 89
spec 14717 0 1534
spec 329 112 1534
mp 9475 1534 14779
* 249 193
+ 14781 0
= 14782 168
spec 14772 193 1534
+ 9167 0
= 14785 1
+ 358 249
= 9012 1
+ 64 1
+ 64 168
= 14789 14790
= 1 676
subst 14197 6 249 1534 14421
refl 249
law 14794
subst 14792 249 6 14793 14795
+ 58 6
refl 14797
law 14798
subst 14791 6 249 14796 14799
subst 14788 14748 168 14761 14800
mulS 249 1
law 14802
add0 14781
law 14804
subst 14786 14781 14787 14803 14805
subst 14786 14787 168 14801 14806
mp 14783 14784 14807
intro 14808
mp 14774 14780 14809
intro 14810
mp 14777 14778 14811
intro 14812
mp 14719 1534 14813
intro 14814
mp 14721 14769 14815
intro 14816
dne 14817
mp 14719 1534 14818
intro 14819
gen 14820
mp 362 14708 14821
intro 14822
dne 14823
intro 14824
mp 365 1534 8903
intro 14826
dne 14827
mp 357 14825 14828
mp 14702 1534 14829
intro 14830
gen 14831
mp 368 1534 14832
intro 14833
dne 14834
intro 14835
gen 14836
mp 14647 14691 14837
gen 14838
mp 371 14635 14839
intro 14840
s 232
s 14842
= 14843 224
imp 14844 89
all 14845
imp 14846 89
imp 14847 89
imp 222 14848
imp 14849 89
= 14843 241
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
imp 239 14855
imp 14856 89
= 14843 264
imp 14858 89
all 14859
imp 14860 89
imp 14861 89
imp 261 14862
imp 14863 89
= 14843 279
imp 14865 89
all 14866
imp 14867 89
imp 14868 89
imp 277 14869
imp 14870 89
= 14843 297
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
imp 295 14876
imp 14877 89
imp 14871 14878
imp 14864 14879
imp 334 14880
all 14881
all 14882
all 14883
imp 14857 89
imp 14884 14885
imp 14886 89
imp 14887 89
imp 14857 14888
imp 14889 89
imp 14890 89
imp 14850 14891
imp 14892 89
imp 14893 89
all 14894
imp 14895 89
spec 351 14843 1534
s 12092
= 216 14898
imp 14899 89
all 14900
imp 14901 89
* 1 14898
+ 14903 0
= 14843 14904
imp 14905 89
all 14906
imp 14907 89
imp 14908 89
imp 14902 14909
imp 14910 89
* 232 51
s 14912
= 233 14913
imp 14914 89
all 14915
imp 14916 89
* 1 14913
+ 14918 51
= 14843 14919
imp 14920 89
all 14921
imp 14922 89
imp 14923 89
imp 14917 14924
imp 14925 89
* 249 51
s 14927
= 169 14928
imp 14929 89
all 14930
imp 14931 89
* 1 14928
+ 14933 17
= 14843 14934
imp 14935 89
all 14936
imp 14937 89
imp 14938 89
imp 14932 14939
imp 14940 89
* 250 51
s 14942
= 7 14943
imp 14944 89
all 14945
imp 14946 89
* 1 14943
+ 14948 5
= 14843 14949
imp 14950 89
all 14951
imp 14952 89
imp 14953 89
imp 14947 14954
imp 14955 89
* 289 51
s 14957
= 288 14958
imp 14959 89
all 14960
imp 14961 89
* 1 14958
+ 14963 18
= 14843 14964
imp 14965 89
all 14966
imp 14967 89
imp 14968 89
imp 14962 14969
imp 14970 89
imp 14956 14971
imp 14941 14972
imp 334 14973
all 14974
all 14975
all 14976
imp 14926 89
imp 14977 14978
imp 14979 89
imp 14980 89
imp 14926 14981
imp 14982 89
imp 14983 89
imp 14911 14984
imp 14985 89
spec 14894 51 1534
+ 51 51
= 14988 14898
spec 14900 51 1534
= 1 14898
= 14898 1
= 1 14988
= 14988 1
+ 51 0
s 14995
= 14996 193
add0 51
law 14998
refl 14996
law 15000
subst 14997 14995 51 14999 15001
addS 51 0
law 15003
subst 14994 14996 232 15002 15004
refl 14988
law 15006
subst 14993 14988 232 15005 15007
= 14898 193
refl 14898
law 15010
subst 15009 12092 51 12107 15011
subst 14992 232 14988 15008 15012
subst 14991 14898 14988 15013 15011
mp 14989 14990 15014
intro 15015
mp 14902 1534 15016
* 232 14898
+ 15018 0
= 14843 15019
spec 14906 232 1534
= 14843 1
+ 51 14988
+ 51 15023
= 1 15019
= 15019 1
+ 15024 0
add0 15024
law 15028
= 15019 1551
= 15018 1
* 14988 14988
= 15032 1
+ 14988 14988
+ 14988 1
= 15035 13776
spec 11967 51 11968
spec 15036 14988 15037
* 51 14988
+ 15039 15039
= 15040 1
+ 14988 15039
= 15042 15035
= 15039 1
+ 12092 12092
= 15045 1
+ 51 12092
= 15047 216
refl 15047
law 15049
subst 15048 12092 51 12107 15050
+ 1 12092
= 15045 15052
refl 15045
law 15054
subst 15053 12092 51 12107 15055
subst 15046 15047 14988 15051 15056
spec 12114 51 12115
subst 15044 15045 14988 15057 15058
refl 15042
law 15060
subst 15043 15039 14988 15059 15061
+ 1 15039
= 15040 15063
refl 15040
law 15065
subst 15064 15039 14988 15059 15066
subst 15041 15042 15034 15062 15067
* 14988 1
+ 55 55
= 15069 15070
spec 10116 51 10117
spec 15071 14988 15072
subst 15033 15040 15034 15068 15073
subst 15033 15034 15024 15038 15074
* 14988 14898
= 15076 15069
refl 15076
law 15078
subst 15077 14898 14988 15013 15079
= 15018 14903
refl 15018
law 15082
subst 15081 232 14988 15008 15083
subst 15031 15076 15032 15080 15084
subst 15031 15032 15024 15075 15085
refl 15019
law 15087
subst 15030 15018 15024 15086 15088
subst 15026 15027 15024 15029 15089
subst 15025 15019 15024 15090 15088
+ 15023 51
= 15092 1
+ 14988 51
+ 51 15094
= 15095 216
spec 15036 51 15037
refl 15095
law 15098
subst 15096 15094 15023 15097 15099
+ 15023 1
+ 51 15035
= 15101 15102
spec 11967 14988 11968
spec 15103 51 15104
subst 15093 15095 15024 15100 15105
s 15023
= 1 15092
+ 15023 0
s 15109
= 15110 193
add0 15023
law 15112
refl 15110
law 15114
subst 15111 15109 15023 15113 15115
addS 15023 0
law 15117
subst 15093 15110 15107 15116 15118
refl 15092
law 15120
subst 15108 15092 15107 15119 15121
= 14843 193
= 14842 1
s 14988
= 1 15094
= 15094 1
+ 14988 0
s 15128
= 15129 193
add0 14988
law 15131
refl 15129
law 15133
subst 15130 15128 14988 15132 15134
addS 14988 0
law 15136
subst 15127 15129 15125 15135 15137
refl 15094
law 15139
subst 15126 15094 15125 15138 15140
= 14842 193
refl 14842
law 15143
subst 15142 232 14988 15008 15144
subst 15124 15125 15094 15141 15145
subst 15124 15094 15023 15097 15146
refl 14843
law 15148
subst 15123 14842 15023 15147 15149
subst 15022 15107 15092 15122 15150
subst 15022 15092 15024 15106 15151
subst 15022 15024 15019 15091 15152
mp 15020 15021 15153
intro 15154
mp 14908 15017 15155
intro 15156
mp 14911 1534 15157
+ 232 51
= 15159 14913
spec 14915 51 1534
= 15159 1
= 1 14913
= 14913 1
= 14913 193
= 14912 1
* 14988 51
= 15167 1
spec 15071 51 15072
subst 15168 15045 14988 15057 15169
= 14912 52
refl 14912
law 15172
subst 15171 232 14988 15008 15173
subst 15166 15167 14988 15170 15174
refl 14913
law 15176
subst 15165 14912 14988 15175 15177
subst 15164 15125 15094 15141 15178
subst 15164 15094 15023 15097 15179
subst 15163 14913 15023 15180 15177
= 15159 1533
refl 15159
law 15183
subst 15182 232 14988 15008 15184
subst 15162 15094 15023 15097 15185
subst 15162 15023 14913 15181 15186
mp 15160 15161 15187
intro 15188
mp 14917 1534 15189
* 51 14913
+ 15191 51
= 14843 15192
spec 14921 51 1534
= 1 15192
= 15192 1
= 15192 1533
= 15191 1
* 51 15023
= 15199 1
+ 12092 15039
= 15201 1
+ 51 15039
= 15203 216
refl 15203
law 15205
subst 15204 15039 14988 15059 15206
= 15201 15063
refl 15201
law 15209
subst 15208 12092 51 12107 15210
subst 15202 15203 15023 15207 15211
spec 12114 14988 12115
subst 15200 15201 15023 15212 15213
= 15191 55
refl 15191
law 15216
subst 15215 14913 15023 15180 15217
subst 15198 15199 15023 15214 15218
refl 15192
law 15220
subst 15197 15191 15023 15219 15221
subst 15196 15092 15024 15106 15222
subst 15195 15192 15024 15223 15221
subst 15022 15024 15192 15224 15152
mp 15193 15194 15225
intro 15226
mp 14923 15190 15227
intro 15228
mp 14926 1534 15229
= 251 249
imp 15231 89
all 15232
imp 15233 89
spec 181 168 1534
= 4151 51
imp 15236 89
all 15237
imp 15238 89
imp 414 4335
imp 15239 15240
spec 4348 51 4350
spec 15241 168 15242
mp 334 15243 1534
mp 1796 15244 9506
mp 15234 15235 15245
intro 15246
dne 15247
intro 15248
intro 15249
intro 15250
gen 15251
gen 15252
gen 15253
mp 14977 1534 15254
mp 14926 15255 15229
intro 15256
mp 14980 15230 15257
intro 15258
mp 14983 15158 15259
intro 15260
mp 14986 14987 15261
intro 15262
mp 14896 14897 15263
intro 15264
mp 353 14841 15265
intro 15266
imp 97 329
spec 175 0 1534
spec 15268 1 15269
mp 97 15270 2570
gen 15271
mp 330 15267 15272
intro 15273
imp 255 14880
all 15275
all 15276
all 15277
imp 14850 89
imp 15278 15279
imp 15280 89
imp 15281 89
imp 14857 15282
imp 15283 89
imp 15284 89
imp 14850 15285
imp 15286 89
imp 15287 89
all 15288
imp 15289 89
spec 323 14843 1534
imp 255 14973
all 15292
all 15293
all 15294
imp 14911 89
imp 15295 15296
imp 15297 89
imp 15298 89
imp 14926 15299
imp 15300 89
imp 15301 89
imp 14911 15302
imp 15303 89
spec 15288 51 1534
= 2 249
imp 15306 89
all 15307
imp 15308 89
= 4151 0
imp 15310 89
all 15311
imp 15312 89
imp 97 4335
imp 15313 15314
spec 4348 0 4350
spec 15315 168 15316
mp 255 15317 1534
spec 97 168 1534
mp 15309 15318 15319
mp 15234 15235 15320
intro 15321
dne 15322
intro 15323
intro 15324
intro 15325
gen 15326
gen 15327
gen 15328
mp 15295 1534 15329
mp 14911 15330 15157
intro 15331
mp 15298 15230 15332
intro 15333
mp 15301 15158 15334
intro 15335
mp 15304 15305 15336
intro 15337
mp 15290 15291 15338
intro 15339
mp 325 15274 15340
intro 15341
spec 7909 1 7910
spec 11563 5 15343
spec 8270 1 8271
mp 108 15345 1534
mp 187 15346 1534
mp 186 15344 15347
mp 204 15348 1534
mp 7895 7896 15349
intro 15350
dne 15351
intro 15352
intro 15353
gen 15354
gen 15355
mp 215 15342 15356
intro 15357
mp 192 14068 1534
spec 1037 1 1534
+ 676 5
= 15361 1
= 1 133
refl 135
law 15364
subst 15363 135 17 1534 15365
subst 2029 17 135 15366 2322
= 15361 128
+ 51 1972
+ 112 193
+ 127 6
= 1 15371
= 15371 1
+ 112 216
+ 127 10112
= 15375 1
+ 51 113
+ 51 2516
= 15378 216
refl 15377
law 15380
subst 15379 113 1972 2518 15381
+ 127 216
+ 51 128
= 15383 15384
spec 10357 51 10358
spec 15385 1 15386
subst 15376 15377 15369 15382 15387
= 15371 128
refl 15370
law 15390
subst 15389 193 216 1565 15391
subst 15373 15374 15369 15388 15392
subst 15372 15370 15369 15393 15391
+ 1897 1
+ 10093 5
= 15396 1
+ 10093 1
= 15398 15384
spec 11967 112 11968
spec 15399 1 15400
subst 15397 15377 15369 15382 15401
= 15361 13
refl 780
law 15404
subst 15403 249 1897 1932 15405
subst 15362 15395 15369 15402 15406
subst 15362 15369 15370 15394 15407
subst 15368 193 5 13307 15408
subst 15362 135 17 15367 15409
mp 1842 15360 15410
intro 15411
mp 1039 1534 15412
intro 15413
gen 15414
mp 196 15359 15415
intro 15416
dne 15417
mp 1845 1534 15418
intro 15419
= 112 113
= 1 1908
refl 12535
law 15423
subst 15422 12535 17 12924 15424
subst 15421 0 1 14075 15425
subst 3717 25 5 1534 15426
mp 37 1534 15427
intro 15428
dne 15429
mp 1845 1534 15430
intro 15431
mp 192 15420 15432
intro 15433
dne 15434
mp 1845 1534 15435
intro 15436
gen 15437
mp 107 1534 15438
intro 15439
dne 15440
intro 15441
intro 15442
gen 15443
gen 15444
mp 211 15358 15445
intro 15446
imp 186 89
= 8 168
imp 15449 89
all 15450
imp 15451 89
imp 15448 15452
all 15453
imp 206 15454
all 15455
imp 97 89
imp 15457 14103
all 15458
ind 206
mp 97 1534 2570
intro 15461
dne 15462
intro 15463
gen 15464
mp 15459 15460 15465
= 25 249
imp 15467 89
all 15468
imp 15469 89
spec 175 1 1534
spec 174 17 15471
imp 1754 494
spec 15473 1 1534
imp 750 6618
spec 175 17 1534
spec 15475 1 15476
mp 121 15477 1534
subst 6542 193 5 13307 15478
mp 1845 1534 15479
intro 15480
mp 457 15474 15481
mp 449 15472 15482
subst 14156 193 5 13307 15483
mp 15470 1534 15484
intro 15485
gen 15486
mp 196 15359 15487
intro 15488
dne 15489
mp 15452 1534 15490
intro 15491
spec 97 6 1534
subst 14086 0 1 14075 15493
mp 15452 1534 15494
intro 15495
mp 192 15492 15496
intro 15497
dne 15498
intro 15499
gen 15500
intro 15501
gen 15502
mp 15456 15466 15503
mp 207 15447 15504
intro 15505
= 193 0
imp 15507 89
= 6 193
imp 15509 89
all 15510
imp 15511 89
imp 15508 15512
imp 198 15513
all 15514
= 0 0
imp 15516 89
= 0 193
imp 15518 89
all 15519
imp 15520 89
imp 15517 15521
ind 198
refl 0
law 15524
mp 15516 1534 15525
intro 15526
dne 15527
intro 15528
mp 15522 15523 15529
= 193 193
spec 15510 1 1534
refl 193
law 15533
mp 15531 15532 15534
intro 15535
intro 15536
intro 15537
gen 15538
mp 15515 15530 15539
mp 199 15506 15540
intro 15541
mp 186 15344 1534
spec 110 1 1534
spec 109 5 15544
subst 2536 5 1 1534 2568
mp 2440 15545 15546
mp 204 15543 15547
mp 7895 7896 15548
intro 15549
intro 15550
gen 15551
gen 15552
mp 190 15542 15553
intro 15554
nz 1
law 15556
+ 5 193
= 15558 1553
+ 1 6
= 15560 1551
= 6 0
imp 15561 15562
+ 1 168
= 15564 13
= 168 5
imp 15565 15566
all 15567
spec 46 193 1534
spec 15568 0 15569
spec 15563 5 15570
+ 17 6
= 15572 1
= 1 12535
refl 1553
law 15575
subst 15574 1553 5 12539 15576
subst 12515 5 1553 15577 1534
+ 17 10112
= 15579 1
+ 17 216
= 15581 12525
spec 10200 51 10201
spec 15582 1 15583
subst 15580 11421 12512 12523 15584
= 15572 25
refl 15558
law 15587
subst 15586 193 216 1565 15588
subst 15573 11420 12512 15585 15589
subst 15573 12512 7 12554 15590
subst 15573 7 1553 15578 15591
mp 15559 15571 15592
mp 15507 15557 15593
mp 89 1534 15594
intro 15595
gen 15596
mp 179 1534 15597
intro 15598
dne 15599
intro 15600
gen 15601
mp 182 15555 15602
intro 15603
spec 14431 1 1534
= 5150 193
= 1 135
refl 25
law 15608
subst 15607 25 5 1534 15609
subst 2536 5 25 15610 2568
= 5150 1
+ 51 42
s 25
= 1 4186
= 4186 1
+ 42 51
+ 5 112
+ 15618 51
= 15619 1
+ 1 12516
spec 11422 17 11424
+ 1 1591
+ 5 1900
= 15624 8
refl 15623
law 15626
subst 15625 1591 12516 12919 15627
+ 15618 1
= 15629 10198
spec 22 17 9894
spec 15630 51 15631
subst 15620 15623 15621 15628 15632
subst 15620 15621 15613 15622 15633
s 42
= 1 15619
+ 42 0
s 15637
+ 15618 0
s 15639
= 15640 193
add0 42
law 15642
refl 15638
law 15644
subst 15641 15637 42 15643 15645
addS 42 0
law 15647
subst 15620 15638 15635 15646 15648
refl 15617
law 15650
subst 15636 15617 15635 15649 15651
= 4186 193
spec 7648 1 7649
refl 15614
law 15655
subst 15653 25 42 15654 15656
subst 15616 15635 15617 15652 15657
subst 15616 15617 15613 15634 15658
subst 15615 15614 15613 15659 15656
+ 1897 5
= 15661 1
+ 51 135
= 15663 216
refl 12525
law 15665
subst 15664 25 42 15654 15666
= 15395 15377
spec 11967 17 11968
spec 15668 1 15669
subst 15662 12525 15613 15667 15670
= 5150 13
refl 169
law 15673
subst 15672 168 12516 12934 15674
subst 15612 12524 15613 15671 15675
subst 15612 15613 15614 15660 15676
subst 15606 25 5 15611 15677
mp 170 15605 15678
intro 15679
mp 14433 1534 15680
intro 15681
gen 15682
mp 107 1534 15683
intro 15684
dne 15685
intro 15686
gen 15687
gen 15688
mp 176 15604 15689
intro 15690
+ 113 5
= 15692 18
= 10673 113
= 2516 112
imp 15694 15695
= 7334 8
= 7333 5
imp 15697 15698
all 15699
spec 40 113 1534
spec 15700 17 15701
spec 15696 5 15702
+ 2516 17
= 15704 1
+ 1 15618
+ 133 5
= 1 15707
= 15707 1
+ 17 127
+ 15710 5
= 15711 1
+ 5 1972
spec 32 112 10216
+ 17 2516
= 15715 25
refl 10198
law 15717
subst 15716 113 1972 2518 15718
+ 15710 1
+ 17 128
= 15720 15721
spec 9851 112 9852
spec 15722 1 15723
subst 15712 10198 15713 15719 15724
subst 15712 15713 15706 15714 15725
= 15707 13
spec 1902 5 1903
refl 159
law 15729
subst 15727 135 15618 15728 15730
subst 15709 15629 15706 15726 15731
subst 15708 159 15706 15732 15730
+ 1972 5
+ 1936 17
= 15735 1
+ 1 135
+ 5 133
= 15738 8
refl 15737
law 15740
subst 15739 135 15618 15728 15741
= 1937 10366
spec 22 112 9894
spec 15743 5 15744
subst 15736 15737 15706 15742 15745
= 15704 42
refl 15692
law 15748
subst 15747 113 1972 2518 15749
subst 15705 15734 15706 15746 15750
subst 15705 15706 159 15733 15751
subst 15705 159 18 1534 15752
mp 15693 15703 15753
mp 114 2515 15754
intro 15755
mp 132 1534 15756
intro 15757
gen 15758
mp 162 1534 15759
intro 15760
dne 15761
intro 15762
gen 15763
gen 15764
gen 15765
mp 167 15691 15766
intro 15767
* 262 112
+ 15769 1
= 15770 146
imp 15771 89
all 15772
imp 15773 89
* 627 127
+ 15775 1
= 15776 15769
imp 15777 89
all 15778
imp 15779 89
+ 10581 10452
+ 15769 15781
= 15782 146
spec 15778 15781 1534
+ 10606 64
+ 15775 15785
= 15786 11078
= 1 9734
refl 590
law 15789
subst 15788 590 127 1534 15790
subst 3417 127 590 15791 3419
* 9734 5
+ 10606 15793
+ 15775 15794
* 9734 1
= 15795 15796
= 1 2516
refl 113
law 15799
subst 15798 113 17 1534 15800
subst 2029 17 113 15801 2322
= 15795 1
+ 10581 10721
+ 9775 15804
+ 64 15805
* 590 113
* 9734 2516
= 1 15808
= 15808 1
+ 5 262
* 15811 1972
+ 17 627
* 15813 1936
= 15814 1
+ 64 10581
+ 9775 10721
+ 15816 15817
+ 10605 10606
* 127 627
+ 9794 15820
+ 15819 15821
= 15822 1
+ 10581 15817
+ 64 15824
+ 10606 15821
+ 10605 15826
= 15827 10624
+ 10606 9821
+ 9794 11952
= 15829 15830
spec 12978 9775 12979
spec 15831 10721 15832
refl 15825
law 15834
subst 15828 15824 15805 15833 15835
+ 15819 1
+ 10605 11952
= 15837 15838
spec 10741 10581 10742
spec 15839 15817 15840
subst 15823 15825 15806 15836 15841
* 5 1972
* 262 1972
+ 15843 15844
* 17 1936
* 627 1936
+ 15846 15847
= 15848 1
+ 15816 15844
+ 15819 15847
= 15851 15837
= 15847 1
+ 10109 15769
+ 10425 15775
= 15855 1
+ 9775 15769
+ 9794 15775
= 15858 9821
spec 10432 112 10433
refl 15857
law 15861
subst 15859 15769 10721 15860 15862
+ 1 15775
= 15855 15864
refl 15854
law 15866
subst 15865 10109 9775 10434 15867
subst 15856 15857 15817 15863 15868
* 627 8
+ 10425 10431
= 15870 15871
* 634 8
* 634 5
+ 15874 13122
= 15873 15875
all 15876
spec 74 262 1534
spec 15877 1 15878
spec 15872 112 15879
subst 15853 15854 15817 15869 15880
refl 15850
law 15882
subst 15852 15844 15817 15881 15883
+ 1 15847
= 15848 15885
= 15846 1
+ 59 10581
+ 69 10606
= 15889 12798
refl 15888
law 15891
subst 15890 59 64 12012 15892
spec 9961 1 9962
spec 72 112 15894
subst 15887 15888 15816 15893 15895
refl 15845
law 15897
subst 15886 15843 15816 15896 15898
subst 15849 15850 15818 15884 15899
* 15813 1
+ 70 10431
= 15901 15902
* 135 1
+ 423 59
= 15904 15905
all 15906
spec 80 5 1534
spec 15907 262 15908
spec 15903 1972 15909
subst 15815 15845 15818 15900 15910
subst 15815 15818 15806 15842 15911
* 15811 113
* 15813 2516
= 15914 15901
refl 15913
law 15916
subst 15915 113 1972 2518 15917
* 1 2516
= 15808 15919
spec 10055 5 10056
refl 15807
law 15922
subst 15920 590 15811 15921 15923
subst 15810 15913 15812 15918 15924
subst 15810 15812 15806 15912 15925
subst 15809 15807 15806 15926 15923
+ 9775 10581
+ 64 15928
+ 10721 15929
+ 9794 10606
+ 10605 15931
+ 15820 15932
= 15933 1
+ 10721 15928
+ 64 15935
+ 15820 15931
+ 10605 15937
= 15938 10624
= 15937 1
+ 10721 10581
+ 9775 15941
+ 15820 10606
+ 9794 15943
= 15944 9821
+ 15820 1
+ 1 15820
= 15946 15947
spec 15 10721 1534
spec 15948 10581 15949
refl 15942
law 15951
subst 15945 15941 15804 15950 15952
+ 15820 9821
+ 9794 15946
= 15954 15955
* 262 634
+ 15957 8
+ 15957 1
+ 5 15959
= 15958 15960
all 15961
spec 34 10721 1534
spec 15962 9775 15963
spec 15956 10581 15964
subst 15940 15942 15805 15953 15965
refl 15936
law 15967
subst 15939 15935 15805 15966 15968
+ 15820 10624
+ 10605 15946
= 15970 15971
spec 15962 64 15963
spec 15972 15928 15973
subst 15934 15936 15806 15969 15974
* 590 1
+ 10581 15976
+ 10721 15977
+ 15820 15794
= 15979 15946
= 15794 1
+ 64 9775
+ 10581 15982
+ 10605 9794
+ 10606 15984
= 15985 1
+ 10581 9775
+ 64 15987
+ 10606 9794
+ 10605 15989
= 15990 10624
spec 12799 9775 12800
refl 15988
law 15993
subst 15991 15987 15928 15992 15994
+ 10606 10624
= 15996 15838
spec 12978 64 12979
spec 15997 9775 15998
subst 15986 15988 15929 15995 15999
= 15794 11952
= 15793 1
* 15811 1
* 15813 5
= 16004 1
+ 59 10109
+ 69 10425
= 16007 1
+ 64 10109
+ 10605 10425
= 16010 10624
refl 16009
law 16012
subst 16011 10109 9775 10434 16013
= 16007 10438
refl 16006
law 16016
subst 16015 59 64 12012 16017
subst 16008 16009 15982 16014 16018
spec 15903 1 15909
subst 16005 16006 15982 16019 16020
= 15793 64
refl 15976
law 16023
subst 16022 590 15811 15921 16024
subst 16002 16003 15982 16021 16025
refl 15977
law 16027
subst 16001 15976 15982 16026 16028
subst 15981 15983 15929 16000 16029
refl 15978
law 16031
subst 15980 15977 15929 16030 16032
+ 1 15794
= 15795 16034
+ 15769 15977
refl 16036
law 16037
subst 16035 15769 10721 15860 16038
subst 15803 15978 15930 16033 16039
subst 15803 15930 15806 15975 16040
subst 15803 15806 15807 15927 16041
subst 15797 113 17 15802 16042
subst 15787 590 127 15792 16043
mp 15783 15784 16044
intro 16045
mp 15780 1534 16046
intro 16047
gen 16048
mp 116 1534 16049
intro 16050
dne 16051
mp 15774 1534 16052
intro 16053
gen 16054
mp 131 1534 16055
intro 16056
dne 16057
intro 16058
intro 16059
gen 16060
gen 16061
gen 16062
gen 16063
mp 158 15768 16064
intro 16065
+ 5117 1
= 16067 133
imp 16068 89
all 16069
imp 16070 89
+ 5136 1
= 16072 5117
imp 16073 89
all 16074
imp 16075 89
+ 5117 8
= 16077 133
spec 16074 8 1534
+ 5136 18
= 16080 1972
+ 9734 1
= 16080 16082
= 16080 1
+ 5 2995
+ 1 16085
+ 590 113
+ 9734 2516
= 1 16088
= 16088 1
+ 15811 1972
+ 15813 1936
= 16092 1
+ 1 2995
+ 5 16094
spec 32 2995 10216
+ 262 1972
+ 5 16097
+ 627 1936
+ 17 16099
= 16100 25
= 16099 1
+ 1 5117
+ 5 5136
= 16104 8
spec 10055 112 10056
refl 16103
law 16107
subst 16105 5117 2995 16106 16108
+ 627 8
+ 5 7392
= 16110 16111
+ 634 8
+ 5 7407
= 16113 16114
all 16115
spec 34 262 1534
spec 16116 1 16117
spec 16112 112 16118
subst 16102 16103 16094 16109 16119
refl 16098
law 16121
subst 16101 16097 16094 16120 16122
+ 15813 1
+ 17 7392
= 16124 16125
spec 9851 262 9852
spec 16126 1972 16127
subst 16093 16098 16095 16123 16128
subst 16093 16095 16086 16096 16129
+ 15811 113
+ 15813 2516
= 16132 16124
refl 16131
law 16134
subst 16133 113 1972 2518 16135
+ 1 2516
= 16088 16137
refl 16087
law 16139
subst 16138 590 15811 15921 16140
subst 16090 16131 16091 16136 16141
subst 16090 16091 16086 16130 16142
subst 16089 16087 16086 16143 16140
+ 2995 13
+ 127 627
+ 16146 6652
= 16147 1
+ 1 15811
+ 112 16149
+ 5 15813
+ 127 16151
= 16152 1
+ 112 15811
+ 1 16154
+ 127 15813
+ 5 16156
= 16157 8
+ 127 25
= 16159 15721
spec 10357 5 10358
spec 16160 262 16161
refl 16155
law 16163
subst 16158 16154 16085 16162 16164
spec 10367 15811 10368
subst 16153 16155 16086 16165 16166
+ 262 13
+ 112 16168
+ 627 6652
+ 127 16170
= 16171 128
= 16170 1
+ 1 590
+ 5 9734
= 16175 8
refl 16174
law 16177
subst 16176 590 15811 15921 16178
spec 16112 5 16118
subst 16173 16174 16149 16179 16180
refl 16169
law 16182
subst 16172 16168 16149 16181 16183
+ 16146 1
+ 127 7392
= 16185 16186
+ 590 1
= 16188 10354
all 16189
spec 23 112 1534
spec 16190 262 16191
spec 16187 13 16192
subst 16148 16169 16150 16184 16193
subst 16148 16150 16086 16167 16194
+ 2995 8
+ 16146 18
= 16197 16185
refl 16196
law 16199
subst 16198 8 13 10158 16200
+ 1 18
= 16080 16202
refl 16077
law 16204
subst 16203 5117 2995 16106 16205
subst 16084 16196 16145 16201 16206
subst 16084 16145 16086 16195 16207
subst 16084 16086 16087 16144 16208
subst 16083 113 17 15802 16209
subst 16081 590 127 15792 16210
mp 16078 16079 16211
intro 16212
mp 16076 1534 16213
intro 16214
gen 16215
mp 116 1534 16216
intro 16217
dne 16218
mp 16071 1534 16219
intro 16220
gen 16221
mp 131 1534 16222
intro 16223
dne 16224
intro 16225
intro 16226
gen 16227
gen 16228
gen 16229
gen 16230
mp 145 16066 16231
intro 16232
= 10365 17
spec 14348 8 1534
+ 262 18
= 16236 1
= 16236 13
= 1 7333
subst 16239 2516 112 1534 7468
subst 3422 112 2516 16240 3660
+ 1 1936
+ 7333 5
= 1 16243
= 16243 1
+ 1946 5
= 16246 1
+ 5 1901
spec 32 127 10216
+ 17 590
= 16250 25
spec 10125 1 10126
refl 10366
law 16253
subst 16251 128 1901 16252 16254
+ 17 1603
= 1951 16256
spec 9851 127 9852
spec 16257 1 16258
subst 16247 10366 16248 16255 16259
subst 16247 16248 16242 16249 16260
= 16243 13
spec 10125 5 10126
refl 10673
law 16264
subst 16262 2516 1936 16263 16265
subst 16245 1937 16242 16261 16266
subst 16244 10673 16242 16267 16265
+ 127 13
+ 262 6652
= 16270 1
+ 5 7333
= 16272 8
refl 16137
law 16274
subst 16273 2516 1936 16263 16275
all 16112
spec 34 127 1534
spec 16277 1 16278
spec 10356 5 16279
subst 16271 16137 16242 16276 16280
= 16236 1603
refl 10365
law 16283
subst 16282 8 13 10158 16284
subst 16237 16269 16242 16281 16285
subst 16237 16242 10673 16268 16286
subst 16238 2516 112 16241 16287
subst 16237 113 17 15802 16288
mp 16234 16235 16289
intro 16290
mp 14350 1534 16291
intro 16292
gen 16293
mp 116 1534 16294
intro 16295
dne 16296
mp 1781 1534 16297
intro 16298
gen 16299
mp 116 1534 16300
intro 16301
dne 16302
intro 16303
intro 16304
gen 16305
gen 16306
gen 16307
mp 126 16233 16308
intro 16309
= 1553 1
spec 106 0 1534
= 12535 1
subst 16313 5 1 1534 12539
mp 16311 16312 16314
intro 16315
intro 16316
gen 16317
gen 16318
mp 111 16310 16319
intro 16320
= 1533 193
spec 100 51 1534
= 1 6
subst 16324 193 216 1565 15534
subst 1550 216 193 16325 1546
mp 16322 16323 16326
intro 16327
gen 16328
mp 103 16321 16329
intro 16330
spec 95 1 1534
spec 3 1 1534
mp 3 16332 16333
intro 16334
gen 16335
mp 98 16331 16336
intro 16337
= 1551 1
spec 90 0 1534
mp 16339 16340 1557
intro 16341
gen 16342
mp 93 16338 16343
intro 16344
* 69 193
* 5 193
* 17 16347
= 16346 16348
imp 84 16349
all 16350
* 59 0
* 1 0
* 5 16353
= 16352 16354
ind 84
* 69 0
= 16357 1
* 5 0
* 17 0
= 16360 70
= 1 16359
mul0 1
law 16363
refl 16353
law 16365
subst 16362 16353 0 16364 16366
refl 16359
law 16368
subst 16361 0 16353 16367 16369
= 1 16360
mul0 5
law 16372
subst 16371 16359 0 16373 16369
subst 14069 16359 16354 16370 16374
mul0 59
law 16376
subst 16358 0 16354 16375 16377
mp 16355 16356 16378
* 479 6
= 16380 1
+ 82 69
* 479 5
+ 16383 479
= 16384 1
+ 83 69
+ 13229 479
= 16387 1
+ 59 5
* 17 16389
+ 69 17
* 112 16391
= 16392 423
* 17 6
= 1 16394
mulS 5 1
law 16396
refl 16347
law 16398
subst 16395 16347 16389 16397 16399
refl 16390
law 16401
subst 16393 16389 16347 16400 16402
= 1 16392
+ 69 1
* 112 16405
+ 13229 423
= 16406 16407
spec 10808 59 10809
spec 16408 5 16409
subst 16404 16390 16386 16410 16402
subst 16388 16390 16348 16403 16411
= 16384 12317
refl 16382
law 16414
subst 16413 82 83 1534 16415
subst 16385 16386 16348 16412 16416
mulS 69 1
law 16418
subst 16381 16382 16348 16417 16419
intro 16420
gen 16421
mp 16351 16379 16422
gen 16423
gen 16424
mp 87 16345 16425
intro 16426
* 3415 5
= 16428 1
* 1 18
* 5 3415
= 16431 1
+ 11920 64
+ 10581 10605
= 16434 1
+ 70 64
+ 148 10605
+ 148 1
= 16437 16438
spec 66 1 1534
spec 65 5 16440
refl 16436
law 16442
subst 16439 64 59 16441 16443
+ 1 10605
= 16434 16445
spec 65 17 16440
refl 16433
law 16448
subst 16446 11920 70 16447 16449
subst 16435 16436 77 16444 16450
* 5 113
+ 10581 59
= 16452 16453
spec 73 17 9998
spec 16454 5 16455
subst 16432 16433 77 16451 16456
* 3415 1
* 1 3415
= 16458 16459
spec 66 18 1534
spec 16460 1 16461
subst 16429 16430 77 16457 16462
gen 16463
gen 16464
gen 16465
mp 81 16427 16466
intro 16467
* 17 15558
* 17 193
+ 69 16470
= 16469 16471
imp 72 16472
all 16473
* 5 1551
+ 59 16359
= 16475 16476
ind 72
* 17 1553
= 16479 1
= 69 1
+ 59 0
+ 69 0
= 16483 16405
refl 16482
law 16485
subst 16484 0 16359 16374 16486
= 1 16483
add0 59
law 16489
subst 16488 16482 59 16490 16486
subst 16481 16482 16476 16487 16491
= 16479 70
refl 16475
law 16494
subst 16493 1551 1 1557 16495
subst 16480 59 16476 16492 16496
mp 16477 16478 16497
* 112 15572
= 16499 1
* 17 9
* 112 287
= 16502 1
+ 68 17
* 112 18
+ 16505 112
= 16506 1
+ 71 17
+ 479 148
+ 16509 112
= 16510 1
+ 70 17
+ 69 16512
+ 148 112
+ 479 16514
+ 479 1
= 16515 16516
* 112 6
= 1 16518
mulS 17 1
law 16520
refl 16470
law 16522
subst 16519 16470 16512 16521 16523
refl 16513
law 16525
subst 16517 16512 16470 16524 16526
+ 16509 1
+ 479 16438
= 16528 16529
+ 10576 5
+ 16531 1
+ 10576 8
= 16532 16533
all 16534
spec 23 69 1534
spec 16535 70 16536
spec 16530 17 16537
subst 16511 16513 16471 16527 16538
= 16506 1972
refl 16504
law 16541
subst 16540 68 71 1534 16542
subst 16507 16508 16471 16539 16543
mulS 17 8
law 16545
subst 16503 16504 16471 16544 16546
= 16499 423
addS 5 1
law 16549
refl 16469
law 16551
subst 16548 15558 9 16550 16552
subst 16500 16501 16471 16547 16553
intro 16554
gen 16555
mp 16474 16498 16556
gen 16557
gen 16558
mp 75 16468 16559
intro 16560
= 16347 14551
imp 65 16562
all 16563
= 16353 48
ind 65
= 16359 1
* 0 5
= 1 16568
spec 49 1 1534
refl 48
law 16571
subst 16569 48 0 16570 16572
subst 16567 0 48 16573 16364
mp 16565 16566 16574
= 16394 1
= 16391 1
+ 64 5
* 6 17
= 1 16579
spec 62 1 1534
spec 61 5 16581
refl 14551
law 16583
subst 16580 14551 16578 16582 16584
= 16391 42
refl 16389
law 16587
subst 16586 59 64 1534 16588
subst 16577 16578 14551 16585 16589
subst 16576 16389 14551 16590 16397
intro 16591
gen 16592
mp 16564 16575 16593
gen 16594
mp 67 16561 16595
intro 16596
* 6 193
+ 16347 193
= 16598 16599
imp 61 16600
all 16601
+ 16353 0
= 14673 16603
ind 61
= 14677 1
+ 16359 0
= 1 16607
add0 16353
law 16609
refl 16603
law 16611
subst 16608 16603 16353 16610 16612
subst 14069 16353 16603 16613 16367
subst 16606 0 16603 16614 14681
mp 16604 16605 16615
* 168 6
= 16617 1
+ 12763 168
= 16619 1
+ 60 6
+ 69 5
+ 16622 168
= 16623 1
+ 60 5
s 16625
+ 16622 17
s 16627
= 16628 1
+ 16389 1
s 16630
+ 16391 5
s 16632
= 16633 1
+ 16389 193
+ 16391 6
= 16636 15560
refl 16635
law 16638
subst 16637 16389 16347 16400 16639
= 1 16636
addS 16389 1
law 16642
subst 16641 16635 16631 16643 16639
subst 16634 16635 16599 16640 16644
= 16628 193
+ 16622 1
+ 16405 5
= 16647 16648
+ 573 1
+ 16516 5
= 16650 16651
all 16652
spec 29 59 1534
spec 16653 1 16654
spec 16649 5 16655
refl 16626
law 16657
subst 16646 16625 16630 16656 16658
subst 16629 16631 16599 16645 16659
addS 60 5
law 16661
subst 16624 16626 16599 16660 16662
= 16619 15564
subst 16664 58 60 1534 14799
subst 16620 16621 16599 16663 16665
mulS 6 1
law 16667
subst 16618 14797 16599 16666 16668
intro 16669
gen 16670
mp 16602 16616 16671
gen 16672
mp 63 16597 16673
intro 16674
* 51 193
= 16676 193
imp 56 16677
all 16678
* 51 0
= 16680 0
ind 56
mul0 51
law 16683
mp 16681 16682 16684
* 51 6
= 16686 1
+ 55 51
+ 217 51
= 16689 1
+ 55 0
s 16691
+ 217 0
s 16693
= 16694 1
s 55
= 218 193
refl 16696
law 16698
subst 16697 55 1 1534 16699
= 16694 193
add0 55
law 16702
refl 16692
law 16704
subst 16701 16691 55 16703 16705
subst 16695 16696 193 16700 16706
addS 55 0
law 16708
subst 16690 16692 193 16707 16709
mulS 51 1
law 16711
subst 16687 16688 193 16710 16712
intro 16713
gen 16714
mp 16679 16685 16715
mp 57 16675 16716
intro 16717
= 9944 1
+ 16353 1
+ 16359 5
= 16721 1
= 16721 13
refl 16720
law 16724
subst 16723 16353 0 16364 16725
subst 16722 2 1 16333 16726
mulS 1 0
law 16728
subst 16719 16720 1 16727 16729
gen 16730
mp 54 16718 16731
intro 16732
* 0 193
= 16734 0
imp 49 16735
all 16736
* 0 0
= 16738 0
ind 49
mul0 0
law 16741
mp 16739 16740 16742
* 0 6
= 16744 1
+ 48 0
+ 16568 0
= 16747 1
add0 48
law 16749
subst 16748 48 0 1534 16750
mulS 0 1
law 16752
subst 16745 16746 0 16751 16753
intro 16754
gen 16755
mp 16737 16743 16756
mp 50 16733 16757
intro 16758
= 113 25
imp 16760 3201
= 128 8
= 127 5
imp 16762 16763
all 16764
spec 40 17 1534
spec 16765 5 16766
spec 16761 1 16767
= 135 1
= 15618 1
spec 14 5 1545
subst 16770 13 8 16771 1534
subst 16769 42 8 16772 15654
mp 36 16768 16773
intro 16774
gen 16775
gen 16776
gen 16777
mp 47 16759 16778
intro 16779
+ 17 193
= 16781 15558
imp 16782 37
imp 38 16783
all 16784
= 1553 1551
imp 16786 104
ind 38
subst 16313 1551 1 1557 1534
subst 3146 1553 1 16789 15577
intro 16790
mp 16787 16788 16791
= 15614 9
inj 25 8
law 16794
+ 112 6
= 16796 1
subst 16797 15558 9 16550 1534
= 1 16796
addS 17 1
law 16800
refl 16781
law 16802
subst 16799 16781 15614 16801 16803
subst 15616 16781 9 16798 16804
mp 16793 16795 16805
mp 36 1534 16806
intro 16807
intro 16808
gen 16809
mp 16785 16792 16810
gen 16811
gen 16812
mp 41 16780 16813
intro 16814
+ 112 18
= 16816 1
+ 3415 5
= 16818 1
+ 6652 1
+ 17 112
+ 16821 1
= 16822 10651
spec 9851 17 9852
spec 16823 1 16824
= 16818 13
spec 7648 5 7649
refl 19
law 16828
subst 16826 18 6652 16827 16829
subst 16819 16820 31 16825 16830
= 1 16818
+ 3415 1
= 16833 10650
spec 10675 5 10676
spec 16834 1 16835
subst 16832 19 20 16836 16829
subst 16817 19 31 16831 16837
gen 16838
gen 16839
gen 16840
mp 35 16815 16841
intro 16842
+ 17 13
+ 135 17
= 1 16845
spec 10675 1 10676
spec 9850 5 16847
refl 26
law 16849
subst 16846 26 16844 16848 16850
= 16816 113
refl 20
law 16853
subst 16852 8 13 10158 16854
subst 16817 16844 26 16851 16855
subst 16819 20 26 16856 16836
gen 16857
gen 16858
gen 16859
mp 30 16843 16860
intro 16861
+ 18 193
+ 17 15558
= 16863 16864
imp 21 16865
all 16866
+ 8 0
+ 5 1551
= 16868 16869
ind 21
+ 18 0
= 16872 1
= 18 25
= 1 1553
refl 1551
law 16876
subst 16875 1551 1 1557 16877
subst 16874 1 1551 16878 3732
add0 8
law 16880
subst 16873 8 16869 16879 16881
mp 16870 16871 16882
+ 3415 6
= 16884 1
s 19
s 16818
= 16887 1
s 20
s 16816
= 16890 1
+ 17 9
+ 112 287
= 16893 113
= 1 15572
subst 16895 15558 9 16550 15588
refl 16892
law 16897
subst 16894 9 15558 16896 16898
= 1 16893
addS 17 8
law 16901
subst 16900 16892 16889 16902 16898
subst 16891 16892 16864 16899 16903
= 16887 193
refl 16886
law 16906
subst 16905 19 20 1534 16907
subst 16888 16889 16864 16904 16908
addS 18 1
law 16910
subst 16885 16886 16864 16909 16911
intro 16912
gen 16913
mp 16867 16883 16914
gen 16915
gen 16916
mp 24 16862 16917
intro 16918
= 15558 12507
imp 14 16920
all 16921
= 1551 2
ind 14
+ 0 5
= 1 16925
refl 2
law 16927
subst 16926 2 1 16333 16928
subst 16311 1 2 16929 1557
mp 16923 16924 16930
= 287 1
s 13
= 1 12510
spec 11 1 1534
spec 10 5 16935
subst 16934 12507 16933 16936 12560
= 287 193
refl 9
law 16939
subst 16938 8 13 1534 16940
subst 16932 16933 12507 16937 16941
subst 15573 9 12507 16942 16550
intro 16943
gen 16944
mp 16922 16931 16945
gen 16946
mp 16 16919 16947
intro 16948
+ 6 193
s 15558
= 16950 16951
imp 10 16952
all 16953
+ 193 0
= 16955 1552
ind 10
+ 6 0
= 16958 1
subst 15509 1 1551 16878 15534
add0 193
law 16961
subst 16959 193 1552 16960 16962
mp 16956 16957 16963
+ 168 6
= 16965 1
s 7
s 12513
= 16968 1
s 9
s 287
= 16971 193
refl 16970
law 16973
subst 16972 9 15558 16896 16974
= 16968 193
refl 16967
law 16977
subst 16976 7 9 1534 16978
subst 16969 16970 16951 16975 16979
addS 6 1
law 16981
subst 16966 16967 16951 16980 16982
intro 16983
gen 16984
mp 16954 16964 16985
gen 16986
mp 12 16949 16987
intro 16988
+ 0 193
= 16990 193
imp 3 16991
all 16992
+ 0 0
= 16994 0
ind 3
add0 0
law 16997
mp 16995 16996 16998
+ 0 6
= 17000 1
s 2
s 16925
= 17003 193
refl 17002
law 17005
subst 17004 2 1 1534 17006
addS 0 1
law 17008
subst 17001 17002 193 17007 17009
intro 17010
gen 17011
mp 16993 16999 17012
mp 4 16989 17013"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 5
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 8 result1
    (link Peanis.Theory.pa target part1.rest 2 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 1 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ n4)) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = (n1 + (Nat.succ 0))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ n4)) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1))))))))) → (∃ n2 : Nat, ((n0 + n2) = (n1 + (Nat.succ 0))))))) :=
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
