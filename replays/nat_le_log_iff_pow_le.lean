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
v n0
+ 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
= 3 0
imp 11 7
v n4
+ 13 3
= 14 1
imp 15 7
all 16
imp 17 7
imp 18 11
= 5 0
imp 20 11
= 4 13
imp 22 7
all 23
imp 24 7
+ 1 3
v n2
= 26 27
imp 28 7
all 29
imp 30 7
* 1 5
s 32
= 4 33
imp 34 7
all 35
imp 36 7
* 3 33
+ 38 1
= 27 39
imp 40 7
all 41
imp 42 7
imp 43 7
imp 37 44
imp 45 7
s 27
+ 47 3
v n6
= 48 49
imp 50 7
all 51
imp 52 7
s 5
+ 54 3
v n3
* 47 56
s 57
= 55 58
imp 59 7
all 60
imp 61 7
* 3 58
+ 63 5
= 13 64
imp 65 7
all 66
imp 67 7
imp 68 7
imp 62 69
imp 70 7
v n9
* 5 72
s 73
+ 74 3
s 47
* 76 56
s 77
= 75 78
imp 79 7
all 80
imp 81 7
* 3 78
+ 83 73
= 13 84
imp 85 7
all 86
imp 87 7
imp 88 7
imp 82 89
imp 90 7
imp 71 91
imp 53 92
all 93
all 94
s 56
+ 96 3
s 13
* 98 5
s 99
= 97 100
imp 101 7
all 102
imp 103 7
* 3 100
+ 105 56
= 27 106
imp 107 7
all 108
imp 109 7
imp 110 7
imp 104 111
imp 112 7
imp 113 7
imp 95 114
imp 115 7
imp 116 7
imp 46 117
imp 118 7
imp 119 7
all 120
imp 121 7
imp 122 7
all 123
imp 124 7
+ 5 3
= 126 56
imp 127 7
all 128
imp 129 7
v n5
* 5 131
= 97 132
imp 133 7
all 134
imp 135 7
imp 136 7
imp 130 137
imp 138 7
imp 139 7
imp 125 140
imp 141 7
imp 142 7
all 143
imp 144 7
imp 31 145
imp 25 146
imp 147 7
imp 21 148
imp 149 7
imp 150 7
imp 19 151
imp 152 7
+ 56 3
= 154 5
imp 155 7
all 156
imp 157 7
imp 153 158
all 159
v n7
= 48 161
imp 162 7
all 163
imp 164 7
v n8
* 5 166
s 167
+ 168 3
= 169 78
imp 170 7
all 171
imp 172 7
+ 83 167
= 13 174
imp 175 7
all 176
imp 177 7
imp 178 7
imp 173 179
imp 180 7
imp 71 181
imp 165 182
all 183
all 184
s 131
* 186 5
s 187
= 97 188
imp 189 7
all 190
imp 191 7
* 3 188
+ 193 56
= 27 194
imp 195 7
all 196
imp 197 7
imp 198 7
imp 192 199
imp 200 7
imp 201 7
imp 185 202
imp 203 7
imp 204 7
imp 46 205
imp 206 7
imp 207 7
all 208
imp 209 7
imp 210 7
all 211
imp 212 7
= 126 27
imp 214 7
all 215
imp 216 7
imp 213 217
all 218
imp 160 219
imp 219 160
imp 221 7
imp 220 222
imp 223 7
imp 12 224
all 225
all 226
imp 10 227
all 228"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
= 7 17
imp 289 89
all 290
imp 291 89
= 25 51
imp 293 89
all 294
imp 295 89
= 0 0
imp 296 297
imp 191 297
= 217 17
imp 300 89
all 301
imp 302 89
+ 51 1
= 304 5
imp 305 89
all 306
imp 307 89
v n7
* 5 309
s 310
+ 311 1
= 312 258
imp 313 89
all 314
imp 315 89
+ 263 310
= 127 317
imp 318 89
all 319
imp 320 89
imp 321 89
imp 316 322
imp 323 89
imp 251 324
imp 236 325
all 326
all 327
s 112
+ 329 1
= 330 219
imp 331 89
all 332
imp 333 89
+ 224 112
= 17 335
imp 336 89
all 337
imp 338 89
imp 339 89
imp 334 340
imp 341 89
imp 342 89
imp 328 343
imp 344 89
imp 345 89
imp 232 346
imp 347 89
imp 348 89
all 349
imp 350 89
imp 351 89
all 352
imp 353 89
* 5 112
= 169 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 204 360
imp 361 89
imp 362 89
imp 354 363
imp 364 89
imp 365 89
all 366
imp 367 89
imp 308 368
imp 303 369
imp 370 89
imp 299 371
imp 372 89
imp 373 89
imp 298 374
imp 375 89
imp 292 376
all 377
all 378
= 217 112
imp 380 89
all 381
imp 382 89
= 304 17
imp 384 89
all 385
imp 386 89
= 113 51
imp 388 89
all 389
imp 390 89
imp 391 191
= 5 0
imp 393 191
v n6
= 169 395
imp 396 89
all 397
imp 398 89
v n8
* 5 400
s 401
+ 402 1
= 403 258
imp 404 89
all 405
imp 406 89
+ 263 401
= 127 408
imp 409 89
all 410
imp 411 89
imp 412 89
imp 407 413
imp 414 89
imp 251 415
imp 399 416
all 417
all 418
s 127
* 420 5
s 421
= 330 422
imp 423 89
all 424
imp 425 89
* 1 422
+ 427 112
= 17 428
imp 429 89
all 430
imp 431 89
imp 432 89
imp 426 433
imp 434 89
imp 435 89
imp 419 436
imp 437 89
imp 438 89
imp 232 439
imp 440 89
imp 441 89
all 442
imp 443 89
imp 444 89
all 445
imp 446 89
= 8 112
imp 448 89
all 449
imp 450 89
* 5 127
= 330 452
imp 453 89
all 454
imp 455 89
imp 456 89
imp 451 457
imp 458 89
imp 459 89
imp 447 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 387 465
imp 383 466
imp 467 89
imp 394 468
imp 469 89
imp 470 89
imp 392 471
imp 472 89
imp 473 465
imp 387 474
imp 383 475
all 476
all 477
all 478
= 304 6
imp 480 89
all 481
imp 482 89
all 483
imp 200 292
all 485
all 486
imp 186 89
imp 488 204
all 489
all 490
= 217 127
imp 492 89
all 493
imp 494 89
= 304 112
imp 496 89
all 497
imp 498 89
= 128 51
imp 500 89
all 501
imp 502 89
imp 503 393
= 17 0
imp 505 393
= 169 309
imp 507 89
all 508
imp 509 89
v n9
* 5 511
s 512
+ 513 1
= 514 258
imp 515 89
all 516
imp 517 89
+ 263 512
= 127 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 518 524
imp 525 89
imp 251 526
imp 510 527
all 528
all 529
s 252
* 531 5
s 532
= 330 533
imp 534 89
all 535
imp 536 89
* 1 533
+ 538 112
= 17 539
imp 540 89
all 541
imp 542 89
imp 543 89
imp 537 544
imp 545 89
imp 546 89
imp 530 547
imp 548 89
imp 549 89
imp 232 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 555 89
all 556
imp 557 89
= 8 127
imp 559 89
all 560
imp 561 89
+ 420 1
= 563 253
imp 564 89
all 565
imp 566 89
imp 567 89
imp 562 568
imp 569 89
imp 570 89
imp 558 571
imp 572 89
imp 573 89
all 574
imp 575 89
imp 499 576
imp 495 577
imp 578 89
imp 506 579
imp 580 89
imp 581 89
imp 504 582
imp 583 89
imp 456 584
imp 451 585
imp 447 586
imp 499 587
imp 495 588
all 589
all 590
all 591
all 592
= 563 531
imp 594 89
all 595
imp 596 89
+ 421 112
= 598 252
* 420 1
+ 600 17
= 601 252
imp 602 204
imp 599 603
imp 597 604
all 605
all 606
all 607
all 608
all 609
all 610
= 169 329
imp 612 89
all 613
imp 614 89
* 329 1
+ 616 17
= 617 127
imp 618 89
all 619
imp 620 89
imp 621 89
imp 615 622
imp 623 89
= 7 329
imp 625 89
all 626
imp 627 89
+ 616 5
= 629 127
imp 630 89
all 631
imp 632 89
imp 633 89
imp 628 634
imp 635 89
imp 636 104
imp 624 637
all 638
all 639
all 640
all 641
* 238 1
+ 643 5
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 242 649
imp 650 89
imp 251 651
all 652
all 653
all 654
all 655
* 329 127
s 657
= 169 658
imp 659 89
all 660
imp 661 89
* 1 658
+ 663 17
= 252 664
imp 665 89
all 666
imp 667 89
imp 668 89
imp 662 669
imp 670 89
= 7 658
imp 672 89
all 673
imp 674 89
+ 663 5
= 252 676
imp 677 89
all 678
imp 679 89
imp 680 89
imp 675 681
imp 682 89
imp 683 104
imp 671 684
all 685
all 686
all 687
all 688
all 689
* 5 395
s 691
+ 692 1
= 693 258
imp 694 89
all 695
imp 696 89
+ 263 691
= 127 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 697 703
imp 704 89
imp 251 705
imp 236 706
all 707
all 708
imp 709 343
imp 710 89
imp 711 89
imp 232 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 717 89
all 718
imp 719 89
= 1 51
imp 720 721
all 722
all 723
= 629 17
imp 725 89
all 726
imp 727 89
imp 728 89
imp 628 729
imp 730 89
imp 731 89
all 732
imp 733 89
all 734
all 735
imp 651 251
all 737
all 738
all 739
all 740
imp 251 89
all 742
imp 743 89
all 744
all 745
all 746
s 395
= 169 748
imp 749 89
all 750
imp 751 89
imp 752 325
all 753
all 754
s 420
* 756 5
s 757
= 330 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 112
= 17 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
imp 771 89
imp 755 772
imp 773 89
imp 774 89
imp 232 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 510 416
all 784
all 785
imp 786 547
imp 787 89
imp 788 89
imp 232 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 794 89
all 795
imp 796 89
* 1 112
= 5 798
imp 799 89
imp 797 800
imp 801 89
imp 802 89
all 803
imp 804 89
imp 783 805
all 806
all 807
all 808
= 304 69
imp 810 89
all 811
imp 812 89
imp 308 813
imp 387 814
all 815
all 816
imp 399 325
all 818
all 819
imp 820 436
imp 821 89
imp 822 89
imp 232 823
imp 824 89
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 831 308
all 832
all 833
imp 308 834
all 835
= 563 112
imp 837 89
all 838
imp 839 89
s 146
+ 841 1
= 842 148
imp 843 89
all 844
imp 845 89
imp 108 846
imp 387 847
imp 840 848
all 849
all 850
all 851
all 852
imp 391 393
imp 191 393
= 169 452
imp 856 89
all 857
imp 858 89
imp 859 89
imp 204 860
imp 861 89
imp 862 89
imp 797 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 308 868
imp 383 869
imp 870 89
imp 855 871
imp 872 89
imp 873 89
imp 854 874
imp 875 89
imp 831 876
imp 383 877
all 878
all 879
all 880
* 112 1
= 882 17
imp 883 89
all 884
imp 885 89
= 882 69
imp 887 89
all 888
imp 889 89
imp 886 890
all 891
all 892
all 893
imp 173 108
all 895
all 896
= 25 69
imp 898 89
all 899
imp 900 89
imp 308 901
all 902
all 903
= 59 17
imp 905 89
all 906
imp 907 89
imp 451 908
imp 308 909
all 910
imp 121 89
imp 911 912
imp 913 89
imp 914 89
imp 308 915
imp 916 89
imp 917 89
all 918
imp 919 89
all 920
all 921
imp 308 197
all 923
* 5 5
* 5 925
s 926
= 58 927
imp 928 89
all 929
imp 930 89
imp 308 931
all 932
* 112 17
* 934 59
* 148 70
= 935 936
all 937
all 938
all 939
all 940
= 304 127
imp 942 89
all 943
imp 944 89
= 59 252
imp 946 89
all 947
imp 948 89
imp 562 949
imp 308 950
all 951
= 25 112
imp 953 89
all 954
imp 955 89
* 168 252
s 957
* 958 5
* 329 252
s 960
* 961 1
s 962
= 959 963
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 292 970
imp 956 971
imp 952 972
imp 945 973
all 974
all 975
all 976
all 977
s 70
* 5 979
+ 980 1
* 17 981
s 982
s 69
* 984 979
= 983 985
all 986
all 987
all 988
= 59 112
imp 990 89
all 991
imp 992 89
imp 204 993
imp 308 994
all 995
= 7 112
imp 997 89
all 998
imp 999 89
* 6 127
s 1001
* 1002 1
* 658 17
s 1004
= 1003 1005
imp 1006 89
all 1007
imp 1008 89
imp 1000 1009
all 1010
imp 1011 89
all 1012
imp 1013 89
imp 996 1014
imp 387 1015
all 1016
all 1017
s 616
+ 934 5
* 1019 1020
+ 17 1021
* 1 1020
+ 1023 17
* 1024 329
+ 1025 5
= 1022 1026
all 1027
all 1028
all 1029
all 1030
* 658 1
= 1032 5
imp 1033 89
all 1034
imp 1035 89
+ 252 5
= 1037 664
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 662 1042
imp 1043 89
imp 1036 1044
imp 671 1045
all 1046
all 1047
all 1048
all 1049
all 1050
= 59 127
imp 1052 89
all 1053
imp 1054 89
imp 451 1055
imp 308 1056
all 1057
= 5 664
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 662 1063
imp 1064 89
= 169 252
imp 1066 89
all 1067
imp 1068 89
* 168 395
s 1070
= 7 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 5
= 309 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1075 1082
imp 1083 89
= 112 1077
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 1075 1089
imp 1090 89
imp 1084 1091
imp 1069 1092
all 1093
all 1094
imp 1095 89
imp 1065 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 451 1101
imp 1058 1102
imp 499 1103
all 1104
all 1105
all 1106
all 1107
imp 251 562
all 1109
all 1110
all 1111
all 1112
= 128 5
imp 1114 89
all 1115
imp 1116 89
* 168 127
s 1118
= 7 1119
imp 1120 89
all 1121
imp 1122 89
* 1 1119
+ 1124 5
= 112 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1123 1130
imp 1131 89
imp 1084 1132
imp 1069 1133
all 1134
all 1135
imp 1136 89
all 1137
imp 1138 89
imp 1117 1139
imp 911 1140
imp 308 1141
all 1142
all 1143
all 1144
all 1145
* 168 309
s 1147
= 7 1148
imp 1149 89
all 1150
imp 1151 89
* 1 1148
+ 1153 5
= 400 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1152 1159
imp 1160 89
imp 1161 251
imp 399 1162
all 1163
all 1164
imp 1165 89
imp 435 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
all 1174
all 1175
all 1176
all 1177
* 168 400
s 1179
= 7 1180
imp 1181 89
all 1182
imp 1183 89
* 1 1180
+ 1185 5
= 511 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
imp 1193 1084
imp 1069 1194
all 1195
all 1196
= 169 112
imp 1198 89
all 1199
imp 1200 89
= 252 1125
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1123 1206
imp 1207 89
imp 1208 1084
imp 1201 1209
imp 1197 1210
all 1211
all 1212
all 1213
all 1214
all 1215
all 1216
all 1217
* 112 252
s 1219
+ 1220 1
= 1221 758
imp 1222 89
all 1223
imp 1224 89
+ 763 1219
= 17 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1225 1231
imp 1232 89
imp 1233 89
imp 755 1234
imp 1235 89
imp 1236 89
imp 232 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 831 1245
all 1246
all 1247
all 1248
= 217 5
imp 1250 89
all 1251
imp 1252 89
= 6 0
imp 1254 191
= 304 168
imp 1256 89
all 1257
imp 1258 89
= 8 329
imp 1260 89
all 1261
imp 1262 89
s 329
+ 1264 1
= 1265 452
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 447 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1259 1278
imp 383 1279
imp 1280 89
imp 1255 1281
imp 1282 89
imp 1283 89
imp 392 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
all 1289
imp 1253 1290
all 1291
= 8 51
imp 1293 89
all 1294
imp 1295 89
imp 1296 297
imp 297 297
= 304 0
imp 1299 89
all 1300
imp 1301 89
= 8 0
imp 1303 89
all 1304
imp 1305 89
* 5 17
= 304 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1306 1312
imp 1313 89
imp 1314 89
imp 720 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1302 1320
imp 1253 1321
imp 1322 89
imp 1298 1323
imp 1324 89
imp 1325 89
imp 1297 1326
imp 1327 89
all 1328
imp 296 376
all 1330
all 1331
imp 473 89
all 1333
imp 1334 89
all 1335
all 1336
= 70 5
imp 1338 89
all 1339
imp 1340 89
imp 192 108
imp 1341 1342
all 1343
all 1344
imp 831 89
all 1346
imp 1347 89
all 1348
all 1349
= 563 533
imp 1351 89
all 1352
imp 1353 89
+ 538 127
= 17 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
imp 1354 1360
imp 1361 89
imp 1362 89
imp 786 1363
imp 1364 89
imp 1365 89
imp 232 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 797 104
imp 1374 1375
all 1376
all 1377
all 1378
all 1379
imp 399 527
all 1381
all 1382
imp 1383 436
imp 1384 89
imp 1385 89
imp 232 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
+ 400 395
= 169 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 527
all 1400
all 1401
* 252 112
s 1403
+ 1404 1
+ 395 127
s 1406
* 1407 5
s 1408
= 1405 1409
imp 1410 89
all 1411
imp 1412 89
* 1 1409
+ 1414 1403
= 17 1415
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1413 1420
imp 1421 89
imp 1422 89
imp 1402 1423
imp 1424 89
imp 1425 89
imp 232 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1394 1434
all 1435
all 1436
imp 831 1437
all 1438
all 1439
all 1440
= 169 400
imp 1442 89
all 1443
imp 1444 89
imp 1445 527
all 1446
all 1447
* 748 5
s 1449
= 563 1450
imp 1451 89
all 1452
imp 1453 89
* 1 1450
+ 1455 127
= 17 1456
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 1454 1461
imp 1462 89
imp 1463 89
imp 1448 1464
imp 1465 89
imp 1466 89
imp 232 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 558 1341
imp 1475 1476
imp 132 1477
all 1478
all 1479
all 1480
all 1481
all 1482
= 304 252
imp 1484 89
all 1485
imp 1486 89
imp 558 108
imp 1475 1488
imp 132 1489
imp 1487 1490
all 1491
all 1492
all 1493
all 1494
all 1495
= 217 252
imp 1497 89
all 1498
imp 1499 89
+ 252 1
= 1501 51
imp 1502 89
all 1503
imp 1504 89
imp 1505 505
= 112 0
imp 1507 505
v n10
* 5 1509
s 1510
+ 1511 1
= 1512 258
imp 1513 89
all 1514
imp 1515 89
+ 263 1510
= 127 1517
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
imp 1516 1522
imp 1523 89
imp 251 1524
imp 1445 1525
all 1526
all 1527
= 330 1450
imp 1529 89
all 1530
imp 1531 89
+ 1455 112
= 17 1533
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
imp 1532 1538
imp 1539 89
imp 1540 89
imp 1528 1541
imp 1542 89
imp 1543 89
imp 232 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
= 8 252
imp 1553 89
all 1554
imp 1555 89
+ 531 1
= 1557 691
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
imp 1556 1562
imp 1563 89
imp 1564 89
imp 1552 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 945 1570
imp 1500 1571
imp 1572 89
imp 1508 1573
imp 1574 89
imp 1575 89
imp 1506 1576
imp 1577 89
imp 1394 562
imp 956 1579
imp 1578 1580
imp 945 1581
imp 1500 1582
all 1583
all 1584
all 1585
all 1586
all 1587
imp 1306 191
all 1589
imp 473 191
imp 391 1591
all 1592
all 1593
all 1594
all 1582
all 1596
all 1597
all 1598
all 1599
= 330 17
imp 1601 89
all 1602
imp 1603 89
= 563 5
imp 1605 89
all 1606
imp 1607 89
imp 1394 1608
imp 1604 1609
imp 1578 1610
imp 945 1611
imp 1500 1612
all 1613
all 1614
all 1615
all 1616
all 1617
imp 562 956
imp 1394 1619
imp 1578 1620
imp 1500 1621
all 1622
all 1623
all 1624
all 1625
all 1626
imp 797 204
all 1628
imp 503 191
= 330 253
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
imp 451 1635
imp 1636 89
imp 1637 89
imp 1394 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 387 1643
imp 495 1644
imp 1645 89
imp 394 1646
imp 1647 89
imp 1648 89
imp 1630 1649
imp 1650 89
imp 1651 121
all 1652
imp 1629 1653
imp 1653 1629
hyp
imp 1505 191
imp 505 191
imp 399 1525
all 1659
all 1660
imp 1661 436
imp 1662 89
imp 1663 89
imp 232 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
= 563 691
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 562 1677
imp 1678 89
imp 1679 89
imp 1672 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 499 1685
imp 1500 1686
imp 1687 89
imp 1658 1688
imp 1689 89
imp 1690 89
imp 1657 1691
imp 1692 89
imp 1693 89
all 1694
+ 395 1
= 1696 51
imp 1697 89
all 1698
imp 1699 89
imp 1700 191
= 217 395
imp 1702 89
all 1703
imp 1704 89
v n11
* 5 1706
s 1707
+ 1708 1
= 1709 258
imp 1710 89
all 1711
imp 1712 89
+ 263 1707
= 127 1714
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
imp 1713 1719
imp 1720 89
imp 251 1721
imp 399 1722
all 1723
all 1724
imp 1725 436
imp 1726 89
imp 1727 89
imp 232 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
= 330 310
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 451 1741
imp 1742 89
imp 1743 89
imp 1736 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 387 1749
imp 1705 1750
imp 1751 89
imp 394 1752
imp 1753 89
imp 1754 89
imp 1701 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
spec 1336 112 1656
spec 1760 5 1761
imp 1700 393
imp 1507 393
imp 510 1722
all 1765
all 1766
imp 1767 547
imp 1768 89
imp 1769 89
imp 232 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
= 1557 310
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
imp 1556 1783
imp 1784 89
imp 1785 89
imp 1778 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 945 1791
imp 1705 1792
imp 1793 89
imp 1764 1794
imp 1795 89
imp 1796 89
imp 1763 1797
imp 1798 89
= 1501 17
imp 1800 89
all 1801
imp 1802 89
= 169 511
imp 1804 89
all 1805
imp 1806 89
imp 1807 1525
all 1808
all 1809
s 309
* 1811 5
s 1812
= 330 1813
imp 1814 89
all 1815
imp 1816 89
* 1 1813
+ 1818 112
= 17 1819
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
imp 1817 1824
imp 1825 89
imp 1826 89
imp 1810 1827
imp 1828 89
imp 1829 89
imp 232 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 562
imp 1803 1839
imp 1799 1840
imp 945 1841
+ 309 1
= 1843 51
imp 1844 89
all 1845
imp 1846 89
imp 1847 505
= 127 0
imp 1849 505
= 217 309
imp 1851 89
all 1852
imp 1853 89
v n12
* 5 1855
s 1856
+ 1857 1
= 1858 258
imp 1859 89
all 1860
imp 1861 89
+ 263 1856
= 127 1863
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
imp 1862 1868
imp 1869 89
imp 251 1870
imp 1445 1871
all 1872
all 1873
imp 1874 1541
imp 1875 89
imp 1876 89
imp 232 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
= 8 395
imp 1886 89
all 1887
imp 1888 89
+ 748 1
= 1890 401
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 1889 1895
imp 1896 89
imp 1897 89
imp 1885 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1487 1903
imp 1854 1904
imp 1905 89
imp 1850 1906
imp 1907 89
imp 1908 89
imp 1848 1909
imp 1910 89
imp 1736 1556
imp 956 1912
imp 1911 1913
imp 1487 1914
all 1915
= 304 395
imp 1917 89
all 1918
imp 1919 89
+ 400 1
= 1921 51
imp 1922 89
all 1923
imp 1924 89
imp 1925 505
= 252 0
imp 1927 505
= 217 400
imp 1929 89
all 1930
imp 1931 89
v n13
* 5 1933
s 1934
+ 1935 1
= 1936 258
imp 1937 89
all 1938
imp 1939 89
+ 263 1934
= 127 1941
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
imp 1940 1946
imp 1947 89
imp 251 1948
imp 1445 1949
all 1950
all 1951
imp 1952 1541
imp 1953 89
imp 1954 89
imp 232 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
= 8 309
imp 1964 89
all 1965
imp 1966 89
+ 1811 1
= 1968 512
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 1967 1973
imp 1974 89
imp 1975 89
imp 1963 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 1920 1981
imp 1932 1982
imp 1983 89
imp 1928 1984
imp 1985 89
imp 1986 89
imp 1926 1987
imp 1988 89
imp 399 1871
all 1990
all 1991
imp 1992 436
imp 1993 89
imp 1994 89
imp 232 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 2003 1889
imp 956 2004
imp 1989 2005
imp 1920 2006
all 2007
all 2008
+ 511 1
= 2010 51
imp 2011 89
all 2012
imp 2013 89
imp 2014 505
= 217 511
imp 2016 89
all 2017
imp 2018 89
v n14
* 5 2020
s 2021
+ 2022 1
= 2023 258
imp 2024 89
all 2025
imp 2026 89
+ 263 2021
= 127 2028
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
imp 2027 2033
imp 2034 89
imp 251 2035
imp 1445 2036
all 2037
all 2038
imp 2039 1541
imp 2040 89
imp 2041 89
imp 232 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
= 1557 1510
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
imp 1556 2055
imp 2056 89
imp 2057 89
imp 2050 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 945 2063
imp 2019 2064
imp 2065 89
imp 1508 2066
imp 2067 89
imp 2068 89
imp 2015 2069
imp 2070 89
imp 399 1949
all 2072
all 2073
imp 2074 436
imp 2075 89
imp 2076 89
imp 232 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 562
imp 956 2086
imp 2071 2087
imp 945 2088
all 2089
all 2090
all 2091
spec 1599 127 1656
spec 2092 17 2093
spec 2009 1 2094
spec 1916 112 2095
spec 1842 5 2096
= 0 17
imp 2098 89
= 2 112
imp 2100 89
all 2101
imp 2102 89
= 0 1
imp 2104 89
imp 2105 308
imp 97 2106
spec 210 0 1656
spec 2107 17 2108
spec 97 17 1656
mp 2103 2109 2110
refl 0
law 2112
subst 191 0 17 1656 2113
mp 505 1656 2114
intro 2115
mp 2099 2111 2116
mp 499 2097 2117
mp 1693 2118 1656
imp 1507 191
imp 1736 1786
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 945 2125
imp 1705 2126
imp 2127 89
imp 2120 2128
imp 2129 89
imp 2130 89
imp 1701 2131
imp 2132 89
= 1501 5
imp 2134 89
all 2135
imp 2136 89
imp 2133 2137
spec 2138 1 1656
mp 1693 2139 1656
mp 1117 2119 2140
mp 1475 2141 1656
mp 956 1656 2142
intro 2143
gen 2144
mp 1695 1762 2145
intro 2146
dne 2147
intro 2148
gen 2149
intro 2150
mp 1655 1656 2151
imp 1448 1541
imp 2153 89
imp 2154 89
imp 232 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 1672 89
all 2166
imp 2167 89
spec 1349 112 1656
spec 2168 17 2169
= 128 17
imp 2171 89
all 2172
imp 2173 89
imp 1505 393
imp 510 1525
all 2176
all 2177
imp 2178 547
imp 2179 89
imp 2180 89
imp 232 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 1680
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 499 2194
imp 1500 2195
imp 2196 89
imp 506 2197
imp 2198 89
imp 2199 89
imp 2175 2200
imp 2201 89
imp 1700 505
imp 1445 1722
all 2204
all 2205
imp 2206 1541
imp 2207 89
imp 2208 89
imp 232 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 1786
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 945 2222
imp 1705 2223
imp 2224 89
imp 1508 2225
imp 2226 89
imp 2227 89
imp 2203 2228
imp 2229 89
= 1501 112
imp 2231 89
all 2232
imp 2233 89
imp 562 2234
imp 1838 2235
imp 2230 2236
imp 1705 2237
imp 1847 1507
imp 1849 1507
imp 1807 1871
all 2241
all 2242
imp 2243 1827
imp 2244 89
imp 2245 89
imp 232 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 1898
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 1487 2259
imp 1854 2260
imp 2261 89
imp 2240 2262
imp 2263 89
imp 2264 89
imp 2239 2265
imp 2266 89
= 25 127
imp 2268 89
all 2269
imp 2270 89
imp 1556 2271
imp 1736 2272
imp 2267 2273
imp 1854 2274
all 2275
imp 1889 956
imp 2003 2277
imp 1989 2278
imp 1932 2279
all 2280
all 2281
imp 2085 1619
imp 2071 2283
imp 2019 2284
all 2285
all 2286
all 2287
spec 1626 127 1656
spec 2288 17 2289
spec 2282 5 2290
spec 2276 112 2291
spec 2238 1 2292
mp 1500 2293 1656
mp 2202 2294 1656
mp 2163 2295 1656
spec 1839 1 1656
mp 2163 2297 1656
mp 451 2296 2298
mp 2174 1656 2299
intro 2300
gen 2301
mp 2165 2170 2302
intro 2303
dne 2304
intro 2305
gen 2306
intro 2307
mp 1654 2152 2308
intro 2309
intro 2310
gen 2311
gen 2312
intro 2313
gen 2314
intro 2315
imp 1604 89
imp 1608 89
imp 2318 562
spec 490 17 1656
spec 2319 5 2320
= 563 127
imp 2322 89
all 2323
imp 2324 89
spec 181 112 1656
= 1557 17
imp 2327 89
all 2328
imp 2329 89
= 1557 5
imp 2331 89
all 2332
imp 2333 89
imp 108 2334
imp 2330 2335
= 1890 17
imp 2337 89
all 2338
imp 2339 89
= 1890 5
imp 2341 89
all 2342
imp 2343 89
imp 108 2344
imp 2340 2345
all 2346
spec 125 329 1656
spec 2347 1 2348
spec 2336 112 2349
imp 1700 1507
imp 1807 1722
all 2352
all 2353
imp 2354 1827
imp 2355 89
imp 2356 89
imp 232 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
= 1890 310
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
imp 1889 2370
imp 2371 89
imp 2372 89
imp 2365 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 1487 2378
imp 1705 2379
imp 2380 89
imp 2240 2381
imp 2382 89
imp 2383 89
imp 2351 2384
imp 2385 89
imp 2189 2334
imp 840 2387
imp 2386 2388
imp 1487 2389
imp 1705 2390
imp 1847 1849
imp 1927 1849
= 169 1509
imp 2394 89
all 2395
imp 2396 89
imp 2397 1871
all 2398
all 2399
s 400
* 2401 5
s 2402
= 330 2403
imp 2404 89
all 2405
imp 2406 89
* 1 2403
+ 2408 112
= 17 2409
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
imp 2407 2414
imp 2415 89
imp 2416 89
imp 2400 2417
imp 2418 89
imp 2419 89
imp 232 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
= 1968 401
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 1967 2433
imp 2434 89
imp 2435 89
imp 2428 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 1920 2441
imp 1854 2442
imp 2443 89
imp 2393 2444
imp 2445 89
imp 2446 89
imp 2392 2447
imp 2448 89
imp 1736 2344
imp 2330 2450
imp 2449 2451
imp 1920 2452
imp 1854 2453
all 2454
= 304 309
imp 2456 89
all 2457
imp 2458 89
= 395 0
imp 2460 505
= 8 400
imp 2462 89
all 2463
imp 2464 89
+ 2401 1
= 2466 512
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2465 2471
imp 2472 89
imp 2473 89
imp 1963 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2459 2479
imp 1932 2480
imp 2481 89
imp 2461 2482
imp 2483 89
imp 2484 89
imp 1926 2485
imp 2486 89
= 1968 5
imp 2488 89
all 2489
imp 2490 89
imp 2003 2491
imp 1604 2492
imp 2487 2493
imp 2459 2494
imp 1932 2495
all 2496
all 2497
imp 2085 1608
imp 1604 2499
imp 2071 2500
imp 945 2501
imp 2019 2502
all 2503
all 2504
all 2505
spec 1617 127 1656
spec 2506 112 2507
spec 2498 17 2508
spec 2455 5 2509
spec 2391 1 2510
mp 1500 2511 1656
imp 108 308
imp 387 2513
all 2514
spec 125 51 1656
spec 2515 1 2516
spec 2514 112 2517
imp 2189 308
imp 1736 308
all 2520
spec 835 127 1656
= 304 216
imp 2523 89
all 2524
imp 2525 89
imp 1253 308
imp 2526 2527
spec 2515 216 2516
spec 2528 127 2529
spec 102 51 1656
mp 2526 2530 2531
mp 1500 2532 1656
mp 1487 2522 2533
spec 2521 5 2534
spec 2519 1 2535
mp 1394 2536 1656
mp 308 2518 2537
mp 562 2538 1656
mp 945 2512 2539
mp 1578 2540 1656
mp 1604 2541 1656
mp 1394 2542 1656
mp 1608 2350 2543
mp 562 2544 1656
mp 2325 2326 2545
intro 2546
mp 2317 2321 2547
intro 2548
intro 2549
intro 2550
intro 2551
gen 2552
gen 2553
gen 2554
gen 2555
gen 2556
mp 1627 2316 2557
intro 2558
imp 1849 191
imp 1736 2373
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 1487 2565
imp 1705 2566
imp 2567 89
imp 2560 2568
imp 2569 89
imp 2570 89
imp 1701 2571
imp 2572 89
imp 2573 2565
imp 1487 2574
imp 1705 2575
imp 1847 191
= 330 401
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 451 2582
imp 2583 89
imp 2584 89
imp 2003 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 387 2590
imp 1854 2591
imp 2592 89
imp 394 2593
imp 2594 89
imp 2595 89
imp 2577 2596
imp 2597 89
imp 2598 2590
imp 387 2599
imp 1854 2600
all 2601
spec 478 127 1656
spec 2602 112 2603
spec 2576 17 2604
mp 1500 2605 1656
mp 945 2606 1656
mp 1578 2607 1656
+ 691 1
= 2609 17
imp 2610 89
all 2611
imp 2612 89
* 17 309
= 1890 2614
imp 2615 89
all 2616
imp 2617 89
+ 2614 1
= 2619 5
imp 2620 89
all 2621
imp 2622 89
imp 2623 2344
imp 2618 2624
= 1968 17
imp 2626 89
all 2627
imp 2628 89
imp 108 2491
imp 2629 2630
all 2631
* 1 252
spec 125 420 1656
spec 2632 2633 2634
spec 2625 5 2635
mp 1561 2636 1656
imp 2178 1363
imp 2638 89
imp 2639 89
imp 232 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
= 169 2401
imp 2649 89
all 2650
imp 2651 89
imp 2652 1525
all 2653
all 2654
* 112 400
s 2656
+ 2657 1
s 748
* 2659 5
s 2660
= 2658 2661
imp 2662 89
all 2663
imp 2664 89
* 1 2661
+ 2666 2656
= 17 2667
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
imp 2665 2672
imp 2673 89
imp 2674 89
imp 2655 2675
imp 2676 89
imp 2677 89
imp 232 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
= 1557 127
imp 2687 89
all 2688
imp 2689 89
s 511
= 169 2691
imp 2692 89
all 2693
imp 2694 89
imp 2695 1722
all 2696
all 2697
* 127 511
s 2699
+ 2700 1
s 1811
* 2702 5
s 2703
= 2701 2704
imp 2705 89
all 2706
imp 2707 89
* 1 2704
+ 2709 2699
= 17 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2708 2715
imp 2716 89
imp 2717 89
imp 2698 2718
imp 2719 89
imp 2720 89
imp 232 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2217 2623
imp 2729 2730
imp 2690 2731
imp 2459 2732
= 304 400
imp 2734 89
all 2735
imp 2736 89
= 1890 252
imp 2738 89
all 2739
imp 2740 89
s 1509
= 169 2742
imp 2743 89
all 2744
imp 2745 89
imp 2746 1871
all 2747
all 2748
s 2401
* 2750 5
s 2751
= 563 2752
imp 2753 89
all 2754
imp 2755 89
* 1 2752
+ 2757 127
= 17 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2756 2763
imp 2764 89
imp 2765 89
imp 2749 2766
imp 2767 89
imp 2768 89
imp 232 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2254 108
imp 2777 2778
imp 2741 2779
imp 2737 2780
all 2781
= 304 511
imp 2783 89
all 2784
imp 2785 89
= 1968 112
imp 2787 89
all 2788
imp 2789 89
s 1706
= 169 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 1949
all 2796
all 2797
s 2691
* 2799 5
s 2800
= 563 2801
imp 2802 89
all 2803
imp 2804 89
* 1 2801
+ 2806 127
= 17 2807
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
imp 2805 2812
imp 2813 89
imp 2814 89
imp 2798 2815
imp 2816 89
imp 2817 89
imp 232 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 510 1949
all 2827
all 2828
imp 2829 547
imp 2830 89
imp 2831 89
imp 232 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 108
imp 2826 2841
imp 2790 2842
imp 2786 2843
all 2844
all 2845
= 304 1509
imp 2847 89
all 2848
imp 2849 89
imp 2039 1464
imp 2851 89
imp 2852 89
imp 232 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 510 2036
all 2862
all 2863
imp 2864 547
imp 2865 89
imp 2866 89
imp 232 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 108
imp 2861 2876
imp 132 2877
imp 2850 2878
all 2879
all 2880
all 2881
spec 1495 252 1656
spec 2882 329 2883
spec 2846 17 2884
spec 2782 2633 2885
spec 2733 5 2886
spec 2528 252 2529
mp 2526 2888 2531
mp 1705 2889 1656
mp 1920 2887 2890
mp 840 2891 1656
* 112 511
s 2893
+ 2894 1
= 2895 2704
imp 2896 89
all 2897
imp 2898 89
+ 2709 2893
= 17 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 2899 2905
imp 2906 89
imp 2907 89
imp 2698 2908
imp 2909 89
imp 2910 89
imp 232 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2365 2919
imp 752 1871
all 2921
all 2922
* 112 1509
s 2924
+ 2925 1
= 2926 758
imp 2927 89
all 2928
imp 2929 89
+ 763 2924
= 17 2931
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
imp 2930 2936
imp 2937 89
imp 2938 89
imp 2923 2939
imp 2940 89
imp 2941 89
imp 232 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2003 2950
all 2951
spec 1248 252 1656
spec 2952 112 2953
spec 2920 1 2954
mp 1552 2955 1656
mp 2686 2892 2956
mp 2648 2957 1656
mp 2613 2637 2958
intro 2959
mp 1561 1656 1656
intro 2961
intro 2962
mp 1563 1656 2963
intro 2964
dne 2965
mp 1561 2960 2966
intro 2967
mp 1556 1656 1656
intro 2969
intro 2970
mp 1563 1656 2971
intro 2972
dne 2973
mp 1556 2968 2974
intro 2975
mp 1564 1656 1656
intro 2977
intro 2978
mp 1566 1656 2979
intro 2980
dne 2981
mp 1564 2976 2982
intro 2983
mp 1552 1656 1656
intro 2985
intro 2986
mp 1566 1656 2987
intro 2988
dne 2989
mp 1552 2984 2990
intro 2991
mp 1567 2992 1656
mp 2330 1656 2993
intro 2994
gen 2995
mp 1569 2608 2996
intro 2997
dne 2998
intro 2999
intro 3000
intro 3001
intro 3002
intro 3003
gen 3004
gen 3005
gen 3006
gen 3007
gen 3008
mp 1618 2559 3009
intro 3010
imp 1505 89
= 113 127
imp 3013 89
all 3014
imp 3015 89
imp 2189 1556
imp 3016 3017
imp 2386 3018
imp 1487 3019
imp 1705 3020
= 25 252
imp 3022 89
all 3023
imp 3024 89
imp 1736 1889
imp 3025 3026
imp 2449 3027
imp 1920 3028
imp 1854 3029
all 3030
imp 2003 1967
imp 956 3032
imp 2487 3033
imp 2459 3034
imp 1932 3035
all 3036
all 3037
imp 2019 2089
all 3039
all 3040
all 3041
spec 1587 127 1656
spec 3042 112 3043
spec 3038 17 3044
spec 3031 5 3045
spec 3021 1 3046
= 1696 5
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
= 7 395
imp 3053 89
all 3054
imp 3055 89
imp 3052 3056
spec 486 127 1656
spec 3057 51 3058
mp 3012 3059 1656
mp 1500 3047 3060
mp 945 3061 1656
mp 1578 3062 1656
mp 956 3063 1656
mp 1394 3064 1656
mp 562 1656 3065
intro 3066
= 1 5
imp 236 527
all 3069
all 3070
imp 3071 343
imp 3072 89
imp 3073 89
imp 232 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 236 1525
all 3083
all 3084
imp 3085 343
imp 3086 89
imp 3087 89
imp 232 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3096 721
spec 723 127 1656
spec 3097 1 3098
imp 1069 1525
all 3100
all 3101
* 329 5
s 3103
= 563 3104
imp 3105 89
all 3106
imp 3107 89
* 1 3104
+ 3109 127
= 17 3110
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 3108 3115
imp 3116 89
imp 3117 89
imp 3102 3118
imp 3119 89
imp 3120 89
imp 232 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
= 25 0
imp 3130 89
all 3131
imp 3132 89
spec 1589 5 1656
imp 2573 191
imp 1700 3135
imp 2598 191
imp 1847 3137
all 3138
spec 1594 127 1656
spec 3139 112 3140
spec 3136 17 3141
mp 1505 3142 1656
mp 1578 3143 1656
subst 121 17 0 3144 1656
mp 3133 3134 3145
subst 3129 5 0 3146 1656
mp 3082 3099 3147
refl 1
law 3149
subst 3068 1 51 3148 3150
subst 1556 51 1 3151 1656
mp 562 1656 3152
intro 3153
mp 3012 3067 3154
intro 3155
dne 3156
intro 3157
intro 3158
intro 3159
intro 3160
gen 3161
gen 3162
gen 3163
gen 3164
gen 3165
mp 1600 3011 3166
intro 3167
mp 392 1656 1656
intro 3169
intro 3170
mp 472 1656 3171
intro 3172
dne 3173
mp 391 3174 1656
intro 3175
intro 3176
gen 3177
gen 3178
gen 3179
mp 1595 3168 3180
intro 3181
spec 214 1 1656
spec 213 0 3183
mp 1306 3184 1656
spec 97 1 1656
mp 97 3185 3186
intro 3187
gen 3188
mp 1590 3182 3189
intro 3190
imp 108 1117
imp 2174 3192
all 3193
spec 125 5 1656
spec 3194 1 3195
spec 123 127 3196
= 128 252
imp 3198 89
all 3199
imp 3200 89
= 1557 1450
imp 3202 89
all 3203
imp 3204 89
+ 1455 252
= 17 3206
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
imp 3205 3211
imp 3212 89
imp 3213 89
imp 2206 3214
imp 3215 89
imp 3216 89
imp 232 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 2365 121
imp 3225 3226
imp 3201 3227
imp 2459 3228
= 1501 395
imp 3230 89
all 3231
imp 3232 89
= 563 1813
imp 3234 89
all 3235
imp 3236 89
+ 1818 127
= 17 3238
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
imp 3237 3243
imp 3244 89
imp 3245 89
imp 2243 3246
imp 3247 89
imp 3248 89
imp 232 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 2428 108
imp 3257 3258
imp 3233 3259
imp 2737 3260
all 3261
= 1696 112
imp 3263 89
all 3264
imp 3265 89
imp 2397 1949
all 3267
all 3268
= 563 2403
imp 3270 89
all 3271
imp 3272 89
+ 2408 127
= 17 3274
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
imp 3273 3279
imp 3280 89
imp 3281 89
imp 3269 3282
imp 3283 89
imp 3284 89
imp 232 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 2841
imp 3266 3294
imp 2786 3295
all 3296
all 3297
spec 2882 17 2883
spec 3298 112 3299
spec 3262 5 3300
spec 3229 1 3301
mp 1920 3302 2890
mp 3016 3303 1656
mp 2648 3304 1656
mp 1552 3305 1656
mp 108 3197 3306
mp 1556 3307 1656
intro 3308
mp 1561 3309 2966
intro 3310
mp 1556 3311 2974
intro 3312
mp 1564 3313 2982
intro 3314
mp 1552 3315 2990
intro 3316
mp 1567 3317 1656
mp 3025 1656 3318
intro 3319
gen 3320
mp 1569 2608 3321
intro 3322
dne 3323
intro 3324
intro 3325
intro 3326
intro 3327
intro 3328
gen 3329
gen 3330
gen 3331
gen 3332
gen 3333
mp 1588 3191 3334
intro 3335
= 882 5
imp 3337 89
all 3338
imp 3339 89
imp 192 121
imp 3340 3341
spec 1344 5 1656
spec 3342 1 3343
= 1501 127
imp 3345 89
all 3346
imp 3347 89
= 1557 1813
imp 3349 89
all 3350
imp 3351 89
+ 1818 252
= 17 3353
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
imp 3352 3358
imp 3359 89
imp 3360 89
imp 1810 3361
imp 3362 89
imp 3363 89
imp 232 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 1552 3340
imp 3372 3373
imp 3348 3374
= 1696 252
imp 3376 89
all 3377
imp 3378 89
imp 2397 1722
all 3380
all 3381
imp 3382 3282
imp 3383 89
imp 3384 89
imp 232 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 2365 1341
imp 3393 3394
imp 3379 3395
all 3396
= 1843 112
imp 3398 89
all 3399
imp 3400 89
= 169 1706
imp 3402 89
all 3403
imp 3404 89
imp 3405 1871
all 3406
all 3407
* 2691 5
s 3409
= 563 3410
imp 3411 89
all 3412
imp 3413 89
* 1 3410
+ 3415 127
= 17 3416
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
imp 3414 3421
imp 3422 89
imp 3423 89
imp 3408 3424
imp 3425 89
imp 3426 89
imp 232 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 510 1871
all 3436
all 3437
imp 3438 547
imp 3439 89
imp 3440 89
imp 232 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 1341
imp 3435 3450
imp 3401 3451
all 3452
all 3453
imp 1952 1464
imp 3455 89
imp 3456 89
imp 232 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 2840 1341
imp 3465 3466
imp 132 3467
all 3468
all 3469
all 3470
spec 1482 127 1656
spec 3471 112 3472
spec 3454 17 3473
spec 3397 5 3474
spec 3375 1 3475
mp 132 3476 1656
mp 1475 3477 1656
mp 558 3478 1656
mp 1341 3344 3479
imp 308 2105
spec 189 0 1656
spec 3481 1 3482
imp 1552 308
mp 1487 2522 1656
spec 2521 17 3485
spec 3484 1 3486
mp 558 3487 1656
mp 308 3483 3488
subst 3068 1 0 1656 3150
mp 2104 3489 3490
intro 3491
mp 192 3480 3492
intro 3493
intro 3494
intro 3495
intro 3496
gen 3497
gen 3498
gen 3499
gen 3500
gen 3501
mp 1496 3336 3502
intro 3503
imp 1736 89
all 3505
imp 2003 89
all 3507
imp 3508 89
spec 1349 252 1656
spec 3509 1 3510
* 127 1
= 3512 112
imp 3513 89
all 3514
imp 3515 89
* 252 1
= 3517 5
imp 3518 89
all 3519
imp 3520 89
imp 2354 3361
imp 3522 89
imp 3523 89
imp 232 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
* 395 112
s 3533
+ 3534 1
= 3535 1813
imp 3536 89
all 3537
imp 3538 89
+ 1818 3533
= 17 3540
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
imp 3539 3545
imp 3546 89
imp 3547 89
imp 2354 3548
imp 3549 89
imp 3550 89
imp 232 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
* 309 127
s 3560
+ 3561 1
= 3562 2403
imp 3563 89
all 3564
imp 3565 89
+ 2408 3560
= 17 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 3566 3572
imp 3573 89
imp 3574 89
imp 2400 3575
imp 3576 89
imp 3577 89
imp 232 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
* 127 5
= 3587 1
imp 2428 3588
imp 3586 3589
imp 3405 1949
all 3591
all 3592
imp 3593 3424
imp 3594 89
imp 3595 89
imp 232 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
= 330 3410
imp 3605 89
all 3606
imp 3607 89
+ 3415 112
= 17 3609
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
imp 3608 3614
imp 3615 89
imp 3616 89
imp 3593 3617
imp 3618 89
imp 3619 89
imp 232 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3628 104
imp 3604 3629
all 3630
imp 2864 1363
imp 3632 89
imp 3633 89
imp 232 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 2875 104
imp 3642 3643
all 3644
all 3645
spec 1379 395 1656
spec 3646 127 3647
spec 3631 882 3648
spec 3590 17 3649
imp 1069 1871
all 3651
all 3652
= 3562 3104
imp 3654 89
all 3655
imp 3656 89
+ 3109 3560
= 17 3658
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
imp 3657 3663
imp 3664 89
imp 3665 89
imp 3653 3666
imp 3667 89
imp 3668 89
imp 232 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
+ 1706 309
= 169 3678
imp 3679 89
all 3680
imp 3681 89
imp 3682 1871
all 3683
all 3684
* 309 112
s 3686
+ 3687 1
+ 511 252
s 3689
* 3690 5
s 3691
= 3688 3692
imp 3693 89
all 3694
imp 3695 89
* 1 3692
+ 3697 3686
= 17 3698
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
imp 3696 3703
imp 3704 89
imp 3705 89
imp 3685 3706
imp 3707 89
imp 3708 89
imp 232 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3449 3717
+ 1855 395
= 169 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 1949
all 3724
all 3725
* 400 112
s 3727
+ 3728 1
+ 1509 127
s 3730
* 3731 5
s 3732
= 3729 3733
imp 3734 89
all 3735
imp 3736 89
* 1 3733
+ 3738 3727
= 17 3739
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
imp 3737 3744
imp 3745 89
imp 3746 89
imp 3726 3747
imp 3748 89
imp 3749 89
imp 232 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 2085 3758
all 3759
= 1890 2403
imp 3761 89
all 3762
imp 3763 89
+ 2408 395
= 17 3765
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
imp 3764 3770
imp 3771 89
imp 3772 89
imp 3382 3773
imp 3774 89
imp 3775 89
imp 232 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3408 3617
imp 3785 89
imp 3786 89
imp 232 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 399 2036
all 3796
all 3797
imp 3798 436
imp 3799 89
imp 3800 89
imp 232 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
+ 1933 395
= 169 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 2036
all 3815
all 3816
+ 1706 127
s 3818
* 3819 5
s 3820
= 1405 3821
imp 3822 89
all 3823
imp 3824 89
* 1 3821
+ 3826 1403
= 17 3827
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
imp 3825 3832
imp 3833 89
imp 3834 89
imp 3817 3835
imp 3836 89
imp 3837 89
imp 232 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3809 3846
all 3847
all 3848
imp 3795 3849
v n15
* 5 3851
s 3852
+ 3853 1
= 3854 258
imp 3855 89
all 3856
imp 3857 89
+ 263 3852
= 127 3859
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
imp 3858 3864
imp 3865 89
imp 251 3866
imp 399 3867
all 3868
all 3869
imp 3870 436
imp 3871 89
imp 3872 89
imp 232 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 1399 3867
all 3882
all 3883
imp 3884 1423
imp 3885 89
imp 3886 89
imp 232 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3881 3895
all 3896
all 3897
imp 2085 3898
all 3899
spec 1440 395 1656
spec 3900 252 3901
spec 3850 112 3902
mp 3784 3903 1656
spec 3760 5 3904
spec 3718 1 3905
mp 1736 3906 1656
subst 3677 1037 127 1656 3907
mp 3559 3650 3908
mp 3532 3909 1656
= 882 882
= 3512 3587
imp 3912 89
spec 3913 1 1656
refl 882
law 3915
mp 3911 3914 3916
intro 3917
subst 3521 882 17 3910 3918
mp 3516 1656 3919
intro 3920
gen 3921
mp 3506 3511 3922
intro 3923
dne 3924
mp 886 1656 3925
intro 3926
gen 3927
mp 131 1656 3928
intro 3929
dne 3930
intro 3931
intro 3932
intro 3933
gen 3934
gen 3935
gen 3936
gen 3937
gen 3938
mp 1483 3504 3939
intro 3940
imp 752 527
all 3942
all 3943
imp 3944 772
imp 3945 89
imp 3946 89
imp 232 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
+ 400 748
= 169 3956
imp 3957 89
all 3958
imp 3959 89
imp 3960 527
all 3961
all 3962
+ 395 420
s 3964
* 3965 5
s 3966
= 1405 3967
imp 3968 89
all 3969
imp 3970 89
* 1 3967
+ 3972 1403
= 17 3973
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 3971 3978
imp 3979 89
imp 3980 89
imp 3963 3981
imp 3982 89
imp 3983 89
imp 232 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3955 3992
all 3993
imp 1436 3994
all 3995
imp 236 416
all 3997
all 3998
imp 3999 343
imp 4000 89
imp 4001 89
imp 232 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
+ 309 0
= 169 4011
imp 4012 89
all 4013
imp 4014 89
imp 4015 416
all 4016
all 4017
* 127 112
s 4019
+ 4020 1
+ 252 0
s 4022
* 4023 5
s 4024
= 4021 4025
imp 4026 89
all 4027
imp 4028 89
* 1 4025
+ 4030 4019
= 17 4031
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
imp 4029 4036
imp 4037 89
imp 4038 89
imp 4018 4039
imp 4040 89
imp 4041 89
imp 232 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4010 4050
all 4051
ind 1436
+ 400 0
= 169 4054
imp 4055 89
all 4056
imp 4057 89
imp 4058 527
all 4059
all 4060
+ 395 0
s 4062
* 4063 5
s 4064
= 330 4065
imp 4066 89
all 4067
imp 4068 89
* 1 4065
+ 4070 112
= 17 4071
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
imp 4069 4076
imp 4077 89
imp 4078 89
imp 4061 4079
imp 4080 89
imp 4081 89
imp 232 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
= 1 69
= 70 17
imp 3082 721
spec 723 112 1656
spec 4093 1 4094
mp 4010 4095 1656
subst 3068 1 51 4096 3150
spec 53 5 1656
subst 4092 51 1 4097 4098
refl 59
law 4100
subst 4091 59 5 4099 4101
imp 1069 527
all 4103
all 4104
= 1557 3104
imp 4106 89
all 4107
imp 4108 89
+ 3109 252
= 17 4110
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
imp 4109 4115
imp 4116 89
imp 4117 89
imp 4105 4118
imp 4119 89
imp 4120 89
imp 232 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
+ 17 0
+ 112 0
= 1 4131
add0 17
law 4133
refl 4130
law 4135
subst 4132 4130 17 4134 4136
subst 4129 17 4130 4137 1656
subst 4090 5 59 4102 4138
intro 4139
gen 4140
mp 4052 4053 4141
= 5 2633
imp 4143 89
imp 2189 4144
imp 4145 89
imp 4146 89
all 4147
= 169 1811
imp 4149 89
all 4150
imp 4151 89
imp 4152 1525
all 4153
all 4154
s 531
* 4156 5
s 4157
= 330 4158
imp 4159 89
all 4160
imp 4161 89
* 1 4158
+ 4163 112
= 17 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4162 4169
imp 4170 89
imp 4171 89
imp 4155 4172
imp 4173 89
imp 4174 89
imp 232 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
* 1 395
= 5 4184
imp 4185 89
imp 2217 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4183 4191
imp 752 1722
all 4193
all 4194
imp 4195 772
imp 4196 89
imp 4197 89
imp 232 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
* 1 309
= 5 4207
imp 4208 89
imp 3449 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4206 4214
all 4215
spec 808 127 1656
spec 4216 5 4217
spec 4192 1 4218
mp 3955 4219 1656
+ 511 1811
= 169 4221
imp 4222 89
all 4223
imp 4224 89
imp 4225 1525
all 4226
all 4227
* 395 127
s 4229
+ 4230 1
+ 309 531
s 4232
* 4233 5
s 4234
= 4231 4235
imp 4236 89
all 4237
imp 4238 89
* 1 4235
+ 4240 4229
= 17 4241
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 4239 4246
imp 4247 89
imp 4248 89
imp 4228 4249
imp 4250 89
imp 4251 89
imp 232 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
+ 1509 2401
= 169 4261
imp 4262 89
all 4263
imp 4264 89
imp 4265 1722
all 4266
all 4267
s 3956
* 4269 5
s 4270
= 330 4271
imp 4272 89
all 4273
imp 4274 89
* 1 4271
+ 4276 112
= 17 4277
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
imp 4275 4282
imp 4283 89
imp 4284 89
imp 4268 4285
imp 4286 89
imp 4287 89
imp 232 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
* 882 252
* 3587 395
= 4298 1
* 112 2633
* 127 691
= 4301 3512
= 1 17
refl 5
law 4304
subst 4303 5 2633 1656 4305
refl 4300
law 4307
subst 4302 2633 5 4306 4308
* 1 1219
= 1 4301
= 4301 1
* 798 252
* 452 1
* 5 3512
= 4314 4315
spec 86 1 1656
spec 85 112 4317
spec 4316 252 4318
= 4298 4184
* 1 127
= 3512 4321
spec 66 112 1656
spec 4322 1 4323
refl 4297
law 4325
subst 4320 882 798 4324 4326
= 1 4298
* 3587 1
* 127 59
= 4329 4330
* 252 5
* 4332 1
* 252 59
= 4333 4334
all 4335
spec 86 112 1656
spec 4336 1 4337
spec 4331 252 4338
subst 4328 4297 4300 4339 4326
subst 4312 4297 4313 4327 4340
subst 4312 4313 4310 4319 4341
subst 4311 4300 4310 4342 4308
subst 4299 4313 4310 4319 4327
subst 4299 4310 4300 4343 4344
subst 4299 4300 148 4309 4345
imp 1069 1722
all 4347
all 4348
* 3560 511
s 4350
+ 4351 1
= 4352 3104
imp 4353 89
all 4354
imp 4355 89
+ 3109 4350
= 17 4357
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
imp 4356 4362
imp 4363 89
imp 4364 89
imp 4349 4365
imp 4366 89
imp 4367 89
imp 232 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
s 133
+ 127 168
+ 252 112
s 4379
= 4380 1
+ 17 127
+ 51 4382
+ 252 329
= 1 4384
= 4384 1
+ 51 17
+ 127 4387
+ 51 112
+ 252 4389
= 4390 1
+ 51 133
+ 51 4379
= 4393 304
+ 1 252
= 1501 4395
spec 15 127 1656
spec 4396 17 4397
refl 4392
law 4399
subst 4394 133 4382 4398 4400
+ 252 304
+ 51 1501
= 4402 4403
+ 395 8
+ 5 1696
= 4405 4406
all 4407
spec 34 127 1656
spec 4408 51 4409
spec 4404 17 4410
subst 4391 4392 4383 4401 4411
= 4384 1501
= 329 1
+ 17 51
+ 1 112
= 113 4416
spec 15 17 1656
spec 4417 51 4418
+ 112 51
= 1 4420
= 4420 1
s 4130
s 4131
= 4424 193
refl 4423
law 4426
subst 4425 4130 17 4134 4427
addS 17 0
law 4429
subst 4422 4423 168 4428 4430
refl 4415
law 4432
subst 4421 4415 168 4431 4433
subst 4414 4415 4387 4419 4434
refl 4378
law 4436
subst 4413 168 4387 4435 4437
subst 4386 4388 4383 4412 4438
subst 4385 4378 4383 4439 4437
+ 4382 51
+ 112 252
+ 4442 51
= 4443 1
+ 51 127
+ 17 4445
+ 112 304
+ 51 113
= 4447 4448
+ 127 8
+ 5 128
= 4450 4451
all 4452
spec 34 17 1656
spec 4453 51 4454
spec 4449 127 4455
+ 127 51
+ 17 4457
+ 252 51
+ 112 4459
= 4460 113
spec 4396 51 4397
refl 4458
law 4463
subst 4461 4457 4445 4462 4464
+ 4442 1
+ 112 1501
= 4466 4467
+ 127 5
+ 4469 1
= 4470 4450
all 4471
spec 23 17 1656
spec 4472 127 4473
spec 4468 51 4474
subst 4444 4458 4446 4465 4475
subst 4444 4446 4383 4456 4476
s 4382
= 1 4443
+ 4382 0
s 4480
+ 4442 0
s 4482
= 4483 193
add0 4382
law 4485
refl 4481
law 4487
subst 4484 4480 4382 4486 4488
addS 4382 0
law 4490
subst 4444 4481 4478 4489 4491
refl 4441
law 4493
subst 4479 4441 4478 4492 4494
= 4380 193
refl 4377
law 4497
subst 4496 133 4382 4398 4498
subst 4381 4478 4441 4495 4499
subst 4381 4441 4383 4477 4500
subst 4381 4383 4378 4440 4501
+ 511 309
= 169 4503
imp 4504 89
all 4505
imp 4506 89
imp 4507 1525
all 4508
all 4509
+ 309 252
s 4511
* 4512 5
s 4513
= 3535 4514
imp 4515 89
all 4516
imp 4517 89
* 1 4514
+ 4519 3533
= 17 4520
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
imp 4518 4525
imp 4526 89
imp 4527 89
imp 4510 4528
imp 4529 89
imp 4530 89
imp 232 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
+ 1509 400
= 169 4540
imp 4541 89
all 4542
imp 4543 89
imp 4544 1722
all 4545
all 4546
s 1395
* 4548 5
s 4549
= 330 4550
imp 4551 89
all 4552
imp 4553 89
* 1 4550
+ 4555 112
= 17 4556
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
imp 4554 4561
imp 4562 89
imp 4563 89
imp 4547 4564
imp 4565 89
imp 4566 89
imp 232 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
s 4540
= 169 4576
imp 4577 89
all 4578
imp 4579 89
imp 4580 1722
all 4581
all 4582
s 4548
* 4584 5
s 4585
= 2895 4586
imp 4587 89
all 4588
imp 4589 89
* 1 4586
+ 4591 2893
= 17 4592
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
imp 4590 4597
imp 4598 89
imp 4599 89
imp 4583 4600
imp 4601 89
imp 4602 89
imp 232 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4575 4611
spec 2952 133 2953
spec 4612 882 4613
= 3688 4550
imp 4615 89
all 4616
imp 4617 89
+ 4555 3686
= 17 4619
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
imp 4618 4624
imp 4625 89
imp 4626 89
imp 4547 4627
imp 4628 89
imp 4629 89
imp 232 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 2217 4638
spec 4639 1 1656
mp 2189 4640 1656
mp 4539 4614 4641
subst 4376 4377 4378 4502 4642
subst 4296 4297 148 4346 4643
intro 4644
mp 4143 1656 1656
intro 4646
intro 4647
mp 4145 1656 4648
intro 4649
dne 4650
mp 4143 4645 4651
intro 4652
mp 2189 1656 1656
intro 4654
intro 4655
mp 4145 1656 4656
intro 4657
dne 4658
mp 2189 4653 4659
intro 4660
mp 4146 4661 1656
mp 4260 1656 4662
intro 4663
gen 4664
mp 4148 4220 4665
intro 4666
dne 4667
intro 4668
gen 4669
intro 4670
gen 4671
mp 3996 4142 4672
intro 4673
gen 4674
gen 4675
gen 4676
mp 1441 3941 4677
intro 4678
imp 4152 416
all 4680
all 4681
= 563 4158
imp 4683 89
all 4684
imp 4685 89
+ 4163 127
= 17 4687
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
imp 4686 4692
imp 4693 89
imp 4694 89
imp 4682 4695
imp 4696 89
imp 4697 89
imp 232 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4682 4172
imp 4707 89
imp 4708 89
imp 232 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 4717 104
imp 4706 4718
all 4719
all 4720
imp 1378 4721
all 4722
= 563 219
imp 4724 89
all 4725
imp 4726 89
+ 224 127
= 17 4728
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 4727 4733
imp 4734 89
imp 4735 89
imp 328 4736
imp 4737 89
imp 4738 89
imp 232 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 354 104
imp 4747 4748
all 4749
all 4750
ind 1378
= 17 1
imp 4010 721
spec 723 17 1656
spec 4754 1 4755
mp 354 4756 1656
subst 3068 1 51 4757 3150
spec 4754 5 4755
mp 4747 4759 1656
subst 4753 51 1 4758 4760
intro 4761
intro 4762
gen 4763
gen 4764
mp 4751 4752 4765
= 17 4321
imp 4767 89
imp 2163 4768
imp 4769 89
imp 4770 89
all 4771
imp 2652 527
all 4773
all 4774
= 330 2661
imp 4776 89
all 4777
imp 4778 89
+ 2666 112
= 17 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 4779 4785
imp 4786 89
imp 4787 89
imp 4775 4788
imp 4789 89
imp 4790 89
imp 232 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 1838 4144
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4799 4804
imp 752 1525
all 4806
all 4807
imp 4808 772
imp 4809 89
imp 4810 89
imp 232 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 1778 4186
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4819 4824
all 4825
spec 808 112 1656
spec 4826 17 4827
spec 4805 5 4828
mp 4706 4829 1656
= 17 2633
imp 4831 89
imp 1838 4832
imp 4833 89
imp 4834 89
all 4835
= 563 2661
imp 4837 89
all 4838
imp 4839 89
+ 2666 127
= 17 4841
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
imp 4840 4846
imp 4847 89
imp 4848 89
imp 4775 4849
imp 4850 89
imp 4851 89
imp 232 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 2695 1525
all 4861
all 4862
= 330 2704
imp 4864 89
all 4865
imp 4866 89
+ 2709 112
= 17 4868
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
imp 4867 4873
imp 4874 89
imp 4875 89
imp 4863 4876
imp 4877 89
imp 4878 89
imp 232 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 3382 2417
imp 4888 89
imp 4889 89
imp 232 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 4186
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4887 4903
spec 4216 112 4217
spec 4904 5 4905
mp 4860 4906 1656
= 112 17
= 127 1
* 17 395
= 4910 1
= 1 112
mp 4831 1656 1656
intro 4913
intro 4914
mp 4833 1656 4915
intro 4916
dne 4917
refl 17
law 4919
subst 4912 17 2633 4918 4920
= 4910 4184
imp 1810 3246
imp 4923 89
imp 4924 89
imp 232 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
= 1557 2403
imp 4934 89
all 4935
imp 4936 89
+ 2408 252
= 17 4938
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
imp 4937 4943
imp 4944 89
imp 4945 89
imp 3382 4946
imp 4947 89
imp 4948 89
imp 232 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4898 4753
imp 4957 4958
imp 3795 104
imp 3435 4960
all 4961
spec 4962 5 1656
spec 4959 1 4963
= 112 253
imp 4965 89
imp 4933 4966
mp 4933 1656 1656
intro 4968
intro 4969
mp 4967 1656 4970
intro 4971
dne 4972
mp 4933 4964 4973
mp 1838 1656 1656
intro 4975
intro 4976
mp 4833 1656 4977
intro 4978
dne 4979
mp 1838 4974 4980
refl 253
law 4982
subst 4922 5 1 4981 4983
subst 4911 2633 17 4921 4984
mp 4965 1656 1656
intro 4986
intro 4987
mp 4967 1656 4988
intro 4989
dne 4990
subst 4909 253 17 4985 4991
mp 4908 1656 4992
intro 4993
gen 4994
mp 4836 4907 4995
intro 4996
dne 4997
mp 37 1656 4998
intro 4999
gen 5000
mp 4772 4830 5001
intro 5002
dne 5003
intro 5004
intro 5005
gen 5006
gen 5007
intro 5008
gen 5009
mp 4723 4766 5010
gen 5011
mp 1380 4679 5012
intro 5013
imp 783 89
all 5015
imp 5016 89
imp 1348 5017
all 5018
imp 720 89
all 5020
imp 5021 89
ind 1348
spec 5020 51 1656
spec 287 1 1656
mp 287 5024 5025
intro 5026
mp 5022 5023 5027
imp 4717 89
all 5029
imp 5030 89
* 1 17
spec 5029 5032 1656
* 112 395
s 5034
+ 5035 1
= 5036 4158
imp 5037 89
all 5038
imp 5039 89
+ 4163 5034
= 17 5041
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
imp 5040 5046
imp 5047 89
imp 5048 89
imp 4682 5049
imp 5050 89
imp 5051 89
imp 232 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 797 5060
* 112 309
s 5062
+ 5063 1
= 5064 758
imp 5065 89
all 5066
imp 5067 89
+ 763 5062
= 17 5069
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
imp 5068 5074
imp 5075 89
imp 5076 89
imp 3944 5077
imp 5078 89
imp 5079 89
imp 232 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 1394 5088
all 5089
spec 1248 17 1656
spec 5090 5 5091
spec 5061 1 5092
mp 831 5093 1656
mp 1245 5033 5094
intro 5095
mp 5031 1656 5096
intro 5097
gen 5098
mp 1347 1656 5099
intro 5100
dne 5101
intro 5102
gen 5103
mp 5019 5028 5104
gen 5105
mp 1350 5014 5106
intro 5107
+ 148 1
= 5109 17
imp 5110 89
all 5111
imp 5112 89
= 113 148
imp 5114 89
all 5115
imp 5116 89
= 128 146
imp 5118 89
all 5119
imp 5120 89
= 147 5
imp 5122 89
all 5123
imp 5124 89
imp 5125 1117
imp 5121 5126
imp 108 2137
imp 1803 5128
all 5129
spec 125 17 1656
spec 5130 70 5131
spec 5127 5 5132
= 128 3587
imp 5134 89
all 5135
imp 5136 89
imp 308 5137
spec 903 17 1656
spec 5138 1 5139
spec 2107 1 2108
mp 97 5141 3186
subst 191 0 1 1656 2113
mp 191 1656 5143
intro 5144
mp 2105 5142 5145
mp 308 5140 5146
mp 5117 5133 5147
= 148 1
imp 5149 5125
spec 110 70 1656
spec 5150 5 5151
mp 1338 5152 1656
mp 5113 5148 5153
intro 5154
* 17 0
mul0 17
law 5157
= 148 882
refl 70
law 5160
subst 5159 1 0 1656 5161
subst 5149 5156 0 5158 5162
= 1 148
subst 5164 70 5 1656 5161
subst 4753 70 0 5163 5165
mp 393 1656 5166
intro 5167
mp 192 5155 5168
mp 117 1656 5169
intro 5170
gen 5171
mp 1340 1656 5172
intro 5173
dne 5174
intro 5175
intro 5176
gen 5177
gen 5178
mp 1345 5108 5179
intro 5180
imp 296 89
spec 198 1 1656
mp 192 5183 1656
imp 1394 571
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 499 5189
imp 495 5190
imp 5191 89
imp 1658 5192
imp 5193 89
imp 5194 89
imp 1630 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
= 330 691
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 451 5205
imp 5206 89
imp 5207 89
imp 1672 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
imp 387 5213
imp 1500 5214
imp 5215 89
imp 394 5216
imp 5217 89
imp 5218 89
imp 1657 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
subst 4303 5 193 1656 4305
= 1265 691
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
imp 1263 5230
imp 5231 89
imp 5232 89
imp 1672 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 1259 5238
imp 1500 5239
imp 5240 89
imp 1255 5241
imp 5242 89
imp 5243 89
imp 1657 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
spec 1291 17 1656
imp 391 89
imp 1117 89
= 7 127
imp 5253 89
all 5254
imp 5255 89
imp 5252 5256
spec 486 17 1656
spec 5257 51 5258
mp 5251 5259 1656
mp 383 5250 5260
spec 5249 1 5261
subst 5224 193 5 5225 5262
mp 5200 1656 5263
intro 5264
gen 5265
mp 196 5184 5266
intro 5267
dne 5268
mp 1335 1656 5269
intro 5270
spec 1333 0 1656
imp 391 297
imp 4010 863
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 308 5278
imp 383 5279
imp 5280 89
imp 299 5281
imp 5282 89
imp 5283 89
imp 5273 5284
imp 5285 89
spec 1328 5 1656
subst 5286 0 1 3490 5287
mp 376 5272 5288
intro 5289
mp 1335 1656 5290
intro 5291
mp 192 5271 5292
intro 5293
dne 5294
mp 1335 1656 5295
intro 5296
imp 391 5286
spec 1331 5 1656
spec 5298 1 5299
mp 296 5300 1656
mp 376 5272 5301
intro 5302
mp 1335 1656 5303
intro 5304
mp 5182 5297 5305
intro 5306
dne 5307
gen 5308
gen 5309
mp 1337 5181 5310
intro 5311
intro 2113
mp 298 1656 5313
mp 299 1656 5313
= 217 51
imp 5316 89
all 5317
imp 5318 89
spec 181 51 1656
imp 121 1253
imp 383 5321
imp 108 1253
imp 303 5323
all 5324
spec 125 216 1656
spec 5325 5 5326
spec 5322 51 5327
mp 303 5328 1656
mp 296 5329 1656
mp 5319 5320 5330
intro 5331
dne 5332
intro 5333
intro 5334
mp 370 5315 5335
intro 5336
mp 373 5314 5337
intro 5338
intro 5339
gen 5340
gen 5341
mp 1332 5312 5342
intro 5343
mp 1297 1656 5313
mp 1298 1656 5313
spec 181 0 1656
= 2 0
imp 5348 89
all 5349
imp 5350 89
imp 97 308
imp 1302 5352
spec 2515 0 2516
spec 5353 0 5354
mp 1302 5355 1656
spec 92 0 1656
mp 5351 5356 5357
mp 1302 5347 5358
intro 5359
dne 5360
intro 5361
intro 5362
mp 1322 5346 5363
intro 5364
mp 1325 5345 5365
intro 5366
gen 5367
mp 1329 5344 5368
intro 5369
s 6
= 5371 0
imp 5372 191
= 304 256
imp 5374 89
all 5375
imp 5376 89
= 8 1264
imp 5378 89
all 5379
imp 5380 89
s 1264
+ 5382 1
= 5383 452
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 5381 5388
imp 5389 89
imp 5390 89
imp 447 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5377 5396
imp 383 5397
imp 5398 89
imp 5373 5399
imp 5400 89
imp 5401 89
imp 392 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 1289 5407
all 5408
imp 296 191
= 51 0
imp 5411 191
= 304 51
imp 5413 89
all 5414
imp 5415 89
= 217 355
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 1296 5421
imp 5422 89
imp 5423 89
imp 831 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5416 5429
imp 303 5430
imp 5431 89
imp 5412 5432
imp 5433 89
imp 5434 89
imp 5410 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
ind 1289
imp 5411 297
= 217 1307
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
imp 1296 5447
imp 5448 89
imp 5449 89
imp 720 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 5416 5455
imp 1253 5456
imp 5457 89
imp 5442 5458
imp 5459 89
imp 5460 89
imp 1297 5461
imp 5462 89
spec 5438 0 1656
spec 378 1 1656
spec 377 51 5465
mp 1253 5466 1656
mp 5463 5464 5467
intro 5468
mp 5440 5441 5469
= 256 0
imp 5471 191
= 304 1264
imp 5473 89
all 5474
imp 5475 89
= 8 756
imp 5477 89
all 5478
imp 5479 89
s 756
+ 5481 1
= 5482 253
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
imp 5480 5487
imp 5488 89
imp 5489 89
imp 1394 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 5476 5495
imp 495 5496
imp 5497 89
imp 5472 5498
imp 5499 89
imp 5500 89
imp 1630 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
= 304 329
imp 5507 89
all 5508
imp 5509 89
= 168 0
imp 5511 191
= 8 420
imp 5513 89
all 5514
imp 5515 89
+ 756 1
= 5517 253
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
imp 5516 5522
imp 5523 89
imp 5524 89
imp 1394 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 5510 5530
imp 495 5531
imp 5532 89
imp 5512 5533
imp 5534 89
imp 5535 89
imp 1630 5536
imp 5537 89
imp 5538 5530
imp 5510 5539
imp 495 5540
imp 5221 5213
imp 387 5542
imp 1500 5543
all 5544
spec 478 17 1656
spec 5545 6 5546
spec 5541 1 5547
mp 383 5548 1656
spec 483 5 1656
mp 1259 5549 5550
mp 1286 5551 1656
= 1264 0
imp 5553 191
= 304 756
imp 5555 89
all 5556
imp 5557 89
= 8 4156
imp 5559 89
all 5560
imp 5561 89
s 4156
+ 5563 1
= 5564 691
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 5562 5569
imp 5570 89
imp 5571 89
imp 1672 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 5558 5577
imp 1500 5578
imp 5579 89
imp 5554 5580
imp 5581 89
imp 5582 89
imp 1657 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 503 1254
imp 5471 1254
imp 4152 527
all 5591
all 5592
imp 5593 4172
imp 5594 89
imp 5595 89
imp 232 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5604 5490
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
imp 5476 5609
imp 495 5610
imp 5611 89
imp 5590 5612
imp 5613 89
imp 5614 89
imp 5589 5615
imp 5616 89
spec 5586 6 1656
imp 1505 5511
imp 191 5511
imp 2655 4788
imp 5621 89
imp 5622 89
imp 232 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
= 169 691
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
imp 204 5636
imp 5637 89
imp 5638 89
imp 5631 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 308 5644
imp 1500 5645
imp 5646 89
imp 5620 5647
imp 5648 89
imp 5649 89
imp 5619 5650
imp 5651 89
+ 452 1
= 5653 1264
imp 5654 89
all 5655
imp 5656 89
* 17 252
+ 5658 1
= 5659 5
imp 5660 89
all 5661
imp 5662 89
= 8 5658
imp 5664 89
all 5665
imp 5666 89
= 452 1
imp 5667 5668
imp 5663 5669
spec 214 798 1656
spec 5670 256 5671
= 5482 5
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 5677 5480
spec 490 256 1656
spec 5678 798 5679
mp 5388 5680 1656
mp 5657 5672 5681
mp 1269 5682 1656
imp 752 416
all 5684
all 5685
= 5036 758
imp 5687 89
all 5688
imp 5689 89
+ 763 5034
= 17 5691
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
imp 5690 5696
imp 5697 89
imp 5698 89
imp 5686 5699
imp 5700 89
imp 5701 89
imp 232 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5604 5652
imp 1500 5711
= 169 310
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
imp 204 5717
imp 5718 89
imp 5719 89
imp 1778 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 308 5725
imp 1705 5726
imp 5727 89
imp 855 5728
imp 5729 89
imp 5730 89
imp 1763 5731
imp 5732 89
imp 1672 5733
imp 1705 5734
all 5735
spec 880 112 1656
spec 5736 6 5737
spec 5712 798 5738
mp 495 5739 1656
= 5064 4158
imp 5741 89
all 5742
imp 5743 89
+ 4163 5062
= 17 5745
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
imp 5744 5750
imp 5751 89
imp 5752 89
imp 5593 5753
imp 5754 89
imp 5755 89
imp 232 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 558 5764
= 2658 758
imp 5766 89
all 5767
imp 5768 89
+ 763 2656
= 17 5770
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
imp 5769 5775
imp 5776 89
imp 5777 89
imp 4808 5778
imp 5779 89
imp 5780 89
imp 232 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 1672 5789
all 5790
spec 1248 112 1656
spec 5791 5 5792
spec 5765 1 5793
mp 447 5794 1656
mp 5710 5740 5795
subst 5652 798 256 5683 5796
mp 5617 5618 5797
intro 5798
mp 5588 1656 5799
intro 5800
imp 5471 393
imp 558 5490
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5476 5807
imp 495 5808
imp 5809 89
imp 5802 5810
imp 5811 89
imp 5812 89
imp 504 5813
imp 5814 89
spec 5586 5 1656
imp 5553 505
imp 1552 5572
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5558 5822
imp 1500 5823
imp 5824 89
imp 5817 5825
imp 5826 89
imp 5827 89
imp 1506 5828
imp 5829 89
imp 5486 5830
imp 5480 5831
imp 558 5832
imp 5558 5833
imp 1500 5834
= 304 4156
imp 5836 89
all 5837
imp 5838 89
= 756 0
imp 5840 393
= 8 2659
imp 5842 89
all 5843
imp 5844 89
s 2659
+ 5846 1
= 5847 310
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
imp 5845 5852
imp 5853 89
imp 5854 89
imp 1778 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
imp 5839 5860
imp 1705 5861
imp 5862 89
imp 5841 5863
imp 5864 89
imp 5865 89
imp 1763 5866
imp 5867 89
imp 5568 5868
imp 5562 5869
imp 1672 5870
imp 5839 5871
imp 1705 5872
all 5873
imp 1847 393
= 563 401
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
imp 562 5880
imp 5881 89
imp 5882 89
imp 3449 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 499 5888
imp 1854 5889
imp 5890 89
imp 506 5891
imp 5892 89
imp 5893 89
imp 5875 5894
imp 5895 89
imp 1740 5896
imp 451 5897
imp 1736 5898
imp 499 5899
imp 1854 5900
all 5901
all 5902
spec 592 112 1656
spec 5903 256 5904
spec 5874 5 5905
spec 5835 1 5906
mp 495 5907 1656
spec 483 168 1656
mp 5476 5908 5909
mp 447 5910 1656
= 330 1264
imp 5912 89
all 5913
imp 5914 89
= 25 420
imp 5916 89
all 5917
imp 5918 89
imp 1608 108
imp 5919 5920
spec 125 1 1656
spec 124 168 5922
spec 5921 256 5923
mp 1263 5924 1656
spec 102 168 1656
mp 5915 5925 5926
mp 5381 5911 5927
mp 5387 5928 1656
mp 5815 5816 5929
intro 5930
mp 5588 1656 5931
intro 5932
mp 5388 5801 5933
intro 5934
dne 5935
intro 5936
mp 1269 1656 1656
intro 5938
intro 5939
mp 1271 1656 5940
intro 5941
dne 5942
mp 1269 5937 5943
intro 5944
mp 1263 1656 1656
intro 5946
intro 5947
mp 1271 1656 5948
intro 5949
dne 5950
mp 1263 5945 5951
intro 5952
mp 1272 1656 1656
intro 5954
intro 5955
mp 1274 1656 5956
intro 5957
dne 5958
mp 1272 5953 5959
intro 5960
mp 447 1656 1656
intro 5962
intro 5963
mp 1274 1656 5964
intro 5965
dne 5966
mp 447 5961 5967
intro 5968
mp 1275 5969 1656
mp 5588 1656 5970
intro 5971
gen 5972
mp 1277 5552 5973
intro 5974
dne 5975
mp 5506 1656 5976
intro 5977
gen 5978
mp 1288 1656 5979
intro 5980
dne 5981
intro 5982
gen 5983
mp 5409 5470 5984
intro 5985
gen 5986
mp 1292 5370 5987
intro 5988
* 127 395
s 5990
+ 5991 1
= 5992 4158
imp 5993 89
all 5994
imp 5995 89
+ 4163 5990
= 17 5997
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
imp 5996 6002
imp 6003 89
imp 6004 89
imp 4682 6005
imp 6006 89
imp 6007 89
imp 232 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
* 252 309
s 6017
+ 6018 1
= 6019 2661
imp 6020 89
all 6021
imp 6022 89
+ 2666 6017
= 17 6024
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
imp 6023 6029
imp 6030 89
imp 6031 89
imp 4775 6032
imp 6033 89
imp 6034 89
imp 232 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
= 7 958
imp 6044 89
all 6045
imp 6046 89
* 1 958
+ 6048 5
= 395 6049
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
imp 6047 6054
imp 6055 89
imp 6056 251
imp 2652 6057
all 6058
all 6059
imp 6060 89
imp 6031 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
all 6067
imp 1084 251
imp 2695 6069
all 6070
all 6071
imp 6072 89
imp 4875 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
all 6079
imp 6080 89
* 17 127
= 511 1154
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
imp 1152 6087
imp 6088 89
imp 6089 251
imp 399 6090
all 6091
all 6092
imp 6093 89
imp 435 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
all 6102
all 6103
spec 1177 5 1656
spec 6104 1 6105
spec 1175 329 6106
spec 6081 6082 6107
* 395 400
s 6109
+ 6110 1
= 6111 2704
imp 6112 89
all 6113
imp 6114 89
+ 2709 6109
= 17 6116
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 6115 6121
imp 6122 89
imp 6123 89
imp 4863 6124
imp 6125 89
imp 6126 89
imp 232 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 2746 1722
all 6136
all 6137
* 309 511
s 6139
+ 6140 1
= 6141 2752
imp 6142 89
all 6143
imp 6144 89
+ 2757 6139
= 17 6146
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
imp 6145 6151
imp 6152 89
imp 6153 89
imp 6138 6154
imp 6155 89
imp 6156 89
imp 232 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
= 112 225
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
imp 223 6170
imp 6171 89
= 252 244
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
imp 242 6177
imp 6178 89
= 252 1517
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
imp 1516 6184
imp 6185 89
imp 6179 6186
imp 2695 6187
all 6188
all 6189
= 112 6116
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
imp 6115 6195
imp 6196 89
imp 6197 89
imp 6190 6198
imp 6199 89
imp 6200 89
imp 6172 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
spec 6163 5 1656
spec 6204 1 1656
* 51 112
s 6209
= 217 6210
imp 6211 89
all 6212
imp 6213 89
* 1 6210
+ 6215 51
= 127 6216
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
imp 6214 6221
imp 6222 89
= 304 748
imp 6224 89
all 6225
imp 6226 89
= 304 1811
imp 6228 89
all 6229
imp 6230 89
* 51 127
s 6232
= 7 6233
imp 6234 89
all 6235
imp 6236 89
* 1 6233
+ 6238 5
= 252 6239
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
imp 6237 6244
imp 6245 89
* 51 17
s 6247
= 7 6248
imp 6249 89
all 6250
imp 6251 89
* 1 6248
+ 6253 5
= 112 6254
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
imp 6252 6259
imp 6260 89
imp 6246 6261
imp 6231 6262
spec 6059 0 1656
spec 6263 51 6264
spec 483 252 1656
mp 6227 6265 6266
mp 6223 6267 1656
mp 232 1656 6268
= 5 309
imp 6270 89
* 256 252
s 6272
= 514 6273
imp 6274 89
all 6275
imp 6276 89
* 1 6273
+ 6278 512
= 395 6279
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
imp 6277 6284
imp 6285 89
+ 256 1
= 6287 2401
imp 6288 89
all 6289
imp 6290 89
= 1265 2691
imp 6292 89
all 6293
imp 6294 89
* 1264 395
s 6296
= 7 6297
imp 6298 89
all 6299
imp 6300 89
* 1 6297
+ 6302 5
= 309 6303
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
imp 6301 6308
imp 6309 89
* 1264 127
s 6311
= 7 6312
imp 6313 89
all 6314
imp 6315 89
* 1 6312
+ 6317 5
= 252 6318
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
imp 6316 6323
imp 6324 89
imp 6310 6325
imp 6295 6326
* 1 400
imp 1161 6056
imp 2746 6329
all 6330
spec 6331 6 1656
spec 6327 6328 6332
= 330 5
imp 6334 89
all 6335
imp 6336 89
= 1265 6
imp 6338 89
all 6339
imp 6340 89
imp 6337 6341
spec 175 6 1656
spec 6342 309 6343
mp 1445 6344 1656
mp 6291 6333 6345
= 330 511
imp 6347 89
all 6348
imp 6349 89
* 329 395
s 6351
= 7 6352
imp 6353 89
all 6354
imp 6355 89
* 1 6352
+ 6357 5
= 309 6358
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 6356 6363
imp 6364 89
= 1512 6297
imp 6366 89
all 6367
imp 6368 89
+ 6302 1510
= 309 6370
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
imp 6369 6375
imp 6376 89
imp 6365 6377
imp 6350 6378
* 256 309
s 6380
= 1709 6381
imp 6382 89
all 6383
imp 6384 89
* 1 6381
+ 6386 1707
= 400 6387
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
imp 6385 6392
imp 6393 89
imp 1161 6394
imp 2397 6395
all 6396
spec 6397 5 1656
spec 6379 1 6398
mp 1445 6399 1656
all 6331
imp 2795 1194
all 6402
all 6403
= 330 2691
imp 6405 89
all 6406
imp 6407 89
imp 683 6365
imp 6408 6409
imp 6404 6410
s 1855
= 169 6412
imp 6413 89
all 6414
imp 6415 89
* 168 511
s 6417
= 7 6418
imp 6419 89
all 6420
imp 6421 89
* 1 6418
+ 6423 5
= 1509 6424
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
imp 6422 6429
imp 6430 89
imp 6431 1161
imp 6416 6432
all 6433
all 6434
imp 6056 1161
imp 2746 6436
imp 6435 6437
all 6438
* 168 1509
s 6440
= 7 6441
imp 6442 89
all 6443
imp 6444 89
* 1 6441
+ 6446 5
= 1706 6447
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
imp 6445 6452
imp 6453 89
imp 6454 1193
imp 1069 6455
all 6456
all 6457
imp 1084 1193
imp 1201 6459
imp 6458 6460
all 6461
all 6462
* 168 1706
s 6464
= 7 6465
imp 6466 89
all 6467
imp 6468 89
* 1 6465
+ 6470 5
= 1855 6471
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
imp 6469 6476
imp 6477 89
= 1509 1077
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
imp 1075 6483
imp 6484 89
imp 6478 6485
imp 1069 6486
all 6487
all 6488
= 400 1125
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
imp 1123 6494
imp 6495 89
imp 6496 6431
imp 1201 6497
imp 6489 6498
all 6499
all 6500
all 6501
* 168 1855
s 6503
= 7 6504
imp 6505 89
all 6506
imp 6507 89
* 1 6504
+ 6509 5
= 1933 6510
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
imp 6508 6515
imp 6516 89
imp 6517 1084
imp 1069 6518
all 6519
all 6520
imp 1208 6454
imp 1201 6522
imp 6521 6523
all 6524
all 6525
all 6526
all 6527
= 2020 1186
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
imp 1184 6533
imp 6534 89
imp 6535 1084
imp 1069 6536
all 6537
all 6538
= 1855 1077
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
imp 1075 6544
imp 6545 89
imp 1208 6546
imp 1201 6547
imp 6539 6548
all 6549
all 6550
all 6551
all 6552
all 6553
spec 1217 252 1656
spec 6554 127 6555
spec 6528 112 6556
spec 6502 17 6557
spec 6463 1811 6558
spec 6439 5 6559
spec 6411 1 6560
mp 6401 6561 1656
mp 2652 6562 1656
mp 251 6563 1656
mp 6056 6400 6564
mp 6286 6346 6565
intro 6566
= 25 400
imp 6568 89
all 6569
imp 6570 89
imp 4753 89
imp 6572 6337
imp 121 6573
spec 210 5 1656
spec 6574 309 6575
= 330 6
imp 6577 89
all 6578
imp 6579 89
imp 6580 121
spec 896 5 1656
spec 6581 309 6582
mp 2652 6583 1656
mp 6571 6576 6584
mp 6271 6585 1656
mp 1445 6567 6586
mp 526 1656 6587
intro 6588
* 17 1509
s 6590
+ 6591 1
* 5371 127
s 6593
= 6592 6594
imp 6595 89
all 6596
imp 6597 89
* 1 6594
+ 6599 6590
= 252 6600
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
imp 6598 6605
imp 6606 89
subst 4303 5 309 1656 4305
* 2799 127
s 6609
= 1512 6610
imp 6611 89
all 6612
imp 6613 89
* 1 6610
+ 6615 1510
= 252 6616
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
imp 6614 6621
imp 6622 89
* 2401 112
s 6624
= 7 6625
imp 6626 89
all 6627
imp 6628 89
* 1 6625
+ 6630 5
= 127 6631
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
imp 6629 6636
imp 6637 89
= 1968 6625
imp 6639 89
all 6640
imp 6641 89
+ 6630 309
= 127 6643
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
imp 6642 6648
imp 6649 89
* 2691 127
s 6651
= 2466 6652
imp 6653 89
all 6654
imp 6655 89
* 1 6652
+ 6657 400
= 252 6658
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
imp 6656 6663
imp 6664 89
= 7 6652
imp 6666 89
all 6667
imp 6668 89
+ 6657 5
= 252 6670
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
imp 6669 6675
imp 6676 89
= 309 1
imp 6677 6678
imp 6665 6679
* 2742 252
s 6681
= 169 6682
imp 6683 89
all 6684
imp 6685 89
* 1 6682
+ 6687 17
= 395 6688
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 6686 6693
imp 6694 89
= 7 6682
imp 6696 89
all 6697
imp 6698 89
+ 6687 5
= 395 6700
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
imp 6699 6705
imp 6706 89
imp 6707 104
imp 6695 6708
all 6709
= 169 6352
imp 6711 89
all 6712
imp 6713 89
+ 6357 17
= 309 6715
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
imp 6714 6720
imp 6721 89
imp 6365 104
imp 6722 6723
all 6724
all 6725
= 400 664
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
imp 662 6731
imp 6732 89
= 400 676
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
imp 675 6738
imp 6739 89
imp 6740 104
imp 6733 6741
all 6742
all 6743
all 6744
spec 689 112 1656
spec 6745 17 6746
spec 6726 309 6747
spec 6710 395 6748
spec 6680 1 6749
* 2401 252
s 6751
= 1968 6752
imp 6753 89
all 6754
imp 6755 89
* 1 6752
+ 6757 309
= 395 6758
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
imp 6756 6763
imp 6764 89
= 2466 2401
imp 6766 89
all 6767
imp 6768 89
+ 2691 1
= 6770 2691
imp 6771 89
all 6772
imp 6773 89
* 2691 395
s 6775
= 7 6776
imp 6777 89
all 6778
imp 6779 89
* 1 6776
+ 6781 5
= 309 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6780 6787
imp 6788 89
imp 6789 6677
imp 6774 6790
spec 6331 309 1656
spec 6791 395 6792
spec 92 1811 1656
mp 6769 6793 6794
mp 6765 6795 1656
mp 6650 6750 6796
= 169 1002
imp 6798 89
all 6799
imp 6800 89
* 1 1002
+ 6802 17
= 252 6803
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
imp 6801 6808
imp 6809 89
subst 6810 5 309 1656 1656
mp 6638 6797 6811
subst 6623 395 1 6812 1656
subst 6607 309 5 6608 6813
mp 526 1656 6814
intro 6815
mp 6271 6589 6816
intro 6817
dne 6818
intro 6819
intro 6820
gen 6821
gen 6822
mp 4775 1656 6823
mp 6031 6824 1656
intro 6825
mp 6034 6269 6826
intro 6827
mp 6037 6208 6828
intro 6829
mp 6206 6207 6830
intro 6831
intro 6832
mp 6060 1656 1656
intro 6834
intro 6835
mp 6062 1656 6836
intro 6837
dne 6838
mp 6060 6833 6839
intro 6840
mp 6031 1656 1656
intro 6842
intro 6843
mp 6062 1656 6844
intro 6845
dne 6846
mp 6031 6841 6847
intro 6848
mp 6063 6849 1656
mp 6165 1656 6850
intro 6851
gen 6852
mp 6065 1656 6853
intro 6854
dne 6855
mp 6135 1656 6856
intro 6857
gen 6858
mp 6068 6108 6859
intro 6860
dne 6861
intro 6862
mp 435 1656 1656
intro 6864
intro 6865
mp 821 1656 6866
intro 6867
dne 6868
mp 435 6863 6869
intro 6870
mp 820 1656 1656
intro 6872
intro 6873
mp 821 1656 6874
intro 6875
dne 6876
mp 820 6871 6877
intro 6878
mp 822 1656 1656
intro 6880
intro 6881
mp 824 1656 6882
intro 6883
dne 6884
mp 822 6879 6885
intro 6886
mp 232 1656 1656
intro 6888
intro 6889
mp 824 1656 6890
intro 6891
dne 6892
mp 232 6887 6893
intro 6894
mp 825 6895 1656
mp 6043 1656 6896
intro 6897
gen 6898
mp 827 1656 6899
intro 6900
dne 6901
mp 6016 1656 6902
intro 6903
gen 6904
mp 830 1656 6905
intro 6906
dne 6907
intro 6908
gen 6909
gen 6910
gen 6911
mp 1249 5989 6912
intro 6913
* 329 309
s 6915
= 7 6916
imp 6917 89
all 6918
imp 6919 89
* 1 6916
+ 6921 5
= 400 6922
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
imp 6920 6927
imp 6928 89
imp 6929 89
all 6930
imp 1193 89
all 6932
imp 6933 89
= 1509 244
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
imp 242 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
all 6944
spec 746 395 1656
spec 6945 252 6946
spec 6934 5 6947
= 169 6916
imp 6949 89
all 6950
imp 6951 89
+ 6921 17
= 400 6953
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
imp 6952 6958
imp 6959 89
* 420 400
s 6961
= 7 6962
imp 6963 89
all 6964
imp 6965 89
* 1 6962
+ 6967 5
= 511 6968
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
imp 6966 6973
imp 6974 89
= 169 961
imp 6976 89
all 6977
imp 6978 89
* 1 961
+ 6980 17
= 395 6981
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
imp 6979 6986
imp 6987 89
= 7 961
imp 6989 89
all 6990
imp 6991 89
+ 6980 5
= 395 6993
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
imp 6992 6998
imp 6999 89
* 420 395
s 7001
= 169 7002
imp 7003 89
all 7004
imp 7005 89
* 1 7002
+ 7007 17
= 309 7008
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
imp 7006 7013
imp 7014 89
= 7 7002
imp 7016 89
all 7017
imp 7018 89
+ 7007 5
= 309 7020
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
imp 7019 7025
imp 7026 89
imp 7027 104
imp 7015 7028
* 531 309
s 7030
= 169 7031
imp 7032 89
all 7033
imp 7034 89
* 1 7031
+ 7036 17
= 400 7037
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
imp 7035 7042
imp 7043 89
= 7 7031
imp 7045 89
all 7046
imp 7047 89
+ 7036 5
= 400 7049
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
imp 7048 7054
imp 7055 89
imp 7056 104
imp 7044 7057
all 7058
* 329 400
s 7060
= 169 7061
imp 7062 89
all 7063
imp 7064 89
* 1 7061
+ 7066 17
= 511 7067
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
imp 7065 7072
imp 7073 89
= 7 7061
imp 7075 89
all 7076
imp 7077 89
+ 7066 5
= 511 7079
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 7078 7084
imp 7085 89
imp 7086 104
imp 7074 7087
all 7088
all 7089
= 1509 664
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
imp 662 7095
imp 7096 89
= 1509 676
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
imp 675 7102
imp 7103 89
imp 7104 104
imp 7097 7105
all 7106
all 7107
all 7108
spec 689 252 1656
spec 7109 127 7110
spec 7090 17 7111
spec 7059 1 7112
spec 7029 5 7113
= 330 127
imp 7115 89
all 7116
imp 7117 89
= 563 252
imp 7119 89
all 7120
imp 7121 89
imp 6975 7027
imp 7122 7123
imp 399 6432
all 7125
spec 7126 17 1656
spec 7124 1 7127
mp 7118 7128 1656
mp 6929 7129 1656
mp 7000 7114 7130
mp 6988 7131 1656
subst 6975 1 5 7132 1656
mp 6960 1656 7133
intro 7134
gen 7135
mp 6931 6948 7136
intro 7137
dne 7138
intro 7139
intro 7140
intro 7141
gen 7142
gen 7143
gen 7144
gen 7145
gen 7146
gen 7147
gen 7148
mp 1218 6914 7149
intro 7150
imp 562 908
imp 308 7152
all 7153
+ 252 17
+ 7155 1
= 7156 5
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7154 7161
imp 7162 89
imp 7163 89
imp 308 7164
imp 7165 89
imp 7166 89
all 7167
+ 395 112
+ 7169 1
= 7170 5
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
imp 911 7175
imp 7176 89
imp 7177 89
imp 308 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
spec 921 113 1656
spec 7183 5 7184
imp 1193 251
imp 510 7186
all 7187
all 7188
imp 7189 89
imp 1362 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 1161 1132
imp 399 7199
all 7200
all 7201
imp 7202 89
all 7203
imp 1556 908
imp 308 7205
all 7206
imp 1193 1132
imp 510 7208
all 7209
all 7210
imp 7211 89
all 7212
imp 7213 89
imp 3051 7214
imp 7207 7215
imp 308 7216
= 1843 5
imp 7218 89
all 7219
imp 7220 89
imp 6431 1132
imp 1069 7222
all 7223
all 7224
imp 7225 89
all 7226
imp 7227 89
imp 7221 7228
imp 911 7229
imp 308 7230
all 7231
= 1921 5
imp 7233 89
all 7234
imp 7235 89
= 1706 1077
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
imp 1075 7241
imp 7242 89
imp 7243 1132
imp 1069 7244
all 7245
all 7246
imp 7247 89
all 7248
imp 7249 89
imp 7236 7250
imp 911 7251
imp 308 7252
all 7253
all 7254
spec 1145 127 1656
spec 7255 112 7256
spec 7232 17 7257
spec 7217 1 7258
mp 308 7259 1656
mp 7154 7260 1656
= 1501 7155
imp 7262 89
all 7263
imp 7264 89
= 1696 7169
imp 7266 89
all 7267
imp 7268 89
imp 7174 3051
imp 7269 7270
= 1843 17
imp 7272 89
all 7273
imp 7274 89
imp 108 7221
imp 7275 7276
all 7277
spec 125 127 1656
spec 7278 4469 7279
spec 7271 1 7280
= 4469 4469
spec 7263 5 1656
refl 4469
law 7284
mp 7282 7283 7285
intro 7286
mp 7265 7281 7287
mp 7160 7288 1656
mp 2137 7261 7289
imp 6431 251
imp 1445 7291
all 7292
all 7293
imp 7294 89
imp 3213 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
* 531 112
s 7304
= 563 7305
imp 7306 89
all 7307
imp 7308 89
* 1 7305
+ 7310 127
= 5 7311
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
imp 7309 7316
imp 7317 89
= 127 6049
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
imp 6047 7323
imp 7324 89
= 112 6049
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
imp 6047 7330
imp 7331 89
imp 7325 7332
imp 510 7333
all 7334
all 7335
imp 7336 89
imp 7318 7337
imp 7338 89
imp 7339 89
all 7340
imp 1556 993
imp 308 7342
all 7343
imp 1889 1055
imp 308 7345
all 7346
* 748 127
s 7348
= 169 7349
imp 7350 89
all 7351
imp 7352 89
* 1 7349
+ 7354 17
= 5 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 7353 7360
imp 7361 89
= 252 1077
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
imp 1075 7367
imp 7368 89
imp 7369 1091
imp 1445 7370
all 7371
all 7372
imp 7373 89
imp 7362 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
imp 451 7379
imp 7347 7380
imp 499 7381
imp 451 949
imp 308 7383
all 7384
= 5 6981
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
imp 6979 7390
imp 7391 89
= 395 1154
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
imp 1152 7397
imp 7398 89
= 112 1154
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
imp 1152 7404
imp 7405 89
imp 7399 7406
imp 1069 7407
all 7408
all 7409
imp 7410 89
imp 7392 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
imp 562 7416
imp 7385 7417
imp 945 7418
all 7419
spec 1107 1 1656
spec 1106 5 7421
spec 7420 112 7422
spec 7382 17 7423
mp 387 7424 1656
mp 7344 7425 1656
= 7170 17
imp 7427 89
all 7428
imp 7429 89
= 113 7169
imp 7431 89
all 7432
imp 7433 89
+ 309 127
= 128 7435
imp 7436 89
all 7437
imp 7438 89
+ 7435 1
= 7440 5
imp 7441 89
all 7442
imp 7443 89
imp 7444 1117
imp 7439 7445
spec 5130 7155 5131
spec 7446 5 7447
+ 17 252
= 7449 7155
spec 7432 252 1656
spec 4417 252 4418
mp 7450 7451 7452
intro 7453
mp 7434 7448 7454
mp 7430 7455 1656
mp 117 7426 7456
= 1890 1813
imp 7458 89
all 7459
imp 7460 89
+ 1818 395
= 17 7462
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
imp 7461 7467
imp 7468 89
imp 6454 251
imp 1807 7470
all 7471
all 7472
imp 7473 89
imp 7469 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
spec 7480 1 1656
imp 1193 7332
imp 510 7484
all 7485
all 7486
imp 7487 89
imp 7318 7488
imp 7489 89
spec 7298 17 1656
mp 7318 1656 1656
= 330 400
imp 7493 89
all 7494
imp 7495 89
= 252 6358
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
imp 6356 7501
imp 7502 89
= 127 6358
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 6356 7508
imp 7509 89
imp 7503 7510
imp 7496 7511
= 252 1154
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
imp 1152 7517
imp 7518 89
imp 7399 7519
imp 1807 7520
all 7521
spec 7522 5 1656
spec 7512 1 7523
mp 510 7524 1656
* 329 511
s 7526
= 7 7527
imp 7528 89
all 7529
imp 7530 89
* 1 7527
+ 7532 5
= 1509 7533
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
imp 7531 7538
imp 7539 89
imp 7540 7503
imp 7496 7541
imp 6454 7399
imp 1807 7543
all 7544
spec 7545 5 1656
spec 7542 1 7546
mp 510 7547 1656
mp 1193 7548 1656
mp 7325 7525 7549
intro 7550
intro 7551
gen 7552
gen 7553
mp 7487 7492 7554
intro 7555
mp 7490 7491 7556
intro 7557
mp 7300 7483 7558
intro 7559
intro 7560
mp 7336 1656 1656
intro 7562
intro 7563
mp 7338 1656 7564
intro 7565
dne 7566
mp 7336 7561 7567
intro 7568
intro 7492
intro 7570
mp 7338 1656 7571
intro 7572
dne 7573
mp 7318 7569 7574
intro 7575
mp 7339 7576 1656
mp 7482 1656 7577
intro 7578
gen 7579
mp 7341 7457 7580
intro 7581
dne 7582
mp 7303 1656 7583
intro 7584
gen 7585
mp 7204 7290 7586
intro 7587
dne 7588
intro 7589
mp 7160 1656 1656
intro 7591
intro 7592
mp 7162 1656 7593
intro 7594
dne 7595
mp 7160 7590 7596
intro 7597
mp 7154 1656 1656
intro 7599
intro 7600
mp 7162 1656 7601
intro 7602
dne 7603
mp 7154 7598 7604
intro 7605
mp 7163 1656 1656
intro 7607
intro 7608
mp 7165 1656 7609
intro 7610
dne 7611
mp 7163 7606 7612
intro 7613
mp 308 1656 1656
intro 7615
intro 7616
mp 7165 1656 7617
intro 7618
dne 7619
mp 308 7614 7620
intro 7621
mp 7166 7622 1656
mp 7198 1656 7623
intro 7624
gen 7625
mp 7168 7185 7626
intro 7627
dne 7628
gen 7629
gen 7630
gen 7631
gen 7632
mp 1178 7151 7633
intro 7634
= 169 127
imp 7636 89
all 7637
imp 7638 89
imp 1161 7332
imp 7639 7640
all 7641
all 7642
imp 7643 89
all 7644
imp 7645 89
imp 451 7646
all 7647
= 25 17
imp 7649 89
all 7650
imp 7651 89
spec 7647 5 1656
spec 92 5 1656
mp 7652 7653 7654
intro 7655
= 169 420
imp 7657 89
all 7658
imp 7659 89
imp 7660 7640
all 7661
all 7662
imp 7663 89
all 7664
imp 7665 89
imp 1000 7666
imp 7647 7667
all 7668
= 2 17
imp 7670 89
all 7671
imp 7672 89
imp 236 1133
all 7674
all 7675
imp 7676 89
all 7677
imp 7678 89
imp 7673 7679
ind 7647
= 0 244
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
imp 242 7686
imp 7687 89
imp 6056 7688
imp 236 7689
all 7690
all 7691
spec 7677 0 1656
= 169 17
imp 7694 89
all 7695
imp 7696 89
spec 181 5 1656
= 330 0
imp 7699 89
all 7700
imp 7701 89
imp 97 6337
imp 7702 7703
= 563 17
imp 7705 89
all 7706
imp 7707 89
imp 108 1608
imp 7708 7709
all 7710
spec 125 6 1656
spec 7711 0 7712
spec 7704 5 7713
mp 236 7714 1656
spec 97 5 1656
mp 7673 7715 7716
mp 7697 7698 7717
intro 7718
dne 7719
intro 7720
intro 7721
gen 7722
gen 7723
mp 7692 7693 7724
intro 7725
intro 7726
mp 7680 7681 7727
mp 451 1656 1656
= 169 531
imp 7730 89
all 7731
imp 7732 89
imp 1193 1091
imp 7733 7734
all 7735
all 7736
imp 7737 89
all 7738
imp 7739 89
imp 6365 89
all 7741
imp 1161 89
all 7743
imp 7744 89
= 511 244
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
imp 242 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
all 7755
spec 746 252 1656
spec 7756 127 7757
spec 7745 5 7758
imp 6431 7406
imp 752 7760
all 7761
all 7762
imp 7763 89
all 7764
imp 7765 89
* 420 252
s 7767
= 169 7768
imp 7769 89
all 7770
imp 7771 89
* 1 7768
+ 7773 17
= 5 7774
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
imp 7772 7779
imp 7780 89
imp 7519 7406
imp 399 7782
all 7783
all 7784
imp 7785 89
imp 7781 7786
imp 7787 89
imp 7788 89
all 7789
= 59 395
imp 7791 89
all 7792
imp 7793 89
imp 1556 7794
imp 308 7795
all 7796
* 531 395
s 7798
= 169 7799
imp 7800 89
all 7801
imp 7802 89
* 1 7799
+ 7804 17
= 5 7805
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
imp 7803 7810
imp 7811 89
= 395 1186
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
imp 1184 7817
imp 7818 89
= 112 1186
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
imp 1184 7824
imp 7825 89
imp 7819 7826
imp 510 7827
all 7828
all 7829
imp 7830 89
imp 7812 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
imp 1556 7836
imp 7797 7837
imp 1487 7838
= 59 309
imp 7840 89
all 7841
imp 7842 89
imp 451 7843
imp 308 7844
all 7845
= 5 6953
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 6952 7851
imp 7852 89
= 309 6424
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
imp 6422 7858
imp 7859 89
= 112 6424
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
imp 6422 7865
imp 7866 89
imp 7860 7867
imp 1069 7868
all 7869
all 7870
imp 7871 89
imp 7853 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 1889 7877
imp 7846 7878
imp 1920 7879
all 7880
= 400 1077
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
imp 1075 7886
imp 7887 89
imp 7888 1091
imp 1069 7889
all 7890
all 7891
imp 7892 89
imp 1065 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 451 7898
imp 1058 7899
imp 499 7900
all 7901
all 7902
spec 1107 5 1656
spec 7903 112 7904
spec 7881 17 7905
spec 7839 1 7906
mp 945 7907 1656
imp 1967 7794
imp 308 7909
spec 7910 1 1656
mp 308 7911 1656
= 128 395
imp 7913 89
all 7914
imp 7915 89
imp 2137 108
imp 3025 7917
spec 124 112 5922
spec 7918 252 7919
mp 562 7920 1656
mp 7916 7921 1656
mp 1889 7912 7922
intro 7923
intro 7924
gen 7925
mp 952 7908 7926
= 1843 127
imp 7928 89
all 7929
imp 7930 89
imp 7236 108
imp 6571 7932
spec 124 395 5922
spec 7933 112 7934
* 420 309
s 7936
= 7 7937
imp 7938 89
all 7939
imp 7940 89
* 1 7937
+ 7942 5
= 400 7943
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
imp 7941 7948
imp 7949 89
imp 7950 2465
= 8 511
imp 7952 89
all 7953
imp 7954 89
imp 1193 7955
all 7956
= 8 1509
imp 7958 89
all 7959
imp 7960 89
imp 6941 7961
all 7962
all 7963
spec 1112 395 1656
spec 7964 252 7965
spec 7957 17 7966
spec 7951 1 7967
mp 6365 7968 1656
mp 1967 7935 7969
mp 7931 7970 1656
mp 562 7927 7971
imp 6454 7826
imp 4152 7973
all 7974
all 7975
imp 7976 89
all 7977
imp 7978 89
spec 7977 1 1656
= 5 252
imp 7981 89
= 330 309
imp 7983 89
all 7984
imp 7985 89
= 395 7079
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
imp 7078 7991
imp 7992 89
= 127 7079
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
imp 7078 7998
imp 7999 89
imp 7993 8000
imp 7986 8001
= 252 6424
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 6422 8007
imp 8008 89
imp 7860 8009
imp 1445 8010
all 8011
spec 8012 5 1656
spec 8002 1 8013
mp 399 8014 1656
* 329 1509
s 8016
= 7 8017
imp 8018 89
all 8019
imp 8020 89
* 1 8017
+ 8022 5
= 1706 8023
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
imp 8021 8028
imp 8029 89
imp 8030 7993
imp 7986 8031
imp 6478 7860
imp 1445 8033
all 8034
spec 8035 5 1656
spec 8032 1 8036
mp 399 8037 1656
mp 6431 8038 1656
mp 7519 8015 8039
intro 8040
= 25 395
imp 8042 89
all 8043
imp 8044 89
spec 6574 252 6575
spec 6581 252 6582
mp 752 8047 1656
mp 8045 8046 8048
mp 7982 8049 1656
mp 399 8041 8050
mp 7406 1656 8051
intro 8052
* 6 400
s 8054
= 169 8055
imp 8056 89
all 8057
imp 8058 89
* 1 8055
+ 8060 17
= 127 8061
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
imp 8059 8066
imp 8067 89
subst 4303 5 252 1656 4305
* 748 511
s 8070
= 7 8071
imp 8072 89
all 8073
imp 8074 89
* 1 8071
+ 8076 5
= 1509 8077
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
imp 8075 8082
imp 8083 89
* 1811 400
s 8085
= 7 8086
imp 8087 89
all 8088
imp 8089 89
* 1 8086
+ 8091 5
= 127 8092
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
imp 8090 8097
imp 8098 89
= 563 8071
imp 8100 89
all 8101
imp 8102 89
+ 8076 127
= 1509 8104
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
imp 8103 8109
imp 8110 89
* 1811 1509
s 8112
= 1557 8113
imp 8114 89
all 8115
imp 8116 89
* 1 8113
+ 8118 252
= 1706 8119
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
imp 8117 8124
imp 8125 89
= 7 8113
imp 8127 89
all 8128
imp 8129 89
+ 8118 5
= 1706 8131
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
imp 8130 8136
imp 8137 89
imp 8138 4909
imp 8126 8139
* 2401 1706
s 8141
= 169 8142
imp 8143 89
all 8144
imp 8145 89
* 1 8142
+ 8147 17
= 1855 8148
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
imp 8146 8153
imp 8154 89
= 7 8142
imp 8156 89
all 8157
imp 8158 89
+ 8147 5
= 1855 8160
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
imp 8159 8165
imp 8166 89
imp 8167 104
imp 8155 8168
all 8169
* 329 1855
s 8171
= 169 8172
imp 8173 89
all 8174
imp 8175 89
* 1 8172
+ 8177 17
= 1933 8178
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
imp 8176 8183
imp 8184 89
= 7 8172
imp 8186 89
all 8187
imp 8188 89
+ 8177 5
= 1933 8190
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
imp 8189 8195
imp 8196 89
imp 8197 104
imp 8185 8198
all 8199
all 8200
= 2020 664
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
imp 662 8206
imp 8207 89
= 2020 676
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
imp 675 8213
imp 8214 89
imp 8215 104
imp 8208 8216
all 8217
all 8218
all 8219
spec 689 511 1656
spec 8220 400 8221
spec 8201 252 8222
spec 8170 112 8223
spec 8140 1 8224
mp 8111 8225 1656
mp 8084 8226 1656
subst 8099 112 1 8227 1656
intro 8228
* 6 1509
s 8230
= 169 8231
imp 8232 89
all 8233
imp 8234 89
* 1 8231
+ 8236 17
= 1706 8237
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
imp 8235 8242
imp 8243 89
= 1 395
refl 252
law 8246
subst 8245 252 5 8069 8247
subst 8244 5 252 8248 1656
mp 8084 8229 8249
subst 8068 252 5 8069 8250
mp 7406 1656 8251
intro 8252
mp 7982 8053 8253
intro 8254
dne 8255
intro 8256
intro 8257
gen 8258
gen 8259
mp 7763 7980 8260
intro 8261
intro 8262
mp 7785 1656 1656
intro 8264
intro 8265
mp 7787 1656 8266
intro 8267
dne 8268
mp 7785 8263 8269
intro 8270
mp 7781 1656 1656
intro 8272
intro 8273
mp 7787 1656 8274
intro 8275
dne 8276
mp 7781 8271 8277
intro 8278
mp 7788 8279 1656
mp 7979 1656 8280
intro 8281
gen 8282
mp 7790 7972 8283
intro 8284
dne 8285
mp 7766 1656 8286
intro 8287
gen 8288
mp 7742 7759 8289
intro 8290
dne 8291
mp 7740 1656 8292
intro 8293
gen 8294
mp 7645 7729 8295
intro 8296
dne 8297
intro 8298
= 25 168
imp 8300 89
all 8301
imp 8302 89
imp 186 108
imp 8303 8304
spec 124 193 5922
spec 8305 17 8306
spec 102 1 1656
mp 102 8307 8308
mp 1000 8309 1656
mp 451 8299 8310
intro 8311
intro 8312
gen 8313
mp 7669 7728 8314
mp 7648 7656 8315
intro 8316
intro 8317
intro 8318
gen 8319
gen 8320
gen 8321
gen 8322
mp 1146 7635 8323
intro 8324
mp 248 1656 1656
intro 8326
intro 8327
mp 250 1656 8328
intro 8329
dne 8330
+ 5 243
= 8332 127
spec 3023 243 1656
* 5 658
+ 17 8335
= 8336 1
= 1 252
refl 127
law 8339
subst 8338 127 244 1656 8340
= 25 42
spec 15 5 1656
spec 8342 243 8343
subst 8337 244 127 8341 8344
mp 8333 8334 8345
intro 8346
mp 3025 1656 8347
intro 8348
gen 8349
mp 247 8331 8350
intro 8351
dne 8352
intro 8353
gen 8354
gen 8355
gen 8356
gen 8357
mp 1113 8325 8358
intro 8359
* 6 252
s 8361
* 8362 1
* 7768 17
s 8364
= 8363 8365
imp 8366 89
all 8367
imp 8368 89
imp 5256 8369
all 8370
imp 8371 89
all 8372
imp 204 949
imp 308 8374
all 8375
* 6 395
s 8377
* 8378 1
* 6352 17
s 8380
= 8379 8381
imp 8382 89
all 8383
imp 8384 89
imp 1000 8385
all 8386
imp 8387 89
all 8388
imp 8389 89
imp 8376 8390
imp 945 8391
spec 1017 17 1656
spec 8392 5 8393
mp 499 8394 1656
mp 1058 8395 1656
= 330 7768
imp 8397 89
all 8398
imp 8399 89
+ 7773 112
= 5 8401
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
imp 8400 8406
imp 8407 89
imp 1161 7406
imp 399 8409
all 8410
all 8411
imp 8412 89
imp 8408 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
* 658 5
s 8419
* 657 252
+ 8421 17
* 8420 8422
+ 252 8423
= 8424 664
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
imp 662 8429
imp 8430 89
* 7799 112
s 8432
* 7798 309
+ 8434 127
* 8433 8435
+ 309 8436
= 8437 1077
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
imp 1075 8442
imp 8443 89
imp 1084 8444
imp 1069 8445
all 8446
all 8447
imp 8448 89
imp 8431 8449
imp 8450 89
s 643
* 237 127
+ 8453 5
* 8452 8454
+ 127 8455
spec 8416 8456 1656
= 25 657
imp 8458 89
all 8459
imp 8460 89
imp 121 6580
spec 175 5 1656
spec 8462 237 8463
= 128 657
imp 8465 89
all 8466
imp 8467 89
= 113 252
imp 8469 89
all 8470
imp 8471 89
imp 2137 121
imp 8472 8473
spec 3194 112 3195
spec 8474 237 8475
mp 2271 8476 1656
+ 6232 1
= 8478 657
imp 8479 89
all 8480
imp 8481 89
= 128 6232
imp 8483 89
all 8484
imp 8485 89
* 51 252
= 1501 8487
imp 8488 89
all 8489
imp 8490 89
+ 8487 1
= 8492 5
imp 8493 89
all 8494
imp 8495 89
imp 8496 2137
imp 8491 8497
= 1696 17
imp 8499 89
all 8500
imp 8501 89
imp 108 3051
imp 8502 8503
all 8504
spec 125 112 1656
spec 8505 6209 8506
spec 8498 237 8507
= 112 6209
imp 4909 2137
spec 110 112 1656
spec 8510 6209 8511
= 1 6232
spec 56 112 1656
refl 6209
law 8515
subst 8513 6209 112 8514 8516
mp 8509 8512 8517
mp 8486 8508 8518
= 128 127
imp 8520 89
all 8521
imp 8522 89
= 304 420
imp 8524 89
all 8525
imp 8526 89
= 8492 421
imp 8528 89
all 8529
imp 8530 89
imp 2137 8531
imp 8527 8532
= 304 531
imp 8534 89
all 8535
imp 8536 89
+ 6247 1
= 8538 532
imp 8539 89
all 8540
imp 8541 89
imp 108 8542
imp 8537 8543
all 8544
= 8538 148
imp 8546 89
all 8547
imp 8548 89
imp 108 8549
imp 499 8550
all 8551
all 8552
spec 157 51 1656
spec 8553 168 8554
spec 8545 112 8555
spec 8533 112 8556
spec 483 17 1656
mp 5510 8557 8558
spec 92 112 1656
mp 8523 8559 8560
mp 8482 8519 8561
mp 8468 8477 8562
mp 8461 8464 8563
mp 662 1656 8564
* 1 8454
+ 8566 127
* 8567 238
+ 8568 5
= 8456 8569
spec 8426 8567 1656
s 1032
* 8572 8422
+ 252 8573
* 1 8422
+ 8575 252
* 8576 658
+ 8577 17
= 8574 8578
* 7768 1
s 8580
* 7767 395
+ 8582 5
* 8581 8583
+ 395 8584
* 1 8583
+ 8586 395
* 8587 7768
+ 8588 5
= 8585 8589
all 8590
* 7799 1
s 8592
* 7798 17
+ 8594 5
* 8593 8595
+ 17 8596
* 1 8595
+ 8598 17
* 8599 7799
+ 8600 5
= 8597 8601
all 8602
all 8603
spec 1030 237 1656
spec 8604 127 8605
spec 8591 5 8606
spec 8579 1 8607
mp 8570 8571 8608
intro 8609
mp 8428 8565 8610
intro 8611
mp 8431 1656 8612
* 1071 1
= 8614 8436
imp 8615 89
all 8616
imp 8617 89
* 6916 1
= 8619 5
imp 8620 89
all 8621
imp 8622 89
+ 400 5
= 8624 6953
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
imp 6952 8629
imp 8630 89
imp 8623 8631
imp 6960 8632
+ 8582 112
* 8365 8634
= 169 6962
imp 8636 89
all 8637
imp 8638 89
+ 6967 17
= 511 8640
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
imp 8639 8645
imp 8646 89
* 6962 1
= 8648 5
imp 8649 89
all 8650
imp 8651 89
+ 511 5
= 8653 8640
imp 8654 89
all 8655
imp 8656 89
imp 8657 89
imp 8639 8658
imp 8659 89
imp 8652 8660
imp 8647 8661
all 8662
= 169 7527
imp 8664 89
all 8665
imp 8666 89
+ 7532 17
= 1509 8668
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
imp 8667 8673
imp 8674 89
* 7527 1
= 8676 5
imp 8677 89
all 8678
imp 8679 89
+ 1509 5
= 8681 8668
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
imp 8667 8686
imp 8687 89
imp 8680 8688
imp 8675 8689
all 8690
all 8691
= 1706 664
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
imp 662 8697
imp 8698 89
+ 1706 5
= 8700 664
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
imp 662 8705
imp 8706 89
imp 1036 8707
imp 8699 8708
all 8709
all 8710
all 8711
spec 1050 395 1656
spec 8712 252 8713
spec 8692 5 8714
spec 8663 1 8715
spec 8633 8635 8716
mp 1084 8717 1656
= 8614 8433
imp 8719 89
all 8720
imp 8721 89
* 748 309
s 8723
* 8724 127
s 8725
= 8619 8726
imp 8727 89
all 8728
imp 8729 89
* 8726 5
= 8619 8731
imp 8732 89
all 8733
imp 8734 89
imp 8730 8735
= 8648 17
imp 8737 89
all 8738
imp 8739 89
= 8648 69
imp 8741 89
all 8742
imp 8743 89
imp 8740 8744
all 8745
spec 893 8362 1656
spec 8746 8365 8747
spec 8736 8634 8748
* 6 309
s 8750
* 8751 1
= 8752 8726
imp 8753 89
all 8754
imp 8755 89
imp 3056 8756
spec 8757 5 1656
mp 1069 8758 1656
mp 8722 8749 8759
mp 8618 8718 8760
intro 8761
intro 8762
gen 8763
gen 8764
mp 8448 8613 8765
intro 8766
mp 8451 8457 8767
intro 8768
mp 8418 1656 8769
intro 8770
gen 8771
mp 8373 8396 8772
intro 8773
dne 8774
intro 8775
intro 8776
intro 8777
gen 8778
gen 8779
gen 8780
gen 8781
mp 1108 8360 8782
intro 8783
mp 662 1656 1656
intro 8785
intro 8786
mp 670 1656 8787
intro 8788
dne 8789
mp 662 1656 8790
mp 668 1656 1656
intro 8792
intro 8793
mp 670 1656 8794
intro 8795
dne 8796
+ 395 17
= 8798 8401
imp 8799 89
all 8800
imp 8801 89
= 8580 17
imp 8803 89
all 8804
+ 309 112
+ 7804 127
= 8806 8807
imp 8808 89
all 8809
imp 8810 89
* 8 7768
+ 8812 112
= 8798 8813
spec 8809 8 1656
* 18 7799
+ 8816 127
= 4416 8817
* 5 7768
+ 8819 112
= 1 309
refl 395
law 8822
subst 8821 395 8820 1656 8823
* 17 7799
+ 8825 127
+ 8826 1
= 8827 8817
* 7799 5
= 1 8829
refl 8580
law 8831
subst 8830 8580 17 1656 8832
subst 4912 17 8580 8833 4920
+ 8826 8829
= 8835 1
* 127 252
* 1 8837
* 5 8837
+ 253 112
+ 8839 8840
+ 5 8841
+ 2633 8842
+ 8838 8843
+ 1 8844
= 1 8817
= 8817 1
+ 8839 253
+ 5 8848
+ 2633 8849
+ 8838 8850
+ 1 8851
+ 8852 112
* 252 395
* 5 8854
* 17 8854
+ 8856 4910
+ 17 8857
+ 691 8858
+ 8855 8859
+ 5 8860
+ 8861 127
= 8862 1
+ 8851 112
+ 1 8864
+ 8860 127
+ 5 8866
= 8867 8
= 8866 1
+ 8850 112
+ 8838 8870
+ 8859 127
+ 8855 8872
+ 8855 1
= 8873 8874
= 8872 1
+ 8849 112
+ 2633 8877
+ 8858 127
+ 691 8879
= 8880 2609
= 8879 1
+ 8848 112
+ 5 8883
+ 8857 127
+ 17 8885
= 8886 25
+ 8857 1
+ 4910 1
+ 8856 8889
= 8888 8890
* 395 309
* 112 8892
+ 8893 5
+ 8894 1
+ 8893 8
= 8895 8896
all 8897
spec 23 8839 1656
spec 8898 253 8899
spec 8891 112 8900
refl 8884
law 8902
subst 8887 8883 8841 8901 8903
+ 8858 1
+ 17 8888
= 8905 8906
+ 112 8
= 159 8908
all 8909
spec 23 5 1656
spec 8910 8848 8911
spec 8907 112 8912
subst 8882 8884 8842 8904 8913
refl 8878
law 8915
subst 8881 8877 8842 8914 8916
+ 8859 1
+ 691 8905
= 8918 8919
+ 2614 5
+ 8921 1
+ 2614 8
= 8922 8923
all 8924
spec 23 2633 1656
spec 8925 8849 8926
spec 8920 112 8927
subst 8876 8878 8843 8917 8928
refl 8871
law 8930
subst 8875 8870 8843 8929 8931
+ 8860 1
+ 8855 8918
= 8933 8934
* 17 8892
+ 8936 5
+ 8937 1
+ 8936 8
= 8938 8939
all 8940
spec 23 8838 1656
spec 8941 8850 8942
spec 8935 112 8943
subst 8869 8871 8844 8932 8944
refl 8865
law 8946
subst 8868 8864 8844 8945 8947
+ 8861 1
+ 5 8933
= 8949 8950
spec 23 1 1656
spec 22 8851 8952
spec 8951 112 8953
subst 8863 8865 8845 8948 8954
+ 1 127
= 8817 8956
= 8816 1
+ 8837 252
+ 51 8959
* 13 8960
+ 5 17
+ 8854 395
+ 51 8963
* 8962 8964
= 8965 1
+ 8838 2633
+ 1 8967
+ 8968 8849
+ 8855 691
+ 5 8970
+ 8971 8858
= 8972 1
+ 8967 8849
+ 1 8974
+ 8970 8858
+ 5 8976
= 8977 8
+ 8970 1
+ 8855 2609
= 8979 8980
spec 8941 2633 8942
spec 8981 8849 8982
refl 8975
law 8984
subst 8978 8974 8851 8983 8985
+ 8971 1
+ 5 8979
= 8987 8988
spec 22 8967 8952
spec 8989 8849 8990
subst 8973 8975 8852 8986 8991
* 1 8960
* 5 8960
+ 8993 8994
* 5 8964
* 17 8964
+ 8996 8997
= 8998 1
+ 8968 8994
+ 8971 8997
= 9001 8987
= 8997 1
* 5 51
* 5 8959
+ 9004 9005
* 17 51
* 17 8963
+ 9007 9008
= 9009 1
+ 5 9005
+ 17 9008
= 9012 25
+ 8854 1
* 17 9014
+ 8856 70
= 9015 9016
* 112 8
+ 148 882
= 9018 9019
all 9020
spec 74 5 1656
spec 9021 8837 9022
spec 9017 252 9023
refl 9011
law 9025
subst 9013 9005 8848 9024 9026
+ 1 9008
= 9009 9028
refl 9006
law 9030
subst 9029 9004 5 4098 9031
subst 9010 9011 8849 9027 9032
* 17 304
+ 9007 70
= 9034 9035
spec 9021 51 9022
spec 9036 8959 9037
subst 9003 9006 8849 9033 9038
refl 9000
law 9040
subst 9002 8994 8849 9039 9041
+ 1 8997
= 8998 9043
= 8996 1
* 1 8959
+ 52 9046
* 5 8963
+ 9004 9048
= 9049 1
+ 1 9046
+ 5 9048
= 9052 8
* 5 9014
+ 8855 59
= 9054 9055
spec 74 1 1656
spec 73 8837 9057
spec 9056 252 9058
refl 9051
law 9060
subst 9053 9046 8967 9059 9061
+ 1 9048
= 9049 9063
spec 53 1 1656
refl 9047
law 9066
subst 9064 52 1 9065 9067
subst 9050 9051 8968 9062 9068
* 5 304
+ 9004 59
= 9070 9071
spec 73 51 9057
spec 9072 8959 9073
subst 9045 9047 8968 9069 9074
refl 8995
law 9076
subst 9044 8993 8968 9075 9077
subst 8999 9000 8969 9042 9078
* 8962 1
+ 59 70
= 9080 9081
spec 80 1 1656
spec 79 5 9083
spec 9082 8960 9084
subst 8966 8995 8969 9079 9085
subst 8966 8969 8852 8992 9086
* 13 7768
* 8962 7799
= 9089 9080
= 7799 1
+ 8959 51
+ 8963 51
= 9093 1
+ 51 252
+ 8837 9095
+ 8854 304
+ 51 9014
= 9097 9098
+ 8892 8
+ 8892 1
+ 5 9101
= 9100 9102
all 9103
spec 34 8837 1656
spec 9104 51 9105
spec 9099 252 9106
+ 8837 4459
+ 395 51
+ 8854 9109
= 9110 9014
+ 1 395
= 1696 9112
spec 15 252 1656
spec 9113 51 9114
refl 9108
law 9116
subst 9111 4459 9095 9115 9117
+ 8963 1
+ 8854 1696
= 9119 9120
+ 8892 5
+ 9122 1
= 9123 9100
all 9124
spec 23 8837 1656
spec 9125 252 9126
spec 9121 51 9127
subst 9094 9108 9096 9118 9128
subst 9094 9096 8960 9107 9129
s 8959
= 1 9093
+ 8959 0
s 9133
+ 8963 0
s 9135
= 9136 193
add0 8959
law 9138
refl 9134
law 9140
subst 9137 9133 8959 9139 9141
addS 8959 0
law 9143
subst 9094 9134 9131 9142 9144
refl 9092
law 9146
subst 9132 9092 9131 9145 9147
= 7799 193
= 7798 1
* 4445 252
* 9095 395
= 9152 1
+ 252 8837
spec 9113 8837 9114
+ 8487 8837
* 51 395
+ 9157 8854
+ 1 8854
= 9158 9159
spec 56 252 1656
refl 9156
law 9162
subst 9160 8487 252 9161 9163
* 9095 1
+ 55 3517
= 9165 9166
+ 51 5
* 9168 1
+ 55 59
= 9169 9170
all 9171
spec 80 51 1656
spec 9172 127 9173
spec 9167 252 9174
subst 9153 9156 9154 9164 9175
subst 9153 9154 8959 9155 9176
= 7798 4184
= 531 1
= 1 4459
= 4459 1
+ 127 0
s 9182
= 4023 193
add0 127
law 9185
refl 9183
law 9187
subst 9184 9182 127 9186 9188
addS 127 0
law 9190
subst 9181 9183 420 9189 9191
refl 4457
law 9193
subst 9180 4457 420 9192 9194
subst 9179 4457 4445 4462 9195
refl 7767
law 9197
subst 9178 420 4445 9196 9198
subst 9150 9151 8959 9177 9199
refl 7768
law 9201
subst 9149 7767 8959 9200 9202
subst 9091 9131 9092 9148 9203
subst 9091 9092 8960 9130 9204
refl 9088
law 9206
subst 9090 7768 8960 9205 9207
= 8816 7804
spec 8342 1 8343
refl 8812
law 9211
subst 9209 8 13 9210 9212
subst 8958 9088 8961 9208 9213
subst 8958 8961 8852 9087 9214
refl 8813
law 9216
subst 8957 8812 8852 9215 9217
subst 8847 8853 8845 8955 9218
subst 8846 8813 8845 9219 9217
+ 8842 8968
+ 4910 127
+ 8856 9222
+ 17 9223
+ 9224 8971
= 9225 1
+ 2633 8841
+ 8838 9227
+ 1 9228
+ 5 9229
+ 691 9223
+ 8855 9231
+ 5 9232
+ 17 9233
= 9234 1
+ 5 9228
+ 1 9236
+ 17 9232
+ 5 9238
= 9239 8
= 9238 1
+ 5 9227
+ 8838 9242
+ 17 9231
+ 8855 9244
= 9245 8874
+ 17 2609
+ 691 25
= 9247 9248
+ 5 113
= 8908 9250
all 9251
spec 34 5 1656
spec 9252 2633 9253
spec 9249 8841 9254
refl 9243
law 9256
subst 9246 9242 8843 9255 9257
+ 17 8874
+ 8855 25
= 9259 9260
spec 9252 8838 9253
spec 9261 9227 9262
subst 9241 9243 8844 9258 9263
refl 9237
law 9265
subst 9240 9236 8844 9264 9266
spec 9252 1 9253
spec 32 9228 9268
subst 9235 9237 8845 9267 9269
+ 8841 8968
+ 5 9271
+ 9223 8971
+ 17 9273
= 9274 25
= 9273 1
+ 2633 8840
+ 8838 9277
+ 1 9278
+ 8839 9279
+ 691 9222
+ 8855 9281
+ 5 9282
+ 8856 9283
= 9284 1
+ 8839 9278
+ 1 9286
+ 8856 9282
+ 5 9288
= 9289 8
= 9288 1
+ 8839 9277
+ 8838 9292
+ 8856 9281
+ 8855 9294
= 9295 8874
+ 8856 2609
+ 8856 1
+ 691 9298
= 9297 9299
+ 8893 1
+ 5 9301
= 8896 9302
all 9303
spec 34 8839 1656
spec 9304 2633 9305
spec 9300 8840 9306
refl 9293
law 9308
subst 9296 9292 9227 9307 9309
+ 8856 8874
+ 8855 9298
= 9311 9312
spec 9304 8838 9305
spec 9313 9277 9314
subst 9291 9293 9228 9310 9315
refl 9287
law 9317
subst 9290 9286 9228 9316 9318
+ 8856 8
+ 5 9298
= 9320 9321
spec 9304 1 9305
spec 9322 9278 9323
subst 9285 9287 9229 9319 9324
+ 8840 8968
+ 8839 9326
+ 9222 8971
+ 8856 9328
= 9329 9298
= 9328 1
+ 2633 112
+ 8838 9332
+ 1 9333
+ 253 9334
+ 691 127
+ 8855 9336
+ 5 9337
+ 4910 9338
= 9339 1
+ 253 9333
+ 1 9341
+ 4910 9337
+ 5 9343
= 9344 8
= 9343 1
+ 253 9332
+ 8838 9347
+ 4910 9336
+ 8855 9349
= 9350 8874
+ 4910 2609
+ 691 8889
= 9352 9353
+ 5062 8
+ 5062 1
+ 5 9356
= 9355 9357
all 9358
spec 34 253 1656
spec 9359 2633 9360
spec 9354 112 9361
refl 9348
law 9363
subst 9351 9347 9277 9362 9364
+ 4910 8874
+ 8855 8889
= 9366 9367
spec 9359 8838 9360
spec 9368 9332 9369
subst 9346 9348 9278 9365 9370
refl 9342
law 9372
subst 9345 9341 9278 9371 9373
+ 4910 8
+ 5 8889
= 9375 9376
spec 9359 1 9360
spec 9377 9333 9378
subst 9340 9342 9279 9374 9379
+ 112 8968
+ 253 9381
+ 127 8971
+ 4910 9383
= 9384 8889
= 9383 1
+ 112 8967
+ 1 9387
+ 127 8970
+ 5 9389
= 9390 8
= 9389 1
+ 112 2633
+ 8838 9393
+ 127 691
+ 8855 9395
= 9396 8874
= 128 8956
spec 15 112 1656
spec 9398 2633 9399
refl 9394
law 9401
subst 9397 9393 9332 9400 9402
+ 127 8874
+ 8855 128
= 9404 9405
+ 252 8
+ 5 1501
= 9407 9408
all 9409
spec 34 112 1656
spec 9410 8838 9411
spec 9406 2633 9412
subst 9392 9394 9333 9403 9413
refl 9388
law 9415
subst 9391 9387 9333 9414 9416
spec 9410 1 9411
spec 4452 8967 9418
subst 9386 9388 9334 9417 9419
refl 9382
law 9421
subst 9385 9381 9334 9420 9422
+ 9222 1
+ 4910 128
= 9424 9425
+ 5062 5
+ 9427 1
= 9428 9355
all 9429
spec 23 253 1656
spec 9430 112 9431
spec 9426 8968 9432
subst 9331 9382 9335 9423 9433
subst 9331 9335 9279 9380 9434
refl 9327
law 9436
subst 9330 9326 9279 9435 9437
+ 9223 1
+ 8856 9424
= 9439 9440
spec 8898 8840 8899
spec 9441 8968 9442
subst 9276 9327 9280 9438 9443
subst 9276 9280 9229 9325 9444
refl 9272
law 9446
subst 9275 9271 9229 9445 9447
+ 9224 1
+ 17 9439
= 9449 9450
spec 8910 8841 8911
spec 9451 8968 9452
subst 9226 9272 9230 9448 9453
subst 9226 9230 8845 9270 9454
+ 8842 8580
+ 9224 8829
= 9457 9449
= 8829 1
* 8960 1
* 8964 5
= 9461 1
* 8959 1
+ 55 9463
* 8963 5
+ 218 9465
= 9466 1
+ 1 9463
+ 5 9465
= 9469 8
= 9465 1
* 8837 1
+ 9472 3517
* 8854 5
* 395 5
+ 9474 9475
= 9476 1
+ 8838 3517
+ 8855 9475
= 9479 8874
* 395 1
= 9481 4184
spec 66 252 1656
spec 9482 1 9483
refl 9478
law 9485
subst 9480 3517 2633 9484 9486
+ 1 9475
= 9476 9488
= 9474 1
* 127 2633
* 252 691
= 9492 1
* 4321 252
* 253 1
* 5 3517
= 9495 9496
spec 85 127 4317
spec 9497 252 9498
* 3512 252
* 4332 395
= 9501 4184
= 3517 2633
spec 66 127 1656
spec 9503 1 9504
refl 9500
law 9506
subst 9502 3512 4321 9505 9507
= 1 9501
* 9475 1
* 395 59
= 9510 9511
all 9512
spec 86 127 1656
spec 9513 1 9514
spec 4335 252 9515
subst 9509 9500 9491 9516 9507
subst 9493 9500 9494 9508 9517
subst 9493 9494 8838 9499 9518
* 127 3517
* 252 9475
= 9521 3517
refl 9520
law 9523
subst 9522 3517 2633 9484 9524
* 8854 1
* 252 9481
= 9526 9527
spec 9513 252 9514
spec 9528 1 9529
subst 9490 9520 9491 9525 9530
subst 9490 9491 8838 9519 9531
refl 9473
law 9533
subst 9489 9472 8838 9532 9534
subst 9477 9478 8967 9487 9535
* 8963 1
+ 9526 9481
= 9537 9538
* 9122 1
* 8892 1
+ 9541 59
= 9540 9542
all 9543
spec 80 8837 1656
spec 9544 252 9545
spec 9539 1 9546
subst 9471 9473 8967 9536 9547
refl 9468
law 9549
subst 9470 9463 8967 9548 9550
+ 1 9465
= 9466 9552
spec 56 1 1656
refl 9464
law 9555
subst 9553 55 1 9554 9556
subst 9467 9468 8968 9551 9557
* 8964 1
+ 55 9537
= 9559 9560
spec 9172 8959 9173
spec 9561 1 9562
subst 9462 9464 8968 9558 9563
= 8829 64
subst 9565 7768 8960 9205 8832
subst 9459 9460 8968 9564 9566
refl 9456
law 9568
subst 9458 8580 8968 9567 9569
+ 1 8829
= 8835 9571
= 8826 1
= 8826 8956
= 8825 1
= 8825 70
refl 8819
law 9577
subst 9576 7768 8960 9205 9578
subst 9575 8994 8849 9039 9579
refl 8820
law 9581
subst 9574 8819 8849 9580 9582
subst 9573 8877 8842 8914 9583
+ 8820 8580
refl 9585
law 9586
subst 9572 8820 8842 9584 9587
subst 8836 9456 9221 9570 9588
subst 8836 9221 8845 9455 9589
subst 8836 8845 8813 9220 9590
subst 8828 8580 17 8834 9591
subst 8818 8820 395 8824 9592
mp 8814 8815 9593
intro 9594
mp 8811 1656 9595
intro 9596
gen 9597
mp 8805 1656 9598
intro 9599
dne 9600
mp 8802 1656 9601
intro 9602
gen 9603
mp 667 8797 9604
intro 9605
dne 9606
mp 1041 8791 9607
intro 9608
intro 9609
intro 9610
gen 9611
gen 9612
gen 9613
gen 9614
gen 9615
mp 1051 8784 9616
intro 9617
+ 4019 17
* 422 9619
+ 112 9620
= 9621 1
* 1 355
* 17 112
* 1 9624
* 112 112
* 17 9626
* 1 9627
+ 17 9624
+ 5 9629
+ 9628 9630
+ 9625 9631
+ 9623 9632
+ 64 9633
* 5 9619
+ 9635 112
* 9636 420
+ 9637 17
= 1 9638
= 9638 1
+ 9628 9629
+ 9625 9641
+ 9623 9642
+ 64 9643
+ 9644 5
* 5 6082
* 112 127
* 5 9647
* 127 127
* 112 9649
* 5 9650
+ 112 9647
+ 9651 9652
+ 9648 9653
+ 9646 9654
+ 1307 9655
+ 9656 17
= 9657 1
+ 9643 5
+ 64 9659
+ 9655 17
+ 1307 9661
+ 1307 1
= 9662 9663
= 9661 1
+ 9642 5
+ 9623 9666
+ 9654 17
+ 9646 9668
+ 9646 1
= 9669 9670
= 9668 1
+ 9641 5
+ 9625 9673
+ 9653 17
+ 9648 9675
+ 9648 1
= 9676 9677
= 9675 1
+ 9629 5
+ 9628 9680
+ 9652 17
+ 9651 9682
+ 9651 1
= 9683 9684
= 9682 1
+ 5 9624
+ 17 9687
+ 112 25
+ 17 113
= 9689 9690
spec 4453 5 4454
spec 9691 9624 9692
+ 9624 5
+ 17 9694
+ 9647 17
+ 112 9696
= 9697 113
+ 9647 1
+ 1 9647
= 9699 9700
spec 15 9624 1656
spec 9701 5 9702
refl 9695
law 9704
subst 9698 9694 9687 9703 9705
+ 9652 1
+ 112 9699
= 9707 9708
spec 4472 9624 4473
spec 9709 5 9710
subst 9686 9695 9688 9706 9711
subst 9686 9688 9630 9693 9712
refl 9681
law 9714
subst 9685 9680 9630 9713 9715
+ 9653 1
+ 9651 9707
= 9717 9718
* 252 252
* 127 9720
* 17 9721
+ 9722 5
+ 9723 1
+ 9722 8
= 9724 9725
all 9726
spec 23 9628 1656
spec 9727 9629 9728
spec 9719 5 9729
subst 9679 9681 9631 9716 9730
refl 9674
law 9732
subst 9678 9673 9631 9731 9733
+ 9654 1
+ 9648 9717
= 9735 9736
* 17 8837
+ 9738 5
+ 9739 1
+ 9738 8
= 9740 9741
all 9742
spec 23 9625 1656
spec 9743 9641 9744
spec 9737 5 9745
subst 9672 9674 9632 9734 9746
refl 9667
law 9748
subst 9671 9666 9632 9747 9749
+ 9655 1
+ 9646 9735
= 9751 9752
* 17 1219
+ 9754 5
+ 9755 1
+ 9754 8
= 9756 9757
all 9758
spec 23 9623 1656
spec 9759 9642 9760
spec 9753 5 9761
subst 9665 9667 9633 9750 9762
refl 9660
law 9764
subst 9664 9659 9633 9763 9765
+ 9656 1
+ 1307 9751
= 9767 9768
+ 9694 1
+ 9624 8
= 9770 9771
all 9772
spec 23 64 1656
spec 9773 9643 9774
spec 9769 5 9775
subst 9658 9660 9634 9766 9776
= 9638 42
= 9637 1
+ 9625 17
+ 64 9780
* 9781 4389
+ 9648 112
+ 1307 9783
* 9784 4445
= 9785 1
+ 64 9623
+ 9787 9642
+ 1307 9646
+ 9789 1
+ 1307 9670
= 9790 9791
spec 9773 9623 9774
spec 9792 9642 9793
* 64 4389
* 9780 4389
+ 9795 9796
* 1307 4445
* 9783 4445
+ 9798 9799
= 9800 1
+ 9787 9796
+ 9789 9799
= 9803 9790
= 9799 1
+ 9625 9628
+ 9806 9629
+ 9648 9651
+ 9808 1
+ 9648 9684
= 9809 9810
spec 9743 9628 9744
spec 9811 9629 9812
* 9625 4389
* 17 4389
+ 9814 9815
* 9648 4445
* 112 4445
+ 9817 9818
= 9819 1
+ 9806 9815
+ 9808 9818
= 9822 9809
= 9818 1
+ 9007 9624
* 112 51
+ 9826 9647
= 9827 9700
spec 53 17 1656
refl 9825
law 9830
subst 9828 9007 17 9829 9831
* 112 304
+ 9826 882
= 9833 9834
* 127 8
+ 3587 3512
= 9836 9837
all 9838
spec 74 17 1656
spec 9839 51 9840
spec 9835 112 9841
subst 9824 9825 9629 9832 9842
refl 9821
law 9844
subst 9823 9815 9629 9843 9845
+ 1 9818
= 9819 9847
= 9817 1
* 9625 51
* 9625 112
+ 9850 9851
* 9648 51
* 9648 127
+ 9853 9854
= 9855 1
+ 9625 9851
+ 9648 9854
= 9858 9677
= 9854 1
* 9624 112
* 1 9861
* 9647 127
* 5 9863
= 9864 59
* 9647 1
* 112 3512
= 9866 9867
all 4331
spec 86 17 1656
spec 9869 112 9870
spec 9868 112 9871
refl 9862
law 9873
subst 9865 9861 9627 9872 9874
* 9648 1
* 5 9866
= 9876 9877
spec 85 9624 4317
spec 9878 112 9879
subst 9860 9862 9628 9875 9880
refl 9857
law 9882
subst 9859 9851 9628 9881 9883
+ 1 9854
= 9855 9885
spec 53 9625 1656
refl 9852
law 9888
subst 9886 9850 9625 9887 9889
subst 9856 9857 9806 9884 9890
* 9648 304
+ 9853 9876
= 9892 9893
* 9738 8
* 9738 5
* 9738 1
+ 9896 9897
= 9895 9898
all 9899
spec 74 9625 1656
spec 9900 51 9901
spec 9894 112 9902
subst 9849 9852 9806 9891 9903
refl 9816
law 9905
subst 9848 9814 9806 9904 9906
subst 9820 9821 9807 9846 9907
* 9783 1
+ 9876 882
= 9909 9910
* 9739 1
+ 9897 59
= 9912 9913
all 9914
spec 80 9625 1656
spec 9915 17 9916
spec 9911 4389 9917
subst 9805 9816 9807 9908 9918
subst 9805 9807 9642 9813 9919
refl 9802
law 9921
subst 9804 9796 9642 9920 9922
+ 1 9799
= 9800 9924
= 9798 1
* 64 51
* 64 112
+ 9927 9928
* 1307 51
* 1307 127
+ 9930 9931
= 9932 1
+ 64 9928
+ 1307 9931
= 9935 9663
* 1307 1
* 5 70
= 9937 9938
spec 85 5 4317
spec 9939 112 9940
refl 9934
law 9942
subst 9936 9928 9623 9941 9943
+ 1 9931
= 9932 9945
spec 53 64 1656
refl 9929
law 9948
subst 9946 9927 64 9947 9949
subst 9933 9934 9787 9944 9950
* 1307 304
+ 9930 9937
= 9952 9953
* 9624 8
* 9624 5
* 9624 1
+ 9956 9957
= 9955 9958
all 9959
spec 74 64 1656
spec 9960 51 9961
spec 9954 112 9962
subst 9926 9929 9787 9951 9963
refl 9797
law 9965
subst 9925 9795 9787 9964 9966
subst 9801 9802 9788 9923 9967
* 9784 1
+ 9937 9909
= 9969 9970
* 9694 1
+ 9957 59
= 9972 9973
all 9974
spec 80 64 1656
spec 9975 9780 9976
spec 9971 4389 9977
subst 9786 9797 9788 9968 9978
subst 9786 9788 9644 9794 9979
* 9781 329
* 9784 420
= 9982 9969
= 420 1
spec 9398 51 9399
= 1 4457
= 4457 1
= 9183 193
add0 112
law 9989
refl 4424
law 9991
subst 9988 4131 112 9990 9992
addS 112 0
law 9994
subst 9987 4424 329 9993 9995
refl 4420
law 9997
subst 9986 4420 329 9996 9998
subst 9984 4420 4389 9985 9999
refl 9981
law 10001
subst 9983 329 4389 10000 10002
* 1 420
= 9637 10004
= 9636 1
+ 64 9625
+ 10007 17
+ 1307 9648
+ 10009 1
+ 1307 9677
= 10010 10011
spec 9773 9625 9774
spec 10012 17 10013
= 9636 4416
= 9635 1
* 1 9687
* 5 25
+ 1307 59
= 10018 10019
spec 73 5 9057
spec 10020 9624 10021
= 9635 59
= 9619 1
= 9619 42
spec 4322 17 4323
refl 1020
law 10027
subst 10025 934 9624 10026 10028
subst 10024 9694 9687 9703 10029
refl 1023
law 10031
subst 10023 1020 9687 10030 10032
subst 10016 10017 10007 10022 10033
refl 1024
law 10035
subst 10015 1023 10007 10034 10036
subst 10006 10008 9781 10014 10037
refl 1025
law 10039
subst 10005 1024 9781 10038 10040
subst 9779 9981 9782 10003 10041
subst 9779 9782 9644 9980 10042
refl 1026
law 10044
subst 9778 1025 9644 10043 10045
subst 9640 9645 9634 9777 10046
subst 9639 1026 9634 10047 10045
+ 9628 9687
+ 9625 10049
+ 9623 10050
+ 64 10051
+ 17 10052
+ 17 9647
+ 9651 10054
+ 9648 10055
+ 9646 10056
+ 1307 10057
+ 112 10058
= 10059 1
+ 17 10051
+ 64 10061
+ 112 10057
+ 1307 10063
= 10064 9663
= 10063 1
+ 17 10050
+ 9623 10067
+ 112 10056
+ 9646 10069
= 10070 9670
= 10069 1
+ 17 10049
+ 9625 10073
+ 112 10055
+ 9648 10075
= 10076 9677
= 10075 1
+ 9628 9688
+ 112 10054
+ 9651 10080
= 10081 9684
refl 10079
law 10083
subst 10082 9688 9630 9693 10084
+ 112 9684
+ 9651 113
= 10086 10087
spec 4453 9628 4454
spec 10088 9687 10089
subst 10078 10079 9631 10085 10090
refl 10074
law 10092
subst 10077 10073 9631 10091 10093
+ 112 9677
+ 9648 113
= 10095 10096
spec 4453 9625 4454
spec 10097 10049 10098
subst 10072 10074 9632 10094 10099
refl 10068
law 10101
subst 10071 10067 9632 10100 10102
+ 112 9670
+ 9646 113
= 10104 10105
spec 4453 9623 4454
spec 10106 10050 10107
subst 10066 10068 9633 10103 10108
refl 10062
law 10110
subst 10065 10061 9633 10109 10111
+ 112 9663
+ 1307 113
= 10113 10114
spec 4453 64 4454
spec 10115 10051 10116
subst 10060 10062 9634 10112 10117
= 9621 113
= 9620 1
+ 1 798
+ 51 10121
* 10122 9687
+ 5 452
+ 51 10124
* 10125 10054
= 10126 1
+ 9623 9806
+ 64 10128
+ 9687 10129
+ 9646 9808
+ 1307 10131
+ 10054 10132
= 10133 1
+ 9628 9624
+ 9625 10135
+ 9623 10136
+ 64 10137
+ 5 10138
+ 9651 9647
+ 9648 10140
+ 9646 10141
+ 1307 10142
+ 17 10143
= 10144 1
+ 5 10137
+ 64 10146
+ 17 10142
+ 1307 10148
= 10149 9663
= 10148 1
+ 5 10136
+ 9623 10152
+ 17 10141
+ 9646 10154
= 10155 9670
= 10154 1
+ 5 10135
+ 9625 10158
+ 17 10140
+ 9648 10160
= 10161 9677
+ 17 9684
+ 9651 25
= 10163 10164
spec 9252 9628 9253
spec 10165 9624 10166
refl 10159
law 10168
subst 10162 10158 10049 10167 10169
+ 17 9677
+ 9648 25
= 10171 10172
spec 9252 9625 9253
spec 10173 10135 10174
subst 10157 10159 10050 10170 10175
refl 10153
law 10177
subst 10156 10152 10050 10176 10178
+ 17 9670
+ 9646 25
= 10180 10181
spec 9252 9623 9253
spec 10182 10136 10183
subst 10151 10153 10051 10179 10184
refl 10147
law 10186
subst 10150 10146 10051 10185 10187
+ 17 9663
+ 1307 25
= 10189 10190
spec 9252 64 9253
spec 10191 10137 10192
subst 10145 10147 10052 10188 10193
+ 9624 10129
+ 5 10195
+ 9647 10132
+ 17 10197
= 10198 25
= 10197 1
+ 9624 10128
+ 64 10201
+ 9647 10131
+ 1307 10203
= 10204 9663
= 10203 1
+ 9624 9806
+ 9623 10207
+ 9647 9808
+ 9646 10209
= 10210 9670
= 10209 1
+ 9624 9628
+ 9625 10213
+ 9647 9651
+ 9648 10215
= 10216 9677
spec 9701 9628 9702
refl 10214
law 10219
subst 10217 10213 10135 10218 10220
+ 9647 9677
+ 9648 9699
= 10222 10223
+ 8837 8
+ 8837 1
+ 5 10226
= 10225 10227
all 10228
spec 34 9624 1656
spec 10229 9625 10230
spec 10224 9628 10231
subst 10212 10214 10136 10221 10232
refl 10208
law 10234
subst 10211 10207 10136 10233 10235
+ 9647 9670
+ 9646 9699
= 10237 10238
spec 10229 9623 10230
spec 10239 9806 10240
subst 10206 10208 10137 10236 10241
refl 10202
law 10243
subst 10205 10201 10137 10242 10244
+ 9647 9663
+ 1307 9699
= 10246 10247
spec 10229 64 10230
spec 10248 10128 10249
subst 10200 10202 10138 10245 10250
refl 10196
law 10252
subst 10199 10195 10138 10251 10253
+ 10054 1
+ 17 9699
= 10255 10256
spec 8910 9624 8911
spec 10257 10129 10258
subst 10134 10196 10139 10254 10259
subst 10134 10139 10052 10194 10260
* 51 9687
* 10121 9687
+ 10262 10263
* 51 10054
* 10124 10054
+ 10265 10266
= 10267 1
+ 9687 10263
+ 10054 10266
= 10270 10255
= 10266 1
+ 9623 9628
+ 10007 10273
+ 9646 9651
+ 10009 10275
= 10276 1
+ 9625 10273
+ 64 10278
+ 9648 10275
+ 1307 10280
= 10281 9663
+ 9648 9670
+ 9646 9677
= 10283 10284
+ 9738 1
+ 5 10286
= 9741 10287
all 10288
spec 34 9625 1656
spec 10289 9623 10290
spec 10285 9628 10291
refl 10279
law 10293
subst 10282 10278 10128 10292 10294
spec 10012 10273 10013
subst 10277 10279 10129 10295 10296
* 798 9687
+ 10017 10298
* 5 10054
* 452 10054
+ 10300 10301
= 10302 1
+ 10007 10298
+ 10009 10301
= 10305 10010
= 10301 1
* 798 5
* 798 9624
+ 10308 10309
* 452 17
* 452 9647
+ 10311 10312
= 10313 1
+ 9623 10309
+ 9646 10312
= 10316 9670
= 10312 1
* 112 9624
* 1 10319
* 127 9647
* 5 10321
= 10322 59
= 10321 1
* 934 112
* 4019 127
= 10326 4321
refl 10325
law 10328
subst 10327 934 9624 10026 10329
= 1 10326
* 4019 1
* 127 882
= 10332 10333
spec 4336 17 4337
spec 10334 112 10335
subst 10331 10325 10319 10336 10329
subst 10324 10325 9861 10330 10337
subst 10324 9861 9627 9872 10338
refl 10320
law 10340
subst 10323 10319 9627 10339 10341
spec 4316 9624 4318
subst 10318 10320 9628 10342 10343
refl 10315
law 10345
subst 10317 10309 9628 10344 10346
+ 1 10312
= 10313 10348
= 10311 1
* 1 148
* 5 146
= 10352 59
spec 4322 5 4323
refl 10351
law 10355
subst 10353 148 355 10354 10356
spec 4316 5 4318
subst 10350 10351 9623 10357 10358
refl 10310
law 10360
subst 10349 10308 9623 10359 10361
subst 10314 10315 10273 10347 10362
* 452 25
+ 10311 4314
= 10364 10365
* 5658 8
* 5658 5
* 5658 1
+ 10368 10369
= 10367 10370
all 10371
spec 74 798 1656
spec 10372 5 10373
spec 10366 9624 10374
subst 10307 10310 10273 10363 10375
refl 10304
law 10377
subst 10306 10298 10273 10376 10378
+ 1 10301
= 10302 10380
refl 10299
law 10382
subst 10381 10017 10007 10022 10383
subst 10303 10304 10274 10379 10384
* 10124 1
+ 59 4314
= 10386 10387
spec 79 798 9083
spec 10388 9687 10389
subst 10272 10299 10274 10385 10390
subst 10272 10274 10129 10297 10391
refl 10269
law 10393
subst 10271 10263 10129 10392 10394
+ 1 10266
= 10267 10396
= 10265 1
* 51 9624
+ 218 10399
* 51 9647
+ 6247 10401
= 10402 1
+ 5 10399
+ 17 10401
= 10405 25
spec 56 9624 1656
refl 10404
law 10408
subst 10406 10399 9624 10407 10409
+ 1 10401
= 10402 10411
spec 56 5 1656
refl 10400
law 10414
subst 10412 218 5 10413 10415
subst 10403 10404 9687 10410 10416
* 51 25
+ 6247 55
= 10418 10419
* 51 8
+ 218 55
= 10421 10422
all 10423
spec 74 51 1656
spec 10424 5 10425
spec 10420 9624 10426
subst 10398 10400 9687 10417 10427
refl 10264
law 10429
subst 10397 10262 9687 10428 10430
subst 10268 10269 10130 10395 10431
* 10125 1
+ 55 10386
= 10433 10434
spec 9172 10121 9173
spec 10435 9687 10436
subst 10127 10264 10130 10432 10437
subst 10127 10130 10052 10261 10438
* 10122 1020
* 10125 9619
= 10441 10433
refl 10440
law 10443
subst 10442 1020 9687 10030 10444
* 1 9619
= 9620 10446
= 422 1
+ 10121 51
+ 10124 51
= 10450 1
+ 51 798
+ 1 10452
+ 5 304
+ 51 8
= 10454 10455
spec 34 1 1656
spec 33 51 10457
spec 10456 798 10458
+ 798 51
+ 1 10460
+ 452 51
+ 5 10462
= 10463 8
+ 1 452
= 5653 10465
spec 15 798 1656
spec 10466 51 10467
refl 10461
law 10469
subst 10464 10460 10452 10468 10470
+ 10124 1
+ 5 5653
= 10472 10473
spec 22 798 8952
spec 10474 51 10475
subst 10451 10461 10453 10471 10476
subst 10451 10453 10122 10459 10477
s 10121
= 1 10450
+ 10121 0
s 10481
+ 10124 0
s 10483
= 10484 193
add0 10121
law 10486
refl 10482
law 10488
subst 10485 10481 10121 10487 10489
addS 10121 0
law 10491
subst 10451 10482 10479 10490 10492
refl 10449
law 10494
subst 10480 10449 10479 10493 10495
= 422 193
= 421 1
* 4389 1
* 4445 5
= 10500 1
+ 55 882
+ 218 3587
= 10503 1
+ 1 882
+ 5 3587
= 10506 8
refl 10505
law 10508
subst 10507 882 798 4324 10509
+ 1 3587
= 10503 10511
refl 10502
law 10513
subst 10512 55 1 9554 10514
subst 10504 10505 10121 10510 10515
* 4445 1
+ 55 3512
= 10517 10518
spec 9172 112 9173
spec 10519 1 10520
subst 10501 10502 10121 10516 10521
= 421 64
refl 616
law 10524
subst 10523 329 4389 10000 10525
subst 10498 10499 10121 10522 10526
refl 1019
law 10528
subst 10497 616 10121 10527 10529
subst 10448 10479 10449 10496 10530
subst 10448 10449 10122 10478 10531
refl 1021
law 10533
subst 10447 1019 10122 10532 10534
subst 10120 10440 10123 10445 10535
subst 10120 10123 10052 10439 10536
refl 1022
law 10538
subst 10119 1021 10052 10537 10539
subst 9622 10053 9634 10118 10540
subst 9622 9634 1026 10048 10541
gen 10542
gen 10543
gen 10544
gen 10545
mp 1031 9618 10546
intro 10547
imp 1000 8369
all 10549
imp 10550 89
all 10551
imp 10552 89
imp 204 10553
all 10554
spec 10554 1 1656
spec 92 1 1656
mp 92 10556 10557
intro 10558
imp 628 8369
all 10560
imp 10561 89
all 10562
imp 10563 89
imp 292 10564
imp 10554 10565
all 10566
= 7 0
imp 10568 89
all 10569
imp 10570 89
imp 10571 1009
all 10572
imp 10573 89
all 10574
imp 10575 89
imp 97 10576
ind 10554
* 6 112
s 10579
* 10580 1
* 238 0
s 10582
= 10581 10583
imp 10584 89
all 10585
imp 10586 89
imp 10571 10587
all 10588
spec 10574 0 1656
spec 181 1 1656
imp 97 186
imp 236 10592
imp 108 6337
imp 1604 10594
all 10595
spec 125 193 1656
spec 10596 0 10597
spec 10593 1 10598
mp 10571 10599 1656
mp 97 10600 3186
mp 180 10591 10601
intro 10602
dne 10603
intro 10604
gen 10605
mp 10589 10590 10606
intro 10607
intro 10608
mp 10577 10578 10609
spec 8305 5 8306
mp 102 10611 8308
mp 292 10612 1656
mp 204 1656 10613
= 7 420
imp 10615 89
all 10616
imp 10617 89
* 7799 17
s 10619
= 8379 10620
imp 10621 89
all 10622
imp 10623 89
imp 10618 10624
all 10625
imp 10626 89
all 10627
imp 10628 89
* 961 5
= 10630 8581
imp 10631 89
all 10632
imp 10633 89
imp 10634 89
all 10635
= 113 112
imp 10637 89
all 10638
imp 10639 89
* 1071 5
= 10641 8593
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
imp 5256 10648
imp 8523 10649
imp 7797 10650
imp 1487 10651
imp 1889 7843
imp 308 10653
all 10654
* 1148 5
s 8619
= 10656 10657
imp 10658 89
all 10659
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
imp 292 10664
imp 3025 10665
imp 10655 10666
imp 1920 10667
all 10668
= 59 400
imp 10670 89
all 10671
imp 10672 89
imp 562 10673
imp 308 10674
all 10675
* 1180 5
* 7061 1
s 10678
= 10677 10679
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
all 10684
imp 10685 89
imp 292 10686
imp 956 10687
imp 10676 10688
imp 2459 10689
all 10690
all 10691
spec 977 112 1656
spec 10692 17 10693
spec 10669 17 10694
spec 10652 5 10695
mp 945 10696 1656
mp 952 10697 1656
spec 92 17 1656
mp 10640 10698 10699
mp 1201 10700 1656
= 7 531
imp 10702 89
all 10703
imp 10704 89
* 8724 17
s 10706
= 8752 10707
imp 10708 89
all 10709
imp 10710 89
imp 10705 10711
all 10712
imp 10713 89
all 10714
imp 10715 89
= 7 748
imp 10717 89
all 10718
imp 10719 89
* 8055 1
* 8086 17
s 10722
= 10721 10723
imp 10724 89
all 10725
imp 10726 89
imp 10720 10727
all 10728
imp 10729 89
all 10730
imp 10731 89
* 127 10707
+ 10733 17
* 8724 10734
s 10735
= 8752 10736
imp 10737 89
all 10738
imp 10739 89
imp 10705 10740
all 10741
* 17 8581
+ 10743 1
spec 10730 10744 1656
* 1180 1
= 10746 5
imp 10747 89
all 10748
imp 10749 89
s 8829
* 8433 10751
* 112 10751
+ 10753 5
* 7799 10754
s 10755
= 1 10736
* 8724 1
s 10758
* 127 10759
+ 10760 1
* 8724 10761
s 10762
* 8726 10759
= 10763 10764
* 8086 1
s 10766
* 5 10767
+ 10768 1
* 8086 10769
s 10770
* 8086 5
s 10772
* 10773 10767
= 10771 10774
all 10775
spec 988 7799 1656
spec 10776 112 10777
spec 10765 5 10778
refl 10756
law 10780
subst 10757 10756 10752 10779 10781
= 1 127
imp 10783 89
* 8726 10707
= 8752 10785
imp 10786 89
all 10787
imp 10788 89
* 8086 252
s 10790
= 10746 10791
imp 10792 89
all 10793
imp 10794 89
* 10791 5
= 10746 10796
imp 10797 89
all 10798
imp 10799 89
imp 10795 10800
= 8676 17
imp 10802 89
all 10803
imp 10804 89
= 8676 69
imp 10806 89
all 10807
imp 10808 89
imp 10805 10809
all 10810
* 193 395
s 10812
spec 893 10813 1656
spec 10811 8433 10814
spec 10801 10751 10815
= 7 252
imp 10817 89
all 10818
imp 10819 89
= 10721 10791
imp 10821 89
all 10822
imp 10823 89
imp 3056 10824
spec 10825 1 1656
spec 210 1 1656
spec 209 127 10827
spec 896 1 1656
spec 895 127 10829
mp 10705 10830 1656
mp 1556 10828 10831
mp 10784 10832 1656
mp 10820 10826 10833
mp 8756 10816 10834
mp 10789 1656 10835
intro 10836
* 8086 112
s 10838
* 10791 10839
= 10721 10840
imp 10841 89
all 10842
imp 10843 89
subst 3068 1 127 1656 3150
* 748 400
s 10846
* 10847 1
= 10848 5
imp 10849 89
all 10850
imp 10851 89
* 10751 8433
= 1 10785
* 8726 1
* 1 8726
= 10855 10856
spec 66 8433 1656
spec 10857 10751 10858
refl 10752
law 10860
subst 10854 10752 10853 10859 10861
* 7031 1
= 10863 10707
imp 10864 89
all 10865
imp 10866 89
= 10848 10839
imp 10868 89
all 10869
imp 10870 89
* 10839 5
= 10848 10872
imp 10873 89
all 10874
imp 10875 89
imp 10871 10876
* 1811 511
s 10878
* 10879 1
= 10880 17
imp 10881 89
all 10882
imp 10883 89
= 10880 69
imp 10885 89
all 10886
imp 10887 89
imp 10884 10888
all 10889
spec 893 7002 1656
spec 10890 10751 10891
spec 10877 8433 10892
* 7002 17
= 10894 10751
spec 10865 17 1656
mp 10895 10896 1656
intro 10897
mp 10867 10893 10898
subst 10852 10853 10752 10862 10899
subst 10844 127 1 10845 10900
mp 10789 1656 10901
intro 10902
mp 10784 10837 10903
intro 10904
dne 10905
subst 10750 10752 10756 10782 10906
intro 10907
gen 10908
mp 10742 10745 10909
intro 10910
mp 10732 1656 10911
intro 10912
gen 10913
mp 10633 1656 10914
intro 10915
dne 10916
mp 10716 1656 10917
intro 10918
gen 10919
mp 10636 10701 10920
intro 10921
dne 10922
mp 10629 1656 10923
intro 10924
gen 10925
mp 10552 10614 10926
intro 10927
dne 10928
intro 10929
intro 10930
gen 10931
mp 10567 10610 10932
mp 10555 10559 10933
intro 10934
intro 10935
gen 10936
gen 10937
mp 1018 10548 10938
intro 10939
s 148
* 17 10941
+ 10942 5
* 112 10943
s 10944
= 10945 1
* 17 17
* 5 10947
* 1 10948
+ 5032 1307
+ 10949 10950
+ 51 10951
s 934
* 10953 10941
= 1 10954
= 10954 1
+ 51 1307
+ 51 5032
* 10957 10958
+ 51 9624
+ 51 355
* 10960 10961
= 10962 1
+ 10949 1307
+ 10958 10964
* 5 9627
+ 10966 9624
+ 10961 10967
= 10968 1
+ 5032 10964
+ 51 10970
+ 355 10967
+ 51 10972
= 10973 304
+ 10966 1
+ 355 10975
+ 355 1
+ 10966 10977
= 10976 10978
+ 6082 8
+ 6082 1
+ 5 10981
= 10980 10982
all 10983
spec 34 5032 1656
spec 10984 10949 10985
spec 10979 1307 10986
refl 10971
law 10988
subst 10974 10970 10951 10987 10989
+ 10961 1
+ 51 10977
= 10991 10992
+ 9168 1
= 10994 10455
all 10995
spec 23 51 1656
spec 10996 5032 10997
spec 10993 10964 10998
subst 10969 10971 10952 10990 10999
* 51 10958
* 1307 10958
+ 11001 11002
* 51 10961
* 9624 10961
+ 11004 11005
= 11006 1
+ 10958 11002
+ 10961 11005
= 11009 10991
= 11005 1
+ 1307 10949
+ 9624 1
+ 1 9624
= 11013 11014
spec 15 1307 1656
spec 11015 10949 11016
* 1307 5032
+ 9930 11018
* 9624 51
* 9624 355
+ 11020 11021
= 11022 1
+ 1307 11018
+ 9624 11021
= 11025 11013
= 11021 1
* 1 10947
* 5 11028
* 5 9626
* 17 11030
= 11031 1
* 64 10947
spec 9939 10947 9940
* 59 10947
* 69 9626
* 1 9626
= 11036 11037
= 70 5032
spec 66 5 1656
spec 11039 1 11040
refl 11035
law 11042
subst 11038 59 64 11041 11043
= 1 11036
* 148 1
* 112 59
= 11046 11047
all 11048
spec 86 5 1656
spec 11049 1 11050
spec 84 10947 11051
subst 11045 11035 11029 11052 11043
subst 11032 11035 11033 11044 11053
subst 11032 11033 10949 11034 11054
* 17 5032
* 5 11056
* 112 355
* 17 11058
= 11059 70
= 11058 1
* 5032 17
* 355 1
* 5 882
= 11063 11064
spec 85 17 4317
spec 11065 17 11066
* 70 17
* 148 112
= 11069 798
= 882 798
spec 66 17 1656
spec 11071 1 11072
refl 11068
law 11074
subst 11070 70 5032 11073 11075
= 1 11069
spec 9869 1 9870
spec 11048 17 11078
subst 11077 11068 11056 11079 11075
subst 11061 11068 11062 11076 11080
subst 11061 11062 11028 11067 11081
refl 11057
law 11083
subst 11060 11056 11028 11082 11084
* 17 882
= 9957 11086
spec 11049 17 11050
spec 11087 5032 11088
subst 11027 11057 11029 11085 11089
subst 11027 11029 10949 11055 11090
refl 11024
law 11092
subst 11026 11018 10949 11091 11093
+ 1 11021
= 11022 11095
spec 53 1307 1656
refl 11019
law 11098
subst 11096 9930 1307 11097 11099
subst 11023 11024 11012 11094 11100
* 9624 304
+ 11020 9957
= 11102 11103
* 9647 8
* 9647 5
+ 11106 9866
= 11105 11107
all 11108
spec 74 1307 1656
spec 11109 51 11110
spec 11104 5032 11111
subst 11011 11019 11012 11101 11112
subst 11011 11012 10964 11017 11113
refl 11008
law 11115
subst 11010 11002 10964 11114 11116
+ 1 11005
= 11006 11118
= 11004 1
* 51 51
* 51 5032
+ 11121 11122
* 51 355
+ 11121 11124
= 11125 1
+ 51 11122
+ 51 11124
= 11128 304
spec 56 5032 1656
refl 11127
law 11131
subst 11129 11122 5032 11130 11132
+ 1 11124
= 11125 11134
spec 56 51 1656
refl 11123
law 11137
subst 11135 11121 51 11136 11138
subst 11126 11127 10958 11133 11139
* 51 304
+ 11121 55
= 11141 11142
spec 10424 51 10425
spec 11143 5032 11144
subst 11120 11123 10958 11140 11145
refl 11003
law 11147
subst 11119 11001 10958 11146 11148
subst 11007 11008 10965 11117 11149
* 10960 1
+ 55 9957
= 11151 11152
spec 9172 1307 9173
spec 11153 10958 11154
subst 10963 11003 10965 11150 11155
subst 10963 10965 10952 11000 11156
* 10957 979
* 10960 10941
= 11159 11151
= 10941 1
+ 5032 51
+ 1 355
= 10977 11163
spec 15 5032 1656
spec 11164 51 11165
s 5032
+ 355 51
= 1 11168
= 11168 1
+ 5032 0
s 11171
+ 355 0
s 11173
= 11174 193
add0 5032
law 11176
refl 11172
law 11178
subst 11175 11171 5032 11177 11179
addS 5032 0
law 11181
subst 11170 11172 11167 11180 11182
refl 11162
law 11184
subst 11169 11162 11167 11183 11185
= 10941 193
refl 979
law 11188
subst 11187 70 5032 11073 11189
subst 11161 11167 11162 11186 11190
subst 11161 11162 10958 11166 11191
refl 11158
law 11193
subst 11160 979 10958 11192 11194
* 1 10941
= 10954 11196
= 10953 1
+ 1307 51
spec 11015 51 11016
s 1307
+ 9624 51
= 1 11202
= 11202 1
+ 1307 0
s 11205
+ 9624 0
s 11207
= 11208 193
add0 1307
law 11210
refl 11206
law 11212
subst 11209 11205 1307 11211 11213
addS 1307 0
law 11215
subst 11204 11206 11201 11214 11216
refl 11199
law 11218
subst 11203 11199 11201 11217 11219
= 10953 193
spec 11071 5 11072
refl 984
law 11223
subst 11221 69 1307 11222 11224
subst 11198 11201 11199 11220 11225
subst 11198 11199 10957 11200 11226
refl 985
law 11228
subst 11197 984 10957 11227 11229
subst 10956 11158 10959 11195 11230
subst 10956 10959 10952 11157 11231
subst 10955 985 10952 11232 11229
+ 10951 51
+ 355 9624
+ 10966 11235
+ 11236 51
= 11237 1
+ 51 10950
+ 10949 11239
+ 10966 304
+ 51 10975
= 11241 11242
* 17 9650
+ 11244 8
+ 11244 1
+ 5 11246
= 11245 11247
all 11248
spec 34 10949 1656
spec 11249 51 11250
spec 11243 10950 11251
+ 10950 51
+ 10949 11253
+ 11235 51
+ 10966 11255
= 11256 10975
= 11255 1
+ 5032 10957
+ 355 304
= 11260 10992
spec 10984 51 10985
spec 11261 1307 11262
+ 5032 11199
+ 355 11202
= 11265 10977
refl 11264
law 11267
subst 11266 11199 10957 11200 11268
+ 11235 1
+ 355 11013
= 11270 11271
+ 6082 5
+ 11273 1
= 11274 10980
all 11275
spec 23 5032 1656
spec 11276 1307 11277
spec 11272 51 11278
subst 11258 11264 11259 11269 11279
subst 11258 11259 11239 11263 11280
refl 11254
law 11282
subst 11257 11253 11239 11281 11283
+ 11236 1
+ 10966 11270
= 11285 11286
+ 11244 5
+ 11288 1
= 11289 11245
all 11290
spec 23 10949 1656
spec 11291 10950 11292
spec 11287 51 11293
subst 11238 11254 11240 11284 11294
subst 11238 11240 10952 11252 11295
s 10951
= 1 11237
+ 10951 0
s 11299
+ 11236 0
s 11301
= 11302 193
add0 10951
law 11304
refl 11300
law 11306
subst 11303 11299 10951 11305 11307
addS 10951 0
law 11309
subst 11238 11300 11297 11308 11310
refl 11234
law 11312
subst 11298 11234 11297 11311 11313
= 10945 193
= 10944 1
* 1 1307
+ 11317 5
+ 1 11318
* 17 11319
* 5 9624
+ 11321 17
+ 5 11322
* 112 11323
= 11324 1
* 17 11318
+ 70 11326
* 112 11322
+ 148 11328
= 11329 1
+ 5032 11326
+ 355 11328
= 11332 10977
= 11328 1
* 17 11317
+ 11335 69
* 112 11321
+ 11337 934
= 11338 1
+ 10949 69
+ 10966 934
= 11341 10975
refl 11340
law 11343
subst 11342 69 1307 11222 11344
+ 1 934
= 11338 11346
= 11337 1
* 17 1307
* 1 11349
* 5 10319
= 11351 59
= 10319 1
* 1307 17
spec 11087 17 11088
* 69 17
= 10325 798
refl 11356
law 11358
subst 11357 69 1307 11222 11359
= 1 10325
* 934 1
* 112 70
= 11362 11363
spec 9869 5 9870
spec 11364 17 11365
subst 11361 11356 11349 11366 11359
subst 11353 11356 11354 11360 11367
subst 11353 11354 10948 11355 11368
refl 11350
law 11370
subst 11352 11349 10948 11369 11371
* 5032 1307
spec 11065 1307 11066
* 70 1307
* 148 9624
= 11376 9625
refl 11375
law 11378
subst 11377 70 5032 11073 11379
= 1 11376
spec 11048 1307 11078
subst 11381 11375 11335 11382 11379
subst 11348 11375 11373 11380 11383
subst 11348 11373 11350 11374 11384
subst 11348 11350 10949 11372 11385
refl 11336
law 11387
subst 11347 11335 10949 11386 11388
subst 11339 11340 10964 11345 11389
+ 11321 1
* 112 11391
+ 11337 882
= 11392 11393
spec 9839 11317 9840
spec 11394 5 11395
subst 11334 11336 10964 11390 11396
refl 11331
law 11398
subst 11333 11326 10964 11397 11399
+ 1 11328
= 11329 11401
refl 11327
law 11403
subst 11402 70 5032 11073 11404
subst 11330 11331 10970 11400 11405
spec 9839 1 9840
spec 9020 11318 11407
subst 11325 11327 10970 11406 11408
subst 11325 10970 10951 10987 11409
= 10944 882
= 10943 1
+ 11318 1
+ 11322 5
= 11414 1
+ 11317 13
+ 11321 8
+ 5 11391
= 11417 11418
* 17 9647
+ 11420 8
+ 11420 1
+ 5 11422
= 11421 11423
all 11424
spec 34 11317 1656
spec 11425 1 11426
spec 11419 5 11427
+ 11317 8
+ 11321 18
= 11430 11391
refl 11429
law 11432
subst 11431 8 13 9210 11433
+ 11322 1
+ 11321 25
= 11435 11436
+ 11420 5
+ 11438 1
= 11439 11421
all 11440
spec 23 11317 1656
spec 11441 5 11442
spec 11437 1 11443
subst 11415 11429 11416 11434 11444
subst 11415 11416 11319 11428 11445
= 10943 13
= 10942 1
* 5 10958
* 17 10961
= 11450 1
+ 5 11317
spec 8342 11317 8343
* 5 5032
+ 9004 11454
* 17 355
+ 9007 11456
= 11457 1
+ 5 11454
+ 17 11456
= 11460 25
= 11456 1
* 64 17
spec 9939 17 9940
* 59 17
* 69 112
= 11466 798
refl 11465
law 11468
subst 11467 59 64 11041 11469
= 1 11466
spec 84 17 11051
subst 11471 11465 11454 11472 11469
subst 11462 11465 11463 11470 11473
subst 11462 11463 11317 11464 11474
refl 11459
law 11476
subst 11461 11454 11317 11475 11477
+ 1 11456
= 11457 11479
refl 11455
law 11481
subst 11480 9004 5 4098 11482
subst 11458 11459 11452 11478 11483
spec 9036 5032 9037
subst 11451 11455 11452 11484 11485
subst 11451 11452 11318 11453 11486
= 10942 70
refl 980
law 11489
subst 11488 979 10958 11192 11490
subst 11448 11449 11318 11487 11491
refl 981
law 11493
subst 11447 980 11318 11492 11494
subst 11412 11413 11319 11446 11495
refl 982
law 11497
subst 11411 981 11319 11496 11498
subst 11316 11320 10951 11410 11499
refl 983
law 11501
subst 11315 982 10951 11500 11502
subst 10946 11297 11234 11314 11503
subst 10946 11234 10952 11296 11504
subst 10946 10952 985 11233 11505
gen 11506
gen 11507
gen 11508
mp 989 10940 11509
intro 11510
* 6352 5
* 7002 1
s 11513
= 11512 11514
imp 11515 89
all 11516
imp 11517 89
imp 11518 89
all 11519
imp 11520 89
= 58 252
imp 11522 89
all 11523
spec 7796 193 1656
spec 483 1 1656
mp 483 11525 11526
imp 1117 186
imp 7639 11528
spec 10596 17 10597
spec 11529 112 11530
+ 193 5
= 11532 17
spec 998 5 1656
+ 6 17
= 11535 1
+ 51 13
+ 168 5
= 1 11538
= 11538 1
+ 4387 5
= 11541 1
+ 51 18
= 11543 304
refl 10455
law 11545
subst 11544 8 13 9210 11546
+ 4387 1
+ 51 25
= 11548 11549
spec 10996 5 10997
spec 11550 1 11551
subst 11542 10455 11537 11547 11552
= 11538 13
= 168 1
+ 5 51
spec 8342 51 8343
= 1 4415
= 4415 1
+ 5 0
s 11560
= 4423 193
add0 5
law 11563
refl 11561
law 11565
subst 11562 11560 5 11564 11566
addS 5 0
law 11568
subst 11559 11561 6 11567 11569
refl 11556
law 11571
subst 11558 11556 6 11570 11572
subst 11555 11556 9168 11557 11573
refl 7
law 11575
subst 11554 6 9168 11574 11576
subst 11540 10994 11537 11553 11577
subst 11539 7 11537 11578 11576
+ 304 5
spec 10996 1 10997
spec 10995 5 11581
= 11535 42
= 6 1
+ 1 51
spec 15 1 1656
spec 14 51 11586
= 1 11556
= 11556 1
+ 1 0
s 11590
= 11561 193
add0 1
law 11593
refl 11591
law 11595
subst 11592 11590 1 11594 11596
addS 1 0
law 11598
subst 11589 11591 193 11597 11599
refl 11585
law 11601
subst 11588 11585 193 11600 11602
subst 11584 11585 304 11587 11603
refl 11532
law 11605
subst 11583 193 304 11604 11606
subst 11536 11580 11537 11582 11607
subst 11536 11537 7 11579 11608
subst 11536 7 17 1656 11609
mp 11533 11534 11610
intro 11611
mp 1000 11531 11612
mp 3016 11613 1656
mp 5256 11527 11614
* 7937 5
s 10863
= 11616 11617
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
all 11622
imp 11623 89
* 6352 1
* 6351 6351
* 6351 11626
s 11627
= 11625 11628
imp 11629 89
all 11630
= 304 6351
imp 11632 89
all 11633
imp 11634 89
spec 932 957 1656
= 304 421
imp 11637 89
all 11638
imp 11639 89
imp 308 11640
imp 8527 11641
spec 816 168 1656
spec 11642 252 11643
mp 5510 11644 8558
mp 1920 11645 1656
mp 11635 11636 11646
* 531 400
s 11648
* 11649 5
s 10848
= 11650 11651
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
* 420 17
* 420 7936
* 11659 11660
+ 11661 5
* 7937 11662
= 11663 11617
imp 11664 89
all 11665
imp 11666 89
* 329 6351
* 3103 11668
+ 11669 1
spec 11656 11670 1656
* 6352 11670
* 7002 11669
s 11673
= 11672 11674
spec 11665 11669 1656
= 11663 1
* 6352 11669
+ 11678 11625
* 7937 11661
+ 11680 11616
= 11681 1
+ 11678 11628
* 7936 7936
* 7936 11684
s 11685
+ 11680 11686
= 11687 1
* 1070 11669
s 11689
+ 11678 11690
* 6915 11661
s 11692
+ 11680 11693
= 11694 1
+ 6352 1070
* 11696 11669
s 11697
+ 7937 6915
* 11699 11661
s 11700
* 1 11661
s 11702
= 11701 11703
= 1 7031
= 7031 1
+ 329 168
* 11707 395
s 11708
+ 420 329
* 11710 309
s 11711
= 11712 1
+ 6351 1070
s 11714
= 1 11699
+ 7937 1
+ 7936 1
s 11718
= 11717 11719
spec 11 6351 1656
spec 11720 1070 11721
refl 11696
law 11723
subst 11716 11696 11715 11722 11724
= 11712 193
* 11710 1
+ 600 616
= 11727 11728
+ 531 5
* 11730 1
* 531 1
+ 11732 59
= 11731 11733
all 11734
spec 80 329 1656
spec 11735 168 11736
spec 11729 395 11737
refl 11709
law 11739
subst 11726 11708 11714 11738 11740
subst 11713 11715 11696 11725 11741
s 4207
= 7031 11743
+ 329 17
s 11745
= 1 11710
addS 329 17
law 11748
refl 11707
law 11750
subst 11747 11707 11746 11749 11751
= 531 193
+ 420 112
= 1 11754
refl 11745
law 11756
subst 11755 11745 127 1656 11757
refl 420
law 11759
subst 11753 127 11745 11758 11760
subst 9179 11746 11707 11752 11761
refl 7002
law 11763
subst 11744 420 11707 11762 11764
subst 11706 11709 11696 11742 11765
subst 11705 7002 11696 11766 11764
refl 11698
law 11768
subst 11704 11696 7002 11767 11769
+ 11678 11689
s 11771
+ 11680 11692
s 11773
= 11774 193
= 1 11700
* 11699 1
* 7937 1
* 6915 1
+ 11778 11779
= 11777 11780
+ 11649 5
* 11782 1
* 11649 1
+ 11784 59
= 11783 11785
all 11786
spec 80 6352 1656
spec 11787 1070 11788
spec 11781 11669 11789
refl 11697
law 11791
subst 11776 11697 11771 11790 11792
refl 11772
law 11794
subst 11775 11771 11697 11793 11795
addS 11678 11689
law 11797
subst 11695 11772 11698 11796 11798
subst 11695 11698 11674 11770 11799
+ 11680 193
= 11687 11801
= 1 11692
= 11692 1
* 168 3103
* 395 11668
* 11805 11806
* 309 11660
* 1 11808
= 11809 11685
* 329 11659
= 1 11811
= 11811 1
* 168 5
* 329 11814
* 329 17
* 420 11816
= 11817 600
refl 11815
law 11819
subst 11818 11814 395 1656 11820
+ 11321 355
+ 1307 11822
+ 5 11823
= 1 11817
= 11817 1
+ 5 1307
* 4389 11827
* 4445 9629
= 11829 1
+ 11827 11822
+ 9629 1
+ 17 11013
= 11832 11833
spec 8910 1307 8911
spec 11834 11822 11835
* 51 11827
* 112 11827
+ 11837 11838
* 51 9629
* 127 9629
+ 11840 11841
= 11842 1
+ 11827 11838
+ 9629 11841
= 11845 11832
= 11841 1
+ 355 11321
+ 1 6082
= 10981 11849
spec 15 355 1656
spec 11850 11321 11851
* 112 1307
+ 148 11853
* 127 9624
+ 146 11855
= 11856 1
+ 355 11853
+ 6082 11855
= 11859 10981
= 11855 1
* 5 934
* 17 4019
= 11863 70
refl 11862
law 11865
subst 11864 934 9624 10026 11866
* 355 17
* 6082 1
* 17 3512
= 11869 11870
spec 11049 112 11050
spec 11871 17 11872
* 148 17
* 146 112
= 11875 798
refl 11874
law 11877
subst 11876 148 355 10354 11878
= 1 11875
* 146 1
* 127 70
= 11881 11882
spec 4336 5 4337
spec 11883 17 11884
subst 11880 11874 11853 11885 11878
subst 11861 11874 11868 11879 11886
subst 11861 11868 11862 11873 11887
subst 11861 11862 11321 11867 11888
refl 11858
law 11890
subst 11860 11853 11321 11889 11891
+ 1 11855
= 11856 11893
refl 11854
law 11895
subst 11894 148 355 10354 11896
subst 11857 11858 11848 11892 11897
* 127 25
+ 146 3512
= 11899 11900
* 252 8
+ 4332 3517
= 11902 11903
all 11904
spec 74 112 1656
spec 11905 5 11906
spec 11901 1307 11907
subst 11847 11854 11848 11898 11908
subst 11847 11848 11822 11852 11909
refl 11844
law 11911
subst 11846 11838 11822 11910 11912
+ 1 11841
= 11842 11914
= 11840 1
* 51 1307
+ 218 11917
+ 6247 10399
= 11919 1
+ 5 11917
+ 17 10399
= 11922 25
spec 56 1307 1656
refl 11921
law 11925
subst 11923 11917 1307 11924 11926
+ 1 10399
= 11919 11928
refl 11918
law 11930
subst 11929 218 5 10413 11931
subst 11920 11921 11827 11927 11932
spec 10420 1307 10426
subst 11916 11918 11827 11933 11934
refl 11839
law 11936
subst 11915 11837 11827 11935 11937
subst 11843 11844 11831 11913 11938
spec 10519 11827 10520
subst 11830 11839 11831 11939 11940
subst 11830 11831 11824 11836 11941
* 4389 11814
* 4445 11816
= 11944 10517
= 11816 1
* 4387 5
* 4389 17
= 11948 1
+ 218 69
+ 6247 934
= 11951 1
+ 5 69
+ 17 934
= 11954 25
refl 11953
law 11956
subst 11955 69 1307 11222 11957
= 11951 11346
refl 11950
law 11960
subst 11959 218 5 10413 11961
subst 11952 11953 11827 11958 11962
= 10499 10502
spec 9172 17 9173
spec 11964 5 11965
subst 11949 11950 11827 11963 11966
= 11816 5032
refl 11814
law 11969
subst 11968 168 4387 4435 11970
subst 11946 11947 11827 11967 11971
refl 11943
law 11973
subst 11945 11814 11827 11972 11974
* 1 11816
= 11817 11976
subst 11977 329 4389 10000 11820
subst 11826 11943 11828 11975 11978
subst 11826 11828 11824 11942 11979
subst 11825 11815 11824 11980 11820
+ 5 355
* 4387 11982
+ 17 6082
* 4389 11984
= 11985 1
+ 1307 11321
+ 11982 11987
+ 9624 11420
+ 11984 11989
= 11990 1
+ 355 11987
+ 5 11992
+ 6082 11989
+ 17 11994
= 11995 25
= 11994 1
+ 1307 11848
+ 6082 11420
+ 9624 11999
= 12000 11013
refl 11998
law 12002
subst 12001 11848 11822 11852 12003
+ 6082 11013
+ 9624 10981
= 12005 12006
+ 1219 8
+ 1219 1
+ 5 12009
= 12008 12010
all 12011
spec 34 355 1656
spec 12012 1307 12013
spec 12007 11321 12014
subst 11997 11998 11823 12004 12015
refl 11993
law 12017
subst 11996 11992 11823 12016 12018
+ 11984 1
+ 17 10981
= 12020 12021
spec 8910 355 8911
spec 12022 11987 12023
subst 11991 11993 11824 12019 12024
* 51 11982
* 17 11982
+ 12026 12027
* 51 11984
* 112 11984
+ 12029 12030
= 12031 1
+ 11982 12027
+ 11984 12030
= 12034 12020
= 12030 1
+ 69 11456
* 112 6082
+ 934 12038
= 12039 1
+ 1307 11456
+ 9624 12038
= 12042 11013
= 12038 1
* 1307 112
spec 11087 112 11088
* 934 127
= 12047 4321
refl 11466
law 12049
subst 12048 69 1307 11222 12050
= 1 12047
spec 11364 112 11365
subst 12052 11466 11456 12053 12050
subst 12044 11466 12045 12051 12054
subst 12044 12045 11321 12046 12055
refl 12041
law 12057
subst 12043 11456 11321 12056 12058
+ 1 12038
= 12039 12060
refl 12037
law 12062
subst 12061 69 1307 11222 12063
subst 12040 12041 11987 12059 12064
* 112 25
+ 934 882
= 12066 12067
spec 9839 5 9840
spec 12068 355 12069
subst 12036 12037 11987 12065 12070
refl 12033
law 12072
subst 12035 12027 11987 12071 12073
+ 1 12030
= 12031 12075
= 12029 1
+ 218 11124
* 51 6082
+ 6247 12079
= 12080 1
+ 5 11124
+ 17 12079
= 12083 25
spec 56 355 1656
refl 12082
law 12086
subst 12084 11124 355 12085 12087
+ 1 12079
= 12080 12089
refl 12078
law 12091
subst 12090 218 5 10413 12092
subst 12081 12082 11982 12088 12093
spec 10420 355 10426
subst 12077 12078 11982 12094 12095
refl 12028
law 12097
subst 12076 12026 11982 12096 12098
subst 12032 12033 11988 12074 12099
spec 11964 11982 11965
subst 11986 12028 11988 12100 12101
subst 11986 11988 11824 12025 12102
* 4387 3103
* 4389 11659
= 12105 10499
= 11659 1
* 4389 5
* 4445 17
= 12109 1
+ 218 148
+ 6247 146
= 12112 1
+ 5 148
+ 17 146
= 12115 25
refl 12114
law 12117
subst 12116 148 355 10354 12118
+ 1 146
= 12112 12120
refl 12111
law 12122
subst 12121 218 5 10413 12123
subst 12113 12114 11982 12119 12124
spec 10519 5 10520
subst 12110 12111 11982 12125 12126
= 11659 5032
refl 3103
law 12129
subst 12128 329 4389 10000 12130
subst 12107 12108 11982 12127 12131
refl 12104
law 12133
subst 12106 3103 11982 12132 12134
* 1 11659
= 11811 12136
refl 11805
law 12138
subst 12137 168 4387 4435 12139
subst 11813 12104 11983 12135 12140
subst 11813 11983 11824 12103 12141
subst 11813 11824 11815 11981 12142
subst 11813 11815 6351 11821 12143
subst 11812 11805 6351 12144 12139
* 7936 1
= 12146 11685
= 1 11808
= 11808 1
* 395 329
* 12150 6351
* 309 420
* 12152 7936
* 1 7936
= 12153 12154
* 309 1
= 12156 4207
spec 66 395 1656
spec 12157 329 12158
refl 12151
law 12160
subst 12155 12150 6351 12159 12161
= 1 12153
* 12152 1
* 309 600
= 12164 12165
* 400 5
* 12167 1
* 400 59
= 12168 12169
all 12170
spec 86 395 1656
spec 12171 329 12172
spec 12166 6351 12173
subst 12163 12151 11806 12174 12161
subst 12149 12151 11626 12162 12175
refl 11806
law 12177
subst 12148 11806 11626 12176 12178
refl 11627
law 12180
subst 12147 11626 11806 12179 12181
subst 11810 6351 11805 12145 12182
* 11659 1
* 6915 12184
* 11811 12156
= 12185 12186
* 6961 59
* 400 1
* 421 12189
= 12188 12190
all 12191
* 531 17
* 12193 59
* 532 70
= 12194 12195
all 12196
all 12197
spec 940 168 1656
spec 12198 395 12199
spec 12192 3103 12200
spec 12187 11668 12201
subst 11804 11807 11627 12183 12202
refl 11689
law 12204
subst 11803 11689 11627 12203 12205
refl 11683
law 12207
subst 11802 11627 11689 12206 12208
subst 11688 11691 11674 11800 12209
+ 11680 1
= 11681 12211
refl 11679
law 12213
subst 12212 11625 11628 1656 12214
subst 11682 11683 11674 12210 12215
+ 11661 1
* 7937 12217
+ 11680 11778
= 12218 12219
* 11649 8
+ 11650 11784
= 12221 12222
all 12223
spec 74 6352 1656
spec 12224 11669 12225
spec 12220 1 12226
subst 11677 11679 11674 12216 12227
mp 11675 11676 12228
intro 12229
mp 11667 11671 12230
intro 12231
mp 11658 1656 12232
intro 12233
gen 12234
mp 11631 11647 12235
intro 12236
dne 12237
mp 11624 1656 12238
intro 12239
gen 12240
mp 11524 11615 12241
intro 12242
dne 12243
mp 11521 1656 12244
intro 12245
gen 12246
mp 291 1656 12247
intro 12248
dne 12249
intro 12250
intro 12251
intro 12252
intro 12253
gen 12254
gen 12255
gen 12256
gen 12257
mp 978 11511 12258
intro 12259
* 4019 69
= 12261 1
* 112 83
* 112 69
* 127 12264
= 12265 1
* 112 9938
* 146 148
= 1 12268
spec 11883 70 11884
refl 936
law 12271
subst 12269 936 12267 12270 12272
= 12265 3512
= 12264 1
* 17 148
= 1 12276
= 12276 1
= 12276 70
refl 9938
law 12280
subst 12279 70 5032 11073 12281
subst 12278 11454 11317 11475 12282
subst 12277 9938 11317 12283 12281
* 17 64
= 11853 1
* 1 69
= 11862 59
refl 12287
law 12289
subst 12288 69 1307 11222 12290
* 5032 5
spec 11065 5 11066
* 70 5
= 11874 5032
refl 12294
law 12296
subst 12295 70 5032 11073 12297
= 1 11874
spec 11048 5 11078
subst 12299 12294 12285 12300 12297
subst 12286 12294 12292 12298 12301
subst 12286 12292 12287 12293 12302
subst 12286 12287 11317 12291 12303
= 12264 882
refl 83
law 12306
subst 12305 59 64 11041 12307
subst 12275 12285 11317 12304 12308
subst 12275 11317 9938 12284 12309
refl 12263
law 12311
subst 12274 83 9938 12310 12312
subst 12266 12267 936 12273 12313
spec 10334 59 10335
subst 12262 12263 936 12314 12315
gen 12316
gen 12317
gen 12318
gen 12319
mp 941 12260 12320
intro 12321
spec 923 1 1656
mp 308 12323 1656
* 168 1
* 17 10947
s 12326
= 12325 12327
imp 12328 89
all 12329
imp 12330 89
s 59
* 6 12332
= 12333 927
spec 12329 12332 1656
s 64
* 193 12336
* 1 1
* 1 12338
s 12339
= 12337 12340
* 6 5
s 12342
* 5371 12343
= 12344 1
+ 12338 12339
+ 12338 12346
+ 12338 12347
+ 1 12348
+ 1 12349
+ 1 12350
+ 51 12351
+ 51 12352
* 193 193
* 193 12354
s 12355
* 6 6
* 6 12357
s 12358
= 1 12359
= 12359 1
+ 12352 51
+ 925 926
+ 925 12363
+ 925 12364
+ 5 12365
+ 5 12366
+ 5 12367
+ 51 12368
+ 12369 51
= 12370 1
+ 12351 51
+ 51 12372
+ 12368 51
+ 51 12374
= 12375 304
= 12374 1
+ 51 12350
+ 1 12378
spec 10456 12350 10458
+ 12350 51
+ 1 12381
+ 12367 51
+ 5 12383
= 12384 8
= 12383 1
+ 51 12349
+ 1 12387
spec 10456 12349 10458
+ 12349 51
+ 1 12390
+ 12366 51
+ 5 12392
= 12393 8
= 12392 1
+ 51 12348
+ 1 12396
spec 10456 12348 10458
+ 12348 51
+ 1 12399
+ 12365 51
+ 5 12401
= 12402 8
= 12401 1
+ 51 12347
+ 12338 12405
+ 925 304
+ 925 1
+ 51 12408
= 12407 12409
+ 10947 8
+ 10947 1
+ 5 12412
= 12411 12413
all 12414
spec 34 12338 1656
spec 12415 51 12416
spec 12410 12347 12417
+ 12347 51
+ 12338 12419
+ 12364 51
+ 925 12421
= 12422 12408
= 12421 1
+ 51 12346
+ 12338 12425
spec 12410 12346 12417
+ 12346 51
+ 12338 12428
+ 12363 51
+ 925 12430
= 12431 12408
= 12430 1
+ 51 12339
+ 12338 12434
spec 12410 12339 12417
+ 12339 51
+ 12338 12437
+ 926 51
+ 925 12439
= 12440 12408
+ 926 1
+ 1 926
= 12442 12443
spec 15 12339 1656
spec 12444 51 12445
refl 12438
law 12447
subst 12441 12437 12434 12446 12448
+ 12363 1
+ 925 12442
= 12450 12451
+ 10947 5
+ 12453 1
= 12454 12411
all 12455
spec 23 12338 1656
spec 12456 12339 12457
spec 12452 51 12458
subst 12433 12438 12435 12449 12459
subst 12433 12435 12425 12436 12460
refl 12429
law 12462
subst 12432 12428 12425 12461 12463
+ 12364 1
+ 925 12450
= 12465 12466
spec 12456 12346 12457
spec 12467 51 12468
subst 12424 12429 12426 12464 12469
subst 12424 12426 12405 12427 12470
refl 12420
law 12472
subst 12423 12419 12405 12471 12473
+ 12365 1
+ 925 12465
= 12475 12476
spec 12456 12347 12457
spec 12477 51 12478
subst 12404 12420 12406 12474 12479
subst 12404 12406 12396 12418 12480
refl 12400
law 12482
subst 12403 12399 12396 12481 12483
+ 12366 1
+ 5 12475
= 12485 12486
spec 22 12348 8952
spec 12487 51 12488
subst 12395 12400 12397 12484 12489
subst 12395 12397 12387 12398 12490
refl 12391
law 12492
subst 12394 12390 12387 12491 12493
+ 12367 1
+ 5 12485
= 12495 12496
spec 22 12349 8952
spec 12497 51 12498
subst 12386 12391 12388 12494 12499
subst 12386 12388 12378 12389 12500
refl 12382
law 12502
subst 12385 12381 12378 12501 12503
+ 12368 1
+ 5 12495
= 12505 12506
spec 22 12350 8952
spec 12507 51 12508
subst 12377 12382 12379 12504 12509
subst 12377 12379 12352 12380 12510
refl 12373
law 12512
subst 12376 12372 12352 12511 12513
+ 12369 1
+ 51 12505
= 12515 12516
spec 10996 12351 10997
spec 12517 51 12518
subst 12371 12373 12353 12514 12519
s 12352
= 1 12370
+ 12352 0
s 12523
+ 12369 0
s 12525
= 12526 193
add0 12352
law 12528
refl 12524
law 12530
subst 12527 12523 12352 12529 12531
addS 12352 0
law 12533
subst 12371 12524 12521 12532 12534
refl 12362
law 12536
subst 12522 12362 12521 12535 12537
= 12359 193
= 12358 1
+ 1 12338
+ 1 12541
+ 51 12542
* 304 12543
+ 5 925
+ 5 12545
+ 51 12546
* 9168 12547
= 12548 1
+ 1 12347
+ 12543 12550
+ 5 12364
+ 12547 12552
= 12553 1
+ 12542 12550
+ 51 12555
+ 12546 12552
+ 51 12557
= 12558 304
= 12557 1
+ 12541 12550
+ 1 12561
+ 12545 12552
+ 5 12563
= 12564 8
= 12563 1
+ 12338 12550
+ 1 12567
+ 925 12552
+ 5 12569
= 12570 8
+ 925 8
+ 5 12408
= 12572 12573
spec 12415 1 12416
spec 12574 12347 12575
refl 12568
law 12577
subst 12571 12567 12349 12576 12578
+ 12545 1
= 12580 12573
spec 22 12338 8952
spec 12581 12550 12582
subst 12566 12568 12350 12579 12583
refl 12562
law 12585
subst 12565 12561 12350 12584 12586
+ 12546 1
+ 5 12580
= 12588 12589
spec 22 12541 8952
spec 12590 12550 12591
subst 12560 12562 12351 12587 12592
refl 12556
law 12594
subst 12559 12555 12351 12593 12595
+ 12547 1
+ 51 12588
= 12597 12598
spec 10996 12542 10997
spec 12599 12550 12600
subst 12554 12556 12352 12596 12601
* 51 12543
* 1 12543
+ 12603 12604
* 51 12547
* 5 12547
+ 12606 12607
= 12608 1
+ 12543 12604
+ 12547 12607
= 12611 12597
= 12607 1
* 1 12542
+ 52 12614
* 5 12546
+ 9004 12616
= 12617 1
+ 1 12614
+ 5 12616
= 12620 8
= 12616 1
* 1 12541
+ 12338 12623
* 5 12545
+ 925 12625
= 12626 12408
* 5 8
+ 925 59
= 12628 12629
spec 73 1 9057
spec 12630 12338 12631
refl 12624
law 12633
subst 12627 12623 12346 12632 12634
spec 12630 12541 12631
subst 12622 12624 12347 12635 12636
refl 12619
law 12638
subst 12621 12614 12347 12637 12639
+ 1 12616
= 12617 12641
refl 12615
law 12643
subst 12642 52 1 9065 12644
subst 12618 12619 12550 12640 12645
spec 9072 12542 9073
subst 12613 12615 12550 12646 12647
refl 12610
law 12649
subst 12612 12604 12550 12648 12650
+ 1 12607
= 12608 12652
= 12606 1
* 51 12542
+ 11121 12655
* 51 12546
+ 11121 12657
= 12658 1
+ 51 12655
+ 51 12657
= 12661 304
= 12657 1
* 51 12541
+ 55 12664
* 51 12545
+ 218 12666
= 12667 1
+ 1 12664
+ 5 12666
= 12670 8
= 12666 1
* 51 12338
+ 55 12673
* 51 925
+ 218 12675
= 12676 1
+ 1 12673
+ 5 12675
= 12679 8
spec 56 12338 1656
refl 12678
law 12682
subst 12680 12673 12338 12681 12683
+ 1 12675
= 12676 12685
refl 12674
law 12687
subst 12686 55 1 9554 12688
subst 12677 12678 12541 12684 12689
spec 10424 1 10425
spec 10423 12338 12691
subst 12672 12674 12541 12690 12692
refl 12669
law 12694
subst 12671 12664 12541 12693 12695
+ 1 12666
= 12667 12697
refl 12665
law 12699
subst 12698 55 1 9554 12700
subst 12668 12669 12542 12696 12701
spec 10423 12541 12691
subst 12663 12665 12542 12702 12703
refl 12660
law 12705
subst 12662 12655 12542 12704 12706
+ 1 12657
= 12658 12708
refl 12656
law 12710
subst 12709 11121 51 11136 12711
subst 12659 12660 12543 12707 12712
spec 11143 12542 11144
subst 12654 12656 12543 12713 12714
refl 12605
law 12716
subst 12653 12603 12543 12715 12717
subst 12609 12610 12551 12651 12718
spec 9172 1 9173
spec 9171 12543 12720
subst 12549 12605 12551 12719 12721
subst 12549 12551 12352 12602 12722
* 304 12354
* 9168 12357
= 12725 9169
= 12357 1
* 304 304
* 9168 9168
= 12729 1
+ 304 12541
spec 10995 12541 11581
* 1 304
+ 11141 12733
* 51 9168
* 5 9168
+ 12735 12736
= 12737 1
+ 304 12733
+ 9168 12736
= 12740 10994
= 12736 1
+ 52 12338
+ 9004 925
+ 1 925
= 12744 12745
refl 12743
law 12747
subst 12746 52 1 9065 12748
spec 9072 1 9073
subst 12742 12743 12541 12749 12750
refl 12739
law 12752
subst 12741 12733 12541 12751 12753
+ 1 12736
= 12737 12755
= 12735 1
+ 11121 218
= 12758 1
+ 51 55
+ 51 218
= 12761 304
refl 12760
law 12763
subst 12762 55 1 9554 12764
+ 1 218
= 12758 12766
refl 11142
law 12768
subst 12767 11121 51 11136 12769
subst 12759 12760 304 12765 12770
spec 11143 1 11144
subst 12757 11142 304 12771 12772
refl 12734
law 12774
subst 12756 11141 304 12773 12775
subst 12738 12739 12731 12754 12776
spec 9171 304 12720
subst 12730 12734 12731 12777 12778
subst 12730 12731 12543 12732 12779
* 304 193
* 9168 6
= 12782 9169
refl 12781
law 12784
subst 12783 193 304 11604 12785
* 1 6
= 12357 12787
refl 12354
law 12789
subst 12788 193 304 11604 12790
subst 12727 12781 12728 12786 12791
subst 12727 12728 12543 12780 12792
refl 12724
law 12794
subst 12726 12354 12543 12793 12795
* 1 12357
= 12358 12797
refl 12355
law 12799
subst 12798 193 304 11604 12800
subst 12540 12724 12544 12796 12801
subst 12540 12544 12352 12723 12802
refl 12356
law 12804
subst 12539 12355 12352 12803 12805
subst 12361 12521 12362 12538 12806
subst 12361 12362 12353 12520 12807
subst 12360 12356 12353 12808 12805
+ 51 304
+ 51 12541
* 12810 12811
+ 51 9168
+ 51 12545
* 12813 12814
= 12815 1
+ 1 12550
+ 51 12817
+ 12811 12818
+ 5 12552
+ 51 12820
+ 12814 12821
= 12822 1
+ 12541 12818
+ 51 12824
+ 12545 12821
+ 51 12826
= 12827 304
= 12826 1
+ 12338 12818
+ 1 12830
+ 925 12821
+ 5 12832
= 12833 8
= 12832 1
+ 12338 12817
+ 51 12836
+ 925 12820
+ 51 12838
= 12839 304
= 12838 1
spec 12574 12550 12575
subst 12841 12568 12350 12579 12842
refl 12837
law 12844
subst 12840 12836 12350 12843 12845
spec 12410 12817 12417
subst 12835 12837 12378 12846 12847
refl 12831
law 12849
subst 12834 12830 12378 12848 12850
spec 12581 12818 12582
subst 12829 12831 12379 12851 12852
subst 12829 12379 12352 12380 12853
refl 12825
law 12855
subst 12828 12824 12352 12854 12856
+ 12814 1
+ 51 12580
= 12858 12859
spec 10996 12541 10997
spec 12860 12818 12861
subst 12823 12825 12353 12857 12862
* 51 12811
* 304 12811
+ 12864 12865
* 51 12814
* 9168 12814
+ 12867 12868
= 12869 1
+ 12811 12865
+ 12814 12868
= 12872 12858
= 12868 1
+ 1 12346
+ 12811 12875
+ 5 12363
+ 12814 12877
= 12878 1
+ 12541 12875
+ 51 12880
+ 12545 12877
+ 51 12882
= 12883 304
= 12882 1
+ 12338 12875
+ 1 12886
+ 925 12877
+ 5 12888
= 12889 8
spec 12574 12346 12575
refl 12887
law 12892
subst 12890 12886 12550 12891 12893
spec 12581 12875 12582
subst 12885 12887 12817 12894 12895
refl 12881
law 12897
subst 12884 12880 12817 12896 12898
spec 12860 12875 12861
subst 12879 12881 12818 12899 12900
* 1 12811
+ 12864 12902
* 5 12814
+ 12867 12904
= 12905 1
+ 12811 12902
+ 12814 12904
= 12908 12858
= 12904 1
+ 52 12623
+ 9004 12625
= 12912 1
+ 1 12623
+ 5 12625
= 12915 8
refl 12914
law 12917
subst 12916 12623 12346 12632 12918
+ 1 12625
= 12912 12920
refl 12911
law 12922
subst 12921 52 1 9065 12923
subst 12913 12914 12875 12919 12924
spec 9072 12541 9073
subst 12910 12911 12875 12925 12926
refl 12907
law 12928
subst 12909 12902 12875 12927 12929
+ 1 12904
= 12905 12931
= 12867 1
+ 11121 12664
+ 11121 12666
= 12935 1
+ 51 12664
+ 51 12666
= 12938 304
refl 12937
law 12940
subst 12939 12664 12541 12693 12941
= 12935 12697
refl 12934
law 12944
subst 12943 11121 51 11136 12945
subst 12936 12937 12811 12942 12946
spec 11143 12541 11144
subst 12933 12934 12811 12947 12948
refl 12903
law 12950
subst 12932 12864 12811 12949 12951
subst 12906 12907 12876 12930 12952
spec 9171 12811 12720
subst 12874 12903 12876 12953 12954
subst 12874 12876 12818 12901 12955
refl 12871
law 12957
subst 12873 12865 12818 12956 12958
+ 1 12868
= 12869 12960
refl 12866
law 12962
subst 12961 12864 12811 12949 12963
subst 12870 12871 12819 12959 12964
* 12813 1
+ 55 9169
= 12966 12967
spec 9172 304 9173
spec 12968 12811 12969
subst 12816 12866 12819 12965 12970
subst 12816 12819 12353 12863 12971
* 193 1
s 12973
* 12810 12974
* 12813 12343
= 12976 12966
= 12343 1
+ 12541 51
+ 12545 51
= 12980 1
+ 51 12338
+ 1 12982
spec 10456 12338 10458
+ 12338 51
+ 1 12985
+ 925 51
+ 5 12987
= 12988 8
= 12408 12745
spec 15 12338 1656
spec 12990 51 12991
refl 12986
law 12993
subst 12989 12985 12982 12992 12994
spec 12581 51 12582
subst 12981 12986 12983 12995 12996
subst 12981 12983 12811 12984 12997
s 12541
= 1 12980
+ 12541 0
s 13001
+ 12545 0
s 13003
= 13004 193
add0 12541
law 13006
refl 13002
law 13008
subst 13005 13001 12541 13007 13009
addS 12541 0
law 13011
subst 12981 13002 12999 13010 13012
refl 12979
law 13014
subst 13000 12979 12999 13013 13015
= 12343 193
= 12342 1
* 304 1
* 9168 5
= 13020 1
+ 55 12338
+ 218 925
= 13023 12745
refl 13022
law 13025
subst 13024 55 1 9554 13026
spec 9171 1 12720
subst 13021 13022 12541 13027 13028
= 12342 64
refl 12973
law 13031
subst 13030 193 304 11604 13032
subst 13018 13019 12541 13029 13033
refl 12974
law 13035
subst 13017 12973 12541 13034 13036
subst 12978 12999 12979 13016 13037
subst 12978 12979 12811 12998 13038
refl 12975
law 13040
subst 12977 12974 12811 13039 13041
* 1 12343
= 12344 13043
s 193
= 5371 1
+ 304 51
+ 9168 51
= 13048 1
+ 51 11585
+ 51 11556
= 13051 304
refl 13050
law 13053
subst 13052 11585 304 11587 13054
spec 10995 51 11581
subst 13049 13050 12810 13055 13056
s 304
= 1 13048
+ 304 0
s 13060
+ 9168 0
s 13062
= 13063 193
add0 304
law 13065
refl 13061
law 13067
subst 13064 13060 304 13066 13068
addS 304 0
law 13070
subst 13049 13061 13058 13069 13071
refl 13047
law 13073
subst 13059 13047 13058 13072 13074
= 5371 193
refl 13045
law 13077
subst 13076 193 304 11604 13078
subst 13046 13058 13047 13075 13079
subst 13046 13047 12810 13057 13080
* 13045 12974
refl 13082
law 13083
subst 13044 13045 12810 13081 13084
subst 12345 12975 12812 13042 13085
subst 12345 12812 12353 12972 13086
subst 12345 12353 12356 12809 13087
subst 12341 193 5 5225 13088
mp 12334 12335 13089
intro 13090
mp 12331 1656 13091
intro 13092
gen 13093
mp 196 12324 13094
intro 13095
dne 13096
intro 13097
gen 13098
mp 933 12322 13099
intro 13100
mp 308 3483 1656
mp 2104 13102 3490
intro 13103
mp 192 5183 13104
intro 13105
gen 13106
mp 924 13101 13107
intro 13108
imp 1263 908
imp 308 13110
all 13111
imp 13112 912
imp 13113 89
imp 13114 89
imp 308 13115
imp 13116 89
imp 13117 89
all 13118
imp 13119 89
imp 920 13120
all 13121
imp 1306 908
imp 308 13123
all 13124
imp 13125 200
imp 13126 89
imp 13127 89
imp 308 13128
imp 13129 89
imp 13130 89
all 13131
imp 13132 89
ind 920
= 59 168
imp 13135 89
all 13136
imp 13137 89
imp 1306 13138
imp 308 13139
all 13140
imp 102 89
imp 13141 13142
imp 13143 89
imp 13144 89
imp 483 13145
imp 13146 89
spec 13131 193 1656
mp 483 1656 11526
spec 2514 0 2517
mp 308 13150 1656
mp 1306 13151 1656
mp 1302 5347 13152
intro 13153
dne 13154
intro 13155
intro 13156
gen 13157
mp 13141 1656 13158
mp 102 13159 8308
intro 13160
mp 13144 13149 13161
intro 13162
mp 13147 13148 13163
intro 13164
mp 13133 13134 13165
imp 5516 908
imp 308 13167
all 13168
imp 13169 5252
imp 13170 89
imp 13171 89
imp 308 13172
imp 13173 89
imp 13174 89
all 13175
imp 13176 89
* 5 168
= 304 13178
imp 13179 89
all 13180
imp 13181 89
* 17 329
= 59 13183
imp 13184 89
all 13185
imp 13186 89
imp 1263 13187
imp 308 13188
all 13189
= 113 13178
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
imp 13190 13195
imp 13196 89
imp 13197 89
imp 13182 13198
imp 13199 89
spec 13175 12787 1656
spec 816 1 1656
spec 815 6 13202
mp 308 13203 1656
mp 1259 13204 5550
mp 13182 1656 13205
= 1 168
imp 13207 89
= 70 112
imp 13209 89
all 13210
imp 13211 89
= 70 148
imp 13213 89
all 13214
imp 13215 89
imp 13212 13216
spec 893 1 1656
spec 892 5 13218
spec 13217 168 13219
imp 562 993
imp 308 13221
spec 13222 1 1656
mp 308 13223 1656
spec 895 17 10829
spec 209 168 10827
mp 1263 13226 1656
mp 13208 13227 1656
mp 628 13225 13228
mp 451 13224 13229
mp 908 13220 13230
mp 13187 1656 13231
intro 13232
= 64 13178
spec 13185 5 1656
= 5032 13183
subst 3068 1 168 1656 3150
* 1 329
= 616 13238
spec 66 168 1656
spec 13239 5 13240
subst 13236 168 1 13237 13241
mp 13234 13235 13242
intro 13243
mp 13187 1656 13244
intro 13245
mp 13208 13233 13246
intro 13247
dne 13248
intro 13249
intro 13250
gen 13251
mp 13190 1656 13252
= 8 13178
imp 13254 89
all 13255
imp 13256 89
spec 5130 1 5131
spec 3193 12787 13258
mp 121 13259 1656
spec 903 1 1656
spec 902 6 13261
mp 1259 13262 5550
mp 13257 13260 13263
mp 13194 13253 13264
intro 13265
mp 13197 13206 13266
intro 13267
mp 13200 13201 13268
intro 13269
intro 13270
mp 121 1656 1656
intro 13272
intro 13273
mp 913 1656 13274
intro 13275
dne 13276
mp 121 13271 13277
intro 13278
mp 911 1656 1656
intro 13280
intro 13281
mp 913 1656 13282
intro 13283
dne 13284
mp 911 13279 13285
intro 13286
mp 914 1656 1656
intro 13288
intro 13289
mp 916 1656 13290
intro 13291
dne 13292
mp 914 13287 13293
intro 13294
mp 916 1656 7617
intro 13296
dne 13297
mp 308 13295 13298
intro 13299
mp 917 13300 1656
mp 13177 1656 13301
intro 13302
gen 13303
mp 919 1656 13304
intro 13305
dne 13306
intro 13307
gen 13308
mp 13122 13166 13309
gen 13310
mp 922 13109 13311
intro 13312
+ 9007 1
= 13314 69
imp 13315 89
all 13316
imp 13317 89
= 25 9007
imp 13319 89
all 13320
imp 13321 89
= 113 9826
imp 13323 89
all 13324
imp 13325 89
+ 9826 1
= 13327 5
imp 13328 89
all 13329
imp 13330 89
imp 13331 121
imp 13326 13332
spec 3194 9004 3195
spec 13333 59 13334
= 5 9004
imp 4753 121
spec 110 5 1656
spec 13337 9004 13338
= 1 9007
refl 9004
law 13341
subst 13340 9004 5 4098 13342
mp 13336 13339 13343
mp 13322 13335 13344
= 13327 148
imp 13346 89
all 13347
imp 13348 89
imp 308 13349
imp 10640 13350
= 147 3587
imp 13352 89
all 13353
imp 13354 89
imp 108 13355
imp 8523 13356
all 13357
* 252 17
+ 13359 1
= 13360 148
imp 13361 89
all 13362
imp 13363 89
imp 108 13364
imp 2234 13365
all 13366
all 13367
spec 157 5 1656
spec 13368 5 13369
spec 13358 51 13370
spec 13351 1 13371
mp 7652 13372 7654
mp 308 13373 1656
mp 13318 13345 13374
intro 13375
gen 13376
gen 13377
mp 904 13313 13378
intro 13379
+ 4415 1
= 13381 11556
imp 13382 89
all 13383
imp 13384 89
= 4470 18
imp 13386 89
all 13387
imp 13388 89
imp 13389 2174
all 13390
spec 166 5 1656
spec 13391 1 13392
spec 164 51 13393
= 169 11556
imp 13395 89
all 13396
imp 13397 89
= 13381 168
imp 13399 89
all 13400
imp 13401 89
+ 4420 1
= 13403 329
imp 13404 89
all 13405
imp 13406 89
= 13403 5
imp 13408 89
all 13409
imp 13410 89
imp 6337 13411
imp 13407 13412
+ 4457 1
= 13414 17
imp 13415 89
all 13416
imp 13417 89
= 13414 5
imp 13419 89
all 13420
imp 13421 89
imp 108 13422
imp 13418 13423
all 13424
spec 125 11556 1656
spec 13425 6 13426
spec 13413 11585 13427
= 11556 6
imp 11559 13411
spec 110 11556 1656
spec 13430 6 13431
refl 6
law 13433
subst 13207 6 9168 11574 13434
subst 11559 9168 6 13435 11557
mp 13429 13432 13436
mp 13402 13428 13437
= 7 11556
imp 13439 89
all 13440
imp 13441 89
= 330 168
imp 13443 89
all 13444
imp 13445 89
imp 186 6337
imp 13446 13447
spec 7711 193 7712
spec 13448 11585 13449
mp 173 13450 1656
= 193 11585
imp 11584 186
spec 110 193 1656
spec 13453 11585 13454
subst 11588 11585 304 11587 11602
subst 11584 304 11585 13456 11604
mp 13452 13455 13457
mp 13442 13451 13458
mp 13398 13438 13459
mp 13385 13394 13460
intro 13461
gen 13462
gen 13463
mp 897 13380 13464
intro 13465
= 3512 934
imp 13467 89
all 13468
imp 13469 89
* 112 64
= 13471 69
spec 13468 64 1656
* 127 1307
= 13474 1
* 882 5
* 3587 17
= 13477 5032
refl 13476
law 13479
subst 13478 882 17 1656 13480
= 1 13477
spec 4331 5 4338
subst 13482 13476 13471 13483 13480
subst 13475 13476 69 13481 13484
mp 13472 13473 13485
intro 13486
mp 13470 1656 13487
intro 13488
gen 13489
mp 885 1656 13490
intro 13491
dne 13492
intro 13493
gen 13494
gen 13495
gen 13496
mp 894 13466 13497
intro 13498
= 7 355
imp 13500 89
all 13501
imp 13502 89
imp 503 505
imp 393 505
imp 2163 1638
imp 13506 89
imp 13507 89
all 13508
imp 13509 89
imp 387 13510
imp 495 13511
imp 13512 89
imp 13505 13513
imp 13514 89
imp 13515 89
imp 13504 13516
imp 13517 89
imp 859 13518
imp 204 13519
imp 797 13520
imp 387 13521
imp 495 13522
imp 1634 2202
imp 451 13524
imp 1394 13525
imp 499 13526
imp 1500 13527
all 13528
= 563 310
imp 13530 89
all 13531
imp 13532 89
imp 13533 89
imp 562 13534
imp 13535 89
imp 13536 89
imp 1778 13537
imp 13538 89
imp 13539 89
all 13540
imp 13541 89
imp 499 13542
imp 1705 13543
imp 13544 89
imp 506 13545
imp 13546 89
imp 13547 89
imp 1763 13548
imp 13549 89
imp 5204 13550
imp 451 13551
imp 1672 13552
imp 499 13553
imp 1705 13554
all 13555
all 13556
spec 592 17 1656
spec 13557 1 13558
spec 13529 5 13559
spec 13523 1 13560
mp 383 13561 1656
imp 797 308
imp 1394 308
all 13564
spec 835 17 1656
spec 2528 17 2529
mp 2526 13567 2531
mp 383 13568 1656
mp 499 13566 13569
spec 13565 5 13570
spec 13563 1 13571
mp 831 13572 1656
mp 308 13562 13573
mp 831 13574 1656
mp 92 13575 10557
+ 219 1
= 13577 355
imp 13578 89
all 13579
imp 13580 89
= 7 219
imp 13582 89
all 13583
imp 13584 89
= 169 6248
imp 13586 89
all 13587
imp 13588 89
+ 6248 1
= 13590 5
imp 13591 89
all 13592
imp 13593 89
imp 13594 186
imp 13589 13595
s 55
spec 10596 13597 10597
spec 13596 5032 13598
= 193 13597
spec 13453 13597 13454
= 1 219
= 219 1
= 219 193
refl 13597
law 13605
subst 13604 55 1 9554 13606
subst 13603 193 11585 11603 13607
subst 13603 11585 304 11587 13608
subst 13602 13597 304 13609 13606
subst 11584 304 13597 13610 11604
mp 13600 13601 13611
mp 13585 13599 13612
= 5109 355
imp 13614 89
all 13615
imp 13616 89
= 13577 148
imp 13618 89
all 13619
imp 13620 89
= 13590 146
imp 13622 89
all 13623
imp 13624 89
imp 5125 13594
imp 13625 13626
+ 6210 1
= 13628 17
imp 13629 89
all 13630
imp 13631 89
= 13628 5
imp 13633 89
all 13634
imp 13635 89
imp 108 13636
imp 13632 13637
all 13638
spec 125 13597 1656
spec 13639 70 13640
spec 13627 5032 13641
= 13590 3587
imp 13643 89
all 13644
imp 13645 89
imp 108 13646
imp 387 13647
imp 495 13648
= 13590 4332
imp 13650 89
all 13651
imp 13652 89
imp 108 13653
imp 387 13654
imp 1500 13655
all 13656
= 13590 148
imp 13658 89
all 13659
imp 13660 89
imp 108 13661
imp 387 13662
imp 383 13663
all 13664
all 13665
spec 852 51 1656
spec 13666 17 13667
spec 13657 1 13668
spec 13649 1 13669
mp 383 13670 1656
mp 308 13671 13573
mp 92 13672 10557
mp 13621 13642 13673
spec 5150 5032 5151
mp 11039 13675 11073
mp 13617 13674 13676
mp 13581 13613 13677
mp 13503 13576 13678
intro 13679
intro 13680
gen 13681
gen 13682
gen 13683
mp 881 13499 13684
intro 13685
+ 11659 1
= 13687 148
imp 13688 89
all 13689
imp 13690 89
= 842 11659
imp 13692 89
all 13693
imp 13694 89
= 1405 7304
imp 13696 89
all 13697
imp 13698 89
+ 7304 1
= 13700 5
imp 13701 89
all 13702
imp 13703 89
= 1405 5
imp 13705 89
all 13706
imp 13707 89
imp 13704 13708
imp 13699 13709
= 4231 17
imp 13711 89
all 13712
imp 13713 89
= 4231 5
imp 13715 89
all 13716
imp 13717 89
imp 108 13718
imp 13714 13719
all 13720
spec 125 10941 1656
spec 13721 3103 13722
spec 13710 70 13723
+ 146 51
+ 13725 1
= 13726 11659
imp 13727 89
all 13728
imp 13729 89
= 842 13725
imp 13731 89
all 13732
imp 13733 89
+ 1403 51
= 1405 13735
imp 13736 89
all 13737
imp 13738 89
+ 13735 1
= 13740 5
imp 13741 89
all 13742
imp 13743 89
imp 13744 13708
imp 13739 13745
+ 148 51
spec 13721 13747 13722
spec 13746 3103 13748
= 10941 13747
= 841 1
imp 13751 13708
spec 110 10941 1656
spec 13752 13747 13753
= 1 13725
= 13725 1
spec 11850 51 11851
= 13725 11585
refl 13747
law 13759
subst 13758 148 355 10354 13760
subst 13756 11168 10961 13757 13761
subst 13755 13747 10961 13762 13760
s 355
+ 6082 51
= 1 13765
= 13765 1
+ 6082 0
s 13768
= 13769 193
add0 355
law 13771
refl 11174
law 13773
subst 13770 11173 355 13772 13774
addS 355 0
law 13776
subst 13767 11174 13764 13775 13777
refl 11168
law 13779
subst 13766 11168 13764 13778 13780
= 841 193
refl 10941
law 13783
subst 13782 148 355 10354 13784
subst 13751 13764 11168 13781 13785
subst 13751 11168 10961 13757 13786
subst 13751 10961 13747 13763 13787
mp 13750 13754 13788
mp 13734 13749 13789
+ 146 17
+ 13791 1
= 13792 11659
imp 13793 89
all 13794
imp 13795 89
= 13726 13791
imp 13797 89
all 13798
imp 13799 89
+ 1403 112
= 13740 13801
imp 13802 89
all 13803
imp 13804 89
+ 13801 1
= 13806 5
imp 13807 89
all 13808
imp 13809 89
imp 13810 13744
imp 13805 13811
+ 4229 51
+ 13813 1
= 13814 17
imp 13815 89
all 13816
imp 13817 89
= 13814 5
imp 13819 89
all 13820
imp 13821 89
imp 108 13822
imp 13818 13823
all 13824
+ 148 5
spec 125 13747 1656
spec 13825 13826 13827
spec 13812 3103 13828
= 147 146
imp 13830 89
all 13831
imp 13832 89
+ 1403 1
= 13834 1403
imp 13835 89
all 13836
imp 13837 89
+ 1403 5
= 13740 13839
imp 13840 89
all 13841
imp 13842 89
imp 308 13843
imp 13838 13844
+ 4229 1
= 13846 4229
imp 13847 89
all 13848
imp 13849 89
+ 4229 17
+ 13851 1
+ 4229 5
= 13852 13853
imp 13854 89
all 13855
imp 13856 89
imp 108 13857
imp 13850 13858
all 13859
* 309 252
+ 13861 1
= 13862 112
imp 13863 89
all 13864
imp 13865 89
+ 13861 17
+ 13867 1
= 13868 135
imp 13869 89
all 13870
imp 13871 89
imp 108 13872
imp 13866 13873
all 13874
all 13875
spec 144 148 1656
spec 13876 148 13877
spec 13860 51 13878
spec 13845 5 13879
spec 92 148 1656
mp 13833 13880 13881
mp 387 13882 1656
mp 13800 13829 13883
= 13826 3103
= 13791 1
imp 13886 13810
spec 110 13826 1656
spec 13887 3103 13888
= 1 11659
subst 13890 3103 11982 12132 12130
+ 355 5
spec 11850 5 11851
= 13791 42
refl 13826
law 13895
subst 13894 148 355 10354 13896
subst 13886 13892 11982 13893 13897
subst 13886 11982 3103 13891 13898
mp 13885 13889 13899
mp 13796 13884 13900
mp 13730 13790 13901
mp 13695 13724 13902
= 13700 3587
imp 13904 89
all 13905
imp 13906 89
imp 121 13907
imp 2690 13908
* 748 17
+ 13910 1
= 13911 4332
imp 13912 89
all 13913
imp 13914 89
imp 108 13915
imp 2741 13916
all 13917
* 1811 17
+ 13919 1
= 13920 148
imp 13921 89
all 13922
imp 13923 89
imp 108 13924
imp 2790 13925
all 13926
all 13927
spec 157 329 1656
spec 13928 17 13929
spec 13918 5 13930
spec 13909 1 13931
mp 840 13932 1656
mp 108 13933 1656
mp 13691 13903 13934
intro 13935
intro 13936
intro 13937
gen 13938
gen 13939
gen 13940
gen 13941
mp 853 13686 13942
intro 13943
imp 783 308
all 13945
imp 833 13946
all 13947
imp 720 308
all 13949
ind 833
imp 354 721
spec 723 5 1656
spec 13952 1 13953
mp 720 13954 1656
subst 3068 1 51 13955 3150
spec 92 51 1656
subst 308 51 1 13956 13957
intro 13958
gen 13959
mp 13950 13951 13960
= 5 4321
imp 13962 89
imp 2163 13963
imp 13964 89
imp 13965 89
all 13966
imp 13967 89
imp 4717 13968
imp 4148 89
imp 3955 13970
all 13971
spec 808 17 1656
spec 13972 5 13973
spec 13969 1 13974
mp 783 13975 1656
mp 799 1656 1656
intro 13977
intro 13978
mp 801 1656 13979
intro 13980
dne 13981
subst 4303 5 798 13982 4305
spec 815 112 13202
imp 2163 308
spec 13985 1 1656
mp 797 1656 1656
intro 13987
intro 13988
mp 801 1656 13989
intro 13990
dne 13991
mp 797 13986 13992
mp 308 13984 13993
mp 945 13994 1656
subst 308 798 5 13983 13995
mp 387 1656 13996
intro 13997
gen 13998
mp 804 13976 13999
intro 14000
dne 14001
intro 14002
gen 14003
intro 14004
gen 14005
mp 13948 13961 14006
intro 14007
gen 14008
mp 836 13944 14009
intro 14010
+ 11121 1
= 14012 69
imp 14013 89
all 14014
imp 14015 89
= 304 11121
imp 14017 89
all 14018
imp 14019 89
= 14012 5
imp 14021 89
all 14022
imp 14023 89
imp 14024 308
imp 14020 14025
spec 2515 11121 2516
spec 14026 59 14027
= 51 11121
= 51 1
imp 14030 308
spec 110 51 1656
spec 14031 11121 14032
= 1 11121
refl 11121
law 14035
subst 14034 11121 51 11136 14036
mp 14029 14033 14037
mp 14020 14028 14038
= 14012 148
imp 14040 89
all 14041
imp 14042 89
imp 308 14043
imp 499 14044
= 8538 3587
imp 14046 89
all 14047
imp 14048 89
imp 108 14049
imp 945 14050
all 14051
spec 8553 5 8554
spec 14052 51 14053
spec 14045 1 14054
mp 387 14055 1656
mp 308 14056 1656
mp 14016 14039 14057
intro 14058
intro 14059
gen 14060
gen 14061
mp 817 14011 14062
intro 14063
imp 4772 89
= 112 2633
imp 14066 89
imp 1838 14067
imp 14068 89
imp 14069 89
all 14070
imp 14071 89
s 12193
= 7 14073
imp 14074 89
all 14075
imp 14076 89
* 1 14073
+ 14078 5
= 112 14079
imp 14080 89
all 14081
imp 14082 89
imp 14083 89
imp 14077 14084
imp 14085 89
imp 14086 89
all 14087
imp 6179 89
all 14089
imp 14090 89
all 14091
spec 746 5 1656
spec 14092 1 14093
spec 744 112 14094
= 127 4184
imp 14096 89
imp 4898 14097
imp 14098 89
imp 14099 89
all 14100
imp 14101 89
spec 14100 1 1656
= 127 225
imp 14104 89
all 14105
imp 14106 89
imp 14107 89
imp 223 14108
imp 14109 89
= 395 244
imp 14111 89
all 14112
imp 14113 89
imp 14114 89
imp 242 14115
imp 14116 89
= 395 519
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
imp 518 14122
imp 14123 89
imp 14117 14124
imp 1445 14125
all 14126
all 14127
= 169 1450
imp 14129 89
all 14130
imp 14131 89
+ 1455 17
= 127 14133
imp 14134 89
all 14135
imp 14136 89
imp 14137 89
imp 14132 14138
imp 14139 89
imp 14140 89
imp 14128 14141
imp 14142 89
imp 14143 89
imp 14110 14144
imp 14145 89
imp 14146 89
all 14147
imp 14148 89
spec 1836 17 1656
= 217 6248
imp 14151 89
all 14152
imp 14153 89
+ 6253 51
= 112 14155
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
imp 14154 14160
imp 14161 89
* 256 127
s 14163
= 403 14164
imp 14165 89
all 14166
imp 14167 89
* 1 14164
+ 14169 401
= 252 14170
imp 14171 89
all 14172
imp 14173 89
imp 14174 89
imp 14168 14175
imp 14176 89
imp 1208 14177
imp 510 14178
all 14179
all 14180
imp 14181 14087
imp 14182 89
imp 14183 89
imp 14162 14184
imp 14185 89
spec 14147 5 1656
mp 14162 1656 1656
= 330 2401
imp 14189 89
all 14190
imp 14191 89
* 1264 252
s 14193
= 514 14194
imp 14195 89
all 14196
imp 14197 89
* 1 14194
+ 14199 512
= 395 14200
imp 14201 89
all 14202
imp 14203 89
imp 14204 89
imp 14198 14205
imp 14206 89
imp 7000 14207
imp 14192 14208
* 256 395
s 14210
= 1512 14211
imp 14212 89
all 14213
imp 14214 89
* 1 14211
+ 14216 1510
= 309 14217
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
imp 14215 14222
imp 14223 89
imp 1084 14224
imp 2695 14225
all 14226
spec 14227 5 1656
spec 14209 1 14228
= 1843 1811
imp 14230 89
all 14231
imp 14232 89
imp 7236 6337
imp 7496 14234
spec 7711 395 7712
spec 14235 748 14236
mp 510 14237 1656
spec 102 395 1656
mp 14233 14238 14239
mp 4152 14229 14240
mp 1208 14241 1656
intro 14242
intro 14243
gen 14244
gen 14245
mp 14181 1656 14246
mp 14086 14247 1656
intro 14248
mp 14183 14188 14249
intro 14250
mp 14186 14187 14251
intro 14252
mp 14149 14150 14253
intro 14254
mp 1838 1656 14255
* 4156 17
s 14257
= 693 14258
imp 14259 89
all 14260
imp 14261 89
* 1 14258
+ 14263 691
= 112 14264
imp 14265 89
all 14266
imp 14267 89
imp 14268 89
imp 14262 14269
imp 14270 89
= 563 14258
imp 14272 89
all 14273
imp 14274 89
+ 14263 127
= 112 14276
imp 14277 89
all 14278
imp 14279 89
imp 14280 89
imp 14275 14281
imp 14282 89
* 2659 112
s 14284
= 1557 14285
imp 14286 89
all 14287
imp 14288 89
* 1 14285
+ 14290 252
= 127 14291
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
imp 14289 14296
imp 14297 89
= 7 14285
imp 14299 89
all 14300
imp 14301 89
+ 14290 5
= 127 14303
imp 14304 89
all 14305
imp 14306 89
imp 14307 89
imp 14302 14308
imp 14309 89
imp 14310 4909
imp 14298 14311
* 2702 127
s 14313
= 169 14314
imp 14315 89
all 14316
imp 14317 89
* 1 14314
+ 14319 17
= 252 14320
imp 14321 89
all 14322
imp 14323 89
imp 14324 89
imp 14318 14325
imp 14326 89
= 7 14314
imp 14328 89
all 14329
imp 14330 89
+ 14319 5
= 252 14332
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
imp 14331 14337
imp 14338 89
imp 14339 104
imp 14327 14340
all 14341
imp 7000 104
imp 6988 14343
all 14344
all 14345
= 309 664
imp 14347 89
all 14348
imp 14349 89
imp 14350 89
imp 662 14351
imp 14352 89
= 309 676
imp 14354 89
all 14355
imp 14356 89
imp 14357 89
imp 675 14358
imp 14359 89
imp 14360 104
imp 14353 14361
all 14362
all 14363
all 14364
spec 689 17 1656
spec 14365 5 14366
spec 14346 420 14367
spec 14342 112 14368
spec 14312 2633 14369
mp 14283 14370 1656
= 1557 531
imp 14372 89
all 14373
imp 14374 89
= 1890 748
imp 14376 89
all 14377
imp 14378 89
* 748 112
s 14380
= 7 14381
imp 14382 89
all 14383
imp 14384 89
* 1 14381
+ 14386 5
= 127 14387
imp 14388 89
all 14389
imp 14390 89
imp 14391 89
imp 14385 14392
imp 14393 89
= 312 14285
imp 14395 89
all 14396
imp 14397 89
+ 14290 310
= 127 14399
imp 14400 89
all 14401
imp 14402 89
imp 14403 89
imp 14398 14404
imp 14405 89
imp 14394 14406
imp 14379 14407
imp 4152 14178
all 14409
spec 14410 127 1656
spec 14408 1 14411
spec 92 420 1656
mp 14375 14412 14413
mp 14086 14414 1656
mp 14271 14371 14415
mp 14066 14256 14416
intro 14417
mp 14069 14103 14418
intro 14419
mp 14102 1656 14420
intro 14421
gen 14422
mp 14088 14095 14423
intro 14424
dne 14425
intro 14426
mp 771 1656 1656
intro 14428
intro 14429
mp 773 1656 14430
intro 14431
dne 14432
mp 771 14427 14433
intro 14434
mp 755 1656 1656
intro 14436
intro 14437
mp 773 1656 14438
intro 14439
dne 14440
mp 755 14435 14441
intro 14442
mp 774 1656 1656
intro 14444
intro 14445
mp 776 1656 14446
intro 14447
dne 14448
mp 774 14443 14449
intro 14450
mp 776 1656 6890
intro 14452
dne 14453
mp 232 14451 14454
intro 14455
mp 777 14456 1656
mp 14072 1656 14457
intro 14458
gen 14459
mp 779 1656 14460
intro 14461
dne 14462
mp 14065 1656 14463
intro 14464
gen 14465
mp 782 1656 14466
intro 14467
dne 14468
intro 14469
gen 14470
gen 14471
gen 14472
mp 809 14064 14473
intro 14474
imp 651 89
all 14476
+ 1032 5
= 14478 17
imp 14479 89
all 14480
imp 14481 89
imp 14482 89
imp 675 14483
imp 14484 89
imp 14485 89
all 14486
imp 14487 89
* 193 5
spec 735 14489 1656
spec 14488 17 14490
imp 683 89
all 14492
imp 14493 89
spec 14492 1 1656
= 14478 252
imp 14496 89
all 14497
imp 14498 89
imp 14499 89
imp 675 14500
imp 14501 89
imp 14502 683
* 958 1
+ 14504 5
= 14505 395
imp 14506 89
all 14507
imp 14508 89
imp 14509 89
imp 6047 14510
imp 14511 89
imp 14512 6056
all 14513
= 644 309
imp 14515 89
all 14516
imp 14517 89
imp 14518 89
imp 242 14519
imp 14520 89
= 309 244
imp 14522 89
all 14523
imp 14524 89
imp 14525 89
imp 242 14526
imp 14527 89
imp 14521 14528
all 14529
all 14530
spec 740 112 1656
spec 14531 17 14532
spec 14514 5 14533
spec 14503 1 14534
mp 651 14535 1656
mp 251 14495 14536
intro 14537
mp 14494 1656 14538
intro 14539
gen 14540
mp 14477 14491 14541
intro 14542
dne 14543
gen 14544
gen 14545
gen 14546
mp 747 14475 14547
intro 14548
mp 242 1656 1656
intro 14550
intro 14551
mp 650 1656 14552
intro 14553
dne 14554
mp 242 1656 14555
mp 648 1656 1656
intro 14557
intro 14558
mp 650 1656 14559
intro 14560
dne 14561
spec 666 1 1656
= 252 1
+ 8419 17
= 14565 42
= 1032 663
spec 66 238 1656
spec 14567 1 14568
refl 644
law 14570
subst 14566 643 243 14569 14571
= 1 14565
subst 14573 644 127 1656 14571
subst 14564 644 244 14572 14574
mp 245 14563 14575
intro 14576
mp 668 1656 14577
intro 14578
gen 14579
mp 647 14562 14580
intro 14581
dne 14582
mp 248 14556 14583
intro 14584
intro 14585
gen 14586
gen 14587
gen 14588
gen 14589
mp 741 14549 14590
intro 14591
= 629 168
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
imp 628 14597
imp 14598 89
imp 14599 89
all 14600
imp 14601 89
imp 734 14602
all 14603
= 7 168
imp 14605 89
all 14606
imp 14607 89
+ 12325 5
= 14609 0
imp 14610 89
all 14611
imp 14612 89
imp 14613 89
imp 14608 14614
imp 14615 89
imp 14616 89
all 14617
imp 14618 89
ind 734
+ 58 0
= 14621 0
imp 14622 89
all 14623
imp 14624 89
imp 14625 89
imp 483 14626
imp 14627 89
spec 14617 0 1656
* 193 0
+ 14630 0
= 14631 0
spec 14623 0 1656
* 6 0
+ 14634 0
= 14635 1
mul0 193
law 14637
add0 14630
law 14639
subst 14636 14630 0 14638 14640
mp 14632 14633 14641
intro 14642
mp 14625 13149 14643
intro 14644
mp 14628 14629 14645
intro 14646
mp 14619 14620 14647
+ 600 5
= 14649 329
imp 14650 89
all 14651
imp 14652 89
imp 14653 89
imp 10618 14654
imp 14655 89
imp 14656 89
all 14657
imp 14658 89
mp 728 1656 1656
intro 14660
intro 14661
mp 730 1656 14662
intro 14663
dne 14664
+ 11732 5
= 14666 420
imp 14667 89
all 14668
imp 14669 89
imp 14670 89
imp 10705 14671
imp 14672 89
imp 14673 89
all 14674
imp 14675 89
= 6 329
imp 14677 89
= 6287 420
imp 14679 89
all 14680
imp 14681 89
+ 600 168
= 14683 329
imp 14684 89
all 14685
imp 14686 89
imp 14687 89
imp 14682 14688
imp 14689 89
spec 14674 6 1656
imp 11555 89
= 1265 5
imp 14693 89
all 14694
imp 14695 89
imp 14692 14696
imp 6337 14697
spec 210 6 1656
spec 14698 329 14699
mp 7660 14700 1656
mp 14678 14701 1656
mp 14682 1656 14702
+ 616 6
= 14704 168
spec 14685 1 1656
+ 421 168
= 14707 1
s 629
+ 421 17
s 14710
= 14711 193
refl 14709
law 14713
subst 14712 629 17 1656 14714
addS 616 5
law 14716
subst 14708 14709 168 14715 14717
mp 14705 14706 14718
intro 14719
mp 14687 14703 14720
intro 14721
mp 14690 14691 14722
intro 14723
mp 14676 1656 14724
intro 14725
+ 600 0
= 14727 329
imp 14728 89
all 14729
imp 14730 89
imp 14731 89
imp 8527 14732
imp 14733 89
spec 14674 0 1656
spec 483 112 1656
mp 8527 1656 14736
* 329 193
+ 14738 0
= 14739 168
spec 14729 193 1656
* 420 6
+ 14742 0
= 14743 1
+ 616 329
+ 421 420
= 14746 1
+ 64 1
+ 64 168
= 14748 14749
= 1 420
subst 13207 6 329 1656 13434
refl 329
law 14753
subst 14751 329 6 14752 14754
+ 58 6
refl 14756
law 14757
subst 14750 6 329 14755 14758
subst 14747 14704 168 14718 14759
mulS 329 1
law 14761
add0 14738
law 14763
subst 14744 14738 14745 14762 14764
subst 14744 14745 168 14760 14765
mp 14740 14741 14766
intro 14767
mp 14731 14737 14768
intro 14769
mp 14734 14735 14770
intro 14771
mp 14676 1656 14772
intro 14773
mp 14678 14726 14774
intro 14775
dne 14776
mp 14676 1656 14777
intro 14778
gen 14779
mp 727 14665 14780
intro 14781
dne 14782
intro 14783
mp 628 1656 1656
intro 14785
intro 14786
mp 730 1656 14787
intro 14788
dne 14789
mp 628 14784 14790
mp 14659 1656 14791
intro 14792
gen 14793
mp 733 1656 14794
intro 14795
dne 14796
intro 14797
gen 14798
mp 14604 14648 14799
gen 14800
mp 736 14592 14801
intro 14802
= 5 51
= 17 51
= 563 6248
imp 14806 89
all 14807
imp 14808 89
+ 6253 127
= 112 14810
imp 14811 89
all 14812
imp 14813 89
imp 14814 89
imp 14809 14815
imp 14816 89
= 112 1
imp 6261 14818
imp 14817 14819
= 169 6210
imp 14821 89
all 14822
imp 14823 89
+ 6215 17
= 127 14825
imp 14826 89
all 14827
imp 14828 89
imp 14829 89
imp 14824 14830
imp 14831 89
= 7 6210
imp 14833 89
all 14834
imp 14835 89
+ 6215 5
= 127 14837
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
imp 14836 14842
imp 14843 89
imp 14844 104
imp 14832 14845
all 14846
= 395 664
imp 14848 89
all 14849
imp 14850 89
imp 14851 89
imp 662 14852
imp 14853 89
= 395 676
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
imp 675 14859
imp 14860 89
imp 14861 104
imp 14854 14862
all 14863
all 14864
all 14865
spec 689 5 1656
spec 14866 1 14867
spec 687 0 14868
spec 14847 17 14869
spec 14820 51 14870
mp 342 14871 1656
mp 232 14872 1656
intro 14873
mp 342 1656 1656
intro 14875
intro 14876
mp 710 1656 14877
intro 14878
dne 14879
mp 342 14874 14880
intro 14881
mp 709 1656 1656
intro 14883
intro 14884
mp 710 1656 14885
intro 14886
dne 14887
mp 709 14882 14888
intro 14889
mp 711 1656 1656
intro 14891
intro 14892
mp 713 1656 14893
intro 14894
dne 14895
mp 711 14890 14896
intro 14897
mp 713 1656 6890
intro 14899
dne 14900
mp 232 14898 14901
intro 14902
mp 714 14903 1656
mp 14805 1656 14904
intro 14905
gen 14906
mp 716 1656 14907
intro 14908
dne 14909
mp 14804 1656 14910
intro 14911
gen 14912
mp 719 1656 14913
intro 14914
dne 14915
intro 14916
gen 14917
gen 14918
mp 724 14803 14919
intro 14920
+ 1032 17
= 14922 252
imp 14923 89
all 14924
imp 14925 89
imp 14926 89
imp 662 14927
imp 14928 89
+ 8580 112
= 14930 395
imp 14931 89
all 14932
imp 14933 89
imp 14934 89
imp 8400 14935
imp 14936 89
= 7 7768
imp 14938 89
all 14939
imp 14940 89
+ 8580 5
= 14942 395
imp 14943 89
all 14944
imp 14945 89
imp 14946 89
imp 14941 14947
imp 14948 89
imp 14949 4753
imp 14937 14950
+ 8592 17
= 14952 309
imp 14953 89
all 14954
imp 14955 89
imp 14956 89
imp 7803 14957
imp 14958 89
= 7 7799
imp 14960 89
all 14961
imp 14962 89
+ 8592 5
= 14964 309
imp 14965 89
all 14966
imp 14967 89
imp 14968 89
imp 14963 14969
imp 14970 89
imp 14971 104
imp 14959 14972
all 14973
= 617 400
imp 14975 89
all 14976
imp 14977 89
imp 14978 89
imp 615 14979
imp 14980 89
= 629 400
imp 14982 89
all 14983
imp 14984 89
imp 14985 89
imp 628 14986
imp 14987 89
imp 14988 104
imp 14981 14989
all 14990
all 14991
spec 641 127 1656
spec 14992 237 14993
spec 14974 5 14994
spec 14951 1 14995
+ 7773 5
= 395 14997
imp 14998 89
all 14999
imp 15000 89
imp 15001 89
imp 14941 15002
imp 15003 89
imp 15004 14949
+ 8614 5
= 15006 309
imp 15007 89
all 15008
imp 15009 89
imp 15010 89
imp 1075 15011
imp 15012 89
imp 1084 15013
all 15014
= 400 244
imp 15016 89
all 15017
imp 15018 89
imp 15019 89
imp 242 15020
imp 15021 89
= 644 400
imp 15023 89
all 15024
imp 15025 89
imp 15026 89
imp 242 15027
imp 15028 89
imp 15022 15029
all 15030
all 15031
spec 655 127 1656
spec 15032 112 15033
spec 15015 17 15034
spec 15005 5 15035
mp 671 15036 1656
mp 14929 14996 15037
spec 15005 1 15035
mp 683 15039 1656
mp 14502 15038 15040
intro 15041
intro 15042
gen 15043
gen 15044
gen 15045
gen 15046
gen 15047
mp 690 14921 15048
intro 15049
mp 250 1656 14552
intro 15051
dne 15052
mp 242 1656 15053
spec 14924 1 1656
= 14565 1
subst 15056 244 127 8341 14572
mp 645 15055 15057
intro 15058
mp 14926 1656 15059
intro 15060
gen 15061
mp 247 8331 15062
intro 15063
dne 15064
mp 648 15054 15065
intro 15066
intro 15067
gen 15068
gen 15069
gen 15070
gen 15071
mp 656 15050 15072
intro 15073
imp 602 89
all 15075
= 598 14710
= 8956 4416
= 127 112
imp 15078 15079
= 4395 13
= 252 5
imp 15081 15082
all 15083
spec 46 112 1656
spec 15084 17 15085
spec 15080 421 15086
+ 12193 127
= 15088 1
= 395 1
+ 11732 112
+ 12193 112
= 15091 15092
imp 451 4753
imp 121 15094
spec 214 5 1656
spec 15095 1 15096
= 330 531
imp 15098 89
all 15099
imp 15100 89
= 563 748
imp 15102 89
all 15103
imp 15104 89
+ 532 112
= 15106 395
+ 11732 127
= 15108 395
imp 15109 204
imp 15107 15110
imp 15105 15111
= 1557 1811
imp 15113 89
all 15114
imp 15115 89
+ 1449 127
= 15117 309
* 748 1
+ 15119 252
= 15120 309
imp 15121 204
imp 15118 15122
imp 15116 15123
all 15124
= 1890 2401
imp 15126 89
all 15127
imp 15128 89
+ 1812 252
= 15130 400
* 1811 1
+ 15132 17
= 15133 400
imp 15134 204
imp 15131 15135
imp 15129 15136
all 15137
all 15138
= 563 2691
imp 15140 89
all 15141
imp 15142 89
+ 2402 112
= 15144 511
* 2401 1
+ 15146 17
= 15147 511
imp 15148 204
imp 15145 15149
imp 15143 15150
all 15151
all 15152
all 15153
= 598 1509
= 601 1509
imp 15156 204
imp 15155 15157
imp 597 15158
all 15159
all 15160
all 15161
all 15162
spec 610 252 1656
spec 15163 127 15164
spec 15154 17 15165
spec 15139 112 15166
spec 15125 1 15167
spec 15112 5 15168
mp 15101 15169 1656
mp 602 15170 1656
mp 599 15171 1656
mp 108 15097 15172
= 1557 748
imp 15174 89
all 15175
imp 15176 89
= 15088 395
= 15091 395
imp 15179 451
imp 15178 15180
imp 15177 15181
= 1890 1811
imp 15183 89
all 15184
imp 15185 89
+ 1449 252
= 15187 309
+ 15119 127
= 15189 309
imp 15190 204
imp 15188 15191
imp 15186 15192
all 15193
= 1968 2401
imp 15195 89
all 15196
imp 15197 89
+ 1812 395
= 15199 400
imp 15200 15135
imp 15198 15201
all 15202
all 15203
spec 15154 112 15165
spec 15204 17 15205
spec 15194 5 15206
spec 15182 1 15207
mp 597 15208 1656
mp 599 15209 1656
mp 602 15210 1656
mp 204 15173 15211
subst 4303 5 1 15212 4305
subst 3068 1 5 15213 3150
refl 14710
law 15215
subst 15093 5 1 15214 15216
= 1 15106
refl 601
law 15219
subst 15218 601 252 1656 15220
subst 15090 601 14710 15217 15221
subst 15089 252 14710 15222 1656
mp 15077 15087 15223
mp 4908 1656 15224
intro 15225
gen 15226
mp 15076 1656 15227
intro 15228
dne 15229
mp 37 1656 15230
intro 15231
gen 15232
mp 620 1656 15233
intro 15234
dne 15235
intro 15236
mp 633 1656 1656
intro 15238
intro 15239
mp 635 1656 15240
intro 15241
dne 15242
mp 633 15237 15243
intro 15244
mp 635 1656 14787
intro 15246
dne 15247
mp 628 15245 15248
intro 15249
mp 636 15250 1656
intro 15251
mp 621 1656 1656
intro 15253
intro 15254
mp 623 1656 15255
intro 15256
dne 15257
mp 621 15252 15258
intro 15259
mp 615 1656 1656
intro 15261
intro 15262
mp 623 1656 15263
intro 15264
dne 15265
mp 615 15260 15266
intro 15267
mp 624 15268 1656
intro 15269
intro 15270
gen 15271
gen 15272
gen 15273
gen 15274
mp 642 15074 15275
intro 15276
s 15088
+ 15278 1
= 15279 15088
imp 15280 89
all 15281
imp 15282 89
spec 181 598 1656
+ 15106 1
= 15285 15088
imp 15286 89
all 15287
imp 15288 89
= 15279 15106
imp 15290 89
all 15291
imp 15292 89
+ 14380 252
s 15294
+ 15295 1
+ 13910 127
= 15296 15297
imp 15298 89
all 15299
imp 15300 89
+ 15297 1
= 15302 5
imp 15303 89
all 15304
imp 15305 89
= 15296 5
imp 15307 89
all 15308
imp 15309 89
imp 15306 15310
imp 15301 15311
* 1811 127
+ 15313 395
s 15314
+ 15315 1
= 15316 17
imp 15317 89
all 15318
imp 15319 89
= 15316 5
imp 15321 89
all 15322
imp 15323 89
imp 108 15324
imp 15320 15325
all 15326
s 598
spec 125 15328 1656
spec 15327 601 15329
spec 15312 598 15330
+ 12193 531
+ 15332 1
= 15333 15106
imp 15334 89
all 15335
imp 15336 89
= 15279 15332
imp 15338 89
all 15339
imp 15340 89
+ 14380 748
= 15296 15342
imp 15343 89
all 15344
imp 15345 89
+ 15342 1
= 15347 5
imp 15348 89
all 15349
imp 15350 89
imp 15351 15310
imp 15346 15352
spec 15327 14746 15329
spec 15353 601 15354
+ 12193 420
+ 15356 1
= 15357 15332
imp 15358 89
all 15359
imp 15360 89
= 15279 15356
imp 15362 89
all 15363
imp 15364 89
+ 14380 531
= 15296 15366
imp 15367 89
all 15368
imp 15369 89
+ 15366 1
= 15371 5
imp 15372 89
all 15373
imp 15374 89
imp 15375 15310
imp 15370 15376
+ 421 329
spec 15327 15378 15329
spec 15377 14746 15379
= 15328 15378
= 15278 1
imp 15382 15310
spec 110 15328 1656
spec 15383 15378 15384
= 1 15356
addS 421 112
law 15387
refl 15378
law 15389
subst 15386 15378 15328 15388 15390
mp 15381 15385 15391
mp 15365 15380 15392
+ 12193 1
= 15394 12193
imp 15395 89
all 15396
imp 15397 89
+ 14380 1
= 15399 14380
imp 15400 89
all 15401
imp 15402 89
+ 14380 5
= 15371 15404
imp 15405 89
all 15406
imp 15407 89
imp 2334 15408
imp 15403 15409
+ 15313 1
= 15411 15313
imp 15412 89
all 15413
imp 15414 89
+ 15313 17
+ 15416 1
+ 15313 5
= 15417 15418
imp 15419 89
all 15420
imp 15421 89
imp 108 15422
imp 15415 15423
all 15424
+ 6751 1
= 15426 112
imp 15427 89
all 15428
imp 15429 89
+ 6751 17
+ 15431 1
= 15432 135
imp 15433 89
all 15434
imp 15435 89
imp 108 15436
imp 15430 15437
all 15438
all 15439
spec 144 421 1656
spec 15440 421 15441
spec 15425 329 15442
spec 15410 420 15443
spec 92 421 1656
mp 15398 15444 15445
mp 597 15446 1656
mp 15361 15393 15447
mp 15341 15355 15448
+ 532 1
= 15450 15106
imp 15451 89
all 15452
imp 15453 89
= 15333 532
imp 15455 89
all 15456
imp 15457 89
= 15347 13910
imp 15459 89
all 15460
imp 15461 89
= 13911 5
imp 15463 89
all 15464
imp 15465 89
imp 15466 15351
imp 15462 15467
+ 15313 1811
+ 15469 1
= 15470 17
imp 15471 89
all 15472
imp 15473 89
= 15470 5
imp 15475 89
all 15476
imp 15477 89
imp 108 15478
imp 15474 15479
all 15480
spec 125 14746 1656
spec 15481 600 15482
spec 15468 601 15483
* 531 168
+ 15485 1
= 15486 532
imp 15487 89
all 15488
imp 15489 89
= 15333 15485
imp 15491 89
all 15492
imp 15493 89
* 748 329
= 15347 15495
imp 15496 89
all 15497
imp 15498 89
+ 15495 1
= 15500 5
imp 15501 89
all 15502
imp 15503 89
imp 15504 15351
imp 15499 15505
spec 15481 14742 15482
spec 15506 600 15507
= 14746 14742
= 15332 1
imp 15510 15351
spec 110 14746 1656
spec 15511 14742 15512
= 1 15485
mulS 420 5
law 15515
refl 14742
law 15517
subst 15514 14742 14746 15516 15518
mp 15509 15513 15519
mp 15494 15508 15520
= 15500 1449
imp 15522 89
all 15523
imp 15524 89
imp 6337 15525
imp 14379 15526
= 1968 1811
imp 15528 89
all 15529
imp 15530 89
= 13920 1812
imp 15532 89
all 15533
imp 15534 89
imp 108 15535
imp 15531 15536
all 15537
= 2466 112
imp 15539 89
all 15540
imp 15541 89
* 2401 17
+ 15543 1
= 15544 148
imp 15545 89
all 15546
imp 15547 89
imp 108 15548
imp 15542 15549
all 15550
all 15551
spec 157 420 1656
spec 15552 420 15553
spec 15538 6 15554
spec 15527 1 15555
mp 14375 15556 14413
mp 186 15557 1656
mp 15490 15521 15558
mp 15458 15484 15559
= 601 601
spec 15452 17 1656
mp 15561 15562 15220
intro 15563
mp 15454 15560 15564
mp 15337 15449 15565
mp 15293 15331 15566
= 601 598
= 15106 1
imp 15569 15306
spec 110 601 1656
spec 15570 598 15571
= 1 15088
refl 598
law 15574
subst 15573 598 252 1656 15575
subst 15569 252 598 15576 1656
mp 15568 15572 15577
mp 15289 15567 15578
mp 15283 15284 15579
intro 15580
imp 204 89
spec 486 1 1656
spec 485 5 15583
mp 15582 15584 1656
mp 186 15581 15585
intro 15586
dne 15587
intro 15588
intro 15589
intro 15590
gen 15591
gen 15592
gen 15593
gen 15594
gen 15595
gen 15596
mp 611 15277 15597
intro 15598
imp 2137 1253
imp 1500 15600
spec 5325 112 5326
spec 15601 51 15602
mp 495 15603 1656
mp 503 15604 1656
mp 5319 5320 15605
intro 15606
dne 15607
intro 15608
mp 504 1656 15609
= 113 0
imp 15611 89
all 15612
imp 15613 89
imp 1117 308
imp 945 15615
spec 2515 17 2516
spec 15616 0 15617
mp 499 15618 1656
imp 14818 1117
spec 110 17 1656
spec 15620 0 15621
mp 505 15622 1656
mp 15614 15619 15623
mp 1302 5347 15624
intro 15625
dne 15626
intro 15627
mp 506 1656 15628
spec 574 1 1656
mp 456 7729 1656
intro 15631
mp 459 5962 15632
intro 15633
mp 462 15630 15634
intro 15635
intro 15636
intro 15637
mp 578 15629 15638
intro 15639
mp 581 15610 15640
intro 15641
intro 15642
intro 15643
intro 15644
intro 15645
intro 15646
gen 15647
gen 15648
gen 15649
gen 15650
mp 593 15599 15651
intro 15652
mp 186 1656 15585
intro 15654
dne 15655
intro 15656
gen 15657
gen 15658
mp 491 15653 15659
intro 15660
imp 3068 89
spec 209 5 10827
imp 912 451
spec 206 5 1656
spec 15664 1 15665
mp 200 15666 1656
mp 204 15663 15667
spec 13337 1 13338
subst 3068 1 5 1656 3150
mp 104 15669 15670
mp 108 1656 15671
intro 15672
mp 15662 15668 15673
intro 15674
gen 15675
gen 15676
mp 487 15661 15677
intro 15678
imp 97 483
spec 175 0 1656
spec 15680 1 15681
mp 97 15682 3186
gen 15683
mp 484 15679 15684
intro 15685
mp 470 1656 1656
intro 15687
intro 15688
mp 472 1656 15689
intro 15690
dne 15691
mp 467 1656 1656
intro 15693
intro 15694
mp 469 15692 15695
intro 15696
dne 15697
mp 383 15698 1656
mp 387 15699 1656
intro 15700
intro 15701
intro 15702
gen 15703
gen 15704
gen 15705
mp 479 15686 15706
intro 15707
imp 709 276
imp 15709 89
imp 15710 89
imp 232 15711
imp 15712 89
imp 15713 89
all 15714
imp 15715 89
imp 15716 89
all 15717
imp 15718 89
= 7 6247
imp 15720 89
all 15721
imp 15722 89
imp 15723 89
imp 308 15724
imp 15725 89
imp 15726 89
imp 15719 15727
imp 15728 89
spec 366 51 1656
spec 287 5 1656
mp 15719 1656 15731
= 1 6247
refl 218
law 15734
subst 15733 218 5 10413 15735
subst 186 5 218 15736 1656
mp 15723 7615 15737
intro 15738
mp 15726 15732 15739
intro 15740
mp 15729 15730 15741
intro 15742
intro 15743
intro 15744
mp 370 5315 15745
intro 15746
mp 373 5314 15747
intro 15748
intro 15749
gen 15750
gen 15751
mp 379 15708 15752
intro 15753
= 51 225
imp 15755 89
all 15756
imp 15757 89
imp 15758 89
imp 223 15759
imp 15760 89
= 51 244
imp 15762 89
all 15763
imp 15764 89
imp 15765 89
imp 242 15766
imp 15767 89
s 452
+ 15769 1
= 15770 258
imp 15771 89
all 15772
imp 15773 89
+ 263 452
= 51 15775
imp 15776 89
all 15777
imp 15778 89
imp 15779 89
imp 15774 15780
imp 15781 89
imp 15768 15782
imp 236 15783
all 15784
all 15785
imp 15761 89
imp 15786 15787
imp 15788 89
imp 15789 89
imp 15761 15790
imp 15791 89
imp 15792 89
all 15793
imp 15794 89
spec 285 51 1656
s 11121
= 217 15797
imp 15798 89
all 15799
imp 15800 89
* 1 15797
+ 15802 51
= 51 15803
imp 15804 89
all 15805
imp 15806 89
imp 15807 89
imp 15801 15808
imp 15809 89
* 168 51
s 15811
= 7 15812
imp 15813 89
all 15814
imp 15815 89
* 1 15812
+ 15817 5
= 51 15818
imp 15819 89
all 15820
imp 15821 89
imp 15822 89
imp 15816 15823
imp 15824 89
+ 13764 1
* 256 51
s 15827
= 15826 15828
imp 15829 89
all 15830
imp 15831 89
* 1 15828
+ 15833 355
= 51 15834
imp 15835 89
all 15836
imp 15837 89
imp 15838 89
imp 15832 15839
imp 15840 89
imp 15825 15841
imp 236 15842
all 15843
all 15844
imp 15810 89
imp 15845 15846
imp 15847 89
imp 15848 89
imp 15810 15849
imp 15850 89
spec 15793 51 1656
+ 216 0
= 15853 15797
spec 15799 0 1656
= 15853 1
+ 51 51
= 1 15797
= 15797 1
= 1 15857
= 15857 1
+ 51 0
s 15862
= 15863 193
add0 51
law 15865
refl 15863
law 15867
subst 15864 15862 51 15866 15868
addS 51 0
law 15870
subst 15861 15863 216 15869 15871
refl 15857
law 15873
subst 15860 15857 216 15872 15874
= 15797 193
refl 15797
law 15877
subst 15876 11121 51 11136 15878
subst 15859 216 15857 15875 15879
subst 15858 15797 15857 15880 15878
+ 15857 0
add0 15857
law 15883
= 15853 11590
refl 15853
law 15886
subst 15885 216 15857 15875 15887
subst 15856 15882 15857 15884 15888
subst 15856 15857 15797 15881 15889
mp 15854 15855 15890
intro 15891
mp 15801 1656 15892
* 0 15797
+ 15894 51
= 51 15895
spec 15805 0 1656
= 1 15895
= 15895 1
+ 0 51
spec 3 51 1656
= 15895 11585
= 15894 1
* 0 15857
spec 49 15857 1656
= 15894 48
refl 15894
law 15907
subst 15906 15797 15857 15880 15908
subst 15903 15904 0 15905 15909
refl 15895
law 15911
subst 15902 15894 0 15910 15912
subst 15899 15900 51 15901 15913
subst 15898 15895 51 15914 15912
mp 15896 15897 15915
intro 15916
mp 15807 15893 15917
intro 15918
mp 15810 1656 15919
mp 15845 1656 7724
mp 15810 15921 15919
intro 15922
mp 15848 15920 15923
intro 15924
mp 15851 15852 15925
intro 15926
mp 15795 15796 15927
intro 15928
gen 15929
mp 288 15754 15930
intro 15931
spec 7711 1 7712
spec 10595 5 15933
spec 6574 1 6575
mp 108 15935 1656
mp 187 15936 1656
mp 186 15934 15937
mp 204 15938 1656
mp 7697 7698 15939
intro 15940
dne 15941
intro 15942
intro 15943
gen 15944
gen 15945
mp 215 15932 15946
intro 15947
spec 838 1 1656
+ 420 5
= 15950 1
= 1 133
refl 135
law 15953
subst 15952 135 17 1656 15954
subst 4912 17 135 15955 4920
= 15950 128
+ 51 4416
+ 112 193
+ 127 6
= 1 15960
= 15960 1
+ 127 9168
= 15963 1
+ 51 4469
= 15965 304
spec 9398 1 9399
refl 4448
law 15968
subst 15966 113 4416 15967 15969
+ 127 304
+ 51 128
= 15971 15972
spec 9410 51 9411
spec 15973 1 15974
subst 15964 4448 15958 15970 15975
= 15960 128
refl 15959
law 15978
subst 15977 193 304 11604 15979
subst 15962 4447 15958 15976 15980
subst 15961 15959 15958 15981 15979
+ 4389 1
+ 4445 5
= 15984 1
+ 4445 1
= 15986 15972
spec 10996 112 10997
spec 15987 1 15988
subst 15985 4448 15958 15970 15989
= 15950 13
refl 330
law 15992
subst 15991 329 4389 10000 15993
subst 15951 15983 15958 15990 15994
subst 15951 15958 15959 15982 15995
subst 15957 193 5 5225 15996
subst 15951 135 17 15956 15997
mp 1601 15949 15998
intro 15999
mp 840 1656 16000
intro 16001
gen 16002
mp 196 5184 16003
intro 16004
dne 16005
mp 1604 1656 16006
intro 16007
= 112 113
subst 16009 0 1 3490 4137
subst 14818 25 5 1656 16010
mp 37 1656 16011
intro 16012
dne 16013
mp 1604 1656 16014
intro 16015
mp 192 16008 16016
intro 16017
dne 16018
mp 1604 1656 16019
intro 16020
gen 16021
mp 107 1656 16022
intro 16023
dne 16024
intro 16025
intro 16026
gen 16027
gen 16028
mp 211 15948 16029
intro 16030
= 8 168
imp 16032 89
all 16033
imp 16034 89
imp 488 16035
all 16036
imp 206 16037
all 16038
imp 97 89
imp 16040 1306
all 16041
ind 206
mp 97 1656 3186
intro 16044
dne 16045
intro 16046
gen 16047
mp 16042 16043 16048
= 25 329
imp 16050 89
all 16051
imp 16052 89
spec 175 1 1656
spec 174 17 16054
imp 5252 562
spec 16056 1 1656
= 563 6
imp 16058 89
all 16059
imp 16060 89
imp 1117 16061
spec 175 17 1656
spec 16062 1 16063
mp 121 16064 1656
subst 1608 193 5 5225 16065
mp 1604 1656 16066
intro 16067
mp 912 16057 16068
mp 451 16055 16069
subst 5516 193 5 5225 16070
mp 16053 1656 16071
intro 16072
gen 16073
mp 196 5184 16074
intro 16075
dne 16076
mp 16035 1656 16077
intro 16078
spec 97 6 1656
subst 1263 0 1 3490 16080
mp 16035 1656 16081
intro 16082
mp 192 16079 16083
intro 16084
dne 16085
intro 16086
gen 16087
intro 16088
gen 16089
mp 16039 16049 16090
mp 207 16031 16091
intro 16092
= 193 0
imp 16094 89
= 6 193
imp 16096 89
all 16097
imp 16098 89
imp 16095 16099
imp 198 16100
all 16101
imp 297 89
= 0 193
imp 16104 89
all 16105
imp 16106 89
imp 16103 16107
ind 198
mp 297 1656 2113
intro 16110
dne 16111
intro 16112
mp 16108 16109 16113
= 193 193
spec 16097 1 1656
refl 193
law 16117
mp 16115 16116 16118
intro 16119
intro 16120
intro 16121
gen 16122
mp 16102 16114 16123
mp 199 16093 16124
intro 16125
mp 186 15934 1656
spec 110 1 1656
spec 109 5 16128
subst 4303 5 1 1656 4305
mp 3068 16129 16130
mp 204 16127 16131
mp 7697 7698 16132
intro 16133
intro 16134
gen 16135
gen 16136
mp 190 16126 16137
intro 16138
nz 1
law 16140
+ 5 193
= 16142 11560
+ 1 6
= 16144 11590
imp 16145 1254
+ 1 168
= 16147 13
= 168 5
imp 16148 16149
all 16150
spec 46 193 1656
spec 16151 0 16152
spec 16146 5 16153
+ 17 6
= 16155 1
= 1 4130
refl 11560
law 16158
subst 16157 11560 5 11564 16159
subst 11540 5 11560 16160 1656
+ 17 9168
= 16162 1
+ 17 304
= 16164 11549
spec 9252 51 9253
spec 16165 1 16166
subst 16163 10455 11537 11547 16167
= 16155 25
refl 16142
law 16170
subst 16169 193 304 11604 16171
subst 16156 10454 11537 16168 16172
subst 16156 11537 7 11579 16173
subst 16156 7 11560 16161 16174
mp 16143 16154 16175
mp 16094 16141 16176
mp 89 1656 16177
intro 16178
gen 16179
mp 179 1656 16180
intro 16181
dne 16182
intro 16183
gen 16184
mp 182 16139 16185
intro 16186
spec 13444 1 1656
+ 329 5
= 16189 193
= 1 135
refl 25
law 16192
subst 16191 25 5 1656 16193
subst 4303 5 25 16194 4305
= 16189 1
+ 51 42
s 25
s 135
= 1 16199
= 16199 1
+ 42 51
+ 5 112
+ 16203 51
= 16204 1
+ 1 4387
spec 10456 17 10458
+ 1 4415
+ 5 4420
= 16209 8
refl 16208
law 16211
subst 16210 4415 4387 4419 16212
+ 16203 1
= 16214 9250
spec 22 17 8952
spec 16215 51 16216
subst 16205 16208 16206 16213 16217
subst 16205 16206 16197 16207 16218
s 42
= 1 16204
+ 42 0
s 16222
+ 16203 0
s 16224
= 16225 193
add0 42
law 16227
refl 16223
law 16229
subst 16226 16222 42 16228 16230
addS 42 0
law 16232
subst 16205 16223 16220 16231 16233
refl 16202
law 16235
subst 16221 16202 16220 16234 16236
= 16199 193
spec 4417 1 4418
refl 16198
law 16240
subst 16238 25 42 16239 16241
subst 16201 16220 16202 16237 16242
subst 16201 16202 16197 16219 16243
subst 16200 16198 16197 16244 16241
+ 4389 5
= 16246 1
+ 51 135
= 16248 304
refl 11549
law 16250
subst 16249 25 42 16239 16251
= 15983 4448
spec 10996 17 10997
spec 16253 1 16254
subst 16247 11549 16197 16252 16255
= 16189 13
refl 169
law 16258
subst 16257 168 4387 4435 16259
subst 16196 11548 16197 16256 16260
subst 16196 16197 16198 16245 16261
subst 16190 25 5 16195 16262
mp 170 16188 16263
intro 16264
mp 13446 1656 16265
intro 16266
gen 16267
mp 107 1656 16268
intro 16269
dne 16270
intro 16271
gen 16272
gen 16273
mp 176 16187 16274
intro 16275
spec 130 1 1656
+ 113 5
= 16278 18
= 4470 113
= 4469 112
imp 16280 16281
= 7156 8
= 7155 5
imp 16283 16284
all 16285
spec 40 113 1656
spec 16286 17 16287
spec 16282 5 16288
+ 4469 17
= 16290 1
+ 1 16203
+ 133 5
= 1 16293
= 16293 1
+ 4382 5
= 16296 1
+ 5 4416
spec 32 112 9268
+ 17 4469
= 16300 25
refl 9250
law 16302
subst 16301 113 4416 15967 16303
+ 4382 1
+ 17 128
= 16305 16306
spec 8910 112 8911
spec 16307 1 16308
subst 16297 9250 16298 16304 16309
subst 16297 16298 16292 16299 16310
= 16293 13
spec 9398 5 9399
refl 159
law 16314
subst 16312 135 16203 16313 16315
subst 16295 16214 16292 16311 16316
subst 16294 159 16292 16317 16315
+ 4416 5
+ 5 127
+ 16320 17
= 16321 1
+ 1 135
+ 5 133
= 16324 8
refl 16323
law 16326
subst 16325 135 16203 16313 16327
+ 16320 1
= 16329 4451
spec 22 112 8952
spec 16330 5 16331
subst 16322 16323 16292 16328 16332
= 16290 42
refl 16278
law 16335
subst 16334 113 4416 15967 16336
subst 16291 16319 16292 16333 16337
subst 16291 16292 159 16318 16338
subst 16291 159 18 1656 16339
mp 16279 16289 16340
mp 114 16277 16341
intro 16342
mp 132 1656 16343
intro 16344
gen 16345
mp 162 1656 16346
intro 16347
dne 16348
intro 16349
gen 16350
gen 16351
gen 16352
mp 167 16276 16353
intro 16354
= 13834 146
imp 16356 89
all 16357
imp 16358 89
= 13846 1403
imp 16360 89
all 16361
imp 16362 89
+ 355 3512
+ 1403 16364
= 16365 146
spec 16361 16364 1656
+ 6082 64
+ 4229 16368
= 16369 798
= 1 8798
refl 1037
law 16372
subst 16371 1037 127 1656 16373
subst 8338 127 1037 16374 8340
* 8798 5
+ 6082 16376
+ 4229 16377
* 8798 1
= 16378 16379
= 1 4469
refl 113
law 16382
subst 16381 113 17 1656 16383
subst 4912 17 113 16384 4920
= 16378 1
+ 355 1219
+ 2633 16387
+ 64 16388
* 1037 113
* 8798 4469
= 1 16391
= 16391 1
+ 5 252
* 16394 4416
+ 17 395
* 16396 16320
= 16397 1
+ 64 355
+ 2633 1219
+ 16399 16400
+ 1307 6082
+ 691 5990
+ 16402 16403
= 16404 1
+ 355 16400
+ 64 16406
+ 6082 16403
+ 1307 16408
= 16409 9663
+ 6082 2609
+ 691 10981
= 16411 16412
spec 12012 2633 12013
spec 16413 1219 16414
refl 16407
law 16416
subst 16410 16406 16388 16415 16417
+ 16402 1
+ 1307 10981
= 16419 16420
spec 9773 355 9774
spec 16421 16400 16422
subst 16405 16407 16389 16418 16423
* 5 4416
* 252 4416
+ 16425 16426
* 17 16320
* 395 16320
+ 16428 16429
= 16430 1
+ 16399 16426
+ 16402 16429
= 16433 16419
= 16429 1
+ 3517 1403
+ 9475 4229
= 16437 1
+ 2633 1403
+ 691 4229
= 16440 2609
spec 9482 112 9483
refl 16439
law 16443
subst 16441 1403 1219 16442 16444
+ 1 4229
= 16437 16446
refl 16436
law 16448
subst 16447 3517 2633 9484 16449
subst 16438 16439 16400 16445 16450
* 395 8
+ 9475 9481
= 16452 16453
* 309 8
* 309 5
+ 16456 12156
= 16455 16457
all 16458
spec 74 252 1656
spec 16459 1 16460
spec 16454 112 16461
subst 16435 16436 16400 16451 16462
refl 16432
law 16464
subst 16434 16426 16400 16463 16465
+ 1 16429
= 16430 16467
= 16428 1
+ 59 355
+ 69 6082
= 16471 11849
refl 16470
law 16473
subst 16472 59 64 11041 16474
spec 9021 1 9022
spec 72 112 16476
subst 16469 16470 16399 16475 16477
refl 16427
law 16479
subst 16468 16425 16399 16478 16480
subst 16431 16432 16401 16466 16481
* 16396 1
+ 70 9481
= 16483 16484
* 135 1
+ 882 59
= 16486 16487
all 16488
spec 80 5 1656
spec 16489 252 16490
spec 16485 4416 16491
subst 16398 16427 16401 16482 16492
subst 16398 16401 16389 16424 16493
* 16394 113
* 16396 4469
= 16496 16483
refl 16495
law 16498
subst 16497 113 4416 15967 16499
* 1 4469
= 16391 16501
spec 9113 5 9114
refl 16390
law 16504
subst 16502 1037 16394 16503 16505
subst 16393 16495 16395 16500 16506
subst 16393 16395 16389 16494 16507
subst 16392 16390 16389 16508 16505
+ 2633 355
+ 64 16510
+ 1219 16511
+ 691 6082
+ 1307 16513
+ 5990 16514
= 16515 1
+ 1219 16510
+ 64 16517
+ 5990 16513
+ 1307 16519
= 16520 9663
= 16519 1
+ 1219 355
+ 2633 16523
+ 5990 6082
+ 691 16525
= 16526 2609
+ 5990 1
+ 1 5990
= 16528 16529
spec 15 1219 1656
spec 16530 355 16531
refl 16524
law 16533
subst 16527 16523 16387 16532 16534
+ 5990 2609
+ 691 16528
= 16536 16537
+ 6017 8
+ 6017 1
+ 5 16540
= 16539 16541
all 16542
spec 34 1219 1656
spec 16543 2633 16544
spec 16538 355 16545
subst 16522 16524 16388 16535 16546
refl 16518
law 16548
subst 16521 16517 16388 16547 16549
+ 5990 9663
+ 1307 16528
= 16551 16552
spec 16543 64 16544
spec 16553 16510 16554
subst 16516 16518 16389 16550 16555
* 1037 1
+ 355 16557
+ 1219 16558
+ 5990 16377
= 16560 16528
= 16377 1
+ 64 2633
+ 355 16563
+ 1307 691
+ 6082 16565
= 16566 1
+ 355 2633
+ 64 16568
+ 6082 691
+ 1307 16570
= 16571 9663
spec 11850 2633 11851
refl 16569
law 16574
subst 16572 16568 16510 16573 16575
+ 6082 9663
= 16577 16420
spec 12012 64 12013
spec 16578 2633 16579
subst 16567 16569 16511 16576 16580
= 16377 10981
= 16376 1
* 16394 1
* 16396 5
= 16585 1
+ 59 3517
+ 69 9475
= 16588 1
+ 64 3517
+ 1307 9475
= 16591 9663
refl 16590
law 16593
subst 16592 3517 2633 9484 16594
= 16588 9488
refl 16587
law 16597
subst 16596 59 64 11041 16598
subst 16589 16590 16563 16595 16599
spec 16485 1 16491
subst 16586 16587 16563 16600 16601
= 16376 64
refl 16557
law 16604
subst 16603 1037 16394 16503 16605
subst 16583 16584 16563 16602 16606
refl 16558
law 16608
subst 16582 16557 16563 16607 16609
subst 16562 16564 16511 16581 16610
refl 16559
law 16612
subst 16561 16558 16511 16611 16613
+ 1 16377
= 16378 16615
+ 1403 16558
refl 16617
law 16618
subst 16616 1403 1219 16442 16619
subst 16386 16559 16512 16614 16620
subst 16386 16512 16389 16556 16621
subst 16386 16389 16390 16509 16622
subst 16380 113 17 16385 16623
subst 16370 1037 127 16375 16624
mp 16366 16367 16625
intro 16626
mp 16363 1656 16627
intro 16628
gen 16629
mp 116 1656 16630
intro 16631
dne 16632
mp 16359 1656 16633
intro 16634
gen 16635
mp 131 1656 16636
intro 16637
dne 16638
intro 16639
intro 16640
gen 16641
gen 16642
gen 16643
gen 16644
mp 158 16355 16645
intro 16646
+ 4379 1
= 16648 133
imp 16649 89
all 16650
imp 16651 89
+ 1406 1
= 16653 4379
imp 16654 89
all 16655
imp 16656 89
+ 4379 8
= 16658 133
spec 16655 8 1656
+ 1406 18
= 16661 4416
+ 8798 1
= 16661 16663
= 16661 1
+ 5 4442
+ 1 16666
+ 1037 113
+ 8798 4469
= 1 16669
= 16669 1
+ 16394 4416
+ 16396 16320
= 16673 1
+ 1 4442
+ 5 16675
spec 32 4442 9268
+ 252 4416
+ 5 16678
+ 395 16320
+ 17 16680
= 16681 25
= 16680 1
+ 1 4379
+ 5 1406
= 16685 8
spec 9113 112 9114
refl 16684
law 16688
subst 16686 4379 4442 16687 16689
+ 309 8
+ 5 1843
= 16691 16692
all 16693
spec 34 252 1656
spec 16694 1 16695
spec 4407 112 16696
subst 16683 16684 16675 16690 16697
refl 16679
law 16699
subst 16682 16678 16675 16698 16700
+ 16396 1
+ 17 1696
= 16702 16703
spec 8910 252 8911
spec 16704 4416 16705
subst 16674 16679 16676 16701 16706
subst 16674 16676 16667 16677 16707
+ 16394 113
+ 16396 4469
= 16710 16702
refl 16709
law 16712
subst 16711 113 4416 15967 16713
+ 1 4469
= 16669 16715
refl 16668
law 16717
subst 16716 1037 16394 16503 16718
subst 16671 16709 16672 16714 16719
subst 16671 16672 16667 16708 16720
subst 16670 16668 16667 16721 16718
+ 4442 13
+ 127 395
+ 16724 8962
= 16725 1
+ 1 16394
+ 112 16727
+ 5 16396
+ 127 16729
= 16730 1
+ 112 16394
+ 1 16732
+ 127 16396
+ 5 16734
= 16735 8
+ 127 25
= 16737 16306
spec 9410 5 9411
spec 16738 252 16739
refl 16733
law 16741
subst 16736 16732 16666 16740 16742
spec 4452 16394 9418
subst 16731 16733 16667 16743 16744
+ 252 13
+ 112 16746
+ 395 8962
+ 127 16748
= 16749 128
= 16748 1
+ 1 1037
+ 5 8798
= 16753 8
refl 16752
law 16755
subst 16754 1037 16394 16503 16756
spec 4407 5 16696
subst 16751 16752 16727 16757 16758
refl 16747
law 16760
subst 16750 16746 16727 16759 16761
+ 16724 1
+ 127 1696
= 16763 16764
+ 1037 1
= 16766 9407
all 16767
spec 23 112 1656
spec 16768 252 16769
spec 16765 13 16770
subst 16726 16747 16728 16762 16771
subst 16726 16728 16667 16745 16772
+ 4442 8
+ 16724 18
= 16775 16763
refl 16774
law 16777
subst 16776 8 13 9210 16778
+ 1 18
= 16661 16780
refl 16658
law 16782
subst 16781 4379 4442 16687 16783
subst 16665 16774 16723 16779 16784
subst 16665 16723 16667 16773 16785
subst 16665 16667 16668 16722 16786
subst 16664 113 17 16385 16787
subst 16662 1037 127 16375 16788
mp 16659 16660 16789
intro 16790
mp 16657 1656 16791
intro 16792
gen 16793
mp 116 1656 16794
intro 16795
dne 16796
mp 16652 1656 16797
intro 16798
gen 16799
mp 131 1656 16800
intro 16801
dne 16802
intro 16803
intro 16804
gen 16805
gen 16806
gen 16807
gen 16808
mp 145 16647 16809
intro 16810
= 4450 17
spec 2232 8 1656
+ 252 18
= 16814 1
= 16814 13
= 1 7155
subst 16817 4469 112 1656 7285
refl 112
law 16819
subst 10783 112 4469 16818 16820
+ 1 16320
+ 7155 5
= 1 16823
= 16823 1
+ 7449 5
= 16826 1
+ 5 8956
spec 32 127 9268
+ 17 1037
= 16830 25
spec 4396 1 4397
refl 4451
law 16833
subst 16831 128 8956 16832 16834
+ 7449 1
+ 17 1501
= 16836 16837
spec 8910 127 8911
spec 16838 1 16839
subst 16827 4451 16828 16835 16840
subst 16827 16828 16822 16829 16841
= 16823 13
spec 4396 5 4397
refl 4470
law 16845
subst 16843 4469 16320 16844 16846
subst 16825 16329 16822 16842 16847
subst 16824 4470 16822 16848 16846
+ 127 13
+ 252 8962
= 16851 1
+ 5 7155
= 16853 8
refl 16715
law 16855
subst 16854 4469 16320 16844 16856
spec 4408 1 4409
spec 9409 5 16858
subst 16852 16715 16822 16857 16859
= 16814 1501
refl 4450
law 16862
subst 16861 8 13 9210 16863
subst 16815 16850 16822 16860 16864
subst 16815 16822 4470 16849 16865
subst 16816 4469 112 16821 16866
subst 16815 113 17 16385 16867
mp 16812 16813 16868
intro 16869
mp 2234 1656 16870
intro 16871
gen 16872
mp 116 1656 16873
intro 16874
dne 16875
mp 2174 1656 16876
intro 16877
gen 16878
mp 116 1656 16879
intro 16880
dne 16881
intro 16882
intro 16883
gen 16884
gen 16885
gen 16886
mp 126 16811 16887
intro 16888
= 11560 1
spec 106 0 1656
= 4130 1
subst 16892 5 1 1656 11564
mp 16890 16891 16893
intro 16894
intro 16895
gen 16896
gen 16897
mp 111 16889 16898
intro 16899
= 11585 193
spec 100 51 1656
= 1 6
subst 16903 193 304 11604 16118
subst 11589 304 193 16904 11587
mp 16901 16902 16905
intro 16906
gen 16907
mp 103 16900 16908
intro 16909
spec 95 1 1656
spec 3 1 1656
mp 3 16911 16912
intro 16913
gen 16914
mp 98 16910 16915
intro 16916
= 11590 1
spec 90 0 1656
mp 16918 16919 11594
intro 16920
gen 16921
mp 93 16917 16922
intro 16923
* 69 193
* 5 193
* 17 16926
= 16925 16927
imp 84 16928
all 16929
* 59 0
* 1 0
* 5 16932
= 16931 16933
ind 84
* 69 0
= 16936 1
* 5 0
= 5156 70
= 1 16938
mul0 1
law 16941
refl 16932
law 16943
subst 16940 16932 0 16942 16944
refl 16938
law 16946
subst 16939 0 16932 16945 16947
= 1 5156
mul0 5
law 16950
subst 16949 16938 0 16951 16947
subst 2104 16938 16933 16948 16952
mul0 59
law 16954
subst 16937 0 16933 16953 16955
mp 16934 16935 16956
* 934 6
= 16958 1
+ 82 69
* 934 5
+ 16961 934
= 16962 1
+ 83 69
+ 12264 934
= 16965 1
+ 59 5
* 17 16967
+ 69 17
* 112 16969
= 16970 882
* 17 6
= 1 16972
mulS 5 1
law 16974
refl 16926
law 16976
subst 16973 16926 16967 16975 16977
refl 16968
law 16979
subst 16971 16967 16926 16978 16980
= 1 16970
+ 69 1
* 112 16983
+ 12264 882
= 16984 16985
spec 9839 59 9840
spec 16986 5 16987
subst 16982 16968 16964 16988 16980
subst 16966 16968 16927 16981 16989
= 16962 11346
refl 16960
law 16992
subst 16991 82 83 1656 16993
subst 16963 16964 16927 16990 16994
mulS 69 1
law 16996
subst 16959 16960 16927 16995 16997
intro 16998
gen 16999
mp 16930 16957 17000
gen 17001
gen 17002
mp 87 16924 17003
intro 17004
+ 112 17
* 17006 5
= 17007 1
* 1 18
* 5 17006
= 17010 1
+ 5032 64
+ 355 1307
= 17013 1
+ 70 64
+ 148 1307
= 17016 5109
spec 66 1 1656
spec 65 5 17018
refl 17015
law 17020
subst 17017 64 59 17019 17021
+ 1 1307
= 17013 17023
spec 65 17 17018
refl 17012
law 17026
subst 17024 5032 70 17025 17027
subst 17014 17015 77 17022 17028
* 5 113
+ 355 59
= 17030 17031
spec 73 17 9057
spec 17032 5 17033
subst 17011 17012 77 17029 17034
* 17006 1
* 1 17006
= 17036 17037
spec 66 18 1656
spec 17038 1 17039
subst 17008 17009 77 17035 17040
gen 17041
gen 17042
gen 17043
mp 81 17005 17044
intro 17045
* 17 16142
* 17 193
+ 69 17048
= 17047 17049
imp 72 17050
all 17051
* 5 11590
+ 59 16938
= 17053 17054
ind 72
* 17 11560
= 17057 1
= 69 1
+ 59 0
+ 69 0
= 17061 16983
refl 17060
law 17063
subst 17062 0 16938 16952 17064
= 1 17061
add0 59
law 17067
subst 17066 17060 59 17068 17064
subst 17059 17060 17054 17065 17069
= 17057 70
refl 17053
law 17072
subst 17071 11590 1 11594 17073
subst 17058 59 17054 17070 17074
mp 17055 17056 17075
* 112 16155
= 17077 1
* 17 9
s 18
* 112 17080
= 17081 1
+ 68 17
* 112 18
+ 17084 112
= 17085 1
+ 71 17
+ 934 148
+ 17088 112
= 17089 1
+ 70 17
+ 69 17091
+ 148 112
+ 934 17093
+ 934 1
= 17094 17095
* 112 6
= 1 17097
mulS 17 1
law 17099
refl 17048
law 17101
subst 17098 17048 17091 17100 17102
refl 17092
law 17104
subst 17096 17091 17048 17103 17105
+ 17088 1
+ 934 5109
= 17107 17108
+ 4019 5
+ 17110 1
+ 4019 8
= 17111 17112
all 17113
spec 23 69 1656
spec 17114 70 17115
spec 17109 17 17116
subst 17090 17092 17049 17106 17117
= 17085 4416
refl 17083
law 17120
subst 17119 68 71 1656 17121
subst 17086 17087 17049 17118 17122
mulS 17 8
law 17124
subst 17082 17083 17049 17123 17125
= 17077 882
addS 5 1
law 17128
refl 17047
law 17130
subst 17127 16142 9 17129 17131
subst 17078 17079 17049 17126 17132
intro 17133
gen 17134
mp 17052 17076 17135
gen 17136
gen 17137
mp 75 17046 17138
intro 17139
= 16926 14489
imp 65 17141
all 17142
= 16932 48
ind 65
= 16938 1
* 0 5
= 1 17147
spec 49 1 1656
refl 48
law 17150
subst 17148 48 0 17149 17151
subst 17146 0 48 17152 16942
mp 17144 17145 17153
= 16972 1
= 16969 1
+ 64 5
* 6 17
= 1 17158
spec 62 1 1656
spec 61 5 17160
refl 14489
law 17162
subst 17159 14489 17157 17161 17163
= 16969 42
refl 16967
law 17166
subst 17165 59 64 1656 17167
subst 17156 17157 14489 17164 17168
subst 17155 16967 14489 17169 16975
intro 17170
gen 17171
mp 17143 17154 17172
gen 17173
mp 67 17140 17174
intro 17175
* 6 193
+ 16926 193
= 17177 17178
imp 61 17179
all 17180
+ 16932 0
= 14630 17182
ind 61
= 14634 1
+ 16938 0
= 1 17186
add0 16932
law 17188
refl 17182
law 17190
subst 17187 17182 16932 17189 17191
subst 2104 16932 17182 17192 16945
subst 17185 0 17182 17193 14638
mp 17183 17184 17194
* 168 6
= 17196 1
+ 11814 168
= 17198 1
+ 60 6
+ 69 5
+ 17201 168
= 17202 1
+ 60 5
s 17204
+ 17201 17
s 17206
= 17207 1
+ 16967 1
s 17209
+ 16969 5
s 17211
= 17212 1
+ 16967 193
+ 16969 6
= 17215 16144
refl 17214
law 17217
subst 17216 16967 16926 16978 17218
= 1 17215
addS 16967 1
law 17221
subst 17220 17214 17210 17222 17218
subst 17213 17214 17178 17219 17223
= 17207 193
+ 17201 1
+ 16983 5
= 17226 17227
+ 1020 1
+ 17095 5
= 17229 17230
all 17231
spec 29 59 1656
spec 17232 1 17233
spec 17228 5 17234
refl 17205
law 17236
subst 17225 17204 17209 17235 17237
subst 17208 17210 17178 17224 17238
addS 60 5
law 17240
subst 17203 17205 17178 17239 17241
= 17198 16147
subst 17243 58 60 1656 14758
subst 17199 17200 17178 17242 17244
mulS 6 1
law 17246
subst 17197 14756 17178 17245 17247
intro 17248
gen 17249
mp 17181 17195 17250
gen 17251
mp 63 17176 17252
intro 17253
* 51 193
= 17255 193
imp 56 17256
all 17257
* 51 0
= 17259 0
ind 56
mul0 51
law 17262
mp 17260 17261 17263
* 51 6
= 17265 1
+ 55 51
+ 218 51
= 17268 1
+ 55 0
s 17270
+ 218 0
s 17272
= 17273 1
subst 13604 55 1 1656 13606
= 17273 193
add0 55
law 17277
refl 17271
law 17279
subst 17276 17270 55 17278 17280
subst 17274 13597 193 17275 17281
addS 55 0
law 17283
subst 17269 17271 193 17282 17284
mulS 51 1
law 17286
subst 17266 17267 193 17285 17287
intro 17288
gen 17289
mp 17258 17264 17290
mp 57 17254 17291
intro 17292
= 9004 1
+ 16932 1
+ 16938 5
= 17296 1
= 17296 13
refl 17295
law 17299
subst 17298 16932 0 16942 17300
subst 17297 2 1 16912 17301
mulS 1 0
law 17303
subst 17294 17295 1 17302 17304
gen 17305
mp 54 17293 17306
intro 17307
* 0 193
= 17309 0
imp 49 17310
all 17311
* 0 0
= 17313 0
ind 49
mul0 0
law 17316
mp 17314 17315 17317
* 0 6
= 17319 1
+ 48 0
+ 17147 0
= 17322 1
add0 48
law 17324
subst 17323 48 0 1656 17325
mulS 0 1
law 17327
subst 17320 17321 0 17326 17328
intro 17329
gen 17330
mp 17312 17318 17331
mp 50 17308 17332
intro 17333
= 113 25
imp 17335 4908
= 128 8
= 127 5
imp 17337 17338
all 17339
spec 40 17 1656
spec 17340 5 17341
spec 17336 1 17342
= 135 1
= 16203 1
spec 14 5 11586
subst 17345 13 8 17346 1656
subst 17344 42 8 17347 16239
mp 36 17343 17348
intro 17349
gen 17350
gen 17351
gen 17352
mp 47 17334 17353
intro 17354
+ 17 193
= 17356 16142
imp 17357 37
imp 38 17358
all 17359
= 11560 11590
imp 17361 104
ind 38
subst 16892 11590 1 11594 1656
subst 4753 11560 1 17364 16160
intro 17365
mp 17362 17363 17366
= 16198 9
inj 25 8
law 17369
+ 112 6
= 17371 1
subst 17372 16142 9 17129 1656
= 1 17371
addS 17 1
law 17375
refl 17356
law 17377
subst 17374 17356 16198 17376 17378
subst 16201 17356 9 17373 17379
mp 17368 17370 17380
mp 36 1656 17381
intro 17382
intro 17383
gen 17384
mp 17360 17367 17385
gen 17386
gen 17387
mp 41 17355 17388
intro 17389
+ 112 18
= 17391 1
+ 17006 5
= 17393 1
+ 8962 1
+ 17 112
+ 17396 1
= 17397 9690
spec 8910 17 8911
spec 17398 1 17399
= 17393 13
spec 4417 5 4418
refl 19
law 17403
subst 17401 18 8962 17402 17404
subst 17394 17395 31 17400 17405
= 1 17393
+ 17006 1
= 17408 9689
spec 4472 5 4473
spec 17409 1 17410
subst 17407 19 20 17411 17404
subst 17392 19 31 17406 17412
gen 17413
gen 17414
gen 17415
mp 35 17390 17416
intro 17417
+ 17 13
+ 135 17
= 1 17420
spec 4472 1 4473
spec 8909 5 17422
refl 26
law 17424
subst 17421 26 17419 17423 17425
= 17391 113
refl 20
law 17428
subst 17427 8 13 9210 17429
subst 17392 17419 26 17426 17430
subst 17394 20 26 17431 17411
gen 17432
gen 17433
gen 17434
mp 30 17418 17435
intro 17436
+ 18 193
+ 17 16142
= 17438 17439
imp 21 17440
all 17441
+ 8 0
+ 5 11590
= 17443 17444
ind 21
+ 18 0
= 17447 1
= 18 25
= 1 11560
refl 11590
law 17451
subst 17450 11590 1 11594 17452
refl 8
law 17454
subst 17449 1 11590 17453 17455
add0 8
law 17457
subst 17448 8 17444 17456 17458
mp 17445 17446 17459
+ 17006 6
= 17461 1
s 19
s 17393
= 17464 1
s 20
s 17391
= 17467 1
+ 17 9
+ 112 17080
= 17470 113
= 1 16155
subst 17472 16142 9 17129 16171
refl 17469
law 17474
subst 17471 9 16142 17473 17475
= 1 17470
addS 17 8
law 17478
subst 17477 17469 17466 17479 17475
subst 17468 17469 17439 17476 17480
= 17464 193
refl 17463
law 17483
subst 17482 19 20 1656 17484
subst 17465 17466 17439 17481 17485
addS 18 1
law 17487
subst 17462 17463 17439 17486 17488
intro 17489
gen 17490
mp 17442 17460 17491
gen 17492
gen 17493
mp 24 17437 17494
intro 17495
= 16142 11532
imp 14 17497
all 17498
= 11590 2
ind 14
+ 0 5
= 1 17502
refl 2
law 17504
subst 17503 2 1 16912 17505
subst 16890 1 2 17506 11594
mp 17500 17501 17507
= 17080 1
s 13
= 1 11535
spec 11 1 1656
spec 10 5 17512
subst 17511 11532 17510 17513 11606
= 17080 193
refl 9
law 17516
subst 17515 8 13 1656 17517
subst 17509 17510 11532 17514 17518
subst 16156 9 11532 17519 17129
intro 17520
gen 17521
mp 17499 17508 17522
gen 17523
mp 16 17496 17524
intro 17525
+ 6 193
s 16142
= 17527 17528
imp 10 17529
all 17530
+ 193 0
= 17532 11591
ind 10
+ 6 0
= 17535 1
subst 16096 1 11590 17453 16118
add0 193
law 17538
subst 17536 193 11591 17537 17539
mp 17533 17534 17540
+ 168 6
= 17542 1
s 7
s 11538
= 17545 1
s 9
s 17080
= 17548 193
refl 17547
law 17550
subst 17549 9 16142 17473 17551
= 17545 193
refl 17544
law 17554
subst 17553 7 9 1656 17555
subst 17546 17547 17528 17552 17556
addS 6 1
law 17558
subst 17543 17544 17528 17557 17559
intro 17560
gen 17561
mp 17531 17541 17562
gen 17563
mp 12 17526 17564
intro 17565
+ 0 193
= 17567 193
imp 3 17568
all 17569
+ 0 0
= 17571 0
ind 3
add0 0
law 17574
mp 17572 17573 17575
+ 0 6
= 17577 1
s 2
s 17502
= 17580 193
refl 17579
law 17582
subst 17581 2 1 1656 17583
addS 0 1
law 17585
subst 17578 17579 193 17584 17586
intro 17587
gen 17588
mp 17570 17576 17589
mp 4 17566 17590"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 10 result9
    (link Peanis.Theory.pa target part9.rest 6 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((n2 = 0) → False) → ((((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False)))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False))) → (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False)))) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∀ n1 : Nat, (∀ n2 : Nat, (((n2 = 0) → False) → (((∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n2)) ∧ (∃ n5 : Nat, (((Nat.succ n2) + n5) = (n4 * n0)))))))))) → (∃ n4 : Nat, ((n1 + n4) = n3)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 + n4) = n2))))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 + n4) = n2)))) → (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n2)) ∧ (∃ n5 : Nat, (((Nat.succ n2) + n5) = (n4 * n0)))))))))) → (∃ n4 : Nat, ((n1 + n4) = n3))))))))))) :=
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
