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
v n2
+ 3 4
= 2 5
bot
imp 6 7
all 8
imp 9 7
= 2 3
imp 11 7
all 12
imp 13 7
imp 14 7
z
= 4 16
v n4
= 0 18
imp 17 19
s 16
+ 21 1
= 22 3
imp 23 7
all 24
imp 25 7
s 4
+ 27 1
= 28 3
imp 29 7
all 30
imp 31 7
* 3 1
+ 33 4
v n5
= 34 35
imp 36 7
all 37
imp 38 7
imp 39 7
imp 32 40
imp 41 7
imp 26 42
imp 43 7
imp 20 44
imp 45 7
= 1 3
imp 17 47
s 0
+ 49 1
= 50 3
imp 51 7
all 52
imp 53 7
+ 33 0
= 55 18
imp 56 7
all 57
imp 58 7
imp 59 7
imp 54 60
imp 61 7
imp 26 62
imp 63 7
imp 48 64
imp 65 7
+ 3 1
+ 4 0
= 67 68
imp 69 7
all 70
imp 71 7
imp 66 72
imp 46 73
all 74
all 75
imp 15 76
imp 10 77
all 78
all 79
all 80"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 56 0
bot
imp 79 80
all 81
imp 82 80
all 83
= 8 5
imp 85 80
all 86
imp 87 80
all 88
= 2 5
imp 90 80
all 91
imp 92 80
all 93
= 8 6
imp 95 80
all 96
imp 97 80
all 98
= 5 1
= 25 5
imp 101 80
all 102
imp 103 80
imp 100 104
all 105
all 106
v n3
+ 108 1
= 109 17
imp 110 80
all 111
imp 112 80
= 109 5
imp 114 80
all 115
imp 116 80
imp 104 117
imp 113 118
all 119
all 120
all 121
v n4
+ 123 1
= 124 108
imp 125 80
all 126
imp 127 80
+ 123 17
+ 129 1
+ 108 5
= 130 131
imp 132 80
all 133
imp 134 80
imp 104 135
imp 128 136
all 137
all 138
all 139
all 140
* 123 17
+ 142 1
* 108 5
= 143 144
imp 145 80
all 146
imp 147 80
imp 104 148
imp 128 149
all 150
all 151
all 152
all 153
+ 131 1
= 155 18
imp 156 80
all 157
imp 158 80
imp 159 113
all 160
all 161
all 162
s 17
+ 164 1
= 165 6
imp 166 80
all 167
imp 168 80
imp 104 169
all 170
all 171
= 7 5
imp 173 80
all 174
imp 175 80
imp 176 80
all 177
= 165 5
imp 179 80
all 180
imp 181 80
imp 100 80
imp 182 183
all 184
all 185
= 1 0
imp 187 80
s 1
= 5 189
imp 190 80
all 191
imp 192 80
imp 188 193
all 194
imp 104 80
= 8 17
imp 197 80
all 198
imp 199 80
imp 196 200
all 201
all 202
imp 183 182
imp 104 204
all 205
all 206
imp 200 100
imp 104 208
all 209
all 210
= 7 17
imp 212 80
all 213
imp 214 80
imp 196 215
all 216
all 217
imp 182 80
imp 219 200
all 220
all 221
+ 51 1
= 223 5
imp 224 80
all 225
imp 226 80
imp 227 193
all 228
= 223 6
imp 230 80
all 231
imp 232 80
all 233
s 108
= 7 235
imp 236 80
all 237
imp 238 80
* 235 1
+ 240 5
= 241 17
imp 242 80
all 243
imp 244 80
imp 245 80
imp 239 246
imp 247 80
imp 248 80
all 249
imp 250 80
all 251
all 252
= 7 108
imp 254 80
all 255
imp 256 80
+ 66 1
= 258 108
imp 259 80
imp 257 260
imp 261 80
imp 262 80
all 263
imp 264 80
imp 265 80
all 266
imp 267 80
imp 227 268
all 269
all 270
= 17 0
= 5 0
imp 272 273
= 223 108
imp 275 80
all 276
imp 277 80
= 7 123
imp 279 80
all 280
imp 281 80
* 108 17
+ 283 1
= 284 123
imp 285 80
imp 282 286
imp 287 80
imp 288 80
all 289
imp 290 80
imp 278 291
imp 292 80
imp 274 293
imp 294 80
imp 262 295
all 296
all 297
all 298
all 299
imp 273 187
= 223 17
imp 302 80
all 303
imp 304 80
imp 305 265
imp 306 80
imp 301 307
imp 308 80
imp 309 80
all 310
imp 311 80
all 312
all 313
= 1 108
imp 272 315
* 108 1
+ 317 5
= 318 123
imp 319 80
all 320
imp 321 80
imp 322 80
imp 257 323
imp 324 80
imp 278 325
imp 326 80
imp 316 327
imp 328 80
imp 262 329
all 330
all 331
all 332
all 333
= 1 17
imp 273 335
+ 67 5
= 337 108
imp 338 80
all 339
imp 340 80
imp 341 80
imp 215 342
imp 343 80
imp 305 344
imp 345 80
imp 336 346
imp 347 80
imp 348 80
all 349
imp 350 80
all 351
all 352
= 8 0
imp 354 80
all 355
imp 356 80
imp 357 187
all 358
= 317 17
imp 360 80
all 361
imp 362 80
= 317 18
imp 364 80
all 365
imp 366 80
= 317 5
imp 368 80
all 369
imp 370 80
imp 367 371
imp 363 372
all 373
all 374
all 375
imp 367 363
imp 371 377
all 378
all 379
all 380
+ 17 144
+ 0 317
= 382 383
imp 384 80
all 385
imp 386 80
imp 387 80
all 388
imp 389 80
= 67 5
imp 391 80
all 392
imp 393 80
imp 390 394
all 395
all 396
* 123 5
+ 108 398
* 123 1
+ 17 400
= 399 401
imp 402 80
all 403
imp 404 80
imp 405 80
all 406
imp 407 80
+ 17 398
+ 108 400
= 409 410
imp 411 80
all 412
imp 413 80
imp 414 80
all 415
imp 416 80
imp 408 417
all 418
all 419
all 420
s 123
+ 422 1
v n5
s 424
= 423 425
imp 426 80
all 427
imp 428 80
* 422 5
+ 430 108
= 431 424
* 422 1
+ 433 17
= 434 424
imp 435 200
imp 432 436
imp 429 437
all 438
all 439
all 440
all 441
all 442
all 443
+ 235 1
= 445 424
imp 446 80
all 447
imp 448 80
* 123 108
+ 450 17
= 451 424
imp 452 80
imp 449 453
imp 454 80
= 7 424
imp 456 80
all 457
imp 458 80
+ 398 1
= 460 424
imp 461 80
imp 459 462
imp 463 80
= 108 5
= 17 1
imp 466 80
imp 465 467
imp 468 80
imp 464 469
imp 455 470
all 471
all 472
all 473
all 474
all 475
all 476
imp 329 262
imp 295 478
imp 278 479
all 480
all 481
all 482
all 483
imp 329 259
imp 295 485
all 486
all 487
all 488
all 489
+ 123 317
= 382 491
imp 492 80
all 493
imp 494 80
imp 495 80
all 496
imp 497 80
imp 348 498
all 499
all 500
all 501
= 25 66
imp 503 80
all 504
imp 505 80
imp 227 506
all 507
all 508
imp 188 104
imp 394 510
all 511
all 512
+ 17 123
* 424 5
+ 514 515
+ 17 108
* 424 1
+ 517 518
= 516 519
imp 520 80
all 521
imp 522 80
imp 523 80
all 524
imp 525 80
+ 123 515
+ 108 518
= 527 528
imp 529 80
all 530
imp 531 80
imp 532 80
all 533
imp 534 80
imp 526 535
all 536
all 537
all 538
all 539
imp 535 526
all 541
all 542
all 543
all 544
imp 394 390
all 546
all 547
+ 108 17
+ 549 400
= 399 550
imp 551 80
all 552
imp 553 80
imp 554 80
all 555
imp 556 80
imp 557 371
imp 371 557
imp 559 80
imp 558 560
imp 561 80
all 562
all 563
all 564
+ 517 1
= 566 5
imp 567 80
all 568
imp 569 80
imp 182 570
imp 408 571
all 572
all 573
all 574
+ 5 108
= 165 576
imp 577 80
all 578
imp 579 80
imp 580 104
imp 408 581
all 582
all 583
all 584
= 165 108
imp 586 80
all 587
imp 588 80
imp 257 100
imp 589 590
imp 408 591
all 592
all 593
all 594
+ 108 515
+ 17 518
= 596 597
imp 598 80
all 599
imp 600 80
imp 601 80
all 602
imp 603 80
= 527 597
imp 605 80
all 606
imp 607 80
imp 608 80
all 609
imp 610 80
imp 604 611
imp 535 612
all 613
all 614
all 615
all 616
+ 17 317
= 382 618
imp 619 80
all 620
imp 621 80
imp 622 80
all 623
imp 624 80
all 625
all 626
* 0 5
+ 108 628
+ 17 48
= 629 630
imp 631 80
all 632
imp 633 80
imp 634 80
all 635
imp 636 80
imp 637 100
imp 100 637
imp 639 80
imp 638 640
imp 641 80
all 642
all 643
= 123 0
= 5 108
imp 645 646
= 223 424
imp 648 80
all 649
imp 650 80
= 165 424
imp 652 80
all 653
imp 654 80
+ 518 17
= 656 123
imp 657 80
all 658
imp 659 80
imp 660 80
imp 655 661
imp 662 80
imp 651 663
imp 664 80
imp 647 665
imp 666 80
imp 645 335
+ 518 5
= 669 108
imp 670 80
all 671
imp 672 80
imp 673 80
imp 459 674
imp 675 80
imp 651 676
imp 677 80
imp 668 678
imp 679 80
v n6
* 681 5
+ 424 682
* 681 1
+ 123 684
= 683 685
imp 686 80
all 687
imp 688 80
imp 689 80
all 690
imp 691 80
imp 692 100
imp 100 692
imp 694 80
imp 693 695
imp 696 80
imp 680 697
imp 667 698
all 699
all 700
all 701
all 702
all 703
imp 272 646
+ 317 17
= 706 123
imp 707 80
all 708
imp 709 80
imp 710 80
imp 589 711
imp 712 80
imp 278 713
imp 714 80
imp 705 715
imp 716 80
imp 329 100
imp 717 718
all 719
all 720
all 721
all 722
= 337 0
imp 724 80
all 725
imp 726 80
imp 727 80
imp 215 728
imp 729 80
imp 305 730
imp 731 80
imp 301 732
imp 733 80
imp 734 187
all 735
all 736
= 67 108
imp 738 80
all 739
imp 740 80
imp 187 741
imp 741 187
imp 743 80
imp 742 744
imp 745 80
imp 348 746
all 747
all 748
all 749
= 108 681
imp 645 751
= 423 424
imp 753 80
all 754
imp 755 80
+ 518 123
v n7
= 757 758
imp 759 80
all 760
imp 761 80
imp 762 80
imp 756 763
imp 764 80
imp 651 765
imp 766 80
imp 752 767
imp 768 80
= 17 424
imp 645 770
+ 518 108
= 772 681
imp 773 80
all 774
imp 775 80
imp 776 80
imp 449 777
imp 778 80
imp 651 779
imp 780 80
imp 771 781
imp 782 80
imp 645 273
= 7 681
imp 785 80
all 786
imp 787 80
* 424 17
+ 789 1
= 790 758
imp 791 80
imp 788 792
imp 793 80
imp 794 80
all 795
imp 796 80
imp 651 797
imp 798 80
imp 784 799
imp 800 80
imp 645 187
+ 515 1
= 803 681
imp 804 80
imp 788 805
imp 806 80
imp 807 80
all 808
imp 809 80
imp 651 810
imp 811 80
imp 802 812
imp 813 80
+ 123 108
s 815
+ 816 1
= 817 424
imp 818 80
all 819
imp 820 80
* 123 8
+ 822 549
+ 681 424
= 823 824
imp 825 80
imp 821 826
imp 827 80
imp 821 828
imp 814 829
imp 801 830
imp 783 831
imp 769 832
all 833
all 834
all 835
all 836
all 837
all 838
all 839
s 18
+ 841 1
= 842 108
imp 843 80
all 844
imp 845 80
imp 846 80
s 549
+ 848 1
= 849 5
imp 850 80
all 851
imp 852 80
imp 853 80
= 8 549
imp 855 80
all 856
imp 857 80
imp 854 858
hyp
spec 221 8 860
spec 859 17 861
= 108 0
imp 863 187
= 223 123
imp 865 80
all 866
imp 867 80
= 460 681
imp 869 80
imp 459 870
imp 871 80
imp 872 80
all 873
imp 874 80
imp 868 875
imp 876 80
imp 864 877
imp 878 80
imp 879 80
all 880
= 258 758
imp 882 80
imp 257 883
imp 884 80
imp 885 80
all 886
imp 887 80
imp 305 888
imp 889 80
imp 301 890
imp 891 80
imp 892 80
all 893
imp 894 80
spec 313 123 860
spec 895 17 896
imp 814 80
all 898
spec 895 108 896
= 424 0
+ 758 681
= 1 902
imp 901 903
= 223 681
imp 905 80
all 906
imp 907 80
+ 684 5
v n8
+ 910 758
= 909 911
imp 912 80
all 913
imp 914 80
imp 915 80
imp 788 916
imp 917 80
imp 908 918
imp 919 80
imp 904 920
imp 921 80
imp 922 80
all 923
= 1 911
imp 273 925
v n9
+ 927 910
= 337 928
imp 929 80
all 930
imp 931 80
imp 932 80
imp 215 933
imp 934 80
imp 305 935
imp 936 80
imp 926 937
imp 938 80
imp 939 80
all 940
imp 941 80
spec 352 824 860
spec 942 123 943
= 684 910
imp 945 80
all 946
imp 947 80
imp 645 948
imp 948 645
imp 950 80
imp 949 951
= 123 758
imp 901 953
+ 425 1
= 955 681
imp 956 80
all 957
imp 958 80
+ 684 424
= 960 910
imp 961 80
all 962
imp 963 80
imp 964 80
imp 959 965
imp 966 80
imp 908 967
imp 968 80
imp 954 969
imp 970 80
= 681 0
= 1 910
imp 972 973
= 223 758
imp 975 80
all 976
imp 977 80
= 7 758
imp 979 80
all 980
imp 981 80
* 758 1
+ 983 5
= 984 927
imp 985 80
all 986
imp 987 80
imp 988 80
imp 982 989
imp 990 80
imp 978 991
imp 992 80
imp 974 993
imp 994 80
= 983 927
imp 996 80
all 997
imp 998 80
imp 187 999
imp 999 187
imp 1001 80
imp 1000 1002
imp 1003 80
imp 995 1004
= 1 927
imp 273 1006
v n10
= 337 1008
imp 1009 80
all 1010
imp 1011 80
imp 1012 80
imp 215 1013
imp 1014 80
imp 305 1015
imp 1016 80
imp 1007 1017
imp 1018 80
= 67 1008
imp 1020 80
all 1021
imp 1022 80
imp 187 1023
imp 1023 187
imp 1025 80
imp 1024 1026
imp 1027 80
imp 1019 1028
all 1029
spec 749 758 860
spec 1030 424 1031
spec 1005 123 1032
mp 971 1033 860
mp 949 860 860
intro 1035
intro 1036
mp 952 1034 1037
intro 1038
dne 1039
= 2 424
imp 1041 80
all 1042
imp 1043 80
+ 424 1
= 1045 0
imp 1046 80
all 1047
imp 1048 80
+ 681 1
= 1050 5
imp 1051 80
all 1052
imp 1053 80
= 8 681
imp 1055 80
all 1056
imp 1057 80
= 424 1
imp 1058 1059
imp 1054 1060
spec 210 123 860
spec 1061 0 1062
+ 424 123
+ 1064 1
= 1065 0
imp 1066 80
all 1067
imp 1068 80
= 1045 1064
imp 1070 80
all 1071
imp 1072 80
= 1050 824
imp 1074 80
all 1075
imp 1076 80
+ 824 1
= 1078 5
imp 1079 80
all 1080
imp 1081 80
imp 1082 1054
imp 1077 1083
+ 758 1
= 1085 17
imp 1086 80
all 1087
imp 1088 80
= 1085 5
imp 1090 80
all 1091
imp 1092 80
imp 104 1093
imp 1089 1094
all 1095
spec 121 123 860
spec 1096 815 1097
spec 1084 0 1098
= 815 815
spec 1071 108 860
refl 815
law 1102
mp 1100 1101 1103
intro 1104
mp 1073 1099 1105
= 815 0
= 1064 1
imp 1108 1082
spec 106 815 860
spec 1109 0 1110
= 684 911
imp 1112 80
all 1113
imp 1114 80
imp 187 1115
imp 1115 187
imp 1117 80
imp 1116 1118
imp 972 925
= 984 928
imp 1121 80
all 1122
imp 1123 80
imp 1124 80
imp 982 1125
imp 1126 80
imp 978 1127
imp 1128 80
imp 1120 1129
imp 1130 80
= 983 928
imp 1132 80
all 1133
imp 1134 80
imp 187 1135
imp 1135 187
imp 1137 80
imp 1136 1138
imp 1139 80
imp 1131 1140
= 1 928
imp 273 1142
+ 1008 927
= 337 1144
imp 1145 80
all 1146
imp 1147 80
imp 1148 80
imp 215 1149
imp 1150 80
imp 305 1151
imp 1152 80
imp 1143 1153
imp 1154 80
= 67 1144
imp 1156 80
all 1157
imp 1158 80
imp 187 1159
imp 1159 187
imp 1161 80
imp 1160 1162
imp 1163 80
imp 1155 1164
all 1165
spec 749 902 860
spec 1166 424 1167
spec 1141 1 1168
mp 922 1169 860
mp 1117 860 860
intro 1171
intro 1172
mp 1119 1170 1173
intro 1174
dne 1175
mp 1115 1176 860
= 1 5
= 815 902
imp 901 1179
s 1064
+ 1181 1
= 1182 681
imp 1183 80
all 1184
imp 1185 80
+ 684 1064
= 1187 911
imp 1188 80
all 1189
imp 1190 80
imp 1191 80
imp 1186 1192
imp 1193 80
imp 908 1194
imp 1195 80
imp 1180 1196
imp 1197 80
= 5 911
imp 972 1199
= 165 758
imp 1201 80
all 1202
imp 1203 80
+ 983 17
= 1205 928
imp 1206 80
all 1207
imp 1208 80
imp 1209 80
imp 1204 1210
imp 1211 80
imp 978 1212
imp 1213 80
imp 1200 1214
imp 1215 80
imp 1131 100
imp 1216 1217
= 758 0
= 5 928
imp 1219 1220
= 223 910
imp 1222 80
all 1223
imp 1224 80
= 165 910
imp 1226 80
all 1227
imp 1228 80
* 910 1
+ 1230 17
= 1231 1144
imp 1232 80
all 1233
imp 1234 80
imp 1235 80
imp 1229 1236
imp 1237 80
imp 1225 1238
imp 1239 80
imp 1221 1240
imp 1241 80
imp 1219 1142
= 7 910
imp 1244 80
all 1245
imp 1246 80
+ 1230 5
= 1248 1144
imp 1249 80
all 1250
imp 1251 80
imp 1252 80
imp 1247 1253
imp 1254 80
imp 1225 1255
imp 1256 80
imp 1243 1257
imp 1258 80
imp 1259 100
imp 1242 1260
all 1261
= 5 1144
imp 272 1263
v n11
+ 1265 1008
= 706 1266
imp 1267 80
all 1268
imp 1269 80
imp 1270 80
imp 589 1271
imp 1272 80
imp 278 1273
imp 1274 80
imp 1264 1275
imp 1276 80
= 1 1144
imp 272 1278
= 318 1266
imp 1280 80
all 1281
imp 1282 80
imp 1283 80
imp 257 1284
imp 1285 80
imp 278 1286
imp 1287 80
imp 1279 1288
imp 1289 80
imp 1290 100
imp 1277 1291
all 1292
all 1293
spec 722 902 860
spec 1294 424 1295
spec 1262 1 1296
spec 1218 815 1297
mp 922 1298 860
* 424 18
+ 1300 815
= 1301 902
imp 1302 80
imp 1186 1303
imp 1304 80
* 681 549
+ 1306 1
= 1307 911
imp 1308 80
imp 982 1309
imp 1310 80
imp 1311 1131
* 758 5
+ 1313 1
= 1314 928
imp 1315 80
imp 1247 1316
imp 1317 80
imp 1318 1259
all 1319
= 258 1144
imp 1321 80
imp 257 1322
imp 1323 80
imp 1324 1290
all 1325
all 1326
spec 333 902 860
spec 1327 424 1328
spec 1320 18 1329
spec 1312 815 1330
imp 901 273
* 681 17
+ 1333 1
= 1334 758
imp 1335 80
imp 982 1336
imp 1337 80
imp 1338 80
all 1339
imp 1340 80
imp 908 1341
imp 1342 80
imp 1332 1343
imp 1344 80
imp 901 272
* 681 108
+ 1347 1
= 1348 910
imp 1349 80
imp 982 1350
imp 1351 80
imp 1352 80
all 1353
imp 1354 80
imp 908 1355
imp 1356 80
imp 1346 1357
imp 1358 80
imp 901 751
= 423 681
imp 1361 80
all 1362
imp 1363 80
+ 684 123
= 1365 758
imp 1366 80
all 1367
imp 1368 80
imp 1369 80
imp 1364 1370
imp 1371 80
imp 908 1372
imp 1373 80
imp 1360 1374
imp 1375 80
= 424 910
imp 972 1377
s 681
+ 1379 1
= 1380 758
imp 1381 80
all 1382
imp 1383 80
+ 983 681
= 1385 927
imp 1386 80
all 1387
imp 1388 80
imp 1389 80
imp 1384 1390
imp 1391 80
imp 978 1392
imp 1393 80
imp 1378 1394
imp 1395 80
imp 972 953
= 955 758
imp 1398 80
all 1399
imp 1400 80
+ 983 424
= 1402 910
imp 1403 80
all 1404
imp 1405 80
imp 1406 80
imp 1401 1407
imp 1408 80
imp 978 1409
imp 1410 80
imp 1397 1411
imp 1412 80
imp 972 863
* 758 123
+ 1415 1
= 1416 927
imp 1417 80
imp 1247 1418
imp 1419 80
imp 1420 80
all 1421
imp 1422 80
imp 978 1423
imp 1424 80
imp 1414 1425
imp 1426 80
imp 972 187
= 1314 910
imp 1429 80
imp 1247 1430
imp 1431 80
imp 1432 80
all 1433
imp 1434 80
imp 978 1435
imp 1436 80
imp 1428 1437
imp 1438 80
s 824
+ 1440 1
= 1441 758
imp 1442 80
all 1443
imp 1444 80
* 681 109
+ 1446 1064
= 1447 911
imp 1448 80
imp 1445 1449
imp 1450 80
imp 1445 1451
imp 1439 1452
imp 1427 1453
imp 1413 1454
imp 1396 1455
= 681 927
imp 1219 1457
s 758
+ 1459 1
= 1460 910
imp 1461 80
all 1462
imp 1463 80
+ 1230 758
= 1465 1008
imp 1466 80
all 1467
imp 1468 80
imp 1469 80
imp 1464 1470
imp 1471 80
imp 1225 1472
imp 1473 80
imp 1458 1474
imp 1475 80
imp 1219 1377
= 1380 910
imp 1478 80
all 1479
imp 1480 80
+ 1230 681
= 1482 927
imp 1483 80
all 1484
imp 1485 80
imp 1486 80
imp 1481 1487
imp 1488 80
imp 1225 1489
imp 1490 80
imp 1477 1491
imp 1492 80
imp 1219 273
= 7 927
imp 1495 80
all 1496
imp 1497 80
* 910 17
+ 1499 1
= 1500 1008
imp 1501 80
imp 1498 1502
imp 1503 80
imp 1504 80
all 1505
imp 1506 80
imp 1225 1507
imp 1508 80
imp 1494 1509
imp 1510 80
imp 1219 187
* 910 5
+ 1513 1
= 1514 927
imp 1515 80
imp 1498 1516
imp 1517 80
imp 1518 80
all 1519
imp 1520 80
imp 1225 1521
imp 1522 80
imp 1512 1523
imp 1524 80
s 902
+ 1526 1
= 1527 910
imp 1528 80
all 1529
imp 1530 80
* 758 8
+ 1532 824
= 1533 928
imp 1534 80
imp 1531 1535
imp 1536 80
imp 1531 1537
imp 1525 1538
imp 1511 1539
imp 1493 1540
imp 1476 1541
all 1542
= 910 0
= 758 1008
imp 1544 1545
= 223 927
imp 1547 80
all 1548
imp 1549 80
s 910
+ 1551 1
= 1552 927
imp 1553 80
all 1554
imp 1555 80
* 927 1
+ 1557 910
= 1558 1265
imp 1559 80
all 1560
imp 1561 80
imp 1562 80
imp 1556 1563
imp 1564 80
imp 1550 1565
imp 1566 80
imp 1546 1567
imp 1568 80
= 17 927
imp 1544 1570
= 445 927
imp 1572 80
all 1573
imp 1574 80
+ 1557 108
= 1576 1008
imp 1577 80
all 1578
imp 1579 80
imp 1580 80
imp 1575 1581
imp 1582 80
imp 1550 1583
imp 1584 80
imp 1571 1585
imp 1586 80
imp 1544 273
= 7 1008
imp 1589 80
all 1590
imp 1591 80
* 927 17
+ 1593 1
= 1594 1265
imp 1595 80
imp 1592 1596
imp 1597 80
imp 1598 80
all 1599
imp 1600 80
imp 1550 1601
imp 1602 80
imp 1588 1603
imp 1604 80
imp 1544 187
* 927 5
+ 1607 1
= 1608 1008
imp 1609 80
imp 1592 1610
imp 1611 80
imp 1612 80
all 1613
imp 1614 80
imp 1550 1615
imp 1616 80
imp 1606 1617
imp 1618 80
+ 910 108
s 1620
+ 1621 1
= 1622 927
imp 1623 80
all 1624
imp 1625 80
* 910 8
+ 758 17
+ 1627 1628
= 1629 1144
imp 1630 80
imp 1626 1631
imp 1632 80
imp 1626 1633
imp 1619 1634
imp 1605 1635
imp 1587 1636
imp 1569 1637
all 1638
all 1639
= 927 0
= 108 1265
imp 1641 1642
= 223 1008
imp 1644 80
all 1645
imp 1646 80
= 423 1008
imp 1648 80
all 1649
imp 1650 80
* 1008 1
+ 1652 123
v n12
= 1653 1654
imp 1655 80
all 1656
imp 1657 80
imp 1658 80
imp 1651 1659
imp 1660 80
imp 1647 1661
imp 1662 80
imp 1643 1663
imp 1664 80
= 17 1008
imp 1641 1666
= 445 1008
imp 1668 80
all 1669
imp 1670 80
+ 1652 108
= 1672 1265
imp 1673 80
all 1674
imp 1675 80
imp 1676 80
imp 1671 1677
imp 1678 80
imp 1647 1679
imp 1680 80
imp 1667 1681
imp 1682 80
imp 1641 273
= 7 1265
imp 1685 80
all 1686
imp 1687 80
* 1008 17
+ 1689 1
= 1690 1654
imp 1691 80
imp 1688 1692
imp 1693 80
imp 1694 80
all 1695
imp 1696 80
imp 1647 1697
imp 1698 80
imp 1684 1699
imp 1700 80
imp 1641 187
* 1008 5
+ 1703 1
= 1704 1265
imp 1705 80
imp 1688 1706
imp 1707 80
imp 1708 80
all 1709
imp 1710 80
imp 1647 1711
imp 1712 80
imp 1702 1713
imp 1714 80
= 817 1008
imp 1716 80
all 1717
imp 1718 80
* 927 8
+ 1720 549
= 1721 1266
imp 1722 80
imp 1719 1723
imp 1724 80
imp 1719 1725
imp 1715 1726
imp 1701 1727
imp 1683 1728
imp 1665 1729
all 1730
all 1731
all 1732
= 108 1654
imp 645 1734
v n13
= 757 1736
imp 1737 80
all 1738
imp 1739 80
imp 1740 80
imp 756 1741
imp 1742 80
imp 651 1743
imp 1744 80
imp 1735 1745
imp 1746 80
= 17 1265
imp 645 1748
= 772 1654
imp 1750 80
all 1751
imp 1752 80
imp 1753 80
imp 449 1754
imp 1755 80
imp 651 1756
imp 1757 80
imp 1749 1758
imp 1759 80
= 790 1736
imp 1761 80
imp 788 1762
imp 1763 80
imp 1764 80
all 1765
imp 1766 80
imp 651 1767
imp 1768 80
imp 784 1769
imp 1770 80
= 803 1654
imp 1772 80
imp 788 1773
imp 1774 80
imp 1775 80
all 1776
imp 1777 80
imp 651 1778
imp 1779 80
imp 802 1780
imp 1781 80
+ 1654 1265
= 823 1783
imp 1784 80
imp 821 1785
imp 1786 80
imp 821 1787
imp 1782 1788
imp 1771 1789
imp 1760 1790
imp 1747 1791
all 1792
all 1793
all 1794
all 1795
= 108 1736
imp 645 1797
v n14
= 757 1799
imp 1800 80
all 1801
imp 1802 80
imp 1803 80
imp 756 1804
imp 1805 80
imp 651 1806
imp 1807 80
imp 1798 1808
imp 1809 80
= 790 1799
imp 1811 80
imp 788 1812
imp 1813 80
imp 1814 80
all 1815
imp 1816 80
imp 651 1817
imp 1818 80
imp 784 1819
imp 1820 80
+ 1736 424
= 823 1822
imp 1823 80
imp 821 1824
imp 1825 80
imp 821 1826
imp 814 1827
imp 1821 1828
imp 783 1829
imp 1810 1830
all 1831
all 1832
all 1833
all 1834
all 1835
spec 839 758 860
spec 1836 681 1837
spec 1796 424 1838
spec 1733 123 1839
spec 1640 108 1840
spec 1543 17 1841
spec 1456 5 1842
mp 971 1843 860
mp 1376 1844 860
mp 1359 1845 860
mp 1345 1846 860
mp 1186 1847 860
mp 1305 1331 1848
mp 1198 1299 1849
refl 1
law 1851
subst 1178 1 815 1850 1852
subst 1108 1 0 1177 1853
mp 1107 1111 1854
mp 1069 1106 1855
mp 1049 1063 1856
spec 93 123 860
mp 1044 1857 1858
mp 645 1040 1859
mp 948 860 1860
mp 80 860 1861
intro 1862
gen 1863
mp 924 944 1864
intro 1865
dne 1866
mp 80 860 1867
intro 1868
gen 1869
mp 899 900 1870
intro 1871
dne 1872
mp 80 860 1873
intro 1874
gen 1875
mp 881 897 1876
intro 1877
dne 1878
intro 1879
mp 847 862 1880
intro 1881
intro 1882
gen 1883
gen 1884
intro 1885
intro 1886
gen 1887
gen 1888
gen 1889
intro 1890
mp 821 860 860
= 1301 1
+ 398 108
+ 400 17
+ 1894 1895
+ 789 123
+ 515 108
+ 1897 1898
= 1899 1
+ 681 1895
+ 758 1898
= 1902 1085
= 1 681
imp 901 1904
= 909 758
imp 1906 80
all 1907
imp 1908 80
imp 1909 80
imp 788 1910
imp 1911 80
imp 908 1912
imp 1913 80
imp 1905 1914
imp 1915 80
imp 1916 804
imp 1345 1917
imp 972 273
* 758 17
+ 1920 1
= 1921 910
imp 1922 80
imp 1247 1923
imp 1924 80
imp 1925 80
all 1926
imp 1927 80
imp 978 1928
imp 1929 80
imp 1919 1930
imp 1931 80
= 1 758
imp 972 1933
= 984 910
imp 1935 80
all 1936
imp 1937 80
imp 1938 80
imp 982 1939
imp 1940 80
imp 978 1941
imp 1942 80
imp 1934 1943
imp 1944 80
+ 682 1
= 1946 758
imp 1945 1947
imp 1932 1948
all 1949
= 284 927
imp 1951 80
imp 282 1952
imp 1953 80
imp 1954 80
all 1955
imp 1956 80
imp 278 1957
imp 1958 80
imp 274 1959
imp 1960 80
imp 272 973
= 318 927
imp 1963 80
all 1964
imp 1965 80
imp 1966 80
imp 257 1967
imp 1968 80
imp 278 1969
imp 1970 80
imp 1962 1971
imp 1972 80
= 258 910
imp 1973 1974
imp 1961 1975
all 1976
all 1977
spec 489 424 860
spec 1978 123 1979
spec 1950 1 1980
spec 1918 17 1981
mp 814 1982 860
mp 783 1983 860
refl 1901
law 1985
subst 1903 1895 424 1984 1986
+ 1 1898
= 1899 1988
imp 901 1933
= 909 910
imp 1991 80
all 1992
imp 1993 80
imp 1994 80
imp 788 1995
imp 1996 80
imp 908 1997
imp 1998 80
imp 1990 1999
imp 2000 80
imp 2001 791
imp 1359 2002
= 1921 927
imp 2004 80
imp 1247 2005
imp 2006 80
imp 2007 80
all 2008
imp 2009 80
imp 978 2010
imp 2011 80
imp 1919 2012
imp 2013 80
= 1946 910
imp 995 2015
imp 2014 2016
all 2017
= 284 1008
imp 2019 80
imp 282 2020
imp 2021 80
imp 2022 80
all 2023
imp 2024 80
imp 278 2025
imp 2026 80
imp 274 2027
imp 2028 80
imp 272 1006
= 318 1008
imp 2031 80
all 2032
imp 2033 80
imp 2034 80
imp 257 2035
imp 2036 80
imp 278 2037
imp 2038 80
imp 2030 2039
imp 2040 80
= 258 927
imp 2041 2042
imp 2029 2043
all 2044
all 2045
spec 489 681 860
spec 2046 123 2047
spec 2018 5 2048
spec 2003 108 2049
mp 801 2050 860
mp 769 2051 860
refl 1896
law 2053
subst 1989 1894 681 2052 2054
subst 1900 1901 824 1987 2055
* 1 123
* 5 123
+ 2058 517
+ 2057 2059
= 1 1899
+ 2058 108
+ 2057 17
+ 2062 2063
* 17 424
+ 2065 123
* 5 424
+ 2067 108
+ 2066 2068
= 2069 1
+ 2057 517
+ 2058 2071
+ 2067 1
+ 2065 2073
+ 2065 1
+ 2067 2075
= 2074 2076
* 108 681
+ 2078 8
+ 2078 1
+ 5 2080
= 2079 2081
all 2082
spec 34 2058 860
spec 2083 2057 2084
spec 2077 517 2085
+ 108 2063
+ 2058 2087
+ 123 2068
+ 2065 2089
= 2090 2075
= 2089 1
+ 2057 549
+ 2067 815
= 2094 2073
+ 1 123
= 124 2096
spec 15 108 860
spec 2097 17 2098
refl 2093
law 2100
subst 2095 549 517 2099 2101
+ 123 2073
+ 2067 124
= 2103 2104
+ 424 8
+ 5 1045
= 2106 2107
all 2108
spec 34 108 860
spec 2109 2057 2110
spec 2105 17 2111
subst 2092 2093 2071 2102 2112
refl 2088
law 2114
subst 2091 2087 2071 2113 2115
+ 2066 1
+ 2065 124
= 2117 2118
+ 2078 5
+ 2120 1
= 2121 2079
all 2122
spec 23 2058 860
spec 2123 108 2124
spec 2119 2063 2125
subst 2070 2088 2072 2116 2126
subst 2070 2072 2060 2086 2127
+ 2062 1895
+ 2066 1898
= 2130 2117
+ 1 108
= 1898 2132
* 1 424
= 518 2134
spec 63 123 860
spec 2135 1 2136
refl 1895
law 2138
subst 2133 400 2057 2137 2139
refl 2129
law 2141
subst 2131 1895 2063 2140 2142
= 1897 2096
spec 2135 5 2136
refl 1894
law 2146
subst 2144 398 2058 2145 2147
subst 1989 1894 2062 2148 2054
subst 1900 2129 2064 2143 2149
subst 1900 2064 2060 2128 2150
subst 2061 1896 2060 2151 2054
+ 2057 2058
+ 2153 517
+ 2067 2065
+ 2155 1
= 2156 2076
* 17 681
+ 2158 5
+ 2159 1
+ 2158 8
= 2160 2161
all 2162
spec 23 2057 860
spec 2163 2058 2164
spec 2157 517 2165
+ 2153 549
+ 2155 815
= 2168 2156
refl 2167
law 2170
subst 2169 549 517 2099 2171
+ 1 815
= 1301 2173
= 1300 1
* 123 13
+ 5 17
* 424 2177
= 2178 1
+ 400 398
+ 515 789
= 2181 1
+ 2057 398
+ 2067 789
= 2184 2073
refl 2183
law 2186
subst 2185 398 2058 2145 2187
+ 1 789
= 2181 2189
refl 2180
law 2191
subst 2190 400 2057 2137 2192
subst 2182 2183 2153 2188 2193
* 424 8
+ 515 518
= 2195 2196
* 681 8
+ 682 684
= 2198 2199
all 2200
spec 71 123 860
spec 2201 1 2202
spec 2197 5 2203
subst 2179 2180 2153 2194 2204
= 1300 518
= 25 42
spec 15 5 860
spec 2207 1 2208
refl 822
law 2210
subst 2206 8 13 2209 2211
subst 2175 2176 2153 2205 2212
refl 823
law 2214
subst 2174 822 2153 2213 2215
subst 1893 2167 2154 2172 2216
subst 1893 2154 2060 2166 2217
subst 1893 2060 1896 2152 2218
subst 1893 1896 824 2056 2219
mp 825 1892 2220
intro 2221
intro 2222
intro 2223
intro 2224
intro 2225
intro 2226
gen 2227
gen 2228
gen 2229
gen 2230
gen 2231
gen 2232
gen 2233
mp 840 1891 2234
intro 2235
+ 123 144
= 2237 383
imp 2238 80
all 2239
imp 2240 80
imp 2241 80
all 2242
imp 2243 80
+ 0 400
= 409 2245
imp 2246 80
all 2247
imp 2248 80
imp 2249 80
all 2250
imp 2251 80
imp 2252 371
spec 396 5 860
spec 2253 17 2254
+ 424 398
= 2256 401
imp 2257 80
all 2258
imp 2259 80
imp 2260 80
all 2261
imp 2262 80
+ 17 515
= 2264 528
imp 2265 80
all 2266
imp 2267 80
imp 2268 80
all 2269
imp 2270 80
imp 604 2271
all 2272
spec 420 5 860
spec 2273 1 2274
spec 418 17 2275
+ 424 400
= 409 2277
imp 2278 80
all 2279
imp 2280 80
imp 2281 80
all 2282
imp 2283 80
imp 329 2284
= 1 123
imp 273 2286
= 337 424
imp 2288 80
all 2289
imp 2290 80
imp 2291 80
imp 215 2292
imp 2293 80
imp 305 2294
imp 2295 80
imp 2287 2296
imp 2297 80
+ 681 317
= 382 2299
imp 2300 80
all 2301
imp 2302 80
imp 2303 80
all 2304
imp 2305 80
imp 2298 2306
all 2307
spec 501 17 860
spec 2308 5 2309
spec 2285 1 2310
mp 348 2311 860
mp 498 2276 2312
subst 2263 1 0 860 2313
mp 2244 2255 2314
intro 2315
mp 742 860 2316
imp 272 187
= 318 0
imp 2319 80
all 2320
imp 2321 80
imp 2322 80
imp 257 2323
imp 2324 80
imp 278 2325
imp 2326 80
imp 2318 2327
imp 2328 80
imp 2329 80
all 2330
imp 734 80
all 2332
imp 2333 80
spec 352 0 860
spec 2334 5 2335
+ 400 5
= 2337 0
imp 2338 80
all 2339
imp 2340 80
imp 2341 80
imp 282 2342
imp 2343 80
imp 868 2344
imp 2345 80
imp 864 2346
imp 2347 80
imp 2348 187
spec 736 17 860
spec 2349 1 2350
mp 2329 2351 860
= 2256 2245
imp 2353 80
all 2354
imp 2355 80
imp 2356 80
all 2357
imp 2358 80
imp 2359 100
imp 100 2359
imp 2361 80
imp 2360 2362
= 17 123
imp 863 2364
= 445 123
imp 2366 80
all 2367
imp 2368 80
+ 400 108
= 2370 424
imp 2371 80
all 2372
imp 2373 80
imp 2374 80
imp 2369 2375
imp 2376 80
imp 868 2377
imp 2378 80
imp 2365 2379
imp 2380 80
+ 681 515
+ 0 518
= 2382 2383
imp 2384 80
all 2385
imp 2386 80
imp 2387 80
all 2388
imp 2389 80
imp 2390 466
imp 466 2390
imp 2392 80
imp 2391 2393
imp 2394 80
imp 2348 2395
imp 2381 2396
= 5 424
imp 645 2398
= 656 681
imp 2400 80
all 2401
imp 2402 80
imp 2403 80
imp 655 2404
imp 2405 80
imp 651 2406
imp 2407 80
imp 2399 2408
imp 2409 80
= 669 0
imp 2411 80
all 2412
imp 2413 80
imp 2414 80
imp 459 2415
imp 2416 80
imp 651 2417
imp 2418 80
imp 802 2419
imp 2420 80
+ 758 682
+ 0 684
= 2422 2423
imp 2424 80
all 2425
imp 2426 80
imp 2427 80
all 2428
imp 2429 80
imp 2430 100
imp 100 2430
imp 2432 80
imp 2431 2433
imp 2434 80
imp 2421 2435
imp 2410 2436
all 2437
= 5 681
imp 901 2439
= 165 681
imp 2441 80
all 2442
imp 2443 80
+ 684 17
= 2445 758
imp 2446 80
all 2447
imp 2448 80
imp 2449 80
imp 2444 2450
imp 2451 80
imp 908 2452
imp 2453 80
imp 2440 2454
imp 2455 80
imp 901 335
= 909 108
imp 2458 80
all 2459
imp 2460 80
imp 2461 80
imp 788 2462
imp 2463 80
imp 908 2464
imp 2465 80
imp 2457 2466
imp 2467 80
+ 910 1313
+ 123 983
= 2469 2470
imp 2471 80
all 2472
imp 2473 80
imp 2474 80
all 2475
imp 2476 80
imp 2477 100
imp 100 2477
imp 2479 80
imp 2478 2480
imp 2481 80
imp 2468 2482
imp 2456 2483
all 2484
all 2485
imp 972 646
= 1205 123
imp 2488 80
all 2489
imp 2490 80
imp 2491 80
imp 1204 2492
imp 2493 80
imp 978 2494
imp 2495 80
imp 2487 2496
imp 2497 80
imp 972 335
= 984 108
imp 2500 80
all 2501
imp 2502 80
imp 2503 80
imp 982 2504
imp 2505 80
imp 978 2506
imp 2507 80
imp 2499 2508
imp 2509 80
+ 424 1513
+ 123 1230
= 2511 2512
imp 2513 80
all 2514
imp 2515 80
imp 2516 80
all 2517
imp 2518 80
imp 2519 100
imp 100 2519
imp 2521 80
imp 2520 2522
imp 2523 80
imp 2510 2524
imp 2498 2525
all 2526
all 2527
all 2528
spec 703 17 860
spec 2529 108 2530
spec 2486 0 2531
spec 2438 5 2532
spec 2397 1 2533
mp 717 2534 860
mp 2329 2535 860
mp 2360 860 860
intro 2537
intro 2538
mp 2363 2536 2539
intro 2540
dne 2541
= 317 123
imp 2543 80
all 2544
imp 2545 80
= 400 5
imp 2547 80
all 2548
imp 2549 80
= 2264 2383
imp 2551 80
all 2552
imp 2553 80
imp 2554 80
all 2555
imp 2556 80
imp 2550 2557
spec 547 17 860
spec 2558 108 2559
mp 2546 2560 860
mp 2359 2542 2561
subst 466 1 0 2352 2562
mp 273 860 2563
intro 2564
gen 2565
mp 2331 2336 2566
intro 2567
dne 2568
intro 2569
mp 743 2317 2570
intro 2571
intro 2572
gen 2573
gen 2574
gen 2575
mp 750 2236 2576
intro 2577
= 0 0
imp 273 2579
+ 67 0
= 2581 0
imp 2582 80
all 2583
imp 2584 80
imp 2585 80
imp 305 2586
imp 2587 80
imp 305 2588
imp 2589 80
imp 2580 2590
imp 2591 80
= 706 0
imp 2593 80
all 2594
imp 2595 80
imp 2596 80
imp 589 2597
imp 2598 80
imp 278 2599
imp 2600 80
imp 274 2601
imp 2602 80
imp 2329 100
imp 2603 2604
imp 863 273
= 165 123
imp 2607 80
all 2608
imp 2609 80
= 1895 0
imp 2611 80
all 2612
imp 2613 80
imp 2614 80
imp 2610 2615
imp 2616 80
imp 868 2617
imp 2618 80
imp 2606 2619
imp 2620 80
imp 2348 100
imp 2621 2622
all 2623
all 2605
all 2625
spec 722 0 860
spec 2626 5 2627
spec 2624 1 2628
spec 2605 0 2629
mp 734 2630 860
refl 0
law 2632
intro 2633
mp 2580 860 2634
mp 305 860 860
* 5 0
+ 2637 0
= 2638 0
spec 2583 0 860
* 17 0
+ 2641 0
= 2642 1
+ 0 0
add0 0
law 2645
+ 1 0
= 2642 2647
mul0 5
law 2649
refl 2638
law 2651
subst 2648 2637 0 2650 2652
subst 2643 2644 0 2646 2653
mp 2639 2640 2654
intro 2655
mp 2585 2636 2656
intro 2657
intro 2658
mp 2589 2635 2659
intro 2660
mp 2592 2631 2661
intro 2662
gen 2663
gen 2664
mp 737 2578 2665
intro 2666
imp 272 80
imp 2369 708
imp 2669 80
= 1895 424
imp 2671 80
all 2672
imp 2673 80
imp 2674 80
imp 2610 2675
imp 2676 80
= 108 17
imp 449 2672
imp 2679 80
imp 2678 80
imp 100 2681
= 1894 424
imp 2683 80
imp 756 2684
imp 2685 80
= 1897 681
imp 2687 80
imp 959 2688
imp 2689 80
= 123 1
imp 2691 80
imp 37 2692
imp 2693 80
imp 807 2694
imp 2690 2695
+ 1347 424
= 2697 758
imp 2698 80
imp 1384 2699
imp 2700 80
imp 1947 80
imp 982 2702
imp 2703 80
imp 1059 80
imp 465 2705
imp 2706 80
imp 2704 2707
imp 2701 2708
all 2709
= 445 910
imp 2711 80
all 2712
imp 2713 80
+ 1415 17
= 2715 910
imp 2716 80
imp 2714 2717
imp 2718 80
= 123 5
imp 2720 467
imp 2721 80
imp 1432 2722
imp 2719 2723
all 2724
all 2725
* 910 108
+ 2727 17
= 2728 927
imp 2729 80
imp 1575 2730
imp 2731 80
imp 1518 469
imp 2732 2733
all 2734
all 2735
all 2736
= 451 1008
imp 2738 80
imp 449 2739
imp 2740 80
= 460 1008
imp 2742 80
imp 459 2743
imp 2744 80
imp 2745 469
imp 2741 2746
all 2747
all 2748
all 2749
all 2750
spec 476 424 860
spec 2751 123 2752
spec 2737 5 2753
spec 2726 108 2754
spec 2710 1 2755
spec 2696 17 2756
mp 2686 2757 860
mp 2680 2758 860
mp 2678 860 860
intro 2760
intro 2761
mp 2682 2759 2762
intro 2763
dne 2764
intro 2765
mp 449 860 860
mp 2671 2767 860
intro 2768
mp 2680 2766 2769
mp 2678 860 2770
intro 2771
gen 2772
mp 2673 860 2773
intro 2774
dne 2775
intro 2776
mp 2674 860 860
intro 2778
intro 2779
mp 2676 860 2780
intro 2781
dne 2782
mp 2674 2777 2783
intro 2784
mp 2610 860 860
intro 2786
intro 2787
mp 2676 860 2788
intro 2789
dne 2790
mp 2610 2785 2791
intro 2792
= 5 123
imp 863 2794
imp 868 2677
imp 2796 80
imp 2795 2797
mp 2796 860 860
intro 2799
intro 2800
mp 2798 860 2801
intro 2802
dne 2803
= 0 108
imp 2805 80
= 2 123
imp 2807 80
all 2808
imp 2809 80
= 0 1
imp 2811 80
imp 2812 227
imp 93 2813
spec 206 0 860
spec 2814 108 2815
spec 93 108 860
mp 2810 2816 2817
subst 187 0 108 860 2633
mp 863 860 2819
intro 2820
mp 2806 2818 2821
mp 868 2804 2822
mp 2677 2793 2823
intro 2824
mp 2369 860 860
mp 707 2826 860
intro 2827
mp 2670 2825 2828
mp 37 860 2829
intro 2830
gen 2831
mp 709 860 2832
intro 2833
dne 2834
intro 2835
mp 710 860 860
intro 2837
intro 2838
mp 712 860 2839
intro 2840
dne 2841
mp 710 2836 2842
intro 2843
mp 589 860 860
intro 2845
intro 2846
mp 712 860 2847
intro 2848
dne 2849
mp 589 2844 2850
intro 2851
mp 714 860 860
intro 2853
intro 2854
mp 716 860 2855
intro 2856
dne 2857
= 0 17
imp 2859 80
= 2 108
imp 2861 80
all 2862
imp 2863 80
spec 2814 17 2815
spec 93 17 860
mp 2864 2865 2866
subst 187 0 17 860 2633
mp 272 860 2868
intro 2869
mp 2860 2867 2870
mp 278 2858 2871
mp 713 2852 2872
mp 100 860 2873
intro 2874
mp 316 860 860
intro 2876
intro 2877
mp 328 860 2878
intro 2879
dne 2880
mp 272 2881 860
subst 1178 1 108 2882 1852
mp 705 860 860
intro 2884
intro 2885
mp 716 860 2886
intro 2887
dne 2888
mp 272 2889 860
subst 466 108 1 2883 2890
mp 100 860 2891
intro 2892
mp 2668 2875 2893
intro 2894
dne 2895
intro 2896
intro 2897
gen 2898
gen 2899
gen 2900
gen 2901
mp 723 2667 2902
intro 2903
imp 645 80
+ 108 682
+ 17 684
= 2906 2907
imp 2908 80
all 2909
imp 2910 80
imp 2911 80
all 2912
imp 2913 80
+ 123 1313
+ 17 983
= 2915 2916
imp 2917 80
all 2918
imp 2919 80
imp 2920 80
all 2921
imp 2922 80
= 445 681
imp 2924 80
all 2925
imp 2926 80
imp 788 466
imp 2927 2928
imp 2923 2929
+ 108 1513
+ 17 1230
= 2931 2932
imp 2933 80
all 2934
imp 2935 80
imp 2936 80
all 2937
imp 2938 80
imp 982 100
imp 1204 2940
imp 2939 2941
all 2942
spec 594 123 860
spec 2943 5 2944
spec 2930 1 2945
= 683 2907
imp 2947 80
all 2948
imp 2949 80
imp 2950 80
all 2951
imp 2952 80
+ 424 684
= 2906 2954
imp 2955 80
all 2956
imp 2957 80
imp 2958 80
all 2959
imp 2960 80
+ 681 983
= 2915 2962
imp 2963 80
all 2964
imp 2965 80
imp 2966 80
all 2967
imp 2968 80
+ 681 1313
= 2970 2916
imp 2971 80
all 2972
imp 2973 80
imp 2974 80
all 2975
imp 2976 80
imp 2977 2923
imp 2969 2978
+ 108 1230
= 2511 2980
imp 2981 80
all 2982
imp 2983 80
imp 2984 80
all 2985
imp 2986 80
= 2511 2932
imp 2988 80
all 2989
imp 2990 80
imp 2991 80
all 2992
imp 2993 80
imp 2939 2994
imp 2987 2995
all 2996
+ 123 1607
+ 108 1557
= 2998 2999
imp 3000 80
all 3001
imp 3002 80
imp 3003 80
all 3004
imp 3005 80
+ 108 1607
+ 17 1557
= 3007 3008
imp 3009 80
all 3010
imp 3011 80
imp 3012 80
all 3013
imp 3014 80
= 2998 3008
imp 3016 80
all 3017
imp 3018 80
imp 3019 80
all 3020
imp 3021 80
imp 3015 3022
imp 3006 3023
all 3024
all 3025
spec 616 123 860
spec 3026 5 3027
spec 2997 108 3028
spec 2979 1 3029
imp 901 2286
= 909 424
imp 3032 80
all 3033
imp 3034 80
imp 3035 80
imp 788 3036
imp 3037 80
imp 908 3038
imp 3039 80
imp 3031 3040
imp 3041 80
+ 17 1313
= 3043 2962
imp 3044 80
all 3045
imp 3046 80
imp 3047 80
all 3048
imp 3049 80
imp 3042 3050
= 1 424
imp 273 3052
= 337 681
imp 3054 80
all 3055
imp 3056 80
imp 3057 80
imp 215 3058
imp 3059 80
imp 305 3060
imp 3061 80
imp 3053 3062
imp 3063 80
+ 758 317
= 382 3065
imp 3066 80
all 3067
imp 3068 80
imp 3069 80
all 3070
imp 3071 80
imp 3064 3072
all 3073
spec 501 108 860
spec 3074 123 3075
spec 3051 5 3076
mp 667 3077 860
mp 2961 3030 3078
+ 123 682
= 3080 2907
imp 3081 80
all 3082
imp 3083 80
imp 3084 80
all 3085
imp 3086 80
+ 424 983
= 2970 3088
imp 3089 80
all 3090
imp 3091 80
imp 3092 80
all 3093
imp 3094 80
+ 424 1313
= 3096 2916
imp 3097 80
all 3098
imp 3099 80
imp 3100 80
all 3101
imp 3102 80
imp 3103 2977
imp 3095 3104
+ 758 1513
= 3106 2980
imp 3107 80
all 3108
imp 3109 80
imp 3110 80
all 3111
imp 3112 80
= 3106 2932
imp 3114 80
all 3115
imp 3116 80
imp 3117 80
all 3118
imp 3119 80
imp 2939 3120
imp 3113 3121
all 3122
spec 3026 108 3027
spec 3123 17 3124
spec 3105 1 3125
mp 692 3126 860
+ 17 682
= 3128 685
imp 3129 80
all 3130
imp 3131 80
imp 3132 80
all 3133
imp 3134 80
+ 108 1313
= 3136 2916
imp 3137 80
all 3138
imp 3139 80
imp 3140 80
all 3141
imp 3142 80
+ 108 983
= 3043 3144
imp 3145 80
all 3146
imp 3147 80
imp 3148 80
all 3149
imp 3150 80
imp 3143 3151
+ 17 1513
= 3153 2980
imp 3154 80
all 3155
imp 3156 80
imp 3157 80
all 3158
imp 3159 80
imp 2939 3160
all 3161
spec 420 123 860
spec 3162 1 3163
spec 3152 17 3164
imp 901 315
= 909 123
imp 3167 80
all 3168
imp 3169 80
imp 3170 80
imp 788 3171
imp 3172 80
imp 908 3173
imp 3174 80
imp 3166 3175
imp 3176 80
= 3043 3088
imp 3178 80
all 3179
imp 3180 80
imp 3181 80
all 3182
imp 3183 80
imp 3177 3184
spec 2308 123 2309
spec 3185 1 3186
mp 680 3187 860
mp 3135 3165 3188
mp 3087 3127 3189
mp 2953 3079 3190
mp 2914 2946 3191
mp 664 860 860
intro 3193
intro 3194
mp 666 860 3195
intro 3196
dne 3197
= 0 123
imp 3199 80
spec 2814 123 2815
mp 1044 3201 1858
subst 187 0 123 860 2633
mp 645 860 3203
intro 3204
mp 3200 3202 3205
mp 651 3198 3206
mp 655 860 860
intro 3208
intro 3209
mp 662 3207 3210
intro 3211
dne 3212
mp 655 3192 3213
mp 677 860 860
intro 3215
intro 3216
mp 679 860 3217
intro 3218
dne 3219
mp 651 3220 3206
mp 459 860 860
intro 3222
intro 3223
mp 675 3221 3224
intro 3225
dne 3226
mp 459 3214 3227
mp 100 860 3228
intro 3229
mp 668 860 860
intro 3231
intro 3232
mp 679 860 3233
intro 3234
dne 3235
mp 645 3236 860
subst 1178 1 17 3237 1852
+ 424 628
+ 123 48
= 3239 3240
imp 3241 80
all 3242
imp 3243 80
imp 3244 80
all 3245
imp 3246 80
imp 3247 2678
imp 2678 3247
imp 3249 80
imp 3248 3250
+ 681 628
= 3252 630
imp 3253 80
all 3254
imp 3255 80
imp 3256 80
all 3257
imp 3258 80
imp 3259 2691
imp 2691 3259
imp 3261 80
imp 3260 3262
imp 3263 80
spec 643 108 860
spec 3264 17 3265
mp 3248 860 860
intro 3267
intro 3268
mp 3251 3266 3269
intro 3270
dne 3271
+ 681 66
+ 424 67
= 3273 3274
imp 3275 80
all 3276
imp 3277 80
imp 3278 80
all 3279
imp 3280 80
subst 3281 123 0 860 860
mp 3247 3272 3282
subst 2691 17 1 3238 3283
mp 647 860 860
intro 3285
intro 3286
mp 666 860 3287
intro 3288
dne 3289
mp 645 3290 860
subst 466 108 1 3284 3291
mp 100 860 3292
intro 3293
mp 2905 3230 3294
intro 3295
dne 3296
intro 3297
mp 693 860 3298
= 2906 685
imp 3300 80
all 3301
imp 3302 80
imp 3303 80
all 3304
imp 3305 80
+ 108 684
= 683 3307
imp 3308 80
all 3309
imp 3310 80
imp 3311 80
all 3312
imp 3313 80
= 2970 2470
imp 3315 80
all 3316
imp 3317 80
imp 3318 80
all 3319
imp 3320 80
imp 2923 2977
imp 3321 3322
spec 3123 5 3124
spec 3323 17 3324
= 3043 2470
imp 3326 80
all 3327
imp 3328 80
imp 3329 80
all 3330
imp 3331 80
imp 2923 3332
spec 3162 5 3163
spec 3333 108 3334
mp 2961 3335 3078
mp 3314 3325 3336
refl 5
law 3338
subst 335 5 1 860 3339
subst 3184 1 5 3340 3188
mp 3306 3337 3341
intro 3342
mp 694 3299 3343
intro 3344
intro 3345
intro 3346
gen 3347
gen 3348
gen 3349
gen 3350
gen 3351
mp 704 2904 3352
intro 3353
* 0 17
+ 123 3355
= 3356 1
= 629 1
+ 17 0
add0 17
law 3360
= 629 109
spec 49 1 860
refl 630
law 3364
subst 3362 48 0 3363 3365
subst 3358 3359 17 3361 3366
subst 3357 630 17 3367 860
= 1 3356
+ 108 0
add0 108
law 3371
= 3356 124
spec 49 5 860
refl 629
law 3375
subst 3373 628 0 3374 3376
subst 3357 3370 108 3372 3377
subst 3369 629 108 3378 3376
subst 2691 629 17 3368 3379
mp 2678 860 3380
intro 3381
gen 3382
mp 633 860 3383
intro 3384
dne 3385
mp 37 860 3386
intro 3387
gen 3388
mp 636 860 3389
intro 3390
dne 3391
intro 3392
mp 638 860 3393
+ 123 628
= 3395 630
imp 3396 80
all 3397
imp 3398 80
imp 3399 80
all 3400
imp 3401 80
+ 17 628
= 3403 630
imp 3404 80
all 3405
imp 3406 80
imp 3407 80
all 3408
imp 3409 80
spec 626 0 860
spec 3410 5 3411
subst 3402 5 1 860 3412
intro 3413
mp 639 3394 3414
intro 3415
gen 3416
gen 3417
mp 644 3354 3418
intro 3419
+ 5 2641
+ 5 67
= 3421 3422
imp 3423 80
all 3424
imp 3425 80
spec 623 0 860
+ 1 2637
= 3428 3428
spec 3424 0 860
refl 3428
law 3431
mp 3429 3430 3432
intro 3433
mp 3426 3427 3434
intro 3435
gen 3436
gen 3437
mp 627 3420 3438
intro 3439
= 3096 2470
imp 3441 80
all 3442
imp 3443 80
imp 3444 80
all 3445
+ 424 1230
= 3106 3447
imp 3448 80
all 3449
imp 3450 80
imp 3451 80
all 3452
imp 3453 80
+ 910 1607
+ 681 1557
= 3455 3456
imp 3457 80
all 3458
imp 3459 80
imp 3460 80
all 3461
imp 3462 80
* 910 129
+ 758 3464
= 3465 3447
imp 3466 80
all 3467
imp 3468 80
spec 3461 131 860
* 758 131
+ 681 3471
* 758 25
+ 123 3473
= 3472 3474
spec 3467 25 860
= 3465 1
* 758 108
+ 681 3478
+ 3479 1313
* 910 123
+ 758 3481
+ 3482 1499
= 3483 1
+ 424 1920
+ 3485 1313
+ 681 2727
+ 3487 1499
= 3488 1
+ 3096 1920
+ 681 1499
+ 3491 2727
= 3492 1
+ 2470 1920
+ 2511 2727
= 3495 1
* 1 758
* 17 758
+ 3498 123
+ 3497 3499
* 910 131
+ 424 3501
= 1 3502
= 3502 1
+ 3497 3498
+ 123 3505
* 5 910
* 108 910
+ 3507 3508
+ 424 3509
= 3510 1
+ 123 3498
+ 3497 3512
+ 424 3508
+ 3507 3514
+ 3507 1
= 3515 3516
+ 1 424
= 1045 3518
spec 15 123 860
spec 3519 3498 3520
refl 3513
law 3522
subst 3517 3512 3499 3521 3523
+ 424 3516
+ 3507 1045
= 3525 3526
+ 681 8
+ 5 1050
= 3528 3529
all 3530
spec 34 123 860
spec 3531 3497 3532
spec 3527 3498 3533
subst 3511 3513 3500 3524 3534
= 3502 1045
= 3501 1
* 758 42
* 910 576
= 3539 1
+ 983 1920
+ 1513 2727
= 3542 1
+ 3497 1920
+ 3507 2727
= 3545 3516
* 1 910
= 1230 3547
spec 63 758 860
spec 3548 17 3549
refl 3544
law 3551
subst 3546 1920 3498 3550 3552
+ 1 2727
= 3542 3554
spec 3548 1 3549
refl 3541
law 3557
subst 3555 983 3497 3556 3558
subst 3543 3544 3505 3553 3559
+ 1513 1230
= 1627 3561
+ 1607 1557
= 1720 3563
all 3564
spec 71 758 860
spec 3565 1 3566
spec 3562 17 3567
subst 3540 3541 3505 3560 3568
= 3501 1230
= 109 2132
spec 15 17 860
spec 3571 1 3572
refl 3473
law 3574
subst 3570 25 42 3573 3575
subst 3537 3538 3505 3569 3576
refl 3474
law 3578
subst 3536 3473 3505 3577 3579
subst 3504 3506 3500 3535 3580
subst 3503 3474 3500 3581 3579
+ 3497 123
+ 3583 3498
+ 3507 424
+ 3585 3508
= 3586 1
+ 3585 1
= 3588 3526
* 17 927
+ 3590 5
+ 3591 1
+ 3590 8
= 3592 3593
all 3594
spec 23 3497 860
spec 3595 123 3596
spec 3589 3498 3597
subst 3587 3513 3500 3524 3598
+ 3583 1920
+ 3585 2727
= 3601 3588
refl 3600
law 3603
subst 3602 1920 3498 3550 3604
= 3495 3554
= 2511 1
+ 123 3497
spec 3519 3497 3520
= 2511 1045
refl 2470
law 3611
subst 3610 983 3497 3556 3612
subst 3607 3608 3583 3609 3613
refl 3494
law 3615
subst 3606 2470 3583 3614 3616
subst 3496 3600 3584 3605 3617
subst 3496 3584 3500 3599 3618
subst 3496 3500 3474 3582 3619
= 3492 3554
refl 3490
law 3622
subst 3621 3096 2470 860 3623
subst 3493 3494 3474 3620 3624
* 5 758
+ 3498 424
+ 3626 3627
= 1 3492
+ 3626 424
+ 3630 3498
* 17 910
+ 3632 681
+ 3633 3508
= 3634 1
+ 424 3498
+ 3626 3636
+ 681 3508
+ 3632 3638
+ 3632 1
= 3639 3640
+ 1 681
= 1050 3642
spec 15 424 860
spec 3643 3498 3644
refl 3637
law 3646
subst 3641 3636 3627 3645 3647
+ 3633 1
+ 3632 1050
= 3649 3650
* 108 927
+ 3652 5
+ 3653 1
+ 3652 8
= 3654 3655
all 3656
spec 23 3626 860
spec 3657 424 3658
spec 3651 3498 3659
subst 3635 3637 3628 3648 3660
+ 3630 1920
+ 3633 2727
= 3663 3649
refl 3662
law 3665
subst 3664 1920 3498 3550 3666
= 3491 1
+ 424 3626
spec 3643 3626 3644
= 3491 1050
spec 3548 5 3549
refl 3096
law 3673
subst 3671 1313 3626 3672 3674
subst 3668 3669 3630 3670 3675
subst 3621 3096 3630 3676 3623
subst 3493 3662 3631 3667 3677
subst 3493 3631 3628 3661 3678
subst 3629 3490 3628 3679 3623
+ 3627 3626
+ 3508 681
+ 3682 3632
= 3683 1
+ 3498 3630
+ 3508 3640
+ 3508 1
+ 3632 3687
= 3686 3688
* 123 927
+ 3690 8
+ 3690 1
+ 5 3692
= 3691 3693
all 3694
spec 34 3498 860
spec 3695 3626 3696
spec 3689 424 3697
+ 3498 3669
+ 681 3632
+ 3508 3700
= 3701 3687
refl 3699
law 3703
subst 3702 3669 3630 3670 3704
+ 3682 1
+ 3508 1050
= 3706 3707
+ 3690 5
+ 3709 1
= 3710 3691
all 3711
spec 23 3498 860
spec 3712 424 3713
spec 3708 3626 3714
subst 3684 3699 3685 3705 3715
subst 3684 3685 3628 3698 3716
+ 3627 1313
+ 3682 1499
= 3719 3706
refl 3718
law 3721
subst 3720 1313 3626 3672 3722
+ 1 1499
= 3488 3724
= 3487 1
= 3487 1050
refl 3485
law 3728
subst 3727 1920 3498 3550 3729
subst 3726 3636 3627 3645 3730
refl 3486
law 3732
subst 3725 3485 3627 3731 3733
subst 3489 3718 3681 3723 3734
subst 3489 3681 3628 3717 3735
subst 3489 3628 3490 3680 3736
subst 3489 3490 3474 3625 3737
= 3483 3724
refl 3480
law 3740
subst 3739 3479 3485 860 3741
subst 3484 3486 3474 3738 3742
* 108 758
+ 3744 681
+ 3626 3745
= 1 3483
+ 3745 3626
* 123 910
+ 3749 758
+ 3750 3632
= 3751 1
+ 3626 681
+ 3744 3753
+ 3749 3640
+ 3749 1
+ 3632 3756
= 3755 3757
* 424 927
+ 3759 8
+ 3759 1
+ 5 3761
= 3760 3762
all 3763
spec 34 3744 860
spec 3764 3626 3765
spec 3758 681 3766
+ 681 3626
+ 3744 3768
+ 758 3632
+ 3749 3770
= 3771 3756
+ 1 758
= 1085 3773
spec 15 681 860
spec 3774 3626 3775
refl 3769
law 3777
subst 3772 3768 3753 3776 3778
+ 3750 1
+ 3749 1085
= 3780 3781
+ 3759 5
+ 3783 1
= 3784 3760
all 3785
spec 23 3744 860
spec 3786 681 3787
spec 3782 3626 3788
subst 3752 3769 3754 3779 3789
subst 3752 3754 3746 3767 3790
+ 3745 1313
+ 3750 1499
= 3793 3780
refl 3792
law 3795
subst 3794 1313 3626 3672 3796
= 3482 1
+ 681 3744
spec 3774 3744 3775
= 3482 1085
spec 3548 108 3549
refl 3479
law 3803
subst 3801 3478 3744 3802 3804
subst 3798 3799 3745 3800 3805
subst 3739 3479 3745 3806 3741
subst 3484 3792 3748 3797 3807
subst 3484 3748 3746 3791 3808
subst 3747 3480 3746 3809 3741
+ 3626 3744
+ 681 3811
+ 3632 3749
+ 758 3813
= 3814 1
+ 3626 3799
+ 758 3749
+ 3632 3817
= 3818 3640
refl 3816
law 3820
subst 3819 3799 3745 3800 3821
+ 758 3640
+ 3632 1085
= 3823 3824
+ 910 8
+ 910 1
+ 5 3827
= 3826 3828
all 3829
spec 34 681 860
spec 3830 3626 3831
spec 3825 3744 3832
subst 3815 3816 3746 3822 3833
= 3465 1085
= 3464 1
* 758 576
* 910 514
= 3838 1
+ 1313 3478
+ 1499 3481
= 3841 1
+ 3626 3478
+ 3632 3481
= 3844 3640
refl 3843
law 3846
subst 3845 3478 3744 3802 3847
+ 1 3481
= 3841 3849
refl 3840
law 3851
subst 3850 1313 3626 3672 3852
subst 3842 3843 3811 3848 3853
* 910 25
+ 1499 1230
= 3855 3856
spec 3565 5 3566
spec 3857 108 3858
subst 3839 3840 3811 3854 3859
= 3464 1230
spec 2097 5 2098
refl 3471
law 3863
subst 3861 131 576 3862 3864
subst 3836 3837 3811 3860 3865
refl 3472
law 3867
subst 3835 3471 3811 3866 3868
subst 3477 3812 3746 3834 3869
subst 3477 3746 3480 3810 3870
subst 3477 3480 3474 3743 3871
mp 3475 3476 3872
intro 3873
mp 3469 3470 3874
intro 3875
mp 3463 860 3876
intro 3877
gen 3878
mp 3443 860 3879
intro 3880
dne 3881
mp 3454 860 3882
intro 3883
gen 3884
mp 3446 860 3885
intro 3886
dne 3887
mp 3321 860 3888
intro 3889
gen 3890
mp 531 860 3891
intro 3892
dne 3893
mp 3314 860 3894
intro 3895
gen 3896
mp 534 860 3897
intro 3898
dne 3899
intro 3900
intro 3901
gen 3902
gen 3903
gen 3904
gen 3905
mp 617 3440 3906
intro 3907
= 8 108
imp 3909 80
all 3910
imp 3911 80
imp 3912 466
imp 117 3913
spec 210 5 860
spec 3914 1 3915
+ 5 123
= 445 3917
imp 3918 80
all 3919
imp 3920 80
imp 3921 117
imp 611 3922
+ 5 424
= 165 3924
imp 3925 80
all 3926
imp 3927 80
imp 3928 104
imp 2914 3929
all 3930
spec 584 17 860
spec 3931 5 3932
spec 3923 1 3933
mp 408 3934 860
= 109 576
imp 3936 80
all 3937
imp 3938 80
= 124 5
imp 3940 80
all 3941
imp 3942 80
= 445 5
imp 3944 80
all 3945
imp 3946 80
imp 3943 3947
imp 2369 3948
= 423 17
imp 3950 80
all 3951
imp 3952 80
= 423 5
imp 3954 80
all 3955
imp 3956 80
imp 104 3957
imp 3953 3958
all 3959
spec 121 6 860
spec 3960 17 3961
spec 3949 42 3962
mp 589 3963 860
spec 3937 1 860
mp 2207 3965 3573
intro 3966
mp 3939 3964 3967
mp 580 3935 3968
mp 104 3916 3969
= 7 517
imp 3971 80
all 3972
imp 3973 80
= 165 3917
imp 3975 80
all 3976
imp 3977 80
imp 3978 104
imp 604 3979
spec 3931 1 3932
spec 3980 5 3981
+ 123 518
= 2264 3983
imp 3984 80
all 3985
imp 3986 80
imp 3987 80
all 3988
imp 3989 80
imp 611 3990
= 3128 3307
imp 3992 80
all 3993
imp 3994 80
imp 3995 80
all 3996
imp 3997 80
imp 2914 3998
all 3999
spec 420 17 860
spec 4000 5 4001
spec 3991 1 4002
mp 408 4003 860
mp 417 3982 4004
= 109 517
imp 4006 80
all 4007
imp 4008 80
imp 3943 182
imp 2610 4010
= 445 17
imp 4012 80
all 4013
imp 4014 80
imp 104 3947
imp 4015 4016
all 4017
spec 121 189 860
spec 4018 17 4019
spec 4011 2177 4020
mp 257 4021 860
= 18 2177
spec 4007 5 860
spec 3571 5 3572
mp 4023 4024 4025
intro 4026
mp 4009 4022 4027
mp 3974 4005 4028
mp 200 3970 4029
intro 4030
intro 4031
intro 4032
gen 4033
gen 4034
gen 4035
mp 595 3908 4036
intro 4037
= 165 17
imp 4039 80
all 4040
imp 4041 80
spec 177 5 860
+ 576 1
= 4044 17
imp 4045 80
all 4046
imp 4047 80
= 445 514
imp 4049 80
all 4050
imp 4051 80
+ 514 1
= 4053 5
imp 4054 80
all 4055
imp 4056 80
imp 4057 3947
imp 4052 4058
spec 3960 42 3961
spec 4059 5 4060
mp 580 4061 860
imp 182 4057
imp 604 4063
+ 17 424
+ 4065 1
= 4066 5
imp 4067 80
all 4068
imp 4069 80
imp 182 4070
imp 2914 4071
all 4072
spec 574 17 860
spec 4073 1 4074
spec 4064 5 4075
mp 417 4076 4004
imp 117 80
imp 4078 257
spec 217 5 860
spec 4079 1 4080
mp 196 4081 860
mp 215 4077 4082
mp 4048 4062 4083
mp 4042 4043 4084
intro 4085
dne 4086
intro 4087
intro 4088
gen 4089
gen 4090
gen 4091
mp 585 4038 4092
intro 4093
= 25 164
imp 4095 80
all 4096
imp 4097 80
= 109 235
imp 4099 80
all 4100
imp 4101 80
imp 3947 117
imp 4102 4103
= 124 17
imp 4105 80
all 4106
imp 4107 80
imp 104 3943
imp 4108 4109
all 4110
spec 121 5 860
spec 4111 6 4112
spec 4104 1 4113
spec 98 5 860
mp 4098 4114 4115
mp 182 4116 860
+ 108 123
+ 4118 1
= 4119 17
imp 4120 80
all 4121
imp 4122 80
= 155 17
imp 4124 80
all 4125
imp 4126 80
= 4119 131
imp 4128 80
all 4129
imp 4130 80
+ 123 424
+ 4132 1
= 4133 129
imp 4134 80
all 4135
imp 4136 80
= 130 5
imp 4138 80
all 4139
imp 4140 80
= 4133 5
imp 4142 80
all 4143
imp 4144 80
imp 4141 4145
imp 4137 4146
+ 424 681
+ 4148 1
= 4149 17
imp 4150 80
all 4151
imp 4152 80
= 4149 5
imp 4154 80
all 4155
imp 4156 80
imp 104 4157
imp 4153 4158
all 4159
spec 121 517 860
spec 4160 25 4161
spec 4147 5 4162
= 109 108
imp 4164 80
all 4165
imp 4166 80
= 124 123
imp 4168 80
all 4169
imp 4170 80
= 1045 5
imp 4172 80
all 4173
imp 4174 80
+ 123 5
= 4133 4176
imp 4177 80
all 4178
imp 4179 80
imp 4175 4180
imp 4171 4181
= 1045 424
imp 4183 80
all 4184
imp 4185 80
+ 424 17
+ 4187 1
+ 424 5
= 4188 4189
imp 4190 80
all 4191
imp 4192 80
imp 104 4193
imp 4186 4194
all 4195
= 1050 108
imp 4197 80
all 4198
imp 4199 80
+ 681 17
+ 4201 1
= 4202 131
imp 4203 80
all 4204
imp 4205 80
imp 104 4206
imp 4200 4207
all 4208
all 4209
spec 140 17 860
spec 4210 17 4211
spec 4196 108 4212
spec 4182 1 4213
spec 88 17 860
mp 4167 4214 4215
= 518 5
imp 4217 80
all 4218
imp 4219 80
imp 188 4175
imp 4220 4221
spec 512 108 860
spec 4222 1 4223
+ 129 518
= 527 4225
imp 4226 80
all 4227
imp 4228 80
imp 4229 80
all 4230
imp 4231 80
imp 4232 2550
imp 2550 4232
imp 4234 80
imp 4233 4235
+ 4187 684
= 683 4237
imp 4238 80
all 4239
imp 4240 80
imp 4241 80
all 4242
imp 4243 80
imp 4244 4220
imp 4220 4244
imp 4246 80
imp 4245 4247
imp 4248 80
+ 549 983
= 3136 4250
imp 4251 80
all 4252
imp 4253 80
imp 4254 80
all 4255
imp 4256 80
= 684 5
imp 4258 80
all 4259
imp 4260 80
imp 4257 4261
imp 4261 4257
imp 4263 80
imp 4262 4264
imp 4265 80
all 4266
spec 564 108 860
spec 4267 17 4268
spec 4249 1 4269
mp 4233 860 860
intro 4271
intro 4272
mp 4236 4270 4273
intro 4274
dne 4275
= 1 131
refl 25
law 4278
subst 4277 25 5 860 4279
subst 2953 5 25 4280 860
mp 4232 4276 4281
mp 2550 4224 4282
mp 188 4283 860
mp 3943 4216 4284
mp 4131 4163 4285
= 131 1
imp 4287 4141
spec 106 25 860
spec 4288 5 4289
mp 101 4290 860
mp 4127 4286 4291
intro 4292
= 108 1
imp 4294 80
imp 3957 4295
spec 185 17 860
spec 4296 5 4297
mp 4015 4298 860
= 3370 1
= 3370 109
subst 1178 1 0 860 1852
refl 3359
law 4303
subst 4301 0 1 4302 4304
subst 4300 25 5 860 4305
= 1 3370
subst 4307 3359 17 3361 4304
subst 4294 3359 5 4306 4308
mp 37 4299 4309
intro 4310
mp 188 4293 4311
mp 4123 860 4312
intro 4313
gen 4314
mp 103 4117 4315
intro 4316
dne 4317
intro 4318
intro 4319
gen 4320
gen 4321
gen 4322
mp 575 4094 4323
intro 4324
imp 2557 2550
spec 396 17 860
spec 4326 1 4327
+ 549 398
+ 3370 400
= 4329 4330
imp 4331 80
all 4332
imp 4333 80
imp 4334 80
all 4335
imp 4336 80
+ 517 515
+ 3359 518
= 4338 4339
imp 4340 80
all 4341
imp 4342 80
imp 4343 80
all 4344
imp 4345 80
= 596 2383
imp 4347 80
all 4348
imp 4349 80
imp 4350 80
all 4351
imp 4352 80
imp 4346 4353
+ 514 682
+ 517 684
= 4355 4356
imp 4357 80
all 4358
imp 4359 80
imp 4360 80
all 4361
imp 4362 80
= 3080 3307
imp 4364 80
all 4365
imp 4366 80
imp 4367 80
all 4368
imp 4369 80
imp 4363 4370
all 4371
+ 514 1313
+ 517 983
= 4373 4374
imp 4375 80
all 4376
imp 4377 80
imp 4378 80
all 4379
imp 4380 80
= 2915 3144
imp 4382 80
all 4383
imp 4384 80
imp 4385 80
all 4386
imp 4387 80
imp 4381 4388
all 4389
all 4390
spec 539 17 860
spec 4391 1 4392
spec 4372 0 4393
spec 4354 5 4394
+ 815 515
= 4396 597
imp 4397 80
all 4398
imp 4399 80
imp 4400 80
all 4401
imp 4402 80
+ 5 0
= 1 3359
add0 5
law 4406
refl 4404
law 4408
subst 4405 4404 5 4407 4409
refl 8
law 4411
spec 3991 8 4002
mp 557 4413 860
subst 3990 8 8 4412 4414
subst 4403 5 4404 4410 4415
mp 4337 4395 4416
mp 2252 4328 4417
intro 4418
mp 558 860 4419
= 4329 410
imp 4421 80
all 4422
imp 4423 80
imp 4424 80
all 4425
imp 4426 80
+ 815 518
= 2264 4428
imp 4429 80
all 4430
imp 4431 80
imp 4432 80
all 4433
imp 4434 80
imp 4403 4435
spec 4000 8 4001
spec 4436 5 4437
+ 123 0
+ 4439 518
= 2264 4440
imp 4441 80
all 4442
imp 4443 80
imp 4444 80
all 4445
imp 4446 80
imp 4353 4346
imp 4370 4363
all 4449
imp 4388 4381
all 4451
all 4452
spec 544 17 860
spec 4453 1 4454
spec 4450 0 4455
spec 4448 5 4456
spec 2558 1 2559
mp 371 4458 860
mp 2252 4457 4459
subst 4447 8 8 4412 4460
subst 4403 4404 5 4407 4461
mp 4427 4438 4462
intro 4463
mp 559 4420 4464
intro 4465
gen 4466
gen 4467
gen 4468
mp 565 4325 4469
intro 4470
= 399 2245
imp 4472 80
all 4473
imp 4474 80
imp 4475 80
all 4476
imp 4477 80
* 108 0
+ 17 4479
= 4480 383
imp 4481 80
all 4482
imp 4483 80
spec 4476 0 860
+ 0 67
= 3421 4486
spec 4482 1 860
= 4480 1
= 144 1
* 1 17
+ 0 144
= 1 4492
= 4492 1
+ 0 4491
spec 3 4491 860
= 4492 2
* 1 108
= 317 4498
spec 63 17 860
spec 4499 1 4500
refl 4486
law 4502
subst 4497 67 4491 4501 4503
subst 4494 4495 4491 4496 4504
subst 4493 4486 4491 4505 4503
subst 4490 4491 4486 4506 4501
= 1 144
refl 67
law 4509
subst 4508 67 5 860 4510
subst 466 67 4486 4507 4511
= 4480 25
mul0 17
law 4514
refl 3421
law 4516
subst 4513 2641 0 4515 4517
subst 4489 4404 5 4407 4518
subst 4489 5 4486 4512 4519
mp 4487 4488 4520
intro 4521
mp 4484 4485 4522
intro 4523
mp 4478 860 4524
intro 4525
gen 4526
mp 393 860 4527
intro 4528
dne 4529
intro 4530
gen 4531
gen 4532
mp 548 4471 4533
intro 4534
+ 108 424
+ 4536 682
+ 4118 684
= 4537 4538
imp 4539 80
all 4540
imp 4541 80
imp 4542 80
all 4543
imp 4544 80
+ 123 681
+ 4546 1313
+ 4132 983
= 4547 4548
imp 4549 80
all 4550
imp 4551 80
imp 4552 80
all 4553
imp 4554 80
+ 4536 1333
= 4556 4538
imp 4557 80
all 4558
imp 4559 80
spec 4553 5 860
spec 4558 1 860
= 4556 1
+ 17 527
+ 424 1333
+ 108 4565
= 4566 1
+ 17 528
+ 108 3080
= 4569 1
+ 2134 517
+ 4118 682
= 1 4572
= 4572 1
+ 517 2134
* 5 681
+ 4118 4576
= 4577 1
+ 2134 108
+ 17 4579
+ 4576 1
+ 108 4581
+ 4576 109
= 4582 4583
+ 123 8
+ 5 124
= 4585 4586
all 4587
spec 34 17 860
spec 4588 2134 4589
spec 4584 108 4590
+ 108 2134
+ 17 4592
+ 123 4576
+ 108 4594
= 4595 109
spec 2097 2134 2098
refl 4593
law 4598
subst 4596 4592 4579 4597 4599
+ 108 124
= 4119 4601
+ 4176 1
= 4603 4585
all 4604
spec 23 17 860
spec 4605 108 4606
spec 4602 2134 4607
subst 4578 4593 4580 4600 4608
subst 4578 4580 4571 4591 4609
= 4572 4119
* 1 681
= 684 4612
spec 63 424 860
spec 4613 1 4614
refl 519
law 4616
subst 4611 518 2134 4615 4617
subst 4574 4575 4571 4610 4618
subst 4573 519 4571 4619 4617
= 4569 109
= 3080 1
= 3080 124
refl 528
law 4624
subst 4623 518 2134 4615 4625
subst 4622 4592 4579 4597 4626
refl 4568
law 4628
subst 4621 528 4579 4627 4629
subst 4570 4580 4571 4591 4630
subst 4570 4571 519 4620 4631
= 4566 109
refl 4564
law 4634
subst 4633 527 528 860 4635
subst 4567 4568 519 4632 4636
+ 2067 514
= 1 4566
+ 2067 123
+ 17 4640
+ 2158 1
+ 108 4642
+ 2158 109
= 4643 4644
spec 4588 2067 4589
spec 4645 123 4646
= 4565 1
+ 123 2067
spec 3519 2067 3520
= 4565 1045
spec 4613 5 4614
refl 527
law 4653
subst 4651 515 2067 4652 4654
subst 4648 4649 4640 4650 4655
subst 4633 527 4640 4656 4635
subst 4567 4641 4638 4647 4657
subst 4639 4564 4638 4658 4635
+ 514 2067
+ 4536 2158
= 4661 1
+ 17 4649
+ 424 2158
+ 108 4664
= 4665 109
refl 4663
law 4667
subst 4666 4649 4640 4650 4668
+ 4536 1
+ 108 1045
= 4670 4671
spec 4605 123 4606
spec 4672 2067 4673
subst 4662 4663 4641 4669 4674
subst 4662 4641 4638 4647 4675
= 4556 4670
refl 516
law 4678
subst 4677 515 2067 4652 4679
subst 4563 4660 4638 4676 4680
subst 4563 4638 4564 4659 4681
subst 4563 4564 519 4637 4682
mp 520 4562 4683
intro 4684
mp 4560 4561 4685
intro 4686
mp 4555 860 4687
intro 4688
gen 4689
mp 531 860 4690
intro 4691
dne 4692
mp 4545 860 4693
intro 4694
gen 4695
mp 534 860 4696
intro 4697
dne 4698
intro 4699
gen 4700
gen 4701
gen 4702
gen 4703
mp 545 4535 4704
intro 4705
= 4565 685
imp 4707 80
all 4708
imp 4709 80
spec 3093 5 860
spec 4708 1 860
= 4564 4568
+ 1 4565
+ 1 3080
= 4714 4715
= 4565 3080
imp 4716 4717
+ 1 3479
= 4719 13
= 3479 5
imp 4720 4721
all 4722
spec 46 527 860
spec 4723 528 4724
spec 4718 17 4725
= 1 4569
subst 4727 4568 4571 4631 4629
subst 4574 4571 4568 4728 4619
subst 4563 519 4568 4729 860
= 1 4556
subst 4731 516 4638 4681 4679
subst 4567 4638 516 4732 4658
subst 4567 516 4568 4730 4733
mp 4713 4726 4734
mp 529 4712 4735
intro 4736
mp 4710 4711 4737
intro 4738
mp 3095 860 4739
intro 4740
gen 4741
mp 522 860 4742
intro 4743
dne 4744
mp 692 860 4745
intro 4746
gen 4747
mp 525 860 4748
intro 4749
dne 4750
intro 4751
gen 4752
gen 4753
gen 4754
gen 4755
mp 540 4706 4756
intro 4757
+ 144 1
= 4759 17
imp 4760 80
all 4761
imp 4762 80
= 109 144
imp 4764 80
all 4765
imp 4766 80
= 124 142
imp 4768 80
all 4769
imp 4770 80
= 143 5
imp 4772 80
all 4773
imp 4774 80
imp 4775 3943
imp 4771 4776
= 1045 17
imp 4778 80
all 4779
imp 4780 80
imp 104 4175
imp 4781 4782
all 4783
spec 121 17 860
spec 4784 67 4785
spec 4777 5 4786
= 124 398
imp 4788 80
all 4789
imp 4790 80
imp 227 4791
spec 508 17 860
spec 4792 1 4793
spec 2814 1 2815
spec 93 1 860
mp 93 4795 4796
subst 187 0 1 860 2633
mp 187 860 4798
intro 4799
mp 2812 4797 4800
mp 227 4794 4801
mp 4767 4787 4802
imp 4490 4775
spec 106 67 860
spec 4804 5 4805
mp 391 4806 860
mp 4763 4803 4807
intro 4808
= 144 317
subst 4810 1 0 860 4510
subst 4490 2641 0 4515 4811
subst 466 67 0 4812 4511
mp 273 860 4813
intro 4814
mp 188 4809 4815
mp 113 860 4816
intro 4817
gen 4818
mp 393 860 4819
intro 4820
dne 4821
intro 4822
intro 4823
gen 4824
gen 4825
mp 513 4758 4826
intro 4827
* 17 51
+ 4829 1
= 4830 66
imp 4831 80
all 4832
imp 4833 80
= 25 4829
imp 4835 80
all 4836
imp 4837 80
* 108 51
= 109 4839
imp 4840 80
all 4841
imp 4842 80
+ 4839 1
= 4844 5
imp 4845 80
all 4846
imp 4847 80
imp 4848 117
imp 4843 4849
* 5 51
spec 4111 4851 4112
spec 4850 56 4852
= 5 4851
imp 466 117
spec 106 5 860
spec 4855 4851 4856
= 1 4829
spec 53 5 860
refl 4851
law 4860
subst 4858 4851 5 4859 4861
mp 4854 4857 4862
mp 4838 4853 4863
= 25 17
imp 4865 80
all 4866
imp 4867 80
= 4844 144
imp 4869 80
all 4870
imp 4871 80
imp 227 4872
imp 4167 4873
= 143 398
imp 4875 80
all 4876
imp 4877 80
imp 104 4878
imp 4171 4879
all 4880
= 1045 108
imp 4882 80
all 4883
imp 4884 80
= 790 144
imp 4886 80
all 4887
imp 4888 80
imp 104 4889
imp 4885 4890
all 4891
all 4892
spec 153 5 860
spec 4893 5 4894
spec 4881 51 4895
spec 4874 1 4896
spec 88 5 860
mp 4868 4897 4898
mp 227 4899 860
mp 4834 4864 4900
intro 4901
gen 4902
gen 4903
mp 509 4828 4904
intro 4905
= 4759 123
imp 4907 80
imp 282 4908
imp 4909 80
imp 4910 80
all 4911
imp 4912 80
imp 278 4913
imp 4914 80
imp 2318 4915
imp 4916 80
imp 4917 80
all 4918
= 258 424
imp 4920 80
imp 257 4921
imp 4922 80
imp 4923 80
all 4924
imp 4925 80
imp 305 4926
imp 4927 80
imp 301 4928
imp 4929 80
imp 4930 80
all 4931
imp 4932 80
spec 313 17 860
spec 4933 5 4934
= 399 2277
imp 4936 80
all 4937
imp 4938 80
imp 4939 80
all 4940
imp 4941 80
spec 4940 1 860
+ 108 2641
= 3422 4944
spec 493 0 860
= 382 1
+ 144 17
= 4948 1
+ 123 4479
= 1 4950
= 4950 1
= 4950 124
refl 4944
law 4954
subst 4953 2641 0 4515 4955
subst 4952 3370 108 3372 4956
subst 4951 4944 108 4957 4955
= 143 424
imp 4959 80
imp 459 4960
imp 4961 80
imp 4962 80
all 4963
imp 4964 80
imp 868 4965
imp 4966 80
imp 2606 4967
imp 4968 80
imp 863 2286
= 2337 424
imp 4971 80
all 4972
imp 4973 80
imp 4974 80
imp 282 4975
imp 4976 80
imp 868 4977
imp 4978 80
imp 4970 4979
imp 4980 80
imp 4981 4907
imp 4969 4982
= 790 681
imp 4984 80
imp 788 4985
imp 4986 80
imp 4987 80
all 4988
imp 4989 80
imp 651 4990
imp 4991 80
imp 784 4992
imp 4993 80
imp 645 3052
= 669 681
imp 4996 80
all 4997
imp 4998 80
imp 4999 80
imp 459 5000
imp 5001 80
imp 651 5002
imp 5003 80
imp 4995 5004
imp 5005 80
imp 5006 461
imp 4994 5007
all 5008
= 284 758
imp 5010 80
imp 282 5011
imp 5012 80
imp 5013 80
all 5014
imp 5015 80
imp 278 5016
imp 5017 80
imp 274 5018
imp 5019 80
imp 272 1904
= 318 758
imp 5022 80
all 5023
imp 5024 80
imp 5025 80
imp 257 5026
imp 5027 80
imp 278 5028
imp 5029 80
imp 5021 5030
imp 5031 80
= 258 681
imp 5032 5033
imp 5020 5034
all 5035
all 5036
spec 489 108 860
spec 5037 17 5038
spec 5009 1 5039
spec 4983 5 5040
mp 4917 5041 860
mp 717 5042 860
subst 4949 108 4944 4958 5043
+ 4491 5
= 1 4948
= 4948 42
refl 337
law 5048
subst 5047 67 4491 4501 5049
subst 5046 337 5045 5050 5049
+ 5 4491
spec 2207 4491 2208
= 382 25
refl 3422
law 5055
subst 5054 67 4491 4501 5056
subst 4947 5052 5045 5053 5057
subst 4947 5045 337 5051 5058
subst 4947 337 4944 5044 5059
mp 4945 4946 5060
intro 5061
mp 495 4943 5062
intro 5063
mp 4942 860 5064
intro 5065
gen 5066
mp 4919 4935 5067
intro 5068
dne 5069
intro 5070
gen 5071
gen 5072
gen 5073
mp 502 4906 5074
intro 5075
imp 863 272
+ 450 1
= 5078 424
imp 5079 80
imp 459 5080
imp 5081 80
imp 5082 80
all 5083
imp 5084 80
imp 868 5085
imp 5086 80
imp 5077 5087
imp 5088 80
imp 4981 288
imp 5089 5090
imp 868 5091
imp 5006 464
imp 4994 5093
imp 651 5094
all 5095
imp 5033 80
imp 257 5097
imp 5098 80
imp 5032 5099
imp 5020 5100
imp 278 5101
all 5102
all 5103
spec 483 108 860
spec 5104 17 5105
spec 5096 5 5106
spec 5092 1 5107
mp 278 5108 2871
mp 295 5109 860
mp 329 5110 860
mp 259 860 860
intro 5112
intro 5113
mp 261 5111 5114
intro 5115
dne 5116
mp 259 860 5117
intro 5118
+ 283 5
= 5120 1
spec 3 1 860
= 5120 13
= 283 1
= 283 4491
refl 66
law 5126
subst 5125 17 0 860 5127
subst 5124 628 0 3374 5128
refl 258
law 5130
subst 5123 66 0 5129 5131
subst 5121 2 1 5122 5132
subst 5121 1 108 2882 5133
mp 259 860 5134
intro 5135
mp 2668 5119 5136
intro 5137
dne 5138
intro 5139
intro 5140
gen 5141
gen 5142
gen 5143
gen 5144
mp 490 5076 5145
intro 5146
mp 292 860 860
intro 5148
intro 5149
mp 294 860 5150
intro 5151
dne 5152
mp 278 5153 860
= 5120 123
imp 5155 80
imp 2610 5156
imp 5157 80
* 424 123
+ 5159 1
= 5160 681
imp 5161 80
imp 788 5162
imp 5163 80
= 5 17
imp 5165 80
imp 4294 5166
+ 450 5
= 5168 424
imp 5169 80
imp 655 5170
imp 5171 80
+ 5159 17
= 5173 681
imp 5174 80
imp 2927 5175
imp 5176 80
imp 807 2722
imp 5177 5178
= 423 758
imp 5180 80
all 5181
imp 5182 80
* 681 424
+ 5184 108
= 5185 758
imp 5186 80
imp 5183 5187
imp 5188 80
= 424 5
imp 5190 4295
imp 5191 80
imp 2704 5192
imp 5189 5193
all 5194
* 758 681
+ 5196 17
= 5197 910
imp 5198 80
imp 2714 5199
imp 5200 80
= 681 5
imp 5202 467
imp 5203 80
imp 1432 5204
imp 5201 5205
all 5206
all 5207
spec 2737 108 2753
spec 5208 5 5209
spec 5195 1 5210
spec 5179 17 5211
mp 5172 5212 860
mp 2680 5213 860
mp 5165 860 860
intro 5215
intro 5216
mp 5167 5214 5217
intro 5218
dne 5219
subst 5164 5 17 5220 860
intro 5221
mp 2680 5222 2769
mp 455 860 5223
intro 5224
gen 5225
mp 2673 860 5226
intro 5227
dne 5228
intro 5229
mp 2674 5230 2783
intro 5231
mp 2610 5232 2791
intro 5233
mp 868 2804 860
mp 2677 5234 5235
intro 5236
mp 285 860 860
intro 5238
intro 5239
mp 287 860 5240
intro 5241
dne 5242
mp 285 5237 5243
intro 5244
mp 282 860 860
intro 5246
intro 5247
mp 287 860 5248
intro 5249
dne 5250
mp 282 5245 5251
intro 5252
mp 288 5253 860
mp 5158 860 5254
intro 5255
gen 5256
mp 290 5154 5257
intro 5258
dne 5259
intro 5260
intro 5261
intro 5262
gen 5263
gen 5264
gen 5265
gen 5266
mp 484 5147 5267
intro 5268
= 424 189
imp 5270 80
all 5271
spec 228 123 860
= 223 235
imp 5274 80
all 5275
imp 5276 80
= 223 422
imp 5278 80
all 5279
imp 5280 80
imp 3957 227
imp 5281 5282
imp 104 227
imp 305 5284
all 5285
spec 121 51 860
spec 5286 164 5287
spec 5283 123 5288
imp 93 233
spec 171 0 860
spec 5290 17 5291
mp 2864 5292 2866
mp 5277 5289 5293
intro 2767
intro 5295
mp 454 860 5296
intro 5297
dne 5298
mp 449 5294 5299
mp 651 5273 5300
= 123 17
imp 465 80
imp 5302 5303
imp 5304 80
= 423 6
imp 5306 80
all 5307
imp 5308 80
* 189 123
+ 5310 108
= 5311 681
imp 5312 80
imp 5309 5313
imp 5314 80
* 189 17
+ 5316 5
= 5317 681
imp 5318 80
imp 169 5319
imp 5320 80
= 109 424
imp 5322 80
all 5323
imp 5324 80
spec 1061 17 1062
= 445 164
imp 5327 80
all 5328
imp 5329 80
* 6 108
+ 5331 17
= 5332 758
+ 55 123
= 5334 758
= 8 123
imp 5336 80
all 5337
imp 5338 80
imp 5335 5339
imp 5333 5340
imp 5330 5341
= 423 235
imp 5343 80
all 5344
imp 5345 80
* 164 5
+ 5347 108
= 5348 910
* 164 1
+ 5350 424
= 5351 910
imp 5352 200
imp 5349 5353
imp 5346 5354
all 5355
= 955 422
imp 5357 80
all 5358
imp 5359 80
* 235 5
+ 5361 123
= 5362 927
+ 240 17
= 5364 927
imp 5365 200
imp 5363 5366
imp 5360 5367
all 5368
all 5369
= 431 1008
= 434 1008
imp 5372 200
imp 5371 5373
imp 429 5374
all 5375
all 5376
all 5377
= 431 1265
= 434 1265
imp 5380 200
imp 5379 5381
imp 429 5382
all 5383
all 5384
all 5385
all 5386
spec 443 681 860
spec 5387 1 5388
spec 5378 5 5389
spec 5370 108 5390
spec 5356 17 5391
spec 5342 123 5392
mp 169 5393 860
mp 5318 5394 860
mp 5312 5395 860
mp 4885 5326 5396
= 955 164
imp 5398 80
all 5399
imp 5400 80
* 6 424
+ 5402 123
= 5403 758
+ 55 17
= 5405 758
imp 5406 1058
imp 5404 5407
imp 5401 5408
= 1380 235
imp 5410 80
all 5411
imp 5412 80
+ 5347 424
= 5414 910
+ 5350 108
= 5416 910
imp 5417 200
imp 5415 5418
imp 5413 5419
all 5420
= 1460 422
imp 5422 80
all 5423
imp 5424 80
+ 5361 681
= 5426 927
imp 5427 5366
imp 5425 5428
all 5429
all 5430
spec 5378 108 5389
spec 5431 5 5432
spec 5421 123 5433
spec 5409 17 5434
mp 5309 5435 860
mp 5312 5436 860
mp 5318 5437 860
mp 5325 5397 5438
mp 5302 860 5439
+ 5310 5
= 5311 5441
= 2096 42
imp 5443 5302
= 3518 13
imp 5445 5190
all 5446
spec 46 108 860
spec 5447 5 5448
spec 5444 5310 5449
= 5403 1
= 758 1
= 5332 5405
refl 123
law 5454
subst 3052 123 17 5439 5455
refl 5317
law 5457
subst 5453 17 123 5456 5458
= 1 5332
subst 5460 5317 681 860 5458
subst 5452 5317 5441 5459 5461
subst 5451 681 5441 5462 860
mp 5442 5450 5463
mp 465 5440 5464
intro 5465
intro 5466
mp 5318 860 860
intro 5468
intro 5469
mp 5320 860 5470
intro 5471
dne 5472
mp 5318 5467 5473
intro 5474
mp 169 860 860
intro 5476
intro 5477
mp 5320 860 5478
intro 5479
dne 5480
mp 169 5475 5481
intro 5482
+ 4498 17
= 5484 758
imp 5485 80
imp 3947 5486
imp 5487 80
subst 5488 424 189 860 860
mp 5321 5483 5489
intro 5490
mp 5312 860 860
intro 5492
intro 5493
mp 5314 860 5494
intro 5495
dne 5496
mp 5312 5491 5497
intro 5498
mp 5309 860 860
intro 5500
intro 5501
mp 5314 860 5502
intro 5503
dne 5504
mp 5309 5499 5505
intro 5506
= 955 5
imp 5508 80
all 5509
imp 5510 80
+ 2134 123
= 5512 758
imp 5513 80
imp 5511 5514
imp 5515 80
subst 5516 424 189 860 860
mp 5315 5507 5517
mp 5305 860 5518
intro 5519
gen 5520
mp 5272 5301 5521
intro 5522
dne 5523
intro 5524
intro 5525
gen 5526
gen 5527
gen 5528
gen 5529
gen 5530
gen 5531
mp 477 5269 5532
intro 5533
* 425 17
+ 5535 123
s 5536
+ 5537 1
= 5538 5536
imp 5539 80
all 5540
imp 5541 80
spec 177 431 860
* 425 5
+ 5544 108
+ 5545 1
= 5546 5536
imp 5547 80
all 5548
imp 5549 80
= 5538 5545
imp 5551 80
all 5552
imp 5553 80
* 1379 108
+ 5555 424
s 5556
+ 5557 1
* 1379 17
+ 5559 123
= 5558 5560
imp 5561 80
all 5562
imp 5563 80
+ 5560 1
= 5565 5
imp 5566 80
all 5567
imp 5568 80
= 5558 5
imp 5570 80
all 5571
imp 5572 80
imp 5569 5573
imp 5564 5574
* 1459 123
+ 5576 681
s 5577
+ 5578 1
= 5579 17
imp 5580 80
all 5581
imp 5582 80
= 5579 5
imp 5584 80
all 5585
imp 5586 80
imp 104 5587
imp 5583 5588
all 5589
s 431
spec 121 5591 860
spec 5590 434 5592
spec 5575 431 5593
+ 5535 425
+ 5595 1
= 5596 5545
imp 5597 80
all 5598
imp 5599 80
= 5538 5595
imp 5601 80
all 5602
imp 5603 80
+ 5555 1379
= 5558 5605
imp 5606 80
all 5607
imp 5608 80
+ 5605 1
= 5610 5
imp 5611 80
all 5612
imp 5613 80
imp 5614 5573
imp 5609 5615
+ 430 422
spec 5590 5617 5592
spec 5616 434 5618
+ 5535 422
+ 5620 1
= 5621 5595
imp 5622 80
all 5623
imp 5624 80
= 5538 5620
imp 5626 80
all 5627
imp 5628 80
+ 5555 425
= 5558 5630
imp 5631 80
all 5632
imp 5633 80
+ 5630 1
= 5635 5
imp 5636 80
all 5637
imp 5638 80
imp 5639 5573
imp 5634 5640
+ 430 235
spec 5590 5642 5592
spec 5641 5617 5643
= 5591 5642
= 5537 1
imp 5646 5573
spec 106 5591 860
spec 5647 5642 5648
= 1 5620
addS 430 108
law 5651
refl 5642
law 5653
subst 5650 5642 5591 5652 5654
mp 5645 5649 5655
mp 5629 5644 5656
+ 5535 1
= 5658 5535
imp 5659 80
all 5660
imp 5661 80
+ 5555 1
= 5663 5555
imp 5664 80
all 5665
imp 5666 80
+ 5555 5
= 5635 5668
imp 5669 80
all 5670
imp 5671 80
imp 5511 5672
imp 5667 5673
+ 5576 1
= 5675 5576
imp 5676 80
all 5677
imp 5678 80
+ 5576 17
+ 5680 1
+ 5576 5
= 5681 5682
imp 5683 80
all 5684
imp 5685 80
imp 104 5686
imp 5679 5687
all 5688
* 1551 424
+ 5690 1
= 5691 108
imp 5692 80
all 5693
imp 5694 80
+ 5690 17
+ 5696 1
= 5697 131
imp 5698 80
all 5699
imp 5700 80
imp 104 5701
imp 5695 5702
all 5703
all 5704
spec 140 430 860
spec 5705 430 5706
spec 5689 235 5707
spec 5674 422 5708
spec 88 430 860
mp 5662 5709 5710
mp 429 5711 860
mp 5625 5657 5712
mp 5604 5619 5713
+ 5544 1
= 5715 5545
imp 5716 80
all 5717
imp 5718 80
= 5596 5544
imp 5720 80
all 5721
imp 5722 80
= 5610 5559
imp 5724 80
all 5725
imp 5726 80
+ 5559 1
= 5728 5
imp 5729 80
all 5730
imp 5731 80
imp 5732 5614
imp 5727 5733
+ 5576 1459
+ 5735 1
= 5736 17
imp 5737 80
all 5738
imp 5739 80
= 5736 5
imp 5741 80
all 5742
imp 5743 80
imp 104 5744
imp 5740 5745
all 5746
spec 121 5617 860
spec 5747 433 5748
spec 5734 434 5749
* 425 164
+ 5751 1
= 5752 5544
imp 5753 80
all 5754
imp 5755 80
= 5596 5751
imp 5757 80
all 5758
imp 5759 80
* 1379 235
= 5610 5761
imp 5762 80
all 5763
imp 5764 80
+ 5761 1
= 5766 5
imp 5767 80
all 5768
imp 5769 80
imp 5770 5614
imp 5765 5771
* 422 6
spec 5747 5773 5748
spec 5772 433 5774
= 5617 5773
= 5595 1
imp 5777 5614
spec 106 5617 860
spec 5778 5773 5779
= 1 5751
mulS 422 5
law 5782
refl 5773
law 5784
subst 5781 5773 5617 5783 5785
mp 5776 5780 5786
mp 5760 5775 5787
= 955 425
imp 5789 80
all 5790
imp 5791 80
= 1380 1379
imp 5793 80
all 5794
imp 5795 80
* 1379 5
= 5766 5797
imp 5798 80
all 5799
imp 5800 80
imp 3947 5801
imp 5796 5802
= 1460 1459
imp 5804 80
all 5805
imp 5806 80
* 1459 17
+ 5808 1
* 1459 5
= 5809 5810
imp 5811 80
all 5812
imp 5813 80
imp 104 5814
imp 5807 5815
all 5816
= 1552 108
imp 5818 80
all 5819
imp 5820 80
* 1551 17
+ 5822 1
= 5823 144
imp 5824 80
all 5825
imp 5826 80
imp 104 5827
imp 5821 5828
all 5829
all 5830
spec 153 422 860
spec 5831 422 5832
spec 5817 6 5833
spec 5803 1 5834
spec 88 422 860
mp 5792 5835 5836
mp 182 5837 860
mp 5756 5788 5838
mp 5723 5750 5839
= 434 434
spec 5717 17 860
refl 434
law 5843
mp 5841 5842 5844
intro 5845
mp 5719 5840 5846
mp 5600 5714 5847
mp 5554 5594 5848
= 434 431
= 5545 1
imp 5851 5569
spec 106 434 860
spec 5852 431 5853
= 1 5536
refl 431
law 5856
subst 5855 431 424 860 5857
subst 5851 424 431 5858 860
mp 5850 5854 5859
mp 5550 5849 5860
mp 5542 5543 5861
intro 5862
imp 200 80
spec 217 1 860
spec 216 5 5865
mp 5864 5866 860
mp 182 5863 5867
intro 5868
dne 5869
intro 5870
intro 5871
intro 5872
gen 5873
gen 5874
gen 5875
gen 5876
gen 5877
gen 5878
mp 444 5534 5879
intro 5880
= 596 3983
imp 5882 80
all 5883
imp 5884 80
imp 5885 80
all 5886
imp 5887 80
= 3080 2954
imp 5889 80
all 5890
imp 5891 80
imp 5892 80
all 5893
imp 5894 80
spec 5893 1 860
= 401 399
spec 5883 5 860
+ 123 789
= 1 5899
refl 399
law 5901
subst 5900 399 401 860 5902
mp 5897 5898 5903
intro 5904
mp 5885 5896 5905
intro 5906
mp 5895 860 5907
intro 5908
gen 5909
mp 404 860 5910
intro 5911
dne 5912
mp 5888 860 5913
intro 5914
gen 5915
mp 407 860 5916
intro 5917
dne 5918
intro 5919
gen 5920
gen 5921
gen 5922
mp 421 5881 5923
intro 5924
= 400 108
imp 5926 80
all 5927
imp 5928 80
+ 108 142
= 400 5930
imp 5931 80
all 5932
imp 5933 80
= 400 142
imp 5935 80
all 5936
imp 5937 80
= 518 4176
imp 5939 80
all 5940
imp 5941 80
= 518 123
imp 5943 80
all 5944
imp 5945 80
imp 5942 5946
imp 4220 5947
= 684 18
imp 5949 80
all 5950
imp 5951 80
= 684 17
imp 5953 80
all 5954
imp 5955 80
imp 5952 5956
imp 4261 5957
all 5958
spec 380 108 860
spec 5959 17 5960
spec 5948 144 5961
= 144 144
spec 5936 5 860
refl 144
law 5965
mp 5963 5964 5966
intro 5967
mp 5938 5962 5968
= 317 382
spec 5932 1 860
= 398 1
= 1 5930
refl 382
law 5974
subst 5973 382 383 860 5975
+ 0 398
= 1 5977
= 5977 1
+ 0 4498
spec 3 4498 860
= 5977 2
= 400 2057
spec 63 108 860
spec 5983 1 5984
refl 383
law 5986
subst 5982 317 4498 5985 5987
subst 5979 5980 4498 5981 5988
subst 5978 383 4498 5989 5987
subst 5972 4498 383 5990 5985
subst 5972 383 382 5976 5991
mp 5970 5971 5992
intro 5993
mp 5934 5969 5994
mp 5929 860 5995
intro 5996
gen 5997
mp 386 860 5998
intro 5999
dne 6000
mp 363 860 6001
intro 6002
gen 6003
mp 389 860 6004
intro 6005
dne 6006
intro 6007
gen 6008
gen 6009
mp 397 5925 6010
intro 6011
= 317 2177
imp 6013 80
all 6014
imp 6015 80
= 400 17
imp 6017 80
all 6018
imp 6019 80
= 400 18
imp 6021 80
all 6022
imp 6023 80
imp 6024 2550
imp 6020 6025
= 518 17
imp 6027 80
all 6028
imp 6029 80
= 518 18
imp 6031 80
all 6032
imp 6033 80
imp 6034 4220
imp 6030 6035
all 6036
spec 375 17 860
spec 6037 1 6038
spec 6026 5 6039
mp 371 6040 860
subst 2550 8 13 2209 860
mp 6016 6041 6042
intro 6043
intro 6044
gen 6045
gen 6046
gen 6047
mp 381 6012 6048
intro 6049
= 400 549
imp 6051 80
all 6052
= 518 108
imp 6054 80
all 6055
imp 6056 80
+ 815 1
= 6058 123
imp 6059 80
all 6060
imp 6061 80
refl 17
law 6063
subst 315 17 0 860 6064
spec 83 123 860
subst 4261 0 17 6065 6066
intro 6067
= 109 0
imp 6069 80
all 6070
imp 6071 80
spec 358 17 860
+ 0 123
= 4119 6074
imp 6075 80
all 6076
imp 6077 80
+ 0 5
= 4603 6079
imp 6080 80
all 6081
imp 6082 80
= 124 0
imp 6084 80
all 6085
imp 6086 80
imp 6083 6087
+ 4189 1
= 6089 18
imp 6090 80
all 6091
imp 6092 80
imp 6093 4781
all 6094
spec 162 17 860
spec 6095 0 6096
spec 6088 108 6097
= 6058 6074
imp 6099 80
all 6100
imp 6101 80
= 4119 815
imp 6103 80
all 6104
imp 6105 80
= 4133 1064
imp 6107 80
all 6108
imp 6109 80
= 1065 5
imp 6111 80
all 6112
imp 6113 80
imp 6114 4145
imp 6110 6115
+ 0 108
spec 4160 549 4161
spec 6116 6117 6118
= 517 549
= 4118 1
imp 6121 4145
spec 106 517 860
spec 6122 549 6123
= 1 815
refl 549
law 6126
subst 6125 549 517 2099 6127
mp 6120 6124 6128
mp 6106 6119 6129
= 124 6074
imp 6131 80
all 6132
imp 6133 80
= 1065 424
imp 6135 80
all 6136
imp 6137 80
imp 4175 6114
imp 6138 6139
= 1078 17
imp 6141 80
all 6142
imp 6143 80
imp 104 1082
imp 6144 6145
all 6146
spec 121 549 860
spec 6147 108 6148
spec 6140 6117 6149
mp 6062 6150 860
= 108 6117
imp 2691 4175
spec 106 108 860
spec 6153 6117 6154
= 1 6074
spec 3 108 860
refl 6117
law 6158
subst 6156 6117 108 6157 6159
mp 6152 6155 6160
mp 6134 6151 6161
mp 6102 6130 6162
mp 6078 6098 6163
mp 6072 6073 6164
mp 272 6068 6165
intro 6166
= 803 123
imp 6168 80
all 6169
imp 6170 80
= 6058 515
imp 6172 80
all 6173
imp 6174 80
= 1065 1333
imp 6176 80
all 6177
imp 6178 80
= 1334 5
imp 6180 80
all 6181
imp 6182 80
imp 6183 6114
imp 6179 6184
spec 6147 400 6148
spec 6185 108 6186
= 549 400
= 815 1
imp 6189 6114
spec 106 549 860
spec 6190 400 6191
= 1 515
refl 400
law 6194
subst 6193 400 549 860 6195
mp 6188 6192 6196
mp 6175 6187 6197
= 790 123
imp 6199 80
all 6200
imp 6201 80
= 803 789
imp 6203 80
all 6204
imp 6205 80
= 1334 1347
imp 6207 80
all 6208
imp 6209 80
= 1348 5
imp 6211 80
all 6212
imp 6213 80
imp 6214 6183
imp 6210 6215
+ 3478 1
= 6217 17
imp 6218 80
all 6219
imp 6220 80
= 6217 5
imp 6222 80
all 6223
imp 6224 80
imp 104 6225
imp 6221 6226
all 6227
spec 121 400 860
spec 6228 398 6229
spec 6216 108 6230
= 1050 681
imp 6232 80
all 6233
imp 6234 80
= 1334 682
imp 6236 80
all 6237
imp 6238 80
imp 104 6239
imp 6235 6240
= 1085 758
imp 6242 80
all 6243
imp 6244 80
= 1921 1313
imp 6246 80
all 6247
imp 6248 80
imp 104 6249
imp 6245 6250
all 6251
= 3827 108
imp 6253 80
all 6254
imp 6255 80
= 1500 144
imp 6257 80
all 6258
imp 6259 80
imp 104 6260
imp 6256 6261
all 6262
all 6263
spec 153 123 860
spec 6264 123 6265
spec 6252 1 6266
spec 6241 5 6267
spec 88 123 860
mp 4186 6268 6269
imp 4078 3912
spec 202 5 860
spec 6271 1 6272
mp 196 6273 860
mp 200 6270 6274
mp 6206 6231 6275
= 398 108
= 789 1
imp 6278 6214
spec 106 398 860
spec 6279 108 6280
mp 6277 6281 860
mp 6202 6276 6282
mp 6171 6198 6283
mp 6062 6167 6284
mp 6057 860 6285
intro 6286
= 684 123
imp 6288 80
all 6289
imp 6290 80
spec 6289 1 860
= 3983 815
+ 1 682
= 6294 2096
= 682 123
imp 6295 6296
+ 1 1920
= 6298 13
= 1920 5
imp 6299 6300
all 6301
spec 46 518 860
spec 6302 108 6303
spec 6297 123 6304
= 683 1
+ 789 518
+ 1347 682
= 6308 1
* 424 25
* 681 131
= 6311 1
= 6311 684
refl 6310
law 6314
subst 6313 25 5 860 6315
subst 6312 515 815 860 6316
= 1 6311
+ 1347 684
= 1446 6319
+ 1313 983
= 1532 6321
all 6322
spec 71 424 860
spec 6323 17 6324
spec 6320 1 6325
subst 6318 6310 6307 6326 6315
subst 6309 6310 815 6317 6327
= 683 6294
= 1 1347
refl 789
law 6331
subst 6330 789 123 860 6332
refl 3983
law 6334
subst 6329 123 789 6333 6335
subst 6306 6307 815 6328 6336
mp 6293 6305 6337
mp 6054 6292 6338
intro 6339
mp 6291 860 6340
intro 6341
gen 6342
mp 103 860 6343
intro 6344
dne 6345
mp 6057 860 6346
intro 6347
mp 196 6287 6348
intro 6349
dne 6350
mp 6057 860 6351
intro 6352
gen 6353
mp 6053 860 6354
intro 6355
dne 6356
mp 6020 860 6357
intro 6358
gen 6359
mp 362 860 6360
intro 6361
dne 6362
intro 6363
intro 6364
gen 6365
gen 6366
gen 6367
mp 376 6050 6368
intro 6369
spec 210 1 860
spec 209 0 6371
mp 357 6372 860
mp 93 6373 4796
intro 6374
gen 6375
mp 359 6370 6376
intro 6377
= 258 123
imp 6379 80
imp 257 6380
imp 6381 80
imp 6382 80
all 6383
imp 6384 80
imp 6385 80
all 6386
imp 6387 80
imp 227 6388
spec 270 5 860
spec 6389 1 6390
mp 227 6391 4801
imp 329 80
all 6393
imp 6394 80
imp 4981 80
all 6396
imp 6397 80
spec 6396 1 860
imp 288 4981
imp 464 5006
all 6401
imp 5099 5032
all 6403
all 6404
spec 333 108 860
spec 6405 17 6406
spec 6402 5 6407
spec 6400 1 6408
mp 262 6409 860
mp 329 6399 6410
intro 6411
mp 6398 860 6412
intro 6413
gen 6414
mp 264 860 6415
intro 6416
dne 6417
mp 6395 860 6418
intro 6419
gen 6420
mp 267 6392 6421
intro 6422
dne 6423
mp 351 860 6424
intro 6425
= 5 5
imp 187 6427
+ 56 17
= 6429 17
imp 6430 80
all 6431
imp 6432 80
imp 6433 80
imp 182 6434
imp 6435 80
imp 227 6436
imp 6437 80
imp 6428 6438
imp 6439 80
spec 349 5 860
intro 3339
mp 6428 860 6442
imp 227 2812
spec 185 0 860
spec 6444 1 6445
mp 227 6446 860
mp 2811 6447 4302
intro 6448
dne 6449
intro 6450
mp 6437 6443 6451
intro 6452
mp 6440 6441 6453
intro 6454
mp 351 860 6455
intro 6456
mp 188 6426 6457
intro 6458
dne 6459
gen 6460
gen 6461
mp 353 6378 6462
intro 6463
spec 6444 17 6445
= 223 164
imp 6466 80
all 6467
imp 6468 80
imp 182 227
imp 6469 6470
spec 5286 189 5287
spec 6471 17 6472
spec 5290 1 5291
mp 93 6474 4796
mp 233 6473 6475
mp 257 860 860
intro 6477
intro 6478
mp 261 860 6479
intro 6480
dne 6481
mp 257 6476 6482
mp 278 6465 6483
mp 2859 6484 6065
intro 6485
dne 6486
intro 6487
mp 316 860 6488
mp 257 860 6482
spec 320 5 860
mp 261 860 5114
intro 6492
dne 6493
mp 259 6491 6494
intro 6495
mp 322 6490 6496
intro 6497
intro 6498
mp 326 6489 6499
intro 6500
intro 6501
gen 6502
gen 6503
gen 6504
gen 6505
mp 334 6464 6506
intro 6507
imp 4919 80
imp 464 80
all 6510
imp 6511 80
imp 868 6512
imp 6513 80
imp 864 6514
imp 6515 80
imp 6516 80
all 6517
imp 6518 80
spec 6517 5 860
imp 288 5089
imp 464 4994
all 6522
imp 5099 5020
all 6524
all 6525
spec 299 108 860
spec 6526 17 6527
spec 6523 5 6528
spec 6521 1 6529
mp 262 6530 860
mp 295 6520 6531
intro 6532
mp 6519 860 6533
intro 6534
gen 6535
mp 264 860 6536
intro 6537
dne 6538
mp 6509 860 6539
intro 6540
gen 6541
mp 267 6392 6542
intro 6543
dne 6544
mp 312 860 6545
intro 6546
imp 187 2579
+ 2637 1
= 6549 17
imp 6550 80
imp 215 6551
imp 6552 80
imp 6553 80
all 6554
imp 6555 80
imp 227 6556
imp 6557 80
imp 6548 6558
imp 6559 80
spec 310 0 860
mp 6548 860 2634
mp 6557 6562 6451
intro 6563
mp 6560 6561 6564
intro 6565
mp 312 860 6566
intro 6567
mp 188 6547 6568
intro 6569
dne 6570
gen 6571
gen 6572
mp 314 6508 6573
intro 6574
mp 274 860 6488
spec 289 1 860
mp 262 6577 860
intro 6578
intro 6579
mp 292 6576 6580
intro 6581
intro 6582
gen 6583
gen 6584
gen 6585
gen 6586
mp 300 6575 6587
intro 6588
spec 228 1 860
mp 227 6590 860
imp 4913 80
all 6592
imp 6593 80
imp 4926 80
all 6595
imp 6596 80
subst 335 5 189 860 3339
= 7 164
imp 6599 80
all 6600
imp 6601 80
+ 5350 5
= 6603 123
imp 6604 80
all 6605
imp 6606 80
imp 6607 80
imp 6602 6608
imp 6609 80
imp 6610 80
all 6611
spec 252 1 860
spec 251 17 6613
= 7 422
imp 6615 80
all 6616
imp 6617 80
+ 5361 1
= 6619 424
imp 6620 80
imp 6618 6621
imp 6622 80
imp 6623 80
all 6624
imp 6625 80
imp 6626 80
all 6627
imp 6628 80
= 7 425
imp 6630 80
all 6631
imp 6632 80
+ 430 1
= 6634 681
imp 6635 80
imp 6633 6636
imp 6637 80
imp 6638 80
all 6639
imp 6640 80
imp 6641 80
all 6642
imp 6643 80
spec 6642 1 860
= 165 235
imp 6646 80
all 6647
imp 6648 80
imp 6649 6605
imp 6650 80
spec 6624 5 860
mp 6649 860 860
mp 6604 6653 860
intro 6654
mp 6651 6652 6655
intro 6656
mp 6626 6645 6657
intro 6658
mp 6644 860 6659
intro 6660
gen 6661
mp 6606 860 6662
intro 6663
dne 6664
intro 6665
mp 6607 860 860
intro 6667
intro 6668
mp 6609 860 6669
intro 6670
dne 6671
mp 6607 6666 6672
intro 6673
mp 6602 860 860
intro 6675
intro 6676
mp 6609 860 6677
intro 6678
dne 6679
mp 6602 6674 6680
intro 6681
mp 6610 6682 860
mp 6629 860 6683
intro 6684
gen 6685
mp 6612 6614 6686
intro 6687
dne 6688
subst 6597 189 5 6598 6689
mp 6594 860 6690
intro 6691
gen 6692
mp 192 6591 6693
intro 6694
dne 6695
intro 6696
gen 6697
gen 6698
mp 271 6589 6699
intro 6700
= 241 164
imp 6702 80
all 6703
imp 6704 80
imp 6705 80
imp 239 6706
imp 6707 80
imp 6708 80
all 6709
imp 6710 80
imp 251 6711
all 6712
= 6603 0
imp 6714 80
all 6715
imp 6716 80
imp 6717 80
imp 6602 6718
imp 6719 80
imp 6720 80
all 6721
imp 6722 80
ind 251
+ 55 0
= 6725 0
imp 6726 80
all 6727
imp 6728 80
imp 6729 80
imp 233 6730
imp 6731 80
spec 6721 0 860
spec 233 1 860
mp 233 860 6734
* 189 0
+ 6736 0
= 6737 0
spec 6727 0 860
* 6 0
+ 6740 0
= 6741 1
mul0 189
law 6743
add0 6736
law 6745
subst 6742 6736 0 6744 6746
mp 6738 6739 6747
intro 6748
mp 6729 6735 6749
intro 6750
mp 6732 6733 6751
intro 6752
mp 6723 6724 6753
+ 433 5
= 6755 235
imp 6756 80
all 6757
imp 6758 80
imp 6759 80
imp 6618 6760
imp 6761 80
imp 6762 80
all 6763
imp 6764 80
mp 245 860 860
intro 6766
intro 6767
mp 247 860 6768
intro 6769
dne 6770
* 425 1
+ 6772 5
= 6773 422
imp 6774 80
all 6775
imp 6776 80
imp 6777 80
imp 6633 6778
imp 6779 80
imp 6780 80
all 6781
imp 6782 80
= 6 235
imp 6784 80
s 164
+ 6786 1
= 6787 422
imp 6788 80
all 6789
imp 6790 80
+ 433 164
= 6792 235
imp 6793 80
all 6794
imp 6795 80
imp 6796 80
imp 6791 6797
imp 6798 80
spec 6781 6 860
= 165 422
imp 6801 80
all 6802
imp 6803 80
= 164 1
imp 6805 80
s 235
+ 6807 1
= 6808 5
imp 6809 80
all 6810
imp 6811 80
imp 6806 6812
imp 3947 6813
spec 206 6 860
spec 6814 235 6815
mp 6804 6816 860
mp 6785 6817 860
mp 6791 860 6818
+ 240 6
= 6820 164
spec 6794 1 860
+ 430 164
= 6823 1
s 241
+ 430 17
s 6826
= 6827 189
refl 6825
law 6829
subst 6828 241 17 860 6830
addS 240 5
law 6832
subst 6824 6825 164 6831 6833
mp 6821 6822 6834
intro 6835
mp 6796 6819 6836
intro 6837
mp 6799 6800 6838
intro 6839
mp 6783 860 6840
intro 6841
+ 433 0
= 6843 235
imp 6844 80
all 6845
imp 6846 80
imp 6847 80
imp 5281 6848
imp 6849 80
spec 6781 0 860
spec 233 108 860
mp 5281 860 6852
* 235 189
+ 6854 0
= 6855 164
spec 6845 189 860
+ 5773 0
= 6858 1
+ 240 235
= 5617 1
+ 61 1
+ 61 164
= 6862 6863
= 1 422
= 1 164
refl 6
law 6867
subst 6866 6 235 860 6868
refl 235
law 6870
subst 6865 235 6 6869 6871
+ 55 6
refl 6873
law 6874
subst 6864 6 235 6872 6875
subst 6861 6820 164 6834 6876
mulS 235 1
law 6878
add0 6854
law 6880
subst 6859 6854 6860 6879 6881
subst 6859 6860 164 6877 6882
mp 6856 6857 6883
intro 6884
mp 6847 6853 6885
intro 6886
mp 6850 6851 6887
intro 6888
mp 6783 860 6889
intro 6890
mp 6785 6842 6891
intro 6892
dne 6893
mp 6783 860 6894
intro 6895
gen 6896
mp 244 6771 6897
intro 6898
dne 6899
intro 6900
mp 239 860 860
intro 6902
intro 6903
mp 247 860 6904
intro 6905
dne 6906
mp 239 6901 6907
mp 6765 860 6908
intro 6909
gen 6910
mp 250 860 6911
intro 6912
dne 6913
intro 6914
gen 6915
mp 6713 6754 6916
gen 6917
mp 253 6701 6918
intro 6919
gen 6475
mp 234 6920 6921
intro 6922
spec 194 1 860
mp 188 6924 6449
intro 6925
gen 6926
mp 229 6923 6927
intro 6928
mp 182 860 5867
intro 6930
dne 6931
intro 6932
gen 6933
gen 6934
mp 222 6929 6935
intro 6936
imp 1178 80
spec 206 1 860
spec 205 5 6939
mp 200 6940 6274
spec 4855 1 4856
subst 1178 1 5 860 1852
mp 100 6942 6943
mp 104 860 6944
intro 6945
mp 6938 6941 6946
intro 6947
gen 6948
gen 6949
mp 218 6937 6950
intro 6951
spec 3960 1 3961
spec 4017 5 6953
imp 467 3947
imp 117 6955
spec 206 5 860
spec 6956 1 6957
mp 104 6958 860
mp 183 6959 860
mp 182 6954 6960
mp 200 6961 860
mp 4042 4043 6962
intro 6963
dne 6964
intro 6965
intro 6966
gen 6967
gen 6968
mp 211 6952 6969
intro 6970
mp 188 6924 860
= 423 108
imp 6973 80
all 6974
imp 6975 80
spec 6974 1 860
+ 422 5
= 6978 1
= 1 129
refl 131
law 6981
subst 6980 131 17 860 6982
subst 315 17 131 6983 6064
= 6978 124
+ 51 2132
+ 108 189
+ 123 6
= 1 6988
= 6988 1
+ 108 223
+ 51 5
+ 123 6992
= 6993 1
+ 51 109
+ 51 4176
= 6996 223
spec 2097 1 2098
refl 6995
law 6999
subst 6997 109 2132 6998 7000
+ 123 223
+ 51 124
= 7002 7003
spec 2109 51 2110
spec 7004 1 7005
subst 6994 6995 6986 7001 7006
= 6988 124
= 6 1
+ 1 51
spec 15 1 860
spec 14 51 7011
+ 5 51
= 1 7013
= 7013 1
s 2647
s 4404
= 7017 189
add0 1
law 7019
refl 7016
law 7021
subst 7018 2647 1 7020 7022
addS 1 0
law 7024
subst 7015 7016 189 7023 7025
refl 7010
law 7027
subst 7014 7010 189 7026 7028
subst 7009 7010 223 7012 7029
refl 6987
law 7031
subst 7008 189 223 7030 7032
subst 6990 6991 6986 7007 7033
subst 6989 6987 6986 7034 7032
+ 51 108
+ 7036 1
+ 51 123
+ 7038 5
= 7039 1
+ 7038 1
= 7041 7003
+ 6992 1
+ 51 8
= 7043 7044
all 7045
spec 23 51 860
spec 7046 108 7047
spec 7042 1 7048
subst 7040 6995 6986 7001 7049
= 6978 13
= 422 1
+ 108 51
spec 2097 51 2098
+ 123 51
= 1 7055
= 7055 1
s 3370
s 4439
= 7059 189
refl 7058
law 7061
subst 7060 3370 108 3372 7062
addS 108 0
law 7064
subst 7057 7058 235 7063 7065
refl 7053
law 7067
subst 7056 7053 235 7066 7068
subst 7052 7053 7036 7054 7069
refl 445
law 7071
subst 7051 235 7036 7070 7072
subst 6979 7037 6986 7050 7073
subst 6979 6986 6987 7035 7074
subst 6985 189 5 6598 7075
subst 6979 131 17 6984 7076
mp 4012 6977 7077
intro 7078
mp 6976 860 7079
intro 7080
gen 7081
mp 192 6972 7082
intro 7083
dne 7084
mp 4015 860 7085
intro 7086
= 108 109
subst 7088 0 1 4302 4308
subst 4294 25 5 860 7089
mp 37 860 7090
intro 7091
dne 7092
mp 4015 860 7093
intro 7094
mp 188 7087 7095
intro 7096
dne 7097
mp 4015 860 7098
intro 7099
gen 7100
mp 103 860 7101
intro 7102
dne 7103
intro 7104
intro 7105
gen 7106
gen 7107
mp 207 6971 7108
intro 7109
= 8 164
imp 7111 80
all 7112
imp 7113 80
imp 219 7114
all 7115
imp 202 7116
all 7117
imp 93 80
imp 7119 357
all 7120
ind 202
mp 93 860 4796
intro 7123
dne 7124
intro 7125
gen 7126
mp 7121 7122 7127
= 25 235
imp 7129 80
all 7130
imp 7131 80
= 8 422
imp 7133 80
all 7134
imp 7135 80
spec 171 1 860
spec 170 17 7137
imp 3943 80
imp 7139 5339
spec 7140 1 860
imp 3943 5309
spec 171 17 860
spec 7142 1 7143
mp 117 7144 860
subst 3957 189 5 6598 7145
mp 4015 860 7146
intro 7147
mp 4078 7141 7148
mp 3912 7138 7149
subst 7136 189 5 6598 7150
mp 7132 860 7151
intro 7152
gen 7153
mp 192 6972 7154
intro 7155
dne 7156
mp 7114 860 7157
intro 7158
= 8 235
imp 7160 80
all 7161
imp 7162 80
spec 93 6 860
subst 7163 0 1 4302 7164
mp 7114 860 7165
intro 7166
mp 188 7159 7167
intro 7168
dne 7169
intro 7170
gen 7171
intro 7172
gen 7173
mp 7118 7128 7174
mp 203 7110 7175
intro 7176
= 189 0
imp 7178 80
= 6 189
imp 7180 80
all 7181
imp 7182 80
imp 7179 7183
imp 194 7184
all 7185
imp 2579 80
= 0 189
imp 7188 80
all 7189
imp 7190 80
imp 7187 7191
ind 194
mp 2579 860 2633
intro 7194
dne 7195
intro 7196
mp 7192 7193 7197
= 189 189
spec 7181 1 860
refl 189
law 7201
mp 7199 7200 7202
intro 7203
intro 7204
intro 7205
gen 7206
mp 7186 7198 7207
mp 195 7177 7208
intro 7209
mp 182 6954 860
spec 106 1 860
spec 105 5 7212
mp 1178 7213 3340
mp 200 7211 7214
mp 4042 4043 7215
intro 7216
intro 7217
gen 7218
gen 7219
mp 186 7210 7220
intro 7221
nz 1
law 7223
+ 5 189
= 7225 4404
+ 1 6
= 7227 2647
= 6 0
imp 7228 7229
+ 1 164
= 7231 13
= 164 5
imp 7232 7233
all 7234
spec 46 189 860
spec 7235 0 7236
spec 7230 5 7237
+ 17 6
= 7239 1
+ 164 5
= 7241 1
subst 7242 5 4404 4410 860
+ 51 13
= 1 7241
+ 51 17
+ 7246 5
= 7247 1
+ 51 18
= 7249 223
refl 7044
law 7251
subst 7250 8 13 2209 7252
+ 7246 1
+ 51 25
= 7254 7255
spec 7046 5 7047
spec 7256 1 7257
subst 7248 7044 7244 7253 7258
= 7241 13
spec 2207 51 2208
+ 17 51
= 1 7262
= 7262 1
s 3359
= 7265 189
refl 7017
law 7267
subst 7266 4404 5 4407 7268
addS 5 0
law 7270
subst 7264 7017 6 7269 7271
refl 7013
law 7273
subst 7263 7013 6 7272 7274
subst 6805 7013 6992 7261 7275
refl 7
law 7277
subst 7260 6 6992 7276 7278
subst 7242 7043 7244 7259 7279
subst 7245 7 7244 7280 7278
+ 5 223
+ 17 6992
= 7283 1
+ 17 223
= 7285 7255
+ 108 8
+ 5 109
= 7287 7288
all 7289
spec 34 5 860
spec 7290 51 7291
spec 7286 1 7292
subst 7284 7044 7244 7253 7293
= 7239 25
refl 7225
law 7296
subst 7295 189 223 7030 7297
subst 7240 7282 7244 7294 7298
subst 7240 7244 7 7281 7299
subst 7240 7 4404 7243 7300
mp 7226 7238 7301
mp 7178 7224 7302
mp 80 860 7303
intro 7304
gen 7305
mp 175 860 7306
intro 7307
dne 7308
intro 7309
gen 7310
mp 178 7222 7311
intro 7312
spec 5328 1 860
+ 235 5
= 7315 189
subst 335 5 25 4280 3339
= 7315 1
+ 51 42
s 25
s 131
= 1 7321
= 7321 1
+ 42 51
+ 576 51
= 7325 1
+ 1 7246
= 7282 7044
spec 34 1 860
spec 33 51 7329
spec 7328 17 7330
+ 1 7262
+ 5 7053
= 7333 8
spec 3571 51 3572
refl 7332
law 7336
subst 7334 7262 7246 7335 7337
= 4044 7288
spec 23 1 860
spec 22 17 7340
spec 7339 51 7341
subst 7326 7332 7327 7338 7342
subst 7326 7327 7319 7331 7343
s 42
= 1 7325
+ 42 0
s 7347
+ 576 0
s 7349
= 7350 189
add0 42
law 7352
refl 7348
law 7354
subst 7351 7347 42 7353 7355
addS 42 0
law 7357
subst 7326 7348 7345 7356 7358
refl 7324
law 7360
subst 7346 7324 7345 7359 7361
= 7321 189
refl 7320
law 7364
subst 7363 25 42 3573 7365
subst 7323 7345 7324 7362 7366
subst 7323 7324 7319 7344 7367
subst 7322 7320 7319 7368 7365
+ 7036 5
= 7370 1
+ 51 131
= 7372 223
refl 7255
law 7374
subst 7373 25 42 3573 7375
= 7037 6995
spec 7046 17 7047
spec 7377 1 7378
subst 7371 7255 7319 7376 7379
= 7315 13
= 235 1
= 1 7053
= 7053 1
= 7058 189
refl 7265
law 7386
subst 7385 3359 17 3361 7387
addS 17 0
law 7389
subst 7384 7265 164 7388 7390
refl 7262
law 7392
subst 7383 7262 164 7391 7393
subst 7382 7262 7246 7335 7394
refl 165
law 7396
subst 7381 164 7246 7395 7397
subst 7318 7254 7319 7380 7398
subst 7318 7319 7320 7369 7399
subst 7316 25 5 7317 7400
mp 166 7314 7401
intro 7402
mp 5330 860 7403
intro 7404
gen 7405
mp 103 860 7406
intro 7407
dne 7408
intro 7409
gen 7410
gen 7411
mp 172 7313 7412
intro 7413
spec 126 1 860
+ 109 5
= 7416 18
= 4603 109
= 4176 108
imp 7418 7419
= 4188 8
= 4187 5
imp 7421 7422
all 7423
spec 40 109 860
spec 7424 17 7425
spec 7420 5 7426
+ 4176 17
= 7428 1
+ 1 576
+ 129 5
= 1 7431
= 7431 1
+ 514 5
= 7434 1
+ 5 2132
spec 7290 1 7291
spec 32 108 7437
+ 17 4176
= 7439 25
refl 7288
law 7441
subst 7440 109 2132 6998 7442
+ 17 124
= 4053 7444
= 155 7287
all 7446
spec 23 5 860
spec 7447 108 7448
spec 7445 1 7449
subst 7435 7288 7436 7443 7450
subst 7435 7436 7430 7438 7451
= 7431 13
refl 155
law 7454
subst 7453 131 576 3862 7455
subst 7433 4044 7430 7452 7456
subst 7432 155 7430 7457 7455
+ 2132 5
+ 3917 17
= 7460 1
+ 1 131
+ 5 129
= 7463 8
refl 7462
law 7465
subst 7464 131 576 3862 7466
+ 3917 1
= 7468 4586
spec 22 108 7340
spec 7469 5 7470
subst 7461 7462 7430 7467 7471
= 7428 42
refl 7416
law 7474
subst 7473 109 2132 6998 7475
subst 7429 7459 7430 7472 7476
subst 7429 7430 155 7458 7477
subst 7429 155 18 860 7478
mp 7417 7427 7479
mp 110 7415 7480
intro 7481
mp 128 860 7482
intro 7483
gen 7484
mp 158 860 7485
intro 7486
dne 7487
intro 7488
gen 7489
gen 7490
gen 7491
mp 163 7414 7492
intro 7493
* 424 108
+ 7495 1
= 7496 142
imp 7497 80
all 7498
imp 7499 80
* 681 123
+ 7501 1
= 7502 7495
imp 7503 80
all 7504
imp 7505 80
* 5 108
+ 7507 400
+ 7495 7508
= 7509 142
spec 7504 7508 860
* 17 123
+ 7512 61
+ 7501 7513
= 7514 4498
= 1 4201
refl 4189
law 7517
subst 7516 4189 123 860 7518
subst 3052 123 4189 7519 5455
* 4201 5
+ 7512 7521
+ 7501 7522
* 4201 1
= 7523 7524
= 1 4176
refl 109
law 7527
subst 7526 109 17 860 7528
subst 315 17 109 7529 6064
= 7523 1
* 108 424
+ 7507 7532
+ 2134 7533
+ 61 7534
* 4189 109
* 4201 4176
= 1 7537
= 7537 1
* 3924 2132
+ 17 681
* 7541 3917
= 7542 1
+ 61 7507
+ 2134 7532
+ 7544 7545
* 5 17
+ 7547 7512
* 123 681
+ 4576 7549
+ 7548 7550
= 7551 1
+ 7507 7545
+ 61 7553
+ 7512 7550
+ 7547 7555
+ 7547 1
= 7556 7557
+ 7512 4581
+ 7512 1
+ 4576 7560
= 7559 7561
+ 7532 8
+ 7532 1
+ 5 7564
= 7563 7565
all 7566
spec 34 7507 860
spec 7567 2134 7568
spec 7562 7532 7569
refl 7554
law 7571
subst 7558 7553 7534 7570 7572
+ 7548 1
+ 7547 7560
= 7574 7575
* 17 108
+ 7577 5
+ 7578 1
+ 7577 8
= 7579 7580
all 7581
spec 23 61 860
spec 7582 7507 7583
spec 7576 7545 7584
subst 7552 7554 7535 7573 7585
* 5 2132
* 424 2132
+ 7587 7588
* 17 3917
* 681 3917
+ 7590 7591
= 7592 1
+ 7544 7588
+ 7548 7591
= 7595 7574
= 7591 1
+ 518 7495
+ 682 7501
= 7599 1
+ 2134 7495
+ 4576 7501
= 7602 4581
spec 4613 108 4614
refl 7601
law 7605
subst 7603 7495 7532 7604 7606
+ 1 7501
= 7599 7608
refl 7598
law 7610
subst 7609 518 2134 4615 7611
subst 7600 7601 7545 7607 7612
spec 6323 1 6324
spec 2200 108 7614
subst 7597 7598 7545 7613 7615
refl 7594
law 7617
subst 7596 7588 7545 7616 7618
+ 1 7591
= 7592 7620
= 7590 1
+ 56 7507
+ 66 7512
+ 1 7512
= 7624 7625
= 67 4491
spec 63 5 860
spec 7627 1 7628
refl 7623
law 7630
subst 7626 56 61 7629 7631
* 108 8
+ 144 317
= 7633 7634
all 7635
spec 71 5 860
spec 7636 1 7637
spec 69 108 7638
subst 7622 7623 7544 7632 7639
refl 7589
law 7641
subst 7621 7587 7544 7640 7642
subst 7593 7594 7546 7619 7643
* 7541 1
+ 67 684
= 7645 7646
* 131 1
+ 317 56
= 7648 7649
all 7650
spec 77 5 860
spec 7651 424 7652
spec 7647 2132 7653
subst 7543 7589 7546 7644 7654
subst 7543 7546 7535 7586 7655
* 3924 109
* 7541 4176
= 7658 7645
refl 7657
law 7660
subst 7659 109 2132 6998 7661
* 1 4176
= 7537 7663
spec 3643 5 3644
refl 7536
law 7666
subst 7664 4189 3924 7665 7667
subst 7539 7657 7540 7662 7668
subst 7539 7540 7535 7656 7669
subst 7538 7536 7535 7670 7667
+ 2134 7507
+ 61 7672
+ 7532 7673
+ 4576 7512
+ 7547 7675
+ 7549 7676
= 7677 1
+ 7532 7672
+ 61 7679
+ 7549 7675
+ 7547 7681
= 7682 7557
= 7681 1
+ 7532 7507
+ 2134 7685
+ 7549 7512
+ 4576 7687
= 7688 4581
+ 7549 1
+ 1 7549
= 7690 7691
spec 15 7532 860
spec 7692 7507 7693
refl 7686
law 7695
subst 7689 7685 7533 7694 7696
+ 7549 4581
+ 4576 7690
= 7698 7699
* 424 758
+ 7701 8
+ 7701 1
+ 5 7703
= 7702 7704
all 7705
spec 34 7532 860
spec 7706 2134 7707
spec 7700 7507 7708
subst 7684 7686 7534 7697 7709
refl 7680
law 7711
subst 7683 7679 7534 7710 7712
+ 7549 7557
+ 7547 7690
= 7714 7715
spec 7706 61 7707
spec 7716 7672 7717
subst 7678 7680 7535 7713 7718
* 4189 1
+ 7507 7720
+ 7532 7721
+ 7549 7522
= 7723 7690
= 7522 1
+ 61 2134
+ 7507 7726
+ 7547 4576
+ 7512 7728
= 7729 1
+ 7507 2134
+ 61 7731
+ 7512 4576
+ 7547 7733
= 7734 7557
= 7560 7625
spec 15 7507 860
spec 7736 2134 7737
refl 7732
law 7739
subst 7735 7731 7672 7738 7740
+ 7512 7557
= 7742 7575
spec 7567 61 7568
spec 7743 2134 7744
subst 7730 7732 7673 7741 7745
= 7522 7560
= 7521 1
* 3924 1
* 7541 5
= 7750 1
+ 56 518
+ 66 682
= 7753 1
+ 61 518
+ 7547 682
= 7756 7557
refl 7755
law 7758
subst 7757 518 2134 4615 7759
= 7753 6294
refl 7752
law 7762
subst 7761 56 61 7629 7763
subst 7754 7755 7726 7760 7764
spec 7647 1 7653
subst 7751 7752 7726 7765 7766
= 7521 61
refl 7720
law 7769
subst 7768 4189 3924 7665 7770
subst 7748 7749 7726 7767 7771
refl 7721
law 7773
subst 7747 7720 7726 7772 7774
subst 7725 7727 7673 7746 7775
refl 7722
law 7777
subst 7724 7721 7673 7776 7778
+ 1 7522
= 7523 7780
+ 7495 7721
refl 7782
law 7783
subst 7781 7495 7532 7604 7784
subst 7531 7722 7674 7779 7785
subst 7531 7674 7535 7719 7786
subst 7531 7535 7536 7671 7787
subst 7525 109 17 7530 7788
subst 7515 4189 123 7520 7789
mp 7510 7511 7790
intro 7791
mp 7506 860 7792
intro 7793
gen 7794
mp 112 860 7795
intro 7796
dne 7797
mp 7500 860 7798
intro 7799
gen 7800
mp 127 860 7801
intro 7802
dne 7803
intro 7804
intro 7805
gen 7806
gen 7807
gen 7808
gen 7809
mp 154 7494 7810
intro 7811
+ 424 108
+ 7813 1
= 7814 129
imp 7815 80
all 7816
imp 7817 80
+ 681 123
+ 7819 1
= 7820 7813
imp 7821 80
all 7822
imp 7823 80
+ 7813 8
= 7825 129
spec 7822 8 860
+ 7819 18
= 7828 2132
= 7828 4202
= 7828 1
+ 5 4536
+ 1 7832
+ 4189 109
+ 4201 4176
= 1 7835
= 7835 1
+ 3924 2132
+ 7541 3917
= 7839 1
+ 1 4536
+ 5 7841
spec 32 4536 7437
+ 424 2132
+ 5 7844
+ 681 3917
+ 17 7846
= 7847 25
= 7846 1
+ 1 7813
+ 5 7819
= 7851 8
spec 3643 108 3644
refl 7850
law 7854
subst 7852 7813 4536 7853 7855
+ 758 8
+ 5 1085
= 7857 7858
all 7859
spec 34 424 860
spec 7860 1 7861
spec 3530 108 7862
subst 7849 7850 7841 7856 7863
refl 7845
law 7865
subst 7848 7844 7841 7864 7866
+ 7541 1
+ 17 1050
= 7868 7869
spec 7447 424 7448
spec 7870 2132 7871
subst 7840 7845 7842 7867 7872
subst 7840 7842 7833 7843 7873
+ 3924 109
+ 7541 4176
= 7876 7868
refl 7875
law 7878
subst 7877 109 2132 6998 7879
+ 1 4176
= 7835 7881
refl 7834
law 7883
subst 7882 4189 3924 7665 7884
subst 7837 7875 7838 7880 7885
subst 7837 7838 7833 7874 7886
subst 7836 7834 7833 7887 7884
+ 4536 13
+ 4546 2177
= 7890 1
+ 1 3924
+ 108 7892
+ 5 7541
+ 123 7894
= 7895 1
+ 108 3924
+ 1 7897
+ 123 7541
+ 5 7899
= 7900 8
+ 123 25
= 7902 7444
spec 2109 5 2110
spec 7903 424 7904
refl 7898
law 7906
subst 7901 7897 7832 7905 7907
spec 2109 1 2110
spec 4587 3924 7909
subst 7896 7898 7833 7908 7910
+ 424 13
+ 108 7912
+ 681 2177
+ 123 7914
= 7915 124
= 7914 1
+ 1 4189
+ 5 4201
= 7919 8
refl 7918
law 7921
subst 7920 4189 3924 7665 7922
spec 3530 5 7862
subst 7917 7918 7892 7923 7924
refl 7913
law 7926
subst 7916 7912 7892 7925 7927
+ 4546 1
+ 123 1050
= 7929 7930
= 6089 2106
all 7932
spec 23 108 860
spec 7933 424 7934
spec 7931 13 7935
subst 7891 7913 7893 7928 7936
subst 7891 7893 7833 7911 7937
+ 4536 8
+ 4546 18
= 7940 7929
refl 7939
law 7942
subst 7941 8 13 2209 7943
+ 1 18
= 7828 7945
refl 7825
law 7947
subst 7946 7813 4536 7853 7948
subst 7831 7939 7889 7944 7949
subst 7831 7889 7833 7938 7950
subst 7831 7833 7834 7888 7951
subst 7830 109 17 7530 7952
subst 7829 4189 123 7520 7953
mp 7826 7827 7954
intro 7955
mp 7824 860 7956
intro 7957
gen 7958
mp 112 860 7959
intro 7960
dne 7961
mp 7818 860 7962
intro 7963
gen 7964
mp 127 860 7965
intro 7966
dne 7967
intro 7968
intro 7969
gen 7970
gen 7971
gen 7972
gen 7973
mp 141 7812 7974
intro 7975
= 4585 17
spec 4883 8 860
+ 424 18
= 7979 1
= 7979 13
= 1 4187
refl 4176
law 7983
subst 7982 4176 108 860 7984
refl 108
law 7986
subst 2286 108 4176 7985 7987
+ 1 3917
+ 4187 5
= 1 7990
= 7990 1
+ 4065 5
= 7993 1
+ 5 2096
spec 32 123 7437
+ 17 4189
= 7997 25
spec 3519 1 3520
refl 4586
law 8000
subst 7998 124 2096 7999 8001
+ 17 1045
= 4066 8003
spec 7447 123 7448
spec 8004 1 8005
subst 7994 4586 7995 8002 8006
subst 7994 7995 7989 7996 8007
= 7990 13
spec 3519 5 3520
refl 4603
law 8011
subst 8009 4176 3917 8010 8012
subst 7992 7468 7989 8008 8013
subst 7991 4603 7989 8014 8012
+ 123 13
+ 424 2177
= 8017 1
+ 5 4187
= 8019 8
refl 7881
law 8021
subst 8020 4176 3917 8010 8022
spec 3531 1 3532
spec 2108 5 8024
subst 8018 7881 7989 8023 8025
= 7979 1045
refl 4585
law 8028
subst 8027 8 13 2209 8029
subst 7980 8016 7989 8026 8030
subst 7980 7989 4603 8015 8031
subst 7981 4176 108 7988 8032
subst 7980 109 17 7530 8033
mp 7977 7978 8034
intro 8035
mp 4885 860 8036
intro 8037
gen 8038
mp 112 860 8039
intro 8040
dne 8041
mp 4108 860 8042
intro 8043
gen 8044
mp 112 860 8045
intro 8046
dne 8047
intro 8048
intro 8049
gen 8050
gen 8051
gen 8052
mp 122 7976 8053
intro 8054
= 4404 1
spec 102 0 860
= 3359 1
subst 8058 5 1 860 4407
mp 8056 8057 8059
intro 8060
intro 8061
gen 8062
gen 8063
mp 107 8055 8064
intro 8065
= 7010 189
spec 96 51 860
= 1 6
subst 8069 189 223 7030 7202
subst 7015 223 189 8070 7012
mp 8067 8068 8071
intro 8072
gen 8073
mp 99 8066 8074
intro 8075
spec 91 1 860
mp 3 8077 5122
intro 8078
gen 8079
mp 94 8076 8080
intro 8081
= 2647 1
spec 86 0 860
mp 8083 8084 7020
intro 8085
gen 8086
mp 89 8082 8087
intro 8088
* 1 0
= 8090 0
spec 81 0 860
mul0 1
law 8093
mp 8091 8092 8094
intro 8095
gen 8096
mp 84 8089 8097
intro 8098
* 549 5
= 8100 1
* 1 18
* 5 549
= 8103 1
+ 4491 61
+ 7507 7547
= 8106 1
+ 67 61
+ 144 7547
= 8109 4759
spec 63 1 860
spec 62 5 8111
refl 8108
law 8113
subst 8110 61 56 8112 8114
+ 1 7547
= 8106 8116
spec 62 17 8111
refl 8105
law 8119
subst 8117 4491 67 8118 8120
subst 8107 8108 74 8115 8121
* 5 109
+ 7507 56
= 8123 8124
spec 71 1 860
spec 70 17 8126
spec 8125 5 8127
subst 8104 8105 74 8122 8128
* 549 1
* 1 549
= 8130 8131
spec 63 18 860
spec 8132 1 8133
subst 8101 8102 74 8129 8134
gen 8135
gen 8136
gen 8137
mp 78 8099 8138
intro 8139
* 17 7225
* 17 189
+ 66 8142
= 8141 8143
imp 69 8144
all 8145
* 5 2647
+ 56 2637
= 8147 8148
ind 69
* 17 4404
= 8151 1
= 66 1
+ 56 0
+ 66 0
= 8155 258
= 1 2641
refl 2637
law 8158
subst 8157 2637 0 2650 8159
refl 8154
law 8161
subst 8156 0 2637 8160 8162
= 1 8155
add0 56
law 8165
subst 8164 8154 56 8166 8162
subst 8153 8154 8148 8163 8167
= 8151 67
refl 8147
law 8170
subst 8169 2647 1 7020 8171
subst 8152 56 8148 8168 8172
mp 8149 8150 8173
* 108 7239
= 8175 1
* 17 9
* 108 841
= 8178 1
+ 65 17
* 108 18
+ 8181 108
= 8182 1
+ 68 17
+ 283 144
+ 8185 108
= 8186 1
+ 67 17
+ 66 8188
+ 144 108
+ 283 8190
= 8191 284
* 108 6
= 1 8193
mulS 17 1
law 8195
refl 8142
law 8197
subst 8194 8142 8188 8196 8198
refl 8189
law 8200
subst 8192 8188 8142 8199 8201
+ 8185 1
+ 283 4759
= 8203 8204
+ 5168 1
+ 450 8
= 8206 8207
all 8208
spec 23 66 860
spec 8209 67 8210
spec 8205 17 8211
subst 8187 8189 8143 8202 8212
= 8182 2132
refl 8180
law 8215
subst 8214 65 68 860 8216
subst 8183 8184 8143 8213 8217
mulS 17 8
law 8219
subst 8179 8180 8143 8218 8220
= 8175 317
addS 5 1
law 8223
refl 8141
law 8225
subst 8222 7225 9 8224 8226
subst 8176 8177 8143 8221 8227
intro 8228
gen 8229
mp 8146 8174 8230
gen 8231
gen 8232
mp 72 8140 8233
intro 8234
* 5 189
* 189 5
= 8236 8237
imp 62 8238
all 8239
= 8090 48
ind 62
= 2637 1
= 1 628
refl 48
law 8245
subst 8244 48 0 3363 8246
subst 8243 0 48 8247 8094
mp 8241 8242 8248
* 17 6
= 8250 1
+ 56 5
+ 66 17
= 8253 1
+ 61 5
* 6 17
= 1 8256
spec 59 1 860
spec 58 5 8258
refl 8237
law 8260
subst 8257 8237 8255 8259 8261
= 8253 42
refl 8252
law 8264
subst 8263 56 61 860 8265
subst 8254 8255 8237 8262 8266
mulS 5 1
law 8268
subst 8251 8252 8237 8267 8269
intro 8270
gen 8271
mp 8240 8249 8272
gen 8273
mp 64 8235 8274
intro 8275
* 6 189
+ 8236 189
= 8277 8278
imp 58 8279
all 8280
+ 8090 0
= 6736 8282
ind 58
= 6740 1
= 1 2638
add0 8090
law 8287
refl 8282
law 8289
subst 8286 8282 8090 8288 8290
= 1 2637
refl 8090
law 8293
subst 8292 8090 0 8094 8294
subst 2811 8090 8282 8291 8295
subst 8285 0 8282 8296 6744
mp 8283 8284 8297
* 164 6
= 8299 1
+ 5347 164
= 8301 1
+ 57 6
+ 66 5
+ 8304 164
= 8305 1
+ 57 5
s 8307
+ 8304 17
s 8309
= 8310 1
+ 8252 1
s 8312
+ 8253 5
s 8314
= 8315 1
+ 8252 189
+ 8253 6
= 8318 7227
= 1 8250
refl 8236
law 8321
subst 8320 8236 8252 8269 8322
refl 8317
law 8324
subst 8319 8252 8236 8323 8325
= 1 8318
addS 8252 1
law 8328
subst 8327 8317 8313 8329 8325
subst 8316 8317 8278 8326 8330
= 8310 189
+ 8304 1
+ 258 5
= 8333 8334
+ 5120 1
+ 284 5
= 8336 8337
all 8338
spec 29 56 860
spec 8339 1 8340
spec 8335 5 8341
refl 8308
law 8343
subst 8332 8307 8312 8342 8344
subst 8311 8313 8278 8331 8345
addS 57 5
law 8347
subst 8306 8308 8278 8346 8348
= 8301 7231
subst 8350 55 57 860 6875
subst 8302 8303 8278 8349 8351
mulS 6 1
law 8353
subst 8300 6873 8278 8352 8354
intro 8355
gen 8356
mp 8281 8298 8357
gen 8358
mp 60 8276 8359
intro 8360
= 4851 1
+ 8090 1
+ 2637 5
= 8364 1
= 8364 13
refl 8363
law 8367
subst 8366 8090 0 8094 8368
subst 8365 2 1 5122 8369
mulS 1 0
law 8371
subst 8362 8363 1 8370 8372
gen 8373
mp 54 8361 8374
intro 8375
* 0 189
= 8377 0
imp 49 8378
all 8379
* 0 0
= 8381 0
ind 49
mul0 0
law 8384
mp 8382 8383 8385
* 0 6
= 8387 1
+ 48 0
+ 628 0
= 8390 1
add0 48
law 8392
subst 8391 48 0 860 8393
mulS 0 1
law 8395
subst 8388 8389 0 8394 8396
intro 8397
gen 8398
mp 8380 8386 8399
mp 50 8376 8400
intro 8401
= 109 25
imp 8403 2678
= 124 8
imp 8405 2720
all 8406
spec 40 17 860
spec 8407 5 8408
spec 8404 1 8409
= 576 1
spec 14 5 7011
subst 8411 13 8 8412 860
subst 4287 42 8 8413 3573
mp 36 8410 8414
intro 8415
gen 8416
gen 8417
gen 8418
mp 47 8402 8419
intro 8420
+ 17 189
= 8422 7225
imp 8423 37
imp 38 8424
all 8425
= 4404 2647
imp 8427 100
ind 38
subst 8058 2647 1 7020 860
subst 466 4404 1 8430 4410
intro 8431
mp 8428 8429 8432
= 7320 9
inj 25 8
law 8435
+ 108 6
= 8437 1
subst 8438 7225 9 8224 860
= 1 8437
addS 17 1
law 8441
refl 8422
law 8443
subst 8440 8422 7320 8442 8444
subst 7323 8422 9 8439 8445
mp 8434 8436 8446
mp 36 860 8447
intro 8448
intro 8449
gen 8450
mp 8426 8433 8451
gen 8452
gen 8453
mp 41 8421 8454
intro 8455
+ 108 18
= 8457 1
+ 549 5
= 8459 1
+ 2177 1
+ 17 109
= 566 8462
spec 7447 17 7448
spec 8463 1 8464
= 8459 13
refl 19
law 8467
subst 8466 18 2177 4025 8468
subst 8460 8461 31 8465 8469
= 1 8459
+ 549 1
+ 108 25
= 8472 8473
spec 4605 5 4606
spec 8474 1 8475
subst 8471 19 20 8476 8468
subst 8458 19 31 8470 8477
gen 8478
gen 8479
gen 8480
mp 35 8456 8481
intro 8482
+ 17 13
+ 131 17
= 1 8485
spec 4605 1 4606
spec 7446 5 8487
refl 26
law 8489
subst 8486 26 8484 8488 8490
= 8457 109
refl 20
law 8493
subst 8492 8 13 2209 8494
subst 8458 8484 26 8491 8495
subst 8460 20 26 8496 8476
gen 8497
gen 8498
gen 8499
mp 30 8483 8500
intro 8501
+ 18 189
+ 17 7225
= 8503 8504
imp 21 8505
all 8506
+ 8 0
+ 5 2647
= 8508 8509
ind 21
+ 18 0
= 8512 1
= 18 25
= 1 4404
refl 2647
law 8516
subst 8515 2647 1 7020 8517
subst 8514 1 2647 8518 4412
add0 8
law 8520
subst 8513 8 8509 8519 8521
mp 8510 8511 8522
+ 549 6
= 8524 1
s 19
s 8459
= 8527 1
s 20
s 8457
= 8530 1
+ 17 9
+ 108 841
= 8533 109
= 1 7239
subst 8535 7225 9 8224 7297
refl 8532
law 8537
subst 8534 9 7225 8536 8538
= 1 8533
addS 17 8
law 8541
subst 8540 8532 8529 8542 8538
subst 8531 8532 8504 8539 8543
= 8527 189
refl 8526
law 8546
subst 8545 19 20 860 8547
subst 8528 8529 8504 8544 8548
addS 18 1
law 8550
subst 8525 8526 8504 8549 8551
intro 8552
gen 8553
mp 8507 8523 8554
gen 8555
gen 8556
mp 24 8502 8557
intro 8558
+ 189 5
= 7225 8560
imp 14 8561
all 8562
= 2647 2
ind 14
= 1 6079
refl 2
law 8567
subst 8566 2 1 5122 8568
subst 8056 1 2 8569 7020
mp 8564 8565 8570
= 841 1
s 13
+ 6 17
= 1 8574
spec 11 1 860
spec 10 5 8576
refl 8560
law 8578
subst 8575 8560 8573 8577 8579
= 841 189
refl 9
law 8582
subst 8581 8 13 860 8583
subst 8572 8573 8560 8580 8584
subst 7240 9 8560 8585 8224
intro 8586
gen 8587
mp 8563 8571 8588
gen 8589
mp 16 8559 8590
intro 8591
+ 6 189
s 7225
= 8593 8594
imp 10 8595
all 8596
+ 189 0
= 8598 7016
ind 10
+ 6 0
= 8601 1
subst 7180 1 2647 8518 7202
add0 189
law 8604
subst 8602 189 7016 8603 8605
mp 8599 8600 8606
+ 164 6
= 8608 1
s 7
s 7241
= 8611 1
s 9
s 841
= 8614 189
refl 8613
law 8616
subst 8615 9 7225 8536 8617
= 8611 189
refl 8610
law 8620
subst 8619 7 9 860 8621
subst 8612 8613 8594 8618 8622
addS 6 1
law 8624
subst 8609 8610 8594 8623 8625
intro 8626
gen 8627
mp 8597 8607 8628
gen 8629
mp 12 8592 8630
intro 8631
+ 0 189
= 8633 189
imp 3 8634
all 8635
= 2644 0
ind 3
mp 8637 8638 2646
+ 0 6
= 8640 1
s 2
s 6079
= 8643 189
refl 8642
law 8645
subst 8644 2 1 860 8646
addS 0 1
law 8648
subst 8641 8642 189 8647 8649
intro 8650
gen 8651
mp 8636 8639 8652
mp 4 8632 8653"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 1 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = (n0 + n1)) → False)) → False) → ((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (((((n2 = 0) → (n3 = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((n2 * n5) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((n2 * n5) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, (((n2 + n5) = (n3 + n4)) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = (n0 + n1))) → (((∃ n3 : Nat, ((n2 * n3) = n0)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, ((((n2 = 0) → (n3 = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n2)) ∧ (∃ n5 : Nat, (((n2 * n5) + n3) = n0))))) → ((((n2 = 0) → (n4 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (∃ n5 : Nat, (((n2 * n5) + n4) = n1))))) → (∃ n5 : Nat, ((n2 + n5) = (n3 + n4)))))))))))) :=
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
