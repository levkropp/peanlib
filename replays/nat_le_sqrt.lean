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
* 0 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 4
+ 10 2
s 0
* 12 12
= 11 13
imp 14 6
all 15
imp 16 6
imp 17 6
imp 9 18
imp 19 6
v n3
+ 21 2
= 22 0
imp 23 6
all 24
imp 25 6
imp 20 26
all 27
* 4 4
+ 29 2
= 30 0
imp 31 6
all 32
imp 33 6
imp 28 34
imp 34 28
imp 36 6
imp 35 37
imp 38 6
all 39
all 40"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
* 121 17
+ 127 1
* 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
s 17
+ 140 1
= 141 6
imp 142 83
all 143
imp 144 83
imp 102 145
all 146
all 147
= 7 5
imp 149 83
all 150
imp 151 83
imp 152 83
all 153
= 1 0
imp 155 83
s 1
= 5 157
imp 158 83
all 159
imp 160 83
imp 156 161
all 162
imp 102 83
= 8 17
imp 165 83
all 166
imp 167 83
imp 164 168
all 169
all 170
imp 98 83
= 141 5
imp 173 83
all 174
imp 175 83
imp 172 176
imp 102 177
all 178
all 179
imp 168 98
imp 102 181
all 182
all 183
* 0 0
+ 185 1
= 186 0
imp 187 83
all 188
imp 189 83
+ 51 1
* 51 51
= 191 192
imp 193 83
all 194
imp 195 83
imp 196 83
imp 190 197
imp 198 83
= 7 17
imp 200 83
all 201
imp 202 83
imp 164 203
all 204
all 205
imp 176 83
imp 207 168
all 208
all 209
* 5 5
s 211
+ 212 1
* 6 6
= 213 214
imp 215 83
all 216
imp 217 83
all 218
+ 211 1
= 220 211
imp 221 83
all 222
imp 223 83
imp 218 83
imp 224 225
imp 226 83
all 227
= 220 17
imp 229 83
all 230
imp 231 83
= 141 214
imp 233 83
all 234
imp 235 83
imp 236 83
imp 232 237
imp 238 83
s 106
= 220 240
imp 241 83
all 242
imp 243 83
s 240
+ 245 1
= 246 214
imp 247 83
all 248
imp 249 83
imp 250 83
imp 244 251
imp 252 83
imp 253 83
all 254
imp 255 83
imp 239 256
all 257
all 258
imp 239 83
all 260
imp 261 83
all 262
* 17 17
+ 264 1
= 265 106
imp 266 83
all 267
imp 268 83
= 220 106
imp 270 83
all 271
imp 272 83
+ 240 1
= 274 214
imp 275 83
all 276
imp 277 83
imp 278 83
imp 273 279
imp 280 83
imp 281 102
imp 269 282
all 283
all 284
all 285
= 265 5
imp 287 83
all 288
imp 289 83
imp 239 115
all 291
imp 290 292
imp 292 290
hyp
spec 262 1 295
* 106 106
+ 297 1
= 298 17
imp 299 83
all 300
imp 301 83
= 298 211
imp 303 83
all 304
imp 305 83
* 121 121
+ 307 1
= 308 264
imp 309 83
all 310
imp 311 83
= 308 5
imp 313 83
all 314
imp 315 83
imp 290 316
imp 312 317
v n5
* 319 319
+ 320 1
= 321 17
imp 322 83
all 323
imp 324 83
= 321 5
imp 326 83
all 327
imp 328 83
imp 102 329
imp 325 330
all 331
* 1 1
spec 119 264 295
spec 332 333 334
spec 318 5 335
= 122 17
imp 337 83
all 338
imp 339 83
= 122 5
imp 341 83
all 342
imp 343 83
= 308 69
imp 345 83
all 346
imp 347 83
imp 344 348
imp 340 349
+ 319 1
= 351 106
imp 352 83
all 353
imp 354 83
* 319 17
+ 356 1
= 357 129
imp 358 83
all 359
imp 360 83
imp 102 361
imp 355 362
all 363
v n6
+ 365 1
= 366 106
imp 367 83
all 368
imp 369 83
* 365 17
+ 371 1
= 372 129
imp 373 83
all 374
imp 375 83
imp 102 376
imp 370 377
all 378
all 379
spec 138 17 295
spec 380 1 381
spec 364 17 382
spec 350 1 383
imp 281 344
spec 385 1 295
mp 239 386 295
mp 115 384 387
mp 115 388 387
mp 306 336 389
mp 232 295 295
intro 391
intro 392
mp 238 295 393
intro 394
dne 395
mp 232 390 396
mp 302 295 397
intro 398
gen 399
mp 261 296 400
intro 401
dne 402
intro 403
mp 294 295 404
= 308 106
imp 406 83
all 407
imp 408 83
imp 409 385
= 265 121
imp 411 83
all 412
imp 413 83
= 220 121
imp 415 83
all 416
imp 417 83
s 121
+ 419 1
= 420 214
imp 421 83
all 422
imp 423 83
imp 424 83
imp 418 425
imp 426 83
imp 427 102
imp 414 428
all 429
spec 285 5 295
spec 430 17 431
spec 410 1 432
mp 302 433 295
mp 239 434 295
intro 435
gen 436
intro 437
mp 293 405 438
intro 439
gen 440
gen 441
intro 442
imp 203 83
spec 209 1 295
spec 208 5 445
= 274 106
imp 447 83
all 448
imp 449 83
spec 153 17 295
+ 214 1
= 452 106
imp 453 83
all 454
imp 455 83
* 140 140
= 420 457
imp 458 83
all 459
imp 460 83
+ 457 1
= 462 5
imp 463 83
all 464
imp 465 83
= 420 5
imp 467 83
all 468
imp 469 83
imp 466 470
imp 461 471
s 319
+ 473 1
= 474 17
imp 475 83
all 476
imp 477 83
= 474 5
imp 479 83
all 480
imp 481 83
imp 102 482
imp 478 483
all 484
* 157 157
spec 119 140 295
spec 485 486 487
spec 472 17 488
mp 278 295 295
intro 490
intro 491
mp 280 295 492
intro 493
dne 494
mp 278 489 495
= 452 264
imp 497 83
all 498
imp 499 83
= 462 297
imp 501 83
all 502
imp 503 83
= 298 5
imp 505 83
all 506
imp 507 83
imp 508 466
imp 504 509
* 240 240
+ 511 1
= 512 17
imp 513 83
all 514
imp 515 83
= 512 5
imp 517 83
all 518
imp 519 83
imp 102 520
imp 516 521
all 522
spec 119 486 295
spec 523 211 524
spec 510 17 525
= 141 106
imp 527 83
all 528
imp 529 83
= 462 129
imp 531 83
all 532
imp 533 83
imp 176 534
imp 530 535
= 274 121
imp 537 83
all 538
imp 539 83
* 240 17
+ 541 1
* 121 5
= 542 543
imp 544 83
all 545
imp 546 83
imp 102 547
imp 540 548
all 549
= 420 106
imp 551 83
all 552
imp 553 83
* 419 17
+ 555 1
= 556 129
imp 557 83
all 558
imp 559 83
imp 102 560
imp 554 561
all 562
all 563
spec 138 157 295
spec 564 5 565
spec 550 157 566
spec 536 5 567
mp 203 568 295
mp 203 569 295
mp 500 526 570
mp 269 571 295
mp 456 496 572
mp 450 451 573
intro 574
mp 444 446 575
intro 576
intro 577
gen 578
gen 579
gen 580
mp 286 443 581
intro 582
= 220 140
imp 584 83
all 585
imp 586 83
s 140
+ 588 1
= 589 214
imp 590 83
all 591
imp 592 83
imp 593 83
imp 587 594
imp 595 83
imp 596 83
all 597
imp 598 83
imp 262 599
all 600
= 220 0
imp 602 83
all 603
imp 604 83
= 191 214
imp 606 83
all 607
imp 608 83
imp 609 83
imp 605 610
imp 611 83
imp 612 83
all 613
imp 614 83
ind 262
spec 613 0 295
mp 199 617 295
intro 618
mp 615 616 619
= 220 419
imp 621 83
all 622
imp 623 83
s 419
+ 625 1
= 626 214
imp 627 83
all 628
imp 629 83
imp 630 83
imp 624 631
imp 632 83
imp 633 83
all 634
imp 635 83
imp 281 636
spec 258 5 295
spec 637 1 638
mp 239 639 295
mp 256 295 640
intro 641
gen 642
mp 261 295 643
intro 644
dne 645
intro 646
gen 647
mp 601 620 648
mp 263 583 649
intro 650
= 452 140
imp 652 83
all 653
imp 654 83
s 6
* 656 656
= 589 657
imp 658 83
all 659
imp 660 83
imp 661 83
imp 655 662
imp 663 83
spec 254 157 295
* 588 588
= 7 666
imp 667 83
all 668
imp 669 83
imp 670 83
imp 466 671
imp 672 83
= 8 457
imp 674 83
all 675
imp 676 83
= 214 1
imp 677 678
imp 466 679
spec 183 486 295
spec 680 6 681
= 246 5
imp 683 83
all 684
imp 685 83
imp 686 83
= 8 240
imp 688 83
all 689
imp 690 83
imp 687 691
spec 209 6 295
spec 692 486 693
mp 594 694 295
mp 655 682 695
mp 236 295 295
intro 697
intro 698
mp 238 295 699
intro 700
dne 701
mp 236 696 702
spec 227 157 295
subst 673 486 6 703 704
mp 664 665 705
intro 706
mp 256 295 707
intro 708
spec 254 1 295
= 25 140
imp 711 83
all 712
imp 713 83
imp 115 290
imp 269 715
imp 102 508
imp 302 717
all 718
spec 119 333 295
spec 719 5 720
spec 716 6 721
mp 232 722 396
spec 96 5 295
mp 714 723 724
mp 587 295 725
mp 593 726 295
intro 727
mp 596 710 728
intro 729
mp 256 295 730
intro 731
mp 594 709 732
intro 733
dne 734
intro 735
gen 736
gen 737
mp 259 651 738
intro 739
spec 86 333 295
mp 224 295 741
spec 218 1 295
mp 218 742 743
intro 744
gen 745
mp 228 740 746
intro 747
s 333
+ 1 1
+ 749 750
= 751 486
spec 216 750 295
+ 5 5
+ 212 754
= 755 1
+ 1 333
+ 1 757
+ 51 758
= 1 214
* 191 191
+ 51 5
* 762 762
= 763 1
+ 191 757
+ 762 1
+ 51 8
= 766 767
all 768
spec 23 51 295
spec 769 1 770
spec 768 757 771
* 51 191
* 1 191
+ 773 774
* 51 762
* 5 762
+ 776 777
= 778 1
+ 191 774
+ 762 777
= 781 766
= 777 1
+ 52 333
* 5 51
+ 785 211
+ 1 211
= 786 787
spec 53 1 295
refl 784
law 790
subst 788 52 1 789 791
* 5 191
+ 785 59
= 793 794
spec 74 1 295
spec 73 51 796
spec 795 1 797
subst 783 784 757 792 798
refl 780
law 800
subst 782 774 757 799 801
+ 1 777
= 778 803
= 776 1
+ 192 55
* 51 5
+ 192 807
= 808 1
+ 51 55
+ 51 807
= 811 191
spec 56 1 295
refl 810
law 814
subst 812 55 1 813 815
+ 1 807
= 808 817
spec 56 51 295
refl 806
law 820
subst 818 192 51 819 821
subst 809 810 191 816 822
= 773 806
* 51 8
+ 807 55
= 825 826
all 827
spec 74 51 295
spec 828 51 829
spec 824 1 830
subst 805 806 191 823 831
refl 775
law 833
subst 804 773 191 832 834
subst 779 780 765 802 835
* 762 1
+ 55 59
= 837 838
all 839
spec 80 51 295
spec 840 1 841
spec 839 191 842
subst 764 775 765 836 843
subst 764 765 759 772 844
* 191 157
* 762 6
= 847 837
= 6 1
+ 1 51
spec 15 1 295
spec 14 51 851
+ 5 51
= 1 853
= 853 1
+ 1 0
s 856
+ 5 0
s 858
= 859 157
add0 1
law 861
refl 857
law 863
subst 860 856 1 862 864
addS 1 0
law 866
subst 855 857 157 865 867
refl 850
law 869
subst 854 850 157 868 870
subst 849 850 191 852 871
refl 846
law 873
subst 848 157 191 872 874
* 1 6
= 214 876
refl 486
law 878
subst 877 157 191 872 879
subst 678 846 761 875 880
subst 678 761 759 845 881
subst 760 486 759 882 879
+ 51 333
+ 884 750
+ 51 211
+ 886 754
= 887 1
+ 333 750
+ 51 889
+ 211 754
+ 51 891
= 892 191
= 891 1
+ 333 1
+ 1 895
+ 211 5
+ 5 897
= 898 8
= 220 787
spec 15 333 295
spec 900 1 901
refl 896
law 903
subst 899 895 757 902 904
+ 211 8
+ 5 220
= 906 907
+ 264 8
+ 5 265
= 909 910
all 911
spec 34 333 295
spec 912 1 913
spec 908 1 914
subst 894 896 758 905 915
refl 890
law 917
subst 893 889 758 916 918
+ 886 1
+ 51 220
= 920 921
spec 769 333 770
spec 922 750 923
subst 888 890 759 919 924
+ 1 754
= 755 926
= 212 1
+ 333 51
spec 900 51 901
+ 211 51
= 1 931
= 931 1
+ 333 0
s 934
+ 211 0
s 936
= 937 157
add0 333
law 939
refl 935
law 941
subst 938 934 333 940 942
addS 333 0
law 944
subst 933 935 749 943 945
refl 929
law 947
subst 932 929 749 946 948
subst 928 929 884 930 949
refl 751
law 951
subst 927 749 884 950 952
subst 756 885 759 925 953
subst 756 759 486 883 954
mp 752 753 955
intro 956
gen 957
mp 219 748 958
intro 959
imp 168 83
spec 205 1 295
spec 204 5 962
mp 961 963 295
mp 176 295 964
intro 965
dne 966
intro 967
gen 968
gen 969
mp 210 960 970
intro 971
= 1 5
imp 973 83
spec 179 1 295
spec 178 5 975
imp 115 83
= 8 106
imp 978 83
all 979
imp 980 83
imp 977 981
spec 170 5 295
spec 982 1 983
mp 164 984 295
mp 168 976 985
= 17 1
imp 987 115
spec 104 5 295
spec 988 1 989
refl 1
law 991
subst 973 1 5 295 992
mp 98 990 993
mp 102 295 994
intro 995
mp 974 986 996
intro 997
gen 998
gen 999
mp 206 972 1000
intro 1001
+ 185 0
= 1003 0
spec 188 0 295
= 1003 1
+ 0 0
add0 0
law 1008
= 1003 856
mul0 0
law 1011
refl 1003
law 1013
subst 1010 185 0 1012 1014
subst 1006 1007 0 1009 1015
mp 1004 1005 1016
intro 1017
mp 190 295 1018
+ 51 0
= 1020 192
spec 194 0 295
= 1020 1
= 1 192
refl 192
law 1025
subst 1024 192 51 819 1026
add0 51
law 1028
subst 1023 51 192 1027 1029
mp 1021 1022 1030
intro 1031
mp 196 1019 1032
intro 1033
mp 199 1002 1034
intro 1035
= 141 17
imp 1037 83
all 1038
imp 1039 83
spec 153 5 295
= 274 17
imp 1042 83
all 1043
imp 1044 83
= 274 5
imp 1046 83
all 1047
imp 1048 83
imp 102 1049
imp 1045 1050
= 420 17
imp 1052 83
all 1053
imp 1054 83
imp 102 470
imp 1055 1056
all 1057
spec 119 6 295
spec 1058 1 1059
spec 1051 5 1060
imp 987 83
imp 1062 1049
imp 115 1063
spec 179 5 295
spec 1064 1 1065
mp 102 1066 295
mp 172 1067 295
mp 176 1061 1068
mp 168 1069 295
mp 1040 1041 1070
intro 1071
dne 1072
intro 1073
intro 1074
gen 1075
gen 1076
mp 184 1036 1077
intro 1078
spec 162 1 295
mp 156 1080 295
spec 552 1 295
+ 419 5
= 1083 1
+ 106 5
= 1 106
+ 121 17
= 1 1087
refl 1085
law 1089
subst 1088 1085 17 295 1090
refl 17
law 1092
subst 1086 17 1085 1091 1093
= 1083 122
= 1 17
refl 5
law 1097
subst 1096 5 157 295 1098
+ 1 106
+ 51 1100
+ 106 157
+ 121 6
= 1 1103
= 1103 1
+ 106 191
+ 121 762
= 1107 1
+ 51 107
+ 121 5
+ 51 1110
= 1111 191
+ 1 121
= 122 1113
spec 15 106 295
spec 1114 1 1115
refl 1109
law 1117
subst 1112 107 1100 1116 1118
+ 121 191
+ 51 122
= 1120 1121
+ 319 8
+ 5 351
= 1123 1124
all 1125
spec 34 106 295
spec 1126 51 1127
spec 1122 1 1128
subst 1108 1109 1101 1119 1129
= 1103 122
refl 1102
law 1132
subst 1131 157 191 872 1133
subst 1105 1106 1101 1130 1134
subst 1104 1102 1101 1135 1133
+ 51 106
+ 1137 1
+ 51 121
+ 1139 5
= 1140 1
+ 1139 1
= 1142 1121
spec 769 106 770
spec 1143 1 1144
subst 1141 1109 1101 1119 1145
= 1083 13
= 419 1
+ 106 51
spec 1114 51 1115
+ 121 51
= 1 1151
= 1151 1
+ 106 0
s 1154
+ 121 0
s 1156
= 1157 157
add0 106
law 1159
refl 1155
law 1161
subst 1158 1154 106 1160 1162
addS 106 0
law 1164
subst 1153 1155 240 1163 1165
refl 1149
law 1167
subst 1152 1149 240 1166 1168
subst 1148 1149 1137 1150 1169
refl 274
law 1171
subst 1147 240 1137 1170 1172
subst 1084 1138 1101 1146 1173
subst 1084 1101 1102 1136 1174
subst 1095 157 5 1099 1175
subst 1084 1085 17 1094 1176
mp 1042 1082 1177
intro 1178
mp 554 295 1179
intro 1180
gen 1181
mp 160 1081 1182
intro 1183
dne 1184
mp 1045 295 1185
intro 1186
= 106 1
= 106 107
subst 973 1 0 295 992
= 1 1154
+ 17 0
add0 17
law 1193
refl 1192
law 1195
subst 1191 1192 17 1194 1196
subst 1189 0 1 1190 1197
subst 1188 25 5 295 1198
mp 37 295 1199
intro 1200
dne 1201
mp 1045 295 1202
intro 1203
mp 156 1187 1204
intro 1205
dne 1206
mp 1045 295 1207
intro 1208
gen 1209
mp 101 295 1210
intro 1211
dne 1212
intro 1213
intro 1214
gen 1215
gen 1216
mp 180 1079 1217
intro 1218
= 8 140
imp 1220 83
all 1221
imp 1222 83
imp 207 1223
all 1224
imp 170 1225
all 1226
imp 91 83
= 8 0
imp 1229 83
all 1230
imp 1231 83
imp 1228 1232
all 1233
ind 170
spec 91 1 295
mp 91 295 1236
intro 1237
dne 1238
intro 1239
gen 1240
mp 1234 1235 1241
= 25 240
imp 1243 83
all 1244
imp 1245 83
= 8 419
imp 1247 83
all 1248
imp 1249 83
spec 147 1 295
spec 146 17 1251
imp 344 83
= 8 121
imp 1254 83
all 1255
imp 1256 83
imp 1253 1257
spec 1258 1 295
= 420 6
imp 1260 83
all 1261
imp 1262 83
imp 344 1263
spec 147 17 295
spec 1264 1 1265
mp 115 1266 295
subst 470 157 5 1099 1267
mp 1045 295 1268
intro 1269
mp 977 1259 1270
mp 981 1252 1271
subst 1250 157 5 1099 1272
mp 1246 295 1273
intro 1274
gen 1275
mp 160 1081 1276
intro 1277
dne 1278
mp 1223 295 1279
intro 1280
spec 91 6 295
subst 691 0 1 1190 1282
mp 1223 295 1283
intro 1284
mp 156 1281 1285
intro 1286
dne 1287
intro 1288
gen 1289
intro 1290
gen 1291
mp 1227 1242 1292
mp 171 1219 1293
intro 1294
= 157 0
imp 1296 83
= 6 157
imp 1298 83
all 1299
imp 1300 83
imp 1297 1301
imp 162 1302
all 1303
= 0 0
imp 1305 83
= 0 157
imp 1307 83
all 1308
imp 1309 83
imp 1306 1310
ind 162
refl 0
law 1313
mp 1305 295 1314
intro 1315
dne 1316
intro 1317
mp 1311 1312 1318
= 157 157
spec 1299 1 295
refl 157
law 1322
mp 1320 1321 1323
intro 1324
intro 1325
intro 1326
gen 1327
mp 1304 1319 1328
mp 163 1295 1329
intro 1330
nz 1
law 1332
+ 5 157
= 1334 858
+ 1 6
= 1336 856
= 6 0
imp 1337 1338
+ 1 140
= 1340 13
= 140 5
imp 1341 1342
all 1343
spec 46 157 295
spec 1344 0 1345
spec 1339 5 1346
+ 17 6
= 1348 1
+ 140 5
= 1350 1
= 1 1192
add0 5
law 1353
refl 858
law 1355
subst 1352 858 5 1354 1356
subst 1351 5 858 1357 295
+ 51 13
= 1 1350
+ 51 17
+ 1361 5
= 1362 1
+ 51 18
= 1364 191
= 25 42
spec 15 5 295
spec 1366 1 1367
refl 767
law 1369
subst 1365 8 13 1368 1370
+ 1361 1
+ 51 25
= 1372 1373
spec 769 5 770
spec 1374 1 1375
subst 1363 767 1359 1371 1376
= 1350 13
= 140 1
spec 1366 51 1367
+ 17 51
= 1 1381
= 1381 1
s 1192
= 1384 157
refl 859
law 1386
subst 1385 858 5 1354 1387
addS 5 0
law 1389
subst 1383 859 6 1388 1390
refl 853
law 1392
subst 1382 853 6 1391 1393
subst 1379 853 762 1380 1394
refl 7
law 1396
subst 1378 6 762 1395 1397
subst 1351 766 1359 1377 1398
subst 1360 7 1359 1399 1397
+ 5 191
+ 17 762
= 1402 1
+ 17 191
= 1404 1373
+ 106 8
+ 5 107
= 1406 1407
all 1408
spec 34 5 295
spec 1409 51 1410
spec 1405 1 1411
subst 1403 767 1359 1371 1412
= 1348 25
refl 1334
law 1415
subst 1414 157 191 872 1416
subst 1349 1401 1359 1413 1417
subst 1349 1359 7 1400 1418
subst 1349 7 858 1358 1419
mp 1335 1347 1420
mp 1296 1333 1421
mp 83 295 1422
intro 1423
gen 1424
mp 151 295 1425
intro 1426
dne 1427
intro 1428
gen 1429
mp 154 1331 1430
intro 1431
= 274 140
imp 1433 83
all 1434
imp 1435 83
spec 1434 1 295
+ 240 5
= 1438 157
= 1 1085
refl 25
law 1441
subst 1440 25 5 295 1442
subst 1096 5 25 1443 1098
= 1438 1
+ 51 42
s 25
s 1085
= 1 1448
= 1448 1
+ 42 51
+ 5 106
+ 1452 51
= 1453 1
+ 1 1361
= 1401 767
spec 34 1 295
spec 33 51 1457
spec 1456 17 1458
+ 1 1381
+ 5 1149
= 1461 8
= 107 1100
spec 15 17 295
spec 1463 51 1464
refl 1460
law 1466
subst 1462 1381 1361 1465 1467
+ 1452 1
= 1469 1407
spec 23 1 295
spec 22 17 1471
spec 1470 51 1472
subst 1454 1460 1455 1468 1473
subst 1454 1455 1446 1459 1474
s 42
= 1 1453
+ 42 0
s 1478
+ 1452 0
s 1480
= 1481 157
add0 42
law 1483
refl 1479
law 1485
subst 1482 1478 42 1484 1486
addS 42 0
law 1488
subst 1454 1479 1476 1487 1489
refl 1451
law 1491
subst 1477 1451 1476 1490 1492
= 1448 157
spec 1463 1 1464
refl 1447
law 1496
subst 1494 25 42 1495 1497
subst 1450 1476 1451 1493 1498
subst 1450 1451 1446 1475 1499
subst 1449 1447 1446 1500 1497
+ 1137 5
= 1502 1
+ 51 1085
= 1504 191
refl 1373
law 1506
subst 1505 25 42 1495 1507
= 1138 1109
spec 769 17 770
spec 1509 1 1510
subst 1503 1373 1446 1508 1511
= 1438 13
= 240 1
= 1 1149
= 1149 1
= 1155 157
refl 1384
law 1518
subst 1517 1192 17 1194 1519
addS 17 0
law 1521
subst 1516 1384 140 1520 1522
refl 1381
law 1524
subst 1515 1381 140 1523 1525
subst 1514 1381 1361 1465 1526
refl 141
law 1528
subst 1513 140 1361 1527 1529
subst 1445 1372 1446 1512 1530
subst 1445 1446 1447 1501 1531
subst 1439 25 5 1444 1532
mp 142 1437 1533
intro 1534
mp 1436 295 1535
intro 1536
gen 1537
mp 101 295 1538
intro 1539
dne 1540
intro 1541
gen 1542
gen 1543
mp 148 1432 1544
intro 1545
* 319 106
+ 1547 1
= 1548 127
imp 1549 83
all 1550
imp 1551 83
* 365 121
+ 1553 1
= 1554 1547
imp 1555 83
all 1556
imp 1557 83
* 5 106
* 121 1
+ 1559 1560
+ 1547 1561
= 1562 127
spec 1556 1561 295
* 17 121
+ 1565 64
+ 1553 1566
* 1 106
= 1567 1568
+ 319 5
= 1 319
+ 365 17
= 1 1572
refl 1570
law 1574
subst 1573 1570 121 295 1575
refl 121
law 1577
subst 1571 121 1570 1576 1578
* 1572 5
+ 1565 1580
+ 1553 1581
* 1572 1
= 1582 1583
= 1 1110
refl 107
law 1586
subst 1585 107 17 295 1587
subst 1086 17 107 1588 1093
= 1582 1
* 1 319
* 106 319
+ 1559 1592
+ 1591 1593
+ 64 1594
* 1570 107
* 1572 1110
= 1 1597
= 1597 1
+ 5 319
* 1600 1100
+ 17 365
+ 5 121
* 1602 1603
= 1604 1
+ 64 1559
+ 1591 1592
+ 1606 1607
* 5 17
+ 1609 1565
* 5 365
* 121 365
+ 1611 1612
+ 1610 1613
= 1614 1
+ 1559 1607
+ 64 1616
+ 1565 1613
+ 1609 1618
+ 1609 1
= 1619 1620
+ 1611 1
+ 1565 1622
+ 1565 1
+ 1611 1624
= 1623 1625
+ 1592 8
+ 1592 1
+ 5 1628
= 1627 1629
all 1630
spec 34 1559 295
spec 1631 1591 1632
spec 1626 1592 1633
refl 1617
law 1635
subst 1621 1616 1594 1634 1636
+ 1610 1
+ 1609 1624
= 1638 1639
* 17 106
+ 1641 5
+ 1642 1
+ 1641 8
= 1643 1644
all 1645
spec 23 64 295
spec 1646 1559 1647
spec 1640 1607 1648
subst 1615 1617 1595 1637 1649
* 5 1100
* 319 1100
+ 1651 1652
* 17 1603
* 365 1603
+ 1654 1655
= 1656 1
+ 1606 1652
+ 1610 1655
= 1659 1638
= 1655 1
* 319 1
+ 1662 1547
* 365 5
+ 1664 1553
= 1665 1
+ 1591 1547
+ 1611 1553
= 1668 1622
* 365 1
* 1 365
= 1670 1671
spec 66 319 295
spec 1672 106 1673
refl 1667
law 1675
subst 1669 1547 1592 1674 1676
+ 1 1553
= 1665 1678
spec 1672 1 1673
refl 1663
law 1681
subst 1679 1662 1591 1680 1682
subst 1666 1667 1607 1677 1683
* 365 8
+ 1664 1670
= 1685 1686
v n7
* 1688 8
* 1688 5
* 1688 1
+ 1690 1691
= 1689 1692
all 1693
spec 74 319 295
spec 1694 1 1695
spec 1687 106 1696
subst 1661 1663 1607 1684 1697
refl 1658
law 1699
subst 1660 1652 1607 1698 1700
+ 1 1655
= 1656 1702
= 1654 1
+ 59 1559
+ 69 1565
+ 1 1565
= 1706 1707
* 1 17
= 70 1709
spec 66 5 295
spec 1710 1 1711
refl 1705
law 1713
subst 1708 59 64 1712 1714
* 106 8
* 106 1
+ 129 1717
= 1716 1718
all 1719
spec 74 5 295
spec 1720 1 1721
spec 72 106 1722
subst 1704 1705 1606 1715 1723
refl 1653
law 1725
subst 1703 1651 1606 1724 1726
subst 1657 1658 1608 1701 1727
* 1602 1
+ 70 1670
= 1729 1730
* 1085 1
+ 1717 59
= 1732 1733
all 1734
spec 80 5 295
spec 1735 319 1736
spec 1731 1100 1737
subst 1605 1653 1608 1728 1738
subst 1605 1608 1595 1650 1739
* 1600 107
* 1602 1110
= 1742 1729
refl 1741
law 1744
subst 1743 107 1100 1116 1745
* 1 1110
= 1597 1747
+ 1 365
= 366 1749
spec 15 319 295
spec 1750 5 1751
refl 1596
law 1753
subst 1748 1570 1600 1752 1754
subst 1599 1741 1601 1746 1755
subst 1599 1601 1595 1740 1756
subst 1598 1596 1595 1757 1754
+ 1591 1559
+ 64 1759
+ 1592 1760
+ 1611 1565
+ 1609 1762
+ 1612 1763
= 1764 1
+ 1592 1759
+ 64 1766
+ 1612 1762
+ 1609 1768
= 1769 1620
= 1768 1
+ 1592 1559
+ 1591 1772
+ 1612 1565
+ 1611 1774
= 1775 1622
+ 1612 1
+ 1 1612
= 1777 1778
spec 15 1592 295
spec 1779 1559 1780
refl 1773
law 1782
subst 1776 1772 1593 1781 1783
+ 1612 1622
+ 1611 1777
= 1785 1786
* 319 1688
+ 1788 8
+ 1788 1
+ 5 1790
= 1789 1791
all 1792
spec 34 1592 295
spec 1793 1591 1794
spec 1787 1559 1795
subst 1771 1773 1594 1784 1796
refl 1767
law 1798
subst 1770 1766 1594 1797 1799
+ 1612 1620
+ 1609 1777
= 1801 1802
spec 1793 64 1794
spec 1803 1759 1804
subst 1765 1767 1595 1800 1805
* 1570 1
+ 1559 1807
+ 1592 1808
+ 1612 1581
= 1810 1777
= 1581 1
+ 64 1591
+ 1559 1813
+ 1609 1611
+ 1565 1815
= 1816 1
+ 1559 1591
+ 64 1818
+ 1565 1611
+ 1609 1820
= 1821 1620
= 1624 1707
spec 15 1559 295
spec 1823 1591 1824
refl 1819
law 1826
subst 1822 1818 1759 1825 1827
+ 1565 1620
= 1829 1639
spec 1631 64 1632
spec 1830 1591 1831
subst 1817 1819 1760 1828 1832
= 1581 1624
= 1580 1
* 1600 1
* 1602 5
= 1837 1
+ 59 1662
+ 69 1664
= 1840 1
+ 64 1662
+ 1609 1664
= 1843 1620
refl 1842
law 1845
subst 1844 1662 1591 1680 1846
+ 1 1664
= 1840 1848
refl 1839
law 1850
subst 1849 59 64 1712 1851
subst 1841 1842 1813 1847 1852
spec 1731 1 1737
subst 1838 1839 1813 1853 1854
= 1580 64
refl 1807
law 1857
subst 1856 1570 1600 1752 1858
subst 1835 1836 1813 1855 1859
refl 1808
law 1861
subst 1834 1807 1813 1860 1862
subst 1812 1814 1760 1833 1863
refl 1809
law 1865
subst 1811 1808 1760 1864 1866
+ 1 1581
= 1582 1868
+ 1547 1808
refl 1870
law 1871
subst 1869 1547 1592 1674 1872
subst 1590 1809 1761 1867 1873
subst 1590 1761 1595 1806 1874
subst 1590 1595 1596 1758 1875
subst 1584 107 17 1589 1876
subst 1569 1570 121 1579 1877
mp 1563 1564 1878
intro 1879
mp 1558 295 1880
intro 1881
gen 1882
mp 110 295 1883
intro 1884
dne 1885
mp 1552 295 1886
intro 1887
gen 1888
mp 125 295 1889
intro 1890
dne 1891
intro 1892
intro 1893
gen 1894
gen 1895
gen 1896
gen 1897
mp 139 1546 1898
intro 1899
+ 121 8
= 1901 17
spec 353 8 295
+ 319 18
= 1904 1
= 1904 13
= 1 121
+ 319 17
= 1 1908
refl 1110
law 1910
subst 1909 1110 106 295 1911
refl 106
law 1913
subst 1907 106 1110 1912 1914
+ 1 1603
+ 1110 1
+ 1908 5
= 1 1918
= 1918 1
+ 1603 1
+ 17 319
+ 1922 5
= 1923 1
+ 5 1113
spec 1409 1 1410
spec 32 121 1926
+ 5 122
+ 17 1570
= 1929 25
+ 1 319
= 351 1931
spec 15 121 295
spec 1932 1 1933
refl 1928
law 1935
subst 1930 122 1113 1934 1936
+ 1922 1
+ 17 351
= 1938 1939
+ 1085 1
= 1941 1406
all 1942
spec 23 5 295
spec 1943 121 1944
spec 1940 1 1945
subst 1924 1928 1925 1937 1946
subst 1924 1925 1916 1927 1947
= 1918 13
spec 1932 5 1933
refl 1917
law 1951
subst 1949 1110 1603 1950 1952
subst 1920 1921 1916 1948 1953
subst 1919 1917 1916 1954 1952
+ 121 13
+ 5 17
+ 319 1957
= 1958 1
+ 1 1110
+ 5 1908
= 1961 8
refl 1960
law 1963
subst 1962 1110 1603 1950 1964
+ 365 8
+ 5 366
= 1966 1967
all 1968
spec 34 121 295
spec 1969 1 1970
spec 1125 5 1971
subst 1959 1960 1916 1965 1972
= 1904 351
refl 1901
law 1975
subst 1974 8 13 1368 1976
subst 1905 1956 1916 1973 1977
subst 1905 1916 1917 1955 1978
subst 1906 1110 106 1915 1979
subst 1905 107 17 1589 1980
mp 1902 1903 1981
intro 1982
mp 355 295 1983
intro 1984
gen 1985
mp 110 295 1986
intro 1987
dne 1988
mp 340 295 1989
intro 1990
gen 1991
mp 110 295 1992
intro 1993
dne 1994
intro 1995
intro 1996
gen 1997
gen 1998
gen 1999
mp 120 1900 2000
intro 2001
= 858 1
spec 100 0 295
= 1192 1
subst 2005 5 1 295 1354
mp 2003 2004 2006
intro 2007
intro 2008
gen 2009
gen 2010
mp 105 2002 2011
intro 2012
= 850 157
spec 94 51 295
= 1 6
subst 2016 157 191 872 1323
subst 855 191 157 2017 852
mp 2014 2015 2018
intro 2019
gen 2020
mp 97 2013 2021
intro 2022
spec 89 1 295
spec 3 1 295
mp 3 2024 2025
intro 2026
gen 2027
mp 92 2023 2028
intro 2029
= 856 1
spec 84 0 295
mp 2031 2032 862
intro 2033
gen 2034
mp 87 2030 2035
intro 2036
+ 106 17
* 2038 5
= 2039 1
* 1 18
* 5 2038
= 2042 1
+ 1709 64
+ 1559 1609
= 2045 1
+ 70 64
+ 129 1609
+ 129 1
= 2048 2049
spec 66 1 295
spec 65 5 2051
refl 2047
law 2053
subst 2050 64 59 2052 2054
+ 1 1609
= 2045 2056
spec 65 17 2051
refl 2044
law 2059
subst 2057 1709 70 2058 2060
subst 2046 2047 77 2055 2061
* 5 107
+ 1559 59
= 2063 2064
spec 73 17 796
spec 2065 5 2066
subst 2043 2044 77 2062 2067
* 2038 1
* 1 2038
= 2069 2070
spec 66 18 295
spec 2071 1 2072
subst 2040 2041 77 2068 2073
gen 2074
gen 2075
gen 2076
mp 81 2037 2077
intro 2078
* 17 1334
* 17 157
+ 69 2081
= 2080 2082
imp 72 2083
all 2084
* 5 856
* 5 0
+ 59 2087
= 2086 2088
ind 72
* 17 858
= 2091 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 2095 2096
* 17 0
= 1 2098
mul0 5
law 2100
refl 2087
law 2102
subst 2099 2087 0 2101 2103
refl 2094
law 2105
subst 2097 0 2087 2104 2106
= 1 2095
add0 59
law 2109
subst 2108 2094 59 2110 2106
subst 2093 2094 2088 2107 2111
= 2091 70
refl 2086
law 2114
subst 2113 856 1 862 2115
subst 2092 59 2088 2112 2116
mp 2089 2090 2117
* 106 1348
= 2119 1
* 17 9
s 18
* 106 2122
= 2123 1
+ 68 17
* 106 18
+ 2126 106
= 2127 1
+ 71 17
* 106 17
+ 2130 129
+ 2131 106
= 2132 1
+ 70 17
+ 69 2134
+ 129 106
+ 2130 2136
+ 2130 1
= 2137 2138
* 106 6
= 1 2140
mulS 17 1
law 2142
refl 2081
law 2144
subst 2141 2081 2134 2143 2145
refl 2135
law 2147
subst 2139 2134 2081 2146 2148
+ 2131 1
+ 2130 2049
= 2150 2151
* 121 106
+ 2153 5
+ 2154 1
+ 2153 8
= 2155 2156
all 2157
spec 23 69 295
spec 2158 70 2159
spec 2152 17 2160
subst 2133 2135 2082 2149 2161
= 2127 1100
refl 2125
law 2164
subst 2163 68 71 295 2165
subst 2128 2129 2082 2162 2166
mulS 17 8
law 2168
subst 2124 2125 2082 2167 2169
= 2119 1717
addS 5 1
law 2172
refl 2080
law 2174
subst 2171 1334 9 2173 2175
subst 2120 2121 2082 2170 2176
intro 2177
gen 2178
mp 2085 2118 2179
gen 2180
gen 2181
mp 75 2079 2182
intro 2183
* 5 157
* 157 5
= 2185 2186
imp 65 2187
all 2188
* 1 0
= 2190 48
ind 65
= 2087 1
* 0 5
= 1 2194
spec 49 1 295
refl 48
law 2197
subst 2195 48 0 2196 2198
mul0 1
law 2200
subst 2193 0 48 2199 2201
mp 2191 2192 2202
* 17 6
= 2204 1
+ 59 5
+ 69 17
= 2207 1
+ 64 5
* 6 17
= 1 2210
spec 62 1 295
spec 61 5 2212
refl 2186
law 2214
subst 2211 2186 2209 2213 2215
= 2207 42
refl 2206
law 2218
subst 2217 59 64 295 2219
subst 2208 2209 2186 2216 2220
mulS 5 1
law 2222
subst 2205 2206 2186 2221 2223
intro 2224
gen 2225
mp 2189 2203 2226
gen 2227
mp 67 2184 2228
intro 2229
* 6 157
+ 2185 157
= 2231 2232
imp 61 2233
all 2234
* 157 0
+ 2190 0
= 2236 2237
ind 61
* 6 0
= 2240 1
= 0 1
+ 2087 0
= 1 2243
add0 2190
law 2245
refl 2237
law 2247
subst 2244 2237 2190 2246 2248
= 1 2087
refl 2190
law 2251
subst 2250 2190 0 2201 2252
subst 2242 2190 2237 2249 2253
mul0 157
law 2255
subst 2241 0 2237 2254 2256
mp 2238 2239 2257
* 140 6
= 2259 1
+ 58 6
* 140 5
+ 2262 140
= 2263 1
+ 60 6
+ 69 5
+ 2266 140
= 2267 1
+ 60 5
s 2269
+ 2266 17
s 2271
= 2272 1
+ 2206 1
s 2274
+ 2207 5
s 2276
= 2277 1
+ 2206 157
+ 2207 6
= 2280 1336
= 1 2204
refl 2185
law 2283
subst 2282 2185 2206 2223 2284
refl 2279
law 2286
subst 2281 2206 2185 2285 2287
= 1 2280
addS 2206 1
law 2290
subst 2289 2279 2275 2291 2287
subst 2278 2279 2232 2288 2292
= 2272 157
+ 2266 1
+ 2096 5
= 2295 2296
+ 2130 5
+ 2298 1
+ 2138 5
= 2299 2300
all 2301
spec 29 59 295
spec 2302 1 2303
spec 2297 5 2304
refl 2270
law 2306
subst 2294 2269 2274 2305 2307
subst 2273 2275 2232 2293 2308
addS 60 5
law 2310
subst 2268 2270 2232 2309 2311
= 2263 1340
refl 2261
law 2314
subst 2313 58 60 295 2315
subst 2264 2265 2232 2312 2316
mulS 6 1
law 2318
subst 2260 2261 2232 2317 2319
intro 2320
gen 2321
mp 2235 2258 2322
gen 2323
mp 63 2230 2324
intro 2325
* 51 157
= 2327 157
imp 56 2328
all 2329
* 51 0
= 2331 0
ind 56
mul0 51
law 2334
mp 2332 2333 2335
* 51 6
= 2337 1
+ 55 51
+ 807 51
= 2340 1
+ 55 0
s 2342
+ 807 0
s 2344
= 2345 1
s 55
s 807
= 2348 157
refl 2347
law 2350
subst 2349 55 1 295 2351
= 2345 157
add0 55
law 2354
refl 2343
law 2356
subst 2353 2342 55 2355 2357
subst 2346 2347 157 2352 2358
addS 55 0
law 2360
subst 2341 2343 157 2359 2361
mulS 51 1
law 2363
subst 2338 2339 157 2362 2364
intro 2365
gen 2366
mp 2330 2336 2367
mp 57 2326 2368
intro 2369
= 785 1
+ 2190 1
+ 2087 5
= 2373 1
= 2373 13
refl 2372
law 2376
subst 2375 2190 0 2201 2377
subst 2374 2 1 2025 2378
mulS 1 0
law 2380
subst 2371 2372 1 2379 2381
gen 2382
mp 54 2370 2383
intro 2384
* 0 157
= 2386 0
imp 49 2387
all 2388
= 185 0
ind 49
mp 2390 2391 1012
* 0 6
= 2393 1
+ 48 0
+ 2194 0
= 2396 1
add0 48
law 2398
subst 2397 48 0 295 2399
mulS 0 1
law 2401
subst 2394 2395 0 2400 2402
intro 2403
gen 2404
mp 2389 2392 2405
mp 50 2385 2406
intro 2407
= 107 25
= 106 17
imp 2409 2410
= 122 8
= 121 5
imp 2412 2413
all 2414
spec 40 17 295
spec 2415 5 2416
spec 2411 1 2417
= 1085 1
= 1452 1
spec 14 5 851
subst 2420 13 8 2421 295
subst 2419 42 8 2422 1495
mp 36 2418 2423
intro 2424
gen 2425
gen 2426
gen 2427
mp 47 2408 2428
intro 2429
+ 17 157
= 2431 1334
imp 2432 37
imp 38 2433
all 2434
= 858 856
imp 2436 98
ind 38
subst 2005 856 1 862 295
subst 987 858 1 2439 1357
intro 2440
mp 2437 2438 2441
= 1447 9
inj 25 8
law 2444
+ 106 6
= 2446 1
subst 2447 1334 9 2173 295
= 1 2446
addS 17 1
law 2450
refl 2431
law 2452
subst 2449 2431 1447 2451 2453
subst 1450 2431 9 2448 2454
mp 2443 2445 2455
mp 36 295 2456
intro 2457
intro 2458
gen 2459
mp 2435 2442 2460
gen 2461
gen 2462
mp 41 2430 2463
intro 2464
+ 106 18
= 2466 1
+ 2038 5
= 2468 1
+ 1957 1
+ 17 106
+ 2471 1
+ 17 107
= 2472 2473
spec 1943 17 1944
spec 2474 1 2475
= 2468 13
spec 1463 5 1464
refl 19
law 2479
subst 2477 18 1957 2478 2480
subst 2469 2470 31 2476 2481
= 1 2468
+ 2038 1
+ 106 25
= 2484 2485
= 1917 1901
all 2487
spec 23 17 295
spec 2488 5 2489
spec 2486 1 2490
subst 2483 19 20 2491 2480
subst 2467 19 31 2482 2492
gen 2493
gen 2494
gen 2495
mp 35 2465 2496
intro 2497
+ 17 13
+ 1085 17
= 1 2500
spec 2488 1 2489
spec 1942 5 2502
refl 26
law 2504
subst 2501 26 2499 2503 2505
= 2466 107
refl 20
law 2508
subst 2507 8 13 1368 2509
subst 2467 2499 26 2506 2510
subst 2469 20 26 2511 2491
gen 2512
gen 2513
gen 2514
mp 30 2498 2515
intro 2516
+ 18 157
+ 17 1334
= 2518 2519
imp 21 2520
all 2521
+ 8 0
+ 5 856
= 2523 2524
ind 21
+ 18 0
= 2527 1
= 18 25
= 1 858
refl 856
law 2531
subst 2530 856 1 862 2532
refl 8
law 2534
subst 2529 1 856 2533 2535
add0 8
law 2537
subst 2528 8 2524 2536 2538
mp 2525 2526 2539
+ 2038 6
= 2541 1
s 19
s 2468
= 2544 1
s 20
s 2466
= 2547 1
+ 17 9
+ 106 2122
= 2550 107
= 1 1348
subst 2552 1334 9 2173 1416
refl 2549
law 2554
subst 2551 9 1334 2553 2555
= 1 2550
addS 17 8
law 2558
subst 2557 2549 2546 2559 2555
subst 2548 2549 2519 2556 2560
= 2544 157
refl 2543
law 2563
subst 2562 19 20 295 2564
subst 2545 2546 2519 2561 2565
addS 18 1
law 2567
subst 2542 2543 2519 2566 2568
intro 2569
gen 2570
mp 2522 2540 2571
gen 2572
gen 2573
mp 24 2517 2574
intro 2575
+ 157 5
= 1334 2577
imp 14 2578
all 2579
= 856 2
ind 14
+ 0 5
= 1 2583
refl 2
law 2585
subst 2584 2 1 2025 2586
subst 2003 1 2 2587 862
mp 2581 2582 2588
= 2122 1
s 13
+ 6 17
= 1 2592
spec 11 1 295
spec 10 5 2594
refl 2577
law 2596
subst 2593 2577 2591 2595 2597
= 2122 157
refl 9
law 2600
subst 2599 8 13 295 2601
subst 2590 2591 2577 2598 2602
subst 1349 9 2577 2603 2173
intro 2604
gen 2605
mp 2580 2589 2606
gen 2607
mp 16 2576 2608
intro 2609
+ 6 157
s 1334
= 2611 2612
imp 10 2613
all 2614
+ 157 0
= 2616 857
ind 10
+ 6 0
= 2619 1
subst 1298 1 856 2533 1323
add0 157
law 2622
subst 2620 157 857 2621 2623
mp 2617 2618 2624
+ 140 6
= 2626 1
s 7
s 1350
= 2629 1
s 9
s 2122
= 2632 157
refl 2631
law 2634
subst 2633 9 1334 2553 2635
= 2629 157
refl 2628
law 2638
subst 2637 7 9 295 2639
subst 2630 2631 2612 2636 2640
addS 6 1
law 2642
subst 2627 2628 2612 2641 2643
intro 2644
gen 2645
mp 2615 2625 2646
gen 2647
mp 12 2610 2648
intro 2649
+ 0 157
= 2651 157
imp 3 2652
all 2653
= 1007 0
ind 3
mp 2655 2656 1009
+ 0 6
= 2658 1
s 2
s 2583
= 2661 157
refl 2660
law 2663
subst 2662 2 1 295 2664
addS 0 1
law 2666
subst 2659 2660 157 2665 2667
intro 2668
gen 2669
mp 2654 2657 2670
mp 4 2650 2671"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((((∀ n3 : Nat, ((((n2 * n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False))) → ((∀ n2 : Nat, ((((n0 * n0) + n2) = n1) → False)) → False)) → ((((∀ n2 : Nat, ((((n0 * n0) + n2) = n1) → False)) → False) → (∀ n2 : Nat, (((((∀ n3 : Nat, ((((n2 * n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False)))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∃ n3 : Nat, (((n2 * n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((Nat.succ n1) + n3) = ((Nat.succ n2) * (Nat.succ n2))))) → (∃ n3 : Nat, ((n0 + n3) = n2)))) → (∃ n2 : Nat, (((n0 * n0) + n2) = n1))) ∧ ((∃ n2 : Nat, (((n0 * n0) + n2) = n1)) → (∀ n2 : Nat, (((∃ n3 : Nat, (((n2 * n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((Nat.succ n1) + n3) = ((Nat.succ n2) * (Nat.succ n2))))) → (∃ n3 : Nat, ((n0 + n3) = n2)))))))) :=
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
