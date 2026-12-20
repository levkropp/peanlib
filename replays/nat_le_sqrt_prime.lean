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
z
s 29
s 30
+ 31 2
* 30 0
s 33
= 32 34
imp 35 6
all 36
imp 37 6
* 2 34
+ 39 30
= 4 40
imp 41 6
all 42
imp 43 6
imp 44 6
imp 38 45
imp 46 6
= 11 31
imp 48 6
all 49
imp 50 6
+ 12 2
* 10 21
s 53
= 52 54
imp 55 6
all 56
imp 57 6
v n4
* 2 54
+ 60 0
= 59 61
imp 62 6
all 63
imp 64 6
imp 65 6
imp 58 66
imp 67 6
v n7
* 0 69
s 70
+ 71 2
s 10
* 73 21
s 74
= 72 75
imp 76 6
all 77
imp 78 6
* 2 75
+ 80 70
= 59 81
imp 82 6
all 83
imp 84 6
imp 85 6
imp 79 86
imp 87 6
imp 68 88
imp 51 89
all 90
all 91
s 21
+ 93 2
s 31
* 95 0
s 96
= 94 97
imp 98 6
all 99
imp 100 6
* 2 97
+ 102 21
= 4 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 101 108
imp 109 6
imp 110 6
imp 92 111
imp 112 6
imp 113 6
imp 47 114
imp 115 6
imp 116 6
all 117
imp 118 6
imp 119 6
all 120
imp 121 6
+ 0 2
= 123 4
imp 124 6
all 125
imp 126 6
imp 122 127
all 128
imp 28 129
imp 129 28
imp 131 6
imp 130 132
imp 133 6
all 134
all 135"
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
s 51
+ 341 1
* 51 5
s 343
= 342 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 51
= 17 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 169 0
imp 358 89
all 359
imp 360 89
v n6
* 5 362
s 363
+ 364 1
s 168
* 366 112
s 367
= 365 368
imp 369 89
all 370
imp 371 89
* 1 368
+ 373 363
= 127 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 372 379
imp 380 89
imp 292 381
imp 361 382
all 383
all 384
+ 246 1
= 386 344
imp 387 89
all 388
imp 389 89
+ 349 112
= 17 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 390 396
imp 397 89
imp 398 89
imp 385 399
imp 400 89
imp 401 89
imp 357 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
= 1 51
imp 410 411
all 412
all 413
+ 51 1
= 415 6
imp 416 89
all 417
imp 418 89
all 419
= 264 17
imp 421 89
all 422
imp 423 89
imp 424 89
imp 263 425
imp 426 89
imp 427 89
all 428
imp 429 89
all 430
all 431
imp 301 292
all 433
all 434
all 435
all 436
imp 292 89
all 438
imp 439 89
all 440
all 441
all 442
s 362
= 169 444
imp 445 89
all 446
imp 447 89
v n7
* 5 449
s 450
+ 451 1
= 452 368
imp 453 89
all 454
imp 455 89
+ 373 450
= 127 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 456 462
imp 463 89
imp 292 464
imp 448 465
all 466
all 467
s 223
* 469 5
s 470
= 386 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 112
= 17 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
imp 484 89
imp 468 485
imp 486 89
imp 487 89
imp 357 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
= 169 449
imp 497 89
all 498
imp 499 89
v n8
* 5 501
s 502
+ 503 1
= 504 368
imp 505 89
all 506
imp 507 89
+ 373 502
= 127 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 508 514
imp 515 89
imp 292 516
imp 500 517
all 518
all 519
* 226 5
s 521
= 386 522
imp 523 89
all 524
imp 525 89
* 1 522
+ 527 112
= 17 528
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
imp 520 536
imp 537 89
imp 538 89
imp 357 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 544 89
all 545
imp 546 89
* 1 112
= 5 548
imp 549 89
imp 547 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 496 555
all 556
all 557
all 558
= 224 522
imp 560 89
all 561
imp 562 89
+ 527 127
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 563 569
imp 570 89
imp 571 89
imp 520 572
imp 573 89
imp 574 89
imp 357 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 547 104
imp 583 584
all 585
all 586
all 587
all 588
= 415 17
imp 590 89
all 591
imp 592 89
= 415 5
imp 594 89
all 595
imp 596 89
= 415 69
imp 598 89
all 599
imp 600 89
imp 597 601
imp 593 602
all 603
all 604
* 112 1
= 606 17
imp 607 89
all 608
imp 609 89
= 606 69
imp 611 89
all 612
imp 613 89
imp 610 614
all 615
all 616
all 617
imp 173 108
all 619
all 620
= 25 69
imp 622 89
all 623
imp 624 89
imp 597 625
all 626
all 627
= 8 112
imp 629 89
all 630
imp 631 89
= 59 17
imp 633 89
all 634
imp 635 89
imp 632 636
imp 597 637
all 638
imp 121 89
imp 639 640
imp 641 89
imp 642 89
imp 597 643
imp 644 89
imp 645 89
all 646
imp 647 89
all 648
all 649
imp 597 197
all 651
* 5 5
* 5 653
s 654
= 58 655
imp 656 89
all 657
imp 658 89
imp 597 659
all 660
* 112 17
* 662 59
* 148 70
= 663 664
all 665
all 666
all 667
all 668
= 415 127
imp 670 89
all 671
imp 672 89
= 8 127
imp 674 89
all 675
imp 676 89
= 59 225
imp 678 89
all 679
imp 680 89
imp 677 681
imp 597 682
all 683
= 25 112
imp 685 89
all 686
imp 687 89
* 168 225
s 689
* 690 5
* 246 225
s 692
* 693 1
s 694
= 691 695
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 219 702
imp 688 703
imp 684 704
imp 673 705
all 706
all 707
all 708
all 709
s 70
* 5 711
+ 712 1
* 17 713
s 714
s 69
* 716 711
= 715 717
all 718
all 719
all 720
= 59 112
imp 722 89
all 723
imp 724 89
imp 204 725
imp 597 726
all 727
= 7 112
imp 729 89
all 730
imp 731 89
* 6 127
s 733
* 734 1
* 308 17
s 736
= 735 737
imp 738 89
all 739
imp 740 89
imp 732 741
all 742
imp 743 89
all 744
imp 745 89
imp 728 746
imp 593 747
all 748
all 749
s 251
+ 662 5
* 751 752
+ 17 753
* 1 752
+ 755 17
* 756 246
+ 757 5
= 754 758
all 759
all 760
all 761
all 762
* 308 1
= 764 5
imp 765 89
all 766
imp 767 89
+ 225 5
= 769 314
imp 770 89
all 771
imp 772 89
imp 773 89
imp 312 774
imp 775 89
imp 768 776
imp 321 777
all 778
all 779
all 780
all 781
all 782
= 415 112
imp 784 89
all 785
imp 786 89
= 59 127
imp 788 89
all 789
imp 790 89
imp 632 791
imp 597 792
all 793
= 5 314
imp 795 89
all 796
imp 797 89
imp 798 89
imp 312 799
imp 800 89
= 169 225
imp 802 89
all 803
imp 804 89
* 168 362
s 806
= 7 807
imp 808 89
all 809
imp 810 89
* 1 807
+ 812 5
= 449 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 811 818
imp 819 89
= 112 813
imp 821 89
all 822
imp 823 89
imp 824 89
imp 811 825
imp 826 89
imp 820 827
imp 805 828
all 829
all 830
imp 831 89
imp 801 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 632 837
imp 794 838
imp 787 839
all 840
all 841
all 842
all 843
imp 292 677
all 845
all 846
all 847
all 848
= 128 5
imp 850 89
all 851
imp 852 89
* 168 127
s 854
= 7 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 5
= 112 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
imp 820 868
imp 805 869
all 870
all 871
imp 872 89
all 873
imp 874 89
imp 853 875
imp 639 876
imp 597 877
all 878
all 879
all 880
all 881
s 231
= 386 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 112
= 17 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
= 169 362
imp 897 89
all 898
imp 899 89
* 168 449
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 501 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 292
imp 900 916
all 917
all 918
imp 919 89
imp 896 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
all 928
all 929
all 930
all 931
* 168 501
s 933
= 7 934
imp 935 89
all 936
imp 937 89
v n9
* 1 934
+ 940 5
= 939 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 938 946
imp 947 89
imp 948 820
imp 805 949
all 950
all 951
= 169 112
imp 953 89
all 954
imp 955 89
= 225 861
imp 957 89
all 958
imp 959 89
imp 960 89
imp 859 961
imp 962 89
imp 963 820
imp 956 964
imp 952 965
all 966
all 967
all 968
all 969
all 970
all 971
all 972
imp 900 465
all 974
all 975
imp 896 89
imp 976 977
imp 978 89
imp 979 89
imp 357 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
* 112 225
s 989
+ 990 1
= 991 471
imp 992 89
all 993
imp 994 89
+ 476 989
= 17 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 995 1001
imp 1002 89
imp 1003 89
imp 468 1004
imp 1005 89
imp 1006 89
imp 357 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 988 1015
all 1016
all 1017
all 1018
* 5 225
s 1020
+ 1021 1
= 1022 368
imp 1023 89
all 1024
imp 1025 89
+ 373 1020
= 127 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1026 1032
imp 1033 89
imp 292 1034
imp 361 1035
all 1036
all 1037
imp 357 89
imp 1038 1039
imp 1040 89
imp 1041 89
imp 357 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
all 1050
= 169 51
imp 1052 89
all 1053
imp 1054 89
imp 1055 1035
all 1056
all 1057
* 341 5
s 1059
= 386 1060
imp 1061 89
all 1062
imp 1063 89
* 1 1060
+ 1065 112
= 17 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1064 1071
imp 1072 89
imp 1073 89
imp 1058 1074
imp 1075 89
imp 1076 89
imp 357 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
all 1085
= 169 341
imp 1087 89
all 1088
imp 1089 89
imp 1090 1035
all 1091
all 1092
* 112 112
s 1094
+ 1095 1
s 341
* 1097 5
s 1098
= 1096 1099
imp 1100 89
all 1101
imp 1102 89
* 1 1099
+ 1104 1094
= 17 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 1103 1110
imp 1111 89
imp 1112 89
imp 1093 1113
imp 1114 89
imp 1115 89
imp 357 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
all 1124
* 0 0
+ 1126 1
= 1127 0
imp 1128 89
all 1129
imp 1130 89
* 51 51
= 415 1132
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
imp 1131 1137
imp 1138 89
imp 186 89
imp 1140 204
all 1141
all 1142
s 653
+ 1144 1
* 6 6
= 1145 1146
imp 1147 89
all 1148
imp 1149 89
all 1150
+ 653 1
= 1152 653
imp 1153 89
all 1154
imp 1155 89
imp 1150 89
imp 1156 1157
imp 1158 89
all 1159
= 1152 17
imp 1161 89
all 1162
imp 1163 89
= 169 1146
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
imp 1164 1169
imp 1170 89
= 1152 246
imp 1172 89
all 1173
imp 1174 89
s 246
+ 1176 1
= 1177 1146
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
imp 1175 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1171 1187
all 1188
all 1189
imp 1171 89
all 1191
imp 1192 89
all 1193
* 17 17
+ 1195 1
= 1196 112
imp 1197 89
all 1198
imp 1199 89
= 1152 112
imp 1201 89
all 1202
imp 1203 89
= 386 1146
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
imp 1204 1209
imp 1210 89
imp 1211 108
imp 1200 1212
all 1213
all 1214
all 1215
imp 1090 465
all 1217
all 1218
= 386 1099
imp 1220 89
all 1221
imp 1222 89
+ 1104 112
= 17 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 1223 1229
imp 1230 89
imp 1231 89
imp 1219 1232
imp 1233 89
imp 1234 89
imp 357 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 204
all 1244
imp 1171 121
all 1246
imp 1245 1247
imp 1247 1245
hyp
= 1 5
* 225 225
s 1252
+ 1253 1
= 1254 1099
imp 1255 89
all 1256
imp 1257 89
+ 1104 1252
= 17 1259
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
imp 1258 1264
imp 1265 89
imp 1266 89
imp 1219 1267
imp 1268 89
imp 1269 89
imp 357 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1090 517
all 1279
all 1280
= 224 1099
imp 1282 89
all 1283
imp 1284 89
+ 1104 127
= 17 1286
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
imp 1285 1291
imp 1292 89
imp 1293 89
imp 1281 1294
imp 1295 89
imp 1296 89
imp 357 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1281 1232
imp 1306 89
imp 1307 89
imp 357 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
imp 1316 104
imp 1305 1317
* 5 939
s 1319
+ 1320 1
= 1321 368
imp 1322 89
all 1323
imp 1324 89
+ 373 1319
= 127 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 1325 1331
imp 1332 89
imp 292 1333
imp 1090 1334
all 1335
all 1336
imp 1337 1294
imp 1338 89
imp 1339 89
imp 357 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1337 1232
imp 1349 89
imp 1350 89
imp 357 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
imp 1359 104
imp 1348 1360
all 1361
v n10
* 5 1363
s 1364
+ 1365 1
= 1366 368
imp 1367 89
all 1368
imp 1369 89
+ 373 1364
= 127 1371
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
imp 1370 1376
imp 1377 89
imp 292 1378
imp 500 1379
all 1380
all 1381
imp 1382 572
imp 1383 89
imp 1384 89
imp 357 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
imp 1382 536
imp 1394 89
imp 1395 89
imp 357 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 1404 104
imp 1393 1405
all 1406
all 1407
spec 588 17 1250
spec 1408 341 1409
spec 1362 1 1410
spec 1318 1195 1411
mp 1243 1412 1250
spec 1124 17 1250
mp 1278 1413 1414
refl 1
law 1416
subst 1251 1 1195 1415 1417
imp 1211 89
all 1419
spec 1193 5 1250
* 127 127
+ 1422 1
= 1423 112
imp 1424 89
all 1425
imp 1426 89
= 1423 653
imp 1428 89
all 1429
imp 1430 89
+ 1252 1
= 1432 1195
imp 1433 89
all 1434
imp 1435 89
= 1196 5
imp 1437 89
all 1438
imp 1439 89
= 1432 5
imp 1441 89
all 1442
imp 1443 89
imp 1440 1444
imp 1436 1445
* 362 362
+ 1447 1
= 1448 17
imp 1449 89
all 1450
imp 1451 89
= 1448 5
imp 1453 89
all 1454
imp 1455 89
imp 108 1456
imp 1452 1457
all 1458
* 1 1
spec 125 1094 1250
spec 1459 1460 1461
spec 1446 17 1462
+ 225 1
= 1464 17
imp 1465 89
all 1466
imp 1467 89
= 1464 5
imp 1469 89
all 1470
imp 1471 89
= 1432 69
imp 1473 89
all 1474
imp 1475 89
imp 1472 1476
imp 1468 1477
+ 362 1
= 1479 112
imp 1480 89
all 1481
imp 1482 89
* 362 17
+ 1484 1
= 1485 148
imp 1486 89
all 1487
imp 1488 89
imp 108 1489
imp 1483 1490
all 1491
+ 449 1
= 1493 112
imp 1494 89
all 1495
imp 1496 89
* 449 17
+ 1498 1
= 1499 148
imp 1500 89
all 1501
imp 1502 89
imp 108 1503
imp 1497 1504
all 1505
all 1506
spec 157 112 1250
spec 1507 1 1508
spec 1492 112 1509
spec 1478 1 1510
= 1152 127
imp 1512 89
all 1513
imp 1514 89
= 224 1146
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
imp 1515 1520
imp 1521 89
imp 1522 1472
spec 1523 1 1250
mp 1211 1524 1250
mp 853 1511 1525
mp 853 1526 1525
mp 1431 1463 1527
mp 1204 1250 1250
intro 1529
intro 1530
mp 1210 1250 1531
intro 1532
dne 1533
mp 1204 1528 1534
mp 1427 1250 1535
intro 1536
gen 1537
mp 1420 1421 1538
intro 1539
dne 1540
subst 632 1195 1 1418 1541
intro 1542
gen 1543
intro 1544
mp 1249 1250 1545
+ 1094 1
= 1547 17
imp 1548 89
all 1549
imp 1550 89
imp 1211 853
imp 1427 1552
= 1196 127
imp 1554 89
all 1555
imp 1556 89
imp 1522 108
imp 1557 1558
all 1559
spec 1215 5 1250
spec 1560 17 1561
spec 1553 1 1562
imp 1316 632
spec 1564 1195 1250
mp 1278 1565 1414
mp 1551 1563 1566
mp 1171 1567 1250
intro 1568
gen 1569
intro 1570
mp 1248 1546 1571
intro 1572
gen 1573
gen 1574
intro 1575
imp 219 89
spec 1142 1 1250
spec 1141 5 1578
= 386 112
imp 1580 89
all 1581
imp 1582 89
spec 181 17 1250
+ 1146 1
= 1585 112
imp 1586 89
all 1587
imp 1588 89
* 168 168
= 224 1590
imp 1591 89
all 1592
imp 1593 89
+ 1590 1
= 1595 5
imp 1596 89
all 1597
imp 1598 89
= 224 5
imp 1600 89
all 1601
imp 1602 89
imp 1599 1603
imp 1594 1604
+ 226 1
= 1606 17
imp 1607 89
all 1608
imp 1609 89
= 1606 5
imp 1611 89
all 1612
imp 1613 89
imp 108 1614
imp 1610 1615
all 1616
* 193 193
spec 125 168 1250
spec 1617 1618 1619
spec 1605 17 1620
mp 1208 1250 1250
intro 1622
intro 1623
mp 1210 1250 1624
intro 1625
dne 1626
mp 1208 1621 1627
= 1585 1195
imp 1629 89
all 1630
imp 1631 89
= 1595 1094
imp 1633 89
all 1634
imp 1635 89
= 1547 5
imp 1637 89
all 1638
imp 1639 89
imp 1640 1599
imp 1636 1641
* 246 246
+ 1643 1
= 1644 17
imp 1645 89
all 1646
imp 1647 89
= 1644 5
imp 1649 89
all 1650
imp 1651 89
imp 108 1652
imp 1648 1653
all 1654
spec 125 1618 1250
spec 1655 653 1656
spec 1642 17 1657
= 1595 148
imp 1659 89
all 1660
imp 1661 89
imp 186 1662
imp 956 1663
= 386 127
imp 1665 89
all 1666
imp 1667 89
* 246 17
+ 1669 1
* 127 5
= 1670 1671
imp 1672 89
all 1673
imp 1674 89
imp 108 1675
imp 1668 1676
all 1677
= 224 112
imp 1679 89
all 1680
imp 1681 89
* 223 17
+ 1683 1
= 1684 148
imp 1685 89
all 1686
imp 1687 89
imp 108 1688
imp 1682 1689
all 1690
all 1691
spec 157 193 1250
spec 1692 5 1693
spec 1678 193 1694
spec 1664 5 1695
mp 219 1696 1250
mp 219 1697 1250
mp 1632 1658 1698
mp 1200 1699 1250
mp 1589 1628 1700
mp 1583 1584 1701
intro 1702
mp 1577 1579 1703
intro 1704
intro 1705
gen 1706
gen 1707
gen 1708
mp 1216 1576 1709
intro 1710
= 1152 168
imp 1712 89
all 1713
imp 1714 89
+ 366 1
= 1716 1146
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 1715 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1193 1726
all 1727
= 1152 0
imp 1729 89
all 1730
imp 1731 89
= 415 1146
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
imp 1732 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
ind 1193
spec 1740 0 1250
mp 1139 1744 1250
intro 1745
mp 1742 1743 1746
= 1152 223
imp 1748 89
all 1749
imp 1750 89
+ 469 1
= 1752 1146
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
imp 1751 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1211 1762
spec 1189 5 1250
spec 1763 1 1764
mp 1171 1765 1250
mp 1187 1250 1766
intro 1767
gen 1768
mp 1192 1250 1769
intro 1770
dne 1771
intro 1772
gen 1773
mp 1728 1747 1774
mp 1194 1711 1775
intro 1776
= 1585 168
imp 1778 89
all 1779
imp 1780 89
s 6
* 1782 1782
= 1716 1783
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 1781 1788
imp 1789 89
spec 1185 193 1250
* 366 366
= 7 1792
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 1599 1797
imp 1798 89
= 8 1590
imp 1800 89
all 1801
imp 1802 89
= 1146 1
imp 1803 1804
imp 1599 1805
spec 214 1618 1250
spec 1806 6 1807
= 1177 5
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
= 8 246
imp 1814 89
all 1815
imp 1816 89
imp 1813 1817
spec 1142 6 1250
spec 1818 1618 1819
mp 1721 1820 1250
mp 1781 1808 1821
mp 1168 1250 1250
intro 1823
intro 1824
mp 1170 1250 1825
intro 1826
dne 1827
mp 1168 1822 1828
spec 1159 193 1250
subst 1799 1618 6 1829 1830
mp 1790 1791 1831
intro 1832
mp 1187 1250 1833
intro 1834
spec 1185 1 1250
= 25 168
imp 1837 89
all 1838
imp 1839 89
imp 121 1440
imp 1200 1841
imp 108 1640
imp 1551 1843
all 1844
spec 125 1460 1250
spec 1845 5 1846
spec 1842 6 1847
mp 1164 1250 1250
intro 1849
intro 1850
mp 1170 1250 1851
intro 1852
dne 1853
mp 1164 1848 1854
spec 102 5 1250
mp 1840 1855 1856
mp 1715 1250 1857
mp 1720 1858 1250
intro 1859
mp 1723 1836 1860
intro 1861
mp 1187 1250 1862
intro 1863
mp 1721 1835 1864
intro 1865
dne 1866
intro 1867
gen 1868
gen 1869
mp 1190 1777 1870
intro 1871
spec 92 1460 1250
mp 1156 1250 1873
spec 1150 1 1250
mp 1150 1874 1875
intro 1876
gen 1877
mp 1160 1872 1878
intro 1879
s 1460
+ 1 1
+ 1881 1882
= 1883 1618
spec 1148 1882 1250
+ 5 5
+ 1144 1886
= 1887 1
+ 1 1460
+ 1 1889
+ 51 1890
= 1 1146
* 415 415
+ 51 5
* 1894 1894
= 1895 1
+ 415 1889
+ 1894 1
+ 51 8
= 1898 1899
all 1900
spec 23 51 1250
spec 1901 1 1902
spec 1900 1889 1903
* 51 415
* 1 415
+ 1905 1906
* 51 1894
* 5 1894
+ 1908 1909
= 1910 1
+ 415 1906
+ 1894 1909
= 1913 1898
= 1909 1
+ 52 1460
* 5 51
+ 1917 653
+ 1 653
= 1918 1919
spec 53 1 1250
refl 1916
law 1922
subst 1920 52 1 1921 1923
* 5 415
+ 1917 59
= 1925 1926
spec 74 1 1250
spec 73 51 1928
spec 1927 1 1929
subst 1915 1916 1889 1924 1930
refl 1912
law 1932
subst 1914 1906 1889 1931 1933
+ 1 1909
= 1910 1935
= 1908 1
+ 1132 55
+ 1132 343
= 1939 1
+ 51 55
+ 51 343
= 1942 415
spec 56 1 1250
refl 1941
law 1945
subst 1943 55 1 1944 1946
+ 1 343
= 1939 1948
spec 56 51 1250
refl 1938
law 1951
subst 1949 1132 51 1950 1952
subst 1940 1941 415 1947 1953
= 1905 1938
* 51 8
+ 343 55
= 1956 1957
all 1958
spec 74 51 1250
spec 1959 51 1960
spec 1955 1 1961
subst 1937 1938 415 1954 1962
refl 1907
law 1964
subst 1936 1905 415 1963 1965
subst 1911 1912 1897 1934 1966
* 1894 1
+ 55 59
= 1968 1969
all 1970
spec 80 51 1250
spec 1971 1 1972
spec 1970 415 1973
subst 1896 1907 1897 1967 1974
subst 1896 1897 1891 1904 1975
* 415 193
* 1894 6
= 1978 1968
= 6 1
+ 1 51
spec 15 1 1250
spec 14 51 1982
+ 5 51
= 1 1984
= 1984 1
+ 1 0
s 1987
+ 5 0
s 1989
= 1990 193
add0 1
law 1992
refl 1988
law 1994
subst 1991 1987 1 1993 1995
addS 1 0
law 1997
subst 1986 1988 193 1996 1998
refl 1981
law 2000
subst 1985 1981 193 1999 2001
subst 1980 1981 415 1983 2002
refl 1977
law 2004
subst 1979 193 415 2003 2005
* 1 6
= 1146 2007
refl 1618
law 2009
subst 2008 193 415 2003 2010
subst 1804 1977 1893 2006 2011
subst 1804 1893 1891 1976 2012
subst 1892 1618 1891 2013 2010
+ 51 1460
+ 2015 1882
+ 51 653
+ 2017 1886
= 2018 1
+ 1460 1882
+ 51 2020
+ 653 1886
+ 51 2022
= 2023 415
= 2022 1
+ 1460 1
+ 1 2026
+ 653 5
+ 5 2028
= 2029 8
= 1152 1919
spec 15 1460 1250
spec 2031 1 2032
refl 2027
law 2034
subst 2030 2026 1889 2033 2035
+ 653 8
+ 5 1152
= 2037 2038
+ 1195 8
+ 5 1196
= 2040 2041
all 2042
spec 34 1460 1250
spec 2043 1 2044
spec 2039 1 2045
subst 2025 2027 1890 2036 2046
refl 2021
law 2048
subst 2024 2020 1890 2047 2049
+ 2017 1
+ 51 1152
= 2051 2052
spec 1901 1460 1902
spec 2053 1882 2054
subst 2019 2021 1891 2050 2055
+ 1 1886
= 1887 2057
= 1144 1
+ 1460 51
spec 2031 51 2032
+ 653 51
= 1 2062
= 2062 1
+ 1460 0
s 2065
+ 653 0
s 2067
= 2068 193
add0 1460
law 2070
refl 2066
law 2072
subst 2069 2065 1460 2071 2073
addS 1460 0
law 2075
subst 2064 2066 1881 2074 2076
refl 2060
law 2078
subst 2063 2060 1881 2077 2079
subst 2059 2060 2015 2061 2080
refl 1883
law 2082
subst 2058 1881 2015 2081 2083
subst 1888 2016 1891 2056 2084
subst 1888 1891 1618 2014 2085
mp 1884 1885 2086
intro 2087
gen 2088
mp 1151 1880 2089
intro 2090
imp 204 89
spec 221 1 1250
spec 220 5 2093
mp 2092 2094 1250
mp 186 1250 2095
intro 2096
dne 2097
intro 2098
gen 2099
gen 2100
mp 1143 2091 2101
intro 2102
+ 1126 0
= 2104 0
spec 1129 0 1250
= 2104 1
+ 0 0
add0 0
law 2109
= 2104 1987
mul0 0
law 2112
refl 2104
law 2114
subst 2111 1126 0 2113 2115
subst 2107 2108 0 2110 2116
mp 2105 2106 2117
intro 2118
mp 1131 1250 2119
+ 51 0
= 2121 1132
spec 1134 0 1250
= 2121 1
= 1 1132
refl 1132
law 2126
subst 2125 1132 51 1950 2127
add0 51
law 2129
subst 2124 51 1132 2128 2130
mp 2122 2123 2131
intro 2132
mp 1136 2120 2133
intro 2134
mp 1139 2103 2135
intro 2136
imp 1055 382
all 2138
all 2139
imp 2140 1074
imp 2141 89
imp 2142 89
imp 357 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 1090 382
all 2152
all 2153
* 112 127
s 2155
+ 2156 1
= 2157 1099
imp 2158 89
all 2159
imp 2160 89
+ 1104 2155
= 17 2162
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
imp 2161 2167
imp 2168 89
imp 2169 89
imp 2154 2170
imp 2171 89
imp 2172 89
imp 357 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2151 2181
spec 1018 1 1250
spec 1017 51 2183
spec 2182 1 2184
spec 1085 1 1250
mp 1085 2185 2186
gen 2187
mp 1125 2137 2188
intro 2189
= 2157 1060
imp 2191 89
all 2192
imp 2193 89
+ 1065 2155
= 17 2195
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 2194 2200
imp 2201 89
imp 2202 89
imp 2140 2203
imp 2204 89
imp 2205 89
imp 357 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 410 2214
spec 1017 0 2183
spec 2215 51 2216
spec 1050 1 1250
mp 1050 2217 2218
subst 2151 55 1 1944 2219
gen 2220
mp 1086 2190 2221
intro 2222
= 51 350
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 348 2228
imp 2229 89
= 51 285
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 283 2235
imp 2236 89
* 5 127
s 2238
+ 2239 1
= 2240 368
imp 2241 89
all 2242
imp 2243 89
+ 373 2238
= 51 2245
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
imp 2244 2250
imp 2251 89
imp 2237 2252
imp 361 2253
all 2254
all 2255
imp 2230 89
imp 2256 2257
imp 2258 89
imp 2259 89
imp 2230 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
spec 1048 51 1250
s 1132
= 342 2267
imp 2268 89
all 2269
imp 2270 89
* 1 2267
+ 2272 51
= 51 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2271 2278
imp 2279 89
* 168 51
s 2281
= 7 2282
imp 2283 89
all 2284
imp 2285 89
* 1 2282
+ 2287 5
= 51 2288
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
imp 2286 2293
imp 2294 89
* 5 112
s 2296
+ 2297 1
* 366 51
s 2299
= 2298 2300
imp 2301 89
all 2302
imp 2303 89
* 1 2300
+ 2305 2296
= 51 2306
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 2304 2311
imp 2312 89
imp 2295 2313
imp 361 2314
all 2315
all 2316
imp 2280 89
imp 2317 2318
imp 2319 89
imp 2320 89
imp 2280 2321
imp 2322 89
spec 2263 51 1250
+ 341 0
= 2325 2267
spec 2269 0 1250
= 2325 1
+ 51 51
= 1 2267
= 2267 1
= 1 2329
= 2329 1
s 2121
= 2334 193
refl 2334
law 2336
subst 2335 2121 51 2130 2337
addS 51 0
law 2339
subst 2333 2334 341 2338 2340
refl 2329
law 2342
subst 2332 2329 341 2341 2343
= 2267 193
refl 2267
law 2346
subst 2345 1132 51 1950 2347
subst 2331 341 2329 2344 2348
subst 2330 2267 2329 2349 2347
+ 2329 0
add0 2329
law 2352
= 2325 1987
refl 2325
law 2355
subst 2354 341 2329 2344 2356
subst 2328 2351 2329 2353 2357
subst 2328 2329 2267 2350 2358
mp 2326 2327 2359
intro 2360
mp 2271 1250 2361
* 0 2267
+ 2363 51
= 51 2364
spec 2275 0 1250
= 1 2364
= 2364 1
+ 0 51
spec 3 51 1250
= 2364 1981
= 2363 1
* 0 2329
spec 49 2329 1250
= 2363 48
refl 2363
law 2376
subst 2375 2267 2329 2349 2377
subst 2372 2373 0 2374 2378
refl 2364
law 2380
subst 2371 2363 0 2379 2381
subst 2368 2369 51 2370 2382
subst 2367 2364 51 2383 2381
mp 2365 2366 2384
intro 2385
mp 2277 2362 2386
intro 2387
mp 2280 1250 2388
= 169 17
imp 2390 89
all 2391
imp 2392 89
spec 181 5 1250
= 2 17
imp 2395 89
all 2396
imp 2397 89
= 386 0
imp 2399 89
all 2400
imp 2401 89
= 386 5
imp 2403 89
all 2404
imp 2405 89
imp 97 2406
imp 2402 2407
= 224 17
imp 2409 89
all 2410
imp 2411 89
imp 108 1603
imp 2412 2413
all 2414
spec 125 6 1250
spec 2415 0 2416
spec 2408 5 2417
mp 361 2418 1250
spec 97 5 1250
mp 2398 2419 2420
mp 2393 2394 2421
intro 2422
dne 2423
intro 2424
intro 2425
gen 2426
gen 2427
mp 2317 1250 2428
mp 2280 2429 2388
intro 2430
mp 2320 2389 2431
intro 2432
mp 2323 2324 2433
intro 2434
mp 2265 2266 2435
intro 2436
gen 2437
mp 1051 2223 2438
intro 2439
s 449
= 169 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 517
all 2446
all 2447
* 127 362
s 2449
+ 2450 1
s 226
* 2452 5
s 2453
= 2451 2454
imp 2455 89
all 2456
imp 2457 89
* 1 2454
+ 2459 2449
= 17 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 2458 2465
imp 2466 89
imp 2467 89
imp 2448 2468
imp 2469 89
imp 2470 89
imp 357 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
s 501
= 169 2480
imp 2481 89
all 2482
imp 2483 89
imp 2484 1334
all 2485
all 2486
* 225 449
s 2488
+ 2489 1
s 444
* 2491 5
s 2492
= 2490 2493
imp 2494 89
all 2495
imp 2496 89
* 1 2493
+ 2498 2488
= 17 2499
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
imp 2497 2504
imp 2505 89
imp 2506 89
imp 2487 2507
imp 2508 89
imp 2509 89
imp 357 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
= 7 690
imp 2519 89
all 2520
imp 2521 89
* 1 690
+ 2523 5
= 362 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
imp 2522 2529
imp 2530 89
imp 2531 292
imp 2484 2532
all 2533
all 2534
imp 2535 89
imp 2506 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
s 2441
* 2544 5
s 2545
= 386 2546
imp 2547 89
all 2548
imp 2549 89
* 1 2546
+ 2551 112
= 17 2552
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
imp 2550 2557
imp 2558 89
s 939
= 169 2560
imp 2561 89
all 2562
imp 2563 89
imp 820 292
imp 2564 2565
all 2566
all 2567
imp 2568 89
imp 2559 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
* 17 127
= 939 908
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
imp 906 2583
imp 2584 89
imp 2585 292
imp 900 2586
all 2587
all 2588
imp 2589 89
imp 896 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
all 2598
all 2599
spec 931 5 1250
spec 2600 1 2601
spec 929 246 2602
spec 2577 2578 2603
imp 2564 1379
all 2605
all 2606
* 362 501
s 2608
+ 2609 1
= 2610 2546
imp 2611 89
all 2612
imp 2613 89
+ 2551 2608
= 17 2615
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 2614 2620
imp 2621 89
imp 2622 89
imp 2607 2623
imp 2624 89
imp 2625 89
imp 357 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
s 1363
= 169 2635
imp 2636 89
all 2637
imp 2638 89
v n11
* 5 2640
s 2641
+ 2642 1
= 2643 368
imp 2644 89
all 2645
imp 2646 89
+ 373 2641
= 127 2648
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
imp 2647 2653
imp 2654 89
imp 292 2655
imp 2639 2656
all 2657
all 2658
* 449 939
s 2660
+ 2661 1
s 2480
* 2663 5
s 2664
= 2662 2665
imp 2666 89
all 2667
imp 2668 89
* 1 2665
+ 2670 2660
= 17 2671
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
imp 2669 2676
imp 2677 89
imp 2678 89
imp 2659 2679
imp 2680 89
imp 2681 89
imp 357 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
= 112 350
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 348 2695
imp 2696 89
= 225 285
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 283 2702
imp 2703 89
= 225 1371
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
imp 1370 2709
imp 2710 89
imp 2704 2711
imp 2564 2712
all 2713
all 2714
= 112 2615
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 2614 2720
imp 2721 89
imp 2722 89
imp 2715 2723
imp 2724 89
imp 2725 89
imp 2697 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
spec 2688 5 1250
spec 2729 1 1250
* 51 112
s 2734
= 342 2735
imp 2736 89
all 2737
imp 2738 89
* 1 2735
+ 2740 51
= 127 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
imp 2739 2746
imp 2747 89
= 415 444
imp 2749 89
all 2750
imp 2751 89
= 415 2441
imp 2753 89
all 2754
imp 2755 89
* 51 127
s 2757
= 7 2758
imp 2759 89
all 2760
imp 2761 89
* 1 2758
+ 2763 5
= 225 2764
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
imp 2762 2769
imp 2770 89
* 51 17
s 2772
= 7 2773
imp 2774 89
all 2775
imp 2776 89
* 1 2773
+ 2778 5
= 112 2779
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
imp 2777 2784
imp 2785 89
imp 2771 2786
imp 2756 2787
spec 2534 0 1250
spec 2788 51 2789
spec 419 225 1250
mp 2752 2790 2791
mp 2748 2792 1250
mp 357 1250 2793
= 5 449
imp 2795 89
= 169 501
imp 2797 89
all 2798
imp 2799 89
* 366 225
s 2801
= 1321 2802
imp 2803 89
all 2804
imp 2805 89
* 1 2802
+ 2807 1319
= 362 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 2806 2813
imp 2814 89
= 1716 2480
imp 2816 89
all 2817
imp 2818 89
= 1177 2560
imp 2820 89
all 2821
imp 2822 89
* 1176 362
s 2824
= 7 2825
imp 2826 89
all 2827
imp 2828 89
* 1 2825
+ 2830 5
= 449 2831
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
imp 2829 2836
imp 2837 89
* 1176 127
s 2839
= 7 2840
imp 2841 89
all 2842
imp 2843 89
* 1 2840
+ 2845 5
= 225 2846
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
imp 2844 2851
imp 2852 89
imp 2838 2853
imp 2823 2854
* 1 501
imp 915 2531
imp 2639 2857
all 2858
spec 2859 6 1250
spec 2855 2856 2860
= 1177 6
imp 2862 89
all 2863
imp 2864 89
imp 2406 2865
spec 175 6 1250
spec 2866 449 2867
mp 2800 2868 1250
mp 2819 2861 2869
= 386 939
imp 2871 89
all 2872
imp 2873 89
* 246 362
s 2875
= 7 2876
imp 2877 89
all 2878
imp 2879 89
* 1 2876
+ 2881 5
= 449 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2880 2887
imp 2888 89
= 1366 2825
imp 2890 89
all 2891
imp 2892 89
+ 2830 1364
= 449 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 2893 2899
imp 2900 89
imp 2889 2901
imp 2874 2902
= 169 1363
imp 2904 89
all 2905
imp 2906 89
* 366 449
s 2908
= 2643 2909
imp 2910 89
all 2911
imp 2912 89
* 1 2909
+ 2914 2641
= 501 2915
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
imp 2913 2920
imp 2921 89
imp 915 2922
imp 2907 2923
all 2924
spec 2925 5 1250
spec 2903 1 2926
mp 2800 2927 1250
all 2859
s 2640
= 169 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 949
all 2935
all 2936
= 386 2560
imp 2938 89
all 2939
imp 2940 89
imp 333 2889
imp 2941 2942
imp 2937 2943
v n12
s 2945
= 169 2946
imp 2947 89
all 2948
imp 2949 89
* 168 939
s 2951
= 7 2952
imp 2953 89
all 2954
imp 2955 89
* 1 2952
+ 2957 5
= 1363 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2956 2963
imp 2964 89
imp 2965 915
imp 2950 2966
all 2967
all 2968
imp 2531 915
imp 2639 2970
imp 2969 2971
all 2972
* 168 1363
s 2974
= 7 2975
imp 2976 89
all 2977
imp 2978 89
* 1 2975
+ 2980 5
= 2640 2981
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 2979 2986
imp 2987 89
imp 2988 948
imp 805 2989
all 2990
all 2991
imp 820 948
imp 956 2993
imp 2992 2994
all 2995
all 2996
* 168 2640
s 2998
= 7 2999
imp 3000 89
all 3001
imp 3002 89
* 1 2999
+ 3004 5
= 2945 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3003 3010
imp 3011 89
= 1363 813
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
imp 811 3017
imp 3018 89
imp 3012 3019
imp 805 3020
all 3021
all 3022
= 501 861
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
imp 859 3028
imp 3029 89
imp 3030 2965
imp 956 3031
imp 3023 3032
all 3033
all 3034
all 3035
* 168 2945
s 3037
= 7 3038
imp 3039 89
all 3040
imp 3041 89
v n13
* 1 3038
+ 3044 5
= 3043 3045
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
imp 3042 3050
imp 3051 89
imp 3052 820
imp 805 3053
all 3054
all 3055
imp 963 2988
imp 956 3057
imp 3056 3058
all 3059
all 3060
all 3061
all 3062
v n14
= 3064 941
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
imp 938 3069
imp 3070 89
imp 3071 820
imp 805 3072
all 3073
all 3074
= 2945 813
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 811 3080
imp 3081 89
imp 963 3082
imp 956 3083
imp 3075 3084
all 3085
all 3086
all 3087
all 3088
all 3089
spec 972 225 1250
spec 3090 127 3091
spec 3063 112 3092
spec 3036 17 3093
spec 2997 2441 3094
spec 2973 5 3095
spec 2944 1 3096
mp 2929 3097 1250
mp 2484 3098 1250
mp 292 3099 1250
mp 2531 2928 3100
mp 2815 2870 3101
intro 3102
= 25 501
imp 3104 89
all 3105
imp 3106 89
= 17 1
imp 3108 89
imp 3109 2406
imp 121 3110
spec 210 5 1250
spec 3111 449 3112
= 386 6
imp 3114 89
all 3115
imp 3116 89
imp 3117 121
spec 620 5 1250
spec 3118 449 3119
mp 2484 3120 1250
mp 3107 3113 3121
mp 2796 3122 1250
mp 2800 3103 3123
mp 1333 1250 3124
intro 3125
* 17 1363
s 3127
+ 3128 1
* 1782 127
s 3130
= 3129 3131
imp 3132 89
all 3133
imp 3134 89
* 1 3131
+ 3136 3127
= 225 3137
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 3135 3142
imp 3143 89
= 1 17
refl 5
law 3146
subst 3145 5 449 1250 3147
s 2560
* 3149 127
s 3150
= 1366 3151
imp 3152 89
all 3153
imp 3154 89
* 1 3151
+ 3156 1364
= 225 3157
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
imp 3155 3162
imp 3163 89
* 2480 112
s 3165
= 7 3166
imp 3167 89
all 3168
imp 3169 89
* 1 3166
+ 3171 5
= 127 3172
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 3170 3177
imp 3178 89
+ 2441 1
= 3180 3166
imp 3181 89
all 3182
imp 3183 89
+ 3171 449
= 127 3185
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 3184 3190
imp 3191 89
+ 2480 1
* 2560 127
s 3194
= 3193 3195
imp 3196 89
all 3197
imp 3198 89
* 1 3195
+ 3200 501
= 225 3201
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
imp 3199 3206
imp 3207 89
= 7 3195
imp 3209 89
all 3210
imp 3211 89
+ 3200 5
= 225 3213
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 3212 3218
imp 3219 89
= 449 1
imp 3220 3221
imp 3208 3222
* 2635 225
s 3224
= 169 3225
imp 3226 89
all 3227
imp 3228 89
* 1 3225
+ 3230 17
= 362 3231
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3229 3236
imp 3237 89
= 7 3225
imp 3239 89
all 3240
imp 3241 89
+ 3230 5
= 362 3243
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 3242 3248
imp 3249 89
imp 3250 104
imp 3238 3251
all 3252
= 169 2876
imp 3254 89
all 3255
imp 3256 89
+ 2881 17
= 449 3258
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
imp 3257 3263
imp 3264 89
imp 2889 104
imp 3265 3266
all 3267
all 3268
= 501 314
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
imp 312 3274
imp 3275 89
= 501 326
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
imp 325 3281
imp 3282 89
imp 3283 104
imp 3276 3284
all 3285
all 3286
all 3287
spec 339 112 1250
spec 3288 17 3289
spec 3269 449 3290
spec 3253 362 3291
spec 3223 1 3292
* 2480 225
s 3294
= 3180 3295
imp 3296 89
all 3297
imp 3298 89
* 1 3295
+ 3300 449
= 362 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 3299 3306
imp 3307 89
= 3193 2480
imp 3309 89
all 3310
imp 3311 89
+ 2560 1
= 3313 2560
imp 3314 89
all 3315
imp 3316 89
* 2560 362
s 3318
= 7 3319
imp 3320 89
all 3321
imp 3322 89
* 1 3319
+ 3324 5
= 449 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 3323 3330
imp 3331 89
imp 3332 3220
imp 3317 3333
spec 2859 449 1250
spec 3334 362 3335
spec 92 2441 1250
mp 3312 3336 3337
mp 3308 3338 1250
mp 3192 3293 3339
= 169 734
imp 3341 89
all 3342
imp 3343 89
* 1 734
+ 3345 17
= 225 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3344 3351
imp 3352 89
subst 3353 5 449 1250 1250
mp 3179 3340 3354
subst 3164 362 1 3355 1250
subst 3144 449 5 3148 3356
mp 1333 1250 3357
intro 3358
mp 2796 3126 3359
intro 3360
dne 3361
intro 3362
intro 3363
gen 3364
gen 3365
mp 2487 1250 3366
mp 2506 3367 1250
intro 3368
mp 2509 2794 3369
intro 3370
mp 2512 2733 3371
intro 3372
mp 2731 2732 3373
intro 3374
intro 3375
mp 2535 1250 1250
intro 3377
intro 3378
mp 2537 1250 3379
intro 3380
dne 3381
mp 2535 3376 3382
intro 3383
mp 2506 1250 1250
intro 3385
intro 3386
mp 2537 1250 3387
intro 3388
dne 3389
mp 2506 3384 3390
intro 3391
mp 2538 3392 1250
mp 2690 1250 3393
intro 3394
gen 3395
mp 2540 1250 3396
intro 3397
dne 3398
mp 2634 1250 3399
intro 3400
gen 3401
mp 2543 2604 3402
intro 3403
dne 3404
intro 3405
mp 896 1250 1250
intro 3407
intro 3408
mp 978 1250 3409
intro 3410
dne 3411
mp 896 3406 3412
intro 3413
mp 976 1250 1250
intro 3415
intro 3416
mp 978 1250 3417
intro 3418
dne 3419
mp 976 3414 3420
intro 3421
mp 979 1250 1250
intro 3423
intro 3424
mp 981 1250 3425
intro 3426
dne 3427
mp 979 3422 3428
intro 3429
mp 357 1250 1250
intro 3431
intro 3432
mp 981 1250 3433
intro 3434
dne 3435
mp 357 3430 3436
intro 3437
mp 982 3438 1250
mp 2518 1250 3439
intro 3440
gen 3441
mp 984 1250 3442
intro 3443
dne 3444
mp 2479 1250 3445
intro 3446
gen 3447
mp 987 1250 3448
intro 3449
dne 3450
intro 3451
gen 3452
gen 3453
gen 3454
mp 1019 2440 3455
intro 3456
* 246 449
s 3458
= 7 3459
imp 3460 89
all 3461
imp 3462 89
* 1 3459
+ 3464 5
= 501 3465
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
imp 3463 3470
imp 3471 89
imp 3472 89
all 3473
imp 948 89
all 3475
imp 3476 89
= 1363 285
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
imp 283 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
all 3487
spec 442 362 1250
spec 3488 225 3489
spec 3477 5 3490
= 169 3459
imp 3492 89
all 3493
imp 3494 89
+ 3464 17
= 501 3496
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
imp 3495 3501
imp 3502 89
* 223 501
s 3504
= 7 3505
imp 3506 89
all 3507
imp 3508 89
* 1 3505
+ 3510 5
= 939 3511
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
imp 3509 3516
imp 3517 89
= 169 693
imp 3519 89
all 3520
imp 3521 89
* 1 693
+ 3523 17
= 362 3524
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
imp 3522 3529
imp 3530 89
= 7 693
imp 3532 89
all 3533
imp 3534 89
+ 3523 5
= 362 3536
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 3535 3541
imp 3542 89
* 223 362
s 3544
= 169 3545
imp 3546 89
all 3547
imp 3548 89
* 1 3545
+ 3550 17
= 449 3551
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
imp 3549 3556
imp 3557 89
= 7 3545
imp 3559 89
all 3560
imp 3561 89
+ 3550 5
= 449 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 3562 3568
imp 3569 89
imp 3570 104
imp 3558 3571
* 226 449
s 3573
= 169 3574
imp 3575 89
all 3576
imp 3577 89
* 1 3574
+ 3579 17
= 501 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 3578 3585
imp 3586 89
= 7 3574
imp 3588 89
all 3589
imp 3590 89
+ 3579 5
= 501 3592
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 3591 3597
imp 3598 89
imp 3599 104
imp 3587 3600
all 3601
* 246 501
s 3603
= 169 3604
imp 3605 89
all 3606
imp 3607 89
* 1 3604
+ 3609 17
= 939 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3608 3615
imp 3616 89
= 7 3604
imp 3618 89
all 3619
imp 3620 89
+ 3609 5
= 939 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3621 3627
imp 3628 89
imp 3629 104
imp 3617 3630
all 3631
all 3632
= 1363 314
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
imp 312 3638
imp 3639 89
= 1363 326
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 325 3645
imp 3646 89
imp 3647 104
imp 3640 3648
all 3649
all 3650
all 3651
spec 339 225 1250
spec 3652 127 3653
spec 3633 17 3654
spec 3602 1 3655
spec 3572 5 3656
= 224 225
imp 3658 89
all 3659
imp 3660 89
imp 3518 3570
imp 3661 3662
imp 900 2966
all 3664
spec 3665 17 1250
spec 3663 1 3666
mp 1668 3667 1250
mp 3472 3668 1250
mp 3543 3657 3669
mp 3531 3670 1250
subst 3518 1 5 3671 1250
mp 3503 1250 3672
intro 3673
gen 3674
mp 3474 3491 3675
intro 3676
dne 3677
intro 3678
intro 3679
intro 3680
gen 3681
gen 3682
gen 3683
gen 3684
gen 3685
gen 3686
gen 3687
mp 973 3457 3688
intro 3689
imp 677 636
imp 597 3691
all 3692
+ 225 17
+ 3694 1
= 3695 5
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
imp 3693 3700
imp 3701 89
imp 3702 89
imp 597 3703
imp 3704 89
imp 3705 89
all 3706
+ 362 112
+ 3708 1
= 3709 5
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
imp 639 3714
imp 3715 89
imp 3716 89
imp 597 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
spec 649 113 1250
spec 3722 5 3723
imp 948 292
imp 500 3725
all 3726
all 3727
imp 3728 89
imp 571 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 915 868
imp 900 3738
all 3739
all 3740
imp 3741 89
all 3742
= 8 225
imp 3744 89
all 3745
imp 3746 89
imp 3747 636
imp 597 3748
all 3749
= 1479 5
imp 3751 89
all 3752
imp 3753 89
imp 948 868
imp 500 3755
all 3756
all 3757
imp 3758 89
all 3759
imp 3760 89
imp 3754 3761
imp 3750 3762
imp 597 3763
= 1493 5
imp 3765 89
all 3766
imp 3767 89
imp 2965 868
imp 805 3769
all 3770
all 3771
imp 3772 89
all 3773
imp 3774 89
imp 3768 3775
imp 639 3776
imp 597 3777
all 3778
+ 501 1
= 3780 5
imp 3781 89
all 3782
imp 3783 89
= 2640 813
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
imp 811 3789
imp 3790 89
imp 3791 868
imp 805 3792
all 3793
all 3794
imp 3795 89
all 3796
imp 3797 89
imp 3784 3798
imp 639 3799
imp 597 3800
all 3801
all 3802
spec 881 127 1250
spec 3803 112 3804
spec 3779 17 3805
spec 3764 1 3806
mp 597 3807 1250
mp 3693 3808 1250
= 1464 3694
imp 3810 89
all 3811
imp 3812 89
= 1479 3708
imp 3814 89
all 3815
imp 3816 89
imp 3713 3754
imp 3817 3818
= 1493 17
imp 3820 89
all 3821
imp 3822 89
imp 108 3768
imp 3823 3824
all 3825
+ 127 5
spec 125 127 1250
spec 3826 3827 3828
spec 3819 1 3829
= 3827 3827
spec 3811 5 1250
refl 3827
law 3833
mp 3831 3832 3834
intro 3835
mp 3813 3830 3836
mp 3699 3837 1250
mp 1472 3809 3838
* 444 5
s 3840
= 1606 3841
imp 3842 89
all 3843
imp 3844 89
* 1 3841
+ 3846 225
= 17 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 3845 3852
imp 3853 89
imp 2965 292
imp 2800 3855
all 3856
all 3857
imp 3858 89
imp 3854 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
* 226 112
s 3868
= 224 3869
imp 3870 89
all 3871
imp 3872 89
* 1 3869
+ 3874 127
= 5 3875
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
imp 3873 3880
imp 3881 89
= 127 2524
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 2522 3887
imp 3888 89
= 112 2524
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 2522 3894
imp 3895 89
imp 3889 3896
imp 500 3897
all 3898
all 3899
imp 3900 89
imp 3882 3901
imp 3902 89
imp 3903 89
all 3904
imp 3747 725
imp 597 3906
all 3907
= 8 362
imp 3909 89
all 3910
imp 3911 89
imp 3912 791
imp 597 3913
all 3914
* 444 127
s 3916
= 169 3917
imp 3918 89
all 3919
imp 3920 89
* 1 3917
+ 3922 17
= 5 3923
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
imp 3921 3928
imp 3929 89
= 225 813
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
imp 811 3935
imp 3936 89
imp 3937 827
imp 2800 3938
all 3939
all 3940
imp 3941 89
imp 3930 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 632 3947
imp 3915 3948
imp 787 3949
imp 632 681
imp 597 3951
all 3952
= 5 3524
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 3522 3958
imp 3959 89
= 362 908
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
imp 906 3965
imp 3966 89
= 112 908
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
imp 906 3972
imp 3973 89
imp 3967 3974
imp 805 3975
all 3976
all 3977
imp 3978 89
imp 3960 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 677 3984
imp 3953 3985
imp 673 3986
all 3987
spec 843 1 1250
spec 842 5 3989
spec 3988 112 3990
spec 3950 17 3991
mp 593 3992 1250
mp 3908 3993 1250
= 3709 17
imp 3995 89
all 3996
imp 3997 89
= 113 3708
imp 3999 89
all 4000
imp 4001 89
+ 449 127
= 128 4003
imp 4004 89
all 4005
imp 4006 89
+ 4003 1
= 4008 5
imp 4009 89
all 4010
imp 4011 89
imp 4012 853
imp 4007 4013
imp 108 1472
imp 1468 4015
all 4016
spec 125 17 1250
spec 4017 3694 4018
spec 4014 5 4019
+ 17 225
= 4021 3694
spec 4000 225 1250
+ 1 112
= 113 4024
spec 15 17 1250
spec 4025 225 4026
mp 4022 4023 4027
intro 4028
mp 4002 4020 4029
mp 3998 4030 1250
mp 117 3994 4031
+ 444 1
* 2441 5
s 4034
= 4033 4035
imp 4036 89
all 4037
imp 4038 89
* 1 4035
+ 4040 362
= 17 4041
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
imp 4039 4046
imp 4047 89
= 169 939
imp 4049 89
all 4050
imp 4051 89
imp 2988 292
imp 4052 4053
all 4054
all 4055
imp 4056 89
imp 4048 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
spec 4063 1 1250
imp 948 3896
imp 500 4067
all 4068
all 4069
imp 4070 89
imp 3882 4071
imp 4072 89
spec 3862 17 1250
mp 3882 1250 1250
= 386 501
imp 4076 89
all 4077
imp 4078 89
= 225 2882
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
imp 2880 4084
imp 4085 89
= 127 2882
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
imp 2880 4091
imp 4092 89
imp 4086 4093
imp 4079 4094
= 225 908
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 906 4100
imp 4101 89
imp 3967 4102
imp 4052 4103
all 4104
spec 4105 5 1250
spec 4095 1 4106
mp 500 4107 1250
* 246 939
s 4109
= 7 4110
imp 4111 89
all 4112
imp 4113 89
* 1 4110
+ 4115 5
= 1363 4116
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
imp 4114 4121
imp 4122 89
imp 4123 4086
imp 4079 4124
imp 2988 3967
imp 4052 4126
all 4127
spec 4128 5 1250
spec 4125 1 4129
mp 500 4130 1250
mp 948 4131 1250
mp 3889 4108 4132
intro 4133
intro 4134
gen 4135
gen 4136
mp 4070 4075 4137
intro 4138
mp 4073 4074 4139
intro 4140
mp 3864 4066 4141
intro 4142
intro 4143
mp 3900 1250 1250
intro 4145
intro 4146
mp 3902 1250 4147
intro 4148
dne 4149
mp 3900 4144 4150
intro 4151
intro 4075
intro 4153
mp 3902 1250 4154
intro 4155
dne 4156
mp 3882 4152 4157
intro 4158
mp 3903 4159 1250
mp 4065 1250 4160
intro 4161
gen 4162
mp 3905 4032 4163
intro 4164
dne 4165
mp 3867 1250 4166
intro 4167
gen 4168
mp 3743 3839 4169
intro 4170
dne 4171
intro 4172
mp 3699 1250 1250
intro 4174
intro 4175
mp 3701 1250 4176
intro 4177
dne 4178
mp 3699 4173 4179
intro 4180
mp 3693 1250 1250
intro 4182
intro 4183
mp 3701 1250 4184
intro 4185
dne 4186
mp 3693 4181 4187
intro 4188
mp 3702 1250 1250
intro 4190
intro 4191
mp 3704 1250 4192
intro 4193
dne 4194
mp 3702 4189 4195
intro 4196
mp 597 1250 1250
intro 4198
intro 4199
mp 3704 1250 4200
intro 4201
dne 4202
mp 597 4197 4203
intro 4204
mp 3705 4205 1250
mp 3737 1250 4206
intro 4207
gen 4208
mp 3707 3724 4209
intro 4210
dne 4211
gen 4212
gen 4213
gen 4214
gen 4215
mp 932 3690 4216
intro 4217
= 169 127
imp 4219 89
all 4220
imp 4221 89
imp 915 3896
imp 4222 4223
all 4224
all 4225
imp 4226 89
all 4227
imp 4228 89
imp 632 4229
all 4230
= 25 17
imp 4232 89
all 4233
imp 4234 89
spec 4230 5 1250
spec 92 5 1250
mp 4235 4236 4237
intro 4238
= 169 223
imp 4240 89
all 4241
imp 4242 89
imp 4243 4223
all 4244
all 4245
imp 4246 89
all 4247
imp 4248 89
imp 732 4249
imp 4230 4250
all 4251
imp 361 869
all 4253
all 4254
imp 4255 89
all 4256
imp 4257 89
imp 2398 4258
ind 4230
= 0 285
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
imp 283 4265
imp 4266 89
imp 2531 4267
imp 361 4268
all 4269
all 4270
spec 4256 0 1250
mp 4271 4272 2428
intro 4273
intro 4274
mp 4259 4260 4275
mp 632 1250 1250
= 169 226
imp 4278 89
all 4279
imp 4280 89
imp 948 827
imp 4281 4282
all 4283
all 4284
imp 4285 89
all 4286
imp 4287 89
imp 2889 89
all 4289
imp 915 89
all 4291
imp 4292 89
= 939 285
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
imp 283 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
all 4303
spec 442 225 1250
spec 4304 127 4305
spec 4293 5 4306
imp 2965 3974
imp 448 4308
all 4309
all 4310
imp 4311 89
all 4312
imp 4313 89
* 223 225
s 4315
= 169 4316
imp 4317 89
all 4318
imp 4319 89
* 1 4316
+ 4321 17
= 5 4322
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
imp 4320 4327
imp 4328 89
imp 4102 3974
imp 900 4330
all 4331
all 4332
imp 4333 89
imp 4329 4334
imp 4335 89
imp 4336 89
all 4337
= 415 225
imp 4339 89
all 4340
imp 4341 89
= 59 362
imp 4343 89
all 4344
imp 4345 89
imp 3747 4346
imp 597 4347
all 4348
* 226 362
s 4350
= 169 4351
imp 4352 89
all 4353
imp 4354 89
* 1 4351
+ 4356 17
= 5 4357
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
imp 4355 4362
imp 4363 89
= 362 941
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
imp 938 4369
imp 4370 89
= 112 941
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
imp 938 4376
imp 4377 89
imp 4371 4378
imp 500 4379
all 4380
all 4381
imp 4382 89
imp 4364 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 3747 4388
imp 4349 4389
imp 4342 4390
= 415 362
imp 4392 89
all 4393
imp 4394 89
= 59 449
imp 4396 89
all 4397
imp 4398 89
imp 632 4399
imp 597 4400
all 4401
= 5 3496
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
imp 3495 4407
imp 4408 89
= 449 2958
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
imp 2956 4414
imp 4415 89
= 112 2958
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
imp 2956 4421
imp 4422 89
imp 4416 4423
imp 805 4424
all 4425
all 4426
imp 4427 89
imp 4409 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 3912 4433
imp 4402 4434
imp 4395 4435
all 4436
= 501 813
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 811 4442
imp 4443 89
imp 4444 827
imp 805 4445
all 4446
all 4447
imp 4448 89
imp 801 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 632 4454
imp 794 4455
imp 787 4456
all 4457
all 4458
spec 843 5 1250
spec 4459 112 4460
spec 4437 17 4461
spec 4391 1 4462
mp 673 4463 1250
= 8 449
imp 4465 89
all 4466
imp 4467 89
imp 4468 4346
imp 597 4469
spec 4470 1 1250
mp 597 4471 1250
= 128 362
imp 4473 89
all 4474
imp 4475 89
= 25 225
imp 4477 89
all 4478
imp 4479 89
imp 1472 108
imp 4480 4481
spec 125 1 1250
spec 124 112 4483
spec 4482 225 4484
mp 677 4485 1250
mp 4476 4486 1250
mp 3912 4472 4487
intro 4488
intro 4489
gen 4490
mp 684 4464 4491
= 1493 127
imp 4493 89
all 4494
imp 4495 89
imp 3784 108
imp 3107 4497
spec 124 362 4483
spec 4498 112 4499
* 223 449
s 4501
= 7 4502
imp 4503 89
all 4504
imp 4505 89
* 1 4502
+ 4507 5
= 501 4508
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
imp 4506 4513
imp 4514 89
= 8 501
imp 4516 89
all 4517
imp 4518 89
imp 4515 4519
= 8 939
imp 4521 89
all 4522
imp 4523 89
imp 948 4524
all 4525
= 8 1363
imp 4527 89
all 4528
imp 4529 89
imp 3484 4530
all 4531
all 4532
spec 848 362 1250
spec 4533 225 4534
spec 4526 17 4535
spec 4520 1 4536
mp 2889 4537 1250
mp 4468 4500 4538
mp 4496 4539 1250
mp 677 4492 4540
imp 2988 4378
imp 2445 4542
all 4543
all 4544
imp 4545 89
all 4546
imp 4547 89
spec 4546 1 1250
= 5 225
imp 4550 89
= 386 449
imp 4552 89
all 4553
imp 4554 89
= 362 3622
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
imp 3621 4560
imp 4561 89
= 127 3622
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
imp 3621 4567
imp 4568 89
imp 4562 4569
imp 4555 4570
= 225 2958
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
imp 2956 4576
imp 4577 89
imp 4416 4578
imp 2800 4579
all 4580
spec 4581 5 1250
spec 4571 1 4582
mp 900 4583 1250
* 246 1363
s 4585
= 7 4586
imp 4587 89
all 4588
imp 4589 89
* 1 4586
+ 4591 5
= 2640 4592
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
imp 4590 4597
imp 4598 89
imp 4599 4562
imp 4555 4600
imp 3012 4416
imp 2800 4602
all 4603
spec 4604 5 1250
spec 4601 1 4605
mp 900 4606 1250
mp 2965 4607 1250
mp 4102 4584 4608
intro 4609
= 25 362
imp 4611 89
all 4612
imp 4613 89
spec 3111 225 3112
spec 3118 225 3119
mp 448 4616 1250
mp 4614 4615 4617
mp 4551 4618 1250
mp 900 4610 4619
mp 3974 1250 4620
intro 4621
* 6 501
s 4623
= 169 4624
imp 4625 89
all 4626
imp 4627 89
* 1 4624
+ 4629 17
= 127 4630
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
imp 4628 4635
imp 4636 89
subst 3145 5 225 1250 3147
* 444 939
s 4639
= 7 4640
imp 4641 89
all 4642
imp 4643 89
* 1 4640
+ 4645 5
= 1363 4646
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
imp 4644 4651
imp 4652 89
* 2441 501
s 4654
= 7 4655
imp 4656 89
all 4657
imp 4658 89
* 1 4655
+ 4660 5
= 127 4661
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
imp 4659 4666
imp 4667 89
= 224 4640
imp 4669 89
all 4670
imp 4671 89
+ 4645 127
= 1363 4673
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
imp 4672 4678
imp 4679 89
* 2441 1363
s 4681
= 1606 4682
imp 4683 89
all 4684
imp 4685 89
* 1 4682
+ 4687 225
= 2640 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 4686 4693
imp 4694 89
= 7 4682
imp 4696 89
all 4697
imp 4698 89
+ 4687 5
= 2640 4700
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 4699 4705
imp 4706 89
= 127 1
imp 4707 4708
imp 4695 4709
* 2480 2640
s 4711
= 169 4712
imp 4713 89
all 4714
imp 4715 89
* 1 4712
+ 4717 17
= 2945 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
imp 4716 4723
imp 4724 89
= 7 4712
imp 4726 89
all 4727
imp 4728 89
+ 4717 5
= 2945 4730
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
imp 4729 4735
imp 4736 89
imp 4737 104
imp 4725 4738
all 4739
* 246 2945
s 4741
= 169 4742
imp 4743 89
all 4744
imp 4745 89
* 1 4742
+ 4747 17
= 3043 4748
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
imp 4746 4753
imp 4754 89
= 7 4742
imp 4756 89
all 4757
imp 4758 89
+ 4747 5
= 3043 4760
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
imp 4759 4765
imp 4766 89
imp 4767 104
imp 4755 4768
all 4769
all 4770
= 3064 314
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 312 4776
imp 4777 89
= 3064 326
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 325 4783
imp 4784 89
imp 4785 104
imp 4778 4786
all 4787
all 4788
all 4789
spec 339 939 1250
spec 4790 501 4791
spec 4771 225 4792
spec 4740 112 4793
spec 4710 1 4794
mp 4680 4795 1250
mp 4653 4796 1250
subst 4668 112 1 4797 1250
intro 4798
* 6 1363
s 4800
= 169 4801
imp 4802 89
all 4803
imp 4804 89
* 1 4801
+ 4806 17
= 2640 4807
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
imp 4805 4812
imp 4813 89
= 1 362
refl 225
law 4816
subst 4815 225 5 4638 4817
subst 4814 5 225 4818 1250
mp 4653 4799 4819
subst 4637 225 5 4638 4820
mp 3974 1250 4821
intro 4822
mp 4551 4622 4823
intro 4824
dne 4825
intro 4826
intro 4827
gen 4828
gen 4829
mp 4311 4549 4830
intro 4831
intro 4832
mp 4333 1250 1250
intro 4834
intro 4835
mp 4335 1250 4836
intro 4837
dne 4838
mp 4333 4833 4839
intro 4840
mp 4329 1250 1250
intro 4842
intro 4843
mp 4335 1250 4844
intro 4845
dne 4846
mp 4329 4841 4847
intro 4848
mp 4336 4849 1250
mp 4548 1250 4850
intro 4851
gen 4852
mp 4338 4541 4853
intro 4854
dne 4855
mp 4314 1250 4856
intro 4857
gen 4858
mp 4290 4307 4859
intro 4860
dne 4861
mp 4288 1250 4862
intro 4863
gen 4864
mp 4228 4277 4865
intro 4866
dne 4867
intro 4868
imp 186 108
imp 1840 4870
spec 124 193 4483
spec 4871 17 4872
spec 102 1 1250
mp 102 4873 4874
mp 732 4875 1250
mp 632 4869 4876
intro 4877
intro 4878
gen 4879
mp 4252 4276 4880
mp 4231 4239 4881
intro 4882
intro 4883
intro 4884
gen 4885
gen 4886
gen 4887
gen 4888
mp 882 4218 4889
intro 4890
mp 289 1250 1250
intro 4892
intro 4893
mp 291 1250 4894
intro 4895
dne 4896
+ 5 284
= 4898 127
spec 4478 284 1250
* 5 308
+ 17 4901
= 4902 1
= 1 225
refl 127
law 4905
subst 4904 127 285 1250 4906
= 25 42
spec 15 5 1250
spec 4908 284 4909
subst 4903 285 127 4907 4910
mp 4899 4900 4911
intro 4912
mp 4480 1250 4913
intro 4914
gen 4915
mp 288 4897 4916
intro 4917
dne 4918
intro 4919
gen 4920
gen 4921
gen 4922
gen 4923
mp 849 4891 4924
intro 4925
= 7 127
imp 4927 89
all 4928
imp 4929 89
* 6 225
s 4931
* 4932 1
* 4316 17
s 4934
= 4933 4935
imp 4936 89
all 4937
imp 4938 89
imp 4930 4939
all 4940
imp 4941 89
all 4942
imp 204 681
imp 597 4944
all 4945
* 6 362
s 4947
* 4948 1
* 2876 17
s 4950
= 4949 4951
imp 4952 89
all 4953
imp 4954 89
imp 732 4955
all 4956
imp 4957 89
all 4958
imp 4959 89
imp 4946 4960
imp 673 4961
spec 749 17 1250
spec 4962 5 4963
mp 787 4964 1250
mp 794 4965 1250
= 386 4316
imp 4967 89
all 4968
imp 4969 89
+ 4321 112
= 5 4971
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
imp 4970 4976
imp 4977 89
imp 915 3974
imp 900 4979
all 4980
all 4981
imp 4982 89
imp 4978 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
* 308 5
s 4989
* 307 225
+ 4991 17
* 4990 4992
+ 225 4993
= 4994 314
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
imp 312 4999
imp 5000 89
* 4351 112
s 5002
* 4350 449
+ 5004 127
* 5003 5005
+ 449 5006
= 5007 813
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
imp 811 5012
imp 5013 89
imp 820 5014
imp 805 5015
all 5016
all 5017
imp 5018 89
imp 5001 5019
imp 5020 89
s 293
* 278 127
+ 5023 5
* 5022 5024
+ 127 5025
spec 4986 5026 1250
= 25 307
imp 5028 89
all 5029
imp 5030 89
imp 121 3117
spec 175 5 1250
spec 5032 278 5033
= 128 307
imp 5035 89
all 5036
imp 5037 89
= 25 127
imp 5039 89
all 5040
imp 5041 89
= 113 225
imp 5043 89
all 5044
imp 5045 89
imp 1472 121
imp 5046 5047
= 128 17
imp 5049 89
all 5050
imp 5051 89
imp 108 853
imp 5052 5053
all 5054
spec 125 5 1250
spec 5055 112 5056
spec 5048 278 5057
mp 5042 5058 1250
+ 2757 1
= 5060 307
imp 5061 89
all 5062
imp 5063 89
= 128 2757
imp 5065 89
all 5066
imp 5067 89
* 51 225
= 1464 5069
imp 5070 89
all 5071
imp 5072 89
+ 5069 1
= 5074 5
imp 5075 89
all 5076
imp 5077 89
imp 5078 1472
imp 5073 5079
= 1479 17
imp 5081 89
all 5082
imp 5083 89
imp 108 3754
imp 5084 5085
all 5086
spec 125 112 1250
spec 5087 2734 5088
spec 5080 278 5089
= 112 2734
imp 4708 1472
spec 110 112 1250
spec 5092 2734 5093
= 1 2757
spec 56 112 1250
refl 2734
law 5097
subst 5095 2734 112 5096 5098
mp 5091 5094 5099
mp 5068 5090 5100
= 128 127
imp 5102 89
all 5103
imp 5104 89
= 415 246
imp 5106 89
all 5107
imp 5108 89
= 415 223
imp 5110 89
all 5111
imp 5112 89
= 5074 231
imp 5114 89
all 5115
imp 5116 89
imp 1472 5117
imp 5113 5118
= 415 226
imp 5120 89
all 5121
imp 5122 89
+ 2772 1
= 5124 521
imp 5125 89
all 5126
imp 5127 89
imp 108 5128
imp 5123 5129
all 5130
= 5124 148
imp 5132 89
all 5133
imp 5134 89
imp 108 5135
imp 787 5136
all 5137
all 5138
spec 157 51 1250
spec 5139 168 5140
spec 5131 112 5141
spec 5119 112 5142
spec 419 17 1250
mp 5109 5143 5144
spec 92 112 1250
mp 5105 5145 5146
mp 5064 5101 5147
mp 5038 5059 5148
mp 5031 5034 5149
mp 312 1250 5150
* 1 5024
+ 5152 127
* 5153 279
+ 5154 5
= 5026 5155
spec 4996 5153 1250
s 764
* 5158 4992
+ 225 5159
* 1 4992
+ 5161 225
* 5162 308
+ 5163 17
= 5160 5164
* 4316 1
s 5166
* 4315 362
+ 5168 5
* 5167 5169
+ 362 5170
* 1 5169
+ 5172 362
* 5173 4316
+ 5174 5
= 5171 5175
all 5176
* 4351 1
s 5178
* 4350 17
+ 5180 5
* 5179 5181
+ 17 5182
* 1 5181
+ 5184 17
* 5185 4351
+ 5186 5
= 5183 5187
all 5188
all 5189
spec 762 278 1250
spec 5190 127 5191
spec 5177 5 5192
spec 5165 1 5193
mp 5156 5157 5194
intro 5195
mp 4998 5151 5196
intro 5197
mp 5001 1250 5198
* 807 1
= 5200 5006
imp 5201 89
all 5202
imp 5203 89
* 3459 1
= 5205 5
imp 5206 89
all 5207
imp 5208 89
+ 501 5
= 5210 3496
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 3495 5215
imp 5216 89
imp 5209 5217
imp 3503 5218
+ 5168 112
* 4935 5220
= 169 3505
imp 5222 89
all 5223
imp 5224 89
+ 3510 17
= 939 5226
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
imp 5225 5231
imp 5232 89
* 3505 1
= 5234 5
imp 5235 89
all 5236
imp 5237 89
+ 939 5
= 5239 5226
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
imp 5225 5244
imp 5245 89
imp 5238 5246
imp 5233 5247
all 5248
= 169 4110
imp 5250 89
all 5251
imp 5252 89
+ 4115 17
= 1363 5254
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
imp 5253 5259
imp 5260 89
* 4110 1
= 5262 5
imp 5263 89
all 5264
imp 5265 89
+ 1363 5
= 5267 5254
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
imp 5253 5272
imp 5273 89
imp 5266 5274
imp 5261 5275
all 5276
all 5277
= 2640 314
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
imp 312 5283
imp 5284 89
+ 2640 5
= 5286 314
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
imp 312 5291
imp 5292 89
imp 768 5293
imp 5285 5294
all 5295
all 5296
all 5297
spec 782 362 1250
spec 5298 225 5299
spec 5278 5 5300
spec 5249 1 5301
spec 5219 5221 5302
mp 820 5303 1250
= 5200 5003
imp 5305 89
all 5306
imp 5307 89
* 444 449
s 5309
* 5310 127
s 5311
= 5205 5312
imp 5313 89
all 5314
imp 5315 89
* 5312 5
= 5205 5317
imp 5318 89
all 5319
imp 5320 89
imp 5316 5321
= 5234 17
imp 5323 89
all 5324
imp 5325 89
= 5234 69
imp 5327 89
all 5328
imp 5329 89
imp 5326 5330
all 5331
spec 617 4932 1250
spec 5332 4935 5333
spec 5322 5220 5334
= 7 362
imp 5336 89
all 5337
imp 5338 89
* 6 449
s 5340
* 5341 1
= 5342 5312
imp 5343 89
all 5344
imp 5345 89
imp 5339 5346
spec 5347 5 1250
mp 805 5348 1250
mp 5308 5335 5349
mp 5204 5304 5350
intro 5351
intro 5352
gen 5353
gen 5354
mp 5018 5199 5355
intro 5356
mp 5021 5027 5357
intro 5358
mp 4988 1250 5359
intro 5360
gen 5361
mp 4943 4966 5362
intro 5363
dne 5364
intro 5365
intro 5366
intro 5367
gen 5368
gen 5369
gen 5370
gen 5371
mp 844 4926 5372
intro 5373
mp 312 1250 1250
intro 5375
intro 5376
mp 320 1250 5377
intro 5378
dne 5379
mp 312 1250 5380
mp 318 1250 1250
intro 5382
intro 5383
mp 320 1250 5384
intro 5385
dne 5386
+ 362 17
= 5388 4971
imp 5389 89
all 5390
imp 5391 89
= 5166 17
imp 5393 89
all 5394
+ 449 112
+ 4356 127
= 5396 5397
imp 5398 89
all 5399
imp 5400 89
* 8 4316
+ 5402 112
= 5388 5403
spec 5399 8 1250
* 18 4351
+ 5406 127
= 4024 5407
* 5 4316
+ 5409 112
= 1 449
refl 362
law 5412
subst 5411 362 5410 1250 5413
* 17 4351
+ 5415 127
+ 5416 1
= 5417 5407
= 1 112
* 4351 5
= 1 5420
refl 5166
law 5422
subst 5421 5166 17 1250 5423
refl 17
law 5425
subst 5419 17 5166 5424 5426
+ 5416 5420
= 5428 1
* 127 225
* 1 5430
* 1 225
* 5 5430
+ 1020 112
+ 5433 5434
+ 5 5435
+ 5432 5436
+ 5431 5437
+ 1 5438
= 1 5407
= 5407 1
+ 5433 1020
+ 5 5442
+ 5432 5443
+ 5431 5444
+ 1 5445
+ 5446 112
* 225 362
* 5 5448
* 17 5448
* 17 362
+ 5450 5451
+ 17 5452
+ 363 5453
+ 5449 5454
+ 5 5455
+ 5456 127
= 5457 1
+ 5445 112
+ 1 5459
+ 5455 127
+ 5 5461
= 5462 8
= 5461 1
+ 5444 112
+ 5431 5465
+ 5454 127
+ 5449 5467
+ 5449 1
= 5468 5469
= 5467 1
+ 5443 112
+ 5432 5472
+ 5453 127
+ 363 5474
+ 363 1
= 5475 5476
= 5474 1
+ 5442 112
+ 5 5479
+ 5452 127
+ 17 5481
= 5482 25
+ 5452 1
+ 5451 1
+ 5450 5485
= 5484 5486
* 362 449
* 112 5488
+ 5489 5
+ 5490 1
+ 5489 8
= 5491 5492
all 5493
spec 23 5433 1250
spec 5494 1020 5495
spec 5487 112 5496
refl 5480
law 5498
subst 5483 5479 5435 5497 5499
+ 5453 1
+ 17 5484
= 5501 5502
+ 112 8
= 159 5504
all 5505
spec 23 5 1250
spec 5506 5442 5507
spec 5503 112 5508
subst 5478 5480 5436 5500 5509
refl 5473
law 5511
subst 5477 5472 5436 5510 5512
+ 5454 1
+ 363 5501
= 5514 5515
* 17 449
+ 5517 5
+ 5518 1
+ 5517 8
= 5519 5520
all 5521
spec 23 5432 1250
spec 5522 5443 5523
spec 5516 112 5524
subst 5471 5473 5437 5513 5525
refl 5466
law 5527
subst 5470 5465 5437 5526 5528
+ 5455 1
+ 5449 5514
= 5530 5531
* 17 5488
+ 5533 5
+ 5534 1
+ 5533 8
= 5535 5536
all 5537
spec 23 5431 1250
spec 5538 5444 5539
spec 5532 112 5540
subst 5464 5466 5438 5529 5541
refl 5460
law 5543
subst 5463 5459 5438 5542 5544
+ 5456 1
+ 5 5530
= 5546 5547
spec 23 1 1250
spec 22 5445 5549
spec 5548 112 5550
subst 5458 5460 5439 5545 5551
+ 1 127
= 5407 5553
= 5406 1
+ 5430 225
+ 51 5556
* 13 5557
+ 5 17
+ 5448 362
+ 51 5560
* 5559 5561
= 5562 1
+ 5431 5432
+ 1 5564
+ 5565 5443
+ 5449 363
+ 5 5567
+ 5568 5453
= 5569 1
+ 5564 5443
+ 1 5571
+ 5567 5453
+ 5 5573
= 5574 8
+ 5567 1
+ 5449 5476
= 5576 5577
spec 5538 5432 5539
spec 5578 5443 5579
refl 5572
law 5581
subst 5575 5571 5445 5580 5582
+ 5568 1
+ 5 5576
= 5584 5585
spec 22 5564 5549
spec 5586 5443 5587
subst 5570 5572 5446 5583 5588
* 1 5557
* 5 5557
+ 5590 5591
* 5 5561
* 17 5561
+ 5593 5594
= 5595 1
+ 5565 5591
+ 5568 5594
= 5598 5584
= 5594 1
* 5 5556
+ 1917 5601
* 17 51
* 17 5560
+ 5603 5604
= 5605 1
+ 5 5601
+ 17 5604
= 5608 25
+ 5448 1
* 17 5610
+ 5450 70
= 5611 5612
* 112 8
+ 148 606
= 5614 5615
all 5616
spec 74 5 1250
spec 5617 5430 5618
spec 5613 225 5619
refl 5607
law 5621
subst 5609 5601 5442 5620 5622
+ 1 5604
= 5605 5624
spec 53 5 1250
refl 5602
law 5627
subst 5625 1917 5 5626 5628
subst 5606 5607 5443 5623 5629
* 17 415
+ 5603 70
= 5631 5632
spec 5617 51 5618
spec 5633 5556 5634
subst 5600 5602 5443 5630 5635
refl 5597
law 5637
subst 5599 5591 5443 5636 5638
+ 1 5594
= 5595 5640
= 5593 1
* 1 5556
+ 52 5643
* 5 5560
+ 1917 5645
= 5646 1
+ 1 5643
+ 5 5645
= 5649 8
* 5 5610
+ 5449 59
= 5651 5652
spec 73 5430 1928
spec 5653 225 5654
refl 5648
law 5656
subst 5650 5643 5564 5655 5657
+ 1 5645
= 5646 5659
refl 5644
law 5661
subst 5660 52 1 1921 5662
subst 5647 5648 5565 5658 5663
spec 1927 5556 1929
subst 5642 5644 5565 5664 5665
refl 5592
law 5667
subst 5641 5590 5565 5666 5668
subst 5596 5597 5566 5639 5669
* 5559 1
+ 59 70
= 5671 5672
spec 80 1 1250
spec 79 5 5674
spec 5673 5557 5675
subst 5563 5592 5566 5670 5676
subst 5563 5566 5446 5589 5677
* 13 4316
* 5559 4351
= 5680 5671
= 4351 1
+ 5556 51
+ 5560 51
= 5684 1
+ 51 225
+ 5430 5686
+ 5448 415
+ 51 5610
= 5688 5689
+ 5488 8
+ 5488 1
+ 5 5692
= 5691 5693
all 5694
spec 34 5430 1250
spec 5695 51 5696
spec 5690 225 5697
+ 225 51
+ 5430 5699
+ 362 51
+ 5448 5701
= 5702 5610
+ 1 362
= 1479 5704
spec 15 225 1250
spec 5705 51 5706
refl 5700
law 5708
subst 5703 5699 5686 5707 5709
+ 5560 1
+ 5448 1479
= 5711 5712
+ 5488 5
+ 5714 1
= 5715 5691
all 5716
spec 23 5430 1250
spec 5717 225 5718
spec 5713 51 5719
subst 5685 5700 5687 5710 5720
subst 5685 5687 5557 5698 5721
s 5556
= 1 5684
+ 5556 0
s 5725
+ 5560 0
s 5727
= 5728 193
add0 5556
law 5730
refl 5726
law 5732
subst 5729 5725 5556 5731 5733
addS 5556 0
law 5735
subst 5685 5726 5723 5734 5736
refl 5683
law 5738
subst 5724 5683 5723 5737 5739
= 4351 193
= 4350 1
+ 51 127
* 5743 225
* 5686 362
= 5745 1
+ 225 5430
spec 5705 5430 5706
+ 5069 5430
* 51 362
+ 5750 5448
+ 1 5448
= 5751 5752
spec 56 225 1250
refl 5749
law 5755
subst 5753 5069 225 5754 5756
* 5686 1
* 225 1
+ 55 5759
= 5758 5760
spec 1971 127 1972
spec 5761 225 5762
subst 5746 5749 5747 5757 5763
subst 5746 5747 5556 5748 5764
* 1 362
= 4350 5766
= 226 1
+ 127 51
+ 1 225
= 1464 5770
spec 15 127 1250
spec 5771 51 5772
= 1 5699
= 5699 1
+ 127 0
s 5776
+ 225 0
s 5778
= 5779 193
add0 127
law 5781
refl 5777
law 5783
subst 5780 5776 127 5782 5784
addS 127 0
law 5786
subst 5775 5777 223 5785 5787
refl 5769
law 5789
subst 5774 5769 223 5788 5790
subst 5768 5769 5743 5773 5791
refl 4315
law 5793
subst 5767 223 5743 5792 5794
subst 5742 5744 5556 5765 5795
refl 4316
law 5797
subst 5741 4315 5556 5796 5798
subst 5682 5723 5683 5740 5799
subst 5682 5683 5557 5722 5800
refl 5679
law 5802
subst 5681 4316 5557 5801 5803
= 5406 4356
spec 4908 1 4909
refl 5402
law 5807
subst 5805 8 13 5806 5808
subst 5555 5679 5558 5804 5809
subst 5555 5558 5446 5678 5810
refl 5403
law 5812
subst 5554 5402 5446 5811 5813
subst 5441 5447 5439 5552 5814
subst 5440 5403 5439 5815 5813
+ 5436 5565
+ 5451 127
+ 5450 5818
+ 17 5819
+ 5820 5568
= 5821 1
+ 5432 5435
+ 5431 5823
+ 1 5824
+ 5 5825
+ 363 5819
+ 5449 5827
+ 5 5828
+ 17 5829
= 5830 1
+ 5 5824
+ 1 5832
+ 17 5828
+ 5 5834
= 5835 8
= 5834 1
+ 5 5823
+ 5431 5838
+ 17 5827
+ 5449 5840
= 5841 5469
+ 17 5476
+ 363 25
= 5843 5844
+ 5 113
= 5504 5846
all 5847
spec 34 5 1250
spec 5848 5432 5849
spec 5845 5435 5850
refl 5839
law 5852
subst 5842 5838 5437 5851 5853
+ 17 5469
+ 5449 25
= 5855 5856
spec 5848 5431 5849
spec 5857 5823 5858
subst 5837 5839 5438 5854 5859
refl 5833
law 5861
subst 5836 5832 5438 5860 5862
spec 5848 1 5849
spec 32 5824 5864
subst 5831 5833 5439 5863 5865
+ 5435 5565
+ 5 5867
+ 5819 5568
+ 17 5869
= 5870 25
= 5869 1
+ 5432 5434
+ 5431 5873
+ 1 5874
+ 5433 5875
+ 363 5818
+ 5449 5877
+ 5 5878
+ 5450 5879
= 5880 1
+ 5433 5874
+ 1 5882
+ 5450 5878
+ 5 5884
= 5885 8
= 5884 1
+ 5433 5873
+ 5431 5888
+ 5450 5877
+ 5449 5890
= 5891 5469
+ 5450 5476
+ 5450 1
+ 363 5894
= 5893 5895
+ 5489 1
+ 5 5897
= 5492 5898
all 5899
spec 34 5433 1250
spec 5900 5432 5901
spec 5896 5434 5902
refl 5889
law 5904
subst 5892 5888 5823 5903 5905
+ 5450 5469
+ 5449 5894
= 5907 5908
spec 5900 5431 5901
spec 5909 5873 5910
subst 5887 5889 5824 5906 5911
refl 5883
law 5913
subst 5886 5882 5824 5912 5914
+ 5450 8
+ 5 5894
= 5916 5917
spec 5900 1 5901
spec 5918 5874 5919
subst 5881 5883 5825 5915 5920
+ 5434 5565
+ 5433 5922
+ 5818 5568
+ 5450 5924
= 5925 5894
= 5924 1
+ 5432 112
+ 5431 5928
+ 1 5929
+ 1020 5930
+ 363 127
+ 5449 5932
+ 5 5933
+ 5451 5934
= 5935 1
+ 1020 5929
+ 1 5937
+ 5451 5933
+ 5 5939
= 5940 8
= 5939 1
+ 1020 5928
+ 5431 5943
+ 5451 5932
+ 5449 5945
= 5946 5469
+ 5451 5476
+ 363 5485
= 5948 5949
* 112 449
+ 5951 8
+ 5951 1
+ 5 5953
= 5952 5954
all 5955
spec 34 1020 1250
spec 5956 5432 5957
spec 5950 112 5958
refl 5944
law 5960
subst 5947 5943 5873 5959 5961
+ 5451 5469
+ 5449 5485
= 5963 5964
spec 5956 5431 5957
spec 5965 5928 5966
subst 5942 5944 5874 5962 5967
refl 5938
law 5969
subst 5941 5937 5874 5968 5970
+ 5451 8
+ 5 5485
= 5972 5973
spec 5956 1 5957
spec 5974 5929 5975
subst 5936 5938 5875 5971 5976
+ 112 5565
+ 1020 5978
+ 127 5568
+ 5451 5980
= 5981 5485
= 5980 1
+ 112 5564
+ 1 5984
+ 127 5567
+ 5 5986
= 5987 8
= 5986 1
+ 112 5432
+ 5431 5990
+ 127 363
+ 5449 5992
= 5993 5469
= 128 5553
spec 15 112 1250
spec 5995 5432 5996
refl 5991
law 5998
subst 5994 5990 5928 5997 5999
+ 127 5469
+ 5449 128
= 6001 6002
+ 225 8
+ 5 1464
= 6004 6005
all 6006
spec 34 112 1250
spec 6007 5431 6008
spec 6003 5432 6009
subst 5989 5991 5929 6000 6010
refl 5985
law 6012
subst 5988 5984 5929 6011 6013
+ 127 8
+ 5 128
= 6015 6016
spec 6007 1 6008
spec 6017 5564 6018
subst 5983 5985 5930 6014 6019
refl 5979
law 6021
subst 5982 5978 5930 6020 6022
+ 5818 1
+ 5451 128
= 6024 6025
+ 5951 5
+ 6027 1
= 6028 5952
all 6029
spec 23 1020 1250
spec 6030 112 6031
spec 6026 5565 6032
subst 5927 5979 5931 6023 6033
subst 5927 5931 5875 5977 6034
refl 5923
law 6036
subst 5926 5922 5875 6035 6037
+ 5819 1
+ 5450 6024
= 6039 6040
spec 5494 5434 5495
spec 6041 5565 6042
subst 5872 5923 5876 6038 6043
subst 5872 5876 5825 5921 6044
refl 5868
law 6046
subst 5871 5867 5825 6045 6047
+ 5820 1
+ 17 6039
= 6049 6050
spec 5506 5435 5507
spec 6051 5565 6052
subst 5822 5868 5826 6048 6053
subst 5822 5826 5439 5866 6054
+ 5436 5166
+ 5820 5420
= 6057 6049
= 5420 1
* 5557 1
* 5561 5
= 6061 1
* 5556 1
+ 55 6063
* 5560 5
+ 343 6065
= 6066 1
+ 1 6063
+ 5 6065
= 6069 8
= 6065 1
* 5430 1
+ 6072 5759
* 5448 5
* 362 5
+ 6074 6075
= 6076 1
+ 5431 5759
+ 5449 6075
= 6079 5469
* 362 1
= 6081 5766
spec 66 225 1250
spec 6082 1 6083
refl 6078
law 6085
subst 6080 5759 5432 6084 6086
+ 1 6075
= 6076 6088
= 6074 1
* 127 5432
* 225 363
= 6092 1
* 1 127
* 6094 225
* 1020 1
* 5 5759
= 6096 6097
spec 86 1 1250
spec 85 127 6099
spec 6098 225 6100
* 127 1
* 6102 225
* 225 5
* 6104 362
= 6105 5766
= 5759 5432
spec 66 127 1250
spec 6107 1 6108
refl 6103
law 6110
subst 6106 6102 6094 6109 6111
= 1 6105
* 6104 1
* 225 59
= 6114 6115
* 6075 1
* 362 59
= 6117 6118
all 6119
spec 86 127 1250
spec 6120 1 6121
spec 6116 225 6122
subst 6113 6103 6091 6123 6111
subst 6093 6103 6095 6112 6124
subst 6093 6095 5431 6101 6125
* 127 5759
* 225 6075
= 6128 5759
refl 6127
law 6130
subst 6129 5759 5432 6084 6131
* 5448 1
* 225 6081
= 6133 6134
spec 6120 225 6121
spec 6135 1 6136
subst 6090 6127 6091 6132 6137
subst 6090 6091 5431 6126 6138
refl 6073
law 6140
subst 6089 6072 5431 6139 6141
subst 6077 6078 5564 6087 6142
* 5560 1
+ 6133 6081
= 6144 6145
* 5714 1
* 5488 1
+ 6148 59
= 6147 6149
all 6150
spec 80 5430 1250
spec 6151 225 6152
spec 6146 1 6153
subst 6071 6073 5564 6143 6154
refl 6068
law 6156
subst 6070 6063 5564 6155 6157
+ 1 6065
= 6066 6159
refl 6064
law 6161
subst 6160 55 1 1944 6162
subst 6067 6068 5565 6158 6163
* 5561 1
+ 55 6144
= 6165 6166
spec 1971 5556 1972
spec 6167 1 6168
subst 6062 6064 5565 6164 6169
= 5420 64
subst 6171 4316 5557 5801 5423
subst 6059 6060 5565 6170 6172
refl 6056
law 6174
subst 6058 5166 5565 6173 6175
+ 1 5420
= 5428 6177
= 5416 1
= 5416 5553
= 5415 1
= 5415 70
refl 5409
law 6183
subst 6182 4316 5557 5801 6184
subst 6181 5591 5443 5636 6185
refl 5410
law 6187
subst 6180 5409 5443 6186 6188
subst 6179 5472 5436 5510 6189
+ 5410 5166
refl 6191
law 6192
subst 6178 5410 5436 6190 6193
subst 5429 6056 5817 6176 6194
subst 5429 5817 5439 6055 6195
subst 5429 5439 5403 5816 6196
subst 5418 5166 17 5427 6197
subst 5408 5410 362 5414 6198
mp 5404 5405 6199
intro 6200
mp 5401 1250 6201
intro 6202
gen 6203
mp 5395 1250 6204
intro 6205
dne 6206
mp 5392 1250 6207
intro 6208
gen 6209
mp 317 5387 6210
intro 6211
dne 6212
mp 773 5381 6213
intro 6214
intro 6215
intro 6216
gen 6217
gen 6218
gen 6219
gen 6220
gen 6221
mp 783 5374 6222
intro 6223
* 127 112
+ 6225 17
* 883 6226
+ 112 6227
= 6228 1
* 1 2296
* 17 112
* 1 6231
* 17 1094
* 1 6233
+ 17 6231
+ 5 6235
+ 6234 6236
+ 6232 6237
+ 6230 6238
+ 64 6239
* 5 6226
+ 6241 112
* 6242 223
+ 6243 17
= 1 6244
= 6244 1
+ 6234 6235
+ 6232 6247
+ 6230 6248
+ 64 6249
+ 6250 5
* 5 17
* 5 2578
* 5 2155
* 112 1422
* 5 6255
+ 112 2155
+ 6256 6257
+ 6254 6258
+ 6253 6259
+ 6252 6260
+ 6261 17
= 6262 1
+ 6249 5
+ 64 6264
+ 6260 17
+ 6252 6266
+ 6252 1
= 6267 6268
= 6266 1
+ 6248 5
+ 6230 6271
+ 6259 17
+ 6253 6273
+ 6253 1
= 6274 6275
= 6273 1
+ 6247 5
+ 6232 6278
+ 6258 17
+ 6254 6280
+ 6254 1
= 6281 6282
= 6280 1
+ 6235 5
+ 6234 6285
+ 6257 17
+ 6256 6287
+ 6256 1
= 6288 6289
= 6287 1
+ 5 6231
+ 17 6292
+ 112 25
+ 17 113
= 6294 6295
all 6017
spec 34 17 1250
spec 6297 5 6298
spec 6296 6231 6299
+ 6231 5
+ 17 6301
+ 2155 17
+ 112 6303
= 6304 113
+ 2155 1
+ 1 2155
= 6306 6307
spec 15 6231 1250
spec 6308 5 6309
refl 6302
law 6311
subst 6305 6301 6292 6310 6312
+ 6257 1
+ 112 6306
= 6314 6315
+ 3827 1
= 6317 6015
all 6318
spec 23 17 1250
spec 6319 6231 6320
spec 6316 5 6321
subst 6291 6302 6293 6313 6322
subst 6291 6293 6236 6300 6323
refl 6286
law 6325
subst 6290 6285 6236 6324 6326
+ 6258 1
+ 6256 6314
= 6328 6329
* 127 1252
* 17 6331
+ 6332 5
+ 6333 1
+ 6332 8
= 6334 6335
all 6336
spec 23 6234 1250
spec 6337 6235 6338
spec 6330 5 6339
subst 6284 6286 6237 6327 6340
refl 6279
law 6342
subst 6283 6278 6237 6341 6343
+ 6259 1
+ 6254 6328
= 6345 6346
* 17 5430
+ 6348 5
+ 6349 1
+ 6348 8
= 6350 6351
all 6352
spec 23 6232 1250
spec 6353 6247 6354
spec 6347 5 6355
subst 6277 6279 6238 6344 6356
refl 6272
law 6358
subst 6276 6271 6238 6357 6359
+ 6260 1
+ 6253 6345
= 6361 6362
* 17 989
+ 6364 5
+ 6365 1
+ 6364 8
= 6366 6367
all 6368
spec 23 6230 1250
spec 6369 6248 6370
spec 6363 5 6371
subst 6270 6272 6239 6360 6372
refl 6265
law 6374
subst 6269 6264 6239 6373 6375
+ 6261 1
+ 6252 6361
= 6377 6378
+ 6301 1
+ 6231 8
= 6380 6381
all 6382
spec 23 64 1250
spec 6383 6249 6384
spec 6379 5 6385
subst 6263 6265 6240 6376 6386
= 6244 42
= 6243 1
+ 6232 17
+ 64 6390
+ 51 112
* 6391 6392
+ 6254 112
+ 6252 6394
* 6395 5743
= 6396 1
+ 64 6230
+ 6398 6248
+ 6252 6253
+ 6400 1
+ 6252 6275
= 6401 6402
spec 6383 6230 6384
spec 6403 6248 6404
* 64 6392
* 6390 6392
+ 6406 6407
* 6252 5743
* 6394 5743
+ 6409 6410
= 6411 1
+ 6398 6407
+ 6400 6410
= 6414 6401
= 6410 1
+ 6232 6234
+ 6417 6235
+ 6254 6256
+ 6419 1
+ 6254 6289
= 6420 6421
spec 6353 6234 6354
spec 6422 6235 6423
* 6232 6392
* 17 6392
+ 6425 6426
* 6254 5743
* 112 5743
+ 6428 6429
= 6430 1
+ 6417 6426
+ 6419 6429
= 6433 6420
= 6429 1
+ 5603 6231
* 112 51
+ 6437 2155
= 6438 6307
spec 53 17 1250
refl 6436
law 6441
subst 6439 5603 17 6440 6442
* 112 415
+ 6437 606
= 6444 6445
* 127 8
+ 1671 6102
= 6447 6448
all 6449
spec 74 17 1250
spec 6450 51 6451
spec 6446 112 6452
subst 6435 6436 6235 6443 6453
refl 6432
law 6455
subst 6434 6426 6235 6454 6456
+ 1 6429
= 6430 6458
= 6428 1
* 6232 51
* 6232 112
+ 6461 6462
* 6254 51
* 6254 127
+ 6464 6465
= 6466 1
+ 6232 6462
+ 6254 6465
= 6469 6282
= 6465 1
* 6231 112
* 1 6472
* 2155 127
* 5 6474
= 6475 59
* 2155 1
* 112 6102
= 6477 6478
* 1671 1
* 127 59
= 6480 6481
all 6482
spec 86 17 1250
spec 6483 112 6484
spec 6479 112 6485
refl 6473
law 6487
subst 6476 6472 6233 6486 6488
* 6254 1
* 5 6477
= 6490 6491
spec 85 6231 6099
spec 6492 112 6493
subst 6471 6473 6234 6489 6494
refl 6468
law 6496
subst 6470 6462 6234 6495 6497
+ 1 6465
= 6466 6499
spec 53 6232 1250
refl 6463
law 6502
subst 6500 6461 6232 6501 6503
subst 6467 6468 6417 6498 6504
* 6254 415
+ 6464 6490
= 6506 6507
* 6348 8
* 6348 5
* 6348 1
+ 6510 6511
= 6509 6512
all 6513
spec 74 6232 1250
spec 6514 51 6515
spec 6508 112 6516
subst 6460 6463 6417 6505 6517
refl 6427
law 6519
subst 6459 6425 6417 6518 6520
subst 6431 6432 6418 6457 6521
* 6394 1
+ 6490 606
= 6523 6524
* 6349 1
+ 6511 59
= 6526 6527
all 6528
spec 80 6232 1250
spec 6529 17 6530
spec 6525 6392 6531
subst 6416 6427 6418 6522 6532
subst 6416 6418 6248 6424 6533
refl 6413
law 6535
subst 6415 6407 6248 6534 6536
+ 1 6410
= 6411 6538
= 6409 1
* 64 51
* 64 112
+ 6541 6542
* 6252 51
* 6252 127
+ 6544 6545
= 6546 1
+ 64 6542
+ 6252 6545
= 6549 6268
* 6252 1
* 5 70
= 6551 6552
spec 85 5 6099
spec 6553 112 6554
refl 6548
law 6556
subst 6550 6542 6230 6555 6557
+ 1 6545
= 6546 6559
spec 53 64 1250
refl 6543
law 6562
subst 6560 6541 64 6561 6563
subst 6547 6548 6398 6558 6564
* 6252 415
+ 6544 6551
= 6566 6567
* 6231 8
* 6231 5
* 6231 1
+ 6570 6571
= 6569 6572
all 6573
spec 74 64 1250
spec 6574 51 6575
spec 6568 112 6576
subst 6540 6543 6398 6565 6577
refl 6408
law 6579
subst 6539 6406 6398 6578 6580
subst 6412 6413 6399 6537 6581
* 6395 1
+ 6551 6523
= 6583 6584
* 6301 1
+ 6571 59
= 6586 6587
all 6588
spec 80 64 1250
spec 6589 6390 6590
spec 6585 6392 6591
subst 6397 6408 6399 6582 6592
subst 6397 6399 6250 6405 6593
* 6391 246
* 6395 223
= 6596 6583
= 223 1
+ 112 51
spec 5995 51 5996
= 1 5769
= 5769 1
+ 112 0
s 6603
= 5777 193
add0 112
law 6606
refl 6604
law 6608
subst 6605 6603 112 6607 6609
addS 112 0
law 6611
subst 6602 6604 246 6610 6612
refl 6599
law 6614
subst 6601 6599 246 6613 6615
subst 6598 6599 6392 6600 6616
refl 6595
law 6618
subst 6597 246 6392 6617 6619
* 1 223
= 6243 6621
= 6242 1
+ 64 6232
+ 6624 17
+ 6252 6254
+ 6626 1
+ 6252 6282
= 6627 6628
spec 6383 6232 6384
spec 6629 17 6630
= 6242 4024
= 6241 1
* 1 6292
* 5 25
+ 6252 59
= 6635 6636
spec 73 5 1928
spec 6637 6231 6638
= 6241 59
= 6226 1
= 6226 42
= 6102 6094
spec 66 112 1250
spec 6643 17 6644
refl 752
law 6646
subst 6642 662 6231 6645 6647
subst 6641 6301 6292 6310 6648
refl 755
law 6650
subst 6640 752 6292 6649 6651
subst 6633 6634 6624 6639 6652
refl 756
law 6654
subst 6632 755 6624 6653 6655
subst 6623 6625 6391 6631 6656
refl 757
law 6658
subst 6622 756 6391 6657 6659
subst 6389 6595 6393 6620 6660
subst 6389 6393 6250 6594 6661
refl 758
law 6663
subst 6388 757 6250 6662 6664
subst 6246 6251 6240 6387 6665
subst 6245 758 6240 6666 6664
+ 6234 6292
+ 6232 6668
+ 6230 6669
+ 64 6670
+ 17 6671
+ 17 2155
+ 6256 6673
+ 6254 6674
+ 6253 6675
+ 6252 6676
+ 112 6677
= 6678 1
+ 17 6670
+ 64 6680
+ 112 6676
+ 6252 6682
= 6683 6268
= 6682 1
+ 17 6669
+ 6230 6686
+ 112 6675
+ 6253 6688
= 6689 6275
= 6688 1
+ 17 6668
+ 6232 6692
+ 112 6674
+ 6254 6694
= 6695 6282
= 6694 1
+ 6234 6293
+ 112 6673
+ 6256 6699
= 6700 6289
refl 6698
law 6702
subst 6701 6293 6236 6300 6703
+ 112 6289
+ 6256 113
= 6705 6706
spec 6297 6234 6298
spec 6707 6292 6708
subst 6697 6698 6237 6704 6709
refl 6693
law 6711
subst 6696 6692 6237 6710 6712
+ 112 6282
+ 6254 113
= 6714 6715
spec 6297 6232 6298
spec 6716 6668 6717
subst 6691 6693 6238 6713 6718
refl 6687
law 6720
subst 6690 6686 6238 6719 6721
+ 112 6275
+ 6253 113
= 6723 6724
spec 6297 6230 6298
spec 6725 6669 6726
subst 6685 6687 6239 6722 6727
refl 6681
law 6729
subst 6684 6680 6239 6728 6730
+ 112 6268
+ 6252 113
= 6732 6733
spec 6297 64 6298
spec 6734 6670 6735
subst 6679 6681 6240 6731 6736
= 6228 113
= 6227 1
+ 1 548
+ 51 6740
* 6741 6292
+ 5 2238
+ 51 6743
* 6744 6673
= 6745 1
+ 6230 6417
+ 64 6747
+ 6292 6748
+ 6253 6419
+ 6252 6750
+ 6673 6751
= 6752 1
+ 6234 6231
+ 6232 6754
+ 6230 6755
+ 64 6756
+ 5 6757
+ 6256 2155
+ 6254 6759
+ 6253 6760
+ 6252 6761
+ 17 6762
= 6763 1
+ 5 6756
+ 64 6765
+ 17 6761
+ 6252 6767
= 6768 6268
= 6767 1
+ 5 6755
+ 6230 6771
+ 17 6760
+ 6253 6773
= 6774 6275
= 6773 1
+ 5 6754
+ 6232 6777
+ 17 6759
+ 6254 6779
= 6780 6282
+ 17 6289
+ 6256 25
= 6782 6783
spec 5848 6234 5849
spec 6784 6231 6785
refl 6778
law 6787
subst 6781 6777 6668 6786 6788
+ 17 6282
+ 6254 25
= 6790 6791
spec 5848 6232 5849
spec 6792 6754 6793
subst 6776 6778 6669 6789 6794
refl 6772
law 6796
subst 6775 6771 6669 6795 6797
+ 17 6275
+ 6253 25
= 6799 6800
spec 5848 6230 5849
spec 6801 6755 6802
subst 6770 6772 6670 6798 6803
refl 6766
law 6805
subst 6769 6765 6670 6804 6806
+ 17 6268
+ 6252 25
= 6808 6809
spec 5848 64 5849
spec 6810 6756 6811
subst 6764 6766 6671 6807 6812
+ 6231 6748
+ 5 6814
+ 2155 6751
+ 17 6816
= 6817 25
= 6816 1
+ 6231 6747
+ 64 6820
+ 2155 6750
+ 6252 6822
= 6823 6268
= 6822 1
+ 6231 6417
+ 6230 6826
+ 2155 6419
+ 6253 6828
= 6829 6275
= 6828 1
+ 6231 6234
+ 6232 6832
+ 2155 6256
+ 6254 6834
= 6835 6282
spec 6308 6234 6309
refl 6833
law 6838
subst 6836 6832 6754 6837 6839
+ 2155 6282
+ 6254 6306
= 6841 6842
+ 5430 8
+ 5430 1
+ 5 6845
= 6844 6846
all 6847
spec 34 6231 1250
spec 6848 6232 6849
spec 6843 6234 6850
subst 6831 6833 6755 6840 6851
refl 6827
law 6853
subst 6830 6826 6755 6852 6854
+ 2155 6275
+ 6253 6306
= 6856 6857
spec 6848 6230 6849
spec 6858 6417 6859
subst 6825 6827 6756 6855 6860
refl 6821
law 6862
subst 6824 6820 6756 6861 6863
+ 2155 6268
+ 6252 6306
= 6865 6866
spec 6848 64 6849
spec 6867 6747 6868
subst 6819 6821 6757 6864 6869
refl 6815
law 6871
subst 6818 6814 6757 6870 6872
+ 6673 1
+ 17 6306
= 6874 6875
spec 5506 6231 5507
spec 6876 6748 6877
subst 6753 6815 6758 6873 6878
subst 6753 6758 6671 6813 6879
* 51 6292
* 6740 6292
+ 6881 6882
* 51 6673
* 6743 6673
+ 6884 6885
= 6886 1
+ 6292 6882
+ 6673 6885
= 6889 6874
= 6885 1
+ 6230 6234
+ 6624 6892
+ 6253 6256
+ 6626 6894
= 6895 1
+ 6232 6892
+ 64 6897
+ 6254 6894
+ 6252 6899
= 6900 6268
+ 6254 6275
+ 6253 6282
= 6902 6903
+ 6348 1
+ 5 6905
= 6351 6906
all 6907
spec 34 6232 1250
spec 6908 6230 6909
spec 6904 6234 6910
refl 6898
law 6912
subst 6901 6897 6747 6911 6913
spec 6629 6892 6630
subst 6896 6898 6748 6914 6915
* 548 6292
+ 6634 6917
* 5 6673
* 2238 6673
+ 6919 6920
= 6921 1
+ 6624 6917
+ 6626 6920
= 6924 6627
= 6920 1
* 548 5
* 548 6231
+ 6927 6928
* 2238 17
* 2238 2155
+ 6930 6931
= 6932 1
+ 6230 6928
+ 6253 6931
= 6935 6275
= 6931 1
* 112 6231
* 1 6938
* 127 2155
* 5 6940
= 6941 59
= 6940 1
* 662 112
* 6225 127
= 6945 6094
refl 6944
law 6947
subst 6946 662 6231 6645 6948
= 1 6945
* 6225 1
* 127 606
= 6951 6952
all 6116
spec 86 112 1250
spec 6954 17 6955
spec 6953 112 6956
subst 6950 6944 6938 6957 6948
subst 6943 6944 6472 6949 6958
subst 6943 6472 6233 6486 6959
refl 6939
law 6961
subst 6942 6938 6233 6960 6962
* 2238 1
* 5 6102
= 6964 6965
spec 85 112 6099
spec 6966 6231 6967
subst 6937 6939 6234 6963 6968
refl 6934
law 6970
subst 6936 6928 6234 6969 6971
+ 1 6931
= 6932 6973
= 6930 1
* 1 148
* 5 146
= 6977 59
spec 6643 5 6644
refl 6976
law 6980
subst 6978 148 2296 6979 6981
spec 6966 5 6967
subst 6975 6976 6230 6982 6983
refl 6929
law 6985
subst 6974 6927 6230 6984 6986
subst 6933 6934 6892 6972 6987
* 2238 25
+ 6930 6964
= 6989 6990
* 17 225
* 6992 8
* 6992 5
* 6992 1
+ 6994 6995
= 6993 6996
all 6997
spec 74 548 1250
spec 6998 5 6999
spec 6991 6231 7000
subst 6926 6929 6892 6988 7001
refl 6923
law 7003
subst 6925 6917 6892 7002 7004
+ 1 6920
= 6921 7006
refl 6918
law 7008
subst 7007 6634 6624 6639 7009
subst 6922 6923 6893 7005 7010
* 6743 1
+ 59 6964
= 7012 7013
spec 79 548 5674
spec 7014 6292 7015
subst 6891 6918 6893 7011 7016
subst 6891 6893 6748 6916 7017
refl 6888
law 7019
subst 6890 6882 6748 7018 7020
+ 1 6885
= 6886 7022
= 6884 1
* 51 6231
+ 343 7025
* 51 2155
+ 2772 7027
= 7028 1
+ 5 7025
+ 17 7027
= 7031 25
spec 56 6231 1250
refl 7030
law 7034
subst 7032 7025 6231 7033 7035
+ 1 7027
= 7028 7037
spec 56 5 1250
refl 7026
law 7040
subst 7038 343 5 7039 7041
subst 7029 7030 6292 7036 7042
* 51 25
+ 2772 55
= 7044 7045
spec 1959 5 1960
spec 7046 6231 7047
subst 7024 7026 6292 7043 7048
refl 6883
law 7050
subst 7023 6881 6292 7049 7051
subst 6887 6888 6749 7021 7052
* 6744 1
+ 55 7012
= 7054 7055
spec 1971 6740 1972
spec 7056 6292 7057
subst 6746 6883 6749 7053 7058
subst 6746 6749 6671 6880 7059
* 6741 752
* 6744 6226
= 7062 7054
refl 7061
law 7064
subst 7063 752 6292 6649 7065
* 1 6226
= 6227 7067
= 883 1
+ 6740 51
+ 6743 51
= 7071 1
+ 51 548
+ 1 7073
+ 5 415
= 7075 1899
spec 34 1 1250
spec 33 51 7077
spec 7076 548 7078
+ 548 51
+ 1 7080
+ 2238 51
+ 5 7082
= 7083 8
+ 2238 1
+ 1 2238
= 7085 7086
spec 15 548 1250
spec 7087 51 7088
refl 7081
law 7090
subst 7084 7080 7073 7089 7091
+ 6743 1
+ 5 7085
= 7093 7094
spec 22 548 5549
spec 7095 51 7096
subst 7072 7081 7074 7092 7097
subst 7072 7074 6741 7079 7098
s 6740
= 1 7071
+ 6740 0
s 7102
+ 6743 0
s 7104
= 7105 193
add0 6740
law 7107
refl 7103
law 7109
subst 7106 7102 6740 7108 7110
addS 6740 0
law 7112
subst 7072 7103 7100 7111 7113
refl 7070
law 7115
subst 7101 7070 7100 7114 7116
= 883 193
= 231 1
* 6392 1
* 5743 5
= 7121 1
+ 55 606
+ 343 1671
= 7124 1
+ 1 606
+ 5 1671
= 7127 8
spec 6643 1 6644
refl 7126
law 7130
subst 7128 606 548 7129 7131
+ 1 1671
= 7124 7133
refl 7123
law 7135
subst 7134 55 1 1944 7136
subst 7125 7126 6740 7132 7137
* 5743 1
+ 55 6102
= 7139 7140
spec 1971 112 1972
spec 7141 1 7142
subst 7122 7123 6740 7138 7143
= 231 64
refl 251
law 7146
subst 7145 246 6392 6617 7147
subst 7119 7120 6740 7144 7148
refl 751
law 7150
subst 7118 251 6740 7149 7151
subst 7069 7100 7070 7117 7152
subst 7069 7070 6741 7099 7153
refl 753
law 7155
subst 7068 751 6741 7154 7156
subst 6739 7061 6742 7066 7157
subst 6739 6742 6671 7060 7158
refl 754
law 7160
subst 6738 753 6671 7159 7161
subst 6229 6672 6240 6737 7162
subst 6229 6240 758 6667 7163
gen 7164
gen 7165
gen 7166
gen 7167
mp 763 6224 7168
intro 7169
imp 732 4939
all 7171
imp 7172 89
all 7173
imp 7174 89
imp 204 7175
all 7176
spec 7176 1 1250
spec 92 1 1250
mp 92 7178 7179
intro 7180
imp 263 4939
all 7182
imp 7183 89
all 7184
imp 7185 89
imp 219 7186
imp 7176 7187
all 7188
= 7 0
imp 7190 89
all 7191
imp 7192 89
imp 7193 741
all 7194
imp 7195 89
all 7196
imp 7197 89
imp 97 7198
ind 7176
* 6 112
s 7201
* 7202 1
* 279 0
s 7204
= 7203 7205
imp 7206 89
all 7207
imp 7208 89
imp 7193 7209
all 7210
spec 7196 0 1250
spec 181 1 1250
imp 97 186
imp 361 7214
= 386 17
imp 7216 89
all 7217
imp 7218 89
imp 108 2406
imp 7219 7220
all 7221
spec 125 193 1250
spec 7222 0 7223
spec 7215 1 7224
mp 7193 7225 1250
spec 97 1 1250
mp 97 7226 7227
mp 180 7213 7228
intro 7229
dne 7230
intro 7231
gen 7232
mp 7211 7212 7233
intro 7234
intro 7235
mp 7199 7200 7236
spec 4871 5 4872
mp 102 7238 4874
mp 219 7239 1250
mp 204 1250 7240
= 7 223
imp 7242 89
all 7243
imp 7244 89
* 4351 17
s 7246
= 4949 7247
imp 7248 89
all 7249
imp 7250 89
imp 7245 7251
all 7252
imp 7253 89
all 7254
imp 7255 89
* 693 5
= 7257 5167
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
all 7262
= 113 112
imp 7264 89
all 7265
imp 7266 89
* 807 5
= 7268 5179
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 4930 7275
imp 5105 7276
imp 4349 7277
imp 4342 7278
imp 3912 4399
imp 597 7280
all 7281
* 902 5
s 5205
= 7283 7284
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
imp 219 7291
imp 4480 7292
imp 7282 7293
imp 4395 7294
all 7295
= 415 449
imp 7297 89
all 7298
imp 7299 89
= 59 501
imp 7301 89
all 7302
imp 7303 89
imp 677 7304
imp 597 7305
all 7306
* 934 5
* 3604 1
s 7309
= 7308 7310
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 219 7317
imp 688 7318
imp 7307 7319
imp 7300 7320
all 7321
all 7322
spec 709 112 1250
spec 7323 17 7324
spec 7296 17 7325
spec 7279 5 7326
mp 673 7327 1250
mp 684 7328 1250
spec 92 17 1250
mp 7267 7329 7330
mp 956 7331 1250
= 7 226
imp 7333 89
all 7334
imp 7335 89
* 5310 17
s 7337
= 5342 7338
imp 7339 89
all 7340
imp 7341 89
imp 7336 7342
all 7343
imp 7344 89
all 7345
imp 7346 89
= 7 444
imp 7348 89
all 7349
imp 7350 89
* 4624 1
* 4655 17
s 7353
= 7352 7354
imp 7355 89
all 7356
imp 7357 89
imp 7351 7358
all 7359
imp 7360 89
all 7361
imp 7362 89
* 127 7338
+ 7364 17
* 5310 7365
s 7366
= 5342 7367
imp 7368 89
all 7369
imp 7370 89
imp 7336 7371
all 7372
* 17 5167
+ 7374 1
spec 7361 7375 1250
* 934 1
= 7377 5
imp 7378 89
all 7379
imp 7380 89
s 5420
* 5003 7382
* 112 7382
+ 7384 5
* 4351 7385
s 7386
= 1 7367
* 5310 1
s 7389
* 127 7390
+ 7391 1
* 5310 7392
s 7393
* 5312 7390
= 7394 7395
* 4655 1
s 7397
* 5 7398
+ 7399 1
* 4655 7400
s 7401
* 4655 5
s 7403
* 7404 7398
= 7402 7405
all 7406
spec 720 4351 1250
spec 7407 112 7408
spec 7396 5 7409
refl 7387
law 7411
subst 7388 7387 7383 7410 7412
= 1 127
imp 7414 89
* 5312 7338
= 5342 7416
imp 7417 89
all 7418
imp 7419 89
* 4655 225
s 7421
= 7377 7422
imp 7423 89
all 7424
imp 7425 89
* 7422 5
= 7377 7427
imp 7428 89
all 7429
imp 7430 89
imp 7426 7431
= 5262 17
imp 7433 89
all 7434
imp 7435 89
= 5262 69
imp 7437 89
all 7438
imp 7439 89
imp 7436 7440
all 7441
* 193 362
s 7443
spec 617 7444 1250
spec 7442 5003 7445
spec 7432 7382 7446
= 7 225
imp 7448 89
all 7449
imp 7450 89
= 7352 7422
imp 7452 89
all 7453
imp 7454 89
imp 5339 7455
spec 7456 1 1250
spec 210 1 1250
spec 209 127 7458
spec 620 1 1250
spec 619 127 7460
mp 7336 7461 1250
mp 3747 7459 7462
mp 7415 7463 1250
mp 7451 7457 7464
mp 5346 7447 7465
mp 7420 1250 7466
intro 7467
* 4655 112
s 7469
* 7422 7470
= 7352 7471
imp 7472 89
all 7473
imp 7474 89
subst 1251 1 127 1250 1417
* 444 501
s 7477
* 7478 1
= 7479 5
imp 7480 89
all 7481
imp 7482 89
* 7382 5003
= 1 7416
* 5312 1
* 1 5312
= 7486 7487
spec 66 5003 1250
spec 7488 7382 7489
refl 7383
law 7491
subst 7485 7383 7484 7490 7492
* 3574 1
= 7494 7338
imp 7495 89
all 7496
imp 7497 89
= 7479 7470
imp 7499 89
all 7500
imp 7501 89
* 7470 5
= 7479 7503
imp 7504 89
all 7505
imp 7506 89
imp 7502 7507
* 2441 939
s 7509
* 7510 1
= 7511 17
imp 7512 89
all 7513
imp 7514 89
= 7511 69
imp 7516 89
all 7517
imp 7518 89
imp 7515 7519
all 7520
spec 617 3545 1250
spec 7521 7382 7522
spec 7508 5003 7523
* 3545 17
= 7525 7382
spec 7496 17 1250
mp 7526 7527 1250
intro 7528
mp 7498 7524 7529
subst 7483 7484 7383 7493 7530
subst 7475 127 1 7476 7531
mp 7420 1250 7532
intro 7533
mp 7415 7468 7534
intro 7535
dne 7536
subst 7381 7383 7387 7413 7537
intro 7538
gen 7539
mp 7373 7376 7540
intro 7541
mp 7363 1250 7542
intro 7543
gen 7544
mp 7260 1250 7545
intro 7546
dne 7547
mp 7347 1250 7548
intro 7549
gen 7550
mp 7263 7332 7551
intro 7552
dne 7553
mp 7256 1250 7554
intro 7555
gen 7556
mp 7174 7241 7557
intro 7558
dne 7559
intro 7560
intro 7561
gen 7562
mp 7189 7237 7563
mp 7177 7181 7564
intro 7565
intro 7566
gen 7567
gen 7568
mp 750 7170 7569
intro 7570
s 148
* 17 7572
+ 7573 5
* 112 7574
s 7575
= 7576 1
* 5 1195
* 1 7578
* 1 17
+ 7580 6252
+ 7579 7581
+ 51 7582
s 662
* 7584 7572
= 1 7585
= 7585 1
+ 51 6252
+ 51 7580
* 7588 7589
+ 51 6231
+ 51 2296
* 7591 7592
= 7593 1
+ 7579 6252
+ 7589 7595
* 5 6233
+ 7597 6231
+ 7592 7598
= 7599 1
+ 7580 7595
+ 51 7601
+ 2296 7598
+ 51 7603
= 7604 415
+ 7597 1
+ 2296 7606
+ 2296 1
+ 7597 7608
= 7607 7609
+ 2578 8
+ 2578 1
+ 5 7612
= 7611 7613
all 7614
spec 34 7580 1250
spec 7615 7579 7616
spec 7610 6252 7617
refl 7602
law 7619
subst 7605 7601 7582 7618 7620
+ 7592 1
+ 51 7608
= 7622 7623
spec 1901 7580 1902
spec 7624 7595 7625
subst 7600 7602 7583 7621 7626
* 51 7589
* 6252 7589
+ 7628 7629
* 51 7592
* 6231 7592
+ 7631 7632
= 7633 1
+ 7589 7629
+ 7592 7632
= 7636 7622
= 7632 1
+ 6252 7579
+ 6231 1
+ 1 6231
= 7640 7641
spec 15 6252 1250
spec 7642 7579 7643
* 6252 7580
+ 6544 7645
* 6231 51
* 6231 2296
+ 7647 7648
= 7649 1
+ 6252 7645
+ 6231 7648
= 7652 7640
= 7648 1
* 1 1195
* 5 7655
* 5 1094
* 17 7657
= 7658 1
* 64 1195
spec 6553 1195 6554
* 59 1195
* 69 1094
* 1 1094
= 7663 7664
= 70 7580
spec 66 5 1250
spec 7666 1 7667
refl 7662
law 7669
subst 7665 59 64 7668 7670
= 1 7663
* 148 1
* 112 59
= 7673 7674
all 7675
spec 86 5 1250
spec 7676 1 7677
spec 84 1195 7678
subst 7672 7662 7656 7679 7670
subst 7659 7662 7660 7671 7680
subst 7659 7660 7579 7661 7681
* 17 7580
* 5 7683
* 112 2296
* 17 7685
= 7686 70
= 7685 1
* 7580 17
* 2296 1
* 5 606
= 7690 7691
spec 85 17 6099
spec 7692 17 7693
* 70 17
* 148 112
= 7696 548
= 606 548
spec 66 17 1250
spec 7698 1 7699
refl 7695
law 7701
subst 7697 70 7580 7700 7702
= 1 7696
spec 6483 1 6484
spec 7675 17 7705
subst 7704 7695 7683 7706 7702
subst 7688 7695 7689 7703 7707
subst 7688 7689 7655 7694 7708
refl 7684
law 7710
subst 7687 7683 7655 7709 7711
* 17 606
= 6571 7713
spec 7676 17 7677
spec 7714 7580 7715
subst 7654 7684 7656 7712 7716
subst 7654 7656 7579 7682 7717
refl 7651
law 7719
subst 7653 7645 7579 7718 7720
+ 1 7648
= 7649 7722
spec 53 6252 1250
refl 7646
law 7725
subst 7723 6544 6252 7724 7726
subst 7650 7651 7639 7721 7727
* 6231 415
+ 7647 6571
= 7729 7730
* 2155 8
* 2155 5
+ 7733 6477
= 7732 7734
all 7735
spec 74 6252 1250
spec 7736 51 7737
spec 7731 7580 7738
subst 7638 7646 7639 7728 7739
subst 7638 7639 7595 7644 7740
refl 7635
law 7742
subst 7637 7629 7595 7741 7743
+ 1 7632
= 7633 7745
= 7631 1
* 51 7580
+ 1132 7748
* 51 2296
+ 1132 7750
= 7751 1
+ 51 7748
+ 51 7750
= 7754 415
spec 56 7580 1250
refl 7753
law 7757
subst 7755 7748 7580 7756 7758
+ 1 7750
= 7751 7760
refl 7749
law 7762
subst 7761 1132 51 1950 7763
subst 7752 7753 7589 7759 7764
spec 1955 7580 1961
subst 7747 7749 7589 7765 7766
refl 7630
law 7768
subst 7746 7628 7589 7767 7769
subst 7634 7635 7596 7744 7770
* 7591 1
+ 55 6571
= 7772 7773
spec 1971 6252 1972
spec 7774 7589 7775
subst 7594 7630 7596 7771 7776
subst 7594 7596 7583 7627 7777
* 7588 711
* 7591 7572
= 7780 7772
= 7572 1
+ 7580 51
+ 1 2296
= 7608 7784
spec 15 7580 1250
spec 7785 51 7786
s 7580
+ 2296 51
= 1 7789
= 7789 1
+ 7580 0
s 7792
+ 2296 0
s 7794
= 7795 193
add0 7580
law 7797
refl 7793
law 7799
subst 7796 7792 7580 7798 7800
addS 7580 0
law 7802
subst 7791 7793 7788 7801 7803
refl 7783
law 7805
subst 7790 7783 7788 7804 7806
= 7572 193
refl 711
law 7809
subst 7808 70 7580 7700 7810
subst 7782 7788 7783 7807 7811
subst 7782 7783 7589 7787 7812
refl 7779
law 7814
subst 7781 711 7589 7813 7815
* 1 7572
= 7585 7817
= 7584 1
+ 6252 51
spec 7642 51 7643
s 6252
+ 6231 51
= 1 7823
= 7823 1
+ 6252 0
s 7826
+ 6231 0
s 7828
= 7829 193
add0 6252
law 7831
refl 7827
law 7833
subst 7830 7826 6252 7832 7834
addS 6252 0
law 7836
subst 7825 7827 7822 7835 7837
refl 7820
law 7839
subst 7824 7820 7822 7838 7840
= 7584 193
spec 7698 5 7699
refl 716
law 7844
subst 7842 69 6252 7843 7845
subst 7819 7822 7820 7841 7846
subst 7819 7820 7588 7821 7847
refl 717
law 7849
subst 7818 716 7588 7848 7850
subst 7587 7779 7590 7816 7851
subst 7587 7590 7583 7778 7852
subst 7586 717 7583 7853 7850
+ 7582 51
+ 2296 6231
+ 7597 7856
+ 7857 51
= 7858 1
+ 51 7581
+ 7579 7860
+ 7597 415
+ 51 7606
= 7862 7863
* 17 6255
+ 7865 8
+ 7865 1
+ 5 7867
= 7866 7868
all 7869
spec 34 7579 1250
spec 7870 51 7871
spec 7864 7581 7872
+ 7581 51
+ 7579 7874
+ 7856 51
+ 7597 7876
= 7877 7606
= 7876 1
+ 7580 7588
+ 2296 415
= 7881 7623
spec 7615 51 7616
spec 7882 6252 7883
+ 7580 7820
+ 2296 7823
= 7886 7608
refl 7885
law 7888
subst 7887 7820 7588 7821 7889
+ 7856 1
+ 2296 7640
= 7891 7892
+ 2578 5
+ 7894 1
= 7895 7611
all 7896
spec 23 7580 1250
spec 7897 6252 7898
spec 7893 51 7899
subst 7879 7885 7880 7890 7900
subst 7879 7880 7860 7884 7901
refl 7875
law 7903
subst 7878 7874 7860 7902 7904
+ 7857 1
+ 7597 7891
= 7906 7907
+ 7865 5
+ 7909 1
= 7910 7866
all 7911
spec 23 7579 1250
spec 7912 7581 7913
spec 7908 51 7914
subst 7859 7875 7861 7905 7915
subst 7859 7861 7583 7873 7916
s 7582
= 1 7858
+ 7582 0
s 7920
+ 7857 0
s 7922
= 7923 193
add0 7582
law 7925
refl 7921
law 7927
subst 7924 7920 7582 7926 7928
addS 7582 0
law 7930
subst 7859 7921 7918 7929 7931
refl 7855
law 7933
subst 7919 7855 7918 7932 7934
= 7576 193
= 7575 1
* 1 6252
+ 7938 5
+ 1 7939
* 17 7940
* 5 6231
+ 7942 17
+ 5 7943
* 112 7944
= 7945 1
* 17 7939
+ 70 7947
* 112 7943
+ 148 7949
= 7950 1
+ 7580 7947
+ 2296 7949
= 7953 7608
= 7949 1
* 17 7938
+ 7956 69
* 112 7942
+ 7958 662
= 7959 1
+ 7579 69
+ 7597 662
= 7962 7606
refl 7961
law 7964
subst 7963 69 6252 7843 7965
+ 1 662
= 7959 7967
= 7958 1
* 17 6252
* 1 7970
* 5 6938
= 7972 59
= 6938 1
* 6252 17
spec 7714 17 7715
* 69 17
= 6944 548
refl 7977
law 7979
subst 7978 69 6252 7843 7980
= 1 6944
* 662 1
* 112 70
= 7983 7984
spec 6483 5 6484
spec 7985 17 7986
subst 7982 7977 7970 7987 7980
subst 7974 7977 7975 7981 7988
subst 7974 7975 7578 7976 7989
refl 7971
law 7991
subst 7973 7970 7578 7990 7992
* 7580 6252
spec 7692 6252 7693
* 70 6252
* 148 6231
= 7997 6232
refl 7996
law 7999
subst 7998 70 7580 7700 8000
= 1 7997
spec 7675 6252 7705
subst 8002 7996 7956 8003 8000
subst 7969 7996 7994 8001 8004
subst 7969 7994 7971 7995 8005
subst 7969 7971 7579 7993 8006
refl 7957
law 8008
subst 7968 7956 7579 8007 8009
subst 7960 7961 7595 7966 8010
+ 7942 1
* 112 8012
+ 7958 606
= 8013 8014
spec 6450 7938 6451
spec 8015 5 8016
subst 7955 7957 7595 8011 8017
refl 7952
law 8019
subst 7954 7947 7595 8018 8020
+ 1 7949
= 7950 8022
refl 7948
law 8024
subst 8023 70 7580 7700 8025
subst 7951 7952 7601 8021 8026
spec 6450 1 6451
spec 5616 7939 8028
subst 7946 7948 7601 8027 8029
subst 7946 7601 7582 7618 8030
= 7575 606
= 7574 1
+ 7939 1
+ 7943 5
= 8035 1
+ 7938 13
+ 7942 8
+ 5 8012
= 8038 8039
* 17 2155
+ 8041 8
+ 8041 1
+ 5 8043
= 8042 8044
all 8045
spec 34 7938 1250
spec 8046 1 8047
spec 8040 5 8048
+ 7938 8
+ 7942 18
= 8051 8012
refl 8050
law 8053
subst 8052 8 13 5806 8054
+ 7943 1
+ 7942 25
= 8056 8057
+ 8041 5
+ 8059 1
= 8060 8042
all 8061
spec 23 7938 1250
spec 8062 5 8063
spec 8058 1 8064
subst 8036 8050 8037 8055 8065
subst 8036 8037 7940 8049 8066
= 7574 13
= 7573 1
* 5 7589
* 17 7592
= 8071 1
+ 5 7938
spec 4908 7938 4909
* 5 7580
+ 1917 8075
* 17 2296
+ 5603 8077
= 8078 1
+ 5 8075
+ 17 8077
= 8081 25
= 8077 1
* 64 17
spec 6553 17 6554
* 59 17
* 69 112
= 8087 548
refl 8086
law 8089
subst 8088 59 64 7668 8090
= 1 8087
spec 84 17 7678
subst 8092 8086 8075 8093 8090
subst 8083 8086 8084 8091 8094
subst 8083 8084 7938 8085 8095
refl 8080
law 8097
subst 8082 8075 7938 8096 8098
+ 1 8077
= 8078 8100
refl 8076
law 8102
subst 8101 1917 5 5626 8103
subst 8079 8080 8073 8099 8104
spec 5633 7580 5634
subst 8072 8076 8073 8105 8106
subst 8072 8073 7939 8074 8107
= 7573 70
refl 712
law 8110
subst 8109 711 7589 7813 8111
subst 8069 8070 7939 8108 8112
refl 713
law 8114
subst 8068 712 7939 8113 8115
subst 8033 8034 7940 8067 8116
refl 714
law 8118
subst 8032 713 7940 8117 8119
subst 7937 7941 7582 8031 8120
refl 715
law 8122
subst 7936 714 7582 8121 8123
subst 7577 7918 7855 7935 8124
subst 7577 7855 7583 7917 8125
subst 7577 7583 717 7854 8126
gen 8127
gen 8128
gen 8129
mp 721 7571 8130
intro 8131
* 2876 5
* 3545 1
s 8134
= 8133 8135
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
= 58 225
imp 8143 89
all 8144
spec 4348 193 1250
spec 419 1 1250
mp 419 8146 8147
= 113 127
imp 8149 89
all 8150
imp 8151 89
imp 853 186
imp 4222 8153
spec 7222 17 7223
spec 8154 112 8155
+ 193 5
= 8157 17
spec 730 5 1250
+ 6 17
= 8160 1
+ 51 13
+ 168 5
= 1 8163
= 8163 1
+ 51 17
+ 8166 5
= 8167 1
+ 51 18
= 8169 415
refl 1899
law 8171
subst 8170 8 13 5806 8172
+ 8166 1
+ 51 25
= 8174 8175
spec 1901 5 1902
spec 8176 1 8177
subst 8168 1899 8162 8173 8178
= 8163 13
= 168 1
spec 4908 51 4909
+ 17 51
= 1 8183
= 8183 1
+ 17 0
s 8186
= 8187 193
add0 5
law 8189
refl 1990
law 8191
subst 8188 1989 5 8190 8192
addS 5 0
law 8194
subst 8185 1990 6 8193 8195
refl 1984
law 8197
subst 8184 1984 6 8196 8198
subst 8181 1984 1894 8182 8199
refl 7
law 8201
subst 8180 6 1894 8200 8202
subst 8165 1898 8162 8179 8203
subst 8164 7 8162 8204 8202
+ 415 5
spec 1900 5 1903
= 8160 42
refl 8157
law 8209
subst 8208 193 415 2003 8210
subst 8161 8206 8162 8207 8211
subst 8161 8162 7 8205 8212
subst 8161 7 17 1250 8213
mp 8158 8159 8214
intro 8215
mp 732 8156 8216
mp 8152 8217 1250
mp 4930 8148 8218
* 4502 5
s 7494
= 8220 8221
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
* 2876 1
* 2875 2875
* 2875 8230
s 8231
= 8229 8232
imp 8233 89
all 8234
= 415 2875
imp 8236 89
all 8237
imp 8238 89
spec 660 689 1250
= 415 231
imp 8241 89
all 8242
imp 8243 89
imp 597 8244
imp 5113 8245
spec 604 168 1250
spec 8246 225 8247
mp 5109 8248 5144
mp 4395 8249 1250
mp 8239 8240 8250
* 226 501
s 8252
* 8253 5
s 7479
= 8254 8255
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
* 223 4501
* 1683 8263
+ 8264 5
* 4502 8265
= 8266 8221
imp 8267 89
all 8268
imp 8269 89
* 246 5
* 246 2875
* 8271 8272
+ 8273 1
spec 8260 8274 1250
* 2876 8274
* 3545 8273
s 8277
= 8276 8278
spec 8268 8273 1250
= 8266 1
* 2876 8273
+ 8282 8229
* 4502 8264
+ 8284 8220
= 8285 1
+ 8282 8232
* 4501 4501
* 4501 8288
s 8289
+ 8284 8290
= 8291 1
* 806 8273
s 8293
+ 8282 8294
* 3458 8264
s 8296
+ 8284 8297
= 8298 1
+ 2876 806
* 8300 8273
s 8301
+ 4502 3458
* 8303 8264
s 8304
* 1 8264
s 8306
= 8305 8307
= 1 3574
= 3574 1
+ 246 168
* 8311 362
s 8312
+ 223 246
* 8314 449
s 8315
= 8316 1
+ 2875 806
s 8318
= 1 8303
+ 4502 1
+ 4501 1
s 8322
= 8321 8323
spec 11 2875 1250
spec 8324 806 8325
refl 8300
law 8327
subst 8320 8300 8319 8326 8328
= 8316 193
* 8314 1
+ 234 251
= 8331 8332
+ 226 5
* 8334 1
* 226 1
+ 8336 59
= 8335 8337
all 8338
spec 80 246 1250
spec 8339 168 8340
spec 8333 362 8341
refl 8313
law 8343
subst 8330 8312 8318 8342 8344
subst 8317 8319 8300 8329 8345
* 1 449
s 8347
= 3574 8348
+ 246 17
s 8350
= 1 8314
addS 246 17
law 8353
refl 8311
law 8355
subst 8352 8311 8351 8354 8356
= 226 193
+ 223 112
= 1 8359
refl 8350
law 8361
subst 8360 8350 127 1250 8362
refl 223
law 8364
subst 8358 127 8350 8363 8365
subst 5768 8351 8311 8357 8366
refl 3545
law 8368
subst 8349 223 8311 8367 8369
subst 8310 8313 8300 8346 8370
subst 8309 3545 8300 8371 8369
refl 8302
law 8373
subst 8308 8300 3545 8372 8374
+ 8282 8293
s 8376
+ 8284 8296
s 8378
= 8379 193
= 1 8304
* 8303 1
* 4502 1
* 3458 1
+ 8383 8384
= 8382 8385
+ 8253 5
* 8387 1
* 8253 1
+ 8389 59
= 8388 8390
all 8391
spec 80 2876 1250
spec 8392 806 8393
spec 8386 8273 8394
refl 8301
law 8396
subst 8381 8301 8376 8395 8397
refl 8377
law 8399
subst 8380 8376 8301 8398 8400
addS 8282 8293
law 8402
subst 8299 8377 8302 8401 8403
subst 8299 8302 8278 8375 8404
+ 8284 193
= 8291 8406
= 1 8296
= 8296 1
* 168 8271
* 362 8272
* 8410 8411
* 449 8263
* 1 8413
= 8414 8289
* 246 1683
= 1 8416
= 8416 1
* 168 5
* 246 8419
* 223 1669
= 8421 234
refl 8420
law 8423
subst 8422 8419 362 1250 8424
+ 7942 2296
+ 6252 8426
+ 5 8427
= 1 8421
= 8421 1
+ 5 6252
* 6392 8431
* 5743 6235
= 8433 1
+ 8431 8426
+ 6235 1
+ 17 7640
= 8436 8437
spec 5506 6252 5507
spec 8438 8426 8439
* 51 8431
* 112 8431
+ 8441 8442
* 51 6235
* 127 6235
+ 8444 8445
= 8446 1
+ 8431 8442
+ 6235 8445
= 8449 8436
= 8445 1
+ 2296 7942
+ 1 2578
= 7612 8453
spec 15 2296 1250
spec 8454 7942 8455
* 112 6252
+ 148 8457
* 127 6231
+ 146 8459
= 8460 1
+ 2296 8457
+ 2578 8459
= 8463 7612
= 8459 1
* 5 662
* 17 6225
= 8467 70
refl 8466
law 8469
subst 8468 662 6231 6645 8470
* 2296 17
* 2578 1
* 17 6102
= 8473 8474
spec 7676 112 7677
spec 8475 17 8476
* 148 17
* 146 112
= 8479 548
refl 8478
law 8481
subst 8480 148 2296 6979 8482
= 1 8479
* 146 1
* 127 70
= 8485 8486
spec 6954 5 6955
spec 8487 17 8488
subst 8484 8478 8457 8489 8482
subst 8465 8478 8472 8483 8490
subst 8465 8472 8466 8477 8491
subst 8465 8466 7942 8471 8492
refl 8462
law 8494
subst 8464 8457 7942 8493 8495
+ 1 8459
= 8460 8497
refl 8458
law 8499
subst 8498 148 2296 6979 8500
subst 8461 8462 8452 8496 8501
* 127 25
+ 146 6102
= 8503 8504
* 225 8
+ 6104 5759
= 8506 8507
all 8508
spec 74 112 1250
spec 8509 5 8510
spec 8505 6252 8511
subst 8451 8458 8452 8502 8512
subst 8451 8452 8426 8456 8513
refl 8448
law 8515
subst 8450 8442 8426 8514 8516
+ 1 8445
= 8446 8518
= 8444 1
* 51 6252
+ 343 8521
+ 2772 7025
= 8523 1
+ 5 8521
+ 17 7025
= 8526 25
spec 56 6252 1250
refl 8525
law 8529
subst 8527 8521 6252 8528 8530
+ 1 7025
= 8523 8532
refl 8522
law 8534
subst 8533 343 5 7039 8535
subst 8524 8525 8431 8531 8536
spec 7046 6252 7047
subst 8520 8522 8431 8537 8538
refl 8443
law 8540
subst 8519 8441 8431 8539 8541
subst 8447 8448 8435 8517 8542
spec 7141 8431 7142
subst 8434 8443 8435 8543 8544
subst 8434 8435 8428 8440 8545
* 6392 8419
* 5743 1669
= 8548 7139
= 1669 1
* 8166 5
* 6392 17
= 8552 1
+ 343 69
+ 2772 662
= 8555 1
+ 5 69
+ 17 662
= 8558 25
refl 8557
law 8560
subst 8559 69 6252 7843 8561
= 8555 7967
refl 8554
law 8564
subst 8563 343 5 7039 8565
subst 8556 8557 8431 8562 8566
= 7120 7123
spec 1971 17 1972
spec 8568 5 8569
subst 8553 8554 8431 8567 8570
= 1669 7580
= 246 1
spec 4025 51 4026
= 1 6599
= 6599 1
= 6604 193
add0 17
law 8578
refl 8187
law 8580
subst 8577 8186 17 8579 8581
addS 17 0
law 8583
subst 8576 8187 168 8582 8584
refl 8183
law 8586
subst 8575 8183 168 8585 8587
subst 8573 8183 8166 8574 8588
refl 8419
law 8590
subst 8572 168 8166 8589 8591
subst 8550 8551 8431 8571 8592
refl 8547
law 8594
subst 8549 8419 8431 8593 8595
* 1 1669
= 8421 8597
subst 8598 246 6392 6617 8424
subst 8430 8547 8432 8596 8599
subst 8430 8432 8428 8546 8600
subst 8429 8420 8428 8601 8424
+ 5 2296
* 8166 8603
+ 17 2578
* 6392 8605
= 8606 1
+ 6252 7942
+ 8603 8608
+ 6231 8041
+ 8605 8610
= 8611 1
+ 2296 8608
+ 5 8613
+ 2578 8610
+ 17 8615
= 8616 25
= 8615 1
+ 6252 8452
+ 2578 8041
+ 6231 8620
= 8621 7640
refl 8619
law 8623
subst 8622 8452 8426 8456 8624
+ 2578 7640
+ 6231 7612
= 8626 8627
+ 989 8
+ 989 1
+ 5 8630
= 8629 8631
all 8632
spec 34 2296 1250
spec 8633 6252 8634
spec 8628 7942 8635
subst 8618 8619 8427 8625 8636
refl 8614
law 8638
subst 8617 8613 8427 8637 8639
+ 8605 1
+ 17 7612
= 8641 8642
spec 5506 2296 5507
spec 8643 8608 8644
subst 8612 8614 8428 8640 8645
* 51 8603
* 17 8603
+ 8647 8648
* 51 8605
* 112 8605
+ 8650 8651
= 8652 1
+ 8603 8648
+ 8605 8651
= 8655 8641
= 8651 1
+ 69 8077
* 112 2578
+ 662 8659
= 8660 1
+ 6252 8077
+ 6231 8659
= 8663 7640
= 8659 1
* 6252 112
spec 7714 112 7715
* 662 127
= 8668 6094
refl 8087
law 8670
subst 8669 69 6252 7843 8671
= 1 8668
spec 7985 112 7986
subst 8673 8087 8077 8674 8671
subst 8665 8087 8666 8672 8675
subst 8665 8666 7942 8667 8676
refl 8662
law 8678
subst 8664 8077 7942 8677 8679
+ 1 8659
= 8660 8681
refl 8658
law 8683
subst 8682 69 6252 7843 8684
subst 8661 8662 8608 8680 8685
* 112 25
+ 662 606
= 8687 8688
spec 6450 5 6451
spec 8689 2296 8690
subst 8657 8658 8608 8686 8691
refl 8654
law 8693
subst 8656 8648 8608 8692 8694
+ 1 8651
= 8652 8696
= 8650 1
+ 343 7750
* 51 2578
+ 2772 8700
= 8701 1
+ 5 7750
+ 17 8700
= 8704 25
spec 56 2296 1250
refl 8703
law 8707
subst 8705 7750 2296 8706 8708
+ 1 8700
= 8701 8710
refl 8699
law 8712
subst 8711 343 5 7039 8713
subst 8702 8703 8603 8709 8714
spec 7046 2296 7047
subst 8698 8699 8603 8715 8716
refl 8649
law 8718
subst 8697 8647 8603 8717 8719
subst 8653 8654 8609 8695 8720
spec 8568 8603 8569
subst 8607 8649 8609 8721 8722
subst 8607 8609 8428 8646 8723
* 8166 8271
* 6392 1683
= 8726 7120
= 1683 1
* 6392 5
* 5743 17
= 8730 1
+ 343 148
+ 2772 146
= 8733 1
+ 5 148
+ 17 146
= 8736 25
refl 8735
law 8738
subst 8737 148 2296 6979 8739
+ 1 146
= 8733 8741
refl 8732
law 8743
subst 8742 343 5 7039 8744
subst 8734 8735 8603 8740 8745
spec 7141 5 7142
subst 8731 8732 8603 8746 8747
= 1683 7580
refl 8271
law 8750
subst 8749 246 6392 6617 8751
subst 8728 8729 8603 8748 8752
refl 8725
law 8754
subst 8727 8271 8603 8753 8755
* 1 1683
= 8416 8757
refl 8410
law 8759
subst 8758 168 8166 8589 8760
subst 8418 8725 8604 8756 8761
subst 8418 8604 8428 8724 8762
subst 8418 8428 8420 8602 8763
subst 8418 8420 2875 8425 8764
subst 8417 8410 2875 8765 8760
* 4501 1
= 8767 8289
= 1 8413
= 8413 1
* 362 246
* 8771 2875
* 449 223
* 8773 4501
* 1 4501
= 8774 8775
* 449 1
= 8777 8347
spec 66 362 1250
spec 8778 246 8779
refl 8772
law 8781
subst 8776 8771 2875 8780 8782
= 1 8774
* 8773 1
* 449 234
= 8785 8786
* 501 5
* 8788 1
* 501 59
= 8789 8790
all 8791
spec 86 362 1250
spec 8792 246 8793
spec 8787 2875 8794
subst 8784 8772 8411 8795 8782
subst 8770 8772 8230 8783 8796
refl 8411
law 8798
subst 8769 8411 8230 8797 8799
refl 8231
law 8801
subst 8768 8230 8411 8800 8802
subst 8415 2875 8410 8766 8803
* 1683 1
* 3458 8805
* 8416 8777
= 8806 8807
* 3504 59
* 501 1
* 231 8810
= 8809 8811
all 8812
* 226 17
* 8814 59
* 521 70
= 8815 8816
all 8817
all 8818
spec 668 168 1250
spec 8819 362 8820
spec 8813 8271 8821
spec 8808 8272 8822
subst 8409 8412 8231 8804 8823
refl 8293
law 8825
subst 8408 8293 8231 8824 8826
refl 8287
law 8828
subst 8407 8231 8293 8827 8829
subst 8292 8295 8278 8405 8830
+ 8284 1
= 8285 8832
refl 8283
law 8834
subst 8833 8229 8232 1250 8835
subst 8286 8287 8278 8831 8836
+ 8264 1
* 4502 8838
+ 8284 8383
= 8839 8840
* 8253 8
+ 8254 8389
= 8842 8843
all 8844
spec 74 2876 1250
spec 8845 8273 8846
spec 8841 1 8847
subst 8281 8283 8278 8837 8848
mp 8279 8280 8849
intro 8850
mp 8270 8275 8851
intro 8852
mp 8262 1250 8853
intro 8854
gen 8855
mp 8235 8251 8856
intro 8857
dne 8858
mp 8228 1250 8859
intro 8860
gen 8861
mp 8145 8219 8862
intro 8863
dne 8864
mp 8142 1250 8865
intro 8866
gen 8867
mp 218 1250 8868
intro 8869
dne 8870
intro 8871
intro 8872
intro 8873
intro 8874
gen 8875
gen 8876
gen 8877
gen 8878
mp 710 8132 8879
intro 8880
* 6225 69
= 8882 1
* 112 83
* 112 69
* 127 8885
= 8886 1
* 112 6552
* 146 148
= 1 8889
spec 8487 70 8488
refl 664
law 8892
subst 8890 664 8888 8891 8893
= 8886 6102
= 8885 1
* 17 148
= 1 8897
= 8897 1
= 8897 70
refl 6552
law 8901
subst 8900 70 7580 7700 8902
subst 8899 8075 7938 8096 8903
subst 8898 6552 7938 8904 8902
* 17 64
= 8457 1
* 1 69
= 8466 59
refl 8908
law 8910
subst 8909 69 6252 7843 8911
* 7580 5
spec 7692 5 7693
* 70 5
= 8478 7580
refl 8915
law 8917
subst 8916 70 7580 7700 8918
= 1 8478
spec 7675 5 7705
subst 8920 8915 8906 8921 8918
subst 8907 8915 8913 8919 8922
subst 8907 8913 8908 8914 8923
subst 8907 8908 7938 8912 8924
= 8885 606
refl 83
law 8927
subst 8926 59 64 7668 8928
subst 8896 8906 7938 8925 8929
subst 8896 7938 6552 8905 8930
refl 8884
law 8932
subst 8895 83 6552 8931 8933
subst 8887 8888 664 8894 8934
spec 6953 59 6956
subst 8883 8884 664 8935 8936
gen 8937
gen 8938
gen 8939
gen 8940
mp 669 8881 8941
intro 8942
spec 651 1 1250
mp 597 8944 1250
* 168 1
* 17 1195
s 8947
= 8946 8948
imp 8949 89
all 8950
imp 8951 89
s 59
* 6 8953
= 8954 655
spec 8950 8953 1250
s 64
* 193 8957
* 1 1460
s 8959
= 8958 8960
subst 3145 5 193 1250 3147
* 6 5
s 8963
* 1782 8964
= 8965 1
+ 1460 8959
+ 1460 8967
+ 1460 8968
+ 1 8969
+ 1 8970
+ 1 8971
+ 51 8972
+ 51 8973
* 193 1618
s 8975
* 6 1146
s 8977
= 1 8978
= 8978 1
+ 8973 51
+ 653 654
+ 653 8982
+ 653 8983
+ 5 8984
+ 5 8985
+ 5 8986
+ 51 8987
+ 8988 51
= 8989 1
+ 8972 51
+ 51 8991
+ 8987 51
+ 51 8993
= 8994 415
= 8993 1
+ 51 8971
+ 1 8997
spec 7076 8971 7078
+ 8971 51
+ 1 9000
+ 8986 51
+ 5 9002
= 9003 8
= 9002 1
+ 51 8970
+ 1 9006
spec 7076 8970 7078
+ 8970 51
+ 1 9009
+ 8985 51
+ 5 9011
= 9012 8
= 9011 1
+ 51 8969
+ 1 9015
spec 7076 8969 7078
+ 8969 51
+ 1 9018
+ 8984 51
+ 5 9020
= 9021 8
= 9020 1
+ 51 8968
+ 1460 9024
+ 653 415
= 9026 2052
spec 2043 51 2044
spec 9027 8968 9028
+ 8968 51
+ 1460 9030
+ 8983 51
+ 653 9032
= 9033 1152
= 9032 1
+ 51 8967
+ 1460 9036
spec 9027 8967 9028
+ 8967 51
+ 1460 9039
+ 8982 51
+ 653 9041
= 9042 1152
= 9041 1
+ 51 8959
+ 1460 9045
spec 9027 8959 9028
+ 8959 51
+ 1460 9048
+ 654 51
+ 653 9050
= 9051 1152
+ 654 1
+ 1 654
= 9053 9054
spec 15 8959 1250
spec 9055 51 9056
refl 9049
law 9058
subst 9052 9048 9045 9057 9059
+ 8982 1
+ 653 9053
= 9061 9062
+ 1195 5
+ 9064 1
= 9065 2040
all 9066
spec 23 1460 1250
spec 9067 8959 9068
spec 9063 51 9069
subst 9044 9049 9046 9060 9070
subst 9044 9046 9036 9047 9071
refl 9040
law 9073
subst 9043 9039 9036 9072 9074
+ 8983 1
+ 653 9061
= 9076 9077
spec 9067 8967 9068
spec 9078 51 9079
subst 9035 9040 9037 9075 9080
subst 9035 9037 9024 9038 9081
refl 9031
law 9083
subst 9034 9030 9024 9082 9084
+ 8984 1
+ 653 9076
= 9086 9087
spec 9067 8968 9068
spec 9088 51 9089
subst 9023 9031 9025 9085 9090
subst 9023 9025 9015 9029 9091
refl 9019
law 9093
subst 9022 9018 9015 9092 9094
+ 8985 1
+ 5 9086
= 9096 9097
spec 22 8969 5549
spec 9098 51 9099
subst 9014 9019 9016 9095 9100
subst 9014 9016 9006 9017 9101
refl 9010
law 9103
subst 9013 9009 9006 9102 9104
+ 8986 1
+ 5 9096
= 9106 9107
spec 22 8970 5549
spec 9108 51 9109
subst 9005 9010 9007 9105 9110
subst 9005 9007 8997 9008 9111
refl 9001
law 9113
subst 9004 9000 8997 9112 9114
+ 8987 1
+ 5 9106
= 9116 9117
spec 22 8971 5549
spec 9118 51 9119
subst 8996 9001 8998 9115 9120
subst 8996 8998 8973 8999 9121
refl 8992
law 9123
subst 8995 8991 8973 9122 9124
+ 8988 1
+ 51 9116
= 9126 9127
spec 1901 8972 1902
spec 9128 51 9129
subst 8990 8992 8974 9125 9130
s 8973
= 1 8989
+ 8973 0
s 9134
+ 8988 0
s 9136
= 9137 193
add0 8973
law 9139
refl 9135
law 9141
subst 9138 9134 8973 9140 9142
addS 8973 0
law 9144
subst 8990 9135 9132 9143 9145
refl 8981
law 9147
subst 9133 8981 9132 9146 9148
= 8978 193
= 8977 1
* 415 1891
+ 5 653
+ 5 9153
+ 51 9154
* 1894 9155
= 9156 1
+ 1 8968
+ 1891 9158
+ 5 8983
+ 9155 9160
= 9161 1
+ 1890 9158
+ 51 9163
+ 9154 9160
+ 51 9165
= 9166 415
= 9165 1
+ 1889 9158
+ 1 9169
+ 9153 9160
+ 5 9171
= 9172 8
= 9171 1
+ 1460 9158
+ 1 9175
+ 653 9160
+ 5 9177
= 9178 8
spec 2039 8968 2045
refl 9176
law 9181
subst 9179 9175 8970 9180 9182
+ 9153 1
= 9184 2038
spec 22 1460 5549
spec 9185 9158 9186
subst 9174 9176 8971 9183 9187
refl 9170
law 9189
subst 9173 9169 8971 9188 9190
+ 9154 1
+ 5 9184
= 9192 9193
spec 22 1889 5549
spec 9194 9158 9195
subst 9168 9170 8972 9191 9196
refl 9164
law 9198
subst 9167 9163 8972 9197 9199
+ 9155 1
+ 51 9192
= 9201 9202
spec 1901 1890 1902
spec 9203 9158 9204
subst 9162 9164 8973 9200 9205
* 51 1891
* 1 1891
+ 9207 9208
* 51 9155
* 5 9155
+ 9210 9211
= 9212 1
+ 1891 9208
+ 9155 9211
= 9215 9201
= 9211 1
* 1 1890
+ 52 9218
* 5 9154
+ 1917 9220
= 9221 1
+ 1 9218
+ 5 9220
= 9224 8
= 9220 1
* 1 1889
+ 1460 9227
* 5 9153
+ 653 9229
= 9230 1152
* 5 8
+ 653 59
= 9232 9233
spec 73 1 1928
spec 9234 1460 9235
refl 9228
law 9237
subst 9231 9227 8967 9236 9238
spec 9234 1889 9235
subst 9226 9228 8968 9239 9240
refl 9223
law 9242
subst 9225 9218 8968 9241 9243
+ 1 9220
= 9221 9245
refl 9219
law 9247
subst 9246 52 1 1921 9248
subst 9222 9223 9158 9244 9249
spec 1927 1890 1929
subst 9217 9219 9158 9250 9251
refl 9214
law 9253
subst 9216 9208 9158 9252 9254
+ 1 9211
= 9212 9256
= 9210 1
* 51 1890
+ 1132 9259
* 51 9154
+ 1132 9261
= 9262 1
+ 51 9259
+ 51 9261
= 9265 415
= 9261 1
* 51 1889
+ 55 9268
* 51 9153
+ 343 9270
= 9271 1
+ 1 9268
+ 5 9270
= 9274 8
= 9270 1
* 51 1460
+ 55 9277
* 51 653
+ 343 9279
= 9280 1
+ 1 9277
+ 5 9279
= 9283 8
spec 56 1460 1250
refl 9282
law 9286
subst 9284 9277 1460 9285 9287
+ 1 9279
= 9280 9289
refl 9278
law 9291
subst 9290 55 1 1944 9292
subst 9281 9282 1889 9288 9293
spec 1959 1 1960
spec 1958 1460 9295
subst 9276 9278 1889 9294 9296
refl 9273
law 9298
subst 9275 9268 1889 9297 9299
+ 1 9270
= 9271 9301
refl 9269
law 9303
subst 9302 55 1 1944 9304
subst 9272 9273 1890 9300 9305
spec 1958 1889 9295
subst 9267 9269 1890 9306 9307
refl 9264
law 9309
subst 9266 9259 1890 9308 9310
+ 1 9261
= 9262 9312
refl 9260
law 9314
subst 9313 1132 51 1950 9315
subst 9263 9264 1891 9311 9316
spec 1955 1890 1961
subst 9258 9260 1891 9317 9318
refl 9209
law 9320
subst 9257 9207 1891 9319 9321
subst 9213 9214 9159 9255 9322
spec 1970 1891 1973
subst 9157 9209 9159 9323 9324
subst 9157 9159 8973 9206 9325
* 415 1618
* 1894 1146
= 9328 1968
refl 9327
law 9330
subst 9329 1618 1891 2013 9331
* 1 1146
= 8977 9333
refl 8975
law 9335
subst 9334 193 415 2003 9336
subst 9151 9327 9152 9332 9337
subst 9151 9152 8973 9326 9338
refl 8976
law 9340
subst 9150 8975 8973 9339 9341
subst 8980 9132 8981 9149 9342
subst 8980 8981 8974 9131 9343
subst 8979 8976 8974 9344 9341
+ 51 415
+ 51 1889
* 9346 9347
+ 51 1894
+ 51 9153
* 9349 9350
= 9351 1
+ 1 9158
+ 51 9353
+ 9347 9354
+ 5 9160
+ 51 9356
+ 9350 9357
= 9358 1
+ 1889 9354
+ 51 9360
+ 9153 9357
+ 51 9362
= 9363 415
= 9362 1
+ 1460 9354
+ 1 9366
+ 653 9357
+ 5 9368
= 9369 8
= 9368 1
+ 1460 9353
+ 51 9372
+ 653 9356
+ 51 9374
= 9375 415
= 9374 1
spec 2039 9158 2045
subst 9377 9176 8971 9183 9378
refl 9373
law 9380
subst 9376 9372 8971 9379 9381
spec 9027 9353 9028
subst 9371 9373 8997 9382 9383
refl 9367
law 9385
subst 9370 9366 8997 9384 9386
spec 9185 9354 9186
subst 9365 9367 8998 9387 9388
subst 9365 8998 8973 8999 9389
refl 9361
law 9391
subst 9364 9360 8973 9390 9392
+ 9350 1
+ 51 9184
= 9394 9395
spec 1901 1889 1902
spec 9396 9354 9397
subst 9359 9361 8974 9393 9398
* 51 9347
* 415 9347
+ 9400 9401
* 51 9350
* 1894 9350
+ 9403 9404
= 9405 1
+ 9347 9401
+ 9350 9404
= 9408 9394
= 9404 1
+ 1 8967
+ 9347 9411
+ 5 8982
+ 9350 9413
= 9414 1
+ 1889 9411
+ 51 9416
+ 9153 9413
+ 51 9418
= 9419 415
= 9418 1
+ 1460 9411
+ 1 9422
+ 653 9413
+ 5 9424
= 9425 8
spec 2039 8967 2045
refl 9423
law 9428
subst 9426 9422 9158 9427 9429
spec 9185 9411 9186
subst 9421 9423 9353 9430 9431
refl 9417
law 9433
subst 9420 9416 9353 9432 9434
spec 9396 9411 9397
subst 9415 9417 9354 9435 9436
* 1 9347
+ 9400 9438
* 5 9350
+ 9403 9440
= 9441 1
+ 9347 9438
+ 9350 9440
= 9444 9394
= 9440 1
+ 52 9227
+ 1917 9229
= 9448 1
+ 1 9227
+ 5 9229
= 9451 8
refl 9450
law 9453
subst 9452 9227 8967 9236 9454
+ 1 9229
= 9448 9456
refl 9447
law 9458
subst 9457 52 1 1921 9459
subst 9449 9450 9411 9455 9460
spec 1927 1889 1929
subst 9446 9447 9411 9461 9462
refl 9443
law 9464
subst 9445 9438 9411 9463 9465
+ 1 9440
= 9441 9467
= 9403 1
+ 1132 9268
+ 1132 9270
= 9471 1
+ 51 9268
+ 51 9270
= 9474 415
refl 9473
law 9476
subst 9475 9268 1889 9297 9477
= 9471 9301
refl 9470
law 9480
subst 9479 1132 51 1950 9481
subst 9472 9473 9347 9478 9482
spec 1955 1889 1961
subst 9469 9470 9347 9483 9484
refl 9439
law 9486
subst 9468 9400 9347 9485 9487
subst 9442 9443 9412 9466 9488
spec 1970 9347 1973
subst 9410 9439 9412 9489 9490
subst 9410 9412 9354 9437 9491
refl 9407
law 9493
subst 9409 9401 9354 9492 9494
+ 1 9404
= 9405 9496
refl 9402
law 9498
subst 9497 9400 9347 9485 9499
subst 9406 9407 9355 9495 9500
* 9349 1
+ 55 1968
= 9502 9503
spec 1971 415 1972
spec 9504 9347 9505
subst 9352 9402 9355 9501 9506
subst 9352 9355 8974 9399 9507
* 193 1
s 9509
* 9346 9510
* 9349 8964
= 9512 9502
= 8964 1
+ 1889 51
+ 9153 51
= 9516 1
+ 1 2015
spec 7076 1460 7078
+ 1 2060
+ 5 2062
= 9521 8
refl 9520
law 9523
subst 9522 2060 2015 2061 9524
spec 9185 51 9186
subst 9517 9520 9518 9525 9526
subst 9517 9518 9347 9519 9527
s 1889
= 1 9516
+ 1889 0
s 9531
+ 9153 0
s 9533
= 9534 193
add0 1889
law 9536
refl 9532
law 9538
subst 9535 9531 1889 9537 9539
addS 1889 0
law 9541
subst 9517 9532 9529 9540 9542
refl 9515
law 9544
subst 9530 9515 9529 9543 9545
= 8964 193
= 8963 1
* 415 1
* 1894 5
= 9550 1
+ 55 1460
+ 343 653
= 9553 1919
refl 9552
law 9555
subst 9554 55 1 1944 9556
spec 1970 1 1973
subst 9551 9552 1889 9557 9558
= 8963 64
refl 9509
law 9561
subst 9560 193 415 2003 9562
subst 9548 9549 1889 9559 9563
refl 9510
law 9565
subst 9547 9509 1889 9564 9566
subst 9514 9529 9515 9546 9567
subst 9514 9515 9347 9528 9568
refl 9511
law 9570
subst 9513 9510 9347 9569 9571
* 1 8964
= 8965 9573
s 193
= 1782 1
+ 415 51
+ 1894 51
= 9578 1
+ 51 1981
+ 51 1984
= 9581 415
refl 9580
law 9583
subst 9582 1981 415 1983 9584
spec 1900 51 1903
subst 9579 9580 9346 9585 9586
s 415
= 1 9578
+ 415 0
s 9590
+ 1894 0
s 9592
= 9593 193
add0 415
law 9595
refl 9591
law 9597
subst 9594 9590 415 9596 9598
addS 415 0
law 9600
subst 9579 9591 9588 9599 9601
refl 9577
law 9603
subst 9589 9577 9588 9602 9604
= 1782 193
refl 9575
law 9607
subst 9606 193 415 2003 9608
subst 9576 9588 9577 9605 9609
subst 9576 9577 9346 9587 9610
* 9575 9510
refl 9612
law 9613
subst 9574 9575 9346 9611 9614
subst 8966 9511 9348 9572 9615
subst 8966 9348 8974 9508 9616
subst 8966 8974 8976 9345 9617
subst 8961 193 5 8962 9618
mp 8955 8956 9619
intro 9620
mp 8952 1250 9621
intro 9622
gen 9623
mp 196 8945 9624
intro 9625
dne 9626
intro 9627
gen 9628
mp 661 8943 9629
intro 9630
spec 198 1 1250
= 0 1
imp 9633 89
imp 597 9634
spec 189 0 1250
spec 9635 1 9636
mp 597 9637 1250
subst 1251 1 0 1250 1417
mp 9633 9638 9639
intro 9640
mp 192 9632 9641
intro 9642
gen 9643
mp 652 9631 9644
intro 9645
imp 1817 636
imp 597 9647
all 9648
imp 9649 640
imp 9650 89
imp 9651 89
imp 597 9652
imp 9653 89
imp 9654 89
all 9655
imp 9656 89
imp 648 9657
all 9658
= 8 0
imp 9660 89
all 9661
imp 9662 89
imp 9663 636
imp 597 9664
all 9665
imp 9666 200
imp 9667 89
imp 9668 89
imp 597 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
ind 648
= 59 168
imp 9676 89
all 9677
imp 9678 89
imp 9663 9679
imp 597 9680
all 9681
imp 102 89
imp 9682 9683
imp 9684 89
imp 9685 89
imp 419 9686
imp 9687 89
spec 9672 193 1250
mp 419 1250 8147
= 415 0
imp 9691 89
all 9692
imp 9693 89
spec 181 0 1250
imp 108 597
imp 593 9696
all 9697
spec 125 51 1250
spec 9698 1 9699
spec 9697 0 9700
mp 597 9701 1250
mp 9663 9702 1250
mp 9694 9695 9703
intro 9704
dne 9705
intro 9706
intro 9707
gen 9708
mp 9682 1250 9709
mp 102 9710 4874
intro 9711
mp 9685 9690 9712
intro 9713
mp 9688 9689 9714
intro 9715
mp 9674 9675 9716
= 8 223
imp 9718 89
all 9719
imp 9720 89
imp 9721 636
imp 597 9722
all 9723
imp 853 89
imp 9724 9725
imp 9726 89
imp 9727 89
imp 597 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
* 5 168
= 415 9734
imp 9735 89
all 9736
imp 9737 89
* 17 246
= 59 9739
imp 9740 89
all 9741
imp 9742 89
imp 1817 9743
imp 597 9744
all 9745
= 113 9734
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
imp 9746 9751
imp 9752 89
imp 9753 89
imp 9738 9754
imp 9755 89
spec 9731 2007 1250
= 415 168
imp 9758 89
all 9759
imp 9760 89
spec 604 1 1250
spec 603 6 9762
mp 597 9763 1250
spec 419 5 1250
mp 9761 9764 9765
mp 9738 1250 9766
= 1 168
imp 9768 89
= 70 112
imp 9770 89
all 9771
imp 9772 89
= 70 148
imp 9774 89
all 9775
imp 9776 89
imp 9773 9777
spec 617 1 1250
spec 616 5 9779
spec 9778 168 9780
imp 677 725
imp 597 9782
spec 9783 1 1250
mp 597 9784 1250
spec 619 17 7460
spec 209 168 7458
mp 1817 9787 1250
mp 9769 9788 1250
mp 263 9786 9789
mp 632 9785 9790
mp 636 9781 9791
mp 9743 1250 9792
intro 9793
= 64 9734
spec 9741 5 1250
= 7580 9739
subst 1251 1 168 1250 1417
* 1 246
= 251 9799
spec 66 168 1250
spec 9800 5 9801
subst 9797 168 1 9798 9802
mp 9795 9796 9803
intro 9804
mp 9743 1250 9805
intro 9806
mp 9769 9794 9807
intro 9808
dne 9809
intro 9810
intro 9811
gen 9812
mp 9746 1250 9813
= 8 9734
imp 9815 89
all 9816
imp 9817 89
spec 4017 1 4018
spec 5054 2007 9819
mp 121 9820 1250
spec 627 1 1250
spec 626 6 9822
mp 9761 9823 9765
mp 9818 9821 9824
mp 9750 9814 9825
intro 9826
mp 9753 9767 9827
intro 9828
mp 9756 9757 9829
intro 9830
intro 9831
mp 121 1250 1250
intro 9833
intro 9834
mp 641 1250 9835
intro 9836
dne 9837
mp 121 9832 9838
intro 9839
mp 639 1250 1250
intro 9841
intro 9842
mp 641 1250 9843
intro 9844
dne 9845
mp 639 9840 9846
intro 9847
mp 642 1250 1250
intro 9849
intro 9850
mp 644 1250 9851
intro 9852
dne 9853
mp 642 9848 9854
intro 9855
mp 644 1250 4200
intro 9857
dne 9858
mp 597 9856 9859
intro 9860
mp 645 9861 1250
mp 9733 1250 9862
intro 9863
gen 9864
mp 647 1250 9865
intro 9866
dne 9867
intro 9868
gen 9869
mp 9659 9717 9870
gen 9871
mp 650 9646 9872
intro 9873
+ 5603 1
= 9875 69
imp 9876 89
all 9877
imp 9878 89
= 25 5603
imp 9880 89
all 9881
imp 9882 89
= 113 6437
imp 9884 89
all 9885
imp 9886 89
+ 6437 1
= 9888 5
imp 9889 89
all 9890
imp 9891 89
imp 9892 121
imp 9887 9893
spec 5055 1917 5056
spec 9894 59 9895
= 5 1917
imp 3108 121
spec 110 5 1250
spec 9898 1917 9899
= 1 5603
refl 1917
law 9902
subst 9901 1917 5 5626 9903
mp 9897 9900 9904
mp 9883 9896 9905
= 9888 148
imp 9907 89
all 9908
imp 9909 89
imp 597 9910
imp 7267 9911
= 147 1671
imp 9913 89
all 9914
imp 9915 89
imp 108 9916
imp 5105 9917
all 9918
= 1464 112
imp 9920 89
all 9921
imp 9922 89
* 225 17
+ 9924 1
= 9925 148
imp 9926 89
all 9927
imp 9928 89
imp 108 9929
imp 9923 9930
all 9931
all 9932
spec 157 5 1250
spec 9933 5 9934
spec 9919 51 9935
spec 9912 1 9936
mp 4235 9937 4237
mp 597 9938 1250
mp 9879 9906 9939
intro 9940
gen 9941
gen 9942
mp 628 9874 9943
intro 9944
+ 8183 1
= 9946 1984
imp 9947 89
all 9948
imp 9949 89
= 6317 18
imp 9951 89
all 9952
imp 9953 89
imp 9954 5052
all 9955
spec 166 5 1250
spec 9956 1 9957
spec 164 51 9958
= 169 1984
imp 9960 89
all 9961
imp 9962 89
= 9946 168
imp 9964 89
all 9965
imp 9966 89
+ 6599 1
= 9968 246
imp 9969 89
all 9970
imp 9971 89
= 9968 5
imp 9973 89
all 9974
imp 9975 89
imp 2406 9976
imp 9972 9977
+ 5769 1
= 9979 17
imp 9980 89
all 9981
imp 9982 89
= 9979 5
imp 9984 89
all 9985
imp 9986 89
imp 108 9987
imp 9983 9988
all 9989
spec 125 1984 1250
spec 9990 6 9991
spec 9978 1981 9992
= 1984 6
imp 8185 9976
spec 110 1984 1250
spec 9995 6 9996
refl 6
law 9998
subst 9768 6 1894 8200 9999
subst 8185 1894 6 10000 8182
mp 9994 9997 10001
mp 9967 9993 10002
= 7 1984
imp 10004 89
all 10005
imp 10006 89
= 386 168
imp 10008 89
all 10009
imp 10010 89
imp 186 2406
imp 10011 10012
spec 2415 193 2416
spec 10013 1981 10014
mp 173 10015 1250
= 193 1981
imp 1980 186
spec 110 193 1250
spec 10018 1981 10019
subst 1985 1981 415 1983 2001
subst 1980 415 1981 10021 2003
mp 10017 10020 10022
mp 10007 10016 10023
mp 9963 10003 10024
mp 9950 9959 10025
intro 10026
gen 10027
gen 10028
mp 621 9945 10029
intro 10030
= 6102 662
imp 10032 89
all 10033
imp 10034 89
* 112 64
= 10036 69
spec 10033 64 1250
* 127 6252
= 10039 1
* 606 5
* 1671 17
= 10042 7580
refl 10041
law 10044
subst 10043 606 17 1250 10045
= 1 10042
spec 6954 1 6955
spec 6482 5 10048
subst 10047 10041 10036 10049 10045
subst 10040 10041 69 10046 10050
mp 10037 10038 10051
intro 10052
mp 10035 1250 10053
intro 10054
gen 10055
mp 609 1250 10056
intro 10057
dne 10058
intro 10059
gen 10060
gen 10061
gen 10062
mp 618 10031 10063
intro 10064
+ 1132 1
= 10066 69
imp 10067 89
all 10068
imp 10069 89
= 10066 5
imp 10071 89
all 10072
imp 10073 89
imp 10074 597
imp 1136 10075
spec 9698 1132 9699
spec 10076 59 10077
= 51 1132
= 51 1
imp 10080 597
spec 110 51 1250
spec 10081 1132 10082
mp 10079 10083 2128
mp 1136 10078 10084
= 10066 148
imp 10086 89
all 10087
imp 10088 89
imp 597 10089
imp 787 10090
= 5124 1671
imp 10092 89
all 10093
imp 10094 89
imp 108 10095
imp 673 10096
all 10097
spec 5139 5 5140
spec 10098 51 10099
spec 10091 1 10100
mp 593 10101 1250
mp 597 10102 1250
mp 10070 10085 10103
intro 10104
intro 10105
gen 10106
gen 10107
mp 605 10065 10108
intro 10109
= 224 2454
imp 10111 89
all 10112
imp 10113 89
+ 2459 127
= 17 10115
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
imp 10114 10120
imp 10121 89
imp 10122 89
imp 2448 10123
imp 10124 89
imp 10125 89
imp 357 10126
imp 10127 89
imp 10128 89
all 10129
imp 10130 89
imp 10131 89
all 10132
imp 10133 89
= 386 2454
imp 10135 89
all 10136
imp 10137 89
+ 2459 112
= 17 10139
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
imp 10138 10144
imp 10145 89
imp 10146 89
imp 2448 10147
imp 10148 89
imp 10149 89
imp 357 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
imp 10158 104
imp 10134 10159
all 10160
all 10161
imp 587 10162
all 10163
imp 361 465
all 10165
all 10166
= 224 344
imp 10168 89
all 10169
imp 10170 89
+ 349 127
= 17 10172
imp 10173 89
all 10174
imp 10175 89
imp 10176 89
imp 10171 10177
imp 10178 89
imp 10179 89
imp 10167 10180
imp 10181 89
imp 10182 89
imp 357 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
imp 10188 89
all 10189
imp 10190 89
imp 10167 399
imp 10192 89
imp 10193 89
imp 357 10194
imp 10195 89
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
all 10200
imp 10201 89
imp 10202 104
imp 10191 10203
all 10204
all 10205
ind 587
imp 361 517
all 10208
all 10209
imp 10210 399
imp 10211 89
imp 10212 89
imp 357 10213
imp 10214 89
imp 10215 89
all 10216
imp 10217 89
imp 10218 89
all 10219
imp 10220 89
imp 10221 411
spec 413 17 1250
spec 10222 1 10223
mp 10202 10224 1250
subst 1251 1 51 10225 1417
spec 10222 5 10223
mp 10191 10227 1250
subst 3108 51 1 10226 10228
intro 10229
intro 10230
gen 10231
gen 10232
mp 10206 10207 10233
imp 2800 1334
all 10235
all 10236
= 386 3841
imp 10238 89
all 10239
imp 10240 89
+ 3846 112
= 17 10242
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
imp 10241 10247
imp 10248 89
imp 10249 89
imp 10237 10250
imp 10251 89
imp 10252 89
imp 357 10253
imp 10254 89
imp 10255 89
all 10256
imp 10257 89
imp 10258 89
all 10259
imp 10260 89
= 17 6094
imp 10262 89
imp 10261 10263
imp 10264 89
imp 10265 89
all 10266
= 386 2493
imp 10268 89
all 10269
imp 10270 89
+ 2498 112
= 17 10272
imp 10273 89
all 10274
imp 10275 89
imp 10276 89
imp 10271 10277
imp 10278 89
imp 10279 89
imp 2487 10280
imp 10281 89
imp 10282 89
imp 357 10283
imp 10284 89
imp 10285 89
all 10286
imp 10287 89
imp 10288 89
all 10289
imp 10290 89
imp 4052 1379
all 10292
all 10293
= 386 4035
imp 10295 89
all 10296
imp 10297 89
+ 4040 112
= 17 10299
imp 10300 89
all 10301
imp 10302 89
imp 10303 89
imp 10298 10304
imp 10305 89
imp 10306 89
imp 10294 10307
imp 10308 89
imp 10309 89
imp 357 10310
imp 10311 89
imp 10312 89
all 10313
imp 10314 89
imp 10315 89
all 10316
imp 10317 89
= 5 5432
imp 10319 89
imp 10318 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 10291 10325
imp 448 1379
all 10327
all 10328
imp 10329 485
imp 10330 89
imp 10331 89
imp 357 10332
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
all 10338
imp 10339 89
imp 500 2656
all 10341
all 10342
imp 10343 536
imp 10344 89
imp 10345 89
imp 357 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
= 5 5766
imp 10355 89
imp 10354 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 10340 10361
all 10362
spec 558 112 1250
spec 10363 17 10364
spec 10326 5 10365
mp 10134 10366 1250
= 17 5432
imp 10368 89
imp 10318 10369
imp 10370 89
imp 10371 89
all 10372
= 224 2493
imp 10374 89
all 10375
imp 10376 89
+ 2498 127
= 17 10378
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
imp 10377 10383
imp 10384 89
imp 10385 89
imp 2487 10386
imp 10387 89
imp 10388 89
imp 357 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
imp 2559 89
imp 2607 10398
imp 10399 89
imp 10400 89
imp 357 10401
imp 10402 89
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
imp 2907 2656
all 10410
all 10411
* 2480 5
s 10413
= 386 10414
imp 10415 89
all 10416
imp 10417 89
* 1 10414
+ 10419 112
= 17 10420
imp 10421 89
all 10422
imp 10423 89
imp 10424 89
imp 10418 10425
imp 10426 89
imp 10427 89
imp 10412 10428
imp 10429 89
imp 10430 89
imp 357 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
all 10437
imp 10438 89
imp 10439 10356
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
imp 10409 10444
imp 448 2656
all 10446
all 10447
imp 10448 485
imp 10449 89
imp 10450 89
imp 357 10451
imp 10452 89
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
all 10457
imp 10458 89
* 5 2945
s 10460
+ 10461 1
= 10462 368
imp 10463 89
all 10464
imp 10465 89
+ 373 10460
= 127 10467
imp 10468 89
all 10469
imp 10470 89
imp 10471 89
imp 10466 10472
imp 10473 89
imp 292 10474
imp 500 10475
all 10476
all 10477
imp 10478 536
imp 10479 89
imp 10480 89
imp 357 10481
imp 10482 89
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
all 10487
imp 10488 89
= 5 8347
imp 10490 89
imp 10489 10491
imp 10492 89
imp 10493 89
all 10494
imp 10495 89
imp 10459 10496
all 10497
spec 558 127 1250
spec 10498 112 10499
spec 10445 5 10500
mp 10397 10501 1250
= 112 17
= 5451 1
mp 10368 1250 1250
intro 10505
intro 10506
mp 10370 1250 10507
intro 10508
dne 10509
subst 5419 17 5432 10510 5426
= 5451 5766
= 224 4035
imp 10513 89
all 10514
imp 10515 89
+ 4040 127
= 17 10517
imp 10518 89
all 10519
imp 10520 89
imp 10521 89
imp 10516 10522
imp 10523 89
imp 10524 89
imp 10294 10525
imp 10526 89
imp 10527 89
imp 357 10528
imp 10529 89
imp 10530 89
all 10531
imp 10532 89
imp 10533 89
all 10534
imp 10535 89
= 1606 10414
imp 10537 89
all 10538
imp 10539 89
+ 10419 225
= 17 10541
imp 10542 89
all 10543
imp 10544 89
imp 10545 89
imp 10540 10546
imp 10547 89
imp 10548 89
imp 10412 10549
imp 10550 89
imp 10551 89
imp 357 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
imp 10557 89
all 10558
imp 10559 89
imp 10439 3108
imp 10560 10561
= 169 2640
imp 10563 89
all 10564
imp 10565 89
imp 10566 10475
all 10567
all 10568
* 2560 5
s 10570
= 224 10571
imp 10572 89
all 10573
imp 10574 89
* 1 10571
+ 10576 127
= 17 10577
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
imp 10575 10582
imp 10583 89
imp 10584 89
imp 10569 10585
imp 10586 89
imp 10587 89
imp 357 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
= 386 10571
imp 10597 89
all 10598
imp 10599 89
+ 10576 112
= 17 10601
imp 10602 89
all 10603
imp 10604 89
imp 10605 89
imp 10600 10606
imp 10607 89
imp 10608 89
imp 10569 10609
imp 10610 89
imp 10611 89
imp 357 10612
imp 10613 89
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
all 10618
imp 10619 89
imp 10620 104
imp 10596 10621
all 10622
spec 10623 5 1250
spec 10562 1 10624
= 112 1020
imp 10626 89
imp 10536 10627
mp 10536 1250 1250
intro 10629
intro 10630
mp 10628 1250 10631
intro 10632
dne 10633
mp 10536 10625 10634
mp 10318 1250 1250
intro 10636
intro 10637
mp 10370 1250 10638
intro 10639
dne 10640
mp 10318 10635 10641
refl 1020
law 10643
subst 10512 5 1 10642 10644
subst 10504 5432 17 10511 10645
mp 10626 1250 1250
intro 10647
intro 10648
mp 10628 1250 10649
intro 10650
dne 10651
subst 4708 1020 17 10646 10652
mp 10503 1250 10653
intro 10654
gen 10655
mp 10373 10502 10656
intro 10657
dne 10658
mp 37 1250 10659
intro 10660
gen 10661
mp 10267 10367 10662
intro 10663
dne 10664
intro 10665
intro 10666
gen 10667
gen 10668
intro 10669
gen 10670
mp 10164 10234 10671
gen 10672
mp 589 10110 10673
intro 10674
imp 10267 89
= 112 5432
imp 10677 89
imp 10318 10678
imp 10679 89
imp 10680 89
all 10681
imp 10682 89
s 8814
= 7 10684
imp 10685 89
all 10686
imp 10687 89
* 1 10684
+ 10689 5
= 112 10690
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
imp 10688 10695
imp 10696 89
imp 10697 89
all 10698
imp 2704 89
all 10700
imp 10701 89
all 10702
spec 442 5 1250
spec 10703 1 10704
spec 440 112 10705
= 127 5766
imp 10707 89
imp 10439 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
spec 10711 1 1250
= 127 350
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
imp 348 10719
imp 10720 89
= 362 285
imp 10722 89
all 10723
imp 10724 89
imp 10725 89
imp 283 10726
imp 10727 89
= 362 1326
imp 10729 89
all 10730
imp 10731 89
imp 10732 89
imp 1325 10733
imp 10734 89
imp 10728 10735
imp 2800 10736
all 10737
all 10738
= 169 3841
imp 10740 89
all 10741
imp 10742 89
+ 3846 17
= 127 10744
imp 10745 89
all 10746
imp 10747 89
imp 10748 89
imp 10743 10749
imp 10750 89
imp 10751 89
imp 10739 10752
imp 10753 89
imp 10754 89
imp 10721 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
spec 10316 17 1250
= 342 2773
imp 10762 89
all 10763
imp 10764 89
+ 2778 51
= 112 10766
imp 10767 89
all 10768
imp 10769 89
imp 10770 89
imp 10765 10771
imp 10772 89
* 366 127
s 10774
= 504 10775
imp 10776 89
all 10777
imp 10778 89
* 1 10775
+ 10780 502
= 225 10781
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
imp 10779 10786
imp 10787 89
imp 963 10788
imp 500 10789
all 10790
all 10791
imp 10792 10698
imp 10793 89
imp 10794 89
imp 10773 10795
imp 10796 89
spec 10758 5 1250
mp 10773 1250 1250
= 386 2480
imp 10800 89
all 10801
imp 10802 89
* 1176 225
s 10804
= 1321 10805
imp 10806 89
all 10807
imp 10808 89
* 1 10805
+ 10810 1319
= 362 10811
imp 10812 89
all 10813
imp 10814 89
imp 10815 89
imp 10809 10816
imp 10817 89
imp 3543 10818
imp 10803 10819
* 366 362
s 10821
= 1366 10822
imp 10823 89
all 10824
imp 10825 89
* 1 10822
+ 10827 1364
= 449 10828
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
imp 10826 10833
imp 10834 89
imp 820 10835
imp 2564 10836
all 10837
spec 10838 5 1250
spec 10820 1 10839
= 1493 2441
imp 10841 89
all 10842
imp 10843 89
imp 3784 2406
imp 4079 10845
spec 2415 362 2416
spec 10846 444 10847
mp 500 10848 1250
spec 102 362 1250
mp 10844 10849 10850
mp 2445 10840 10851
mp 963 10852 1250
intro 10853
intro 10854
gen 10855
gen 10856
mp 10792 1250 10857
mp 10697 10858 1250
intro 10859
mp 10794 10799 10860
intro 10861
mp 10797 10798 10862
intro 10863
mp 10760 10761 10864
intro 10865
mp 10318 1250 10866
* 2452 17
s 10868
= 365 10869
imp 10870 89
all 10871
imp 10872 89
* 1 10869
+ 10874 363
= 112 10875
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
imp 10873 10880
imp 10881 89
= 224 10869
imp 10883 89
all 10884
imp 10885 89
+ 10874 127
= 112 10887
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
imp 10886 10892
imp 10893 89
* 2491 112
s 10895
= 1606 10896
imp 10897 89
all 10898
imp 10899 89
* 1 10896
+ 10901 225
= 127 10902
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
imp 10900 10907
imp 10908 89
= 7 10896
imp 10910 89
all 10911
imp 10912 89
+ 10901 5
= 127 10914
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
imp 10913 10919
imp 10920 89
imp 10921 4708
imp 10909 10922
* 2544 127
s 10924
= 169 10925
imp 10926 89
all 10927
imp 10928 89
* 1 10925
+ 10930 17
= 225 10931
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
imp 10929 10936
imp 10937 89
= 7 10925
imp 10939 89
all 10940
imp 10941 89
+ 10930 5
= 225 10943
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
imp 10942 10948
imp 10949 89
imp 10950 104
imp 10938 10951
all 10952
imp 3543 104
imp 3531 10954
all 10955
all 10956
= 449 314
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
imp 312 10962
imp 10963 89
= 449 326
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
imp 325 10969
imp 10970 89
imp 10971 104
imp 10964 10972
all 10973
all 10974
all 10975
spec 339 17 1250
spec 10976 5 10977
spec 10957 223 10978
spec 10953 112 10979
spec 10923 5432 10980
mp 10894 10981 1250
= 1606 226
imp 10983 89
all 10984
imp 10985 89
= 4033 444
imp 10987 89
all 10988
imp 10989 89
* 444 112
s 10991
= 7 10992
imp 10993 89
all 10994
imp 10995 89
* 1 10992
+ 10997 5
= 127 10998
imp 10999 89
all 11000
imp 11001 89
imp 11002 89
imp 10996 11003
imp 11004 89
= 452 10896
imp 11006 89
all 11007
imp 11008 89
+ 10901 450
= 127 11010
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
imp 11009 11015
imp 11016 89
imp 11005 11017
imp 10990 11018
imp 2445 10789
all 11020
spec 11021 127 1250
spec 11019 1 11022
spec 92 223 1250
mp 10986 11023 11024
mp 10697 11025 1250
mp 10882 10982 11026
mp 10677 10867 11027
intro 11028
mp 10680 10714 11029
intro 11030
mp 10713 1250 11031
intro 11032
gen 11033
mp 10699 10706 11034
intro 11035
dne 11036
intro 11037
mp 484 1250 1250
intro 11039
intro 11040
mp 486 1250 11041
intro 11042
dne 11043
mp 484 11038 11044
intro 11045
mp 468 1250 1250
intro 11047
intro 11048
mp 486 1250 11049
intro 11050
dne 11051
mp 468 11046 11052
intro 11053
mp 487 1250 1250
intro 11055
intro 11056
mp 489 1250 11057
intro 11058
dne 11059
mp 487 11054 11060
intro 11061
mp 489 1250 3433
intro 11063
dne 11064
mp 357 11062 11065
intro 11066
mp 490 11067 1250
mp 10683 1250 11068
intro 11069
gen 11070
mp 492 1250 11071
intro 11072
dne 11073
mp 10676 1250 11074
intro 11075
gen 11076
mp 495 1250 11077
intro 11078
dne 11079
intro 11080
gen 11081
gen 11082
gen 11083
mp 559 10675 11084
intro 11085
imp 301 89
all 11087
+ 764 5
= 11089 17
imp 11090 89
all 11091
imp 11092 89
imp 11093 89
imp 325 11094
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
* 193 5
spec 431 11100 1250
spec 11099 17 11101
imp 333 89
all 11103
imp 11104 89
spec 11103 1 1250
= 11089 225
imp 11107 89
all 11108
imp 11109 89
imp 11110 89
imp 325 11111
imp 11112 89
imp 11113 333
* 690 1
+ 11115 5
= 11116 362
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
imp 2522 11121
imp 11122 89
imp 11123 2531
all 11124
= 294 449
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
imp 283 11130
imp 11131 89
= 449 285
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
imp 283 11137
imp 11138 89
imp 11132 11139
all 11140
all 11141
spec 436 112 1250
spec 11142 17 11143
spec 11125 5 11144
spec 11114 1 11145
mp 301 11146 1250
mp 292 11106 11147
intro 11148
mp 11105 1250 11149
intro 11150
gen 11151
mp 11088 11102 11152
intro 11153
dne 11154
gen 11155
gen 11156
gen 11157
mp 443 11086 11158
intro 11159
mp 283 1250 1250
intro 11161
intro 11162
mp 300 1250 11163
intro 11164
dne 11165
mp 283 1250 11166
mp 298 1250 1250
intro 11168
intro 11169
mp 300 1250 11170
intro 11171
dne 11172
spec 316 1 1250
= 225 1
+ 4989 17
= 11176 42
= 764 313
spec 66 279 1250
spec 11178 1 11179
refl 294
law 11181
subst 11177 293 284 11180 11182
= 1 11176
subst 11184 294 127 1250 11182
subst 11175 294 285 11183 11185
mp 286 11174 11186
intro 11187
mp 318 1250 11188
intro 11189
gen 11190
mp 297 11173 11191
intro 11192
dne 11193
mp 289 11167 11194
intro 11195
intro 11196
gen 11197
gen 11198
gen 11199
gen 11200
mp 437 11160 11201
intro 11202
= 264 168
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
imp 263 11208
imp 11209 89
imp 11210 89
all 11211
imp 11212 89
imp 430 11213
all 11214
= 7 168
imp 11216 89
all 11217
imp 11218 89
+ 8946 5
= 11220 0
imp 11221 89
all 11222
imp 11223 89
imp 11224 89
imp 11219 11225
imp 11226 89
imp 11227 89
all 11228
imp 11229 89
ind 430
+ 58 0
= 11232 0
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
imp 419 11237
imp 11238 89
spec 11228 0 1250
* 193 0
+ 11241 0
= 11242 0
spec 11234 0 1250
* 6 0
+ 11245 0
= 11246 1
mul0 193
law 11248
add0 11241
law 11250
subst 11247 11241 0 11249 11251
mp 11243 11244 11252
intro 11253
mp 11236 9690 11254
intro 11255
mp 11239 11240 11256
intro 11257
mp 11230 11231 11258
+ 234 5
= 11260 246
imp 11261 89
all 11262
imp 11263 89
imp 11264 89
imp 7245 11265
imp 11266 89
imp 11267 89
all 11268
imp 11269 89
mp 424 1250 1250
intro 11271
intro 11272
mp 426 1250 11273
intro 11274
dne 11275
+ 8336 5
= 11277 223
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
imp 7336 11282
imp 11283 89
imp 11284 89
all 11285
imp 11286 89
= 6 246
imp 11288 89
= 1716 223
imp 11290 89
all 11291
imp 11292 89
+ 234 168
= 11294 246
imp 11295 89
all 11296
imp 11297 89
imp 11298 89
imp 11293 11299
imp 11300 89
spec 11285 6 1250
imp 8181 89
imp 11303 1812
imp 2406 11304
spec 210 6 1250
spec 11305 246 11306
mp 4243 11307 1250
mp 11289 11308 1250
mp 11293 1250 11309
+ 251 6
= 11311 168
spec 11296 1 1250
+ 231 168
= 11314 1
s 264
+ 231 17
s 11317
= 11318 193
refl 11316
law 11320
subst 11319 264 17 1250 11321
addS 251 5
law 11323
subst 11315 11316 168 11322 11324
mp 11312 11313 11325
intro 11326
mp 11298 11310 11327
intro 11328
mp 11301 11302 11329
intro 11330
mp 11287 1250 11331
intro 11332
+ 234 0
= 11334 246
imp 11335 89
all 11336
imp 11337 89
imp 11338 89
imp 5113 11339
imp 11340 89
spec 11285 0 1250
spec 419 112 1250
mp 5113 1250 11343
* 246 193
+ 11345 0
= 11346 168
spec 11336 193 1250
* 223 6
+ 11349 0
= 11350 1
+ 251 246
+ 231 223
= 11353 1
+ 64 1
+ 64 168
= 11355 11356
= 1 223
subst 9768 6 246 1250 9999
refl 246
law 11360
subst 11358 246 6 11359 11361
+ 58 6
refl 11363
law 11364
subst 11357 6 246 11362 11365
subst 11354 11311 168 11325 11366
mulS 246 1
law 11368
add0 11345
law 11370
subst 11351 11345 11352 11369 11371
subst 11351 11352 168 11367 11372
mp 11347 11348 11373
intro 11374
mp 11338 11344 11375
intro 11376
mp 11341 11342 11377
intro 11378
mp 11287 1250 11379
intro 11380
mp 11289 11333 11381
intro 11382
dne 11383
mp 11287 1250 11384
intro 11385
gen 11386
mp 423 11276 11387
intro 11388
dne 11389
intro 11390
mp 263 1250 1250
intro 11392
intro 11393
mp 426 1250 11394
intro 11395
dne 11396
mp 263 11391 11397
mp 11270 1250 11398
intro 11399
gen 11400
mp 429 1250 11401
intro 11402
dne 11403
intro 11404
gen 11405
mp 11215 11259 11406
gen 11407
mp 432 11203 11408
intro 11409
imp 97 419
spec 175 0 1250
spec 11411 1 11412
mp 97 11413 7227
gen 11414
mp 420 11410 11415
intro 11416
= 5 51
= 17 51
= 224 2773
imp 11420 89
all 11421
imp 11422 89
+ 2778 127
= 112 11424
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
imp 11423 11429
imp 11430 89
= 112 1
imp 2786 11432
imp 11431 11433
= 169 2735
imp 11435 89
all 11436
imp 11437 89
+ 2740 17
= 127 11439
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
imp 11438 11444
imp 11445 89
= 7 2735
imp 11447 89
all 11448
imp 11449 89
+ 2740 5
= 127 11451
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
imp 11450 11456
imp 11457 89
imp 11458 104
imp 11446 11459
all 11460
= 362 314
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
imp 312 11466
imp 11467 89
= 362 326
imp 11469 89
all 11470
imp 11471 89
imp 11472 89
imp 325 11473
imp 11474 89
imp 11475 104
imp 11468 11476
all 11477
all 11478
all 11479
spec 339 5 1250
spec 11480 1 11481
spec 337 0 11482
spec 11461 17 11483
spec 11434 51 11484
mp 398 11485 1250
mp 357 11486 1250
intro 11487
mp 398 1250 1250
intro 11489
intro 11490
mp 400 1250 11491
intro 11492
dne 11493
mp 398 11488 11494
intro 11495
mp 385 1250 1250
intro 11497
intro 11498
mp 400 1250 11499
intro 11500
dne 11501
mp 385 11496 11502
intro 11503
mp 401 1250 1250
intro 11505
intro 11506
mp 403 1250 11507
intro 11508
dne 11509
mp 401 11504 11510
intro 11511
mp 403 1250 3433
intro 11513
dne 11514
mp 357 11512 11515
intro 11516
mp 404 11517 1250
mp 11419 1250 11518
intro 11519
gen 11520
mp 406 1250 11521
intro 11522
dne 11523
mp 11418 1250 11524
intro 11525
gen 11526
mp 409 1250 11527
intro 11528
dne 11529
intro 11530
gen 11531
gen 11532
mp 414 11417 11533
intro 11534
+ 764 17
= 11536 225
imp 11537 89
all 11538
imp 11539 89
imp 11540 89
imp 312 11541
imp 11542 89
+ 5166 112
= 11544 362
imp 11545 89
all 11546
imp 11547 89
imp 11548 89
imp 4970 11549
imp 11550 89
= 7 4316
imp 11552 89
all 11553
imp 11554 89
+ 5166 5
= 11556 362
imp 11557 89
all 11558
imp 11559 89
imp 11560 89
imp 11555 11561
imp 11562 89
imp 11563 3108
imp 11551 11564
+ 5178 17
= 11566 449
imp 11567 89
all 11568
imp 11569 89
imp 11570 89
imp 4355 11571
imp 11572 89
= 7 4351
imp 11574 89
all 11575
imp 11576 89
+ 5178 5
= 11578 449
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
imp 11577 11583
imp 11584 89
imp 11585 104
imp 11573 11586
all 11587
= 252 501
imp 11589 89
all 11590
imp 11591 89
imp 11592 89
imp 250 11593
imp 11594 89
= 264 501
imp 11596 89
all 11597
imp 11598 89
imp 11599 89
imp 263 11600
imp 11601 89
imp 11602 104
imp 11595 11603
all 11604
all 11605
spec 276 127 1250
spec 11606 278 11607
spec 11588 5 11608
spec 11565 1 11609
+ 4321 5
= 362 11611
imp 11612 89
all 11613
imp 11614 89
imp 11615 89
imp 11555 11616
imp 11617 89
imp 11618 11563
+ 5200 5
= 11620 449
imp 11621 89
all 11622
imp 11623 89
imp 11624 89
imp 811 11625
imp 11626 89
imp 820 11627
all 11628
= 501 285
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
imp 283 11634
imp 11635 89
= 294 501
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
imp 283 11641
imp 11642 89
imp 11636 11643
all 11644
all 11645
spec 305 127 1250
spec 11646 112 11647
spec 11629 17 11648
spec 11619 5 11649
mp 321 11650 1250
mp 11543 11610 11651
spec 11619 1 11649
mp 333 11653 1250
mp 11113 11652 11654
intro 11655
intro 11656
gen 11657
gen 11658
gen 11659
gen 11660
gen 11661
mp 340 11535 11662
intro 11663
mp 291 1250 11163
intro 11665
dne 11666
mp 283 1250 11667
spec 11538 1 1250
= 11176 1
subst 11670 285 127 4907 11183
mp 295 11669 11671
intro 11672
mp 11540 1250 11673
intro 11674
gen 11675
mp 288 4897 11676
intro 11677
dne 11678
mp 298 11668 11679
intro 11680
intro 11681
gen 11682
gen 11683
gen 11684
gen 11685
mp 306 11664 11686
intro 11687
imp 236 89
all 11689
= 232 11317
= 5553 4024
= 127 112
imp 11692 11693
= 5770 13
= 225 5
imp 11695 11696
all 11697
spec 46 112 1250
spec 11698 17 11699
spec 11694 231 11700
+ 8814 127
= 11702 1
= 362 1
+ 8336 112
+ 8814 112
= 11705 11706
imp 632 3108
imp 121 11708
spec 214 5 1250
spec 11709 1 11710
= 386 226
imp 11712 89
all 11713
imp 11714 89
= 224 444
imp 11716 89
all 11717
imp 11718 89
+ 521 112
= 11720 362
+ 8336 127
= 11722 362
imp 11723 204
imp 11721 11724
imp 11719 11725
= 1606 2441
imp 11727 89
all 11728
imp 11729 89
+ 3840 127
= 11731 449
* 444 1
+ 11733 225
= 11734 449
imp 11735 204
imp 11732 11736
imp 11730 11737
all 11738
= 4033 2480
imp 11740 89
all 11741
imp 11742 89
+ 4034 225
= 11744 501
* 2441 1
+ 11746 17
= 11747 501
imp 11748 204
imp 11745 11749
imp 11743 11750
all 11751
all 11752
= 224 2560
imp 11754 89
all 11755
imp 11756 89
+ 10413 112
= 11758 939
* 2480 1
+ 11760 17
= 11761 939
imp 11762 204
imp 11759 11763
imp 11757 11764
all 11765
all 11766
all 11767
= 232 1363
= 235 1363
imp 11770 204
imp 11769 11771
imp 230 11772
all 11773
all 11774
all 11775
all 11776
spec 244 225 1250
spec 11777 127 11778
spec 11768 17 11779
spec 11753 112 11780
spec 11739 1 11781
spec 11726 5 11782
mp 11715 11783 1250
mp 236 11784 1250
mp 233 11785 1250
mp 108 11711 11786
= 1606 444
imp 11788 89
all 11789
imp 11790 89
= 11702 362
= 11705 362
imp 11793 632
imp 11792 11794
imp 11791 11795
= 4033 2441
imp 11797 89
all 11798
imp 11799 89
+ 3840 225
= 11801 449
+ 11733 127
= 11803 449
imp 11804 204
imp 11802 11805
imp 11800 11806
all 11807
= 3180 2480
imp 11809 89
all 11810
imp 11811 89
+ 4034 362
= 11813 501
imp 11814 11749
imp 11812 11815
all 11816
all 11817
spec 11768 112 11779
spec 11818 17 11819
spec 11808 5 11820
spec 11796 1 11821
mp 230 11822 1250
mp 233 11823 1250
mp 236 11824 1250
mp 204 11787 11825
subst 3145 5 1 11826 3147
subst 1251 1 5 11827 1417
refl 11317
law 11829
subst 11707 5 1 11828 11830
= 1 11720
refl 235
law 11833
subst 11832 235 225 1250 11834
subst 11704 235 11317 11831 11835
subst 11703 225 11317 11836 1250
mp 11691 11701 11837
mp 10503 1250 11838
intro 11839
gen 11840
mp 11690 1250 11841
intro 11842
dne 11843
mp 37 1250 11844
intro 11845
gen 11846
mp 255 1250 11847
intro 11848
dne 11849
intro 11850
mp 268 1250 1250
intro 11852
intro 11853
mp 270 1250 11854
intro 11855
dne 11856
mp 268 11851 11857
intro 11858
mp 270 1250 11394
intro 11860
dne 11861
mp 263 11859 11862
intro 11863
mp 271 11864 1250
intro 11865
mp 256 1250 1250
intro 11867
intro 11868
mp 258 1250 11869
intro 11870
dne 11871
mp 256 11866 11872
intro 11873
mp 250 1250 1250
intro 11875
intro 11876
mp 258 1250 11877
intro 11878
dne 11879
mp 250 11874 11880
intro 11881
mp 259 11882 1250
intro 11883
intro 11884
gen 11885
gen 11886
gen 11887
gen 11888
mp 277 11688 11889
intro 11890
s 11702
+ 11892 1
= 11893 11702
imp 11894 89
all 11895
imp 11896 89
spec 181 232 1250
+ 11720 1
= 11899 11702
imp 11900 89
all 11901
imp 11902 89
= 11893 11720
imp 11904 89
all 11905
imp 11906 89
+ 10991 225
s 11908
+ 11909 1
* 444 17
+ 11911 127
= 11910 11912
imp 11913 89
all 11914
imp 11915 89
+ 11912 1
= 11917 5
imp 11918 89
all 11919
imp 11920 89
= 11910 5
imp 11922 89
all 11923
imp 11924 89
imp 11921 11925
imp 11916 11926
* 2441 127
+ 11928 362
s 11929
+ 11930 1
= 11931 17
imp 11932 89
all 11933
imp 11934 89
= 11931 5
imp 11936 89
all 11937
imp 11938 89
imp 108 11939
imp 11935 11940
all 11941
s 232
spec 125 11943 1250
spec 11942 235 11944
spec 11927 232 11945
+ 8814 226
+ 11947 1
= 11948 11720
imp 11949 89
all 11950
imp 11951 89
= 11893 11947
imp 11953 89
all 11954
imp 11955 89
+ 10991 444
= 11910 11957
imp 11958 89
all 11959
imp 11960 89
+ 11957 1
= 11962 5
imp 11963 89
all 11964
imp 11965 89
imp 11966 11925
imp 11961 11967
spec 11942 11353 11944
spec 11968 235 11969
+ 8814 223
+ 11971 1
= 11972 11947
imp 11973 89
all 11974
imp 11975 89
= 11893 11971
imp 11977 89
all 11978
imp 11979 89
+ 10991 226
= 11910 11981
imp 11982 89
all 11983
imp 11984 89
+ 11981 1
= 11986 5
imp 11987 89
all 11988
imp 11989 89
imp 11990 11925
imp 11985 11991
+ 231 246
spec 11942 11993 11944
spec 11992 11353 11994
= 11943 11993
= 11892 1
imp 11997 11925
spec 110 11943 1250
spec 11998 11993 11999
= 1 11971
addS 231 112
law 12002
refl 11993
law 12004
subst 12001 11993 11943 12003 12005
mp 11996 12000 12006
mp 11980 11995 12007
+ 8814 1
= 12009 8814
imp 12010 89
all 12011
imp 12012 89
+ 10991 1
= 12014 10991
imp 12015 89
all 12016
imp 12017 89
+ 10991 5
= 11986 12019
imp 12020 89
all 12021
imp 12022 89
imp 1614 12023
imp 12018 12024
+ 11928 1
= 12026 11928
imp 12027 89
all 12028
imp 12029 89
+ 11928 17
+ 12031 1
+ 11928 5
= 12032 12033
imp 12034 89
all 12035
imp 12036 89
imp 108 12037
imp 12030 12038
all 12039
+ 3294 1
= 12041 112
imp 12042 89
all 12043
imp 12044 89
+ 3294 17
+ 12046 1
= 12047 135
imp 12048 89
all 12049
imp 12050 89
imp 108 12051
imp 12045 12052
all 12053
all 12054
spec 144 231 1250
spec 12055 231 12056
spec 12040 246 12057
spec 12025 223 12058
spec 92 231 1250
mp 12013 12059 12060
mp 230 12061 1250
mp 11976 12008 12062
mp 11956 11970 12063
+ 521 1
= 12065 11720
imp 12066 89
all 12067
imp 12068 89
= 11948 521
imp 12070 89
all 12071
imp 12072 89
= 11962 11911
imp 12074 89
all 12075
imp 12076 89
+ 11911 1
= 12078 5
imp 12079 89
all 12080
imp 12081 89
imp 12082 11966
imp 12077 12083
+ 11928 2441
+ 12085 1
= 12086 17
imp 12087 89
all 12088
imp 12089 89
= 12086 5
imp 12091 89
all 12092
imp 12093 89
imp 108 12094
imp 12090 12095
all 12096
spec 125 11353 1250
spec 12097 234 12098
spec 12084 235 12099
* 226 168
+ 12101 1
= 12102 521
imp 12103 89
all 12104
imp 12105 89
= 11948 12101
imp 12107 89
all 12108
imp 12109 89
* 444 246
= 11962 12111
imp 12112 89
all 12113
imp 12114 89
+ 12111 1
= 12116 5
imp 12117 89
all 12118
imp 12119 89
imp 12120 11966
imp 12115 12121
spec 12097 11349 12098
spec 12122 234 12123
= 11353 11349
= 11947 1
imp 12126 11966
spec 110 11353 1250
spec 12127 11349 12128
= 1 12101
mulS 223 5
law 12131
refl 11349
law 12133
subst 12130 11349 11353 12132 12134
mp 12125 12129 12135
mp 12110 12124 12136
= 12116 3840
imp 12138 89
all 12139
imp 12140 89
imp 2406 12141
imp 10990 12142
= 3180 2441
imp 12144 89
all 12145
imp 12146 89
* 2441 17
+ 12148 1
= 12149 4034
imp 12150 89
all 12151
imp 12152 89
imp 108 12153
imp 12147 12154
all 12155
= 3193 112
imp 12157 89
all 12158
imp 12159 89
* 2480 17
+ 12161 1
= 12162 148
imp 12163 89
all 12164
imp 12165 89
imp 108 12166
imp 12160 12167
all 12168
all 12169
spec 157 223 1250
spec 12170 223 12171
spec 12156 6 12172
spec 12143 1 12173
mp 10986 12174 11024
mp 186 12175 1250
mp 12106 12137 12176
mp 12073 12100 12177
= 235 235
spec 12067 17 1250
mp 12179 12180 11834
intro 12181
mp 12069 12178 12182
mp 11952 12064 12183
mp 11907 11946 12184
= 235 232
= 11720 1
imp 12187 11921
spec 110 235 1250
spec 12188 232 12189
= 1 11702
refl 232
law 12192
subst 12191 232 225 1250 12193
subst 12187 225 232 12194 1250
mp 12186 12190 12195
mp 11903 12185 12196
mp 11897 11898 12197
intro 12198
mp 186 12199 2095
intro 12200
dne 12201
intro 12202
intro 12203
intro 12204
gen 12205
gen 12206
gen 12207
gen 12208
gen 12209
gen 12210
mp 245 11891 12211
intro 12212
imp 1251 89
spec 209 5 7458
imp 640 632
spec 206 5 1250
spec 12216 1 12217
mp 200 12218 1250
mp 204 12215 12219
spec 9898 1 9899
subst 1251 1 5 1250 1417
mp 104 12221 12222
mp 108 1250 12223
intro 12224
mp 12214 12220 12225
intro 12226
gen 12227
gen 12228
mp 222 12213 12229
intro 12230
spec 2415 1 2416
spec 7221 5 12232
spec 3111 1 3112
mp 108 12234 1250
mp 187 12235 1250
mp 186 12233 12236
mp 204 12237 1250
mp 2393 2394 12238
intro 12239
dne 12240
intro 12241
intro 12242
gen 12243
gen 12244
mp 215 12231 12245
intro 12246
mp 192 9632 1250
spec 1680 1 1250
+ 223 5
= 12250 1
= 1 133
refl 135
law 12253
subst 12252 135 17 1250 12254
subst 5419 17 135 12255 5426
= 12250 128
+ 51 4024
+ 112 193
+ 127 6
= 1 12260
= 12260 1
+ 112 415
+ 127 1894
= 12264 1
+ 51 113
+ 51 3827
= 12267 415
spec 5995 1 5996
refl 12266
law 12270
subst 12268 113 4024 12269 12271
+ 127 415
+ 51 128
= 12273 12274
spec 6007 51 6008
spec 12275 1 12276
subst 12265 12266 12258 12272 12277
= 12260 128
refl 12259
law 12280
subst 12279 193 415 2003 12281
subst 12262 12263 12258 12278 12282
subst 12261 12259 12258 12283 12281
+ 6392 1
+ 5743 5
= 12286 1
+ 5743 1
= 12288 12274
spec 1901 112 1902
spec 12289 1 12290
subst 12287 12266 12258 12272 12291
= 12250 13
refl 386
law 12294
subst 12293 246 6392 6617 12295
subst 12251 12285 12258 12292 12296
subst 12251 12258 12259 12284 12297
subst 12257 193 5 8962 12298
subst 12251 135 17 12256 12299
mp 7216 12249 12300
intro 12301
mp 1682 1250 12302
intro 12303
gen 12304
mp 196 12248 12305
intro 12306
dne 12307
mp 7219 1250 12308
intro 12309
= 112 113
= 1 6603
refl 8186
law 12313
subst 12312 8186 17 8579 12314
subst 12311 0 1 9639 12315
subst 11432 25 5 1250 12316
mp 37 1250 12317
intro 12318
dne 12319
mp 7219 1250 12320
intro 12321
mp 192 12310 12322
intro 12323
dne 12324
mp 7219 1250 12325
intro 12326
gen 12327
mp 107 1250 12328
intro 12329
dne 12330
intro 12331
intro 12332
gen 12333
gen 12334
mp 211 12247 12335
intro 12336
= 8 168
imp 12338 89
all 12339
imp 12340 89
imp 1140 12341
all 12342
imp 206 12343
all 12344
imp 97 89
imp 12346 9663
all 12347
ind 206
mp 97 1250 7227
intro 12350
dne 12351
intro 12352
gen 12353
mp 12348 12349 12354
= 25 246
imp 12356 89
all 12357
imp 12358 89
spec 175 1 1250
spec 174 17 12360
imp 9725 677
spec 12362 1 1250
= 224 6
imp 12364 89
all 12365
imp 12366 89
imp 853 12367
spec 175 17 1250
spec 12368 1 12369
mp 121 12370 1250
subst 1603 193 5 8962 12371
mp 7219 1250 12372
intro 12373
mp 640 12363 12374
mp 632 12361 12375
subst 9721 193 5 8962 12376
mp 12359 1250 12377
intro 12378
gen 12379
mp 196 12248 12380
intro 12381
dne 12382
mp 12341 1250 12383
intro 12384
spec 97 6 1250
subst 1817 0 1 9639 12386
mp 12341 1250 12387
intro 12388
mp 192 12385 12389
intro 12390
dne 12391
intro 12392
gen 12393
intro 12394
gen 12395
mp 12345 12355 12396
mp 207 12337 12397
intro 12398
= 193 0
imp 12400 89
= 6 193
imp 12402 89
all 12403
imp 12404 89
imp 12401 12405
imp 198 12406
all 12407
= 0 0
imp 12409 89
= 0 193
imp 12411 89
all 12412
imp 12413 89
imp 12410 12414
ind 198
refl 0
law 12417
mp 12409 1250 12418
intro 12419
dne 12420
intro 12421
mp 12415 12416 12422
= 193 193
spec 12403 1 1250
refl 193
law 12426
mp 12424 12425 12427
intro 12428
intro 12429
intro 12430
gen 12431
mp 12408 12423 12432
mp 199 12399 12433
intro 12434
mp 186 12233 1250
spec 110 1 1250
spec 109 5 12437
subst 3145 5 1 1250 3147
mp 1251 12438 12439
mp 204 12436 12440
mp 2393 2394 12441
intro 12442
intro 12443
gen 12444
gen 12445
mp 190 12435 12446
intro 12447
nz 1
law 12449
+ 5 193
= 12451 1989
+ 1 6
= 12453 1987
= 6 0
imp 12454 12455
+ 1 168
= 12457 13
= 168 5
imp 12458 12459
all 12460
spec 46 193 1250
spec 12461 0 12462
spec 12456 5 12463
+ 17 6
= 12465 1
= 1 8186
refl 1989
law 12468
subst 12467 1989 5 8190 12469
subst 8165 5 1989 12470 1250
+ 17 1894
= 12472 1
+ 17 415
= 12474 8175
spec 5848 51 5849
spec 12475 1 12476
subst 12473 1899 8162 8173 12477
= 12465 25
refl 12451
law 12480
subst 12479 193 415 2003 12481
subst 12466 7075 8162 12478 12482
subst 12466 8162 7 8205 12483
subst 12466 7 1989 12471 12484
mp 12452 12464 12485
mp 12400 12450 12486
mp 89 1250 12487
intro 12488
gen 12489
mp 179 1250 12490
intro 12491
dne 12492
intro 12493
gen 12494
mp 182 12448 12495
intro 12496
spec 10009 1 1250
+ 246 5
= 12499 193
= 1 135
refl 25
law 12502
subst 12501 25 5 1250 12503
subst 3145 5 25 12504 3147
= 12499 1
+ 51 42
s 25
s 135
= 1 12509
= 12509 1
+ 42 51
+ 5 112
+ 12513 51
= 12514 1
+ 1 8166
spec 7076 17 7078
+ 1 8183
+ 5 6599
= 12519 8
refl 12518
law 12521
subst 12520 8183 8166 8574 12522
+ 12513 1
= 12524 5846
spec 22 17 5549
spec 12525 51 12526
subst 12515 12518 12516 12523 12527
subst 12515 12516 12507 12517 12528
s 42
= 1 12514
+ 42 0
s 12532
+ 12513 0
s 12534
= 12535 193
add0 42
law 12537
refl 12533
law 12539
subst 12536 12532 42 12538 12540
addS 42 0
law 12542
subst 12515 12533 12530 12541 12543
refl 12512
law 12545
subst 12531 12512 12530 12544 12546
= 12509 193
spec 4025 1 4026
refl 12508
law 12550
subst 12548 25 42 12549 12551
subst 12511 12530 12512 12547 12552
subst 12511 12512 12507 12529 12553
subst 12510 12508 12507 12554 12551
+ 6392 5
= 12556 1
+ 51 135
= 12558 415
refl 8175
law 12560
subst 12559 25 42 12549 12561
= 12285 12266
spec 1901 17 1902
spec 12563 1 12564
subst 12557 8175 12507 12562 12565
= 12499 13
refl 169
law 12568
subst 12567 168 8166 8589 12569
subst 12506 8174 12507 12566 12570
subst 12506 12507 12508 12555 12571
subst 12500 25 5 12505 12572
mp 170 12498 12573
intro 12574
mp 10011 1250 12575
intro 12576
gen 12577
mp 107 1250 12578
intro 12579
dne 12580
intro 12581
gen 12582
gen 12583
mp 176 12497 12584
intro 12585
spec 130 1 1250
+ 113 5
= 12588 18
= 6317 113
= 3827 112
imp 12590 12591
= 3695 8
= 3694 5
imp 12593 12594
all 12595
spec 40 113 1250
spec 12596 17 12597
spec 12592 5 12598
+ 3827 17
= 12600 1
+ 1 12513
+ 133 5
= 1 12603
= 12603 1
+ 17 127
+ 12606 5
= 12607 1
+ 5 4024
spec 32 112 5864
+ 17 3827
= 12611 25
refl 5846
law 12613
subst 12612 113 4024 12269 12614
+ 12606 1
+ 17 128
= 12616 12617
spec 5506 112 5507
spec 12618 1 12619
subst 12608 5846 12609 12615 12620
subst 12608 12609 12602 12610 12621
= 12603 13
spec 5995 5 5996
refl 159
law 12625
subst 12623 135 12513 12624 12626
subst 12605 12524 12602 12622 12627
subst 12604 159 12602 12628 12626
+ 4024 5
+ 5 127
+ 12631 17
= 12632 1
+ 1 135
+ 5 133
= 12635 8
refl 12634
law 12637
subst 12636 135 12513 12624 12638
+ 12631 1
= 12640 6016
spec 22 112 5549
spec 12641 5 12642
subst 12633 12634 12602 12639 12643
= 12600 42
refl 12588
law 12646
subst 12645 113 4024 12269 12647
subst 12601 12630 12602 12644 12648
subst 12601 12602 159 12629 12649
subst 12601 159 18 1250 12650
mp 12589 12599 12651
mp 114 12587 12652
intro 12653
mp 132 1250 12654
intro 12655
gen 12656
mp 162 1250 12657
intro 12658
dne 12659
intro 12660
gen 12661
gen 12662
gen 12663
mp 167 12586 12664
intro 12665
* 225 112
+ 12667 1
= 12668 146
imp 12669 89
all 12670
imp 12671 89
* 362 127
+ 12673 1
= 12674 12667
imp 12675 89
all 12676
imp 12677 89
+ 2296 6102
+ 12667 12679
= 12680 146
spec 12676 12679 1250
+ 2578 64
+ 12673 12683
= 12684 548
= 1 5388
refl 769
law 12687
subst 12686 769 127 1250 12688
subst 4904 127 769 12689 4906
* 5388 5
+ 2578 12691
+ 12673 12692
* 5388 1
= 12693 12694
= 1 3827
refl 113
law 12697
subst 12696 113 17 1250 12698
subst 5419 17 113 12699 5426
= 12693 1
+ 2296 989
+ 5432 12702
+ 64 12703
* 769 113
* 5388 3827
= 1 12706
= 12706 1
+ 5 225
* 12709 4024
+ 17 362
* 12711 12631
= 12712 1
+ 64 2296
+ 5432 989
+ 12714 12715
+ 6252 2578
+ 363 2449
+ 12717 12718
= 12719 1
+ 2296 12715
+ 64 12721
+ 2578 12718
+ 6252 12723
= 12724 6268
+ 2578 5476
+ 363 7612
= 12726 12727
spec 8633 5432 8634
spec 12728 989 12729
refl 12722
law 12731
subst 12725 12721 12703 12730 12732
+ 12717 1
+ 6252 7612
= 12734 12735
spec 6383 2296 6384
spec 12736 12715 12737
subst 12720 12722 12704 12733 12738
* 5 4024
* 225 4024
+ 12740 12741
* 17 12631
* 362 12631
+ 12743 12744
= 12745 1
+ 12714 12741
+ 12717 12744
= 12748 12734
= 12744 1
+ 5759 12667
+ 6075 12673
= 12752 1
+ 5432 12667
+ 363 12673
= 12755 5476
spec 6082 112 6083
refl 12754
law 12758
subst 12756 12667 989 12757 12759
+ 1 12673
= 12752 12761
refl 12751
law 12763
subst 12762 5759 5432 6084 12764
subst 12753 12754 12715 12760 12765
* 362 8
+ 6075 6081
= 12767 12768
* 449 8
* 449 5
+ 12771 8777
= 12770 12772
all 12773
spec 74 225 1250
spec 12774 1 12775
spec 12769 112 12776
subst 12750 12751 12715 12766 12777
refl 12747
law 12779
subst 12749 12741 12715 12778 12780
+ 1 12744
= 12745 12782
= 12743 1
+ 59 2296
+ 69 2578
= 12786 8453
refl 12785
law 12788
subst 12787 59 64 7668 12789
spec 5617 1 5618
spec 72 112 12791
subst 12784 12785 12714 12790 12792
refl 12742
law 12794
subst 12783 12740 12714 12793 12795
subst 12746 12747 12716 12781 12796
* 12711 1
+ 70 6081
= 12798 12799
* 135 1
+ 606 59
= 12801 12802
all 12803
spec 80 5 1250
spec 12804 225 12805
spec 12800 4024 12806
subst 12713 12742 12716 12797 12807
subst 12713 12716 12704 12739 12808
* 12709 113
* 12711 3827
= 12811 12798
refl 12810
law 12813
subst 12812 113 4024 12269 12814
* 1 3827
= 12706 12816
spec 5705 5 5706
refl 12705
law 12819
subst 12817 769 12709 12818 12820
subst 12708 12810 12710 12815 12821
subst 12708 12710 12704 12809 12822
subst 12707 12705 12704 12823 12820
+ 5432 2296
+ 64 12825
+ 989 12826
+ 363 2578
+ 6252 12828
+ 2449 12829
= 12830 1
+ 989 12825
+ 64 12832
+ 2449 12828
+ 6252 12834
= 12835 6268
= 12834 1
+ 989 2296
+ 5432 12838
+ 2449 2578
+ 363 12840
= 12841 5476
+ 2449 1
+ 1 2449
= 12843 12844
spec 15 989 1250
spec 12845 2296 12846
refl 12839
law 12848
subst 12842 12838 12702 12847 12849
+ 2449 5476
+ 363 12843
= 12851 12852
+ 2488 8
+ 2488 1
+ 5 12855
= 12854 12856
all 12857
spec 34 989 1250
spec 12858 5432 12859
spec 12853 2296 12860
subst 12837 12839 12703 12850 12861
refl 12833
law 12863
subst 12836 12832 12703 12862 12864
+ 2449 6268
+ 6252 12843
= 12866 12867
spec 12858 64 12859
spec 12868 12825 12869
subst 12831 12833 12704 12865 12870
* 769 1
+ 2296 12872
+ 989 12873
+ 2449 12692
= 12875 12843
= 12692 1
+ 64 5432
+ 2296 12878
+ 6252 363
+ 2578 12880
= 12881 1
+ 2296 5432
+ 64 12883
+ 2578 363
+ 6252 12885
= 12886 6268
spec 8454 5432 8455
refl 12884
law 12889
subst 12887 12883 12825 12888 12890
+ 2578 6268
= 12892 12735
spec 8633 64 8634
spec 12893 5432 12894
subst 12882 12884 12826 12891 12895
= 12692 7612
= 12691 1
* 12709 1
* 12711 5
= 12900 1
+ 59 5759
+ 69 6075
= 12903 1
+ 64 5759
+ 6252 6075
= 12906 6268
refl 12905
law 12908
subst 12907 5759 5432 6084 12909
= 12903 6088
refl 12902
law 12912
subst 12911 59 64 7668 12913
subst 12904 12905 12878 12910 12914
spec 12800 1 12806
subst 12901 12902 12878 12915 12916
= 12691 64
refl 12872
law 12919
subst 12918 769 12709 12818 12920
subst 12898 12899 12878 12917 12921
refl 12873
law 12923
subst 12897 12872 12878 12922 12924
subst 12877 12879 12826 12896 12925
refl 12874
law 12927
subst 12876 12873 12826 12926 12928
+ 1 12692
= 12693 12930
+ 12667 12873
refl 12932
law 12933
subst 12931 12667 989 12757 12934
subst 12701 12874 12827 12929 12935
subst 12701 12827 12704 12871 12936
subst 12701 12704 12705 12824 12937
subst 12695 113 17 12700 12938
subst 12685 769 127 12690 12939
mp 12681 12682 12940
intro 12941
mp 12678 1250 12942
intro 12943
gen 12944
mp 116 1250 12945
intro 12946
dne 12947
mp 12672 1250 12948
intro 12949
gen 12950
mp 131 1250 12951
intro 12952
dne 12953
intro 12954
intro 12955
gen 12956
gen 12957
gen 12958
gen 12959
mp 158 12666 12960
intro 12961
+ 225 112
+ 12963 1
= 12964 133
imp 12965 89
all 12966
imp 12967 89
+ 362 127
+ 12969 1
= 12970 12963
imp 12971 89
all 12972
imp 12973 89
+ 12963 8
= 12975 133
spec 12972 8 1250
+ 12969 18
= 12978 4024
+ 5388 1
= 12978 12980
= 12978 1
+ 112 225
+ 5 12983
+ 1 12984
+ 769 113
+ 5388 3827
= 1 12987
= 12987 1
+ 12709 4024
+ 12711 12631
= 12991 1
+ 1 12983
+ 5 12993
spec 32 12983 5864
+ 225 4024
+ 5 12996
+ 362 12631
+ 17 12998
= 12999 25
= 12998 1
+ 1 12963
+ 5 12969
= 13003 8
spec 5705 112 5706
refl 13002
law 13006
subst 13004 12963 12983 13005 13007
+ 362 8
+ 5 1479
= 13009 13010
+ 449 8
+ 5 1493
= 13012 13013
all 13014
spec 34 225 1250
spec 13015 1 13016
spec 13011 112 13017
subst 13001 13002 12993 13008 13018
refl 12997
law 13020
subst 13000 12996 12993 13019 13021
+ 12711 1
+ 17 1479
= 13023 13024
spec 5506 225 5507
spec 13025 4024 13026
subst 12992 12997 12994 13022 13027
subst 12992 12994 12985 12995 13028
+ 12709 113
+ 12711 3827
= 13031 13023
refl 13030
law 13033
subst 13032 113 4024 12269 13034
+ 1 3827
= 12987 13036
refl 12986
law 13038
subst 13037 769 12709 12818 13039
subst 12989 13030 12990 13035 13040
subst 12989 12990 12985 13029 13041
subst 12988 12986 12985 13042 13039
+ 12983 13
+ 127 362
+ 13045 5559
= 13046 1
+ 1 12709
+ 112 13048
+ 5 12711
+ 127 13050
= 13051 1
+ 112 12709
+ 1 13053
+ 127 12711
+ 5 13055
= 13056 8
+ 127 25
= 13058 12617
spec 6007 5 6008
spec 13059 225 13060
refl 13054
law 13062
subst 13057 13053 12984 13061 13063
spec 6017 12709 6018
subst 13052 13054 12985 13064 13065
+ 225 13
+ 112 13067
+ 362 5559
+ 127 13069
= 13070 128
= 13069 1
+ 1 769
+ 5 5388
= 13074 8
refl 13073
law 13076
subst 13075 769 12709 12818 13077
spec 13011 5 13017
subst 13072 13073 13048 13078 13079
refl 13068
law 13081
subst 13071 13067 13048 13080 13082
+ 13045 1
+ 127 1479
= 13084 13085
+ 769 1
= 13087 6004
all 13088
spec 23 112 1250
spec 13089 225 13090
spec 13086 13 13091
subst 13047 13068 13049 13083 13092
subst 13047 13049 12985 13066 13093
+ 12983 8
+ 13045 18
= 13096 13084
refl 13095
law 13098
subst 13097 8 13 5806 13099
+ 1 18
= 12978 13101
refl 12975
law 13103
subst 13102 12963 12983 13005 13104
subst 12982 13095 13044 13100 13105
subst 12982 13044 12985 13094 13106
subst 12982 12985 12986 13043 13107
subst 12981 113 17 12700 13108
subst 12979 769 127 12690 13109
mp 12976 12977 13110
intro 13111
mp 12974 1250 13112
intro 13113
gen 13114
mp 116 1250 13115
intro 13116
dne 13117
mp 12968 1250 13118
intro 13119
gen 13120
mp 131 1250 13121
intro 13122
dne 13123
intro 13124
intro 13125
gen 13126
gen 13127
gen 13128
gen 13129
mp 145 12962 13130
intro 13131
= 6015 17
spec 9921 8 1250
+ 225 18
= 13135 1
= 13135 13
= 1 3694
subst 13138 3827 112 1250 3834
refl 112
law 13140
subst 7414 112 3827 13139 13141
+ 1 12631
+ 3694 5
= 1 13144
= 13144 1
+ 4021 5
= 13147 1
+ 5 5553
spec 32 127 5864
+ 17 769
= 13151 25
spec 5771 1 5772
refl 6016
law 13154
subst 13152 128 5553 13153 13155
+ 4021 1
+ 17 1464
= 13157 13158
spec 5506 127 5507
spec 13159 1 13160
subst 13148 6016 13149 13156 13161
subst 13148 13149 13143 13150 13162
= 13144 13
spec 5771 5 5772
refl 6317
law 13166
subst 13164 3827 12631 13165 13167
subst 13146 12640 13143 13163 13168
subst 13145 6317 13143 13169 13167
+ 127 13
+ 225 5559
= 13172 1
+ 5 3694
= 13174 8
refl 13036
law 13176
subst 13175 3827 12631 13165 13177
all 13011
spec 34 127 1250
spec 13179 1 13180
spec 6006 5 13181
subst 13173 13036 13143 13178 13182
= 13135 1464
refl 6015
law 13185
subst 13184 8 13 5806 13186
subst 13136 13171 13143 13183 13187
subst 13136 13143 6317 13170 13188
subst 13137 3827 112 13142 13189
subst 13136 113 17 12700 13190
mp 13133 13134 13191
intro 13192
mp 9923 1250 13193
intro 13194
gen 13195
mp 116 1250 13196
intro 13197
dne 13198
mp 5052 1250 13199
intro 13200
gen 13201
mp 116 1250 13202
intro 13203
dne 13204
intro 13205
intro 13206
gen 13207
gen 13208
gen 13209
mp 126 13132 13210
intro 13211
= 1989 1
spec 106 0 1250
= 8186 1
subst 13215 5 1 1250 8190
mp 13213 13214 13216
intro 13217
intro 13218
gen 13219
gen 13220
mp 111 13212 13221
intro 13222
= 1981 193
spec 100 51 1250
= 1 6
subst 13226 193 415 2003 12427
subst 1986 415 193 13227 1983
mp 13224 13225 13228
intro 13229
gen 13230
mp 103 13223 13231
intro 13232
spec 95 1 1250
spec 3 1 1250
mp 3 13234 13235
intro 13236
gen 13237
mp 98 13233 13238
intro 13239
= 1987 1
spec 90 0 1250
mp 13241 13242 1993
intro 13243
gen 13244
mp 93 13240 13245
intro 13246
* 69 193
* 5 193
* 17 13249
= 13248 13250
imp 84 13251
all 13252
* 59 0
* 1 0
* 5 13255
= 13254 13256
ind 84
* 69 0
= 13259 1
* 5 0
* 17 0
= 13262 70
= 1 13261
mul0 1
law 13265
refl 13255
law 13267
subst 13264 13255 0 13266 13268
refl 13261
law 13270
subst 13263 0 13255 13269 13271
= 1 13262
mul0 5
law 13274
subst 13273 13261 0 13275 13271
subst 9633 13261 13256 13272 13276
mul0 59
law 13278
subst 13260 0 13256 13277 13279
mp 13257 13258 13280
* 662 6
= 13282 1
+ 82 69
* 662 5
+ 13285 662
= 13286 1
+ 83 69
+ 8885 662
= 13289 1
+ 59 5
* 17 13291
+ 69 17
* 112 13293
= 13294 606
* 17 6
= 1 13296
mulS 5 1
law 13298
refl 13249
law 13300
subst 13297 13249 13291 13299 13301
refl 13292
law 13303
subst 13295 13291 13249 13302 13304
= 1 13294
+ 69 1
* 112 13307
+ 8885 606
= 13308 13309
spec 6450 59 6451
spec 13310 5 13311
subst 13306 13292 13288 13312 13304
subst 13290 13292 13250 13305 13313
= 13286 7967
refl 13284
law 13316
subst 13315 82 83 1250 13317
subst 13287 13288 13250 13314 13318
mulS 69 1
law 13320
subst 13283 13284 13250 13319 13321
intro 13322
gen 13323
mp 13253 13281 13324
gen 13325
gen 13326
mp 87 13247 13327
intro 13328
+ 112 17
* 13330 5
= 13331 1
* 1 18
* 5 13330
= 13334 1
+ 7580 64
+ 2296 6252
= 13337 1
+ 70 64
+ 148 6252
+ 148 1
= 13340 13341
spec 66 1 1250
spec 65 5 13343
refl 13339
law 13345
subst 13342 64 59 13344 13346
+ 1 6252
= 13337 13348
spec 65 17 13343
refl 13336
law 13351
subst 13349 7580 70 13350 13352
subst 13338 13339 77 13347 13353
* 5 113
+ 2296 59
= 13355 13356
spec 73 17 1928
spec 13357 5 13358
subst 13335 13336 77 13354 13359
* 13330 1
* 1 13330
= 13361 13362
spec 66 18 1250
spec 13363 1 13364
subst 13332 13333 77 13360 13365
gen 13366
gen 13367
gen 13368
mp 81 13329 13369
intro 13370
* 17 12451
* 17 193
+ 69 13373
= 13372 13374
imp 72 13375
all 13376
* 5 1987
+ 59 13261
= 13378 13379
ind 72
* 17 1989
= 13382 1
= 69 1
+ 59 0
+ 69 0
= 13386 13307
refl 13385
law 13388
subst 13387 0 13261 13276 13389
= 1 13386
add0 59
law 13392
subst 13391 13385 59 13393 13389
subst 13384 13385 13379 13390 13394
= 13382 70
refl 13378
law 13397
subst 13396 1987 1 1993 13398
subst 13383 59 13379 13395 13399
mp 13380 13381 13400
* 112 12465
= 13402 1
* 17 9
s 18
* 112 13405
= 13406 1
+ 68 17
* 112 18
+ 13409 112
= 13410 1
+ 71 17
+ 662 148
+ 13413 112
= 13414 1
+ 70 17
+ 69 13416
+ 148 112
+ 662 13418
+ 662 1
= 13419 13420
* 112 6
= 1 13422
mulS 17 1
law 13424
refl 13373
law 13426
subst 13423 13373 13416 13425 13427
refl 13417
law 13429
subst 13421 13416 13373 13428 13430
+ 13413 1
+ 662 13341
= 13432 13433
+ 6225 5
+ 13435 1
+ 6225 8
= 13436 13437
all 13438
spec 23 69 1250
spec 13439 70 13440
spec 13434 17 13441
subst 13415 13417 13374 13431 13442
= 13410 4024
refl 13408
law 13445
subst 13444 68 71 1250 13446
subst 13411 13412 13374 13443 13447
mulS 17 8
law 13449
subst 13407 13408 13374 13448 13450
= 13402 606
addS 5 1
law 13453
refl 13372
law 13455
subst 13452 12451 9 13454 13456
subst 13403 13404 13374 13451 13457
intro 13458
gen 13459
mp 13377 13401 13460
gen 13461
gen 13462
mp 75 13371 13463
intro 13464
= 13249 11100
imp 65 13466
all 13467
= 13255 48
ind 65
= 13261 1
* 0 5
= 1 13472
spec 49 1 1250
refl 48
law 13475
subst 13473 48 0 13474 13476
subst 13471 0 48 13477 13266
mp 13469 13470 13478
= 13296 1
= 13293 1
+ 64 5
* 6 17
= 1 13483
spec 62 1 1250
spec 61 5 13485
refl 11100
law 13487
subst 13484 11100 13482 13486 13488
= 13293 42
refl 13291
law 13491
subst 13490 59 64 1250 13492
subst 13481 13482 11100 13489 13493
subst 13480 13291 11100 13494 13299
intro 13495
gen 13496
mp 13468 13479 13497
gen 13498
mp 67 13465 13499
intro 13500
* 6 193
+ 13249 193
= 13502 13503
imp 61 13504
all 13505
+ 13255 0
= 11241 13507
ind 61
= 11245 1
+ 13261 0
= 1 13511
add0 13255
law 13513
refl 13507
law 13515
subst 13512 13507 13255 13514 13516
subst 9633 13255 13507 13517 13269
subst 13510 0 13507 13518 11249
mp 13508 13509 13519
* 168 6
= 13521 1
+ 8419 168
= 13523 1
+ 60 6
+ 69 5
+ 13526 168
= 13527 1
+ 60 5
s 13529
+ 13526 17
s 13531
= 13532 1
+ 13291 1
s 13534
+ 13293 5
s 13536
= 13537 1
+ 13291 193
+ 13293 6
= 13540 12453
refl 13539
law 13542
subst 13541 13291 13249 13302 13543
= 1 13540
addS 13291 1
law 13546
subst 13545 13539 13535 13547 13543
subst 13538 13539 13503 13544 13548
= 13532 193
+ 13526 1
+ 13307 5
= 13551 13552
+ 752 1
+ 13420 5
= 13554 13555
all 13556
spec 29 59 1250
spec 13557 1 13558
spec 13553 5 13559
refl 13530
law 13561
subst 13550 13529 13534 13560 13562
subst 13533 13535 13503 13549 13563
addS 60 5
law 13565
subst 13528 13530 13503 13564 13566
= 13523 12457
subst 13568 58 60 1250 11365
subst 13524 13525 13503 13567 13569
mulS 6 1
law 13571
subst 13522 11363 13503 13570 13572
intro 13573
gen 13574
mp 13506 13520 13575
gen 13576
mp 63 13501 13577
intro 13578
* 51 193
= 13580 193
imp 56 13581
all 13582
* 51 0
= 13584 0
ind 56
mul0 51
law 13587
mp 13585 13586 13588
* 51 6
= 13590 1
+ 55 51
+ 343 51
= 13593 1
+ 55 0
s 13595
+ 343 0
s 13597
= 13598 1
s 55
= 344 193
refl 13600
law 13602
subst 13601 55 1 1250 13603
= 13598 193
add0 55
law 13606
refl 13596
law 13608
subst 13605 13595 55 13607 13609
subst 13599 13600 193 13604 13610
addS 55 0
law 13612
subst 13594 13596 193 13611 13613
mulS 51 1
law 13615
subst 13591 13592 193 13614 13616
intro 13617
gen 13618
mp 13583 13589 13619
mp 57 13579 13620
intro 13621
= 1917 1
+ 13255 1
+ 13261 5
= 13625 1
= 13625 13
refl 13624
law 13628
subst 13627 13255 0 13266 13629
subst 13626 2 1 13235 13630
mulS 1 0
law 13632
subst 13623 13624 1 13631 13633
gen 13634
mp 54 13622 13635
intro 13636
* 0 193
= 13638 0
imp 49 13639
all 13640
= 1126 0
ind 49
mp 13642 13643 2113
* 0 6
= 13645 1
+ 48 0
+ 13472 0
= 13648 1
add0 48
law 13650
subst 13649 48 0 1250 13651
mulS 0 1
law 13653
subst 13646 13647 0 13652 13654
intro 13655
gen 13656
mp 13641 13644 13657
mp 50 13637 13658
intro 13659
= 113 25
imp 13661 10503
= 128 8
= 127 5
imp 13663 13664
all 13665
spec 40 17 1250
spec 13666 5 13667
spec 13662 1 13668
= 135 1
= 12513 1
spec 14 5 1982
subst 13671 13 8 13672 1250
subst 13670 42 8 13673 12549
mp 36 13669 13674
intro 13675
gen 13676
gen 13677
gen 13678
mp 47 13660 13679
intro 13680
+ 17 193
= 13682 12451
imp 13683 37
imp 38 13684
all 13685
= 1989 1987
imp 13687 104
ind 38
subst 13215 1987 1 1993 1250
subst 3108 1989 1 13690 12470
intro 13691
mp 13688 13689 13692
= 12508 9
inj 25 8
law 13695
+ 112 6
= 13697 1
subst 13698 12451 9 13454 1250
= 1 13697
addS 17 1
law 13701
refl 13682
law 13703
subst 13700 13682 12508 13702 13704
subst 12511 13682 9 13699 13705
mp 13694 13696 13706
mp 36 1250 13707
intro 13708
intro 13709
gen 13710
mp 13686 13693 13711
gen 13712
gen 13713
mp 41 13681 13714
intro 13715
+ 112 18
= 13717 1
+ 13330 5
= 13719 1
+ 5559 1
+ 17 112
+ 13722 1
= 13723 6295
spec 5506 17 5507
spec 13724 1 13725
= 13719 13
spec 4025 5 4026
refl 19
law 13729
subst 13727 18 5559 13728 13730
subst 13720 13721 31 13726 13731
= 1 13719
+ 13330 1
= 13734 6294
spec 6319 5 6320
spec 13735 1 13736
subst 13733 19 20 13737 13730
subst 13718 19 31 13732 13738
gen 13739
gen 13740
gen 13741
mp 35 13716 13742
intro 13743
+ 17 13
+ 135 17
= 1 13746
spec 6319 1 6320
spec 5505 5 13748
refl 26
law 13750
subst 13747 26 13745 13749 13751
= 13717 113
refl 20
law 13754
subst 13753 8 13 5806 13755
subst 13718 13745 26 13752 13756
subst 13720 20 26 13757 13737
gen 13758
gen 13759
gen 13760
mp 30 13744 13761
intro 13762
+ 18 193
+ 17 12451
= 13764 13765
imp 21 13766
all 13767
+ 8 0
+ 5 1987
= 13769 13770
ind 21
+ 18 0
= 13773 1
= 18 25
= 1 1989
refl 1987
law 13777
subst 13776 1987 1 1993 13778
refl 8
law 13780
subst 13775 1 1987 13779 13781
add0 8
law 13783
subst 13774 8 13770 13782 13784
mp 13771 13772 13785
+ 13330 6
= 13787 1
s 19
s 13719
= 13790 1
s 20
s 13717
= 13793 1
+ 17 9
+ 112 13405
= 13796 113
= 1 12465
subst 13798 12451 9 13454 12481
refl 13795
law 13800
subst 13797 9 12451 13799 13801
= 1 13796
addS 17 8
law 13804
subst 13803 13795 13792 13805 13801
subst 13794 13795 13765 13802 13806
= 13790 193
refl 13789
law 13809
subst 13808 19 20 1250 13810
subst 13791 13792 13765 13807 13811
addS 18 1
law 13813
subst 13788 13789 13765 13812 13814
intro 13815
gen 13816
mp 13768 13786 13817
gen 13818
gen 13819
mp 24 13763 13820
intro 13821
= 12451 8157
imp 14 13823
all 13824
= 1987 2
ind 14
+ 0 5
= 1 13828
refl 2
law 13830
subst 13829 2 1 13235 13831
subst 13213 1 2 13832 1993
mp 13826 13827 13833
= 13405 1
s 13
= 1 8160
spec 11 1 1250
spec 10 5 13838
subst 13837 8157 13836 13839 8210
= 13405 193
refl 9
law 13842
subst 13841 8 13 1250 13843
subst 13835 13836 8157 13840 13844
subst 12466 9 8157 13845 13454
intro 13846
gen 13847
mp 13825 13834 13848
gen 13849
mp 16 13822 13850
intro 13851
+ 6 193
s 12451
= 13853 13854
imp 10 13855
all 13856
+ 193 0
= 13858 1988
ind 10
+ 6 0
= 13861 1
subst 12402 1 1987 13779 12427
add0 193
law 13864
subst 13862 193 1988 13863 13865
mp 13859 13860 13866
+ 168 6
= 13868 1
s 7
s 8163
= 13871 1
s 9
s 13405
= 13874 193
refl 13873
law 13876
subst 13875 9 12451 13799 13877
= 13871 193
refl 13870
law 13880
subst 13879 7 9 1250 13881
subst 13872 13873 13854 13878 13882
addS 6 1
law 13884
subst 13869 13870 13854 13883 13885
intro 13886
gen 13887
mp 13857 13867 13888
gen 13889
mp 12 13852 13890
intro 13891
+ 0 193
= 13893 193
imp 3 13894
all 13895
= 2108 0
ind 3
mp 13897 13898 2110
+ 0 6
= 13900 1
s 2
s 13828
= 13903 193
refl 13902
law 13905
subst 13904 2 1 1250 13906
addS 0 1
law 13908
subst 13901 13902 193 13907 13909
intro 13910
gen 13911
mp 13896 13899 13912
mp 4 13892 13913"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 10
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 10 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((((∀ n3 : Nat, ((((n2 * n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False)))) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False))) → (∀ n2 : Nat, (((((∀ n3 : Nat, ((((n2 * n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False)))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∃ n3 : Nat, (((n2 * n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((Nat.succ n1) + n3) = ((Nat.succ n2) * (Nat.succ n2))))) → (∃ n3 : Nat, ((n0 + n3) = n2)))) → (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)))))))) → (∃ n3 : Nat, ((n2 + n3) = n1))))) ∧ ((∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)))))))) → (∃ n3 : Nat, ((n2 + n3) = n1)))) → (∀ n2 : Nat, (((∃ n3 : Nat, (((n2 * n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((Nat.succ n1) + n3) = ((Nat.succ n2) * (Nat.succ n2))))) → (∃ n3 : Nat, ((n0 + n3) = n2)))))))) :=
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
