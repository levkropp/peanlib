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
z
s 21
= 2 22
imp 20 23
all 24
+ 0 2
s 22
s 27
= 26 28
imp 29 6
all 30
imp 31 6
imp 25 32
all 33"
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
+ 106 5
+ 121 1
= 122 18
imp 123 83
all 124
imp 125 83
imp 126 111
all 127
all 128
all 129
s 17
+ 131 1
= 132 6
imp 133 83
all 134
imp 135 83
imp 102 136
all 137
all 138
= 7 5
imp 140 83
all 141
imp 142 83
imp 143 83
all 144
= 1 0
imp 146 83
s 1
= 5 148
imp 149 83
all 150
imp 151 83
imp 147 152
all 153
imp 102 83
= 8 17
imp 156 83
all 157
imp 158 83
imp 155 159
all 160
all 161
imp 98 83
= 132 5
imp 164 83
all 165
imp 166 83
imp 163 167
imp 102 168
all 169
all 170
imp 159 98
imp 102 172
all 173
all 174
* 0 0
+ 176 1
= 177 0
imp 178 83
all 179
imp 180 83
+ 51 1
* 51 51
= 182 183
imp 184 83
all 185
imp 186 83
imp 187 83
imp 181 188
imp 189 83
= 7 17
imp 191 83
all 192
imp 193 83
imp 155 194
all 195
all 196
imp 167 83
imp 198 159
all 199
all 200
* 5 5
s 202
+ 203 1
* 6 6
= 204 205
imp 206 83
all 207
imp 208 83
all 209
+ 202 1
= 211 202
imp 212 83
all 213
imp 214 83
imp 209 83
imp 215 216
imp 217 83
all 218
= 211 17
imp 220 83
all 221
imp 222 83
= 132 205
imp 224 83
all 225
imp 226 83
imp 227 83
imp 223 228
imp 229 83
s 106
= 211 231
imp 232 83
all 233
imp 234 83
s 231
+ 236 1
= 237 205
imp 238 83
all 239
imp 240 83
imp 241 83
imp 235 242
imp 243 83
imp 244 83
all 245
imp 246 83
imp 230 247
all 248
all 249
imp 230 83
all 251
imp 252 83
all 253
imp 136 102
all 255
all 256
hyp
spec 253 1 258
s 51
s 260
= 25 261
imp 262 83
all 263
imp 264 83
+ 183 1
= 266 17
imp 267 83
all 268
imp 269 83
* 260 260
= 132 271
imp 272 83
all 273
imp 274 83
imp 275 83
imp 270 276
imp 277 83
s 261
= 132 279
imp 280 83
all 281
imp 282 83
+ 231 1
= 284 6
imp 285 83
all 286
imp 287 83
imp 288 115
spec 256 5 258
spec 289 261 290
= 284 5
imp 292 83
all 293
imp 294 83
= 271 1
+ 51 51
+ 51 297
+ 51 298
= 1 279
= 279 1
+ 298 51
= 302 1
+ 297 51
+ 51 304
= 305 182
+ 297 1
+ 51 182
= 307 308
+ 51 5
+ 310 1
+ 51 8
= 311 312
all 313
spec 23 51 258
spec 314 51 315
spec 309 51 316
refl 305
law 318
subst 306 304 298 317 319
+ 298 1
+ 51 307
= 321 322
spec 314 297 315
spec 323 51 324
subst 303 305 299 320 325
s 298
= 1 302
+ 298 0
s 329
= 330 148
add0 298
law 332
refl 330
law 334
subst 331 329 298 333 335
addS 298 0
law 337
subst 303 330 327 336 338
refl 302
law 340
subst 328 302 327 339 341
= 279 148
= 261 1
s 297
= 1 304
= 304 1
+ 297 0
s 348
= 349 148
add0 297
law 351
refl 349
law 353
subst 350 348 297 352 354
addS 297 0
law 356
subst 347 349 345 355 357
refl 304
law 359
subst 346 304 345 358 360
= 261 148
= 1 297
= 297 1
+ 51 0
s 365
= 366 148
add0 51
law 368
refl 366
law 370
subst 367 365 51 369 371
addS 51 0
law 373
subst 364 366 260 372 374
refl 297
law 376
subst 363 297 260 375 377
refl 261
law 379
subst 362 260 297 378 380
subst 344 345 304 361 381
subst 344 304 298 317 382
refl 279
law 384
subst 343 261 298 383 385
subst 301 327 302 342 386
subst 301 302 299 326 387
subst 300 279 299 388 385
* 297 297
= 390 1
+ 297 297
spec 309 297 316
* 51 297
+ 394 394
= 395 1
+ 297 394
= 397 307
= 394 1
+ 183 183
= 400 1
+ 51 183
= 402 182
spec 56 51 258
refl 402
law 405
subst 403 183 51 404 406
+ 1 183
= 400 408
refl 400
law 410
subst 409 183 51 404 411
subst 401 402 297 407 412
* 51 182
+ 183 55
= 414 415
* 51 8
* 51 5
+ 418 55
= 417 419
all 420
spec 74 51 258
spec 421 51 422
spec 416 51 423
subst 399 400 297 413 424
refl 397
law 426
subst 398 394 297 425 427
+ 1 394
= 395 429
refl 395
law 431
subst 430 394 297 425 432
subst 396 397 392 428 433
* 297 1
+ 55 55
= 435 436
* 310 1
+ 55 59
= 438 439
all 440
spec 80 51 258
spec 441 51 442
spec 437 297 443
subst 391 395 392 434 444
subst 391 392 299 393 445
* 297 260
= 447 435
refl 447
law 449
subst 448 260 297 378 450
* 1 260
= 271 452
refl 271
law 454
subst 453 260 297 378 455
subst 296 447 390 451 456
subst 296 390 299 446 457
subst 296 299 279 389 458
mp 275 258 258
intro 460
intro 461
mp 277 258 462
intro 463
dne 464
subst 295 271 279 459 465
mp 283 291 466
intro 467
= 211 106
imp 469 83
all 470
imp 471 83
= 284 205
imp 473 83
all 474
imp 475 83
imp 476 83
imp 472 477
imp 478 83
= 1 51
imp 479 480
spec 481 1 258
mp 230 482 258
subst 479 1 51 483 258
mp 278 468 484
mp 265 258 485
intro 486
gen 487
mp 252 259 488
intro 489
dne 490
intro 491
gen 492
intro 493
+ 17 51
+ 495 1
+ 5 51
= 496 497
imp 498 83
all 499
imp 500 83
v n4
+ 502 5
+ 503 1
= 504 18
imp 505 83
all 506
imp 507 83
+ 502 1
= 509 17
imp 510 83
all 511
imp 512 83
imp 508 513
all 514
spec 129 5 258
spec 515 1 516
spec 127 51 517
= 132 497
imp 519 83
all 520
imp 521 83
= 496 131
imp 523 83
all 524
imp 525 83
+ 106 51
+ 527 1
= 528 231
imp 529 83
all 530
imp 531 83
= 528 5
imp 533 83
all 534
imp 535 83
imp 295 536
imp 532 537
+ 1 51
+ 502 51
+ 540 1
= 541 17
imp 542 83
all 543
imp 544 83
= 541 5
imp 546 83
all 547
imp 548 83
imp 102 549
imp 545 550
all 551
spec 119 497 258
spec 552 6 553
spec 538 539 554
= 497 6
= 495 1
imp 557 536
spec 104 497 258
spec 558 6 559
= 1 131
= 131 1
= 25 42
spec 15 5 258
spec 563 51 564
= 1 495
+ 5 0
s 567
+ 17 0
s 569
= 570 148
add0 5
law 572
refl 568
law 574
subst 571 567 5 573 575
addS 5 0
law 577
subst 557 568 6 576 578
refl 497
law 580
subst 566 497 6 579 581
subst 562 497 310 565 582
refl 6
law 584
subst 561 6 310 583 585
subst 557 310 6 586 565
mp 556 560 587
mp 526 555 588
= 7 497
imp 590 83
all 591
imp 592 83
= 284 131
imp 594 83
all 595
imp 596 83
imp 167 295
imp 597 598
s 502
+ 600 1
= 601 17
imp 602 83
all 603
imp 604 83
= 601 5
imp 606 83
all 607
imp 608 83
imp 102 609
imp 605 610
all 611
spec 119 6 258
spec 612 148 613
spec 599 539 614
mp 136 615 258
= 148 539
= 6 1
imp 618 167
spec 104 148 258
spec 619 539 620
= 1 497
spec 15 1 258
spec 14 51 623
refl 539
law 625
subst 622 539 182 624 626
= 497 1
+ 1 0
s 629
= 568 148
add0 1
law 632
refl 630
law 634
subst 631 629 1 633 635
addS 1 0
law 637
subst 628 630 148 636 638
subst 622 539 148 639 626
subst 618 539 182 624 640
subst 618 182 539 627 641
mp 617 621 642
mp 593 616 643
mp 522 589 644
mp 501 518 645
intro 646
gen 647
gen 648
mp 257 494 649
intro 650
= 211 131
imp 652 83
all 653
imp 654 83
s 131
+ 656 1
= 657 205
imp 658 83
all 659
imp 660 83
imp 661 83
imp 655 662
imp 663 83
imp 664 83
all 665
imp 666 83
imp 253 667
all 668
= 211 0
imp 670 83
all 671
imp 672 83
= 182 205
imp 674 83
all 675
imp 676 83
imp 677 83
imp 673 678
imp 679 83
imp 680 83
all 681
imp 682 83
ind 253
spec 681 0 258
mp 190 685 258
intro 686
mp 683 684 687
= 211 600
imp 689 83
all 690
imp 691 83
s 600
+ 693 1
= 694 205
imp 695 83
all 696
imp 697 83
imp 698 83
imp 692 699
imp 700 83
imp 701 83
all 702
imp 703 83
imp 479 704
spec 249 5 258
spec 705 1 706
mp 230 707 258
mp 247 258 708
intro 709
gen 710
mp 252 258 711
intro 712
dne 713
intro 714
gen 715
mp 669 688 716
mp 254 651 717
intro 718
+ 205 1
= 720 131
imp 721 83
all 722
imp 723 83
s 6
* 725 725
= 657 726
imp 727 83
all 728
imp 729 83
imp 730 83
imp 724 731
imp 732 83
spec 245 148 258
* 131 131
+ 735 1
= 736 5
imp 737 83
all 738
imp 739 83
* 656 656
= 7 741
imp 742 83
all 743
imp 744 83
imp 745 83
imp 740 746
imp 747 83
* 148 148
= 8 735
imp 750 83
all 751
imp 752 83
= 205 1
imp 753 754
imp 740 755
spec 174 749 258
spec 756 6 757
= 237 5
imp 759 83
all 760
imp 761 83
imp 762 83
= 8 231
imp 764 83
all 765
imp 766 83
imp 763 767
spec 200 6 258
spec 768 749 769
mp 662 770 258
mp 724 758 771
mp 227 258 258
intro 773
intro 774
mp 229 258 775
intro 776
dne 777
mp 227 772 778
spec 218 148 258
subst 748 749 6 779 780
mp 733 734 781
intro 782
mp 247 258 783
intro 784
spec 245 1 258
= 25 131
imp 787 83
all 788
imp 789 83
* 17 17
+ 791 1
= 792 106
imp 793 83
all 794
imp 795 83
= 792 5
imp 797 83
all 798
imp 799 83
imp 115 800
imp 796 801
* 106 106
+ 803 1
= 804 17
imp 805 83
all 806
imp 807 83
= 804 5
imp 809 83
all 810
imp 811 83
imp 102 812
imp 808 813
all 814
* 1 1
spec 119 816 258
spec 815 5 817
spec 802 6 818
mp 223 258 258
intro 820
intro 821
mp 229 258 822
intro 823
dne 824
mp 223 819 825
spec 96 5 258
mp 790 826 827
mp 655 258 828
mp 661 829 258
intro 830
mp 664 786 831
intro 832
mp 247 258 833
intro 834
mp 662 785 835
intro 836
dne 837
intro 838
gen 839
gen 840
mp 250 719 841
intro 842
spec 86 816 258
mp 215 258 844
spec 209 1 258
mp 209 845 846
intro 847
gen 848
mp 219 843 849
intro 850
s 816
+ 1 1
+ 852 853
= 854 749
spec 207 853 258
+ 5 5
+ 203 857
= 858 1
+ 1 816
+ 1 860
+ 51 861
= 1 205
* 182 182
* 310 310
= 865 1
+ 182 860
spec 314 1 315
spec 313 860 868
* 1 182
+ 414 870
* 51 310
* 5 310
+ 872 873
= 874 1
+ 182 870
+ 310 873
= 877 311
= 873 1
+ 52 816
* 5 51
+ 881 202
+ 1 202
= 882 883
spec 53 1 258
refl 880
law 886
subst 884 52 1 885 887
* 5 182
+ 881 59
= 889 890
spec 74 1 258
spec 73 51 892
spec 891 1 893
subst 879 880 860 888 894
refl 876
law 896
subst 878 870 860 895 897
+ 1 873
= 874 899
= 872 1
+ 183 418
= 902 1
+ 51 55
+ 51 418
= 905 182
spec 56 1 258
refl 904
law 908
subst 906 55 1 907 909
+ 1 418
= 902 911
refl 415
law 913
subst 912 183 51 404 914
subst 903 904 182 910 915
spec 416 1 423
subst 901 415 182 916 917
refl 871
law 919
subst 900 414 182 918 920
subst 875 876 867 898 921
spec 441 1 442
spec 440 182 923
subst 866 871 867 922 924
subst 866 867 862 869 925
* 182 148
* 310 6
= 928 438
refl 927
law 930
subst 929 148 182 641 931
* 1 6
= 205 933
refl 749
law 935
subst 934 148 182 641 936
subst 754 927 864 932 937
subst 754 864 862 926 938
subst 863 749 862 939 936
+ 51 816
+ 941 853
+ 51 202
+ 943 857
= 944 1
+ 816 853
+ 51 946
+ 202 857
+ 51 948
= 949 182
= 948 1
+ 816 1
+ 1 952
+ 202 5
+ 5 954
= 955 8
= 211 883
spec 15 816 258
spec 957 1 958
refl 953
law 960
subst 956 952 860 959 961
+ 202 8
+ 5 211
= 963 964
+ 791 8
+ 5 792
= 966 967
all 968
spec 34 816 258
spec 969 1 970
spec 965 1 971
subst 951 953 861 962 972
refl 947
law 974
subst 950 946 861 973 975
+ 943 1
+ 51 211
= 977 978
spec 314 816 315
spec 979 853 980
subst 945 947 862 976 981
+ 1 857
= 858 983
= 203 1
+ 816 51
spec 957 51 958
+ 202 51
= 1 988
= 988 1
+ 816 0
s 991
+ 202 0
s 993
= 994 148
add0 816
law 996
refl 992
law 998
subst 995 991 816 997 999
addS 816 0
law 1001
subst 990 992 852 1000 1002
refl 986
law 1004
subst 989 986 852 1003 1005
subst 985 986 941 987 1006
refl 854
law 1008
subst 984 852 941 1007 1009
subst 859 942 862 982 1010
subst 859 862 749 940 1011
mp 855 856 1012
intro 1013
gen 1014
mp 210 851 1015
intro 1016
imp 159 83
spec 196 1 258
spec 195 5 1019
mp 1018 1020 258
mp 167 258 1021
intro 1022
dne 1023
intro 1024
gen 1025
gen 1026
mp 201 1017 1027
intro 1028
= 1 5
imp 1030 83
spec 170 1 258
spec 169 5 1032
imp 115 83
= 8 106
imp 1035 83
all 1036
imp 1037 83
imp 1034 1038
spec 161 5 258
spec 1039 1 1040
mp 155 1041 258
mp 159 1033 1042
= 17 1
imp 1044 115
spec 104 5 258
spec 1045 1 1046
refl 1
law 1048
subst 1030 1 5 258 1049
mp 98 1047 1050
mp 102 258 1051
intro 1052
mp 1031 1043 1053
intro 1054
gen 1055
gen 1056
mp 197 1029 1057
intro 1058
+ 176 0
= 1060 0
spec 179 0 258
= 1060 1
+ 0 0
add0 0
law 1065
= 1060 629
mul0 0
law 1068
refl 1060
law 1070
subst 1067 176 0 1069 1071
subst 1063 1064 0 1066 1072
mp 1061 1062 1073
intro 1074
mp 181 258 1075
= 365 183
spec 185 0 258
= 365 1
= 1 183
refl 183
law 1081
subst 1080 183 51 404 1082
subst 1079 51 183 1083 369
mp 1077 1078 1084
intro 1085
mp 187 1076 1086
intro 1087
mp 190 1059 1088
intro 1089
= 132 17
imp 1091 83
all 1092
imp 1093 83
spec 144 5 258
= 284 17
imp 1096 83
all 1097
imp 1098 83
imp 102 295
imp 1099 1100
spec 612 1 613
spec 1101 5 1102
imp 1044 83
imp 1104 295
imp 115 1105
spec 170 5 258
spec 1106 1 1107
mp 102 1108 258
mp 163 1109 258
mp 167 1103 1110
mp 159 1111 258
mp 1094 1095 1112
intro 1113
dne 1114
intro 1115
intro 1116
gen 1117
gen 1118
mp 175 1090 1119
intro 1120
spec 153 1 258
mp 147 1122 258
= 601 106
imp 1124 83
all 1125
imp 1126 83
spec 1125 1 258
+ 600 5
= 1129 1
= 1 106
+ 502 17
= 1 1132
refl 121
law 1134
subst 1133 121 17 258 1135
refl 17
law 1137
subst 1131 17 121 1136 1138
= 1129 509
= 1 17
refl 5
law 1142
subst 1141 5 148 258 1143
+ 1 106
+ 51 1145
+ 106 148
+ 502 6
= 1 1148
= 1148 1
+ 106 182
+ 502 310
= 1152 1
+ 51 107
+ 51 503
= 1155 182
+ 1 502
= 509 1157
spec 15 106 258
spec 1158 1 1159
refl 1154
law 1161
subst 1156 107 1145 1160 1162
+ 502 182
+ 51 509
= 1164 1165
v n5
+ 1167 8
+ 1167 1
+ 5 1169
= 1168 1170
all 1171
spec 34 106 258
spec 1172 51 1173
spec 1166 1 1174
subst 1153 1154 1146 1163 1175
= 1148 509
refl 1147
law 1178
subst 1177 148 182 641 1179
subst 1150 1151 1146 1176 1180
subst 1149 1147 1146 1181 1179
+ 51 106
+ 1183 1
+ 51 502
+ 1185 5
= 1186 1
+ 1185 1
= 1188 1165
spec 314 106 315
spec 1189 1 1190
subst 1187 1154 1146 1163 1191
= 1129 13
= 600 1
spec 1158 51 1159
= 1 540
= 540 1
+ 106 0
s 1198
+ 502 0
s 1200
= 1201 148
add0 106
law 1203
refl 1199
law 1205
subst 1202 1198 106 1204 1206
addS 106 0
law 1208
subst 1197 1199 231 1207 1209
refl 527
law 1211
subst 1196 527 231 1210 1212
subst 1194 527 1183 1195 1213
refl 284
law 1215
subst 1193 231 1183 1214 1216
subst 1130 1184 1146 1192 1217
subst 1130 1146 1147 1182 1218
subst 1140 148 5 1144 1219
subst 1130 121 17 1139 1220
mp 1096 1128 1221
intro 1222
mp 1127 258 1223
intro 1224
gen 1225
mp 151 1123 1226
intro 1227
dne 1228
mp 1099 258 1229
intro 1230
= 106 1
= 106 107
subst 1030 1 0 258 1049
= 1 1198
add0 17
law 1236
refl 569
law 1238
subst 1235 569 17 1237 1239
subst 1233 0 1 1234 1240
subst 1232 25 5 258 1241
mp 37 258 1242
intro 1243
dne 1244
mp 1099 258 1245
intro 1246
mp 147 1231 1247
intro 1248
dne 1249
mp 1099 258 1250
intro 1251
gen 1252
mp 101 258 1253
intro 1254
dne 1255
intro 1256
intro 1257
gen 1258
gen 1259
mp 171 1121 1260
intro 1261
= 8 131
imp 1263 83
all 1264
imp 1265 83
imp 198 1266
all 1267
imp 161 1268
all 1269
imp 91 83
= 8 0
imp 1272 83
all 1273
imp 1274 83
imp 1271 1275
all 1276
ind 161
spec 91 1 258
mp 91 258 1279
intro 1280
dne 1281
intro 1282
gen 1283
mp 1277 1278 1284
= 25 231
imp 1286 83
all 1287
imp 1288 83
= 8 600
imp 1290 83
all 1291
imp 1292 83
spec 138 1 258
spec 137 17 1294
= 509 5
imp 1296 83
all 1297
imp 1298 83
imp 1299 83
= 8 502
imp 1301 83
all 1302
imp 1303 83
imp 1300 1304
spec 1305 1 258
= 601 6
imp 1307 83
all 1308
imp 1309 83
imp 1299 1310
spec 138 17 258
spec 1311 1 1312
mp 115 1313 258
subst 609 148 5 1144 1314
mp 1099 258 1315
intro 1316
mp 1034 1306 1317
mp 1038 1295 1318
subst 1293 148 5 1144 1319
mp 1289 258 1320
intro 1321
gen 1322
mp 151 1123 1323
intro 1324
dne 1325
mp 1266 258 1326
intro 1327
spec 91 6 258
subst 767 0 1 1234 1329
mp 1266 258 1330
intro 1331
mp 147 1328 1332
intro 1333
dne 1334
intro 1335
gen 1336
intro 1337
gen 1338
mp 1270 1285 1339
mp 162 1262 1340
intro 1341
= 148 0
imp 1343 83
= 6 148
imp 1345 83
all 1346
imp 1347 83
imp 1344 1348
imp 153 1349
all 1350
= 0 0
imp 1352 83
= 0 148
imp 1354 83
all 1355
imp 1356 83
imp 1353 1357
ind 153
refl 0
law 1360
mp 1352 258 1361
intro 1362
dne 1363
intro 1364
mp 1358 1359 1365
= 148 148
spec 1346 1 258
refl 148
law 1369
mp 1367 1368 1370
intro 1371
intro 1372
intro 1373
gen 1374
mp 1351 1366 1375
mp 154 1342 1376
intro 1377
nz 1
law 1379
+ 5 148
= 1381 567
+ 1 6
= 1383 629
= 6 0
imp 1384 1385
+ 1 131
= 1387 13
= 131 5
imp 1388 1389
all 1390
spec 46 148 258
spec 1391 0 1392
spec 1386 5 1393
+ 17 6
= 1395 1
+ 131 5
= 1397 1
= 1 569
refl 567
law 1400
subst 1399 567 5 573 1401
subst 1398 5 567 1402 258
+ 51 13
= 1 1397
+ 51 17
+ 1406 5
= 1407 1
+ 51 18
= 1409 182
spec 563 1 564
refl 312
law 1412
subst 1410 8 13 1411 1413
+ 1406 1
+ 51 25
= 1415 1416
spec 314 5 315
spec 1417 1 1418
subst 1408 312 1404 1414 1419
= 1397 13
refl 7
law 1422
subst 1421 6 310 583 1423
subst 1398 311 1404 1420 1424
subst 1405 7 1404 1425 1423
+ 5 182
+ 17 310
= 1428 1
+ 17 182
= 1430 1416
+ 106 8
+ 5 107
= 1432 1433
all 1434
spec 34 5 258
spec 1435 51 1436
spec 1431 1 1437
subst 1429 312 1404 1414 1438
= 1395 25
refl 1381
law 1441
subst 1440 148 182 641 1442
subst 1396 1427 1404 1439 1443
subst 1396 1404 7 1426 1444
subst 1396 7 567 1403 1445
mp 1382 1394 1446
mp 1343 1380 1447
mp 83 258 1448
intro 1449
gen 1450
mp 142 258 1451
intro 1452
dne 1453
intro 1454
gen 1455
mp 145 1378 1456
intro 1457
spec 595 1 258
+ 231 5
= 1460 148
= 1 121
refl 25
law 1463
subst 1462 25 5 258 1464
subst 1141 5 25 1465 1143
= 1460 1
+ 51 42
s 25
s 121
= 1 1470
= 1470 1
+ 42 51
+ 5 106
+ 1474 51
= 1475 1
+ 1 1406
= 1427 312
spec 34 1 258
spec 33 51 1479
spec 1478 17 1480
+ 1 495
+ 5 527
= 1483 8
= 107 1145
spec 15 17 258
spec 1485 51 1486
refl 1482
law 1488
subst 1484 495 1406 1487 1489
+ 1474 1
= 1491 1433
spec 23 1 258
spec 22 17 1493
spec 1492 51 1494
subst 1476 1482 1477 1490 1495
subst 1476 1477 1468 1481 1496
s 42
= 1 1475
+ 42 0
s 1500
+ 1474 0
s 1502
= 1503 148
add0 42
law 1505
refl 1501
law 1507
subst 1504 1500 42 1506 1508
addS 42 0
law 1510
subst 1476 1501 1498 1509 1511
refl 1473
law 1513
subst 1499 1473 1498 1512 1514
= 1470 148
spec 1485 1 1486
refl 1469
law 1518
subst 1516 25 42 1517 1519
subst 1472 1498 1473 1515 1520
subst 1472 1473 1468 1497 1521
subst 1471 1469 1468 1522 1519
+ 1183 5
= 1524 1
+ 51 121
= 1526 182
refl 1416
law 1528
subst 1527 25 42 1517 1529
= 1184 1154
spec 314 17 315
spec 1531 1 1532
subst 1525 1416 1468 1530 1533
= 1460 13
= 231 1
= 1 527
= 527 1
= 1199 148
refl 570
law 1540
subst 1539 569 17 1237 1541
addS 17 0
law 1543
subst 1538 570 131 1542 1544
refl 495
law 1546
subst 1537 495 131 1545 1547
subst 1536 495 1406 1487 1548
refl 132
law 1550
subst 1535 131 1406 1549 1551
subst 1467 1415 1468 1534 1552
subst 1467 1468 1469 1523 1553
subst 1461 25 5 1466 1554
mp 133 1459 1555
intro 1556
mp 597 258 1557
intro 1558
gen 1559
mp 101 258 1560
intro 1561
dne 1562
intro 1563
gen 1564
gen 1565
mp 139 1458 1566
intro 1567
= 509 106
imp 1569 83
all 1570
imp 1571 83
spec 1570 1 258
+ 107 5
= 1574 18
= 504 107
= 503 106
imp 1576 1577
+ 1167 17
+ 1579 1
= 1580 8
= 1579 5
imp 1581 1582
all 1583
spec 40 107 258
spec 1584 17 1585
spec 1578 5 1586
+ 503 17
= 1588 1
+ 1 1474
+ 1132 5
= 1 1591
= 1591 1
+ 17 502
+ 1594 5
= 1595 1
+ 5 1145
spec 1435 1 1436
spec 32 106 1598
+ 17 503
= 1600 25
refl 1433
law 1602
subst 1601 107 1145 1160 1603
+ 1594 1
+ 17 509
= 1605 1606
= 122 1432
all 1608
spec 23 5 258
spec 1609 106 1610
spec 1607 1 1611
subst 1596 1433 1597 1604 1612
subst 1596 1597 1590 1599 1613
= 1591 13
spec 1158 5 1159
refl 122
law 1617
subst 1615 121 1474 1616 1618
subst 1593 1491 1590 1614 1619
subst 1592 122 1590 1620 1618
+ 1145 5
+ 5 502
+ 1623 17
= 1624 1
+ 1 121
+ 5 1132
= 1627 8
refl 1626
law 1629
subst 1628 121 1474 1616 1630
+ 1623 1
+ 5 509
= 1632 1633
spec 22 106 1493
spec 1634 5 1635
subst 1625 1626 1590 1631 1636
= 1588 42
refl 1574
law 1639
subst 1638 107 1145 1160 1640
subst 1589 1622 1590 1637 1641
subst 1589 1590 122 1621 1642
subst 1589 122 18 258 1643
mp 1575 1587 1644
mp 108 1573 1645
intro 1646
mp 1572 258 1647
intro 1648
gen 1649
mp 125 258 1650
intro 1651
dne 1652
intro 1653
gen 1654
gen 1655
gen 1656
mp 130 1568 1657
intro 1658
= 1169 106
imp 1660 83
all 1661
imp 1662 83
+ 502 8
= 1664 17
spec 1661 8 258
+ 1167 18
= 1667 1
= 1 503
refl 107
law 1670
subst 1669 107 17 258 1671
subst 1131 17 107 1672 1138
= 1667 13
= 1 502
= 1 1579
refl 503
law 1677
subst 1676 503 106 258 1678
refl 106
law 1680
subst 1675 106 503 1679 1681
+ 1 1623
+ 1579 5
= 1 1684
= 1684 1
+ 17 1167
+ 1687 5
= 1688 1
+ 5 1157
spec 32 502 1598
+ 1167 5
+ 17 1692
= 1693 25
+ 1 1167
= 1169 1695
spec 15 502 258
spec 1696 1 1697
refl 1633
law 1699
subst 1694 509 1157 1698 1700
+ 1687 1
+ 17 1169
= 1702 1703
spec 1609 502 1610
spec 1704 1 1705
subst 1689 1633 1690 1701 1706
subst 1689 1690 1683 1691 1707
= 1684 13
spec 1696 5 1697
refl 504
law 1711
subst 1709 503 1623 1710 1712
subst 1686 1632 1683 1708 1713
subst 1685 504 1683 1714 1712
+ 502 13
+ 5 17
+ 1167 1717
= 1718 1
+ 1 503
+ 5 1579
= 1721 8
refl 1720
law 1723
subst 1722 503 1623 1710 1724
v n6
+ 1726 8
+ 1726 1
+ 5 1728
= 1727 1729
all 1730
spec 34 502 258
spec 1731 1 1732
spec 1171 5 1733
subst 1719 1720 1683 1725 1734
= 1667 1169
refl 1664
law 1737
subst 1736 8 13 1411 1738
subst 1668 1716 1683 1735 1739
subst 1668 1683 504 1715 1740
subst 1674 503 106 1682 1741
subst 1668 107 17 1673 1742
mp 1665 1666 1743
intro 1744
mp 1663 258 1745
intro 1746
gen 1747
mp 110 258 1748
intro 1749
dne 1750
mp 513 258 1751
intro 1752
gen 1753
mp 110 258 1754
intro 1755
dne 1756
intro 1757
intro 1758
gen 1759
gen 1760
gen 1761
mp 120 1659 1762
intro 1763
= 567 1
spec 100 0 258
= 569 1
subst 1767 5 1 258 573
mp 1765 1766 1768
intro 1769
intro 1770
gen 1771
gen 1772
mp 105 1764 1773
intro 1774
= 539 148
spec 94 51 258
= 1 6
subst 1778 148 182 641 1370
subst 628 182 148 1779 624
mp 1776 1777 1780
intro 1781
gen 1782
mp 97 1775 1783
intro 1784
spec 89 1 258
spec 3 1 258
mp 3 1786 1787
intro 1788
gen 1789
mp 92 1785 1790
intro 1791
= 629 1
spec 84 0 258
mp 1793 1794 633
intro 1795
gen 1796
mp 87 1792 1797
intro 1798
+ 106 17
* 1800 5
= 1801 1
* 1 18
* 5 1800
= 1804 1
* 1 17
+ 1806 64
* 5 106
* 5 17
+ 1808 1809
= 1810 1
+ 70 64
* 106 5
+ 1813 1809
+ 1813 1
= 1814 1815
spec 66 1 258
spec 65 5 1817
refl 1812
law 1819
subst 1816 64 59 1818 1820
+ 1 1809
= 1810 1822
spec 65 17 1817
refl 1807
law 1825
subst 1823 1806 70 1824 1826
subst 1811 1812 77 1821 1827
* 5 107
+ 1808 59
= 1829 1830
spec 73 17 892
spec 1831 5 1832
subst 1805 1807 77 1828 1833
* 1800 1
* 1 1800
= 1835 1836
spec 66 18 258
spec 1837 1 1838
subst 1802 1803 77 1834 1839
gen 1840
gen 1841
gen 1842
mp 81 1799 1843
intro 1844
* 17 1381
* 17 148
+ 69 1847
= 1846 1848
imp 72 1849
all 1850
* 5 629
* 5 0
+ 59 1853
= 1852 1854
ind 72
* 17 567
= 1857 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 1861 1862
* 17 0
= 1 1864
mul0 5
law 1866
refl 1853
law 1868
subst 1865 1853 0 1867 1869
refl 1860
law 1871
subst 1863 0 1853 1870 1872
= 1 1861
add0 59
law 1875
subst 1874 1860 59 1876 1872
subst 1859 1860 1854 1873 1877
= 1857 70
refl 1852
law 1880
subst 1879 629 1 633 1881
subst 1858 59 1854 1878 1882
mp 1855 1856 1883
* 106 1395
= 1885 1
* 17 9
s 18
* 106 1888
= 1889 1
+ 68 17
* 106 18
+ 1892 106
= 1893 1
+ 71 17
* 106 17
+ 1896 1813
+ 1897 106
= 1898 1
+ 70 17
+ 69 1900
+ 1813 106
+ 1896 1902
+ 1896 1
= 1903 1904
* 106 6
= 1 1906
mulS 17 1
law 1908
refl 1847
law 1910
subst 1907 1847 1900 1909 1911
refl 1901
law 1913
subst 1905 1900 1847 1912 1914
+ 1897 1
+ 1896 1815
= 1916 1917
* 502 106
+ 1919 5
+ 1920 1
+ 1919 8
= 1921 1922
all 1923
spec 23 69 258
spec 1924 70 1925
spec 1918 17 1926
subst 1899 1901 1848 1915 1927
= 1893 1145
refl 1891
law 1930
subst 1929 68 71 258 1931
subst 1894 1895 1848 1928 1932
mulS 17 8
law 1934
subst 1890 1891 1848 1933 1935
* 106 1
= 1885 1937
addS 5 1
law 1939
refl 1846
law 1941
subst 1938 1381 9 1940 1942
subst 1886 1887 1848 1936 1943
intro 1944
gen 1945
mp 1851 1884 1946
gen 1947
gen 1948
mp 75 1845 1949
intro 1950
* 5 148
* 148 5
= 1952 1953
imp 65 1954
all 1955
* 1 0
= 1957 48
ind 65
= 1853 1
* 0 5
= 1 1961
spec 49 1 258
refl 48
law 1964
subst 1962 48 0 1963 1965
mul0 1
law 1967
subst 1960 0 48 1966 1968
mp 1958 1959 1969
* 17 6
= 1971 1
+ 59 5
+ 69 17
= 1974 1
+ 64 5
* 6 17
= 1 1977
spec 62 1 258
spec 61 5 1979
refl 1953
law 1981
subst 1978 1953 1976 1980 1982
= 1974 42
refl 1973
law 1985
subst 1984 59 64 258 1986
subst 1975 1976 1953 1983 1987
mulS 5 1
law 1989
subst 1972 1973 1953 1988 1990
intro 1991
gen 1992
mp 1956 1970 1993
gen 1994
mp 67 1951 1995
intro 1996
* 6 148
+ 1952 148
= 1998 1999
imp 61 2000
all 2001
* 148 0
+ 1957 0
= 2003 2004
ind 61
* 6 0
= 2007 1
= 0 1
+ 1853 0
= 1 2010
add0 1957
law 2012
refl 2004
law 2014
subst 2011 2004 1957 2013 2015
= 1 1853
refl 1957
law 2018
subst 2017 1957 0 1968 2019
subst 2009 1957 2004 2016 2020
mul0 148
law 2022
subst 2008 0 2004 2021 2023
mp 2005 2006 2024
* 131 6
= 2026 1
+ 58 6
* 131 5
+ 2029 131
= 2030 1
+ 60 6
+ 69 5
+ 2033 131
= 2034 1
+ 60 5
s 2036
+ 2033 17
s 2038
= 2039 1
+ 1973 1
s 2041
+ 1974 5
s 2043
= 2044 1
+ 1973 148
+ 1974 6
= 2047 1383
= 1 1971
refl 1952
law 2050
subst 2049 1952 1973 1990 2051
refl 2046
law 2053
subst 2048 1973 1952 2052 2054
= 1 2047
addS 1973 1
law 2057
subst 2056 2046 2042 2058 2054
subst 2045 2046 1999 2055 2059
= 2039 148
+ 2033 1
+ 1862 5
= 2062 2063
+ 1896 5
+ 2065 1
+ 1904 5
= 2066 2067
all 2068
spec 29 59 258
spec 2069 1 2070
spec 2064 5 2071
refl 2037
law 2073
subst 2061 2036 2041 2072 2074
subst 2040 2042 1999 2060 2075
addS 60 5
law 2077
subst 2035 2037 1999 2076 2078
= 2030 1387
refl 2028
law 2081
subst 2080 58 60 258 2082
subst 2031 2032 1999 2079 2083
mulS 6 1
law 2085
subst 2027 2028 1999 2084 2086
intro 2087
gen 2088
mp 2002 2025 2089
gen 2090
mp 63 1997 2091
intro 2092
* 51 148
= 2094 148
imp 56 2095
all 2096
* 51 0
= 2098 0
ind 56
mul0 51
law 2101
mp 2099 2100 2102
* 51 6
= 2104 1
+ 55 51
+ 418 51
= 2107 1
+ 55 0
s 2109
+ 418 0
s 2111
= 2112 1
s 55
s 418
= 2115 148
refl 2114
law 2117
subst 2116 55 1 258 2118
= 2112 148
add0 55
law 2121
refl 2110
law 2123
subst 2120 2109 55 2122 2124
subst 2113 2114 148 2119 2125
addS 55 0
law 2127
subst 2108 2110 148 2126 2128
mulS 51 1
law 2130
subst 2105 2106 148 2129 2131
intro 2132
gen 2133
mp 2097 2103 2134
mp 57 2093 2135
intro 2136
= 881 1
+ 1957 1
+ 1853 5
= 2140 1
= 2140 13
refl 2139
law 2143
subst 2142 1957 0 1968 2144
subst 2141 2 1 1787 2145
mulS 1 0
law 2147
subst 2138 2139 1 2146 2148
gen 2149
mp 54 2137 2150
intro 2151
* 0 148
= 2153 0
imp 49 2154
all 2155
= 176 0
ind 49
mp 2157 2158 1069
* 0 6
= 2160 1
+ 48 0
+ 1961 0
= 2163 1
add0 48
law 2165
subst 2164 48 0 258 2166
mulS 0 1
law 2168
subst 2161 2162 0 2167 2169
intro 2170
gen 2171
mp 2156 2159 2172
mp 50 2152 2173
intro 2174
= 107 25
= 106 17
imp 2176 2177
= 509 8
= 502 5
imp 2179 2180
all 2181
spec 40 17 258
spec 2182 5 2183
spec 2178 1 2184
= 121 1
= 1474 1
spec 14 5 623
subst 2187 13 8 2188 258
subst 2186 42 8 2189 1517
mp 36 2185 2190
intro 2191
gen 2192
gen 2193
gen 2194
mp 47 2175 2195
intro 2196
+ 17 148
= 2198 1381
imp 2199 37
imp 38 2200
all 2201
= 567 629
imp 2203 98
ind 38
subst 1767 629 1 633 258
subst 1044 567 1 2206 1402
intro 2207
mp 2204 2205 2208
= 1469 9
inj 25 8
law 2211
+ 106 6
= 2213 1
subst 2214 1381 9 1940 258
= 1 2213
addS 17 1
law 2217
refl 2198
law 2219
subst 2216 2198 1469 2218 2220
subst 1472 2198 9 2215 2221
mp 2210 2212 2222
mp 36 258 2223
intro 2224
intro 2225
gen 2226
mp 2202 2209 2227
gen 2228
gen 2229
mp 41 2197 2230
intro 2231
+ 106 18
= 2233 1
+ 1800 5
= 2235 1
+ 1717 1
+ 17 106
+ 2238 1
+ 17 107
= 2239 2240
spec 1609 17 1610
spec 2241 1 2242
= 2235 13
spec 1485 5 1486
refl 19
law 2246
subst 2244 18 1717 2245 2247
subst 2236 2237 31 2243 2248
= 1 2235
+ 1800 1
+ 106 25
= 2251 2252
= 504 1664
all 2254
spec 23 17 258
spec 2255 5 2256
spec 2253 1 2257
subst 2250 19 20 2258 2247
subst 2234 19 31 2249 2259
gen 2260
gen 2261
gen 2262
mp 35 2232 2263
intro 2264
+ 17 13
+ 121 17
= 1 2267
spec 2255 1 2256
spec 1608 5 2269
refl 26
law 2271
subst 2268 26 2266 2270 2272
= 2233 107
refl 20
law 2275
subst 2274 8 13 1411 2276
subst 2234 2266 26 2273 2277
subst 2236 20 26 2278 2258
gen 2279
gen 2280
gen 2281
mp 30 2265 2282
intro 2283
+ 18 148
+ 17 1381
= 2285 2286
imp 21 2287
all 2288
+ 8 0
+ 5 629
= 2290 2291
ind 21
+ 18 0
= 2294 1
= 18 25
= 1 567
refl 629
law 2298
subst 2297 629 1 633 2299
refl 8
law 2301
subst 2296 1 629 2300 2302
add0 8
law 2304
subst 2295 8 2291 2303 2305
mp 2292 2293 2306
+ 1800 6
= 2308 1
s 19
s 2235
= 2311 1
s 20
s 2233
= 2314 1
+ 17 9
+ 106 1888
= 2317 107
= 1 1395
subst 2319 1381 9 1940 1442
refl 2316
law 2321
subst 2318 9 1381 2320 2322
= 1 2317
addS 17 8
law 2325
subst 2324 2316 2313 2326 2322
subst 2315 2316 2286 2323 2327
= 2311 148
refl 2310
law 2330
subst 2329 19 20 258 2331
subst 2312 2313 2286 2328 2332
addS 18 1
law 2334
subst 2309 2310 2286 2333 2335
intro 2336
gen 2337
mp 2289 2307 2338
gen 2339
gen 2340
mp 24 2284 2341
intro 2342
+ 148 5
= 1381 2344
imp 14 2345
all 2346
= 629 2
ind 14
+ 0 5
= 1 2350
refl 2
law 2352
subst 2351 2 1 1787 2353
subst 1765 1 2 2354 633
mp 2348 2349 2355
= 1888 1
s 13
+ 6 17
= 1 2359
spec 11 1 258
spec 10 5 2361
refl 2344
law 2363
subst 2360 2344 2358 2362 2364
= 1888 148
refl 9
law 2367
subst 2366 8 13 258 2368
subst 2357 2358 2344 2365 2369
subst 1396 9 2344 2370 1940
intro 2371
gen 2372
mp 2347 2356 2373
gen 2374
mp 16 2343 2375
intro 2376
+ 6 148
s 1381
= 2378 2379
imp 10 2380
all 2381
+ 148 0
= 2383 630
ind 10
+ 6 0
= 2386 1
subst 1345 1 629 2300 1370
add0 148
law 2389
subst 2387 148 630 2388 2390
mp 2384 2385 2391
+ 131 6
= 2393 1
s 7
s 1397
= 2396 1
s 9
s 1888
= 2399 148
refl 2398
law 2401
subst 2400 9 1381 2320 2402
= 2396 148
refl 2395
law 2405
subst 2404 7 9 258 2406
subst 2397 2398 2379 2403 2407
addS 6 1
law 2409
subst 2394 2395 2379 2408 2410
intro 2411
gen 2412
mp 2382 2392 2413
gen 2414
mp 12 2377 2415
intro 2416
+ 0 148
= 2418 148
imp 3 2419
all 2420
= 1064 0
ind 3
mp 2422 2423 1066
+ 0 6
= 2425 1
s 2
s 2350
= 2428 148
refl 2427
law 2430
subst 2429 2 1 258 2431
addS 0 1
law 2433
subst 2426 2427 148 2432 2434
intro 2435
gen 2436
mp 2421 2424 2437
mp 4 2417 2438"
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
    (∀ n0 : Nat, ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((n1 * n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0)))) → ((∀ n1 : Nat, (((n0 + n1) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∀ n1 : Nat, (((∃ n2 : Nat, (((n1 * n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((Nat.succ n0) + n2) = ((Nat.succ n1) * (Nat.succ n1))))) → (n1 = (Nat.succ 0)))) → (∃ n1 : Nat, ((n0 + n1) = (Nat.succ (Nat.succ (Nat.succ 0))))))) :=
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
