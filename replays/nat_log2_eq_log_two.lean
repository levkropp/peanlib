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
= 4 1
bot
imp 5 6
all 7
imp 8 6
v n1
= 10 0
imp 9 11
v n2
= 13 0
imp 14 11
= 4 2
imp 16 6
all 17
imp 18 6
+ 1 3
v n3
= 20 21
imp 22 6
all 23
imp 24 6
* 1 10
s 26
= 4 27
imp 28 6
all 29
imp 30 6
* 3 27
+ 32 1
= 13 33
imp 34 6
all 35
imp 36 6
imp 37 6
imp 31 38
imp 39 6
s 13
+ 41 3
v n7
= 42 43
imp 44 6
all 45
imp 46 6
s 10
+ 48 3
* 41 21
s 50
= 49 51
imp 52 6
all 53
imp 54 6
v n4
* 3 51
+ 57 10
= 56 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 55 63
imp 64 6
* 10 2
s 66
+ 67 3
s 41
* 69 21
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 3 71
+ 76 66
= 56 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
imp 65 84
imp 47 85
all 86
all 87
s 21
+ 89 3
v n5
s 91
* 92 10
s 93
= 90 94
imp 95 6
all 96
imp 97 6
* 3 94
+ 99 21
= 13 100
imp 101 6
all 102
imp 103 6
imp 104 6
imp 98 105
imp 106 6
imp 107 6
imp 88 108
imp 109 6
imp 110 6
imp 40 111
imp 112 6
imp 113 6
all 114
imp 115 6
imp 116 6
all 117
imp 118 6
+ 10 3
= 120 56
imp 121 6
all 122
imp 123 6
s 56
+ 125 3
= 126 66
imp 127 6
all 128
imp 129 6
imp 130 6
imp 124 131
imp 132 6
imp 133 6
imp 119 134
imp 135 6
imp 136 6
all 137
imp 138 6
imp 25 139
imp 19 140
imp 141 6
imp 15 142
imp 143 6
imp 144 6
imp 12 145
imp 146 6
= 3 0
imp 9 148
imp 14 148
v n6
= 42 151
imp 152 6
all 153
imp 154 6
imp 155 85
all 156
all 157
* 125 10
s 159
= 90 160
imp 161 6
all 162
imp 163 6
* 3 160
+ 165 21
= 13 166
imp 167 6
all 168
imp 169 6
imp 170 6
imp 164 171
imp 172 6
imp 173 6
imp 158 174
imp 175 6
imp 176 6
imp 40 177
imp 178 6
imp 179 6
all 180
imp 181 6
imp 182 6
all 183
imp 184 6
imp 185 134
imp 186 6
imp 187 6
all 188
imp 189 6
imp 25 190
imp 19 191
imp 192 6
imp 150 193
imp 194 6
imp 195 6
imp 149 196
imp 197 6
= 10 3
imp 198 199
imp 147 200
all 201
all 202
all 203"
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
imp 186 89
imp 223 204
all 224
all 225
s 51
+ 227 1
= 228 112
imp 229 89
all 230
imp 231 89
+ 51 1
= 233 17
imp 234 89
all 235
imp 236 89
= 113 51
imp 238 89
all 239
imp 240 89
imp 241 191
= 5 0
imp 243 191
* 51 5
s 245
= 228 246
imp 247 89
all 248
imp 249 89
* 1 246
+ 251 51
= 17 252
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
v n6
= 169 260
imp 261 89
all 262
imp 263 89
* 168 112
s 265
= 7 266
imp 267 89
all 268
imp 269 89
* 1 266
+ 271 5
= 127 272
imp 273 89
all 274
imp 275 89
imp 276 89
imp 270 277
imp 278 89
v n8
* 5 280
s 281
+ 282 1
s 168
* 284 112
s 285
= 283 286
imp 287 89
all 288
imp 289 89
* 1 286
+ 291 281
= 127 292
imp 293 89
all 294
imp 295 89
imp 296 89
imp 290 297
imp 298 89
imp 279 299
imp 264 300
all 301
all 302
s 112
+ 304 1
s 127
* 306 5
s 307
= 305 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 112
= 17 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
imp 321 89
imp 303 322
imp 323 89
imp 324 89
imp 259 325
imp 326 89
imp 327 89
all 328
imp 329 89
imp 330 89
all 331
imp 332 89
= 8 112
imp 334 89
all 335
imp 336 89
* 5 127
= 305 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 337 343
imp 344 89
imp 345 89
imp 333 346
imp 347 89
imp 348 89
all 349
imp 350 89
imp 237 351
imp 232 352
imp 353 89
imp 244 354
imp 355 89
imp 356 89
imp 242 357
imp 358 89
imp 359 351
imp 237 360
imp 232 361
all 362
all 363
all 364
= 233 5
imp 366 89
all 367
imp 368 89
= 25 69
imp 370 89
all 371
imp 372 89
imp 369 373
all 374
all 375
= 70 5
imp 377 89
all 378
imp 379 89
imp 192 108
imp 380 381
all 382
all 383
= 169 0
imp 385 89
all 386
imp 387 89
v n5
* 5 389
s 390
+ 391 1
= 392 286
imp 393 89
all 394
imp 395 89
+ 291 390
= 127 397
imp 398 89
all 399
imp 400 89
imp 401 89
imp 396 402
imp 403 89
imp 279 404
imp 388 405
all 406
all 407
imp 259 89
imp 408 409
imp 410 89
imp 411 89
imp 259 412
imp 413 89
imp 414 89
all 415
imp 416 89
imp 417 89
all 418
imp 419 89
all 420
= 233 6
imp 422 89
all 423
imp 424 89
all 425
= 233 69
imp 427 89
all 428
imp 429 89
imp 369 430
imp 237 431
all 432
all 433
* 112 1
= 435 17
imp 436 89
all 437
imp 438 89
= 435 69
imp 440 89
all 441
imp 442 89
imp 439 443
all 444
all 445
all 446
imp 173 108
all 448
all 449
= 59 17
imp 451 89
all 452
imp 453 89
imp 337 454
imp 369 455
all 456
imp 121 89
imp 457 458
imp 459 89
imp 460 89
imp 369 461
imp 462 89
imp 463 89
all 464
imp 465 89
all 466
all 467
= 7 304
imp 469 89
all 470
imp 471 89
* 304 1
+ 473 5
= 474 17
imp 475 89
all 476
imp 477 89
imp 478 89
imp 472 479
imp 480 89
imp 481 89
all 482
imp 483 89
all 484
all 485
* 266 1
+ 487 5
= 488 127
imp 489 89
all 490
imp 491 89
imp 492 89
imp 270 493
imp 494 89
imp 495 279
all 496
all 497
all 498
all 499
imp 279 89
all 501
imp 502 89
all 503
all 504
all 505
imp 369 197
all 507
* 5 5
* 5 509
s 510
= 58 511
imp 512 89
all 513
imp 514 89
imp 369 515
all 516
* 112 17
* 518 59
* 148 70
= 519 520
all 521
all 522
all 523
all 524
= 233 127
imp 526 89
all 527
imp 528 89
= 8 127
imp 530 89
all 531
imp 532 89
= 59 389
imp 534 89
all 535
imp 536 89
imp 533 537
imp 369 538
all 539
= 25 112
imp 541 89
all 542
imp 543 89
* 168 389
s 545
* 546 5
* 304 389
s 548
* 549 1
s 550
= 547 551
imp 552 89
all 553
imp 554 89
imp 555 89
all 556
imp 557 89
imp 219 558
imp 544 559
imp 540 560
imp 529 561
all 562
all 563
all 564
all 565
s 70
* 5 567
+ 568 1
* 17 569
s 570
s 69
* 572 567
= 571 573
all 574
all 575
all 576
= 59 112
imp 578 89
all 579
imp 580 89
imp 204 581
imp 369 582
all 583
= 7 112
imp 585 89
all 586
imp 587 89
* 6 127
s 589
* 590 1
* 304 127
s 592
* 593 17
s 594
= 591 595
imp 596 89
all 597
imp 598 89
imp 588 599
all 600
imp 601 89
all 602
imp 603 89
imp 584 604
imp 237 605
all 606
all 607
s 473
+ 518 5
* 609 610
+ 17 611
* 1 610
+ 613 17
* 614 304
+ 615 5
= 612 616
all 617
all 618
all 619
all 620
= 169 593
imp 622 89
all 623
imp 624 89
* 1 593
+ 626 17
= 389 627
imp 628 89
all 629
imp 630 89
imp 631 89
imp 625 632
imp 633 89
* 593 1
= 635 5
imp 636 89
all 637
imp 638 89
+ 389 5
= 640 627
imp 641 89
all 642
imp 643 89
imp 644 89
imp 625 645
imp 646 89
imp 639 647
imp 634 648
all 649
all 650
all 651
all 652
all 653
= 233 112
imp 655 89
all 656
imp 657 89
= 59 127
imp 659 89
all 660
imp 661 89
imp 337 662
imp 369 663
all 664
= 5 627
imp 666 89
all 667
imp 668 89
imp 669 89
imp 625 670
imp 671 89
= 169 389
imp 673 89
all 674
imp 675 89
* 168 260
s 677
= 7 678
imp 679 89
all 680
imp 681 89
v n7
* 1 678
+ 684 5
= 683 685
imp 686 89
all 687
imp 688 89
imp 689 89
imp 682 690
imp 691 89
= 112 685
imp 693 89
all 694
imp 695 89
imp 696 89
imp 682 697
imp 698 89
imp 692 699
imp 676 700
all 701
all 702
imp 703 89
imp 672 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 337 709
imp 665 710
imp 658 711
all 712
all 713
all 714
all 715
imp 279 533
all 717
all 718
all 719
all 720
+ 306 1
s 389
= 722 723
imp 724 89
all 725
imp 726 89
+ 307 112
= 728 389
* 306 1
+ 730 17
= 731 389
imp 732 204
imp 729 733
imp 727 734
all 735
all 736
all 737
all 738
all 739
all 740
= 169 304
imp 742 89
all 743
imp 744 89
+ 473 17
= 746 127
imp 747 89
all 748
imp 749 89
imp 750 89
imp 745 751
imp 752 89
= 474 127
imp 754 89
all 755
imp 756 89
imp 757 89
imp 472 758
imp 759 89
imp 760 104
imp 753 761
all 762
all 763
all 764
all 765
imp 279 495
all 767
all 768
all 769
all 770
= 7 593
imp 772 89
all 773
imp 774 89
+ 626 5
= 389 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 775 781
imp 782 89
imp 783 104
imp 634 784
all 785
all 786
all 787
all 788
all 789
= 128 5
imp 791 89
all 792
imp 793 89
* 168 127
s 795
= 7 796
imp 797 89
all 798
imp 799 89
* 1 796
+ 801 5
= 112 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 800 807
imp 808 89
imp 692 809
imp 676 810
all 811
all 812
imp 813 89
all 814
imp 815 89
imp 794 816
imp 457 817
imp 369 818
all 819
all 820
all 821
all 822
* 168 683
s 824
= 7 825
imp 826 89
all 827
imp 828 89
* 1 825
+ 830 5
= 280 831
imp 832 89
all 833
imp 834 89
imp 835 89
imp 829 836
imp 837 89
imp 838 279
imp 264 839
all 840
all 841
imp 842 89
imp 321 843
imp 844 89
imp 845 89
all 846
imp 847 89
imp 848 89
all 849
imp 850 89
all 851
all 852
all 853
all 854
* 168 280
s 856
= 7 857
imp 858 89
all 859
imp 860 89
v n9
* 1 857
+ 863 5
= 862 864
imp 865 89
all 866
imp 867 89
imp 868 89
imp 861 869
imp 870 89
imp 871 692
imp 676 872
all 873
all 874
= 169 112
imp 876 89
all 877
imp 878 89
= 389 802
imp 880 89
all 881
imp 882 89
imp 883 89
imp 800 884
imp 885 89
imp 886 692
imp 879 887
imp 875 888
all 889
all 890
all 891
all 892
all 893
all 894
all 895
* 5 683
s 897
+ 898 1
= 899 286
imp 900 89
all 901
imp 902 89
+ 291 897
= 127 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 903 909
imp 910 89
imp 279 911
imp 264 912
all 913
all 914
imp 915 322
imp 916 89
imp 917 89
imp 259 918
imp 919 89
imp 920 89
all 921
imp 922 89
imp 923 89
all 924
imp 925 89
s 260
= 169 927
imp 928 89
all 929
imp 930 89
imp 931 912
all 932
all 933
* 112 389
s 935
+ 936 1
s 306
* 938 5
s 939
= 937 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 935
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
imp 953 89
imp 934 954
imp 955 89
imp 956 89
imp 259 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 926 965
all 966
all 967
all 968
imp 926 89
all 970
imp 971 89
all 972
all 973
* 5 260
s 975
+ 976 1
= 977 286
imp 978 89
all 979
imp 980 89
+ 291 975
= 127 982
imp 983 89
all 984
imp 985 89
imp 986 89
imp 981 987
imp 988 89
imp 279 989
imp 388 990
all 991
all 992
= 305 246
imp 994 89
all 995
imp 996 89
+ 251 112
= 17 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 997 1003
imp 1004 89
imp 1005 89
imp 993 1006
imp 1007 89
imp 1008 89
imp 259 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
= 1 51
imp 1017 1018
all 1019
all 1020
= 305 940
imp 1022 89
all 1023
imp 1024 89
+ 945 112
= 17 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1025 1031
imp 1032 89
imp 1033 89
imp 934 1034
imp 1035 89
imp 1036 89
imp 259 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
= 169 683
imp 1046 89
all 1047
imp 1048 89
imp 1049 300
all 1050
all 1051
* 723 5
s 1053
= 305 1054
imp 1055 89
all 1056
imp 1057 89
* 1 1054
+ 1059 112
= 17 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
imp 1058 1065
imp 1066 89
imp 1067 89
imp 1052 1068
imp 1069 89
imp 1070 89
imp 259 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
* 1 112
= 5 1080
imp 1081 89
imp 1079 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 1045 1087
all 1088
all 1089
all 1090
= 722 1054
imp 1092 89
all 1093
imp 1094 89
+ 1059 127
= 17 1096
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
imp 1095 1101
imp 1102 89
imp 1103 89
imp 1052 1104
imp 1105 89
imp 1106 89
imp 259 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1079 104
imp 1115 1116
all 1117
all 1118
all 1119
all 1120
* 5 862
s 1122
+ 1123 1
= 1124 286
imp 1125 89
all 1126
imp 1127 89
+ 291 1122
= 127 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1128 1134
imp 1135 89
imp 279 1136
imp 264 1137
all 1138
all 1139
imp 1140 322
imp 1141 89
imp 1142 89
imp 259 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
+ 280 260
= 169 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 1137
all 1157
all 1158
* 389 112
s 1160
+ 1161 1
+ 260 127
s 1163
* 1164 5
s 1165
= 1162 1166
imp 1167 89
all 1168
imp 1169 89
* 1 1166
+ 1171 1160
= 17 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1170 1177
imp 1178 89
imp 1179 89
imp 1159 1180
imp 1181 89
imp 1182 89
imp 259 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1151 1191
all 1192
all 1193
imp 926 1194
all 1195
all 1196
all 1197
= 169 280
imp 1199 89
all 1200
imp 1201 89
imp 1202 1137
all 1203
all 1204
* 927 5
s 1206
= 722 1207
imp 1208 89
all 1209
imp 1210 89
* 1 1207
+ 1212 127
= 17 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 1211 1218
imp 1219 89
imp 1220 89
imp 1205 1221
imp 1222 89
imp 1223 89
imp 259 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1049 1137
all 1233
all 1234
imp 1235 1068
imp 1236 89
imp 1237 89
imp 259 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 380
imp 1232 1247
imp 132 1248
all 1249
all 1250
all 1251
all 1252
all 1253
imp 926 369
all 1255
all 1256
imp 369 1257
all 1258
= 233 389
imp 1260 89
all 1261
imp 1262 89
imp 1246 108
imp 1232 1264
imp 132 1265
imp 1263 1266
all 1267
all 1268
all 1269
all 1270
all 1271
= 228 389
imp 1273 89
all 1274
imp 1275 89
+ 389 1
= 1277 51
imp 1278 89
all 1279
imp 1280 89
= 17 0
imp 1281 1282
= 112 0
imp 1284 1282
v n10
* 5 1286
s 1287
+ 1288 1
= 1289 286
imp 1290 89
all 1291
imp 1292 89
+ 291 1287
= 127 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1293 1299
imp 1300 89
imp 279 1301
imp 1202 1302
all 1303
all 1304
= 305 1207
imp 1306 89
all 1307
imp 1308 89
+ 1212 112
= 17 1310
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
imp 1309 1315
imp 1316 89
imp 1317 89
imp 1305 1318
imp 1319 89
imp 1320 89
imp 259 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
= 8 389
imp 1330 89
all 1331
imp 1332 89
+ 723 1
= 1334 975
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
imp 1333 1339
imp 1340 89
imp 1341 89
imp 1329 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 529 1347
imp 1276 1348
imp 1349 89
imp 1285 1350
imp 1351 89
imp 1352 89
imp 1283 1353
imp 1354 89
= 305 17
imp 1356 89
all 1357
imp 1358 89
= 722 5
imp 1360 89
all 1361
imp 1362 89
imp 1151 1363
imp 1359 1364
imp 1355 1365
imp 529 1366
imp 1276 1367
all 1368
all 1369
all 1370
all 1371
all 1372
= 25 51
imp 1374 89
all 1375
imp 1376 89
imp 1377 191
= 0 0
imp 1379 191
= 228 17
imp 1381 89
all 1382
imp 1383 89
= 233 0
imp 1385 89
all 1386
imp 1387 89
= 8 0
imp 1389 89
all 1390
imp 1391 89
* 5 112
= 233 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1392 1398
imp 1399 89
imp 1400 89
imp 926 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
imp 1388 1406
imp 1384 1407
imp 1408 89
imp 1380 1409
imp 1410 89
imp 1411 89
imp 1378 1412
imp 1413 89
imp 1414 191
all 1415
all 1416
imp 359 191
imp 241 1418
all 1419
all 1420
all 1421
= 128 51
imp 1423 89
all 1424
imp 1425 89
imp 1426 243
imp 1282 243
= 228 127
imp 1429 89
all 1430
imp 1431 89
= 722 390
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 533 1437
imp 1438 89
imp 1439 89
imp 1246 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 658 1445
imp 1432 1446
imp 1447 89
imp 1428 1448
imp 1449 89
imp 1450 89
imp 1427 1451
imp 1452 89
imp 1426 191
imp 1282 191
imp 1151 1440
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 658 1460
imp 1432 1461
imp 1462 89
imp 1455 1463
imp 1464 89
imp 1465 89
imp 1454 1466
imp 1467 89
imp 1468 104
imp 1453 1469
all 1470
all 1471
all 1472
all 1473
= 228 51
imp 1475 89
all 1476
imp 1477 89
imp 1478 191
= 228 227
imp 1480 89
all 1481
imp 1482 89
* 5 227
s 1484
+ 1485 1
= 1486 286
imp 1487 89
all 1488
imp 1489 89
+ 291 1484
= 127 1491
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
imp 1490 1496
imp 1497 89
imp 279 1498
imp 264 1499
all 1500
all 1501
imp 1502 322
imp 1503 89
imp 1504 89
imp 259 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
= 722 1484
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
imp 533 1518
imp 1519 89
imp 1520 89
imp 1513 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 658 1526
imp 1483 1527
imp 1528 89
imp 1455 1529
imp 1530 89
imp 1531 89
imp 1479 1532
imp 1533 89
imp 1478 243
imp 1049 1499
all 1536
all 1537
imp 1538 1068
imp 1539 89
imp 1540 89
imp 259 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 1521
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 658 1554
imp 1483 1555
imp 1556 89
imp 1428 1557
imp 1558 89
imp 1559 89
imp 1535 1560
imp 1561 89
imp 1478 1282
imp 1202 1499
all 1564
all 1565
imp 1566 1318
imp 1567 89
imp 1568 89
imp 259 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
= 1334 1484
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1333 1582
imp 1583 89
imp 1584 89
imp 1577 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 529 1590
imp 1483 1591
imp 1592 89
imp 1285 1593
imp 1594 89
imp 1595 89
imp 1563 1596
imp 1597 89
imp 1284 191
imp 1513 1585
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 529 1604
imp 1483 1605
imp 1606 89
imp 1599 1607
imp 1608 89
imp 1609 89
imp 1479 1610
imp 1611 89
= 17 1
imp 1612 1613
imp 1598 1614
= 127 0
imp 1616 243
= 8 260
imp 1618 89
all 1619
imp 1620 89
+ 927 1
= 1622 1484
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1621 1627
imp 1628 89
imp 1629 89
imp 1549 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1263 1635
imp 1483 1636
imp 1637 89
imp 1617 1638
imp 1639 89
imp 1640 89
imp 1535 1641
imp 1642 89
imp 1616 191
imp 1513 1630
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1263 1649
imp 1483 1650
imp 1651 89
imp 1644 1652
imp 1653 89
imp 1654 89
imp 1479 1655
imp 1656 89
imp 1657 104
imp 1643 1658
all 1659
imp 1534 104
imp 1562 1661
all 1662
all 1663
hyp
spec 1473 227 1665
spec 1664 17 1666
spec 1660 5 1667
spec 1615 1 1668
mp 1562 1669 1665
mp 1534 1670 1665
intro 1671
intro 1672
gen 1673
gen 1674
gen 1675
intro 1676
imp 1426 89
imp 1282 89
imp 337 1613
imp 121 1680
spec 214 5 1665
spec 1681 1 1682
imp 219 89
spec 225 1 1665
spec 224 5 1685
imp 1281 191
imp 264 1302
all 1688
all 1689
imp 1690 322
imp 1691 89
imp 1692 89
imp 259 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1701 1342
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 529 1706
imp 1276 1707
imp 1708 89
imp 1599 1709
imp 1710 89
imp 1711 89
imp 1687 1712
imp 1713 89
imp 1714 1706
imp 529 1715
imp 1276 1716
= 228 260
imp 1718 89
all 1719
imp 1720 89
+ 260 1
= 1722 51
imp 1723 89
all 1724
imp 1725 89
imp 1726 191
v n11
* 5 1728
s 1729
+ 1730 1
= 1731 286
imp 1732 89
all 1733
imp 1734 89
+ 291 1729
= 127 1736
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1735 1741
imp 1742 89
imp 279 1743
imp 264 1744
all 1745
all 1746
imp 1747 322
imp 1748 89
imp 1749 89
imp 259 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
= 305 897
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 337 1763
imp 1764 89
imp 1765 89
imp 1758 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 237 1771
imp 1721 1772
imp 1773 89
imp 244 1774
imp 1775 89
imp 1776 89
imp 1727 1777
imp 1778 89
imp 1779 1771
imp 237 1780
imp 1721 1781
all 1782
spec 364 112 1665
spec 1783 17 1784
spec 1717 5 1785
mp 1432 1786 1665
mp 658 1787 1665
mp 1453 1788 1665
= 722 127
imp 1790 89
all 1791
imp 1792 89
spec 181 112 1665
= 1334 17
imp 1795 89
all 1796
imp 1797 89
= 1334 5
imp 1799 89
all 1800
imp 1801 89
imp 108 1802
imp 1798 1803
= 1622 17
imp 1805 89
all 1806
imp 1807 89
= 1622 5
imp 1809 89
all 1810
imp 1811 89
imp 108 1812
imp 1808 1813
all 1814
spec 125 304 1665
spec 1815 1 1816
spec 1804 112 1817
imp 1281 243
imp 1284 243
imp 1049 1302
all 1821
all 1822
imp 1823 1068
imp 1824 89
imp 1825 89
imp 259 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 1342
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 529 1839
imp 1276 1840
imp 1841 89
imp 1820 1842
imp 1843 89
imp 1844 89
imp 1819 1845
imp 1846 89
imp 1726 1282
imp 1616 1282
imp 1202 1744
all 1850
all 1851
imp 1852 1318
imp 1853 89
imp 1854 89
imp 259 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
= 1622 897
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
imp 1621 1868
imp 1869 89
imp 1870 89
imp 1863 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1263 1876
imp 1721 1877
imp 1878 89
imp 1849 1879
imp 1880 89
imp 1881 89
imp 1848 1882
imp 1883 89
= 305 127
imp 1885 89
all 1886
imp 1887 89
imp 1329 1802
imp 1888 1889
imp 1884 1890
imp 1263 1891
imp 1721 1892
= 228 683
imp 1894 89
all 1895
imp 1896 89
= 233 260
imp 1898 89
all 1899
imp 1900 89
+ 683 1
= 1902 51
imp 1903 89
all 1904
imp 1905 89
imp 1906 1284
= 389 0
imp 1908 1284
= 169 862
imp 1910 89
all 1911
imp 1912 89
v n12
* 5 1914
s 1915
+ 1916 1
= 1917 286
imp 1918 89
all 1919
imp 1920 89
+ 291 1915
= 127 1922
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 1921 1927
imp 1928 89
imp 279 1929
imp 1913 1930
all 1931
all 1932
s 683
* 1934 5
s 1935
= 305 1936
imp 1937 89
all 1938
imp 1939 89
* 1 1936
+ 1941 112
= 17 1942
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
imp 1940 1947
imp 1948 89
imp 1949 89
imp 1933 1950
imp 1951 89
imp 1952 89
imp 259 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
= 8 683
imp 1962 89
all 1963
imp 1964 89
+ 1934 1
= 1966 281
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
imp 1965 1971
imp 1972 89
imp 1973 89
imp 1961 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1901 1979
imp 1897 1980
imp 1981 89
imp 1909 1982
imp 1983 89
imp 1984 89
imp 1907 1985
imp 1986 89
= 722 17
imp 1988 89
all 1989
imp 1990 89
imp 1758 1812
imp 1991 1992
imp 1987 1993
imp 1901 1994
imp 1897 1995
all 1996
= 228 280
imp 1998 89
all 1999
imp 2000 89
= 233 683
imp 2002 89
all 2003
imp 2004 89
+ 280 1
= 2006 51
imp 2007 89
all 2008
imp 2009 89
imp 2010 1282
= 260 0
imp 2012 1282
v n13
* 5 2014
s 2015
+ 2016 1
= 2017 286
imp 2018 89
all 2019
imp 2020 89
+ 291 2015
= 127 2022
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 2021 2027
imp 2028 89
imp 279 2029
imp 1202 2030
all 2031
all 2032
imp 2033 1318
imp 2034 89
imp 2035 89
imp 259 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
= 8 280
imp 2045 89
all 2046
imp 2047 89
s 280
+ 2049 1
= 2050 1122
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
imp 2048 2055
imp 2056 89
imp 2057 89
imp 2044 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2005 2063
imp 2001 2064
imp 2065 89
imp 2013 2066
imp 2067 89
imp 2068 89
imp 2011 2069
imp 2070 89
imp 264 1930
all 2072
all 2073
imp 2074 322
imp 2075 89
imp 2076 89
imp 259 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
= 1966 5
imp 2086 89
all 2087
imp 2088 89
imp 2085 2089
imp 1359 2090
imp 2071 2091
imp 2005 2092
imp 2001 2093
all 2094
all 2095
= 228 862
imp 2097 89
all 2098
imp 2099 89
+ 862 1
= 2101 51
imp 2102 89
all 2103
imp 2104 89
imp 2105 1282
v n14
* 5 2107
s 2108
+ 2109 1
= 2110 286
imp 2111 89
all 2112
imp 2113 89
+ 291 2108
= 127 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 2114 2120
imp 2121 89
imp 279 2122
imp 1202 2123
all 2124
all 2125
imp 2126 1318
imp 2127 89
imp 2128 89
imp 259 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
= 1334 1287
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 1333 2142
imp 2143 89
imp 2144 89
imp 2137 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 529 2150
imp 2100 2151
imp 2152 89
imp 1285 2153
imp 2154 89
imp 2155 89
imp 2106 2156
imp 2157 89
imp 264 2030
all 2159
all 2160
imp 2161 322
imp 2162 89
imp 2163 89
imp 259 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 1363
imp 1359 2173
imp 2158 2174
imp 529 2175
imp 2100 2176
all 2177
all 2178
all 2179
spec 1372 127 1665
spec 2180 112 2181
spec 2096 5 2182
spec 1997 17 2183
spec 1893 1 2184
mp 1276 2185 1665
mp 529 2186 1665
mp 1847 2187 1665
mp 879 2188 1665
mp 1246 2189 1665
mp 1363 1818 2190
mp 533 2191 1665
mp 1793 1794 2192
intro 2193
mp 1436 1665 1665
intro 2195
intro 2196
mp 1438 1665 2197
intro 2198
dne 2199
mp 1436 2194 2200
intro 2201
mp 533 1665 1665
intro 2203
intro 2204
mp 1438 1665 2205
intro 2206
dne 2207
mp 533 2202 2208
intro 2209
mp 1439 1665 1665
intro 2211
intro 2212
mp 1441 1665 2213
intro 2214
dne 2215
mp 1439 2210 2216
intro 2217
mp 1246 1665 1665
intro 2219
intro 2220
mp 1441 1665 2221
intro 2222
dne 2223
mp 1246 2218 2224
intro 2225
mp 1442 2226 1665
mp 89 1665 2227
intro 2228
gen 2229
mp 1444 1789 2230
intro 2231
dne 2232
intro 2233
mp 1684 1686 2234
mp 108 1683 2235
= 305 5
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
imp 2241 337
spec 225 5 1665
spec 2242 1 2243
spec 1717 1 1785
mp 1432 2245 1665
mp 658 2246 1665
mp 1468 2247 1665
imp 1726 1284
imp 1616 1284
imp 1913 1744
all 2251
all 2252
imp 2253 1950
imp 2254 89
imp 2255 89
imp 259 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 1871
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 1263 2269
imp 1721 2270
imp 2271 89
imp 2250 2272
imp 2273 89
imp 2274 89
imp 2249 2275
imp 2276 89
= 722 112
imp 2278 89
all 2279
imp 2280 89
imp 1834 1802
imp 2281 2282
imp 2277 2283
imp 1263 2284
imp 1721 2285
imp 1906 1616
imp 1908 1616
= 169 1286
imp 2289 89
all 2290
imp 2291 89
imp 2292 1930
all 2293
all 2294
* 2049 5
s 2296
= 305 2297
imp 2298 89
all 2299
imp 2300 89
* 1 2297
+ 2302 112
= 17 2303
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
imp 2301 2308
imp 2309 89
imp 2310 89
imp 2295 2311
imp 2312 89
imp 2313 89
imp 259 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 1974
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 1901 2327
imp 1897 2328
imp 2329 89
imp 2288 2330
imp 2331 89
imp 2332 89
imp 2287 2333
imp 2334 89
imp 1798 1992
imp 2335 2336
imp 1901 2337
imp 1897 2338
all 2339
spec 2096 17 2182
spec 2340 5 2341
spec 2286 1 2342
mp 1276 2343 1665
mp 529 2344 1665
mp 1355 2345 1665
mp 1359 2346 1665
mp 1151 2347 1665
mp 1363 1818 2348
mp 533 2349 1665
mp 1793 1794 2350
intro 2351
mp 1436 2352 2200
intro 2353
mp 533 2354 2208
intro 2355
mp 1456 1665 2213
intro 2357
dne 2358
mp 1439 2356 2359
intro 2360
mp 1151 1665 1665
intro 2362
intro 2363
mp 1456 1665 2364
intro 2365
dne 2366
mp 1151 2361 2367
intro 2368
mp 1457 2369 1665
mp 89 1665 2370
intro 2371
gen 2372
mp 1459 2248 2373
intro 2374
dne 2375
intro 2376
mp 223 2244 2377
mp 204 2236 2378
intro 2379
= 0 17
imp 2381 89
= 2 112
imp 2383 89
all 2384
imp 2385 89
= 0 1
imp 2387 89
imp 2388 369
imp 97 2389
spec 210 0 1665
spec 2390 17 2391
spec 97 17 1665
mp 2386 2392 2393
refl 0
law 2395
subst 191 0 17 1665 2396
mp 1282 1665 2397
intro 2398
mp 2382 2394 2399
mp 658 2380 2400
intro 2401
= 1277 5
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
= 7 389
imp 2408 89
all 2409
imp 2410 89
imp 2407 2411
spec 221 112 1665
spec 2412 51 2413
mp 1678 2414 1665
mp 1432 2402 2415
mp 104 1665 2416
intro 2417
= 1 5
= 233 390
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
imp 1392 2424
imp 2425 89
imp 2426 89
imp 1151 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 1388 2432
imp 1432 2433
imp 2434 89
imp 1380 2435
imp 2436 89
imp 2437 89
imp 1454 2438
imp 2439 89
= 233 975
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
imp 1392 2445
imp 2446 89
imp 2447 89
imp 1701 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 1388 2453
imp 1276 2454
imp 2455 89
imp 1380 2456
imp 2457 89
imp 2458 89
imp 1687 2459
imp 2460 89
imp 2461 191
spec 1416 112 1665
spec 2462 1 2463
imp 191 243
= 169 975
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 204 2470
imp 2471 89
imp 2472 89
imp 1834 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 369 2478
imp 1276 2479
imp 2480 89
imp 2465 2481
imp 2482 89
imp 2483 89
imp 1819 2484
imp 2485 89
subst 2486 17 0 1665 1665
mp 2440 2464 2487
refl 1
law 2489
subst 2419 1 0 2488 2490
imp 1379 243
imp 1246 2427
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 1388 2497
imp 1432 2498
imp 2499 89
imp 2492 2500
imp 2501 89
imp 2502 89
imp 1427 2503
imp 2504 89
spec 2462 5 2463
imp 191 1282
imp 1329 2473
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 369 2512
imp 1276 2513
imp 2514 89
imp 2507 2515
imp 2516 89
imp 2517 89
imp 1283 2518
imp 2519 89
subst 2520 17 0 1665 1665
mp 2505 2506 2521
subst 1613 0 1 2491 2522
mp 104 1665 2523
intro 2524
mp 1679 2418 2525
intro 2526
dne 2527
mp 104 1665 2528
intro 2529
imp 1714 191
imp 1281 2531
imp 1779 191
imp 1726 2533
all 2534
spec 1421 112 1665
spec 2535 17 2536
spec 2532 1 2537
mp 1426 2538 1665
mp 1468 2539 1665
subst 2419 1 0 2540 2490
spec 2532 5 2537
mp 1426 2542 1665
mp 1453 2543 1665
subst 1613 0 1 2541 2544
mp 104 1665 2545
intro 2546
mp 1678 2530 2547
intro 2548
dne 2549
intro 2550
intro 2551
gen 2552
gen 2553
gen 2554
gen 2555
mp 1474 1677 2556
intro 2557
mp 242 1665 1665
intro 2559
intro 2560
mp 358 1665 2561
intro 2562
dne 2563
mp 241 2564 1665
intro 2565
intro 2566
gen 2567
gen 2568
gen 2569
mp 1422 2558 2570
intro 2571
mp 1411 1665 1665
intro 2573
intro 2574
mp 1413 1665 2575
intro 2576
dne 2577
mp 1380 1665 1665
intro 2579
intro 2580
mp 1410 2578 2581
intro 2582
dne 2583
mp 1379 2584 2396
intro 2585
gen 2586
gen 2587
mp 1417 2572 2588
intro 2589
imp 1758 1871
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 1263 2595
imp 1721 2596
imp 2597 89
imp 1644 2598
imp 2599 89
imp 2600 89
imp 1727 2601
imp 2602 89
imp 2603 2595
imp 1263 2604
imp 1721 2605
imp 1906 191
= 305 281
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
imp 337 2612
imp 2613 89
imp 2614 89
imp 2085 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 237 2620
imp 1897 2621
imp 2622 89
imp 244 2623
imp 2624 89
imp 2625 89
imp 2607 2626
imp 2627 89
imp 2628 2620
imp 237 2629
imp 1897 2630
all 2631
spec 364 127 1665
spec 2632 112 2633
spec 2606 17 2634
mp 1276 2635 1665
mp 529 2636 1665
mp 1355 2637 1665
+ 975 1
= 2639 17
imp 2640 89
all 2641
imp 2642 89
* 17 683
= 1622 2644
imp 2645 89
all 2646
imp 2647 89
+ 2644 1
= 2649 5
imp 2650 89
all 2651
imp 2652 89
imp 2653 1812
imp 2648 2654
= 1966 17
imp 2656 89
all 2657
imp 2658 89
imp 108 2089
imp 2659 2660
all 2661
* 1 389
spec 125 306 1665
spec 2662 2663 2664
spec 2655 5 2665
mp 1338 2666 1665
imp 1823 1104
imp 2668 89
imp 2669 89
imp 259 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
= 169 2049
imp 2679 89
all 2680
imp 2681 89
imp 2682 1302
all 2683
all 2684
* 112 280
s 2686
+ 2687 1
s 927
* 2689 5
s 2690
= 2688 2691
imp 2692 89
all 2693
imp 2694 89
* 1 2691
+ 2696 2686
= 17 2697
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 2695 2702
imp 2703 89
imp 2704 89
imp 2685 2705
imp 2706 89
imp 2707 89
imp 259 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
= 1334 127
imp 2717 89
all 2718
imp 2719 89
s 862
= 169 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 1744
all 2726
all 2727
* 127 862
s 2729
+ 2730 1
s 1934
* 2732 5
s 2733
= 2731 2734
imp 2735 89
all 2736
imp 2737 89
* 1 2734
+ 2739 2729
= 17 2740
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 2738 2745
imp 2746 89
imp 2747 89
imp 2728 2748
imp 2749 89
imp 2750 89
imp 259 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 1863 2653
imp 2759 2760
imp 2720 2761
imp 2005 2762
= 233 280
imp 2764 89
all 2765
imp 2766 89
= 1622 389
imp 2768 89
all 2769
imp 2770 89
s 1286
= 169 2772
imp 2773 89
all 2774
imp 2775 89
imp 2776 1930
all 2777
all 2778
s 2049
* 2780 5
s 2781
= 722 2782
imp 2783 89
all 2784
imp 2785 89
* 1 2782
+ 2787 127
= 17 2788
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 2786 2793
imp 2794 89
imp 2795 89
imp 2779 2796
imp 2797 89
imp 2798 89
imp 259 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 1961 108
imp 2807 2808
imp 2771 2809
imp 2767 2810
all 2811
= 233 862
imp 2813 89
all 2814
imp 2815 89
= 1966 112
imp 2817 89
all 2818
imp 2819 89
s 1728
= 169 2821
imp 2822 89
all 2823
imp 2824 89
imp 2825 2030
all 2826
all 2827
s 2721
* 2829 5
s 2830
= 722 2831
imp 2832 89
all 2833
imp 2834 89
* 1 2831
+ 2836 127
= 17 2837
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
imp 2835 2842
imp 2843 89
imp 2844 89
imp 2828 2845
imp 2846 89
imp 2847 89
imp 259 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 1049 2030
all 2857
all 2858
imp 2859 1068
imp 2860 89
imp 2861 89
imp 259 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 108
imp 2856 2871
imp 2820 2872
imp 2816 2873
all 2874
all 2875
= 233 1286
imp 2877 89
all 2878
imp 2879 89
imp 2126 1221
imp 2881 89
imp 2882 89
imp 259 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
imp 1049 2123
all 2892
all 2893
imp 2894 1068
imp 2895 89
imp 2896 89
imp 259 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2905 108
imp 2891 2906
imp 132 2907
imp 2880 2908
all 2909
all 2910
all 2911
spec 1271 389 1665
spec 2912 304 2913
spec 2876 17 2914
spec 2812 2663 2915
spec 2763 5 2916
= 233 227
imp 2918 89
all 2919
imp 2920 89
= 228 5
imp 2922 89
all 2923
imp 2924 89
imp 2925 369
imp 2921 2926
imp 108 369
imp 237 2928
all 2929
spec 125 51 1665
spec 2930 227 2931
spec 2927 389 2932
spec 102 51 1665
mp 2921 2933 2934
mp 1721 2935 1665
mp 1901 2917 2936
mp 2281 2937 1665
* 112 862
s 2939
+ 2940 1
= 2941 2734
imp 2942 89
all 2943
imp 2944 89
+ 2739 2939
= 17 2946
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
imp 2945 2951
imp 2952 89
imp 2953 89
imp 2728 2954
imp 2955 89
imp 2956 89
imp 259 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2264 2965
imp 931 1930
all 2967
all 2968
* 112 1286
s 2970
+ 2971 1
= 2972 940
imp 2973 89
all 2974
imp 2975 89
+ 945 2970
= 17 2977
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 2976 2982
imp 2983 89
imp 2984 89
imp 2969 2985
imp 2986 89
imp 2987 89
imp 259 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2085 2996
all 2997
spec 968 389 1665
spec 2998 112 2999
spec 2966 1 3000
mp 1329 3001 1665
mp 2716 2938 3002
mp 2678 3003 1665
mp 2643 2667 3004
intro 3005
mp 1338 1665 1665
intro 3007
intro 3008
mp 1340 1665 3009
intro 3010
dne 3011
mp 1338 3006 3012
intro 3013
mp 1333 1665 1665
intro 3015
intro 3016
mp 1340 1665 3017
intro 3018
dne 3019
mp 1333 3014 3020
intro 3021
mp 1341 1665 1665
intro 3023
intro 3024
mp 1343 1665 3025
intro 3026
dne 3027
mp 1341 3022 3028
intro 3029
mp 1329 1665 1665
intro 3031
intro 3032
mp 1343 1665 3033
intro 3034
dne 3035
mp 1329 3030 3036
intro 3037
mp 1344 3038 1665
mp 1798 1665 3039
intro 3040
gen 3041
mp 1346 2638 3042
intro 3043
dne 3044
intro 3045
intro 3046
intro 3047
intro 3048
intro 3049
gen 3050
gen 3051
gen 3052
gen 3053
gen 3054
mp 1373 2590 3055
intro 3056
= 435 5
imp 3058 89
all 3059
imp 3060 89
imp 192 121
imp 3061 3062
spec 383 5 1665
spec 3063 1 3064
= 1277 127
imp 3066 89
all 3067
imp 3068 89
imp 1913 1302
all 3070
all 3071
= 1334 1936
imp 3073 89
all 3074
imp 3075 89
+ 1941 389
= 17 3077
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
imp 3076 3082
imp 3083 89
imp 3084 89
imp 3072 3085
imp 3086 89
imp 3087 89
imp 259 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 1329 3061
imp 3096 3097
imp 3069 3098
= 1722 389
imp 3100 89
all 3101
imp 3102 89
imp 2292 1744
all 3104
all 3105
= 722 2297
imp 3107 89
all 3108
imp 3109 89
+ 2302 127
= 17 3111
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
imp 3110 3116
imp 3117 89
imp 3118 89
imp 3106 3119
imp 3120 89
imp 3121 89
imp 259 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 2264 380
imp 3130 3131
imp 3103 3132
all 3133
= 1902 112
imp 3135 89
all 3136
imp 3137 89
= 169 1728
imp 3139 89
all 3140
imp 3141 89
imp 3142 1930
all 3143
all 3144
* 2721 5
s 3146
= 722 3147
imp 3148 89
all 3149
imp 3150 89
* 1 3147
+ 3152 127
= 17 3153
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
imp 3151 3158
imp 3159 89
imp 3160 89
imp 3145 3161
imp 3162 89
imp 3163 89
imp 259 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 1049 1930
all 3173
all 3174
imp 3175 1068
imp 3176 89
imp 3177 89
imp 259 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 3186 380
imp 3172 3187
imp 3138 3188
all 3189
all 3190
imp 2033 1221
imp 3192 89
imp 3193 89
imp 259 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 2870 380
imp 3202 3203
imp 132 3204
all 3205
all 3206
all 3207
spec 1253 127 1665
spec 3208 112 3209
spec 3191 17 3210
spec 3134 5 3211
spec 3099 1 3212
mp 132 3213 1665
mp 1232 3214 1665
mp 1246 3215 1665
mp 380 3065 3216
imp 369 2388
spec 189 0 1665
spec 3218 1 3219
imp 1329 369
imp 1758 369
all 3222
spec 1258 127 1665
mp 1263 3224 1665
spec 3223 17 3225
spec 3221 1 3226
mp 1246 3227 1665
mp 369 3220 3228
subst 2419 1 0 1665 2490
mp 2387 3229 3230
intro 3231
mp 192 3217 3232
intro 3233
intro 3234
intro 3235
intro 3236
gen 3237
gen 3238
gen 3239
gen 3240
gen 3241
mp 1272 3057 3242
intro 3243
imp 1045 369
all 3245
imp 1256 3246
all 3247
imp 1017 369
all 3249
ind 1256
imp 388 912
all 3252
all 3253
imp 3254 1006
imp 3255 89
imp 3256 89
imp 259 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 1018
spec 1020 5 1665
spec 3266 1 3267
mp 1017 3268 1665
subst 2419 1 51 3269 2490
spec 92 51 1665
subst 369 51 1 3270 3271
intro 3272
gen 3273
mp 3250 3251 3274
= 169 1934
imp 3276 89
all 3277
imp 3278 89
imp 3279 300
all 3280
all 3281
s 723
* 3283 5
s 3284
= 305 3285
imp 3286 89
all 3287
imp 3288 89
* 1 3285
+ 3290 112
= 17 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3289 3296
imp 3297 89
imp 3298 89
imp 3282 3299
imp 3300 89
imp 3301 89
imp 259 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 1205 1318
imp 3311 89
imp 3312 89
imp 259 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
* 1 127
= 5 3322
imp 3323 89
imp 3321 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3310 3329
imp 931 1137
all 3331
all 3332
imp 3333 1034
imp 3334 89
imp 3335 89
imp 259 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
= 5 2663
imp 3345 89
imp 1834 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3344 3351
all 3352
spec 1090 17 1665
spec 3353 5 3354
spec 3330 1 3355
mp 1045 3356 1665
= 1 17
mp 1081 1665 1665
intro 3359
intro 3360
mp 1083 1665 3361
intro 3362
dne 3363
refl 5
law 3365
subst 3358 5 1080 3364 3366
spec 433 1 1665
spec 432 112 3368
imp 3321 369
spec 3370 1 1665
mp 1079 1665 1665
intro 3372
intro 3373
mp 1083 1665 3374
intro 3375
dne 3376
mp 1079 3371 3377
mp 369 3369 3378
mp 529 3379 1665
subst 369 1080 5 3367 3380
mp 237 1665 3381
intro 3382
gen 3383
mp 1086 3357 3384
intro 3385
dne 3386
intro 3387
gen 3388
intro 3389
gen 3390
mp 3248 3275 3391
intro 3392
gen 3393
mp 1259 3244 3394
intro 3395
imp 1758 89
all 3397
imp 2085 89
all 3399
imp 3400 89
spec 973 389 1665
spec 3401 1 3402
* 127 1
= 3404 112
imp 3405 89
all 3406
imp 3407 89
* 389 1
= 3409 5
imp 3410 89
all 3411
imp 3412 89
imp 2253 3085
imp 3414 89
imp 3415 89
imp 259 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
* 260 112
s 3425
+ 3426 1
= 3427 1936
imp 3428 89
all 3429
imp 3430 89
+ 1941 3425
= 17 3432
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
imp 3431 3437
imp 3438 89
imp 3439 89
imp 2253 3440
imp 3441 89
imp 3442 89
imp 259 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
* 683 127
s 3452
+ 3453 1
= 3454 2297
imp 3455 89
all 3456
imp 3457 89
+ 2302 3452
= 17 3459
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
imp 3458 3464
imp 3465 89
imp 3466 89
imp 2295 3467
imp 3468 89
imp 3469 89
imp 259 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
* 127 5
= 3479 1
imp 2322 3480
imp 3478 3481
imp 3142 2030
all 3483
all 3484
imp 3485 3161
imp 3486 89
imp 3487 89
imp 259 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
= 305 3147
imp 3497 89
all 3498
imp 3499 89
+ 3152 112
= 17 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 3500 3506
imp 3507 89
imp 3508 89
imp 3485 3509
imp 3510 89
imp 3511 89
imp 259 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 104
imp 3496 3521
all 3522
imp 2894 1104
imp 3524 89
imp 3525 89
imp 259 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 2905 104
imp 3534 3535
all 3536
all 3537
spec 1120 260 1665
spec 3538 127 3539
spec 3523 435 3540
spec 3482 17 3541
imp 676 1930
all 3543
all 3544
* 304 5
s 3546
= 3454 3547
imp 3548 89
all 3549
imp 3550 89
* 1 3547
+ 3552 3452
= 17 3553
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 3551 3558
imp 3559 89
imp 3560 89
imp 3545 3561
imp 3562 89
imp 3563 89
imp 259 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
+ 1728 683
= 169 3573
imp 3574 89
all 3575
imp 3576 89
imp 3577 1930
all 3578
all 3579
* 683 112
s 3581
+ 3582 1
+ 862 389
s 3584
* 3585 5
s 3586
= 3583 3587
imp 3588 89
all 3589
imp 3590 89
* 1 3587
+ 3592 3581
= 17 3593
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
imp 3591 3598
imp 3599 89
imp 3600 89
imp 3580 3601
imp 3602 89
imp 3603 89
imp 259 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 3186 3612
+ 1914 260
= 169 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 2030
all 3619
all 3620
* 280 112
s 3622
+ 3623 1
+ 1286 127
s 3625
* 3626 5
s 3627
= 3624 3628
imp 3629 89
all 3630
imp 3631 89
* 1 3628
+ 3633 3622
= 17 3634
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
imp 3632 3639
imp 3640 89
imp 3641 89
imp 3621 3642
imp 3643 89
imp 3644 89
imp 259 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 2172 3653
all 3654
= 1622 2297
imp 3656 89
all 3657
imp 3658 89
+ 2302 260
= 17 3660
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
imp 3659 3665
imp 3666 89
imp 3667 89
imp 3106 3668
imp 3669 89
imp 3670 89
imp 259 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3145 3509
imp 3680 89
imp 3681 89
imp 259 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 264 2123
all 3691
all 3692
imp 3693 322
imp 3694 89
imp 3695 89
imp 259 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
+ 2014 260
= 169 3705
imp 3706 89
all 3707
imp 3708 89
imp 3709 2123
all 3710
all 3711
+ 1728 127
s 3713
* 3714 5
s 3715
= 1162 3716
imp 3717 89
all 3718
imp 3719 89
* 1 3716
+ 3721 1160
= 17 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 3720 3727
imp 3728 89
imp 3729 89
imp 3712 3730
imp 3731 89
imp 3732 89
imp 259 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3704 3741
all 3742
all 3743
imp 3690 3744
v n15
* 5 3746
s 3747
+ 3748 1
= 3749 286
imp 3750 89
all 3751
imp 3752 89
+ 291 3747
= 127 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3753 3759
imp 3760 89
imp 279 3761
imp 264 3762
all 3763
all 3764
imp 3765 322
imp 3766 89
imp 3767 89
imp 259 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 1156 3762
all 3777
all 3778
imp 3779 1180
imp 3780 89
imp 3781 89
imp 259 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3776 3790
all 3791
all 3792
imp 2172 3793
all 3794
spec 1197 260 1665
spec 3795 389 3796
spec 3745 112 3797
mp 3679 3798 1665
spec 3655 5 3799
spec 3613 1 3800
mp 1758 3801 1665
subst 3572 640 127 1665 3802
mp 3451 3542 3803
mp 3424 3804 1665
= 435 435
= 3404 3479
imp 3807 89
spec 3808 1 1665
refl 435
law 3810
mp 3806 3809 3811
intro 3812
subst 3413 435 17 3805 3813
mp 3408 1665 3814
intro 3815
gen 3816
mp 3398 3403 3817
intro 3818
dne 3819
mp 439 1665 3820
intro 3821
gen 3822
mp 131 1665 3823
intro 3824
dne 3825
intro 3826
intro 3827
intro 3828
gen 3829
gen 3830
gen 3831
gen 3832
gen 3833
mp 1254 3396 3834
intro 3835
+ 280 927
= 169 3837
imp 3838 89
all 3839
imp 3840 89
imp 3841 1137
all 3842
all 3843
+ 260 306
s 3845
* 3846 5
s 3847
= 1162 3848
imp 3849 89
all 3850
imp 3851 89
* 1 3848
+ 3853 1160
= 17 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 3852 3859
imp 3860 89
imp 3861 89
imp 3844 3862
imp 3863 89
imp 3864 89
imp 259 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3344 3873
all 3874
imp 1193 3875
all 3876
imp 388 300
all 3878
all 3879
imp 3880 1006
imp 3881 89
imp 3882 89
imp 259 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
+ 683 0
= 169 3892
imp 3893 89
all 3894
imp 3895 89
imp 3896 300
all 3897
all 3898
* 127 112
s 3900
+ 3901 1
+ 389 0
s 3903
* 3904 5
s 3905
= 3902 3906
imp 3907 89
all 3908
imp 3909 89
* 1 3906
+ 3911 3900
= 17 3912
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
imp 3910 3917
imp 3918 89
imp 3919 89
imp 3899 3920
imp 3921 89
imp 3922 89
imp 259 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3891 3931
all 3932
ind 1193
+ 280 0
= 169 3935
imp 3936 89
all 3937
imp 3938 89
imp 3939 1137
all 3940
all 3941
+ 260 0
s 3943
* 3944 5
s 3945
= 305 3946
imp 3947 89
all 3948
imp 3949 89
* 1 3946
+ 3951 112
= 17 3952
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
imp 3950 3957
imp 3958 89
imp 3959 89
imp 3942 3960
imp 3961 89
imp 3962 89
imp 259 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
= 1 69
= 70 17
imp 388 1137
all 3974
all 3975
imp 3976 1006
imp 3977 89
imp 3978 89
imp 259 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3987 1018
spec 1020 112 1665
spec 3988 1 3989
mp 3891 3990 1665
subst 2419 1 51 3991 2490
spec 53 5 1665
subst 3973 51 1 3992 3993
refl 59
law 3995
subst 3972 59 5 3994 3996
imp 676 1137
all 3998
all 3999
= 1334 3547
imp 4001 89
all 4002
imp 4003 89
+ 3552 389
= 17 4005
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
imp 4004 4010
imp 4011 89
imp 4012 89
imp 4000 4013
imp 4014 89
imp 4015 89
imp 259 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
+ 17 0
+ 112 0
= 1 4026
add0 17
law 4028
refl 4025
law 4030
subst 4027 4025 17 4029 4031
subst 4024 17 4025 4032 1665
subst 3971 5 59 3997 4033
intro 4034
gen 4035
mp 3933 3934 4036
imp 3279 1302
all 4038
all 4039
imp 4040 3299
imp 4041 89
imp 4042 89
imp 259 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
* 1 260
= 5 4052
imp 4053 89
imp 1863 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4051 4059
imp 931 1744
all 4061
all 4062
imp 4063 1034
imp 4064 89
imp 4065 89
imp 259 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
* 1 683
= 5 4075
imp 4076 89
imp 3186 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4074 4082
all 4083
spec 1090 127 1665
spec 4084 5 4085
spec 4060 1 4086
mp 3344 4087 1665
+ 862 1934
= 169 4089
imp 4090 89
all 4091
imp 4092 89
imp 4093 1302
all 4094
all 4095
* 260 127
s 4097
+ 4098 1
+ 683 723
s 4100
* 4101 5
s 4102
= 4099 4103
imp 4104 89
all 4105
imp 4106 89
* 1 4103
+ 4108 4097
= 17 4109
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
imp 4107 4114
imp 4115 89
imp 4116 89
imp 4096 4117
imp 4118 89
imp 4119 89
imp 259 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
+ 1286 2049
= 169 4129
imp 4130 89
all 4131
imp 4132 89
imp 4133 1744
all 4134
all 4135
s 3837
* 4137 5
s 4138
= 305 4139
imp 4140 89
all 4141
imp 4142 89
* 1 4139
+ 4144 112
= 17 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
imp 4143 4150
imp 4151 89
imp 4152 89
imp 4136 4153
imp 4154 89
imp 4155 89
imp 259 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
* 435 389
* 3479 260
= 4166 1
* 112 2663
* 127 975
= 4169 3404
subst 3358 5 2663 1665 3366
refl 4168
law 4172
subst 4170 2663 5 4171 4173
* 1 935
= 1 4169
= 4169 1
* 1080 389
* 338 1
* 5 3404
= 4179 4180
spec 86 1 1665
spec 85 112 4182
spec 4181 389 4183
= 4166 4052
= 3404 3322
spec 66 112 1665
spec 4186 1 4187
refl 4165
law 4189
subst 4185 435 1080 4188 4190
= 1 4166
* 3479 1
* 127 59
= 4193 4194
* 389 5
* 4196 1
* 389 59
= 4197 4198
all 4199
spec 86 112 1665
spec 4200 1 4201
spec 4195 389 4202
subst 4192 4165 4168 4203 4190
subst 4177 4165 4178 4191 4204
subst 4177 4178 4175 4184 4205
subst 4176 4168 4175 4206 4173
subst 4167 4178 4175 4184 4191
subst 4167 4175 4168 4207 4208
subst 4167 4168 148 4174 4209
imp 676 1744
all 4211
all 4212
* 3452 862
s 4214
+ 4215 1
= 4216 3547
imp 4217 89
all 4218
imp 4219 89
+ 3552 4214
= 17 4221
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
imp 4220 4226
imp 4227 89
imp 4228 89
imp 4213 4229
imp 4230 89
imp 4231 89
imp 259 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
s 133
+ 127 168
+ 389 112
s 4243
= 4244 1
+ 17 127
+ 51 4246
+ 389 304
= 1 4248
= 4248 1
+ 51 17
+ 127 4251
+ 51 112
+ 389 4253
= 4254 1
+ 51 133
+ 51 4243
= 4257 233
+ 1 389
= 1277 4259
spec 15 127 1665
spec 4260 17 4261
refl 4256
law 4263
subst 4258 133 4246 4262 4264
+ 389 233
+ 51 1277
= 4266 4267
+ 260 8
+ 5 1722
= 4269 4270
all 4271
spec 34 127 1665
spec 4272 51 4273
spec 4268 17 4274
subst 4255 4256 4247 4265 4275
= 4248 1277
= 304 1
+ 17 51
+ 1 112
= 113 4280
spec 15 17 1665
spec 4281 51 4282
+ 112 51
= 1 4284
= 4284 1
s 4025
s 4026
= 4288 193
refl 4287
law 4290
subst 4289 4025 17 4029 4291
addS 17 0
law 4293
subst 4286 4287 168 4292 4294
refl 4279
law 4296
subst 4285 4279 168 4295 4297
subst 4278 4279 4251 4283 4298
refl 4242
law 4300
subst 4277 168 4251 4299 4301
subst 4250 4252 4247 4276 4302
subst 4249 4242 4247 4303 4301
+ 4246 51
+ 112 389
+ 4306 51
= 4307 1
+ 51 127
+ 17 4309
+ 112 233
+ 51 113
= 4311 4312
+ 127 8
+ 5 128
= 4314 4315
all 4316
spec 34 17 1665
spec 4317 51 4318
spec 4313 127 4319
+ 127 51
+ 17 4321
+ 389 51
+ 112 4323
= 4324 113
spec 4260 51 4261
refl 4322
law 4327
subst 4325 4321 4309 4326 4328
+ 4306 1
+ 112 1277
= 4330 4331
+ 127 5
+ 4333 1
= 4334 4314
all 4335
spec 23 17 1665
spec 4336 127 4337
spec 4332 51 4338
subst 4308 4322 4310 4329 4339
subst 4308 4310 4247 4320 4340
s 4246
= 1 4307
+ 4246 0
s 4344
+ 4306 0
s 4346
= 4347 193
add0 4246
law 4349
refl 4345
law 4351
subst 4348 4344 4246 4350 4352
addS 4246 0
law 4354
subst 4308 4345 4342 4353 4355
refl 4305
law 4357
subst 4343 4305 4342 4356 4358
= 4244 193
refl 4241
law 4361
subst 4360 133 4246 4262 4362
subst 4245 4342 4305 4359 4363
subst 4245 4305 4247 4341 4364
subst 4245 4247 4242 4304 4365
+ 862 683
= 169 4367
imp 4368 89
all 4369
imp 4370 89
imp 4371 1302
all 4372
all 4373
+ 683 389
s 4375
* 4376 5
s 4377
= 3427 4378
imp 4379 89
all 4380
imp 4381 89
* 1 4378
+ 4383 3425
= 17 4384
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
imp 4382 4389
imp 4390 89
imp 4391 89
imp 4374 4392
imp 4393 89
imp 4394 89
imp 259 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
+ 1286 280
= 169 4404
imp 4405 89
all 4406
imp 4407 89
imp 4408 1744
all 4409
all 4410
s 1152
* 4412 5
s 4413
= 305 4414
imp 4415 89
all 4416
imp 4417 89
* 1 4414
+ 4419 112
= 17 4420
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
imp 4418 4425
imp 4426 89
imp 4427 89
imp 4411 4428
imp 4429 89
imp 4430 89
imp 259 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
s 4404
= 169 4440
imp 4441 89
all 4442
imp 4443 89
imp 4444 1744
all 4445
all 4446
s 4412
* 4448 5
s 4449
= 2941 4450
imp 4451 89
all 4452
imp 4453 89
* 1 4450
+ 4455 2939
= 17 4456
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
imp 4454 4461
imp 4462 89
imp 4463 89
imp 4447 4464
imp 4465 89
imp 4466 89
imp 259 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4439 4475
spec 2998 133 2999
spec 4476 435 4477
= 3583 4414
imp 4479 89
all 4480
imp 4481 89
+ 4419 3581
= 17 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 4482 4488
imp 4489 89
imp 4490 89
imp 4411 4491
imp 4492 89
imp 4493 89
imp 259 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 1863 4502
spec 4503 1 1665
mp 1834 4504 1665
mp 4403 4478 4505
subst 4240 4241 4242 4366 4506
subst 4164 4165 148 4210 4507
intro 4508
mp 3345 1665 1665
intro 4510
intro 4511
mp 3347 1665 4512
intro 4513
dne 4514
mp 3345 4509 4515
intro 4516
mp 1834 1665 1665
intro 4518
intro 4519
mp 3347 1665 4520
intro 4521
dne 4522
mp 1834 4517 4523
intro 4524
mp 3348 4525 1665
mp 4128 1665 4526
intro 4527
gen 4528
mp 3350 4088 4529
intro 4530
dne 4531
intro 4532
gen 4533
intro 4534
gen 4535
mp 3877 4037 4536
intro 4537
gen 4538
gen 4539
gen 4540
mp 1198 3836 4541
intro 4542
= 722 3285
imp 4544 89
all 4545
imp 4546 89
+ 3290 127
= 17 4548
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
imp 4547 4553
imp 4554 89
imp 4555 89
imp 3282 4556
imp 4557 89
imp 4558 89
imp 259 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 3310 104
imp 4567 4568
all 4569
all 4570
imp 1119 4571
all 4572
= 722 246
imp 4574 89
all 4575
imp 4576 89
+ 251 127
= 17 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 4577 4583
imp 4584 89
imp 4585 89
imp 3254 4586
imp 4587 89
imp 4588 89
imp 259 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 3265 104
imp 4597 4598
all 4599
all 4600
ind 1119
imp 3891 1018
spec 1020 17 1665
spec 4603 1 4604
mp 3265 4605 1665
subst 2419 1 51 4606 2490
spec 4603 5 4604
mp 4597 4608 1665
subst 1613 51 1 4607 4609
intro 4610
intro 4611
gen 4612
gen 4613
mp 4601 4602 4614
= 17 3322
imp 4616 89
imp 3321 4617
imp 4618 89
imp 4619 89
all 4620
imp 2682 1137
all 4622
all 4623
= 305 2691
imp 4625 89
all 4626
imp 4627 89
+ 2696 112
= 17 4629
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
imp 4628 4634
imp 4635 89
imp 4636 89
imp 4624 4637
imp 4638 89
imp 4639 89
imp 259 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 3072 1950
imp 4649 89
imp 4650 89
imp 259 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 4659 3346
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 4648 4664
imp 931 1302
all 4666
all 4667
imp 4668 1034
imp 4669 89
imp 4670 89
imp 259 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 1049 1744
all 4680
all 4681
imp 4682 1068
imp 4683 89
imp 4684 89
imp 259 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 4054
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4679 4698
all 4699
spec 1090 112 1665
spec 4700 17 4701
spec 4665 5 4702
mp 4567 4703 1665
= 17 2663
imp 4705 89
imp 4659 4706
imp 4707 89
imp 4708 89
all 4709
= 722 2691
imp 4711 89
all 4712
imp 4713 89
+ 2696 127
= 17 4715
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 4714 4720
imp 4721 89
imp 4722 89
imp 4624 4723
imp 4724 89
imp 4725 89
imp 259 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 2725 1302
all 4735
all 4736
= 305 2734
imp 4738 89
all 4739
imp 4740 89
+ 2739 112
= 17 4742
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
imp 4741 4747
imp 4748 89
imp 4749 89
imp 4737 4750
imp 4751 89
imp 4752 89
imp 259 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 3106 2311
imp 4762 89
imp 4763 89
imp 259 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 4772 4054
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4761 4777
spec 4084 112 4085
spec 4778 5 4779
mp 4734 4780 1665
= 112 17
= 127 1
* 17 260
= 4784 1
= 1 112
mp 4705 1665 1665
intro 4787
intro 4788
mp 4707 1665 4789
intro 4790
dne 4791
refl 17
law 4793
subst 4786 17 2663 4792 4794
= 4784 4052
= 722 1936
imp 4797 89
all 4798
imp 4799 89
+ 1941 127
= 17 4801
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 4800 4806
imp 4807 89
imp 4808 89
imp 3072 4809
imp 4810 89
imp 4811 89
imp 259 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
= 1334 2297
imp 4821 89
all 4822
imp 4823 89
+ 2302 389
= 17 4825
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
imp 4824 4830
imp 4831 89
imp 4832 89
imp 3106 4833
imp 4834 89
imp 4835 89
imp 259 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4772 1613
imp 4844 4845
imp 3690 104
imp 3172 4847
all 4848
spec 4849 5 1665
spec 4846 1 4850
= 112 390
imp 4852 89
imp 4820 4853
mp 4820 1665 1665
intro 4855
intro 4856
mp 4854 1665 4857
intro 4858
dne 4859
mp 4820 4851 4860
mp 4659 1665 1665
intro 4862
intro 4863
mp 4707 1665 4864
intro 4865
dne 4866
mp 4659 4861 4867
refl 390
law 4869
subst 4796 5 1 4868 4870
subst 4785 2663 17 4795 4871
mp 4852 1665 1665
intro 4873
intro 4874
mp 4854 1665 4875
intro 4876
dne 4877
subst 4783 390 17 4872 4878
mp 4782 1665 4879
intro 4880
gen 4881
mp 4710 4781 4882
intro 4883
dne 4884
mp 37 1665 4885
intro 4886
gen 4887
mp 4621 4704 4888
intro 4889
dne 4890
intro 4891
intro 4892
gen 4893
gen 4894
intro 4895
gen 4896
mp 4573 4615 4897
gen 4898
mp 1121 4543 4899
intro 4900
imp 4621 89
= 112 2663
imp 4903 89
imp 4659 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
* 723 17
s 4910
= 7 4911
imp 4912 89
all 4913
imp 4914 89
* 1 4911
+ 4916 5
= 112 4917
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
imp 4915 4922
imp 4923 89
imp 4924 89
all 4925
= 389 272
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 270 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
all 4936
spec 505 5 1665
spec 4937 1 4938
spec 503 112 4939
= 127 4052
imp 4941 89
imp 4772 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
spec 4945 1 1665
= 127 252
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
imp 250 4953
imp 4954 89
= 260 272
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
imp 270 4960
imp 4961 89
= 260 1129
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
imp 1128 4967
imp 4968 89
imp 4962 4969
imp 1202 4970
all 4971
all 4972
= 169 1207
imp 4974 89
all 4975
imp 4976 89
+ 1212 17
= 127 4978
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
imp 4977 4983
imp 4984 89
imp 4985 89
imp 4973 4986
imp 4987 89
imp 4988 89
imp 4955 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
spec 4657 17 1665
* 51 17
s 4996
= 228 4997
imp 4998 89
all 4999
imp 5000 89
* 1 4997
+ 5002 51
= 112 5003
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
imp 5001 5008
imp 5009 89
* 284 127
s 5011
= 283 5012
imp 5013 89
all 5014
imp 5015 89
* 1 5012
+ 5017 281
= 389 5018
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 5016 5023
imp 5024 89
imp 886 5025
imp 1049 5026
all 5027
all 5028
imp 5029 4925
imp 5030 89
imp 5031 89
imp 5010 5032
imp 5033 89
spec 4992 5 1665
mp 5010 1665 1665
= 305 2049
imp 5037 89
all 5038
imp 5039 89
= 7 549
imp 5041 89
all 5042
imp 5043 89
* 1 549
+ 5045 5
= 260 5046
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
imp 5044 5051
imp 5052 89
s 304
* 5054 389
s 5055
= 1124 5056
imp 5057 89
all 5058
imp 5059 89
* 1 5056
+ 5061 1122
= 260 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 5060 5067
imp 5068 89
imp 5053 5069
imp 5040 5070
* 284 260
s 5072
= 1289 5073
imp 5074 89
all 5075
imp 5076 89
* 1 5073
+ 5078 1287
= 683 5079
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
imp 5077 5084
imp 5085 89
imp 692 5086
imp 2725 5087
all 5088
spec 5089 5 1665
spec 5071 1 5090
= 1902 1934
imp 5092 89
all 5093
imp 5094 89
= 305 280
imp 5096 89
all 5097
imp 5098 89
= 2006 5
imp 5100 89
all 5101
imp 5102 89
imp 5103 2240
imp 5099 5104
imp 108 1363
imp 1991 5106
all 5107
spec 125 6 1665
spec 5108 260 5109
spec 5105 927 5110
mp 1049 5111 1665
spec 102 260 1665
mp 5095 5112 5113
mp 3279 5091 5114
mp 886 5115 1665
intro 5116
intro 5117
gen 5118
gen 5119
mp 5029 1665 5120
mp 4924 5121 1665
intro 5122
mp 5031 5036 5123
intro 5124
mp 5034 5035 5125
intro 5126
mp 4994 4995 5127
intro 5128
mp 4659 1665 5129
* 3283 17
s 5131
= 977 5132
imp 5133 89
all 5134
imp 5135 89
* 1 5132
+ 5137 975
= 112 5138
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 5136 5143
imp 5144 89
= 722 5132
imp 5146 89
all 5147
imp 5148 89
+ 5137 127
= 112 5150
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
imp 5149 5155
imp 5156 89
* 2689 112
s 5158
= 1334 5159
imp 5160 89
all 5161
imp 5162 89
* 1 5159
+ 5164 389
= 127 5165
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
imp 5163 5170
imp 5171 89
= 7 5159
imp 5173 89
all 5174
imp 5175 89
+ 5164 5
= 127 5177
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
imp 5176 5182
imp 5183 89
imp 5184 4783
imp 5172 5185
* 2732 127
s 5187
= 169 5188
imp 5189 89
all 5190
imp 5191 89
* 1 5188
+ 5193 17
= 389 5194
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
imp 5192 5199
imp 5200 89
= 7 5188
imp 5202 89
all 5203
imp 5204 89
+ 5193 5
= 389 5206
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
imp 5205 5211
imp 5212 89
imp 5213 104
imp 5201 5214
all 5215
= 169 549
imp 5217 89
all 5218
imp 5219 89
+ 5045 17
= 260 5221
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
imp 5220 5226
imp 5227 89
imp 5053 104
imp 5228 5229
all 5230
all 5231
= 683 627
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
imp 625 5237
imp 5238 89
= 683 776
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
imp 775 5244
imp 5245 89
imp 5246 104
imp 5239 5247
all 5248
all 5249
all 5250
spec 789 17 1665
spec 5251 5 5252
spec 5232 306 5253
spec 5216 112 5254
spec 5186 2663 5255
mp 5157 5256 1665
= 1334 723
imp 5258 89
all 5259
imp 5260 89
= 1622 927
imp 5262 89
all 5263
imp 5264 89
* 927 112
s 5266
= 7 5267
imp 5268 89
all 5269
imp 5270 89
* 1 5267
+ 5272 5
= 127 5273
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
imp 5271 5278
imp 5279 89
= 899 5159
imp 5281 89
all 5282
imp 5283 89
+ 5164 897
= 127 5285
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
imp 5284 5290
imp 5291 89
imp 5280 5292
imp 5265 5293
imp 3279 5026
all 5295
spec 5296 127 1665
spec 5294 1 5297
spec 92 306 1665
mp 5261 5298 5299
mp 4924 5300 1665
mp 5145 5257 5301
mp 4903 5130 5302
intro 5303
mp 4906 4948 5304
intro 5305
mp 4947 1665 5306
intro 5307
gen 5308
mp 4926 4940 5309
intro 5310
dne 5311
intro 5312
mp 1033 1665 1665
intro 5314
intro 5315
mp 1035 1665 5316
intro 5317
dne 5318
mp 1033 5313 5319
intro 5320
mp 934 1665 1665
intro 5322
intro 5323
mp 1035 1665 5324
intro 5325
dne 5326
mp 934 5321 5327
intro 5328
mp 1036 1665 1665
intro 5330
intro 5331
mp 1038 1665 5332
intro 5333
dne 5334
mp 1036 5329 5335
intro 5336
mp 259 1665 1665
intro 5338
intro 5339
mp 1038 1665 5340
intro 5341
dne 5342
mp 259 5337 5343
intro 5344
mp 1039 5345 1665
mp 4909 1665 5346
intro 5347
gen 5348
mp 1041 1665 5349
intro 5350
dne 5351
mp 4902 1665 5352
intro 5353
gen 5354
mp 1044 1665 5355
intro 5356
dne 5357
intro 5358
gen 5359
gen 5360
gen 5361
mp 1091 4901 5362
intro 5363
= 5 51
= 17 51
= 722 4997
imp 5367 89
all 5368
imp 5369 89
+ 5002 127
= 112 5371
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 5370 5376
imp 5377 89
= 7 4997
imp 5379 89
all 5380
imp 5381 89
+ 5002 5
= 112 5383
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 5382 5388
imp 5389 89
= 112 1
imp 5390 5391
imp 5378 5392
* 51 112
s 5394
= 169 5395
imp 5396 89
all 5397
imp 5398 89
* 1 5395
+ 5400 17
= 127 5401
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
imp 5399 5406
imp 5407 89
= 7 5395
imp 5409 89
all 5410
imp 5411 89
+ 5400 5
= 127 5413
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
imp 5412 5418
imp 5419 89
imp 5420 104
imp 5408 5421
all 5422
= 260 627
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
imp 625 5428
imp 5429 89
= 260 776
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 775 5435
imp 5436 89
imp 5437 104
imp 5430 5438
all 5439
all 5440
all 5441
spec 789 5 1665
spec 5442 1 5443
spec 787 0 5444
spec 5423 17 5445
spec 5393 51 5446
mp 1005 5447 1665
mp 259 5448 1665
intro 5449
mp 1005 1665 1665
intro 5451
intro 5452
mp 1007 1665 5453
intro 5454
dne 5455
mp 1005 5450 5456
intro 5457
mp 993 1665 1665
intro 5459
intro 5460
mp 1007 1665 5461
intro 5462
dne 5463
mp 993 5458 5464
intro 5465
mp 1008 1665 1665
intro 5467
intro 5468
mp 1010 1665 5469
intro 5470
dne 5471
mp 1008 5466 5472
intro 5473
mp 1010 1665 5340
intro 5475
dne 5476
mp 259 5474 5477
intro 5478
mp 1011 5479 1665
mp 5366 1665 5480
intro 5481
gen 5482
mp 1013 1665 5483
intro 5484
dne 5485
mp 5365 1665 5486
intro 5487
gen 5488
mp 1016 1665 5489
intro 5490
dne 5491
intro 5492
gen 5493
gen 5494
mp 1021 5364 5495
intro 5496
imp 1045 89
all 5498
imp 5499 89
imp 972 5500
all 5501
imp 1017 89
all 5503
imp 5504 89
ind 972
spec 5503 51 1665
spec 420 1 1665
mp 420 5507 5508
intro 5509
mp 5505 5506 5510
imp 3310 89
all 5512
imp 5513 89
* 1 17
spec 5512 5515 1665
* 112 260
s 5517
+ 5518 1
= 5519 3285
imp 5520 89
all 5521
imp 5522 89
+ 3290 5517
= 17 5524
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
imp 5523 5529
imp 5530 89
imp 5531 89
imp 3282 5532
imp 5533 89
imp 5534 89
imp 259 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 1079 5543
* 112 683
s 5545
+ 5546 1
= 5547 940
imp 5548 89
all 5549
imp 5550 89
+ 945 5545
= 17 5552
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
imp 5551 5557
imp 5558 89
imp 5559 89
imp 3333 5560
imp 5561 89
imp 5562 89
imp 259 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 1151 5571
all 5572
spec 968 17 1665
spec 5573 5 5574
spec 5544 1 5575
mp 926 5576 1665
mp 965 5516 5577
intro 5578
mp 5514 1665 5579
intro 5580
gen 5581
mp 971 1665 5582
intro 5583
dne 5584
intro 5585
gen 5586
mp 5502 5511 5587
gen 5588
mp 974 5497 5589
intro 5590
* 127 260
s 5592
+ 5593 1
= 5594 3285
imp 5595 89
all 5596
imp 5597 89
+ 3290 5592
= 17 5599
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
imp 5598 5604
imp 5605 89
imp 5606 89
imp 3282 5607
imp 5608 89
imp 5609 89
imp 259 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
* 389 683
s 5619
+ 5620 1
= 5621 2691
imp 5622 89
all 5623
imp 5624 89
+ 2696 5619
= 17 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
imp 5625 5631
imp 5632 89
imp 5633 89
imp 4624 5634
imp 5635 89
imp 5636 89
imp 259 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
= 7 546
imp 5646 89
all 5647
imp 5648 89
* 1 546
+ 5650 5
= 260 5651
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
imp 5649 5656
imp 5657 89
imp 5658 279
imp 2682 5659
all 5660
all 5661
imp 5662 89
imp 5633 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
all 5669
imp 692 279
imp 2725 5671
all 5672
all 5673
imp 5674 89
imp 4749 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
* 17 127
= 862 831
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
imp 829 5689
imp 5690 89
imp 5691 279
imp 264 5692
all 5693
all 5694
imp 5695 89
imp 321 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
all 5704
all 5705
spec 854 5 1665
spec 5706 1 5707
spec 852 304 5708
spec 5683 5684 5709
* 260 280
s 5711
+ 5712 1
= 5713 2734
imp 5714 89
all 5715
imp 5716 89
+ 2739 5711
= 17 5718
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
imp 5717 5723
imp 5724 89
imp 5725 89
imp 4737 5726
imp 5727 89
imp 5728 89
imp 259 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 2776 1744
all 5738
all 5739
* 683 862
s 5741
+ 5742 1
= 5743 2782
imp 5744 89
all 5745
imp 5746 89
+ 2787 5741
= 17 5748
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
imp 5747 5753
imp 5754 89
imp 5755 89
imp 5740 5756
imp 5757 89
imp 5758 89
imp 259 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
= 112 252
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
imp 250 5772
imp 5773 89
= 389 1294
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
imp 1293 5779
imp 5780 89
imp 4933 5781
imp 2725 5782
all 5783
all 5784
= 112 5718
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
imp 5717 5790
imp 5791 89
imp 5792 89
imp 5785 5793
imp 5794 89
imp 5795 89
imp 5774 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
spec 5765 5 1665
spec 5799 1 1665
= 228 5395
imp 5804 89
all 5805
imp 5806 89
+ 5400 51
= 127 5808
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
imp 5807 5813
imp 5814 89
= 233 927
imp 5816 89
all 5817
imp 5818 89
= 233 1934
imp 5820 89
all 5821
imp 5822 89
* 51 127
s 5824
= 7 5825
imp 5826 89
all 5827
imp 5828 89
* 1 5825
+ 5830 5
= 389 5831
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
imp 5829 5836
imp 5837 89
imp 5838 5390
imp 5823 5839
spec 5661 0 1665
spec 5840 51 5841
spec 425 389 1665
mp 5819 5842 5843
mp 5815 5844 1665
mp 259 1665 5845
= 5 683
imp 5847 89
* 284 389
s 5849
= 1124 5850
imp 5851 89
all 5852
imp 5853 89
* 1 5850
+ 5855 1122
= 260 5856
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
imp 5854 5861
imp 5862 89
+ 284 1
= 5864 2049
imp 5865 89
all 5866
imp 5867 89
+ 5054 1
= 5869 2721
imp 5870 89
all 5871
imp 5872 89
* 5054 260
s 5874
= 7 5875
imp 5876 89
all 5877
imp 5878 89
* 1 5875
+ 5880 5
= 683 5881
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 5879 5886
imp 5887 89
* 5054 127
s 5889
= 7 5890
imp 5891 89
all 5892
imp 5893 89
* 1 5890
+ 5895 5
= 389 5896
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
imp 5894 5901
imp 5902 89
imp 5888 5903
imp 5873 5904
* 1 280
imp 838 5658
imp 2776 5907
all 5908
spec 5909 6 1665
spec 5905 5906 5910
= 5869 6
imp 5912 89
all 5913
imp 5914 89
imp 2240 5915
spec 175 6 1665
spec 5916 683 5917
mp 1202 5918 1665
mp 5868 5911 5919
= 305 862
imp 5921 89
all 5922
imp 5923 89
* 304 260
s 5925
= 7 5926
imp 5927 89
all 5928
imp 5929 89
* 1 5926
+ 5931 5
= 683 5932
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
imp 5930 5937
imp 5938 89
= 1289 5875
imp 5940 89
all 5941
imp 5942 89
+ 5880 1287
= 683 5944
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
imp 5943 5949
imp 5950 89
imp 5939 5951
imp 5924 5952
* 284 683
s 5954
= 1731 5955
imp 5956 89
all 5957
imp 5958 89
* 1 5955
+ 5960 1729
= 280 5961
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
imp 5959 5966
imp 5967 89
imp 838 5968
imp 2292 5969
all 5970
spec 5971 5 1665
spec 5953 1 5972
mp 1202 5973 1665
all 5909
imp 2825 872
all 5976
all 5977
= 305 2721
imp 5979 89
all 5980
imp 5981 89
imp 783 5939
imp 5982 5983
imp 5978 5984
s 1914
= 169 5986
imp 5987 89
all 5988
imp 5989 89
* 168 862
s 5991
= 7 5992
imp 5993 89
all 5994
imp 5995 89
* 1 5992
+ 5997 5
= 1286 5998
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
imp 5996 6003
imp 6004 89
imp 6005 838
imp 5990 6006
all 6007
all 6008
imp 5658 838
imp 2776 6010
imp 6009 6011
all 6012
* 168 1286
s 6014
= 7 6015
imp 6016 89
all 6017
imp 6018 89
* 1 6015
+ 6020 5
= 1728 6021
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
imp 6019 6026
imp 6027 89
imp 6028 871
imp 676 6029
all 6030
all 6031
imp 692 871
imp 879 6033
imp 6032 6034
all 6035
all 6036
* 168 1728
s 6038
= 7 6039
imp 6040 89
all 6041
imp 6042 89
* 1 6039
+ 6044 5
= 1914 6045
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
imp 6043 6050
imp 6051 89
= 1286 685
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
imp 682 6057
imp 6058 89
imp 6052 6059
imp 676 6060
all 6061
all 6062
= 280 802
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
imp 800 6068
imp 6069 89
imp 6070 6005
imp 879 6071
imp 6063 6072
all 6073
all 6074
all 6075
* 168 1914
s 6077
= 7 6078
imp 6079 89
all 6080
imp 6081 89
* 1 6078
+ 6083 5
= 2014 6084
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
imp 6082 6089
imp 6090 89
imp 6091 692
imp 676 6092
all 6093
all 6094
imp 886 6028
imp 879 6096
imp 6095 6097
all 6098
all 6099
all 6100
all 6101
= 2107 864
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
imp 861 6107
imp 6108 89
imp 6109 692
imp 676 6110
all 6111
all 6112
= 1914 685
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 682 6118
imp 6119 89
imp 886 6120
imp 879 6121
imp 6113 6122
all 6123
all 6124
all 6125
all 6126
all 6127
spec 895 389 1665
spec 6128 127 6129
spec 6102 112 6130
spec 6076 17 6131
spec 6037 1934 6132
spec 6013 5 6133
spec 5985 1 6134
mp 5975 6135 1665
mp 2682 6136 1665
mp 279 6137 1665
mp 5658 5974 6138
mp 5863 5920 6139
intro 6140
= 25 280
imp 6142 89
all 6143
imp 6144 89
imp 1613 89
imp 6146 2240
imp 121 6147
spec 210 5 1665
spec 6148 683 6149
= 305 6
imp 6151 89
all 6152
imp 6153 89
imp 6154 121
spec 449 5 1665
spec 6155 683 6156
mp 2682 6157 1665
mp 6145 6150 6158
mp 5848 6159 1665
mp 1202 6141 6160
mp 1136 1665 6161
intro 6162
* 17 1286
s 6164
+ 6165 1
s 6
* 6167 127
s 6168
= 6166 6169
imp 6170 89
all 6171
imp 6172 89
* 1 6169
+ 6174 6164
= 389 6175
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 6173 6180
imp 6181 89
subst 3358 5 683 1665 3366
* 2829 127
s 6184
= 1289 6185
imp 6186 89
all 6187
imp 6188 89
* 1 6185
+ 6190 1287
= 389 6191
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
imp 6189 6196
imp 6197 89
* 2049 112
s 6199
= 7 6200
imp 6201 89
all 6202
imp 6203 89
* 1 6200
+ 6205 5
= 127 6206
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
imp 6204 6211
imp 6212 89
= 1966 6200
imp 6214 89
all 6215
imp 6216 89
+ 6205 683
= 127 6218
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
imp 6217 6223
imp 6224 89
* 2721 127
s 6226
= 2050 6227
imp 6228 89
all 6229
imp 6230 89
* 1 6227
+ 6232 280
= 389 6233
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
imp 6231 6238
imp 6239 89
= 7 6227
imp 6241 89
all 6242
imp 6243 89
+ 6232 5
= 389 6245
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
imp 6244 6250
imp 6251 89
= 683 1
imp 6252 6253
imp 6240 6254
* 2772 389
s 6256
= 169 6257
imp 6258 89
all 6259
imp 6260 89
* 1 6257
+ 6262 17
= 260 6263
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
imp 6261 6268
imp 6269 89
= 7 6257
imp 6271 89
all 6272
imp 6273 89
+ 6262 5
= 260 6275
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
imp 6274 6280
imp 6281 89
imp 6282 104
imp 6270 6283
all 6284
= 169 5926
imp 6286 89
all 6287
imp 6288 89
+ 5931 17
= 683 6290
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 6289 6295
imp 6296 89
imp 5939 104
imp 6297 6298
all 6299
all 6300
= 280 627
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
imp 625 6306
imp 6307 89
= 280 776
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
imp 775 6313
imp 6314 89
imp 6315 104
imp 6308 6316
all 6317
all 6318
all 6319
spec 789 112 1665
spec 6320 17 6321
spec 6301 683 6322
spec 6285 260 6323
spec 6255 1 6324
* 2049 389
s 6326
= 1966 6327
imp 6328 89
all 6329
imp 6330 89
* 1 6327
+ 6332 683
= 260 6333
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 6331 6338
imp 6339 89
= 2050 2049
imp 6341 89
all 6342
imp 6343 89
+ 2721 1
= 6345 2721
imp 6346 89
all 6347
imp 6348 89
* 2721 260
s 6350
= 7 6351
imp 6352 89
all 6353
imp 6354 89
* 1 6351
+ 6356 5
= 683 6357
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
imp 6355 6362
imp 6363 89
imp 6364 6252
imp 6349 6365
spec 5909 683 1665
spec 6366 260 6367
spec 92 1934 1665
mp 6344 6368 6369
mp 6340 6370 1665
mp 6225 6325 6371
= 169 590
imp 6373 89
all 6374
imp 6375 89
* 1 590
+ 6377 17
= 389 6378
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 6376 6383
imp 6384 89
subst 6385 5 683 1665 1665
mp 6213 6372 6386
subst 6198 260 1 6387 1665
subst 6182 683 5 6183 6388
mp 1136 1665 6389
intro 6390
mp 5848 6163 6391
intro 6392
dne 6393
intro 6394
intro 6395
gen 6396
gen 6397
mp 4624 1665 6398
mp 5633 6399 1665
intro 6400
mp 5636 5846 6401
intro 6402
mp 5639 5803 6403
intro 6404
mp 5801 5802 6405
intro 6406
intro 6407
mp 5662 1665 1665
intro 6409
intro 6410
mp 5664 1665 6411
intro 6412
dne 6413
mp 5662 6408 6414
intro 6415
mp 5633 1665 1665
intro 6417
intro 6418
mp 5664 1665 6419
intro 6420
dne 6421
mp 5633 6416 6422
intro 6423
mp 5665 6424 1665
mp 5767 1665 6425
intro 6426
gen 6427
mp 5667 1665 6428
intro 6429
dne 6430
mp 5737 1665 6431
intro 6432
gen 6433
mp 5670 5710 6434
intro 6435
dne 6436
intro 6437
mp 321 1665 1665
intro 6439
intro 6440
mp 916 1665 6441
intro 6442
dne 6443
mp 321 6438 6444
intro 6445
mp 915 1665 1665
intro 6447
intro 6448
mp 916 1665 6449
intro 6450
dne 6451
mp 915 6446 6452
intro 6453
mp 917 1665 1665
intro 6455
intro 6456
mp 919 1665 6457
intro 6458
dne 6459
mp 917 6454 6460
intro 6461
mp 919 1665 5340
intro 6463
dne 6464
mp 259 6462 6465
intro 6466
mp 920 6467 1665
mp 5645 1665 6468
intro 6469
gen 6470
mp 922 1665 6471
intro 6472
dne 6473
mp 5618 1665 6474
intro 6475
gen 6476
mp 925 1665 6477
intro 6478
dne 6479
intro 6480
gen 6481
gen 6482
gen 6483
mp 969 5591 6484
intro 6485
* 304 683
s 6487
= 7 6488
imp 6489 89
all 6490
imp 6491 89
* 1 6488
+ 6493 5
= 280 6494
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
imp 6492 6499
imp 6500 89
imp 6501 89
all 6502
imp 871 89
all 6504
imp 6505 89
= 1286 272
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
imp 270 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
all 6516
spec 505 260 1665
spec 6517 389 6518
spec 6506 5 6519
= 169 6488
imp 6521 89
all 6522
imp 6523 89
+ 6493 17
= 280 6525
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
imp 6524 6530
imp 6531 89
* 306 280
s 6533
= 7 6534
imp 6535 89
all 6536
imp 6537 89
* 1 6534
+ 6539 5
= 862 6540
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
imp 6538 6545
imp 6546 89
* 306 260
s 6548
= 169 6549
imp 6550 89
all 6551
imp 6552 89
* 1 6549
+ 6554 17
= 683 6555
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
imp 6553 6560
imp 6561 89
= 7 6549
imp 6563 89
all 6564
imp 6565 89
+ 6554 5
= 683 6567
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
imp 6566 6572
imp 6573 89
imp 6574 104
imp 6562 6575
* 723 683
s 6577
= 169 6578
imp 6579 89
all 6580
imp 6581 89
* 1 6578
+ 6583 17
= 280 6584
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
imp 6582 6589
imp 6590 89
= 7 6578
imp 6592 89
all 6593
imp 6594 89
+ 6583 5
= 280 6596
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
imp 6595 6601
imp 6602 89
imp 6603 104
imp 6591 6604
all 6605
* 304 280
s 6607
= 169 6608
imp 6609 89
all 6610
imp 6611 89
* 1 6608
+ 6613 17
= 862 6614
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
imp 6612 6619
imp 6620 89
= 7 6608
imp 6622 89
all 6623
imp 6624 89
+ 6613 5
= 862 6626
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
imp 6625 6631
imp 6632 89
imp 6633 104
imp 6621 6634
all 6635
all 6636
= 1286 627
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
imp 625 6642
imp 6643 89
= 1286 776
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
imp 775 6649
imp 6650 89
imp 6651 104
imp 6644 6652
all 6653
all 6654
all 6655
spec 789 389 1665
spec 6656 127 6657
spec 6637 17 6658
spec 6606 1 6659
spec 6576 5 6660
= 722 389
imp 6662 89
all 6663
imp 6664 89
imp 6547 6574
imp 6665 6666
imp 264 6006
all 6668
spec 6669 17 1665
spec 6667 1 6670
mp 1888 6671 1665
mp 6501 6672 1665
mp 5053 6661 6673
mp 5228 6674 1665
subst 6547 1 5 6675 1665
mp 6532 1665 6676
intro 6677
gen 6678
mp 6503 6520 6679
intro 6680
dne 6681
intro 6682
intro 6683
intro 6684
gen 6685
gen 6686
gen 6687
gen 6688
gen 6689
gen 6690
gen 6691
mp 896 6486 6692
intro 6693
imp 533 454
imp 369 6695
all 6696
+ 389 17
+ 6698 1
= 6699 5
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
imp 6697 6704
imp 6705 89
imp 6706 89
imp 369 6707
imp 6708 89
imp 6709 89
all 6710
+ 260 112
+ 6712 1
= 6713 5
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
imp 457 6718
imp 6719 89
imp 6720 89
imp 369 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
spec 467 113 1665
spec 6726 5 6727
imp 871 279
imp 1049 6729
all 6730
all 6731
imp 6732 89
imp 1103 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 838 809
imp 264 6742
all 6743
all 6744
imp 6745 89
all 6746
imp 1333 454
imp 369 6748
all 6749
= 1722 5
imp 6751 89
all 6752
imp 6753 89
imp 871 809
imp 1049 6755
all 6756
all 6757
imp 6758 89
all 6759
imp 6760 89
imp 6754 6761
imp 6750 6762
imp 369 6763
= 1902 5
imp 6765 89
all 6766
imp 6767 89
imp 6005 809
imp 676 6769
all 6770
all 6771
imp 6772 89
all 6773
imp 6774 89
imp 6768 6775
imp 457 6776
imp 369 6777
all 6778
= 1728 685
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
imp 682 6784
imp 6785 89
imp 6786 809
imp 676 6787
all 6788
all 6789
imp 6790 89
all 6791
imp 6792 89
imp 5103 6793
imp 457 6794
imp 369 6795
all 6796
all 6797
spec 822 127 1665
spec 6798 112 6799
spec 6779 17 6800
spec 6764 1 6801
mp 369 6802 1665
mp 6697 6803 1665
= 1277 6698
imp 6805 89
all 6806
imp 6807 89
= 1722 6712
imp 6809 89
all 6810
imp 6811 89
imp 6717 6754
imp 6812 6813
= 1902 17
imp 6815 89
all 6816
imp 6817 89
imp 108 6768
imp 6818 6819
all 6820
spec 125 127 1665
spec 6821 4333 6822
spec 6814 1 6823
= 4333 4333
spec 6806 5 1665
refl 4333
law 6827
mp 6825 6826 6828
intro 6829
mp 6808 6824 6830
mp 6703 6831 1665
mp 2406 6804 6832
= 1334 1207
imp 6834 89
all 6835
imp 6836 89
+ 1212 389
= 17 6838
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
imp 6837 6843
imp 6844 89
imp 6005 279
imp 1202 6846
all 6847
all 6848
imp 6849 89
imp 6845 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
* 723 112
s 6859
= 722 6860
imp 6861 89
all 6862
imp 6863 89
* 1 6860
+ 6865 127
= 5 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 6864 6871
imp 6872 89
= 127 5651
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 5649 6878
imp 6879 89
= 112 5651
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
imp 5649 6885
imp 6886 89
imp 6880 6887
imp 1049 6888
all 6889
all 6890
imp 6891 89
imp 6873 6892
imp 6893 89
imp 6894 89
all 6895
imp 1333 581
imp 369 6897
all 6898
imp 1621 662
imp 369 6900
all 6901
* 927 127
s 6903
= 169 6904
imp 6905 89
all 6906
imp 6907 89
* 1 6904
+ 6909 17
= 5 6910
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
imp 6908 6915
imp 6916 89
= 389 685
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 682 6922
imp 6923 89
imp 6924 699
imp 1202 6925
all 6926
all 6927
imp 6928 89
imp 6917 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 337 6934
imp 6902 6935
imp 658 6936
imp 337 537
imp 369 6938
all 6939
= 5 5221
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
imp 5220 6945
imp 6946 89
= 260 831
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
imp 829 6952
imp 6953 89
= 112 831
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 829 6959
imp 6960 89
imp 6954 6961
imp 676 6962
all 6963
all 6964
imp 6965 89
imp 6947 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 533 6971
imp 6940 6972
imp 529 6973
all 6974
spec 715 1 1665
spec 714 5 6976
spec 6975 112 6977
spec 6937 17 6978
mp 237 6979 1665
mp 6899 6980 1665
= 6713 17
imp 6982 89
all 6983
imp 6984 89
= 113 6712
imp 6986 89
all 6987
imp 6988 89
+ 683 127
= 128 6990
imp 6991 89
all 6992
imp 6993 89
+ 6990 1
= 6995 5
imp 6996 89
all 6997
imp 6998 89
imp 6999 794
imp 6994 7000
= 1277 17
imp 7002 89
all 7003
imp 7004 89
imp 108 2406
imp 7005 7006
all 7007
spec 125 17 1665
spec 7008 6698 7009
spec 7001 5 7010
+ 17 389
= 7012 6698
spec 6987 389 1665
spec 4281 389 4282
mp 7013 7014 7015
intro 7016
mp 6989 7011 7017
mp 6985 7018 1665
mp 117 6981 7019
= 1622 1936
imp 7021 89
all 7022
imp 7023 89
+ 1941 260
= 17 7025
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
imp 7024 7030
imp 7031 89
imp 6028 279
imp 1913 7033
all 7034
all 7035
imp 7036 89
imp 7032 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
spec 7043 1 1665
imp 871 6887
imp 1049 7047
all 7048
all 7049
imp 7050 89
imp 6873 7051
imp 7052 89
spec 6853 17 1665
mp 6873 1665 1665
= 389 5932
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
imp 5930 7060
imp 7061 89
= 127 5932
imp 7063 89
all 7064
imp 7065 89
imp 7066 89
imp 5930 7067
imp 7068 89
imp 7062 7069
imp 5099 7070
= 389 831
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
imp 829 7076
imp 7077 89
imp 6954 7078
imp 1913 7079
all 7080
spec 7081 5 1665
spec 7071 1 7082
mp 1049 7083 1665
* 304 862
s 7085
= 7 7086
imp 7087 89
all 7088
imp 7089 89
* 1 7086
+ 7091 5
= 1286 7092
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
imp 7090 7097
imp 7098 89
imp 7099 7062
imp 5099 7100
imp 6028 6954
imp 1913 7102
all 7103
spec 7104 5 1665
spec 7101 1 7105
mp 1049 7106 1665
mp 871 7107 1665
mp 6880 7084 7108
intro 7109
intro 7110
gen 7111
gen 7112
mp 7050 7055 7113
intro 7114
mp 7053 7054 7115
intro 7116
mp 6855 7046 7117
intro 7118
intro 7119
mp 6891 1665 1665
intro 7121
intro 7122
mp 6893 1665 7123
intro 7124
dne 7125
mp 6891 7120 7126
intro 7127
intro 7055
intro 7129
mp 6893 1665 7130
intro 7131
dne 7132
mp 6873 7128 7133
intro 7134
mp 6894 7135 1665
mp 7045 1665 7136
intro 7137
gen 7138
mp 6896 7020 7139
intro 7140
dne 7141
mp 6858 1665 7142
intro 7143
gen 7144
mp 6747 6833 7145
intro 7146
dne 7147
intro 7148
mp 6703 1665 1665
intro 7150
intro 7151
mp 6705 1665 7152
intro 7153
dne 7154
mp 6703 7149 7155
intro 7156
mp 6697 1665 1665
intro 7158
intro 7159
mp 6705 1665 7160
intro 7161
dne 7162
mp 6697 7157 7163
intro 7164
mp 6706 1665 1665
intro 7166
intro 7167
mp 6708 1665 7168
intro 7169
dne 7170
mp 6706 7165 7171
intro 7172
mp 369 1665 1665
intro 7174
intro 7175
mp 6708 1665 7176
intro 7177
dne 7178
mp 369 7173 7179
intro 7180
mp 6709 7181 1665
mp 6741 1665 7182
intro 7183
gen 7184
mp 6711 6728 7185
intro 7186
dne 7187
gen 7188
gen 7189
gen 7190
gen 7191
mp 855 6694 7192
intro 7193
= 169 127
imp 7195 89
all 7196
imp 7197 89
imp 838 6887
imp 7198 7199
all 7200
all 7201
imp 7202 89
all 7203
imp 7204 89
imp 337 7205
all 7206
= 25 17
imp 7208 89
all 7209
imp 7210 89
spec 7206 5 1665
spec 92 5 1665
mp 7211 7212 7213
intro 7214
= 169 306
imp 7216 89
all 7217
imp 7218 89
imp 7219 7199
all 7220
all 7221
imp 7222 89
all 7223
imp 7224 89
imp 588 7225
imp 7206 7226
all 7227
= 2 17
imp 7229 89
all 7230
imp 7231 89
imp 388 810
all 7233
all 7234
imp 7235 89
all 7236
imp 7237 89
imp 7232 7238
ind 7206
= 0 272
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
imp 270 7245
imp 7246 89
imp 5658 7247
imp 388 7248
all 7249
all 7250
spec 7236 0 1665
= 169 17
imp 7253 89
all 7254
imp 7255 89
spec 181 5 1665
= 305 0
imp 7258 89
all 7259
imp 7260 89
imp 97 2240
imp 7261 7262
spec 5108 0 5109
spec 7263 5 7264
mp 388 7265 1665
spec 97 5 1665
mp 7232 7266 7267
mp 7256 7257 7268
intro 7269
dne 7270
intro 7271
intro 7272
gen 7273
gen 7274
mp 7251 7252 7275
intro 7276
intro 7277
mp 7239 7240 7278
mp 337 1665 1665
= 169 723
imp 7281 89
all 7282
imp 7283 89
imp 871 699
imp 7284 7285
all 7286
all 7287
imp 7288 89
all 7289
imp 7290 89
imp 5939 89
all 7292
imp 838 89
all 7294
imp 7295 89
= 862 272
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
imp 270 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
all 7306
spec 505 389 1665
spec 7307 127 7308
spec 7296 5 7309
imp 6005 6961
imp 931 7311
all 7312
all 7313
imp 7314 89
all 7315
imp 7316 89
* 306 389
s 7318
= 169 7319
imp 7320 89
all 7321
imp 7322 89
* 1 7319
+ 7324 17
= 5 7325
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
imp 7323 7330
imp 7331 89
imp 7078 6961
imp 264 7333
all 7334
all 7335
imp 7336 89
imp 7332 7337
imp 7338 89
imp 7339 89
all 7340
= 59 260
imp 7342 89
all 7343
imp 7344 89
imp 1333 7345
imp 369 7346
all 7347
* 723 260
s 7349
= 169 7350
imp 7351 89
all 7352
imp 7353 89
* 1 7350
+ 7355 17
= 5 7356
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
imp 7354 7361
imp 7362 89
= 260 864
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
imp 861 7368
imp 7369 89
= 112 864
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
imp 861 7375
imp 7376 89
imp 7370 7377
imp 1049 7378
all 7379
all 7380
imp 7381 89
imp 7363 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 1333 7387
imp 7348 7388
imp 1263 7389
= 59 683
imp 7391 89
all 7392
imp 7393 89
imp 337 7394
imp 369 7395
all 7396
= 5 6525
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
imp 6524 7402
imp 7403 89
= 683 5998
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
imp 5996 7409
imp 7410 89
= 112 5998
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
imp 5996 7416
imp 7417 89
imp 7411 7418
imp 676 7419
all 7420
all 7421
imp 7422 89
imp 7404 7423
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
imp 1621 7428
imp 7397 7429
imp 1901 7430
all 7431
= 280 685
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
imp 682 7437
imp 7438 89
imp 7439 699
imp 676 7440
all 7441
all 7442
imp 7443 89
imp 672 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 337 7449
imp 665 7450
imp 658 7451
all 7452
all 7453
spec 715 5 1665
spec 7454 112 7455
spec 7432 17 7456
spec 7390 1 7457
mp 529 7458 1665
imp 1965 7345
imp 369 7460
spec 7461 1 1665
mp 369 7462 1665
= 128 260
imp 7464 89
all 7465
imp 7466 89
= 25 389
imp 7468 89
all 7469
imp 7470 89
imp 2406 108
imp 7471 7472
spec 125 1 1665
spec 124 112 7474
spec 7473 389 7475
mp 533 7476 1665
mp 7467 7477 1665
mp 1621 7463 7478
intro 7479
intro 7480
gen 7481
mp 540 7459 7482
= 1902 127
imp 7484 89
all 7485
imp 7486 89
imp 5103 108
imp 6145 7488
spec 124 260 7474
spec 7489 112 7490
* 306 683
s 7492
= 7 7493
imp 7494 89
all 7495
imp 7496 89
* 1 7493
+ 7498 5
= 280 7499
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
imp 7497 7504
imp 7505 89
imp 7506 2048
= 8 862
imp 7508 89
all 7509
imp 7510 89
imp 871 7511
all 7512
= 8 1286
imp 7514 89
all 7515
imp 7516 89
imp 6513 7517
all 7518
all 7519
spec 720 260 1665
spec 7520 389 7521
spec 7513 17 7522
spec 7507 1 7523
mp 5939 7524 1665
mp 1965 7491 7525
mp 7487 7526 1665
mp 533 7483 7527
imp 6028 7377
imp 3279 7529
all 7530
all 7531
imp 7532 89
all 7533
imp 7534 89
spec 7533 1 1665
= 5 389
imp 7537 89
= 305 683
imp 7539 89
all 7540
imp 7541 89
= 260 6626
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 6625 7547
imp 7548 89
= 127 6626
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
imp 6625 7554
imp 7555 89
imp 7549 7556
imp 7542 7557
= 389 5998
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
imp 5996 7563
imp 7564 89
imp 7411 7565
imp 1202 7566
all 7567
spec 7568 5 1665
spec 7558 1 7569
mp 264 7570 1665
* 304 1286
s 7572
= 7 7573
imp 7574 89
all 7575
imp 7576 89
* 1 7573
+ 7578 5
= 1728 7579
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
imp 7577 7584
imp 7585 89
imp 7586 7549
imp 7542 7587
imp 6052 7411
imp 1202 7589
all 7590
spec 7591 5 1665
spec 7588 1 7592
mp 264 7593 1665
mp 6005 7594 1665
mp 7078 7571 7595
intro 7596
= 25 260
imp 7598 89
all 7599
imp 7600 89
spec 6148 389 6149
spec 6155 389 6156
mp 931 7603 1665
mp 7601 7602 7604
mp 7538 7605 1665
mp 264 7597 7606
mp 6961 1665 7607
intro 7608
* 6 280
s 7610
= 169 7611
imp 7612 89
all 7613
imp 7614 89
* 1 7611
+ 7616 17
= 127 7617
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
imp 7615 7622
imp 7623 89
subst 3358 5 389 1665 3366
* 927 862
s 7626
= 7 7627
imp 7628 89
all 7629
imp 7630 89
* 1 7627
+ 7632 5
= 1286 7633
imp 7634 89
all 7635
imp 7636 89
imp 7637 89
imp 7631 7638
imp 7639 89
* 1934 280
s 7641
= 7 7642
imp 7643 89
all 7644
imp 7645 89
* 1 7642
+ 7647 5
= 127 7648
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
imp 7646 7653
imp 7654 89
= 722 7627
imp 7656 89
all 7657
imp 7658 89
+ 7632 127
= 1286 7660
imp 7661 89
all 7662
imp 7663 89
imp 7664 89
imp 7659 7665
imp 7666 89
* 1934 1286
s 7668
= 1334 7669
imp 7670 89
all 7671
imp 7672 89
* 1 7669
+ 7674 389
= 1728 7675
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
imp 7673 7680
imp 7681 89
= 7 7669
imp 7683 89
all 7684
imp 7685 89
+ 7674 5
= 1728 7687
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
imp 7686 7692
imp 7693 89
imp 7694 4783
imp 7682 7695
* 2049 1728
s 7697
= 169 7698
imp 7699 89
all 7700
imp 7701 89
* 1 7698
+ 7703 17
= 1914 7704
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
imp 7702 7709
imp 7710 89
= 7 7698
imp 7712 89
all 7713
imp 7714 89
+ 7703 5
= 1914 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 7715 7721
imp 7722 89
imp 7723 104
imp 7711 7724
all 7725
* 304 1914
s 7727
= 169 7728
imp 7729 89
all 7730
imp 7731 89
* 1 7728
+ 7733 17
= 2014 7734
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
imp 7732 7739
imp 7740 89
= 7 7728
imp 7742 89
all 7743
imp 7744 89
+ 7733 5
= 2014 7746
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
imp 7745 7751
imp 7752 89
imp 7753 104
imp 7741 7754
all 7755
all 7756
= 2107 627
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
imp 625 7762
imp 7763 89
= 2107 776
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
imp 775 7769
imp 7770 89
imp 7771 104
imp 7764 7772
all 7773
all 7774
all 7775
spec 789 862 1665
spec 7776 280 7777
spec 7757 389 7778
spec 7726 112 7779
spec 7696 1 7780
mp 7667 7781 1665
mp 7640 7782 1665
subst 7655 112 1 7783 1665
intro 7784
* 6 1286
s 7786
= 169 7787
imp 7788 89
all 7789
imp 7790 89
* 1 7787
+ 7792 17
= 1728 7793
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
imp 7791 7798
imp 7799 89
= 1 260
refl 389
law 7802
subst 7801 389 5 7625 7803
subst 7800 5 389 7804 1665
mp 7640 7785 7805
subst 7624 389 5 7625 7806
mp 6961 1665 7807
intro 7808
mp 7538 7609 7809
intro 7810
dne 7811
intro 7812
intro 7813
gen 7814
gen 7815
mp 7314 7536 7816
intro 7817
intro 7818
mp 7336 1665 1665
intro 7820
intro 7821
mp 7338 1665 7822
intro 7823
dne 7824
mp 7336 7819 7825
intro 7826
mp 7332 1665 1665
intro 7828
intro 7829
mp 7338 1665 7830
intro 7831
dne 7832
mp 7332 7827 7833
intro 7834
mp 7339 7835 1665
mp 7535 1665 7836
intro 7837
gen 7838
mp 7341 7528 7839
intro 7840
dne 7841
mp 7317 1665 7842
intro 7843
gen 7844
mp 7293 7310 7845
intro 7846
dne 7847
mp 7291 1665 7848
intro 7849
gen 7850
mp 7204 7280 7851
intro 7852
dne 7853
intro 7854
= 25 168
imp 7856 89
all 7857
imp 7858 89
imp 186 108
imp 7859 7860
spec 124 193 7474
spec 7861 17 7862
spec 102 1 1665
mp 102 7863 7864
mp 588 7865 1665
mp 337 7855 7866
intro 7867
intro 7868
gen 7869
mp 7228 7279 7870
mp 7207 7215 7871
intro 7872
intro 7873
intro 7874
gen 7875
gen 7876
gen 7877
gen 7878
mp 823 7194 7879
intro 7880
+ 635 5
= 7882 389
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
imp 775 7887
imp 7888 89
+ 635 17
= 7890 389
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
imp 625 7895
imp 7896 89
= 305 7319
imp 7898 89
all 7899
imp 7900 89
* 7319 1
+ 7902 112
= 7903 260
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
imp 7901 7908
imp 7909 89
= 7 7319
imp 7911 89
all 7912
imp 7913 89
+ 7902 5
= 7915 260
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
imp 7914 7920
imp 7921 89
imp 7922 1613
imp 7910 7923
* 7350 1
+ 7925 17
= 7926 683
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
imp 7354 7931
imp 7932 89
= 7 7350
imp 7934 89
all 7935
imp 7936 89
+ 7925 5
= 7938 683
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
imp 7937 7943
imp 7944 89
imp 7945 104
imp 7933 7946
all 7947
= 746 280
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
imp 745 7953
imp 7954 89
= 474 280
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
imp 472 7960
imp 7961 89
imp 7962 104
imp 7955 7963
all 7964
all 7965
spec 765 127 1665
spec 7966 265 7967
spec 7948 5 7968
spec 7924 1 7969
+ 7324 5
= 260 7971
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
imp 7914 7976
imp 7977 89
imp 7978 7922
* 678 1
+ 7980 5
= 7981 683
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
imp 682 7986
imp 7987 89
imp 692 7988
all 7989
= 280 272
imp 7991 89
all 7992
imp 7993 89
imp 7994 89
imp 270 7995
imp 7996 89
= 488 280
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
imp 270 8002
imp 8003 89
imp 7997 8004
all 8005
all 8006
spec 770 127 1665
spec 8007 112 8008
spec 7990 17 8009
spec 7979 5 8010
mp 634 8011 1665
mp 7897 7970 8012
spec 7979 1 8010
mp 783 8014 1665
mp 7889 8013 8015
intro 8016
intro 8017
gen 8018
gen 8019
gen 8020
gen 8021
gen 8022
mp 790 7881 8023
intro 8024
mp 270 1665 1665
intro 8026
intro 8027
mp 278 1665 8028
intro 8029
dne 8030
mp 270 1665 8031
mp 276 1665 1665
intro 8033
intro 8034
mp 278 1665 8035
intro 8036
dne 8037
spec 7892 1 1665
* 593 5
+ 8040 17
= 8041 1
= 1 389
refl 127
law 8044
subst 8043 127 272 1665 8045
= 8041 42
= 635 626
spec 66 266 1665
spec 8048 1 8049
refl 488
law 8051
subst 8047 487 271 8050 8052
subst 8042 272 127 8046 8053
mp 489 8039 8054
intro 8055
mp 7894 1665 8056
intro 8057
gen 8058
mp 275 8038 8059
intro 8060
dne 8061
mp 492 8032 8062
intro 8063
intro 8064
gen 8065
gen 8066
gen 8067
gen 8068
mp 771 8025 8069
intro 8070
imp 732 89
all 8072
+ 307 17
= 728 8074
+ 1 127
= 8076 4280
= 127 112
imp 8077 8078
= 4259 13
= 389 5
imp 8080 8081
all 8082
spec 46 112 1665
spec 8083 17 8084
spec 8079 307 8085
+ 4910 127
= 8087 1
= 260 1
* 723 1
+ 8090 112
+ 4910 112
= 8091 8092
= 305 723
imp 8094 89
all 8095
imp 8096 89
= 722 927
imp 8098 89
all 8099
imp 8100 89
+ 1053 112
= 8102 260
+ 8090 127
= 8104 260
imp 8105 204
imp 8103 8106
imp 8101 8107
= 1334 1934
imp 8109 89
all 8110
imp 8111 89
+ 1206 127
= 8113 683
* 927 1
+ 8115 389
= 8116 683
imp 8117 204
imp 8114 8118
imp 8112 8119
all 8120
= 1622 2049
imp 8122 89
all 8123
imp 8124 89
+ 1935 389
= 8126 280
* 1934 1
+ 8128 17
= 8129 280
imp 8130 204
imp 8127 8131
imp 8125 8132
all 8133
all 8134
= 722 2721
imp 8136 89
all 8137
imp 8138 89
+ 2296 112
= 8140 862
* 2049 1
+ 8142 17
= 8143 862
imp 8144 204
imp 8141 8145
imp 8139 8146
all 8147
all 8148
all 8149
= 728 1286
= 731 1286
imp 8152 204
imp 8151 8153
imp 727 8154
all 8155
all 8156
all 8157
all 8158
spec 740 389 1665
spec 8159 127 8160
spec 8150 17 8161
spec 8135 112 8162
spec 8121 1 8163
spec 8108 5 8164
mp 8097 8165 1665
mp 732 8166 1665
mp 729 8167 1665
mp 108 1683 8168
= 1334 927
imp 8170 89
all 8171
imp 8172 89
= 8087 260
= 8091 260
imp 8175 337
imp 8174 8176
imp 8173 8177
= 1622 1934
imp 8179 89
all 8180
imp 8181 89
+ 1206 389
= 8183 683
+ 8115 127
= 8185 683
imp 8186 204
imp 8184 8187
imp 8182 8188
all 8189
= 1966 2049
imp 8191 89
all 8192
imp 8193 89
+ 1935 260
= 8195 280
imp 8196 8131
imp 8194 8197
all 8198
all 8199
spec 8150 112 8161
spec 8200 17 8201
spec 8190 5 8202
spec 8178 1 8203
mp 727 8204 1665
mp 729 8205 1665
mp 732 8206 1665
mp 204 8169 8207
subst 3358 5 1 8208 3366
subst 2419 1 5 8209 2490
refl 8074
law 8211
subst 8093 5 1 8210 8212
= 1 8102
refl 731
law 8215
subst 8214 731 389 1665 8216
subst 8089 731 8074 8213 8217
subst 8088 389 8074 8218 1665
mp 8075 8086 8219
mp 4782 1665 8220
intro 8221
gen 8222
mp 8073 1665 8223
intro 8224
dne 8225
mp 37 1665 8226
intro 8227
gen 8228
mp 749 1665 8229
intro 8230
dne 8231
intro 8232
mp 757 1665 1665
intro 8234
intro 8235
mp 759 1665 8236
intro 8237
dne 8238
mp 757 8233 8239
intro 8240
mp 472 1665 1665
intro 8242
intro 8243
mp 759 1665 8244
intro 8245
dne 8246
mp 472 8241 8247
intro 8248
mp 760 8249 1665
intro 8250
mp 750 1665 1665
intro 8252
intro 8253
mp 752 1665 8254
intro 8255
dne 8256
mp 750 8251 8257
intro 8258
mp 745 1665 1665
intro 8260
intro 8261
mp 752 1665 8262
intro 8263
dne 8264
mp 745 8259 8265
intro 8266
mp 753 8267 1665
intro 8268
intro 8269
gen 8270
gen 8271
gen 8272
gen 8273
mp 766 8071 8274
intro 8275
s 8087
+ 8277 1
= 8278 8087
imp 8279 89
all 8280
imp 8281 89
spec 181 728 1665
+ 8102 1
= 8284 8087
imp 8285 89
all 8286
imp 8287 89
= 8278 8102
imp 8289 89
all 8290
imp 8291 89
+ 5266 389
s 8293
+ 8294 1
* 927 17
+ 8296 127
= 8295 8297
imp 8298 89
all 8299
imp 8300 89
+ 8297 1
= 8302 5
imp 8303 89
all 8304
imp 8305 89
= 8295 5
imp 8307 89
all 8308
imp 8309 89
imp 8306 8310
imp 8301 8311
* 1934 127
+ 8313 260
s 8314
+ 8315 1
= 8316 17
imp 8317 89
all 8318
imp 8319 89
= 8316 5
imp 8321 89
all 8322
imp 8323 89
imp 108 8324
imp 8320 8325
all 8326
s 728
spec 125 8328 1665
spec 8327 731 8329
spec 8312 728 8330
+ 4910 723
+ 8332 1
= 8333 8102
imp 8334 89
all 8335
imp 8336 89
= 8278 8332
imp 8338 89
all 8339
imp 8340 89
+ 5266 927
= 8295 8342
imp 8343 89
all 8344
imp 8345 89
+ 8342 1
= 8347 5
imp 8348 89
all 8349
imp 8350 89
imp 8351 8310
imp 8346 8352
+ 307 306
spec 8327 8354 8329
spec 8353 731 8355
+ 4910 306
+ 8357 1
= 8358 8332
imp 8359 89
all 8360
imp 8361 89
= 8278 8357
imp 8363 89
all 8364
imp 8365 89
+ 5266 723
= 8295 8367
imp 8368 89
all 8369
imp 8370 89
+ 8367 1
= 8372 5
imp 8373 89
all 8374
imp 8375 89
imp 8376 8310
imp 8371 8377
+ 307 304
spec 8327 8379 8329
spec 8378 8354 8380
= 8328 8379
= 8277 1
imp 8383 8310
spec 110 8328 1665
spec 8384 8379 8385
= 1 8357
addS 307 112
law 8388
refl 8379
law 8390
subst 8387 8379 8328 8389 8391
mp 8382 8386 8392
mp 8366 8381 8393
+ 4910 1
= 8395 4910
imp 8396 89
all 8397
imp 8398 89
+ 5266 1
= 8400 5266
imp 8401 89
all 8402
imp 8403 89
+ 5266 5
= 8372 8405
imp 8406 89
all 8407
imp 8408 89
imp 1802 8409
imp 8404 8410
+ 8313 1
= 8412 8313
imp 8413 89
all 8414
imp 8415 89
+ 8313 17
+ 8417 1
+ 8313 5
= 8418 8419
imp 8420 89
all 8421
imp 8422 89
imp 108 8423
imp 8416 8424
all 8425
+ 6326 1
= 8427 112
imp 8428 89
all 8429
imp 8430 89
+ 6326 17
+ 8432 1
= 8433 135
imp 8434 89
all 8435
imp 8436 89
imp 108 8437
imp 8431 8438
all 8439
all 8440
spec 144 307 1665
spec 8441 307 8442
spec 8426 304 8443
spec 8411 306 8444
spec 92 307 1665
mp 8399 8445 8446
mp 727 8447 1665
mp 8362 8394 8448
mp 8341 8356 8449
+ 1053 1
= 8451 8102
imp 8452 89
all 8453
imp 8454 89
= 8333 1053
imp 8456 89
all 8457
imp 8458 89
= 8347 8296
imp 8460 89
all 8461
imp 8462 89
+ 8296 1
= 8464 5
imp 8465 89
all 8466
imp 8467 89
imp 8468 8351
imp 8463 8469
+ 8313 1934
+ 8471 1
= 8472 17
imp 8473 89
all 8474
imp 8475 89
= 8472 5
imp 8477 89
all 8478
imp 8479 89
imp 108 8480
imp 8476 8481
all 8482
spec 125 8354 1665
spec 8483 730 8484
spec 8470 731 8485
* 723 168
+ 8487 1
= 8488 1053
imp 8489 89
all 8490
imp 8491 89
= 8333 8487
imp 8493 89
all 8494
imp 8495 89
* 927 304
= 8347 8497
imp 8498 89
all 8499
imp 8500 89
+ 8497 1
= 8502 5
imp 8503 89
all 8504
imp 8505 89
imp 8506 8351
imp 8501 8507
* 306 6
spec 8483 8509 8484
spec 8508 730 8510
= 8354 8509
= 8332 1
imp 8513 8351
spec 110 8354 1665
spec 8514 8509 8515
= 1 8487
mulS 306 5
law 8518
refl 8509
law 8520
subst 8517 8509 8354 8519 8521
mp 8512 8516 8522
mp 8496 8511 8523
= 8502 1206
imp 8525 89
all 8526
imp 8527 89
imp 2240 8528
imp 5265 8529
= 1966 1934
imp 8531 89
all 8532
imp 8533 89
* 1934 17
+ 8535 1
= 8536 1935
imp 8537 89
all 8538
imp 8539 89
imp 108 8540
imp 8534 8541
all 8542
= 2050 112
imp 8544 89
all 8545
imp 8546 89
* 2049 17
+ 8548 1
= 8549 148
imp 8550 89
all 8551
imp 8552 89
imp 108 8553
imp 8547 8554
all 8555
all 8556
spec 157 306 1665
spec 8557 306 8558
spec 8543 6 8559
spec 8530 1 8560
mp 5261 8561 5299
mp 186 8562 1665
mp 8492 8524 8563
mp 8459 8486 8564
= 731 731
spec 8453 17 1665
mp 8566 8567 8216
intro 8568
mp 8455 8565 8569
mp 8337 8450 8570
mp 8292 8331 8571
= 731 728
= 8102 1
imp 8574 8306
spec 110 731 1665
spec 8575 728 8576
= 1 8087
refl 728
law 8579
subst 8578 728 389 1665 8580
subst 8574 389 728 8581 1665
mp 8573 8577 8582
mp 8288 8572 8583
mp 8282 8283 8584
intro 8585
imp 204 89
spec 221 1 1665
spec 220 5 8588
mp 8587 8589 1665
mp 186 8586 8590
intro 8591
dne 8592
intro 8593
intro 8594
intro 8595
gen 8596
gen 8597
gen 8598
gen 8599
gen 8600
gen 8601
mp 741 8276 8602
intro 8603
+ 5 271
= 8605 127
spec 7469 271 1665
* 5 593
+ 17 8608
= 8609 1
= 25 42
spec 15 5 1665
spec 8611 271 8612
subst 8610 272 127 8046 8613
mp 8606 8607 8614
intro 8615
mp 7471 1665 8616
intro 8617
gen 8618
mp 275 8038 8619
intro 8620
dne 8621
intro 8622
gen 8623
gen 8624
gen 8625
gen 8626
mp 721 8604 8627
intro 8628
= 7 127
imp 8630 89
all 8631
imp 8632 89
* 6 389
s 8634
* 8635 1
* 7319 17
s 8637
= 8636 8638
imp 8639 89
all 8640
imp 8641 89
imp 8633 8642
all 8643
imp 8644 89
all 8645
imp 204 537
imp 369 8647
all 8648
* 6 260
s 8650
* 8651 1
* 5926 17
s 8653
= 8652 8654
imp 8655 89
all 8656
imp 8657 89
imp 588 8658
all 8659
imp 8660 89
all 8661
imp 8662 89
imp 8649 8663
imp 529 8664
spec 607 17 1665
spec 8665 5 8666
mp 658 8667 1665
mp 665 8668 1665
+ 7324 112
= 5 8670
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
imp 7901 8675
imp 8676 89
imp 838 6961
imp 264 8678
all 8679
all 8680
imp 8681 89
imp 8677 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
s 8040
* 592 389
+ 8689 17
* 8688 8690
+ 389 8691
= 8692 627
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
imp 625 8697
imp 8698 89
* 7350 112
s 8700
* 7349 683
+ 8702 127
* 8701 8703
+ 683 8704
= 8705 685
imp 8706 89
all 8707
imp 8708 89
imp 8709 89
imp 682 8710
imp 8711 89
imp 692 8712
imp 676 8713
all 8714
all 8715
imp 8716 89
imp 8699 8717
imp 8718 89
s 487
* 265 127
+ 8721 5
* 8720 8722
+ 127 8723
spec 8685 8724 1665
= 25 592
imp 8726 89
all 8727
imp 8728 89
imp 121 6154
spec 175 5 1665
spec 8730 265 8731
= 128 592
imp 8733 89
all 8734
imp 8735 89
= 25 127
imp 8737 89
all 8738
imp 8739 89
= 113 389
imp 8741 89
all 8742
imp 8743 89
imp 2406 121
imp 8744 8745
= 128 17
imp 8747 89
all 8748
imp 8749 89
imp 108 794
imp 8750 8751
all 8752
spec 125 5 1665
spec 8753 112 8754
spec 8746 265 8755
mp 8740 8756 1665
+ 5824 1
= 8758 592
imp 8759 89
all 8760
imp 8761 89
= 128 5824
imp 8763 89
all 8764
imp 8765 89
* 51 389
= 1277 8767
imp 8768 89
all 8769
imp 8770 89
+ 8767 1
= 8772 5
imp 8773 89
all 8774
imp 8775 89
imp 8776 2406
imp 8771 8777
= 1722 17
imp 8779 89
all 8780
imp 8781 89
imp 108 6754
imp 8782 8783
all 8784
spec 125 112 1665
spec 8785 5394 8786
spec 8778 265 8787
= 112 5394
imp 4783 2406
spec 110 112 1665
spec 8790 5394 8791
= 1 5824
spec 56 112 1665
refl 5394
law 8795
subst 8793 5394 112 8794 8796
mp 8789 8792 8797
mp 8766 8788 8798
= 128 127
imp 8800 89
all 8801
imp 8802 89
= 233 304
imp 8804 89
all 8805
imp 8806 89
= 233 306
imp 8808 89
all 8809
imp 8810 89
= 8772 307
imp 8812 89
all 8813
imp 8814 89
imp 2406 8815
imp 8811 8816
= 233 723
imp 8818 89
all 8819
imp 8820 89
+ 4996 1
= 8822 1053
imp 8823 89
all 8824
imp 8825 89
imp 108 8826
imp 8821 8827
all 8828
= 8822 148
imp 8830 89
all 8831
imp 8832 89
imp 108 8833
imp 658 8834
all 8835
all 8836
spec 157 51 1665
spec 8837 168 8838
spec 8829 112 8839
spec 8817 112 8840
spec 425 17 1665
mp 8807 8841 8842
spec 92 112 1665
mp 8803 8843 8844
mp 8762 8799 8845
mp 8736 8757 8846
mp 8729 8732 8847
mp 625 1665 8848
* 1 8722
+ 8850 127
* 8851 266
+ 8852 5
= 8724 8853
spec 8694 8851 1665
s 635
* 8856 8690
+ 389 8857
* 1 8690
+ 8859 389
* 8860 593
+ 8861 17
= 8858 8862
s 7902
* 7318 260
+ 8865 5
* 8864 8866
+ 260 8867
* 1 8866
+ 8869 260
* 8870 7319
+ 8871 5
= 8868 8872
all 8873
s 7925
* 7349 17
+ 8876 5
* 8875 8877
+ 17 8878
* 1 8877
+ 8880 17
* 8881 7350
+ 8882 5
= 8879 8883
all 8884
all 8885
spec 620 265 1665
spec 8886 127 8887
spec 8874 5 8888
spec 8863 1 8889
mp 8854 8855 8890
intro 8891
mp 8696 8849 8892
intro 8893
mp 8699 1665 8894
= 7980 8704
imp 8896 89
all 8897
imp 8898 89
* 6488 1
= 8900 5
imp 8901 89
all 8902
imp 8903 89
+ 280 5
= 8905 6525
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
imp 6524 8910
imp 8911 89
imp 8904 8912
imp 6532 8913
+ 8865 112
* 8638 8915
= 169 6534
imp 8917 89
all 8918
imp 8919 89
+ 6539 17
= 862 8921
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
imp 8920 8926
imp 8927 89
* 6534 1
= 8929 5
imp 8930 89
all 8931
imp 8932 89
+ 862 5
= 8934 8921
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 8920 8939
imp 8940 89
imp 8933 8941
imp 8928 8942
all 8943
= 169 7086
imp 8945 89
all 8946
imp 8947 89
+ 7091 17
= 1286 8949
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
imp 8948 8954
imp 8955 89
* 7086 1
= 8957 5
imp 8958 89
all 8959
imp 8960 89
+ 1286 5
= 8962 8949
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 8948 8967
imp 8968 89
imp 8961 8969
imp 8956 8970
all 8971
all 8972
= 1728 627
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
imp 625 8978
imp 8979 89
+ 1728 5
= 8981 627
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
imp 625 8986
imp 8987 89
imp 639 8988
imp 8980 8989
all 8990
all 8991
all 8992
spec 653 260 1665
spec 8993 389 8994
spec 8973 5 8995
spec 8944 1 8996
spec 8914 8916 8997
mp 692 8998 1665
= 7980 8701
imp 9000 89
all 9001
imp 9002 89
* 927 683
s 9004
* 9005 127
s 9006
= 8900 9007
imp 9008 89
all 9009
imp 9010 89
* 9007 5
= 8900 9012
imp 9013 89
all 9014
imp 9015 89
imp 9011 9016
= 8929 17
imp 9018 89
all 9019
imp 9020 89
= 8929 69
imp 9022 89
all 9023
imp 9024 89
imp 9021 9025
all 9026
spec 446 8635 1665
spec 9027 8638 9028
spec 9017 8915 9029
= 7 260
imp 9031 89
all 9032
imp 9033 89
* 6 683
s 9035
* 9036 1
= 9037 9007
imp 9038 89
all 9039
imp 9040 89
imp 9034 9041
spec 9042 5 1665
mp 676 9043 1665
mp 9003 9030 9044
mp 8899 8999 9045
intro 9046
intro 9047
gen 9048
gen 9049
mp 8716 8895 9050
intro 9051
mp 8719 8725 9052
intro 9053
mp 8687 1665 9054
intro 9055
gen 9056
mp 8646 8669 9057
intro 9058
dne 9059
intro 9060
intro 9061
intro 9062
gen 9063
gen 9064
gen 9065
gen 9066
mp 716 8629 9067
intro 9068
mp 625 1665 1665
intro 9070
intro 9071
mp 633 1665 9072
intro 9073
dne 9074
mp 625 1665 9075
mp 631 1665 1665
intro 9077
intro 9078
mp 633 1665 9079
intro 9080
dne 9081
+ 260 17
= 9083 8670
imp 9084 89
all 9085
imp 9086 89
= 7902 17
imp 9088 89
all 9089
+ 683 112
+ 7355 127
= 9091 9092
imp 9093 89
all 9094
imp 9095 89
* 8 7319
+ 9097 112
= 9083 9098
spec 9094 8 1665
* 18 7350
+ 9101 127
= 4280 9102
* 5 7319
+ 9104 112
= 1 683
refl 260
law 9107
subst 9106 260 9105 1665 9108
* 17 7350
+ 9110 127
+ 9111 1
= 9112 9102
* 7350 5
= 1 9114
refl 7902
law 9116
subst 9115 7902 17 1665 9117
subst 4786 17 7902 9118 4794
+ 9111 9114
= 9120 1
* 127 389
* 1 9122
* 5 9122
+ 390 112
+ 9124 9125
+ 5 9126
+ 2663 9127
+ 9123 9128
+ 1 9129
= 1 9102
= 9102 1
+ 9124 390
+ 5 9133
+ 2663 9134
+ 9123 9135
+ 1 9136
+ 9137 112
* 389 260
* 5 9139
* 17 9139
+ 9141 4784
+ 17 9142
+ 975 9143
+ 9140 9144
+ 5 9145
+ 9146 127
= 9147 1
+ 9136 112
+ 1 9149
+ 9145 127
+ 5 9151
= 9152 8
= 9151 1
+ 9135 112
+ 9123 9155
+ 9144 127
+ 9140 9157
+ 9140 1
= 9158 9159
= 9157 1
+ 9134 112
+ 2663 9162
+ 9143 127
+ 975 9164
= 9165 2639
= 9164 1
+ 9133 112
+ 5 9168
+ 9142 127
+ 17 9170
= 9171 25
+ 9142 1
+ 4784 1
+ 9141 9174
= 9173 9175
* 260 683
* 112 9177
+ 9178 5
+ 9179 1
+ 9178 8
= 9180 9181
all 9182
spec 23 9124 1665
spec 9183 390 9184
spec 9176 112 9185
refl 9169
law 9187
subst 9172 9168 9126 9186 9188
+ 9143 1
+ 17 9173
= 9190 9191
+ 112 8
= 159 9193
all 9194
spec 23 5 1665
spec 9195 9133 9196
spec 9192 112 9197
subst 9167 9169 9127 9189 9198
refl 9163
law 9200
subst 9166 9162 9127 9199 9201
+ 9144 1
+ 975 9190
= 9203 9204
+ 2644 5
+ 9206 1
+ 2644 8
= 9207 9208
all 9209
spec 23 2663 1665
spec 9210 9134 9211
spec 9205 112 9212
subst 9161 9163 9128 9202 9213
refl 9156
law 9215
subst 9160 9155 9128 9214 9216
+ 9145 1
+ 9140 9203
= 9218 9219
* 17 9177
+ 9221 5
+ 9222 1
+ 9221 8
= 9223 9224
all 9225
spec 23 9123 1665
spec 9226 9135 9227
spec 9220 112 9228
subst 9154 9156 9129 9217 9229
refl 9150
law 9231
subst 9153 9149 9129 9230 9232
+ 9146 1
+ 5 9218
= 9234 9235
spec 23 1 1665
spec 22 9136 9237
spec 9236 112 9238
subst 9148 9150 9130 9233 9239
= 9102 8076
= 9101 1
+ 9122 389
+ 51 9243
* 13 9244
+ 5 17
+ 9139 260
+ 51 9247
* 9246 9248
= 9249 1
+ 9123 2663
+ 1 9251
+ 9252 9134
+ 9140 975
+ 5 9254
+ 9255 9143
= 9256 1
+ 9251 9134
+ 1 9258
+ 9254 9143
+ 5 9260
= 9261 8
+ 9254 1
+ 9140 2639
= 9263 9264
spec 9226 2663 9227
spec 9265 9134 9266
refl 9259
law 9268
subst 9262 9258 9136 9267 9269
+ 9255 1
+ 5 9263
= 9271 9272
spec 22 9251 9237
spec 9273 9134 9274
subst 9257 9259 9137 9270 9275
* 1 9244
* 5 9244
+ 9277 9278
* 5 9248
* 17 9248
+ 9280 9281
= 9282 1
+ 9252 9278
+ 9255 9281
= 9285 9271
= 9281 1
* 5 51
* 5 9243
+ 9288 9289
* 17 51
* 17 9247
+ 9291 9292
= 9293 1
+ 5 9289
+ 17 9292
= 9296 25
+ 9139 1
* 17 9298
+ 9141 70
= 9299 9300
* 112 8
+ 148 435
= 9302 9303
all 9304
spec 74 5 1665
spec 9305 9122 9306
spec 9301 389 9307
refl 9295
law 9309
subst 9297 9289 9133 9308 9310
+ 1 9292
= 9293 9312
refl 9290
law 9314
subst 9313 9288 5 3993 9315
subst 9294 9295 9134 9311 9316
* 17 233
+ 9291 70
= 9318 9319
spec 9305 51 9306
spec 9320 9243 9321
subst 9287 9290 9134 9317 9322
refl 9284
law 9324
subst 9286 9278 9134 9323 9325
+ 1 9281
= 9282 9327
= 9280 1
* 1 9243
+ 52 9330
* 5 9247
+ 9288 9332
= 9333 1
+ 1 9330
+ 5 9332
= 9336 8
* 5 9298
+ 9140 59
= 9338 9339
spec 74 1 1665
spec 73 9122 9341
spec 9340 389 9342
refl 9335
law 9344
subst 9337 9330 9251 9343 9345
+ 1 9332
= 9333 9347
spec 53 1 1665
refl 9331
law 9350
subst 9348 52 1 9349 9351
subst 9334 9335 9252 9346 9352
* 5 233
+ 9288 59
= 9354 9355
spec 73 51 9341
spec 9356 9243 9357
subst 9329 9331 9252 9353 9358
refl 9279
law 9360
subst 9328 9277 9252 9359 9361
subst 9283 9284 9253 9326 9362
* 9246 1
+ 59 70
= 9364 9365
spec 80 1 1665
spec 79 5 9367
spec 9366 9244 9368
subst 9250 9279 9253 9363 9369
subst 9250 9253 9137 9276 9370
* 13 7319
* 9246 7350
= 9373 9364
= 7350 1
+ 9243 51
+ 9247 51
= 9377 1
+ 51 389
+ 9122 9379
+ 9139 233
+ 51 9298
= 9381 9382
+ 9177 8
+ 9177 1
+ 5 9385
= 9384 9386
all 9387
spec 34 9122 1665
spec 9388 51 9389
spec 9383 389 9390
+ 9122 4323
+ 260 51
+ 9139 9393
= 9394 9298
+ 1 260
= 1722 9396
spec 15 389 1665
spec 9397 51 9398
refl 9392
law 9400
subst 9395 4323 9379 9399 9401
+ 9247 1
+ 9139 1722
= 9403 9404
+ 9177 5
+ 9406 1
= 9407 9384
all 9408
spec 23 9122 1665
spec 9409 389 9410
spec 9405 51 9411
subst 9378 9392 9380 9402 9412
subst 9378 9380 9244 9391 9413
s 9243
= 1 9377
+ 9243 0
s 9417
+ 9247 0
s 9419
= 9420 193
add0 9243
law 9422
refl 9418
law 9424
subst 9421 9417 9243 9423 9425
addS 9243 0
law 9427
subst 9378 9418 9415 9426 9428
refl 9376
law 9430
subst 9416 9376 9415 9429 9431
= 7350 193
= 7349 1
* 4309 389
* 9379 260
= 9436 1
+ 389 9122
spec 9397 9122 9398
+ 8767 9122
* 51 260
+ 9441 9139
+ 1 9139
= 9442 9443
spec 56 389 1665
refl 9440
law 9446
subst 9444 8767 389 9445 9447
* 9379 1
+ 55 3409
= 9449 9450
+ 51 5
* 9452 1
+ 55 59
= 9453 9454
all 9455
spec 80 51 1665
spec 9456 127 9457
spec 9451 389 9458
subst 9437 9440 9438 9448 9459
subst 9437 9438 9243 9439 9460
= 7349 4052
= 723 1
= 1 4323
= 4323 1
+ 127 0
s 9466
= 3904 193
add0 127
law 9469
refl 9467
law 9471
subst 9468 9466 127 9470 9472
addS 127 0
law 9474
subst 9465 9467 306 9473 9475
refl 4321
law 9477
subst 9464 4321 306 9476 9478
subst 9463 4321 4309 4326 9479
refl 7318
law 9481
subst 9462 306 4309 9480 9482
subst 9434 9435 9243 9461 9483
refl 7319
law 9485
subst 9433 7318 9243 9484 9486
subst 9375 9415 9376 9432 9487
subst 9375 9376 9244 9414 9488
refl 9372
law 9490
subst 9374 7319 9244 9489 9491
= 9101 7355
spec 8611 1 8612
refl 9097
law 9495
subst 9493 8 13 9494 9496
subst 9242 9372 9245 9492 9497
subst 9242 9245 9137 9371 9498
refl 9098
law 9500
subst 9241 9097 9137 9499 9501
subst 9132 9138 9130 9240 9502
subst 9131 9098 9130 9503 9501
+ 9127 9252
+ 4784 127
+ 9141 9506
+ 17 9507
+ 9508 9255
= 9509 1
+ 2663 9126
+ 9123 9511
+ 1 9512
+ 5 9513
+ 975 9507
+ 9140 9515
+ 5 9516
+ 17 9517
= 9518 1
+ 5 9512
+ 1 9520
+ 17 9516
+ 5 9522
= 9523 8
= 9522 1
+ 5 9511
+ 9123 9526
+ 17 9515
+ 9140 9528
= 9529 9159
+ 17 2639
+ 975 25
= 9531 9532
+ 5 113
= 9193 9534
all 9535
spec 34 5 1665
spec 9536 2663 9537
spec 9533 9126 9538
refl 9527
law 9540
subst 9530 9526 9128 9539 9541
+ 17 9159
+ 9140 25
= 9543 9544
spec 9536 9123 9537
spec 9545 9511 9546
subst 9525 9527 9129 9542 9547
refl 9521
law 9549
subst 9524 9520 9129 9548 9550
spec 9536 1 9537
spec 32 9512 9552
subst 9519 9521 9130 9551 9553
+ 9126 9252
+ 5 9555
+ 9507 9255
+ 17 9557
= 9558 25
= 9557 1
+ 2663 9125
+ 9123 9561
+ 1 9562
+ 9124 9563
+ 975 9506
+ 9140 9565
+ 5 9566
+ 9141 9567
= 9568 1
+ 9124 9562
+ 1 9570
+ 9141 9566
+ 5 9572
= 9573 8
= 9572 1
+ 9124 9561
+ 9123 9576
+ 9141 9565
+ 9140 9578
= 9579 9159
+ 9141 2639
+ 9141 1
+ 975 9582
= 9581 9583
+ 9178 1
+ 5 9585
= 9181 9586
all 9587
spec 34 9124 1665
spec 9588 2663 9589
spec 9584 9125 9590
refl 9577
law 9592
subst 9580 9576 9511 9591 9593
+ 9141 9159
+ 9140 9582
= 9595 9596
spec 9588 9123 9589
spec 9597 9561 9598
subst 9575 9577 9512 9594 9599
refl 9571
law 9601
subst 9574 9570 9512 9600 9602
+ 9141 8
+ 5 9582
= 9604 9605
spec 9588 1 9589
spec 9606 9562 9607
subst 9569 9571 9513 9603 9608
+ 9125 9252
+ 9124 9610
+ 9506 9255
+ 9141 9612
= 9613 9582
= 9612 1
+ 2663 112
+ 9123 9616
+ 1 9617
+ 390 9618
+ 975 127
+ 9140 9620
+ 5 9621
+ 4784 9622
= 9623 1
+ 390 9617
+ 1 9625
+ 4784 9621
+ 5 9627
= 9628 8
= 9627 1
+ 390 9616
+ 9123 9631
+ 4784 9620
+ 9140 9633
= 9634 9159
+ 4784 2639
+ 975 9174
= 9636 9637
+ 5545 8
+ 5545 1
+ 5 9640
= 9639 9641
all 9642
spec 34 390 1665
spec 9643 2663 9644
spec 9638 112 9645
refl 9632
law 9647
subst 9635 9631 9561 9646 9648
+ 4784 9159
+ 9140 9174
= 9650 9651
spec 9643 9123 9644
spec 9652 9616 9653
subst 9630 9632 9562 9649 9654
refl 9626
law 9656
subst 9629 9625 9562 9655 9657
+ 4784 8
+ 5 9174
= 9659 9660
spec 9643 1 9644
spec 9661 9617 9662
subst 9624 9626 9563 9658 9663
+ 112 9252
+ 390 9665
+ 127 9255
+ 4784 9667
= 9668 9174
= 9667 1
+ 112 9251
+ 1 9671
+ 127 9254
+ 5 9673
= 9674 8
= 9673 1
+ 112 2663
+ 9123 9677
+ 127 975
+ 9140 9679
= 9680 9159
= 128 8076
spec 15 112 1665
spec 9682 2663 9683
refl 9678
law 9685
subst 9681 9677 9616 9684 9686
+ 127 9159
+ 9140 128
= 9688 9689
+ 389 8
+ 5 1277
= 9691 9692
all 9693
spec 34 112 1665
spec 9694 9123 9695
spec 9690 2663 9696
subst 9676 9678 9617 9687 9697
refl 9672
law 9699
subst 9675 9671 9617 9698 9700
spec 9694 1 9695
spec 4316 9251 9702
subst 9670 9672 9618 9701 9703
refl 9666
law 9705
subst 9669 9665 9618 9704 9706
+ 9506 1
+ 4784 128
= 9708 9709
+ 5545 5
+ 9711 1
= 9712 9639
all 9713
spec 23 390 1665
spec 9714 112 9715
spec 9710 9252 9716
subst 9615 9666 9619 9707 9717
subst 9615 9619 9563 9664 9718
refl 9611
law 9720
subst 9614 9610 9563 9719 9721
+ 9507 1
+ 9141 9708
= 9723 9724
spec 9183 9125 9184
spec 9725 9252 9726
subst 9560 9611 9564 9722 9727
subst 9560 9564 9513 9609 9728
refl 9556
law 9730
subst 9559 9555 9513 9729 9731
+ 9508 1
+ 17 9723
= 9733 9734
spec 9195 9126 9196
spec 9735 9252 9736
subst 9510 9556 9514 9732 9737
subst 9510 9514 9130 9554 9738
+ 9127 7902
+ 9508 9114
= 9741 9733
= 9114 1
* 9244 1
* 9248 5
= 9745 1
* 9243 1
+ 55 9747
* 9247 5
+ 245 9749
= 9750 1
+ 1 9747
+ 5 9749
= 9753 8
= 9749 1
* 9122 1
+ 9756 3409
* 9139 5
* 260 5
+ 9758 9759
= 9760 1
+ 9123 3409
+ 9140 9759
= 9763 9159
* 260 1
= 9765 4052
spec 66 389 1665
spec 9766 1 9767
refl 9762
law 9769
subst 9764 3409 2663 9768 9770
+ 1 9759
= 9760 9772
= 9758 1
* 127 2663
* 389 975
= 9776 1
* 3322 389
* 390 1
* 5 3409
= 9779 9780
spec 85 127 4182
spec 9781 389 9782
* 3404 389
* 4196 260
= 9785 4052
= 3409 2663
spec 66 127 1665
spec 9787 1 9788
refl 9784
law 9790
subst 9786 3404 3322 9789 9791
= 1 9785
* 9759 1
* 260 59
= 9794 9795
all 9796
spec 86 127 1665
spec 9797 1 9798
spec 4199 389 9799
subst 9793 9784 9775 9800 9791
subst 9777 9784 9778 9792 9801
subst 9777 9778 9123 9783 9802
* 127 3409
* 389 9759
= 9805 3409
refl 9804
law 9807
subst 9806 3409 2663 9768 9808
* 9139 1
* 389 9765
= 9810 9811
spec 9797 389 9798
spec 9812 1 9813
subst 9774 9804 9775 9809 9814
subst 9774 9775 9123 9803 9815
refl 9757
law 9817
subst 9773 9756 9123 9816 9818
subst 9761 9762 9251 9771 9819
* 9247 1
+ 9810 9765
= 9821 9822
* 9406 1
* 9177 1
+ 9825 59
= 9824 9826
all 9827
spec 80 9122 1665
spec 9828 389 9829
spec 9823 1 9830
subst 9755 9757 9251 9820 9831
refl 9752
law 9833
subst 9754 9747 9251 9832 9834
+ 1 9749
= 9750 9836
spec 56 1 1665
refl 9748
law 9839
subst 9837 55 1 9838 9840
subst 9751 9752 9252 9835 9841
* 9248 1
+ 55 9821
= 9843 9844
spec 9456 9243 9457
spec 9845 1 9846
subst 9746 9748 9252 9842 9847
= 9114 64
subst 9849 7319 9244 9489 9117
subst 9743 9744 9252 9848 9850
refl 9740
law 9852
subst 9742 7902 9252 9851 9853
+ 1 9114
= 9120 9855
= 9111 1
= 9111 8076
= 9110 1
= 9110 70
refl 9104
law 9861
subst 9860 7319 9244 9489 9862
subst 9859 9278 9134 9323 9863
refl 9105
law 9865
subst 9858 9104 9134 9864 9866
subst 9857 9162 9127 9199 9867
+ 9105 7902
refl 9869
law 9870
subst 9856 9105 9127 9868 9871
subst 9121 9740 9505 9854 9872
subst 9121 9505 9130 9739 9873
subst 9121 9130 9098 9504 9874
subst 9113 7902 17 9119 9875
subst 9103 9105 260 9109 9876
mp 9099 9100 9877
intro 9878
mp 9096 1665 9879
intro 9880
gen 9881
mp 9090 1665 9882
intro 9883
dne 9884
mp 9087 1665 9885
intro 9886
gen 9887
mp 630 9082 9888
intro 9889
dne 9890
mp 644 9076 9891
intro 9892
intro 9893
intro 9894
gen 9895
gen 9896
gen 9897
gen 9898
gen 9899
mp 654 9069 9900
intro 9901
+ 3900 17
* 308 9903
+ 112 9904
= 9905 1
* 1 1393
* 17 112
* 1 9908
* 112 112
* 17 9910
* 1 9911
+ 17 9908
+ 5 9913
+ 9912 9914
+ 9909 9915
+ 9907 9916
+ 64 9917
* 5 9903
+ 9919 112
* 9920 306
+ 9921 17
= 1 9922
= 9922 1
+ 9912 9913
+ 9909 9925
+ 9907 9926
+ 64 9927
+ 9928 5
* 5 17
* 5 5684
* 112 127
* 5 9932
* 127 127
* 112 9934
* 5 9935
+ 112 9932
+ 9936 9937
+ 9933 9938
+ 9931 9939
+ 9930 9940
+ 9941 17
= 9942 1
+ 9927 5
+ 64 9944
+ 9940 17
+ 9930 9946
+ 9930 1
= 9947 9948
= 9946 1
+ 9926 5
+ 9907 9951
+ 9939 17
+ 9931 9953
+ 9931 1
= 9954 9955
= 9953 1
+ 9925 5
+ 9909 9958
+ 9938 17
+ 9933 9960
+ 9933 1
= 9961 9962
= 9960 1
+ 9913 5
+ 9912 9965
+ 9937 17
+ 9936 9967
+ 9936 1
= 9968 9969
= 9967 1
+ 5 9908
+ 17 9972
+ 112 25
+ 17 113
= 9974 9975
spec 4317 5 4318
spec 9976 9908 9977
+ 9908 5
+ 17 9979
+ 9932 17
+ 112 9981
= 9982 113
+ 9932 1
+ 1 9932
= 9984 9985
spec 15 9908 1665
spec 9986 5 9987
refl 9980
law 9989
subst 9983 9979 9972 9988 9990
+ 9937 1
+ 112 9984
= 9992 9993
spec 4336 9908 4337
spec 9994 5 9995
subst 9971 9980 9973 9991 9996
subst 9971 9973 9914 9978 9997
refl 9966
law 9999
subst 9970 9965 9914 9998 10000
+ 9938 1
+ 9936 9992
= 10002 10003
* 389 389
* 127 10005
* 17 10006
+ 10007 5
+ 10008 1
+ 10007 8
= 10009 10010
all 10011
spec 23 9912 1665
spec 10012 9913 10013
spec 10004 5 10014
subst 9964 9966 9915 10001 10015
refl 9959
law 10017
subst 9963 9958 9915 10016 10018
+ 9939 1
+ 9933 10002
= 10020 10021
* 17 9122
+ 10023 5
+ 10024 1
+ 10023 8
= 10025 10026
all 10027
spec 23 9909 1665
spec 10028 9925 10029
spec 10022 5 10030
subst 9957 9959 9916 10019 10031
refl 9952
law 10033
subst 9956 9951 9916 10032 10034
+ 9940 1
+ 9931 10020
= 10036 10037
* 17 935
+ 10039 5
+ 10040 1
+ 10039 8
= 10041 10042
all 10043
spec 23 9907 1665
spec 10044 9926 10045
spec 10038 5 10046
subst 9950 9952 9917 10035 10047
refl 9945
law 10049
subst 9949 9944 9917 10048 10050
+ 9941 1
+ 9930 10036
= 10052 10053
+ 9979 1
+ 9908 8
= 10055 10056
all 10057
spec 23 64 1665
spec 10058 9927 10059
spec 10054 5 10060
subst 9943 9945 9918 10051 10061
= 9922 42
= 9921 1
+ 9909 17
+ 64 10065
* 10066 4253
+ 9933 112
+ 9930 10068
* 10069 4309
= 10070 1
+ 64 9907
+ 10072 9926
+ 9930 9931
+ 10074 1
+ 9930 9955
= 10075 10076
spec 10058 9907 10059
spec 10077 9926 10078
* 64 4253
* 10065 4253
+ 10080 10081
* 9930 4309
* 10068 4309
+ 10083 10084
= 10085 1
+ 10072 10081
+ 10074 10084
= 10088 10075
= 10084 1
+ 9909 9912
+ 10091 9913
+ 9933 9936
+ 10093 1
+ 9933 9969
= 10094 10095
spec 10028 9912 10029
spec 10096 9913 10097
* 9909 4253
* 17 4253
+ 10099 10100
* 9933 4309
* 112 4309
+ 10102 10103
= 10104 1
+ 10091 10100
+ 10093 10103
= 10107 10094
= 10103 1
+ 9291 9908
* 112 51
+ 10111 9932
= 10112 9985
spec 53 17 1665
refl 10110
law 10115
subst 10113 9291 17 10114 10116
* 112 233
+ 10111 435
= 10118 10119
* 127 8
+ 3479 3404
= 10121 10122
all 10123
spec 74 17 1665
spec 10124 51 10125
spec 10120 112 10126
subst 10109 10110 9913 10117 10127
refl 10106
law 10129
subst 10108 10100 9913 10128 10130
+ 1 10103
= 10104 10132
= 10102 1
* 9909 51
* 9909 112
+ 10135 10136
* 9933 51
* 9933 127
+ 10138 10139
= 10140 1
+ 9909 10136
+ 9933 10139
= 10143 9962
= 10139 1
* 9908 112
* 1 10146
* 9932 127
* 5 10148
= 10149 59
* 9932 1
* 112 3404
= 10151 10152
all 4195
spec 86 17 1665
spec 10154 112 10155
spec 10153 112 10156
refl 10147
law 10158
subst 10150 10146 9911 10157 10159
* 9933 1
* 5 10151
= 10161 10162
spec 85 9908 4182
spec 10163 112 10164
subst 10145 10147 9912 10160 10165
refl 10142
law 10167
subst 10144 10136 9912 10166 10168
+ 1 10139
= 10140 10170
spec 53 9909 1665
refl 10137
law 10173
subst 10171 10135 9909 10172 10174
subst 10141 10142 10091 10169 10175
* 9933 233
+ 10138 10161
= 10177 10178
* 10023 8
* 10023 5
* 10023 1
+ 10181 10182
= 10180 10183
all 10184
spec 74 9909 1665
spec 10185 51 10186
spec 10179 112 10187
subst 10134 10137 10091 10176 10188
refl 10101
law 10190
subst 10133 10099 10091 10189 10191
subst 10105 10106 10092 10131 10192
* 10068 1
+ 10161 435
= 10194 10195
* 10024 1
+ 10182 59
= 10197 10198
all 10199
spec 80 9909 1665
spec 10200 17 10201
spec 10196 4253 10202
subst 10090 10101 10092 10193 10203
subst 10090 10092 9926 10098 10204
refl 10087
law 10206
subst 10089 10081 9926 10205 10207
+ 1 10084
= 10085 10209
= 10083 1
* 64 51
* 64 112
+ 10212 10213
* 9930 51
* 9930 127
+ 10215 10216
= 10217 1
+ 64 10213
+ 9930 10216
= 10220 9948
* 9930 1
* 5 70
= 10222 10223
spec 85 5 4182
spec 10224 112 10225
refl 10219
law 10227
subst 10221 10213 9907 10226 10228
+ 1 10216
= 10217 10230
spec 53 64 1665
refl 10214
law 10233
subst 10231 10212 64 10232 10234
subst 10218 10219 10072 10229 10235
* 9930 233
+ 10215 10222
= 10237 10238
* 9908 8
* 9908 5
* 9908 1
+ 10241 10242
= 10240 10243
all 10244
spec 74 64 1665
spec 10245 51 10246
spec 10239 112 10247
subst 10211 10214 10072 10236 10248
refl 10082
law 10250
subst 10210 10080 10072 10249 10251
subst 10086 10087 10073 10208 10252
* 10069 1
+ 10222 10194
= 10254 10255
* 9979 1
+ 10242 59
= 10257 10258
all 10259
spec 80 64 1665
spec 10260 10065 10261
spec 10256 4253 10262
subst 10071 10082 10073 10253 10263
subst 10071 10073 9928 10079 10264
* 10066 304
* 10069 306
= 10267 10254
= 306 1
spec 9682 51 9683
= 1 4321
= 4321 1
= 9467 193
add0 112
law 10274
refl 4288
law 10276
subst 10273 4026 112 10275 10277
addS 112 0
law 10279
subst 10272 4288 304 10278 10280
refl 4284
law 10282
subst 10271 4284 304 10281 10283
subst 10269 4284 4253 10270 10284
refl 10266
law 10286
subst 10268 304 4253 10285 10287
* 1 306
= 9921 10289
= 9920 1
+ 64 9909
+ 10292 17
+ 9930 9933
+ 10294 1
+ 9930 9962
= 10295 10296
spec 10058 9909 10059
spec 10297 17 10298
= 9920 4280
= 9919 1
* 1 9972
* 5 25
+ 9930 59
= 10303 10304
spec 73 5 9341
spec 10305 9908 10306
= 9919 59
= 9903 1
= 9903 42
spec 4186 17 4187
refl 610
law 10312
subst 10310 518 9908 10311 10313
subst 10309 9979 9972 9988 10314
refl 613
law 10316
subst 10308 610 9972 10315 10317
subst 10301 10302 10292 10307 10318
refl 614
law 10320
subst 10300 613 10292 10319 10321
subst 10291 10293 10066 10299 10322
refl 615
law 10324
subst 10290 614 10066 10323 10325
subst 10064 10266 10067 10288 10326
subst 10064 10067 9928 10265 10327
refl 616
law 10329
subst 10063 615 9928 10328 10330
subst 9924 9929 9918 10062 10331
subst 9923 616 9918 10332 10330
+ 9912 9972
+ 9909 10334
+ 9907 10335
+ 64 10336
+ 17 10337
+ 17 9932
+ 9936 10339
+ 9933 10340
+ 9931 10341
+ 9930 10342
+ 112 10343
= 10344 1
+ 17 10336
+ 64 10346
+ 112 10342
+ 9930 10348
= 10349 9948
= 10348 1
+ 17 10335
+ 9907 10352
+ 112 10341
+ 9931 10354
= 10355 9955
= 10354 1
+ 17 10334
+ 9909 10358
+ 112 10340
+ 9933 10360
= 10361 9962
= 10360 1
+ 9912 9973
+ 112 10339
+ 9936 10365
= 10366 9969
refl 10364
law 10368
subst 10367 9973 9914 9978 10369
+ 112 9969
+ 9936 113
= 10371 10372
spec 4317 9912 4318
spec 10373 9972 10374
subst 10363 10364 9915 10370 10375
refl 10359
law 10377
subst 10362 10358 9915 10376 10378
+ 112 9962
+ 9933 113
= 10380 10381
spec 4317 9909 4318
spec 10382 10334 10383
subst 10357 10359 9916 10379 10384
refl 10353
law 10386
subst 10356 10352 9916 10385 10387
+ 112 9955
+ 9931 113
= 10389 10390
spec 4317 9907 4318
spec 10391 10335 10392
subst 10351 10353 9917 10388 10393
refl 10347
law 10395
subst 10350 10346 9917 10394 10396
+ 112 9948
+ 9930 113
= 10398 10399
spec 4317 64 4318
spec 10400 10336 10401
subst 10345 10347 9918 10397 10402
= 9905 113
= 9904 1
+ 1 1080
+ 51 10406
* 10407 9972
+ 5 338
+ 51 10409
* 10410 10339
= 10411 1
+ 9907 10091
+ 64 10413
+ 9972 10414
+ 9931 10093
+ 9930 10416
+ 10339 10417
= 10418 1
+ 9912 9908
+ 9909 10420
+ 9907 10421
+ 64 10422
+ 5 10423
+ 9936 9932
+ 9933 10425
+ 9931 10426
+ 9930 10427
+ 17 10428
= 10429 1
+ 5 10422
+ 64 10431
+ 17 10427
+ 9930 10433
= 10434 9948
= 10433 1
+ 5 10421
+ 9907 10437
+ 17 10426
+ 9931 10439
= 10440 9955
= 10439 1
+ 5 10420
+ 9909 10443
+ 17 10425
+ 9933 10445
= 10446 9962
+ 17 9969
+ 9936 25
= 10448 10449
spec 9536 9912 9537
spec 10450 9908 10451
refl 10444
law 10453
subst 10447 10443 10334 10452 10454
+ 17 9962
+ 9933 25
= 10456 10457
spec 9536 9909 9537
spec 10458 10420 10459
subst 10442 10444 10335 10455 10460
refl 10438
law 10462
subst 10441 10437 10335 10461 10463
+ 17 9955
+ 9931 25
= 10465 10466
spec 9536 9907 9537
spec 10467 10421 10468
subst 10436 10438 10336 10464 10469
refl 10432
law 10471
subst 10435 10431 10336 10470 10472
+ 17 9948
+ 9930 25
= 10474 10475
spec 9536 64 9537
spec 10476 10422 10477
subst 10430 10432 10337 10473 10478
+ 9908 10414
+ 5 10480
+ 9932 10417
+ 17 10482
= 10483 25
= 10482 1
+ 9908 10413
+ 64 10486
+ 9932 10416
+ 9930 10488
= 10489 9948
= 10488 1
+ 9908 10091
+ 9907 10492
+ 9932 10093
+ 9931 10494
= 10495 9955
= 10494 1
+ 9908 9912
+ 9909 10498
+ 9932 9936
+ 9933 10500
= 10501 9962
spec 9986 9912 9987
refl 10499
law 10504
subst 10502 10498 10420 10503 10505
+ 9932 9962
+ 9933 9984
= 10507 10508
+ 9122 8
+ 9122 1
+ 5 10511
= 10510 10512
all 10513
spec 34 9908 1665
spec 10514 9909 10515
spec 10509 9912 10516
subst 10497 10499 10421 10506 10517
refl 10493
law 10519
subst 10496 10492 10421 10518 10520
+ 9932 9955
+ 9931 9984
= 10522 10523
spec 10514 9907 10515
spec 10524 10091 10525
subst 10491 10493 10422 10521 10526
refl 10487
law 10528
subst 10490 10486 10422 10527 10529
+ 9932 9948
+ 9930 9984
= 10531 10532
spec 10514 64 10515
spec 10533 10413 10534
subst 10485 10487 10423 10530 10535
refl 10481
law 10537
subst 10484 10480 10423 10536 10538
+ 10339 1
+ 17 9984
= 10540 10541
spec 9195 9908 9196
spec 10542 10414 10543
subst 10419 10481 10424 10539 10544
subst 10419 10424 10337 10479 10545
* 51 9972
* 10406 9972
+ 10547 10548
* 51 10339
* 10409 10339
+ 10550 10551
= 10552 1
+ 9972 10548
+ 10339 10551
= 10555 10540
= 10551 1
+ 9907 9912
+ 10292 10558
+ 9931 9936
+ 10294 10560
= 10561 1
+ 9909 10558
+ 64 10563
+ 9933 10560
+ 9930 10565
= 10566 9948
+ 9933 9955
+ 9931 9962
= 10568 10569
+ 10023 1
+ 5 10571
= 10026 10572
all 10573
spec 34 9909 1665
spec 10574 9907 10575
spec 10570 9912 10576
refl 10564
law 10578
subst 10567 10563 10413 10577 10579
spec 10297 10558 10298
subst 10562 10564 10414 10580 10581
* 1080 9972
+ 10302 10583
* 5 10339
* 338 10339
+ 10585 10586
= 10587 1
+ 10292 10583
+ 10294 10586
= 10590 10295
= 10586 1
* 1080 5
* 1080 9908
+ 10593 10594
* 338 17
* 338 9932
+ 10596 10597
= 10598 1
+ 9907 10594
+ 9931 10597
= 10601 9955
= 10597 1
* 112 9908
* 1 10604
* 127 9932
* 5 10606
= 10607 59
= 10606 1
* 518 112
* 3900 127
= 10611 3322
refl 10610
law 10613
subst 10612 518 9908 10311 10614
= 1 10611
* 3900 1
* 127 435
= 10617 10618
spec 4200 17 4201
spec 10619 112 10620
subst 10616 10610 10604 10621 10614
subst 10609 10610 10146 10615 10622
subst 10609 10146 9911 10157 10623
refl 10605
law 10625
subst 10608 10604 9911 10624 10626
spec 4181 9908 4183
subst 10603 10605 9912 10627 10628
refl 10600
law 10630
subst 10602 10594 9912 10629 10631
+ 1 10597
= 10598 10633
= 10596 1
* 1 148
* 5 146
= 10637 59
spec 4186 5 4187
refl 10636
law 10640
subst 10638 148 1393 10639 10641
spec 4181 5 4183
subst 10635 10636 9907 10642 10643
refl 10595
law 10645
subst 10634 10593 9907 10644 10646
subst 10599 10600 10558 10632 10647
* 338 25
+ 10596 4179
= 10649 10650
* 17 389
* 10652 8
* 10652 5
* 10652 1
+ 10654 10655
= 10653 10656
all 10657
spec 74 1080 1665
spec 10658 5 10659
spec 10651 9908 10660
subst 10592 10595 10558 10648 10661
refl 10589
law 10663
subst 10591 10583 10558 10662 10664
+ 1 10586
= 10587 10666
refl 10584
law 10668
subst 10667 10302 10292 10307 10669
subst 10588 10589 10559 10665 10670
* 10409 1
+ 59 4179
= 10672 10673
spec 79 1080 9367
spec 10674 9972 10675
subst 10557 10584 10559 10671 10676
subst 10557 10559 10414 10582 10677
refl 10554
law 10679
subst 10556 10548 10414 10678 10680
+ 1 10551
= 10552 10682
= 10550 1
* 51 9908
+ 245 10685
* 51 9932
+ 4996 10687
= 10688 1
+ 5 10685
+ 17 10687
= 10691 25
spec 56 9908 1665
refl 10690
law 10694
subst 10692 10685 9908 10693 10695
+ 1 10687
= 10688 10697
spec 56 5 1665
refl 10686
law 10700
subst 10698 245 5 10699 10701
subst 10689 10690 9972 10696 10702
* 51 25
+ 4996 55
= 10704 10705
* 51 8
+ 245 55
= 10707 10708
all 10709
spec 74 51 1665
spec 10710 5 10711
spec 10706 9908 10712
subst 10684 10686 9972 10703 10713
refl 10549
law 10715
subst 10683 10547 9972 10714 10716
subst 10553 10554 10415 10681 10717
* 10410 1
+ 55 10672
= 10719 10720
spec 9456 10406 9457
spec 10721 9972 10722
subst 10412 10549 10415 10718 10723
subst 10412 10415 10337 10546 10724
* 10407 610
* 10410 9903
= 10727 10719
refl 10726
law 10729
subst 10728 610 9972 10315 10730
* 1 9903
= 9904 10732
= 308 1
+ 10406 51
+ 10409 51
= 10736 1
+ 51 1080
+ 1 10738
+ 5 233
+ 51 8
= 10740 10741
spec 34 1 1665
spec 33 51 10743
spec 10742 1080 10744
+ 1080 51
+ 1 10746
+ 338 51
+ 5 10748
= 10749 8
+ 338 1
+ 1 338
= 10751 10752
spec 15 1080 1665
spec 10753 51 10754
refl 10747
law 10756
subst 10750 10746 10738 10755 10757
+ 10409 1
+ 5 10751
= 10759 10760
spec 22 1080 9237
spec 10761 51 10762
subst 10737 10747 10739 10758 10763
subst 10737 10739 10407 10745 10764
s 10406
= 1 10736
+ 10406 0
s 10768
+ 10409 0
s 10770
= 10771 193
add0 10406
law 10773
refl 10769
law 10775
subst 10772 10768 10406 10774 10776
addS 10406 0
law 10778
subst 10737 10769 10766 10777 10779
refl 10735
law 10781
subst 10767 10735 10766 10780 10782
= 308 193
= 307 1
* 4253 1
* 4309 5
= 10787 1
+ 55 435
+ 245 3479
= 10790 1
+ 1 435
+ 5 3479
= 10793 8
refl 10792
law 10795
subst 10794 435 1080 4188 10796
+ 1 3479
= 10790 10798
refl 10789
law 10800
subst 10799 55 1 9838 10801
subst 10791 10792 10406 10797 10802
* 4309 1
+ 55 3404
= 10804 10805
spec 9456 112 9457
spec 10806 1 10807
subst 10788 10789 10406 10803 10808
= 307 64
refl 473
law 10811
subst 10810 304 4253 10285 10812
subst 10785 10786 10406 10809 10813
refl 609
law 10815
subst 10784 473 10406 10814 10816
subst 10734 10766 10735 10783 10817
subst 10734 10735 10407 10765 10818
refl 611
law 10820
subst 10733 609 10407 10819 10821
subst 10405 10726 10408 10731 10822
subst 10405 10408 10337 10725 10823
refl 612
law 10825
subst 10404 611 10337 10824 10826
subst 9906 10338 9918 10403 10827
subst 9906 9918 616 10333 10828
gen 10829
gen 10830
gen 10831
gen 10832
mp 621 9902 10833
intro 10834
imp 588 8642
all 10836
imp 10837 89
all 10838
imp 10839 89
imp 204 10840
all 10841
spec 10841 1 1665
spec 92 1 1665
mp 92 10843 10844
intro 10845
imp 472 8642
all 10847
imp 10848 89
all 10849
imp 10850 89
imp 219 10851
imp 10841 10852
all 10853
= 7 0
imp 10855 89
all 10856
imp 10857 89
imp 10858 599
all 10859
imp 10860 89
all 10861
imp 10862 89
imp 97 10863
ind 10841
* 6 112
s 10866
* 10867 1
* 266 0
s 10869
= 10868 10870
imp 10871 89
all 10872
imp 10873 89
imp 10858 10874
all 10875
spec 10861 0 1665
spec 181 1 1665
imp 97 186
imp 388 10879
imp 108 2240
imp 1359 10881
all 10882
spec 125 193 1665
spec 10883 0 10884
spec 10880 1 10885
mp 10858 10886 1665
spec 97 1 1665
mp 97 10887 10888
mp 180 10878 10889
intro 10890
dne 10891
intro 10892
gen 10893
mp 10876 10877 10894
intro 10895
intro 10896
mp 10864 10865 10897
spec 7861 5 7862
mp 102 10899 7864
mp 219 10900 1665
mp 204 1665 10901
= 7 306
imp 10903 89
all 10904
imp 10905 89
* 7350 17
s 10907
= 8652 10908
imp 10909 89
all 10910
imp 10911 89
imp 10906 10912
all 10913
imp 10914 89
all 10915
imp 10916 89
* 549 5
= 10918 8864
imp 10919 89
all 10920
imp 10921 89
imp 10922 89
all 10923
= 113 112
imp 10925 89
all 10926
imp 10927 89
* 678 5
= 10929 8875
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
all 10934
imp 10935 89
imp 8633 10936
imp 8803 10937
imp 7348 10938
imp 1263 10939
imp 1621 7394
imp 369 10941
all 10942
* 825 5
s 8900
= 10944 10945
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
all 10950
imp 10951 89
imp 219 10952
imp 7471 10953
imp 10943 10954
imp 1901 10955
all 10956
= 59 280
imp 10958 89
all 10959
imp 10960 89
imp 533 10961
imp 369 10962
all 10963
* 857 5
* 6608 1
s 10966
= 10965 10967
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
imp 219 10974
imp 544 10975
imp 10964 10976
imp 2005 10977
all 10978
all 10979
spec 565 112 1665
spec 10980 17 10981
spec 10957 17 10982
spec 10940 5 10983
mp 529 10984 1665
mp 540 10985 1665
spec 92 17 1665
mp 10928 10986 10987
mp 879 10988 1665
= 7 723
imp 10990 89
all 10991
imp 10992 89
* 9005 17
s 10994
= 9037 10995
imp 10996 89
all 10997
imp 10998 89
imp 10993 10999
all 11000
imp 11001 89
all 11002
imp 11003 89
= 7 927
imp 11005 89
all 11006
imp 11007 89
* 7611 1
* 7642 17
s 11010
= 11009 11011
imp 11012 89
all 11013
imp 11014 89
imp 11008 11015
all 11016
imp 11017 89
all 11018
imp 11019 89
* 127 10995
+ 11021 17
* 9005 11022
s 11023
= 9037 11024
imp 11025 89
all 11026
imp 11027 89
imp 10993 11028
all 11029
* 17 8864
+ 11031 1
spec 11018 11032 1665
* 857 1
= 11034 5
imp 11035 89
all 11036
imp 11037 89
s 9114
* 8701 11039
* 112 11039
+ 11041 5
* 7350 11042
s 11043
= 1 11024
* 9005 1
s 11046
* 127 11047
+ 11048 1
* 9005 11049
s 11050
* 9007 11047
= 11051 11052
* 7642 1
s 11054
* 5 11055
+ 11056 1
* 7642 11057
s 11058
* 7642 5
s 11060
* 11061 11055
= 11059 11062
all 11063
spec 576 7350 1665
spec 11064 112 11065
spec 11053 5 11066
refl 11044
law 11068
subst 11045 11044 11040 11067 11069
= 1 127
imp 11071 89
* 9007 10995
= 9037 11073
imp 11074 89
all 11075
imp 11076 89
* 7642 389
s 11078
= 11034 11079
imp 11080 89
all 11081
imp 11082 89
* 11079 5
= 11034 11084
imp 11085 89
all 11086
imp 11087 89
imp 11083 11088
= 8957 17
imp 11090 89
all 11091
imp 11092 89
= 8957 69
imp 11094 89
all 11095
imp 11096 89
imp 11093 11097
all 11098
* 193 260
s 11100
spec 446 11101 1665
spec 11099 8701 11102
spec 11089 11039 11103
= 11009 11079
imp 11105 89
all 11106
imp 11107 89
imp 9034 11108
spec 11109 1 1665
spec 210 1 1665
spec 209 127 11111
spec 449 1 1665
spec 448 127 11113
mp 10993 11114 1665
mp 1333 11112 11115
mp 11072 11116 1665
mp 2411 11110 11117
mp 9041 11104 11118
mp 11077 1665 11119
intro 11120
* 7642 112
s 11122
* 11079 11123
= 11009 11124
imp 11125 89
all 11126
imp 11127 89
subst 2419 1 127 1665 2490
* 927 280
s 11130
* 11131 1
= 11132 5
imp 11133 89
all 11134
imp 11135 89
* 11039 8701
= 1 11073
* 9007 1
* 1 9007
= 11139 11140
spec 66 8701 1665
spec 11141 11039 11142
refl 11040
law 11144
subst 11138 11040 11137 11143 11145
* 6578 1
= 11147 10995
imp 11148 89
all 11149
imp 11150 89
= 11132 11123
imp 11152 89
all 11153
imp 11154 89
* 11123 5
= 11132 11156
imp 11157 89
all 11158
imp 11159 89
imp 11155 11160
* 1934 862
s 11162
* 11163 1
= 11164 17
imp 11165 89
all 11166
imp 11167 89
= 11164 69
imp 11169 89
all 11170
imp 11171 89
imp 11168 11172
all 11173
spec 446 6549 1665
spec 11174 11039 11175
spec 11161 8701 11176
* 6549 17
= 11178 11039
spec 11149 17 1665
mp 11179 11180 1665
intro 11181
mp 11151 11177 11182
subst 11136 11137 11040 11146 11183
subst 11128 127 1 11129 11184
mp 11077 1665 11185
intro 11186
mp 11072 11121 11187
intro 11188
dne 11189
subst 11038 11040 11044 11070 11190
intro 11191
gen 11192
mp 11030 11033 11193
intro 11194
mp 11020 1665 11195
intro 11196
gen 11197
mp 10921 1665 11198
intro 11199
dne 11200
mp 11004 1665 11201
intro 11202
gen 11203
mp 10924 10989 11204
intro 11205
dne 11206
mp 10917 1665 11207
intro 11208
gen 11209
mp 10839 10902 11210
intro 11211
dne 11212
intro 11213
intro 11214
gen 11215
mp 10854 10898 11216
mp 10842 10846 11217
intro 11218
intro 11219
gen 11220
gen 11221
mp 608 10835 11222
intro 11223
s 148
* 17 11225
+ 11226 5
* 112 11227
s 11228
= 11229 1
* 17 17
* 5 11231
* 1 11232
+ 5515 9930
+ 11233 11234
+ 51 11235
s 518
* 11237 11225
= 1 11238
= 11238 1
+ 51 9930
+ 51 5515
* 11241 11242
+ 51 9908
+ 51 1393
* 11244 11245
= 11246 1
+ 11233 9930
+ 11242 11248
* 5 9911
+ 11250 9908
+ 11245 11251
= 11252 1
+ 5515 11248
+ 51 11254
+ 1393 11251
+ 51 11256
= 11257 233
+ 11250 1
+ 1393 11259
+ 1393 1
+ 11250 11261
= 11260 11262
+ 5684 8
+ 5684 1
+ 5 11265
= 11264 11266
all 11267
spec 34 5515 1665
spec 11268 11233 11269
spec 11263 9930 11270
refl 11255
law 11272
subst 11258 11254 11235 11271 11273
+ 11245 1
+ 51 11261
= 11275 11276
+ 9452 1
= 11278 10741
all 11279
spec 23 51 1665
spec 11280 5515 11281
spec 11277 11248 11282
subst 11253 11255 11236 11274 11283
* 51 11242
* 9930 11242
+ 11285 11286
* 51 11245
* 9908 11245
+ 11288 11289
= 11290 1
+ 11242 11286
+ 11245 11289
= 11293 11275
= 11289 1
+ 9930 11233
+ 9908 1
+ 1 9908
= 11297 11298
spec 15 9930 1665
spec 11299 11233 11300
* 9930 5515
+ 10215 11302
* 9908 51
* 9908 1393
+ 11304 11305
= 11306 1
+ 9930 11302
+ 9908 11305
= 11309 11297
= 11305 1
* 1 11231
* 5 11312
* 5 9910
* 17 11314
= 11315 1
* 64 11231
spec 10224 11231 10225
* 59 11231
* 69 9910
* 1 9910
= 11320 11321
= 70 5515
spec 66 5 1665
spec 11323 1 11324
refl 11319
law 11326
subst 11322 59 64 11325 11327
= 1 11320
* 148 1
* 112 59
= 11330 11331
all 11332
spec 86 5 1665
spec 11333 1 11334
spec 84 11231 11335
subst 11329 11319 11313 11336 11327
subst 11316 11319 11317 11328 11337
subst 11316 11317 11233 11318 11338
* 17 5515
* 5 11340
* 112 1393
* 17 11342
= 11343 70
= 11342 1
* 5515 17
* 1393 1
* 5 435
= 11347 11348
spec 85 17 4182
spec 11349 17 11350
* 70 17
* 148 112
= 11353 1080
= 435 1080
spec 66 17 1665
spec 11355 1 11356
refl 11352
law 11358
subst 11354 70 5515 11357 11359
= 1 11353
spec 10154 1 10155
spec 11332 17 11362
subst 11361 11352 11340 11363 11359
subst 11345 11352 11346 11360 11364
subst 11345 11346 11312 11351 11365
refl 11341
law 11367
subst 11344 11340 11312 11366 11368
* 17 435
= 10242 11370
spec 11333 17 11334
spec 11371 5515 11372
subst 11311 11341 11313 11369 11373
subst 11311 11313 11233 11339 11374
refl 11308
law 11376
subst 11310 11302 11233 11375 11377
+ 1 11305
= 11306 11379
spec 53 9930 1665
refl 11303
law 11382
subst 11380 10215 9930 11381 11383
subst 11307 11308 11296 11378 11384
* 9908 233
+ 11304 10242
= 11386 11387
* 9932 8
* 9932 5
+ 11390 10151
= 11389 11391
all 11392
spec 74 9930 1665
spec 11393 51 11394
spec 11388 5515 11395
subst 11295 11303 11296 11385 11396
subst 11295 11296 11248 11301 11397
refl 11292
law 11399
subst 11294 11286 11248 11398 11400
+ 1 11289
= 11290 11402
= 11288 1
* 51 51
* 51 5515
+ 11405 11406
* 51 1393
+ 11405 11408
= 11409 1
+ 51 11406
+ 51 11408
= 11412 233
spec 56 5515 1665
refl 11411
law 11415
subst 11413 11406 5515 11414 11416
+ 1 11408
= 11409 11418
spec 56 51 1665
refl 11407
law 11421
subst 11419 11405 51 11420 11422
subst 11410 11411 11242 11417 11423
* 51 233
+ 11405 55
= 11425 11426
spec 10710 51 10711
spec 11427 5515 11428
subst 11404 11407 11242 11424 11429
refl 11287
law 11431
subst 11403 11285 11242 11430 11432
subst 11291 11292 11249 11401 11433
* 11244 1
+ 55 10242
= 11435 11436
spec 9456 9930 9457
spec 11437 11242 11438
subst 11247 11287 11249 11434 11439
subst 11247 11249 11236 11284 11440
* 11241 567
* 11244 11225
= 11443 11435
= 11225 1
+ 5515 51
+ 1 1393
= 11261 11447
spec 15 5515 1665
spec 11448 51 11449
s 5515
+ 1393 51
= 1 11452
= 11452 1
+ 5515 0
s 11455
+ 1393 0
s 11457
= 11458 193
add0 5515
law 11460
refl 11456
law 11462
subst 11459 11455 5515 11461 11463
addS 5515 0
law 11465
subst 11454 11456 11451 11464 11466
refl 11446
law 11468
subst 11453 11446 11451 11467 11469
= 11225 193
refl 567
law 11472
subst 11471 70 5515 11357 11473
subst 11445 11451 11446 11470 11474
subst 11445 11446 11242 11450 11475
refl 11442
law 11477
subst 11444 567 11242 11476 11478
* 1 11225
= 11238 11480
= 11237 1
+ 9930 51
spec 11299 51 11300
s 9930
+ 9908 51
= 1 11486
= 11486 1
+ 9930 0
s 11489
+ 9908 0
s 11491
= 11492 193
add0 9930
law 11494
refl 11490
law 11496
subst 11493 11489 9930 11495 11497
addS 9930 0
law 11499
subst 11488 11490 11485 11498 11500
refl 11483
law 11502
subst 11487 11483 11485 11501 11503
= 11237 193
spec 11355 5 11356
refl 572
law 11507
subst 11505 69 9930 11506 11508
subst 11482 11485 11483 11504 11509
subst 11482 11483 11241 11484 11510
refl 573
law 11512
subst 11481 572 11241 11511 11513
subst 11240 11442 11243 11479 11514
subst 11240 11243 11236 11441 11515
subst 11239 573 11236 11516 11513
+ 11235 51
+ 1393 9908
+ 11250 11519
+ 11520 51
= 11521 1
+ 51 11234
+ 11233 11523
+ 11250 233
+ 51 11259
= 11525 11526
* 17 9935
+ 11528 8
+ 11528 1
+ 5 11530
= 11529 11531
all 11532
spec 34 11233 1665
spec 11533 51 11534
spec 11527 11234 11535
+ 11234 51
+ 11233 11537
+ 11519 51
+ 11250 11539
= 11540 11259
= 11539 1
+ 5515 11241
+ 1393 233
= 11544 11276
spec 11268 51 11269
spec 11545 9930 11546
+ 5515 11483
+ 1393 11486
= 11549 11261
refl 11548
law 11551
subst 11550 11483 11241 11484 11552
+ 11519 1
+ 1393 11297
= 11554 11555
+ 5684 5
+ 11557 1
= 11558 11264
all 11559
spec 23 5515 1665
spec 11560 9930 11561
spec 11556 51 11562
subst 11542 11548 11543 11553 11563
subst 11542 11543 11523 11547 11564
refl 11538
law 11566
subst 11541 11537 11523 11565 11567
+ 11520 1
+ 11250 11554
= 11569 11570
+ 11528 5
+ 11572 1
= 11573 11529
all 11574
spec 23 11233 1665
spec 11575 11234 11576
spec 11571 51 11577
subst 11522 11538 11524 11568 11578
subst 11522 11524 11236 11536 11579
s 11235
= 1 11521
+ 11235 0
s 11583
+ 11520 0
s 11585
= 11586 193
add0 11235
law 11588
refl 11584
law 11590
subst 11587 11583 11235 11589 11591
addS 11235 0
law 11593
subst 11522 11584 11581 11592 11594
refl 11518
law 11596
subst 11582 11518 11581 11595 11597
= 11229 193
= 11228 1
* 1 9930
+ 11601 5
+ 1 11602
* 17 11603
* 5 9908
+ 11605 17
+ 5 11606
* 112 11607
= 11608 1
* 17 11602
+ 70 11610
* 112 11606
+ 148 11612
= 11613 1
+ 5515 11610
+ 1393 11612
= 11616 11261
= 11612 1
* 17 11601
+ 11619 69
* 112 11605
+ 11621 518
= 11622 1
+ 11233 69
+ 11250 518
= 11625 11259
refl 11624
law 11627
subst 11626 69 9930 11506 11628
+ 1 518
= 11622 11630
= 11621 1
* 17 9930
* 1 11633
* 5 10604
= 11635 59
= 10604 1
* 9930 17
spec 11371 17 11372
* 69 17
= 10610 1080
refl 11640
law 11642
subst 11641 69 9930 11506 11643
= 1 10610
* 518 1
* 112 70
= 11646 11647
spec 10154 5 10155
spec 11648 17 11649
subst 11645 11640 11633 11650 11643
subst 11637 11640 11638 11644 11651
subst 11637 11638 11232 11639 11652
refl 11634
law 11654
subst 11636 11633 11232 11653 11655
* 5515 9930
spec 11349 9930 11350
* 70 9930
* 148 9908
= 11660 9909
refl 11659
law 11662
subst 11661 70 5515 11357 11663
= 1 11660
spec 11332 9930 11362
subst 11665 11659 11619 11666 11663
subst 11632 11659 11657 11664 11667
subst 11632 11657 11634 11658 11668
subst 11632 11634 11233 11656 11669
refl 11620
law 11671
subst 11631 11619 11233 11670 11672
subst 11623 11624 11248 11629 11673
+ 11605 1
* 112 11675
+ 11621 435
= 11676 11677
spec 10124 11601 10125
spec 11678 5 11679
subst 11618 11620 11248 11674 11680
refl 11615
law 11682
subst 11617 11610 11248 11681 11683
+ 1 11612
= 11613 11685
refl 11611
law 11687
subst 11686 70 5515 11357 11688
subst 11614 11615 11254 11684 11689
spec 10124 1 10125
spec 9304 11602 11691
subst 11609 11611 11254 11690 11692
subst 11609 11254 11235 11271 11693
= 11228 435
= 11227 1
+ 11602 1
+ 11606 5
= 11698 1
+ 11601 13
+ 11605 8
+ 5 11675
= 11701 11702
* 17 9932
+ 11704 8
+ 11704 1
+ 5 11706
= 11705 11707
all 11708
spec 34 11601 1665
spec 11709 1 11710
spec 11703 5 11711
+ 11601 8
+ 11605 18
= 11714 11675
refl 11713
law 11716
subst 11715 8 13 9494 11717
+ 11606 1
+ 11605 25
= 11719 11720
+ 11704 5
+ 11722 1
= 11723 11705
all 11724
spec 23 11601 1665
spec 11725 5 11726
spec 11721 1 11727
subst 11699 11713 11700 11718 11728
subst 11699 11700 11603 11712 11729
= 11227 13
= 11226 1
* 5 11242
* 17 11245
= 11734 1
+ 5 11601
spec 8611 11601 8612
* 5 5515
+ 9288 11738
* 17 1393
+ 9291 11740
= 11741 1
+ 5 11738
+ 17 11740
= 11744 25
= 11740 1
* 64 17
spec 10224 17 10225
* 59 17
* 69 112
= 11750 1080
refl 11749
law 11752
subst 11751 59 64 11325 11753
= 1 11750
spec 84 17 11335
subst 11755 11749 11738 11756 11753
subst 11746 11749 11747 11754 11757
subst 11746 11747 11601 11748 11758
refl 11743
law 11760
subst 11745 11738 11601 11759 11761
+ 1 11740
= 11741 11763
refl 11739
law 11765
subst 11764 9288 5 3993 11766
subst 11742 11743 11736 11762 11767
spec 9320 5515 9321
subst 11735 11739 11736 11768 11769
subst 11735 11736 11602 11737 11770
= 11226 70
refl 568
law 11773
subst 11772 567 11242 11476 11774
subst 11732 11733 11602 11771 11775
refl 569
law 11777
subst 11731 568 11602 11776 11778
subst 11696 11697 11603 11730 11779
refl 570
law 11781
subst 11695 569 11603 11780 11782
subst 11600 11604 11235 11694 11783
refl 571
law 11785
subst 11599 570 11235 11784 11786
subst 11230 11581 11518 11598 11787
subst 11230 11518 11236 11580 11788
subst 11230 11236 573 11517 11789
gen 11790
gen 11791
gen 11792
mp 577 11224 11793
intro 11794
* 5926 5
* 6549 1
s 11797
= 11796 11798
imp 11799 89
all 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
= 58 389
imp 11806 89
all 11807
spec 7347 193 1665
spec 425 1 1665
mp 425 11809 11810
= 113 127
imp 11812 89
all 11813
imp 11814 89
imp 794 186
imp 7198 11816
spec 10883 17 10884
spec 11817 112 11818
+ 193 5
= 11820 17
spec 586 5 1665
+ 6 17
= 11823 1
+ 51 13
+ 168 5
= 1 11826
= 11826 1
+ 4251 5
= 11829 1
+ 51 18
= 11831 233
refl 10741
law 11833
subst 11832 8 13 9494 11834
+ 4251 1
+ 51 25
= 11836 11837
spec 11280 5 11281
spec 11838 1 11839
subst 11830 10741 11825 11835 11840
= 11826 13
= 168 1
+ 5 51
spec 8611 51 8612
= 1 4279
= 4279 1
+ 5 0
s 11848
= 4287 193
add0 5
law 11851
refl 11849
law 11853
subst 11850 11848 5 11852 11854
addS 5 0
law 11856
subst 11847 11849 6 11855 11857
refl 11844
law 11859
subst 11846 11844 6 11858 11860
subst 11843 11844 9452 11845 11861
refl 7
law 11863
subst 11842 6 9452 11862 11864
subst 11828 11278 11825 11841 11865
subst 11827 7 11825 11866 11864
+ 233 5
spec 11280 1 11281
spec 11279 5 11869
= 11823 42
= 6 1
+ 1 51
spec 15 1 1665
spec 14 51 11874
= 1 11844
= 11844 1
+ 1 0
s 11878
= 11849 193
add0 1
law 11881
refl 11879
law 11883
subst 11880 11878 1 11882 11884
addS 1 0
law 11886
subst 11877 11879 193 11885 11887
refl 11873
law 11889
subst 11876 11873 193 11888 11890
subst 11872 11873 233 11875 11891
refl 11820
law 11893
subst 11871 193 233 11892 11894
subst 11824 11868 11825 11870 11895
subst 11824 11825 7 11867 11896
subst 11824 7 17 1665 11897
mp 11821 11822 11898
intro 11899
mp 588 11819 11900
mp 11815 11901 1665
mp 8633 11811 11902
* 7493 5
s 11147
= 11904 11905
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
all 11910
imp 11911 89
* 5926 1
* 5925 5925
* 5925 11914
s 11915
= 11913 11916
imp 11917 89
all 11918
= 233 5925
imp 11920 89
all 11921
imp 11922 89
spec 516 545 1665
= 233 307
imp 11925 89
all 11926
imp 11927 89
imp 369 11928
imp 8811 11929
spec 433 168 1665
spec 11930 389 11931
mp 8807 11932 8842
mp 1901 11933 1665
mp 11923 11924 11934
* 723 280
s 11936
* 11937 5
s 11132
= 11938 11939
imp 11940 89
all 11941
imp 11942 89
imp 11943 89
all 11944
imp 11945 89
* 306 17
* 306 7492
* 11947 11948
+ 11949 5
* 7493 11950
= 11951 11905
imp 11952 89
all 11953
imp 11954 89
* 304 5925
* 3546 11956
+ 11957 1
spec 11944 11958 1665
* 5926 11958
* 6549 11957
s 11961
= 11960 11962
spec 11953 11957 1665
= 11951 1
* 5926 11957
+ 11966 11913
* 7493 11949
+ 11968 11904
= 11969 1
+ 11966 11916
* 7492 7492
* 7492 11972
s 11973
+ 11968 11974
= 11975 1
* 677 11957
s 11977
+ 11966 11978
* 6487 11949
s 11980
+ 11968 11981
= 11982 1
+ 5926 677
* 11984 11957
s 11985
+ 7493 6487
* 11987 11949
s 11988
* 1 11949
s 11990
= 11989 11991
= 1 6578
= 6578 1
+ 304 168
* 11995 260
s 11996
+ 306 304
* 11998 683
s 11999
= 12000 1
+ 5925 677
s 12002
= 1 11987
+ 7493 1
+ 7492 1
s 12006
= 12005 12007
spec 11 5925 1665
spec 12008 677 12009
refl 11984
law 12011
subst 12004 11984 12003 12010 12012
= 12000 193
* 11998 1
+ 730 473
= 12015 12016
+ 723 5
* 12018 1
+ 8090 59
= 12019 12020
all 12021
spec 80 304 1665
spec 12022 168 12023
spec 12017 260 12024
refl 11997
law 12026
subst 12014 11996 12002 12025 12027
subst 12001 12003 11984 12013 12028
s 4075
= 6578 12030
+ 304 17
s 12032
= 1 11998
addS 304 17
law 12035
refl 11995
law 12037
subst 12034 11995 12033 12036 12038
= 723 193
+ 306 112
= 1 12041
refl 12032
law 12043
subst 12042 12032 127 1665 12044
refl 306
law 12046
subst 12040 127 12032 12045 12047
subst 9463 12033 11995 12039 12048
refl 6549
law 12050
subst 12031 306 11995 12049 12051
subst 11994 11997 11984 12029 12052
subst 11993 6549 11984 12053 12051
refl 11986
law 12055
subst 11992 11984 6549 12054 12056
+ 11966 11977
s 12058
+ 11968 11980
s 12060
= 12061 193
= 1 11988
* 11987 1
* 7493 1
* 6487 1
+ 12065 12066
= 12064 12067
+ 11937 5
* 12069 1
* 11937 1
+ 12071 59
= 12070 12072
all 12073
spec 80 5926 1665
spec 12074 677 12075
spec 12068 11957 12076
refl 11985
law 12078
subst 12063 11985 12058 12077 12079
refl 12059
law 12081
subst 12062 12058 11985 12080 12082
addS 11966 11977
law 12084
subst 11983 12059 11986 12083 12085
subst 11983 11986 11962 12057 12086
+ 11968 193
= 11975 12088
= 1 11980
= 11980 1
* 168 3546
* 260 11956
* 12092 12093
* 683 11948
* 1 12095
= 12096 11973
* 304 11947
= 1 12098
= 12098 1
* 168 5
* 304 12101
* 304 17
* 306 12103
= 12104 730
refl 12102
law 12106
subst 12105 12101 260 1665 12107
+ 11605 1393
+ 9930 12109
+ 5 12110
= 1 12104
= 12104 1
+ 5 9930
* 4253 12114
* 4309 9913
= 12116 1
+ 12114 12109
+ 9913 1
+ 17 11297
= 12119 12120
spec 9195 9930 9196
spec 12121 12109 12122
* 51 12114
* 112 12114
+ 12124 12125
* 51 9913
* 127 9913
+ 12127 12128
= 12129 1
+ 12114 12125
+ 9913 12128
= 12132 12119
= 12128 1
+ 1393 11605
+ 1 5684
= 11265 12136
spec 15 1393 1665
spec 12137 11605 12138
* 112 9930
+ 148 12140
* 127 9908
+ 146 12142
= 12143 1
+ 1393 12140
+ 5684 12142
= 12146 11265
= 12142 1
* 5 518
* 17 3900
= 12150 70
refl 12149
law 12152
subst 12151 518 9908 10311 12153
* 1393 17
* 5684 1
* 17 3404
= 12156 12157
spec 11333 112 11334
spec 12158 17 12159
* 148 17
* 146 112
= 12162 1080
refl 12161
law 12164
subst 12163 148 1393 10639 12165
= 1 12162
* 146 1
* 127 70
= 12168 12169
spec 4200 5 4201
spec 12170 17 12171
subst 12167 12161 12140 12172 12165
subst 12148 12161 12155 12166 12173
subst 12148 12155 12149 12160 12174
subst 12148 12149 11605 12154 12175
refl 12145
law 12177
subst 12147 12140 11605 12176 12178
+ 1 12142
= 12143 12180
refl 12141
law 12182
subst 12181 148 1393 10639 12183
subst 12144 12145 12135 12179 12184
* 127 25
+ 146 3404
= 12186 12187
* 389 8
+ 4196 3409
= 12189 12190
all 12191
spec 74 112 1665
spec 12192 5 12193
spec 12188 9930 12194
subst 12134 12141 12135 12185 12195
subst 12134 12135 12109 12139 12196
refl 12131
law 12198
subst 12133 12125 12109 12197 12199
+ 1 12128
= 12129 12201
= 12127 1
* 51 9930
+ 245 12204
+ 4996 10685
= 12206 1
+ 5 12204
+ 17 10685
= 12209 25
spec 56 9930 1665
refl 12208
law 12212
subst 12210 12204 9930 12211 12213
+ 1 10685
= 12206 12215
refl 12205
law 12217
subst 12216 245 5 10699 12218
subst 12207 12208 12114 12214 12219
spec 10706 9930 10712
subst 12203 12205 12114 12220 12221
refl 12126
law 12223
subst 12202 12124 12114 12222 12224
subst 12130 12131 12118 12200 12225
spec 10806 12114 10807
subst 12117 12126 12118 12226 12227
subst 12117 12118 12111 12123 12228
* 4253 12101
* 4309 12103
= 12231 10804
= 12103 1
* 4251 5
* 4253 17
= 12235 1
+ 245 69
+ 4996 518
= 12238 1
+ 5 69
+ 17 518
= 12241 25
refl 12240
law 12243
subst 12242 69 9930 11506 12244
= 12238 11630
refl 12237
law 12247
subst 12246 245 5 10699 12248
subst 12239 12240 12114 12245 12249
= 10786 10789
spec 9456 17 9457
spec 12251 5 12252
subst 12236 12237 12114 12250 12253
= 12103 5515
refl 12101
law 12256
subst 12255 168 4251 4299 12257
subst 12233 12234 12114 12254 12258
refl 12230
law 12260
subst 12232 12101 12114 12259 12261
* 1 12103
= 12104 12263
subst 12264 304 4253 10285 12107
subst 12113 12230 12115 12262 12265
subst 12113 12115 12111 12229 12266
subst 12112 12102 12111 12267 12107
+ 5 1393
* 4251 12269
+ 17 5684
* 4253 12271
= 12272 1
+ 9930 11605
+ 12269 12274
+ 9908 11704
+ 12271 12276
= 12277 1
+ 1393 12274
+ 5 12279
+ 5684 12276
+ 17 12281
= 12282 25
= 12281 1
+ 9930 12135
+ 5684 11704
+ 9908 12286
= 12287 11297
refl 12285
law 12289
subst 12288 12135 12109 12139 12290
+ 5684 11297
+ 9908 11265
= 12292 12293
+ 935 8
+ 935 1
+ 5 12296
= 12295 12297
all 12298
spec 34 1393 1665
spec 12299 9930 12300
spec 12294 11605 12301
subst 12284 12285 12110 12291 12302
refl 12280
law 12304
subst 12283 12279 12110 12303 12305
+ 12271 1
+ 17 11265
= 12307 12308
spec 9195 1393 9196
spec 12309 12274 12310
subst 12278 12280 12111 12306 12311
* 51 12269
* 17 12269
+ 12313 12314
* 51 12271
* 112 12271
+ 12316 12317
= 12318 1
+ 12269 12314
+ 12271 12317
= 12321 12307
= 12317 1
+ 69 11740
* 112 5684
+ 518 12325
= 12326 1
+ 9930 11740
+ 9908 12325
= 12329 11297
= 12325 1
* 9930 112
spec 11371 112 11372
* 518 127
= 12334 3322
refl 11750
law 12336
subst 12335 69 9930 11506 12337
= 1 12334
spec 11648 112 11649
subst 12339 11750 11740 12340 12337
subst 12331 11750 12332 12338 12341
subst 12331 12332 11605 12333 12342
refl 12328
law 12344
subst 12330 11740 11605 12343 12345
+ 1 12325
= 12326 12347
refl 12324
law 12349
subst 12348 69 9930 11506 12350
subst 12327 12328 12274 12346 12351
* 112 25
+ 518 435
= 12353 12354
spec 10124 5 10125
spec 12355 1393 12356
subst 12323 12324 12274 12352 12357
refl 12320
law 12359
subst 12322 12314 12274 12358 12360
+ 1 12317
= 12318 12362
= 12316 1
+ 245 11408
* 51 5684
+ 4996 12366
= 12367 1
+ 5 11408
+ 17 12366
= 12370 25
spec 56 1393 1665
refl 12369
law 12373
subst 12371 11408 1393 12372 12374
+ 1 12366
= 12367 12376
refl 12365
law 12378
subst 12377 245 5 10699 12379
subst 12368 12369 12269 12375 12380
spec 10706 1393 10712
subst 12364 12365 12269 12381 12382
refl 12315
law 12384
subst 12363 12313 12269 12383 12385
subst 12319 12320 12275 12361 12386
spec 12251 12269 12252
subst 12273 12315 12275 12387 12388
subst 12273 12275 12111 12312 12389
* 4251 3546
* 4253 11947
= 12392 10786
= 11947 1
* 4253 5
* 4309 17
= 12396 1
+ 245 148
+ 4996 146
= 12399 1
+ 5 148
+ 17 146
= 12402 25
refl 12401
law 12404
subst 12403 148 1393 10639 12405
+ 1 146
= 12399 12407
refl 12398
law 12409
subst 12408 245 5 10699 12410
subst 12400 12401 12269 12406 12411
spec 10806 5 10807
subst 12397 12398 12269 12412 12413
= 11947 5515
refl 3546
law 12416
subst 12415 304 4253 10285 12417
subst 12394 12395 12269 12414 12418
refl 12391
law 12420
subst 12393 3546 12269 12419 12421
* 1 11947
= 12098 12423
refl 12092
law 12425
subst 12424 168 4251 4299 12426
subst 12100 12391 12270 12422 12427
subst 12100 12270 12111 12390 12428
subst 12100 12111 12102 12268 12429
subst 12100 12102 5925 12108 12430
subst 12099 12092 5925 12431 12426
* 7492 1
= 12433 11973
= 1 12095
= 12095 1
* 260 304
* 12437 5925
* 683 306
* 12439 7492
* 1 7492
= 12440 12441
* 683 1
= 12443 4075
spec 66 260 1665
spec 12444 304 12445
refl 12438
law 12447
subst 12442 12437 5925 12446 12448
= 1 12440
* 12439 1
* 683 730
= 12451 12452
* 280 5
* 12454 1
* 280 59
= 12455 12456
all 12457
spec 86 260 1665
spec 12458 304 12459
spec 12453 5925 12460
subst 12450 12438 12093 12461 12448
subst 12436 12438 11914 12449 12462
refl 12093
law 12464
subst 12435 12093 11914 12463 12465
refl 11915
law 12467
subst 12434 11914 12093 12466 12468
subst 12097 5925 12092 12432 12469
* 11947 1
* 6487 12471
* 12098 12443
= 12472 12473
* 6533 59
* 280 1
* 307 12476
= 12475 12477
all 12478
* 4910 59
* 1053 70
= 12480 12481
all 12482
all 12483
spec 524 168 1665
spec 12484 260 12485
spec 12479 3546 12486
spec 12474 11956 12487
subst 12091 12094 11915 12470 12488
refl 11977
law 12490
subst 12090 11977 11915 12489 12491
refl 11971
law 12493
subst 12089 11915 11977 12492 12494
subst 11976 11979 11962 12087 12495
+ 11968 1
= 11969 12497
refl 11967
law 12499
subst 12498 11913 11916 1665 12500
subst 11970 11971 11962 12496 12501
+ 11949 1
* 7493 12503
+ 11968 12065
= 12504 12505
* 11937 8
+ 11938 12071
= 12507 12508
all 12509
spec 74 5926 1665
spec 12510 11957 12511
spec 12506 1 12512
subst 11965 11967 11962 12502 12513
mp 11963 11964 12514
intro 12515
mp 11955 11959 12516
intro 12517
mp 11946 1665 12518
intro 12519
gen 12520
mp 11919 11935 12521
intro 12522
dne 12523
mp 11912 1665 12524
intro 12525
gen 12526
mp 11808 11903 12527
intro 12528
dne 12529
mp 11805 1665 12530
intro 12531
gen 12532
mp 218 1665 12533
intro 12534
dne 12535
intro 12536
intro 12537
intro 12538
intro 12539
gen 12540
gen 12541
gen 12542
gen 12543
mp 566 11795 12544
intro 12545
* 3900 69
= 12547 1
* 112 83
* 112 69
* 127 12550
= 12551 1
* 112 10223
* 146 148
= 1 12554
spec 12170 70 12171
refl 520
law 12557
subst 12555 520 12553 12556 12558
= 12551 3404
= 12550 1
* 17 148
= 1 12562
= 12562 1
= 12562 70
refl 10223
law 12566
subst 12565 70 5515 11357 12567
subst 12564 11738 11601 11759 12568
subst 12563 10223 11601 12569 12567
* 17 64
= 12140 1
* 1 69
= 12149 59
refl 12573
law 12575
subst 12574 69 9930 11506 12576
* 5515 5
spec 11349 5 11350
* 70 5
= 12161 5515
refl 12580
law 12582
subst 12581 70 5515 11357 12583
= 1 12161
spec 11332 5 11362
subst 12585 12580 12571 12586 12583
subst 12572 12580 12578 12584 12587
subst 12572 12578 12573 12579 12588
subst 12572 12573 11601 12577 12589
= 12550 435
refl 83
law 12592
subst 12591 59 64 11325 12593
subst 12561 12571 11601 12590 12594
subst 12561 11601 10223 12570 12595
refl 12549
law 12597
subst 12560 83 10223 12596 12598
subst 12552 12553 520 12559 12599
spec 10619 59 10620
subst 12548 12549 520 12600 12601
gen 12602
gen 12603
gen 12604
gen 12605
mp 525 12546 12606
intro 12607
spec 507 1 1665
mp 369 12609 1665
* 168 1
* 17 11231
s 12612
= 12611 12613
imp 12614 89
all 12615
imp 12616 89
s 59
* 6 12618
= 12619 511
spec 12615 12618 1665
s 64
* 193 12622
* 1 1
* 1 12624
s 12625
= 12623 12626
subst 3358 5 193 1665 3366
* 6 5
s 12629
* 6167 12630
= 12631 1
+ 12624 12625
+ 12624 12633
+ 12624 12634
+ 1 12635
+ 1 12636
+ 1 12637
+ 51 12638
+ 51 12639
* 193 193
* 193 12641
s 12642
* 6 6
* 6 12644
s 12645
= 1 12646
= 12646 1
+ 12639 51
+ 509 510
+ 509 12650
+ 509 12651
+ 5 12652
+ 5 12653
+ 5 12654
+ 51 12655
+ 12656 51
= 12657 1
+ 12638 51
+ 51 12659
+ 12655 51
+ 51 12661
= 12662 233
= 12661 1
+ 51 12637
+ 1 12665
spec 10742 12637 10744
+ 12637 51
+ 1 12668
+ 12654 51
+ 5 12670
= 12671 8
= 12670 1
+ 51 12636
+ 1 12674
spec 10742 12636 10744
+ 12636 51
+ 1 12677
+ 12653 51
+ 5 12679
= 12680 8
= 12679 1
+ 51 12635
+ 1 12683
spec 10742 12635 10744
+ 12635 51
+ 1 12686
+ 12652 51
+ 5 12688
= 12689 8
= 12688 1
+ 51 12634
+ 12624 12692
+ 509 233
+ 509 1
+ 51 12695
= 12694 12696
+ 11231 8
+ 11231 1
+ 5 12699
= 12698 12700
all 12701
spec 34 12624 1665
spec 12702 51 12703
spec 12697 12634 12704
+ 12634 51
+ 12624 12706
+ 12651 51
+ 509 12708
= 12709 12695
= 12708 1
+ 51 12633
+ 12624 12712
spec 12697 12633 12704
+ 12633 51
+ 12624 12715
+ 12650 51
+ 509 12717
= 12718 12695
= 12717 1
+ 51 12625
+ 12624 12721
spec 12697 12625 12704
+ 12625 51
+ 12624 12724
+ 510 51
+ 509 12726
= 12727 12695
+ 510 1
+ 1 510
= 12729 12730
spec 15 12625 1665
spec 12731 51 12732
refl 12725
law 12734
subst 12728 12724 12721 12733 12735
+ 12650 1
+ 509 12729
= 12737 12738
+ 11231 5
+ 12740 1
= 12741 12698
all 12742
spec 23 12624 1665
spec 12743 12625 12744
spec 12739 51 12745
subst 12720 12725 12722 12736 12746
subst 12720 12722 12712 12723 12747
refl 12716
law 12749
subst 12719 12715 12712 12748 12750
+ 12651 1
+ 509 12737
= 12752 12753
spec 12743 12633 12744
spec 12754 51 12755
subst 12711 12716 12713 12751 12756
subst 12711 12713 12692 12714 12757
refl 12707
law 12759
subst 12710 12706 12692 12758 12760
+ 12652 1
+ 509 12752
= 12762 12763
spec 12743 12634 12744
spec 12764 51 12765
subst 12691 12707 12693 12761 12766
subst 12691 12693 12683 12705 12767
refl 12687
law 12769
subst 12690 12686 12683 12768 12770
+ 12653 1
+ 5 12762
= 12772 12773
spec 22 12635 9237
spec 12774 51 12775
subst 12682 12687 12684 12771 12776
subst 12682 12684 12674 12685 12777
refl 12678
law 12779
subst 12681 12677 12674 12778 12780
+ 12654 1
+ 5 12772
= 12782 12783
spec 22 12636 9237
spec 12784 51 12785
subst 12673 12678 12675 12781 12786
subst 12673 12675 12665 12676 12787
refl 12669
law 12789
subst 12672 12668 12665 12788 12790
+ 12655 1
+ 5 12782
= 12792 12793
spec 22 12637 9237
spec 12794 51 12795
subst 12664 12669 12666 12791 12796
subst 12664 12666 12639 12667 12797
refl 12660
law 12799
subst 12663 12659 12639 12798 12800
+ 12656 1
+ 51 12792
= 12802 12803
spec 11280 12638 11281
spec 12804 51 12805
subst 12658 12660 12640 12801 12806
s 12639
= 1 12657
+ 12639 0
s 12810
+ 12656 0
s 12812
= 12813 193
add0 12639
law 12815
refl 12811
law 12817
subst 12814 12810 12639 12816 12818
addS 12639 0
law 12820
subst 12658 12811 12808 12819 12821
refl 12649
law 12823
subst 12809 12649 12808 12822 12824
= 12646 193
= 12645 1
+ 1 12624
+ 1 12828
+ 51 12829
* 233 12830
+ 5 509
+ 5 12832
+ 51 12833
* 9452 12834
= 12835 1
+ 1 12634
+ 12830 12837
+ 5 12651
+ 12834 12839
= 12840 1
+ 12829 12837
+ 51 12842
+ 12833 12839
+ 51 12844
= 12845 233
= 12844 1
+ 12828 12837
+ 1 12848
+ 12832 12839
+ 5 12850
= 12851 8
= 12850 1
+ 12624 12837
+ 1 12854
+ 509 12839
+ 5 12856
= 12857 8
+ 509 8
+ 5 12695
= 12859 12860
spec 12702 1 12703
spec 12861 12634 12862
refl 12855
law 12864
subst 12858 12854 12636 12863 12865
+ 12832 1
= 12867 12860
spec 22 12624 9237
spec 12868 12837 12869
subst 12853 12855 12637 12866 12870
refl 12849
law 12872
subst 12852 12848 12637 12871 12873
+ 12833 1
+ 5 12867
= 12875 12876
spec 22 12828 9237
spec 12877 12837 12878
subst 12847 12849 12638 12874 12879
refl 12843
law 12881
subst 12846 12842 12638 12880 12882
+ 12834 1
+ 51 12875
= 12884 12885
spec 11280 12829 11281
spec 12886 12837 12887
subst 12841 12843 12639 12883 12888
* 51 12830
* 1 12830
+ 12890 12891
* 51 12834
* 5 12834
+ 12893 12894
= 12895 1
+ 12830 12891
+ 12834 12894
= 12898 12884
= 12894 1
* 1 12829
+ 52 12901
* 5 12833
+ 9288 12903
= 12904 1
+ 1 12901
+ 5 12903
= 12907 8
= 12903 1
* 1 12828
+ 12624 12910
* 5 12832
+ 509 12912
= 12913 12695
* 5 8
+ 509 59
= 12915 12916
spec 73 1 9341
spec 12917 12624 12918
refl 12911
law 12920
subst 12914 12910 12633 12919 12921
spec 12917 12828 12918
subst 12909 12911 12634 12922 12923
refl 12906
law 12925
subst 12908 12901 12634 12924 12926
+ 1 12903
= 12904 12928
refl 12902
law 12930
subst 12929 52 1 9349 12931
subst 12905 12906 12837 12927 12932
spec 9356 12829 9357
subst 12900 12902 12837 12933 12934
refl 12897
law 12936
subst 12899 12891 12837 12935 12937
+ 1 12894
= 12895 12939
= 12893 1
* 51 12829
+ 11405 12942
* 51 12833
+ 11405 12944
= 12945 1
+ 51 12942
+ 51 12944
= 12948 233
= 12944 1
* 51 12828
+ 55 12951
* 51 12832
+ 245 12953
= 12954 1
+ 1 12951
+ 5 12953
= 12957 8
= 12953 1
* 51 12624
+ 55 12960
* 51 509
+ 245 12962
= 12963 1
+ 1 12960
+ 5 12962
= 12966 8
spec 56 12624 1665
refl 12965
law 12969
subst 12967 12960 12624 12968 12970
+ 1 12962
= 12963 12972
refl 12961
law 12974
subst 12973 55 1 9838 12975
subst 12964 12965 12828 12971 12976
spec 10710 1 10711
spec 10709 12624 12978
subst 12959 12961 12828 12977 12979
refl 12956
law 12981
subst 12958 12951 12828 12980 12982
+ 1 12953
= 12954 12984
refl 12952
law 12986
subst 12985 55 1 9838 12987
subst 12955 12956 12829 12983 12988
spec 10709 12828 12978
subst 12950 12952 12829 12989 12990
refl 12947
law 12992
subst 12949 12942 12829 12991 12993
+ 1 12944
= 12945 12995
refl 12943
law 12997
subst 12996 11405 51 11420 12998
subst 12946 12947 12830 12994 12999
spec 11427 12829 11428
subst 12941 12943 12830 13000 13001
refl 12892
law 13003
subst 12940 12890 12830 13002 13004
subst 12896 12897 12838 12938 13005
spec 9456 1 9457
spec 9455 12830 13007
subst 12836 12892 12838 13006 13008
subst 12836 12838 12639 12889 13009
* 233 12641
* 9452 12644
= 13012 9453
= 12644 1
* 233 233
* 9452 9452
= 13016 1
+ 233 12828
spec 11279 12828 11869
* 1 233
+ 11425 13020
* 51 9452
* 5 9452
+ 13022 13023
= 13024 1
+ 233 13020
+ 9452 13023
= 13027 11278
= 13023 1
+ 52 12624
+ 9288 509
+ 1 509
= 13031 13032
refl 13030
law 13034
subst 13033 52 1 9349 13035
spec 9356 1 9357
subst 13029 13030 12828 13036 13037
refl 13026
law 13039
subst 13028 13020 12828 13038 13040
+ 1 13023
= 13024 13042
= 13022 1
+ 11405 245
= 13045 1
+ 51 55
+ 51 245
= 13048 233
refl 13047
law 13050
subst 13049 55 1 9838 13051
+ 1 245
= 13045 13053
refl 11426
law 13055
subst 13054 11405 51 11420 13056
subst 13046 13047 233 13052 13057
spec 11427 1 11428
subst 13044 11426 233 13058 13059
refl 13021
law 13061
subst 13043 11425 233 13060 13062
subst 13025 13026 13018 13041 13063
spec 9455 233 13007
subst 13017 13021 13018 13064 13065
subst 13017 13018 12830 13019 13066
* 233 193
* 9452 6
= 13069 9453
refl 13068
law 13071
subst 13070 193 233 11892 13072
* 1 6
= 12644 13074
refl 12641
law 13076
subst 13075 193 233 11892 13077
subst 13014 13068 13015 13073 13078
subst 13014 13015 12830 13067 13079
refl 13011
law 13081
subst 13013 12641 12830 13080 13082
* 1 12644
= 12645 13084
refl 12642
law 13086
subst 13085 193 233 11892 13087
subst 12827 13011 12831 13083 13088
subst 12827 12831 12639 13010 13089
refl 12643
law 13091
subst 12826 12642 12639 13090 13092
subst 12648 12808 12649 12825 13093
subst 12648 12649 12640 12807 13094
subst 12647 12643 12640 13095 13092
+ 51 233
+ 51 12828
* 13097 13098
+ 51 9452
+ 51 12832
* 13100 13101
= 13102 1
+ 1 12837
+ 51 13104
+ 13098 13105
+ 5 12839
+ 51 13107
+ 13101 13108
= 13109 1
+ 12828 13105
+ 51 13111
+ 12832 13108
+ 51 13113
= 13114 233
= 13113 1
+ 12624 13105
+ 1 13117
+ 509 13108
+ 5 13119
= 13120 8
= 13119 1
+ 12624 13104
+ 51 13123
+ 509 13107
+ 51 13125
= 13126 233
= 13125 1
spec 12861 12837 12862
subst 13128 12855 12637 12866 13129
refl 13124
law 13131
subst 13127 13123 12637 13130 13132
spec 12697 13104 12704
subst 13122 13124 12665 13133 13134
refl 13118
law 13136
subst 13121 13117 12665 13135 13137
spec 12868 13105 12869
subst 13116 13118 12666 13138 13139
subst 13116 12666 12639 12667 13140
refl 13112
law 13142
subst 13115 13111 12639 13141 13143
+ 13101 1
+ 51 12867
= 13145 13146
spec 11280 12828 11281
spec 13147 13105 13148
subst 13110 13112 12640 13144 13149
* 51 13098
* 233 13098
+ 13151 13152
* 51 13101
* 9452 13101
+ 13154 13155
= 13156 1
+ 13098 13152
+ 13101 13155
= 13159 13145
= 13155 1
+ 1 12633
+ 13098 13162
+ 5 12650
+ 13101 13164
= 13165 1
+ 12828 13162
+ 51 13167
+ 12832 13164
+ 51 13169
= 13170 233
= 13169 1
+ 12624 13162
+ 1 13173
+ 509 13164
+ 5 13175
= 13176 8
spec 12861 12633 12862
refl 13174
law 13179
subst 13177 13173 12837 13178 13180
spec 12868 13162 12869
subst 13172 13174 13104 13181 13182
refl 13168
law 13184
subst 13171 13167 13104 13183 13185
spec 13147 13162 13148
subst 13166 13168 13105 13186 13187
* 1 13098
+ 13151 13189
* 5 13101
+ 13154 13191
= 13192 1
+ 13098 13189
+ 13101 13191
= 13195 13145
= 13191 1
+ 52 12910
+ 9288 12912
= 13199 1
+ 1 12910
+ 5 12912
= 13202 8
refl 13201
law 13204
subst 13203 12910 12633 12919 13205
+ 1 12912
= 13199 13207
refl 13198
law 13209
subst 13208 52 1 9349 13210
subst 13200 13201 13162 13206 13211
spec 9356 12828 9357
subst 13197 13198 13162 13212 13213
refl 13194
law 13215
subst 13196 13189 13162 13214 13216
+ 1 13191
= 13192 13218
= 13154 1
+ 11405 12951
+ 11405 12953
= 13222 1
+ 51 12951
+ 51 12953
= 13225 233
refl 13224
law 13227
subst 13226 12951 12828 12980 13228
= 13222 12984
refl 13221
law 13231
subst 13230 11405 51 11420 13232
subst 13223 13224 13098 13229 13233
spec 11427 12828 11428
subst 13220 13221 13098 13234 13235
refl 13190
law 13237
subst 13219 13151 13098 13236 13238
subst 13193 13194 13163 13217 13239
spec 9455 13098 13007
subst 13161 13190 13163 13240 13241
subst 13161 13163 13105 13188 13242
refl 13158
law 13244
subst 13160 13152 13105 13243 13245
+ 1 13155
= 13156 13247
refl 13153
law 13249
subst 13248 13151 13098 13236 13250
subst 13157 13158 13106 13246 13251
* 13100 1
+ 55 9453
= 13253 13254
spec 9456 233 9457
spec 13255 13098 13256
subst 13103 13153 13106 13252 13257
subst 13103 13106 12640 13150 13258
* 193 1
s 13260
* 13097 13261
* 13100 12630
= 13263 13253
= 12630 1
+ 12828 51
+ 12832 51
= 13267 1
+ 51 12624
+ 1 13269
spec 10742 12624 10744
+ 12624 51
+ 1 13272
+ 509 51
+ 5 13274
= 13275 8
= 12695 13032
spec 15 12624 1665
spec 13277 51 13278
refl 13273
law 13280
subst 13276 13272 13269 13279 13281
spec 12868 51 12869
subst 13268 13273 13270 13282 13283
subst 13268 13270 13098 13271 13284
s 12828
= 1 13267
+ 12828 0
s 13288
+ 12832 0
s 13290
= 13291 193
add0 12828
law 13293
refl 13289
law 13295
subst 13292 13288 12828 13294 13296
addS 12828 0
law 13298
subst 13268 13289 13286 13297 13299
refl 13266
law 13301
subst 13287 13266 13286 13300 13302
= 12630 193
= 12629 1
* 233 1
* 9452 5
= 13307 1
+ 55 12624
+ 245 509
= 13310 13032
refl 13309
law 13312
subst 13311 55 1 9838 13313
spec 9455 1 13007
subst 13308 13309 12828 13314 13315
= 12629 64
refl 13260
law 13318
subst 13317 193 233 11892 13319
subst 13305 13306 12828 13316 13320
refl 13261
law 13322
subst 13304 13260 12828 13321 13323
subst 13265 13286 13266 13303 13324
subst 13265 13266 13098 13285 13325
refl 13262
law 13327
subst 13264 13261 13098 13326 13328
* 1 12630
= 12631 13330
s 193
= 6167 1
+ 233 51
+ 9452 51
= 13335 1
+ 51 11873
+ 51 11844
= 13338 233
refl 13337
law 13340
subst 13339 11873 233 11875 13341
spec 11279 51 11869
subst 13336 13337 13097 13342 13343
s 233
= 1 13335
+ 233 0
s 13347
+ 9452 0
s 13349
= 13350 193
add0 233
law 13352
refl 13348
law 13354
subst 13351 13347 233 13353 13355
addS 233 0
law 13357
subst 13336 13348 13345 13356 13358
refl 13334
law 13360
subst 13346 13334 13345 13359 13361
= 6167 193
refl 13332
law 13364
subst 13363 193 233 11892 13365
subst 13333 13345 13334 13362 13366
subst 13333 13334 13097 13344 13367
* 13332 13261
refl 13369
law 13370
subst 13331 13332 13097 13368 13371
subst 12632 13262 13099 13329 13372
subst 12632 13099 12640 13259 13373
subst 12632 12640 12643 13096 13374
subst 12627 193 5 12628 13375
mp 12620 12621 13376
intro 13377
mp 12617 1665 13378
intro 13379
gen 13380
mp 196 12610 13381
intro 13382
dne 13383
intro 13384
gen 13385
mp 517 12608 13386
intro 13387
spec 198 1 1665
mp 369 3220 1665
mp 2387 13390 3230
intro 13391
mp 192 13389 13392
intro 13393
gen 13394
mp 508 13388 13395
intro 13396
imp 495 89
all 13398
= 7882 17
imp 13400 89
all 13401
imp 13402 89
imp 13403 89
imp 775 13404
imp 13405 89
imp 13406 89
all 13407
imp 13408 89
* 193 5
spec 485 13410 1665
spec 13409 17 13411
imp 783 89
all 13413
imp 13414 89
spec 13413 1 1665
imp 7889 783
* 546 1
+ 13418 5
= 13419 260
imp 13420 89
all 13421
imp 13422 89
imp 13423 89
imp 5649 13424
imp 13425 89
imp 13426 5658
all 13427
= 488 683
imp 13429 89
all 13430
imp 13431 89
imp 13432 89
imp 270 13433
imp 13434 89
= 683 272
imp 13436 89
all 13437
imp 13438 89
imp 13439 89
imp 270 13440
imp 13441 89
imp 13435 13442
all 13443
all 13444
spec 499 112 1665
spec 13445 17 13446
spec 13428 5 13447
spec 13417 1 13448
mp 495 13449 1665
mp 279 13416 13450
intro 13451
mp 13415 1665 13452
intro 13453
gen 13454
mp 13399 13412 13455
intro 13456
dne 13457
gen 13458
gen 13459
gen 13460
mp 506 13397 13461
intro 13462
mp 494 1665 8028
intro 13464
dne 13465
mp 270 1665 13466
mp 492 1665 1665
intro 13468
intro 13469
mp 494 1665 13470
intro 13471
dne 13472
spec 629 1 1665
= 389 1
= 1 8041
subst 13476 488 127 1665 8052
subst 13475 488 272 8053 13477
mp 273 13474 13478
intro 13479
mp 631 1665 13480
intro 13481
gen 13482
mp 491 13473 13483
intro 13484
dne 13485
mp 276 13467 13486
intro 13487
intro 13488
gen 13489
gen 13490
gen 13491
gen 13492
mp 500 13463 13493
intro 13494
= 474 168
imp 13496 89
all 13497
imp 13498 89
imp 13499 89
imp 472 13500
imp 13501 89
imp 13502 89
all 13503
imp 13504 89
imp 484 13505
all 13506
= 7 168
imp 13508 89
all 13509
imp 13510 89
+ 12611 5
= 13512 0
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
imp 13511 13517
imp 13518 89
imp 13519 89
all 13520
imp 13521 89
ind 484
+ 58 0
= 13524 0
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
imp 425 13529
imp 13530 89
spec 13520 0 1665
mp 425 1665 11810
* 193 0
+ 13534 0
= 13535 0
spec 13526 0 1665
* 6 0
+ 13538 0
= 13539 1
mul0 193
law 13541
add0 13534
law 13543
subst 13540 13534 0 13542 13544
mp 13536 13537 13545
intro 13546
mp 13528 13533 13547
intro 13548
mp 13531 13532 13549
intro 13550
mp 13522 13523 13551
+ 730 5
= 13553 304
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
imp 10906 13558
imp 13559 89
imp 13560 89
all 13561
imp 13562 89
mp 478 1665 1665
intro 13564
intro 13565
mp 480 1665 13566
intro 13567
dne 13568
+ 8090 5
= 13570 306
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
imp 10993 13575
imp 13576 89
imp 13577 89
all 13578
imp 13579 89
= 6 304
imp 13581 89
= 5864 306
imp 13583 89
all 13584
imp 13585 89
+ 730 168
= 13587 304
imp 13588 89
all 13589
imp 13590 89
imp 13591 89
imp 13586 13592
imp 13593 89
spec 13578 6 1665
imp 11843 89
= 5869 5
imp 13597 89
all 13598
imp 13599 89
imp 13596 13600
imp 2240 13601
spec 210 6 1665
spec 13602 304 13603
mp 7219 13604 1665
mp 13582 13605 1665
mp 13586 1665 13606
+ 473 6
= 13608 168
spec 13589 1 1665
+ 307 168
= 13611 1
s 474
s 8074
= 13614 193
refl 13613
law 13616
subst 13615 474 17 1665 13617
addS 473 5
law 13619
subst 13612 13613 168 13618 13620
mp 13609 13610 13621
intro 13622
mp 13591 13607 13623
intro 13624
mp 13594 13595 13625
intro 13626
mp 13580 1665 13627
intro 13628
+ 730 0
= 13630 304
imp 13631 89
all 13632
imp 13633 89
imp 13634 89
imp 8811 13635
imp 13636 89
spec 13578 0 1665
spec 425 112 1665
mp 8811 1665 13639
* 304 193
+ 13641 0
= 13642 168
spec 13632 193 1665
+ 8509 0
= 13645 1
+ 473 304
= 8354 1
+ 64 1
+ 64 168
= 13649 13650
= 1 306
= 1 168
refl 6
law 13654
subst 13653 6 304 1665 13655
refl 304
law 13657
subst 13652 304 6 13656 13658
+ 58 6
refl 13660
law 13661
subst 13651 6 304 13659 13662
subst 13648 13608 168 13621 13663
mulS 304 1
law 13665
add0 13641
law 13667
subst 13646 13641 13647 13666 13668
subst 13646 13647 168 13664 13669
mp 13643 13644 13670
intro 13671
mp 13634 13640 13672
intro 13673
mp 13637 13638 13674
intro 13675
mp 13580 1665 13676
intro 13677
mp 13582 13629 13678
intro 13679
dne 13680
mp 13580 1665 13681
intro 13682
gen 13683
mp 477 13569 13684
intro 13685
dne 13686
intro 13687
mp 480 1665 8244
intro 13689
dne 13690
mp 472 13688 13691
mp 13563 1665 13692
intro 13693
gen 13694
mp 483 1665 13695
intro 13696
dne 13697
intro 13698
gen 13699
mp 13507 13552 13700
gen 13701
mp 486 13495 13702
intro 13703
= 8 304
imp 13705 89
all 13706
imp 13707 89
imp 13708 454
imp 369 13709
all 13710
imp 13711 458
imp 13712 89
imp 13713 89
imp 369 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
imp 466 13719
all 13720
imp 1392 454
imp 369 13722
all 13723
imp 13724 200
imp 13725 89
imp 13726 89
imp 369 13727
imp 13728 89
imp 13729 89
all 13730
imp 13731 89
ind 466
= 59 168
imp 13734 89
all 13735
imp 13736 89
imp 1392 13737
imp 369 13738
all 13739
imp 102 89
imp 13740 13741
imp 13742 89
imp 13743 89
imp 425 13744
imp 13745 89
spec 13730 193 1665
spec 181 0 1665
spec 2930 1 2931
spec 2929 0 13749
mp 369 13750 1665
mp 1392 13751 1665
mp 1388 13748 13752
intro 13753
dne 13754
intro 13755
intro 13756
gen 13757
mp 13740 1665 13758
mp 102 13759 7864
intro 13760
mp 13743 13533 13761
intro 13762
mp 13746 13747 13763
intro 13764
mp 13732 13733 13765
= 8 306
imp 13767 89
all 13768
imp 13769 89
imp 13770 454
imp 369 13771
all 13772
imp 794 89
imp 13773 13774
imp 13775 89
imp 13776 89
imp 369 13777
imp 13778 89
imp 13779 89
all 13780
imp 13781 89
* 5 168
= 233 13783
imp 13784 89
all 13785
imp 13786 89
* 17 304
= 59 13788
imp 13789 89
all 13790
imp 13791 89
imp 13708 13792
imp 369 13793
all 13794
= 113 13783
imp 13796 89
all 13797
imp 13798 89
imp 13799 89
imp 13795 13800
imp 13801 89
imp 13802 89
imp 13787 13803
imp 13804 89
spec 13780 13074 1665
= 233 168
imp 13807 89
all 13808
imp 13809 89
spec 432 6 3368
mp 369 13811 1665
spec 425 5 1665
mp 13810 13812 13813
mp 13787 1665 13814
imp 13653 89
= 70 112
imp 13817 89
all 13818
imp 13819 89
= 70 148
imp 13821 89
all 13822
imp 13823 89
imp 13820 13824
spec 446 1 1665
spec 445 5 13826
spec 13825 168 13827
imp 533 581
imp 369 13829
spec 13830 1 1665
mp 369 13831 1665
spec 448 17 11113
spec 209 168 11111
mp 13708 13834 1665
mp 13816 13835 1665
mp 472 13833 13836
mp 337 13832 13837
mp 454 13828 13838
mp 13792 1665 13839
intro 13840
= 64 13783
spec 13790 5 1665
= 5515 13788
subst 2419 1 168 1665 2490
* 1 304
= 473 13846
spec 66 168 1665
spec 13847 5 13848
subst 13844 168 1 13845 13849
mp 13842 13843 13850
intro 13851
mp 13792 1665 13852
intro 13853
mp 13816 13841 13854
intro 13855
dne 13856
intro 13857
intro 13858
gen 13859
mp 13795 1665 13860
= 8 13783
imp 13862 89
all 13863
imp 13864 89
spec 7008 1 7009
spec 8752 13074 13866
mp 121 13867 1665
spec 375 1 1665
spec 374 6 13869
mp 13810 13870 13813
mp 13865 13868 13871
mp 13799 13861 13872
intro 13873
mp 13802 13815 13874
intro 13875
mp 13805 13806 13876
intro 13877
intro 13878
mp 121 1665 1665
intro 13880
intro 13881
mp 459 1665 13882
intro 13883
dne 13884
mp 121 13879 13885
intro 13886
mp 457 1665 1665
intro 13888
intro 13889
mp 459 1665 13890
intro 13891
dne 13892
mp 457 13887 13893
intro 13894
mp 460 1665 1665
intro 13896
intro 13897
mp 462 1665 13898
intro 13899
dne 13900
mp 460 13895 13901
intro 13902
mp 462 1665 7176
intro 13904
dne 13905
mp 369 13903 13906
intro 13907
mp 463 13908 1665
mp 13782 1665 13909
intro 13910
gen 13911
mp 465 1665 13912
intro 13913
dne 13914
intro 13915
gen 13916
mp 13721 13766 13917
gen 13918
mp 468 13704 13919
intro 13920
+ 4279 1
= 13922 11844
imp 13923 89
all 13924
imp 13925 89
= 4334 18
imp 13927 89
all 13928
imp 13929 89
imp 13930 8750
all 13931
spec 166 5 1665
spec 13932 1 13933
spec 164 51 13934
= 169 11844
imp 13936 89
all 13937
imp 13938 89
= 13922 168
imp 13940 89
all 13941
imp 13942 89
+ 4284 1
= 13944 304
imp 13945 89
all 13946
imp 13947 89
= 13944 5
imp 13949 89
all 13950
imp 13951 89
imp 2240 13952
imp 13948 13953
+ 4321 1
= 13955 17
imp 13956 89
all 13957
imp 13958 89
= 13955 5
imp 13960 89
all 13961
imp 13962 89
imp 108 13963
imp 13959 13964
all 13965
spec 125 11844 1665
spec 13966 6 13967
spec 13954 11873 13968
= 11844 6
imp 11847 13952
spec 110 11844 1665
spec 13971 6 13972
subst 13653 6 9452 11862 13655
subst 11847 9452 6 13974 11845
mp 13970 13973 13975
mp 13943 13969 13976
= 7 11844
imp 13978 89
all 13979
imp 13980 89
= 305 168
imp 13982 89
all 13983
imp 13984 89
imp 186 2240
imp 13985 13986
spec 5108 193 5109
spec 13987 11873 13988
mp 173 13989 1665
= 193 11873
imp 11872 186
spec 110 193 1665
spec 13992 11873 13993
subst 11876 11873 233 11875 11890
subst 11872 233 11873 13995 11892
mp 13991 13994 13996
mp 13981 13990 13997
mp 13939 13977 13998
mp 13926 13935 13999
intro 14000
gen 14001
gen 14002
mp 450 13921 14003
intro 14004
= 3404 518
imp 14006 89
all 14007
imp 14008 89
* 112 64
= 14010 69
spec 14007 64 1665
* 127 9930
= 14013 1
* 435 5
* 3479 17
= 14016 5515
refl 14015
law 14018
subst 14017 435 17 1665 14019
= 1 14016
spec 4195 5 4202
subst 14021 14015 14010 14022 14019
subst 14014 14015 69 14020 14023
mp 14011 14012 14024
intro 14025
mp 14009 1665 14026
intro 14027
gen 14028
mp 438 1665 14029
intro 14030
dne 14031
intro 14032
gen 14033
gen 14034
gen 14035
mp 447 14005 14036
intro 14037
+ 11405 1
= 14039 69
imp 14040 89
all 14041
imp 14042 89
= 233 11405
imp 14044 89
all 14045
imp 14046 89
= 14039 5
imp 14048 89
all 14049
imp 14050 89
imp 14051 369
imp 14047 14052
spec 2930 11405 2931
spec 14053 59 14054
= 51 11405
= 51 1
imp 14057 369
spec 110 51 1665
spec 14058 11405 14059
= 1 11405
refl 11405
law 14062
subst 14061 11405 51 11420 14063
mp 14056 14060 14064
mp 14047 14055 14065
= 14039 148
imp 14067 89
all 14068
imp 14069 89
imp 369 14070
imp 658 14071
= 8822 3479
imp 14073 89
all 14074
imp 14075 89
imp 108 14076
imp 529 14077
all 14078
spec 8837 5 8838
spec 14079 51 14080
spec 14072 1 14081
mp 237 14082 1665
mp 369 14083 1665
mp 14043 14066 14084
intro 14085
intro 14086
gen 14087
gen 14088
mp 434 14038 14089
intro 14090
imp 97 425
spec 175 0 1665
spec 14092 1 14093
mp 97 14094 10888
gen 14095
mp 426 14091 14096
intro 14097
= 51 252
imp 14099 89
all 14100
imp 14101 89
imp 14102 89
imp 250 14103
imp 14104 89
= 51 272
imp 14106 89
all 14107
imp 14108 89
imp 14109 89
imp 270 14110
imp 14111 89
s 338
+ 14113 1
= 14114 286
imp 14115 89
all 14116
imp 14117 89
+ 291 338
= 51 14119
imp 14120 89
all 14121
imp 14122 89
imp 14123 89
imp 14118 14124
imp 14125 89
imp 14112 14126
imp 388 14127
all 14128
all 14129
imp 14105 89
imp 14130 14131
imp 14132 89
imp 14133 89
imp 14105 14134
imp 14135 89
imp 14136 89
all 14137
imp 14138 89
spec 418 51 1665
s 11405
= 228 14141
imp 14142 89
all 14143
imp 14144 89
* 1 14141
+ 14146 51
= 51 14147
imp 14148 89
all 14149
imp 14150 89
imp 14151 89
imp 14145 14152
imp 14153 89
* 168 51
s 14155
= 7 14156
imp 14157 89
all 14158
imp 14159 89
* 1 14156
+ 14161 5
= 51 14162
imp 14163 89
all 14164
imp 14165 89
imp 14166 89
imp 14160 14167
imp 14168 89
s 1393
+ 14170 1
* 284 51
s 14172
= 14171 14173
imp 14174 89
all 14175
imp 14176 89
* 1 14173
+ 14178 1393
= 51 14179
imp 14180 89
all 14181
imp 14182 89
imp 14183 89
imp 14177 14184
imp 14185 89
imp 14169 14186
imp 388 14187
all 14188
all 14189
imp 14154 89
imp 14190 14191
imp 14192 89
imp 14193 89
imp 14154 14194
imp 14195 89
spec 14137 51 1665
+ 227 0
= 14198 14141
spec 14143 0 1665
= 14198 1
+ 51 51
= 1 14141
= 14141 1
= 1 14202
= 14202 1
+ 51 0
s 14207
= 14208 193
add0 51
law 14210
refl 14208
law 14212
subst 14209 14207 51 14211 14213
addS 51 0
law 14215
subst 14206 14208 227 14214 14216
refl 14202
law 14218
subst 14205 14202 227 14217 14219
= 14141 193
refl 14141
law 14222
subst 14221 11405 51 11420 14223
subst 14204 227 14202 14220 14224
subst 14203 14141 14202 14225 14223
+ 14202 0
add0 14202
law 14228
= 14198 11878
refl 14198
law 14231
subst 14230 227 14202 14220 14232
subst 14201 14227 14202 14229 14233
subst 14201 14202 14141 14226 14234
mp 14199 14200 14235
intro 14236
mp 14145 1665 14237
* 0 14141
+ 14239 51
= 51 14240
spec 14149 0 1665
= 1 14240
= 14240 1
+ 0 51
spec 3 51 1665
= 14240 11873
= 14239 1
* 0 14202
spec 49 14202 1665
= 14239 48
refl 14239
law 14252
subst 14251 14141 14202 14225 14253
subst 14248 14249 0 14250 14254
refl 14240
law 14256
subst 14247 14239 0 14255 14257
subst 14244 14245 51 14246 14258
subst 14243 14240 51 14259 14257
mp 14241 14242 14260
intro 14261
mp 14151 14238 14262
intro 14263
mp 14154 1665 14264
mp 14190 1665 7275
mp 14154 14266 14264
intro 14267
mp 14193 14265 14268
intro 14269
mp 14196 14197 14270
intro 14271
mp 14139 14140 14272
intro 14273
gen 14274
mp 421 14098 14275
intro 14276
+ 148 1
= 14278 17
imp 14279 89
all 14280
imp 14281 89
= 113 148
imp 14283 89
all 14284
imp 14285 89
= 128 146
imp 14287 89
all 14288
imp 14289 89
= 147 5
imp 14291 89
all 14292
imp 14293 89
imp 14294 794
imp 14290 14295
spec 7008 70 7009
spec 14296 5 14297
= 128 3479
imp 14299 89
all 14300
imp 14301 89
imp 369 14302
spec 375 17 1665
spec 14303 1 14304
spec 2390 1 2391
mp 97 14306 10888
subst 191 0 1 1665 2396
mp 191 1665 14308
intro 14309
mp 2388 14307 14310
mp 369 14305 14311
mp 14286 14298 14312
= 148 1
imp 14314 14294
spec 110 70 1665
spec 14315 5 14316
mp 377 14317 1665
mp 14282 14313 14318
intro 14319
* 17 0
mul0 17
law 14322
= 148 435
refl 70
law 14325
subst 14324 1 0 1665 14326
subst 14314 14321 0 14323 14327
= 1 148
subst 14329 70 5 1665 14326
subst 1613 70 0 14328 14330
mp 243 1665 14331
intro 14332
mp 192 14320 14333
mp 117 1665 14334
intro 14335
gen 14336
mp 379 1665 14337
intro 14338
dne 14339
intro 14340
intro 14341
gen 14342
gen 14343
mp 384 14277 14344
intro 14345
+ 9291 1
= 14347 69
imp 14348 89
all 14349
imp 14350 89
= 25 9291
imp 14352 89
all 14353
imp 14354 89
= 113 10111
imp 14356 89
all 14357
imp 14358 89
+ 10111 1
= 14360 5
imp 14361 89
all 14362
imp 14363 89
imp 14364 121
imp 14359 14365
spec 8753 9288 8754
spec 14366 59 14367
= 5 9288
imp 1613 121
spec 110 5 1665
spec 14370 9288 14371
= 1 9291
refl 9288
law 14374
subst 14373 9288 5 3993 14375
mp 14369 14372 14376
mp 14355 14368 14377
= 14360 148
imp 14379 89
all 14380
imp 14381 89
imp 369 14382
imp 10928 14383
= 147 3479
imp 14385 89
all 14386
imp 14387 89
imp 108 14388
imp 8803 14389
all 14390
= 1277 112
imp 14392 89
all 14393
imp 14394 89
* 389 17
+ 14396 1
= 14397 148
imp 14398 89
all 14399
imp 14400 89
imp 108 14401
imp 14395 14402
all 14403
all 14404
spec 157 5 1665
spec 14405 5 14406
spec 14391 51 14407
spec 14384 1 14408
mp 7211 14409 7213
mp 369 14410 1665
mp 14351 14378 14411
intro 14412
gen 14413
gen 14414
mp 376 14346 14415
intro 14416
mp 356 1665 1665
intro 14418
intro 14419
mp 358 1665 14420
intro 14421
dne 14422
mp 353 1665 1665
intro 14424
intro 14425
mp 355 14423 14426
intro 14427
dne 14428
mp 232 14429 1665
mp 237 14430 1665
intro 14431
intro 14432
intro 14433
gen 14434
gen 14435
gen 14436
mp 365 14417 14437
intro 14438
mp 186 1665 8590
intro 14440
dne 14441
intro 14442
gen 14443
gen 14444
mp 226 14439 14445
intro 14446
imp 2419 89
spec 209 5 11111
imp 458 337
spec 206 5 1665
spec 14450 1 14451
mp 200 14452 1665
mp 204 14449 14453
spec 14370 1 14371
subst 2419 1 5 1665 2490
mp 104 14455 14456
mp 108 1665 14457
intro 14458
mp 14448 14454 14459
intro 14460
gen 14461
gen 14462
mp 222 14447 14463
intro 14464
spec 5108 1 5109
spec 10882 5 14466
spec 6148 1 6149
mp 108 14468 1665
mp 187 14469 1665
mp 186 14467 14470
mp 204 14471 1665
mp 7256 7257 14472
intro 14473
dne 14474
intro 14475
intro 14476
gen 14477
gen 14478
mp 215 14465 14479
intro 14480
mp 192 13389 1665
spec 2279 1 1665
+ 306 5
= 14484 1
= 1 133
refl 135
law 14487
subst 14486 135 17 1665 14488
subst 4786 17 135 14489 4794
= 14484 128
+ 51 4280
+ 112 193
+ 127 6
= 1 14494
= 14494 1
+ 127 9452
= 14497 1
+ 51 4333
= 14499 233
spec 9682 1 9683
refl 4312
law 14502
subst 14500 113 4280 14501 14503
+ 127 233
+ 51 128
= 14505 14506
spec 9694 51 9695
spec 14507 1 14508
subst 14498 4312 14492 14504 14509
= 14494 128
refl 14493
law 14512
subst 14511 193 233 11892 14513
subst 14496 4311 14492 14510 14514
subst 14495 14493 14492 14515 14513
+ 4253 1
+ 4309 5
= 14518 1
+ 4309 1
= 14520 14506
spec 11280 112 11281
spec 14521 1 14522
subst 14519 4312 14492 14504 14523
= 14484 13
refl 305
law 14526
subst 14525 304 4253 10285 14527
subst 14485 14517 14492 14524 14528
subst 14485 14492 14493 14516 14529
subst 14491 193 5 12628 14530
subst 14485 135 17 14490 14531
mp 1356 14483 14532
intro 14533
mp 2281 1665 14534
intro 14535
gen 14536
mp 196 14482 14537
intro 14538
dne 14539
mp 1359 1665 14540
intro 14541
= 112 113
subst 14543 0 1 3230 4032
subst 5391 25 5 1665 14544
mp 37 1665 14545
intro 14546
dne 14547
mp 1359 1665 14548
intro 14549
mp 192 14542 14550
intro 14551
dne 14552
mp 1359 1665 14553
intro 14554
gen 14555
mp 107 1665 14556
intro 14557
dne 14558
intro 14559
intro 14560
gen 14561
gen 14562
mp 211 14481 14563
intro 14564
= 8 168
imp 14566 89
all 14567
imp 14568 89
imp 223 14569
all 14570
imp 206 14571
all 14572
imp 97 89
imp 14574 1392
all 14575
ind 206
mp 97 1665 10888
intro 14578
dne 14579
intro 14580
gen 14581
mp 14576 14577 14582
= 25 304
imp 14584 89
all 14585
imp 14586 89
spec 175 1 1665
spec 174 17 14588
imp 13774 533
spec 14590 1 1665
= 722 6
imp 14592 89
all 14593
imp 14594 89
imp 794 14595
spec 175 17 1665
spec 14596 1 14597
mp 121 14598 1665
subst 1363 193 5 12628 14599
mp 1359 1665 14600
intro 14601
mp 458 14591 14602
mp 337 14589 14603
subst 13770 193 5 12628 14604
mp 14587 1665 14605
intro 14606
gen 14607
mp 196 14482 14608
intro 14609
dne 14610
mp 14569 1665 14611
intro 14612
spec 97 6 1665
subst 13708 0 1 3230 14614
mp 14569 1665 14615
intro 14616
mp 192 14613 14617
intro 14618
dne 14619
intro 14620
gen 14621
intro 14622
gen 14623
mp 14573 14583 14624
mp 207 14565 14625
intro 14626
= 193 0
imp 14628 89
= 6 193
imp 14630 89
all 14631
imp 14632 89
imp 14629 14633
imp 198 14634
all 14635
imp 1379 89
= 0 193
imp 14638 89
all 14639
imp 14640 89
imp 14637 14641
ind 198
mp 1379 1665 2396
intro 14644
dne 14645
intro 14646
mp 14642 14643 14647
= 193 193
spec 14631 1 1665
refl 193
law 14651
mp 14649 14650 14652
intro 14653
intro 14654
intro 14655
gen 14656
mp 14636 14648 14657
mp 199 14627 14658
intro 14659
mp 186 14467 1665
spec 110 1 1665
spec 109 5 14662
subst 3358 5 1 1665 3366
mp 2419 14663 14664
mp 204 14661 14665
mp 7256 7257 14666
intro 14667
intro 14668
gen 14669
gen 14670
mp 190 14660 14671
intro 14672
nz 1
law 14674
+ 5 193
= 14676 11848
+ 1 6
= 14678 11878
= 6 0
imp 14679 14680
+ 1 168
= 14682 13
= 168 5
imp 14683 14684
all 14685
spec 46 193 1665
spec 14686 0 14687
spec 14681 5 14688
+ 17 6
= 14690 1
= 1 4025
refl 11848
law 14693
subst 14692 11848 5 11852 14694
subst 11828 5 11848 14695 1665
+ 17 9452
= 14697 1
+ 17 233
= 14699 11837
spec 9536 51 9537
spec 14700 1 14701
subst 14698 10741 11825 11835 14702
= 14690 25
refl 14676
law 14705
subst 14704 193 233 11892 14706
subst 14691 10740 11825 14703 14707
subst 14691 11825 7 11867 14708
subst 14691 7 11848 14696 14709
mp 14677 14689 14710
mp 14628 14675 14711
mp 89 1665 14712
intro 14713
gen 14714
mp 179 1665 14715
intro 14716
dne 14717
intro 14718
gen 14719
mp 182 14673 14720
intro 14721
spec 13983 1 1665
+ 304 5
= 14724 193
= 1 135
refl 25
law 14727
subst 14726 25 5 1665 14728
subst 3358 5 25 14729 3366
= 14724 1
+ 51 42
s 25
s 135
= 1 14734
= 14734 1
+ 42 51
+ 5 112
+ 14738 51
= 14739 1
+ 1 4251
spec 10742 17 10744
+ 1 4279
+ 5 4284
= 14744 8
refl 14743
law 14746
subst 14745 4279 4251 4283 14747
+ 14738 1
= 14749 9534
spec 22 17 9237
spec 14750 51 14751
subst 14740 14743 14741 14748 14752
subst 14740 14741 14732 14742 14753
s 42
= 1 14739
+ 42 0
s 14757
+ 14738 0
s 14759
= 14760 193
add0 42
law 14762
refl 14758
law 14764
subst 14761 14757 42 14763 14765
addS 42 0
law 14767
subst 14740 14758 14755 14766 14768
refl 14737
law 14770
subst 14756 14737 14755 14769 14771
= 14734 193
spec 4281 1 4282
refl 14733
law 14775
subst 14773 25 42 14774 14776
subst 14736 14755 14737 14772 14777
subst 14736 14737 14732 14754 14778
subst 14735 14733 14732 14779 14776
+ 4253 5
= 14781 1
+ 51 135
= 14783 233
refl 11837
law 14785
subst 14784 25 42 14774 14786
= 14517 4312
spec 11280 17 11281
spec 14788 1 14789
subst 14782 11837 14732 14787 14790
= 14724 13
refl 169
law 14793
subst 14792 168 4251 4299 14794
subst 14731 11836 14732 14791 14795
subst 14731 14732 14733 14780 14796
subst 14725 25 5 14730 14797
mp 170 14723 14798
intro 14799
mp 13985 1665 14800
intro 14801
gen 14802
mp 107 1665 14803
intro 14804
dne 14805
intro 14806
gen 14807
gen 14808
mp 176 14722 14809
intro 14810
spec 130 1 1665
+ 113 5
= 14813 18
= 4334 113
= 4333 112
imp 14815 14816
= 6699 8
= 6698 5
imp 14818 14819
all 14820
spec 40 113 1665
spec 14821 17 14822
spec 14817 5 14823
+ 4333 17
= 14825 1
+ 1 14738
+ 133 5
= 1 14828
= 14828 1
+ 4246 5
= 14831 1
+ 5 4280
spec 32 112 9552
+ 17 4333
= 14835 25
refl 9534
law 14837
subst 14836 113 4280 14501 14838
+ 4246 1
+ 17 128
= 14840 14841
spec 9195 112 9196
spec 14842 1 14843
subst 14832 9534 14833 14839 14844
subst 14832 14833 14827 14834 14845
= 14828 13
spec 9682 5 9683
refl 159
law 14849
subst 14847 135 14738 14848 14850
subst 14830 14749 14827 14846 14851
subst 14829 159 14827 14852 14850
+ 4280 5
+ 5 127
+ 14855 17
= 14856 1
+ 1 135
+ 5 133
= 14859 8
refl 14858
law 14861
subst 14860 135 14738 14848 14862
+ 14855 1
= 14864 4315
spec 22 112 9237
spec 14865 5 14866
subst 14857 14858 14827 14863 14867
= 14825 42
refl 14813
law 14870
subst 14869 113 4280 14501 14871
subst 14826 14854 14827 14868 14872
subst 14826 14827 159 14853 14873
subst 14826 159 18 1665 14874
mp 14814 14824 14875
mp 114 14812 14876
intro 14877
mp 132 1665 14878
intro 14879
gen 14880
mp 162 1665 14881
intro 14882
dne 14883
intro 14884
gen 14885
gen 14886
gen 14887
mp 167 14811 14888
intro 14889
+ 1160 1
= 14891 146
imp 14892 89
all 14893
imp 14894 89
+ 4097 1
= 14896 1160
imp 14897 89
all 14898
imp 14899 89
+ 1393 3404
+ 1160 14901
= 14902 146
spec 14898 14901 1665
+ 5684 64
+ 4097 14905
= 14906 1080
= 1 9083
refl 640
law 14909
subst 14908 640 127 1665 14910
subst 8043 127 640 14911 8045
* 9083 5
+ 5684 14913
+ 4097 14914
* 9083 1
= 14915 14916
= 1 4333
refl 113
law 14919
subst 14918 113 17 1665 14920
subst 4786 17 113 14921 4794
= 14915 1
+ 1393 935
+ 2663 14924
+ 64 14925
* 640 113
* 9083 4333
= 1 14928
= 14928 1
+ 5 389
* 14931 4280
+ 17 260
* 14933 14855
= 14934 1
+ 64 1393
+ 2663 935
+ 14936 14937
+ 9930 5684
+ 975 5592
+ 14939 14940
= 14941 1
+ 1393 14937
+ 64 14943
+ 5684 14940
+ 9930 14945
= 14946 9948
+ 5684 2639
+ 975 11265
= 14948 14949
spec 12299 2663 12300
spec 14950 935 14951
refl 14944
law 14953
subst 14947 14943 14925 14952 14954
+ 14939 1
+ 9930 11265
= 14956 14957
spec 10058 1393 10059
spec 14958 14937 14959
subst 14942 14944 14926 14955 14960
* 5 4280
* 389 4280
+ 14962 14963
* 17 14855
* 260 14855
+ 14965 14966
= 14967 1
+ 14936 14963
+ 14939 14966
= 14970 14956
= 14966 1
+ 3409 1160
+ 9759 4097
= 14974 1
+ 2663 1160
+ 975 4097
= 14977 2639
spec 9766 112 9767
refl 14976
law 14980
subst 14978 1160 935 14979 14981
+ 1 4097
= 14974 14983
refl 14973
law 14985
subst 14984 3409 2663 9768 14986
subst 14975 14976 14937 14982 14987
* 260 8
+ 9759 9765
= 14989 14990
* 683 8
* 683 5
+ 14993 12443
= 14992 14994
all 14995
spec 74 389 1665
spec 14996 1 14997
spec 14991 112 14998
subst 14972 14973 14937 14988 14999
refl 14969
law 15001
subst 14971 14963 14937 15000 15002
+ 1 14966
= 14967 15004
= 14965 1
+ 59 1393
+ 69 5684
= 15008 12136
refl 15007
law 15010
subst 15009 59 64 11325 15011
spec 9305 1 9306
spec 72 112 15013
subst 15006 15007 14936 15012 15014
refl 14964
law 15016
subst 15005 14962 14936 15015 15017
subst 14968 14969 14938 15003 15018
* 14933 1
+ 70 9765
= 15020 15021
* 135 1
+ 435 59
= 15023 15024
all 15025
spec 80 5 1665
spec 15026 389 15027
spec 15022 4280 15028
subst 14935 14964 14938 15019 15029
subst 14935 14938 14926 14961 15030
* 14931 113
* 14933 4333
= 15033 15020
refl 15032
law 15035
subst 15034 113 4280 14501 15036
* 1 4333
= 14928 15038
spec 9397 5 9398
refl 14927
law 15041
subst 15039 640 14931 15040 15042
subst 14930 15032 14932 15037 15043
subst 14930 14932 14926 15031 15044
subst 14929 14927 14926 15045 15042
+ 2663 1393
+ 64 15047
+ 935 15048
+ 975 5684
+ 9930 15050
+ 5592 15051
= 15052 1
+ 935 15047
+ 64 15054
+ 5592 15050
+ 9930 15056
= 15057 9948
= 15056 1
+ 935 1393
+ 2663 15060
+ 5592 5684
+ 975 15062
= 15063 2639
+ 5592 1
+ 1 5592
= 15065 15066
spec 15 935 1665
spec 15067 1393 15068
refl 15061
law 15070
subst 15064 15060 14924 15069 15071
+ 5592 2639
+ 975 15065
= 15073 15074
+ 5619 8
+ 5619 1
+ 5 15077
= 15076 15078
all 15079
spec 34 935 1665
spec 15080 2663 15081
spec 15075 1393 15082
subst 15059 15061 14925 15072 15083
refl 15055
law 15085
subst 15058 15054 14925 15084 15086
+ 5592 9948
+ 9930 15065
= 15088 15089
spec 15080 64 15081
spec 15090 15047 15091
subst 15053 15055 14926 15087 15092
* 640 1
+ 1393 15094
+ 935 15095
+ 5592 14914
= 15097 15065
= 14914 1
+ 64 2663
+ 1393 15100
+ 9930 975
+ 5684 15102
= 15103 1
+ 1393 2663
+ 64 15105
+ 5684 975
+ 9930 15107
= 15108 9948
spec 12137 2663 12138
refl 15106
law 15111
subst 15109 15105 15047 15110 15112
+ 5684 9948
= 15114 14957
spec 12299 64 12300
spec 15115 2663 15116
subst 15104 15106 15048 15113 15117
= 14914 11265
= 14913 1
* 14931 1
* 14933 5
= 15122 1
+ 59 3409
+ 69 9759
= 15125 1
+ 64 3409
+ 9930 9759
= 15128 9948
refl 15127
law 15130
subst 15129 3409 2663 9768 15131
= 15125 9772
refl 15124
law 15134
subst 15133 59 64 11325 15135
subst 15126 15127 15100 15132 15136
spec 15022 1 15028
subst 15123 15124 15100 15137 15138
= 14913 64
refl 15094
law 15141
subst 15140 640 14931 15040 15142
subst 15120 15121 15100 15139 15143
refl 15095
law 15145
subst 15119 15094 15100 15144 15146
subst 15099 15101 15048 15118 15147
refl 15096
law 15149
subst 15098 15095 15048 15148 15150
+ 1 14914
= 14915 15152
+ 1160 15095
refl 15154
law 15155
subst 15153 1160 935 14979 15156
subst 14923 15096 15049 15151 15157
subst 14923 15049 14926 15093 15158
subst 14923 14926 14927 15046 15159
subst 14917 113 17 14922 15160
subst 14907 640 127 14912 15161
mp 14903 14904 15162
intro 15163
mp 14900 1665 15164
intro 15165
gen 15166
mp 116 1665 15167
intro 15168
dne 15169
mp 14895 1665 15170
intro 15171
gen 15172
mp 131 1665 15173
intro 15174
dne 15175
intro 15176
intro 15177
gen 15178
gen 15179
gen 15180
gen 15181
mp 158 14890 15182
intro 15183
+ 4243 1
= 15185 133
imp 15186 89
all 15187
imp 15188 89
+ 1163 1
= 15190 4243
imp 15191 89
all 15192
imp 15193 89
+ 4243 8
= 15195 133
spec 15192 8 1665
+ 1163 18
= 15198 4280
+ 9083 1
= 15198 15200
= 15198 1
+ 5 4306
+ 1 15203
+ 640 113
+ 9083 4333
= 1 15206
= 15206 1
+ 14931 4280
+ 14933 14855
= 15210 1
+ 1 4306
+ 5 15212
spec 32 4306 9552
+ 389 4280
+ 5 15215
+ 260 14855
+ 17 15217
= 15218 25
= 15217 1
+ 1 4243
+ 5 1163
= 15222 8
spec 9397 112 9398
refl 15221
law 15225
subst 15223 4243 4306 15224 15226
+ 683 8
+ 5 1902
= 15228 15229
all 15230
spec 34 389 1665
spec 15231 1 15232
spec 4271 112 15233
subst 15220 15221 15212 15227 15234
refl 15216
law 15236
subst 15219 15215 15212 15235 15237
+ 14933 1
+ 17 1722
= 15239 15240
spec 9195 389 9196
spec 15241 4280 15242
subst 15211 15216 15213 15238 15243
subst 15211 15213 15204 15214 15244
+ 14931 113
+ 14933 4333
= 15247 15239
refl 15246
law 15249
subst 15248 113 4280 14501 15250
+ 1 4333
= 15206 15252
refl 15205
law 15254
subst 15253 640 14931 15040 15255
subst 15208 15246 15209 15251 15256
subst 15208 15209 15204 15245 15257
subst 15207 15205 15204 15258 15255
+ 4306 13
+ 127 260
+ 15261 9246
= 15262 1
+ 1 14931
+ 112 15264
+ 5 14933
+ 127 15266
= 15267 1
+ 112 14931
+ 1 15269
+ 127 14933
+ 5 15271
= 15272 8
+ 127 25
= 15274 14841
spec 9694 5 9695
spec 15275 389 15276
refl 15270
law 15278
subst 15273 15269 15203 15277 15279
spec 4316 14931 9702
subst 15268 15270 15204 15280 15281
+ 389 13
+ 112 15283
+ 260 9246
+ 127 15285
= 15286 128
= 15285 1
+ 1 640
+ 5 9083
= 15290 8
refl 15289
law 15292
subst 15291 640 14931 15040 15293
spec 4271 5 15233
subst 15288 15289 15264 15294 15295
refl 15284
law 15297
subst 15287 15283 15264 15296 15298
+ 15261 1
+ 127 1722
= 15300 15301
+ 640 1
= 15303 9691
all 15304
spec 23 112 1665
spec 15305 389 15306
spec 15302 13 15307
subst 15263 15284 15265 15299 15308
subst 15263 15265 15204 15282 15309
+ 4306 8
+ 15261 18
= 15312 15300
refl 15311
law 15314
subst 15313 8 13 9494 15315
+ 1 18
= 15198 15317
refl 15195
law 15319
subst 15318 4243 4306 15224 15320
subst 15202 15311 15260 15316 15321
subst 15202 15260 15204 15310 15322
subst 15202 15204 15205 15259 15323
subst 15201 113 17 14922 15324
subst 15199 640 127 14912 15325
mp 15196 15197 15326
intro 15327
mp 15194 1665 15328
intro 15329
gen 15330
mp 116 1665 15331
intro 15332
dne 15333
mp 15189 1665 15334
intro 15335
gen 15336
mp 131 1665 15337
intro 15338
dne 15339
intro 15340
intro 15341
gen 15342
gen 15343
gen 15344
gen 15345
mp 145 15184 15346
intro 15347
= 4314 17
spec 14393 8 1665
+ 389 18
= 15351 1
= 15351 13
= 1 6698
subst 15354 4333 112 1665 6828
refl 112
law 15356
subst 11071 112 4333 15355 15357
+ 1 14855
+ 6698 5
= 1 15360
= 15360 1
+ 7012 5
= 15363 1
+ 5 8076
spec 32 127 9552
+ 17 640
= 15367 25
spec 4260 1 4261
refl 4315
law 15370
subst 15368 128 8076 15369 15371
+ 7012 1
+ 17 1277
= 15373 15374
spec 9195 127 9196
spec 15375 1 15376
subst 15364 4315 15365 15372 15377
subst 15364 15365 15359 15366 15378
= 15360 13
spec 4260 5 4261
refl 4334
law 15382
subst 15380 4333 14855 15381 15383
subst 15362 14864 15359 15379 15384
subst 15361 4334 15359 15385 15383
+ 127 13
+ 389 9246
= 15388 1
+ 5 6698
= 15390 8
refl 15252
law 15392
subst 15391 4333 14855 15381 15393
spec 4272 1 4273
spec 9693 5 15395
subst 15389 15252 15359 15394 15396
= 15351 1277
refl 4314
law 15399
subst 15398 8 13 9494 15400
subst 15352 15387 15359 15397 15401
subst 15352 15359 4334 15386 15402
subst 15353 4333 112 15358 15403
subst 15352 113 17 14922 15404
mp 15349 15350 15405
intro 15406
mp 14395 1665 15407
intro 15408
gen 15409
mp 116 1665 15410
intro 15411
dne 15412
mp 8750 1665 15413
intro 15414
gen 15415
mp 116 1665 15416
intro 15417
dne 15418
intro 15419
intro 15420
gen 15421
gen 15422
gen 15423
mp 126 15348 15424
intro 15425
= 11848 1
spec 106 0 1665
= 4025 1
subst 15429 5 1 1665 11852
mp 15427 15428 15430
intro 15431
intro 15432
gen 15433
gen 15434
mp 111 15426 15435
intro 15436
= 11873 193
spec 100 51 1665
= 1 6
subst 15440 193 233 11892 14652
subst 11877 233 193 15441 11875
mp 15438 15439 15442
intro 15443
gen 15444
mp 103 15437 15445
intro 15446
spec 95 1 1665
spec 3 1 1665
mp 3 15448 15449
intro 15450
gen 15451
mp 98 15447 15452
intro 15453
= 11878 1
spec 90 0 1665
mp 15455 15456 11882
intro 15457
gen 15458
mp 93 15454 15459
intro 15460
* 69 193
* 5 193
* 17 15463
= 15462 15464
imp 84 15465
all 15466
* 59 0
* 1 0
* 5 15469
= 15468 15470
ind 84
* 69 0
= 15473 1
* 5 0
= 14321 70
= 1 15475
mul0 1
law 15478
refl 15469
law 15480
subst 15477 15469 0 15479 15481
refl 15475
law 15483
subst 15476 0 15469 15482 15484
= 1 14321
mul0 5
law 15487
subst 15486 15475 0 15488 15484
subst 2387 15475 15470 15485 15489
mul0 59
law 15491
subst 15474 0 15470 15490 15492
mp 15471 15472 15493
* 518 6
= 15495 1
+ 82 69
* 518 5
+ 15498 518
= 15499 1
+ 83 69
+ 12550 518
= 15502 1
+ 59 5
* 17 15504
+ 69 17
* 112 15506
= 15507 435
* 17 6
= 1 15509
mulS 5 1
law 15511
refl 15463
law 15513
subst 15510 15463 15504 15512 15514
refl 15505
law 15516
subst 15508 15504 15463 15515 15517
= 1 15507
+ 69 1
* 112 15520
+ 12550 435
= 15521 15522
spec 10124 59 10125
spec 15523 5 15524
subst 15519 15505 15501 15525 15517
subst 15503 15505 15464 15518 15526
= 15499 11630
refl 15497
law 15529
subst 15528 82 83 1665 15530
subst 15500 15501 15464 15527 15531
mulS 69 1
law 15533
subst 15496 15497 15464 15532 15534
intro 15535
gen 15536
mp 15467 15494 15537
gen 15538
gen 15539
mp 87 15461 15540
intro 15541
+ 112 17
* 15543 5
= 15544 1
* 1 18
* 5 15543
= 15547 1
+ 5515 64
+ 1393 9930
= 15550 1
+ 70 64
+ 148 9930
= 15553 14278
spec 66 1 1665
spec 65 5 15555
refl 15552
law 15557
subst 15554 64 59 15556 15558
+ 1 9930
= 15550 15560
spec 65 17 15555
refl 15549
law 15563
subst 15561 5515 70 15562 15564
subst 15551 15552 77 15559 15565
* 5 113
+ 1393 59
= 15567 15568
spec 73 17 9341
spec 15569 5 15570
subst 15548 15549 77 15566 15571
* 15543 1
* 1 15543
= 15573 15574
spec 66 18 1665
spec 15575 1 15576
subst 15545 15546 77 15572 15577
gen 15578
gen 15579
gen 15580
mp 81 15542 15581
intro 15582
* 17 14676
* 17 193
+ 69 15585
= 15584 15586
imp 72 15587
all 15588
* 5 11878
+ 59 15475
= 15590 15591
ind 72
* 17 11848
= 15594 1
= 69 1
+ 59 0
+ 69 0
= 15598 15520
refl 15597
law 15600
subst 15599 0 15475 15489 15601
= 1 15598
add0 59
law 15604
subst 15603 15597 59 15605 15601
subst 15596 15597 15591 15602 15606
= 15594 70
refl 15590
law 15609
subst 15608 11878 1 11882 15610
subst 15595 59 15591 15607 15611
mp 15592 15593 15612
* 112 14690
= 15614 1
* 17 9
s 18
* 112 15617
= 15618 1
+ 68 17
* 112 18
+ 15621 112
= 15622 1
+ 71 17
+ 518 148
+ 15625 112
= 15626 1
+ 70 17
+ 69 15628
+ 148 112
+ 518 15630
+ 518 1
= 15631 15632
* 112 6
= 1 15634
mulS 17 1
law 15636
refl 15585
law 15638
subst 15635 15585 15628 15637 15639
refl 15629
law 15641
subst 15633 15628 15585 15640 15642
+ 15625 1
+ 518 14278
= 15644 15645
+ 3900 5
+ 15647 1
+ 3900 8
= 15648 15649
all 15650
spec 23 69 1665
spec 15651 70 15652
spec 15646 17 15653
subst 15627 15629 15586 15643 15654
= 15622 4280
refl 15620
law 15657
subst 15656 68 71 1665 15658
subst 15623 15624 15586 15655 15659
mulS 17 8
law 15661
subst 15619 15620 15586 15660 15662
= 15614 435
addS 5 1
law 15665
refl 15584
law 15667
subst 15664 14676 9 15666 15668
subst 15615 15616 15586 15663 15669
intro 15670
gen 15671
mp 15589 15613 15672
gen 15673
gen 15674
mp 75 15583 15675
intro 15676
= 15463 13410
imp 65 15678
all 15679
= 15469 48
ind 65
= 15475 1
* 0 5
= 1 15684
spec 49 1 1665
refl 48
law 15687
subst 15685 48 0 15686 15688
subst 15683 0 48 15689 15479
mp 15681 15682 15690
= 15509 1
= 15506 1
+ 64 5
* 6 17
= 1 15695
spec 62 1 1665
spec 61 5 15697
refl 13410
law 15699
subst 15696 13410 15694 15698 15700
= 15506 42
refl 15504
law 15703
subst 15702 59 64 1665 15704
subst 15693 15694 13410 15701 15705
subst 15692 15504 13410 15706 15512
intro 15707
gen 15708
mp 15680 15691 15709
gen 15710
mp 67 15677 15711
intro 15712
* 6 193
+ 15463 193
= 15714 15715
imp 61 15716
all 15717
+ 15469 0
= 13534 15719
ind 61
= 13538 1
+ 15475 0
= 1 15723
add0 15469
law 15725
refl 15719
law 15727
subst 15724 15719 15469 15726 15728
subst 2387 15469 15719 15729 15482
subst 15722 0 15719 15730 13542
mp 15720 15721 15731
* 168 6
= 15733 1
+ 12101 168
= 15735 1
+ 60 6
+ 69 5
+ 15738 168
= 15739 1
+ 60 5
s 15741
+ 15738 17
s 15743
= 15744 1
+ 15504 1
s 15746
+ 15506 5
s 15748
= 15749 1
+ 15504 193
+ 15506 6
= 15752 14678
refl 15751
law 15754
subst 15753 15504 15463 15515 15755
= 1 15752
addS 15504 1
law 15758
subst 15757 15751 15747 15759 15755
subst 15750 15751 15715 15756 15760
= 15744 193
+ 15738 1
+ 15520 5
= 15763 15764
+ 610 1
+ 15632 5
= 15766 15767
all 15768
spec 29 59 1665
spec 15769 1 15770
spec 15765 5 15771
refl 15742
law 15773
subst 15762 15741 15746 15772 15774
subst 15745 15747 15715 15761 15775
addS 60 5
law 15777
subst 15740 15742 15715 15776 15778
= 15735 14682
subst 15780 58 60 1665 13662
subst 15736 15737 15715 15779 15781
mulS 6 1
law 15783
subst 15734 13660 15715 15782 15784
intro 15785
gen 15786
mp 15718 15732 15787
gen 15788
mp 63 15713 15789
intro 15790
* 51 193
= 15792 193
imp 56 15793
all 15794
* 51 0
= 15796 0
ind 56
mul0 51
law 15799
mp 15797 15798 15800
* 51 6
= 15802 1
+ 55 51
+ 245 51
= 15805 1
+ 55 0
s 15807
+ 245 0
s 15809
= 15810 1
s 55
= 246 193
refl 15812
law 15814
subst 15813 55 1 1665 15815
= 15810 193
add0 55
law 15818
refl 15808
law 15820
subst 15817 15807 55 15819 15821
subst 15811 15812 193 15816 15822
addS 55 0
law 15824
subst 15806 15808 193 15823 15825
mulS 51 1
law 15827
subst 15803 15804 193 15826 15828
intro 15829
gen 15830
mp 15795 15801 15831
mp 57 15791 15832
intro 15833
= 9288 1
+ 15469 1
+ 15475 5
= 15837 1
= 15837 13
refl 15836
law 15840
subst 15839 15469 0 15479 15841
subst 15838 2 1 15449 15842
mulS 1 0
law 15844
subst 15835 15836 1 15843 15845
gen 15846
mp 54 15834 15847
intro 15848
* 0 193
= 15850 0
imp 49 15851
all 15852
* 0 0
= 15854 0
ind 49
mul0 0
law 15857
mp 15855 15856 15858
* 0 6
= 15860 1
+ 48 0
+ 15684 0
= 15863 1
add0 48
law 15865
subst 15864 48 0 1665 15866
mulS 0 1
law 15868
subst 15861 15862 0 15867 15869
intro 15870
gen 15871
mp 15853 15859 15872
mp 50 15849 15873
intro 15874
= 113 25
imp 15876 4782
= 128 8
= 127 5
imp 15878 15879
all 15880
spec 40 17 1665
spec 15881 5 15882
spec 15877 1 15883
= 135 1
= 14738 1
spec 14 5 11874
subst 15886 13 8 15887 1665
subst 15885 42 8 15888 14774
mp 36 15884 15889
intro 15890
gen 15891
gen 15892
gen 15893
mp 47 15875 15894
intro 15895
+ 17 193
= 15897 14676
imp 15898 37
imp 38 15899
all 15900
= 11848 11878
imp 15902 104
ind 38
subst 15429 11878 1 11882 1665
subst 1613 11848 1 15905 14695
intro 15906
mp 15903 15904 15907
= 14733 9
inj 25 8
law 15910
+ 112 6
= 15912 1
subst 15913 14676 9 15666 1665
= 1 15912
addS 17 1
law 15916
refl 15897
law 15918
subst 15915 15897 14733 15917 15919
subst 14736 15897 9 15914 15920
mp 15909 15911 15921
mp 36 1665 15922
intro 15923
intro 15924
gen 15925
mp 15901 15908 15926
gen 15927
gen 15928
mp 41 15896 15929
intro 15930
+ 112 18
= 15932 1
+ 15543 5
= 15934 1
+ 9246 1
+ 17 112
+ 15937 1
= 15938 9975
spec 9195 17 9196
spec 15939 1 15940
= 15934 13
spec 4281 5 4282
refl 19
law 15944
subst 15942 18 9246 15943 15945
subst 15935 15936 31 15941 15946
= 1 15934
+ 15543 1
= 15949 9974
spec 4336 5 4337
spec 15950 1 15951
subst 15948 19 20 15952 15945
subst 15933 19 31 15947 15953
gen 15954
gen 15955
gen 15956
mp 35 15931 15957
intro 15958
+ 17 13
+ 135 17
= 1 15961
spec 4336 1 4337
spec 9194 5 15963
refl 26
law 15965
subst 15962 26 15960 15964 15966
= 15932 113
refl 20
law 15969
subst 15968 8 13 9494 15970
subst 15933 15960 26 15967 15971
subst 15935 20 26 15972 15952
gen 15973
gen 15974
gen 15975
mp 30 15959 15976
intro 15977
+ 18 193
+ 17 14676
= 15979 15980
imp 21 15981
all 15982
+ 8 0
+ 5 11878
= 15984 15985
ind 21
+ 18 0
= 15988 1
= 18 25
= 1 11848
refl 11878
law 15992
subst 15991 11878 1 11882 15993
refl 8
law 15995
subst 15990 1 11878 15994 15996
add0 8
law 15998
subst 15989 8 15985 15997 15999
mp 15986 15987 16000
+ 15543 6
= 16002 1
s 19
s 15934
= 16005 1
s 20
s 15932
= 16008 1
+ 17 9
+ 112 15617
= 16011 113
= 1 14690
subst 16013 14676 9 15666 14706
refl 16010
law 16015
subst 16012 9 14676 16014 16016
= 1 16011
addS 17 8
law 16019
subst 16018 16010 16007 16020 16016
subst 16009 16010 15980 16017 16021
= 16005 193
refl 16004
law 16024
subst 16023 19 20 1665 16025
subst 16006 16007 15980 16022 16026
addS 18 1
law 16028
subst 16003 16004 15980 16027 16029
intro 16030
gen 16031
mp 15983 16001 16032
gen 16033
gen 16034
mp 24 15978 16035
intro 16036
= 14676 11820
imp 14 16038
all 16039
= 11878 2
ind 14
+ 0 5
= 1 16043
refl 2
law 16045
subst 16044 2 1 15449 16046
subst 15427 1 2 16047 11882
mp 16041 16042 16048
= 15617 1
s 13
= 1 11823
spec 11 1 1665
spec 10 5 16053
subst 16052 11820 16051 16054 11894
= 15617 193
refl 9
law 16057
subst 16056 8 13 1665 16058
subst 16050 16051 11820 16055 16059
subst 14691 9 11820 16060 15666
intro 16061
gen 16062
mp 16040 16049 16063
gen 16064
mp 16 16037 16065
intro 16066
+ 6 193
s 14676
= 16068 16069
imp 10 16070
all 16071
+ 193 0
= 16073 11879
ind 10
+ 6 0
= 16076 1
subst 14630 1 11878 15994 14652
add0 193
law 16079
subst 16077 193 11879 16078 16080
mp 16074 16075 16081
+ 168 6
= 16083 1
s 7
s 11826
= 16086 1
s 9
s 15617
= 16089 193
refl 16088
law 16091
subst 16090 9 14676 16014 16092
= 16086 193
refl 16085
law 16095
subst 16094 7 9 1665 16096
subst 16087 16088 16069 16093 16097
addS 6 1
law 16099
subst 16084 16085 16069 16098 16100
intro 16101
gen 16102
mp 16072 16082 16103
gen 16104
mp 12 16067 16105
intro 16106
+ 0 193
= 16108 193
imp 3 16109
all 16110
+ 0 0
= 16112 0
ind 3
add0 0
law 16115
mp 16113 16114 16116
+ 0 6
= 16118 1
s 2
s 16043
= 16121 193
refl 16120
law 16123
subst 16122 2 1 1665 16124
addS 0 1
law 16126
subst 16119 16120 193 16125 16127
intro 16128
gen 16129
mp 16111 16117 16130
mp 4 16107 16131"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 6 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → (((((n0 = 0) → (n1 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (n3 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (n3 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n1 = n2)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0))) → (n1 = 0)) ∧ (((n0 = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n0)) ∧ (∃ n4 : Nat, (((Nat.succ n0) + n4) = (n3 * (Nat.succ (Nat.succ 0)))))))))))) → ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n0)) ∧ (∃ n4 : Nat, (((Nat.succ n0) + n4) = (n3 * (Nat.succ (Nat.succ 0)))))))))))) → (n1 = n2)))))) :=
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
