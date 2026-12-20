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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
+ 5 3
v n3
= 11 12
imp 13 7
all 14
imp 15 7
v n5
+ 17 3
= 18 1
imp 19 7
all 20
imp 21 7
v n1
= 23 0
imp 22 24
= 5 0
imp 26 24
= 4 17
imp 28 7
all 29
imp 30 7
+ 1 3
= 32 12
imp 33 7
all 34
imp 35 7
* 1 23
s 37
= 4 38
imp 39 7
all 40
imp 41 7
* 3 38
+ 43 1
= 5 44
imp 45 7
all 46
imp 47 7
imp 48 7
imp 42 49
imp 50 7
s 5
+ 52 3
v n7
= 53 54
imp 55 7
all 56
imp 57 7
s 23
+ 59 3
* 52 12
s 61
= 60 62
imp 63 7
all 64
imp 65 7
v n4
* 3 62
+ 68 23
= 67 69
imp 70 7
all 71
imp 72 7
imp 73 7
imp 66 74
imp 75 7
v n10
* 23 77
s 78
+ 79 3
s 52
* 81 12
s 82
= 80 83
imp 84 7
all 85
imp 86 7
* 3 83
+ 88 78
= 67 89
imp 90 7
all 91
imp 92 7
imp 93 7
imp 87 94
imp 95 7
imp 76 96
imp 58 97
all 98
all 99
s 12
+ 101 3
s 17
* 103 23
s 104
= 102 105
imp 106 7
all 107
imp 108 7
* 3 105
+ 110 12
= 5 111
imp 112 7
all 113
imp 114 7
imp 115 7
imp 109 116
imp 117 7
imp 118 7
imp 100 119
imp 120 7
imp 121 7
imp 51 122
imp 123 7
imp 124 7
all 125
imp 126 7
imp 127 7
all 128
imp 129 7
+ 23 3
= 131 67
imp 132 7
all 133
imp 134 7
s 67
+ 136 3
v n6
* 23 138
= 137 139
imp 140 7
all 141
imp 142 7
imp 143 7
imp 135 144
imp 145 7
imp 146 7
imp 130 147
imp 148 7
imp 149 7
all 150
imp 151 7
imp 36 152
imp 31 153
imp 154 7
imp 27 155
imp 156 7
imp 157 7
imp 25 158
imp 159 7
+ 67 3
= 161 1
imp 162 7
all 163
imp 164 7
= 3 0
imp 165 166
imp 26 166
= 4 67
imp 169 7
all 170
imp 171 7
= 53 138
imp 173 7
all 174
imp 175 7
v n9
* 23 177
s 178
+ 179 3
= 180 83
imp 181 7
all 182
imp 183 7
+ 88 178
= 67 185
imp 186 7
all 187
imp 188 7
imp 189 7
imp 184 190
imp 191 7
imp 76 192
imp 176 193
all 194
all 195
* 136 23
s 197
= 102 198
imp 199 7
all 200
imp 201 7
* 3 198
+ 203 12
= 5 204
imp 205 7
all 206
imp 207 7
imp 208 7
imp 202 209
imp 210 7
imp 211 7
imp 196 212
imp 213 7
imp 214 7
imp 51 215
imp 216 7
imp 217 7
all 218
imp 219 7
imp 220 7
all 221
imp 222 7
* 23 17
= 137 224
imp 225 7
all 226
imp 227 7
imp 228 7
imp 135 229
imp 230 7
imp 231 7
imp 223 232
imp 233 7
imp 234 7
all 235
imp 236 7
imp 36 237
imp 172 238
imp 239 7
imp 168 240
imp 241 7
imp 242 7
imp 167 243
imp 244 7
= 11 23
imp 246 7
all 247
imp 248 7
imp 245 249
imp 160 250
all 251
all 252
imp 16 253
imp 10 254
all 255
all 256
all 257"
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
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
imp 186 89
imp 894 204
all 895
all 896
= 217 112
imp 898 89
all 899
imp 900 89
= 113 51
imp 902 89
all 903
imp 904 89
imp 905 191
= 5 0
imp 907 191
* 5 747
s 909
+ 910 1
= 911 258
imp 912 89
all 913
imp 914 89
+ 263 909
= 127 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 251 923
imp 740 924
all 925
all 926
imp 927 834
imp 928 89
imp 929 89
imp 232 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
* 5 127
= 722 939
imp 940 89
all 941
imp 942 89
imp 943 89
imp 337 944
imp 945 89
imp 946 89
imp 938 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 298 952
imp 901 953
imp 954 89
imp 908 955
imp 956 89
imp 957 89
imp 906 958
imp 959 89
imp 960 952
imp 298 961
imp 901 962
all 963
all 964
all 965
= 70 5
imp 967 89
all 968
imp 969 89
imp 192 108
imp 970 971
all 972
all 973
* 5 569
s 975
+ 976 1
= 977 258
imp 978 89
all 979
imp 980 89
+ 263 975
= 127 982
imp 983 89
all 984
imp 985 89
imp 986 89
imp 981 987
imp 988 89
imp 251 989
imp 236 990
all 991
all 992
= 722 219
imp 994 89
all 995
imp 996 89
+ 224 112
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
imp 232 1009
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
= 722 859
imp 1022 89
all 1023
imp 1024 89
+ 864 112
= 17 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1025 1031
imp 1032 89
imp 1033 89
imp 853 1034
imp 1035 89
imp 1036 89
imp 232 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
= 169 576
imp 1046 89
all 1047
imp 1048 89
imp 1049 924
all 1050
all 1051
* 620 5
s 1053
= 722 1054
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
imp 232 1071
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
= 619 1054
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
imp 232 1107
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
* 5 780
s 1122
+ 1123 1
= 1124 258
imp 1125 89
all 1126
imp 1127 89
+ 263 1122
= 127 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1128 1134
imp 1135 89
imp 251 1136
imp 740 1137
all 1138
all 1139
imp 1140 834
imp 1141 89
imp 1142 89
imp 232 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
+ 747 569
= 169 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 1137
all 1157
all 1158
* 252 112
s 1160
+ 1161 1
+ 569 127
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
imp 232 1183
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
imp 845 1194
all 1195
all 1196
all 1197
= 169 747
imp 1199 89
all 1200
imp 1201 89
imp 1202 1137
all 1203
all 1204
* 846 5
s 1206
= 619 1207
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
imp 232 1224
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
imp 232 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 970
imp 1232 1247
imp 132 1248
all 1249
all 1250
all 1251
all 1252
all 1253
imp 845 302
all 1255
all 1256
imp 302 1257
all 1258
= 289 252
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
= 217 252
imp 1273 89
all 1274
imp 1275 89
+ 252 1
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
= 1289 258
imp 1290 89
all 1291
imp 1292 89
+ 263 1287
= 127 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1293 1299
imp 1300 89
imp 251 1301
imp 1202 1302
all 1303
all 1304
= 722 1207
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
imp 232 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
= 8 252
imp 1330 89
all 1331
imp 1332 89
+ 620 1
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
imp 417 1347
imp 1276 1348
imp 1349 89
imp 1285 1350
imp 1351 89
imp 1352 89
imp 1283 1353
imp 1354 89
= 722 17
imp 1356 89
all 1357
imp 1358 89
= 619 5
imp 1360 89
all 1361
imp 1362 89
imp 1151 1363
imp 1359 1364
imp 1355 1365
imp 417 1366
imp 1276 1367
all 1368
all 1369
all 1370
all 1371
all 1372
imp 421 432
imp 1151 1374
imp 1355 1375
imp 1276 1376
all 1377
all 1378
all 1379
all 1380
all 1381
imp 1235 1104
imp 1383 89
imp 1384 89
imp 232 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
imp 1079 108
imp 1393 1394
all 1395
all 1396
all 1397
imp 108 1398
all 1399
all 1400
imp 1151 421
imp 432 1402
imp 1355 1403
imp 417 1404
imp 1276 1405
all 1406
all 1407
all 1408
all 1409
all 1410
= 8 0
imp 1412 89
all 1413
imp 1414 89
imp 1415 191
all 1416
imp 960 191
imp 905 1418
all 1419
all 1420
all 1421
all 1405
all 1423
all 1424
all 1425
all 1426
= 25 51
imp 1428 89
all 1429
imp 1430 89
imp 1431 191
= 0 0
imp 1433 191
= 217 17
imp 1435 89
all 1436
imp 1437 89
= 289 0
imp 1439 89
all 1440
imp 1441 89
* 5 112
= 289 1443
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
imp 1415 1448
imp 1449 89
imp 1450 89
imp 845 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1442 1456
imp 1438 1457
imp 1458 89
imp 1434 1459
imp 1460 89
imp 1461 89
imp 1432 1462
imp 1463 89
imp 1464 191
all 1465
all 1466
= 217 127
imp 1468 89
all 1469
imp 1470 89
= 128 252
imp 1472 89
all 1473
imp 1474 89
imp 1281 907
imp 1282 907
imp 1049 1302
all 1478
all 1479
imp 1480 1068
imp 1481 89
imp 1482 89
imp 232 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
= 619 975
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
imp 421 1496
imp 1497 89
imp 1498 89
imp 1491 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
imp 550 1504
imp 1276 1505
imp 1506 89
imp 1477 1507
imp 1508 89
imp 1509 89
imp 1476 1510
imp 1511 89
= 128 51
imp 1513 89
all 1514
imp 1515 89
imp 1516 191
imp 1282 191
= 619 253
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 421 1523
imp 1524 89
imp 1525 89
imp 1151 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 550 1531
imp 1471 1532
imp 1533 89
imp 1518 1534
imp 1535 89
imp 1536 89
imp 1517 1537
imp 1538 89
imp 1539 108
imp 1512 1540
imp 1475 1541
imp 1471 1542
all 1543
all 1544
all 1545
all 1546
all 1547
= 1277 569
imp 1549 89
all 1550
imp 1551 89
+ 569 1
= 1553 51
imp 1554 89
all 1555
imp 1556 89
imp 1557 1282
= 217 569
imp 1559 89
all 1560
imp 1561 89
v n11
* 5 1563
s 1564
+ 1565 1
= 1566 258
imp 1567 89
all 1568
imp 1569 89
+ 263 1564
= 127 1571
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
imp 1570 1576
imp 1577 89
imp 251 1578
imp 1202 1579
all 1580
all 1581
imp 1582 1318
imp 1583 89
imp 1584 89
imp 232 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
= 1334 815
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1333 1598
imp 1599 89
imp 1600 89
imp 1593 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 417 1606
imp 1562 1607
imp 1608 89
imp 1285 1609
imp 1610 89
imp 1611 89
imp 1558 1612
imp 1613 89
imp 1281 191
imp 1284 191
imp 740 1302
all 1617
all 1618
imp 1619 834
imp 1620 89
imp 1621 89
imp 232 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 1342
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 417 1635
imp 1276 1636
imp 1637 89
imp 1616 1638
imp 1639 89
imp 1640 89
imp 1615 1641
imp 1642 89
imp 1643 121
imp 1614 1644
imp 1552 1645
imp 1276 1646
= 1553 576
imp 1648 89
all 1649
imp 1650 89
+ 576 1
= 1652 51
imp 1653 89
all 1654
imp 1655 89
imp 1656 907
= 127 0
imp 1658 907
= 217 576
imp 1660 89
all 1661
imp 1662 89
v n12
* 5 1664
s 1665
+ 1666 1
= 1667 258
imp 1668 89
all 1669
imp 1670 89
+ 263 1665
= 127 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 1671 1677
imp 1678 89
imp 251 1679
imp 1049 1680
all 1681
all 1682
imp 1683 1068
imp 1684 89
imp 1685 89
imp 232 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
= 8 569
imp 1695 89
all 1696
imp 1697 89
+ 846 1
= 1699 909
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
imp 1698 1704
imp 1705 89
imp 1706 89
imp 1694 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1263 1712
imp 1663 1713
imp 1714 89
imp 1659 1715
imp 1716 89
imp 1717 89
imp 1657 1718
imp 1719 89
imp 1557 191
imp 1658 191
imp 740 1579
all 1723
all 1724
imp 1725 834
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
= 1699 815
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1698 1741
imp 1742 89
imp 1743 89
imp 1736 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1263 1749
imp 1562 1750
imp 1751 89
imp 1722 1752
imp 1753 89
imp 1754 89
imp 1721 1755
imp 1756 89
imp 1757 108
imp 1720 1758
imp 1651 1759
imp 1562 1760
all 1761
= 1652 747
imp 1763 89
all 1764
imp 1765 89
+ 747 1
= 1767 51
imp 1768 89
all 1769
imp 1770 89
imp 1771 907
= 217 747
imp 1773 89
all 1774
imp 1775 89
v n13
* 5 1777
s 1778
+ 1779 1
= 1780 258
imp 1781 89
all 1782
imp 1783 89
+ 263 1778
= 127 1785
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1784 1790
imp 1791 89
imp 251 1792
imp 1049 1793
all 1794
all 1795
imp 1796 1068
imp 1797 89
imp 1798 89
imp 232 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
= 619 1122
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 421 1812
imp 1813 89
imp 1814 89
imp 1807 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 550 1820
imp 1776 1821
imp 1822 89
imp 1477 1823
imp 1824 89
imp 1825 89
imp 1772 1826
imp 1827 89
imp 1656 191
imp 740 1680
all 1830
all 1831
imp 1832 834
imp 1833 89
imp 1834 89
imp 232 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
= 619 909
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
imp 421 1848
imp 1849 89
imp 1850 89
imp 1843 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 550 1856
imp 1663 1857
imp 1858 89
imp 1518 1859
imp 1860 89
imp 1861 89
imp 1829 1862
imp 1863 89
imp 1864 108
imp 1828 1865
imp 1766 1866
imp 1663 1867
all 1868
all 1869
= 128 780
imp 1871 89
all 1872
imp 1873 89
+ 780 1
= 1875 51
imp 1876 89
all 1877
imp 1878 89
imp 1879 907
= 217 780
imp 1881 89
all 1882
imp 1883 89
v n14
* 5 1885
s 1886
+ 1887 1
= 1888 258
imp 1889 89
all 1890
imp 1891 89
+ 263 1886
= 127 1893
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 1892 1898
imp 1899 89
imp 251 1900
imp 1049 1901
all 1902
all 1903
imp 1904 1068
imp 1905 89
imp 1906 89
imp 232 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
= 619 1287
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
imp 421 1920
imp 1921 89
imp 1922 89
imp 1915 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
imp 550 1928
imp 1884 1929
imp 1930 89
imp 1477 1931
imp 1932 89
imp 1933 89
imp 1880 1934
imp 1935 89
imp 1936 1540
imp 1874 1937
imp 1471 1938
all 1939
all 1940
all 1941
hyp
spec 1547 127 1943
spec 1942 112 1944
spec 1870 17 1945
spec 1762 5 1946
spec 1647 1 1947
mp 1471 1948 1943
mp 1475 1949 1943
mp 1512 1950 1943
mp 1539 1951 1943
intro 1952
intro 1953
gen 1954
gen 1955
intro 1956
intro 1957
gen 1958
gen 1959
gen 1960
intro 1961
imp 1282 89
imp 1246 89
all 1964
imp 1630 89
all 1966
imp 1967 89
spec 892 112 1943
spec 1968 5 1969
imp 1593 89
all 1971
imp 1843 89
all 1973
imp 1974 89
spec 892 252 1943
spec 1975 17 1976
= 25 252
imp 1978 89
all 1979
imp 1980 89
imp 1305 1221
imp 1982 89
imp 1983 89
imp 232 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1658 1282
imp 1593 1744
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1263 1998
imp 1562 1999
imp 2000 89
imp 1993 2001
imp 2002 89
imp 2003 89
imp 1558 2004
imp 2005 89
imp 1656 1284
= 252 0
imp 2008 1284
= 289 569
imp 2010 89
all 2011
imp 2012 89
= 169 780
imp 2014 89
all 2015
imp 2016 89
imp 2017 1680
all 2018
all 2019
s 576
* 2021 5
s 2022
= 722 2023
imp 2024 89
all 2025
imp 2026 89
* 1 2023
+ 2028 112
= 17 2029
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 2027 2034
imp 2035 89
imp 2036 89
imp 2020 2037
imp 2038 89
imp 2039 89
imp 232 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
= 8 576
imp 2049 89
all 2050
imp 2051 89
+ 2021 1
= 2053 909
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
imp 2052 2058
imp 2059 89
imp 2060 89
imp 2048 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2013 2066
imp 1663 2067
imp 2068 89
imp 2009 2069
imp 2070 89
imp 2071 89
imp 2007 2072
imp 2073 89
imp 2017 1579
all 2075
all 2076
imp 2077 2037
imp 2078 89
imp 2079 89
imp 232 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
= 1277 127
imp 2089 89
all 2090
imp 2091 89
imp 1698 2092
imp 2088 2093
imp 2074 2094
imp 1663 2095
imp 1771 1658
= 569 0
imp 2098 1658
= 289 576
imp 2100 89
all 2101
imp 2102 89
= 169 1286
imp 2104 89
all 2105
imp 2106 89
imp 2107 1793
all 2108
all 2109
s 747
* 2111 5
s 2112
= 722 2113
imp 2114 89
all 2115
imp 2116 89
* 1 2113
+ 2118 112
= 17 2119
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
imp 2117 2124
imp 2125 89
imp 2126 89
imp 2110 2127
imp 2128 89
imp 2129 89
imp 232 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
= 8 747
imp 2139 89
all 2140
imp 2141 89
+ 2111 1
= 2143 1122
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 2142 2148
imp 2149 89
imp 2150 89
imp 2138 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 2103 2156
imp 1776 2157
imp 2158 89
imp 2099 2159
imp 2160 89
imp 2161 89
imp 2097 2162
imp 2163 89
imp 2052 1981
imp 1843 2165
imp 2164 2166
imp 1776 2167
all 2168
imp 1879 1282
= 576 0
imp 2171 1282
= 289 747
imp 2173 89
all 2174
imp 2175 89
imp 1202 1901
all 2177
all 2178
imp 2179 1318
imp 2180 89
imp 2181 89
imp 232 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
= 8 780
imp 2191 89
all 2192
imp 2193 89
s 780
+ 2195 1
= 2196 1287
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
imp 2194 2201
imp 2202 89
imp 2203 89
imp 2190 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2176 2209
imp 1884 2210
imp 2211 89
imp 2172 2212
imp 2213 89
imp 2214 89
imp 2170 2215
imp 2216 89
imp 740 1793
all 2218
all 2219
imp 2220 834
imp 2221 89
imp 2222 89
imp 232 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2142 432
imp 2231 2232
imp 2217 2233
imp 1884 2234
all 2235
all 2236
= 217 1286
imp 2238 89
all 2239
imp 2240 89
+ 1286 1
= 2242 51
imp 2243 89
all 2244
imp 2245 89
imp 2246 1282
v n15
* 5 2248
s 2249
+ 2250 1
= 2251 258
imp 2252 89
all 2253
imp 2254 89
+ 263 2249
= 127 2256
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
imp 2255 2261
imp 2262 89
imp 251 2263
imp 1202 2264
all 2265
all 2266
imp 2267 1318
imp 2268 89
imp 2269 89
imp 232 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
= 1334 1564
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 1333 2283
imp 2284 89
imp 2285 89
imp 2278 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 417 2291
imp 2241 2292
imp 2293 89
imp 1285 2294
imp 2295 89
imp 2296 89
imp 2247 2297
imp 2298 89
imp 740 1901
all 2300
all 2301
imp 2302 834
imp 2303 89
imp 2304 89
imp 232 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 1374
imp 2299 2314
imp 2241 2315
all 2316
all 2317
all 2318
spec 1381 252 1943
spec 2319 127 2320
spec 2237 17 2321
spec 2169 112 2322
spec 2096 5 2323
mp 1562 2324 1943
mp 2006 2325 1943
mp 1992 2326 1943
= 128 17
imp 2328 89
all 2329
imp 2330 89
imp 108 692
imp 2331 2332
all 2333
spec 125 5 1943
spec 2334 1 2335
spec 123 127 2336
= 1334 2023
imp 2338 89
all 2339
imp 2340 89
+ 2028 252
= 17 2342
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 2341 2347
imp 2348 89
imp 2349 89
imp 2077 2350
imp 2351 89
imp 2352 89
imp 232 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2048 121
imp 2361 2362
imp 2107 1680
all 2364
all 2365
= 619 2113
imp 2367 89
all 2368
imp 2369 89
+ 2118 127
= 17 2371
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
imp 2370 2376
imp 2377 89
imp 2378 89
imp 2366 2379
imp 2380 89
imp 2381 89
imp 232 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2138 108
imp 2390 2391
all 2392
imp 1796 1104
imp 2394 89
imp 2395 89
imp 232 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 1915 108
imp 2404 2405
all 2406
all 2407
= 1652 5
imp 2409 89
all 2410
imp 2411 89
imp 1904 1104
imp 2413 89
imp 2414 89
imp 232 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 1394
all 2424
all 2425
all 2426
imp 2412 2427
spec 1400 252 1943
spec 2428 569 2429
mp 1651 2430 1943
spec 2408 112 2431
spec 2393 5 2432
spec 2363 1 2433
mp 1992 2434 1943
mp 1593 2435 1943
mp 108 2337 2436
= 128 127
imp 2438 89
all 2439
imp 2440 89
imp 1658 1284
imp 2048 1707
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 1263 2447
imp 1663 2448
imp 2449 89
imp 2442 2450
imp 2451 89
imp 2452 89
imp 2007 2453
imp 2454 89
imp 2008 1658
= 2053 1122
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 2052 2461
imp 2462 89
imp 2463 89
imp 2138 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2013 2469
imp 1776 2470
imp 2471 89
imp 2456 2472
imp 2473 89
imp 2474 89
imp 2097 2475
imp 2476 89
= 1277 252
imp 2478 89
all 2479
imp 2480 89
imp 2048 1698
imp 2481 2482
imp 2477 2483
imp 2013 2484
imp 1879 2008
imp 2098 2008
= 169 1563
imp 2488 89
all 2489
imp 2490 89
imp 2491 1901
all 2492
all 2493
* 2195 5
s 2495
= 722 2496
imp 2497 89
all 2498
imp 2499 89
* 1 2496
+ 2501 112
= 17 2502
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
imp 2500 2507
imp 2508 89
imp 2509 89
imp 2494 2510
imp 2511 89
imp 2512 89
imp 232 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
= 2143 1287
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
imp 2142 2526
imp 2527 89
imp 2528 89
imp 2521 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2103 2534
imp 1884 2535
imp 2536 89
imp 2487 2537
imp 2538 89
imp 2539 89
imp 2486 2540
imp 2541 89
= 25 569
imp 2543 89
all 2544
imp 2545 89
imp 2231 2052
imp 2546 2547
imp 2542 2548
imp 2103 2549
all 2550
= 2196 1564
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2194 2556
imp 2557 89
imp 2558 89
imp 2278 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2176 2564
imp 2241 2565
imp 2566 89
imp 2172 2567
imp 2568 89
imp 2569 89
imp 2247 2570
imp 2571 89
imp 2313 2142
imp 432 2573
imp 2572 2574
imp 2176 2575
all 2576
all 2577
+ 1563 1
= 2579 51
imp 2580 89
all 2581
imp 2582 89
imp 2583 1282
= 217 1563
imp 2585 89
all 2586
imp 2587 89
v n16
* 5 2589
s 2590
+ 2591 1
= 2592 258
imp 2593 89
all 2594
imp 2595 89
+ 263 2590
= 127 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2596 2602
imp 2603 89
imp 251 2604
imp 1202 2605
all 2606
all 2607
imp 2608 1318
imp 2609 89
imp 2610 89
imp 232 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
= 1334 1665
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
imp 1333 2624
imp 2625 89
imp 2626 89
imp 2619 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 417 2632
imp 2588 2633
imp 2634 89
imp 1285 2635
imp 2636 89
imp 2637 89
imp 2584 2638
imp 2639 89
imp 740 2264
all 2641
all 2642
imp 2643 834
imp 2644 89
imp 2645 89
imp 232 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 421
imp 432 2655
imp 2640 2656
imp 417 2657
all 2658
all 2659
all 2660
spec 1426 569 1943
spec 2661 127 2662
spec 2578 112 2663
spec 2551 112 2664
spec 2485 1 2665
= 0 127
imp 2667 89
= 2 252
imp 2669 89
all 2670
imp 2671 89
= 0 1
imp 2673 89
imp 2674 302
imp 97 2675
spec 210 0 1943
spec 2676 127 2677
spec 97 127 1943
mp 2672 2678 2679
refl 0
law 2681
subst 191 0 127 1943 2682
mp 1658 1943 2683
intro 2684
mp 2668 2680 2685
mp 1263 2666 2686
mp 2455 2687 1943
spec 92 112 1943
mp 2441 2688 2689
mp 1593 2690 1943
mp 1333 2437 2691
mp 1981 2327 2692
mp 132 1943 2693
intro 2694
gen 2695
mp 1972 1977 2696
intro 2697
dne 2698
mp 117 1943 2699
intro 2700
gen 2701
mp 1965 1970 2702
intro 2703
dne 2704
mp 108 1943 2705
intro 2706
= 1 17
imp 1433 907
= 289 975
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 1415 2714
imp 2715 89
imp 2716 89
imp 1491 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 1442 2722
imp 1276 2723
imp 2724 89
imp 2709 2725
imp 2726 89
imp 2727 89
imp 1476 2728
imp 2729 89
= 289 815
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
imp 1415 2735
imp 2736 89
imp 2737 89
imp 1736 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 1442 2743
imp 1562 2744
imp 2745 89
imp 1434 2746
imp 2747 89
imp 2748 89
imp 1721 2749
imp 2750 89
imp 2751 191
spec 1466 127 1943
spec 2752 5 2753
imp 191 1282
= 169 815
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
imp 204 2760
imp 2761 89
imp 2762 89
imp 1593 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 302 2768
imp 1562 2769
imp 2770 89
imp 2755 2771
imp 2772 89
imp 2773 89
imp 1558 2774
imp 2775 89
subst 2776 17 0 1943 1943
mp 2730 2754 2777
refl 5
law 2779
subst 2708 5 0 2778 2780
spec 97 1 1943
subst 204 0 5 2781 2782
mp 108 1943 2783
intro 2784
mp 1963 2707 2785
intro 2786
dne 2787
intro 2788
intro 2789
intro 2790
intro 2791
gen 2792
gen 2793
gen 2794
gen 2795
gen 2796
mp 1548 1962 2797
intro 2798
mp 1461 1943 1943
intro 2800
intro 2801
mp 1463 1943 2802
intro 2803
dne 2804
mp 1434 1943 1943
intro 2806
intro 2807
mp 1460 2805 2808
intro 2809
dne 2810
mp 1433 2811 2682
intro 2812
gen 2813
gen 2814
mp 1467 2799 2815
intro 2816
imp 1281 89
imp 1557 1284
imp 2088 1744
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 1263 2824
imp 1562 2825
imp 2826 89
imp 2442 2827
imp 2828 89
imp 2829 89
imp 2819 2830
imp 2831 89
= 113 127
imp 2833 89
all 2834
imp 2835 89
imp 1491 1333
imp 2836 2837
imp 2832 2838
imp 1263 2839
imp 1562 2840
imp 1656 1658
imp 2366 2127
imp 2843 89
imp 2844 89
imp 232 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2853 2061
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2013 2858
imp 1663 2859
imp 2860 89
imp 2456 2861
imp 2862 89
imp 2863 89
imp 2842 2864
imp 2865 89
imp 1736 1698
imp 1981 2867
imp 2866 2868
imp 2013 2869
imp 1663 2870
all 2871
imp 1771 1282
imp 2098 1282
imp 1202 1793
all 2875
all 2876
imp 2877 1318
imp 2878 89
imp 2879 89
imp 232 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2888 2151
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2103 2893
imp 1776 2894
imp 2895 89
imp 2874 2896
imp 2897 89
imp 2898 89
imp 2873 2899
imp 2900 89
imp 1843 2052
imp 432 2902
imp 2901 2903
imp 2103 2904
imp 1776 2905
all 2906
all 2907
= 1334 1287
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
imp 1333 2913
imp 2914 89
imp 2915 89
imp 2190 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 417 2921
imp 1884 2922
imp 2923 89
imp 1285 2924
imp 2925 89
imp 2926 89
imp 2170 2927
imp 2928 89
imp 2231 421
imp 432 2930
imp 2929 2931
imp 417 2932
imp 1884 2933
all 2934
all 2935
all 2936
spec 1410 127 1943
spec 2937 112 2938
spec 2908 17 2939
spec 2872 5 2940
spec 2841 1 2941
= 1553 5
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
= 7 569
imp 2948 89
all 2949
imp 2950 89
imp 2947 2951
spec 616 127 1943
spec 2952 51 2953
mp 2818 2954 1943
mp 1276 2942 2955
mp 417 2956 1943
mp 1355 2957 1943
mp 432 2958 1943
mp 1151 2959 1943
mp 421 1943 2960
intro 2961
= 1 5
imp 236 1137
all 2964
all 2965
imp 2966 1006
imp 2967 89
imp 2968 89
imp 232 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 236 1302
all 2978
all 2979
imp 2980 1006
imp 2981 89
imp 2982 89
imp 232 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 1018
spec 1020 127 1943
spec 2992 1 2993
imp 568 1302
all 2995
all 2996
* 356 5
s 2998
= 619 2999
imp 3000 89
all 3001
imp 3002 89
* 1 2999
+ 3004 127
= 17 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3003 3010
imp 3011 89
imp 3012 89
imp 2997 3013
imp 3014 89
imp 3015 89
imp 232 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
= 25 0
imp 3025 89
all 3026
imp 3027 89
spec 1416 5 1943
imp 1757 191
imp 1557 3030
= 722 909
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 337 3036
imp 3037 89
imp 3038 89
imp 1843 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 298 3044
imp 1663 3045
imp 3046 89
imp 908 3047
imp 3048 89
imp 3049 89
imp 1829 3050
imp 3051 89
imp 3052 191
imp 1656 3053
all 3054
spec 1421 127 1943
spec 3055 112 3056
spec 3031 17 3057
mp 1281 3058 1943
mp 1355 3059 1943
subst 121 17 0 3060 1943
mp 3028 3029 3061
subst 3024 5 0 3062 1943
mp 2977 2994 3063
refl 1
law 3065
subst 2963 1 51 3064 3066
subst 1333 51 1 3067 1943
mp 421 1943 3068
intro 3069
mp 2818 2962 3070
intro 3071
dne 3072
intro 3073
intro 3074
intro 3075
intro 3076
gen 3077
gen 3078
gen 3079
gen 3080
gen 3081
mp 1427 2817 3082
intro 3083
mp 906 1943 1943
intro 3085
intro 3086
mp 959 1943 3087
intro 3088
dne 3089
mp 905 3090 1943
intro 3091
intro 3092
gen 3093
gen 3094
gen 3095
mp 1422 3084 3096
intro 3097
spec 214 1 1943
spec 213 0 3099
mp 1415 3100 1943
mp 97 3101 2782
intro 3102
gen 3103
mp 1417 3098 3104
intro 3105
imp 1757 1749
imp 1263 3107
imp 1562 3108
imp 3052 3044
imp 298 3110
imp 1663 3111
all 3112
spec 965 127 1943
spec 3113 112 3114
spec 3109 17 3115
mp 1276 3116 1943
mp 417 3117 1943
mp 1355 3118 1943
imp 1480 1104
imp 3120 89
imp 3121 89
imp 232 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
= 1334 1207
imp 3131 89
all 3132
imp 3133 89
+ 1212 252
= 17 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
imp 3134 3140
imp 3141 89
imp 3142 89
imp 1582 3143
imp 3144 89
imp 3145 89
imp 232 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 2088 121
imp 3154 3155
imp 1475 3156
imp 2103 3157
= 619 2023
imp 3159 89
all 3160
imp 3161 89
+ 2028 127
= 17 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 3162 3168
imp 3169 89
imp 3170 89
imp 2020 3171
imp 3172 89
imp 3173 89
imp 232 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 2853 108
imp 3182 3183
imp 1552 3184
imp 2176 3185
all 3186
= 289 780
imp 3188 89
all 3189
imp 3190 89
= 1553 112
imp 3192 89
all 3193
imp 3194 89
imp 2110 2379
imp 3196 89
imp 3197 89
imp 232 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 1807 108
imp 3206 3207
imp 3195 3208
imp 3191 3209
all 3210
all 3211
= 289 1286
imp 3213 89
all 3214
imp 3215 89
imp 2179 1221
imp 3217 89
imp 3218 89
imp 232 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 2405
imp 132 3228
imp 3216 3229
all 3230
all 3231
all 3232
spec 1271 252 1943
spec 3233 17 3234
spec 3212 112 3235
spec 3187 5 3236
spec 3158 1 3237
= 289 216
imp 3239 89
all 3240
imp 3241 89
= 217 5
imp 3243 89
all 3244
imp 3245 89
imp 3246 302
imp 3242 3247
imp 108 302
imp 298 3249
all 3250
spec 125 51 1943
spec 3251 216 3252
spec 3248 252 3253
spec 102 51 1943
mp 3242 3254 3255
mp 1562 3256 1943
mp 2013 3238 3257
mp 2836 3258 1943
mp 3130 3259 1943
mp 1329 3260 1943
mp 108 2337 3261
mp 1333 3262 1943
intro 3263
mp 1338 1943 1943
intro 3265
intro 3266
mp 1340 1943 3267
intro 3268
dne 3269
mp 1338 3264 3270
intro 3271
mp 1333 1943 1943
intro 3273
intro 3274
mp 1340 1943 3275
intro 3276
dne 3277
mp 1333 3272 3278
intro 3279
mp 1341 1943 1943
intro 3281
intro 3282
mp 1343 1943 3283
intro 3284
dne 3285
mp 1341 3280 3286
intro 3287
mp 1329 1943 1943
intro 3289
intro 3290
mp 1343 1943 3291
intro 3292
dne 3293
mp 1329 3288 3294
intro 3295
mp 1344 3296 1943
mp 1981 1943 3297
intro 3298
gen 3299
mp 1346 3119 3300
intro 3301
dne 3302
intro 3303
intro 3304
intro 3305
intro 3306
intro 3307
gen 3308
gen 3309
gen 3310
gen 3311
gen 3312
mp 1411 3106 3313
intro 3314
= 169 2021
imp 3316 89
all 3317
imp 3318 89
imp 3319 1137
all 3320
all 3321
s 620
* 3323 5
s 3324
= 619 3325
imp 3326 89
all 3327
imp 3328 89
* 1 3325
+ 3330 127
= 17 3331
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
imp 3329 3336
imp 3337 89
imp 3338 89
imp 3322 3339
imp 3340 89
imp 3341 89
imp 232 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3319 924
all 3351
all 3352
= 722 3325
imp 3354 89
all 3355
imp 3356 89
+ 3330 112
= 17 3358
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
imp 3357 3363
imp 3364 89
imp 3365 89
imp 3353 3366
imp 3367 89
imp 3368 89
imp 232 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 108
imp 3350 3378
all 3379
all 3380
imp 1397 3381
all 3382
imp 236 924
all 3384
all 3385
= 619 219
imp 3387 89
all 3388
imp 3389 89
+ 224 127
= 17 3391
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
imp 3390 3396
imp 3397 89
imp 3398 89
imp 3386 3399
imp 3400 89
imp 3401 89
imp 232 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 236 830
all 3411
all 3412
imp 3413 1006
imp 3414 89
imp 3415 89
imp 232 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 108
imp 3410 3425
all 3426
all 3427
ind 1397
= 17 1
imp 3430 121
spec 110 5 1943
spec 3431 1 3432
imp 2977 1018
spec 1020 112 1943
spec 3434 5 3435
mp 3410 3436 1943
subst 2708 5 51 3437 2780
= 51 1
imp 3386 1006
imp 3440 89
imp 3441 89
imp 232 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 1018
spec 1020 17 1943
spec 3451 1 3452
mp 3424 3453 1943
subst 2963 1 51 3454 3066
refl 51
law 3456
subst 3439 51 1 3455 3457
subst 2963 51 5 3438 3458
mp 104 3433 3459
intro 3460
intro 3461
gen 3462
gen 3463
mp 3428 3429 3464
* 1 252
= 17 3466
imp 3467 89
imp 1329 3468
imp 3469 89
imp 3470 89
all 3471
= 169 2111
imp 3473 89
all 3474
imp 3475 89
imp 3476 1302
all 3477
all 3478
s 846
* 3480 5
s 3481
= 722 3482
imp 3483 89
all 3484
imp 3485 89
* 1 3482
+ 3487 112
= 17 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
imp 3486 3493
imp 3494 89
imp 3495 89
imp 3479 3496
imp 3497 89
imp 3498 89
imp 232 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
* 1 569
= 5 3508
imp 3509 89
imp 2088 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3507 3515
imp 850 1579
all 3517
all 3518
imp 3519 1034
imp 3520 89
imp 3521 89
imp 232 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
* 1 576
= 5 3531
imp 3532 89
imp 1694 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3530 3538
all 3539
spec 1090 127 1943
spec 3540 17 3541
spec 3516 5 3542
mp 3350 3543 1943
imp 2017 1302
all 3545
all 3546
imp 3547 2037
imp 3548 89
imp 3549 89
imp 232 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 3468
imp 3559 89
imp 3560 89
all 3561
imp 3476 1137
all 3563
all 3564
= 619 3482
imp 3566 89
all 3567
imp 3568 89
+ 3487 127
= 17 3570
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
imp 3569 3575
imp 3576 89
imp 3577 89
imp 3565 3578
imp 3579 89
imp 3580 89
imp 232 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
= 169 2195
imp 3590 89
all 3591
imp 3592 89
imp 3593 1302
all 3594
all 3595
s 2021
* 3597 5
s 3598
= 722 3599
imp 3600 89
all 3601
imp 3602 89
* 1 3599
+ 3604 112
= 17 3605
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 3603 3610
imp 3611 89
imp 3612 89
imp 3596 3613
imp 3614 89
imp 3615 89
imp 232 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 2107 1579
all 3625
all 3626
imp 3627 2127
imp 3628 89
imp 3629 89
imp 232 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 3510
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3624 3643
spec 3540 112 3541
spec 3644 5 3645
mp 3589 3646 1943
* 17 576
+ 3648 1
= 3649 112
imp 3650 89
all 3651
imp 3652 89
= 128 3648
imp 3654 89
all 3655
imp 3656 89
* 112 747
= 1277 3658
imp 3659 89
all 3660
imp 3661 89
+ 3658 1
= 3663 5
imp 3664 89
all 3665
imp 3666 89
= 1277 5
imp 3668 89
all 3669
imp 3670 89
imp 3667 3671
imp 3662 3672
= 1553 17
imp 3674 89
all 3675
imp 3676 89
imp 108 2946
imp 3677 3678
all 3679
spec 125 112 1943
spec 3680 975 3681
spec 3673 17 3682
= 112 975
= 127 1
imp 3685 3671
spec 110 112 1943
spec 3686 975 3687
mp 3684 3688 1943
mp 3657 3683 3689
+ 975 1
= 3691 112
imp 3692 89
all 3693
imp 3694 89
= 3649 975
imp 3696 89
all 3697
imp 3698 89
= 3663 3648
imp 3700 89
all 3701
imp 3702 89
= 3649 5
imp 3704 89
all 3705
imp 3706 89
imp 3707 3667
imp 3703 3708
* 127 780
+ 3710 1
= 3711 17
imp 3712 89
all 3713
imp 3714 89
= 3711 5
imp 3716 89
all 3717
imp 3718 89
imp 108 3719
imp 3715 3720
all 3721
spec 125 975 1943
spec 3722 3466 3723
spec 3709 17 3724
= 1652 569
imp 3726 89
all 3727
imp 3728 89
= 1767 5
imp 3730 89
all 3731
imp 3732 89
= 3663 69
imp 3734 89
all 3735
imp 3736 89
imp 3733 3737
imp 117 3738
= 1277 112
imp 3740 89
all 3741
imp 3742 89
* 252 17
+ 3744 1
= 3745 148
imp 3746 89
all 3747
imp 3748 89
imp 108 3749
imp 3743 3750
all 3751
all 3752
spec 157 5 1943
spec 3753 1 3754
spec 155 569 3755
spec 3739 252 3756
imp 2077 3171
imp 3758 89
imp 3759 89
imp 232 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
= 1334 2113
imp 3769 89
all 3770
imp 3771 89
+ 2118 252
= 17 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 3772 3778
imp 3779 89
imp 3780 89
imp 2366 3781
imp 3782 89
imp 3783 89
imp 232 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3638 121
imp 3792 3793
imp 2491 1793
all 3795
all 3796
= 619 2496
imp 3798 89
all 3799
imp 3800 89
+ 2501 127
= 17 3802
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
imp 3801 3807
imp 3808 89
imp 3809 89
imp 3797 3810
imp 3811 89
imp 3812 89
imp 232 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 2491 1680
all 3822
all 3823
imp 3824 2510
imp 3825 89
imp 3826 89
imp 232 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 108
imp 3821 3836
all 3837
spec 3838 5 1943
spec 3794 1 3839
mp 3768 3840 1943
mp 3558 3841 1943
mp 108 3757 3842
mp 3729 3843 1943
mp 3699 3725 3844
= 3466 17
= 975 1
imp 3847 3707
spec 110 3466 1943
spec 3848 17 3849
= 1 112
refl 17
law 3852
subst 3851 17 3466 1943 3853
mp 3846 3850 3854
mp 3695 3845 3855
mp 3653 3690 3856
intro 3857
mp 3467 1943 1943
intro 3859
intro 3860
mp 3559 1943 3861
intro 3862
dne 3863
mp 3467 3858 3864
intro 3865
mp 3558 1943 1943
intro 3867
intro 3868
mp 3559 1943 3869
intro 3870
dne 3871
mp 3558 3866 3872
intro 3873
mp 3560 3874 1943
mp 132 1943 3875
intro 3876
gen 3877
mp 3562 3647 3878
intro 3879
dne 3880
intro 3881
mp 3469 1943 3861
intro 3883
dne 3884
mp 3467 3882 3885
intro 3886
mp 3469 1943 3291
intro 3888
dne 3889
mp 1329 3887 3890
intro 3891
mp 3470 3892 1943
mp 117 1943 3893
intro 3894
gen 3895
mp 3472 3544 3896
intro 3897
dne 3898
intro 3899
intro 3900
gen 3901
gen 3902
intro 3903
gen 3904
mp 3383 3465 3905
intro 3906
gen 3907
gen 3908
mp 1401 3315 3909
intro 3910
imp 1359 89
imp 1363 89
imp 3913 421
spec 896 17 1943
spec 3914 5 3915
= 619 127
imp 3917 89
all 3918
imp 3919 89
spec 181 112 1943
= 1334 17
imp 3922 89
all 3923
imp 3924 89
= 1334 5
imp 3926 89
all 3927
imp 3928 89
imp 108 3929
imp 3925 3930
= 1699 17
imp 3932 89
all 3933
imp 3934 89
= 1699 5
imp 3936 89
all 3937
imp 3938 89
imp 108 3939
imp 3935 3940
all 3941
spec 125 356 1943
spec 3942 1 3943
spec 3931 112 3944
= 619 112
imp 3946 89
all 3947
imp 3948 89
imp 1491 3929
imp 3949 3950
imp 2832 3951
imp 1263 3952
imp 1562 3953
imp 1736 3939
imp 3925 3955
imp 2866 3956
imp 2013 3957
imp 1663 3958
all 3959
= 2053 5
imp 3961 89
all 3962
imp 3963 89
imp 1843 3964
imp 1359 3965
imp 2901 3966
imp 2103 3967
imp 1776 3968
all 3969
all 3970
imp 2231 1363
imp 1359 3972
imp 2929 3973
imp 417 3974
imp 1884 3975
all 3976
all 3977
all 3978
spec 1372 127 1943
spec 3979 112 3980
spec 3971 17 3981
spec 3960 5 3982
spec 3954 1 3983
mp 1276 3984 1943
spec 3251 1 3252
spec 3250 112 3986
imp 1491 302
imp 1736 302
all 3989
spec 1258 127 1943
spec 3248 127 3253
mp 3242 3992 3255
mp 1276 3993 1943
mp 1263 3991 3994
spec 3990 5 3995
spec 3988 1 3996
mp 1151 3997 1943
mp 302 3987 3998
mp 421 3999 1943
mp 417 3985 4000
mp 1355 4001 1943
mp 1359 4002 1943
mp 1151 4003 1943
mp 1363 3945 4004
mp 421 4005 1943
mp 3920 3921 4006
intro 4007
mp 3912 3916 4008
intro 4009
intro 4010
intro 4011
intro 4012
gen 4013
gen 4014
gen 4015
gen 4016
gen 4017
mp 1382 3911 4018
intro 4019
= 3691 17
imp 4021 89
all 4022
imp 4023 89
= 1699 3648
imp 4025 89
all 4026
imp 4027 89
imp 3707 3939
imp 4028 4029
= 2053 17
imp 4031 89
all 4032
imp 4033 89
imp 108 3964
imp 4034 4035
all 4036
spec 125 618 1943
spec 4037 3466 4038
spec 4030 5 4039
mp 1338 4040 1943
s 3658
+ 4042 1
= 4043 3482
imp 4044 89
all 4045
imp 4046 89
+ 3487 3658
= 17 4048
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
imp 4047 4053
imp 4054 89
imp 4055 89
imp 3479 4056
imp 4057 89
imp 4058 89
imp 232 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
= 1334 127
imp 4068 89
all 4069
imp 4070 89
imp 3593 1579
all 4072
all 4073
s 3710
+ 4075 1
= 4076 3599
imp 4077 89
all 4078
imp 4079 89
+ 3604 3710
= 17 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4080 4086
imp 4087 89
imp 4088 89
imp 4074 4089
imp 4090 89
imp 4091 89
imp 232 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 1593 3707
imp 4100 4101
imp 4071 4102
imp 2103 4103
= 1699 252
imp 4105 89
all 4106
imp 4107 89
s 1286
= 169 4109
imp 4110 89
all 4111
imp 4112 89
imp 4113 1680
all 4114
all 4115
s 2111
* 4117 5
s 4118
= 619 4119
imp 4120 89
all 4121
imp 4122 89
* 1 4119
+ 4124 127
= 17 4125
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
imp 4123 4130
imp 4131 89
imp 4132 89
imp 4116 4133
imp 4134 89
imp 4135 89
imp 232 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 2048 108
imp 4144 4145
imp 4108 4146
imp 2176 4147
all 4148
= 2053 112
imp 4150 89
all 4151
imp 4152 89
s 1563
= 169 4154
imp 4155 89
all 4156
imp 4157 89
imp 4158 1793
all 4159
all 4160
s 2195
* 4162 5
s 4163
= 619 4164
imp 4165 89
all 4166
imp 4167 89
* 1 4164
+ 4169 127
= 17 4170
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 4168 4175
imp 4176 89
imp 4177 89
imp 4161 4178
imp 4179 89
imp 4180 89
imp 232 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 3207
imp 4153 4190
imp 3191 4191
all 4192
all 4193
spec 3233 356 3234
spec 4194 17 4195
spec 4149 3466 4196
spec 4104 5 4197
mp 2013 4198 3257
mp 3949 4199 1943
* 112 780
s 4201
+ 4202 1
= 4203 3599
imp 4204 89
all 4205
imp 4206 89
+ 3604 4201
= 17 4208
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 4207 4213
imp 4214 89
imp 4215 89
imp 4074 4216
imp 4217 89
imp 4218 89
imp 232 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 2088 4227
imp 850 1680
all 4229
all 4230
* 112 1286
s 4232
+ 4233 1
= 4234 859
imp 4235 89
all 4236
imp 4237 89
+ 864 4232
= 17 4239
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
imp 4238 4244
imp 4245 89
imp 4246 89
imp 4231 4247
imp 4248 89
imp 4249 89
imp 232 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 1843 4258
all 4259
spec 887 252 1943
spec 4260 112 4261
spec 4228 1 4262
mp 1329 4263 1943
mp 4067 4200 4264
mp 3130 4265 1943
mp 4024 4041 4266
intro 4267
mp 1338 4268 3270
intro 4269
mp 1333 4270 3278
intro 4271
mp 1341 4272 3286
intro 4273
mp 1329 4274 3294
intro 4275
mp 1344 4276 1943
mp 3925 1943 4277
intro 4278
gen 4279
mp 1346 3119 4280
intro 4281
dne 4282
intro 4283
intro 4284
intro 4285
intro 4286
intro 4287
gen 4288
gen 4289
gen 4290
gen 4291
gen 4292
mp 1373 4020 4293
intro 4294
= 311 5
imp 4296 89
all 4297
imp 4298 89
imp 192 121
imp 4299 4300
spec 973 5 1943
spec 4301 1 4302
imp 3547 2350
imp 4304 89
imp 4305 89
imp 232 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 1329 4299
imp 4314 4315
imp 2092 4316
= 1553 252
imp 4318 89
all 4319
imp 4320 89
imp 3627 2379
imp 4322 89
imp 4323 89
imp 232 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 2088 970
imp 4332 4333
imp 4321 4334
all 4335
= 1652 112
imp 4337 89
all 4338
imp 4339 89
imp 3824 3810
imp 4341 89
imp 4342 89
imp 232 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 1694 970
imp 4351 4352
imp 4340 4353
all 4354
all 4355
imp 2877 1221
imp 4357 89
imp 4358 89
imp 232 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 1807 970
imp 4367 4368
imp 132 4369
all 4370
all 4371
all 4372
spec 1253 127 1943
spec 4373 112 4374
spec 4356 17 4375
spec 4336 5 4376
spec 4317 1 4377
mp 132 4378 1943
mp 1232 4379 1943
mp 1246 4380 1943
mp 970 4303 4381
imp 302 2674
spec 189 0 1943
spec 4383 1 4384
imp 1329 302
mp 1263 3991 1943
spec 3990 17 4387
spec 4386 1 4388
mp 1246 4389 1943
mp 302 4385 4390
subst 2963 1 0 1943 3066
mp 2673 4391 4392
intro 4393
mp 192 4382 4394
intro 4395
intro 4396
intro 4397
intro 4398
gen 4399
gen 4400
gen 4401
gen 4402
gen 4403
mp 1272 4295 4404
intro 4405
imp 1045 302
all 4407
imp 1256 4408
all 4409
imp 1017 302
all 4411
ind 1256
imp 3424 1018
spec 1020 5 1943
spec 4414 1 4415
mp 1017 4416 1943
subst 2963 1 51 4417 3066
spec 92 51 1943
subst 302 51 1 4418 4419
intro 4420
gen 4421
mp 4412 4413 4422
imp 1205 1318
imp 4424 89
imp 4425 89
imp 232 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
* 1 127
= 5 4435
imp 4436 89
imp 4434 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 3377 4442
imp 850 1137
all 4444
all 4445
imp 4446 1034
imp 4447 89
imp 4448 89
imp 232 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
= 5 3466
imp 4458 89
imp 1491 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4457 4464
all 4465
spec 1090 17 1943
spec 4466 5 4467
spec 4443 1 4468
mp 1045 4469 1943
mp 1081 1943 1943
intro 4471
intro 4472
mp 1083 1943 4473
intro 4474
dne 4475
subst 2708 5 1080 4476 2780
spec 309 1 1943
spec 308 112 4478
imp 4434 302
spec 4480 1 1943
mp 1079 1943 1943
intro 4482
intro 4483
mp 1083 1943 4484
intro 4485
dne 4486
mp 1079 4481 4487
mp 302 4479 4488
mp 417 4489 1943
subst 302 1080 5 4477 4490
mp 298 1943 4491
intro 4492
gen 4493
mp 1086 4470 4494
intro 4495
dne 4496
intro 4497
gen 4498
intro 4499
gen 4500
mp 4410 4423 4501
intro 4502
gen 4503
mp 1259 4406 4504
intro 4505
imp 1736 89
all 4507
spec 1975 1 1976
* 127 1
= 4510 112
imp 4511 89
all 4512
imp 4513 89
* 252 1
= 4515 5
imp 4516 89
all 4517
imp 4518 89
* 569 112
s 4520
+ 4521 1
= 4522 2023
imp 4523 89
all 4524
imp 4525 89
+ 2028 4520
= 17 4527
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
imp 4526 4532
imp 4533 89
imp 4534 89
imp 2077 4535
imp 4536 89
imp 4537 89
imp 232 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
* 576 127
s 4547
+ 4548 1
= 4549 2113
imp 4550 89
all 4551
imp 4552 89
+ 2118 4547
= 17 4554
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
imp 4553 4559
imp 4560 89
imp 4561 89
imp 2366 4562
imp 4563 89
imp 4564 89
imp 232 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
* 127 5
= 4574 1
imp 2853 4575
imp 4573 4576
imp 3797 2510
imp 4578 89
imp 4579 89
imp 232 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4588 104
imp 3821 4589
all 4590
imp 1915 104
imp 2423 4592
all 4593
all 4594
spec 1120 569 1943
spec 4595 127 4596
spec 4591 311 4597
spec 4577 17 4598
imp 568 1680
all 4600
all 4601
= 4549 2999
imp 4603 89
all 4604
imp 4605 89
+ 3004 4547
= 17 4607
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
imp 4606 4612
imp 4613 89
imp 4614 89
imp 4602 4615
imp 4616 89
imp 4617 89
imp 232 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
+ 1563 576
= 169 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 1680
all 4632
all 4633
* 576 112
s 4635
+ 4636 1
+ 780 252
s 4638
* 4639 5
s 4640
= 4637 4641
imp 4642 89
all 4643
imp 4644 89
* 1 4641
+ 4646 4635
= 17 4647
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
imp 4645 4652
imp 4653 89
imp 4654 89
imp 4634 4655
imp 4656 89
imp 4657 89
imp 232 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 1694 4666
+ 1664 569
= 169 4668
imp 4669 89
all 4670
imp 4671 89
imp 4672 1793
all 4673
all 4674
* 747 112
s 4676
+ 4677 1
+ 1286 127
s 4679
* 4680 5
s 4681
= 4678 4682
imp 4683 89
all 4684
imp 4685 89
* 1 4682
+ 4687 4676
= 17 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 4686 4693
imp 4694 89
imp 4695 89
imp 4675 4696
imp 4697 89
imp 4698 89
imp 232 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 2231 4707
all 4708
= 1699 2113
imp 4710 89
all 4711
imp 4712 89
+ 2118 569
= 17 4714
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 4713 4719
imp 4720 89
imp 4721 89
imp 3627 4722
imp 4723 89
imp 4724 89
imp 232 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
+ 1777 569
= 169 4734
imp 4735 89
all 4736
imp 4737 89
imp 4738 1901
all 4739
all 4740
+ 1563 127
s 4742
* 4743 5
s 4744
= 1162 4745
imp 4746 89
all 4747
imp 4748 89
* 1 4745
+ 4750 1160
= 17 4751
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
imp 4749 4756
imp 4757 89
imp 4758 89
imp 4741 4759
imp 4760 89
imp 4761 89
imp 232 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 2313 4770
all 4771
all 4772
imp 3835 4773
imp 1156 2264
all 4775
all 4776
imp 4777 1180
imp 4778 89
imp 4779 89
imp 232 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 2654 4788
all 4789
all 4790
imp 2231 4791
all 4792
spec 1197 569 1943
spec 4793 252 4794
spec 4774 112 4795
mp 4733 4796 1943
spec 4709 5 4797
spec 4667 1 4798
mp 1736 4799 1943
subst 4626 532 127 1943 4800
mp 4546 4599 4801
mp 2361 4802 1943
= 311 311
= 4510 4574
imp 4805 89
spec 4806 1 1943
refl 311
law 4808
mp 4804 4807 4809
intro 4810
subst 4519 311 17 4803 4811
mp 4514 1943 4812
intro 4813
gen 4814
mp 4508 4509 4815
intro 4816
dne 4817
mp 315 1943 4818
intro 4819
gen 4820
mp 131 1943 4821
intro 4822
dne 4823
intro 4824
intro 4825
intro 4826
gen 4827
gen 4828
gen 4829
gen 4830
gen 4831
mp 1254 4506 4832
intro 4833
+ 747 846
= 169 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 1137
all 4840
all 4841
+ 569 618
s 4843
* 4844 5
s 4845
= 1162 4846
imp 4847 89
all 4848
imp 4849 89
* 1 4846
+ 4851 1160
= 17 4852
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
imp 4850 4857
imp 4858 89
imp 4859 89
imp 4842 4860
imp 4861 89
imp 4862 89
imp 232 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4457 4871
all 4872
imp 1193 4873
all 4874
+ 576 0
= 169 4876
imp 4877 89
all 4878
imp 4879 89
imp 4880 924
all 4881
all 4882
* 127 112
s 4884
+ 4885 1
+ 252 0
s 4887
* 4888 5
s 4889
= 4886 4890
imp 4891 89
all 4892
imp 4893 89
* 1 4890
+ 4895 4884
= 17 4896
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
imp 4894 4901
imp 4902 89
imp 4903 89
imp 4883 4904
imp 4905 89
imp 4906 89
imp 232 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 3450 4915
all 4916
ind 1193
+ 747 0
= 169 4919
imp 4920 89
all 4921
imp 4922 89
imp 4923 1137
all 4924
all 4925
+ 569 0
s 4927
* 4928 5
s 4929
= 722 4930
imp 4931 89
all 4932
imp 4933 89
* 1 4930
+ 4935 112
= 17 4936
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
imp 4934 4941
imp 4942 89
imp 4943 89
imp 4926 4944
imp 4945 89
imp 4946 89
imp 232 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
= 1 69
= 70 17
spec 3434 1 3435
mp 3450 4958 1943
subst 2963 1 51 4959 3066
spec 53 5 1943
subst 4957 51 1 4960 4961
refl 59
law 4963
subst 4956 59 5 4962 4964
imp 568 1137
all 4966
all 4967
= 1334 2999
imp 4969 89
all 4970
imp 4971 89
+ 3004 252
= 17 4973
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 4972 4978
imp 4979 89
imp 4980 89
imp 4968 4981
imp 4982 89
imp 4983 89
imp 232 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
+ 17 0
+ 112 0
= 1 4994
add0 17
law 4996
refl 4993
law 4998
subst 4995 4993 17 4997 4999
subst 4992 17 4993 5000 1943
subst 4955 5 59 4965 5001
intro 5002
gen 5003
mp 4917 4918 5004
imp 3319 1302
all 5006
all 5007
imp 5008 3366
imp 5009 89
imp 5010 89
imp 232 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 1593 3510
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 5019 5024
spec 3540 5 3541
spec 5025 1 5026
mp 4457 5027 1943
+ 780 2021
= 169 5029
imp 5030 89
all 5031
imp 5032 89
imp 5033 1302
all 5034
all 5035
* 569 127
s 5037
+ 5038 1
+ 576 620
s 5040
* 5041 5
s 5042
= 5039 5043
imp 5044 89
all 5045
imp 5046 89
* 1 5043
+ 5048 5037
= 17 5049
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
imp 5047 5054
imp 5055 89
imp 5056 89
imp 5036 5057
imp 5058 89
imp 5059 89
imp 232 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
+ 1286 2111
= 169 5069
imp 5070 89
all 5071
imp 5072 89
imp 5073 1579
all 5074
all 5075
s 4835
* 5077 5
s 5078
= 722 5079
imp 5080 89
all 5081
imp 5082 89
* 1 5079
+ 5084 112
= 17 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 5083 5090
imp 5091 89
imp 5092 89
imp 5076 5093
imp 5094 89
imp 5095 89
imp 232 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
* 311 252
* 4574 569
= 5106 1
* 112 3466
* 127 975
= 5109 4510
subst 2708 5 3466 1943 2780
refl 5108
law 5112
subst 5110 3466 5 5111 5113
* 1 854
= 1 5109
= 5109 1
* 1080 252
* 939 1
* 5 4510
= 5119 5120
spec 86 1 1943
spec 85 112 5122
spec 5121 252 5123
= 5106 3508
= 4510 4435
spec 66 112 1943
spec 5126 1 5127
refl 5105
law 5129
subst 5125 311 1080 5128 5130
= 1 5106
* 4574 1
* 127 59
= 5133 5134
* 252 5
* 5136 1
* 252 59
= 5137 5138
all 5139
spec 86 112 1943
spec 5140 1 5141
spec 5135 252 5142
subst 5132 5105 5108 5143 5130
subst 5117 5105 5118 5131 5144
subst 5117 5118 5115 5124 5145
subst 5116 5108 5115 5146 5113
subst 5107 5118 5115 5124 5131
subst 5107 5115 5108 5147 5148
subst 5107 5108 148 5114 5149
imp 568 1579
all 5151
all 5152
* 4547 780
s 5154
+ 5155 1
= 5156 2999
imp 5157 89
all 5158
imp 5159 89
+ 3004 5154
= 17 5161
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
imp 5160 5166
imp 5167 89
imp 5168 89
imp 5153 5169
imp 5170 89
imp 5171 89
imp 232 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
s 133
+ 127 168
+ 252 112
s 5183
= 5184 1
+ 17 127
+ 51 5186
+ 252 356
= 1 5188
= 5188 1
+ 51 17
+ 127 5191
+ 51 112
+ 252 5193
= 5194 1
+ 51 133
+ 51 5183
= 5197 289
+ 1 252
= 1277 5199
spec 15 127 1943
spec 5200 17 5201
refl 5196
law 5203
subst 5198 133 5186 5202 5204
+ 252 289
+ 51 1277
= 5206 5207
+ 569 8
+ 5 1553
= 5209 5210
all 5211
spec 34 127 1943
spec 5212 51 5213
spec 5208 17 5214
subst 5195 5196 5187 5205 5215
= 5188 1277
= 356 1
+ 17 51
+ 1 112
= 113 5220
spec 15 17 1943
spec 5221 51 5222
+ 112 51
= 1 5224
= 5224 1
s 4993
s 4994
= 5228 193
refl 5227
law 5230
subst 5229 4993 17 4997 5231
addS 17 0
law 5233
subst 5226 5227 168 5232 5234
refl 5219
law 5236
subst 5225 5219 168 5235 5237
subst 5218 5219 5191 5223 5238
refl 5182
law 5240
subst 5217 168 5191 5239 5241
subst 5190 5192 5187 5216 5242
subst 5189 5182 5187 5243 5241
+ 5186 51
+ 112 252
+ 5246 51
= 5247 1
+ 51 127
+ 17 5249
+ 112 289
+ 51 113
= 5251 5252
+ 127 8
+ 5 128
= 5254 5255
all 5256
spec 34 17 1943
spec 5257 51 5258
spec 5253 127 5259
+ 127 51
+ 17 5261
+ 252 51
+ 112 5263
= 5264 113
spec 5200 51 5201
refl 5262
law 5267
subst 5265 5261 5249 5266 5268
+ 5246 1
+ 112 1277
= 5270 5271
+ 127 5
+ 5273 1
= 5274 5254
all 5275
spec 23 17 1943
spec 5276 127 5277
spec 5272 51 5278
subst 5248 5262 5250 5269 5279
subst 5248 5250 5187 5260 5280
s 5186
= 1 5247
+ 5186 0
s 5284
+ 5246 0
s 5286
= 5287 193
add0 5186
law 5289
refl 5285
law 5291
subst 5288 5284 5186 5290 5292
addS 5186 0
law 5294
subst 5248 5285 5282 5293 5295
refl 5245
law 5297
subst 5283 5245 5282 5296 5298
= 5184 193
refl 5181
law 5301
subst 5300 133 5186 5202 5302
subst 5185 5282 5245 5299 5303
subst 5185 5245 5187 5281 5304
subst 5185 5187 5182 5244 5305
+ 780 576
= 169 5307
imp 5308 89
all 5309
imp 5310 89
imp 5311 1302
all 5312
all 5313
+ 576 252
s 5315
* 5316 5
s 5317
= 4522 5318
imp 5319 89
all 5320
imp 5321 89
* 1 5318
+ 5323 4520
= 17 5324
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
imp 5322 5329
imp 5330 89
imp 5331 89
imp 5314 5332
imp 5333 89
imp 5334 89
imp 232 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
+ 1286 747
= 169 5344
imp 5345 89
all 5346
imp 5347 89
imp 5348 1579
all 5349
all 5350
s 1152
* 5352 5
s 5353
= 722 5354
imp 5355 89
all 5356
imp 5357 89
* 1 5354
+ 5359 112
= 17 5360
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 5358 5365
imp 5366 89
imp 5367 89
imp 5351 5368
imp 5369 89
imp 5370 89
imp 232 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
s 5344
= 169 5380
imp 5381 89
all 5382
imp 5383 89
imp 5384 1579
all 5385
all 5386
s 5352
* 5388 5
s 5389
= 4203 5390
imp 5391 89
all 5392
imp 5393 89
* 1 5390
+ 5395 4201
= 17 5396
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 5394 5401
imp 5402 89
imp 5403 89
imp 5387 5404
imp 5405 89
imp 5406 89
imp 232 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5379 5415
spec 4260 133 4261
spec 5416 311 5417
= 4637 5354
imp 5419 89
all 5420
imp 5421 89
+ 5359 4635
= 17 5423
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
imp 5422 5428
imp 5429 89
imp 5430 89
imp 5351 5431
imp 5432 89
imp 5433 89
imp 232 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 1593 5442
spec 5443 1 1943
mp 1491 5444 1943
mp 5343 5418 5445
subst 5180 5181 5182 5306 5446
subst 5104 5105 148 5150 5447
intro 5448
mp 4458 1943 1943
intro 5450
intro 5451
mp 4460 1943 5452
intro 5453
dne 5454
mp 4458 5449 5455
intro 5456
mp 1491 1943 1943
intro 5458
intro 5459
mp 4460 1943 5460
intro 5461
dne 5462
mp 1491 5457 5463
intro 5464
mp 4461 5465 1943
mp 5068 1943 5466
intro 5467
gen 5468
mp 4463 5028 5469
intro 5470
dne 5471
intro 5472
gen 5473
intro 5474
gen 5475
mp 4875 5005 5476
intro 5477
gen 5478
gen 5479
gen 5480
mp 1198 4834 5481
intro 5482
imp 3353 3339
imp 5484 89
imp 5485 89
imp 232 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 3377 104
imp 5494 5495
all 5496
all 5497
imp 1119 5498
all 5499
imp 3413 3399
imp 5501 89
imp 5502 89
imp 232 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 3424 104
imp 5511 5512
all 5513
all 5514
ind 1119
spec 3451 5 3452
mp 5511 5517 1943
subst 3430 51 1 3455 5518
intro 5519
intro 5520
gen 5521
gen 5522
mp 5515 5516 5523
= 17 4435
imp 5525 89
imp 4434 5526
imp 5527 89
imp 5528 89
all 5529
imp 3565 3496
imp 5531 89
imp 5532 89
imp 232 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 3558 4459
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5541 5546
imp 850 1302
all 5548
all 5549
imp 5550 1034
imp 5551 89
imp 5552 89
imp 232 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 1049 1579
all 5562
all 5563
imp 5564 1068
imp 5565 89
imp 5566 89
imp 232 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
imp 5575 3510
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5561 5580
all 5581
spec 1090 112 1943
spec 5582 17 5583
spec 5547 5 5584
mp 5494 5585 1943
= 112 17
* 17 569
= 5588 1
subst 3851 17 3466 3864 3853
= 5588 3508
imp 3547 3171
imp 5592 89
imp 5593 89
imp 232 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 3627 3781
imp 5603 89
imp 5604 89
imp 232 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 3638 3430
imp 5613 5614
imp 3835 104
imp 4351 5616
all 5617
spec 5618 5 1943
spec 5615 1 5619
= 112 253
imp 5621 89
imp 5602 5622
mp 5602 1943 1943
intro 5624
intro 5625
mp 5623 1943 5626
intro 5627
dne 5628
mp 5602 5620 5629
mp 3558 5630 3872
refl 253
law 5632
subst 5591 5 1 5631 5633
subst 5589 3466 17 5590 5634
mp 5621 1943 1943
intro 5636
intro 5637
mp 5623 1943 5638
intro 5639
dne 5640
subst 3685 253 17 5635 5641
mp 5587 1943 5642
intro 5643
gen 5644
mp 3562 3647 5645
intro 5646
dne 5647
mp 37 1943 5648
intro 5649
gen 5650
mp 5530 5586 5651
intro 5652
dne 5653
intro 5654
intro 5655
gen 5656
gen 5657
intro 5658
gen 5659
mp 5500 5524 5660
gen 5661
mp 1121 5483 5662
intro 5663
imp 5530 89
= 112 3466
imp 5666 89
imp 3558 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
* 620 17
s 5673
= 7 5674
imp 5675 89
all 5676
imp 5677 89
* 1 5674
+ 5679 5
= 112 5680
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
imp 5678 5685
imp 5686 89
imp 5687 89
all 5688
= 252 244
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
imp 242 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
all 5699
spec 393 5 1943
spec 5700 1 5701
spec 391 112 5702
= 127 3508
imp 5704 89
imp 3638 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
spec 5708 1 1943
= 127 225
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
imp 223 5716
imp 5717 89
= 569 244
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
imp 242 5723
imp 5724 89
= 569 1129
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
imp 1128 5730
imp 5731 89
imp 5725 5732
imp 1202 5733
all 5734
all 5735
= 169 1207
imp 5737 89
all 5738
imp 5739 89
+ 1212 17
= 127 5741
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 5740 5746
imp 5747 89
imp 5748 89
imp 5736 5749
imp 5750 89
imp 5751 89
imp 5718 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
spec 3556 17 1943
* 51 17
s 5759
= 217 5760
imp 5761 89
all 5762
imp 5763 89
* 1 5760
+ 5765 51
= 112 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5764 5771
imp 5772 89
* 256 127
s 5774
= 911 5775
imp 5776 89
all 5777
imp 5778 89
* 1 5775
+ 5780 909
= 252 5781
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
imp 5779 5786
imp 5787 89
imp 804 5788
imp 1049 5789
all 5790
all 5791
imp 5792 5688
imp 5793 89
imp 5794 89
imp 5773 5795
imp 5796 89
spec 5755 5 1943
mp 5773 1943 1943
= 722 2111
imp 5800 89
all 5801
imp 5802 89
= 7 441
imp 5804 89
all 5805
imp 5806 89
* 1 441
+ 5808 5
= 569 5809
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
imp 5807 5814
imp 5815 89
s 356
* 5817 252
s 5818
= 1124 5819
imp 5820 89
all 5821
imp 5822 89
* 1 5819
+ 5824 1122
= 569 5825
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
imp 5823 5830
imp 5831 89
imp 5816 5832
imp 5803 5833
* 256 569
s 5835
= 1289 5836
imp 5837 89
all 5838
imp 5839 89
* 1 5836
+ 5841 1287
= 576 5842
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
imp 5840 5847
imp 5848 89
imp 585 5849
imp 3593 5850
all 5851
spec 5852 5 1943
spec 5834 1 5853
= 1652 2021
imp 5855 89
all 5856
imp 5857 89
= 722 747
imp 5859 89
all 5860
imp 5861 89
= 722 5
imp 5863 89
all 5864
imp 5865 89
imp 3733 5866
imp 5862 5867
= 619 17
imp 5869 89
all 5870
imp 5871 89
imp 108 1363
imp 5872 5873
all 5874
spec 125 6 1943
spec 5875 569 5876
spec 5868 846 5877
mp 1049 5878 1943
spec 102 569 1943
mp 5858 5879 5880
mp 3319 5854 5881
mp 804 5882 1943
intro 5883
intro 5884
gen 5885
gen 5886
mp 5792 1943 5887
mp 5687 5888 1943
intro 5889
mp 5794 5799 5890
intro 5891
mp 5797 5798 5892
intro 5893
mp 5757 5758 5894
intro 5895
mp 3558 1943 5896
* 3323 17
s 5898
= 977 5899
imp 5900 89
all 5901
imp 5902 89
* 1 5899
+ 5904 975
= 112 5905
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
imp 5903 5910
imp 5911 89
= 619 5899
imp 5913 89
all 5914
imp 5915 89
+ 5904 127
= 112 5917
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
imp 5916 5922
imp 5923 89
* 3480 112
s 5925
= 1334 5926
imp 5927 89
all 5928
imp 5929 89
* 1 5926
+ 5931 252
= 127 5932
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
imp 5930 5937
imp 5938 89
= 7 5926
imp 5940 89
all 5941
imp 5942 89
+ 5931 5
= 127 5944
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
imp 5943 5949
imp 5950 89
imp 5951 3685
imp 5939 5952
* 3597 127
s 5954
= 169 5955
imp 5956 89
all 5957
imp 5958 89
* 1 5955
+ 5960 17
= 252 5961
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
imp 5959 5966
imp 5967 89
= 7 5955
imp 5969 89
all 5970
imp 5971 89
+ 5960 5
= 252 5973
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
imp 5972 5978
imp 5979 89
imp 5980 104
imp 5968 5981
all 5982
= 169 441
imp 5984 89
all 5985
imp 5986 89
+ 5808 17
= 569 5988
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
imp 5987 5993
imp 5994 89
imp 5816 104
imp 5995 5996
all 5997
all 5998
= 576 519
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
imp 517 6004
imp 6005 89
= 576 674
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
imp 673 6011
imp 6012 89
imp 6013 104
imp 6006 6014
all 6015
all 6016
all 6017
spec 687 17 1943
spec 6018 5 6019
spec 5999 618 6020
spec 5983 112 6021
spec 5953 3466 6022
mp 5924 6023 1943
= 1334 620
imp 6025 89
all 6026
imp 6027 89
= 1699 846
imp 6029 89
all 6030
imp 6031 89
* 846 112
s 6033
= 7 6034
imp 6035 89
all 6036
imp 6037 89
* 1 6034
+ 6039 5
= 127 6040
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
imp 6038 6045
imp 6046 89
= 817 5926
imp 6048 89
all 6049
imp 6050 89
+ 5931 815
= 127 6052
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
imp 6051 6057
imp 6058 89
imp 6047 6059
imp 6032 6060
imp 3319 5789
all 6062
spec 6063 127 1943
spec 6061 1 6064
spec 92 618 1943
mp 6028 6065 6066
mp 5687 6067 1943
mp 5912 6024 6068
mp 5666 5897 6069
intro 6070
mp 5669 5711 6071
intro 6072
mp 5710 1943 6073
intro 6074
gen 6075
mp 5689 5703 6076
intro 6077
dne 6078
intro 6079
mp 1033 1943 1943
intro 6081
intro 6082
mp 1035 1943 6083
intro 6084
dne 6085
mp 1033 6080 6086
intro 6087
mp 853 1943 1943
intro 6089
intro 6090
mp 1035 1943 6091
intro 6092
dne 6093
mp 853 6088 6094
intro 6095
mp 1036 1943 1943
intro 6097
intro 6098
mp 1038 1943 6099
intro 6100
dne 6101
mp 1036 6096 6102
intro 6103
mp 232 1943 1943
intro 6105
intro 6106
mp 1038 1943 6107
intro 6108
dne 6109
mp 232 6104 6110
intro 6111
mp 1039 6112 1943
mp 5672 1943 6113
intro 6114
gen 6115
mp 1041 1943 6116
intro 6117
dne 6118
mp 5665 1943 6119
intro 6120
gen 6121
mp 1044 1943 6122
intro 6123
dne 6124
intro 6125
gen 6126
gen 6127
gen 6128
mp 1091 5664 6129
intro 6130
= 5 51
= 17 51
= 619 5760
imp 6134 89
all 6135
imp 6136 89
+ 5765 127
= 112 6138
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
imp 6137 6143
imp 6144 89
= 7 5760
imp 6146 89
all 6147
imp 6148 89
+ 5765 5
= 112 6150
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
imp 6149 6155
imp 6156 89
= 112 1
imp 6157 6158
imp 6145 6159
* 51 112
s 6161
= 169 6162
imp 6163 89
all 6164
imp 6165 89
* 1 6162
+ 6167 17
= 127 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 6166 6173
imp 6174 89
= 7 6162
imp 6176 89
all 6177
imp 6178 89
+ 6167 5
= 127 6180
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 6179 6185
imp 6186 89
imp 6187 104
imp 6175 6188
all 6189
= 569 519
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
imp 517 6195
imp 6196 89
= 569 674
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
imp 673 6202
imp 6203 89
imp 6204 104
imp 6197 6205
all 6206
all 6207
all 6208
spec 687 5 1943
spec 6209 1 6210
spec 685 0 6211
spec 6190 17 6212
spec 6160 51 6213
mp 1005 6214 1943
mp 232 6215 1943
intro 6216
mp 1005 1943 1943
intro 6218
intro 6219
mp 1007 1943 6220
intro 6221
dne 6222
mp 1005 6217 6223
intro 6224
mp 993 1943 1943
intro 6226
intro 6227
mp 1007 1943 6228
intro 6229
dne 6230
mp 993 6225 6231
intro 6232
mp 1008 1943 1943
intro 6234
intro 6235
mp 1010 1943 6236
intro 6237
dne 6238
mp 1008 6233 6239
intro 6240
mp 1010 1943 6107
intro 6242
dne 6243
mp 232 6241 6244
intro 6245
mp 1011 6246 1943
mp 6133 1943 6247
intro 6248
gen 6249
mp 1013 1943 6250
intro 6251
dne 6252
mp 6132 1943 6253
intro 6254
gen 6255
mp 1016 1943 6256
intro 6257
dne 6258
intro 6259
gen 6260
gen 6261
mp 1021 6131 6262
intro 6263
+ 148 1
= 6265 17
imp 6266 89
all 6267
imp 6268 89
= 113 148
imp 6270 89
all 6271
imp 6272 89
= 128 146
imp 6274 89
all 6275
imp 6276 89
= 147 5
imp 6278 89
all 6279
imp 6280 89
imp 6281 692
imp 6277 6282
= 1277 17
imp 6284 89
all 6285
imp 6286 89
imp 108 3671
imp 6287 6288
all 6289
spec 125 17 1943
spec 6290 70 6291
spec 6283 5 6292
= 128 4574
imp 6294 89
all 6295
imp 6296 89
imp 302 6297
spec 332 17 1943
spec 6298 1 6299
spec 2676 1 2677
mp 97 6301 2782
subst 191 0 1 1943 2682
mp 191 1943 6303
intro 6304
mp 2674 6302 6305
mp 302 6300 6306
mp 6273 6293 6307
= 148 1
imp 6309 6281
spec 110 70 1943
spec 6310 5 6311
mp 967 6312 1943
mp 6269 6308 6313
intro 6314
* 17 0
mul0 17
law 6317
= 148 311
refl 70
law 6320
subst 6319 1 0 1943 6321
subst 6309 6316 0 6318 6322
= 1 148
subst 6324 70 5 1943 6321
subst 3430 70 0 6323 6325
mp 907 1943 6326
intro 6327
mp 192 6315 6328
mp 117 1943 6329
intro 6330
gen 6331
mp 969 1943 6332
intro 6333
dne 6334
intro 6335
intro 6336
gen 6337
gen 6338
mp 974 6264 6339
intro 6340
mp 957 1943 1943
intro 6342
intro 6343
mp 959 1943 6344
intro 6345
dne 6346
mp 954 1943 1943
intro 6348
intro 6349
mp 956 6347 6350
intro 6351
dne 6352
mp 901 6353 1943
mp 298 6354 1943
intro 6355
intro 6356
intro 6357
gen 6358
gen 6359
gen 6360
mp 966 6341 6361
intro 6362
imp 204 89
spec 616 1 1943
spec 615 5 6365
mp 6364 6366 1943
mp 186 1943 6367
intro 6368
dne 6369
intro 6370
gen 6371
gen 6372
mp 897 6363 6373
intro 6374
imp 1045 89
all 6376
imp 6377 89
imp 891 6378
all 6379
imp 1017 89
all 6381
imp 6382 89
ind 891
spec 6381 51 1943
spec 287 1 1943
mp 287 6385 6386
intro 6387
mp 6383 6384 6388
imp 3377 89
all 6390
imp 6391 89
* 1 17
spec 6390 6393 1943
* 112 569
s 6395
+ 6396 1
= 6397 3325
imp 6398 89
all 6399
imp 6400 89
+ 3330 6395
= 17 6402
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
imp 6401 6407
imp 6408 89
imp 6409 89
imp 3353 6410
imp 6411 89
imp 6412 89
imp 232 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
imp 1079 6421
* 112 576
s 6423
+ 6424 1
= 6425 859
imp 6426 89
all 6427
imp 6428 89
+ 864 6423
= 17 6430
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
imp 6429 6435
imp 6436 89
imp 6437 89
imp 4446 6438
imp 6439 89
imp 6440 89
imp 232 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 1151 6449
all 6450
spec 887 17 1943
spec 6451 5 6452
spec 6422 1 6453
mp 845 6454 1943
mp 884 6394 6455
intro 6456
mp 6392 1943 6457
intro 6458
gen 6459
mp 890 1943 6460
intro 6461
dne 6462
intro 6463
gen 6464
mp 6380 6389 6465
gen 6466
mp 893 6375 6467
intro 6468
* 127 569
s 6470
+ 6471 1
= 6472 3325
imp 6473 89
all 6474
imp 6475 89
+ 3330 6470
= 17 6477
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 6476 6482
imp 6483 89
imp 6484 89
imp 3353 6485
imp 6486 89
imp 6487 89
imp 232 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
* 252 576
s 6497
+ 6498 1
= 6499 3482
imp 6500 89
all 6501
imp 6502 89
+ 3487 6497
= 17 6504
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 6503 6509
imp 6510 89
imp 6511 89
imp 3565 6512
imp 6513 89
imp 6514 89
imp 232 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
= 7 438
imp 6524 89
all 6525
imp 6526 89
* 1 438
+ 6528 5
= 569 6529
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
imp 6527 6534
imp 6535 89
imp 6536 251
imp 3476 6537
all 6538
all 6539
imp 6540 89
imp 6511 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
all 6547
imp 585 251
imp 3593 6549
all 6550
all 6551
imp 6552 89
imp 3612 6553
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
* 17 127
= 780 749
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
imp 746 6567
imp 6568 89
imp 6569 251
imp 740 6570
all 6571
all 6572
imp 6573 89
imp 736 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
all 6582
all 6583
spec 772 5 1943
spec 6584 1 6585
spec 770 356 6586
spec 6561 6562 6587
* 569 747
s 6589
+ 6590 1
= 6591 3599
imp 6592 89
all 6593
imp 6594 89
+ 3604 6589
= 17 6596
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
imp 6595 6601
imp 6602 89
imp 6603 89
imp 3596 6604
imp 6605 89
imp 6606 89
imp 232 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
imp 4113 1579
all 6616
all 6617
* 576 780
s 6619
+ 6620 1
= 6621 4119
imp 6622 89
all 6623
imp 6624 89
+ 4124 6619
= 17 6626
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
imp 6625 6631
imp 6632 89
imp 6633 89
imp 6618 6634
imp 6635 89
imp 6636 89
imp 232 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
= 112 225
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
imp 223 6650
imp 6651 89
= 252 1294
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
imp 1293 6657
imp 6658 89
imp 5696 6659
imp 3593 6660
all 6661
all 6662
= 112 6596
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
imp 6595 6668
imp 6669 89
imp 6670 89
imp 6663 6671
imp 6672 89
imp 6673 89
imp 6652 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
spec 6643 5 1943
spec 6677 1 1943
= 217 6162
imp 6682 89
all 6683
imp 6684 89
+ 6167 51
= 127 6686
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
imp 6685 6691
imp 6692 89
= 289 846
imp 6694 89
all 6695
imp 6696 89
= 289 2021
imp 6698 89
all 6699
imp 6700 89
* 51 127
s 6702
= 7 6703
imp 6704 89
all 6705
imp 6706 89
* 1 6703
+ 6708 5
= 252 6709
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
imp 6707 6714
imp 6715 89
imp 6716 6157
imp 6701 6717
spec 6539 0 1943
spec 6718 51 6719
spec 293 252 1943
mp 6697 6720 6721
mp 6693 6722 1943
mp 232 1943 6723
= 5 576
imp 6725 89
* 256 252
s 6727
= 1124 6728
imp 6729 89
all 6730
imp 6731 89
* 1 6728
+ 6733 1122
= 569 6734
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
imp 6732 6739
imp 6740 89
+ 256 1
= 6742 2111
imp 6743 89
all 6744
imp 6745 89
+ 5817 1
= 6747 2195
imp 6748 89
all 6749
imp 6750 89
* 5817 569
s 6752
= 7 6753
imp 6754 89
all 6755
imp 6756 89
* 1 6753
+ 6758 5
= 576 6759
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
imp 6757 6764
imp 6765 89
* 5817 127
s 6767
= 7 6768
imp 6769 89
all 6770
imp 6771 89
* 1 6768
+ 6773 5
= 252 6774
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
imp 6772 6779
imp 6780 89
imp 6766 6781
imp 6751 6782
* 1 747
imp 756 6536
imp 4113 6785
all 6786
spec 6787 6 1943
spec 6783 6784 6788
= 6747 6
imp 6790 89
all 6791
imp 6792 89
imp 5866 6793
spec 175 6 1943
spec 6794 576 6795
mp 1202 6796 1943
mp 6746 6789 6797
= 722 780
imp 6799 89
all 6800
imp 6801 89
* 356 569
s 6803
= 7 6804
imp 6805 89
all 6806
imp 6807 89
* 1 6804
+ 6809 5
= 576 6810
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
imp 6808 6815
imp 6816 89
= 1289 6753
imp 6818 89
all 6819
imp 6820 89
+ 6758 1287
= 576 6822
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 6821 6827
imp 6828 89
imp 6817 6829
imp 6802 6830
* 256 576
s 6832
= 1566 6833
imp 6834 89
all 6835
imp 6836 89
* 1 6833
+ 6838 1564
= 747 6839
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 6837 6844
imp 6845 89
imp 756 6846
imp 2107 6847
all 6848
spec 6849 5 1943
spec 6831 1 6850
mp 1202 6851 1943
all 6787
imp 4158 790
all 6854
all 6855
= 722 2195
imp 6857 89
all 6858
imp 6859 89
imp 681 6817
imp 6860 6861
imp 6856 6862
s 1664
= 169 6864
imp 6865 89
all 6866
imp 6867 89
* 168 780
s 6869
= 7 6870
imp 6871 89
all 6872
imp 6873 89
* 1 6870
+ 6875 5
= 1286 6876
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
imp 6874 6881
imp 6882 89
imp 6883 756
imp 6868 6884
all 6885
all 6886
imp 6536 756
imp 4113 6888
imp 6887 6889
all 6890
* 168 1286
s 6892
= 7 6893
imp 6894 89
all 6895
imp 6896 89
* 1 6893
+ 6898 5
= 1563 6899
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
imp 6897 6904
imp 6905 89
imp 6906 789
imp 568 6907
all 6908
all 6909
imp 585 789
imp 797 6911
imp 6910 6912
all 6913
all 6914
* 168 1563
s 6916
= 7 6917
imp 6918 89
all 6919
imp 6920 89
* 1 6917
+ 6922 5
= 1664 6923
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
imp 6921 6928
imp 6929 89
= 1286 578
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
imp 575 6935
imp 6936 89
imp 6930 6937
imp 568 6938
all 6939
all 6940
= 747 700
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
imp 698 6946
imp 6947 89
imp 6948 6883
imp 797 6949
imp 6941 6950
all 6951
all 6952
all 6953
* 168 1664
s 6955
= 7 6956
imp 6957 89
all 6958
imp 6959 89
* 1 6956
+ 6961 5
= 1777 6962
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
imp 6960 6967
imp 6968 89
imp 6969 585
imp 568 6970
all 6971
all 6972
imp 804 6906
imp 797 6974
imp 6973 6975
all 6976
all 6977
all 6978
all 6979
= 1885 782
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
imp 779 6985
imp 6986 89
imp 6987 585
imp 568 6988
all 6989
all 6990
= 1664 578
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 575 6996
imp 6997 89
imp 804 6998
imp 797 6999
imp 6991 7000
all 7001
all 7002
all 7003
all 7004
all 7005
spec 813 252 1943
spec 7006 127 7007
spec 6980 112 7008
spec 6954 17 7009
spec 6915 2021 7010
spec 6891 5 7011
spec 6863 1 7012
mp 6853 7013 1943
mp 3476 7014 1943
mp 251 7015 1943
mp 6536 6852 7016
mp 6741 6798 7017
intro 7018
= 25 747
imp 7020 89
all 7021
imp 7022 89
imp 3430 89
imp 7024 5866
imp 121 7025
spec 210 5 1943
spec 7026 576 7027
= 722 6
imp 7029 89
all 7030
imp 7031 89
imp 7032 121
spec 325 5 1943
spec 7033 576 7034
mp 3476 7035 1943
mp 7023 7028 7036
mp 6726 7037 1943
mp 1202 7019 7038
mp 1136 1943 7039
intro 7040
* 17 1286
s 7042
+ 7043 1
s 6
* 7045 127
s 7046
= 7044 7047
imp 7048 89
all 7049
imp 7050 89
* 1 7047
+ 7052 7042
= 252 7053
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
imp 7051 7058
imp 7059 89
subst 2708 5 576 1943 2780
* 4162 127
s 7062
= 1289 7063
imp 7064 89
all 7065
imp 7066 89
* 1 7063
+ 7068 1287
= 252 7069
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
imp 7067 7074
imp 7075 89
* 2111 112
s 7077
= 7 7078
imp 7079 89
all 7080
imp 7081 89
* 1 7078
+ 7083 5
= 127 7084
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
imp 7082 7089
imp 7090 89
= 2053 7078
imp 7092 89
all 7093
imp 7094 89
+ 7083 576
= 127 7096
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
imp 7095 7101
imp 7102 89
* 2195 127
s 7104
= 2143 7105
imp 7106 89
all 7107
imp 7108 89
* 1 7105
+ 7110 747
= 252 7111
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
imp 7109 7116
imp 7117 89
= 7 7105
imp 7119 89
all 7120
imp 7121 89
+ 7110 5
= 252 7123
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
imp 7122 7128
imp 7129 89
= 576 1
imp 7130 7131
imp 7118 7132
* 4109 252
s 7134
= 169 7135
imp 7136 89
all 7137
imp 7138 89
* 1 7135
+ 7140 17
= 569 7141
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
imp 7139 7146
imp 7147 89
= 7 7135
imp 7149 89
all 7150
imp 7151 89
+ 7140 5
= 569 7153
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
imp 7152 7158
imp 7159 89
imp 7160 104
imp 7148 7161
all 7162
= 169 6804
imp 7164 89
all 7165
imp 7166 89
+ 6809 17
= 576 7168
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
imp 7167 7173
imp 7174 89
imp 6817 104
imp 7175 7176
all 7177
all 7178
= 747 519
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
imp 517 7184
imp 7185 89
= 747 674
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
imp 673 7191
imp 7192 89
imp 7193 104
imp 7186 7194
all 7195
all 7196
all 7197
spec 687 112 1943
spec 7198 17 7199
spec 7179 576 7200
spec 7163 569 7201
spec 7133 1 7202
* 2111 252
s 7204
= 2053 7205
imp 7206 89
all 7207
imp 7208 89
* 1 7205
+ 7210 576
= 569 7211
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
imp 7209 7216
imp 7217 89
= 2143 2111
imp 7219 89
all 7220
imp 7221 89
= 2196 2195
imp 7223 89
all 7224
imp 7225 89
* 2195 569
s 7227
= 7 7228
imp 7229 89
all 7230
imp 7231 89
* 1 7228
+ 7233 5
= 576 7234
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
imp 7232 7239
imp 7240 89
imp 7241 7130
imp 7226 7242
spec 6787 576 1943
spec 7243 569 7244
spec 92 2021 1943
mp 7222 7245 7246
mp 7218 7247 1943
mp 7103 7203 7248
= 169 482
imp 7250 89
all 7251
imp 7252 89
* 1 482
+ 7254 17
= 252 7255
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
imp 7253 7260
imp 7261 89
subst 7262 5 576 1943 1943
mp 7091 7249 7263
subst 7076 569 1 7264 1943
subst 7060 576 5 7061 7265
mp 1136 1943 7266
intro 7267
mp 6726 7041 7268
intro 7269
dne 7270
intro 7271
intro 7272
gen 7273
gen 7274
mp 3565 1943 7275
mp 6511 7276 1943
intro 7277
mp 6514 6724 7278
intro 7279
mp 6517 6681 7280
intro 7281
mp 6679 6680 7282
intro 7283
intro 7284
mp 6540 1943 1943
intro 7286
intro 7287
mp 6542 1943 7288
intro 7289
dne 7290
mp 6540 7285 7291
intro 7292
mp 6511 1943 1943
intro 7294
intro 7295
mp 6542 1943 7296
intro 7297
dne 7298
mp 6511 7293 7299
intro 7300
mp 6543 7301 1943
mp 6645 1943 7302
intro 7303
gen 7304
mp 6545 1943 7305
intro 7306
dne 7307
mp 6615 1943 7308
intro 7309
gen 7310
mp 6548 6588 7311
intro 7312
dne 7313
intro 7314
mp 736 1943 1943
intro 7316
intro 7317
mp 835 1943 7318
intro 7319
dne 7320
mp 736 7315 7321
intro 7322
mp 833 1943 1943
intro 7324
intro 7325
mp 835 1943 7326
intro 7327
dne 7328
mp 833 7323 7329
intro 7330
mp 836 1943 1943
intro 7332
intro 7333
mp 838 1943 7334
intro 7335
dne 7336
mp 836 7331 7337
intro 7338
mp 838 1943 6107
intro 7340
dne 7341
mp 232 7339 7342
intro 7343
mp 839 7344 1943
mp 6523 1943 7345
intro 7346
gen 7347
mp 841 1943 7348
intro 7349
dne 7350
mp 6496 1943 7351
intro 7352
gen 7353
mp 844 1943 7354
intro 7355
dne 7356
intro 7357
gen 7358
gen 7359
gen 7360
mp 888 6469 7361
intro 7362
* 356 576
s 7364
= 7 7365
imp 7366 89
all 7367
imp 7368 89
* 1 7365
+ 7370 5
= 747 7371
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
imp 7369 7376
imp 7377 89
imp 7378 89
all 7379
imp 789 89
all 7381
imp 7382 89
= 1286 244
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
imp 242 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
all 7393
spec 393 569 1943
spec 7394 252 7395
spec 7383 5 7396
= 169 7365
imp 7398 89
all 7399
imp 7400 89
+ 7370 17
= 747 7402
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
imp 7401 7407
imp 7408 89
* 618 747
s 7410
= 7 7411
imp 7412 89
all 7413
imp 7414 89
* 1 7411
+ 7416 5
= 780 7417
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
imp 7415 7422
imp 7423 89
* 618 569
s 7425
= 169 7426
imp 7427 89
all 7428
imp 7429 89
* 1 7426
+ 7431 17
= 576 7432
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
imp 7430 7437
imp 7438 89
= 7 7426
imp 7440 89
all 7441
imp 7442 89
+ 7431 5
= 576 7444
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
imp 7443 7449
imp 7450 89
imp 7451 104
imp 7439 7452
* 620 576
s 7454
= 169 7455
imp 7456 89
all 7457
imp 7458 89
* 1 7455
+ 7460 17
= 747 7461
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
imp 7459 7466
imp 7467 89
= 7 7455
imp 7469 89
all 7470
imp 7471 89
+ 7460 5
= 747 7473
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
imp 7472 7478
imp 7479 89
imp 7480 104
imp 7468 7481
all 7482
* 356 747
s 7484
= 169 7485
imp 7486 89
all 7487
imp 7488 89
* 1 7485
+ 7490 17
= 780 7491
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
imp 7489 7496
imp 7497 89
= 7 7485
imp 7499 89
all 7500
imp 7501 89
+ 7490 5
= 780 7503
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 7502 7508
imp 7509 89
imp 7510 104
imp 7498 7511
all 7512
all 7513
= 1286 519
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
imp 517 7519
imp 7520 89
= 1286 674
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
imp 673 7526
imp 7527 89
imp 7528 104
imp 7521 7529
all 7530
all 7531
all 7532
spec 687 252 1943
spec 7533 127 7534
spec 7514 17 7535
spec 7483 1 7536
spec 7453 5 7537
= 722 127
imp 7539 89
all 7540
imp 7541 89
= 619 252
imp 7543 89
all 7544
imp 7545 89
imp 7424 7451
imp 7546 7547
imp 740 6884
all 7549
spec 7550 17 1943
spec 7548 1 7551
mp 7542 7552 1943
mp 7378 7553 1943
mp 5816 7538 7554
mp 5995 7555 1943
subst 7424 1 5 7556 1943
mp 7409 1943 7557
intro 7558
gen 7559
mp 7380 7397 7560
intro 7561
dne 7562
intro 7563
intro 7564
intro 7565
gen 7566
gen 7567
gen 7568
gen 7569
gen 7570
gen 7571
gen 7572
mp 814 7363 7573
intro 7574
imp 421 341
imp 302 7576
all 7577
+ 252 17
+ 7579 1
= 7580 5
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
imp 7578 7585
imp 7586 89
imp 7587 89
imp 302 7588
imp 7589 89
imp 7590 89
all 7591
+ 569 112
+ 7593 1
= 7594 5
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
imp 344 7599
imp 7600 89
imp 7601 89
imp 302 7602
imp 7603 89
imp 7604 89
all 7605
imp 7606 89
spec 354 113 1943
spec 7607 5 7608
imp 789 251
imp 1049 7610
all 7611
all 7612
imp 7613 89
imp 1103 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 756 707
imp 740 7623
all 7624
all 7625
imp 7626 89
all 7627
imp 1333 341
imp 302 7629
all 7630
imp 789 707
imp 1049 7632
all 7633
all 7634
imp 7635 89
all 7636
imp 7637 89
imp 2946 7638
imp 7631 7639
imp 302 7640
imp 6883 707
imp 568 7642
all 7643
all 7644
imp 7645 89
all 7646
imp 7647 89
imp 2412 7648
imp 344 7649
imp 302 7650
all 7651
= 1563 578
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
imp 575 7657
imp 7658 89
imp 7659 707
imp 568 7660
all 7661
all 7662
imp 7663 89
all 7664
imp 7665 89
imp 3733 7666
imp 344 7667
imp 302 7668
all 7669
all 7670
spec 720 127 1943
spec 7671 112 7672
spec 7652 17 7673
spec 7641 1 7674
mp 302 7675 1943
mp 7578 7676 1943
= 1277 7579
imp 7678 89
all 7679
imp 7680 89
= 1553 7593
imp 7682 89
all 7683
imp 7684 89
imp 7598 2946
imp 7685 7686
= 1652 17
imp 7688 89
all 7689
imp 7690 89
imp 108 2412
imp 7691 7692
all 7693
spec 125 127 1943
spec 7694 5273 7695
spec 7687 1 7696
= 5273 5273
spec 7679 5 1943
refl 5273
law 7700
mp 7698 7699 7701
intro 7702
mp 7681 7697 7703
mp 7584 7704 1943
mp 3671 7677 7705
imp 6883 251
imp 1202 7707
all 7708
all 7709
imp 7710 89
imp 3142 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
* 620 112
s 7720
= 619 7721
imp 7722 89
all 7723
imp 7724 89
* 1 7721
+ 7726 127
= 5 7727
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
imp 7725 7732
imp 7733 89
= 127 6529
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
imp 6527 7739
imp 7740 89
= 112 6529
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
imp 6527 7746
imp 7747 89
imp 7741 7748
imp 1049 7749
all 7750
all 7751
imp 7752 89
imp 7734 7753
imp 7754 89
imp 7755 89
all 7756
imp 1333 473
imp 302 7758
all 7759
imp 1698 554
imp 302 7761
all 7762
* 846 127
s 7764
= 169 7765
imp 7766 89
all 7767
imp 7768 89
* 1 7765
+ 7770 17
= 5 7771
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
imp 7769 7776
imp 7777 89
= 252 578
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
imp 575 7783
imp 7784 89
imp 7785 592
imp 1202 7786
all 7787
all 7788
imp 7789 89
imp 7778 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 337 7795
imp 7763 7796
imp 550 7797
imp 337 425
imp 302 7799
all 7800
= 5 5988
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
imp 5987 7806
imp 7807 89
= 569 749
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
imp 746 7813
imp 7814 89
= 112 749
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
imp 746 7820
imp 7821 89
imp 7815 7822
imp 568 7823
all 7824
all 7825
imp 7826 89
imp 7808 7827
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
imp 421 7832
imp 7801 7833
imp 417 7834
all 7835
spec 608 1 1943
spec 607 5 7837
spec 7836 112 7838
spec 7798 17 7839
mp 298 7840 1943
mp 7760 7841 1943
= 7594 17
imp 7843 89
all 7844
imp 7845 89
= 113 7593
imp 7847 89
all 7848
imp 7849 89
+ 576 127
= 128 7851
imp 7852 89
all 7853
imp 7854 89
+ 7851 1
= 7856 5
imp 7857 89
all 7858
imp 7859 89
imp 7860 692
imp 7855 7861
spec 6290 7579 6291
spec 7862 5 7863
+ 17 252
= 7865 7579
spec 7848 252 1943
spec 5221 252 5222
mp 7866 7867 7868
intro 7869
mp 7850 7864 7870
mp 7846 7871 1943
mp 117 7842 7872
= 1699 2023
imp 7874 89
all 7875
imp 7876 89
+ 2028 569
= 17 7878
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
imp 7877 7883
imp 7884 89
imp 6906 251
imp 2017 7886
all 7887
all 7888
imp 7889 89
imp 7885 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
spec 7896 1 1943
imp 789 7748
imp 1049 7900
all 7901
all 7902
imp 7903 89
imp 7734 7904
imp 7905 89
spec 7714 17 1943
mp 7734 1943 1943
= 252 6810
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
imp 6808 7913
imp 7914 89
= 127 6810
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
imp 6808 7920
imp 7921 89
imp 7915 7922
imp 5862 7923
= 252 749
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
imp 746 7929
imp 7930 89
imp 7815 7931
imp 2017 7932
all 7933
spec 7934 5 1943
spec 7924 1 7935
mp 1049 7936 1943
* 356 780
s 7938
= 7 7939
imp 7940 89
all 7941
imp 7942 89
* 1 7939
+ 7944 5
= 1286 7945
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
imp 7943 7950
imp 7951 89
imp 7952 7915
imp 5862 7953
imp 6906 7815
imp 2017 7955
all 7956
spec 7957 5 1943
spec 7954 1 7958
mp 1049 7959 1943
mp 789 7960 1943
mp 7741 7937 7961
intro 7962
intro 7963
gen 7964
gen 7965
mp 7903 7908 7966
intro 7967
mp 7906 7907 7968
intro 7969
mp 7716 7899 7970
intro 7971
intro 7972
mp 7752 1943 1943
intro 7974
intro 7975
mp 7754 1943 7976
intro 7977
dne 7978
mp 7752 7973 7979
intro 7980
intro 7908
intro 7982
mp 7754 1943 7983
intro 7984
dne 7985
mp 7734 7981 7986
intro 7987
mp 7755 7988 1943
mp 7898 1943 7989
intro 7990
gen 7991
mp 7757 7873 7992
intro 7993
dne 7994
mp 7719 1943 7995
intro 7996
gen 7997
mp 7628 7706 7998
intro 7999
dne 8000
intro 8001
mp 7584 1943 1943
intro 8003
intro 8004
mp 7586 1943 8005
intro 8006
dne 8007
mp 7584 8002 8008
intro 8009
mp 7578 1943 1943
intro 8011
intro 8012
mp 7586 1943 8013
intro 8014
dne 8015
mp 7578 8010 8016
intro 8017
mp 7587 1943 1943
intro 8019
intro 8020
mp 7589 1943 8021
intro 8022
dne 8023
mp 7587 8018 8024
intro 8025
mp 302 1943 1943
intro 8027
intro 8028
mp 7589 1943 8029
intro 8030
dne 8031
mp 302 8026 8032
intro 8033
mp 7590 8034 1943
mp 7622 1943 8035
intro 8036
gen 8037
mp 7592 7609 8038
intro 8039
dne 8040
gen 8041
gen 8042
gen 8043
gen 8044
mp 773 7575 8045
intro 8046
= 169 127
imp 8048 89
all 8049
imp 8050 89
imp 756 7748
imp 8051 8052
all 8053
all 8054
imp 8055 89
all 8056
imp 8057 89
imp 337 8058
all 8059
= 25 17
imp 8061 89
all 8062
imp 8063 89
spec 8059 5 1943
spec 92 5 1943
mp 8064 8065 8066
intro 8067
= 169 618
imp 8069 89
all 8070
imp 8071 89
imp 8072 8052
all 8073
all 8074
imp 8075 89
all 8076
imp 8077 89
imp 480 8078
imp 8059 8079
all 8080
= 2 17
imp 8082 89
all 8083
imp 8084 89
imp 236 708
all 8086
all 8087
imp 8088 89
all 8089
imp 8090 89
imp 8085 8091
ind 8059
= 0 244
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
imp 242 8098
imp 8099 89
imp 6536 8100
imp 236 8101
all 8102
all 8103
spec 8089 0 1943
= 169 17
imp 8106 89
all 8107
imp 8108 89
spec 181 5 1943
= 722 0
imp 8111 89
all 8112
imp 8113 89
imp 97 5866
imp 8114 8115
spec 5875 0 5876
spec 8116 5 8117
mp 236 8118 1943
spec 97 5 1943
mp 8085 8119 8120
mp 8109 8110 8121
intro 8122
dne 8123
intro 8124
intro 8125
gen 8126
gen 8127
mp 8104 8105 8128
intro 8129
intro 8130
mp 8092 8093 8131
mp 337 1943 1943
= 169 620
imp 8134 89
all 8135
imp 8136 89
imp 789 592
imp 8137 8138
all 8139
all 8140
imp 8141 89
all 8142
imp 8143 89
imp 6817 89
all 8145
imp 756 89
all 8147
imp 8148 89
= 780 244
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
imp 242 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
all 8159
spec 393 252 1943
spec 8160 127 8161
spec 8149 5 8162
imp 6883 7822
imp 850 8164
all 8165
all 8166
imp 8167 89
all 8168
imp 8169 89
* 618 252
s 8171
= 169 8172
imp 8173 89
all 8174
imp 8175 89
* 1 8172
+ 8177 17
= 5 8178
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
imp 8176 8183
imp 8184 89
imp 7931 7822
imp 740 8186
all 8187
all 8188
imp 8189 89
imp 8185 8190
imp 8191 89
imp 8192 89
all 8193
= 59 569
imp 8195 89
all 8196
imp 8197 89
imp 1333 8198
imp 302 8199
all 8200
* 620 569
s 8202
= 169 8203
imp 8204 89
all 8205
imp 8206 89
* 1 8203
+ 8208 17
= 5 8209
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 8207 8214
imp 8215 89
= 569 782
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
imp 779 8221
imp 8222 89
= 112 782
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
imp 779 8228
imp 8229 89
imp 8223 8230
imp 1049 8231
all 8232
all 8233
imp 8234 89
imp 8216 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
imp 1333 8240
imp 8201 8241
imp 1263 8242
= 59 576
imp 8244 89
all 8245
imp 8246 89
imp 337 8247
imp 302 8248
all 8249
= 5 7402
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
imp 7401 8255
imp 8256 89
= 576 6876
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
imp 6874 8262
imp 8263 89
= 112 6876
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
imp 6874 8269
imp 8270 89
imp 8264 8271
imp 568 8272
all 8273
all 8274
imp 8275 89
imp 8257 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
imp 1698 8281
imp 8250 8282
imp 2013 8283
all 8284
= 747 578
imp 8286 89
all 8287
imp 8288 89
imp 8289 89
imp 575 8290
imp 8291 89
imp 8292 592
imp 568 8293
all 8294
all 8295
imp 8296 89
imp 564 8297
imp 8298 89
imp 8299 89
all 8300
imp 8301 89
imp 337 8302
imp 557 8303
imp 550 8304
all 8305
all 8306
spec 608 5 1943
spec 8307 112 8308
spec 8285 17 8309
spec 8243 1 8310
mp 417 8311 1943
imp 2052 8198
imp 302 8313
spec 8314 1 1943
mp 302 8315 1943
= 128 569
imp 8317 89
all 8318
imp 8319 89
imp 3671 108
imp 1981 8321
spec 125 1 1943
spec 124 112 8323
spec 8322 252 8324
mp 421 8325 1943
mp 8320 8326 1943
mp 1698 8316 8327
intro 8328
intro 8329
gen 8330
mp 428 8312 8331
= 1652 127
imp 8333 89
all 8334
imp 8335 89
imp 3733 108
imp 7023 8337
spec 124 569 8323
spec 8338 112 8339
* 618 576
s 8341
= 7 8342
imp 8343 89
all 8344
imp 8345 89
* 1 8342
+ 8347 5
= 747 8348
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 8346 8353
imp 8354 89
imp 8355 2142
imp 789 2194
all 8357
= 8 1286
imp 8359 89
all 8360
imp 8361 89
imp 7390 8362
all 8363
all 8364
spec 613 569 1943
spec 8365 252 8366
spec 8358 17 8367
spec 8356 1 8368
mp 6817 8369 1943
mp 2052 8340 8370
mp 8336 8371 1943
mp 421 8332 8372
imp 6906 8230
imp 3319 8374
all 8375
all 8376
imp 8377 89
all 8378
imp 8379 89
spec 8378 1 1943
= 5 252
imp 8382 89
= 722 576
imp 8384 89
all 8385
imp 8386 89
= 569 7503
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
imp 7502 8392
imp 8393 89
= 127 7503
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
imp 7502 8399
imp 8400 89
imp 8394 8401
imp 8387 8402
= 252 6876
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
imp 6874 8408
imp 8409 89
imp 8264 8410
imp 1202 8411
all 8412
spec 8413 5 1943
spec 8403 1 8414
mp 740 8415 1943
* 356 1286
s 8417
= 7 8418
imp 8419 89
all 8420
imp 8421 89
* 1 8418
+ 8423 5
= 1563 8424
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
imp 8422 8429
imp 8430 89
imp 8431 8394
imp 8387 8432
imp 6930 8264
imp 1202 8434
all 8435
spec 8436 5 1943
spec 8433 1 8437
mp 740 8438 1943
mp 6883 8439 1943
mp 7931 8416 8440
intro 8441
spec 7026 252 7027
spec 7033 252 7034
mp 850 8444 1943
mp 2546 8443 8445
mp 8383 8446 1943
mp 740 8442 8447
mp 7822 1943 8448
intro 8449
* 6 747
s 8451
= 169 8452
imp 8453 89
all 8454
imp 8455 89
* 1 8452
+ 8457 17
= 127 8458
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
imp 8456 8463
imp 8464 89
subst 2708 5 252 1943 2780
* 846 780
s 8467
= 7 8468
imp 8469 89
all 8470
imp 8471 89
* 1 8468
+ 8473 5
= 1286 8474
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
imp 8472 8479
imp 8480 89
* 2021 747
s 8482
= 7 8483
imp 8484 89
all 8485
imp 8486 89
* 1 8483
+ 8488 5
= 127 8489
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
imp 8487 8494
imp 8495 89
= 619 8468
imp 8497 89
all 8498
imp 8499 89
+ 8473 127
= 1286 8501
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
imp 8500 8506
imp 8507 89
* 2021 1286
s 8509
= 1334 8510
imp 8511 89
all 8512
imp 8513 89
* 1 8510
+ 8515 252
= 1563 8516
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
imp 8514 8521
imp 8522 89
= 7 8510
imp 8524 89
all 8525
imp 8526 89
+ 8515 5
= 1563 8528
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
imp 8527 8533
imp 8534 89
imp 8535 3685
imp 8523 8536
* 2111 1563
s 8538
= 169 8539
imp 8540 89
all 8541
imp 8542 89
* 1 8539
+ 8544 17
= 1664 8545
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
imp 8543 8550
imp 8551 89
= 7 8539
imp 8553 89
all 8554
imp 8555 89
+ 8544 5
= 1664 8557
imp 8558 89
all 8559
imp 8560 89
imp 8561 89
imp 8556 8562
imp 8563 89
imp 8564 104
imp 8552 8565
all 8566
* 356 1664
s 8568
= 169 8569
imp 8570 89
all 8571
imp 8572 89
* 1 8569
+ 8574 17
= 1777 8575
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
imp 8573 8580
imp 8581 89
= 7 8569
imp 8583 89
all 8584
imp 8585 89
+ 8574 5
= 1777 8587
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
imp 8586 8592
imp 8593 89
imp 8594 104
imp 8582 8595
all 8596
all 8597
= 1885 519
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
imp 517 8603
imp 8604 89
= 1885 674
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
imp 673 8610
imp 8611 89
imp 8612 104
imp 8605 8613
all 8614
all 8615
all 8616
spec 687 780 1943
spec 8617 747 8618
spec 8598 252 8619
spec 8567 112 8620
spec 8537 1 8621
mp 8508 8622 1943
mp 8481 8623 1943
subst 8496 112 1 8624 1943
intro 8625
* 6 1286
s 8627
= 169 8628
imp 8629 89
all 8630
imp 8631 89
* 1 8628
+ 8633 17
= 1563 8634
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
imp 8632 8639
imp 8640 89
= 1 569
refl 252
law 8643
subst 8642 252 5 8466 8644
subst 8641 5 252 8645 1943
mp 8481 8626 8646
subst 8465 252 5 8466 8647
mp 7822 1943 8648
intro 8649
mp 8383 8450 8650
intro 8651
dne 8652
intro 8653
intro 8654
gen 8655
gen 8656
mp 8167 8381 8657
intro 8658
intro 8659
mp 8189 1943 1943
intro 8661
intro 8662
mp 8191 1943 8663
intro 8664
dne 8665
mp 8189 8660 8666
intro 8667
mp 8185 1943 1943
intro 8669
intro 8670
mp 8191 1943 8671
intro 8672
dne 8673
mp 8185 8668 8674
intro 8675
mp 8192 8676 1943
mp 8380 1943 8677
intro 8678
gen 8679
mp 8194 8373 8680
intro 8681
dne 8682
mp 8170 1943 8683
intro 8684
gen 8685
mp 8146 8163 8686
intro 8687
dne 8688
mp 8144 1943 8689
intro 8690
gen 8691
mp 8057 8133 8692
intro 8693
dne 8694
intro 8695
= 25 168
imp 8697 89
all 8698
imp 8699 89
imp 186 108
imp 8700 8701
spec 124 193 8323
spec 8702 17 8703
spec 102 1 1943
mp 102 8704 8705
mp 480 8706 1943
mp 337 8696 8707
intro 8708
intro 8709
gen 8710
mp 8081 8132 8711
mp 8060 8068 8712
intro 8713
intro 8714
intro 8715
gen 8716
gen 8717
gen 8718
gen 8719
mp 721 8047 8720
intro 8721
+ 527 5
= 8723 252
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
imp 673 8728
imp 8729 89
+ 527 17
= 8731 252
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
imp 517 8736
imp 8737 89
= 722 8172
imp 8739 89
all 8740
imp 8741 89
* 8172 1
+ 8743 112
= 8744 569
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
imp 8742 8749
imp 8750 89
= 7 8172
imp 8752 89
all 8753
imp 8754 89
+ 8743 5
= 8756 569
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
imp 8755 8761
imp 8762 89
imp 8763 3430
imp 8751 8764
* 8203 1
+ 8766 17
= 8767 576
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
imp 8207 8772
imp 8773 89
= 7 8203
imp 8775 89
all 8776
imp 8777 89
+ 8766 5
= 8779 576
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
imp 8778 8784
imp 8785 89
imp 8786 104
imp 8774 8787
all 8788
= 644 747
imp 8790 89
all 8791
imp 8792 89
imp 8793 89
imp 643 8794
imp 8795 89
= 362 747
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
imp 360 8801
imp 8802 89
imp 8803 104
imp 8796 8804
all 8805
all 8806
spec 663 127 1943
spec 8807 237 8808
spec 8789 5 8809
spec 8765 1 8810
+ 8177 5
= 569 8812
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
imp 8755 8817
imp 8818 89
imp 8819 8763
* 571 1
+ 8821 5
= 8822 576
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
imp 575 8827
imp 8828 89
imp 585 8829
all 8830
= 747 244
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
imp 242 8836
imp 8837 89
= 376 747
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
imp 242 8843
imp 8844 89
imp 8838 8845
all 8846
all 8847
spec 668 127 1943
spec 8848 112 8849
spec 8831 17 8850
spec 8820 5 8851
mp 526 8852 1943
mp 8738 8811 8853
spec 8820 1 8851
mp 681 8855 1943
mp 8730 8854 8856
intro 8857
intro 8858
gen 8859
gen 8860
gen 8861
gen 8862
gen 8863
mp 688 8722 8864
intro 8865
mp 242 1943 1943
intro 8867
intro 8868
mp 250 1943 8869
intro 8870
dne 8871
mp 242 1943 8872
mp 248 1943 1943
intro 8874
intro 8875
mp 250 1943 8876
intro 8877
dne 8878
spec 8733 1 1943
* 485 5
+ 8881 17
= 8882 1
= 1 252
refl 127
law 8885
subst 8884 127 244 1943 8886
= 8882 42
= 527 518
spec 66 238 1943
spec 8889 1 8890
refl 376
law 8892
subst 8888 375 243 8891 8893
subst 8883 244 127 8887 8894
mp 377 8880 8895
intro 8896
mp 8735 1943 8897
intro 8898
gen 8899
mp 247 8879 8900
intro 8901
dne 8902
mp 380 8873 8903
intro 8904
intro 8905
gen 8906
gen 8907
gen 8908
gen 8909
mp 669 8866 8910
intro 8911
imp 630 89
all 8913
+ 625 17
= 626 8915
+ 1 127
= 8917 5220
= 127 112
imp 8918 8919
= 5199 13
= 252 5
imp 8921 8922
all 8923
spec 46 112 1943
spec 8924 17 8925
spec 8920 625 8926
+ 5673 127
= 8928 1
= 569 1
* 620 1
+ 8931 112
+ 5673 112
= 8932 8933
imp 337 3430
imp 121 8935
spec 214 5 1943
spec 8936 1 8937
= 722 620
imp 8939 89
all 8940
imp 8941 89
= 619 846
imp 8943 89
all 8944
imp 8945 89
+ 1053 112
= 8947 569
+ 8931 127
= 8949 569
imp 8950 204
imp 8948 8951
imp 8946 8952
= 1334 2021
imp 8954 89
all 8955
imp 8956 89
+ 1206 127
= 8958 576
* 846 1
+ 8960 252
= 8961 576
imp 8962 204
imp 8959 8963
imp 8957 8964
all 8965
= 1699 2111
imp 8967 89
all 8968
imp 8969 89
+ 2022 252
= 8971 747
* 2021 1
+ 8973 17
= 8974 747
imp 8975 204
imp 8972 8976
imp 8970 8977
all 8978
all 8979
= 619 2195
imp 8981 89
all 8982
imp 8983 89
+ 2112 112
= 8985 780
* 2111 1
+ 8987 17
= 8988 780
imp 8989 204
imp 8986 8990
imp 8984 8991
all 8992
all 8993
all 8994
= 626 1286
= 629 1286
imp 8997 204
imp 8996 8998
imp 624 8999
all 9000
all 9001
all 9002
all 9003
spec 638 252 1943
spec 9004 127 9005
spec 8995 17 9006
spec 8980 112 9007
spec 8966 1 9008
spec 8953 5 9009
mp 8942 9010 1943
mp 630 9011 1943
mp 627 9012 1943
mp 108 8938 9013
= 1334 846
imp 9015 89
all 9016
imp 9017 89
= 8928 569
= 8932 569
imp 9020 337
imp 9019 9021
imp 9018 9022
= 1699 2021
imp 9024 89
all 9025
imp 9026 89
+ 1206 252
= 9028 576
+ 8960 127
= 9030 576
imp 9031 204
imp 9029 9032
imp 9027 9033
all 9034
= 2053 2111
imp 9036 89
all 9037
imp 9038 89
+ 2022 569
= 9040 747
imp 9041 8976
imp 9039 9042
all 9043
all 9044
spec 8995 112 9006
spec 9045 17 9046
spec 9035 5 9047
spec 9023 1 9048
mp 624 9049 1943
mp 627 9050 1943
mp 630 9051 1943
mp 204 9014 9052
subst 2708 5 1 9053 2780
subst 2963 1 5 9054 3066
refl 8915
law 9056
subst 8934 5 1 9055 9057
= 1 8947
refl 629
law 9060
subst 9059 629 252 1943 9061
subst 8930 629 8915 9058 9062
subst 8929 252 8915 9063 1943
mp 8916 8927 9064
mp 5587 1943 9065
intro 9066
gen 9067
mp 8914 1943 9068
intro 9069
dne 9070
mp 37 1943 9071
intro 9072
gen 9073
mp 647 1943 9074
intro 9075
dne 9076
intro 9077
mp 655 1943 1943
intro 9079
intro 9080
mp 657 1943 9081
intro 9082
dne 9083
mp 655 9078 9084
intro 9085
mp 360 1943 1943
intro 9087
intro 9088
mp 657 1943 9089
intro 9090
dne 9091
mp 360 9086 9092
intro 9093
mp 658 9094 1943
intro 9095
mp 648 1943 1943
intro 9097
intro 9098
mp 650 1943 9099
intro 9100
dne 9101
mp 648 9096 9102
intro 9103
mp 643 1943 1943
intro 9105
intro 9106
mp 650 1943 9107
intro 9108
dne 9109
mp 643 9104 9110
intro 9111
mp 651 9112 1943
intro 9113
intro 9114
gen 9115
gen 9116
gen 9117
gen 9118
mp 664 8912 9119
intro 9120
s 8928
+ 9122 1
= 9123 8928
imp 9124 89
all 9125
imp 9126 89
spec 181 626 1943
+ 8947 1
= 9129 8928
imp 9130 89
all 9131
imp 9132 89
= 9123 8947
imp 9134 89
all 9135
imp 9136 89
+ 6033 252
s 9138
+ 9139 1
* 846 17
+ 9141 127
= 9140 9142
imp 9143 89
all 9144
imp 9145 89
+ 9142 1
= 9147 5
imp 9148 89
all 9149
imp 9150 89
= 9140 5
imp 9152 89
all 9153
imp 9154 89
imp 9151 9155
imp 9146 9156
* 2021 127
+ 9158 569
s 9159
+ 9160 1
= 9161 17
imp 9162 89
all 9163
imp 9164 89
= 9161 5
imp 9166 89
all 9167
imp 9168 89
imp 108 9169
imp 9165 9170
all 9171
s 626
spec 125 9173 1943
spec 9172 629 9174
spec 9157 626 9175
+ 5673 620
+ 9177 1
= 9178 8947
imp 9179 89
all 9180
imp 9181 89
= 9123 9177
imp 9183 89
all 9184
imp 9185 89
+ 6033 846
= 9140 9187
imp 9188 89
all 9189
imp 9190 89
+ 9187 1
= 9192 5
imp 9193 89
all 9194
imp 9195 89
imp 9196 9155
imp 9191 9197
+ 625 618
spec 9172 9199 9174
spec 9198 629 9200
+ 5673 618
+ 9202 1
= 9203 9177
imp 9204 89
all 9205
imp 9206 89
= 9123 9202
imp 9208 89
all 9209
imp 9210 89
+ 6033 620
= 9140 9212
imp 9213 89
all 9214
imp 9215 89
+ 9212 1
= 9217 5
imp 9218 89
all 9219
imp 9220 89
imp 9221 9155
imp 9216 9222
+ 625 356
spec 9172 9224 9174
spec 9223 9199 9225
= 9173 9224
= 9122 1
imp 9228 9155
spec 110 9173 1943
spec 9229 9224 9230
= 1 9202
addS 625 112
law 9233
refl 9224
law 9235
subst 9232 9224 9173 9234 9236
mp 9227 9231 9237
mp 9211 9226 9238
+ 5673 1
= 9240 5673
imp 9241 89
all 9242
imp 9243 89
+ 6033 1
= 9245 6033
imp 9246 89
all 9247
imp 9248 89
+ 6033 5
= 9217 9250
imp 9251 89
all 9252
imp 9253 89
imp 3929 9254
imp 9249 9255
+ 9158 1
= 9257 9158
imp 9258 89
all 9259
imp 9260 89
+ 9158 17
+ 9262 1
+ 9158 5
= 9263 9264
imp 9265 89
all 9266
imp 9267 89
imp 108 9268
imp 9261 9269
all 9270
+ 7204 1
= 9272 112
imp 9273 89
all 9274
imp 9275 89
+ 7204 17
+ 9277 1
= 9278 135
imp 9279 89
all 9280
imp 9281 89
imp 108 9282
imp 9276 9283
all 9284
all 9285
spec 144 625 1943
spec 9286 625 9287
spec 9271 356 9288
spec 9256 618 9289
spec 92 625 1943
mp 9244 9290 9291
mp 624 9292 1943
mp 9207 9239 9293
mp 9186 9201 9294
+ 1053 1
= 9296 8947
imp 9297 89
all 9298
imp 9299 89
= 9178 1053
imp 9301 89
all 9302
imp 9303 89
= 9192 9141
imp 9305 89
all 9306
imp 9307 89
+ 9141 1
= 9309 5
imp 9310 89
all 9311
imp 9312 89
imp 9313 9196
imp 9308 9314
+ 9158 2021
+ 9316 1
= 9317 17
imp 9318 89
all 9319
imp 9320 89
= 9317 5
imp 9322 89
all 9323
imp 9324 89
imp 108 9325
imp 9321 9326
all 9327
spec 125 9199 1943
spec 9328 628 9329
spec 9315 629 9330
* 620 168
+ 9332 1
= 9333 1053
imp 9334 89
all 9335
imp 9336 89
= 9178 9332
imp 9338 89
all 9339
imp 9340 89
* 846 356
= 9192 9342
imp 9343 89
all 9344
imp 9345 89
+ 9342 1
= 9347 5
imp 9348 89
all 9349
imp 9350 89
imp 9351 9196
imp 9346 9352
* 618 6
spec 9328 9354 9329
spec 9353 628 9355
= 9199 9354
= 9177 1
imp 9358 9196
spec 110 9199 1943
spec 9359 9354 9360
= 1 9332
mulS 618 5
law 9363
refl 9354
law 9365
subst 9362 9354 9199 9364 9366
mp 9357 9361 9367
mp 9341 9356 9368
= 9347 1206
imp 9370 89
all 9371
imp 9372 89
imp 5866 9373
imp 6032 9374
= 2053 2021
imp 9376 89
all 9377
imp 9378 89
* 2021 17
+ 9380 1
= 9381 2022
imp 9382 89
all 9383
imp 9384 89
imp 108 9385
imp 9379 9386
all 9387
= 2143 112
imp 9389 89
all 9390
imp 9391 89
* 2111 17
+ 9393 1
= 9394 148
imp 9395 89
all 9396
imp 9397 89
imp 108 9398
imp 9392 9399
all 9400
all 9401
spec 157 618 1943
spec 9402 618 9403
spec 9388 6 9404
spec 9375 1 9405
mp 6028 9406 6066
mp 186 9407 1943
mp 9337 9369 9408
mp 9304 9331 9409
= 629 629
spec 9298 17 1943
mp 9411 9412 9061
intro 9413
mp 9300 9410 9414
mp 9182 9295 9415
mp 9137 9176 9416
= 629 626
= 8947 1
imp 9419 9151
spec 110 629 1943
spec 9420 626 9421
= 1 8928
refl 626
law 9424
subst 9423 626 252 1943 9425
subst 9419 252 626 9426 1943
mp 9418 9422 9427
mp 9133 9417 9428
mp 9127 9128 9429
intro 9430
mp 186 9431 6367
intro 9432
dne 9433
intro 9434
intro 9435
intro 9436
gen 9437
gen 9438
gen 9439
gen 9440
gen 9441
gen 9442
mp 639 9121 9443
intro 9444
imp 2963 89
spec 210 1 1943
spec 209 5 9447
imp 345 337
spec 206 5 1943
spec 9449 1 9450
mp 200 9451 1943
mp 204 9448 9452
subst 2963 1 5 1943 3066
mp 104 3433 9454
mp 108 1943 9455
intro 9456
mp 9446 9453 9457
intro 9458
gen 9459
gen 9460
mp 617 9445 9461
intro 9462
+ 5 243
= 9464 127
spec 1979 243 1943
* 5 485
+ 17 9467
= 9468 1
= 25 42
spec 15 5 1943
spec 9470 243 9471
subst 9469 244 127 8887 9472
mp 9465 9466 9473
intro 9474
mp 1981 1943 9475
intro 9476
gen 9477
mp 247 8879 9478
intro 9479
dne 9480
intro 9481
gen 9482
gen 9483
gen 9484
gen 9485
mp 614 9463 9486
intro 9487
= 7 127
imp 9489 89
all 9490
imp 9491 89
* 6 252
s 9493
* 9494 1
* 8172 17
s 9496
= 9495 9497
imp 9498 89
all 9499
imp 9500 89
imp 9492 9501
all 9502
imp 9503 89
all 9504
imp 204 425
imp 302 9506
all 9507
* 6 569
s 9509
* 9510 1
* 6804 17
s 9512
= 9511 9513
imp 9514 89
all 9515
imp 9516 89
imp 480 9517
all 9518
imp 9519 89
all 9520
imp 9521 89
imp 9508 9522
imp 417 9523
spec 499 17 1943
spec 9524 5 9525
mp 550 9526 1943
mp 557 9527 1943
+ 8177 112
= 5 9529
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
imp 8742 9534
imp 9535 89
imp 756 7822
imp 740 9537
all 9538
all 9539
imp 9540 89
imp 9536 9541
imp 9542 89
imp 9543 89
all 9544
imp 9545 89
s 8881
* 484 252
+ 9548 17
* 9547 9549
+ 252 9550
= 9551 519
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
imp 517 9556
imp 9557 89
* 8203 112
s 9559
* 8202 576
+ 9561 127
* 9560 9562
+ 576 9563
= 9564 578
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
imp 575 9569
imp 9570 89
imp 585 9571
imp 568 9572
all 9573
all 9574
imp 9575 89
imp 9558 9576
imp 9577 89
s 375
* 237 127
+ 9580 5
* 9579 9581
+ 127 9582
spec 9544 9583 1943
= 25 484
imp 9585 89
all 9586
imp 9587 89
imp 121 7032
spec 175 5 1943
spec 9589 237 9590
= 128 484
imp 9592 89
all 9593
imp 9594 89
= 25 127
imp 9596 89
all 9597
imp 9598 89
= 113 252
imp 9600 89
all 9601
imp 9602 89
imp 3671 121
imp 9603 9604
spec 2334 112 2335
spec 9605 237 9606
mp 9599 9607 1943
+ 6702 1
= 9609 484
imp 9610 89
all 9611
imp 9612 89
= 128 6702
imp 9614 89
all 9615
imp 9616 89
* 51 252
= 1277 9618
imp 9619 89
all 9620
imp 9621 89
+ 9618 1
= 9623 5
imp 9624 89
all 9625
imp 9626 89
imp 9627 3671
imp 9622 9628
spec 3680 6161 3681
spec 9629 237 9630
= 112 6161
spec 3686 6161 3687
= 1 6702
spec 56 112 1943
refl 6161
law 9636
subst 9634 6161 112 9635 9637
mp 9632 9633 9638
mp 9617 9631 9639
= 289 356
imp 9641 89
all 9642
imp 9643 89
= 289 618
imp 9645 89
all 9646
imp 9647 89
= 9623 625
imp 9649 89
all 9650
imp 9651 89
imp 3671 9652
imp 9648 9653
= 289 620
imp 9655 89
all 9656
imp 9657 89
+ 5759 1
= 9659 1053
imp 9660 89
all 9661
imp 9662 89
imp 108 9663
imp 9658 9664
all 9665
= 9659 148
imp 9667 89
all 9668
imp 9669 89
imp 108 9670
imp 550 9671
all 9672
all 9673
spec 157 51 1943
spec 9674 168 9675
spec 9666 112 9676
spec 9654 112 9677
spec 293 17 1943
mp 9644 9678 9679
mp 2441 9680 2689
mp 9613 9640 9681
mp 9595 9608 9682
mp 9588 9591 9683
mp 517 1943 9684
* 1 9581
+ 9686 127
* 9687 238
+ 9688 5
= 9583 9689
spec 9553 9687 1943
s 527
* 9692 9549
+ 252 9693
* 1 9549
+ 9695 252
* 9696 485
+ 9697 17
= 9694 9698
s 8743
* 8171 569
+ 9701 5
* 9700 9702
+ 569 9703
* 1 9702
+ 9705 569
* 9706 8172
+ 9707 5
= 9704 9708
all 9709
s 8766
* 8202 17
+ 9712 5
* 9711 9713
+ 17 9714
* 1 9713
+ 9716 17
* 9717 8203
+ 9718 5
= 9715 9719
all 9720
all 9721
spec 512 237 1943
spec 9722 127 9723
spec 9710 5 9724
spec 9699 1 9725
mp 9690 9691 9726
intro 9727
mp 9555 9685 9728
intro 9729
mp 9558 1943 9730
= 8821 9563
imp 9732 89
all 9733
imp 9734 89
* 7365 1
= 9736 5
imp 9737 89
all 9738
imp 9739 89
+ 747 5
= 9741 7402
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
imp 7401 9746
imp 9747 89
imp 9740 9748
imp 7409 9749
+ 9701 112
* 9497 9751
= 169 7411
imp 9753 89
all 9754
imp 9755 89
+ 7416 17
= 780 9757
imp 9758 89
all 9759
imp 9760 89
imp 9761 89
imp 9756 9762
imp 9763 89
* 7411 1
= 9765 5
imp 9766 89
all 9767
imp 9768 89
+ 780 5
= 9770 9757
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
imp 9756 9775
imp 9776 89
imp 9769 9777
imp 9764 9778
all 9779
= 169 7939
imp 9781 89
all 9782
imp 9783 89
+ 7944 17
= 1286 9785
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
imp 9784 9790
imp 9791 89
* 7939 1
= 9793 5
imp 9794 89
all 9795
imp 9796 89
+ 1286 5
= 9798 9785
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
imp 9784 9803
imp 9804 89
imp 9797 9805
imp 9792 9806
all 9807
all 9808
= 1563 519
imp 9810 89
all 9811
imp 9812 89
imp 9813 89
imp 517 9814
imp 9815 89
+ 1563 5
= 9817 519
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
imp 517 9822
imp 9823 89
imp 531 9824
imp 9816 9825
all 9826
all 9827
all 9828
spec 545 569 1943
spec 9829 252 9830
spec 9809 5 9831
spec 9780 1 9832
spec 9750 9752 9833
mp 585 9834 1943
= 8821 9560
imp 9836 89
all 9837
imp 9838 89
* 846 576
s 9840
* 9841 127
s 9842
= 9736 9843
imp 9844 89
all 9845
imp 9846 89
* 9843 5
= 9736 9848
imp 9849 89
all 9850
imp 9851 89
imp 9847 9852
= 9765 17
imp 9854 89
all 9855
imp 9856 89
= 9765 69
imp 9858 89
all 9859
imp 9860 89
imp 9857 9861
all 9862
spec 322 9494 1943
spec 9863 9497 9864
spec 9853 9751 9865
* 6 576
s 9867
* 9868 1
= 9869 9843
imp 9870 89
all 9871
imp 9872 89
imp 2951 9873
spec 9874 5 1943
mp 568 9875 1943
mp 9839 9866 9876
mp 9735 9835 9877
intro 9878
intro 9879
gen 9880
gen 9881
mp 9575 9731 9882
intro 9883
mp 9578 9584 9884
intro 9885
mp 9546 1943 9886
intro 9887
gen 9888
mp 9505 9528 9889
intro 9890
dne 9891
intro 9892
intro 9893
intro 9894
gen 9895
gen 9896
gen 9897
gen 9898
mp 609 9488 9899
intro 9900
mp 517 1943 1943
intro 9902
intro 9903
mp 525 1943 9904
intro 9905
dne 9906
mp 517 1943 9907
mp 523 1943 1943
intro 9909
intro 9910
mp 525 1943 9911
intro 9912
dne 9913
+ 569 17
= 9915 9529
imp 9916 89
all 9917
imp 9918 89
= 8743 17
imp 9920 89
all 9921
+ 576 112
+ 8208 127
= 9923 9924
imp 9925 89
all 9926
imp 9927 89
* 8 8172
+ 9929 112
= 9915 9930
spec 9926 8 1943
* 18 8203
+ 9933 127
= 5220 9934
* 5 8172
+ 9936 112
= 1 576
refl 569
law 9939
subst 9938 569 9937 1943 9940
* 17 8203
+ 9942 127
+ 9943 1
= 9944 9934
* 8203 5
= 1 9946
refl 8743
law 9948
subst 9947 8743 17 1943 9949
subst 3851 17 8743 9950 3853
+ 9943 9946
= 9952 1
* 127 252
* 1 9954
* 5 9954
+ 253 112
+ 9956 9957
+ 5 9958
+ 3466 9959
+ 9955 9960
+ 1 9961
= 1 9934
= 9934 1
+ 9956 253
+ 5 9965
+ 3466 9966
+ 9955 9967
+ 1 9968
+ 9969 112
* 252 569
* 5 9971
* 17 9971
+ 9973 5588
+ 17 9974
+ 975 9975
+ 9972 9976
+ 5 9977
+ 9978 127
= 9979 1
+ 9968 112
+ 1 9981
+ 9977 127
+ 5 9983
= 9984 8
= 9983 1
+ 9967 112
+ 9955 9987
+ 9976 127
+ 9972 9989
+ 9972 1
= 9990 9991
= 9989 1
+ 9966 112
+ 3466 9994
+ 9975 127
+ 975 9996
= 9997 3691
= 9996 1
+ 9965 112
+ 5 10000
+ 9974 127
+ 17 10002
= 10003 25
+ 9974 1
+ 5588 1
+ 9973 10006
= 10005 10007
* 569 576
* 112 10009
+ 10010 5
+ 10011 1
+ 10010 8
= 10012 10013
all 10014
spec 23 9956 1943
spec 10015 253 10016
spec 10008 112 10017
refl 10001
law 10019
subst 10004 10000 9958 10018 10020
+ 9975 1
+ 17 10005
= 10022 10023
+ 112 8
= 159 10025
all 10026
spec 23 5 1943
spec 10027 9965 10028
spec 10024 112 10029
subst 9999 10001 9959 10021 10030
refl 9995
law 10032
subst 9998 9994 9959 10031 10033
+ 9976 1
+ 975 10022
= 10035 10036
+ 3648 5
+ 10038 1
+ 3648 8
= 10039 10040
all 10041
spec 23 3466 1943
spec 10042 9966 10043
spec 10037 112 10044
subst 9993 9995 9960 10034 10045
refl 9988
law 10047
subst 9992 9987 9960 10046 10048
+ 9977 1
+ 9972 10035
= 10050 10051
* 17 10009
+ 10053 5
+ 10054 1
+ 10053 8
= 10055 10056
all 10057
spec 23 9955 1943
spec 10058 9967 10059
spec 10052 112 10060
subst 9986 9988 9961 10049 10061
refl 9982
law 10063
subst 9985 9981 9961 10062 10064
+ 9978 1
+ 5 10050
= 10066 10067
spec 23 1 1943
spec 22 9968 10069
spec 10068 112 10070
subst 9980 9982 9962 10065 10071
= 9934 8917
= 9933 1
+ 9954 252
+ 51 10075
* 13 10076
+ 5 17
+ 9971 569
+ 51 10079
* 10078 10080
= 10081 1
+ 9955 3466
+ 1 10083
+ 10084 9966
+ 9972 975
+ 5 10086
+ 10087 9975
= 10088 1
+ 10083 9966
+ 1 10090
+ 10086 9975
+ 5 10092
= 10093 8
+ 10086 1
+ 9972 3691
= 10095 10096
spec 10058 3466 10059
spec 10097 9966 10098
refl 10091
law 10100
subst 10094 10090 9968 10099 10101
+ 10087 1
+ 5 10095
= 10103 10104
spec 22 10083 10069
spec 10105 9966 10106
subst 10089 10091 9969 10102 10107
* 1 10076
* 5 10076
+ 10109 10110
* 5 10080
* 17 10080
+ 10112 10113
= 10114 1
+ 10084 10110
+ 10087 10113
= 10117 10103
= 10113 1
* 5 51
* 5 10075
+ 10120 10121
* 17 51
* 17 10079
+ 10123 10124
= 10125 1
+ 5 10121
+ 17 10124
= 10128 25
+ 9971 1
* 17 10130
+ 9973 70
= 10131 10132
* 112 8
+ 148 311
= 10134 10135
all 10136
spec 74 5 1943
spec 10137 9954 10138
spec 10133 252 10139
refl 10127
law 10141
subst 10129 10121 9965 10140 10142
+ 1 10124
= 10125 10144
refl 10122
law 10146
subst 10145 10120 5 4961 10147
subst 10126 10127 9966 10143 10148
* 17 289
+ 10123 70
= 10150 10151
spec 10137 51 10138
spec 10152 10075 10153
subst 10119 10122 9966 10149 10154
refl 10116
law 10156
subst 10118 10110 9966 10155 10157
+ 1 10113
= 10114 10159
= 10112 1
* 1 10075
+ 52 10162
* 5 10079
+ 10120 10164
= 10165 1
+ 1 10162
+ 5 10164
= 10168 8
* 5 10130
+ 9972 59
= 10170 10171
spec 74 1 1943
spec 73 9954 10173
spec 10172 252 10174
refl 10167
law 10176
subst 10169 10162 10083 10175 10177
+ 1 10164
= 10165 10179
spec 53 1 1943
refl 10163
law 10182
subst 10180 52 1 10181 10183
subst 10166 10167 10084 10178 10184
* 5 289
+ 10120 59
= 10186 10187
spec 73 51 10173
spec 10188 10075 10189
subst 10161 10163 10084 10185 10190
refl 10111
law 10192
subst 10160 10109 10084 10191 10193
subst 10115 10116 10085 10158 10194
* 10078 1
+ 59 70
= 10196 10197
spec 80 1 1943
spec 79 5 10199
spec 10198 10076 10200
subst 10082 10111 10085 10195 10201
subst 10082 10085 9969 10108 10202
* 13 8172
* 10078 8203
= 10205 10196
= 8203 1
+ 10075 51
+ 10079 51
= 10209 1
+ 51 252
+ 9954 10211
+ 9971 289
+ 51 10130
= 10213 10214
+ 10009 8
+ 10009 1
+ 5 10217
= 10216 10218
all 10219
spec 34 9954 1943
spec 10220 51 10221
spec 10215 252 10222
+ 9954 5263
+ 569 51
+ 9971 10225
= 10226 10130
+ 1 569
= 1553 10228
spec 15 252 1943
spec 10229 51 10230
refl 10224
law 10232
subst 10227 5263 10211 10231 10233
+ 10079 1
+ 9971 1553
= 10235 10236
+ 10009 5
+ 10238 1
= 10239 10216
all 10240
spec 23 9954 1943
spec 10241 252 10242
spec 10237 51 10243
subst 10210 10224 10212 10234 10244
subst 10210 10212 10076 10223 10245
s 10075
= 1 10209
+ 10075 0
s 10249
+ 10079 0
s 10251
= 10252 193
add0 10075
law 10254
refl 10250
law 10256
subst 10253 10249 10075 10255 10257
addS 10075 0
law 10259
subst 10210 10250 10247 10258 10260
refl 10208
law 10262
subst 10248 10208 10247 10261 10263
= 8203 193
= 8202 1
* 5249 252
* 10211 569
= 10268 1
+ 252 9954
spec 10229 9954 10230
+ 9618 9954
* 51 569
+ 10273 9971
+ 1 9971
= 10274 10275
spec 56 252 1943
refl 10272
law 10278
subst 10276 9618 252 10277 10279
* 10211 1
+ 55 4515
= 10281 10282
+ 51 5
* 10284 1
+ 55 59
= 10285 10286
all 10287
spec 80 51 1943
spec 10288 127 10289
spec 10283 252 10290
subst 10269 10272 10270 10280 10291
subst 10269 10270 10075 10271 10292
= 8202 3508
= 620 1
= 1 5263
= 5263 1
+ 127 0
s 10298
= 4888 193
add0 127
law 10301
refl 10299
law 10303
subst 10300 10298 127 10302 10304
addS 127 0
law 10306
subst 10297 10299 618 10305 10307
refl 5261
law 10309
subst 10296 5261 618 10308 10310
subst 10295 5261 5249 5266 10311
refl 8171
law 10313
subst 10294 618 5249 10312 10314
subst 10266 10267 10075 10293 10315
refl 8172
law 10317
subst 10265 8171 10075 10316 10318
subst 10207 10247 10208 10264 10319
subst 10207 10208 10076 10246 10320
refl 10204
law 10322
subst 10206 8172 10076 10321 10323
= 9933 8208
spec 9470 1 9471
refl 9929
law 10327
subst 10325 8 13 10326 10328
subst 10074 10204 10077 10324 10329
subst 10074 10077 9969 10203 10330
refl 9930
law 10332
subst 10073 9929 9969 10331 10333
subst 9964 9970 9962 10072 10334
subst 9963 9930 9962 10335 10333
+ 9959 10084
+ 5588 127
+ 9973 10338
+ 17 10339
+ 10340 10087
= 10341 1
+ 3466 9958
+ 9955 10343
+ 1 10344
+ 5 10345
+ 975 10339
+ 9972 10347
+ 5 10348
+ 17 10349
= 10350 1
+ 5 10344
+ 1 10352
+ 17 10348
+ 5 10354
= 10355 8
= 10354 1
+ 5 10343
+ 9955 10358
+ 17 10347
+ 9972 10360
= 10361 9991
+ 17 3691
+ 975 25
= 10363 10364
+ 5 113
= 10025 10366
all 10367
spec 34 5 1943
spec 10368 3466 10369
spec 10365 9958 10370
refl 10359
law 10372
subst 10362 10358 9960 10371 10373
+ 17 9991
+ 9972 25
= 10375 10376
spec 10368 9955 10369
spec 10377 10343 10378
subst 10357 10359 9961 10374 10379
refl 10353
law 10381
subst 10356 10352 9961 10380 10382
spec 10368 1 10369
spec 32 10344 10384
subst 10351 10353 9962 10383 10385
+ 9958 10084
+ 5 10387
+ 10339 10087
+ 17 10389
= 10390 25
= 10389 1
+ 3466 9957
+ 9955 10393
+ 1 10394
+ 9956 10395
+ 975 10338
+ 9972 10397
+ 5 10398
+ 9973 10399
= 10400 1
+ 9956 10394
+ 1 10402
+ 9973 10398
+ 5 10404
= 10405 8
= 10404 1
+ 9956 10393
+ 9955 10408
+ 9973 10397
+ 9972 10410
= 10411 9991
+ 9973 3691
+ 9973 1
+ 975 10414
= 10413 10415
+ 10010 1
+ 5 10417
= 10013 10418
all 10419
spec 34 9956 1943
spec 10420 3466 10421
spec 10416 9957 10422
refl 10409
law 10424
subst 10412 10408 10343 10423 10425
+ 9973 9991
+ 9972 10414
= 10427 10428
spec 10420 9955 10421
spec 10429 10393 10430
subst 10407 10409 10344 10426 10431
refl 10403
law 10433
subst 10406 10402 10344 10432 10434
+ 9973 8
+ 5 10414
= 10436 10437
spec 10420 1 10421
spec 10438 10394 10439
subst 10401 10403 10345 10435 10440
+ 9957 10084
+ 9956 10442
+ 10338 10087
+ 9973 10444
= 10445 10414
= 10444 1
+ 3466 112
+ 9955 10448
+ 1 10449
+ 253 10450
+ 975 127
+ 9972 10452
+ 5 10453
+ 5588 10454
= 10455 1
+ 253 10449
+ 1 10457
+ 5588 10453
+ 5 10459
= 10460 8
= 10459 1
+ 253 10448
+ 9955 10463
+ 5588 10452
+ 9972 10465
= 10466 9991
+ 5588 3691
+ 975 10006
= 10468 10469
+ 6423 8
+ 6423 1
+ 5 10472
= 10471 10473
all 10474
spec 34 253 1943
spec 10475 3466 10476
spec 10470 112 10477
refl 10464
law 10479
subst 10467 10463 10393 10478 10480
+ 5588 9991
+ 9972 10006
= 10482 10483
spec 10475 9955 10476
spec 10484 10448 10485
subst 10462 10464 10394 10481 10486
refl 10458
law 10488
subst 10461 10457 10394 10487 10489
+ 5588 8
+ 5 10006
= 10491 10492
spec 10475 1 10476
spec 10493 10449 10494
subst 10456 10458 10395 10490 10495
+ 112 10084
+ 253 10497
+ 127 10087
+ 5588 10499
= 10500 10006
= 10499 1
+ 112 10083
+ 1 10503
+ 127 10086
+ 5 10505
= 10506 8
= 10505 1
+ 112 3466
+ 9955 10509
+ 127 975
+ 9972 10511
= 10512 9991
= 128 8917
spec 15 112 1943
spec 10514 3466 10515
refl 10510
law 10517
subst 10513 10509 10448 10516 10518
+ 127 9991
+ 9972 128
= 10520 10521
+ 252 8
+ 5 1277
= 10523 10524
all 10525
spec 34 112 1943
spec 10526 9955 10527
spec 10522 3466 10528
subst 10508 10510 10449 10519 10529
refl 10504
law 10531
subst 10507 10503 10449 10530 10532
spec 10526 1 10527
spec 5256 10083 10534
subst 10502 10504 10450 10533 10535
refl 10498
law 10537
subst 10501 10497 10450 10536 10538
+ 10338 1
+ 5588 128
= 10540 10541
+ 6423 5
+ 10543 1
= 10544 10471
all 10545
spec 23 253 1943
spec 10546 112 10547
spec 10542 10084 10548
subst 10447 10498 10451 10539 10549
subst 10447 10451 10395 10496 10550
refl 10443
law 10552
subst 10446 10442 10395 10551 10553
+ 10339 1
+ 9973 10540
= 10555 10556
spec 10015 9957 10016
spec 10557 10084 10558
subst 10392 10443 10396 10554 10559
subst 10392 10396 10345 10441 10560
refl 10388
law 10562
subst 10391 10387 10345 10561 10563
+ 10340 1
+ 17 10555
= 10565 10566
spec 10027 9958 10028
spec 10567 10084 10568
subst 10342 10388 10346 10564 10569
subst 10342 10346 9962 10386 10570
+ 9959 8743
+ 10340 9946
= 10573 10565
= 9946 1
* 10076 1
* 10080 5
= 10577 1
* 10075 1
+ 55 10579
* 10079 5
+ 218 10581
= 10582 1
+ 1 10579
+ 5 10581
= 10585 8
= 10581 1
* 9954 1
+ 10588 4515
* 9971 5
* 569 5
+ 10590 10591
= 10592 1
+ 9955 4515
+ 9972 10591
= 10595 9991
* 569 1
= 10597 3508
spec 66 252 1943
spec 10598 1 10599
refl 10594
law 10601
subst 10596 4515 3466 10600 10602
+ 1 10591
= 10592 10604
= 10590 1
* 127 3466
* 252 975
= 10608 1
* 4435 252
* 253 1
* 5 4515
= 10611 10612
spec 85 127 5122
spec 10613 252 10614
* 4510 252
* 5136 569
= 10617 3508
= 4515 3466
spec 66 127 1943
spec 10619 1 10620
refl 10616
law 10622
subst 10618 4510 4435 10621 10623
= 1 10617
* 10591 1
* 569 59
= 10626 10627
all 10628
spec 86 127 1943
spec 10629 1 10630
spec 5139 252 10631
subst 10625 10616 10607 10632 10623
subst 10609 10616 10610 10624 10633
subst 10609 10610 9955 10615 10634
* 127 4515
* 252 10591
= 10637 4515
refl 10636
law 10639
subst 10638 4515 3466 10600 10640
* 9971 1
* 252 10597
= 10642 10643
spec 10629 252 10630
spec 10644 1 10645
subst 10606 10636 10607 10641 10646
subst 10606 10607 9955 10635 10647
refl 10589
law 10649
subst 10605 10588 9955 10648 10650
subst 10593 10594 10083 10603 10651
* 10079 1
+ 10642 10597
= 10653 10654
* 10238 1
* 10009 1
+ 10657 59
= 10656 10658
all 10659
spec 80 9954 1943
spec 10660 252 10661
spec 10655 1 10662
subst 10587 10589 10083 10652 10663
refl 10584
law 10665
subst 10586 10579 10083 10664 10666
+ 1 10581
= 10582 10668
spec 56 1 1943
refl 10580
law 10671
subst 10669 55 1 10670 10672
subst 10583 10584 10084 10667 10673
* 10080 1
+ 55 10653
= 10675 10676
spec 10288 10075 10289
spec 10677 1 10678
subst 10578 10580 10084 10674 10679
= 9946 64
subst 10681 8172 10076 10321 9949
subst 10575 10576 10084 10680 10682
refl 10572
law 10684
subst 10574 8743 10084 10683 10685
+ 1 9946
= 9952 10687
= 9943 1
= 9943 8917
= 9942 1
= 9942 70
refl 9936
law 10693
subst 10692 8172 10076 10321 10694
subst 10691 10110 9966 10155 10695
refl 9937
law 10697
subst 10690 9936 9966 10696 10698
subst 10689 9994 9959 10031 10699
+ 9937 8743
refl 10701
law 10702
subst 10688 9937 9959 10700 10703
subst 9953 10572 10337 10686 10704
subst 9953 10337 9962 10571 10705
subst 9953 9962 9930 10336 10706
subst 9945 8743 17 9951 10707
subst 9935 9937 569 9941 10708
mp 9931 9932 10709
intro 10710
mp 9928 1943 10711
intro 10712
gen 10713
mp 9922 1943 10714
intro 10715
dne 10716
mp 9919 1943 10717
intro 10718
gen 10719
mp 522 9914 10720
intro 10721
dne 10722
mp 536 9908 10723
intro 10724
intro 10725
intro 10726
gen 10727
gen 10728
gen 10729
gen 10730
gen 10731
mp 546 9901 10732
intro 10733
+ 4884 17
* 723 10735
+ 112 10736
= 10737 1
* 1 1443
* 17 112
* 1 10740
* 112 112
* 17 10742
* 1 10743
+ 17 10740
+ 5 10745
+ 10744 10746
+ 10741 10747
+ 10739 10748
+ 64 10749
* 5 10735
+ 10751 112
* 10752 618
+ 10753 17
= 1 10754
= 10754 1
+ 10744 10745
+ 10741 10757
+ 10739 10758
+ 64 10759
+ 10760 5
* 5 17
* 5 6562
* 112 127
* 5 10764
* 127 127
* 112 10766
* 5 10767
+ 112 10764
+ 10768 10769
+ 10765 10770
+ 10763 10771
+ 10762 10772
+ 10773 17
= 10774 1
+ 10759 5
+ 64 10776
+ 10772 17
+ 10762 10778
+ 10762 1
= 10779 10780
= 10778 1
+ 10758 5
+ 10739 10783
+ 10771 17
+ 10763 10785
+ 10763 1
= 10786 10787
= 10785 1
+ 10757 5
+ 10741 10790
+ 10770 17
+ 10765 10792
+ 10765 1
= 10793 10794
= 10792 1
+ 10745 5
+ 10744 10797
+ 10769 17
+ 10768 10799
+ 10768 1
= 10800 10801
= 10799 1
+ 5 10740
+ 17 10804
+ 112 25
+ 17 113
= 10806 10807
spec 5257 5 5258
spec 10808 10740 10809
+ 10740 5
+ 17 10811
+ 10764 17
+ 112 10813
= 10814 113
+ 10764 1
+ 1 10764
= 10816 10817
spec 15 10740 1943
spec 10818 5 10819
refl 10812
law 10821
subst 10815 10811 10804 10820 10822
+ 10769 1
+ 112 10816
= 10824 10825
spec 5276 10740 5277
spec 10826 5 10827
subst 10803 10812 10805 10823 10828
subst 10803 10805 10746 10810 10829
refl 10798
law 10831
subst 10802 10797 10746 10830 10832
+ 10770 1
+ 10768 10824
= 10834 10835
* 252 252
* 127 10837
* 17 10838
+ 10839 5
+ 10840 1
+ 10839 8
= 10841 10842
all 10843
spec 23 10744 1943
spec 10844 10745 10845
spec 10836 5 10846
subst 10796 10798 10747 10833 10847
refl 10791
law 10849
subst 10795 10790 10747 10848 10850
+ 10771 1
+ 10765 10834
= 10852 10853
* 17 9954
+ 10855 5
+ 10856 1
+ 10855 8
= 10857 10858
all 10859
spec 23 10741 1943
spec 10860 10757 10861
spec 10854 5 10862
subst 10789 10791 10748 10851 10863
refl 10784
law 10865
subst 10788 10783 10748 10864 10866
+ 10772 1
+ 10763 10852
= 10868 10869
* 17 854
+ 10871 5
+ 10872 1
+ 10871 8
= 10873 10874
all 10875
spec 23 10739 1943
spec 10876 10758 10877
spec 10870 5 10878
subst 10782 10784 10749 10867 10879
refl 10777
law 10881
subst 10781 10776 10749 10880 10882
+ 10773 1
+ 10762 10868
= 10884 10885
+ 10811 1
+ 10740 8
= 10887 10888
all 10889
spec 23 64 1943
spec 10890 10759 10891
spec 10886 5 10892
subst 10775 10777 10750 10883 10893
= 10754 42
= 10753 1
+ 10741 17
+ 64 10897
* 10898 5193
+ 10765 112
+ 10762 10900
* 10901 5249
= 10902 1
+ 64 10739
+ 10904 10758
+ 10762 10763
+ 10906 1
+ 10762 10787
= 10907 10908
spec 10890 10739 10891
spec 10909 10758 10910
* 64 5193
* 10897 5193
+ 10912 10913
* 10762 5249
* 10900 5249
+ 10915 10916
= 10917 1
+ 10904 10913
+ 10906 10916
= 10920 10907
= 10916 1
+ 10741 10744
+ 10923 10745
+ 10765 10768
+ 10925 1
+ 10765 10801
= 10926 10927
spec 10860 10744 10861
spec 10928 10745 10929
* 10741 5193
* 17 5193
+ 10931 10932
* 10765 5249
* 112 5249
+ 10934 10935
= 10936 1
+ 10923 10932
+ 10925 10935
= 10939 10926
= 10935 1
+ 10123 10740
* 112 51
+ 10943 10764
= 10944 10817
spec 53 17 1943
refl 10942
law 10947
subst 10945 10123 17 10946 10948
* 112 289
+ 10943 311
= 10950 10951
* 127 8
+ 4574 4510
= 10953 10954
all 10955
spec 74 17 1943
spec 10956 51 10957
spec 10952 112 10958
subst 10941 10942 10745 10949 10959
refl 10938
law 10961
subst 10940 10932 10745 10960 10962
+ 1 10935
= 10936 10964
= 10934 1
* 10741 51
* 10741 112
+ 10967 10968
* 10765 51
* 10765 127
+ 10970 10971
= 10972 1
+ 10741 10968
+ 10765 10971
= 10975 10794
= 10971 1
* 10740 112
* 1 10978
* 10764 127
* 5 10980
= 10981 59
* 10764 1
* 112 4510
= 10983 10984
all 5135
spec 86 17 1943
spec 10986 112 10987
spec 10985 112 10988
refl 10979
law 10990
subst 10982 10978 10743 10989 10991
* 10765 1
* 5 10983
= 10993 10994
spec 85 10740 5122
spec 10995 112 10996
subst 10977 10979 10744 10992 10997
refl 10974
law 10999
subst 10976 10968 10744 10998 11000
+ 1 10971
= 10972 11002
spec 53 10741 1943
refl 10969
law 11005
subst 11003 10967 10741 11004 11006
subst 10973 10974 10923 11001 11007
* 10765 289
+ 10970 10993
= 11009 11010
* 10855 8
* 10855 5
* 10855 1
+ 11013 11014
= 11012 11015
all 11016
spec 74 10741 1943
spec 11017 51 11018
spec 11011 112 11019
subst 10966 10969 10923 11008 11020
refl 10933
law 11022
subst 10965 10931 10923 11021 11023
subst 10937 10938 10924 10963 11024
* 10900 1
+ 10993 311
= 11026 11027
* 10856 1
+ 11014 59
= 11029 11030
all 11031
spec 80 10741 1943
spec 11032 17 11033
spec 11028 5193 11034
subst 10922 10933 10924 11025 11035
subst 10922 10924 10758 10930 11036
refl 10919
law 11038
subst 10921 10913 10758 11037 11039
+ 1 10916
= 10917 11041
= 10915 1
* 64 51
* 64 112
+ 11044 11045
* 10762 51
* 10762 127
+ 11047 11048
= 11049 1
+ 64 11045
+ 10762 11048
= 11052 10780
* 10762 1
* 5 70
= 11054 11055
spec 85 5 5122
spec 11056 112 11057
refl 11051
law 11059
subst 11053 11045 10739 11058 11060
+ 1 11048
= 11049 11062
spec 53 64 1943
refl 11046
law 11065
subst 11063 11044 64 11064 11066
subst 11050 11051 10904 11061 11067
* 10762 289
+ 11047 11054
= 11069 11070
* 10740 8
* 10740 5
* 10740 1
+ 11073 11074
= 11072 11075
all 11076
spec 74 64 1943
spec 11077 51 11078
spec 11071 112 11079
subst 11043 11046 10904 11068 11080
refl 10914
law 11082
subst 11042 10912 10904 11081 11083
subst 10918 10919 10905 11040 11084
* 10901 1
+ 11054 11026
= 11086 11087
* 10811 1
+ 11074 59
= 11089 11090
all 11091
spec 80 64 1943
spec 11092 10897 11093
spec 11088 5193 11094
subst 10903 10914 10905 11085 11095
subst 10903 10905 10760 10911 11096
* 10898 356
* 10901 618
= 11099 11086
= 618 1
spec 10514 51 10515
= 1 5261
= 5261 1
= 10299 193
add0 112
law 11106
refl 5228
law 11108
subst 11105 4994 112 11107 11109
addS 112 0
law 11111
subst 11104 5228 356 11110 11112
refl 5224
law 11114
subst 11103 5224 356 11113 11115
subst 11101 5224 5193 11102 11116
refl 11098
law 11118
subst 11100 356 5193 11117 11119
* 1 618
= 10753 11121
= 10752 1
+ 64 10741
+ 11124 17
+ 10762 10765
+ 11126 1
+ 10762 10794
= 11127 11128
spec 10890 10741 10891
spec 11129 17 11130
= 10752 5220
= 10751 1
* 1 10804
* 5 25
+ 10762 59
= 11135 11136
spec 73 5 10173
spec 11137 10740 11138
= 10751 59
= 10735 1
= 10735 42
spec 5126 17 5127
refl 502
law 11144
subst 11142 406 10740 11143 11145
subst 11141 10811 10804 10820 11146
refl 505
law 11148
subst 11140 502 10804 11147 11149
subst 11133 11134 11124 11139 11150
refl 506
law 11152
subst 11132 505 11124 11151 11153
subst 11123 11125 10898 11131 11154
refl 507
law 11156
subst 11122 506 10898 11155 11157
subst 10896 11098 10899 11120 11158
subst 10896 10899 10760 11097 11159
refl 508
law 11161
subst 10895 507 10760 11160 11162
subst 10756 10761 10750 10894 11163
subst 10755 508 10750 11164 11162
+ 10744 10804
+ 10741 11166
+ 10739 11167
+ 64 11168
+ 17 11169
+ 17 10764
+ 10768 11171
+ 10765 11172
+ 10763 11173
+ 10762 11174
+ 112 11175
= 11176 1
+ 17 11168
+ 64 11178
+ 112 11174
+ 10762 11180
= 11181 10780
= 11180 1
+ 17 11167
+ 10739 11184
+ 112 11173
+ 10763 11186
= 11187 10787
= 11186 1
+ 17 11166
+ 10741 11190
+ 112 11172
+ 10765 11192
= 11193 10794
= 11192 1
+ 10744 10805
+ 112 11171
+ 10768 11197
= 11198 10801
refl 11196
law 11200
subst 11199 10805 10746 10810 11201
+ 112 10801
+ 10768 113
= 11203 11204
spec 5257 10744 5258
spec 11205 10804 11206
subst 11195 11196 10747 11202 11207
refl 11191
law 11209
subst 11194 11190 10747 11208 11210
+ 112 10794
+ 10765 113
= 11212 11213
spec 5257 10741 5258
spec 11214 11166 11215
subst 11189 11191 10748 11211 11216
refl 11185
law 11218
subst 11188 11184 10748 11217 11219
+ 112 10787
+ 10763 113
= 11221 11222
spec 5257 10739 5258
spec 11223 11167 11224
subst 11183 11185 10749 11220 11225
refl 11179
law 11227
subst 11182 11178 10749 11226 11228
+ 112 10780
+ 10762 113
= 11230 11231
spec 5257 64 5258
spec 11232 11168 11233
subst 11177 11179 10750 11229 11234
= 10737 113
= 10736 1
+ 1 1080
+ 51 11238
* 11239 10804
+ 5 939
+ 51 11241
* 11242 11171
= 11243 1
+ 10739 10923
+ 64 11245
+ 10804 11246
+ 10763 10925
+ 10762 11248
+ 11171 11249
= 11250 1
+ 10744 10740
+ 10741 11252
+ 10739 11253
+ 64 11254
+ 5 11255
+ 10768 10764
+ 10765 11257
+ 10763 11258
+ 10762 11259
+ 17 11260
= 11261 1
+ 5 11254
+ 64 11263
+ 17 11259
+ 10762 11265
= 11266 10780
= 11265 1
+ 5 11253
+ 10739 11269
+ 17 11258
+ 10763 11271
= 11272 10787
= 11271 1
+ 5 11252
+ 10741 11275
+ 17 11257
+ 10765 11277
= 11278 10794
+ 17 10801
+ 10768 25
= 11280 11281
spec 10368 10744 10369
spec 11282 10740 11283
refl 11276
law 11285
subst 11279 11275 11166 11284 11286
+ 17 10794
+ 10765 25
= 11288 11289
spec 10368 10741 10369
spec 11290 11252 11291
subst 11274 11276 11167 11287 11292
refl 11270
law 11294
subst 11273 11269 11167 11293 11295
+ 17 10787
+ 10763 25
= 11297 11298
spec 10368 10739 10369
spec 11299 11253 11300
subst 11268 11270 11168 11296 11301
refl 11264
law 11303
subst 11267 11263 11168 11302 11304
+ 17 10780
+ 10762 25
= 11306 11307
spec 10368 64 10369
spec 11308 11254 11309
subst 11262 11264 11169 11305 11310
+ 10740 11246
+ 5 11312
+ 10764 11249
+ 17 11314
= 11315 25
= 11314 1
+ 10740 11245
+ 64 11318
+ 10764 11248
+ 10762 11320
= 11321 10780
= 11320 1
+ 10740 10923
+ 10739 11324
+ 10764 10925
+ 10763 11326
= 11327 10787
= 11326 1
+ 10740 10744
+ 10741 11330
+ 10764 10768
+ 10765 11332
= 11333 10794
spec 10818 10744 10819
refl 11331
law 11336
subst 11334 11330 11252 11335 11337
+ 10764 10794
+ 10765 10816
= 11339 11340
+ 9954 8
+ 9954 1
+ 5 11343
= 11342 11344
all 11345
spec 34 10740 1943
spec 11346 10741 11347
spec 11341 10744 11348
subst 11329 11331 11253 11338 11349
refl 11325
law 11351
subst 11328 11324 11253 11350 11352
+ 10764 10787
+ 10763 10816
= 11354 11355
spec 11346 10739 11347
spec 11356 10923 11357
subst 11323 11325 11254 11353 11358
refl 11319
law 11360
subst 11322 11318 11254 11359 11361
+ 10764 10780
+ 10762 10816
= 11363 11364
spec 11346 64 11347
spec 11365 11245 11366
subst 11317 11319 11255 11362 11367
refl 11313
law 11369
subst 11316 11312 11255 11368 11370
+ 11171 1
+ 17 10816
= 11372 11373
spec 10027 10740 10028
spec 11374 11246 11375
subst 11251 11313 11256 11371 11376
subst 11251 11256 11169 11311 11377
* 51 10804
* 11238 10804
+ 11379 11380
* 51 11171
* 11241 11171
+ 11382 11383
= 11384 1
+ 10804 11380
+ 11171 11383
= 11387 11372
= 11383 1
+ 10739 10744
+ 11124 11390
+ 10763 10768
+ 11126 11392
= 11393 1
+ 10741 11390
+ 64 11395
+ 10765 11392
+ 10762 11397
= 11398 10780
+ 10765 10787
+ 10763 10794
= 11400 11401
+ 10855 1
+ 5 11403
= 10858 11404
all 11405
spec 34 10741 1943
spec 11406 10739 11407
spec 11402 10744 11408
refl 11396
law 11410
subst 11399 11395 11245 11409 11411
spec 11129 11390 11130
subst 11394 11396 11246 11412 11413
* 1080 10804
+ 11134 11415
* 5 11171
* 939 11171
+ 11417 11418
= 11419 1
+ 11124 11415
+ 11126 11418
= 11422 11127
= 11418 1
* 1080 5
* 1080 10740
+ 11425 11426
* 939 17
* 939 10764
+ 11428 11429
= 11430 1
+ 10739 11426
+ 10763 11429
= 11433 10787
= 11429 1
* 112 10740
* 1 11436
* 127 10764
* 5 11438
= 11439 59
= 11438 1
* 406 112
* 4884 127
= 11443 4435
refl 11442
law 11445
subst 11444 406 10740 11143 11446
= 1 11443
* 4884 1
* 127 311
= 11449 11450
spec 5140 17 5141
spec 11451 112 11452
subst 11448 11442 11436 11453 11446
subst 11441 11442 10978 11447 11454
subst 11441 10978 10743 10989 11455
refl 11437
law 11457
subst 11440 11436 10743 11456 11458
spec 5121 10740 5123
subst 11435 11437 10744 11459 11460
refl 11432
law 11462
subst 11434 11426 10744 11461 11463
+ 1 11429
= 11430 11465
= 11428 1
* 1 148
* 5 146
= 11469 59
spec 5126 5 5127
refl 11468
law 11472
subst 11470 148 1443 11471 11473
spec 5121 5 5123
subst 11467 11468 10739 11474 11475
refl 11427
law 11477
subst 11466 11425 10739 11476 11478
subst 11431 11432 11390 11464 11479
* 939 25
+ 11428 5119
= 11481 11482
* 17 252
* 11484 8
* 11484 5
* 11484 1
+ 11486 11487
= 11485 11488
all 11489
spec 74 1080 1943
spec 11490 5 11491
spec 11483 10740 11492
subst 11424 11427 11390 11480 11493
refl 11421
law 11495
subst 11423 11415 11390 11494 11496
+ 1 11418
= 11419 11498
refl 11416
law 11500
subst 11499 11134 11124 11139 11501
subst 11420 11421 11391 11497 11502
* 11241 1
+ 59 5119
= 11504 11505
spec 79 1080 10199
spec 11506 10804 11507
subst 11389 11416 11391 11503 11508
subst 11389 11391 11246 11414 11509
refl 11386
law 11511
subst 11388 11380 11246 11510 11512
+ 1 11383
= 11384 11514
= 11382 1
* 51 10740
+ 218 11517
* 51 10764
+ 5759 11519
= 11520 1
+ 5 11517
+ 17 11519
= 11523 25
spec 56 10740 1943
refl 11522
law 11526
subst 11524 11517 10740 11525 11527
+ 1 11519
= 11520 11529
spec 56 5 1943
refl 11518
law 11532
subst 11530 218 5 11531 11533
subst 11521 11522 10804 11528 11534
* 51 25
+ 5759 55
= 11536 11537
* 51 8
+ 218 55
= 11539 11540
all 11541
spec 74 51 1943
spec 11542 5 11543
spec 11538 10740 11544
subst 11516 11518 10804 11535 11545
refl 11381
law 11547
subst 11515 11379 10804 11546 11548
subst 11385 11386 11247 11513 11549
* 11242 1
+ 55 11504
= 11551 11552
spec 10288 11238 10289
spec 11553 10804 11554
subst 11244 11381 11247 11550 11555
subst 11244 11247 11169 11378 11556
* 11239 502
* 11242 10735
= 11559 11551
refl 11558
law 11561
subst 11560 502 10804 11147 11562
* 1 10735
= 10736 11564
= 723 1
+ 11238 51
+ 11241 51
= 11568 1
+ 51 1080
+ 1 11570
+ 5 289
+ 51 8
= 11572 11573
spec 34 1 1943
spec 33 51 11575
spec 11574 1080 11576
+ 1080 51
+ 1 11578
+ 939 51
+ 5 11580
= 11581 8
+ 939 1
+ 1 939
= 11583 11584
spec 15 1080 1943
spec 11585 51 11586
refl 11579
law 11588
subst 11582 11578 11570 11587 11589
+ 11241 1
+ 5 11583
= 11591 11592
spec 22 1080 10069
spec 11593 51 11594
subst 11569 11579 11571 11590 11595
subst 11569 11571 11239 11577 11596
s 11238
= 1 11568
+ 11238 0
s 11600
+ 11241 0
s 11602
= 11603 193
add0 11238
law 11605
refl 11601
law 11607
subst 11604 11600 11238 11606 11608
addS 11238 0
law 11610
subst 11569 11601 11598 11609 11611
refl 11567
law 11613
subst 11599 11567 11598 11612 11614
= 723 193
= 625 1
* 5193 1
* 5249 5
= 11619 1
+ 55 311
+ 218 4574
= 11622 1
+ 1 311
+ 5 4574
= 11625 8
refl 11624
law 11627
subst 11626 311 1080 5128 11628
+ 1 4574
= 11622 11630
refl 11621
law 11632
subst 11631 55 1 10670 11633
subst 11623 11624 11238 11629 11634
* 5249 1
+ 55 4510
= 11636 11637
spec 10288 112 10289
spec 11638 1 11639
subst 11620 11621 11238 11635 11640
= 625 64
refl 361
law 11643
subst 11642 356 5193 11117 11644
subst 11617 11618 11238 11641 11645
refl 501
law 11647
subst 11616 361 11238 11646 11648
subst 11566 11598 11567 11615 11649
subst 11566 11567 11239 11597 11650
refl 503
law 11652
subst 11565 501 11239 11651 11653
subst 11237 11558 11240 11563 11654
subst 11237 11240 11169 11557 11655
refl 504
law 11657
subst 11236 503 11169 11656 11658
subst 10738 11170 10750 11235 11659
subst 10738 10750 508 11165 11660
gen 11661
gen 11662
gen 11663
gen 11664
mp 513 10734 11665
intro 11666
imp 480 9501
all 11668
imp 11669 89
all 11670
imp 11671 89
imp 204 11672
all 11673
spec 11673 1 1943
spec 92 1 1943
mp 92 11675 11676
intro 11677
imp 360 9501
all 11679
imp 11680 89
all 11681
imp 11682 89
imp 436 11683
imp 11673 11684
all 11685
= 7 0
imp 11687 89
all 11688
imp 11689 89
imp 11690 491
all 11691
imp 11692 89
all 11693
imp 11694 89
imp 97 11695
ind 11673
* 6 112
s 11698
* 11699 1
* 238 0
s 11701
= 11700 11702
imp 11703 89
all 11704
imp 11705 89
imp 11690 11706
all 11707
spec 11693 0 1943
spec 181 1 1943
imp 97 186
imp 236 11711
imp 108 5866
imp 1359 11713
all 11714
spec 125 193 1943
spec 11715 0 11716
spec 11712 1 11717
mp 11690 11718 1943
mp 97 11719 2782
mp 180 11710 11720
intro 11721
dne 11722
intro 11723
gen 11724
mp 11708 11709 11725
intro 11726
intro 11727
mp 11696 11697 11728
spec 8702 5 8703
mp 102 11730 8705
mp 436 11731 1943
mp 204 1943 11732
= 7 618
imp 11734 89
all 11735
imp 11736 89
* 8203 17
s 11738
= 9511 11739
imp 11740 89
all 11741
imp 11742 89
imp 11737 11743
all 11744
imp 11745 89
all 11746
imp 11747 89
* 441 5
= 11749 9700
imp 11750 89
all 11751
imp 11752 89
imp 11753 89
all 11754
= 113 112
imp 11756 89
all 11757
imp 11758 89
* 571 5
= 11760 9711
imp 11761 89
all 11762
imp 11763 89
imp 11764 89
all 11765
imp 11766 89
imp 9492 11767
imp 2441 11768
imp 8201 11769
imp 1263 11770
imp 1698 8247
imp 302 11772
all 11773
* 742 5
s 9736
= 11775 11776
imp 11777 89
all 11778
imp 11779 89
imp 11780 89
all 11781
imp 11782 89
imp 436 11783
imp 1981 11784
imp 11774 11785
imp 2013 11786
all 11787
= 59 747
imp 11789 89
all 11790
imp 11791 89
imp 421 11792
imp 302 11793
all 11794
* 775 5
* 7485 1
s 11797
= 11796 11798
imp 11799 89
all 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
imp 436 11805
imp 432 11806
imp 11795 11807
imp 2103 11808
all 11809
all 11810
spec 457 112 1943
spec 11811 17 11812
spec 11788 17 11813
spec 11771 5 11814
mp 417 11815 1943
mp 428 11816 1943
spec 92 17 1943
mp 11759 11817 11818
mp 797 11819 1943
= 7 620
imp 11821 89
all 11822
imp 11823 89
* 9841 17
s 11825
= 9869 11826
imp 11827 89
all 11828
imp 11829 89
imp 11824 11830
all 11831
imp 11832 89
all 11833
imp 11834 89
= 7 846
imp 11836 89
all 11837
imp 11838 89
* 8452 1
* 8483 17
s 11841
= 11840 11842
imp 11843 89
all 11844
imp 11845 89
imp 11839 11846
all 11847
imp 11848 89
all 11849
imp 11850 89
* 127 11826
+ 11852 17
* 9841 11853
s 11854
= 9869 11855
imp 11856 89
all 11857
imp 11858 89
imp 11824 11859
all 11860
* 17 9700
+ 11862 1
spec 11849 11863 1943
* 775 1
= 11865 5
imp 11866 89
all 11867
imp 11868 89
s 9946
* 9560 11870
* 112 11870
+ 11872 5
* 8203 11873
s 11874
= 1 11855
* 9841 1
s 11877
* 127 11878
+ 11879 1
* 9841 11880
s 11881
* 9843 11878
= 11882 11883
* 8483 1
s 11885
* 5 11886
+ 11887 1
* 8483 11888
s 11889
* 8483 5
s 11891
* 11892 11886
= 11890 11893
all 11894
spec 468 8203 1943
spec 11895 112 11896
spec 11884 5 11897
refl 11875
law 11899
subst 11876 11875 11871 11898 11900
= 1 127
imp 11902 89
* 9843 11826
= 9869 11904
imp 11905 89
all 11906
imp 11907 89
* 8483 252
s 11909
= 11865 11910
imp 11911 89
all 11912
imp 11913 89
* 11910 5
= 11865 11915
imp 11916 89
all 11917
imp 11918 89
imp 11914 11919
= 9793 17
imp 11921 89
all 11922
imp 11923 89
= 9793 69
imp 11925 89
all 11926
imp 11927 89
imp 11924 11928
all 11929
* 193 569
s 11931
spec 322 11932 1943
spec 11930 9560 11933
spec 11920 11870 11934
= 7 252
imp 11936 89
all 11937
imp 11938 89
= 11840 11910
imp 11940 89
all 11941
imp 11942 89
imp 2951 11943
spec 11944 1 1943
spec 209 127 9447
spec 325 1 1943
spec 324 127 11947
mp 11824 11948 1943
mp 1333 11946 11949
mp 11903 11950 1943
mp 11939 11945 11951
mp 9873 11935 11952
mp 11908 1943 11953
intro 11954
* 8483 112
s 11956
* 11910 11957
= 11840 11958
imp 11959 89
all 11960
imp 11961 89
subst 2963 1 127 1943 3066
* 846 747
s 11964
* 11965 1
= 11966 5
imp 11967 89
all 11968
imp 11969 89
* 11870 9560
= 1 11904
* 9843 1
* 1 9843
= 11973 11974
spec 66 9560 1943
spec 11975 11870 11976
refl 11871
law 11978
subst 11972 11871 11971 11977 11979
* 7455 1
= 11981 11826
imp 11982 89
all 11983
imp 11984 89
= 11966 11957
imp 11986 89
all 11987
imp 11988 89
* 11957 5
= 11966 11990
imp 11991 89
all 11992
imp 11993 89
imp 11989 11994
* 2021 780
s 11996
* 11997 1
= 11998 17
imp 11999 89
all 12000
imp 12001 89
= 11998 69
imp 12003 89
all 12004
imp 12005 89
imp 12002 12006
all 12007
spec 322 7426 1943
spec 12008 11870 12009
spec 11995 9560 12010
* 7426 17
= 12012 11870
spec 11983 17 1943
mp 12013 12014 1943
intro 12015
mp 11985 12011 12016
subst 11970 11971 11871 11980 12017
subst 11962 127 1 11963 12018
mp 11908 1943 12019
intro 12020
mp 11903 11955 12021
intro 12022
dne 12023
subst 11869 11871 11875 11901 12024
intro 12025
gen 12026
mp 11861 11864 12027
intro 12028
mp 11851 1943 12029
intro 12030
gen 12031
mp 11752 1943 12032
intro 12033
dne 12034
mp 11835 1943 12035
intro 12036
gen 12037
mp 11755 11820 12038
intro 12039
dne 12040
mp 11748 1943 12041
intro 12042
gen 12043
mp 11671 11733 12044
intro 12045
dne 12046
intro 12047
intro 12048
gen 12049
mp 11686 11729 12050
mp 11674 11678 12051
intro 12052
intro 12053
gen 12054
gen 12055
mp 500 11667 12056
intro 12057
s 148
* 17 12059
+ 12060 5
* 112 12061
s 12062
= 12063 1
* 17 17
* 5 12065
* 1 12066
+ 6393 10762
+ 12067 12068
+ 51 12069
s 406
* 12071 12059
= 1 12072
= 12072 1
+ 51 10762
+ 51 6393
* 12075 12076
+ 51 10740
+ 51 1443
* 12078 12079
= 12080 1
+ 12067 10762
+ 12076 12082
* 5 10743
+ 12084 10740
+ 12079 12085
= 12086 1
+ 6393 12082
+ 51 12088
+ 1443 12085
+ 51 12090
= 12091 289
+ 12084 1
+ 1443 12093
+ 1443 1
+ 12084 12095
= 12094 12096
+ 6562 8
+ 6562 1
+ 5 12099
= 12098 12100
all 12101
spec 34 6393 1943
spec 12102 12067 12103
spec 12097 10762 12104
refl 12089
law 12106
subst 12092 12088 12069 12105 12107
+ 12079 1
+ 51 12095
= 12109 12110
+ 10284 1
= 12112 11573
all 12113
spec 23 51 1943
spec 12114 6393 12115
spec 12111 12082 12116
subst 12087 12089 12070 12108 12117
* 51 12076
* 10762 12076
+ 12119 12120
* 51 12079
* 10740 12079
+ 12122 12123
= 12124 1
+ 12076 12120
+ 12079 12123
= 12127 12109
= 12123 1
+ 10762 12067
+ 10740 1
+ 1 10740
= 12131 12132
spec 15 10762 1943
spec 12133 12067 12134
* 10762 6393
+ 11047 12136
* 10740 51
* 10740 1443
+ 12138 12139
= 12140 1
+ 10762 12136
+ 10740 12139
= 12143 12131
= 12139 1
* 1 12065
* 5 12146
* 5 10742
* 17 12148
= 12149 1
* 64 12065
spec 11056 12065 11057
* 59 12065
* 69 10742
* 1 10742
= 12154 12155
= 70 6393
spec 66 5 1943
spec 12157 1 12158
refl 12153
law 12160
subst 12156 59 64 12159 12161
= 1 12154
* 148 1
* 112 59
= 12164 12165
all 12166
spec 86 5 1943
spec 12167 1 12168
spec 84 12065 12169
subst 12163 12153 12147 12170 12161
subst 12150 12153 12151 12162 12171
subst 12150 12151 12067 12152 12172
* 17 6393
* 5 12174
* 112 1443
* 17 12176
= 12177 70
= 12176 1
* 6393 17
* 1443 1
* 5 311
= 12181 12182
spec 85 17 5122
spec 12183 17 12184
* 70 17
* 148 112
= 12187 1080
= 311 1080
spec 66 17 1943
spec 12189 1 12190
refl 12186
law 12192
subst 12188 70 6393 12191 12193
= 1 12187
spec 10986 1 10987
spec 12166 17 12196
subst 12195 12186 12174 12197 12193
subst 12179 12186 12180 12194 12198
subst 12179 12180 12146 12185 12199
refl 12175
law 12201
subst 12178 12174 12146 12200 12202
* 17 311
= 11074 12204
spec 12167 17 12168
spec 12205 6393 12206
subst 12145 12175 12147 12203 12207
subst 12145 12147 12067 12173 12208
refl 12142
law 12210
subst 12144 12136 12067 12209 12211
+ 1 12139
= 12140 12213
spec 53 10762 1943
refl 12137
law 12216
subst 12214 11047 10762 12215 12217
subst 12141 12142 12130 12212 12218
* 10740 289
+ 12138 11074
= 12220 12221
* 10764 8
* 10764 5
+ 12224 10983
= 12223 12225
all 12226
spec 74 10762 1943
spec 12227 51 12228
spec 12222 6393 12229
subst 12129 12137 12130 12219 12230
subst 12129 12130 12082 12135 12231
refl 12126
law 12233
subst 12128 12120 12082 12232 12234
+ 1 12123
= 12124 12236
= 12122 1
* 51 51
* 51 6393
+ 12239 12240
* 51 1443
+ 12239 12242
= 12243 1
+ 51 12240
+ 51 12242
= 12246 289
spec 56 6393 1943
refl 12245
law 12249
subst 12247 12240 6393 12248 12250
+ 1 12242
= 12243 12252
spec 56 51 1943
refl 12241
law 12255
subst 12253 12239 51 12254 12256
subst 12244 12245 12076 12251 12257
* 51 289
+ 12239 55
= 12259 12260
spec 11542 51 11543
spec 12261 6393 12262
subst 12238 12241 12076 12258 12263
refl 12121
law 12265
subst 12237 12119 12076 12264 12266
subst 12125 12126 12083 12235 12267
* 12078 1
+ 55 11074
= 12269 12270
spec 10288 10762 10289
spec 12271 12076 12272
subst 12081 12121 12083 12268 12273
subst 12081 12083 12070 12118 12274
* 12075 459
* 12078 12059
= 12277 12269
= 12059 1
+ 6393 51
+ 1 1443
= 12095 12281
spec 15 6393 1943
spec 12282 51 12283
s 6393
+ 1443 51
= 1 12286
= 12286 1
+ 6393 0
s 12289
+ 1443 0
s 12291
= 12292 193
add0 6393
law 12294
refl 12290
law 12296
subst 12293 12289 6393 12295 12297
addS 6393 0
law 12299
subst 12288 12290 12285 12298 12300
refl 12280
law 12302
subst 12287 12280 12285 12301 12303
= 12059 193
refl 459
law 12306
subst 12305 70 6393 12191 12307
subst 12279 12285 12280 12304 12308
subst 12279 12280 12076 12284 12309
refl 12276
law 12311
subst 12278 459 12076 12310 12312
* 1 12059
= 12072 12314
= 12071 1
+ 10762 51
spec 12133 51 12134
s 10762
+ 10740 51
= 1 12320
= 12320 1
+ 10762 0
s 12323
+ 10740 0
s 12325
= 12326 193
add0 10762
law 12328
refl 12324
law 12330
subst 12327 12323 10762 12329 12331
addS 10762 0
law 12333
subst 12322 12324 12319 12332 12334
refl 12317
law 12336
subst 12321 12317 12319 12335 12337
= 12071 193
spec 12189 5 12190
refl 464
law 12341
subst 12339 69 10762 12340 12342
subst 12316 12319 12317 12338 12343
subst 12316 12317 12075 12318 12344
refl 465
law 12346
subst 12315 464 12075 12345 12347
subst 12074 12276 12077 12313 12348
subst 12074 12077 12070 12275 12349
subst 12073 465 12070 12350 12347
+ 12069 51
+ 1443 10740
+ 12084 12353
+ 12354 51
= 12355 1
+ 51 12068
+ 12067 12357
+ 12084 289
+ 51 12093
= 12359 12360
* 17 10767
+ 12362 8
+ 12362 1
+ 5 12364
= 12363 12365
all 12366
spec 34 12067 1943
spec 12367 51 12368
spec 12361 12068 12369
+ 12068 51
+ 12067 12371
+ 12353 51
+ 12084 12373
= 12374 12093
= 12373 1
+ 6393 12075
+ 1443 289
= 12378 12110
spec 12102 51 12103
spec 12379 10762 12380
+ 6393 12317
+ 1443 12320
= 12383 12095
refl 12382
law 12385
subst 12384 12317 12075 12318 12386
+ 12353 1
+ 1443 12131
= 12388 12389
+ 6562 5
+ 12391 1
= 12392 12098
all 12393
spec 23 6393 1943
spec 12394 10762 12395
spec 12390 51 12396
subst 12376 12382 12377 12387 12397
subst 12376 12377 12357 12381 12398
refl 12372
law 12400
subst 12375 12371 12357 12399 12401
+ 12354 1
+ 12084 12388
= 12403 12404
+ 12362 5
+ 12406 1
= 12407 12363
all 12408
spec 23 12067 1943
spec 12409 12068 12410
spec 12405 51 12411
subst 12356 12372 12358 12402 12412
subst 12356 12358 12070 12370 12413
s 12069
= 1 12355
+ 12069 0
s 12417
+ 12354 0
s 12419
= 12420 193
add0 12069
law 12422
refl 12418
law 12424
subst 12421 12417 12069 12423 12425
addS 12069 0
law 12427
subst 12356 12418 12415 12426 12428
refl 12352
law 12430
subst 12416 12352 12415 12429 12431
= 12063 193
= 12062 1
* 1 10762
+ 12435 5
+ 1 12436
* 17 12437
* 5 10740
+ 12439 17
+ 5 12440
* 112 12441
= 12442 1
* 17 12436
+ 70 12444
* 112 12440
+ 148 12446
= 12447 1
+ 6393 12444
+ 1443 12446
= 12450 12095
= 12446 1
* 17 12435
+ 12453 69
* 112 12439
+ 12455 406
= 12456 1
+ 12067 69
+ 12084 406
= 12459 12093
refl 12458
law 12461
subst 12460 69 10762 12340 12462
+ 1 406
= 12456 12464
= 12455 1
* 17 10762
* 1 12467
* 5 11436
= 12469 59
= 11436 1
* 10762 17
spec 12205 17 12206
* 69 17
= 11442 1080
refl 12474
law 12476
subst 12475 69 10762 12340 12477
= 1 11442
* 406 1
* 112 70
= 12480 12481
spec 10986 5 10987
spec 12482 17 12483
subst 12479 12474 12467 12484 12477
subst 12471 12474 12472 12478 12485
subst 12471 12472 12066 12473 12486
refl 12468
law 12488
subst 12470 12467 12066 12487 12489
* 6393 10762
spec 12183 10762 12184
* 70 10762
* 148 10740
= 12494 10741
refl 12493
law 12496
subst 12495 70 6393 12191 12497
= 1 12494
spec 12166 10762 12196
subst 12499 12493 12453 12500 12497
subst 12466 12493 12491 12498 12501
subst 12466 12491 12468 12492 12502
subst 12466 12468 12067 12490 12503
refl 12454
law 12505
subst 12465 12453 12067 12504 12506
subst 12457 12458 12082 12463 12507
+ 12439 1
* 112 12509
+ 12455 311
= 12510 12511
spec 10956 12435 10957
spec 12512 5 12513
subst 12452 12454 12082 12508 12514
refl 12449
law 12516
subst 12451 12444 12082 12515 12517
+ 1 12446
= 12447 12519
refl 12445
law 12521
subst 12520 70 6393 12191 12522
subst 12448 12449 12088 12518 12523
spec 10956 1 10957
spec 10136 12436 12525
subst 12443 12445 12088 12524 12526
subst 12443 12088 12069 12105 12527
= 12062 311
= 12061 1
+ 12436 1
+ 12440 5
= 12532 1
+ 12435 13
+ 12439 8
+ 5 12509
= 12535 12536
* 17 10764
+ 12538 8
+ 12538 1
+ 5 12540
= 12539 12541
all 12542
spec 34 12435 1943
spec 12543 1 12544
spec 12537 5 12545
+ 12435 8
+ 12439 18
= 12548 12509
refl 12547
law 12550
subst 12549 8 13 10326 12551
+ 12440 1
+ 12439 25
= 12553 12554
+ 12538 5
+ 12556 1
= 12557 12539
all 12558
spec 23 12435 1943
spec 12559 5 12560
spec 12555 1 12561
subst 12533 12547 12534 12552 12562
subst 12533 12534 12437 12546 12563
= 12061 13
= 12060 1
* 5 12076
* 17 12079
= 12568 1
+ 5 12435
spec 9470 12435 9471
* 5 6393
+ 10120 12572
* 17 1443
+ 10123 12574
= 12575 1
+ 5 12572
+ 17 12574
= 12578 25
= 12574 1
* 64 17
spec 11056 17 11057
* 59 17
* 69 112
= 12584 1080
refl 12583
law 12586
subst 12585 59 64 12159 12587
= 1 12584
spec 84 17 12169
subst 12589 12583 12572 12590 12587
subst 12580 12583 12581 12588 12591
subst 12580 12581 12435 12582 12592
refl 12577
law 12594
subst 12579 12572 12435 12593 12595
+ 1 12574
= 12575 12597
refl 12573
law 12599
subst 12598 10120 5 4961 12600
subst 12576 12577 12570 12596 12601
spec 10152 6393 10153
subst 12569 12573 12570 12602 12603
subst 12569 12570 12436 12571 12604
= 12060 70
refl 460
law 12607
subst 12606 459 12076 12310 12608
subst 12566 12567 12436 12605 12609
refl 461
law 12611
subst 12565 460 12436 12610 12612
subst 12530 12531 12437 12564 12613
refl 462
law 12615
subst 12529 461 12437 12614 12616
subst 12434 12438 12069 12528 12617
refl 463
law 12619
subst 12433 462 12069 12618 12620
subst 12064 12415 12352 12432 12621
subst 12064 12352 12070 12414 12622
subst 12064 12070 465 12351 12623
gen 12624
gen 12625
gen 12626
mp 469 12058 12627
intro 12628
* 6804 5
* 7426 1
s 12631
= 12630 12632
imp 12633 89
all 12634
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
= 58 252
imp 12640 89
all 12641
spec 8200 193 1943
spec 293 1 1943
mp 293 12643 12644
imp 692 186
imp 8051 12646
spec 11715 17 11716
spec 12647 112 12648
+ 193 5
= 12650 17
spec 478 5 1943
+ 6 17
= 12653 1
+ 51 13
+ 168 5
= 1 12656
= 12656 1
+ 5191 5
= 12659 1
+ 51 18
= 12661 289
refl 11573
law 12663
subst 12662 8 13 10326 12664
+ 5191 1
+ 51 25
= 12666 12667
spec 12114 5 12115
spec 12668 1 12669
subst 12660 11573 12655 12665 12670
= 12656 13
= 168 1
+ 5 51
spec 9470 51 9471
= 1 5219
= 5219 1
+ 5 0
s 12678
= 5227 193
add0 5
law 12681
refl 12679
law 12683
subst 12680 12678 5 12682 12684
addS 5 0
law 12686
subst 12677 12679 6 12685 12687
refl 12674
law 12689
subst 12676 12674 6 12688 12690
subst 12673 12674 10284 12675 12691
refl 7
law 12693
subst 12672 6 10284 12692 12694
subst 12658 12112 12655 12671 12695
subst 12657 7 12655 12696 12694
+ 289 5
spec 12114 1 12115
spec 12113 5 12699
= 12653 42
= 6 1
+ 1 51
spec 15 1 1943
spec 14 51 12704
= 1 12674
= 12674 1
+ 1 0
s 12708
= 12679 193
add0 1
law 12711
refl 12709
law 12713
subst 12710 12708 1 12712 12714
addS 1 0
law 12716
subst 12707 12709 193 12715 12717
refl 12703
law 12719
subst 12706 12703 193 12718 12720
subst 12702 12703 289 12705 12721
refl 12650
law 12723
subst 12701 193 289 12722 12724
subst 12654 12698 12655 12700 12725
subst 12654 12655 7 12697 12726
subst 12654 7 17 1943 12727
mp 12651 12652 12728
intro 12729
mp 480 12649 12730
mp 2836 12731 1943
mp 9492 12645 12732
* 8342 5
s 11981
= 12734 12735
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
all 12740
imp 12741 89
* 6804 1
* 6803 6803
* 6803 12744
s 12745
= 12743 12746
imp 12747 89
all 12748
= 289 6803
imp 12750 89
all 12751
imp 12752 89
spec 404 437 1943
= 289 625
imp 12755 89
all 12756
imp 12757 89
imp 302 12758
imp 9648 12759
spec 309 168 1943
spec 12760 252 12761
mp 9644 12762 9679
mp 2013 12763 1943
mp 12753 12754 12764
* 620 747
s 12766
* 12767 5
s 11966
= 12768 12769
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
all 12774
imp 12775 89
* 618 17
* 618 8341
* 12777 12778
+ 12779 5
* 8342 12780
= 12781 12735
imp 12782 89
all 12783
imp 12784 89
* 356 6803
* 2998 12786
+ 12787 1
spec 12774 12788 1943
* 6804 12788
* 7426 12787
s 12791
= 12790 12792
spec 12783 12787 1943
= 12781 1
* 6804 12787
+ 12796 12743
* 8342 12779
+ 12798 12734
= 12799 1
+ 12796 12746
* 8341 8341
* 8341 12802
s 12803
+ 12798 12804
= 12805 1
* 570 12787
s 12807
+ 12796 12808
* 7364 12779
s 12810
+ 12798 12811
= 12812 1
+ 6804 570
* 12814 12787
s 12815
+ 8342 7364
* 12817 12779
s 12818
* 1 12779
s 12820
= 12819 12821
= 1 7455
= 7455 1
+ 356 168
* 12825 569
s 12826
+ 618 356
* 12828 576
s 12829
= 12830 1
+ 6803 570
s 12832
= 1 12817
+ 8342 1
+ 8341 1
s 12836
= 12835 12837
spec 11 6803 1943
spec 12838 570 12839
refl 12814
law 12841
subst 12834 12814 12833 12840 12842
= 12830 193
* 12828 1
+ 628 361
= 12845 12846
+ 620 5
* 12848 1
+ 8931 59
= 12849 12850
all 12851
spec 80 356 1943
spec 12852 168 12853
spec 12847 569 12854
refl 12827
law 12856
subst 12844 12826 12832 12855 12857
subst 12831 12833 12814 12843 12858
s 3531
= 7455 12860
+ 356 17
s 12862
= 1 12828
addS 356 17
law 12865
refl 12825
law 12867
subst 12864 12825 12863 12866 12868
= 620 193
+ 618 112
= 1 12871
refl 12862
law 12873
subst 12872 12862 127 1943 12874
refl 618
law 12876
subst 12870 127 12862 12875 12877
subst 10295 12863 12825 12869 12878
refl 7426
law 12880
subst 12861 618 12825 12879 12881
subst 12824 12827 12814 12859 12882
subst 12823 7426 12814 12883 12881
refl 12816
law 12885
subst 12822 12814 7426 12884 12886
+ 12796 12807
s 12888
+ 12798 12810
s 12890
= 12891 193
= 1 12818
* 12817 1
* 8342 1
* 7364 1
+ 12895 12896
= 12894 12897
+ 12767 5
* 12899 1
* 12767 1
+ 12901 59
= 12900 12902
all 12903
spec 80 6804 1943
spec 12904 570 12905
spec 12898 12787 12906
refl 12815
law 12908
subst 12893 12815 12888 12907 12909
refl 12889
law 12911
subst 12892 12888 12815 12910 12912
addS 12796 12807
law 12914
subst 12813 12889 12816 12913 12915
subst 12813 12816 12792 12887 12916
+ 12798 193
= 12805 12918
= 1 12810
= 12810 1
* 168 2998
* 569 12786
* 12922 12923
* 576 12778
* 1 12925
= 12926 12803
* 356 12777
= 1 12928
= 12928 1
* 168 5
* 356 12931
* 356 17
* 618 12933
= 12934 628
refl 12932
law 12936
subst 12935 12931 569 1943 12937
+ 12439 1443
+ 10762 12939
+ 5 12940
= 1 12934
= 12934 1
+ 5 10762
* 5193 12944
* 5249 10745
= 12946 1
+ 12944 12939
+ 10745 1
+ 17 12131
= 12949 12950
spec 10027 10762 10028
spec 12951 12939 12952
* 51 12944
* 112 12944
+ 12954 12955
* 51 10745
* 127 10745
+ 12957 12958
= 12959 1
+ 12944 12955
+ 10745 12958
= 12962 12949
= 12958 1
+ 1443 12439
+ 1 6562
= 12099 12966
spec 15 1443 1943
spec 12967 12439 12968
* 112 10762
+ 148 12970
* 127 10740
+ 146 12972
= 12973 1
+ 1443 12970
+ 6562 12972
= 12976 12099
= 12972 1
* 5 406
* 17 4884
= 12980 70
refl 12979
law 12982
subst 12981 406 10740 11143 12983
* 1443 17
* 6562 1
* 17 4510
= 12986 12987
spec 12167 112 12168
spec 12988 17 12989
* 148 17
* 146 112
= 12992 1080
refl 12991
law 12994
subst 12993 148 1443 11471 12995
= 1 12992
* 146 1
* 127 70
= 12998 12999
spec 5140 5 5141
spec 13000 17 13001
subst 12997 12991 12970 13002 12995
subst 12978 12991 12985 12996 13003
subst 12978 12985 12979 12990 13004
subst 12978 12979 12439 12984 13005
refl 12975
law 13007
subst 12977 12970 12439 13006 13008
+ 1 12972
= 12973 13010
refl 12971
law 13012
subst 13011 148 1443 11471 13013
subst 12974 12975 12965 13009 13014
* 127 25
+ 146 4510
= 13016 13017
* 252 8
+ 5136 4515
= 13019 13020
all 13021
spec 74 112 1943
spec 13022 5 13023
spec 13018 10762 13024
subst 12964 12971 12965 13015 13025
subst 12964 12965 12939 12969 13026
refl 12961
law 13028
subst 12963 12955 12939 13027 13029
+ 1 12958
= 12959 13031
= 12957 1
* 51 10762
+ 218 13034
+ 5759 11517
= 13036 1
+ 5 13034
+ 17 11517
= 13039 25
spec 56 10762 1943
refl 13038
law 13042
subst 13040 13034 10762 13041 13043
+ 1 11517
= 13036 13045
refl 13035
law 13047
subst 13046 218 5 11531 13048
subst 13037 13038 12944 13044 13049
spec 11538 10762 11544
subst 13033 13035 12944 13050 13051
refl 12956
law 13053
subst 13032 12954 12944 13052 13054
subst 12960 12961 12948 13030 13055
spec 11638 12944 11639
subst 12947 12956 12948 13056 13057
subst 12947 12948 12941 12953 13058
* 5193 12931
* 5249 12933
= 13061 11636
= 12933 1
* 5191 5
* 5193 17
= 13065 1
+ 218 69
+ 5759 406
= 13068 1
+ 5 69
+ 17 406
= 13071 25
refl 13070
law 13073
subst 13072 69 10762 12340 13074
= 13068 12464
refl 13067
law 13077
subst 13076 218 5 11531 13078
subst 13069 13070 12944 13075 13079
= 11618 11621
spec 10288 17 10289
spec 13081 5 13082
subst 13066 13067 12944 13080 13083
= 12933 6393
refl 12931
law 13086
subst 13085 168 5191 5239 13087
subst 13063 13064 12944 13084 13088
refl 13060
law 13090
subst 13062 12931 12944 13089 13091
* 1 12933
= 12934 13093
subst 13094 356 5193 11117 12937
subst 12943 13060 12945 13092 13095
subst 12943 12945 12941 13059 13096
subst 12942 12932 12941 13097 12937
+ 5 1443
* 5191 13099
+ 17 6562
* 5193 13101
= 13102 1
+ 10762 12439
+ 13099 13104
+ 10740 12538
+ 13101 13106
= 13107 1
+ 1443 13104
+ 5 13109
+ 6562 13106
+ 17 13111
= 13112 25
= 13111 1
+ 10762 12965
+ 6562 12538
+ 10740 13116
= 13117 12131
refl 13115
law 13119
subst 13118 12965 12939 12969 13120
+ 6562 12131
+ 10740 12099
= 13122 13123
+ 854 8
+ 854 1
+ 5 13126
= 13125 13127
all 13128
spec 34 1443 1943
spec 13129 10762 13130
spec 13124 12439 13131
subst 13114 13115 12940 13121 13132
refl 13110
law 13134
subst 13113 13109 12940 13133 13135
+ 13101 1
+ 17 12099
= 13137 13138
spec 10027 1443 10028
spec 13139 13104 13140
subst 13108 13110 12941 13136 13141
* 51 13099
* 17 13099
+ 13143 13144
* 51 13101
* 112 13101
+ 13146 13147
= 13148 1
+ 13099 13144
+ 13101 13147
= 13151 13137
= 13147 1
+ 69 12574
* 112 6562
+ 406 13155
= 13156 1
+ 10762 12574
+ 10740 13155
= 13159 12131
= 13155 1
* 10762 112
spec 12205 112 12206
* 406 127
= 13164 4435
refl 12584
law 13166
subst 13165 69 10762 12340 13167
= 1 13164
spec 12482 112 12483
subst 13169 12584 12574 13170 13167
subst 13161 12584 13162 13168 13171
subst 13161 13162 12439 13163 13172
refl 13158
law 13174
subst 13160 12574 12439 13173 13175
+ 1 13155
= 13156 13177
refl 13154
law 13179
subst 13178 69 10762 12340 13180
subst 13157 13158 13104 13176 13181
* 112 25
+ 406 311
= 13183 13184
spec 10956 5 10957
spec 13185 1443 13186
subst 13153 13154 13104 13182 13187
refl 13150
law 13189
subst 13152 13144 13104 13188 13190
+ 1 13147
= 13148 13192
= 13146 1
+ 218 12242
* 51 6562
+ 5759 13196
= 13197 1
+ 5 12242
+ 17 13196
= 13200 25
spec 56 1443 1943
refl 13199
law 13203
subst 13201 12242 1443 13202 13204
+ 1 13196
= 13197 13206
refl 13195
law 13208
subst 13207 218 5 11531 13209
subst 13198 13199 13099 13205 13210
spec 11538 1443 11544
subst 13194 13195 13099 13211 13212
refl 13145
law 13214
subst 13193 13143 13099 13213 13215
subst 13149 13150 13105 13191 13216
spec 13081 13099 13082
subst 13103 13145 13105 13217 13218
subst 13103 13105 12941 13142 13219
* 5191 2998
* 5193 12777
= 13222 11618
= 12777 1
* 5193 5
* 5249 17
= 13226 1
+ 218 148
+ 5759 146
= 13229 1
+ 5 148
+ 17 146
= 13232 25
refl 13231
law 13234
subst 13233 148 1443 11471 13235
+ 1 146
= 13229 13237
refl 13228
law 13239
subst 13238 218 5 11531 13240
subst 13230 13231 13099 13236 13241
spec 11638 5 11639
subst 13227 13228 13099 13242 13243
= 12777 6393
refl 2998
law 13246
subst 13245 356 5193 11117 13247
subst 13224 13225 13099 13244 13248
refl 13221
law 13250
subst 13223 2998 13099 13249 13251
* 1 12777
= 12928 13253
refl 12922
law 13255
subst 13254 168 5191 5239 13256
subst 12930 13221 13100 13252 13257
subst 12930 13100 12941 13220 13258
subst 12930 12941 12932 13098 13259
subst 12930 12932 6803 12938 13260
subst 12929 12922 6803 13261 13256
* 8341 1
= 13263 12803
= 1 12925
= 12925 1
* 569 356
* 13267 6803
* 576 618
* 13269 8341
* 1 8341
= 13270 13271
* 576 1
= 13273 3531
spec 66 569 1943
spec 13274 356 13275
refl 13268
law 13277
subst 13272 13267 6803 13276 13278
= 1 13270
* 13269 1
* 576 628
= 13281 13282
* 747 5
* 13284 1
* 747 59
= 13285 13286
all 13287
spec 86 569 1943
spec 13288 356 13289
spec 13283 6803 13290
subst 13280 13268 12923 13291 13278
subst 13266 13268 12744 13279 13292
refl 12923
law 13294
subst 13265 12923 12744 13293 13295
refl 12745
law 13297
subst 13264 12744 12923 13296 13298
subst 12927 6803 12922 13262 13299
* 12777 1
* 7364 13301
* 12928 13273
= 13302 13303
* 7410 59
* 747 1
* 625 13306
= 13305 13307
all 13308
* 5673 59
* 1053 70
= 13310 13311
all 13312
all 13313
spec 412 168 1943
spec 13314 569 13315
spec 13309 2998 13316
spec 13304 12786 13317
subst 12921 12924 12745 13300 13318
refl 12807
law 13320
subst 12920 12807 12745 13319 13321
refl 12801
law 13323
subst 12919 12745 12807 13322 13324
subst 12806 12809 12792 12917 13325
+ 12798 1
= 12799 13327
refl 12797
law 13329
subst 13328 12743 12746 1943 13330
subst 12800 12801 12792 13326 13331
+ 12779 1
* 8342 13333
+ 12798 12895
= 13334 13335
* 12767 8
+ 12768 12901
= 13337 13338
all 13339
spec 74 6804 1943
spec 13340 12787 13341
spec 13336 1 13342
subst 12795 12797 12792 13332 13343
mp 12793 12794 13344
intro 13345
mp 12785 12789 13346
intro 13347
mp 12776 1943 13348
intro 13349
gen 13350
mp 12749 12765 13351
intro 13352
dne 13353
mp 12742 1943 13354
intro 13355
gen 13356
mp 12642 12733 13357
intro 13358
dne 13359
mp 12639 1943 13360
intro 13361
gen 13362
mp 435 1943 13363
intro 13364
dne 13365
intro 13366
intro 13367
intro 13368
intro 13369
gen 13370
gen 13371
gen 13372
gen 13373
mp 458 12629 13374
intro 13375
* 4884 69
= 13377 1
* 112 83
* 112 69
* 127 13380
= 13381 1
* 112 11055
* 146 148
= 1 13384
spec 13000 70 13001
refl 408
law 13387
subst 13385 408 13383 13386 13388
= 13381 4510
= 13380 1
* 17 148
= 1 13392
= 13392 1
= 13392 70
refl 11055
law 13396
subst 13395 70 6393 12191 13397
subst 13394 12572 12435 12593 13398
subst 13393 11055 12435 13399 13397
* 17 64
= 12970 1
* 1 69
= 12979 59
refl 13403
law 13405
subst 13404 69 10762 12340 13406
* 6393 5
spec 12183 5 12184
* 70 5
= 12991 6393
refl 13410
law 13412
subst 13411 70 6393 12191 13413
= 1 12991
spec 12166 5 12196
subst 13415 13410 13401 13416 13413
subst 13402 13410 13408 13414 13417
subst 13402 13408 13403 13409 13418
subst 13402 13403 12435 13407 13419
= 13380 311
refl 83
law 13422
subst 13421 59 64 12159 13423
subst 13391 13401 12435 13420 13424
subst 13391 12435 11055 13400 13425
refl 13379
law 13427
subst 13390 83 11055 13426 13428
subst 13382 13383 408 13389 13429
spec 11451 59 11452
subst 13378 13379 408 13430 13431
gen 13432
gen 13433
gen 13434
gen 13435
mp 413 13376 13436
intro 13437
spec 395 1 1943
mp 302 13439 1943
* 168 1
* 17 12065
s 13442
= 13441 13443
imp 13444 89
all 13445
imp 13446 89
s 59
* 6 13448
= 13449 399
spec 13445 13448 1943
s 64
* 193 13452
* 1 1
* 1 13454
s 13455
= 13453 13456
subst 2708 5 193 1943 2780
* 6 5
s 13459
* 7045 13460
= 13461 1
+ 13454 13455
+ 13454 13463
+ 13454 13464
+ 1 13465
+ 1 13466
+ 1 13467
+ 51 13468
+ 51 13469
* 193 193
* 193 13471
s 13472
* 6 6
* 6 13474
s 13475
= 1 13476
= 13476 1
+ 13469 51
+ 397 398
+ 397 13480
+ 397 13481
+ 5 13482
+ 5 13483
+ 5 13484
+ 51 13485
+ 13486 51
= 13487 1
+ 13468 51
+ 51 13489
+ 13485 51
+ 51 13491
= 13492 289
= 13491 1
+ 51 13467
+ 1 13495
spec 11574 13467 11576
+ 13467 51
+ 1 13498
+ 13484 51
+ 5 13500
= 13501 8
= 13500 1
+ 51 13466
+ 1 13504
spec 11574 13466 11576
+ 13466 51
+ 1 13507
+ 13483 51
+ 5 13509
= 13510 8
= 13509 1
+ 51 13465
+ 1 13513
spec 11574 13465 11576
+ 13465 51
+ 1 13516
+ 13482 51
+ 5 13518
= 13519 8
= 13518 1
+ 51 13464
+ 13454 13522
+ 397 289
+ 397 1
+ 51 13525
= 13524 13526
+ 12065 8
+ 12065 1
+ 5 13529
= 13528 13530
all 13531
spec 34 13454 1943
spec 13532 51 13533
spec 13527 13464 13534
+ 13464 51
+ 13454 13536
+ 13481 51
+ 397 13538
= 13539 13525
= 13538 1
+ 51 13463
+ 13454 13542
spec 13527 13463 13534
+ 13463 51
+ 13454 13545
+ 13480 51
+ 397 13547
= 13548 13525
= 13547 1
+ 51 13455
+ 13454 13551
spec 13527 13455 13534
+ 13455 51
+ 13454 13554
+ 398 51
+ 397 13556
= 13557 13525
+ 398 1
+ 1 398
= 13559 13560
spec 15 13455 1943
spec 13561 51 13562
refl 13555
law 13564
subst 13558 13554 13551 13563 13565
+ 13480 1
+ 397 13559
= 13567 13568
+ 12065 5
+ 13570 1
= 13571 13528
all 13572
spec 23 13454 1943
spec 13573 13455 13574
spec 13569 51 13575
subst 13550 13555 13552 13566 13576
subst 13550 13552 13542 13553 13577
refl 13546
law 13579
subst 13549 13545 13542 13578 13580
+ 13481 1
+ 397 13567
= 13582 13583
spec 13573 13463 13574
spec 13584 51 13585
subst 13541 13546 13543 13581 13586
subst 13541 13543 13522 13544 13587
refl 13537
law 13589
subst 13540 13536 13522 13588 13590
+ 13482 1
+ 397 13582
= 13592 13593
spec 13573 13464 13574
spec 13594 51 13595
subst 13521 13537 13523 13591 13596
subst 13521 13523 13513 13535 13597
refl 13517
law 13599
subst 13520 13516 13513 13598 13600
+ 13483 1
+ 5 13592
= 13602 13603
spec 22 13465 10069
spec 13604 51 13605
subst 13512 13517 13514 13601 13606
subst 13512 13514 13504 13515 13607
refl 13508
law 13609
subst 13511 13507 13504 13608 13610
+ 13484 1
+ 5 13602
= 13612 13613
spec 22 13466 10069
spec 13614 51 13615
subst 13503 13508 13505 13611 13616
subst 13503 13505 13495 13506 13617
refl 13499
law 13619
subst 13502 13498 13495 13618 13620
+ 13485 1
+ 5 13612
= 13622 13623
spec 22 13467 10069
spec 13624 51 13625
subst 13494 13499 13496 13621 13626
subst 13494 13496 13469 13497 13627
refl 13490
law 13629
subst 13493 13489 13469 13628 13630
+ 13486 1
+ 51 13622
= 13632 13633
spec 12114 13468 12115
spec 13634 51 13635
subst 13488 13490 13470 13631 13636
s 13469
= 1 13487
+ 13469 0
s 13640
+ 13486 0
s 13642
= 13643 193
add0 13469
law 13645
refl 13641
law 13647
subst 13644 13640 13469 13646 13648
addS 13469 0
law 13650
subst 13488 13641 13638 13649 13651
refl 13479
law 13653
subst 13639 13479 13638 13652 13654
= 13476 193
= 13475 1
+ 1 13454
+ 1 13658
+ 51 13659
* 289 13660
+ 5 397
+ 5 13662
+ 51 13663
* 10284 13664
= 13665 1
+ 1 13464
+ 13660 13667
+ 5 13481
+ 13664 13669
= 13670 1
+ 13659 13667
+ 51 13672
+ 13663 13669
+ 51 13674
= 13675 289
= 13674 1
+ 13658 13667
+ 1 13678
+ 13662 13669
+ 5 13680
= 13681 8
= 13680 1
+ 13454 13667
+ 1 13684
+ 397 13669
+ 5 13686
= 13687 8
+ 397 8
+ 5 13525
= 13689 13690
spec 13532 1 13533
spec 13691 13464 13692
refl 13685
law 13694
subst 13688 13684 13466 13693 13695
+ 13662 1
= 13697 13690
spec 22 13454 10069
spec 13698 13667 13699
subst 13683 13685 13467 13696 13700
refl 13679
law 13702
subst 13682 13678 13467 13701 13703
+ 13663 1
+ 5 13697
= 13705 13706
spec 22 13658 10069
spec 13707 13667 13708
subst 13677 13679 13468 13704 13709
refl 13673
law 13711
subst 13676 13672 13468 13710 13712
+ 13664 1
+ 51 13705
= 13714 13715
spec 12114 13659 12115
spec 13716 13667 13717
subst 13671 13673 13469 13713 13718
* 51 13660
* 1 13660
+ 13720 13721
* 51 13664
* 5 13664
+ 13723 13724
= 13725 1
+ 13660 13721
+ 13664 13724
= 13728 13714
= 13724 1
* 1 13659
+ 52 13731
* 5 13663
+ 10120 13733
= 13734 1
+ 1 13731
+ 5 13733
= 13737 8
= 13733 1
* 1 13658
+ 13454 13740
* 5 13662
+ 397 13742
= 13743 13525
* 5 8
+ 397 59
= 13745 13746
spec 73 1 10173
spec 13747 13454 13748
refl 13741
law 13750
subst 13744 13740 13463 13749 13751
spec 13747 13658 13748
subst 13739 13741 13464 13752 13753
refl 13736
law 13755
subst 13738 13731 13464 13754 13756
+ 1 13733
= 13734 13758
refl 13732
law 13760
subst 13759 52 1 10181 13761
subst 13735 13736 13667 13757 13762
spec 10188 13659 10189
subst 13730 13732 13667 13763 13764
refl 13727
law 13766
subst 13729 13721 13667 13765 13767
+ 1 13724
= 13725 13769
= 13723 1
* 51 13659
+ 12239 13772
* 51 13663
+ 12239 13774
= 13775 1
+ 51 13772
+ 51 13774
= 13778 289
= 13774 1
* 51 13658
+ 55 13781
* 51 13662
+ 218 13783
= 13784 1
+ 1 13781
+ 5 13783
= 13787 8
= 13783 1
* 51 13454
+ 55 13790
* 51 397
+ 218 13792
= 13793 1
+ 1 13790
+ 5 13792
= 13796 8
spec 56 13454 1943
refl 13795
law 13799
subst 13797 13790 13454 13798 13800
+ 1 13792
= 13793 13802
refl 13791
law 13804
subst 13803 55 1 10670 13805
subst 13794 13795 13658 13801 13806
spec 11542 1 11543
spec 11541 13454 13808
subst 13789 13791 13658 13807 13809
refl 13786
law 13811
subst 13788 13781 13658 13810 13812
+ 1 13783
= 13784 13814
refl 13782
law 13816
subst 13815 55 1 10670 13817
subst 13785 13786 13659 13813 13818
spec 11541 13658 13808
subst 13780 13782 13659 13819 13820
refl 13777
law 13822
subst 13779 13772 13659 13821 13823
+ 1 13774
= 13775 13825
refl 13773
law 13827
subst 13826 12239 51 12254 13828
subst 13776 13777 13660 13824 13829
spec 12261 13659 12262
subst 13771 13773 13660 13830 13831
refl 13722
law 13833
subst 13770 13720 13660 13832 13834
subst 13726 13727 13668 13768 13835
spec 10288 1 10289
spec 10287 13660 13837
subst 13666 13722 13668 13836 13838
subst 13666 13668 13469 13719 13839
* 289 13471
* 10284 13474
= 13842 10285
= 13474 1
* 289 289
* 10284 10284
= 13846 1
+ 289 13658
spec 12113 13658 12699
* 1 289
+ 12259 13850
* 51 10284
* 5 10284
+ 13852 13853
= 13854 1
+ 289 13850
+ 10284 13853
= 13857 12112
= 13853 1
+ 52 13454
+ 10120 397
+ 1 397
= 13861 13862
refl 13860
law 13864
subst 13863 52 1 10181 13865
spec 10188 1 10189
subst 13859 13860 13658 13866 13867
refl 13856
law 13869
subst 13858 13850 13658 13868 13870
+ 1 13853
= 13854 13872
= 13852 1
+ 12239 218
= 13875 1
+ 51 55
+ 51 218
= 13878 289
refl 13877
law 13880
subst 13879 55 1 10670 13881
+ 1 218
= 13875 13883
refl 12260
law 13885
subst 13884 12239 51 12254 13886
subst 13876 13877 289 13882 13887
spec 12261 1 12262
subst 13874 12260 289 13888 13889
refl 13851
law 13891
subst 13873 12259 289 13890 13892
subst 13855 13856 13848 13871 13893
spec 10287 289 13837
subst 13847 13851 13848 13894 13895
subst 13847 13848 13660 13849 13896
* 289 193
* 10284 6
= 13899 10285
refl 13898
law 13901
subst 13900 193 289 12722 13902
* 1 6
= 13474 13904
refl 13471
law 13906
subst 13905 193 289 12722 13907
subst 13844 13898 13845 13903 13908
subst 13844 13845 13660 13897 13909
refl 13841
law 13911
subst 13843 13471 13660 13910 13912
* 1 13474
= 13475 13914
refl 13472
law 13916
subst 13915 193 289 12722 13917
subst 13657 13841 13661 13913 13918
subst 13657 13661 13469 13840 13919
refl 13473
law 13921
subst 13656 13472 13469 13920 13922
subst 13478 13638 13479 13655 13923
subst 13478 13479 13470 13637 13924
subst 13477 13473 13470 13925 13922
+ 51 289
+ 51 13658
* 13927 13928
+ 51 10284
+ 51 13662
* 13930 13931
= 13932 1
+ 1 13667
+ 51 13934
+ 13928 13935
+ 5 13669
+ 51 13937
+ 13931 13938
= 13939 1
+ 13658 13935
+ 51 13941
+ 13662 13938
+ 51 13943
= 13944 289
= 13943 1
+ 13454 13935
+ 1 13947
+ 397 13938
+ 5 13949
= 13950 8
= 13949 1
+ 13454 13934
+ 51 13953
+ 397 13937
+ 51 13955
= 13956 289
= 13955 1
spec 13691 13667 13692
subst 13958 13685 13467 13696 13959
refl 13954
law 13961
subst 13957 13953 13467 13960 13962
spec 13527 13934 13534
subst 13952 13954 13495 13963 13964
refl 13948
law 13966
subst 13951 13947 13495 13965 13967
spec 13698 13935 13699
subst 13946 13948 13496 13968 13969
subst 13946 13496 13469 13497 13970
refl 13942
law 13972
subst 13945 13941 13469 13971 13973
+ 13931 1
+ 51 13697
= 13975 13976
spec 12114 13658 12115
spec 13977 13935 13978
subst 13940 13942 13470 13974 13979
* 51 13928
* 289 13928
+ 13981 13982
* 51 13931
* 10284 13931
+ 13984 13985
= 13986 1
+ 13928 13982
+ 13931 13985
= 13989 13975
= 13985 1
+ 1 13463
+ 13928 13992
+ 5 13480
+ 13931 13994
= 13995 1
+ 13658 13992
+ 51 13997
+ 13662 13994
+ 51 13999
= 14000 289
= 13999 1
+ 13454 13992
+ 1 14003
+ 397 13994
+ 5 14005
= 14006 8
spec 13691 13463 13692
refl 14004
law 14009
subst 14007 14003 13667 14008 14010
spec 13698 13992 13699
subst 14002 14004 13934 14011 14012
refl 13998
law 14014
subst 14001 13997 13934 14013 14015
spec 13977 13992 13978
subst 13996 13998 13935 14016 14017
* 1 13928
+ 13981 14019
* 5 13931
+ 13984 14021
= 14022 1
+ 13928 14019
+ 13931 14021
= 14025 13975
= 14021 1
+ 52 13740
+ 10120 13742
= 14029 1
+ 1 13740
+ 5 13742
= 14032 8
refl 14031
law 14034
subst 14033 13740 13463 13749 14035
+ 1 13742
= 14029 14037
refl 14028
law 14039
subst 14038 52 1 10181 14040
subst 14030 14031 13992 14036 14041
spec 10188 13658 10189
subst 14027 14028 13992 14042 14043
refl 14024
law 14045
subst 14026 14019 13992 14044 14046
+ 1 14021
= 14022 14048
= 13984 1
+ 12239 13781
+ 12239 13783
= 14052 1
+ 51 13781
+ 51 13783
= 14055 289
refl 14054
law 14057
subst 14056 13781 13658 13810 14058
= 14052 13814
refl 14051
law 14061
subst 14060 12239 51 12254 14062
subst 14053 14054 13928 14059 14063
spec 12261 13658 12262
subst 14050 14051 13928 14064 14065
refl 14020
law 14067
subst 14049 13981 13928 14066 14068
subst 14023 14024 13993 14047 14069
spec 10287 13928 13837
subst 13991 14020 13993 14070 14071
subst 13991 13993 13935 14018 14072
refl 13988
law 14074
subst 13990 13982 13935 14073 14075
+ 1 13985
= 13986 14077
refl 13983
law 14079
subst 14078 13981 13928 14066 14080
subst 13987 13988 13936 14076 14081
* 13930 1
+ 55 10285
= 14083 14084
spec 10288 289 10289
spec 14085 13928 14086
subst 13933 13983 13936 14082 14087
subst 13933 13936 13470 13980 14088
* 193 1
s 14090
* 13927 14091
* 13930 13460
= 14093 14083
= 13460 1
+ 13658 51
+ 13662 51
= 14097 1
+ 51 13454
+ 1 14099
spec 11574 13454 11576
+ 13454 51
+ 1 14102
+ 397 51
+ 5 14104
= 14105 8
= 13525 13862
spec 15 13454 1943
spec 14107 51 14108
refl 14103
law 14110
subst 14106 14102 14099 14109 14111
spec 13698 51 13699
subst 14098 14103 14100 14112 14113
subst 14098 14100 13928 14101 14114
s 13658
= 1 14097
+ 13658 0
s 14118
+ 13662 0
s 14120
= 14121 193
add0 13658
law 14123
refl 14119
law 14125
subst 14122 14118 13658 14124 14126
addS 13658 0
law 14128
subst 14098 14119 14116 14127 14129
refl 14096
law 14131
subst 14117 14096 14116 14130 14132
= 13460 193
= 13459 1
* 289 1
* 10284 5
= 14137 1
+ 55 13454
+ 218 397
= 14140 13862
refl 14139
law 14142
subst 14141 55 1 10670 14143
spec 10287 1 13837
subst 14138 14139 13658 14144 14145
= 13459 64
refl 14090
law 14148
subst 14147 193 289 12722 14149
subst 14135 14136 13658 14146 14150
refl 14091
law 14152
subst 14134 14090 13658 14151 14153
subst 14095 14116 14096 14133 14154
subst 14095 14096 13928 14115 14155
refl 14092
law 14157
subst 14094 14091 13928 14156 14158
* 1 13460
= 13461 14160
s 193
= 7045 1
+ 289 51
+ 10284 51
= 14165 1
+ 51 12703
+ 51 12674
= 14168 289
refl 14167
law 14170
subst 14169 12703 289 12705 14171
spec 12113 51 12699
subst 14166 14167 13927 14172 14173
s 289
= 1 14165
+ 289 0
s 14177
+ 10284 0
s 14179
= 14180 193
add0 289
law 14182
refl 14178
law 14184
subst 14181 14177 289 14183 14185
addS 289 0
law 14187
subst 14166 14178 14175 14186 14188
refl 14164
law 14190
subst 14176 14164 14175 14189 14191
= 7045 193
refl 14162
law 14194
subst 14193 193 289 12722 14195
subst 14163 14175 14164 14192 14196
subst 14163 14164 13927 14174 14197
* 14162 14091
refl 14199
law 14200
subst 14161 14162 13927 14198 14201
subst 13462 14092 13929 14159 14202
subst 13462 13929 13470 14089 14203
subst 13462 13470 13473 13926 14204
subst 13457 193 5 13458 14205
mp 13450 13451 14206
intro 14207
mp 13447 1943 14208
intro 14209
gen 14210
mp 196 13440 14211
intro 14212
dne 14213
intro 14214
gen 14215
mp 405 13438 14216
intro 14217
spec 198 1 1943
mp 302 4385 1943
mp 2673 14220 4392
intro 14221
mp 192 14219 14222
intro 14223
gen 14224
mp 396 14218 14225
intro 14226
imp 383 89
all 14228
= 8723 17
imp 14230 89
all 14231
imp 14232 89
imp 14233 89
imp 673 14234
imp 14235 89
imp 14236 89
all 14237
imp 14238 89
* 193 5
spec 373 14240 1943
spec 14239 17 14241
imp 681 89
all 14243
imp 14244 89
spec 14243 1 1943
imp 8730 681
* 438 1
+ 14248 5
= 14249 569
imp 14250 89
all 14251
imp 14252 89
imp 14253 89
imp 6527 14254
imp 14255 89
imp 14256 6536
all 14257
= 376 576
imp 14259 89
all 14260
imp 14261 89
imp 14262 89
imp 242 14263
imp 14264 89
= 576 244
imp 14266 89
all 14267
imp 14268 89
imp 14269 89
imp 242 14270
imp 14271 89
imp 14265 14272
all 14273
all 14274
spec 387 112 1943
spec 14275 17 14276
spec 14258 5 14277
spec 14247 1 14278
mp 383 14279 1943
mp 251 14246 14280
intro 14281
mp 14245 1943 14282
intro 14283
gen 14284
mp 14229 14242 14285
intro 14286
dne 14287
gen 14288
gen 14289
gen 14290
mp 394 14227 14291
intro 14292
mp 382 1943 8869
intro 14294
dne 14295
mp 242 1943 14296
mp 380 1943 1943
intro 14298
intro 14299
mp 382 1943 14300
intro 14301
dne 14302
spec 521 1 1943
= 252 1
= 1 8882
subst 14306 376 127 1943 8893
subst 14305 376 244 8894 14307
mp 245 14304 14308
intro 14309
mp 523 1943 14310
intro 14311
gen 14312
mp 379 14303 14313
intro 14314
dne 14315
mp 248 14297 14316
intro 14317
intro 14318
gen 14319
gen 14320
gen 14321
gen 14322
mp 388 14293 14323
intro 14324
= 362 168
imp 14326 89
all 14327
imp 14328 89
imp 14329 89
imp 360 14330
imp 14331 89
imp 14332 89
all 14333
imp 14334 89
imp 372 14335
all 14336
= 7 168
imp 14338 89
all 14339
imp 14340 89
+ 13441 5
= 14342 0
imp 14343 89
all 14344
imp 14345 89
imp 14346 89
imp 14341 14347
imp 14348 89
imp 14349 89
all 14350
imp 14351 89
ind 372
+ 58 0
= 14354 0
imp 14355 89
all 14356
imp 14357 89
imp 14358 89
imp 293 14359
imp 14360 89
spec 14350 0 1943
mp 293 1943 12644
* 193 0
+ 14364 0
= 14365 0
spec 14356 0 1943
* 6 0
+ 14368 0
= 14369 1
mul0 193
law 14371
add0 14364
law 14373
subst 14370 14364 0 14372 14374
mp 14366 14367 14375
intro 14376
mp 14358 14363 14377
intro 14378
mp 14361 14362 14379
intro 14380
mp 14352 14353 14381
+ 628 5
= 14383 356
imp 14384 89
all 14385
imp 14386 89
imp 14387 89
imp 11737 14388
imp 14389 89
imp 14390 89
all 14391
imp 14392 89
mp 366 1943 1943
intro 14394
intro 14395
mp 368 1943 14396
intro 14397
dne 14398
+ 8931 5
= 14400 618
imp 14401 89
all 14402
imp 14403 89
imp 14404 89
imp 11824 14405
imp 14406 89
imp 14407 89
all 14408
imp 14409 89
= 6 356
imp 14411 89
= 6742 618
imp 14413 89
all 14414
imp 14415 89
+ 628 168
= 14417 356
imp 14418 89
all 14419
imp 14420 89
imp 14421 89
imp 14416 14422
imp 14423 89
spec 14408 6 1943
imp 12673 89
= 6747 5
imp 14427 89
all 14428
imp 14429 89
imp 14426 14430
imp 5866 14431
spec 210 6 1943
spec 14432 356 14433
mp 8072 14434 1943
mp 14412 14435 1943
mp 14416 1943 14436
+ 361 6
= 14438 168
spec 14419 1 1943
+ 625 168
= 14441 1
s 362
s 8915
= 14444 193
refl 14443
law 14446
subst 14445 362 17 1943 14447
addS 361 5
law 14449
subst 14442 14443 168 14448 14450
mp 14439 14440 14451
intro 14452
mp 14421 14437 14453
intro 14454
mp 14424 14425 14455
intro 14456
mp 14410 1943 14457
intro 14458
+ 628 0
= 14460 356
imp 14461 89
all 14462
imp 14463 89
imp 14464 89
imp 9648 14465
imp 14466 89
spec 14408 0 1943
spec 293 112 1943
mp 9648 1943 14469
* 356 193
+ 14471 0
= 14472 168
spec 14462 193 1943
+ 9354 0
= 14475 1
+ 361 356
= 9199 1
+ 64 1
+ 64 168
= 14479 14480
= 1 618
= 1 168
refl 6
law 14484
subst 14483 6 356 1943 14485
refl 356
law 14487
subst 14482 356 6 14486 14488
+ 58 6
refl 14490
law 14491
subst 14481 6 356 14489 14492
subst 14478 14438 168 14451 14493
mulS 356 1
law 14495
add0 14471
law 14497
subst 14476 14471 14477 14496 14498
subst 14476 14477 168 14494 14499
mp 14473 14474 14500
intro 14501
mp 14464 14470 14502
intro 14503
mp 14467 14468 14504
intro 14505
mp 14410 1943 14506
intro 14507
mp 14412 14459 14508
intro 14509
dne 14510
mp 14410 1943 14511
intro 14512
gen 14513
mp 365 14399 14514
intro 14515
dne 14516
intro 14517
mp 368 1943 9089
intro 14519
dne 14520
mp 360 14518 14521
mp 14393 1943 14522
intro 14523
gen 14524
mp 371 1943 14525
intro 14526
dne 14527
intro 14528
gen 14529
mp 14337 14382 14530
gen 14531
mp 374 14325 14532
intro 14533
= 8 356
imp 14535 89
all 14536
imp 14537 89
imp 14538 341
imp 302 14539
all 14540
imp 14541 345
imp 14542 89
imp 14543 89
imp 302 14544
imp 14545 89
imp 14546 89
all 14547
imp 14548 89
imp 353 14549
all 14550
imp 1415 341
imp 302 14552
all 14553
imp 14554 200
imp 14555 89
imp 14556 89
imp 302 14557
imp 14558 89
imp 14559 89
all 14560
imp 14561 89
ind 353
= 59 168
imp 14564 89
all 14565
imp 14566 89
imp 1415 14567
imp 302 14568
all 14569
imp 102 89
imp 14570 14571
imp 14572 89
imp 14573 89
imp 293 14574
imp 14575 89
spec 14560 193 1943
spec 181 0 1943
spec 3250 0 3986
mp 302 14579 1943
mp 1415 14580 1943
mp 1442 14578 14581
intro 14582
dne 14583
intro 14584
intro 14585
gen 14586
mp 14570 1943 14587
mp 102 14588 8705
intro 14589
mp 14573 14363 14590
intro 14591
mp 14576 14577 14592
intro 14593
mp 14562 14563 14594
= 8 618
imp 14596 89
all 14597
imp 14598 89
imp 14599 341
imp 302 14600
all 14601
imp 692 89
imp 14602 14603
imp 14604 89
imp 14605 89
imp 302 14606
imp 14607 89
imp 14608 89
all 14609
imp 14610 89
* 5 168
= 289 14612
imp 14613 89
all 14614
imp 14615 89
* 17 356
= 59 14617
imp 14618 89
all 14619
imp 14620 89
imp 14538 14621
imp 302 14622
all 14623
= 113 14612
imp 14625 89
all 14626
imp 14627 89
imp 14628 89
imp 14624 14629
imp 14630 89
imp 14631 89
imp 14616 14632
imp 14633 89
spec 14609 13904 1943
= 289 168
imp 14636 89
all 14637
imp 14638 89
spec 308 6 4478
mp 302 14640 1943
spec 293 5 1943
mp 14639 14641 14642
mp 14616 1943 14643
imp 14483 89
= 70 112
imp 14646 89
all 14647
imp 14648 89
= 70 148
imp 14650 89
all 14651
imp 14652 89
imp 14649 14653
spec 322 1 1943
spec 321 5 14655
spec 14654 168 14656
imp 421 473
imp 302 14658
spec 14659 1 1943
mp 302 14660 1943
spec 324 17 11947
spec 209 168 9447
mp 14538 14663 1943
mp 14645 14664 1943
mp 360 14662 14665
mp 337 14661 14666
mp 341 14657 14667
mp 14621 1943 14668
intro 14669
= 64 14612
spec 14619 5 1943
= 6393 14617
subst 2963 1 168 1943 3066
* 1 356
= 361 14675
spec 66 168 1943
spec 14676 5 14677
subst 14673 168 1 14674 14678
mp 14671 14672 14679
intro 14680
mp 14621 1943 14681
intro 14682
mp 14645 14670 14683
intro 14684
dne 14685
intro 14686
intro 14687
gen 14688
mp 14624 1943 14689
= 8 14612
imp 14691 89
all 14692
imp 14693 89
spec 6290 1 6291
spec 2333 13904 14695
mp 121 14696 1943
spec 332 1 1943
spec 331 6 14698
mp 14639 14699 14642
mp 14694 14697 14700
mp 14628 14690 14701
intro 14702
mp 14631 14644 14703
intro 14704
mp 14634 14635 14705
intro 14706
intro 14707
mp 121 1943 1943
intro 14709
intro 14710
mp 346 1943 14711
intro 14712
dne 14713
mp 121 14708 14714
intro 14715
mp 344 1943 1943
intro 14717
intro 14718
mp 346 1943 14719
intro 14720
dne 14721
mp 344 14716 14722
intro 14723
mp 347 1943 1943
intro 14725
intro 14726
mp 349 1943 14727
intro 14728
dne 14729
mp 347 14724 14730
intro 14731
mp 349 1943 8029
intro 14733
dne 14734
mp 302 14732 14735
intro 14736
mp 350 14737 1943
mp 14611 1943 14738
intro 14739
gen 14740
mp 352 1943 14741
intro 14742
dne 14743
intro 14744
gen 14745
mp 14551 14595 14746
gen 14747
mp 355 14534 14748
intro 14749
+ 10123 1
= 14751 69
imp 14752 89
all 14753
imp 14754 89
= 25 10123
imp 14756 89
all 14757
imp 14758 89
= 113 10943
imp 14760 89
all 14761
imp 14762 89
+ 10943 1
= 14764 5
imp 14765 89
all 14766
imp 14767 89
imp 14768 121
imp 14763 14769
spec 2334 10120 2335
spec 14770 59 14771
= 5 10120
spec 3431 10120 3432
= 1 10123
refl 10120
law 14776
subst 14775 10120 5 4961 14777
mp 14773 14774 14778
mp 14759 14772 14779
= 14764 148
imp 14781 89
all 14782
imp 14783 89
imp 302 14784
imp 11759 14785
= 147 4574
imp 14787 89
all 14788
imp 14789 89
imp 108 14790
imp 2441 14791
all 14792
spec 3753 5 3754
spec 14793 51 14794
spec 14786 1 14795
mp 8064 14796 8066
mp 302 14797 1943
mp 14755 14780 14798
intro 14799
gen 14800
gen 14801
mp 333 14750 14802
intro 14803
+ 5219 1
= 14805 12674
imp 14806 89
all 14807
imp 14808 89
= 5274 18
imp 14810 89
all 14811
imp 14812 89
imp 14813 2331
all 14814
spec 166 5 1943
spec 14815 1 14816
spec 164 51 14817
= 169 12674
imp 14819 89
all 14820
imp 14821 89
= 14805 168
imp 14823 89
all 14824
imp 14825 89
+ 5224 1
= 14827 356
imp 14828 89
all 14829
imp 14830 89
= 14827 5
imp 14832 89
all 14833
imp 14834 89
imp 5866 14835
imp 14831 14836
+ 5261 1
= 14838 17
imp 14839 89
all 14840
imp 14841 89
= 14838 5
imp 14843 89
all 14844
imp 14845 89
imp 108 14846
imp 14842 14847
all 14848
spec 125 12674 1943
spec 14849 6 14850
spec 14837 12703 14851
= 12674 6
imp 12677 14835
spec 110 12674 1943
spec 14854 6 14855
subst 14483 6 10284 12692 14485
subst 12677 10284 6 14857 12675
mp 14853 14856 14858
mp 14826 14852 14859
= 7 12674
imp 14861 89
all 14862
imp 14863 89
= 722 168
imp 14865 89
all 14866
imp 14867 89
imp 186 5866
imp 14868 14869
spec 5875 193 5876
spec 14870 12703 14871
mp 173 14872 1943
= 193 12703
imp 12702 186
spec 110 193 1943
spec 14875 12703 14876
subst 12706 12703 289 12705 12720
subst 12702 289 12703 14878 12722
mp 14874 14877 14879
mp 14864 14873 14880
mp 14822 14860 14881
mp 14809 14818 14882
intro 14883
gen 14884
gen 14885
mp 326 14804 14886
intro 14887
= 4510 406
imp 14889 89
all 14890
imp 14891 89
* 112 64
= 14893 69
spec 14890 64 1943
* 127 10762
= 14896 1
* 311 5
* 4574 17
= 14899 6393
refl 14898
law 14901
subst 14900 311 17 1943 14902
= 1 14899
spec 5135 5 5142
subst 14904 14898 14893 14905 14902
subst 14897 14898 69 14903 14906
mp 14894 14895 14907
intro 14908
mp 14892 1943 14909
intro 14910
gen 14911
mp 314 1943 14912
intro 14913
dne 14914
intro 14915
gen 14916
gen 14917
gen 14918
mp 323 14888 14919
intro 14920
+ 12239 1
= 14922 69
imp 14923 89
all 14924
imp 14925 89
= 289 12239
imp 14927 89
all 14928
imp 14929 89
= 14922 5
imp 14931 89
all 14932
imp 14933 89
imp 14934 302
imp 14930 14935
spec 3251 12239 3252
spec 14936 59 14937
= 51 12239
imp 3439 302
spec 110 51 1943
spec 14940 12239 14941
= 1 12239
refl 12239
law 14944
subst 14943 12239 51 12254 14945
mp 14939 14942 14946
mp 14930 14938 14947
= 14922 148
imp 14949 89
all 14950
imp 14951 89
imp 302 14952
imp 550 14953
= 9659 4574
imp 14955 89
all 14956
imp 14957 89
imp 108 14958
imp 417 14959
all 14960
spec 9674 5 9675
spec 14961 51 14962
spec 14954 1 14963
mp 298 14964 1943
mp 302 14965 1943
mp 14926 14948 14966
intro 14967
intro 14968
gen 14969
gen 14970
mp 310 14921 14971
intro 14972
imp 97 293
spec 175 0 1943
spec 14974 1 14975
mp 97 14976 2782
gen 14977
mp 294 14973 14978
intro 14979
= 51 225
imp 14981 89
all 14982
imp 14983 89
imp 14984 89
imp 223 14985
imp 14986 89
= 51 244
imp 14988 89
all 14989
imp 14990 89
imp 14991 89
imp 242 14992
imp 14993 89
s 939
+ 14995 1
= 14996 258
imp 14997 89
all 14998
imp 14999 89
+ 263 939
= 51 15001
imp 15002 89
all 15003
imp 15004 89
imp 15005 89
imp 15000 15006
imp 15007 89
imp 14994 15008
imp 236 15009
all 15010
all 15011
imp 14987 89
imp 15012 15013
imp 15014 89
imp 15015 89
imp 14987 15016
imp 15017 89
imp 15018 89
all 15019
imp 15020 89
spec 285 51 1943
s 12239
= 217 15023
imp 15024 89
all 15025
imp 15026 89
* 1 15023
+ 15028 51
= 51 15029
imp 15030 89
all 15031
imp 15032 89
imp 15033 89
imp 15027 15034
imp 15035 89
* 168 51
s 15037
= 7 15038
imp 15039 89
all 15040
imp 15041 89
* 1 15038
+ 15043 5
= 51 15044
imp 15045 89
all 15046
imp 15047 89
imp 15048 89
imp 15042 15049
imp 15050 89
s 1443
+ 15052 1
* 256 51
s 15054
= 15053 15055
imp 15056 89
all 15057
imp 15058 89
* 1 15055
+ 15060 1443
= 51 15061
imp 15062 89
all 15063
imp 15064 89
imp 15065 89
imp 15059 15066
imp 15067 89
imp 15051 15068
imp 236 15069
all 15070
all 15071
imp 15036 89
imp 15072 15073
imp 15074 89
imp 15075 89
imp 15036 15076
imp 15077 89
spec 15019 51 1943
+ 216 0
= 15080 15023
spec 15025 0 1943
= 15080 1
+ 51 51
= 1 15023
= 15023 1
= 1 15084
= 15084 1
+ 51 0
s 15089
= 15090 193
add0 51
law 15092
refl 15090
law 15094
subst 15091 15089 51 15093 15095
addS 51 0
law 15097
subst 15088 15090 216 15096 15098
refl 15084
law 15100
subst 15087 15084 216 15099 15101
= 15023 193
refl 15023
law 15104
subst 15103 12239 51 12254 15105
subst 15086 216 15084 15102 15106
subst 15085 15023 15084 15107 15105
+ 15084 0
add0 15084
law 15110
= 15080 12708
refl 15080
law 15113
subst 15112 216 15084 15102 15114
subst 15083 15109 15084 15111 15115
subst 15083 15084 15023 15108 15116
mp 15081 15082 15117
intro 15118
mp 15027 1943 15119
* 0 15023
+ 15121 51
= 51 15122
spec 15031 0 1943
= 1 15122
= 15122 1
+ 0 51
spec 3 51 1943
= 15122 12703
= 15121 1
* 0 15084
spec 49 15084 1943
= 15121 48
refl 15121
law 15134
subst 15133 15023 15084 15107 15135
subst 15130 15131 0 15132 15136
refl 15122
law 15138
subst 15129 15121 0 15137 15139
subst 15126 15127 51 15128 15140
subst 15125 15122 51 15141 15139
mp 15123 15124 15142
intro 15143
mp 15033 15120 15144
intro 15145
mp 15036 1943 15146
mp 15072 1943 8128
mp 15036 15148 15146
intro 15149
mp 15075 15147 15150
intro 15151
mp 15078 15079 15152
intro 15153
mp 15021 15022 15154
intro 15155
gen 15156
mp 288 14980 15157
intro 15158
spec 5875 1 5876
spec 11714 5 15160
spec 7026 1 7027
mp 108 15162 1943
mp 187 15163 1943
mp 186 15161 15164
mp 204 15165 1943
mp 8109 8110 15166
intro 15167
dne 15168
intro 15169
intro 15170
gen 15171
gen 15172
mp 215 15159 15173
intro 15174
mp 192 14219 1943
spec 3947 1 1943
+ 618 5
= 15178 1
= 1 133
refl 135
law 15181
subst 15180 135 17 1943 15182
subst 3851 17 135 15183 3853
= 15178 128
+ 51 5220
+ 112 193
+ 127 6
= 1 15188
= 15188 1
+ 127 10284
= 15191 1
+ 51 5273
= 15193 289
spec 10514 1 10515
refl 5252
law 15196
subst 15194 113 5220 15195 15197
+ 127 289
+ 51 128
= 15199 15200
spec 10526 51 10527
spec 15201 1 15202
subst 15192 5252 15186 15198 15203
= 15188 128
refl 15187
law 15206
subst 15205 193 289 12722 15207
subst 15190 5251 15186 15204 15208
subst 15189 15187 15186 15209 15207
+ 5193 1
+ 5249 5
= 15212 1
+ 5249 1
= 15214 15200
spec 12114 112 12115
spec 15215 1 15216
subst 15213 5252 15186 15198 15217
= 15178 13
refl 722
law 15220
subst 15219 356 5193 11117 15221
subst 15179 15211 15186 15218 15222
subst 15179 15186 15187 15210 15223
subst 15185 193 5 13458 15224
subst 15179 135 17 15184 15225
mp 1356 15177 15226
intro 15227
mp 3949 1943 15228
intro 15229
gen 15230
mp 196 15176 15231
intro 15232
dne 15233
mp 1359 1943 15234
intro 15235
= 112 113
subst 15237 0 1 4392 5000
subst 6158 25 5 1943 15238
mp 37 1943 15239
intro 15240
dne 15241
mp 1359 1943 15242
intro 15243
mp 192 15236 15244
intro 15245
dne 15246
mp 1359 1943 15247
intro 15248
gen 15249
mp 107 1943 15250
intro 15251
dne 15252
intro 15253
intro 15254
gen 15255
gen 15256
mp 211 15175 15257
intro 15258
= 8 168
imp 15260 89
all 15261
imp 15262 89
imp 894 15263
all 15264
imp 206 15265
all 15266
imp 97 89
imp 15268 1415
all 15269
ind 206
mp 97 1943 2782
intro 15272
dne 15273
intro 15274
gen 15275
mp 15270 15271 15276
= 25 356
imp 15278 89
all 15279
imp 15280 89
spec 175 1 1943
spec 174 17 15282
imp 14603 421
spec 15284 1 1943
= 619 6
imp 15286 89
all 15287
imp 15288 89
imp 692 15289
spec 175 17 1943
spec 15290 1 15291
mp 121 15292 1943
subst 1363 193 5 13458 15293
mp 1359 1943 15294
intro 15295
mp 345 15285 15296
mp 337 15283 15297
subst 14599 193 5 13458 15298
mp 15281 1943 15299
intro 15300
gen 15301
mp 196 15176 15302
intro 15303
dne 15304
mp 15263 1943 15305
intro 15306
spec 97 6 1943
subst 14538 0 1 4392 15308
mp 15263 1943 15309
intro 15310
mp 192 15307 15311
intro 15312
dne 15313
intro 15314
gen 15315
intro 15316
gen 15317
mp 15267 15277 15318
mp 207 15259 15319
intro 15320
= 193 0
imp 15322 89
= 6 193
imp 15324 89
all 15325
imp 15326 89
imp 15323 15327
imp 198 15328
all 15329
imp 1433 89
= 0 193
imp 15332 89
all 15333
imp 15334 89
imp 15331 15335
ind 198
mp 1433 1943 2682
intro 15338
dne 15339
intro 15340
mp 15336 15337 15341
= 193 193
spec 15325 1 1943
refl 193
law 15345
mp 15343 15344 15346
intro 15347
intro 15348
intro 15349
gen 15350
mp 15330 15342 15351
mp 199 15321 15352
intro 15353
mp 186 15161 1943
spec 110 1 1943
spec 109 5 15356
subst 2708 5 1 1943 2780
mp 2963 15357 15358
mp 204 15355 15359
mp 8109 8110 15360
intro 15361
intro 15362
gen 15363
gen 15364
mp 190 15354 15365
intro 15366
nz 1
law 15368
+ 5 193
= 15370 12678
+ 1 6
= 15372 12708
= 6 0
imp 15373 15374
+ 1 168
= 15376 13
= 168 5
imp 15377 15378
all 15379
spec 46 193 1943
spec 15380 0 15381
spec 15375 5 15382
+ 17 6
= 15384 1
= 1 4993
refl 12678
law 15387
subst 15386 12678 5 12682 15388
subst 12658 5 12678 15389 1943
+ 17 10284
= 15391 1
+ 17 289
= 15393 12667
spec 10368 51 10369
spec 15394 1 15395
subst 15392 11573 12655 12665 15396
= 15384 25
refl 15370
law 15399
subst 15398 193 289 12722 15400
subst 15385 11572 12655 15397 15401
subst 15385 12655 7 12697 15402
subst 15385 7 12678 15390 15403
mp 15371 15383 15404
mp 15322 15369 15405
mp 89 1943 15406
intro 15407
gen 15408
mp 179 1943 15409
intro 15410
dne 15411
intro 15412
gen 15413
mp 182 15367 15414
intro 15415
spec 14866 1 1943
+ 356 5
= 15418 193
= 1 135
refl 25
law 15421
subst 15420 25 5 1943 15422
subst 2708 5 25 15423 2780
= 15418 1
+ 51 42
s 25
s 135
= 1 15428
= 15428 1
+ 42 51
+ 5 112
+ 15432 51
= 15433 1
+ 1 5191
spec 11574 17 11576
+ 1 5219
+ 5 5224
= 15438 8
refl 15437
law 15440
subst 15439 5219 5191 5223 15441
+ 15432 1
= 15443 10366
spec 22 17 10069
spec 15444 51 15445
subst 15434 15437 15435 15442 15446
subst 15434 15435 15426 15436 15447
s 42
= 1 15433
+ 42 0
s 15451
+ 15432 0
s 15453
= 15454 193
add0 42
law 15456
refl 15452
law 15458
subst 15455 15451 42 15457 15459
addS 42 0
law 15461
subst 15434 15452 15449 15460 15462
refl 15431
law 15464
subst 15450 15431 15449 15463 15465
= 15428 193
spec 5221 1 5222
refl 15427
law 15469
subst 15467 25 42 15468 15470
subst 15430 15449 15431 15466 15471
subst 15430 15431 15426 15448 15472
subst 15429 15427 15426 15473 15470
+ 5193 5
= 15475 1
+ 51 135
= 15477 289
refl 12667
law 15479
subst 15478 25 42 15468 15480
= 15211 5252
spec 12114 17 12115
spec 15482 1 15483
subst 15476 12667 15426 15481 15484
= 15418 13
refl 169
law 15487
subst 15486 168 5191 5239 15488
subst 15425 12666 15426 15485 15489
subst 15425 15426 15427 15474 15490
subst 15419 25 5 15424 15491
mp 170 15417 15492
intro 15493
mp 14868 1943 15494
intro 15495
gen 15496
mp 107 1943 15497
intro 15498
dne 15499
intro 15500
gen 15501
gen 15502
mp 176 15416 15503
intro 15504
spec 130 1 1943
+ 113 5
= 15507 18
= 5274 113
= 5273 112
imp 15509 15510
= 7580 8
= 7579 5
imp 15512 15513
all 15514
spec 40 113 1943
spec 15515 17 15516
spec 15511 5 15517
+ 5273 17
= 15519 1
+ 1 15432
+ 133 5
= 1 15522
= 15522 1
+ 5186 5
= 15525 1
+ 5 5220
spec 32 112 10384
+ 17 5273
= 15529 25
refl 10366
law 15531
subst 15530 113 5220 15195 15532
+ 5186 1
+ 17 128
= 15534 15535
spec 10027 112 10028
spec 15536 1 15537
subst 15526 10366 15527 15533 15538
subst 15526 15527 15521 15528 15539
= 15522 13
spec 10514 5 10515
refl 159
law 15543
subst 15541 135 15432 15542 15544
subst 15524 15443 15521 15540 15545
subst 15523 159 15521 15546 15544
+ 5220 5
+ 5 127
+ 15549 17
= 15550 1
+ 1 135
+ 5 133
= 15553 8
refl 15552
law 15555
subst 15554 135 15432 15542 15556
+ 15549 1
= 15558 5255
spec 22 112 10069
spec 15559 5 15560
subst 15551 15552 15521 15557 15561
= 15519 42
refl 15507
law 15564
subst 15563 113 5220 15195 15565
subst 15520 15548 15521 15562 15566
subst 15520 15521 159 15547 15567
subst 15520 159 18 1943 15568
mp 15508 15518 15569
mp 114 15506 15570
intro 15571
mp 132 1943 15572
intro 15573
gen 15574
mp 162 1943 15575
intro 15576
dne 15577
intro 15578
gen 15579
gen 15580
gen 15581
mp 167 15505 15582
intro 15583
+ 1160 1
= 15585 146
imp 15586 89
all 15587
imp 15588 89
+ 5037 1
= 15590 1160
imp 15591 89
all 15592
imp 15593 89
+ 1443 4510
+ 1160 15595
= 15596 146
spec 15592 15595 1943
+ 6562 64
+ 5037 15599
= 15600 1080
= 1 9915
refl 532
law 15603
subst 15602 532 127 1943 15604
subst 8884 127 532 15605 8886
* 9915 5
+ 6562 15607
+ 5037 15608
* 9915 1
= 15609 15610
= 1 5273
refl 113
law 15613
subst 15612 113 17 1943 15614
subst 3851 17 113 15615 3853
= 15609 1
+ 1443 854
+ 3466 15618
+ 64 15619
* 532 113
* 9915 5273
= 1 15622
= 15622 1
+ 5 252
* 15625 5220
+ 17 569
* 15627 15549
= 15628 1
+ 64 1443
+ 3466 854
+ 15630 15631
+ 10762 6562
+ 975 6470
+ 15633 15634
= 15635 1
+ 1443 15631
+ 64 15637
+ 6562 15634
+ 10762 15639
= 15640 10780
+ 6562 3691
+ 975 12099
= 15642 15643
spec 13129 3466 13130
spec 15644 854 15645
refl 15638
law 15647
subst 15641 15637 15619 15646 15648
+ 15633 1
+ 10762 12099
= 15650 15651
spec 10890 1443 10891
spec 15652 15631 15653
subst 15636 15638 15620 15649 15654
* 5 5220
* 252 5220
+ 15656 15657
* 17 15549
* 569 15549
+ 15659 15660
= 15661 1
+ 15630 15657
+ 15633 15660
= 15664 15650
= 15660 1
+ 4515 1160
+ 10591 5037
= 15668 1
+ 3466 1160
+ 975 5037
= 15671 3691
spec 10598 112 10599
refl 15670
law 15674
subst 15672 1160 854 15673 15675
+ 1 5037
= 15668 15677
refl 15667
law 15679
subst 15678 4515 3466 10600 15680
subst 15669 15670 15631 15676 15681
* 569 8
+ 10591 10597
= 15683 15684
* 576 8
* 576 5
+ 15687 13273
= 15686 15688
all 15689
spec 74 252 1943
spec 15690 1 15691
spec 15685 112 15692
subst 15666 15667 15631 15682 15693
refl 15663
law 15695
subst 15665 15657 15631 15694 15696
+ 1 15660
= 15661 15698
= 15659 1
+ 59 1443
+ 69 6562
= 15702 12966
refl 15701
law 15704
subst 15703 59 64 12159 15705
spec 10137 1 10138
spec 72 112 15707
subst 15700 15701 15630 15706 15708
refl 15658
law 15710
subst 15699 15656 15630 15709 15711
subst 15662 15663 15632 15697 15712
* 15627 1
+ 70 10597
= 15714 15715
* 135 1
+ 311 59
= 15717 15718
all 15719
spec 80 5 1943
spec 15720 252 15721
spec 15716 5220 15722
subst 15629 15658 15632 15713 15723
subst 15629 15632 15620 15655 15724
* 15625 113
* 15627 5273
= 15727 15714
refl 15726
law 15729
subst 15728 113 5220 15195 15730
* 1 5273
= 15622 15732
spec 10229 5 10230
refl 15621
law 15735
subst 15733 532 15625 15734 15736
subst 15624 15726 15626 15731 15737
subst 15624 15626 15620 15725 15738
subst 15623 15621 15620 15739 15736
+ 3466 1443
+ 64 15741
+ 854 15742
+ 975 6562
+ 10762 15744
+ 6470 15745
= 15746 1
+ 854 15741
+ 64 15748
+ 6470 15744
+ 10762 15750
= 15751 10780
= 15750 1
+ 854 1443
+ 3466 15754
+ 6470 6562
+ 975 15756
= 15757 3691
+ 6470 1
+ 1 6470
= 15759 15760
spec 15 854 1943
spec 15761 1443 15762
refl 15755
law 15764
subst 15758 15754 15618 15763 15765
+ 6470 3691
+ 975 15759
= 15767 15768
+ 6497 8
+ 6497 1
+ 5 15771
= 15770 15772
all 15773
spec 34 854 1943
spec 15774 3466 15775
spec 15769 1443 15776
subst 15753 15755 15619 15766 15777
refl 15749
law 15779
subst 15752 15748 15619 15778 15780
+ 6470 10780
+ 10762 15759
= 15782 15783
spec 15774 64 15775
spec 15784 15741 15785
subst 15747 15749 15620 15781 15786
* 532 1
+ 1443 15788
+ 854 15789
+ 6470 15608
= 15791 15759
= 15608 1
+ 64 3466
+ 1443 15794
+ 10762 975
+ 6562 15796
= 15797 1
+ 1443 3466
+ 64 15799
+ 6562 975
+ 10762 15801
= 15802 10780
spec 12967 3466 12968
refl 15800
law 15805
subst 15803 15799 15741 15804 15806
+ 6562 10780
= 15808 15651
spec 13129 64 13130
spec 15809 3466 15810
subst 15798 15800 15742 15807 15811
= 15608 12099
= 15607 1
* 15625 1
* 15627 5
= 15816 1
+ 59 4515
+ 69 10591
= 15819 1
+ 64 4515
+ 10762 10591
= 15822 10780
refl 15821
law 15824
subst 15823 4515 3466 10600 15825
= 15819 10604
refl 15818
law 15828
subst 15827 59 64 12159 15829
subst 15820 15821 15794 15826 15830
spec 15716 1 15722
subst 15817 15818 15794 15831 15832
= 15607 64
refl 15788
law 15835
subst 15834 532 15625 15734 15836
subst 15814 15815 15794 15833 15837
refl 15789
law 15839
subst 15813 15788 15794 15838 15840
subst 15793 15795 15742 15812 15841
refl 15790
law 15843
subst 15792 15789 15742 15842 15844
+ 1 15608
= 15609 15846
+ 1160 15789
refl 15848
law 15849
subst 15847 1160 854 15673 15850
subst 15617 15790 15743 15845 15851
subst 15617 15743 15620 15787 15852
subst 15617 15620 15621 15740 15853
subst 15611 113 17 15616 15854
subst 15601 532 127 15606 15855
mp 15597 15598 15856
intro 15857
mp 15594 1943 15858
intro 15859
gen 15860
mp 116 1943 15861
intro 15862
dne 15863
mp 15589 1943 15864
intro 15865
gen 15866
mp 131 1943 15867
intro 15868
dne 15869
intro 15870
intro 15871
gen 15872
gen 15873
gen 15874
gen 15875
mp 158 15584 15876
intro 15877
+ 5183 1
= 15879 133
imp 15880 89
all 15881
imp 15882 89
+ 1163 1
= 15884 5183
imp 15885 89
all 15886
imp 15887 89
+ 5183 8
= 15889 133
spec 15886 8 1943
+ 1163 18
= 15892 5220
+ 9915 1
= 15892 15894
= 15892 1
+ 5 5246
+ 1 15897
+ 532 113
+ 9915 5273
= 1 15900
= 15900 1
+ 15625 5220
+ 15627 15549
= 15904 1
+ 1 5246
+ 5 15906
spec 32 5246 10384
+ 252 5220
+ 5 15909
+ 569 15549
+ 17 15911
= 15912 25
= 15911 1
+ 1 5183
+ 5 1163
= 15916 8
spec 10229 112 10230
refl 15915
law 15919
subst 15917 5183 5246 15918 15920
+ 576 8
+ 5 1652
= 15922 15923
all 15924
spec 34 252 1943
spec 15925 1 15926
spec 5211 112 15927
subst 15914 15915 15906 15921 15928
refl 15910
law 15930
subst 15913 15909 15906 15929 15931
+ 15627 1
+ 17 1553
= 15933 15934
spec 10027 252 10028
spec 15935 5220 15936
subst 15905 15910 15907 15932 15937
subst 15905 15907 15898 15908 15938
+ 15625 113
+ 15627 5273
= 15941 15933
refl 15940
law 15943
subst 15942 113 5220 15195 15944
+ 1 5273
= 15900 15946
refl 15899
law 15948
subst 15947 532 15625 15734 15949
subst 15902 15940 15903 15945 15950
subst 15902 15903 15898 15939 15951
subst 15901 15899 15898 15952 15949
+ 5246 13
+ 127 569
+ 15955 10078
= 15956 1
+ 1 15625
+ 112 15958
+ 5 15627
+ 127 15960
= 15961 1
+ 112 15625
+ 1 15963
+ 127 15627
+ 5 15965
= 15966 8
+ 127 25
= 15968 15535
spec 10526 5 10527
spec 15969 252 15970
refl 15964
law 15972
subst 15967 15963 15897 15971 15973
spec 5256 15625 10534
subst 15962 15964 15898 15974 15975
+ 252 13
+ 112 15977
+ 569 10078
+ 127 15979
= 15980 128
= 15979 1
+ 1 532
+ 5 9915
= 15984 8
refl 15983
law 15986
subst 15985 532 15625 15734 15987
spec 5211 5 15927
subst 15982 15983 15958 15988 15989
refl 15978
law 15991
subst 15981 15977 15958 15990 15992
+ 15955 1
+ 127 1553
= 15994 15995
+ 532 1
= 15997 10523
all 15998
spec 23 112 1943
spec 15999 252 16000
spec 15996 13 16001
subst 15957 15978 15959 15993 16002
subst 15957 15959 15898 15976 16003
+ 5246 8
+ 15955 18
= 16006 15994
refl 16005
law 16008
subst 16007 8 13 10326 16009
+ 1 18
= 15892 16011
refl 15889
law 16013
subst 16012 5183 5246 15918 16014
subst 15896 16005 15954 16010 16015
subst 15896 15954 15898 16004 16016
subst 15896 15898 15899 15953 16017
subst 15895 113 17 15616 16018
subst 15893 532 127 15606 16019
mp 15890 15891 16020
intro 16021
mp 15888 1943 16022
intro 16023
gen 16024
mp 116 1943 16025
intro 16026
dne 16027
mp 15883 1943 16028
intro 16029
gen 16030
mp 131 1943 16031
intro 16032
dne 16033
intro 16034
intro 16035
gen 16036
gen 16037
gen 16038
gen 16039
mp 145 15878 16040
intro 16041
= 5254 17
spec 3741 8 1943
+ 252 18
= 16045 1
= 16045 13
= 1 7579
subst 16048 5273 112 1943 7701
refl 112
law 16050
subst 11902 112 5273 16049 16051
+ 1 15549
+ 7579 5
= 1 16054
= 16054 1
+ 7865 5
= 16057 1
+ 5 8917
spec 32 127 10384
+ 17 532
= 16061 25
spec 5200 1 5201
refl 5255
law 16064
subst 16062 128 8917 16063 16065
+ 7865 1
+ 17 1277
= 16067 16068
spec 10027 127 10028
spec 16069 1 16070
subst 16058 5255 16059 16066 16071
subst 16058 16059 16053 16060 16072
= 16054 13
spec 5200 5 5201
refl 5274
law 16076
subst 16074 5273 15549 16075 16077
subst 16056 15558 16053 16073 16078
subst 16055 5274 16053 16079 16077
+ 127 13
+ 252 10078
= 16082 1
+ 5 7579
= 16084 8
refl 15946
law 16086
subst 16085 5273 15549 16075 16087
spec 5212 1 5213
spec 10525 5 16089
subst 16083 15946 16053 16088 16090
= 16045 1277
refl 5254
law 16093
subst 16092 8 13 10326 16094
subst 16046 16081 16053 16091 16095
subst 16046 16053 5274 16080 16096
subst 16047 5273 112 16052 16097
subst 16046 113 17 15616 16098
mp 16043 16044 16099
intro 16100
mp 3743 1943 16101
intro 16102
gen 16103
mp 116 1943 16104
intro 16105
dne 16106
mp 2331 1943 16107
intro 16108
gen 16109
mp 116 1943 16110
intro 16111
dne 16112
intro 16113
intro 16114
gen 16115
gen 16116
gen 16117
mp 126 16042 16118
intro 16119
= 12678 1
spec 106 0 1943
= 4993 1
subst 16123 5 1 1943 12682
mp 16121 16122 16124
intro 16125
intro 16126
gen 16127
gen 16128
mp 111 16120 16129
intro 16130
= 12703 193
spec 100 51 1943
= 1 6
subst 16134 193 289 12722 15346
subst 12707 289 193 16135 12705
mp 16132 16133 16136
intro 16137
gen 16138
mp 103 16131 16139
intro 16140
spec 95 1 1943
spec 3 1 1943
mp 3 16142 16143
intro 16144
gen 16145
mp 98 16141 16146
intro 16147
= 12708 1
spec 90 0 1943
mp 16149 16150 12712
intro 16151
gen 16152
mp 93 16148 16153
intro 16154
* 69 193
* 5 193
* 17 16157
= 16156 16158
imp 84 16159
all 16160
* 59 0
* 1 0
* 5 16163
= 16162 16164
ind 84
* 69 0
= 16167 1
* 5 0
= 6316 70
= 1 16169
mul0 1
law 16172
refl 16163
law 16174
subst 16171 16163 0 16173 16175
refl 16169
law 16177
subst 16170 0 16163 16176 16178
= 1 6316
mul0 5
law 16181
subst 16180 16169 0 16182 16178
subst 2673 16169 16164 16179 16183
mul0 59
law 16185
subst 16168 0 16164 16184 16186
mp 16165 16166 16187
* 406 6
= 16189 1
+ 82 69
* 406 5
+ 16192 406
= 16193 1
+ 83 69
+ 13380 406
= 16196 1
+ 59 5
* 17 16198
+ 69 17
* 112 16200
= 16201 311
* 17 6
= 1 16203
mulS 5 1
law 16205
refl 16157
law 16207
subst 16204 16157 16198 16206 16208
refl 16199
law 16210
subst 16202 16198 16157 16209 16211
= 1 16201
+ 69 1
* 112 16214
+ 13380 311
= 16215 16216
spec 10956 59 10957
spec 16217 5 16218
subst 16213 16199 16195 16219 16211
subst 16197 16199 16158 16212 16220
= 16193 12464
refl 16191
law 16223
subst 16222 82 83 1943 16224
subst 16194 16195 16158 16221 16225
mulS 69 1
law 16227
subst 16190 16191 16158 16226 16228
intro 16229
gen 16230
mp 16161 16188 16231
gen 16232
gen 16233
mp 87 16155 16234
intro 16235
+ 112 17
* 16237 5
= 16238 1
* 1 18
* 5 16237
= 16241 1
+ 6393 64
+ 1443 10762
= 16244 1
+ 70 64
+ 148 10762
= 16247 6265
spec 66 1 1943
spec 65 5 16249
refl 16246
law 16251
subst 16248 64 59 16250 16252
+ 1 10762
= 16244 16254
spec 65 17 16249
refl 16243
law 16257
subst 16255 6393 70 16256 16258
subst 16245 16246 77 16253 16259
* 5 113
+ 1443 59
= 16261 16262
spec 73 17 10173
spec 16263 5 16264
subst 16242 16243 77 16260 16265
* 16237 1
* 1 16237
= 16267 16268
spec 66 18 1943
spec 16269 1 16270
subst 16239 16240 77 16266 16271
gen 16272
gen 16273
gen 16274
mp 81 16236 16275
intro 16276
* 17 15370
* 17 193
+ 69 16279
= 16278 16280
imp 72 16281
all 16282
* 5 12708
+ 59 16169
= 16284 16285
ind 72
* 17 12678
= 16288 1
= 69 1
+ 59 0
+ 69 0
= 16292 16214
refl 16291
law 16294
subst 16293 0 16169 16183 16295
= 1 16292
add0 59
law 16298
subst 16297 16291 59 16299 16295
subst 16290 16291 16285 16296 16300
= 16288 70
refl 16284
law 16303
subst 16302 12708 1 12712 16304
subst 16289 59 16285 16301 16305
mp 16286 16287 16306
* 112 15384
= 16308 1
* 17 9
s 18
* 112 16311
= 16312 1
+ 68 17
* 112 18
+ 16315 112
= 16316 1
+ 71 17
+ 406 148
+ 16319 112
= 16320 1
+ 70 17
+ 69 16322
+ 148 112
+ 406 16324
+ 406 1
= 16325 16326
* 112 6
= 1 16328
mulS 17 1
law 16330
refl 16279
law 16332
subst 16329 16279 16322 16331 16333
refl 16323
law 16335
subst 16327 16322 16279 16334 16336
+ 16319 1
+ 406 6265
= 16338 16339
+ 4884 5
+ 16341 1
+ 4884 8
= 16342 16343
all 16344
spec 23 69 1943
spec 16345 70 16346
spec 16340 17 16347
subst 16321 16323 16280 16337 16348
= 16316 5220
refl 16314
law 16351
subst 16350 68 71 1943 16352
subst 16317 16318 16280 16349 16353
mulS 17 8
law 16355
subst 16313 16314 16280 16354 16356
= 16308 311
addS 5 1
law 16359
refl 16278
law 16361
subst 16358 15370 9 16360 16362
subst 16309 16310 16280 16357 16363
intro 16364
gen 16365
mp 16283 16307 16366
gen 16367
gen 16368
mp 75 16277 16369
intro 16370
= 16157 14240
imp 65 16372
all 16373
= 16163 48
ind 65
= 16169 1
* 0 5
= 1 16378
spec 49 1 1943
refl 48
law 16381
subst 16379 48 0 16380 16382
subst 16377 0 48 16383 16173
mp 16375 16376 16384
= 16203 1
= 16200 1
+ 64 5
* 6 17
= 1 16389
spec 62 1 1943
spec 61 5 16391
refl 14240
law 16393
subst 16390 14240 16388 16392 16394
= 16200 42
refl 16198
law 16397
subst 16396 59 64 1943 16398
subst 16387 16388 14240 16395 16399
subst 16386 16198 14240 16400 16206
intro 16401
gen 16402
mp 16374 16385 16403
gen 16404
mp 67 16371 16405
intro 16406
* 6 193
+ 16157 193
= 16408 16409
imp 61 16410
all 16411
+ 16163 0
= 14364 16413
ind 61
= 14368 1
+ 16169 0
= 1 16417
add0 16163
law 16419
refl 16413
law 16421
subst 16418 16413 16163 16420 16422
subst 2673 16163 16413 16423 16176
subst 16416 0 16413 16424 14372
mp 16414 16415 16425
* 168 6
= 16427 1
+ 12931 168
= 16429 1
+ 60 6
+ 69 5
+ 16432 168
= 16433 1
+ 60 5
s 16435
+ 16432 17
s 16437
= 16438 1
+ 16198 1
s 16440
+ 16200 5
s 16442
= 16443 1
+ 16198 193
+ 16200 6
= 16446 15372
refl 16445
law 16448
subst 16447 16198 16157 16209 16449
= 1 16446
addS 16198 1
law 16452
subst 16451 16445 16441 16453 16449
subst 16444 16445 16409 16450 16454
= 16438 193
+ 16432 1
+ 16214 5
= 16457 16458
+ 502 1
+ 16326 5
= 16460 16461
all 16462
spec 29 59 1943
spec 16463 1 16464
spec 16459 5 16465
refl 16436
law 16467
subst 16456 16435 16440 16466 16468
subst 16439 16441 16409 16455 16469
addS 60 5
law 16471
subst 16434 16436 16409 16470 16472
= 16429 15376
subst 16474 58 60 1943 14492
subst 16430 16431 16409 16473 16475
mulS 6 1
law 16477
subst 16428 14490 16409 16476 16478
intro 16479
gen 16480
mp 16412 16426 16481
gen 16482
mp 63 16407 16483
intro 16484
* 51 193
= 16486 193
imp 56 16487
all 16488
* 51 0
= 16490 0
ind 56
mul0 51
law 16493
mp 16491 16492 16494
* 51 6
= 16496 1
+ 55 51
+ 218 51
= 16499 1
+ 55 0
s 16501
+ 218 0
s 16503
= 16504 1
s 55
= 219 193
refl 16506
law 16508
subst 16507 55 1 1943 16509
= 16504 193
add0 55
law 16512
refl 16502
law 16514
subst 16511 16501 55 16513 16515
subst 16505 16506 193 16510 16516
addS 55 0
law 16518
subst 16500 16502 193 16517 16519
mulS 51 1
law 16521
subst 16497 16498 193 16520 16522
intro 16523
gen 16524
mp 16489 16495 16525
mp 57 16485 16526
intro 16527
= 10120 1
+ 16163 1
+ 16169 5
= 16531 1
= 16531 13
refl 16530
law 16534
subst 16533 16163 0 16173 16535
subst 16532 2 1 16143 16536
mulS 1 0
law 16538
subst 16529 16530 1 16537 16539
gen 16540
mp 54 16528 16541
intro 16542
* 0 193
= 16544 0
imp 49 16545
all 16546
* 0 0
= 16548 0
ind 49
mul0 0
law 16551
mp 16549 16550 16552
* 0 6
= 16554 1
+ 48 0
+ 16378 0
= 16557 1
add0 48
law 16559
subst 16558 48 0 1943 16560
mulS 0 1
law 16562
subst 16555 16556 0 16561 16563
intro 16564
gen 16565
mp 16547 16553 16566
mp 50 16543 16567
intro 16568
= 113 25
imp 16570 5587
= 128 8
= 127 5
imp 16572 16573
all 16574
spec 40 17 1943
spec 16575 5 16576
spec 16571 1 16577
= 135 1
= 15432 1
spec 14 5 12704
subst 16580 13 8 16581 1943
subst 16579 42 8 16582 15468
mp 36 16578 16583
intro 16584
gen 16585
gen 16586
gen 16587
mp 47 16569 16588
intro 16589
+ 17 193
= 16591 15370
imp 16592 37
imp 38 16593
all 16594
= 12678 12708
imp 16596 104
ind 38
subst 16123 12708 1 12712 1943
subst 3430 12678 1 16599 15389
intro 16600
mp 16597 16598 16601
= 15427 9
inj 25 8
law 16604
+ 112 6
= 16606 1
subst 16607 15370 9 16360 1943
= 1 16606
addS 17 1
law 16610
refl 16591
law 16612
subst 16609 16591 15427 16611 16613
subst 15430 16591 9 16608 16614
mp 16603 16605 16615
mp 36 1943 16616
intro 16617
intro 16618
gen 16619
mp 16595 16602 16620
gen 16621
gen 16622
mp 41 16590 16623
intro 16624
+ 112 18
= 16626 1
+ 16237 5
= 16628 1
+ 10078 1
+ 17 112
+ 16631 1
= 16632 10807
spec 10027 17 10028
spec 16633 1 16634
= 16628 13
spec 5221 5 5222
refl 19
law 16638
subst 16636 18 10078 16637 16639
subst 16629 16630 31 16635 16640
= 1 16628
+ 16237 1
= 16643 10806
spec 5276 5 5277
spec 16644 1 16645
subst 16642 19 20 16646 16639
subst 16627 19 31 16641 16647
gen 16648
gen 16649
gen 16650
mp 35 16625 16651
intro 16652
+ 17 13
+ 135 17
= 1 16655
spec 5276 1 5277
spec 10026 5 16657
refl 26
law 16659
subst 16656 26 16654 16658 16660
= 16626 113
refl 20
law 16663
subst 16662 8 13 10326 16664
subst 16627 16654 26 16661 16665
subst 16629 20 26 16666 16646
gen 16667
gen 16668
gen 16669
mp 30 16653 16670
intro 16671
+ 18 193
+ 17 15370
= 16673 16674
imp 21 16675
all 16676
+ 8 0
+ 5 12708
= 16678 16679
ind 21
+ 18 0
= 16682 1
= 18 25
= 1 12678
refl 12708
law 16686
subst 16685 12708 1 12712 16687
refl 8
law 16689
subst 16684 1 12708 16688 16690
add0 8
law 16692
subst 16683 8 16679 16691 16693
mp 16680 16681 16694
+ 16237 6
= 16696 1
s 19
s 16628
= 16699 1
s 20
s 16626
= 16702 1
+ 17 9
+ 112 16311
= 16705 113
= 1 15384
subst 16707 15370 9 16360 15400
refl 16704
law 16709
subst 16706 9 15370 16708 16710
= 1 16705
addS 17 8
law 16713
subst 16712 16704 16701 16714 16710
subst 16703 16704 16674 16711 16715
= 16699 193
refl 16698
law 16718
subst 16717 19 20 1943 16719
subst 16700 16701 16674 16716 16720
addS 18 1
law 16722
subst 16697 16698 16674 16721 16723
intro 16724
gen 16725
mp 16677 16695 16726
gen 16727
gen 16728
mp 24 16672 16729
intro 16730
= 15370 12650
imp 14 16732
all 16733
= 12708 2
ind 14
+ 0 5
= 1 16737
refl 2
law 16739
subst 16738 2 1 16143 16740
subst 16121 1 2 16741 12712
mp 16735 16736 16742
= 16311 1
s 13
= 1 12653
spec 11 1 1943
spec 10 5 16747
subst 16746 12650 16745 16748 12724
= 16311 193
refl 9
law 16751
subst 16750 8 13 1943 16752
subst 16744 16745 12650 16749 16753
subst 15385 9 12650 16754 16360
intro 16755
gen 16756
mp 16734 16743 16757
gen 16758
mp 16 16731 16759
intro 16760
+ 6 193
s 15370
= 16762 16763
imp 10 16764
all 16765
+ 193 0
= 16767 12709
ind 10
+ 6 0
= 16770 1
subst 15324 1 12708 16688 15346
add0 193
law 16773
subst 16771 193 12709 16772 16774
mp 16768 16769 16775
+ 168 6
= 16777 1
s 7
s 12656
= 16780 1
s 9
s 16311
= 16783 193
refl 16782
law 16785
subst 16784 9 15370 16708 16786
= 16780 193
refl 16779
law 16789
subst 16788 7 9 1943 16790
subst 16781 16782 16763 16787 16791
addS 6 1
law 16793
subst 16778 16779 16763 16792 16794
intro 16795
gen 16796
mp 16766 16776 16797
gen 16798
mp 12 16761 16799
intro 16800
+ 0 193
= 16802 193
imp 3 16803
all 16804
+ 0 0
= 16806 0
ind 3
add0 0
law 16809
mp 16807 16808 16810
+ 0 6
= 16812 1
s 2
s 16737
= 16815 193
refl 16814
law 16817
subst 16816 2 1 1943 16818
addS 0 1
law 16820
subst 16813 16814 193 16819 16821
intro 16822
gen 16823
mp 16805 16811 16824
mp 4 16801 16825"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 3
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 10 result9
    (link Peanis.Theory.pa target part9.rest 3 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n2 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (n5 * n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → ((∃ n3 : Nat, ((n1 + n3) = n0)) → (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n2)) ∧ (∃ n6 : Nat, (((Nat.succ n2) + n6) = (n5 * n0)))))))))) → ((((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n2 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n2)) ∧ (∃ n6 : Nat, (((Nat.succ n2) + n6) = (n5 * n1)))))))))) → (∃ n5 : Nat, ((n3 + n5) = n4))))))))))) :=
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
