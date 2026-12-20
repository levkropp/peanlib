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
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n10
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n12
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
v n7
s 73
+ 74 3
v n8
s 76
* 77 5
s 78
= 75 79
imp 80 9
all 81
imp 82 9
* 3 79
+ 84 73
= 13 85
imp 86 9
all 87
imp 88 9
imp 89 9
imp 83 90
imp 91 9
imp 92 9
imp 72 93
imp 94 9
imp 95 9
imp 22 96
imp 97 9
imp 98 9
all 99
imp 100 9
imp 101 9
all 102
imp 103 9
= 39 0
= 32 0
imp 105 106
+ 1 3
v n5
= 108 109
imp 110 9
all 111
imp 112 9
v n6
= 31 114
imp 115 9
all 116
imp 117 9
* 109 39
+ 119 3
= 120 73
imp 121 9
imp 118 122
imp 123 9
imp 124 9
all 125
imp 126 9
imp 113 127
imp 128 9
imp 107 129
imp 130 9
+ 76 3
= 132 1
imp 133 9
all 134
imp 135 9
= 13 0
imp 136 137
imp 106 137
= 4 76
imp 140 9
all 141
imp 142 9
= 108 39
imp 144 9
all 145
imp 146 9
= 24 76
imp 148 9
all 149
imp 150 9
v n13
* 5 152
s 153
+ 154 3
= 155 55
imp 156 9
all 157
imp 158 9
+ 60 153
= 39 160
imp 161 9
all 162
imp 163 9
imp 164 9
imp 159 165
imp 166 9
imp 48 167
imp 151 168
all 169
all 170
s 32
+ 172 3
s 114
* 174 5
s 175
= 173 176
imp 177 9
all 178
imp 179 9
* 3 176
+ 181 32
= 13 182
imp 183 9
all 184
imp 185 9
imp 186 9
imp 180 187
imp 188 9
imp 189 9
imp 171 190
imp 191 9
imp 192 9
imp 22 193
imp 194 9
imp 195 9
all 196
imp 197 9
imp 198 9
all 199
imp 200 9
+ 5 3
= 202 109
imp 203 9
all 204
imp 205 9
s 109
+ 207 3
v n9
* 5 209
= 208 210
imp 211 9
all 212
imp 213 9
imp 214 9
imp 206 215
imp 216 9
imp 217 9
imp 201 218
imp 219 9
imp 220 9
all 221
imp 222 9
imp 147 223
imp 143 224
imp 225 9
imp 139 226
imp 227 9
imp 228 9
imp 138 229
imp 230 9
= 5 0
imp 136 232
= 114 0
imp 234 232
= 108 73
imp 236 9
all 237
imp 238 9
= 24 73
imp 240 9
all 241
imp 242 9
imp 243 168
all 244
all 245
* 207 5
s 247
= 173 248
imp 249 9
all 250
imp 251 9
* 3 248
+ 253 32
= 13 254
imp 255 9
all 256
imp 257 9
imp 258 9
imp 252 259
imp 260 9
imp 261 9
imp 246 262
imp 263 9
imp 264 9
imp 22 265
imp 266 9
imp 267 9
all 268
imp 269 9
imp 270 9
all 271
imp 272 9
= 202 76
imp 274 9
all 275
imp 276 9
+ 77 3
= 278 210
imp 279 9
all 280
imp 281 9
imp 282 9
imp 277 283
imp 284 9
imp 285 9
imp 273 286
imp 287 9
imp 288 9
all 289
imp 290 9
imp 239 291
imp 143 292
imp 293 9
imp 235 294
imp 295 9
imp 296 9
imp 233 297
imp 298 9
+ 114 3
= 300 13
imp 301 9
all 302
imp 303 9
+ 109 3
= 305 5
imp 304 306
+ 13 3
= 308 114
imp 309 9
all 310
imp 311 9
= 3 0
imp 312 313
imp 314 9
imp 307 315
imp 316 9
= 13 3
imp 317 318
imp 299 319
imp 231 320
imp 131 321
imp 104 322
all 323
all 324
all 325
all 326
all 327
all 328
all 329
all 330"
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
s 51
+ 223 1
* 51 5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 1 226
+ 231 51
= 17 232
imp 233 89
all 234
imp 235 89
imp 236 89
imp 230 237
imp 238 89
= 169 0
imp 240 89
all 241
imp 242 89
* 168 112
s 244
= 7 245
imp 246 89
all 247
imp 248 89
* 1 245
+ 250 5
= 127 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 249 256
imp 257 89
v n5
* 5 259
s 260
+ 261 1
s 168
* 263 112
s 264
= 262 265
imp 266 89
all 267
imp 268 89
* 1 265
+ 270 260
= 127 271
imp 272 89
all 273
imp 274 89
imp 275 89
imp 269 276
imp 277 89
imp 258 278
imp 243 279
all 280
all 281
imp 239 89
imp 282 283
imp 284 89
imp 285 89
imp 239 286
imp 287 89
imp 288 89
all 289
imp 290 89
imp 291 89
all 292
imp 293 89
all 294
+ 51 1
= 296 6
imp 297 89
all 298
imp 299 89
all 300
= 296 17
imp 302 89
all 303
imp 304 89
= 296 5
imp 306 89
all 307
imp 308 89
= 296 69
imp 310 89
all 311
imp 312 89
imp 309 313
imp 305 314
all 315
all 316
* 112 1
= 318 17
imp 319 89
all 320
imp 321 89
= 318 69
imp 323 89
all 324
imp 325 89
imp 322 326
all 327
all 328
all 329
imp 173 108
all 331
all 332
= 25 69
imp 334 89
all 335
imp 336 89
imp 309 337
all 338
all 339
= 8 112
imp 341 89
all 342
imp 343 89
= 59 17
imp 345 89
all 346
imp 347 89
imp 344 348
imp 309 349
all 350
imp 121 89
imp 351 352
imp 353 89
imp 354 89
imp 309 355
imp 356 89
imp 357 89
all 358
imp 359 89
all 360
all 361
s 112
= 7 363
imp 364 89
all 365
imp 366 89
* 363 1
+ 368 5
= 369 17
imp 370 89
all 371
imp 372 89
imp 373 89
imp 367 374
imp 375 89
imp 376 89
all 377
imp 378 89
all 379
all 380
* 245 1
+ 382 5
= 383 127
imp 384 89
all 385
imp 386 89
imp 387 89
imp 249 388
imp 389 89
imp 390 258
all 391
all 392
all 393
all 394
imp 258 89
all 396
imp 397 89
all 398
all 399
all 400
imp 309 197
all 402
* 5 5
* 5 404
s 405
= 58 406
imp 407 89
all 408
imp 409 89
imp 309 410
all 411
* 112 17
* 413 59
* 148 70
= 414 415
all 416
all 417
all 418
all 419
= 296 127
imp 421 89
all 422
imp 423 89
= 8 127
imp 425 89
all 426
imp 427 89
= 59 259
imp 429 89
all 430
imp 431 89
imp 428 432
imp 309 433
all 434
= 25 112
imp 436 89
all 437
imp 438 89
* 168 259
s 440
* 441 5
* 363 259
s 443
* 444 1
s 445
= 442 446
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
imp 219 453
imp 439 454
imp 435 455
imp 424 456
all 457
all 458
all 459
all 460
s 70
* 5 462
+ 463 1
* 17 464
s 465
s 69
* 467 462
= 466 468
all 469
all 470
all 471
= 59 112
imp 473 89
all 474
imp 475 89
imp 204 476
imp 309 477
all 478
= 7 112
imp 480 89
all 481
imp 482 89
* 6 127
s 484
* 485 1
* 363 127
s 487
* 488 17
s 489
= 486 490
imp 491 89
all 492
imp 493 89
imp 483 494
all 495
imp 496 89
all 497
imp 498 89
imp 479 499
imp 305 500
all 501
all 502
s 368
+ 413 5
* 504 505
+ 17 506
* 1 505
+ 508 17
* 509 363
+ 510 5
= 507 511
all 512
all 513
all 514
all 515
= 169 488
imp 517 89
all 518
imp 519 89
* 1 488
+ 521 17
= 259 522
imp 523 89
all 524
imp 525 89
imp 526 89
imp 520 527
imp 528 89
* 488 1
= 530 5
imp 531 89
all 532
imp 533 89
+ 259 5
= 535 522
imp 536 89
all 537
imp 538 89
imp 539 89
imp 520 540
imp 541 89
imp 534 542
imp 529 543
all 544
all 545
all 546
all 547
all 548
= 296 112
imp 550 89
all 551
imp 552 89
= 59 127
imp 554 89
all 555
imp 556 89
imp 344 557
imp 309 558
all 559
= 5 522
imp 561 89
all 562
imp 563 89
imp 564 89
imp 520 565
imp 566 89
= 169 259
imp 568 89
all 569
imp 570 89
v n6
* 168 572
s 573
= 7 574
imp 575 89
all 576
imp 577 89
v n7
* 1 574
+ 580 5
= 579 581
imp 582 89
all 583
imp 584 89
imp 585 89
imp 578 586
imp 587 89
= 112 581
imp 589 89
all 590
imp 591 89
imp 592 89
imp 578 593
imp 594 89
imp 588 595
imp 571 596
all 597
all 598
imp 599 89
imp 567 600
imp 601 89
imp 602 89
all 603
imp 604 89
imp 344 605
imp 560 606
imp 553 607
all 608
all 609
all 610
all 611
imp 258 428
all 613
all 614
all 615
all 616
s 127
+ 618 1
s 259
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 259
* 618 1
+ 628 17
= 629 259
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 363
imp 640 89
all 641
imp 642 89
+ 368 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 369 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 367 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 258 390
all 665
all 666
all 667
all 668
= 7 488
imp 670 89
all 671
imp 672 89
+ 521 5
= 259 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 529 682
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
imp 588 707
imp 571 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 351 715
imp 309 716
all 717
all 718
all 719
all 720
+ 363 1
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
= 169 572
imp 737 89
all 738
imp 739 89
* 168 579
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
imp 756 258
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
imp 789 588
imp 571 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 259 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 588
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 579
s 815
+ 816 1
= 817 265
imp 818 89
all 819
imp 820 89
+ 270 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 258 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 239 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 572
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 259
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
imp 239 876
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
= 113 127
imp 894 89
all 895
imp 896 89
= 18 112
imp 897 898
= 5 0
imp 132 900
imp 901 89
imp 899 902
imp 903 89
= 159 127
imp 905 89
all 906
imp 907 89
imp 908 204
imp 904 909
all 910
all 911
all 912
all 913
imp 186 89
imp 915 204
all 916
all 917
= 224 112
imp 919 89
all 920
imp 921 89
= 113 51
imp 923 89
all 924
imp 925 89
imp 926 191
imp 900 191
* 5 747
s 929
+ 930 1
= 931 265
imp 932 89
all 933
imp 934 89
+ 270 929
= 127 936
imp 937 89
all 938
imp 939 89
imp 940 89
imp 935 941
imp 942 89
imp 258 943
imp 740 944
all 945
all 946
imp 947 834
imp 948 89
imp 949 89
imp 239 950
imp 951 89
imp 952 89
all 953
imp 954 89
imp 955 89
all 956
imp 957 89
* 5 127
= 722 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 344 964
imp 965 89
imp 966 89
imp 958 967
imp 968 89
imp 969 89
all 970
imp 971 89
imp 305 972
imp 922 973
imp 974 89
imp 928 975
imp 976 89
imp 977 89
imp 927 978
imp 979 89
imp 980 972
imp 305 981
imp 922 982
all 983
all 984
all 985
= 70 5
imp 987 89
all 988
imp 989 89
imp 192 108
imp 990 991
all 992
all 993
* 5 572
s 995
+ 996 1
= 997 265
imp 998 89
all 999
imp 1000 89
+ 270 995
= 127 1002
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
imp 1001 1007
imp 1008 89
imp 258 1009
imp 243 1010
all 1011
all 1012
= 722 226
imp 1014 89
all 1015
imp 1016 89
+ 231 112
= 17 1018
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 1017 1023
imp 1024 89
imp 1025 89
imp 1013 1026
imp 1027 89
imp 1028 89
imp 239 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
= 1 51
imp 1037 1038
all 1039
all 1040
= 722 859
imp 1042 89
all 1043
imp 1044 89
+ 864 112
= 17 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1045 1051
imp 1052 89
imp 1053 89
imp 853 1054
imp 1055 89
imp 1056 89
imp 239 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
= 169 579
imp 1066 89
all 1067
imp 1068 89
imp 1069 944
all 1070
all 1071
* 620 5
s 1073
= 722 1074
imp 1075 89
all 1076
imp 1077 89
* 1 1074
+ 1079 112
= 17 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1078 1085
imp 1086 89
imp 1087 89
imp 1072 1088
imp 1089 89
imp 1090 89
imp 239 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
* 1 112
= 5 1100
imp 1101 89
imp 1099 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 1065 1107
all 1108
all 1109
all 1110
= 619 1074
imp 1112 89
all 1113
imp 1114 89
+ 1079 127
= 17 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1115 1121
imp 1122 89
imp 1123 89
imp 1072 1124
imp 1125 89
imp 1126 89
imp 239 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1099 104
imp 1135 1136
all 1137
all 1138
all 1139
all 1140
* 5 780
s 1142
+ 1143 1
= 1144 265
imp 1145 89
all 1146
imp 1147 89
+ 270 1142
= 127 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 1148 1154
imp 1155 89
imp 258 1156
imp 740 1157
all 1158
all 1159
imp 1160 834
imp 1161 89
imp 1162 89
imp 239 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
+ 747 572
= 169 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 1157
all 1177
all 1178
* 259 112
s 1180
+ 1181 1
+ 572 127
s 1183
* 1184 5
s 1185
= 1182 1186
imp 1187 89
all 1188
imp 1189 89
* 1 1186
+ 1191 1180
= 17 1192
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
imp 1190 1197
imp 1198 89
imp 1199 89
imp 1179 1200
imp 1201 89
imp 1202 89
imp 239 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1171 1211
all 1212
all 1213
imp 845 1214
all 1215
all 1216
all 1217
= 169 747
imp 1219 89
all 1220
imp 1221 89
imp 1222 1157
all 1223
all 1224
* 846 5
s 1226
= 619 1227
imp 1228 89
all 1229
imp 1230 89
* 1 1227
+ 1232 127
= 17 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1231 1238
imp 1239 89
imp 1240 89
imp 1225 1241
imp 1242 89
imp 1243 89
imp 239 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 1069 1157
all 1253
all 1254
imp 1255 1088
imp 1256 89
imp 1257 89
imp 239 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 990
imp 1252 1267
imp 132 1268
all 1269
all 1270
all 1271
all 1272
all 1273
imp 845 309
all 1275
all 1276
imp 309 1277
all 1278
= 296 259
imp 1280 89
all 1281
imp 1282 89
imp 1266 108
imp 1252 1284
imp 132 1285
imp 1283 1286
all 1287
all 1288
all 1289
all 1290
all 1291
= 224 259
imp 1293 89
all 1294
imp 1295 89
+ 259 1
= 1297 51
imp 1298 89
all 1299
imp 1300 89
= 17 0
imp 1301 1302
= 112 0
imp 1304 1302
v n10
* 5 1306
s 1307
+ 1308 1
= 1309 265
imp 1310 89
all 1311
imp 1312 89
+ 270 1307
= 127 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1313 1319
imp 1320 89
imp 258 1321
imp 1222 1322
all 1323
all 1324
= 722 1227
imp 1326 89
all 1327
imp 1328 89
+ 1232 112
= 17 1330
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 1329 1335
imp 1336 89
imp 1337 89
imp 1325 1338
imp 1339 89
imp 1340 89
imp 239 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
= 8 259
imp 1350 89
all 1351
imp 1352 89
+ 620 1
= 1354 995
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
imp 1353 1359
imp 1360 89
imp 1361 89
imp 1349 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 424 1367
imp 1296 1368
imp 1369 89
imp 1305 1370
imp 1371 89
imp 1372 89
imp 1303 1373
imp 1374 89
= 722 17
imp 1376 89
all 1377
imp 1378 89
= 619 5
imp 1380 89
all 1381
imp 1382 89
imp 1171 1383
imp 1379 1384
imp 1375 1385
imp 424 1386
imp 1296 1387
all 1388
all 1389
all 1390
all 1391
all 1392
imp 428 439
imp 1171 1394
imp 1375 1395
imp 1296 1396
all 1397
all 1398
all 1399
all 1400
all 1401
+ 69 1
= 1403 112
imp 1404 89
imp 483 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 309 1413
all 1414
all 1415
= 1 112
imp 1302 1417
+ 318 5
= 1419 127
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
imp 483 1424
imp 1425 89
imp 553 1426
imp 1427 89
imp 1418 1428
imp 1429 89
imp 1407 1430
all 1431
all 1432
all 1433
all 1434
= 1 17
imp 900 1436
+ 70 5
= 1438 112
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
imp 219 1443
imp 1444 89
imp 305 1445
imp 1446 89
imp 1437 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
all 1452
all 1453
= 722 259
imp 1455 89
all 1456
imp 1457 89
* 127 112
+ 1459 17
= 1460 259
imp 1461 89
imp 1458 1462
imp 1463 89
= 7 259
imp 1465 89
all 1466
imp 1467 89
* 127 5
+ 1469 1
= 1470 259
imp 1471 89
imp 1468 1472
imp 1473 89
= 112 5
= 17 1
imp 1476 89
imp 1475 1477
imp 1478 89
imp 1474 1479
imp 1464 1480
all 1481
all 1482
all 1483
all 1484
all 1485
all 1486
imp 1302 900
= 7 127
imp 1489 89
all 1490
imp 1491 89
+ 413 1
= 1493 127
imp 1494 89
imp 1492 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 553 1500
imp 1501 89
imp 1488 1502
imp 1503 89
imp 1430 1407
imp 1504 1505
imp 553 1506
all 1507
all 1508
all 1509
all 1510
imp 1430 1404
imp 1504 1512
all 1513
all 1514
all 1515
all 1516
imp 305 1410
imp 1518 89
imp 928 1519
imp 1520 89
all 1405
imp 1522 89
imp 1521 1523
all 1524
all 1525
all 1526
= 619 112
imp 1528 89
all 1529
imp 1530 89
s 133
+ 1532 1
= 1533 135
imp 1534 89
all 1535
imp 1536 89
imp 108 1537
imp 1531 1538
all 1539
all 1540
all 1541
all 1542
* 17 6
= 722 1544
imp 1545 89
all 1546
imp 1547 89
imp 1521 1548
imp 305 1549
all 1550
all 1551
all 1552
+ 148 1
= 1554 127
imp 1555 89
all 1556
imp 1557 89
imp 204 1558
imp 1558 204
imp 1560 89
imp 1559 1561
imp 1562 89
imp 1504 1563
imp 553 1564
all 1565
all 1566
all 1567
all 1568
imp 1171 428
imp 439 1570
imp 1375 1571
imp 424 1572
imp 1296 1573
all 1574
all 1575
all 1576
all 1577
all 1578
= 8 0
imp 1580 89
all 1581
imp 1582 89
imp 1583 191
all 1584
imp 980 191
imp 926 1586
all 1587
all 1588
all 1589
all 1573
all 1591
all 1592
all 1593
all 1594
= 25 51
imp 1596 89
all 1597
imp 1598 89
imp 1599 191
= 0 0
imp 1601 191
= 224 17
imp 1603 89
all 1604
imp 1605 89
= 296 0
imp 1607 89
all 1608
imp 1609 89
* 5 112
= 296 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1583 1616
imp 1617 89
imp 1618 89
imp 845 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1610 1624
imp 1606 1625
imp 1626 89
imp 1602 1627
imp 1628 89
imp 1629 89
imp 1600 1630
imp 1631 89
imp 1632 191
all 1633
all 1634
imp 1302 191
imp 1492 1556
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 553 1641
imp 1642 89
imp 1636 1643
imp 1644 89
imp 1645 104
imp 1504 1646
all 1647
all 1648
all 1649
all 1650
= 1403 0
imp 1652 89
imp 483 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 305 1658
imp 1659 89
imp 928 1660
imp 1661 89
imp 1662 191
all 1663
all 1664
+ 747 1
= 1666 51
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
hyp
= 572 0
imp 1673 89
= 224 747
imp 1675 89
all 1676
imp 1677 89
= 112 1
imp 428 1679
imp 692 1680
spec 214 17 1672
spec 1681 1 1682
imp 1302 89
v n13
* 5 1685
s 1686
+ 1687 1
= 1688 265
imp 1689 89
all 1690
imp 1691 89
+ 270 1686
= 127 1693
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 1692 1698
imp 1699 89
imp 258 1700
imp 1222 1701
all 1702
all 1703
imp 1704 1338
imp 1705 89
imp 1706 89
imp 239 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
all 1716
v n14
* 5 1718
s 1719
+ 1720 1
= 1721 265
imp 1722 89
all 1723
imp 1724 89
+ 270 1719
= 127 1726
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
imp 1725 1731
imp 1732 89
imp 258 1733
imp 740 1734
all 1735
all 1736
imp 1737 834
imp 1738 89
imp 1739 89
imp 239 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
spec 892 579 1672
spec 1751 17 1752
= 128 17
imp 1754 89
all 1755
imp 1756 89
+ 579 127
+ 1758 1
= 1759 112
imp 1760 89
all 1761
imp 1762 89
+ 579 1
= 1764 112
imp 1765 89
all 1766
imp 1767 89
+ 572 5
= 1769 17
imp 1768 1770
= 113 579
imp 1772 89
all 1773
imp 1774 89
imp 1775 900
imp 1776 89
imp 1771 1777
imp 1778 89
= 1666 127
imp 1780 89
all 1781
imp 1782 89
+ 579 17
= 1784 112
imp 1783 1785
= 128 747
imp 1787 89
all 1788
imp 1789 89
imp 1790 1302
imp 1791 89
imp 1786 1792
imp 1793 89
+ 747 5
+ 1795 1
= 1796 127
imp 1797 89
all 1798
imp 1799 89
imp 1800 344
imp 1794 1801
+ 780 1
= 1803 259
imp 1804 89
all 1805
imp 1806 89
= 1795 127
imp 1807 1808
= 1297 780
imp 1810 89
all 1811
imp 1812 89
imp 1813 900
imp 1814 89
imp 1809 1815
imp 1816 89
+ 780 5
+ 1818 1
= 1819 259
imp 1820 89
all 1821
imp 1822 89
imp 1823 204
imp 1817 1824
all 1825
= 113 572
imp 1827 89
all 1828
imp 1829 89
= 18 259
imp 1830 1831
+ 572 1
= 1833 112
imp 1834 89
all 1835
imp 1836 89
imp 1837 900
imp 1838 89
imp 1832 1839
imp 1840 89
= 159 572
imp 1842 89
all 1843
imp 1844 89
imp 1845 204
imp 1841 1846
all 1847
all 1848
spec 913 17 1672
spec 1849 572 1850
spec 1826 5 1851
spec 1802 112 1852
mp 1779 1853 1672
* 572 5
+ 1855 1
= 1856 747
imp 1857 89
all 1858
imp 1859 89
v n11
+ 1861 747
= 169 1862
imp 1863 89
all 1864
imp 1865 89
imp 1866 1701
all 1867
all 1868
* 747 112
s 1870
+ 1871 1
+ 780 572
s 1873
* 1874 5
s 1875
= 1872 1876
imp 1877 89
all 1878
imp 1879 89
* 1 1876
+ 1881 1870
= 17 1882
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
imp 1880 1887
imp 1888 89
imp 1889 89
imp 1869 1890
imp 1891 89
imp 1892 89
imp 239 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
= 1803 51
imp 1902 89
all 1903
imp 1904 89
imp 1905 1302
= 579 0
imp 1907 1302
= 224 780
imp 1909 89
all 1910
imp 1911 89
= 296 747
imp 1913 89
all 1914
imp 1915 89
imp 1222 1734
all 1917
all 1918
imp 1919 1338
imp 1920 89
imp 1921 89
imp 239 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
= 8 780
imp 1931 89
all 1932
imp 1933 89
s 780
+ 1935 1
= 1936 1307
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
imp 1934 1941
imp 1942 89
imp 1943 89
imp 1930 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 1916 1949
imp 1912 1950
imp 1951 89
imp 1908 1952
imp 1953 89
imp 1954 89
imp 1906 1955
imp 1956 89
= 224 1306
imp 1958 89
all 1959
imp 1960 89
+ 1306 1
= 1962 51
imp 1963 89
all 1964
imp 1965 89
imp 1966 1304
= 747 0
imp 1968 1304
= 296 780
imp 1970 89
all 1971
imp 1972 89
= 169 780
imp 1974 89
all 1975
imp 1976 89
v n15
* 5 1978
s 1979
+ 1980 1
= 1981 265
imp 1982 89
all 1983
imp 1984 89
+ 270 1979
= 127 1986
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
imp 1985 1991
imp 1992 89
imp 258 1993
imp 1977 1994
all 1995
all 1996
s 579
* 1998 5
s 1999
= 722 2000
imp 2001 89
all 2002
imp 2003 89
* 1 2000
+ 2005 112
= 17 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 2004 2011
imp 2012 89
imp 2013 89
imp 1997 2014
imp 2015 89
imp 2016 89
imp 239 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
= 8 1306
imp 2026 89
all 2027
imp 2028 89
s 1306
+ 2030 1
* 5 1861
= 2031 2032
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
imp 2029 2037
imp 2038 89
imp 2039 89
imp 2025 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 1973 2045
imp 1961 2046
imp 2047 89
imp 1969 2048
imp 2049 89
imp 2050 89
imp 1967 2051
imp 2052 89
v n12
+ 2054 780
= 169 2055
imp 2056 89
all 2057
imp 2058 89
imp 2059 1734
all 2060
all 2061
+ 1306 579
s 2063
* 2064 5
s 2065
= 722 2066
imp 2067 89
all 2068
imp 2069 89
* 1 2066
+ 2071 112
= 17 2072
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
imp 2070 2077
imp 2078 89
imp 2079 89
imp 2062 2080
imp 2081 89
imp 2082 89
imp 239 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
+ 747 259
+ 2092 1
= 2093 127
imp 2094 89
all 2095
imp 2096 89
imp 1934 2097
imp 2091 2098
imp 2053 2099
imp 1961 2100
* 259 1
= 224 1861
imp 2103 89
all 2104
imp 2105 89
+ 1861 1
= 2107 51
imp 2108 89
all 2109
imp 2110 89
= 127 0
imp 2111 2112
= 780 0
imp 2114 2112
= 296 1306
imp 2116 89
all 2117
imp 2118 89
= 169 1306
imp 2120 89
all 2121
imp 2122 89
v n16
* 5 2124
s 2125
+ 2126 1
= 2127 265
imp 2128 89
all 2129
imp 2130 89
+ 270 2125
= 127 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 2131 2137
imp 2138 89
imp 258 2139
imp 2123 2140
all 2141
all 2142
s 747
* 2144 5
s 2145
= 722 2146
imp 2147 89
all 2148
imp 2149 89
* 1 2146
+ 2151 112
= 17 2152
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 2150 2157
imp 2158 89
imp 2159 89
imp 2143 2160
imp 2161 89
imp 2162 89
imp 239 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
= 8 1861
imp 2172 89
all 2173
imp 2174 89
s 1861
+ 2176 1
* 5 2054
= 2177 2178
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
imp 2175 2183
imp 2184 89
imp 2185 89
imp 2171 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2119 2191
imp 2106 2192
imp 2193 89
imp 2115 2194
imp 2195 89
imp 2196 89
imp 2113 2197
imp 2198 89
imp 740 1994
all 2200
all 2201
imp 2202 834
imp 2203 89
imp 2204 89
imp 239 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
= 25 259
imp 2214 89
all 2215
imp 2216 89
imp 2029 2217
imp 2213 2218
imp 2199 2219
imp 2106 2220
all 2221
+ 572 112
= 224 2054
imp 2224 89
all 2225
imp 2226 89
+ 2054 1
= 2228 51
imp 2229 89
all 2230
imp 2231 89
imp 2232 1302
= 1306 0
imp 2234 1302
= 296 1861
imp 2236 89
all 2237
imp 2238 89
v n17
* 5 2240
s 2241
+ 2242 1
= 2243 265
imp 2244 89
all 2245
imp 2246 89
+ 270 2241
= 127 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2247 2253
imp 2254 89
imp 258 2255
imp 1222 2256
all 2257
all 2258
imp 2259 1338
imp 2260 89
imp 2261 89
imp 239 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
= 8 2054
imp 2271 89
all 2272
imp 2273 89
s 2054
+ 2275 1
= 2276 1686
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
imp 2274 2281
imp 2282 89
imp 2283 89
imp 2270 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2239 2289
imp 2227 2290
imp 2291 89
imp 2235 2292
imp 2293 89
imp 2294 89
imp 2233 2295
imp 2296 89
imp 740 2140
all 2298
all 2299
imp 2300 834
imp 2301 89
imp 2302 89
imp 239 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2175 439
imp 2311 2312
imp 2297 2313
imp 2227 2314
all 2315
all 2316
= 224 1685
imp 2318 89
all 2319
imp 2320 89
+ 1685 1
= 2322 51
imp 2323 89
all 2324
imp 2325 89
imp 2326 1302
v n18
* 5 2328
s 2329
+ 2330 1
= 2331 265
imp 2332 89
all 2333
imp 2334 89
+ 270 2329
= 127 2336
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
imp 2335 2341
imp 2342 89
imp 258 2343
imp 1222 2344
all 2345
all 2346
imp 2347 1338
imp 2348 89
imp 2349 89
imp 239 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
= 1354 1719
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 1353 2363
imp 2364 89
imp 2365 89
imp 2358 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 424 2371
imp 2321 2372
imp 2373 89
imp 1305 2374
imp 2375 89
imp 2376 89
imp 2327 2377
imp 2378 89
imp 740 2256
all 2380
all 2381
imp 2382 834
imp 2383 89
imp 2384 89
imp 239 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 1394
imp 2379 2394
imp 2321 2395
all 2396
all 2397
all 2398
spec 1401 747 1672
spec 2399 579 2400
spec 2317 17 2401
spec 2222 2223 2402
spec 2101 2102 2403
mp 1912 2404 1672
mp 1957 2405 1672
imp 1977 1734
all 2407
all 2408
imp 2409 2014
imp 2410 89
imp 2411 89
imp 239 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
* 780 112
s 2421
+ 2422 1
= 2423 2066
imp 2424 89
all 2425
imp 2426 89
+ 2071 2421
= 17 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2427 2433
imp 2434 89
imp 2435 89
imp 2062 2436
imp 2437 89
imp 2438 89
imp 239 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2420 2447
+ 1685 572
= 169 2449
imp 2450 89
all 2451
imp 2452 89
imp 2453 1994
all 2454
all 2455
* 1306 112
s 2457
+ 2458 1
+ 1861 127
s 2460
* 2461 5
s 2462
= 2459 2463
imp 2464 89
all 2465
imp 2466 89
* 1 2463
+ 2468 2457
= 17 2469
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
imp 2467 2474
imp 2475 89
imp 2476 89
imp 2456 2477
imp 2478 89
imp 2479 89
imp 239 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2213 2488
all 2489
= 169 1861
imp 2491 89
all 2492
imp 2493 89
imp 2494 1701
all 2495
all 2496
+ 2144 1
* 1935 5
s 2499
= 2498 2500
imp 2501 89
all 2502
imp 2503 89
* 1 2500
+ 2505 747
= 17 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 2504 2511
imp 2512 89
imp 2513 89
imp 2497 2514
imp 2515 89
imp 2516 89
imp 239 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
= 169 2054
imp 2526 89
all 2527
imp 2528 89
imp 2529 1734
all 2530
all 2531
* 2030 5
s 2533
= 722 2534
imp 2535 89
all 2536
imp 2537 89
* 1 2534
+ 2539 112
= 17 2540
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
imp 2538 2545
imp 2546 89
imp 2547 89
imp 2532 2548
imp 2549 89
imp 2550 89
imp 239 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
+ 1718 572
= 169 2560
imp 2561 89
all 2562
imp 2563 89
imp 2564 2140
all 2565
all 2566
+ 2054 127
s 2568
* 2569 5
s 2570
= 1182 2571
imp 2572 89
all 2573
imp 2574 89
* 1 2571
+ 2576 1180
= 17 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2575 2582
imp 2583 89
imp 2584 89
imp 2567 2585
imp 2586 89
imp 2587 89
imp 239 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2311 2596
all 2597
all 2598
imp 2559 2599
imp 1176 2256
all 2601
all 2602
imp 2603 1200
imp 2604 89
imp 2605 89
imp 239 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2393 2614
all 2615
all 2616
imp 2213 2617
all 2618
spec 1217 747 1672
spec 2619 572 2620
spec 2600 259 2621
mp 2525 2622 1672
spec 2490 112 2623
spec 2448 1 2624
mp 1715 2625 1672
mp 1901 2406 2626
imp 1353 1860
imp 1860 1353
imp 2629 89
imp 2628 2630
= 259 0
imp 2632 2112
= 296 572
imp 2634 89
all 2635
imp 2636 89
= 7 579
imp 2638 89
all 2639
imp 2640 89
* 572 259
+ 2642 1
= 2643 747
imp 2644 89
imp 2641 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2637 2650
imp 2651 89
imp 2633 2652
imp 2653 89
= 296 579
imp 2655 89
all 2656
imp 2657 89
imp 1673 2632
= 7 747
imp 2660 89
all 2661
imp 2662 89
* 579 572
+ 2664 1
= 2665 780
imp 2666 89
imp 2663 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2658 2672
imp 2673 89
imp 2659 2674
imp 2675 89
= 8 572
imp 2677 89
all 2678
imp 2679 89
* 579 5
+ 2681 1
= 2682 780
imp 2683 89
all 2684
imp 2685 89
imp 2680 2686
imp 2686 2680
imp 2688 89
imp 2687 2689
imp 2690 89
imp 2676 2691
imp 2658 2692
imp 1907 900
= 7 780
imp 2695 89
all 2696
imp 2697 89
* 747 17
+ 2699 1
= 2700 1306
imp 2701 89
imp 2698 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 1916 2707
imp 2708 89
imp 2694 2709
imp 2710 89
* 747 5
+ 2712 1
= 2713 1306
imp 2714 89
all 2715
imp 2716 89
imp 204 2717
imp 2717 204
imp 2719 89
imp 2718 2720
imp 2721 89
imp 2711 2722
imp 1916 2723
all 2724
= 1493 1861
imp 2726 89
imp 1492 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 553 2732
imp 2733 89
imp 1488 2734
imp 2735 89
= 1554 1861
imp 2737 89
all 2738
imp 2739 89
imp 204 2740
imp 2740 204
imp 2742 89
imp 2741 2743
imp 2744 89
imp 2736 2745
imp 553 2746
all 2747
all 2748
spec 1568 579 1672
spec 2749 259 2750
spec 2725 127 2751
spec 2693 1 2752
imp 2559 309
imp 2213 309
all 2755
spec 1278 747 1672
= 296 223
imp 2758 89
all 2759
imp 2760 89
= 224 5
imp 2762 89
all 2763
imp 2764 89
imp 2765 309
imp 2761 2766
imp 108 309
imp 305 2768
all 2769
spec 125 51 1672
spec 2770 223 2771
spec 2767 747 2772
spec 102 51 1672
mp 2761 2773 2774
mp 1912 2775 1672
mp 1973 2757 2776
spec 2756 572 2777
spec 2754 259 2778
mp 2525 2779 1672
mp 2637 2753 2780
mp 2654 2781 1672
mp 2628 1672 1672
intro 2783
intro 2784
mp 2631 2782 2785
intro 2786
dne 2787
= 128 127
imp 2789 89
all 2790
imp 2791 89
imp 1905 1304
imp 2112 1304
+ 846 1
= 2795 1307
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2680 2800
imp 2801 89
imp 2802 89
imp 2420 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 1283 2808
imp 1912 2809
imp 2810 89
imp 2794 2811
imp 2812 89
imp 2813 89
imp 2793 2814
imp 2815 89
imp 1966 2112
imp 2123 1994
all 2818
all 2819
imp 2820 2160
imp 2821 89
imp 2822 89
imp 239 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
= 8 579
imp 2832 89
all 2833
imp 2834 89
+ 1998 1
= 2836 2032
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
imp 2835 2841
imp 2842 89
imp 2843 89
imp 2831 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2637 2849
imp 1961 2850
imp 2851 89
imp 2633 2852
imp 2853 89
imp 2854 89
imp 2817 2855
imp 2856 89
= 1297 259
imp 2858 89
all 2859
imp 2860 89
imp 2420 2680
imp 2861 2862
imp 2857 2863
imp 2637 2864
imp 2111 2632
imp 2494 2140
all 2867
all 2868
= 722 2500
imp 2870 89
all 2871
imp 2872 89
+ 2505 112
= 17 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2873 2879
imp 2880 89
imp 2881 89
imp 2869 2882
imp 2883 89
imp 2884 89
imp 239 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
= 8 747
imp 2894 89
all 2895
imp 2896 89
= 2498 2178
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 2897 2902
imp 2903 89
imp 2904 89
imp 2893 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2658 2910
imp 2106 2911
imp 2912 89
imp 2659 2913
imp 2914 89
imp 2915 89
imp 2866 2916
imp 2917 89
= 25 572
imp 2919 89
all 2920
imp 2921 89
imp 2213 2835
imp 2922 2923
imp 2918 2924
imp 2658 2925
all 2926
= 1936 1686
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 1934 2932
imp 2933 89
imp 2934 89
imp 2270 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 1916 2940
imp 2227 2941
imp 2942 89
imp 1908 2943
imp 2944 89
imp 2945 89
imp 2233 2946
imp 2947 89
imp 2311 2897
imp 439 2949
imp 2948 2950
imp 1916 2951
all 2952
all 2953
imp 2393 428
imp 439 2955
imp 2379 2956
imp 424 2957
all 2958
all 2959
all 2960
spec 1594 747 1672
spec 2961 127 2962
spec 2954 112 2963
spec 2927 112 2964
spec 2865 1 2965
= 0 127
imp 2967 89
= 2 259
imp 2969 89
all 2970
imp 2971 89
= 0 1
imp 2973 89
imp 2974 309
imp 97 2975
spec 210 0 1672
spec 2976 127 2977
spec 97 127 1672
mp 2972 2978 2979
imp 1601 1304
= 296 1307
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 1583 2986
imp 2987 89
imp 2988 89
imp 2420 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 1610 2994
imp 1912 2995
imp 2996 89
imp 2981 2997
imp 2998 89
imp 2999 89
imp 2793 3000
imp 3001 89
imp 1966 191
= 296 2032
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 1583 3008
imp 3009 89
imp 3010 89
imp 2213 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 1610 3016
imp 1961 3017
imp 3018 89
imp 1602 3019
imp 3020 89
imp 3021 89
imp 3003 3022
imp 3023 89
imp 3024 191
spec 1634 747 1672
spec 3025 112 3026
imp 191 2112
= 169 2032
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
imp 204 3033
imp 3034 89
imp 3035 89
imp 2831 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 309 3041
imp 1961 3042
imp 3043 89
imp 3028 3044
imp 3045 89
imp 3046 89
imp 2817 3047
imp 3048 89
subst 3049 127 0 1672 1672
mp 3002 3027 3050
mp 1304 1672 3051
intro 3052
refl 0
law 3054
subst 191 0 127 1672 3055
mp 2112 3053 3056
intro 3057
mp 2968 2980 3058
mp 1283 2966 3059
mp 2816 3060 1672
spec 92 112 1672
mp 2792 3061 3062
mp 1715 3063 1672
mp 1353 2788 3064
mp 1860 2627 3065
mp 1763 1854 3066
mp 1757 1672 3067
intro 3068
gen 3069
mp 1717 1753 3070
intro 3071
dne 3072
mp 121 1672 3073
intro 3074
refl 17
law 3076
subst 1417 17 0 1672 3077
spec 97 1 1672
subst 204 0 17 3078 3079
mp 121 1672 3080
intro 3081
mp 1684 3075 3082
intro 3083
dne 3084
mp 121 1683 3085
imp 740 1701
all 3087
all 3088
imp 3089 834
imp 3090 89
imp 3091 89
imp 239 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
spec 1751 1 1752
= 25 127
imp 3104 89
all 3105
imp 3106 89
imp 1069 1734
all 3108
all 3109
imp 3110 1088
imp 3111 89
imp 3112 89
imp 239 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
= 113 259
imp 3122 89
all 3123
imp 3124 89
imp 2680 3125
imp 3121 3126
imp 2857 3127
imp 1961 3128
imp 2835 2922
imp 2213 3130
imp 2918 3131
imp 2106 3132
all 3133
imp 2897 439
imp 2311 3135
imp 2948 3136
imp 2227 3137
all 3138
all 3139
spec 2399 127 2400
spec 3140 112 3141
spec 3134 5 3142
spec 3129 1 3143
mp 1912 3144 1672
mp 2816 3145 1672
mp 3100 3146 1672
mp 2629 1672 1672
intro 3148
intro 3149
mp 2631 2782 3150
intro 3151
dne 3152
imp 1069 1701
all 3154
all 3155
= 1872 1074
imp 3157 89
all 3158
imp 3159 89
+ 1079 1870
= 17 3161
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
imp 3160 3166
imp 3167 89
imp 3168 89
imp 3156 3169
imp 3170 89
imp 3171 89
imp 239 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
= 113 112
imp 3181 89
all 3182
imp 3183 89
imp 1930 1934
imp 2792 3185
imp 2053 3186
imp 1973 3187
imp 2213 2029
imp 2217 3189
imp 2199 3190
imp 2119 3191
all 3192
imp 2311 2175
imp 439 3194
imp 2297 3195
imp 2239 3196
all 3197
all 3198
spec 2961 579 2962
spec 3199 17 3200
spec 3193 17 3201
spec 3188 2102 3202
= 0 579
imp 3204 89
= 2 747
imp 3206 89
all 3207
imp 3208 89
spec 2976 579 2977
spec 97 579 1672
mp 3209 3210 3211
subst 191 0 579 1672 3055
mp 1907 1672 3213
intro 3214
mp 3205 3212 3215
mp 1916 3203 3216
mp 1957 3217 1672
spec 92 17 1672
mp 3184 3218 3219
imp 571 1734
all 3221
all 3222
* 780 127
s 3224
+ 3225 1
* 363 5
s 3227
= 3226 3228
imp 3229 89
all 3230
imp 3231 89
* 1 3228
+ 3233 3224
= 17 3234
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
imp 3232 3239
imp 3240 89
imp 3241 89
imp 3223 3242
imp 3243 89
imp 3244 89
imp 239 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
mp 1771 1672 1672
intro 3254
intro 3255
mp 1778 1672 3256
intro 3257
dne 3258
imp 1775 89
imp 692 89
imp 3261 428
spec 206 17 1672
spec 3262 572 3263
mp 1776 1672 1672
intro 3265
intro 3266
mp 1778 1672 3267
intro 3268
dne 3269
mp 1775 3270 1672
mp 900 1672 3271
intro 3272
mp 3260 3264 3273
mp 1768 3259 3274
+ 2054 579
= 169 3276
imp 3277 89
all 3278
imp 3279 89
imp 3280 1734
all 3281
all 3282
+ 1306 259
s 3284
* 3285 5
s 3286
= 2423 3287
imp 3288 89
all 3289
imp 3290 89
* 1 3287
+ 3292 2421
= 17 3293
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
imp 3291 3298
imp 3299 89
imp 3300 89
imp 3283 3301
imp 3302 89
imp 3303 89
imp 239 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3121 3312
spec 2490 5 2623
spec 3313 1 3314
mp 3100 3315 1672
subst 3253 1769 17 3275 3316
mp 3180 3220 3317
mp 1860 3153 3318
mp 1353 3147 3319
mp 3107 1672 3320
intro 3321
gen 3322
mp 3102 3103 3323
intro 3324
dne 3325
mp 344 1672 3326
intro 3327
= 1 5
refl 1
law 3330
subst 3329 1 0 1672 3331
spec 97 17 1672
subst 428 0 1 3332 3333
mp 344 1672 3334
intro 3335
mp 192 3328 3336
intro 3337
dne 3338
mp 344 3086 3339
intro 3340
= 1803 5
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
imp 3346 2698
spec 221 579 1672
spec 3347 51 3348
mp 1671 3349 1672
mp 1678 3341 3350
mp 1476 1672 3351
intro 3352
= 1833 17
imp 3354 89
all 3355
imp 3356 89
= 1297 5
imp 3357 3358
imp 2922 191
imp 3360 89
imp 3359 3361
mp 3360 1672 1672
intro 3363
intro 3364
mp 3362 1672 3365
intro 3366
dne 3367
imp 1670 900
imp 1601 900
imp 3156 1088
imp 3371 89
imp 3372 89
imp 239 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
= 296 1142
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
imp 1583 3386
imp 3387 89
imp 3388 89
imp 3381 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 1610 3394
imp 1678 3395
imp 3396 89
imp 3370 3397
imp 3398 89
imp 3399 89
imp 3369 3400
imp 3401 89
imp 1905 191
imp 1748 2989
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 1610 3408
imp 1912 3409
imp 3410 89
imp 1602 3411
imp 3412 89
imp 3413 89
imp 3403 3414
imp 3415 89
imp 3416 191
spec 1634 579 1672
spec 3417 5 3418
imp 191 1302
= 169 1307
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 204 3425
imp 3426 89
imp 3427 89
imp 1930 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 309 3433
imp 1912 3434
imp 3435 89
imp 3420 3436
imp 3437 89
imp 3438 89
imp 1906 3439
imp 3440 89
subst 3441 572 0 1672 1672
mp 3402 3419 3442
refl 5
law 3444
subst 1436 5 0 3443 3445
spec 97 259 1672
subst 2835 0 5 3446 3447
mp 2922 3368 3448
subst 3329 1 0 3449 3331
imp 1670 1302
imp 1601 1302
imp 1715 3389
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 1610 3457
imp 1678 3458
imp 3459 89
imp 3452 3460
imp 3461 89
imp 3462 89
imp 3451 3463
imp 3464 89
spec 3417 17 3418
imp 191 1304
imp 2420 3428
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 309 3472
imp 1912 3473
imp 3474 89
imp 3467 3475
imp 3476 89
imp 3477 89
imp 2793 3478
imp 3479 89
= 7 572
imp 3481 89
all 3482
imp 3483 89
* 259 127
+ 3485 1
= 3486 0
imp 3487 89
imp 3484 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 1283 3493
imp 3494 89
imp 2794 3495
imp 3496 89
imp 2632 191
= 1856 0
imp 3499 89
imp 2641 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 2637 3505
imp 3506 89
imp 3498 3507
imp 3508 89
imp 3509 191
spec 1664 127 1672
spec 3510 112 3511
= 2643 5
imp 3513 89
imp 2641 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 2637 3519
imp 3520 89
imp 2633 3521
imp 3522 89
subst 3523 572 0 1672 1672
mp 3497 3512 3524
subst 3480 112 0 3525 1672
mp 3465 3466 3526
subst 1679 0 1 3450 3527
mp 1476 1672 3528
intro 3529
mp 1674 3353 3530
intro 3531
dne 3532
mp 1476 1672 3533
intro 3534
imp 1673 900
= 2498 1142
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 2897 3541
imp 3542 89
imp 3543 89
imp 3381 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 2658 3549
imp 1678 3550
imp 3551 89
imp 3536 3552
imp 3553 89
imp 3554 89
imp 3369 3555
imp 3556 89
imp 1907 191
imp 1748 1944
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 1916 3563
imp 1912 3564
imp 3565 89
imp 3558 3566
imp 3567 89
imp 3568 89
imp 3403 3569
imp 3570 89
imp 3571 191
imp 1905 3572
= 722 2032
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
imp 344 3578
imp 3579 89
imp 3580 89
imp 2213 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 305 3586
imp 1961 3587
imp 3588 89
imp 928 3589
imp 3590 89
imp 3591 89
imp 3003 3592
imp 3593 89
imp 3594 191
imp 1966 3595
all 3596
spec 1589 579 1672
spec 3597 572 3598
spec 3573 5 3599
mp 1670 3600 1672
mp 3557 3601 1672
subst 1436 5 0 3602 3445
subst 2835 0 5 3603 3447
mp 2922 3368 3604
subst 3329 1 0 3605 3331
= 1354 1142
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
imp 1353 3611
imp 3612 89
imp 3613 89
imp 1715 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 424 3619
imp 1678 3620
imp 3621 89
imp 1305 3622
imp 3623 89
imp 3624 89
imp 3451 3625
imp 3626 89
imp 2112 191
imp 1748 2803
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 1283 3633
imp 1912 3634
imp 3635 89
imp 3628 3636
imp 3637 89
imp 3638 89
imp 3403 3639
imp 3640 89
imp 3641 191
imp 1905 3642
spec 3597 112 3598
spec 3643 17 3644
mp 1670 3645 1672
mp 3627 3646 1672
subst 1679 0 1 3606 3647
mp 1476 1672 3648
intro 3649
mp 1671 3535 3650
intro 3651
dne 3652
intro 3653
intro 3654
intro 3655
intro 3656
intro 3657
gen 3658
gen 3659
gen 3660
gen 3661
gen 3662
gen 3663
gen 3664
gen 3665
intro 3666
imp 900 1601
* 17 0
+ 3669 1
= 3670 0
imp 3671 89
imp 483 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 305 3677
imp 3678 89
imp 3668 3679
imp 3680 89
= 1493 0
imp 3682 89
imp 1492 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 553 3688
imp 3689 89
imp 1488 3690
imp 3691 89
= 1554 0
imp 3693 89
imp 1492 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 553 3699
imp 3700 89
imp 1636 3701
imp 3702 89
imp 3703 104
imp 3692 3704
imp 1304 900
= 147 0
imp 3707 89
imp 1468 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 424 3713
imp 3714 89
imp 3706 3715
imp 3716 89
imp 1304 191
= 1470 0
imp 3719 89
imp 1468 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 424 3725
imp 3726 89
imp 3718 3727
imp 3728 89
imp 3729 104
imp 3717 3730
all 3731
all 3705
all 3733
spec 1650 0 1672
spec 3734 5 3735
spec 3732 1 3736
spec 3705 0 3737
mp 1662 3738 1672
intro 3055
mp 3668 1672 3740
* 5 0
+ 3742 0
= 3743 0
imp 3744 89
imp 305 3745
imp 3746 89
spec 3675 0 1672
mp 305 1672 1672
+ 3669 0
= 3750 1
+ 0 0
add0 0
law 3753
+ 1 0
= 3750 3755
mul0 5
law 3757
refl 3743
law 3759
subst 3756 3742 0 3758 3760
subst 3751 3752 0 3754 3761
mp 3744 3749 3762
intro 3763
mp 3747 3748 3764
intro 3765
intro 3766
mp 3678 3741 3767
intro 3768
mp 3681 3739 3769
intro 3770
gen 3771
gen 3772
mp 1665 3667 3773
intro 3774
mp 1501 1672 1672
intro 3776
intro 3777
mp 1503 1672 3778
intro 3779
dne 3780
= 0 17
imp 3782 89
= 2 112
imp 3784 89
all 3785
imp 3786 89
spec 2976 17 2977
mp 3787 3788 3333
subst 191 0 17 1672 3055
mp 1302 1672 3790
intro 3791
mp 3783 3789 3792
mp 553 3781 3793
= 147 259
imp 3795 89
imp 1468 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 424 3801
imp 3802 89
imp 3706 3803
mp 3802 1672 1672
intro 3805
intro 3806
mp 3804 1672 3807
intro 3808
dne 3809
= 0 112
imp 3811 89
= 2 127
imp 3813 89
all 3814
imp 3815 89
spec 2976 112 2977
spec 97 112 1672
mp 3816 3817 3818
subst 191 0 112 1672 3055
mp 1304 1672 3820
intro 3821
mp 3812 3819 3822
mp 424 3810 3823
= 112 17
imp 3825 187
+ 1459 5
= 3827 259
imp 3828 89
imp 571 3829
imp 3830 89
= 722 572
imp 3832 89
all 3833
imp 3834 89
+ 3485 17
= 3836 572
imp 3837 89
imp 3835 3838
imp 3839 89
+ 1180 1
= 3841 572
imp 3842 89
imp 3484 3843
imp 3844 89
= 127 112
imp 3846 1477
imp 3847 89
imp 3845 3848
imp 3840 3849
= 619 579
imp 3851 89
all 3852
imp 3853 89
+ 2642 112
= 3855 579
imp 3856 89
imp 3854 3857
imp 3858 89
= 1856 579
imp 3860 89
imp 2641 3861
imp 3862 89
= 259 5
imp 1679 89
imp 3864 3865
imp 3866 89
imp 3863 3867
imp 3859 3868
all 3869
= 722 747
imp 3871 89
all 3872
imp 3873 89
+ 2664 17
= 3875 747
imp 3876 89
imp 3874 3877
imp 3878 89
= 2682 747
imp 3880 89
imp 2663 3881
imp 3882 89
= 572 5
imp 3884 1477
imp 3885 89
imp 3883 3886
imp 3879 3887
all 3888
all 3889
= 722 780
imp 3891 89
all 3892
imp 3893 89
+ 1870 17
= 3895 780
imp 3896 89
imp 3894 3897
imp 3898 89
= 2713 780
imp 3900 89
imp 2698 3901
imp 3902 89
imp 3903 1479
imp 3899 3904
all 3905
all 3906
all 3907
= 1460 1306
imp 3909 89
imp 1458 3910
imp 3911 89
= 1470 1306
imp 3913 89
imp 1468 3914
imp 3915 89
imp 3916 1479
imp 3912 3917
all 3918
all 3919
all 3920
all 3921
spec 1486 259 1672
spec 3922 127 3923
spec 3908 112 3924
spec 3890 5 3925
spec 3870 17 3926
spec 3850 1 3927
mp 3831 3928 1672
mp 3798 3929 1672
mp 3825 1672 1672
intro 3931
intro 3932
mp 3826 3930 3933
intro 3934
dne 3935
intro 3936
mp 3795 1672 1672
intro 3938
intro 3939
mp 3797 1672 3940
intro 3941
dne 3942
mp 3795 3937 3943
intro 3944
mp 1468 1672 1672
intro 3946
intro 3947
mp 3797 1672 3948
intro 3949
dne 3950
mp 1468 3945 3951
intro 3952
mp 3798 3953 1672
mp 3825 1672 3954
intro 3955
gen 3956
mp 3800 3824 3957
intro 3958
dne 3959
intro 3960
mp 1494 1672 1672
intro 3962
intro 3963
mp 1496 1672 3964
intro 3965
dne 3966
mp 1494 3961 3967
intro 3968
mp 1492 1672 1672
intro 3970
intro 3971
mp 1496 1672 3972
intro 3973
dne 3974
mp 1492 3969 3975
intro 3976
mp 1497 3977 1672
mp 37 1672 3978
intro 3979
gen 3980
mp 1499 3794 3981
intro 3982
dne 3983
mp 104 1672 3984
intro 3985
mp 1636 1672 1672
intro 3987
intro 3988
mp 1644 1672 3989
intro 3990
dne 3991
mp 1302 3992 1672
subst 3329 1 0 3993 3331
mp 1488 1672 1672
intro 3995
intro 3996
mp 1503 1672 3997
intro 3998
dne 3999
mp 1302 4000 1672
subst 1476 0 1 3994 4001
mp 104 1672 4002
intro 4003
mp 1684 3986 4004
intro 4005
dne 4006
intro 4007
intro 4008
gen 4009
gen 4010
gen 4011
gen 4012
mp 1651 3775 4013
intro 4014
mp 1629 1672 1672
intro 4016
intro 4017
mp 1631 1672 4018
intro 4019
dne 4020
mp 1602 1672 1672
intro 4022
intro 4023
mp 1628 4021 4024
intro 4025
dne 4026
mp 1601 4027 3055
intro 4028
gen 4029
gen 4030
mp 1635 4015 4031
intro 4032
imp 1301 89
= 224 572
imp 4035 89
all 4036
imp 4037 89
= 1833 51
imp 4039 89
all 4040
imp 4041 89
imp 4042 1304
s 2032
+ 4044 1
= 4045 265
imp 4046 89
all 4047
imp 4048 89
+ 270 2032
= 127 4050
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
imp 4049 4055
imp 4056 89
imp 258 4057
imp 1977 4058
all 4059
all 4060
imp 4061 2014
imp 4062 89
imp 4063 89
imp 239 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
= 2795 815
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
imp 2680 4077
imp 4078 89
imp 4079 89
imp 4072 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 1283 4085
imp 4038 4086
imp 4087 89
imp 2794 4088
imp 4089 89
imp 4090 89
imp 4043 4091
imp 4092 89
imp 1069 1322
all 4094
all 4095
imp 4096 1088
imp 4097 89
imp 4098 89
imp 239 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 1353
imp 897 4108
imp 4093 4109
imp 1283 4110
imp 4038 4111
= 224 579
imp 4113 89
all 4114
imp 4115 89
= 1764 51
imp 4117 89
all 4118
imp 4119 89
imp 4120 2112
s 2178
+ 4122 1
= 4123 265
imp 4124 89
all 4125
imp 4126 89
+ 270 2178
= 127 4128
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
imp 4127 4133
imp 4134 89
imp 258 4135
imp 2123 4136
all 4137
all 4138
imp 4139 2160
imp 4140 89
imp 4141 89
imp 239 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
= 2836 929
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 2835 4155
imp 4156 89
imp 4157 89
imp 4150 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 2637 4163
imp 4116 4164
imp 4165 89
imp 2633 4166
imp 4167 89
imp 4168 89
imp 4121 4169
imp 4170 89
imp 740 4058
all 4172
all 4173
imp 4174 834
imp 4175 89
imp 4176 89
imp 239 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 2680
imp 2217 4186
imp 4171 4187
imp 2637 4188
imp 4116 4189
all 4190
imp 1673 1302
imp 1715 3544
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 2658 4197
imp 1678 4198
imp 4199 89
imp 4192 4200
imp 4201 89
imp 4202 89
imp 3451 4203
imp 4204 89
imp 740 4136
all 4206
all 4207
imp 4208 834
imp 4209 89
imp 4210 89
imp 239 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 2835
imp 439 4220
imp 4205 4221
imp 2658 4222
imp 1678 4223
all 4224
all 4225
= 1354 1307
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
imp 1353 4231
imp 4232 89
imp 4233 89
imp 1930 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 424 4239
imp 1912 4240
imp 4241 89
imp 1305 4242
imp 4243 89
imp 4244 89
imp 1906 4245
imp 4246 89
imp 3100 428
imp 439 4248
imp 4247 4249
imp 424 4250
imp 1912 4251
all 4252
all 4253
all 4254
spec 1578 127 1672
spec 4255 112 4256
spec 4226 17 4257
spec 4191 5 4258
spec 4112 1 4259
= 1833 5
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
imp 4265 3484
spec 221 127 1672
spec 4266 51 4267
mp 4034 4268 1672
mp 1296 4260 4269
mp 424 4270 1672
mp 1375 4271 1672
mp 439 4272 1672
mp 1171 4273 1672
mp 428 1672 4274
intro 4275
imp 243 1157
all 4277
all 4278
imp 4279 1026
imp 4280 89
imp 4281 89
imp 239 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 243 1322
all 4291
all 4292
imp 4293 1026
imp 4294 89
imp 4295 89
imp 239 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 1038
spec 1040 127 1672
spec 4305 1 4306
imp 571 1322
all 4308
all 4309
= 619 3228
imp 4311 89
all 4312
imp 4313 89
+ 3233 127
= 17 4315
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
imp 4314 4320
imp 4321 89
imp 4322 89
imp 4310 4323
imp 4324 89
imp 4325 89
imp 239 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
= 25 0
imp 4335 89
all 4336
imp 4337 89
spec 1584 5 1672
imp 4042 191
imp 4185 4080
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 1283 4345
imp 4038 4346
imp 4347 89
imp 3628 4348
imp 4349 89
imp 4350 89
imp 4340 4351
imp 4352 89
imp 4353 191
imp 4042 4354
imp 4120 191
= 722 929
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
imp 344 4361
imp 4362 89
imp 4363 89
imp 4219 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 305 4369
imp 4116 4370
imp 4371 89
imp 928 4372
imp 4373 89
imp 4374 89
imp 4356 4375
imp 4376 89
imp 4377 191
imp 4120 4378
all 4379
spec 1589 127 1672
spec 4380 112 4381
spec 4355 17 4382
mp 1301 4383 1672
mp 1375 4384 1672
subst 121 17 0 4385 1672
mp 4338 4339 4386
subst 4334 5 0 4387 1672
mp 4290 4307 4388
subst 3329 1 51 4389 3331
subst 1353 51 1 4390 1672
mp 428 1672 4391
intro 4392
mp 4034 4276 4393
intro 4394
dne 4395
intro 4396
intro 4397
intro 4398
intro 4399
gen 4400
gen 4401
gen 4402
gen 4403
gen 4404
mp 1595 4033 4405
intro 4406
mp 927 1672 1672
intro 4408
intro 4409
mp 979 1672 4410
intro 4411
dne 4412
mp 926 4413 1672
intro 4414
intro 4415
gen 4416
gen 4417
gen 4418
mp 1590 4407 4419
intro 4420
spec 214 1 1672
spec 213 0 4422
mp 1583 4423 1672
mp 97 4424 3079
intro 4425
gen 4426
mp 1585 4421 4427
intro 4428
imp 4353 4345
imp 1283 4430
imp 4038 4431
imp 4377 4369
imp 305 4433
imp 4116 4434
all 4435
spec 985 127 1672
spec 4436 112 4437
spec 4432 17 4438
mp 1296 4439 1672
mp 424 4440 1672
mp 1375 4441 1672
imp 108 692
imp 1757 4443
all 4444
spec 125 5 1672
spec 4445 1 4446
spec 123 127 4447
imp 4096 1124
imp 4449 89
imp 4450 89
imp 239 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
= 128 259
imp 4460 89
all 4461
imp 4462 89
imp 1222 4058
all 4464
all 4465
= 1354 1227
imp 4467 89
all 4468
imp 4469 89
+ 1232 259
= 17 4471
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 4470 4476
imp 4477 89
imp 4478 89
imp 4466 4479
imp 4480 89
imp 4481 89
imp 239 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4072 121
imp 4490 4491
imp 4463 4492
imp 2658 4493
= 1297 572
imp 4495 89
all 4496
imp 4497 89
imp 1977 4136
all 4499
all 4500
= 619 2000
imp 4502 89
all 4503
imp 4504 89
+ 2005 127
= 17 4506
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
imp 4505 4511
imp 4512 89
imp 4513 89
imp 4501 4514
imp 4515 89
imp 4516 89
imp 239 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4150 108
imp 4525 4526
imp 4498 4527
imp 1916 4528
all 4529
imp 2123 1701
all 4531
all 4532
= 619 2146
imp 4534 89
all 4535
imp 4536 89
+ 2151 127
= 17 4538
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
imp 4537 4543
imp 4544 89
imp 4545 89
imp 4533 4546
imp 4547 89
imp 4548 89
imp 239 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 3381 108
imp 4557 4558
imp 1837 4559
imp 1973 4560
all 4561
all 4562
imp 1919 1241
imp 4564 89
imp 4565 89
imp 239 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 3121 108
imp 4574 4575
imp 132 4576
imp 2119 4577
all 4578
all 4579
all 4580
spec 1291 259 1672
spec 4581 17 4582
spec 4563 112 4583
spec 4530 5 4584
spec 4494 1 4585
spec 2767 259 2772
mp 2761 4587 2774
mp 4038 4588 1672
mp 2637 4586 4589
mp 897 4590 1672
mp 4459 4591 1672
mp 1349 4592 1672
mp 108 4448 4593
mp 1353 4594 1672
intro 4595
mp 1358 1672 1672
intro 4597
intro 4598
mp 1360 1672 4599
intro 4600
dne 4601
mp 1358 4596 4602
intro 4603
mp 1353 1672 1672
intro 4605
intro 4606
mp 1360 1672 4607
intro 4608
dne 4609
mp 1353 4604 4610
intro 4611
mp 1361 1672 1672
intro 4613
intro 4614
mp 1363 1672 4615
intro 4616
dne 4617
mp 1361 4612 4618
intro 4619
mp 1349 1672 1672
intro 4621
intro 4622
mp 1363 1672 4623
intro 4624
dne 4625
mp 1349 4620 4626
intro 4627
mp 1364 4628 1672
mp 2217 1672 4629
intro 4630
gen 4631
mp 1366 4442 4632
intro 4633
dne 4634
intro 4635
intro 4636
intro 4637
intro 4638
intro 4639
gen 4640
gen 4641
gen 4642
gen 4643
gen 4644
mp 1579 4429 4645
intro 4646
all 1495
imp 4648 89
= 1554 413
imp 4650 89
all 4651
imp 4652 89
= 147 1459
imp 4654 89
all 4655
imp 4656 89
+ 1459 1
= 4658 5
imp 4659 89
all 4660
imp 4661 89
= 147 5
imp 4663 89
all 4664
imp 4665 89
imp 4662 4666
imp 4657 4667
= 3841 17
imp 4669 89
all 4670
imp 4671 89
= 3841 5
imp 4673 89
all 4674
imp 4675 89
imp 108 4676
imp 4672 4677
all 4678
spec 125 70 1672
spec 4679 69 4680
spec 4668 112 4681
= 147 1469
imp 4683 89
all 4684
imp 4685 89
imp 108 4686
imp 2792 4687
* 259 17
+ 4689 1
* 259 5
= 4690 4691
imp 4692 89
all 4693
imp 4694 89
imp 108 4695
imp 2861 4696
all 4697
* 572 17
+ 4699 1
= 4700 148
imp 4701 89
all 4702
imp 4703 89
imp 108 4704
imp 1837 4705
all 4706
all 4707
spec 157 17 1672
spec 4708 17 4709
spec 4698 1 4710
spec 4688 5 4711
mp 3184 4712 3219
mp 204 4713 1672
mp 4653 4682 4714
imp 1474 89
all 4716
imp 4717 89
imp 424 4718
imp 4719 89
imp 3718 4720
imp 4721 89
all 1472
imp 4723 89
imp 4722 4724
= 1403 572
imp 4726 89
imp 483 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 305 4732
imp 4733 89
imp 928 4734
imp 4735 89
all 4727
imp 4737 89
imp 4736 4738
all 4739
spec 1526 112 1672
spec 4740 17 4741
spec 4725 5 4742
mp 1504 4743 1672
mp 4649 4715 4744
intro 4745
mp 1559 1672 4746
= 619 127
imp 4748 89
all 4749
imp 4750 89
spec 181 112 1672
= 619 148
imp 4753 89
all 4754
imp 4755 89
= 1354 146
imp 4757 89
all 4758
imp 4759 89
= 1354 5
imp 4761 89
all 4762
imp 4763 89
imp 4666 4764
imp 4760 4765
= 2795 17
imp 4767 89
all 4768
imp 4769 89
= 2795 5
imp 4771 89
all 4772
imp 4773 89
imp 108 4774
imp 4770 4775
all 4776
spec 125 363 1672
spec 4777 70 4778
spec 4766 112 4779
* 112 168
+ 4781 1
= 4782 148
imp 4783 89
all 4784
imp 4785 89
= 619 4781
imp 4787 89
all 4788
imp 4789 89
* 127 363
= 1354 4791
imp 4792 89
all 4793
imp 4794 89
+ 4791 1
= 4796 5
imp 4797 89
all 4798
imp 4799 89
imp 4800 4764
imp 4795 4801
spec 4777 1544 4778
spec 4802 70 4803
* 127 6
= 1354 4805
imp 4806 89
all 4807
imp 4808 89
imp 4722 4809
imp 424 4810
= 2795 1544
imp 4812 89
all 4813
imp 4814 89
imp 4736 4815
imp 305 4816
all 4817
spec 1552 112 1672
spec 4818 17 4819
spec 4811 5 4820
mp 553 4821 1672
mp 1504 4822 1672
mp 4790 4804 4823
= 722 5
imp 4825 89
all 4826
imp 4827 89
= 4796 1469
imp 4829 89
all 4830
imp 4831 89
imp 4828 4832
imp 2792 4833
spec 4698 6 4710
spec 4834 1 4835
mp 3184 4836 3219
imp 204 89
spec 221 1 1672
spec 220 5 4839
mp 4838 4840 1672
mp 186 4837 4841
mp 4786 4824 4842
mp 4756 4780 4843
mp 1558 4844 1672
mp 4751 4752 4845
intro 4846
dne 4847
intro 4848
mp 1560 4747 4849
intro 4850
intro 4851
intro 4852
gen 4853
gen 4854
gen 4855
gen 4856
mp 1569 4647 4857
intro 4858
mp 1518 1672 1672
intro 4860
intro 4861
mp 1520 1672 4862
intro 4863
dne 4864
mp 305 4865 1672
+ 5 413
s 4867
+ 4868 1
= 4869 4781
imp 4870 89
all 4871
imp 4872 89
= 619 4868
imp 4874 89
all 4875
imp 4876 89
+ 17 1459
s 4878
= 1354 4879
imp 4880 89
all 4881
imp 4882 89
+ 4879 1
= 4884 5
imp 4885 89
all 4886
imp 4887 89
imp 4888 4764
imp 4883 4889
+ 1 69
s 4891
spec 4777 4892 4778
spec 4890 1544 4893
= 363 4892
= 618 1
imp 4896 4764
spec 110 363 1672
spec 4897 4892 4898
= 618 193
= 127 1
= 505 1
* 5 17
+ 1 4903
= 1 4867
= 4867 8
= 318 1100
spec 66 17 1672
spec 4907 5 4908
refl 4891
law 4910
subst 4906 69 4903 4909 4911
subst 4905 4891 4904 4912 4911
+ 4903 1
* 17 112
+ 4915 1
+ 1 4915
= 4916 4917
spec 15 4903 1672
spec 4918 1 4919
= 505 13
refl 1403
law 4922
subst 4921 69 4903 4909 4923
subst 4902 4914 4904 4920 4924
subst 4902 4904 4891 4913 4925
= 1 505
subst 4927 1403 112 1672 4923
subst 4901 1403 4891 4926 4928
refl 363
law 4930
subst 4900 112 4891 4929 4931
mp 4895 4899 4932
mp 4877 4894 4933
+ 112 413
+ 4935 1
= 4936 4781
imp 4937 89
all 4938
imp 4939 89
= 4869 4935
imp 4941 89
all 4942
imp 4943 89
+ 127 1459
= 4884 4945
imp 4946 89
all 4947
imp 4948 89
+ 4945 1
= 4950 5
imp 4951 89
all 4952
imp 4953 89
imp 4954 4888
imp 4949 4955
+ 112 3485
s 4957
+ 4958 1
= 4959 17
imp 4960 89
all 4961
imp 4962 89
= 4959 5
imp 4964 89
all 4965
imp 4966 89
imp 108 4967
imp 4963 4968
all 4969
+ 17 69
spec 125 4892 1672
spec 4970 4971 4972
spec 4956 1544 4973
= 1493 413
imp 4975 89
all 4976
imp 4977 89
= 169 127
imp 4979 89
all 4980
imp 4981 89
+ 127 5
= 4884 4983
imp 4984 89
all 4985
imp 4986 89
imp 4662 4987
imp 4982 4988
+ 112 17
s 4990
+ 4991 1
= 4992 535
imp 4993 89
all 4994
imp 4995 89
imp 108 4996
imp 1458 4997
all 4998
spec 1542 1 1672
spec 1541 17 5000
spec 4999 69 5001
spec 4989 69 5002
mp 483 5003 1672
spec 92 69 1672
mp 4978 5004 5005
mp 4944 4974 5006
= 4971 1544
= 4935 1
imp 5009 4954
spec 110 4971 1672
spec 5010 1544 5011
+ 4903 17
= 1 4781
= 4781 1
+ 51 5
* 17 5016
+ 51 17
* 112 5018
= 5019 1
+ 17 4903
+ 1 112
= 113 5022
spec 15 17 1672
spec 5023 4903 5024
* 17 51
+ 5026 69
* 112 51
+ 5028 413
= 5029 1
= 4935 113
refl 4971
law 5032
subst 5031 69 4903 4909 5033
+ 1 413
= 5029 5035
spec 53 17 1672
refl 5027
law 5038
subst 5036 5026 17 5037 5039
subst 5030 4971 5021 5034 5040
* 112 296
+ 5028 318
= 5042 5043
* 127 8
* 127 1
+ 1469 5046
= 5045 5047
all 5048
spec 74 17 1672
spec 5049 51 5050
spec 5044 5 5051
subst 5020 5027 5021 5041 5052
subst 5020 5021 5013 5025 5053
= 4781 318
= 168 1
+ 5 51
= 25 42
spec 15 5 1672
spec 5058 51 5059
+ 17 51
= 1 5061
= 5061 1
+ 5 0
s 5064
+ 17 0
s 5066
= 5067 193
add0 5
law 5069
refl 5065
law 5071
subst 5068 5064 5 5070 5072
addS 5 0
law 5074
subst 5063 5065 6 5073 5075
refl 5057
law 5077
subst 5062 5057 6 5076 5078
subst 5056 5057 5016 5060 5079
refl 1544
law 5081
subst 5055 6 5016 5080 5082
subst 5015 5017 5013 5054 5083
subst 5014 1544 5013 5084 5082
subst 5009 5021 5013 5025 5034
subst 5009 5013 1544 5085 5086
mp 5008 5012 5087
mp 4940 5007 5088
mp 4873 4934 5089
intro 5090
mp 1404 1672 1672
intro 5092
intro 5093
mp 1406 1672 5094
intro 5095
dne 5096
mp 1404 5091 5097
intro 5098
mp 483 1672 1672
intro 5100
intro 5101
mp 1406 1672 5102
intro 5103
dne 5104
mp 483 5099 5105
intro 5106
mp 1407 5107 1672
mp 4790 1672 5108
intro 5109
gen 5110
mp 1409 4866 5111
intro 5112
dne 5113
intro 5114
intro 5115
gen 5116
gen 5117
gen 5118
mp 1553 4859 5119
intro 5120
+ 618 17
+ 5122 1
= 5123 135
imp 5124 89
all 5125
imp 5126 89
= 1533 5122
imp 5128 89
all 5129
imp 5130 89
+ 259 112
s 5132
+ 5133 1
+ 620 112
= 5134 5135
imp 5136 89
all 5137
imp 5138 89
+ 5135 1
= 5140 5
imp 5141 89
all 5142
imp 5143 89
= 5134 5
imp 5145 89
all 5146
imp 5147 89
imp 5144 5148
imp 5139 5149
+ 1184 1
= 5151 17
imp 5152 89
all 5153
imp 5154 89
= 5151 5
imp 5156 89
all 5157
imp 5158 89
imp 108 5159
imp 5155 5160
all 5161
+ 363 5
s 135
spec 125 5164 1672
spec 5162 5163 5165
spec 5150 25 5166
= 5164 5163
= 1532 1
imp 5169 5148
spec 110 5164 1672
spec 5170 5163 5171
= 1 5122
s 128
= 619 5174
spec 11 112 1672
spec 5175 5 5176
refl 5163
law 5178
subst 5173 5163 5164 5177 5179
mp 5168 5172 5180
mp 5131 5167 5181
= 1354 127
imp 5183 89
all 5184
imp 5185 89
= 5140 4983
imp 5187 89
all 5188
imp 5189 89
imp 121 5190
imp 5186 5191
= 2795 259
imp 5193 89
all 5194
imp 5195 89
+ 846 17
+ 5197 1
= 5198 535
imp 5199 89
all 5200
imp 5201 89
imp 108 5202
imp 5196 5203
all 5204
= 2836 112
imp 5206 89
all 5207
imp 5208 89
+ 1998 17
+ 5210 1
= 5211 135
imp 5212 89
all 5213
imp 5214 89
imp 108 5215
imp 5209 5216
all 5217
all 5218
spec 144 363 1672
spec 5219 17 5220
spec 5205 5 5221
spec 5192 1 5222
mp 1531 5223 1672
mp 108 5224 1672
mp 5127 5182 5225
intro 5226
intro 5227
gen 5228
gen 5229
gen 5230
gen 5231
mp 1543 5121 5232
intro 5233
imp 1430 89
all 5235
= 1 127
imp 900 5237
= 1438 259
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
imp 219 5243
imp 5244 89
imp 305 5245
imp 5246 89
imp 5238 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
spec 1453 17 1672
spec 5252 5 5253
spec 1495 1 1672
= 4658 259
imp 5256 89
imp 1468 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 424 5262
imp 5263 89
imp 1305 5264
imp 5265 89
imp 1304 5237
+ 5046 5
= 5268 259
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
imp 1492 5273
imp 5274 89
imp 424 5275
imp 5276 89
imp 5267 5277
imp 5278 89
imp 5279 1494
imp 5266 5280
imp 2112 900
= 4690 572
imp 5283 89
imp 3484 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 1283 5289
imp 5290 89
imp 5282 5291
imp 5292 89
= 1 259
imp 2112 5294
+ 2102 5
= 5296 572
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
imp 1468 5301
imp 5302 89
imp 1283 5303
imp 5304 89
imp 5295 5305
imp 5306 89
imp 5307 1471
imp 5293 5308
all 5309
= 1493 579
imp 5311 89
imp 1492 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 553 5317
imp 5318 89
imp 1488 5319
imp 5320 89
= 1 572
imp 1302 5322
= 1419 579
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
imp 483 5328
imp 5329 89
imp 553 5330
imp 5331 89
imp 5323 5332
imp 5333 89
imp 5334 4726
imp 5321 5335
all 5336
all 5337
spec 1516 112 1672
spec 5338 17 5339
spec 5310 5 5340
spec 5281 1 5341
mp 1504 5342 1672
mp 1430 5343 1672
mp 1404 5255 5344
intro 5345
mp 4649 1672 5346
intro 5347
gen 5348
mp 5236 5254 5349
intro 5350
dne 5351
intro 5352
gen 5353
gen 5354
gen 5355
mp 1527 5234 5356
intro 5357
imp 5279 1497
imp 5266 5359
imp 424 5360
imp 5307 1474
imp 5293 5362
imp 1283 5363
all 5364
imp 5334 4729
imp 5321 5366
imp 553 5367
all 5368
all 5369
spec 1510 112 1672
spec 5370 17 5371
spec 5365 5 5372
spec 5361 1 5373
mp 553 5374 3793
mp 1504 5375 1672
mp 1430 5376 1672
mp 1406 5377 5094
intro 5378
dne 5379
mp 1404 1672 5380
intro 5381
mp 1418 1672 1672
intro 5383
intro 5384
mp 1429 1672 5385
intro 5386
dne 5387
mp 1302 5388 1672
spec 3 1 1672
= 413 1
* 0 5
spec 49 5 1672
* 1 17
= 413 5394
refl 69
law 5396
subst 5395 17 0 1672 5397
subst 5391 5392 0 5393 5398
subst 4921 69 0 5399 4923
subst 4902 2 1 5390 5400
subst 4902 1 112 5389 5401
mp 1404 1672 5402
intro 5403
mp 1684 5382 5404
intro 5405
dne 5406
intro 5407
intro 5408
gen 5409
gen 5410
gen 5411
gen 5412
mp 1517 5358 5413
intro 5414
mp 553 3781 1672
= 505 127
imp 5417 89
imp 4982 5418
imp 5419 89
+ 5046 17
= 5421 259
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
imp 4982 5426
imp 5427 89
imp 1458 5423
imp 5429 89
= 3486 572
imp 5431 89
imp 3484 5432
imp 5433 89
= 5 17
imp 5435 89
imp 1679 5436
+ 4691 1
= 5438 572
imp 5439 89
imp 3484 5440
imp 5441 89
= 127 5
imp 5443 1477
imp 5444 89
imp 5442 5445
imp 3840 5446
spec 3870 1 3926
spec 5447 17 5448
mp 3831 5449 1672
mp 5430 5450 1672
mp 5435 1672 1672
intro 5452
intro 5453
mp 5437 5451 5454
intro 5455
dne 5456
subst 5434 5 17 5457 1672
intro 5458
mp 1458 1672 1672
mp 5422 5460 1672
intro 5461
mp 5430 5459 5462
mp 1464 1672 5463
intro 5464
gen 5465
mp 5424 1672 5466
intro 5467
dne 5468
intro 5469
mp 5425 1672 1672
intro 5471
intro 5472
mp 5427 1672 5473
intro 5474
dne 5475
mp 5425 5470 5476
intro 5477
mp 4982 1672 1672
intro 5479
intro 5480
mp 5427 1672 5481
intro 5482
dne 5483
mp 4982 5478 5484
intro 5485
= 5 127
imp 1304 5487
imp 424 5428
imp 5489 89
imp 5488 5490
mp 5489 1672 1672
intro 5492
intro 5493
mp 5491 1672 5494
intro 5495
dne 5496
mp 424 5497 1672
mp 5428 5486 5498
intro 5499
mp 1494 5500 3967
intro 5501
mp 1492 5502 3975
intro 5503
mp 1497 5504 1672
mp 5420 1672 5505
intro 5506
gen 5507
mp 1499 5416 5508
intro 5509
dne 5510
intro 5511
intro 5512
intro 5513
gen 5514
gen 5515
gen 5516
gen 5517
mp 1511 5415 5518
intro 5519
= 259 193
imp 5521 89
all 5522
spec 402 127 1672
= 296 363
imp 5525 89
all 5526
imp 5527 89
= 296 618
imp 5529 89
all 5530
imp 5531 89
imp 1383 309
imp 5532 5533
spec 2770 168 2771
spec 5534 127 5535
imp 97 300
spec 175 0 1672
spec 5537 17 5538
mp 3787 5539 3333
mp 5528 5536 5540
intro 5460
intro 5542
mp 1463 1672 5543
intro 5544
dne 5545
mp 1458 5541 5546
mp 1283 5524 5547
= 127 17
imp 1475 89
imp 5549 5550
imp 5551 89
= 619 6
imp 5553 89
all 5554
imp 5555 89
* 193 127
+ 5557 112
= 5558 572
imp 5559 89
imp 5556 5560
imp 5561 89
* 193 17
+ 5563 5
= 5564 572
imp 5565 89
imp 173 5566
imp 5567 89
= 1297 112
imp 5569 89
all 5570
imp 5571 89
= 259 1
imp 2680 5573
imp 4264 5574
spec 214 127 1672
spec 5575 17 5576
= 722 168
imp 5578 89
all 5579
imp 5580 89
* 6 112
+ 5582 17
= 5583 579
+ 58 127
= 5585 579
imp 5586 428
imp 5584 5587
imp 5581 5588
= 619 363
imp 5590 89
all 5591
imp 5592 89
* 168 5
+ 5594 112
= 5595 747
* 168 1
+ 5597 259
= 5598 747
imp 5599 204
imp 5596 5600
imp 5593 5601
all 5602
= 1354 618
imp 5604 89
all 5605
imp 5606 89
+ 3227 127
= 5608 780
= 644 780
imp 5610 204
imp 5609 5611
imp 5607 5612
all 5613
all 5614
= 626 1306
= 629 1306
imp 5617 204
imp 5616 5618
imp 624 5619
all 5620
all 5621
all 5622
= 626 1861
= 629 1861
imp 5625 204
imp 5624 5626
imp 624 5627
all 5628
all 5629
all 5630
all 5631
spec 638 572 1672
spec 5632 1 5633
spec 5623 5 5634
spec 5615 112 5635
spec 5603 17 5636
spec 5589 127 5637
mp 173 5638 1672
mp 5565 5639 1672
mp 5559 5640 1672
mp 5572 5577 5641
= 1354 168
imp 5643 89
all 5644
imp 5645 89
* 6 259
+ 5647 127
= 5648 579
+ 58 17
= 5650 579
imp 5651 2680
imp 5649 5652
imp 5646 5653
= 2795 363
imp 5655 89
all 5656
imp 5657 89
+ 5594 259
= 5659 747
+ 5597 112
= 5661 747
imp 5662 204
imp 5660 5663
imp 5658 5664
all 5665
= 2836 618
imp 5667 89
all 5668
imp 5669 89
+ 3227 572
= 5671 780
imp 5672 5611
imp 5670 5673
all 5674
all 5675
spec 5623 112 5634
spec 5676 5 5677
spec 5666 127 5678
spec 5654 17 5679
mp 5556 5680 1672
mp 5559 5681 1672
mp 5565 5682 1672
mp 3125 5642 5683
mp 5549 1672 5684
+ 5557 5
= 5558 5686
+ 1 127
= 5688 42
imp 5689 5549
+ 1 259
= 5691 13
imp 5692 3864
all 5693
spec 46 112 1672
spec 5694 5 5695
spec 5690 5557 5696
= 5648 1
= 579 1
= 5583 5650
refl 127
law 5701
subst 5294 127 17 5684 5702
refl 5564
law 5704
subst 5700 17 127 5703 5705
= 1 5583
subst 5707 5564 572 1672 5705
subst 5699 5564 5686 5706 5708
subst 5698 572 5686 5709 1672
mp 5687 5697 5710
mp 1475 5685 5711
intro 5712
intro 5713
mp 5565 1672 1672
intro 5715
intro 5716
mp 5567 1672 5717
intro 5718
dne 5719
mp 5565 5714 5720
intro 5721
mp 173 1672 1672
intro 5723
intro 5724
mp 5567 1672 5725
intro 5726
dne 5727
mp 173 5722 5728
intro 5729
+ 1100 17
= 5731 579
imp 5732 89
imp 4828 5733
imp 5734 89
subst 5735 259 193 1672 1672
mp 5568 5730 5736
intro 5737
mp 5559 1672 1672
intro 5739
intro 5740
mp 5561 1672 5741
intro 5742
dne 5743
mp 5559 5738 5744
intro 5745
mp 5556 1672 1672
intro 5747
intro 5748
mp 5561 1672 5749
intro 5750
dne 5751
mp 5556 5746 5752
intro 5753
* 1 259
+ 5755 127
= 5756 579
imp 5757 89
imp 4764 5758
imp 5759 89
subst 5760 259 193 1672 1672
mp 5562 5754 5761
mp 5552 1672 5762
intro 5763
gen 5764
mp 5523 5548 5765
intro 5766
dne 5767
intro 5768
intro 5769
gen 5770
gen 5771
gen 5772
gen 5773
gen 5774
gen 5775
mp 1487 5520 5776
intro 5777
= 1403 127
imp 5779 89
imp 483 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
imp 309 5788
spec 1415 5 1672
spec 5789 1 5790
spec 2976 1 2977
mp 97 5792 3079
subst 191 0 1 1672 3055
mp 191 1672 5794
intro 5795
mp 2974 5793 5796
mp 309 5791 5797
imp 5236 89
imp 5279 89
all 5800
imp 5801 89
spec 5800 1 1672
imp 1497 5279
imp 1474 5307
all 5805
imp 4729 5334
all 5807
all 5808
spec 1434 112 1672
spec 5809 17 5810
spec 5806 5 5811
spec 5804 1 5812
mp 1407 5813 1672
mp 1430 5803 5814
intro 5815
mp 5802 1672 5816
intro 5817
gen 5818
mp 1409 1672 5819
intro 5820
dne 5821
mp 5799 1672 5822
intro 5823
gen 5824
mp 1412 5798 5825
intro 5826
dne 5827
mp 1452 1672 5828
intro 5829
= 5 5
imp 191 5831
+ 59 17
= 5833 17
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 186 5838
imp 5839 89
imp 309 5840
imp 5841 89
imp 5832 5842
imp 5843 89
spec 1450 5 1672
intro 3445
mp 5832 1672 5846
imp 309 2974
spec 189 0 1672
spec 5848 1 5849
mp 309 5850 1672
mp 2973 5851 3332
intro 5852
dne 5853
intro 5854
mp 5841 5847 5855
intro 5856
mp 5844 5845 5857
intro 5858
mp 1452 1672 5859
intro 5860
mp 192 5830 5861
intro 5862
dne 5863
gen 5864
gen 5865
mp 1454 5778 5866
intro 5867
spec 5848 17 5849
= 296 168
imp 5870 89
all 5871
imp 5872 89
imp 186 309
imp 5873 5874
spec 2770 193 2771
spec 5875 17 5876
spec 5537 1 5538
mp 97 5878 3079
mp 300 5877 5879
mp 483 5880 5105
mp 553 5869 5881
mp 3782 5882 3078
intro 5883
dne 5884
intro 5885
mp 1418 1672 5886
mp 483 1672 5105
spec 1421 5 1672
mp 1404 5889 5097
intro 5890
mp 1423 5888 5891
intro 5892
intro 5893
mp 1427 5887 5894
intro 5895
intro 5896
gen 5897
gen 5898
gen 5899
gen 5900
mp 1435 5868 5901
intro 5902
spec 402 1 1672
mp 309 5904 1672
imp 1641 89
all 5906
imp 5907 89
= 1403 259
imp 5909 89
imp 483 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
subst 1436 5 193 1672 3445
= 7 168
imp 5920 89
all 5921
imp 5922 89
+ 5597 5
= 5924 127
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
imp 5923 5929
imp 5930 89
imp 5931 89
all 5932
spec 380 1 1672
spec 379 17 5934
= 7 618
imp 5936 89
all 5937
imp 5938 89
+ 3227 1
= 5940 259
imp 5941 89
imp 5939 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
= 7 620
imp 5951 89
all 5952
imp 5953 89
+ 625 1
= 5955 572
imp 5956 89
imp 5954 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
spec 5963 1 1672
imp 643 5926
imp 5967 89
spec 5945 5 1672
mp 643 1672 1672
mp 5925 5970 1672
intro 5971
mp 5968 5969 5972
intro 5973
mp 5947 5966 5974
intro 5975
mp 5965 1672 5976
intro 5977
gen 5978
mp 5927 1672 5979
intro 5980
dne 5981
intro 5982
mp 5928 1672 1672
intro 5984
intro 5985
mp 5930 1672 5986
intro 5987
dne 5988
mp 5928 5983 5989
intro 5990
mp 5923 1672 1672
intro 5992
intro 5993
mp 5930 1672 5994
intro 5995
dne 5996
mp 5923 5991 5997
intro 5998
mp 5931 5999 1672
mp 5950 1672 6000
intro 6001
gen 6002
mp 5933 5935 6003
intro 6004
dne 6005
subst 5918 193 5 5919 6006
mp 5908 1672 6007
intro 6008
gen 6009
mp 196 5905 6010
intro 6011
dne 6012
intro 6013
gen 6014
gen 6015
mp 1416 5903 6016
intro 6017
imp 1379 89
imp 1383 89
imp 6020 428
spec 917 17 1672
spec 6021 5 6022
= 1354 17
imp 6024 89
all 6025
imp 6026 89
imp 108 4764
imp 6027 6028
spec 4777 1 4778
spec 6029 112 6030
imp 4107 4764
imp 1531 6032
imp 4093 6033
imp 1283 6034
imp 4038 6035
imp 4185 4774
imp 6027 6037
imp 4171 6038
imp 2637 6039
imp 4116 6040
all 6041
= 2836 5
imp 6043 89
all 6044
imp 6045 89
imp 4219 6046
imp 1379 6047
imp 4205 6048
imp 2658 6049
imp 1678 6050
all 6051
all 6052
imp 3100 1383
imp 1379 6054
imp 4247 6055
imp 424 6056
imp 1912 6057
all 6058
all 6059
all 6060
spec 1392 127 1672
spec 6061 112 6062
spec 6053 17 6063
spec 6042 5 6064
spec 6036 1 6065
mp 1296 6066 1672
spec 2770 1 2771
spec 2769 112 6068
imp 4107 309
imp 4185 309
all 6071
spec 1278 127 1672
spec 2767 127 2772
mp 2761 6074 2774
mp 1296 6075 1672
mp 1283 6073 6076
spec 6072 5 6077
spec 6070 1 6078
mp 1171 6079 1672
mp 309 6069 6080
mp 428 6081 1672
mp 424 6067 6082
mp 1375 6083 1672
mp 1379 6084 1672
mp 1171 6085 1672
mp 1383 6031 6086
mp 428 6087 1672
mp 4751 4752 6088
intro 6089
mp 6019 6023 6090
intro 6091
intro 6092
intro 6093
intro 6094
gen 6095
gen 6096
gen 6097
gen 6098
gen 6099
mp 1402 6018 6100
intro 6101
+ 995 1
= 6103 17
imp 6104 89
all 6105
imp 6106 89
* 17 579
= 2795 6108
imp 6109 89
all 6110
imp 6111 89
+ 6108 1
= 6113 5
imp 6114 89
all 6115
imp 6116 89
imp 6117 4774
imp 6112 6118
= 2836 17
imp 6120 89
all 6121
imp 6122 89
imp 108 6046
imp 6123 6124
all 6125
spec 125 618 1672
spec 6126 5755 6127
spec 6119 5 6128
mp 1358 6129 1672
= 169 2144
imp 6131 89
all 6132
imp 6133 89
imp 6134 1322
all 6135
all 6136
* 112 747
s 6138
+ 6139 1
s 846
* 6141 5
s 6142
= 6140 6143
imp 6144 89
all 6145
imp 6146 89
* 1 6143
+ 6148 6138
= 17 6149
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
imp 6147 6154
imp 6155 89
imp 6156 89
imp 6137 6157
imp 6158 89
imp 6159 89
imp 239 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
= 169 1935
imp 6169 89
all 6170
imp 6171 89
imp 6172 4058
all 6173
all 6174
* 127 780
s 6176
+ 6177 1
s 1998
* 6179 5
s 6180
= 6178 6181
imp 6182 89
all 6183
imp 6184 89
* 1 6181
+ 6186 6176
= 17 6187
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
imp 6185 6192
imp 6193 89
imp 6194 89
imp 6175 6195
imp 6196 89
imp 6197 89
imp 239 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 4466 1338
imp 6207 89
imp 6208 89
imp 239 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6217 6117
imp 6206 6218
imp 5186 6219
imp 2658 6220
= 169 2030
imp 6222 89
all 6223
imp 6224 89
imp 6225 4136
all 6226
all 6227
s 2144
* 6229 5
s 6230
= 619 6231
imp 6232 89
all 6233
imp 6234 89
* 1 6231
+ 6236 127
= 17 6237
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 6235 6242
imp 6243 89
imp 6244 89
imp 6228 6245
imp 6246 89
imp 6247 89
imp 239 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 4501 2014
imp 6257 89
imp 6258 89
imp 239 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6267 108
imp 6256 6268
imp 5196 6269
imp 1916 6270
all 6271
= 169 2176
imp 6273 89
all 6274
imp 6275 89
imp 6276 1701
all 6277
all 6278
s 1935
* 6280 5
s 6281
= 619 6282
imp 6283 89
all 6284
imp 6285 89
* 1 6282
+ 6287 127
= 17 6288
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
imp 6286 6293
imp 6294 89
imp 6295 89
imp 6279 6296
imp 6297 89
imp 6298 89
imp 239 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6307 4558
imp 5209 6308
imp 1973 6309
all 6310
all 6311
spec 4581 363 4582
spec 6312 17 6313
spec 6272 5755 6314
spec 6221 5 6315
mp 2637 6316 4589
mp 1531 6317 1672
* 112 780
s 6319
+ 6320 1
= 6321 6181
imp 6322 89
all 6323
imp 6324 89
+ 6186 6319
= 17 6326
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
imp 6325 6331
imp 6332 89
imp 6333 89
imp 6175 6334
imp 6335 89
imp 6336 89
imp 239 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 4072 6345
imp 850 4136
all 6347
all 6348
* 112 1306
s 6350
+ 6351 1
= 6352 859
imp 6353 89
all 6354
imp 6355 89
+ 864 6350
= 17 6357
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
imp 6356 6362
imp 6363 89
imp 6364 89
imp 6349 6365
imp 6366 89
imp 6367 89
imp 239 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 4219 6376
all 6377
spec 887 259 1672
spec 6378 112 6379
spec 6346 1 6380
mp 1349 6381 1672
mp 6168 6318 6382
mp 4459 6383 1672
mp 6107 6130 6384
intro 6385
mp 1358 6386 4602
intro 6387
mp 1353 6388 4610
intro 6389
mp 1361 6390 4618
intro 6391
mp 1349 6392 4626
intro 6393
mp 1364 6394 1672
mp 6027 1672 6395
intro 6396
gen 6397
mp 1366 4442 6398
intro 6399
dne 6400
intro 6401
intro 6402
intro 6403
intro 6404
intro 6405
gen 6406
gen 6407
gen 6408
gen 6409
gen 6410
mp 1393 6102 6411
intro 6412
= 318 5
imp 6414 89
all 6415
imp 6416 89
imp 192 121
imp 6417 6418
spec 993 5 1672
spec 6419 1 6420
= 1297 127
imp 6422 89
all 6423
imp 6424 89
imp 1977 1322
all 6426
all 6427
= 1354 2000
imp 6429 89
all 6430
imp 6431 89
+ 2005 259
= 17 6433
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
imp 6432 6438
imp 6439 89
imp 6440 89
imp 6428 6441
imp 6442 89
imp 6443 89
imp 239 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 1349 6417
imp 6452 6453
imp 6425 6454
= 1833 259
imp 6456 89
all 6457
imp 6458 89
imp 2123 4058
all 6460
all 6461
imp 6462 4546
imp 6463 89
imp 6464 89
imp 239 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 4072 990
imp 6473 6474
imp 6459 6475
all 6476
imp 2494 4136
all 6478
all 6479
= 619 2500
imp 6481 89
all 6482
imp 6483 89
+ 2505 127
= 17 6485
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 6484 6490
imp 6491 89
imp 6492 89
imp 6480 6493
imp 6494 89
imp 6495 89
imp 239 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 1069 4136
all 6505
all 6506
imp 6507 1088
imp 6508 89
imp 6509 89
imp 239 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 6518 990
imp 6504 6519
imp 1768 6520
all 6521
all 6522
imp 1704 1241
imp 6524 89
imp 6525 89
imp 239 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 3381 990
imp 6534 6535
imp 132 6536
all 6537
all 6538
all 6539
spec 1273 127 1672
spec 6540 112 6541
spec 6523 17 6542
spec 6477 5 6543
spec 6455 1 6544
mp 132 6545 1672
mp 1252 6546 1672
mp 1266 6547 1672
mp 990 6421 6548
imp 1349 309
mp 1283 6073 1672
spec 6072 17 6551
spec 6550 1 6552
mp 1266 6553 1672
mp 309 5850 6554
mp 2973 6555 3332
intro 6556
mp 192 6549 6557
intro 6558
intro 6559
intro 6560
intro 6561
gen 6562
gen 6563
gen 6564
gen 6565
gen 6566
mp 1292 6413 6567
intro 6568
imp 1065 309
all 6570
imp 1276 6571
all 6572
imp 1037 309
all 6574
ind 1276
imp 243 830
all 6577
all 6578
imp 6579 1026
imp 6580 89
imp 6581 89
imp 239 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 6590 1038
spec 1040 5 1672
spec 6591 1 6592
mp 1037 6593 1672
subst 3329 1 51 6594 3331
spec 92 51 1672
subst 309 51 1 6595 6596
intro 6597
gen 6598
mp 6575 6576 6599
= 169 1998
imp 6601 89
all 6602
imp 6603 89
imp 6604 944
all 6605
all 6606
s 620
* 6608 5
s 6609
= 722 6610
imp 6611 89
all 6612
imp 6613 89
* 1 6610
+ 6615 112
= 17 6616
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
imp 6614 6621
imp 6622 89
imp 6623 89
imp 6607 6624
imp 6625 89
imp 6626 89
imp 239 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 1225 1338
imp 6636 89
imp 6637 89
imp 239 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
* 1 127
= 5 6647
imp 6648 89
imp 6646 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6635 6654
imp 850 1157
all 6656
all 6657
imp 6658 1054
imp 6659 89
imp 6660 89
imp 239 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
= 5 5755
imp 6670 89
imp 4107 6671
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
imp 6669 6676
all 6677
spec 1110 17 1672
spec 6678 5 6679
spec 6655 1 6680
mp 1065 6681 1672
mp 1101 1672 1672
intro 6683
intro 6684
mp 1103 1672 6685
intro 6686
dne 6687
subst 1436 5 1100 6688 3445
spec 316 1 1672
spec 315 112 6690
imp 6646 309
spec 6692 1 1672
mp 1099 1672 1672
intro 6694
intro 6695
mp 1103 1672 6696
intro 6697
dne 6698
mp 1099 6693 6699
mp 309 6691 6700
mp 424 6701 1672
subst 309 1100 5 6689 6702
mp 305 1672 6703
intro 6704
gen 6705
mp 1106 6682 6706
intro 6707
dne 6708
intro 6709
gen 6710
intro 6711
gen 6712
mp 6573 6600 6713
intro 6714
gen 6715
mp 1279 6569 6716
intro 6717
imp 4185 89
all 6719
imp 4219 89
all 6721
imp 6722 89
spec 892 259 1672
spec 6723 1 6724
= 5046 112
imp 6726 89
all 6727
imp 6728 89
= 2102 5
imp 6730 89
all 6731
imp 6732 89
imp 4061 6441
imp 6734 89
imp 6735 89
imp 239 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
* 572 112
s 6745
+ 6746 1
= 6747 2000
imp 6748 89
all 6749
imp 6750 89
+ 2005 6745
= 17 6752
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
imp 6751 6757
imp 6758 89
imp 6759 89
imp 4061 6760
imp 6761 89
imp 6762 89
imp 239 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
* 579 127
s 6772
+ 6773 1
= 6774 2146
imp 6775 89
all 6776
imp 6777 89
+ 2151 6772
= 17 6779
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
imp 6778 6784
imp 6785 89
imp 6786 89
imp 4139 6787
imp 6788 89
imp 6789 89
imp 239 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
= 1469 1
imp 4150 6799
imp 6798 6800
imp 2497 6493
imp 6802 89
imp 6803 89
imp 239 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 2497 2882
imp 6813 89
imp 6814 89
imp 239 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 104
imp 6812 6824
all 6825
imp 3110 1124
imp 6827 89
imp 6828 89
imp 239 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
imp 3121 104
imp 6837 6838
all 6839
all 6840
spec 1140 572 1672
spec 6841 127 6842
spec 6826 318 6843
spec 6801 17 6844
imp 571 4136
all 6846
all 6847
= 6774 3228
imp 6849 89
all 6850
imp 6851 89
+ 3233 6772
= 17 6853
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
imp 6852 6858
imp 6859 89
imp 6860 89
imp 6848 6861
imp 6862 89
imp 6863 89
imp 239 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
+ 1861 579
= 169 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 4136
all 6878
all 6879
* 579 112
s 6881
+ 6882 1
+ 780 259
s 6884
* 6885 5
s 6886
= 6883 6887
imp 6888 89
all 6889
imp 6890 89
* 1 6887
+ 6892 6881
= 17 6893
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 6891 6898
imp 6899 89
imp 6900 89
imp 6880 6901
imp 6902 89
imp 6903 89
imp 239 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 6518 6912
+ 2054 572
= 169 6914
imp 6915 89
all 6916
imp 6917 89
imp 6918 1701
all 6919
all 6920
+ 1306 127
s 6922
* 6923 5
s 6924
= 1872 6925
imp 6926 89
all 6927
imp 6928 89
* 1 6925
+ 6930 1870
= 17 6931
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
imp 6929 6936
imp 6937 89
imp 6938 89
imp 6921 6939
imp 6940 89
imp 6941 89
imp 239 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
all 6948
imp 6949 89
imp 3100 6950
all 6951
= 2795 2146
imp 6953 89
all 6954
imp 6955 89
+ 2151 572
= 17 6957
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 6956 6962
imp 6963 89
imp 6964 89
imp 6462 6965
imp 6966 89
imp 6967 89
imp 239 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6480 2882
imp 6977 89
imp 6978 89
imp 239 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 2453 1734
all 6988
all 6989
= 1182 2463
imp 6991 89
all 6992
imp 6993 89
+ 2468 1180
= 17 6995
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
imp 6994 7000
imp 7001 89
imp 7002 89
imp 6990 7003
imp 7004 89
imp 7005 89
imp 239 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 1748 7014
all 7015
all 7016
imp 6987 7017
imp 1176 1994
all 7019
all 7020
imp 7021 1200
imp 7022 89
imp 7023 89
imp 239 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
imp 2213 7032
all 7033
all 7034
imp 3100 7035
all 7036
spec 1217 572 1672
spec 7037 259 7038
spec 7018 112 7039
mp 6976 7040 1672
spec 6952 5 7041
spec 6913 1 7042
mp 4185 7043 1672
subst 6872 535 127 1672 7044
mp 6771 6845 7045
mp 6744 7046 1672
= 318 318
= 5046 1469
imp 7049 89
spec 7050 1 1672
refl 318
law 7052
mp 7048 7051 7053
intro 7054
subst 6733 318 17 7047 7055
mp 6729 1672 7056
intro 7057
gen 7058
mp 6720 6725 7059
intro 7060
dne 7061
mp 322 1672 7062
intro 7063
gen 7064
mp 131 1672 7065
intro 7066
dne 7067
intro 7068
intro 7069
intro 7070
gen 7071
gen 7072
gen 7073
gen 7074
gen 7075
mp 1274 6718 7076
intro 7077
+ 747 846
= 169 7079
imp 7080 89
all 7081
imp 7082 89
imp 7083 1157
all 7084
all 7085
+ 572 618
s 7087
* 7088 5
s 7089
= 1182 7090
imp 7091 89
all 7092
imp 7093 89
* 1 7090
+ 7095 1180
= 17 7096
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
imp 7094 7101
imp 7102 89
imp 7103 89
imp 7086 7104
imp 7105 89
imp 7106 89
imp 239 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 6669 7115
all 7116
imp 1213 7117
all 7118
imp 243 944
all 7120
all 7121
imp 7122 1026
imp 7123 89
imp 7124 89
imp 239 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
+ 579 0
= 169 7134
imp 7135 89
all 7136
imp 7137 89
imp 7138 944
all 7139
all 7140
s 1459
+ 7142 1
+ 259 0
s 7144
* 7145 5
s 7146
= 7143 7147
imp 7148 89
all 7149
imp 7150 89
* 1 7147
+ 7152 1459
= 17 7153
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
imp 7151 7158
imp 7159 89
imp 7160 89
imp 7141 7161
imp 7162 89
imp 7163 89
imp 239 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 7133 7172
all 7173
ind 1213
+ 747 0
= 169 7176
imp 7177 89
all 7178
imp 7179 89
imp 7180 1157
all 7181
all 7182
+ 572 0
s 7184
* 7185 5
s 7186
= 722 7187
imp 7188 89
all 7189
imp 7190 89
* 1 7187
+ 7192 112
= 17 7193
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
imp 7191 7198
imp 7199 89
imp 7200 89
imp 7183 7201
imp 7202 89
imp 7203 89
imp 239 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
= 1 69
= 70 17
imp 4290 1038
spec 1040 112 1672
spec 7215 1 7216
mp 7133 7217 1672
subst 3329 1 51 7218 3331
spec 53 5 1672
subst 7214 51 1 7219 7220
refl 59
law 7222
subst 7213 59 5 7221 7223
imp 571 1157
all 7225
all 7226
= 1354 3228
imp 7228 89
all 7229
imp 7230 89
+ 3233 259
= 17 7232
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
imp 7231 7237
imp 7238 89
imp 7239 89
imp 7227 7240
imp 7241 89
imp 7242 89
imp 239 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
+ 112 0
= 1 7252
add0 17
law 7254
refl 5066
law 7256
subst 7253 5066 17 7255 7257
subst 7251 17 5066 7258 1672
subst 7212 5 59 7224 7259
intro 7260
gen 7261
mp 7174 7175 7262
imp 6604 1322
all 7264
all 7265
imp 7266 6624
imp 7267 89
imp 7268 89
imp 239 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
* 1 572
= 5 7278
imp 7279 89
imp 6217 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
imp 7277 7285
imp 850 4058
all 7287
all 7288
imp 7289 1054
imp 7290 89
imp 7291 89
imp 239 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
* 1 579
= 5 7301
imp 7302 89
imp 6518 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 7300 7308
all 7309
spec 1110 127 1672
spec 7310 5 7311
spec 7286 1 7312
mp 6669 7313 1672
+ 780 1998
= 169 7315
imp 7316 89
all 7317
imp 7318 89
imp 7319 1322
all 7320
all 7321
* 572 127
s 7323
+ 7324 1
+ 579 620
s 7326
* 7327 5
s 7328
= 7325 7329
imp 7330 89
all 7331
imp 7332 89
* 1 7329
+ 7334 7323
= 17 7335
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
imp 7333 7340
imp 7341 89
imp 7342 89
imp 7322 7343
imp 7344 89
imp 7345 89
imp 239 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
+ 1306 2144
= 169 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 4058
all 7360
all 7361
s 7079
* 7363 5
s 7364
= 722 7365
imp 7366 89
all 7367
imp 7368 89
* 1 7365
+ 7370 112
= 17 7371
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
imp 7369 7376
imp 7377 89
imp 7378 89
imp 7362 7379
imp 7380 89
imp 7381 89
imp 239 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
* 318 259
* 1469 572
= 7392 1
* 112 5755
* 127 995
= 7395 5046
subst 1436 5 5755 1672 3445
refl 7394
law 7398
subst 7396 5755 5 7397 7399
* 1 854
= 1 7395
= 7395 1
* 1100 259
* 959 1
* 5 5046
= 7405 7406
spec 86 1 1672
spec 85 112 7408
spec 7407 259 7409
= 7392 7278
= 5046 6647
spec 66 112 1672
spec 7412 1 7413
refl 7391
law 7415
subst 7411 318 1100 7414 7416
= 1 7392
* 1469 1
* 127 59
= 7419 7420
* 4691 1
* 259 59
= 7422 7423
all 7424
spec 86 112 1672
spec 7425 1 7426
spec 7421 259 7427
subst 7418 7391 7394 7428 7416
subst 7403 7391 7404 7417 7429
subst 7403 7404 7401 7410 7430
subst 7402 7394 7401 7431 7399
subst 7393 7404 7401 7410 7417
subst 7393 7401 7394 7432 7433
subst 7393 7394 148 7400 7434
imp 571 4058
all 7436
all 7437
* 6772 780
s 7439
+ 7440 1
= 7441 3228
imp 7442 89
all 7443
imp 7444 89
+ 3233 7439
= 17 7446
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
imp 7445 7451
imp 7452 89
imp 7453 89
imp 7438 7454
imp 7455 89
imp 7456 89
imp 239 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
+ 127 168
= 5133 1
+ 17 127
+ 51 7468
+ 259 363
= 1 7470
= 7470 1
+ 127 5018
+ 51 112
+ 259 7474
= 7475 1
+ 51 133
+ 51 5132
= 7478 296
= 1297 5691
spec 15 127 1672
spec 7480 17 7481
refl 7477
law 7483
subst 7479 133 7468 7482 7484
+ 259 296
+ 51 1297
= 7486 7487
+ 572 8
+ 5 1833
= 7489 7490
all 7491
spec 34 127 1672
spec 7492 51 7493
spec 7488 17 7494
subst 7476 7477 7469 7485 7495
= 7470 1297
= 363 1
spec 5023 51 5024
+ 112 51
= 1 7500
= 7500 1
s 7252
= 7503 193
refl 5067
law 7505
subst 7504 5066 17 7255 7506
addS 17 0
law 7508
subst 7502 5067 168 7507 7509
refl 5061
law 7511
subst 7501 5061 168 7510 7512
subst 7498 5061 5018 7499 7513
refl 7466
law 7515
subst 7497 168 5018 7514 7516
subst 7472 7473 7469 7496 7517
subst 7471 7466 7469 7518 7516
+ 7468 51
+ 112 259
+ 7521 51
= 7522 1
+ 51 127
+ 17 7524
+ 112 296
+ 51 113
= 7526 7527
+ 127 8
+ 5 128
= 7529 7530
all 7531
spec 34 17 1672
spec 7532 51 7533
spec 7528 127 7534
+ 127 51
+ 17 7536
+ 259 51
+ 112 7538
= 7539 113
spec 7480 51 7481
refl 7537
law 7542
subst 7540 7536 7524 7541 7543
+ 7521 1
+ 112 1297
= 7545 7546
+ 4983 1
= 7548 7529
all 7549
spec 23 17 1672
spec 7550 127 7551
spec 7547 51 7552
subst 7523 7537 7525 7544 7553
subst 7523 7525 7469 7535 7554
s 7468
= 1 7522
+ 7468 0
s 7558
+ 7521 0
s 7560
= 7561 193
add0 7468
law 7563
refl 7559
law 7565
subst 7562 7558 7468 7564 7566
addS 7468 0
law 7568
subst 7523 7559 7556 7567 7569
refl 7520
law 7571
subst 7557 7520 7556 7570 7572
= 5133 193
refl 1532
law 7575
subst 7574 133 7468 7482 7576
subst 7467 7556 7520 7573 7577
subst 7467 7520 7469 7555 7578
subst 7467 7469 7466 7519 7579
+ 780 579
= 169 7581
imp 7582 89
all 7583
imp 7584 89
imp 7585 1322
all 7586
all 7587
+ 579 259
s 7589
* 7590 5
s 7591
= 6747 7592
imp 7593 89
all 7594
imp 7595 89
* 1 7592
+ 7597 6745
= 17 7598
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
imp 7596 7603
imp 7604 89
imp 7605 89
imp 7588 7606
imp 7607 89
imp 7608 89
imp 239 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
+ 1306 747
= 169 7618
imp 7619 89
all 7620
imp 7621 89
imp 7622 4058
all 7623
all 7624
s 1172
* 7626 5
s 7627
= 722 7628
imp 7629 89
all 7630
imp 7631 89
* 1 7628
+ 7633 112
= 17 7634
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
imp 7632 7639
imp 7640 89
imp 7641 89
imp 7625 7642
imp 7643 89
imp 7644 89
imp 239 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
s 7618
= 169 7654
imp 7655 89
all 7656
imp 7657 89
imp 7658 4058
all 7659
all 7660
s 7626
* 7662 5
s 7663
= 6321 7664
imp 7665 89
all 7666
imp 7667 89
* 1 7664
+ 7669 6319
= 17 7670
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
imp 7668 7675
imp 7676 89
imp 7677 89
imp 7661 7678
imp 7679 89
imp 7680 89
imp 239 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
imp 7653 7689
spec 6378 133 6379
spec 7690 318 7691
= 6883 7628
imp 7693 89
all 7694
imp 7695 89
+ 7633 6881
= 17 7697
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 7696 7702
imp 7703 89
imp 7704 89
imp 7625 7705
imp 7706 89
imp 7707 89
imp 239 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 6217 7716
spec 7717 1 1672
mp 4107 7718 1672
mp 7617 7692 7719
subst 7465 1532 7466 7580 7720
subst 7390 7391 148 7435 7721
intro 7722
mp 6670 1672 1672
intro 7724
intro 7725
mp 6672 1672 7726
intro 7727
dne 7728
mp 6670 7723 7729
intro 7730
mp 4107 1672 1672
intro 7732
intro 7733
mp 6672 1672 7734
intro 7735
dne 7736
mp 4107 7731 7737
intro 7738
mp 6673 7739 1672
mp 7354 1672 7740
intro 7741
gen 7742
mp 6675 7314 7743
intro 7744
dne 7745
intro 7746
gen 7747
intro 7748
gen 7749
mp 7119 7263 7750
intro 7751
gen 7752
gen 7753
gen 7754
mp 1218 7078 7755
intro 7756
= 619 6610
imp 7758 89
all 7759
imp 7760 89
+ 6615 127
= 17 7762
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
imp 7761 7767
imp 7768 89
imp 7769 89
imp 6607 7770
imp 7771 89
imp 7772 89
imp 239 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
all 7779
imp 7780 89
imp 6635 104
imp 7781 7782
all 7783
all 7784
imp 1139 7785
all 7786
= 619 226
imp 7788 89
all 7789
imp 7790 89
+ 231 127
= 17 7792
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
imp 7791 7797
imp 7798 89
imp 7799 89
imp 6579 7800
imp 7801 89
imp 7802 89
imp 239 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 6590 104
imp 7811 7812
all 7813
all 7814
ind 1139
imp 7133 1038
spec 1040 17 1672
spec 7817 1 7818
mp 6590 7819 1672
subst 3329 1 51 7820 3331
spec 7817 5 7818
mp 7811 7822 1672
subst 1476 51 1 7821 7823
intro 7824
intro 7825
gen 7826
gen 7827
mp 7815 7816 7828
= 17 6647
imp 7830 89
imp 6646 7831
imp 7832 89
imp 7833 89
all 7834
imp 6134 1157
all 7836
all 7837
= 722 6143
imp 7839 89
all 7840
imp 7841 89
+ 6148 112
= 17 7843
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
imp 7842 7848
imp 7849 89
imp 7850 89
imp 7838 7851
imp 7852 89
imp 7853 89
imp 239 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
imp 6428 2014
imp 7863 89
imp 7864 89
imp 239 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
imp 7873 6671
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
imp 7862 7878
imp 850 1322
all 7880
all 7881
imp 7882 1054
imp 7883 89
imp 7884 89
imp 239 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 1069 4058
all 7894
all 7895
imp 7896 1088
imp 7897 89
imp 7898 89
imp 239 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
all 7905
imp 7906 89
imp 7907 7280
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
imp 7893 7912
all 7913
spec 1110 112 1672
spec 7914 17 7915
spec 7879 5 7916
mp 7781 7917 1672
= 17 5755
imp 7919 89
imp 7873 7920
imp 7921 89
imp 7922 89
all 7923
= 619 6143
imp 7925 89
all 7926
imp 7927 89
+ 6148 127
= 17 7929
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
imp 7928 7934
imp 7935 89
imp 7936 89
imp 7838 7937
imp 7938 89
imp 7939 89
imp 239 7940
imp 7941 89
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
all 7946
imp 7947 89
imp 6172 1322
all 7949
all 7950
= 722 6181
imp 7952 89
all 7953
imp 7954 89
+ 6186 112
= 17 7956
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
imp 7955 7961
imp 7962 89
imp 7963 89
imp 7951 7964
imp 7965 89
imp 7966 89
imp 239 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 6462 2160
imp 7976 89
imp 7977 89
imp 239 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 7986 7280
imp 7987 89
imp 7988 89
all 7989
imp 7990 89
imp 7975 7991
spec 7310 112 7311
spec 7992 5 7993
mp 7948 7994 1672
* 17 572
= 7996 1
mp 7919 1672 1672
intro 7998
intro 7999
mp 7921 1672 8000
intro 8001
dne 8002
subst 1417 17 5755 8003 3077
= 7996 7278
imp 6428 4514
imp 8006 89
imp 8007 89
imp 239 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
= 1354 2146
imp 8017 89
all 8018
imp 8019 89
+ 2151 259
= 17 8021
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
imp 8020 8026
imp 8027 89
imp 8028 89
imp 6462 8029
imp 8030 89
imp 8031 89
imp 239 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
imp 7986 1476
imp 8040 8041
imp 6987 104
imp 6504 8043
all 8044
spec 8045 5 1672
spec 8042 1 8046
= 112 260
imp 8048 89
imp 8016 8049
mp 8016 1672 1672
intro 8051
intro 8052
mp 8050 1672 8053
intro 8054
dne 8055
mp 8016 8047 8056
mp 7873 1672 1672
intro 8058
intro 8059
mp 7921 1672 8060
intro 8061
dne 8062
mp 7873 8057 8063
refl 260
law 8065
subst 8005 5 1 8064 8066
subst 7997 5755 17 8004 8067
mp 8048 1672 1672
intro 8069
intro 8070
mp 8050 1672 8071
intro 8072
dne 8073
subst 4901 260 17 8068 8074
mp 3825 1672 8075
intro 8076
gen 8077
mp 7924 7995 8078
intro 8079
dne 8080
mp 37 1672 8081
intro 8082
gen 8083
mp 7835 7918 8084
intro 8085
dne 8086
intro 8087
intro 8088
gen 8089
gen 8090
intro 8091
gen 8092
mp 7787 7829 8093
gen 8094
mp 1141 7757 8095
intro 8096
imp 7835 89
= 112 5755
imp 8099 89
imp 7873 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
* 620 17
s 8106
= 7 8107
imp 8108 89
all 8109
imp 8110 89
* 1 8107
+ 8112 5
= 112 8113
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
imp 8111 8118
imp 8119 89
imp 8120 89
all 8121
= 259 251
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
imp 249 8127
imp 8128 89
imp 8129 89
all 8130
imp 8131 89
all 8132
spec 400 5 1672
spec 8133 1 8134
spec 398 112 8135
= 127 7278
imp 8137 89
imp 7986 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
spec 8141 1 1672
= 127 232
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
imp 230 8149
imp 8150 89
= 572 251
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
imp 249 8156
imp 8157 89
= 572 1149
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
imp 1148 8163
imp 8164 89
imp 8158 8165
imp 1222 8166
all 8167
all 8168
= 169 1227
imp 8170 89
all 8171
imp 8172 89
+ 1232 17
= 127 8174
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
imp 8173 8179
imp 8180 89
imp 8181 89
imp 8169 8182
imp 8183 89
imp 8184 89
imp 8151 8185
imp 8186 89
imp 8187 89
all 8188
imp 8189 89
spec 7871 17 1672
* 51 17
s 8192
= 224 8193
imp 8194 89
all 8195
imp 8196 89
* 1 8193
+ 8198 51
= 112 8199
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
imp 8197 8204
imp 8205 89
* 263 127
s 8207
= 931 8208
imp 8209 89
all 8210
imp 8211 89
* 1 8208
+ 8213 929
= 259 8214
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
imp 8212 8219
imp 8220 89
imp 804 8221
imp 1069 8222
all 8223
all 8224
imp 8225 8121
imp 8226 89
imp 8227 89
imp 8206 8228
imp 8229 89
spec 8188 5 1672
mp 8206 1672 1672
= 722 2144
imp 8233 89
all 8234
imp 8235 89
= 7 444
imp 8237 89
all 8238
imp 8239 89
* 1 444
+ 8241 5
= 572 8242
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 8240 8247
imp 8248 89
s 363
* 8250 259
s 8251
= 1144 8252
imp 8253 89
all 8254
imp 8255 89
* 1 8252
+ 8257 1142
= 572 8258
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
imp 8256 8263
imp 8264 89
imp 8249 8265
imp 8236 8266
* 263 572
s 8268
= 1309 8269
imp 8270 89
all 8271
imp 8272 89
* 1 8269
+ 8274 1307
= 579 8275
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 8273 8280
imp 8281 89
imp 588 8282
imp 6172 8283
all 8284
spec 8285 5 1672
spec 8267 1 8286
= 1764 1998
imp 8288 89
all 8289
imp 8290 89
= 1666 5
imp 8292 89
all 8293
imp 8294 89
imp 8295 4828
imp 3874 8296
= 619 17
imp 8298 89
all 8299
imp 8300 89
imp 108 1383
imp 8301 8302
all 8303
spec 125 6 1672
spec 8304 572 8305
spec 8297 846 8306
mp 1069 8307 1672
spec 102 572 1672
mp 8291 8308 8309
mp 6604 8287 8310
mp 804 8311 1672
intro 8312
intro 8313
gen 8314
gen 8315
mp 8225 1672 8316
mp 8120 8317 1672
intro 8318
mp 8227 8232 8319
intro 8320
mp 8230 8231 8321
intro 8322
mp 8190 8191 8323
intro 8324
mp 7873 1672 8325
* 6608 17
s 8327
= 997 8328
imp 8329 89
all 8330
imp 8331 89
* 1 8328
+ 8333 995
= 112 8334
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
imp 8332 8339
imp 8340 89
= 619 8328
imp 8342 89
all 8343
imp 8344 89
+ 8333 127
= 112 8346
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
imp 8345 8351
imp 8352 89
* 6141 112
s 8354
= 1354 8355
imp 8356 89
all 8357
imp 8358 89
* 1 8355
+ 8360 259
= 127 8361
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
imp 8359 8366
imp 8367 89
= 7 8355
imp 8369 89
all 8370
imp 8371 89
+ 8360 5
= 127 8373
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
imp 8372 8378
imp 8379 89
imp 8380 4901
imp 8368 8381
* 6179 127
s 8383
= 169 8384
imp 8385 89
all 8386
imp 8387 89
* 1 8384
+ 8389 17
= 259 8390
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
imp 8388 8395
imp 8396 89
= 7 8384
imp 8398 89
all 8399
imp 8400 89
+ 8389 5
= 259 8402
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
imp 8401 8407
imp 8408 89
imp 8409 104
imp 8397 8410
all 8411
= 169 444
imp 8413 89
all 8414
imp 8415 89
+ 8241 17
= 572 8417
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
imp 8416 8422
imp 8423 89
imp 8249 104
imp 8424 8425
all 8426
all 8427
= 579 522
imp 8429 89
all 8430
imp 8431 89
imp 8432 89
imp 520 8433
imp 8434 89
= 579 674
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
imp 673 8440
imp 8441 89
imp 8442 104
imp 8435 8443
all 8444
all 8445
all 8446
spec 687 17 1672
spec 8447 5 8448
spec 8428 618 8449
spec 8412 112 8450
spec 8382 5755 8451
mp 8353 8452 1672
= 1354 620
imp 8454 89
all 8455
imp 8456 89
= 2795 846
imp 8458 89
all 8459
imp 8460 89
* 846 112
s 8462
= 7 8463
imp 8464 89
all 8465
imp 8466 89
* 1 8463
+ 8468 5
= 127 8469
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
imp 8467 8474
imp 8475 89
= 817 8355
imp 8477 89
all 8478
imp 8479 89
+ 8360 815
= 127 8481
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
imp 8480 8486
imp 8487 89
imp 8476 8488
imp 8461 8489
imp 6604 8222
all 8491
spec 8492 127 1672
spec 8490 1 8493
spec 92 618 1672
mp 8457 8494 8495
mp 8120 8496 1672
mp 8341 8453 8497
mp 8099 8326 8498
intro 8499
mp 8102 8144 8500
intro 8501
mp 8143 1672 8502
intro 8503
gen 8504
mp 8122 8136 8505
intro 8506
dne 8507
intro 8508
mp 1053 1672 1672
intro 8510
intro 8511
mp 1055 1672 8512
intro 8513
dne 8514
mp 1053 8509 8515
intro 8516
mp 853 1672 1672
intro 8518
intro 8519
mp 1055 1672 8520
intro 8521
dne 8522
mp 853 8517 8523
intro 8524
mp 1056 1672 1672
intro 8526
intro 8527
mp 1058 1672 8528
intro 8529
dne 8530
mp 1056 8525 8531
intro 8532
mp 239 1672 1672
intro 8534
intro 8535
mp 1058 1672 8536
intro 8537
dne 8538
mp 239 8533 8539
intro 8540
mp 1059 8541 1672
mp 8105 1672 8542
intro 8543
gen 8544
mp 1061 1672 8545
intro 8546
dne 8547
mp 8098 1672 8548
intro 8549
gen 8550
mp 1064 1672 8551
intro 8552
dne 8553
intro 8554
gen 8555
gen 8556
gen 8557
mp 1111 8097 8558
intro 8559
= 5 51
= 17 51
= 619 8193
imp 8563 89
all 8564
imp 8565 89
+ 8198 127
= 112 8567
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
imp 8566 8572
imp 8573 89
= 7 8193
imp 8575 89
all 8576
imp 8577 89
+ 8198 5
= 112 8579
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
imp 8578 8584
imp 8585 89
imp 8586 1679
imp 8574 8587
* 51 112
s 8589
= 169 8590
imp 8591 89
all 8592
imp 8593 89
* 1 8590
+ 8595 17
= 127 8596
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
imp 8594 8601
imp 8602 89
= 7 8590
imp 8604 89
all 8605
imp 8606 89
+ 8595 5
= 127 8608
imp 8609 89
all 8610
imp 8611 89
imp 8612 89
imp 8607 8613
imp 8614 89
imp 8615 104
imp 8603 8616
all 8617
= 572 522
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
imp 520 8623
imp 8624 89
= 572 674
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
imp 673 8630
imp 8631 89
imp 8632 104
imp 8625 8633
all 8634
all 8635
all 8636
spec 687 5 1672
spec 8637 1 8638
spec 685 0 8639
spec 8618 17 8640
spec 8588 51 8641
mp 1025 8642 1672
mp 239 8643 1672
intro 8644
mp 1025 1672 1672
intro 8646
intro 8647
mp 1027 1672 8648
intro 8649
dne 8650
mp 1025 8645 8651
intro 8652
mp 1013 1672 1672
intro 8654
intro 8655
mp 1027 1672 8656
intro 8657
dne 8658
mp 1013 8653 8659
intro 8660
mp 1028 1672 1672
intro 8662
intro 8663
mp 1030 1672 8664
intro 8665
dne 8666
mp 1028 8661 8667
intro 8668
mp 1030 1672 8536
intro 8670
dne 8671
mp 239 8669 8672
intro 8673
mp 1031 8674 1672
mp 8562 1672 8675
intro 8676
gen 8677
mp 1033 1672 8678
intro 8679
dne 8680
mp 8561 1672 8681
intro 8682
gen 8683
mp 1036 1672 8684
intro 8685
dne 8686
intro 8687
gen 8688
gen 8689
mp 1041 8560 8690
intro 8691
= 1554 17
imp 8693 89
all 8694
imp 8695 89
= 113 148
imp 8697 89
all 8698
imp 8699 89
= 128 146
imp 8701 89
all 8702
imp 8703 89
imp 4666 692
imp 8704 8705
= 1297 17
imp 8707 89
all 8708
imp 8709 89
imp 3358 89
all 8711
imp 8712 89
imp 108 8713
imp 8710 8714
all 8715
spec 125 17 1672
spec 8716 70 8717
spec 8706 5 8718
= 128 1469
imp 8720 89
all 8721
imp 8722 89
imp 309 8723
spec 339 17 1672
spec 8724 1 8725
mp 309 8726 5797
mp 8700 8719 8727
= 148 1
imp 8729 4666
spec 110 70 1672
spec 8730 5 8731
mp 987 8732 1672
mp 8696 8728 8733
intro 8734
mul0 17
law 8736
= 148 318
refl 70
law 8739
subst 8738 1 0 1672 8740
subst 8729 3669 0 8737 8741
= 1 148
subst 8743 70 5 1672 8740
subst 1476 70 0 8742 8744
mp 900 1672 8745
intro 8746
mp 192 8735 8747
mp 117 1672 8748
intro 8749
gen 8750
mp 989 1672 8751
intro 8752
dne 8753
intro 8754
intro 8755
gen 8756
gen 8757
mp 994 8692 8758
intro 8759
mp 977 1672 1672
intro 8761
intro 8762
mp 979 1672 8763
intro 8764
dne 8765
mp 974 1672 1672
intro 8767
intro 8768
mp 976 8766 8769
intro 8770
dne 8771
mp 922 8772 1672
mp 305 8773 1672
intro 8774
intro 8775
intro 8776
gen 8777
gen 8778
gen 8779
mp 986 8760 8780
intro 8781
mp 186 1672 4841
intro 8783
dne 8784
intro 8785
gen 8786
gen 8787
mp 918 8782 8788
intro 8789
+ 5 112
+ 8791 1
+ 17 112
= 8792 8793
imp 8794 89
all 8795
imp 8796 89
= 19 135
imp 8798 89
all 8799
imp 8800 89
imp 8801 439
spec 166 1 1672
spec 165 5 8803
spec 8802 17 8804
= 159 8793
imp 8806 89
all 8807
imp 8808 89
= 8792 135
imp 8810 89
all 8811
imp 8812 89
+ 7468 1
= 8814 133
imp 8815 89
all 8816
imp 8817 89
= 134 5
imp 8819 89
all 8820
imp 8821 89
= 8814 5
imp 8823 89
all 8824
imp 8825 89
imp 8822 8826
imp 8818 8827
+ 5 17
= 7545 17
imp 8830 89
all 8831
imp 8832 89
= 7545 5
imp 8834 89
all 8835
imp 8836 89
imp 108 8837
imp 8833 8838
all 8839
spec 125 42 1672
spec 8840 25 8841
spec 8828 8829 8842
= 42 25
= 8791 1
imp 8845 8826
spec 110 42 1672
spec 8846 25 8847
= 1 135
spec 5023 1 5024
refl 25
law 8851
subst 8849 25 42 8850 8852
mp 8844 8848 8853
mp 8813 8843 8854
= 128 8793
imp 8856 89
all 8857
imp 8858 89
= 134 259
imp 8860 89
all 8861
imp 8862 89
imp 8713 8822
imp 8863 8864
+ 5132 1
= 8866 17
imp 8867 89
all 8868
imp 8869 89
= 8866 5
imp 8871 89
all 8872
imp 8873 89
imp 108 8874
imp 8870 8875
all 8876
spec 125 25 1672
spec 8877 112 8878
spec 8865 8829 8879
mp 908 8880 1672
= 112 8829
imp 4901 8713
spec 110 112 1672
spec 8883 8829 8884
spec 5023 5 5024
= 1 4990
mp 899 1672 1672
intro 8888
intro 8889
mp 903 1672 8890
intro 8891
dne 8892
= 113 135
imp 8894 89
all 8895
imp 8896 89
= 128 133
imp 8898 89
all 8899
imp 8900 89
imp 8822 692
imp 8901 8902
spec 8716 25 8717
spec 8903 112 8904
= 25 25
spec 8895 1 1672
mp 8906 8907 8852
intro 8908
mp 8897 8905 8909
mp 908 8910 1672
mp 897 8893 8911
refl 18
law 8913
subst 8887 18 112 8912 8914
subst 4901 18 8829 8886 8915
mp 8882 8885 8916
mp 8859 8881 8917
mp 8809 8855 8918
mp 8797 8805 8919
intro 8920
intro 8921
gen 8922
gen 8923
gen 8924
gen 8925
mp 914 8790 8926
intro 8927
imp 1065 89
all 8929
imp 8930 89
imp 891 8931
all 8932
imp 1037 89
all 8934
imp 8935 89
ind 891
spec 8934 51 1672
spec 294 1 1672
mp 294 8938 8939
intro 8940
mp 8936 8937 8941
imp 6635 89
all 8943
imp 8944 89
spec 8943 5394 1672
* 112 572
s 8947
+ 8948 1
= 8949 6610
imp 8950 89
all 8951
imp 8952 89
+ 6615 8947
= 17 8954
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
imp 8953 8959
imp 8960 89
imp 8961 89
imp 6607 8962
imp 8963 89
imp 8964 89
imp 239 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
imp 1099 8973
* 112 579
s 8975
+ 8976 1
= 8977 859
imp 8978 89
all 8979
imp 8980 89
+ 864 8975
= 17 8982
imp 8983 89
all 8984
imp 8985 89
imp 8986 89
imp 8981 8987
imp 8988 89
imp 8989 89
imp 6658 8990
imp 8991 89
imp 8992 89
imp 239 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
imp 1171 9001
all 9002
spec 887 17 1672
spec 9003 5 9004
spec 8974 1 9005
mp 845 9006 1672
mp 884 8946 9007
intro 9008
mp 8945 1672 9009
intro 9010
gen 9011
mp 890 1672 9012
intro 9013
dne 9014
intro 9015
gen 9016
mp 8933 8942 9017
gen 9018
mp 893 8928 9019
intro 9020
* 127 572
s 9022
+ 9023 1
= 9024 6610
imp 9025 89
all 9026
imp 9027 89
+ 6615 9022
= 17 9029
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
imp 9028 9034
imp 9035 89
imp 9036 89
imp 6607 9037
imp 9038 89
imp 9039 89
imp 239 9040
imp 9041 89
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
* 259 579
s 9049
+ 9050 1
= 9051 6143
imp 9052 89
all 9053
imp 9054 89
+ 6148 9049
= 17 9056
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
imp 9055 9061
imp 9062 89
imp 9063 89
imp 7838 9064
imp 9065 89
imp 9066 89
imp 239 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
= 7 441
imp 9076 89
all 9077
imp 9078 89
* 1 441
+ 9080 5
= 572 9081
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
imp 9079 9086
imp 9087 89
imp 9088 258
imp 6134 9089
all 9090
all 9091
imp 9092 89
imp 9063 9093
imp 9094 89
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
all 9099
imp 588 258
imp 6172 9101
all 9102
all 9103
imp 9104 89
imp 7963 9105
imp 9106 89
imp 9107 89
all 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
* 17 127
= 780 749
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
imp 746 9119
imp 9120 89
imp 9121 258
imp 740 9122
all 9123
all 9124
imp 9125 89
imp 736 9126
imp 9127 89
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
all 9134
all 9135
spec 772 5 1672
spec 9136 1 9137
spec 770 363 9138
spec 9113 9114 9139
* 572 747
s 9141
+ 9142 1
= 9143 6181
imp 9144 89
all 9145
imp 9146 89
+ 6186 9141
= 17 9148
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
imp 9147 9153
imp 9154 89
imp 9155 89
imp 7951 9156
imp 9157 89
imp 9158 89
imp 239 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 6225 4058
all 9168
all 9169
* 579 780
s 9171
+ 9172 1
= 9173 6231
imp 9174 89
all 9175
imp 9176 89
+ 6236 9171
= 17 9178
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
imp 9177 9183
imp 9184 89
imp 9185 89
imp 9170 9186
imp 9187 89
imp 9188 89
imp 239 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
= 112 232
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
imp 230 9202
imp 9203 89
= 259 1314
imp 9205 89
all 9206
imp 9207 89
imp 9208 89
imp 1313 9209
imp 9210 89
imp 8129 9211
imp 6172 9212
all 9213
all 9214
= 112 9148
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
imp 9147 9220
imp 9221 89
imp 9222 89
imp 9215 9223
imp 9224 89
imp 9225 89
imp 9204 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
spec 9195 5 1672
spec 9229 1 1672
= 224 8590
imp 9234 89
all 9235
imp 9236 89
+ 8595 51
= 127 9238
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
imp 9237 9243
imp 9244 89
= 296 846
imp 9246 89
all 9247
imp 9248 89
= 296 1998
imp 9250 89
all 9251
imp 9252 89
* 51 127
s 9254
= 7 9255
imp 9256 89
all 9257
imp 9258 89
* 1 9255
+ 9260 5
= 259 9261
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
imp 9259 9266
imp 9267 89
imp 9268 8586
imp 9253 9269
spec 9091 0 1672
spec 9270 51 9271
spec 300 259 1672
mp 9249 9272 9273
mp 9245 9274 1672
mp 239 1672 9275
= 5 579
imp 9277 89
* 263 259
s 9279
= 1144 9280
imp 9281 89
all 9282
imp 9283 89
* 1 9280
+ 9285 1142
= 572 9286
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
imp 9284 9291
imp 9292 89
+ 263 1
= 9294 2144
imp 9295 89
all 9296
imp 9297 89
+ 8250 1
= 9299 1935
imp 9300 89
all 9301
imp 9302 89
* 8250 572
s 9304
= 7 9305
imp 9306 89
all 9307
imp 9308 89
* 1 9305
+ 9310 5
= 579 9311
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
imp 9309 9316
imp 9317 89
* 8250 127
s 9319
= 7 9320
imp 9321 89
all 9322
imp 9323 89
* 1 9320
+ 9325 5
= 259 9326
imp 9327 89
all 9328
imp 9329 89
imp 9330 89
imp 9324 9331
imp 9332 89
imp 9318 9333
imp 9303 9334
* 1 747
imp 756 9088
imp 6225 9337
all 9338
spec 9339 6 1672
spec 9335 9336 9340
= 9299 6
imp 9342 89
all 9343
imp 9344 89
imp 4828 9345
spec 175 6 1672
spec 9346 579 9347
mp 1222 9348 1672
mp 9298 9341 9349
* 363 572
s 9351
= 7 9352
imp 9353 89
all 9354
imp 9355 89
* 1 9352
+ 9357 5
= 579 9358
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
imp 9356 9363
imp 9364 89
= 1309 9305
imp 9366 89
all 9367
imp 9368 89
+ 9310 1307
= 579 9370
imp 9371 89
all 9372
imp 9373 89
imp 9374 89
imp 9369 9375
imp 9376 89
imp 9365 9377
imp 3894 9378
* 263 579
s 9380
= 4045 9381
imp 9382 89
all 9383
imp 9384 89
* 1 9381
+ 9386 2032
= 747 9387
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
imp 9385 9392
imp 9393 89
imp 756 9394
imp 2123 9395
all 9396
spec 9397 5 1672
spec 9379 1 9398
mp 1222 9399 1672
all 9339
imp 6276 790
all 9402
all 9403
= 722 1935
imp 9405 89
all 9406
imp 9407 89
imp 681 9365
imp 9408 9409
imp 9404 9410
= 169 2275
imp 9412 89
all 9413
imp 9414 89
* 168 780
s 9416
= 7 9417
imp 9418 89
all 9419
imp 9420 89
* 1 9417
+ 9422 5
= 1306 9423
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
imp 9421 9428
imp 9429 89
imp 9430 756
imp 9415 9431
all 9432
all 9433
imp 9088 756
imp 6225 9435
imp 9434 9436
all 9437
* 168 1306
s 9439
= 7 9440
imp 9441 89
all 9442
imp 9443 89
* 1 9440
+ 9445 5
= 1861 9446
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
imp 9444 9451
imp 9452 89
imp 9453 789
imp 571 9454
all 9455
all 9456
imp 588 789
imp 797 9458
imp 9457 9459
all 9460
all 9461
* 168 1861
s 9463
= 7 9464
imp 9465 89
all 9466
imp 9467 89
* 1 9464
+ 9469 5
= 2054 9470
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
imp 9468 9475
imp 9476 89
= 1306 581
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
imp 578 9482
imp 9483 89
imp 9477 9484
imp 571 9485
all 9486
all 9487
= 747 700
imp 9489 89
all 9490
imp 9491 89
imp 9492 89
imp 698 9493
imp 9494 89
imp 9495 9430
imp 797 9496
imp 9488 9497
all 9498
all 9499
all 9500
* 168 2054
s 9502
= 7 9503
imp 9504 89
all 9505
imp 9506 89
* 1 9503
+ 9508 5
= 1685 9509
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
imp 9507 9514
imp 9515 89
imp 9516 588
imp 571 9517
all 9518
all 9519
imp 804 9453
imp 797 9521
imp 9520 9522
all 9523
all 9524
all 9525
all 9526
= 1718 782
imp 9528 89
all 9529
imp 9530 89
imp 9531 89
imp 779 9532
imp 9533 89
imp 9534 588
imp 571 9535
all 9536
all 9537
= 2054 581
imp 9539 89
all 9540
imp 9541 89
imp 9542 89
imp 578 9543
imp 9544 89
imp 804 9545
imp 797 9546
imp 9538 9547
all 9548
all 9549
all 9550
all 9551
all 9552
spec 813 259 1672
spec 9553 127 9554
spec 9527 112 9555
spec 9501 17 9556
spec 9462 1998 9557
spec 9438 5 9558
spec 9411 1 9559
mp 9401 9560 1672
mp 6134 9561 1672
mp 258 9562 1672
mp 9088 9400 9563
mp 9293 9350 9564
intro 9565
= 25 747
imp 9567 89
all 9568
imp 9569 89
imp 1477 4828
imp 121 9571
spec 210 5 1672
spec 9572 579 9573
= 722 6
imp 9575 89
all 9576
imp 9577 89
imp 9578 121
spec 332 5 1672
spec 9579 579 9580
mp 6134 9581 1672
mp 9570 9574 9582
mp 9278 9583 1672
mp 1222 9566 9584
mp 1156 1672 9585
intro 9586
* 17 1306
s 9588
+ 9589 1
s 6
* 9591 127
s 9592
= 9590 9593
imp 9594 89
all 9595
imp 9596 89
* 1 9593
+ 9598 9588
= 259 9599
imp 9600 89
all 9601
imp 9602 89
imp 9603 89
imp 9597 9604
imp 9605 89
subst 1436 5 579 1672 3445
* 6280 127
s 9608
= 1309 9609
imp 9610 89
all 9611
imp 9612 89
* 1 9609
+ 9614 1307
= 259 9615
imp 9616 89
all 9617
imp 9618 89
imp 9619 89
imp 9613 9620
imp 9621 89
* 2144 112
s 9623
= 7 9624
imp 9625 89
all 9626
imp 9627 89
* 1 9624
+ 9629 5
= 127 9630
imp 9631 89
all 9632
imp 9633 89
imp 9634 89
imp 9628 9635
imp 9636 89
= 2836 9624
imp 9638 89
all 9639
imp 9640 89
+ 9629 579
= 127 9642
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
imp 9641 9647
imp 9648 89
* 1935 127
s 9650
= 2498 9651
imp 9652 89
all 9653
imp 9654 89
* 1 9651
+ 9656 747
= 259 9657
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
imp 9655 9662
imp 9663 89
= 7 9651
imp 9665 89
all 9666
imp 9667 89
+ 9656 5
= 259 9669
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
imp 9668 9674
imp 9675 89
imp 9676 5699
imp 9664 9677
* 2030 259
s 9679
= 169 9680
imp 9681 89
all 9682
imp 9683 89
* 1 9680
+ 9685 17
= 572 9686
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
imp 9684 9691
imp 9692 89
= 7 9680
imp 9694 89
all 9695
imp 9696 89
+ 9685 5
= 572 9698
imp 9699 89
all 9700
imp 9701 89
imp 9702 89
imp 9697 9703
imp 9704 89
imp 9705 104
imp 9693 9706
all 9707
= 169 9352
imp 9709 89
all 9710
imp 9711 89
+ 9357 17
= 579 9713
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
imp 9712 9718
imp 9719 89
imp 9365 104
imp 9720 9721
all 9722
all 9723
= 747 522
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
imp 520 9729
imp 9730 89
= 747 674
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
imp 673 9736
imp 9737 89
imp 9738 104
imp 9731 9739
all 9740
all 9741
all 9742
spec 687 112 1672
spec 9743 17 9744
spec 9724 579 9745
spec 9708 572 9746
spec 9678 1 9747
* 2144 259
s 9749
= 2836 9750
imp 9751 89
all 9752
imp 9753 89
* 1 9750
+ 9755 579
= 572 9756
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
imp 9754 9761
imp 9762 89
= 2498 2144
imp 9764 89
all 9765
imp 9766 89
= 1936 1935
imp 9768 89
all 9769
imp 9770 89
* 1935 572
s 9772
= 7 9773
imp 9774 89
all 9775
imp 9776 89
* 1 9773
+ 9778 5
= 579 9779
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
imp 9777 9784
imp 9785 89
imp 9786 9676
imp 9771 9787
spec 9339 579 1672
spec 9788 572 9789
spec 92 1998 1672
mp 9767 9790 9791
mp 9763 9792 1672
mp 9649 9748 9793
= 169 485
imp 9795 89
all 9796
imp 9797 89
* 1 485
+ 9799 17
= 259 9800
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
imp 9798 9805
imp 9806 89
subst 9807 5 579 1672 1672
mp 9637 9794 9808
subst 9622 572 1 9809 1672
subst 9606 579 5 9607 9810
mp 1156 1672 9811
intro 9812
mp 9278 9587 9813
intro 9814
dne 9815
intro 9816
intro 9817
gen 9818
gen 9819
mp 7838 1672 9820
mp 9063 9821 1672
intro 9822
mp 9066 9276 9823
intro 9824
mp 9069 9233 9825
intro 9826
mp 9231 9232 9827
intro 9828
intro 9829
mp 9092 1672 1672
intro 9831
intro 9832
mp 9094 1672 9833
intro 9834
dne 9835
mp 9092 9830 9836
intro 9837
mp 9063 1672 1672
intro 9839
intro 9840
mp 9094 1672 9841
intro 9842
dne 9843
mp 9063 9838 9844
intro 9845
mp 9095 9846 1672
mp 9197 1672 9847
intro 9848
gen 9849
mp 9097 1672 9850
intro 9851
dne 9852
mp 9167 1672 9853
intro 9854
gen 9855
mp 9100 9140 9856
intro 9857
dne 9858
intro 9859
mp 736 1672 1672
intro 9861
intro 9862
mp 835 1672 9863
intro 9864
dne 9865
mp 736 9860 9866
intro 9867
mp 833 1672 1672
intro 9869
intro 9870
mp 835 1672 9871
intro 9872
dne 9873
mp 833 9868 9874
intro 9875
mp 836 1672 1672
intro 9877
intro 9878
mp 838 1672 9879
intro 9880
dne 9881
mp 836 9876 9882
intro 9883
mp 838 1672 8536
intro 9885
dne 9886
mp 239 9884 9887
intro 9888
mp 839 9889 1672
mp 9075 1672 9890
intro 9891
gen 9892
mp 841 1672 9893
intro 9894
dne 9895
mp 9048 1672 9896
intro 9897
gen 9898
mp 844 1672 9899
intro 9900
dne 9901
intro 9902
gen 9903
gen 9904
gen 9905
mp 888 9021 9906
intro 9907
* 363 579
s 9909
= 7 9910
imp 9911 89
all 9912
imp 9913 89
* 1 9910
+ 9915 5
= 747 9916
imp 9917 89
all 9918
imp 9919 89
imp 9920 89
imp 9914 9921
imp 9922 89
imp 9923 89
all 9924
imp 789 89
all 9926
imp 9927 89
= 1306 251
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
imp 249 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
all 9938
spec 400 572 1672
spec 9939 259 9940
spec 9928 5 9941
= 169 9910
imp 9943 89
all 9944
imp 9945 89
+ 9915 17
= 747 9947
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
imp 9946 9952
imp 9953 89
* 618 747
s 9955
= 7 9956
imp 9957 89
all 9958
imp 9959 89
* 1 9956
+ 9961 5
= 780 9962
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
imp 9960 9967
imp 9968 89
* 618 572
s 9970
= 169 9971
imp 9972 89
all 9973
imp 9974 89
* 1 9971
+ 9976 17
= 579 9977
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
imp 9975 9982
imp 9983 89
= 7 9971
imp 9985 89
all 9986
imp 9987 89
+ 9976 5
= 579 9989
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
imp 9988 9994
imp 9995 89
imp 9996 104
imp 9984 9997
* 620 579
s 9999
= 169 10000
imp 10001 89
all 10002
imp 10003 89
* 1 10000
+ 10005 17
= 747 10006
imp 10007 89
all 10008
imp 10009 89
imp 10010 89
imp 10004 10011
imp 10012 89
= 7 10000
imp 10014 89
all 10015
imp 10016 89
+ 10005 5
= 747 10018
imp 10019 89
all 10020
imp 10021 89
imp 10022 89
imp 10017 10023
imp 10024 89
imp 10025 104
imp 10013 10026
all 10027
* 363 747
s 10029
= 169 10030
imp 10031 89
all 10032
imp 10033 89
* 1 10030
+ 10035 17
= 780 10036
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
imp 10034 10041
imp 10042 89
= 7 10030
imp 10044 89
all 10045
imp 10046 89
+ 10035 5
= 780 10048
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
imp 10047 10053
imp 10054 89
imp 10055 104
imp 10043 10056
all 10057
all 10058
= 1306 522
imp 10060 89
all 10061
imp 10062 89
imp 10063 89
imp 520 10064
imp 10065 89
= 1306 674
imp 10067 89
all 10068
imp 10069 89
imp 10070 89
imp 673 10071
imp 10072 89
imp 10073 104
imp 10066 10074
all 10075
all 10076
all 10077
spec 687 259 1672
spec 10078 127 10079
spec 10059 17 10080
spec 10028 1 10081
spec 9998 5 10082
= 722 127
imp 10084 89
all 10085
imp 10086 89
= 619 259
imp 10088 89
all 10089
imp 10090 89
imp 9969 9996
imp 10091 10092
imp 740 9431
all 10094
spec 10095 17 1672
spec 10093 1 10096
mp 10087 10097 1672
mp 9923 10098 1672
mp 8249 10083 10099
mp 8424 10100 1672
subst 9969 1 5 10101 1672
mp 9954 1672 10102
intro 10103
gen 10104
mp 9925 9942 10105
intro 10106
dne 10107
intro 10108
intro 10109
intro 10110
gen 10111
gen 10112
gen 10113
gen 10114
gen 10115
gen 10116
gen 10117
mp 814 9908 10118
intro 10119
imp 428 348
imp 309 10121
all 10122
+ 259 17
+ 10124 1
= 10125 5
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
imp 10123 10130
imp 10131 89
imp 10132 89
imp 309 10133
imp 10134 89
imp 10135 89
all 10136
+ 2223 1
= 10138 5
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
imp 351 10143
imp 10144 89
imp 10145 89
imp 309 10146
imp 10147 89
imp 10148 89
all 10149
imp 10150 89
spec 361 113 1672
spec 10151 5 10152
imp 789 258
imp 1069 10154
all 10155
all 10156
imp 10157 89
imp 1123 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
all 10164
imp 10165 89
imp 756 707
imp 740 10167
all 10168
all 10169
imp 10170 89
all 10171
imp 1353 348
imp 309 10173
all 10174
imp 789 707
imp 1069 10176
all 10177
all 10178
imp 10179 89
all 10180
imp 10181 89
imp 4264 10182
imp 10175 10183
imp 309 10184
= 1764 5
imp 10186 89
all 10187
imp 10188 89
imp 9430 707
imp 571 10190
all 10191
all 10192
imp 10193 89
all 10194
imp 10195 89
imp 10189 10196
imp 351 10197
imp 309 10198
all 10199
= 1861 581
imp 10201 89
all 10202
imp 10203 89
imp 10204 89
imp 578 10205
imp 10206 89
imp 10207 707
imp 571 10208
all 10209
all 10210
imp 10211 89
all 10212
imp 10213 89
imp 8295 10214
imp 351 10215
imp 309 10216
all 10217
all 10218
spec 720 127 1672
spec 10219 112 10220
spec 10200 17 10221
spec 10185 1 10222
mp 309 10223 1672
mp 10123 10224 1672
= 1297 10124
imp 10226 89
all 10227
imp 10228 89
= 1833 2223
imp 10230 89
all 10231
imp 10232 89
imp 10142 4264
imp 10233 10234
= 1764 17
imp 10236 89
all 10237
imp 10238 89
imp 108 10189
imp 10239 10240
all 10241
spec 125 127 1672
spec 10242 4983 10243
spec 10235 1 10244
= 4983 4983
spec 10227 5 1672
refl 4983
law 10248
mp 10246 10247 10249
intro 10250
mp 10229 10245 10251
mp 10129 10252 1672
mp 8713 10225 10253
imp 9430 258
imp 1222 10255
all 10256
all 10257
imp 10258 89
imp 4478 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
* 620 112
s 10268
= 619 10269
imp 10270 89
all 10271
imp 10272 89
* 1 10269
+ 10274 127
= 5 10275
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
imp 10273 10280
imp 10281 89
= 127 9081
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
imp 9079 10287
imp 10288 89
= 112 9081
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
imp 9079 10294
imp 10295 89
imp 10289 10296
imp 1069 10297
all 10298
all 10299
imp 10300 89
imp 10282 10301
imp 10302 89
imp 10303 89
all 10304
imp 1353 476
imp 309 10306
all 10307
imp 2680 557
imp 309 10309
all 10310
* 846 127
s 10312
= 169 10313
imp 10314 89
all 10315
imp 10316 89
* 1 10313
+ 10318 17
= 5 10319
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
imp 10317 10324
imp 10325 89
= 259 581
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
imp 578 10331
imp 10332 89
imp 10333 595
imp 1222 10334
all 10335
all 10336
imp 10337 89
imp 10326 10338
imp 10339 89
imp 10340 89
all 10341
imp 10342 89
imp 344 10343
imp 10311 10344
imp 553 10345
imp 344 432
imp 309 10347
all 10348
= 5 8417
imp 10350 89
all 10351
imp 10352 89
imp 10353 89
imp 8416 10354
imp 10355 89
= 572 749
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
imp 746 10361
imp 10362 89
= 112 749
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
imp 746 10368
imp 10369 89
imp 10363 10370
imp 571 10371
all 10372
all 10373
imp 10374 89
imp 10356 10375
imp 10376 89
imp 10377 89
all 10378
imp 10379 89
imp 428 10380
imp 10349 10381
imp 424 10382
all 10383
spec 611 1 1672
spec 610 5 10385
spec 10384 112 10386
spec 10346 17 10387
mp 305 10388 1672
mp 10308 10389 1672
= 10138 17
imp 10391 89
all 10392
imp 10393 89
= 113 2223
imp 10395 89
all 10396
imp 10397 89
= 128 1758
imp 10399 89
all 10400
imp 10401 89
= 1759 5
imp 10403 89
all 10404
imp 10405 89
imp 10406 692
imp 10402 10407
spec 8716 10124 8717
spec 10408 5 10409
+ 17 259
= 10411 10124
spec 10396 259 1672
spec 5023 259 5024
mp 10412 10413 10414
intro 10415
mp 10398 10410 10416
mp 10394 10417 1672
mp 117 10390 10418
= 2795 2000
imp 10420 89
all 10421
imp 10422 89
+ 2005 572
= 17 10424
imp 10425 89
all 10426
imp 10427 89
imp 10428 89
imp 10423 10429
imp 10430 89
imp 9453 258
imp 1977 10432
all 10433
all 10434
imp 10435 89
imp 10431 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
spec 10442 1 1672
imp 789 10296
imp 1069 10446
all 10447
all 10448
imp 10449 89
imp 10282 10450
imp 10451 89
spec 10262 17 1672
mp 10282 1672 1672
= 259 9358
imp 10455 89
all 10456
imp 10457 89
imp 10458 89
imp 9356 10459
imp 10460 89
= 127 9358
imp 10462 89
all 10463
imp 10464 89
imp 10465 89
imp 9356 10466
imp 10467 89
imp 10461 10468
imp 3874 10469
= 259 749
imp 10471 89
all 10472
imp 10473 89
imp 10474 89
imp 746 10475
imp 10476 89
imp 10363 10477
imp 1977 10478
all 10479
spec 10480 5 1672
spec 10470 1 10481
mp 1069 10482 1672
* 363 780
s 10484
= 7 10485
imp 10486 89
all 10487
imp 10488 89
* 1 10485
+ 10490 5
= 1306 10491
imp 10492 89
all 10493
imp 10494 89
imp 10495 89
imp 10489 10496
imp 10497 89
imp 10498 10461
imp 3874 10499
imp 9453 10363
imp 1977 10501
all 10502
spec 10503 5 1672
spec 10500 1 10504
mp 1069 10505 1672
mp 789 10506 1672
mp 10289 10483 10507
intro 10508
intro 10509
gen 10510
gen 10511
mp 10449 10454 10512
intro 10513
mp 10452 10453 10514
intro 10515
mp 10264 10445 10516
intro 10517
intro 10518
mp 10300 1672 1672
intro 10520
intro 10521
mp 10302 1672 10522
intro 10523
dne 10524
mp 10300 10519 10525
intro 10526
intro 10454
intro 10528
mp 10302 1672 10529
intro 10530
dne 10531
mp 10282 10527 10532
intro 10533
mp 10303 10534 1672
mp 10444 1672 10535
intro 10536
gen 10537
mp 10305 10419 10538
intro 10539
dne 10540
mp 10267 1672 10541
intro 10542
gen 10543
mp 10172 10254 10544
intro 10545
dne 10546
intro 10547
mp 10129 1672 1672
intro 10549
intro 10550
mp 10131 1672 10551
intro 10552
dne 10553
mp 10129 10548 10554
intro 10555
mp 10123 1672 1672
intro 10557
intro 10558
mp 10131 1672 10559
intro 10560
dne 10561
mp 10123 10556 10562
intro 10563
mp 10132 1672 1672
intro 10565
intro 10566
mp 10134 1672 10567
intro 10568
dne 10569
mp 10132 10564 10570
intro 10571
mp 309 1672 1672
intro 10573
intro 10574
mp 10134 1672 10575
intro 10576
dne 10577
mp 309 10572 10578
intro 10579
mp 10135 10580 1672
mp 10166 1672 10581
intro 10582
gen 10583
mp 10137 10153 10584
intro 10585
dne 10586
gen 10587
gen 10588
gen 10589
gen 10590
mp 773 10120 10591
intro 10592
imp 756 10296
imp 4982 10594
all 10595
all 10596
imp 10597 89
all 10598
imp 10599 89
imp 344 10600
all 10601
= 25 17
imp 10603 89
all 10604
imp 10605 89
spec 10601 5 1672
spec 92 5 1672
mp 10606 10607 10608
intro 10609
= 169 618
imp 10611 89
all 10612
imp 10613 89
imp 10614 10594
all 10615
all 10616
imp 10617 89
all 10618
imp 10619 89
imp 483 10620
imp 10601 10621
all 10622
= 2 17
imp 10624 89
all 10625
imp 10626 89
imp 243 708
all 10628
all 10629
imp 10630 89
all 10631
imp 10632 89
imp 10627 10633
ind 10601
= 0 251
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
imp 249 10640
imp 10641 89
imp 9088 10642
imp 243 10643
all 10644
all 10645
spec 10631 0 1672
= 169 17
imp 10648 89
all 10649
imp 10650 89
spec 181 5 1672
= 722 0
imp 10653 89
all 10654
imp 10655 89
imp 97 4828
imp 10656 10657
spec 8304 0 8305
spec 10658 5 10659
mp 243 10660 1672
spec 97 5 1672
mp 10627 10661 10662
mp 10651 10652 10663
intro 10664
dne 10665
intro 10666
intro 10667
gen 10668
gen 10669
mp 10646 10647 10670
intro 10671
intro 10672
mp 10634 10635 10673
mp 344 1672 1672
= 169 620
imp 10676 89
all 10677
imp 10678 89
imp 789 595
imp 10679 10680
all 10681
all 10682
imp 10683 89
all 10684
imp 10685 89
imp 9365 89
all 10687
imp 756 89
all 10689
imp 10690 89
= 780 251
imp 10692 89
all 10693
imp 10694 89
imp 10695 89
imp 249 10696
imp 10697 89
imp 10698 89
all 10699
imp 10700 89
all 10701
spec 400 259 1672
spec 10702 127 10703
spec 10691 5 10704
imp 9430 10370
imp 850 10706
all 10707
all 10708
imp 10709 89
all 10710
imp 10711 89
* 618 259
s 10713
= 169 10714
imp 10715 89
all 10716
imp 10717 89
* 1 10714
+ 10719 17
= 5 10720
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
imp 10718 10725
imp 10726 89
imp 10477 10370
imp 740 10728
all 10729
all 10730
imp 10731 89
imp 10727 10732
imp 10733 89
imp 10734 89
all 10735
= 59 572
imp 10737 89
all 10738
imp 10739 89
imp 1353 10740
imp 309 10741
all 10742
* 620 572
s 10744
= 169 10745
imp 10746 89
all 10747
imp 10748 89
* 1 10745
+ 10750 17
= 5 10751
imp 10752 89
all 10753
imp 10754 89
imp 10755 89
imp 10749 10756
imp 10757 89
= 572 782
imp 10759 89
all 10760
imp 10761 89
imp 10762 89
imp 779 10763
imp 10764 89
= 112 782
imp 10766 89
all 10767
imp 10768 89
imp 10769 89
imp 779 10770
imp 10771 89
imp 10765 10772
imp 1069 10773
all 10774
all 10775
imp 10776 89
imp 10758 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 1353 10782
imp 10743 10783
imp 1283 10784
= 59 579
imp 10786 89
all 10787
imp 10788 89
imp 344 10789
imp 309 10790
all 10791
= 5 9947
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
imp 9946 10797
imp 10798 89
= 579 9423
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
imp 9421 10804
imp 10805 89
= 112 9423
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 9421 10811
imp 10812 89
imp 10806 10813
imp 571 10814
all 10815
all 10816
imp 10817 89
imp 10799 10818
imp 10819 89
imp 10820 89
all 10821
imp 10822 89
imp 2680 10823
imp 10792 10824
imp 2637 10825
all 10826
= 747 581
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
imp 578 10832
imp 10833 89
imp 10834 595
imp 571 10835
all 10836
all 10837
imp 10838 89
imp 567 10839
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
imp 344 10844
imp 560 10845
imp 553 10846
all 10847
all 10848
spec 611 5 1672
spec 10849 112 10850
spec 10827 17 10851
spec 10785 1 10852
mp 424 10853 1672
imp 2835 10740
imp 309 10855
spec 10856 1 1672
mp 309 10857 1672
= 128 572
imp 10859 89
all 10860
imp 10861 89
imp 8713 108
imp 2217 10863
spec 125 1 1672
spec 124 112 10865
spec 10864 259 10866
mp 428 10867 1672
mp 10862 10868 1672
mp 2680 10858 10869
intro 10870
intro 10871
gen 10872
mp 435 10854 10873
= 1764 127
imp 10875 89
all 10876
imp 10877 89
imp 8295 108
imp 9570 10879
spec 124 572 10865
spec 10880 112 10881
* 618 579
s 10883
= 7 10884
imp 10885 89
all 10886
imp 10887 89
* 1 10884
+ 10889 5
= 747 10890
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
imp 10888 10895
imp 10896 89
imp 10897 2897
imp 789 1934
all 10899
imp 9935 2029
all 10901
all 10902
spec 616 572 1672
spec 10903 259 10904
spec 10900 17 10905
spec 10898 1 10906
mp 9365 10907 1672
mp 2835 10882 10908
mp 10878 10909 1672
mp 428 10874 10910
imp 9453 10772
imp 6604 10912
all 10913
all 10914
imp 10915 89
all 10916
imp 10917 89
spec 10916 1 1672
= 5 259
imp 10920 89
= 722 579
imp 10922 89
all 10923
imp 10924 89
= 572 10048
imp 10926 89
all 10927
imp 10928 89
imp 10929 89
imp 10047 10930
imp 10931 89
= 127 10048
imp 10933 89
all 10934
imp 10935 89
imp 10936 89
imp 10047 10937
imp 10938 89
imp 10932 10939
imp 10925 10940
= 259 9423
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
imp 9421 10946
imp 10947 89
imp 10806 10948
imp 1222 10949
all 10950
spec 10951 5 1672
spec 10941 1 10952
mp 740 10953 1672
* 363 1306
s 10955
= 7 10956
imp 10957 89
all 10958
imp 10959 89
* 1 10956
+ 10961 5
= 1861 10962
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
imp 10960 10967
imp 10968 89
imp 10969 10932
imp 10925 10970
imp 9477 10806
imp 1222 10972
all 10973
spec 10974 5 1672
spec 10971 1 10975
mp 740 10976 1672
mp 9430 10977 1672
mp 10477 10954 10978
intro 10979
spec 9572 259 9573
spec 9579 259 9580
mp 850 10982 1672
mp 2922 10981 10983
mp 10921 10984 1672
mp 740 10980 10985
mp 10370 1672 10986
intro 10987
* 6 747
s 10989
= 169 10990
imp 10991 89
all 10992
imp 10993 89
* 1 10990
+ 10995 17
= 127 10996
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
imp 10994 11001
imp 11002 89
subst 1436 5 259 1672 3445
* 846 780
s 11005
= 7 11006
imp 11007 89
all 11008
imp 11009 89
* 1 11006
+ 11011 5
= 1306 11012
imp 11013 89
all 11014
imp 11015 89
imp 11016 89
imp 11010 11017
imp 11018 89
* 1998 747
s 11020
= 7 11021
imp 11022 89
all 11023
imp 11024 89
* 1 11021
+ 11026 5
= 127 11027
imp 11028 89
all 11029
imp 11030 89
imp 11031 89
imp 11025 11032
imp 11033 89
= 619 11006
imp 11035 89
all 11036
imp 11037 89
+ 11011 127
= 1306 11039
imp 11040 89
all 11041
imp 11042 89
imp 11043 89
imp 11038 11044
imp 11045 89
* 1998 1306
s 11047
= 1354 11048
imp 11049 89
all 11050
imp 11051 89
* 1 11048
+ 11053 259
= 1861 11054
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
imp 11052 11059
imp 11060 89
= 7 11048
imp 11062 89
all 11063
imp 11064 89
+ 11053 5
= 1861 11066
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
imp 11065 11071
imp 11072 89
imp 11073 4901
imp 11061 11074
* 2144 1861
s 11076
= 169 11077
imp 11078 89
all 11079
imp 11080 89
* 1 11077
+ 11082 17
= 2054 11083
imp 11084 89
all 11085
imp 11086 89
imp 11087 89
imp 11081 11088
imp 11089 89
= 7 11077
imp 11091 89
all 11092
imp 11093 89
+ 11082 5
= 2054 11095
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
imp 11094 11100
imp 11101 89
imp 11102 104
imp 11090 11103
all 11104
* 363 2054
s 11106
= 169 11107
imp 11108 89
all 11109
imp 11110 89
* 1 11107
+ 11112 17
= 1685 11113
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
imp 11111 11118
imp 11119 89
= 7 11107
imp 11121 89
all 11122
imp 11123 89
+ 11112 5
= 1685 11125
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
imp 11124 11130
imp 11131 89
imp 11132 104
imp 11120 11133
all 11134
all 11135
= 1718 522
imp 11137 89
all 11138
imp 11139 89
imp 11140 89
imp 520 11141
imp 11142 89
= 1718 674
imp 11144 89
all 11145
imp 11146 89
imp 11147 89
imp 673 11148
imp 11149 89
imp 11150 104
imp 11143 11151
all 11152
all 11153
all 11154
spec 687 780 1672
spec 11155 747 11156
spec 11136 259 11157
spec 11105 112 11158
spec 11075 1 11159
mp 11046 11160 1672
mp 11019 11161 1672
subst 11034 112 1 11162 1672
intro 11163
* 6 1306
s 11165
= 169 11166
imp 11167 89
all 11168
imp 11169 89
* 1 11166
+ 11171 17
= 1861 11172
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
imp 11170 11177
imp 11178 89
refl 259
law 11180
subst 5322 259 5 11004 11181
subst 11179 5 259 11182 1672
mp 11019 11164 11183
subst 11003 259 5 11004 11184
mp 10370 1672 11185
intro 11186
mp 10921 10988 11187
intro 11188
dne 11189
intro 11190
intro 11191
gen 11192
gen 11193
mp 10709 10919 11194
intro 11195
intro 11196
mp 10731 1672 1672
intro 11198
intro 11199
mp 10733 1672 11200
intro 11201
dne 11202
mp 10731 11197 11203
intro 11204
mp 10727 1672 1672
intro 11206
intro 11207
mp 10733 1672 11208
intro 11209
dne 11210
mp 10727 11205 11211
intro 11212
mp 10734 11213 1672
mp 10918 1672 11214
intro 11215
gen 11216
mp 10736 10911 11217
intro 11218
dne 11219
mp 10712 1672 11220
intro 11221
gen 11222
mp 10688 10705 11223
intro 11224
dne 11225
mp 10686 1672 11226
intro 11227
gen 11228
mp 10599 10675 11229
intro 11230
dne 11231
intro 11232
= 25 168
imp 11234 89
all 11235
imp 11236 89
imp 186 108
imp 11237 11238
spec 124 193 10865
spec 11239 17 11240
spec 102 1 1672
mp 102 11241 11242
mp 483 11243 1672
mp 344 11233 11244
intro 11245
intro 11246
gen 11247
mp 10623 10674 11248
mp 10602 10610 11249
intro 11250
intro 11251
intro 11252
gen 11253
gen 11254
gen 11255
gen 11256
mp 721 10593 11257
intro 11258
+ 530 5
= 11260 259
imp 11261 89
all 11262
imp 11263 89
imp 11264 89
imp 673 11265
imp 11266 89
+ 530 17
= 11268 259
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
imp 520 11273
imp 11274 89
= 722 10714
imp 11276 89
all 11277
imp 11278 89
* 10714 1
+ 11280 112
= 11281 572
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
imp 11279 11286
imp 11287 89
= 7 10714
imp 11289 89
all 11290
imp 11291 89
+ 11280 5
= 11293 572
imp 11294 89
all 11295
imp 11296 89
imp 11297 89
imp 11292 11298
imp 11299 89
imp 11300 1476
imp 11288 11301
* 10745 1
+ 11303 17
= 11304 579
imp 11305 89
all 11306
imp 11307 89
imp 11308 89
imp 10749 11309
imp 11310 89
= 7 10745
imp 11312 89
all 11313
imp 11314 89
+ 11303 5
= 11316 579
imp 11317 89
all 11318
imp 11319 89
imp 11320 89
imp 11315 11321
imp 11322 89
imp 11323 104
imp 11311 11324
all 11325
= 644 747
imp 11327 89
all 11328
imp 11329 89
imp 11330 89
imp 643 11331
imp 11332 89
= 369 747
imp 11334 89
all 11335
imp 11336 89
imp 11337 89
imp 367 11338
imp 11339 89
imp 11340 104
imp 11333 11341
all 11342
all 11343
spec 663 127 1672
spec 11344 244 11345
spec 11326 5 11346
spec 11302 1 11347
+ 10719 5
= 572 11349
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
imp 11292 11354
imp 11355 89
imp 11356 11300
* 574 1
+ 11358 5
= 11359 579
imp 11360 89
all 11361
imp 11362 89
imp 11363 89
imp 578 11364
imp 11365 89
imp 588 11366
all 11367
= 747 251
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
imp 249 11373
imp 11374 89
= 383 747
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
imp 249 11380
imp 11381 89
imp 11375 11382
all 11383
all 11384
spec 668 127 1672
spec 11385 112 11386
spec 11368 17 11387
spec 11357 5 11388
mp 529 11389 1672
mp 11275 11348 11390
spec 11357 1 11388
mp 681 11392 1672
mp 11267 11391 11393
intro 11394
intro 11395
gen 11396
gen 11397
gen 11398
gen 11399
gen 11400
mp 688 11259 11401
intro 11402
mp 249 1672 1672
intro 11404
intro 11405
mp 257 1672 11406
intro 11407
dne 11408
mp 249 1672 11409
mp 255 1672 1672
intro 11411
intro 11412
mp 257 1672 11413
intro 11414
dne 11415
spec 11270 1 1672
* 488 5
+ 11418 17
= 11419 1
subst 5294 127 251 1672 5702
= 11419 42
= 530 521
spec 66 245 1672
spec 11423 1 11424
refl 383
law 11426
subst 11422 382 250 11425 11427
subst 11420 251 127 11421 11428
mp 384 11417 11429
intro 11430
mp 11272 1672 11431
intro 11432
gen 11433
mp 254 11416 11434
intro 11435
dne 11436
mp 387 11410 11437
intro 11438
intro 11439
gen 11440
gen 11441
gen 11442
gen 11443
mp 669 11403 11444
intro 11445
imp 630 89
all 11447
+ 625 17
= 626 11449
= 5688 5022
imp 11451 3846
spec 5694 17 5695
spec 11452 625 11453
+ 8106 127
= 11455 1
= 572 1
* 620 1
+ 11458 112
+ 8106 112
= 11459 11460
imp 344 1476
imp 121 11462
spec 214 5 1672
spec 11463 1 11464
= 722 620
imp 11466 89
all 11467
imp 11468 89
= 619 846
imp 11470 89
all 11471
imp 11472 89
+ 1073 112
= 11474 572
+ 11458 127
= 11476 572
imp 11477 204
imp 11475 11478
imp 11473 11479
= 1354 1998
imp 11481 89
all 11482
imp 11483 89
+ 1226 127
= 11485 579
* 846 1
+ 11487 259
= 11488 579
imp 11489 204
imp 11486 11490
imp 11484 11491
all 11492
= 2795 2144
imp 11494 89
all 11495
imp 11496 89
+ 1999 259
= 11498 747
* 1998 1
+ 11500 17
= 11501 747
imp 11502 204
imp 11499 11503
imp 11497 11504
all 11505
all 11506
= 619 1935
imp 11508 89
all 11509
imp 11510 89
+ 2145 112
= 11512 780
* 2144 1
+ 11514 17
= 11515 780
imp 11516 204
imp 11513 11517
imp 11511 11518
all 11519
all 11520
all 11521
all 5623
spec 638 259 1672
spec 11523 127 11524
spec 11522 17 11525
spec 11507 112 11526
spec 11493 1 11527
spec 11480 5 11528
mp 11469 11529 1672
mp 630 11530 1672
mp 627 11531 1672
mp 108 11465 11532
= 1354 846
imp 11534 89
all 11535
imp 11536 89
= 11455 572
= 11459 572
imp 11539 344
imp 11538 11540
imp 11537 11541
= 2795 1998
imp 11543 89
all 11544
imp 11545 89
+ 1226 259
= 11547 579
+ 11487 127
= 11549 579
imp 11550 204
imp 11548 11551
imp 11546 11552
all 11553
= 2836 2144
imp 11555 89
all 11556
imp 11557 89
+ 1999 572
= 11559 747
imp 11560 11503
imp 11558 11561
all 11562
all 11563
spec 11522 112 11525
spec 11564 17 11565
spec 11554 5 11566
spec 11542 1 11567
mp 624 11568 1672
mp 627 11569 1672
mp 630 11570 1672
mp 204 11533 11571
subst 1436 5 1 11572 3445
subst 3329 1 5 11573 3331
refl 11449
law 11575
subst 11461 5 1 11574 11576
= 1 11474
refl 629
law 11579
subst 11578 629 259 1672 11580
subst 11457 629 11449 11577 11581
subst 11456 259 11449 11582 1672
mp 11450 11454 11583
mp 3825 1672 11584
intro 11585
gen 11586
mp 11448 1672 11587
intro 11588
dne 11589
mp 37 1672 11590
intro 11591
gen 11592
mp 647 1672 11593
intro 11594
dne 11595
intro 11596
mp 655 1672 1672
intro 11598
intro 11599
mp 657 1672 11600
intro 11601
dne 11602
mp 655 11597 11603
intro 11604
mp 367 1672 1672
intro 11606
intro 11607
mp 657 1672 11608
intro 11609
dne 11610
mp 367 11605 11611
intro 11612
mp 658 11613 1672
intro 11614
mp 648 1672 1672
intro 11616
intro 11617
mp 650 1672 11618
intro 11619
dne 11620
mp 648 11615 11621
intro 11622
intro 5970
intro 11624
mp 650 1672 11625
intro 11626
dne 11627
mp 643 11623 11628
intro 11629
mp 651 11630 1672
intro 11631
intro 11632
gen 11633
gen 11634
gen 11635
gen 11636
mp 664 11446 11637
intro 11638
s 11455
+ 11640 1
= 11641 11455
imp 11642 89
all 11643
imp 11644 89
spec 181 626 1672
+ 11474 1
= 11647 11455
imp 11648 89
all 11649
imp 11650 89
= 11641 11474
imp 11652 89
all 11653
imp 11654 89
+ 8462 259
s 11656
+ 11657 1
* 846 17
+ 11659 127
= 11658 11660
imp 11661 89
all 11662
imp 11663 89
+ 11660 1
= 11665 5
imp 11666 89
all 11667
imp 11668 89
= 11658 5
imp 11670 89
all 11671
imp 11672 89
imp 11669 11673
imp 11664 11674
* 1998 127
+ 11676 572
s 11677
+ 11678 1
= 11679 17
imp 11680 89
all 11681
imp 11682 89
= 11679 5
imp 11684 89
all 11685
imp 11686 89
imp 108 11687
imp 11683 11688
all 11689
s 626
spec 125 11691 1672
spec 11690 629 11692
spec 11675 626 11693
+ 8106 620
+ 11695 1
= 11696 11474
imp 11697 89
all 11698
imp 11699 89
= 11641 11695
imp 11701 89
all 11702
imp 11703 89
+ 8462 846
= 11658 11705
imp 11706 89
all 11707
imp 11708 89
+ 11705 1
= 11710 5
imp 11711 89
all 11712
imp 11713 89
imp 11714 11673
imp 11709 11715
+ 625 618
spec 11690 11717 11692
spec 11716 629 11718
+ 8106 618
+ 11720 1
= 11721 11695
imp 11722 89
all 11723
imp 11724 89
= 11641 11720
imp 11726 89
all 11727
imp 11728 89
+ 8462 620
= 11658 11730
imp 11731 89
all 11732
imp 11733 89
+ 11730 1
= 11735 5
imp 11736 89
all 11737
imp 11738 89
imp 11739 11673
imp 11734 11740
+ 625 363
spec 11690 11742 11692
spec 11741 11717 11743
= 11691 11742
= 11640 1
imp 11746 11673
spec 110 11691 1672
spec 11747 11742 11748
= 1 11720
addS 625 112
law 11751
refl 11742
law 11753
subst 11750 11742 11691 11752 11754
mp 11745 11749 11755
mp 11729 11744 11756
+ 8106 1
= 11758 8106
imp 11759 89
all 11760
imp 11761 89
+ 8462 1
= 11763 8462
imp 11764 89
all 11765
imp 11766 89
+ 8462 5
= 11735 11768
imp 11769 89
all 11770
imp 11771 89
imp 4764 11772
imp 11767 11773
+ 11676 1
= 11775 11676
imp 11776 89
all 11777
imp 11778 89
+ 11676 17
+ 11780 1
+ 11676 5
= 11781 11782
imp 11783 89
all 11784
imp 11785 89
imp 108 11786
imp 11779 11787
all 11788
+ 9749 1
= 11790 112
imp 11791 89
all 11792
imp 11793 89
+ 9749 17
+ 11795 1
= 11796 135
imp 11797 89
all 11798
imp 11799 89
imp 108 11800
imp 11794 11801
all 11802
all 11803
spec 144 625 1672
spec 11804 625 11805
spec 11789 363 11806
spec 11774 618 11807
spec 92 625 1672
mp 11762 11808 11809
mp 624 11810 1672
mp 11725 11757 11811
mp 11704 11719 11812
+ 1073 1
= 11814 11474
imp 11815 89
all 11816
imp 11817 89
= 11696 1073
imp 11819 89
all 11820
imp 11821 89
= 11710 11659
imp 11823 89
all 11824
imp 11825 89
+ 11659 1
= 11827 5
imp 11828 89
all 11829
imp 11830 89
imp 11831 11714
imp 11826 11832
+ 11676 1998
+ 11834 1
= 11835 17
imp 11836 89
all 11837
imp 11838 89
= 11835 5
imp 11840 89
all 11841
imp 11842 89
imp 108 11843
imp 11839 11844
all 11845
spec 125 11717 1672
spec 11846 628 11847
spec 11833 629 11848
* 620 168
+ 11850 1
= 11851 1073
imp 11852 89
all 11853
imp 11854 89
= 11696 11850
imp 11856 89
all 11857
imp 11858 89
* 846 363
= 11710 11860
imp 11861 89
all 11862
imp 11863 89
+ 11860 1
= 11865 5
imp 11866 89
all 11867
imp 11868 89
imp 11869 11714
imp 11864 11870
* 618 6
spec 11846 11872 11847
spec 11871 628 11873
= 11717 11872
= 11695 1
imp 11876 11714
spec 110 11717 1672
spec 11877 11872 11878
= 1 11850
mulS 618 5
law 11881
refl 11872
law 11883
subst 11880 11872 11717 11882 11884
mp 11875 11879 11885
mp 11859 11874 11886
= 11865 1226
imp 11888 89
all 11889
imp 11890 89
imp 4828 11891
imp 8461 11892
= 2836 1998
imp 11894 89
all 11895
imp 11896 89
* 1998 17
+ 11898 1
= 11899 1999
imp 11900 89
all 11901
imp 11902 89
imp 108 11903
imp 11897 11904
all 11905
= 2498 112
imp 11907 89
all 11908
imp 11909 89
* 2144 17
+ 11911 1
= 11912 148
imp 11913 89
all 11914
imp 11915 89
imp 108 11916
imp 11910 11917
all 11918
all 11919
spec 157 618 1672
spec 11920 618 11921
spec 11906 6 11922
spec 11893 1 11923
mp 8457 11924 8495
mp 186 11925 1672
mp 11855 11887 11926
mp 11822 11849 11927
= 629 629
spec 11816 17 1672
mp 11929 11930 11580
intro 11931
mp 11818 11928 11932
mp 11700 11813 11933
mp 11655 11694 11934
= 629 626
= 11474 1
imp 11937 11669
spec 110 629 1672
spec 11938 626 11939
= 1 11455
refl 626
law 11942
subst 11941 626 259 1672 11943
subst 11937 259 626 11944 1672
mp 11936 11940 11945
mp 11651 11935 11946
mp 11645 11646 11947
intro 11948
mp 186 11949 4841
intro 11950
dne 11951
intro 11952
intro 11953
intro 11954
gen 11955
gen 11956
gen 11957
gen 11958
gen 11959
gen 11960
mp 639 11639 11961
intro 11962
+ 5 250
= 11964 127
spec 2215 250 1672
* 5 488
+ 17 11967
= 11968 1
spec 5058 250 5059
subst 11969 251 127 11421 11970
mp 11965 11966 11971
intro 11972
mp 2217 1672 11973
intro 11974
gen 11975
mp 254 11416 11976
intro 11977
dne 11978
intro 11979
gen 11980
gen 11981
gen 11982
gen 11983
mp 617 11963 11984
intro 11985
s 5647
* 11987 1
* 10714 17
s 11989
= 11988 11990
imp 11991 89
all 11992
imp 11993 89
imp 1492 11994
all 11995
imp 11996 89
all 11997
imp 204 432
imp 309 11999
all 12000
* 6 572
s 12002
* 12003 1
* 9352 17
s 12005
= 12004 12006
imp 12007 89
all 12008
imp 12009 89
imp 483 12010
all 12011
imp 12012 89
all 12013
imp 12014 89
imp 12001 12015
imp 424 12016
spec 502 17 1672
spec 12017 5 12018
mp 553 12019 1672
mp 560 12020 1672
+ 10719 112
= 5 12022
imp 12023 89
all 12024
imp 12025 89
imp 12026 89
imp 11279 12027
imp 12028 89
imp 756 10370
imp 740 12030
all 12031
all 12032
imp 12033 89
imp 12029 12034
imp 12035 89
imp 12036 89
all 12037
imp 12038 89
s 11418
* 487 259
+ 12041 17
* 12040 12042
+ 259 12043
= 12044 522
imp 12045 89
all 12046
imp 12047 89
imp 12048 89
imp 520 12049
imp 12050 89
* 10745 112
s 12052
* 10744 579
+ 12054 127
* 12053 12055
+ 579 12056
= 12057 581
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
imp 578 12062
imp 12063 89
imp 588 12064
imp 571 12065
all 12066
all 12067
imp 12068 89
imp 12051 12069
imp 12070 89
s 382
* 244 127
+ 12073 5
* 12072 12074
+ 127 12075
spec 12037 12076 1672
= 25 487
imp 12078 89
all 12079
imp 12080 89
imp 121 9578
spec 175 5 1672
spec 12082 244 12083
= 128 487
imp 12085 89
all 12086
imp 12087 89
imp 8713 121
imp 3125 12089
spec 4445 112 4446
spec 12090 244 12091
mp 3107 12092 1672
+ 9254 1
= 12094 487
imp 12095 89
all 12096
imp 12097 89
= 128 9254
imp 12099 89
all 12100
imp 12101 89
* 51 259
= 1297 12103
imp 12104 89
all 12105
imp 12106 89
+ 12103 1
= 12108 5
imp 12109 89
all 12110
imp 12111 89
imp 12112 8713
imp 12107 12113
imp 108 4264
imp 3357 12115
all 12116
spec 125 112 1672
spec 12117 8589 12118
spec 12114 244 12119
= 112 8589
spec 8883 8589 8884
= 1 9254
spec 56 112 1672
refl 8589
law 12125
subst 12123 8589 112 12124 12126
mp 12121 12122 12127
mp 12102 12120 12128
= 12108 625
imp 12130 89
all 12131
imp 12132 89
imp 8713 12133
imp 5532 12134
= 296 620
imp 12136 89
all 12137
imp 12138 89
+ 8192 1
= 12140 1073
imp 12141 89
all 12142
imp 12143 89
imp 108 12144
imp 12139 12145
all 12146
= 12140 148
imp 12148 89
all 12149
imp 12150 89
imp 108 12151
imp 553 12152
all 12153
all 12154
spec 157 51 1672
spec 12155 168 12156
spec 12147 112 12157
spec 12135 112 12158
spec 300 17 1672
mp 5528 12159 12160
mp 2792 12161 3062
mp 12098 12129 12162
mp 12088 12093 12163
mp 12081 12084 12164
mp 520 1672 12165
* 1 12074
+ 12167 127
* 12168 245
+ 12169 5
= 12076 12170
spec 12046 12168 1672
s 530
* 12173 12042
+ 259 12174
* 1 12042
+ 12176 259
* 12177 488
+ 12178 17
= 12175 12179
s 11280
* 10713 572
+ 12182 5
* 12181 12183
+ 572 12184
* 1 12183
+ 12186 572
* 12187 10714
+ 12188 5
= 12185 12189
all 12190
s 11303
* 10744 17
+ 12193 5
* 12192 12194
+ 17 12195
* 1 12194
+ 12197 17
* 12198 10745
+ 12199 5
= 12196 12200
all 12201
all 12202
spec 515 244 1672
spec 12203 127 12204
spec 12191 5 12205
spec 12180 1 12206
mp 12171 12172 12207
intro 12208
mp 12048 12166 12209
intro 12210
mp 12051 1672 12211
= 11358 12056
imp 12213 89
all 12214
imp 12215 89
* 9910 1
= 12217 5
imp 12218 89
all 12219
imp 12220 89
= 1795 9947
imp 12222 89
all 12223
imp 12224 89
imp 12225 89
imp 9946 12226
imp 12227 89
imp 12221 12228
imp 9954 12229
+ 12182 112
* 11990 12231
= 169 9956
imp 12233 89
all 12234
imp 12235 89
+ 9961 17
= 780 12237
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
imp 12236 12242
imp 12243 89
* 9956 1
= 12245 5
imp 12246 89
all 12247
imp 12248 89
= 1818 12237
imp 12250 89
all 12251
imp 12252 89
imp 12253 89
imp 12236 12254
imp 12255 89
imp 12249 12256
imp 12244 12257
all 12258
= 169 10485
imp 12260 89
all 12261
imp 12262 89
+ 10490 17
= 1306 12264
imp 12265 89
all 12266
imp 12267 89
imp 12268 89
imp 12263 12269
imp 12270 89
* 10485 1
= 12272 5
imp 12273 89
all 12274
imp 12275 89
+ 1306 5
= 12277 12264
imp 12278 89
all 12279
imp 12280 89
imp 12281 89
imp 12263 12282
imp 12283 89
imp 12276 12284
imp 12271 12285
all 12286
all 12287
= 1861 522
imp 12289 89
all 12290
imp 12291 89
imp 12292 89
imp 520 12293
imp 12294 89
+ 1861 5
= 12296 522
imp 12297 89
all 12298
imp 12299 89
imp 12300 89
imp 520 12301
imp 12302 89
imp 534 12303
imp 12295 12304
all 12305
all 12306
all 12307
spec 548 572 1672
spec 12308 259 12309
spec 12288 5 12310
spec 12259 1 12311
spec 12230 12232 12312
mp 588 12313 1672
= 11358 12053
imp 12315 89
all 12316
imp 12317 89
* 846 579
s 12319
* 12320 127
s 12321
= 12217 12322
imp 12323 89
all 12324
imp 12325 89
* 12322 5
= 12217 12327
imp 12328 89
all 12329
imp 12330 89
imp 12326 12331
= 12245 17
imp 12333 89
all 12334
imp 12335 89
= 12245 69
imp 12337 89
all 12338
imp 12339 89
imp 12336 12340
all 12341
spec 329 11987 1672
spec 12342 11990 12343
spec 12332 12231 12344
* 6 579
s 12346
* 12347 1
= 12348 12322
imp 12349 89
all 12350
imp 12351 89
imp 3484 12352
spec 12353 5 1672
mp 571 12354 1672
mp 12318 12345 12355
mp 12216 12314 12356
intro 12357
intro 12358
gen 12359
gen 12360
mp 12068 12212 12361
intro 12362
mp 12071 12077 12363
intro 12364
mp 12039 1672 12365
intro 12366
gen 12367
mp 11998 12021 12368
intro 12369
dne 12370
intro 12371
intro 12372
intro 12373
gen 12374
gen 12375
gen 12376
gen 12377
mp 612 11986 12378
intro 12379
mp 520 1672 1672
intro 12381
intro 12382
mp 528 1672 12383
intro 12384
dne 12385
mp 520 1672 12386
mp 526 1672 1672
intro 12388
intro 12389
mp 528 1672 12390
intro 12391
dne 12392
+ 572 17
= 12394 12022
imp 12395 89
all 12396
imp 12397 89
= 11280 17
imp 12399 89
all 12400
+ 579 112
+ 10750 127
= 12402 12403
imp 12404 89
all 12405
imp 12406 89
* 8 10714
+ 12408 112
= 12394 12409
spec 12405 8 1672
* 18 10745
+ 12412 127
= 5022 12413
* 5 10714
+ 12415 112
= 1 579
refl 572
law 12418
subst 12417 572 12416 1672 12419
* 17 10745
+ 12421 127
+ 12422 1
= 12423 12413
* 10745 5
= 1 12425
refl 11280
law 12427
subst 12426 11280 17 1672 12428
subst 1417 17 11280 12429 3077
+ 12422 12425
= 12431 1
* 127 259
* 1 12433
* 5 12433
+ 260 112
+ 12435 12436
+ 5 12437
+ 5755 12438
+ 12434 12439
+ 1 12440
= 1 12413
= 12413 1
+ 12435 260
+ 5 12444
+ 5755 12445
+ 12434 12446
+ 1 12447
+ 12448 112
* 259 572
* 5 12450
* 17 12450
+ 12452 7996
+ 17 12453
+ 995 12454
+ 12451 12455
+ 5 12456
+ 12457 127
= 12458 1
+ 12447 112
+ 1 12460
+ 12456 127
+ 5 12462
= 12463 8
= 12462 1
+ 12446 112
+ 12434 12466
+ 12455 127
+ 12451 12468
+ 12451 1
= 12469 12470
= 12468 1
+ 12445 112
+ 5755 12473
+ 12454 127
+ 995 12475
= 12476 6103
= 12475 1
+ 12444 112
+ 5 12479
+ 12453 127
+ 17 12481
= 12482 25
+ 12453 1
+ 7996 1
+ 12452 12485
= 12484 12486
* 572 579
* 112 12488
+ 12489 5
+ 12490 1
+ 12489 8
= 12491 12492
all 12493
spec 23 12435 1672
spec 12494 260 12495
spec 12487 112 12496
refl 12480
law 12498
subst 12483 12479 12437 12497 12499
+ 12454 1
+ 17 12484
= 12501 12502
+ 112 8
= 159 12504
all 12505
spec 23 5 1672
spec 12506 12444 12507
spec 12503 112 12508
subst 12478 12480 12438 12500 12509
refl 12474
law 12511
subst 12477 12473 12438 12510 12512
+ 12455 1
+ 995 12501
= 12514 12515
+ 6108 5
+ 12517 1
+ 6108 8
= 12518 12519
all 12520
spec 23 5755 1672
spec 12521 12445 12522
spec 12516 112 12523
subst 12472 12474 12439 12513 12524
refl 12467
law 12526
subst 12471 12466 12439 12525 12527
+ 12456 1
+ 12451 12514
= 12529 12530
* 17 12488
+ 12532 5
+ 12533 1
+ 12532 8
= 12534 12535
all 12536
spec 23 12434 1672
spec 12537 12446 12538
spec 12531 112 12539
subst 12465 12467 12440 12528 12540
refl 12461
law 12542
subst 12464 12460 12440 12541 12543
+ 12457 1
+ 5 12529
= 12545 12546
spec 23 1 1672
spec 22 12447 12548
spec 12547 112 12549
subst 12459 12461 12441 12544 12550
= 12413 5688
= 12412 1
+ 12433 259
+ 51 12554
* 13 12555
+ 12450 572
+ 51 12557
* 8829 12558
= 12559 1
+ 12434 5755
+ 1 12561
+ 12562 12445
+ 12451 995
+ 5 12564
+ 12565 12454
= 12566 1
+ 12561 12445
+ 1 12568
+ 12564 12454
+ 5 12570
= 12571 8
+ 12564 1
+ 12451 6103
= 12573 12574
spec 12537 5755 12538
spec 12575 12445 12576
refl 12569
law 12578
subst 12572 12568 12447 12577 12579
+ 12565 1
+ 5 12573
= 12581 12582
spec 22 12561 12548
spec 12583 12445 12584
subst 12567 12569 12448 12580 12585
* 1 12555
* 5 12555
+ 12587 12588
* 5 12558
* 17 12558
+ 12590 12591
= 12592 1
+ 12562 12588
+ 12565 12591
= 12595 12581
= 12591 1
* 5 51
* 5 12554
+ 12598 12599
* 17 12557
+ 5026 12601
= 12602 1
+ 5 12599
+ 17 12601
= 12605 25
+ 12450 1
* 17 12607
+ 12452 70
= 12608 12609
* 112 8
+ 148 318
= 12611 12612
all 12613
spec 74 5 1672
spec 12614 12433 12615
spec 12610 259 12616
refl 12604
law 12618
subst 12606 12599 12444 12617 12619
+ 1 12601
= 12602 12621
refl 12600
law 12623
subst 12622 12598 5 7220 12624
subst 12603 12604 12445 12620 12625
* 17 296
+ 5026 70
= 12627 12628
spec 12614 51 12615
spec 12629 12554 12630
subst 12597 12600 12445 12626 12631
refl 12594
law 12633
subst 12596 12588 12445 12632 12634
+ 1 12591
= 12592 12636
= 12590 1
* 1 12554
+ 52 12639
* 5 12557
+ 12598 12641
= 12642 1
+ 1 12639
+ 5 12641
= 12645 8
* 5 12607
+ 12451 59
= 12647 12648
spec 74 1 1672
spec 73 12433 12650
spec 12649 259 12651
refl 12644
law 12653
subst 12646 12639 12561 12652 12654
+ 1 12641
= 12642 12656
spec 53 1 1672
refl 12640
law 12659
subst 12657 52 1 12658 12660
subst 12643 12644 12562 12655 12661
* 5 296
+ 12598 59
= 12663 12664
spec 73 51 12650
spec 12665 12554 12666
subst 12638 12640 12562 12662 12667
refl 12589
law 12669
subst 12637 12587 12562 12668 12670
subst 12593 12594 12563 12635 12671
* 8829 1
+ 59 70
= 12673 12674
spec 80 1 1672
spec 79 5 12676
spec 12675 12555 12677
subst 12560 12589 12563 12672 12678
subst 12560 12563 12448 12586 12679
* 13 10714
* 8829 10745
= 12682 12673
= 10745 1
+ 12554 51
+ 12557 51
= 12686 1
+ 51 259
+ 12433 12688
+ 12450 296
+ 51 12607
= 12690 12691
+ 12488 8
+ 12488 1
+ 5 12694
= 12693 12695
all 12696
spec 34 12433 1672
spec 12697 51 12698
spec 12692 259 12699
+ 12433 7538
+ 572 51
+ 12450 12702
= 12703 12607
+ 1 572
= 1833 12705
spec 15 259 1672
spec 12706 51 12707
refl 12701
law 12709
subst 12704 7538 12688 12708 12710
+ 12557 1
+ 12450 1833
= 12712 12713
+ 12488 5
+ 12715 1
= 12716 12693
all 12717
spec 23 12433 1672
spec 12718 259 12719
spec 12714 51 12720
subst 12687 12701 12689 12711 12721
subst 12687 12689 12555 12700 12722
s 12554
= 1 12686
+ 12554 0
s 12726
+ 12557 0
s 12728
= 12729 193
add0 12554
law 12731
refl 12727
law 12733
subst 12730 12726 12554 12732 12734
addS 12554 0
law 12736
subst 12687 12727 12724 12735 12737
refl 12685
law 12739
subst 12725 12685 12724 12738 12740
= 10745 193
= 10744 1
* 7524 259
* 12688 572
= 12745 1
+ 259 12433
spec 12706 12433 12707
+ 12103 12433
* 51 572
+ 12750 12450
+ 1 12450
= 12751 12752
spec 56 259 1672
refl 12749
law 12755
subst 12753 12103 259 12754 12756
* 12688 1
+ 55 2102
= 12758 12759
* 5016 1
+ 55 59
= 12761 12762
all 12763
spec 80 51 1672
spec 12764 127 12765
spec 12760 259 12766
subst 12746 12749 12747 12757 12767
subst 12746 12747 12554 12748 12768
= 10744 7278
= 620 1
= 1 7538
= 7538 1
+ 127 0
s 12774
= 7145 193
add0 127
law 12777
refl 12775
law 12779
subst 12776 12774 127 12778 12780
addS 127 0
law 12782
subst 12773 12775 618 12781 12783
refl 7536
law 12785
subst 12772 7536 618 12784 12786
subst 12771 7536 7524 7541 12787
refl 10713
law 12789
subst 12770 618 7524 12788 12790
subst 12743 12744 12554 12769 12791
refl 10714
law 12793
subst 12742 10713 12554 12792 12794
subst 12684 12724 12685 12741 12795
subst 12684 12685 12555 12723 12796
refl 12681
law 12798
subst 12683 10714 12555 12797 12799
= 12412 10750
spec 5058 1 5059
refl 12408
law 12803
subst 12801 8 13 12802 12804
subst 12553 12681 12556 12800 12805
subst 12553 12556 12448 12680 12806
refl 12409
law 12808
subst 12552 12408 12448 12807 12809
subst 12443 12449 12441 12551 12810
subst 12442 12409 12441 12811 12809
+ 12438 12562
+ 7996 127
+ 12452 12814
+ 17 12815
+ 12816 12565
= 12817 1
+ 5755 12437
+ 12434 12819
+ 1 12820
+ 5 12821
+ 995 12815
+ 12451 12823
+ 5 12824
+ 17 12825
= 12826 1
+ 5 12820
+ 1 12828
+ 17 12824
+ 5 12830
= 12831 8
= 12830 1
+ 5 12819
+ 12434 12834
+ 17 12823
+ 12451 12836
= 12837 12470
+ 17 6103
+ 995 25
= 12839 12840
+ 5 113
= 12504 12842
all 12843
spec 34 5 1672
spec 12844 5755 12845
spec 12841 12437 12846
refl 12835
law 12848
subst 12838 12834 12439 12847 12849
+ 17 12470
+ 12451 25
= 12851 12852
spec 12844 12434 12845
spec 12853 12819 12854
subst 12833 12835 12440 12850 12855
refl 12829
law 12857
subst 12832 12828 12440 12856 12858
spec 12844 1 12845
spec 32 12820 12860
subst 12827 12829 12441 12859 12861
+ 12437 12562
+ 5 12863
+ 12815 12565
+ 17 12865
= 12866 25
= 12865 1
+ 5755 12436
+ 12434 12869
+ 1 12870
+ 12435 12871
+ 995 12814
+ 12451 12873
+ 5 12874
+ 12452 12875
= 12876 1
+ 12435 12870
+ 1 12878
+ 12452 12874
+ 5 12880
= 12881 8
= 12880 1
+ 12435 12869
+ 12434 12884
+ 12452 12873
+ 12451 12886
= 12887 12470
+ 12452 6103
+ 12452 1
+ 995 12890
= 12889 12891
+ 12489 1
+ 5 12893
= 12492 12894
all 12895
spec 34 12435 1672
spec 12896 5755 12897
spec 12892 12436 12898
refl 12885
law 12900
subst 12888 12884 12819 12899 12901
+ 12452 12470
+ 12451 12890
= 12903 12904
spec 12896 12434 12897
spec 12905 12869 12906
subst 12883 12885 12820 12902 12907
refl 12879
law 12909
subst 12882 12878 12820 12908 12910
+ 12452 8
+ 5 12890
= 12912 12913
spec 12896 1 12897
spec 12914 12870 12915
subst 12877 12879 12821 12911 12916
+ 12436 12562
+ 12435 12918
+ 12814 12565
+ 12452 12920
= 12921 12890
= 12920 1
+ 5755 112
+ 12434 12924
+ 1 12925
+ 260 12926
+ 995 127
+ 12451 12928
+ 5 12929
+ 7996 12930
= 12931 1
+ 260 12925
+ 1 12933
+ 7996 12929
+ 5 12935
= 12936 8
= 12935 1
+ 260 12924
+ 12434 12939
+ 7996 12928
+ 12451 12941
= 12942 12470
+ 7996 6103
+ 995 12485
= 12944 12945
+ 8975 8
+ 8975 1
+ 5 12948
= 12947 12949
all 12950
spec 34 260 1672
spec 12951 5755 12952
spec 12946 112 12953
refl 12940
law 12955
subst 12943 12939 12869 12954 12956
+ 7996 12470
+ 12451 12485
= 12958 12959
spec 12951 12434 12952
spec 12960 12924 12961
subst 12938 12940 12870 12957 12962
refl 12934
law 12964
subst 12937 12933 12870 12963 12965
+ 7996 8
+ 5 12485
= 12967 12968
spec 12951 1 12952
spec 12969 12925 12970
subst 12932 12934 12871 12966 12971
+ 112 12562
+ 260 12973
+ 127 12565
+ 7996 12975
= 12976 12485
= 12975 1
+ 112 12561
+ 1 12979
+ 127 12564
+ 5 12981
= 12982 8
= 12981 1
+ 112 5755
+ 12434 12985
+ 127 995
+ 12451 12987
= 12988 12470
= 128 5688
spec 15 112 1672
spec 12990 5755 12991
refl 12986
law 12993
subst 12989 12985 12924 12992 12994
+ 127 12470
+ 12451 128
= 12996 12997
+ 259 8
+ 5 1297
= 12999 13000
all 13001
spec 34 112 1672
spec 13002 12434 13003
spec 12998 5755 13004
subst 12984 12986 12925 12995 13005
refl 12980
law 13007
subst 12983 12979 12925 13006 13008
spec 13002 1 13003
spec 7531 12561 13010
subst 12978 12980 12926 13009 13011
refl 12974
law 13013
subst 12977 12973 12926 13012 13014
+ 12814 1
+ 7996 128
= 13016 13017
+ 8975 5
+ 13019 1
= 13020 12947
all 13021
spec 23 260 1672
spec 13022 112 13023
spec 13018 12562 13024
subst 12923 12974 12927 13015 13025
subst 12923 12927 12871 12972 13026
refl 12919
law 13028
subst 12922 12918 12871 13027 13029
+ 12815 1
+ 12452 13016
= 13031 13032
spec 12494 12436 12495
spec 13033 12562 13034
subst 12868 12919 12872 13030 13035
subst 12868 12872 12821 12917 13036
refl 12864
law 13038
subst 12867 12863 12821 13037 13039
+ 12816 1
+ 17 13031
= 13041 13042
spec 12506 12437 12507
spec 13043 12562 13044
subst 12818 12864 12822 13040 13045
subst 12818 12822 12441 12862 13046
+ 12438 11280
+ 12816 12425
= 13049 13041
= 12425 1
* 12555 1
* 12558 5
= 13053 1
* 12554 1
+ 55 13055
* 12557 5
+ 225 13057
= 13058 1
+ 1 13055
+ 5 13057
= 13061 8
= 13057 1
* 12433 1
+ 13064 2102
* 12450 5
+ 13066 1855
= 13067 1
+ 12434 2102
+ 12451 1855
= 13070 12470
* 572 1
= 13072 7278
spec 66 259 1672
spec 13073 1 13074
refl 13069
law 13076
subst 13071 2102 5755 13075 13077
+ 1 1855
= 13067 13079
= 13066 1
* 127 5755
* 259 995
= 13083 1
* 6647 259
* 260 1
* 5 2102
= 13086 13087
spec 85 127 7408
spec 13088 259 13089
* 5046 259
* 4691 572
= 13092 7278
= 2102 5755
spec 66 127 1672
spec 13094 1 13095
refl 13091
law 13097
subst 13093 5046 6647 13096 13098
= 1 13092
* 1855 1
* 572 59
= 13101 13102
all 13103
spec 86 127 1672
spec 13104 1 13105
spec 7424 259 13106
subst 13100 13091 13082 13107 13098
subst 13084 13091 13085 13099 13108
subst 13084 13085 12434 13090 13109
* 127 2102
* 259 1855
= 13112 2102
refl 13111
law 13114
subst 13113 2102 5755 13075 13115
* 12450 1
* 259 13072
= 13117 13118
spec 13104 259 13105
spec 13119 1 13120
subst 13081 13111 13082 13116 13121
subst 13081 13082 12434 13110 13122
refl 13065
law 13124
subst 13080 13064 12434 13123 13125
subst 13068 13069 12561 13078 13126
* 12557 1
+ 13117 13072
= 13128 13129
* 12715 1
* 12488 1
+ 13132 59
= 13131 13133
all 13134
spec 80 12433 1672
spec 13135 259 13136
spec 13130 1 13137
subst 13063 13065 12561 13127 13138
refl 13060
law 13140
subst 13062 13055 12561 13139 13141
+ 1 13057
= 13058 13143
spec 56 1 1672
refl 13056
law 13146
subst 13144 55 1 13145 13147
subst 13059 13060 12562 13142 13148
* 12558 1
+ 55 13128
= 13150 13151
spec 12764 12554 12765
spec 13152 1 13153
subst 13054 13056 12562 13149 13154
= 12425 64
subst 13156 10714 12555 12797 12428
subst 13051 13052 12562 13155 13157
refl 13048
law 13159
subst 13050 11280 12562 13158 13160
+ 1 12425
= 12431 13162
= 12422 1
= 12422 5688
= 12421 1
= 12421 70
refl 12415
law 13168
subst 13167 10714 12555 12797 13169
subst 13166 12588 12445 12632 13170
refl 12416
law 13172
subst 13165 12415 12445 13171 13173
subst 13164 12473 12438 12510 13174
+ 12416 11280
refl 13176
law 13177
subst 13163 12416 12438 13175 13178
subst 12432 13048 12813 13161 13179
subst 12432 12813 12441 13047 13180
subst 12432 12441 12409 12812 13181
subst 12424 11280 17 12430 13182
subst 12414 12416 572 12420 13183
mp 12410 12411 13184
intro 13185
mp 12407 1672 13186
intro 13187
gen 13188
mp 12401 1672 13189
intro 13190
dne 13191
mp 12398 1672 13192
intro 13193
gen 13194
mp 525 12393 13195
intro 13196
dne 13197
mp 539 12387 13198
intro 13199
intro 13200
intro 13201
gen 13202
gen 13203
gen 13204
gen 13205
gen 13206
mp 549 12380 13207
intro 13208
* 723 1460
+ 112 13210
= 13211 1
* 1 1611
* 1 4915
* 112 112
* 17 13215
* 1 13216
+ 17 4915
+ 5 13218
+ 13217 13219
+ 13214 13220
+ 13213 13221
+ 64 13222
* 5 1460
+ 13224 112
* 13225 618
+ 13226 17
= 1 13227
= 13227 1
+ 13217 13218
+ 13214 13230
+ 13213 13231
+ 64 13232
+ 13233 5
* 5 9114
* 112 127
* 5 13236
* 127 127
* 112 13238
* 5 13239
+ 112 13236
+ 13240 13241
+ 13237 13242
+ 13235 13243
+ 4903 13244
+ 13245 17
= 13246 1
+ 13232 5
+ 64 13248
+ 13244 17
+ 4903 13250
= 13251 4914
= 13250 1
+ 13231 5
+ 13213 13254
+ 13243 17
+ 13235 13256
+ 13235 1
= 13257 13258
= 13256 1
+ 13230 5
+ 13214 13261
+ 13242 17
+ 13237 13263
+ 13237 1
= 13264 13265
= 13263 1
+ 13218 5
+ 13217 13268
+ 13241 17
+ 13240 13270
+ 13240 1
= 13271 13272
= 13270 1
+ 5 4915
+ 17 13275
+ 112 25
+ 17 113
= 13277 13278
spec 7532 5 7533
spec 13279 4915 13280
+ 4915 5
+ 17 13282
+ 13236 17
+ 112 13284
= 13285 113
+ 13236 1
+ 1 13236
= 13287 13288
spec 15 4915 1672
spec 13289 5 13290
refl 13283
law 13292
subst 13286 13282 13275 13291 13293
+ 13241 1
+ 112 13287
= 13295 13296
spec 7550 4915 7551
spec 13297 5 13298
subst 13274 13283 13276 13294 13299
subst 13274 13276 13219 13281 13300
refl 13269
law 13302
subst 13273 13268 13219 13301 13303
+ 13242 1
+ 13240 13295
= 13305 13306
* 259 259
* 127 13308
* 17 13309
+ 13310 5
+ 13311 1
+ 13310 8
= 13312 13313
all 13314
spec 23 13217 1672
spec 13315 13218 13316
spec 13307 5 13317
subst 13267 13269 13220 13304 13318
refl 13262
law 13320
subst 13266 13261 13220 13319 13321
+ 13243 1
+ 13237 13305
= 13323 13324
* 17 12433
+ 13326 5
+ 13327 1
+ 13326 8
= 13328 13329
all 13330
spec 23 13214 1672
spec 13331 13230 13332
spec 13325 5 13333
subst 13260 13262 13221 13322 13334
refl 13255
law 13336
subst 13259 13254 13221 13335 13337
+ 13244 1
+ 13235 13323
= 13339 13340
* 17 854
+ 13342 5
+ 13343 1
+ 13342 8
= 13344 13345
all 13346
spec 23 13213 1672
spec 13347 13231 13348
spec 13341 5 13349
subst 13253 13255 13222 13338 13350
refl 13249
law 13352
subst 13252 13248 13222 13351 13353
+ 13245 1
+ 4903 13339
= 13355 13356
+ 13282 1
+ 4915 8
= 13358 13359
all 13360
spec 23 64 1672
spec 13361 13232 13362
spec 13357 5 13363
subst 13247 13249 13223 13354 13364
= 13227 42
= 13226 1
+ 13214 17
+ 64 13368
* 13369 7474
+ 13237 112
+ 4903 13371
* 13372 7524
= 13373 1
+ 64 13213
+ 13375 13231
+ 4903 13235
+ 13377 1
+ 4903 13258
= 13378 13379
spec 13361 13213 13362
spec 13380 13231 13381
* 64 7474
* 13368 7474
+ 13383 13384
* 4903 7524
* 13371 7524
+ 13386 13387
= 13388 1
+ 13375 13384
+ 13377 13387
= 13391 13378
= 13387 1
+ 13214 13217
+ 13394 13218
+ 13237 13240
+ 13396 1
+ 13237 13272
= 13397 13398
spec 13331 13217 13332
spec 13399 13218 13400
* 13214 7474
* 17 7474
+ 13402 13403
* 13237 7524
* 112 7524
+ 13405 13406
= 13407 1
+ 13394 13403
+ 13396 13406
= 13410 13397
= 13406 1
+ 5026 4915
+ 5028 13236
= 13414 13288
refl 13413
law 13416
subst 13415 5026 17 5037 13417
spec 5044 112 5051
subst 13412 13413 13218 13418 13419
refl 13409
law 13421
subst 13411 13403 13218 13420 13422
+ 1 13406
= 13407 13424
= 13405 1
* 13214 51
* 13214 112
+ 13427 13428
* 13237 51
* 13237 127
+ 13430 13431
= 13432 1
+ 13214 13428
+ 13237 13431
= 13435 13265
= 13431 1
* 4915 112
* 1 13438
* 13236 127
* 5 13440
= 13441 59
* 13236 1
* 112 5046
= 13443 13444
all 7421
spec 86 17 1672
spec 13446 112 13447
spec 13445 112 13448
refl 13439
law 13450
subst 13442 13438 13216 13449 13451
* 13237 1
* 5 13443
= 13453 13454
spec 85 4915 7408
spec 13455 112 13456
subst 13437 13439 13217 13452 13457
refl 13434
law 13459
subst 13436 13428 13217 13458 13460
+ 1 13431
= 13432 13462
spec 53 13214 1672
refl 13429
law 13465
subst 13463 13427 13214 13464 13466
subst 13433 13434 13394 13461 13467
* 13237 296
+ 13430 13453
= 13469 13470
* 13326 8
* 13326 5
* 13326 1
+ 13473 13474
= 13472 13475
all 13476
spec 74 13214 1672
spec 13477 51 13478
spec 13471 112 13479
subst 13426 13429 13394 13468 13480
refl 13404
law 13482
subst 13425 13402 13394 13481 13483
subst 13408 13409 13395 13423 13484
* 13371 1
+ 13453 318
= 13486 13487
* 13327 1
+ 13474 59
= 13489 13490
all 13491
spec 80 13214 1672
spec 13492 17 13493
spec 13488 7474 13494
subst 13393 13404 13395 13485 13495
subst 13393 13395 13231 13401 13496
refl 13390
law 13498
subst 13392 13384 13231 13497 13499
+ 1 13387
= 13388 13501
= 13386 1
* 64 51
* 64 112
+ 13504 13505
* 4903 51
* 4903 127
+ 13507 13508
= 13509 1
+ 64 13505
+ 4903 13508
= 13512 4914
* 4903 1
* 5 70
= 13514 13515
spec 85 5 7408
spec 13516 112 13517
refl 13511
law 13519
subst 13513 13505 13213 13518 13520
+ 1 13508
= 13509 13522
spec 53 64 1672
refl 13506
law 13525
subst 13523 13504 64 13524 13526
subst 13510 13511 13375 13521 13527
* 4903 296
+ 13507 13514
= 13529 13530
* 4915 8
* 4915 5
* 4915 1
+ 13533 13534
= 13532 13535
all 13536
spec 74 64 1672
spec 13537 51 13538
spec 13531 112 13539
subst 13503 13506 13375 13528 13540
refl 13385
law 13542
subst 13502 13383 13375 13541 13543
subst 13389 13390 13376 13500 13544
* 13372 1
+ 13514 13486
= 13546 13547
* 13282 1
+ 13534 59
= 13549 13550
all 13551
spec 80 64 1672
spec 13552 13368 13553
spec 13548 7474 13554
subst 13374 13385 13376 13545 13555
subst 13374 13376 13233 13382 13556
* 13369 363
* 13372 618
= 13559 13546
spec 12990 51 12991
= 1 7536
= 7536 1
= 12775 193
add0 112
law 13565
refl 7503
law 13567
subst 13564 7252 112 13566 13568
addS 112 0
law 13570
subst 13563 7503 363 13569 13571
refl 7500
law 13573
subst 13562 7500 363 13572 13574
subst 4896 7500 7474 13561 13575
refl 13558
law 13577
subst 13560 363 7474 13576 13578
* 1 618
= 13226 13580
= 13225 1
+ 64 13214
+ 13583 17
+ 4903 13237
+ 13585 1
+ 4903 13265
= 13586 13587
spec 13361 13214 13362
spec 13588 17 13589
= 13225 5022
= 13224 1
* 1 13275
* 5 25
+ 4903 59
= 13594 13595
spec 73 5 12650
spec 13596 4915 13597
= 13224 59
= 1460 1
= 1460 42
spec 7412 17 7413
refl 505
law 13603
subst 13601 413 4915 13602 13604
subst 13600 13282 13275 13291 13605
refl 508
law 13607
subst 13599 505 13275 13606 13608
subst 13592 13593 13583 13598 13609
refl 509
law 13611
subst 13591 508 13583 13610 13612
subst 13582 13584 13369 13590 13613
refl 510
law 13615
subst 13581 509 13369 13614 13616
subst 13367 13558 13370 13579 13617
subst 13367 13370 13233 13557 13618
refl 511
law 13620
subst 13366 510 13233 13619 13621
subst 13229 13234 13223 13365 13622
subst 13228 511 13223 13623 13621
+ 13217 13275
+ 13214 13625
+ 13213 13626
+ 64 13627
+ 17 13628
+ 17 13236
+ 13240 13630
+ 13237 13631
+ 13235 13632
+ 4903 13633
+ 112 13634
= 13635 1
+ 17 13627
+ 64 13637
+ 112 13633
+ 4903 13639
= 13640 4914
= 13639 1
+ 17 13626
+ 13213 13643
+ 112 13632
+ 13235 13645
= 13646 13258
= 13645 1
+ 17 13625
+ 13214 13649
+ 112 13631
+ 13237 13651
= 13652 13265
= 13651 1
+ 13217 13276
+ 112 13630
+ 13240 13656
= 13657 13272
refl 13655
law 13659
subst 13658 13276 13219 13281 13660
+ 112 13272
+ 13240 113
= 13662 13663
spec 7532 13217 7533
spec 13664 13275 13665
subst 13654 13655 13220 13661 13666
refl 13650
law 13668
subst 13653 13649 13220 13667 13669
+ 112 13265
+ 13237 113
= 13671 13672
spec 7532 13214 7533
spec 13673 13625 13674
subst 13648 13650 13221 13670 13675
refl 13644
law 13677
subst 13647 13643 13221 13676 13678
+ 112 13258
+ 13235 113
= 13680 13681
spec 7532 13213 7533
spec 13682 13626 13683
subst 13642 13644 13222 13679 13684
refl 13638
law 13686
subst 13641 13637 13222 13685 13687
+ 112 4914
+ 4903 113
= 13689 13690
spec 7532 64 7533
spec 13691 13627 13692
subst 13636 13638 13223 13688 13693
= 13211 113
= 13210 1
+ 1 1100
+ 51 13697
* 13698 13275
+ 5 959
+ 51 13700
* 13701 13630
= 13702 1
+ 13213 13394
+ 64 13704
+ 13275 13705
+ 13235 13396
+ 4903 13707
+ 13630 13708
= 13709 1
+ 13217 4915
+ 13214 13711
+ 13213 13712
+ 64 13713
+ 5 13714
+ 13240 13236
+ 13237 13716
+ 13235 13717
+ 4903 13718
+ 17 13719
= 13720 1
+ 5 13713
+ 64 13722
+ 17 13718
+ 4903 13724
= 13725 4914
= 13724 1
+ 5 13712
+ 13213 13728
+ 17 13717
+ 13235 13730
= 13731 13258
= 13730 1
+ 5 13711
+ 13214 13734
+ 17 13716
+ 13237 13736
= 13737 13265
+ 17 13272
+ 13240 25
= 13739 13740
spec 12844 13217 12845
spec 13741 4915 13742
refl 13735
law 13744
subst 13738 13734 13625 13743 13745
+ 17 13265
+ 13237 25
= 13747 13748
spec 12844 13214 12845
spec 13749 13711 13750
subst 13733 13735 13626 13746 13751
refl 13729
law 13753
subst 13732 13728 13626 13752 13754
+ 17 13258
+ 13235 25
= 13756 13757
spec 12844 13213 12845
spec 13758 13712 13759
subst 13727 13729 13627 13755 13760
refl 13723
law 13762
subst 13726 13722 13627 13761 13763
+ 17 4914
+ 4903 25
= 13765 13766
spec 12844 64 12845
spec 13767 13713 13768
subst 13721 13723 13628 13764 13769
+ 4915 13705
+ 5 13771
+ 13236 13708
+ 17 13773
= 13774 25
= 13773 1
+ 4915 13704
+ 64 13777
+ 13236 13707
+ 4903 13779
= 13780 4914
= 13779 1
+ 4915 13394
+ 13213 13783
+ 13236 13396
+ 13235 13785
= 13786 13258
= 13785 1
+ 4915 13217
+ 13214 13789
+ 13236 13240
+ 13237 13791
= 13792 13265
spec 13289 13217 13290
refl 13790
law 13795
subst 13793 13789 13711 13794 13796
+ 13236 13265
+ 13237 13287
= 13798 13799
+ 12433 8
+ 12433 1
+ 5 13802
= 13801 13803
all 13804
spec 34 4915 1672
spec 13805 13214 13806
spec 13800 13217 13807
subst 13788 13790 13712 13797 13808
refl 13784
law 13810
subst 13787 13783 13712 13809 13811
+ 13236 13258
+ 13235 13287
= 13813 13814
spec 13805 13213 13806
spec 13815 13394 13816
subst 13782 13784 13713 13812 13817
refl 13778
law 13819
subst 13781 13777 13713 13818 13820
+ 13236 4914
+ 4903 13287
= 13822 13823
spec 13805 64 13806
spec 13824 13704 13825
subst 13776 13778 13714 13821 13826
refl 13772
law 13828
subst 13775 13771 13714 13827 13829
+ 13630 1
+ 17 13287
= 13831 13832
spec 12506 4915 12507
spec 13833 13705 13834
subst 13710 13772 13715 13830 13835
subst 13710 13715 13628 13770 13836
* 51 13275
* 13697 13275
+ 13838 13839
* 51 13630
* 13700 13630
+ 13841 13842
= 13843 1
+ 13275 13839
+ 13630 13842
= 13846 13831
= 13842 1
+ 13213 13217
+ 13583 13849
+ 13235 13240
+ 13585 13851
= 13852 1
+ 13214 13849
+ 64 13854
+ 13237 13851
+ 4903 13856
= 13857 4914
+ 13237 13258
+ 13235 13265
= 13859 13860
+ 13326 1
+ 5 13862
= 13329 13863
all 13864
spec 34 13214 1672
spec 13865 13213 13866
spec 13861 13217 13867
refl 13855
law 13869
subst 13858 13854 13704 13868 13870
spec 13588 13849 13589
subst 13853 13855 13705 13871 13872
* 1100 13275
+ 13593 13874
* 5 13630
* 959 13630
+ 13876 13877
= 13878 1
+ 13583 13874
+ 13585 13877
= 13881 13586
= 13877 1
* 1100 5
* 1100 4915
+ 13884 13885
* 959 17
* 959 13236
+ 13887 13888
= 13889 1
+ 13213 13885
+ 13235 13888
= 13892 13258
= 13888 1
* 112 4915
* 1 13895
* 127 13236
* 5 13897
= 13898 59
= 13897 1
* 413 112
* 1459 127
= 13902 6647
refl 13901
law 13904
subst 13903 413 4915 13602 13905
= 1 13902
* 1459 1
* 127 318
= 13908 13909
spec 7425 17 7426
spec 13910 112 13911
subst 13907 13901 13895 13912 13905
subst 13900 13901 13438 13906 13913
subst 13900 13438 13216 13449 13914
refl 13896
law 13916
subst 13899 13895 13216 13915 13917
spec 7407 4915 7409
subst 13894 13896 13217 13918 13919
refl 13891
law 13921
subst 13893 13885 13217 13920 13922
+ 1 13888
= 13889 13924
= 13887 1
* 1 148
* 5 146
= 13928 59
spec 7412 5 7413
refl 13927
law 13931
subst 13929 148 1611 13930 13932
spec 7407 5 7409
subst 13926 13927 13213 13933 13934
refl 13886
law 13936
subst 13925 13884 13213 13935 13937
subst 13890 13891 13849 13923 13938
* 959 25
+ 13887 7405
= 13940 13941
* 17 259
* 13943 8
* 13943 5
* 13943 1
+ 13945 13946
= 13944 13947
all 13948
spec 74 1100 1672
spec 13949 5 13950
spec 13942 4915 13951
subst 13883 13886 13849 13939 13952
refl 13880
law 13954
subst 13882 13874 13849 13953 13955
+ 1 13877
= 13878 13957
refl 13875
law 13959
subst 13958 13593 13583 13598 13960
subst 13879 13880 13850 13956 13961
* 13700 1
+ 59 7405
= 13963 13964
spec 79 1100 12676
spec 13965 13275 13966
subst 13848 13875 13850 13962 13967
subst 13848 13850 13705 13873 13968
refl 13845
law 13970
subst 13847 13839 13705 13969 13971
+ 1 13842
= 13843 13973
= 13841 1
* 51 4915
+ 225 13976
* 51 13236
+ 8192 13978
= 13979 1
+ 5 13976
+ 17 13978
= 13982 25
spec 56 4915 1672
refl 13981
law 13985
subst 13983 13976 4915 13984 13986
+ 1 13978
= 13979 13988
spec 56 5 1672
refl 13977
law 13991
subst 13989 225 5 13990 13992
subst 13980 13981 13275 13987 13993
* 51 25
+ 8192 55
= 13995 13996
* 51 8
+ 225 55
= 13998 13999
all 14000
spec 74 51 1672
spec 14001 5 14002
spec 13997 4915 14003
subst 13975 13977 13275 13994 14004
refl 13840
law 14006
subst 13974 13838 13275 14005 14007
subst 13844 13845 13706 13972 14008
* 13701 1
+ 55 13963
= 14010 14011
spec 12764 13697 12765
spec 14012 13275 14013
subst 13703 13840 13706 14009 14014
subst 13703 13706 13628 13837 14015
* 13698 505
* 13701 1460
= 14018 14010
refl 14017
law 14020
subst 14019 505 13275 13606 14021
* 1 1460
= 13210 14023
= 723 1
+ 13697 51
+ 13700 51
= 14027 1
+ 51 1100
+ 1 14029
+ 5 296
+ 51 8
= 14031 14032
spec 34 1 1672
spec 33 51 14034
spec 14033 1100 14035
+ 1100 51
+ 1 14037
+ 959 51
+ 5 14039
= 14040 8
+ 959 1
+ 1 959
= 14042 14043
spec 15 1100 1672
spec 14044 51 14045
refl 14038
law 14047
subst 14041 14037 14029 14046 14048
+ 13700 1
+ 5 14042
= 14050 14051
spec 22 1100 12548
spec 14052 51 14053
subst 14028 14038 14030 14049 14054
subst 14028 14030 13698 14036 14055
s 13697
= 1 14027
+ 13697 0
s 14059
+ 13700 0
s 14061
= 14062 193
add0 13697
law 14064
refl 14060
law 14066
subst 14063 14059 13697 14065 14067
addS 13697 0
law 14069
subst 14028 14060 14057 14068 14070
refl 14026
law 14072
subst 14058 14026 14057 14071 14073
= 723 193
= 625 1
* 7474 1
* 7524 5
= 14078 1
+ 55 318
+ 225 1469
= 14081 1
+ 1 318
+ 5 1469
= 14084 8
refl 14083
law 14086
subst 14085 318 1100 7414 14087
+ 1 1469
= 14081 14089
refl 14080
law 14091
subst 14090 55 1 13145 14092
subst 14082 14083 13697 14088 14093
* 7524 1
+ 55 5046
= 14095 14096
spec 12764 112 12765
spec 14097 1 14098
subst 14079 14080 13697 14094 14099
= 625 64
refl 368
law 14102
subst 14101 363 7474 13576 14103
subst 14076 14077 13697 14100 14104
refl 504
law 14106
subst 14075 368 13697 14105 14107
subst 14025 14057 14026 14074 14108
subst 14025 14026 13698 14056 14109
refl 506
law 14111
subst 14024 504 13698 14110 14112
subst 13696 14017 13699 14022 14113
subst 13696 13699 13628 14016 14114
refl 507
law 14116
subst 13695 506 13628 14115 14117
subst 13212 13629 13223 13694 14118
subst 13212 13223 511 13624 14119
gen 14120
gen 14121
gen 14122
gen 14123
mp 516 13209 14124
intro 14125
imp 483 11994
all 14127
imp 14128 89
all 14129
imp 14130 89
imp 204 14131
all 14132
spec 14132 1 1672
spec 92 1 1672
mp 92 14134 14135
intro 14136
imp 367 11994
all 14138
imp 14139 89
all 14140
imp 14141 89
imp 219 14142
imp 14132 14143
all 14144
= 7 0
imp 14146 89
all 14147
imp 14148 89
imp 14149 494
all 14150
imp 14151 89
all 14152
imp 14153 89
imp 97 14154
ind 14132
s 5582
* 14157 1
* 245 0
s 14159
= 14158 14160
imp 14161 89
all 14162
imp 14163 89
imp 14149 14164
all 14165
spec 14152 0 1672
spec 181 1 1672
imp 97 186
imp 243 14169
imp 108 4828
imp 1379 14171
all 14172
spec 125 193 1672
spec 14173 0 14174
spec 14170 1 14175
mp 14149 14176 1672
mp 97 14177 3079
mp 180 14168 14178
intro 14179
dne 14180
intro 14181
gen 14182
mp 14166 14167 14183
intro 14184
intro 14185
mp 14155 14156 14186
spec 11239 5 11240
mp 102 14188 11242
mp 219 14189 1672
mp 204 1672 14190
* 10745 17
s 14192
= 12004 14193
imp 14194 89
all 14195
imp 14196 89
imp 5939 14197
all 14198
imp 14199 89
all 14200
imp 14201 89
* 444 5
= 14203 12181
imp 14204 89
all 14205
imp 14206 89
imp 14207 89
all 14208
* 574 5
= 14210 12192
imp 14211 89
all 14212
imp 14213 89
imp 14214 89
all 14215
imp 14216 89
imp 1492 14217
imp 2792 14218
imp 10743 14219
imp 1283 14220
imp 2680 10789
imp 309 14222
all 14223
* 742 5
s 12217
= 14225 14226
imp 14227 89
all 14228
imp 14229 89
imp 14230 89
all 14231
imp 14232 89
imp 219 14233
imp 2217 14234
imp 14224 14235
imp 2637 14236
all 14237
= 59 747
imp 14239 89
all 14240
imp 14241 89
imp 428 14242
imp 309 14243
all 14244
* 775 5
* 10030 1
s 14247
= 14246 14248
imp 14249 89
all 14250
imp 14251 89
imp 14252 89
all 14253
imp 14254 89
imp 219 14255
imp 439 14256
imp 14245 14257
imp 2658 14258
all 14259
all 14260
spec 460 112 1672
spec 14261 17 14262
spec 14238 17 14263
spec 14221 5 14264
mp 424 14265 1672
mp 435 14266 1672
mp 3184 14267 3219
mp 797 14268 1672
* 12320 17
s 14270
= 12348 14271
imp 14272 89
all 14273
imp 14274 89
imp 5954 14275
all 14276
imp 14277 89
all 14278
imp 14279 89
= 7 846
imp 14281 89
all 14282
imp 14283 89
* 10990 1
* 11021 17
s 14286
= 14285 14287
imp 14288 89
all 14289
imp 14290 89
imp 14284 14291
all 14292
imp 14293 89
all 14294
imp 14295 89
* 127 14271
+ 14297 17
* 12320 14298
s 14299
= 12348 14300
imp 14301 89
all 14302
imp 14303 89
imp 5954 14304
all 14305
* 17 12181
+ 14307 1
spec 14294 14308 1672
* 775 1
= 14310 5
imp 14311 89
all 14312
imp 14313 89
s 12425
* 12053 14315
* 112 14315
+ 14317 5
* 10745 14318
s 14319
= 1 14300
* 12320 1
s 14322
* 127 14323
+ 14324 1
* 12320 14325
s 14326
* 12322 14323
= 14327 14328
* 11021 1
s 14330
* 5 14331
+ 14332 1
* 11021 14333
s 14334
* 11021 5
s 14336
* 14337 14331
= 14335 14338
all 14339
spec 471 10745 1672
spec 14340 112 14341
spec 14329 5 14342
refl 14320
law 14344
subst 14321 14320 14316 14343 14345
imp 5237 89
* 12322 14271
= 12348 14348
imp 14349 89
all 14350
imp 14351 89
* 11021 259
s 14353
= 14310 14354
imp 14355 89
all 14356
imp 14357 89
* 14354 5
= 14310 14359
imp 14360 89
all 14361
imp 14362 89
imp 14358 14363
= 12272 17
imp 14365 89
all 14366
imp 14367 89
= 12272 69
imp 14369 89
all 14370
imp 14371 89
imp 14368 14372
all 14373
* 193 572
s 14375
spec 329 14376 1672
spec 14374 12053 14377
spec 14364 14315 14378
= 14285 14354
imp 14380 89
all 14381
imp 14382 89
imp 3484 14383
spec 14384 1 1672
spec 210 1 1672
spec 209 127 14386
spec 332 1 1672
spec 331 127 14388
mp 5954 14389 1672
mp 1353 14387 14390
mp 14347 14391 1672
mp 1468 14385 14392
mp 12352 14379 14393
mp 14352 1672 14394
intro 14395
* 11021 112
s 14397
* 14354 14398
= 14285 14399
imp 14400 89
all 14401
imp 14402 89
subst 3329 1 127 1672 3331
* 846 747
s 14405
* 14406 1
= 14407 5
imp 14408 89
all 14409
imp 14410 89
* 14315 12053
= 1 14348
* 12322 1
* 1 12322
= 14414 14415
spec 66 12053 1672
spec 14416 14315 14417
refl 14316
law 14419
subst 14413 14316 14412 14418 14420
* 10000 1
= 14422 14271
imp 14423 89
all 14424
imp 14425 89
= 14407 14398
imp 14427 89
all 14428
imp 14429 89
* 14398 5
= 14407 14431
imp 14432 89
all 14433
imp 14434 89
imp 14430 14435
* 1998 780
s 14437
* 14438 1
= 14439 17
imp 14440 89
all 14441
imp 14442 89
= 14439 69
imp 14444 89
all 14445
imp 14446 89
imp 14443 14447
all 14448
spec 329 9971 1672
spec 14449 14315 14450
spec 14436 12053 14451
* 9971 17
= 14453 14315
spec 14424 17 1672
mp 14454 14455 1672
intro 14456
mp 14426 14452 14457
subst 14411 14412 14316 14421 14458
subst 14403 127 1 14404 14459
mp 14352 1672 14460
intro 14461
mp 14347 14396 14462
intro 14463
dne 14464
subst 14314 14316 14320 14346 14465
intro 14466
gen 14467
mp 14306 14309 14468
intro 14469
mp 14296 1672 14470
intro 14471
gen 14472
mp 14206 1672 14473
intro 14474
dne 14475
mp 14280 1672 14476
intro 14477
gen 14478
mp 14209 14269 14479
intro 14480
dne 14481
mp 14202 1672 14482
intro 14483
gen 14484
mp 14130 14191 14485
intro 14486
dne 14487
intro 14488
intro 14489
gen 14490
mp 14145 14187 14491
mp 14133 14137 14492
intro 14493
intro 14494
gen 14495
gen 14496
mp 503 14126 14497
intro 14498
s 148
* 17 14500
+ 14501 5
* 112 14502
s 14503
= 14504 1
* 17 17
* 5 14506
* 1 14507
+ 5394 4903
+ 14508 14509
+ 51 14510
s 413
* 14512 14500
= 1 14513
= 14513 1
+ 51 4903
+ 51 5394
* 14516 14517
+ 51 4915
+ 51 1611
* 14519 14520
= 14521 1
+ 14508 4903
+ 14517 14523
* 5 13216
+ 14525 4915
+ 14520 14526
= 14527 1
+ 5394 14523
+ 51 14529
+ 1611 14526
+ 51 14531
= 14532 296
+ 14525 1
+ 1611 14534
+ 1611 1
+ 14525 14536
= 14535 14537
+ 9114 8
+ 9114 1
+ 5 14540
= 14539 14541
all 14542
spec 34 5394 1672
spec 14543 14508 14544
spec 14538 4903 14545
refl 14530
law 14547
subst 14533 14529 14510 14546 14548
+ 14520 1
+ 51 14536
= 14550 14551
+ 5016 1
= 14553 14032
all 14554
spec 23 51 1672
spec 14555 5394 14556
spec 14552 14523 14557
subst 14528 14530 14511 14549 14558
* 51 14517
* 4903 14517
+ 14560 14561
* 51 14520
* 4915 14520
+ 14563 14564
= 14565 1
+ 14517 14561
+ 14520 14564
= 14568 14550
= 14564 1
+ 4903 14508
spec 4918 14508 4919
* 4903 5394
+ 13507 14573
* 4915 51
* 4915 1611
+ 14575 14576
= 14577 1
+ 4903 14573
+ 4915 14576
= 14580 4916
= 14576 1
* 1 14506
* 5 14583
* 5 13215
* 17 14585
= 14586 1
* 64 14506
spec 13516 14506 13517
* 59 14506
* 69 13215
* 1 13215
= 14591 14592
= 70 5394
spec 66 5 1672
spec 14594 1 14595
refl 14590
law 14597
subst 14593 59 64 14596 14598
= 1 14591
* 148 1
* 112 59
= 14601 14602
all 14603
spec 86 5 1672
spec 14604 1 14605
spec 84 14506 14606
subst 14600 14590 14584 14607 14598
subst 14587 14590 14588 14599 14608
subst 14587 14588 14508 14589 14609
* 17 5394
* 5 14611
* 112 1611
* 17 14613
= 14614 70
= 14613 1
* 5394 17
* 1611 1
* 5 318
= 14618 14619
spec 85 17 7408
spec 14620 17 14621
* 70 17
* 148 112
= 14624 1100
spec 4907 1 4908
refl 14623
law 14627
subst 14625 70 5394 14626 14628
= 1 14624
spec 13446 1 13447
spec 14603 17 14631
subst 14630 14623 14611 14632 14628
subst 14616 14623 14617 14629 14633
subst 14616 14617 14583 14622 14634
refl 14612
law 14636
subst 14615 14611 14583 14635 14637
* 17 318
= 13534 14639
spec 14604 17 14605
spec 14640 5394 14641
subst 14582 14612 14584 14638 14642
subst 14582 14584 14508 14610 14643
refl 14579
law 14645
subst 14581 14573 14508 14644 14646
+ 1 14576
= 14577 14648
spec 53 4903 1672
refl 14574
law 14651
subst 14649 13507 4903 14650 14652
subst 14578 14579 14571 14647 14653
* 4915 296
+ 14575 13534
= 14655 14656
* 13236 8
* 13236 5
+ 14659 13443
= 14658 14660
all 14661
spec 74 4903 1672
spec 14662 51 14663
spec 14657 5394 14664
subst 14570 14574 14571 14654 14665
subst 14570 14571 14523 14572 14666
refl 14567
law 14668
subst 14569 14561 14523 14667 14669
+ 1 14564
= 14565 14671
= 14563 1
* 51 51
* 51 5394
+ 14674 14675
* 51 1611
+ 14674 14677
= 14678 1
+ 51 14675
+ 51 14677
= 14681 296
spec 56 5394 1672
refl 14680
law 14684
subst 14682 14675 5394 14683 14685
+ 1 14677
= 14678 14687
spec 56 51 1672
refl 14676
law 14690
subst 14688 14674 51 14689 14691
subst 14679 14680 14517 14686 14692
* 51 296
+ 14674 55
= 14694 14695
spec 14001 51 14002
spec 14696 5394 14697
subst 14673 14676 14517 14693 14698
refl 14562
law 14700
subst 14672 14560 14517 14699 14701
subst 14566 14567 14524 14670 14702
* 14519 1
+ 55 13534
= 14704 14705
spec 12764 4903 12765
spec 14706 14517 14707
subst 14522 14562 14524 14703 14708
subst 14522 14524 14511 14559 14709
* 14516 462
* 14519 14500
= 14712 14704
= 14500 1
+ 5394 51
+ 1 1611
= 14536 14716
spec 15 5394 1672
spec 14717 51 14718
s 5394
+ 1611 51
= 1 14721
= 14721 1
+ 5394 0
s 14724
+ 1611 0
s 14726
= 14727 193
add0 5394
law 14729
refl 14725
law 14731
subst 14728 14724 5394 14730 14732
addS 5394 0
law 14734
subst 14723 14725 14720 14733 14735
refl 14715
law 14737
subst 14722 14715 14720 14736 14738
= 14500 193
refl 462
law 14741
subst 14740 70 5394 14626 14742
subst 14714 14720 14715 14739 14743
subst 14714 14715 14517 14719 14744
refl 14711
law 14746
subst 14713 462 14517 14745 14747
* 1 14500
= 14513 14749
= 14512 1
+ 4903 51
spec 4918 51 4919
s 4903
+ 4915 51
= 1 14755
= 14755 1
+ 4903 0
s 14758
+ 4915 0
s 14760
= 14761 193
add0 4903
law 14763
refl 14759
law 14765
subst 14762 14758 4903 14764 14766
addS 4903 0
law 14768
subst 14757 14759 14754 14767 14769
refl 14752
law 14771
subst 14756 14752 14754 14770 14772
= 14512 193
refl 467
law 14775
subst 14774 69 4903 4909 14776
subst 14751 14754 14752 14773 14777
subst 14751 14752 14516 14753 14778
refl 468
law 14780
subst 14750 467 14516 14779 14781
subst 14515 14711 14518 14748 14782
subst 14515 14518 14511 14710 14783
subst 14514 468 14511 14784 14781
+ 14510 51
+ 1611 4915
+ 14525 14787
+ 14788 51
= 14789 1
+ 51 14509
+ 14508 14791
+ 14525 296
+ 51 14534
= 14793 14794
* 17 13239
+ 14796 8
+ 14796 1
+ 5 14798
= 14797 14799
all 14800
spec 34 14508 1672
spec 14801 51 14802
spec 14795 14509 14803
+ 14509 51
+ 14508 14805
+ 14787 51
+ 14525 14807
= 14808 14534
= 14807 1
+ 5394 14516
+ 1611 296
= 14812 14551
spec 14543 51 14544
spec 14813 4903 14814
+ 5394 14752
+ 1611 14755
= 14817 14536
refl 14816
law 14819
subst 14818 14752 14516 14753 14820
+ 14787 1
+ 1611 4916
= 14822 14823
+ 9114 5
+ 14825 1
= 14826 14539
all 14827
spec 23 5394 1672
spec 14828 4903 14829
spec 14824 51 14830
subst 14810 14816 14811 14821 14831
subst 14810 14811 14791 14815 14832
refl 14806
law 14834
subst 14809 14805 14791 14833 14835
+ 14788 1
+ 14525 14822
= 14837 14838
+ 14796 5
+ 14840 1
= 14841 14797
all 14842
spec 23 14508 1672
spec 14843 14509 14844
spec 14839 51 14845
subst 14790 14806 14792 14836 14846
subst 14790 14792 14511 14804 14847
s 14510
= 1 14789
+ 14510 0
s 14851
+ 14788 0
s 14853
= 14854 193
add0 14510
law 14856
refl 14852
law 14858
subst 14855 14851 14510 14857 14859
addS 14510 0
law 14861
subst 14790 14852 14849 14860 14862
refl 14786
law 14864
subst 14850 14786 14849 14863 14865
= 14504 193
= 14503 1
* 1 4903
+ 14869 5
+ 1 14870
* 17 14871
* 5 4915
+ 14873 17
+ 5 14874
* 112 14875
= 14876 1
* 17 14870
+ 70 14878
* 112 14874
+ 148 14880
= 14881 1
+ 5394 14878
+ 1611 14880
= 14884 14536
= 14880 1
* 17 14869
+ 14887 69
* 112 14873
+ 14889 413
= 14890 1
+ 14508 69
+ 14525 413
= 14893 14534
refl 14892
law 14895
subst 14894 69 4903 4909 14896
= 14890 5035
= 14889 1
* 17 4903
* 1 14900
* 5 13895
= 14902 59
= 13895 1
* 4903 17
spec 14640 17 14641
* 69 17
= 13901 1100
refl 14907
law 14909
subst 14908 69 4903 4909 14910
= 1 13901
* 413 1
* 112 70
= 14913 14914
spec 13446 5 13447
spec 14915 17 14916
subst 14912 14907 14900 14917 14910
subst 14904 14907 14905 14911 14918
subst 14904 14905 14507 14906 14919
refl 14901
law 14921
subst 14903 14900 14507 14920 14922
* 5394 4903
spec 14620 4903 14621
* 70 4903
* 148 4915
= 14927 13214
refl 14926
law 14929
subst 14928 70 5394 14626 14930
= 1 14927
spec 14603 4903 14631
subst 14932 14926 14887 14933 14930
subst 14899 14926 14924 14931 14934
subst 14899 14924 14901 14925 14935
subst 14899 14901 14508 14923 14936
refl 14888
law 14938
subst 14898 14887 14508 14937 14939
subst 14891 14892 14523 14897 14940
+ 14873 1
* 112 14942
+ 14889 318
= 14943 14944
spec 5049 14869 5050
spec 14945 5 14946
subst 14886 14888 14523 14941 14947
refl 14883
law 14949
subst 14885 14878 14523 14948 14950
+ 1 14880
= 14881 14952
refl 14879
law 14954
subst 14953 70 5394 14626 14955
subst 14882 14883 14529 14951 14956
spec 5049 1 5050
spec 12613 14870 14958
subst 14877 14879 14529 14957 14959
subst 14877 14529 14510 14546 14960
= 14503 318
= 14502 1
+ 14870 1
+ 14874 5
= 14965 1
+ 14869 13
+ 14873 8
+ 5 14942
= 14968 14969
* 17 13236
+ 14971 8
+ 14971 1
+ 5 14973
= 14972 14974
all 14975
spec 34 14869 1672
spec 14976 1 14977
spec 14970 5 14978
+ 14869 8
+ 14873 18
= 14981 14942
refl 14980
law 14983
subst 14982 8 13 12802 14984
+ 14874 1
+ 14873 25
= 14986 14987
+ 14971 5
+ 14989 1
= 14990 14972
all 14991
spec 23 14869 1672
spec 14992 5 14993
spec 14988 1 14994
subst 14966 14980 14967 14985 14995
subst 14966 14967 14871 14979 14996
= 14502 13
= 14501 1
* 5 14517
* 17 14520
= 15001 1
+ 5 14869
spec 5058 14869 5059
* 5 5394
+ 12598 15005
* 17 1611
+ 5026 15007
= 15008 1
+ 5 15005
+ 17 15007
= 15011 25
= 15007 1
* 64 17
spec 13516 17 13517
* 59 17
* 69 112
= 15017 1100
refl 15016
law 15019
subst 15018 59 64 14596 15020
= 1 15017
spec 84 17 14606
subst 15022 15016 15005 15023 15020
subst 15013 15016 15014 15021 15024
subst 15013 15014 14869 15015 15025
refl 15010
law 15027
subst 15012 15005 14869 15026 15028
+ 1 15007
= 15008 15030
refl 15006
law 15032
subst 15031 12598 5 7220 15033
subst 15009 15010 15003 15029 15034
spec 12629 5394 12630
subst 15002 15006 15003 15035 15036
subst 15002 15003 14870 15004 15037
= 14501 70
refl 463
law 15040
subst 15039 462 14517 14745 15041
subst 14999 15000 14870 15038 15042
refl 464
law 15044
subst 14998 463 14870 15043 15045
subst 14963 14964 14871 14997 15046
refl 465
law 15048
subst 14962 464 14871 15047 15049
subst 14868 14872 14510 14961 15050
refl 466
law 15052
subst 14867 465 14510 15051 15053
subst 14505 14849 14786 14866 15054
subst 14505 14786 14511 14848 15055
subst 14505 14511 468 14785 15056
gen 15057
gen 15058
gen 15059
mp 472 14499 15060
intro 15061
* 9352 5
* 9971 1
s 15064
= 15063 15065
imp 15066 89
all 15067
imp 15068 89
imp 15069 89
all 15070
imp 15071 89
= 58 259
imp 15073 89
all 15074
spec 10742 193 1672
spec 300 1 1672
mp 300 15076 15077
imp 692 186
imp 4982 15079
spec 14173 17 14174
spec 15080 112 15081
+ 193 5
= 15083 17
spec 481 5 1672
+ 6 17
= 15086 1
+ 51 13
+ 168 5
= 1 15089
= 15089 1
+ 5018 5
= 15092 1
+ 51 18
= 15094 296
refl 14032
law 15096
subst 15095 8 13 12802 15097
+ 5018 1
+ 51 25
= 15099 15100
spec 14555 5 14556
spec 15101 1 15102
subst 15093 14032 15088 15098 15103
= 15089 13
refl 7
law 15106
subst 15105 6 5016 5080 15107
subst 15091 14553 15088 15104 15108
subst 15090 7 15088 15109 15107
+ 296 5
spec 14555 1 14556
spec 14554 5 15112
= 15086 42
= 6 1
+ 1 51
spec 15 1 1672
spec 14 51 15117
= 1 5057
= 5057 1
s 3755
= 5065 193
add0 1
law 15123
refl 15121
law 15125
subst 15122 3755 1 15124 15126
addS 1 0
law 15128
subst 15120 15121 193 15127 15129
refl 15116
law 15131
subst 15119 15116 193 15130 15132
subst 15115 15116 296 15118 15133
refl 15083
law 15135
subst 15114 193 296 15134 15136
subst 15087 15111 15088 15113 15137
subst 15087 15088 7 15110 15138
subst 15087 7 17 1672 15139
mp 15084 15085 15140
intro 15141
mp 483 15082 15142
mp 897 15143 1672
mp 1492 15078 15144
* 10884 5
s 14422
= 15146 15147
imp 15148 89
all 15149
imp 15150 89
imp 15151 89
all 15152
imp 15153 89
* 9352 1
* 9351 9351
* 9351 15156
s 15157
= 15155 15158
imp 15159 89
all 15160
= 296 9351
imp 15162 89
all 15163
imp 15164 89
spec 411 440 1672
= 296 625
imp 15167 89
all 15168
imp 15169 89
imp 309 15170
imp 5532 15171
spec 316 168 1672
spec 15172 259 15173
mp 5528 15174 12160
mp 2637 15175 1672
mp 15165 15166 15176
* 620 747
s 15178
* 15179 5
s 14407
= 15180 15181
imp 15182 89
all 15183
imp 15184 89
imp 15185 89
all 15186
imp 15187 89
* 618 17
* 618 10883
* 15189 15190
+ 15191 5
* 10884 15192
= 15193 15147
imp 15194 89
all 15195
imp 15196 89
* 363 9351
* 3227 15198
+ 15199 1
spec 15186 15200 1672
* 9352 15200
* 9971 15199
s 15203
= 15202 15204
spec 15195 15199 1672
= 15193 1
* 9352 15199
+ 15208 15155
* 10884 15191
+ 15210 15146
= 15211 1
+ 15208 15158
* 10883 10883
* 10883 15214
s 15215
+ 15210 15216
= 15217 1
* 573 15199
s 15219
+ 15208 15220
* 9909 15191
s 15222
+ 15210 15223
= 15224 1
+ 9352 573
* 15226 15199
s 15227
+ 10884 9909
* 15229 15191
s 15230
* 1 15191
s 15232
= 15231 15233
= 1 10000
= 10000 1
+ 363 168
* 15237 572
s 15238
+ 618 363
* 15240 579
s 15241
= 15242 1
+ 9351 573
s 15244
= 1 15229
+ 10884 1
+ 10883 1
s 15248
= 15247 15249
spec 11 9351 1672
spec 15250 573 15251
refl 15226
law 15253
subst 15246 15226 15245 15252 15254
= 15242 193
* 15240 1
+ 628 368
= 15257 15258
+ 620 5
* 15260 1
+ 11458 59
= 15261 15262
all 15263
spec 80 363 1672
spec 15264 168 15265
spec 15259 572 15266
refl 15239
law 15268
subst 15256 15238 15244 15267 15269
subst 15243 15245 15226 15255 15270
s 7301
= 10000 15272
+ 363 17
s 15274
= 1 15240
addS 363 17
law 15277
refl 15237
law 15279
subst 15276 15237 15275 15278 15280
= 620 193
+ 618 112
= 1 15283
refl 15274
law 15285
subst 15284 15274 127 1672 15286
refl 618
law 15288
subst 15282 127 15274 15287 15289
subst 12771 15275 15237 15281 15290
refl 9971
law 15292
subst 15273 618 15237 15291 15293
subst 15236 15239 15226 15271 15294
subst 15235 9971 15226 15295 15293
refl 15228
law 15297
subst 15234 15226 9971 15296 15298
+ 15208 15219
s 15300
+ 15210 15222
s 15302
= 15303 193
= 1 15230
* 15229 1
* 10884 1
* 9909 1
+ 15307 15308
= 15306 15309
+ 15179 5
* 15311 1
* 15179 1
+ 15313 59
= 15312 15314
all 15315
spec 80 9352 1672
spec 15316 573 15317
spec 15310 15199 15318
refl 15227
law 15320
subst 15305 15227 15300 15319 15321
refl 15301
law 15323
subst 15304 15300 15227 15322 15324
addS 15208 15219
law 15326
subst 15225 15301 15228 15325 15327
subst 15225 15228 15204 15299 15328
+ 15210 193
= 15217 15330
= 1 15222
= 15222 1
* 168 3227
* 572 15198
* 15334 15335
* 579 15190
* 1 15337
= 15338 15215
* 363 15189
= 1 15340
= 15340 1
* 363 5594
* 363 17
* 618 15344
= 15345 628
refl 15343
law 15347
subst 15346 5594 572 1672 15348
+ 14873 1611
+ 4903 15350
+ 5 15351
= 1 15345
= 15345 1
+ 5 4903
* 7474 15355
* 7524 13218
= 15357 1
+ 15355 15350
+ 13218 1
+ 17 4916
= 15360 15361
spec 12506 4903 12507
spec 15362 15350 15363
* 51 15355
* 112 15355
+ 15365 15366
* 51 13218
* 127 13218
+ 15368 15369
= 15370 1
+ 15355 15366
+ 13218 15369
= 15373 15360
= 15369 1
+ 1611 14873
+ 1 9114
= 14540 15377
spec 15 1611 1672
spec 15378 14873 15379
* 112 4903
+ 148 15381
* 127 4915
+ 146 15383
= 15384 1
+ 1611 15381
+ 9114 15383
= 15387 14540
= 15383 1
* 5 413
* 17 1459
= 15391 70
refl 15390
law 15393
subst 15392 413 4915 13602 15394
* 1611 17
* 9114 1
* 17 5046
= 15397 15398
spec 14604 112 14605
spec 15399 17 15400
* 148 17
* 146 112
= 15403 1100
refl 15402
law 15405
subst 15404 148 1611 13930 15406
= 1 15403
* 146 1
* 127 70
= 15409 15410
spec 7425 5 7426
spec 15411 17 15412
subst 15408 15402 15381 15413 15406
subst 15389 15402 15396 15407 15414
subst 15389 15396 15390 15401 15415
subst 15389 15390 14873 15395 15416
refl 15386
law 15418
subst 15388 15381 14873 15417 15419
+ 1 15383
= 15384 15421
refl 15382
law 15423
subst 15422 148 1611 13930 15424
subst 15385 15386 15376 15420 15425
* 127 25
+ 146 5046
= 15427 15428
* 259 8
+ 4691 2102
= 15430 15431
all 15432
spec 74 112 1672
spec 15433 5 15434
spec 15429 4903 15435
subst 15375 15382 15376 15426 15436
subst 15375 15376 15350 15380 15437
refl 15372
law 15439
subst 15374 15366 15350 15438 15440
+ 1 15369
= 15370 15442
= 15368 1
* 51 4903
+ 225 15445
+ 8192 13976
= 15447 1
+ 5 15445
+ 17 13976
= 15450 25
spec 56 4903 1672
refl 15449
law 15453
subst 15451 15445 4903 15452 15454
+ 1 13976
= 15447 15456
refl 15446
law 15458
subst 15457 225 5 13990 15459
subst 15448 15449 15355 15455 15460
spec 13997 4903 14003
subst 15444 15446 15355 15461 15462
refl 15367
law 15464
subst 15443 15365 15355 15463 15465
subst 15371 15372 15359 15441 15466
spec 14097 15355 14098
subst 15358 15367 15359 15467 15468
subst 15358 15359 15352 15364 15469
* 7474 5594
* 7524 15344
= 15472 14095
= 15344 1
* 5018 5
* 7474 17
= 15476 1
+ 225 69
+ 8192 413
= 15479 1
+ 5 69
+ 17 413
= 15482 25
refl 15481
law 15484
subst 15483 69 4903 4909 15485
= 15479 5035
refl 15478
law 15488
subst 15487 225 5 13990 15489
subst 15480 15481 15355 15486 15490
= 14077 14080
spec 12764 17 12765
spec 15492 5 15493
subst 15477 15478 15355 15491 15494
= 15344 5394
refl 5594
law 15497
subst 15496 168 5018 7514 15498
subst 15474 15475 15355 15495 15499
refl 15471
law 15501
subst 15473 5594 15355 15500 15502
* 1 15344
= 15345 15504
subst 15505 363 7474 13576 15348
subst 15354 15471 15356 15503 15506
subst 15354 15356 15352 15470 15507
subst 15353 15343 15352 15508 15348
+ 5 1611
* 5018 15510
+ 17 9114
* 7474 15512
= 15513 1
+ 4903 14873
+ 15510 15515
+ 4915 14971
+ 15512 15517
= 15518 1
+ 1611 15515
+ 5 15520
+ 9114 15517
+ 17 15522
= 15523 25
= 15522 1
+ 4903 15376
+ 9114 14971
+ 4915 15527
= 15528 4916
refl 15526
law 15530
subst 15529 15376 15350 15380 15531
+ 9114 4916
+ 4915 14540
= 15533 15534
+ 854 8
+ 854 1
+ 5 15537
= 15536 15538
all 15539
spec 34 1611 1672
spec 15540 4903 15541
spec 15535 14873 15542
subst 15525 15526 15351 15532 15543
refl 15521
law 15545
subst 15524 15520 15351 15544 15546
+ 15512 1
+ 17 14540
= 15548 15549
spec 12506 1611 12507
spec 15550 15515 15551
subst 15519 15521 15352 15547 15552
* 51 15510
* 17 15510
+ 15554 15555
* 51 15512
* 112 15512
+ 15557 15558
= 15559 1
+ 15510 15555
+ 15512 15558
= 15562 15548
= 15558 1
+ 69 15007
* 112 9114
+ 413 15566
= 15567 1
+ 4903 15007
+ 4915 15566
= 15570 4916
= 15566 1
* 4903 112
spec 14640 112 14641
* 413 127
= 15575 6647
refl 15017
law 15577
subst 15576 69 4903 4909 15578
= 1 15575
spec 14915 112 14916
subst 15580 15017 15007 15581 15578
subst 15572 15017 15573 15579 15582
subst 15572 15573 14873 15574 15583
refl 15569
law 15585
subst 15571 15007 14873 15584 15586
+ 1 15566
= 15567 15588
refl 15565
law 15590
subst 15589 69 4903 4909 15591
subst 15568 15569 15515 15587 15592
* 112 25
+ 413 318
= 15594 15595
spec 5049 5 5050
spec 15596 1611 15597
subst 15564 15565 15515 15593 15598
refl 15561
law 15600
subst 15563 15555 15515 15599 15601
+ 1 15558
= 15559 15603
= 15557 1
+ 225 14677
* 51 9114
+ 8192 15607
= 15608 1
+ 5 14677
+ 17 15607
= 15611 25
spec 56 1611 1672
refl 15610
law 15614
subst 15612 14677 1611 15613 15615
+ 1 15607
= 15608 15617
refl 15606
law 15619
subst 15618 225 5 13990 15620
subst 15609 15610 15510 15616 15621
spec 13997 1611 14003
subst 15605 15606 15510 15622 15623
refl 15556
law 15625
subst 15604 15554 15510 15624 15626
subst 15560 15561 15516 15602 15627
spec 15492 15510 15493
subst 15514 15556 15516 15628 15629
subst 15514 15516 15352 15553 15630
* 5018 3227
* 7474 15189
= 15633 14077
= 15189 1
* 7474 5
* 7524 17
= 15637 1
+ 225 148
+ 8192 146
= 15640 1
+ 5 148
+ 17 146
= 15643 25
refl 15642
law 15645
subst 15644 148 1611 13930 15646
+ 1 146
= 15640 15648
refl 15639
law 15650
subst 15649 225 5 13990 15651
subst 15641 15642 15510 15647 15652
spec 14097 5 14098
subst 15638 15639 15510 15653 15654
= 15189 5394
refl 3227
law 15657
subst 15656 363 7474 13576 15658
subst 15635 15636 15510 15655 15659
refl 15632
law 15661
subst 15634 3227 15510 15660 15662
* 1 15189
= 15340 15664
refl 15334
law 15666
subst 15665 168 5018 7514 15667
subst 15342 15632 15511 15663 15668
subst 15342 15511 15352 15631 15669
subst 15342 15352 15343 15509 15670
subst 15342 15343 9351 15349 15671
subst 15341 15334 9351 15672 15667
* 10883 1
= 15674 15215
= 1 15337
= 15337 1
* 572 363
* 15678 9351
* 579 618
* 15680 10883
* 1 10883
= 15681 15682
* 579 1
= 15684 7301
spec 66 572 1672
spec 15685 363 15686
refl 15679
law 15688
subst 15683 15678 9351 15687 15689
= 1 15681
* 15680 1
* 579 628
= 15692 15693
* 2712 1
* 747 59
= 15695 15696
all 15697
spec 86 572 1672
spec 15698 363 15699
spec 15694 9351 15700
subst 15691 15679 15335 15701 15689
subst 15677 15679 15156 15690 15702
refl 15335
law 15704
subst 15676 15335 15156 15703 15705
refl 15157
law 15707
subst 15675 15156 15335 15706 15708
subst 15339 9351 15334 15673 15709
* 15189 1
* 9909 15711
* 15340 15684
= 15712 15713
* 9955 59
* 747 1
* 625 15716
= 15715 15717
all 15718
* 8106 59
* 1073 70
= 15720 15721
all 15722
all 15723
spec 419 168 1672
spec 15724 572 15725
spec 15719 3227 15726
spec 15714 15198 15727
subst 15333 15336 15157 15710 15728
refl 15219
law 15730
subst 15332 15219 15157 15729 15731
refl 15213
law 15733
subst 15331 15157 15219 15732 15734
subst 15218 15221 15204 15329 15735
+ 15210 1
= 15211 15737
refl 15209
law 15739
subst 15738 15155 15158 1672 15740
subst 15212 15213 15204 15736 15741
+ 15191 1
* 10884 15743
+ 15210 15307
= 15744 15745
* 15179 8
+ 15180 15313
= 15747 15748
all 15749
spec 74 9352 1672
spec 15750 15199 15751
spec 15746 1 15752
subst 15207 15209 15204 15742 15753
mp 15205 15206 15754
intro 15755
mp 15197 15201 15756
intro 15757
mp 15188 1672 15758
intro 15759
gen 15760
mp 15161 15177 15761
intro 15762
dne 15763
mp 15154 1672 15764
intro 15765
gen 15766
mp 15075 15145 15767
intro 15768
dne 15769
mp 15072 1672 15770
intro 15771
gen 15772
mp 218 1672 15773
intro 15774
dne 15775
intro 15776
intro 15777
intro 15778
intro 15779
gen 15780
gen 15781
gen 15782
gen 15783
mp 461 15062 15784
intro 15785
* 1459 69
= 15787 1
* 112 83
* 112 69
* 127 15790
= 15791 1
* 112 13515
* 146 148
= 1 15794
spec 15411 70 15412
refl 415
law 15797
subst 15795 415 15793 15796 15798
= 15791 5046
= 15790 1
* 17 148
= 1 15802
= 15802 1
= 15802 70
refl 13515
law 15806
subst 15805 70 5394 14626 15807
subst 15804 15005 14869 15026 15808
subst 15803 13515 14869 15809 15807
* 17 64
= 15381 1
* 1 69
= 15390 59
refl 15813
law 15815
subst 15814 69 4903 4909 15816
* 5394 5
spec 14620 5 14621
* 70 5
= 15402 5394
refl 15820
law 15822
subst 15821 70 5394 14626 15823
= 1 15402
spec 14603 5 14631
subst 15825 15820 15811 15826 15823
subst 15812 15820 15818 15824 15827
subst 15812 15818 15813 15819 15828
subst 15812 15813 14869 15817 15829
= 15790 318
refl 83
law 15832
subst 15831 59 64 14596 15833
subst 15801 15811 14869 15830 15834
subst 15801 14869 13515 15810 15835
refl 15789
law 15837
subst 15800 83 13515 15836 15838
subst 15792 15793 415 15799 15839
spec 13910 59 13911
subst 15788 15789 415 15840 15841
gen 15842
gen 15843
gen 15844
gen 15845
mp 420 15786 15846
intro 15847
* 17 14506
s 15849
= 5597 15850
imp 15851 89
all 15852
imp 15853 89
s 59
* 6 15855
= 15856 406
spec 15852 15855 1672
s 64
* 193 15859
* 1 1
* 1 15861
s 15862
= 15860 15863
* 6 5
s 15865
* 9591 15866
= 15867 1
+ 15861 15862
+ 15861 15869
+ 15861 15870
+ 1 15871
+ 1 15872
+ 1 15873
+ 51 15874
+ 51 15875
* 193 193
* 193 15877
s 15878
* 6 6
* 6 15880
s 15881
= 1 15882
= 15882 1
+ 15875 51
+ 404 405
+ 404 15886
+ 404 15887
+ 5 15888
+ 5 15889
+ 5 15890
+ 51 15891
+ 15892 51
= 15893 1
+ 15874 51
+ 51 15895
+ 15891 51
+ 51 15897
= 15898 296
= 15897 1
+ 51 15873
+ 1 15901
spec 14033 15873 14035
+ 15873 51
+ 1 15904
+ 15890 51
+ 5 15906
= 15907 8
= 15906 1
+ 51 15872
+ 1 15910
spec 14033 15872 14035
+ 15872 51
+ 1 15913
+ 15889 51
+ 5 15915
= 15916 8
= 15915 1
+ 51 15871
+ 1 15919
spec 14033 15871 14035
+ 15871 51
+ 1 15922
+ 15888 51
+ 5 15924
= 15925 8
= 15924 1
+ 51 15870
+ 15861 15928
+ 404 296
+ 404 1
+ 51 15931
= 15930 15932
+ 14506 8
+ 14506 1
+ 5 15935
= 15934 15936
all 15937
spec 34 15861 1672
spec 15938 51 15939
spec 15933 15870 15940
+ 15870 51
+ 15861 15942
+ 15887 51
+ 404 15944
= 15945 15931
= 15944 1
+ 51 15869
+ 15861 15948
spec 15933 15869 15940
+ 15869 51
+ 15861 15951
+ 15886 51
+ 404 15953
= 15954 15931
= 15953 1
+ 51 15862
+ 15861 15957
spec 15933 15862 15940
+ 15862 51
+ 15861 15960
+ 405 51
+ 404 15962
= 15963 15931
+ 405 1
+ 1 405
= 15965 15966
spec 15 15862 1672
spec 15967 51 15968
refl 15961
law 15970
subst 15964 15960 15957 15969 15971
+ 15886 1
+ 404 15965
= 15973 15974
+ 14506 5
+ 15976 1
= 15977 15934
all 15978
spec 23 15861 1672
spec 15979 15862 15980
spec 15975 51 15981
subst 15956 15961 15958 15972 15982
subst 15956 15958 15948 15959 15983
refl 15952
law 15985
subst 15955 15951 15948 15984 15986
+ 15887 1
+ 404 15973
= 15988 15989
spec 15979 15869 15980
spec 15990 51 15991
subst 15947 15952 15949 15987 15992
subst 15947 15949 15928 15950 15993
refl 15943
law 15995
subst 15946 15942 15928 15994 15996
+ 15888 1
+ 404 15988
= 15998 15999
spec 15979 15870 15980
spec 16000 51 16001
subst 15927 15943 15929 15997 16002
subst 15927 15929 15919 15941 16003
refl 15923
law 16005
subst 15926 15922 15919 16004 16006
+ 15889 1
+ 5 15998
= 16008 16009
spec 22 15871 12548
spec 16010 51 16011
subst 15918 15923 15920 16007 16012
subst 15918 15920 15910 15921 16013
refl 15914
law 16015
subst 15917 15913 15910 16014 16016
+ 15890 1
+ 5 16008
= 16018 16019
spec 22 15872 12548
spec 16020 51 16021
subst 15909 15914 15911 16017 16022
subst 15909 15911 15901 15912 16023
refl 15905
law 16025
subst 15908 15904 15901 16024 16026
+ 15891 1
+ 5 16018
= 16028 16029
spec 22 15873 12548
spec 16030 51 16031
subst 15900 15905 15902 16027 16032
subst 15900 15902 15875 15903 16033
refl 15896
law 16035
subst 15899 15895 15875 16034 16036
+ 15892 1
+ 51 16028
= 16038 16039
spec 14555 15874 14556
spec 16040 51 16041
subst 15894 15896 15876 16037 16042
s 15875
= 1 15893
+ 15875 0
s 16046
+ 15892 0
s 16048
= 16049 193
add0 15875
law 16051
refl 16047
law 16053
subst 16050 16046 15875 16052 16054
addS 15875 0
law 16056
subst 15894 16047 16044 16055 16057
refl 15885
law 16059
subst 16045 15885 16044 16058 16060
= 15882 193
= 15881 1
+ 1 15861
+ 1 16064
+ 51 16065
* 296 16066
+ 5 404
+ 5 16068
+ 51 16069
* 5016 16070
= 16071 1
+ 1 15870
+ 16066 16073
+ 5 15887
+ 16070 16075
= 16076 1
+ 16065 16073
+ 51 16078
+ 16069 16075
+ 51 16080
= 16081 296
= 16080 1
+ 16064 16073
+ 1 16084
+ 16068 16075
+ 5 16086
= 16087 8
= 16086 1
+ 15861 16073
+ 1 16090
+ 404 16075
+ 5 16092
= 16093 8
+ 404 8
+ 5 15931
= 16095 16096
spec 15938 1 15939
spec 16097 15870 16098
refl 16091
law 16100
subst 16094 16090 15872 16099 16101
+ 16068 1
= 16103 16096
spec 22 15861 12548
spec 16104 16073 16105
subst 16089 16091 15873 16102 16106
refl 16085
law 16108
subst 16088 16084 15873 16107 16109
+ 16069 1
+ 5 16103
= 16111 16112
spec 22 16064 12548
spec 16113 16073 16114
subst 16083 16085 15874 16110 16115
refl 16079
law 16117
subst 16082 16078 15874 16116 16118
+ 16070 1
+ 51 16111
= 16120 16121
spec 14555 16065 14556
spec 16122 16073 16123
subst 16077 16079 15875 16119 16124
* 51 16066
* 1 16066
+ 16126 16127
* 51 16070
* 5 16070
+ 16129 16130
= 16131 1
+ 16066 16127
+ 16070 16130
= 16134 16120
= 16130 1
* 1 16065
+ 52 16137
* 5 16069
+ 12598 16139
= 16140 1
+ 1 16137
+ 5 16139
= 16143 8
= 16139 1
* 1 16064
+ 15861 16146
* 5 16068
+ 404 16148
= 16149 15931
* 5 8
+ 404 59
= 16151 16152
spec 73 1 12650
spec 16153 15861 16154
refl 16147
law 16156
subst 16150 16146 15869 16155 16157
spec 16153 16064 16154
subst 16145 16147 15870 16158 16159
refl 16142
law 16161
subst 16144 16137 15870 16160 16162
+ 1 16139
= 16140 16164
refl 16138
law 16166
subst 16165 52 1 12658 16167
subst 16141 16142 16073 16163 16168
spec 12665 16065 12666
subst 16136 16138 16073 16169 16170
refl 16133
law 16172
subst 16135 16127 16073 16171 16173
+ 1 16130
= 16131 16175
= 16129 1
* 51 16065
+ 14674 16178
* 51 16069
+ 14674 16180
= 16181 1
+ 51 16178
+ 51 16180
= 16184 296
= 16180 1
* 51 16064
+ 55 16187
* 51 16068
+ 225 16189
= 16190 1
+ 1 16187
+ 5 16189
= 16193 8
= 16189 1
* 51 15861
+ 55 16196
* 51 404
+ 225 16198
= 16199 1
+ 1 16196
+ 5 16198
= 16202 8
spec 56 15861 1672
refl 16201
law 16205
subst 16203 16196 15861 16204 16206
+ 1 16198
= 16199 16208
refl 16197
law 16210
subst 16209 55 1 13145 16211
subst 16200 16201 16064 16207 16212
spec 14001 1 14002
spec 14000 15861 16214
subst 16195 16197 16064 16213 16215
refl 16192
law 16217
subst 16194 16187 16064 16216 16218
+ 1 16189
= 16190 16220
refl 16188
law 16222
subst 16221 55 1 13145 16223
subst 16191 16192 16065 16219 16224
spec 14000 16064 16214
subst 16186 16188 16065 16225 16226
refl 16183
law 16228
subst 16185 16178 16065 16227 16229
+ 1 16180
= 16181 16231
refl 16179
law 16233
subst 16232 14674 51 14689 16234
subst 16182 16183 16066 16230 16235
spec 14696 16065 14697
subst 16177 16179 16066 16236 16237
refl 16128
law 16239
subst 16176 16126 16066 16238 16240
subst 16132 16133 16074 16174 16241
spec 12764 1 12765
spec 12763 16066 16243
subst 16072 16128 16074 16242 16244
subst 16072 16074 15875 16125 16245
* 296 15877
* 5016 15880
= 16248 12761
= 15880 1
* 296 296
* 5016 5016
= 16252 1
+ 296 16064
spec 14554 16064 15112
* 1 296
+ 14694 16256
* 51 5016
* 5 5016
+ 16258 16259
= 16260 1
+ 296 16256
+ 5016 16259
= 16263 14553
= 16259 1
+ 52 15861
+ 12598 404
+ 1 404
= 16267 16268
refl 16266
law 16270
subst 16269 52 1 12658 16271
spec 12665 1 12666
subst 16265 16266 16064 16272 16273
refl 16262
law 16275
subst 16264 16256 16064 16274 16276
+ 1 16259
= 16260 16278
= 16258 1
+ 14674 225
= 16281 1
+ 51 55
+ 51 225
= 16284 296
refl 16283
law 16286
subst 16285 55 1 13145 16287
+ 1 225
= 16281 16289
refl 14695
law 16291
subst 16290 14674 51 14689 16292
subst 16282 16283 296 16288 16293
spec 14696 1 14697
subst 16280 14695 296 16294 16295
refl 16257
law 16297
subst 16279 14694 296 16296 16298
subst 16261 16262 16254 16277 16299
spec 12763 296 16243
subst 16253 16257 16254 16300 16301
subst 16253 16254 16066 16255 16302
* 296 193
* 5016 6
= 16305 12761
refl 16304
law 16307
subst 16306 193 296 15134 16308
* 1 6
= 15880 16310
refl 15877
law 16312
subst 16311 193 296 15134 16313
subst 16250 16304 16251 16309 16314
subst 16250 16251 16066 16303 16315
refl 16247
law 16317
subst 16249 15877 16066 16316 16318
* 1 15880
= 15881 16320
refl 15878
law 16322
subst 16321 193 296 15134 16323
subst 16063 16247 16067 16319 16324
subst 16063 16067 15875 16246 16325
refl 15879
law 16327
subst 16062 15878 15875 16326 16328
subst 15884 16044 15885 16061 16329
subst 15884 15885 15876 16043 16330
subst 15883 15879 15876 16331 16328
+ 51 296
+ 51 16064
* 16333 16334
+ 51 5016
+ 51 16068
* 16336 16337
= 16338 1
+ 1 16073
+ 51 16340
+ 16334 16341
+ 5 16075
+ 51 16343
+ 16337 16344
= 16345 1
+ 16064 16341
+ 51 16347
+ 16068 16344
+ 51 16349
= 16350 296
= 16349 1
+ 15861 16341
+ 1 16353
+ 404 16344
+ 5 16355
= 16356 8
= 16355 1
+ 15861 16340
+ 51 16359
+ 404 16343
+ 51 16361
= 16362 296
= 16361 1
spec 16097 16073 16098
subst 16364 16091 15873 16102 16365
refl 16360
law 16367
subst 16363 16359 15873 16366 16368
spec 15933 16340 15940
subst 16358 16360 15901 16369 16370
refl 16354
law 16372
subst 16357 16353 15901 16371 16373
spec 16104 16341 16105
subst 16352 16354 15902 16374 16375
subst 16352 15902 15875 15903 16376
refl 16348
law 16378
subst 16351 16347 15875 16377 16379
+ 16337 1
+ 51 16103
= 16381 16382
spec 14555 16064 14556
spec 16383 16341 16384
subst 16346 16348 15876 16380 16385
* 51 16334
* 296 16334
+ 16387 16388
* 51 16337
* 5016 16337
+ 16390 16391
= 16392 1
+ 16334 16388
+ 16337 16391
= 16395 16381
= 16391 1
+ 1 15869
+ 16334 16398
+ 5 15886
+ 16337 16400
= 16401 1
+ 16064 16398
+ 51 16403
+ 16068 16400
+ 51 16405
= 16406 296
= 16405 1
+ 15861 16398
+ 1 16409
+ 404 16400
+ 5 16411
= 16412 8
spec 16097 15869 16098
refl 16410
law 16415
subst 16413 16409 16073 16414 16416
spec 16104 16398 16105
subst 16408 16410 16340 16417 16418
refl 16404
law 16420
subst 16407 16403 16340 16419 16421
spec 16383 16398 16384
subst 16402 16404 16341 16422 16423
* 1 16334
+ 16387 16425
* 5 16337
+ 16390 16427
= 16428 1
+ 16334 16425
+ 16337 16427
= 16431 16381
= 16427 1
+ 52 16146
+ 12598 16148
= 16435 1
+ 1 16146
+ 5 16148
= 16438 8
refl 16437
law 16440
subst 16439 16146 15869 16155 16441
+ 1 16148
= 16435 16443
refl 16434
law 16445
subst 16444 52 1 12658 16446
subst 16436 16437 16398 16442 16447
spec 12665 16064 12666
subst 16433 16434 16398 16448 16449
refl 16430
law 16451
subst 16432 16425 16398 16450 16452
+ 1 16427
= 16428 16454
= 16390 1
+ 14674 16187
+ 14674 16189
= 16458 1
+ 51 16187
+ 51 16189
= 16461 296
refl 16460
law 16463
subst 16462 16187 16064 16216 16464
= 16458 16220
refl 16457
law 16467
subst 16466 14674 51 14689 16468
subst 16459 16460 16334 16465 16469
spec 14696 16064 14697
subst 16456 16457 16334 16470 16471
refl 16426
law 16473
subst 16455 16387 16334 16472 16474
subst 16429 16430 16399 16453 16475
spec 12763 16334 16243
subst 16397 16426 16399 16476 16477
subst 16397 16399 16341 16424 16478
refl 16394
law 16480
subst 16396 16388 16341 16479 16481
+ 1 16391
= 16392 16483
refl 16389
law 16485
subst 16484 16387 16334 16472 16486
subst 16393 16394 16342 16482 16487
* 16336 1
+ 55 12761
= 16489 16490
spec 12764 296 12765
spec 16491 16334 16492
subst 16339 16389 16342 16488 16493
subst 16339 16342 15876 16386 16494
* 193 1
s 16496
* 16333 16497
* 16336 15866
= 16499 16489
= 15866 1
+ 16064 51
+ 16068 51
= 16503 1
+ 51 15861
+ 1 16505
spec 14033 15861 14035
+ 15861 51
+ 1 16508
+ 404 51
+ 5 16510
= 16511 8
= 15931 16268
spec 15 15861 1672
spec 16513 51 16514
refl 16509
law 16516
subst 16512 16508 16505 16515 16517
spec 16104 51 16105
subst 16504 16509 16506 16518 16519
subst 16504 16506 16334 16507 16520
s 16064
= 1 16503
+ 16064 0
s 16524
+ 16068 0
s 16526
= 16527 193
add0 16064
law 16529
refl 16525
law 16531
subst 16528 16524 16064 16530 16532
addS 16064 0
law 16534
subst 16504 16525 16522 16533 16535
refl 16502
law 16537
subst 16523 16502 16522 16536 16538
= 15866 193
= 15865 1
* 296 1
* 5016 5
= 16543 1
+ 55 15861
+ 225 404
= 16546 16268
refl 16545
law 16548
subst 16547 55 1 13145 16549
spec 12763 1 16243
subst 16544 16545 16064 16550 16551
= 15865 64
refl 16496
law 16554
subst 16553 193 296 15134 16555
subst 16541 16542 16064 16552 16556
refl 16497
law 16558
subst 16540 16496 16064 16557 16559
subst 16501 16522 16502 16539 16560
subst 16501 16502 16334 16521 16561
refl 16498
law 16563
subst 16500 16497 16334 16562 16564
* 1 15866
= 15867 16566
s 193
= 9591 1
+ 296 51
+ 5016 51
= 16571 1
+ 51 15116
+ 51 5057
= 16574 296
refl 16573
law 16576
subst 16575 15116 296 15118 16577
spec 14554 51 15112
subst 16572 16573 16333 16578 16579
s 296
= 1 16571
+ 296 0
s 16583
+ 5016 0
s 16585
= 16586 193
add0 296
law 16588
refl 16584
law 16590
subst 16587 16583 296 16589 16591
addS 296 0
law 16593
subst 16572 16584 16581 16592 16594
refl 16570
law 16596
subst 16582 16570 16581 16595 16597
= 9591 193
refl 16568
law 16600
subst 16599 193 296 15134 16601
subst 16569 16581 16570 16598 16602
subst 16569 16570 16333 16580 16603
* 16568 16497
refl 16605
law 16606
subst 16567 16568 16333 16604 16607
subst 15868 16498 16335 16565 16608
subst 15868 16335 15876 16495 16609
subst 15868 15876 15879 16332 16610
subst 15864 193 5 5919 16611
mp 15857 15858 16612
intro 16613
mp 15854 1672 16614
intro 16615
gen 16616
mp 196 5905 16617
intro 16618
dne 16619
intro 16620
gen 16621
mp 412 15848 16622
intro 16623
spec 198 1 1672
mp 192 16625 5853
intro 16626
gen 16627
mp 403 16624 16628
intro 16629
imp 390 89
all 16631
= 11260 17
imp 16633 89
all 16634
imp 16635 89
imp 16636 89
imp 673 16637
imp 16638 89
imp 16639 89
all 16640
imp 16641 89
* 193 5
spec 380 16643 1672
spec 16642 17 16644
imp 681 89
all 16646
imp 16647 89
spec 16646 1 1672
imp 11267 681
* 441 1
+ 16651 5
= 16652 572
imp 16653 89
all 16654
imp 16655 89
imp 16656 89
imp 9079 16657
imp 16658 89
imp 16659 9088
all 16660
= 383 579
imp 16662 89
all 16663
imp 16664 89
imp 16665 89
imp 249 16666
imp 16667 89
= 579 251
imp 16669 89
all 16670
imp 16671 89
imp 16672 89
imp 249 16673
imp 16674 89
imp 16668 16675
all 16676
all 16677
spec 394 112 1672
spec 16678 17 16679
spec 16661 5 16680
spec 16650 1 16681
mp 390 16682 1672
mp 258 16649 16683
intro 16684
mp 16648 1672 16685
intro 16686
gen 16687
mp 16632 16645 16688
intro 16689
dne 16690
gen 16691
gen 16692
gen 16693
mp 401 16630 16694
intro 16695
mp 389 1672 11406
intro 16697
dne 16698
mp 249 1672 16699
mp 387 1672 1672
intro 16701
intro 16702
mp 389 1672 16703
intro 16704
dne 16705
spec 524 1 1672
= 1 11419
subst 16708 383 127 1672 11427
subst 5573 383 251 11428 16709
mp 252 16707 16710
intro 16711
mp 526 1672 16712
intro 16713
gen 16714
mp 386 16706 16715
intro 16716
dne 16717
mp 255 16700 16718
intro 16719
intro 16720
gen 16721
gen 16722
gen 16723
gen 16724
mp 395 16696 16725
intro 16726
= 369 168
imp 16728 89
all 16729
imp 16730 89
imp 16731 89
imp 367 16732
imp 16733 89
imp 16734 89
all 16735
imp 16736 89
imp 379 16737
all 16738
= 5924 0
imp 16740 89
all 16741
imp 16742 89
imp 16743 89
imp 5923 16744
imp 16745 89
imp 16746 89
all 16747
imp 16748 89
ind 379
+ 58 0
= 16751 0
imp 16752 89
all 16753
imp 16754 89
imp 16755 89
imp 300 16756
imp 16757 89
spec 16747 0 1672
mp 300 1672 15077
* 193 0
+ 16761 0
= 16762 0
spec 16753 0 1672
* 6 0
+ 16765 0
= 16766 1
mul0 193
law 16768
add0 16761
law 16770
subst 16767 16761 0 16769 16771
mp 16763 16764 16772
intro 16773
mp 16755 16760 16774
intro 16775
mp 16758 16759 16776
intro 16777
mp 16749 16750 16778
+ 628 5
= 16780 363
imp 16781 89
all 16782
imp 16783 89
imp 16784 89
imp 5939 16785
imp 16786 89
imp 16787 89
all 16788
imp 16789 89
mp 373 1672 1672
intro 16791
intro 16792
mp 375 1672 16793
intro 16794
dne 16795
+ 11458 5
= 16797 618
imp 16798 89
all 16799
imp 16800 89
imp 16801 89
imp 5954 16802
imp 16803 89
imp 16804 89
all 16805
imp 16806 89
= 6 363
imp 16808 89
= 9294 618
imp 16810 89
all 16811
imp 16812 89
+ 628 168
= 16814 363
imp 16815 89
all 16816
imp 16817 89
imp 16818 89
imp 16813 16819
imp 16820 89
spec 16805 6 1672
imp 5056 89
= 9299 5
imp 16824 89
all 16825
imp 16826 89
imp 16823 16827
imp 4828 16828
spec 210 6 1672
spec 16829 363 16830
mp 10614 16831 1672
mp 16809 16832 1672
mp 16813 1672 16833
+ 368 6
= 16835 168
spec 16816 1 1672
+ 625 168
= 16838 1
s 369
s 11449
= 16841 193
refl 16840
law 16843
subst 16842 369 17 1672 16844
addS 368 5
law 16846
subst 16839 16840 168 16845 16847
mp 16836 16837 16848
intro 16849
mp 16818 16834 16850
intro 16851
mp 16821 16822 16852
intro 16853
mp 16807 1672 16854
intro 16855
+ 628 0
= 16857 363
imp 16858 89
all 16859
imp 16860 89
imp 16861 89
imp 5532 16862
imp 16863 89
spec 16805 0 1672
spec 300 112 1672
mp 5532 1672 16866
* 363 193
+ 16868 0
= 16869 168
spec 16859 193 1672
+ 11872 0
= 16872 1
+ 368 363
= 11717 1
+ 64 1
+ 64 168
= 16876 16877
= 1 618
= 1 168
refl 6
law 16881
subst 16880 6 363 1672 16882
subst 16879 363 6 16883 4931
+ 58 6
refl 16885
law 16886
subst 16878 6 363 16884 16887
subst 16875 16835 168 16848 16888
mulS 363 1
law 16890
add0 16868
law 16892
subst 16873 16868 16874 16891 16893
subst 16873 16874 168 16889 16894
mp 16870 16871 16895
intro 16896
mp 16861 16867 16897
intro 16898
mp 16864 16865 16899
intro 16900
mp 16807 1672 16901
intro 16902
mp 16809 16856 16903
intro 16904
dne 16905
mp 16807 1672 16906
intro 16907
gen 16908
mp 372 16796 16909
intro 16910
dne 16911
intro 16912
mp 375 1672 11608
intro 16914
dne 16915
mp 367 16913 16916
mp 16790 1672 16917
intro 16918
gen 16919
mp 378 1672 16920
intro 16921
dne 16922
intro 16923
gen 16924
mp 16739 16779 16925
gen 16926
mp 381 16727 16927
intro 16928
= 8 363
imp 16930 89
all 16931
imp 16932 89
imp 16933 348
imp 309 16934
all 16935
imp 16936 352
imp 16937 89
imp 16938 89
imp 309 16939
imp 16940 89
imp 16941 89
all 16942
imp 16943 89
imp 360 16944
all 16945
imp 1583 348
imp 309 16947
all 16948
imp 16949 200
imp 16950 89
imp 16951 89
imp 309 16952
imp 16953 89
imp 16954 89
all 16955
imp 16956 89
ind 360
= 59 168
imp 16959 89
all 16960
imp 16961 89
imp 1583 16962
imp 309 16963
all 16964
imp 102 89
imp 16965 16966
imp 16967 89
imp 16968 89
imp 300 16969
imp 16970 89
spec 16955 193 1672
spec 181 0 1672
spec 2769 0 6068
mp 309 16974 1672
mp 1583 16975 1672
mp 1610 16973 16976
intro 16977
dne 16978
intro 16979
intro 16980
gen 16981
mp 16965 1672 16982
mp 102 16983 11242
intro 16984
mp 16968 16760 16985
intro 16986
mp 16971 16972 16987
intro 16988
mp 16957 16958 16989
= 8 618
imp 16991 89
all 16992
imp 16993 89
imp 16994 348
imp 309 16995
all 16996
imp 16997 3261
imp 16998 89
imp 16999 89
imp 309 17000
imp 17001 89
imp 17002 89
all 17003
imp 17004 89
* 5 168
= 296 17006
imp 17007 89
all 17008
imp 17009 89
* 17 363
= 59 17011
imp 17012 89
all 17013
imp 17014 89
imp 16933 17015
imp 309 17016
all 17017
= 113 17006
imp 17019 89
all 17020
imp 17021 89
imp 17022 89
imp 17018 17023
imp 17024 89
imp 17025 89
imp 17010 17026
imp 17027 89
spec 17003 16310 1672
spec 315 6 6690
mp 309 17030 1672
spec 300 5 1672
mp 5873 17031 17032
mp 17010 1672 17033
imp 16880 89
= 70 112
imp 17036 89
all 17037
imp 17038 89
= 70 148
imp 17040 89
all 17041
imp 17042 89
imp 17039 17043
spec 329 1 1672
spec 328 5 17045
spec 17044 168 17046
imp 428 476
imp 309 17048
spec 17049 1 1672
mp 309 17050 1672
spec 331 17 14388
spec 209 168 14386
mp 16933 17053 1672
mp 17035 17054 1672
mp 367 17052 17055
mp 344 17051 17056
mp 348 17047 17057
mp 17015 1672 17058
intro 17059
= 64 17006
spec 17013 5 1672
= 5394 17011
subst 3329 1 168 1672 3331
* 1 363
= 368 17065
spec 66 168 1672
spec 17066 5 17067
subst 17063 168 1 17064 17068
mp 17061 17062 17069
intro 17070
mp 17015 1672 17071
intro 17072
mp 17035 17060 17073
intro 17074
dne 17075
intro 17076
intro 17077
gen 17078
mp 17018 1672 17079
= 8 17006
imp 17081 89
all 17082
imp 17083 89
spec 8716 1 8717
spec 4444 16310 17085
mp 121 17086 1672
spec 339 1 1672
spec 338 6 17088
mp 5873 17089 17032
mp 17084 17087 17090
mp 17022 17080 17091
intro 17092
mp 17025 17034 17093
intro 17094
mp 17028 17029 17095
intro 17096
intro 17097
mp 121 1672 1672
intro 17099
intro 17100
mp 353 1672 17101
intro 17102
dne 17103
mp 121 17098 17104
intro 17105
mp 351 1672 1672
intro 17107
intro 17108
mp 353 1672 17109
intro 17110
dne 17111
mp 351 17106 17112
intro 17113
mp 354 1672 1672
intro 17115
intro 17116
mp 356 1672 17117
intro 17118
dne 17119
mp 354 17114 17120
intro 17121
mp 356 1672 10575
intro 17123
dne 17124
mp 309 17122 17125
intro 17126
mp 357 17127 1672
mp 17005 1672 17128
intro 17129
gen 17130
mp 359 1672 17131
intro 17132
dne 17133
intro 17134
gen 17135
mp 16946 16990 17136
gen 17137
mp 362 16929 17138
intro 17139
+ 5026 1
= 17141 69
imp 17142 89
all 17143
imp 17144 89
= 25 5026
imp 17146 89
all 17147
imp 17148 89
= 113 5028
imp 17150 89
all 17151
imp 17152 89
+ 5028 1
= 17154 5
imp 17155 89
all 17156
imp 17157 89
imp 17158 121
imp 17153 17159
spec 4445 12598 4446
spec 17160 59 17161
= 5 12598
imp 1476 121
spec 110 5 1672
spec 17164 12598 17165
= 1 5026
refl 12598
law 17168
subst 17167 12598 5 7220 17169
mp 17163 17166 17170
mp 17149 17162 17171
= 17154 148
imp 17173 89
all 17174
imp 17175 89
imp 309 17176
imp 3184 17177
all 4688
= 4690 148
imp 17180 89
all 17181
imp 17182 89
imp 108 17183
imp 5572 17184
all 17185
all 17186
spec 157 5 1672
spec 17187 5 17188
spec 17179 51 17189
spec 17178 1 17190
mp 10606 17191 10608
mp 309 17192 1672
mp 17145 17172 17193
intro 17194
gen 17195
gen 17196
mp 340 17140 17197
intro 17198
+ 5061 1
= 17200 5057
imp 17201 89
all 17202
imp 17203 89
= 7548 18
imp 17205 89
all 17206
imp 17207 89
imp 17208 1757
all 17209
spec 166 5 1672
spec 17210 1 17211
spec 164 51 17212
= 169 5057
imp 17214 89
all 17215
imp 17216 89
= 17200 168
imp 17218 89
all 17219
imp 17220 89
+ 7500 1
= 17222 363
imp 17223 89
all 17224
imp 17225 89
= 17222 5
imp 17227 89
all 17228
imp 17229 89
imp 4828 17230
imp 17226 17231
+ 7536 1
= 17233 17
imp 17234 89
all 17235
imp 17236 89
= 17233 5
imp 17238 89
all 17239
imp 17240 89
imp 108 17241
imp 17237 17242
all 17243
spec 125 5057 1672
spec 17244 6 17245
spec 17232 15116 17246
= 5057 6
imp 5063 17230
spec 110 5057 1672
spec 17249 6 17250
subst 16880 6 5016 5080 16882
subst 5063 5016 6 17252 5060
mp 17248 17251 17253
mp 17221 17247 17254
= 7 5057
imp 17256 89
all 17257
imp 17258 89
imp 186 4828
imp 5581 17260
spec 8304 193 8305
spec 17261 15116 17262
mp 173 17263 1672
= 193 15116
imp 15115 186
spec 110 193 1672
spec 17266 15116 17267
subst 15119 15116 296 15118 15132
subst 15115 296 15116 17269 15134
mp 17265 17268 17270
mp 17259 17264 17271
mp 17217 17255 17272
mp 17204 17213 17273
intro 17274
gen 17275
gen 17276
mp 333 17199 17277
intro 17278
= 5046 413
imp 17280 89
all 17281
imp 17282 89
* 112 64
= 17284 69
spec 17281 64 1672
* 127 4903
= 17287 1
* 318 5
* 1469 17
= 17290 5394
refl 17289
law 17292
subst 17291 318 17 1672 17293
= 1 17290
spec 7421 5 7427
subst 17295 17289 17284 17296 17293
subst 17288 17289 69 17294 17297
mp 17285 17286 17298
intro 17299
mp 17283 1672 17300
intro 17301
gen 17302
mp 321 1672 17303
intro 17304
dne 17305
intro 17306
gen 17307
gen 17308
gen 17309
mp 330 17279 17310
intro 17311
+ 14674 1
= 17313 69
imp 17314 89
all 17315
imp 17316 89
= 296 14674
imp 17318 89
all 17319
imp 17320 89
= 17313 5
imp 17322 89
all 17323
imp 17324 89
imp 17325 309
imp 17321 17326
spec 2770 14674 2771
spec 17327 59 17328
= 51 14674
= 51 1
imp 17331 309
spec 110 51 1672
spec 17332 14674 17333
= 1 14674
refl 14674
law 17336
subst 17335 14674 51 14689 17337
mp 17330 17334 17338
mp 17321 17329 17339
= 17313 148
imp 17341 89
all 17342
imp 17343 89
imp 309 17344
imp 553 17345
= 12140 1469
imp 17347 89
all 17348
imp 17349 89
imp 108 17350
imp 424 17351
all 17352
spec 12155 5 12156
spec 17353 51 17354
spec 17346 1 17355
mp 305 17356 1672
mp 309 17357 1672
mp 17317 17340 17358
intro 17359
intro 17360
gen 17361
gen 17362
mp 317 17312 17363
intro 17364
gen 5879
mp 301 17365 17366
intro 17367
= 51 232
imp 17369 89
all 17370
imp 17371 89
imp 17372 89
imp 230 17373
imp 17374 89
= 51 251
imp 17376 89
all 17377
imp 17378 89
imp 17379 89
imp 249 17380
imp 17381 89
s 959
+ 17383 1
= 17384 265
imp 17385 89
all 17386
imp 17387 89
+ 270 959
= 51 17389
imp 17390 89
all 17391
imp 17392 89
imp 17393 89
imp 17388 17394
imp 17395 89
imp 17382 17396
imp 243 17397
all 17398
all 17399
imp 17375 89
imp 17400 17401
imp 17402 89
imp 17403 89
imp 17375 17404
imp 17405 89
imp 17406 89
all 17407
imp 17408 89
spec 292 51 1672
s 14674
= 224 17411
imp 17412 89
all 17413
imp 17414 89
* 1 17411
+ 17416 51
= 51 17417
imp 17418 89
all 17419
imp 17420 89
imp 17421 89
imp 17415 17422
imp 17423 89
* 168 51
s 17425
= 7 17426
imp 17427 89
all 17428
imp 17429 89
* 1 17426
+ 17431 5
= 51 17432
imp 17433 89
all 17434
imp 17435 89
imp 17436 89
imp 17430 17437
imp 17438 89
s 1611
+ 17440 1
* 263 51
s 17442
= 17441 17443
imp 17444 89
all 17445
imp 17446 89
* 1 17443
+ 17448 1611
= 51 17449
imp 17450 89
all 17451
imp 17452 89
imp 17453 89
imp 17447 17454
imp 17455 89
imp 17439 17456
imp 243 17457
all 17458
all 17459
imp 17424 89
imp 17460 17461
imp 17462 89
imp 17463 89
imp 17424 17464
imp 17465 89
spec 17407 51 1672
+ 223 0
= 17468 17411
spec 17413 0 1672
= 17468 1
+ 51 51
= 1 17411
= 17411 1
= 1 17472
= 17472 1
+ 51 0
s 17477
= 17478 193
add0 51
law 17480
refl 17478
law 17482
subst 17479 17477 51 17481 17483
addS 51 0
law 17485
subst 17476 17478 223 17484 17486
refl 17472
law 17488
subst 17475 17472 223 17487 17489
= 17411 193
refl 17411
law 17492
subst 17491 14674 51 14689 17493
subst 17474 223 17472 17490 17494
subst 17473 17411 17472 17495 17493
+ 17472 0
add0 17472
law 17498
= 17468 3755
refl 17468
law 17501
subst 17500 223 17472 17490 17502
subst 17471 17497 17472 17499 17503
subst 17471 17472 17411 17496 17504
mp 17469 17470 17505
intro 17506
mp 17415 1672 17507
* 0 17411
+ 17509 51
= 51 17510
spec 17419 0 1672
= 1 17510
= 17510 1
+ 0 51
spec 3 51 1672
= 17510 15116
= 17509 1
* 0 17472
spec 49 17472 1672
= 17509 48
refl 17509
law 17522
subst 17521 17411 17472 17495 17523
subst 17518 17519 0 17520 17524
refl 17510
law 17526
subst 17517 17509 0 17525 17527
subst 17514 17515 51 17516 17528
subst 17513 17510 51 17529 17527
mp 17511 17512 17530
intro 17531
mp 17421 17508 17532
intro 17533
mp 17424 1672 17534
mp 17460 1672 10670
mp 17424 17536 17534
intro 17537
mp 17463 17535 17538
intro 17539
mp 17466 17467 17540
intro 17541
mp 17409 17410 17542
intro 17543
gen 17544
mp 295 17368 17545
intro 17546
imp 3329 89
spec 209 5 14386
imp 352 344
spec 206 5 1672
spec 17550 1 17551
mp 200 17552 1672
mp 204 17549 17553
spec 17164 1 17165
subst 3329 1 5 1672 3331
mp 104 17555 17556
mp 108 1672 17557
intro 17558
mp 17548 17554 17559
intro 17560
gen 17561
gen 17562
mp 222 17547 17563
intro 17564
spec 8304 1 8305
spec 14172 5 17566
spec 9572 1 9573
mp 108 17568 1672
mp 187 17569 1672
mp 186 17567 17570
mp 204 17571 1672
mp 10651 10652 17572
intro 17573
dne 17574
intro 17575
intro 17576
gen 17577
gen 17578
mp 215 17565 17579
intro 17580
mp 192 16625 1672
spec 1529 1 1672
+ 618 5
= 17584 1
= 1 133
refl 135
law 17587
subst 17586 135 17 1672 17588
subst 1417 17 135 17589 3077
= 17584 128
+ 51 5022
+ 112 193
+ 127 6
= 1 17594
= 17594 1
+ 127 5016
= 17597 1
+ 51 4983
= 17599 296
spec 12990 1 12991
refl 7527
law 17602
subst 17600 113 5022 17601 17603
+ 127 296
+ 51 128
= 17605 17606
spec 13002 51 13003
spec 17607 1 17608
subst 17598 7527 17592 17604 17609
= 17594 128
refl 17593
law 17612
subst 17611 193 296 15134 17613
subst 17596 7526 17592 17610 17614
subst 17595 17593 17592 17615 17613
+ 7474 1
+ 7524 5
= 17618 1
+ 7524 1
= 17620 17606
spec 14555 112 14556
spec 17621 1 17622
subst 17619 7527 17592 17604 17623
= 17584 13
refl 722
law 17626
subst 17625 363 7474 13576 17627
subst 17585 17617 17592 17624 17628
subst 17585 17592 17593 17616 17629
subst 17591 193 5 5919 17630
subst 17585 135 17 17590 17631
mp 1376 17583 17632
intro 17633
mp 1531 1672 17634
intro 17635
gen 17636
mp 196 17582 17637
intro 17638
dne 17639
mp 1379 1672 17640
intro 17641
= 112 113
subst 17643 0 1 3332 7258
subst 1679 25 5 1672 17644
mp 37 1672 17645
intro 17646
dne 17647
mp 1379 1672 17648
intro 17649
mp 192 17642 17650
intro 17651
dne 17652
mp 1379 1672 17653
intro 17654
gen 17655
mp 107 1672 17656
intro 17657
dne 17658
intro 17659
intro 17660
gen 17661
gen 17662
mp 211 17581 17663
intro 17664
= 8 168
imp 17666 89
all 17667
imp 17668 89
imp 915 17669
all 17670
imp 206 17671
all 17672
imp 97 89
imp 17674 1583
all 17675
ind 206
mp 97 1672 3079
intro 17678
dne 17679
intro 17680
gen 17681
mp 17676 17677 17682
= 25 363
imp 17684 89
all 17685
imp 17686 89
spec 175 1 1672
spec 174 17 17688
spec 3262 1 1672
imp 692 5556
spec 175 17 1672
spec 17691 1 17692
mp 121 17693 1672
subst 1383 193 5 5919 17694
mp 1379 1672 17695
intro 17696
mp 352 17690 17697
mp 344 17689 17698
subst 16994 193 5 5919 17699
mp 17687 1672 17700
intro 17701
gen 17702
mp 196 17582 17703
intro 17704
dne 17705
mp 17669 1672 17706
intro 17707
spec 97 6 1672
subst 16933 0 1 3332 17709
mp 17669 1672 17710
intro 17711
mp 192 17708 17712
intro 17713
dne 17714
intro 17715
gen 17716
intro 17717
gen 17718
mp 17673 17683 17719
mp 207 17665 17720
intro 17721
= 193 0
imp 17723 89
= 6 193
imp 17725 89
all 17726
imp 17727 89
imp 17724 17728
imp 198 17729
all 17730
imp 1601 89
= 0 193
imp 17733 89
all 17734
imp 17735 89
imp 17732 17736
ind 198
mp 1601 1672 3055
intro 17739
dne 17740
intro 17741
mp 17737 17738 17742
= 193 193
spec 17726 1 1672
refl 193
law 17746
mp 17744 17745 17747
intro 17748
intro 17749
intro 17750
gen 17751
mp 17731 17743 17752
mp 199 17722 17753
intro 17754
mp 186 17567 1672
spec 110 1 1672
spec 109 5 17757
subst 1436 5 1 1672 3445
mp 3329 17758 17759
mp 204 17756 17760
mp 10651 10652 17761
intro 17762
intro 17763
gen 17764
gen 17765
mp 190 17755 17766
intro 17767
nz 1
law 17769
+ 5 193
= 17771 5064
+ 1 6
= 17773 3755
= 6 0
imp 17774 17775
+ 1 168
= 17777 13
= 168 5
imp 17778 17779
all 17780
spec 46 193 1672
spec 17781 0 17782
spec 17776 5 17783
+ 17 6
= 17785 1
= 1 5066
refl 5064
law 17788
subst 17787 5064 5 5070 17789
subst 15091 5 5064 17790 1672
+ 17 5016
= 17792 1
+ 17 296
= 17794 15100
spec 12844 51 12845
spec 17795 1 17796
subst 17793 14032 15088 15098 17797
= 17785 25
refl 17771
law 17800
subst 17799 193 296 15134 17801
subst 17786 14031 15088 17798 17802
subst 17786 15088 7 15110 17803
subst 17786 7 5064 17791 17804
mp 17772 17784 17805
mp 17723 17770 17806
mp 89 1672 17807
intro 17808
gen 17809
mp 179 1672 17810
intro 17811
dne 17812
intro 17813
gen 17814
mp 182 17768 17815
intro 17816
spec 5579 1 1672
= 5163 193
subst 8849 25 5 1672 8852
subst 1436 5 25 17820 3445
= 5163 1
+ 51 42
s 25
= 1 5164
= 5164 1
+ 42 51
+ 8791 51
= 17828 1
+ 1 5018
spec 14033 17 14035
+ 1 5061
+ 5 7500
= 17833 8
refl 17832
law 17835
subst 17834 5061 5018 7499 17836
= 8792 12842
spec 22 17 12548
spec 17838 51 17839
subst 17829 17832 17830 17837 17840
subst 17829 17830 17823 17831 17841
s 42
= 1 17828
+ 42 0
s 17845
+ 8791 0
s 17847
= 17848 193
add0 42
law 17850
refl 17846
law 17852
subst 17849 17845 42 17851 17853
addS 42 0
law 17855
subst 17829 17846 17843 17854 17856
refl 17827
law 17858
subst 17844 17827 17843 17857 17859
= 5164 193
refl 17824
law 17862
subst 17861 25 42 8850 17863
subst 17826 17843 17827 17860 17864
subst 17826 17827 17823 17842 17865
subst 17825 17824 17823 17866 17863
+ 7474 5
= 17868 1
+ 51 135
= 17870 296
refl 15100
law 17872
subst 17871 25 42 8850 17873
= 17617 7527
spec 14555 17 14556
spec 17875 1 17876
subst 17869 15100 17823 17874 17877
= 5163 13
refl 169
law 17880
subst 17879 168 5018 7514 17881
subst 17822 15099 17823 17878 17882
subst 17822 17823 17824 17867 17883
subst 17819 25 5 17821 17884
mp 170 17818 17885
intro 17886
mp 5581 1672 17887
intro 17888
gen 17889
mp 107 1672 17890
intro 17891
dne 17892
intro 17893
gen 17894
gen 17895
mp 176 17817 17896
intro 17897
spec 130 1 1672
+ 113 5
= 17900 18
= 7548 113
= 4983 112
imp 17902 17903
= 10125 8
= 10124 5
imp 17905 17906
all 17907
spec 40 113 1672
spec 17908 17 17909
spec 17904 5 17910
+ 4983 17
= 17912 1
+ 1 8791
+ 133 5
= 1 17915
= 17915 1
+ 7468 5
= 17918 1
+ 5 5022
spec 32 112 12860
+ 17 4983
= 17922 25
refl 12842
law 17924
subst 17923 113 5022 17601 17925
+ 17 128
= 8814 17927
spec 12506 112 12507
spec 17928 1 17929
subst 17919 12842 17920 17926 17930
subst 17919 17920 17914 17921 17931
= 17915 13
spec 12990 5 12991
refl 159
law 17935
subst 17933 135 8791 17934 17936
subst 17917 8792 17914 17932 17937
subst 17916 159 17914 17938 17936
+ 5022 5
+ 5 127
+ 17941 17
= 17942 1
+ 1 135
+ 5 133
= 17945 8
refl 17944
law 17947
subst 17946 135 8791 17934 17948
+ 17941 1
= 17950 7530
spec 22 112 12548
spec 17951 5 17952
subst 17943 17944 17914 17949 17953
= 17912 42
refl 17900
law 17956
subst 17955 113 5022 17601 17957
subst 17913 17940 17914 17954 17958
subst 17913 17914 159 17939 17959
subst 17913 159 18 1672 17960
mp 17901 17911 17961
mp 114 17899 17962
intro 17963
mp 132 1672 17964
intro 17965
gen 17966
mp 162 1672 17967
intro 17968
dne 17969
intro 17970
gen 17971
gen 17972
gen 17973
mp 167 17898 17974
intro 17975
= 3841 146
imp 17977 89
all 17978
imp 17979 89
+ 7323 1
= 17981 1180
imp 17982 89
all 17983
imp 17984 89
+ 1611 5046
+ 1180 17986
= 17987 146
spec 17983 17986 1672
+ 9114 64
+ 7323 17990
= 17991 1100
= 1 12394
refl 535
law 17994
subst 17993 535 127 1672 17995
subst 5294 127 535 17996 5702
* 12394 5
+ 9114 17998
+ 7323 17999
* 12394 1
= 18000 18001
= 1 4983
refl 113
law 18004
subst 18003 113 17 1672 18005
subst 1417 17 113 18006 3077
= 18000 1
+ 1611 854
+ 5755 18009
+ 64 18010
* 535 113
* 12394 4983
= 1 18013
= 18013 1
+ 5 259
* 18016 5022
+ 17 572
* 18018 17941
= 18019 1
+ 64 1611
+ 5755 854
+ 18021 18022
+ 4903 9114
+ 995 9022
+ 18024 18025
= 18026 1
+ 1611 18022
+ 64 18028
+ 9114 18025
+ 4903 18030
= 18031 4914
+ 9114 6103
+ 995 14540
= 18033 18034
spec 15540 5755 15541
spec 18035 854 18036
refl 18029
law 18038
subst 18032 18028 18010 18037 18039
+ 18024 1
+ 4903 14540
= 18041 18042
spec 13361 1611 13362
spec 18043 18022 18044
subst 18027 18029 18011 18040 18045
* 5 5022
* 259 5022
+ 18047 18048
* 17 17941
* 572 17941
+ 18050 18051
= 18052 1
+ 18021 18048
+ 18024 18051
= 18055 18041
= 18051 1
+ 2102 1180
+ 1855 7323
= 18059 1
+ 5755 1180
+ 995 7323
= 18062 6103
spec 13073 112 13074
refl 18061
law 18065
subst 18063 1180 854 18064 18066
+ 1 7323
= 18059 18068
refl 18058
law 18070
subst 18069 2102 5755 13075 18071
subst 18060 18061 18022 18067 18072
* 572 8
+ 1855 13072
= 18074 18075
* 579 8
+ 2681 15684
= 18077 18078
all 18079
spec 74 259 1672
spec 18080 1 18081
spec 18076 112 18082
subst 18057 18058 18022 18073 18083
refl 18054
law 18085
subst 18056 18048 18022 18084 18086
+ 1 18051
= 18052 18088
= 18050 1
+ 59 1611
+ 69 9114
= 18092 15377
refl 18091
law 18094
subst 18093 59 64 14596 18095
spec 12614 1 12615
spec 72 112 18097
subst 18090 18091 18021 18096 18098
refl 18049
law 18100
subst 18089 18047 18021 18099 18101
subst 18053 18054 18023 18087 18102
* 18018 1
+ 70 13072
= 18104 18105
* 135 1
+ 318 59
= 18107 18108
all 18109
spec 80 5 1672
spec 18110 259 18111
spec 18106 5022 18112
subst 18020 18049 18023 18103 18113
subst 18020 18023 18011 18046 18114
* 18016 113
* 18018 4983
= 18117 18104
refl 18116
law 18119
subst 18118 113 5022 17601 18120
* 1 4983
= 18013 18122
spec 12706 5 12707
refl 18012
law 18125
subst 18123 535 18016 18124 18126
subst 18015 18116 18017 18121 18127
subst 18015 18017 18011 18115 18128
subst 18014 18012 18011 18129 18126
+ 5755 1611
+ 64 18131
+ 854 18132
+ 995 9114
+ 4903 18134
+ 9022 18135
= 18136 1
+ 854 18131
+ 64 18138
+ 9022 18134
+ 4903 18140
= 18141 4914
= 18140 1
+ 854 1611
+ 5755 18144
+ 9022 9114
+ 995 18146
= 18147 6103
+ 9022 1
+ 1 9022
= 18149 18150
spec 15 854 1672
spec 18151 1611 18152
refl 18145
law 18154
subst 18148 18144 18009 18153 18155
+ 9022 6103
+ 995 18149
= 18157 18158
+ 9049 8
+ 9049 1
+ 5 18161
= 18160 18162
all 18163
spec 34 854 1672
spec 18164 5755 18165
spec 18159 1611 18166
subst 18143 18145 18010 18156 18167
refl 18139
law 18169
subst 18142 18138 18010 18168 18170
+ 9022 4914
+ 4903 18149
= 18172 18173
spec 18164 64 18165
spec 18174 18131 18175
subst 18137 18139 18011 18171 18176
* 535 1
+ 1611 18178
+ 854 18179
+ 9022 17999
= 18181 18149
= 17999 1
+ 64 5755
+ 1611 18184
+ 4903 995
+ 9114 18186
= 18187 1
+ 1611 5755
+ 64 18189
+ 9114 995
+ 4903 18191
= 18192 4914
spec 15378 5755 15379
refl 18190
law 18195
subst 18193 18189 18131 18194 18196
+ 9114 4914
= 18198 18042
spec 15540 64 15541
spec 18199 5755 18200
subst 18188 18190 18132 18197 18201
= 17999 14540
= 17998 1
* 18016 1
* 18018 5
= 18206 1
+ 59 2102
+ 69 1855
= 18209 1
+ 64 2102
+ 4903 1855
= 18212 4914
refl 18211
law 18214
subst 18213 2102 5755 13075 18215
= 18209 13079
refl 18208
law 18218
subst 18217 59 64 14596 18219
subst 18210 18211 18184 18216 18220
spec 18106 1 18112
subst 18207 18208 18184 18221 18222
= 17998 64
refl 18178
law 18225
subst 18224 535 18016 18124 18226
subst 18204 18205 18184 18223 18227
refl 18179
law 18229
subst 18203 18178 18184 18228 18230
subst 18183 18185 18132 18202 18231
refl 18180
law 18233
subst 18182 18179 18132 18232 18234
+ 1 17999
= 18000 18236
+ 1180 18179
refl 18238
law 18239
subst 18237 1180 854 18064 18240
subst 18008 18180 18133 18235 18241
subst 18008 18133 18011 18177 18242
subst 18008 18011 18012 18130 18243
subst 18002 113 17 18007 18244
subst 17992 535 127 17997 18245
mp 17988 17989 18246
intro 18247
mp 17985 1672 18248
intro 18249
gen 18250
mp 116 1672 18251
intro 18252
dne 18253
mp 17980 1672 18254
intro 18255
gen 18256
mp 131 1672 18257
intro 18258
dne 18259
intro 18260
intro 18261
gen 18262
gen 18263
gen 18264
gen 18265
mp 158 17976 18266
intro 18267
= 8866 133
imp 18269 89
all 18270
imp 18271 89
+ 1183 1
= 18273 5132
imp 18274 89
all 18275
imp 18276 89
+ 5132 8
= 18278 133
spec 18275 8 1672
+ 1183 18
= 18281 5022
+ 12394 1
= 18281 18283
= 18281 1
+ 5 7521
+ 1 18286
+ 535 113
+ 12394 4983
= 1 18289
= 18289 1
+ 18016 5022
+ 18018 17941
= 18293 1
+ 1 7521
+ 5 18295
spec 32 7521 12860
+ 259 5022
+ 5 18298
+ 572 17941
+ 17 18300
= 18301 25
= 18300 1
+ 1 5132
+ 5 1183
= 18305 8
spec 12706 112 12707
refl 18304
law 18308
subst 18306 5132 7521 18307 18309
+ 579 8
+ 5 1764
= 18311 18312
all 18313
spec 34 259 1672
spec 18314 1 18315
spec 7491 112 18316
subst 18303 18304 18295 18310 18317
refl 18299
law 18319
subst 18302 18298 18295 18318 18320
+ 18018 1
+ 17 1833
= 18322 18323
spec 12506 259 12507
spec 18324 5022 18325
subst 18294 18299 18296 18321 18326
subst 18294 18296 18287 18297 18327
+ 18016 113
+ 18018 4983
= 18330 18322
refl 18329
law 18332
subst 18331 113 5022 17601 18333
+ 1 4983
= 18289 18335
refl 18288
law 18337
subst 18336 535 18016 18124 18338
subst 18291 18329 18292 18334 18339
subst 18291 18292 18287 18328 18340
subst 18290 18288 18287 18341 18338
+ 7521 13
+ 127 572
+ 18344 8829
= 18345 1
+ 1 18016
+ 112 18347
+ 5 18018
+ 127 18349
= 18350 1
+ 112 18016
+ 1 18352
+ 127 18018
+ 5 18354
= 18355 8
+ 127 25
= 18357 17927
spec 13002 5 13003
spec 18358 259 18359
refl 18353
law 18361
subst 18356 18352 18286 18360 18362
spec 7531 18016 13010
subst 18351 18353 18287 18363 18364
+ 259 13
+ 112 18366
+ 572 8829
+ 127 18368
= 18369 128
= 18368 1
+ 1 535
+ 5 12394
= 18373 8
refl 18372
law 18375
subst 18374 535 18016 18124 18376
spec 7491 5 18316
subst 18371 18372 18347 18377 18378
refl 18367
law 18380
subst 18370 18366 18347 18379 18381
+ 18344 1
+ 127 1833
= 18383 18384
+ 535 1
= 18386 12999
all 18387
spec 23 112 1672
spec 18388 259 18389
spec 18385 13 18390
subst 18346 18367 18348 18382 18391
subst 18346 18348 18287 18365 18392
+ 7521 8
+ 18344 18
= 18395 18383
refl 18394
law 18397
subst 18396 8 13 12802 18398
+ 1 18
= 18281 18400
refl 18278
law 18402
subst 18401 5132 7521 18307 18403
subst 18285 18394 18343 18399 18404
subst 18285 18343 18287 18393 18405
subst 18285 18287 18288 18342 18406
subst 18284 113 17 18007 18407
subst 18282 535 127 17997 18408
mp 18279 18280 18409
intro 18410
mp 18277 1672 18411
intro 18412
gen 18413
mp 116 1672 18414
intro 18415
dne 18416
mp 18272 1672 18417
intro 18418
gen 18419
mp 131 1672 18420
intro 18421
dne 18422
intro 18423
intro 18424
gen 18425
gen 18426
gen 18427
gen 18428
mp 145 18268 18429
intro 18430
= 7529 17
spec 5570 8 1672
+ 259 18
= 18434 1
= 18434 13
= 1 10124
subst 18437 4983 112 1672 10249
refl 112
law 18439
subst 5237 112 4983 18438 18440
+ 1 17941
+ 10124 5
= 1 18443
= 18443 1
+ 10411 5
= 18446 1
+ 5 5688
spec 32 127 12860
+ 17 535
= 18450 25
spec 7480 1 7481
refl 7530
law 18453
subst 18451 128 5688 18452 18454
+ 10411 1
+ 17 1297
= 18456 18457
spec 12506 127 12507
spec 18458 1 18459
subst 18447 7530 18448 18455 18460
subst 18447 18448 18442 18449 18461
= 18443 13
spec 7480 5 7481
refl 7548
law 18465
subst 18463 4983 17941 18464 18466
subst 18445 17950 18442 18462 18467
subst 18444 7548 18442 18468 18466
+ 127 13
+ 259 8829
= 18471 1
+ 5 10124
= 18473 8
refl 18335
law 18475
subst 18474 4983 17941 18464 18476
spec 7492 1 7493
spec 13001 5 18478
subst 18472 18335 18442 18477 18479
= 18434 1297
refl 7529
law 18482
subst 18481 8 13 12802 18483
subst 18435 18470 18442 18480 18484
subst 18435 18442 7548 18469 18485
subst 18436 4983 112 18441 18486
subst 18435 113 17 18007 18487
mp 18432 18433 18488
intro 18489
mp 5572 1672 18490
intro 18491
gen 18492
mp 116 1672 18493
intro 18494
dne 18495
mp 1757 1672 18496
intro 18497
gen 18498
mp 116 1672 18499
intro 18500
dne 18501
intro 18502
intro 18503
gen 18504
gen 18505
gen 18506
mp 126 18431 18507
intro 18508
= 5064 1
spec 106 0 1672
= 5066 1
subst 18512 5 1 1672 5070
mp 18510 18511 18513
intro 18514
intro 18515
gen 18516
gen 18517
mp 111 18509 18518
intro 18519
= 15116 193
spec 100 51 1672
= 1 6
subst 18523 193 296 15134 17747
subst 15120 296 193 18524 15118
mp 18521 18522 18525
intro 18526
gen 18527
mp 103 18520 18528
intro 18529
spec 95 1 1672
mp 3 18531 5390
intro 18532
gen 18533
mp 98 18530 18534
intro 18535
= 3755 1
spec 90 0 1672
mp 18537 18538 15124
intro 18539
gen 18540
mp 93 18536 18541
intro 18542
* 69 193
* 5 193
* 17 18545
= 18544 18546
imp 84 18547
all 18548
* 59 0
* 1 0
* 5 18551
= 18550 18552
ind 84
* 69 0
= 18555 1
= 3669 70
= 1 3742
mul0 1
law 18559
refl 18551
law 18561
subst 18558 18551 0 18560 18562
refl 3742
law 18564
subst 18557 0 18551 18563 18565
= 1 3669
subst 18567 3742 0 3758 18565
subst 2973 3742 18552 18566 18568
mul0 59
law 18570
subst 18556 0 18552 18569 18571
mp 18553 18554 18572
* 413 6
= 18574 1
+ 82 69
* 413 5
+ 18577 413
= 18578 1
+ 83 69
+ 15790 413
= 18581 1
+ 59 5
* 17 18583
+ 69 17
* 112 18585
= 18586 318
= 1 1544
mulS 5 1
law 18589
refl 18545
law 18591
subst 18588 18545 18583 18590 18592
refl 18584
law 18594
subst 18587 18583 18545 18593 18595
= 1 18586
* 112 1403
+ 15790 318
= 18598 18599
spec 5049 59 5050
spec 18600 5 18601
subst 18597 18584 18580 18602 18595
subst 18582 18584 18546 18596 18603
= 18578 5035
refl 18576
law 18606
subst 18605 82 83 1672 18607
subst 18579 18580 18546 18604 18608
mulS 69 1
law 18610
subst 18575 18576 18546 18609 18611
intro 18612
gen 18613
mp 18549 18573 18614
gen 18615
gen 18616
mp 87 18543 18617
intro 18618
* 4990 5
= 18620 1
* 1 18
* 5 4990
= 18623 1
+ 5394 64
+ 1611 4903
= 18626 1
+ 70 64
+ 148 4903
= 18629 1554
spec 66 1 1672
spec 65 5 18631
refl 18628
law 18633
subst 18630 64 59 18632 18634
= 18626 4904
spec 65 17 18631
refl 18625
law 18638
subst 18636 5394 70 18637 18639
subst 18627 18628 77 18635 18640
* 5 113
+ 1611 59
= 18642 18643
spec 73 17 12650
spec 18644 5 18645
subst 18624 18625 77 18641 18646
* 4990 1
* 1 4990
= 18648 18649
spec 66 18 1672
spec 18650 1 18651
subst 18621 18622 77 18647 18652
gen 18653
gen 18654
gen 18655
mp 81 18619 18656
intro 18657
* 17 17771
* 17 193
+ 69 18660
= 18659 18661
imp 72 18662
all 18663
* 5 3755
+ 59 3742
= 18665 18666
ind 72
* 17 5064
= 18669 1
= 69 1
+ 59 0
+ 69 0
= 18673 1403
refl 18672
law 18675
subst 18674 0 3742 18568 18676
= 1 18673
add0 59
law 18679
subst 18678 18672 59 18680 18676
subst 18671 18672 18666 18677 18681
= 18669 70
refl 18665
law 18684
subst 18683 3755 1 15124 18685
subst 18670 59 18666 18682 18686
mp 18667 18668 18687
* 112 17785
= 18689 1
* 17 9
s 18
* 112 18692
= 18693 1
+ 68 17
* 112 18
+ 18696 112
= 18697 1
+ 71 17
+ 413 148
+ 18700 112
= 18701 1
+ 70 17
+ 69 18703
+ 148 112
+ 413 18705
= 18706 1493
* 112 6
= 1 18708
mulS 17 1
law 18710
refl 18660
law 18712
subst 18709 18660 18703 18711 18713
refl 18704
law 18715
subst 18707 18703 18660 18714 18716
+ 18700 1
+ 413 1554
= 18718 18719
+ 3827 1
+ 1459 8
= 18721 18722
all 18723
spec 23 69 1672
spec 18724 70 18725
spec 18720 17 18726
subst 18702 18704 18661 18717 18727
= 18697 5022
refl 18695
law 18730
subst 18729 68 71 1672 18731
subst 18698 18699 18661 18728 18732
mulS 17 8
law 18734
subst 18694 18695 18661 18733 18735
= 18689 318
addS 5 1
law 18738
refl 18659
law 18740
subst 18737 17771 9 18739 18741
subst 18690 18691 18661 18736 18742
intro 18743
gen 18744
mp 18664 18688 18745
gen 18746
gen 18747
mp 75 18658 18748
intro 18749
= 18545 16643
imp 65 18751
all 18752
= 18551 48
ind 65
= 3742 1
= 1 5392
spec 49 1 1672
refl 48
law 18759
subst 18757 48 0 18758 18760
subst 18756 0 48 18761 18560
mp 18754 18755 18762
= 1544 1
= 18585 1
+ 64 5
* 6 17
= 1 18767
spec 62 1 1672
spec 61 5 18769
refl 16643
law 18771
subst 18768 16643 18766 18770 18772
= 18585 42
refl 18583
law 18775
subst 18774 59 64 1672 18776
subst 18765 18766 16643 18773 18777
subst 18764 18583 16643 18778 18590
intro 18779
gen 18780
mp 18753 18763 18781
gen 18782
mp 67 18750 18783
intro 18784
* 6 193
+ 18545 193
= 18786 18787
imp 61 18788
all 18789
+ 18551 0
= 16761 18791
ind 61
= 16765 1
= 1 3743
add0 18551
law 18796
refl 18791
law 18798
subst 18795 18791 18551 18797 18799
subst 2973 18551 18791 18800 18563
subst 18794 0 18791 18801 16769
mp 18792 18793 18802
* 168 6
= 18804 1
+ 5594 168
= 18806 1
+ 60 6
+ 69 5
+ 18809 168
= 18810 1
+ 60 5
s 18812
+ 18809 17
s 18814
= 18815 1
+ 18583 1
s 18817
+ 18585 5
s 18819
= 18820 1
+ 18583 193
+ 18585 6
= 18823 17773
refl 18822
law 18825
subst 18824 18583 18545 18593 18826
= 1 18823
addS 18583 1
law 18829
subst 18828 18822 18818 18830 18826
subst 18821 18822 18787 18827 18831
= 18815 193
+ 18809 1
+ 1403 5
= 18834 18835
+ 505 1
+ 1493 5
= 18837 18838
all 18839
spec 29 59 1672
spec 18840 1 18841
spec 18836 5 18842
refl 18813
law 18844
subst 18833 18812 18817 18843 18845
subst 18816 18818 18787 18832 18846
addS 60 5
law 18848
subst 18811 18813 18787 18847 18849
= 18806 17777
subst 18851 58 60 1672 16887
subst 18807 18808 18787 18850 18852
mulS 6 1
law 18854
subst 18805 16885 18787 18853 18855
intro 18856
gen 18857
mp 18790 18803 18858
gen 18859
mp 63 18785 18860
intro 18861
* 51 193
= 18863 193
imp 56 18864
all 18865
* 51 0
= 18867 0
ind 56
mul0 51
law 18870
mp 18868 18869 18871
* 51 6
= 18873 1
+ 55 51
+ 225 51
= 18876 1
+ 55 0
s 18878
+ 225 0
s 18880
= 18881 1
s 55
= 226 193
refl 18883
law 18885
subst 18884 55 1 1672 18886
= 18881 193
add0 55
law 18889
refl 18879
law 18891
subst 18888 18878 55 18890 18892
subst 18882 18883 193 18887 18893
addS 55 0
law 18895
subst 18877 18879 193 18894 18896
mulS 51 1
law 18898
subst 18874 18875 193 18897 18899
intro 18900
gen 18901
mp 18866 18872 18902
mp 57 18862 18903
intro 18904
= 12598 1
+ 18551 1
+ 3742 5
= 18908 1
= 18908 13
refl 18907
law 18911
subst 18910 18551 0 18560 18912
subst 18909 2 1 5390 18913
mulS 1 0
law 18915
subst 18906 18907 1 18914 18916
gen 18917
mp 54 18905 18918
intro 18919
* 0 193
= 18921 0
imp 49 18922
all 18923
* 0 0
= 18925 0
ind 49
mul0 0
law 18928
mp 18926 18927 18929
* 0 6
= 18931 1
+ 48 0
+ 5392 0
= 18934 1
add0 48
law 18936
subst 18935 48 0 1672 18937
mulS 0 1
law 18939
subst 18932 18933 0 18938 18940
intro 18941
gen 18942
mp 18924 18930 18943
mp 50 18920 18944
intro 18945
= 113 25
imp 18947 3825
= 128 8
imp 18949 5443
all 18950
spec 40 17 1672
spec 18951 5 18952
spec 18948 1 18953
= 135 1
spec 14 5 15117
subst 8845 13 8 18956 1672
subst 18955 42 8 18957 8850
mp 36 18954 18958
intro 18959
gen 18960
gen 18961
gen 18962
mp 47 18946 18963
intro 18964
+ 17 193
= 18966 17771
imp 18967 37
imp 38 18968
all 18969
= 5064 3755
imp 18971 104
ind 38
subst 18512 3755 1 15124 1672
subst 1476 5064 1 18974 17790
intro 18975
mp 18972 18973 18976
= 17824 9
inj 25 8
law 18979
+ 112 6
= 18981 1
subst 18982 17771 9 18739 1672
= 1 18981
addS 17 1
law 18985
refl 18966
law 18987
subst 18984 18966 17824 18986 18988
subst 17826 18966 9 18983 18989
mp 18978 18980 18990
mp 36 1672 18991
intro 18992
intro 18993
gen 18994
mp 18970 18977 18995
gen 18996
gen 18997
mp 41 18965 18998
intro 18999
+ 112 18
= 19001 1
+ 4990 5
= 19003 1
+ 8829 1
+ 8793 1
= 19006 13278
spec 12506 17 12507
spec 19007 1 19008
= 19003 13
refl 19
law 19011
subst 19010 18 8829 8886 19012
subst 19004 19005 31 19009 19013
= 1 19003
+ 4990 1
= 19016 13277
spec 7550 5 7551
spec 19017 1 19018
subst 19015 19 20 19019 19012
subst 19002 19 31 19014 19020
gen 19021
gen 19022
gen 19023
mp 35 19000 19024
intro 19025
+ 17 13
+ 135 17
= 1 19028
spec 7550 1 7551
spec 12505 5 19030
refl 26
law 19032
subst 19029 26 19027 19031 19033
= 19001 113
refl 20
law 19036
subst 19035 8 13 12802 19037
subst 19002 19027 26 19034 19038
subst 19004 20 26 19039 19019
gen 19040
gen 19041
gen 19042
mp 30 19026 19043
intro 19044
+ 18 193
+ 17 17771
= 19046 19047
imp 21 19048
all 19049
+ 8 0
+ 5 3755
= 19051 19052
ind 21
+ 18 0
= 19055 1
= 18 25
= 1 5064
refl 3755
law 19059
subst 19058 3755 1 15124 19060
refl 8
law 19062
subst 19057 1 3755 19061 19063
add0 8
law 19065
subst 19056 8 19052 19064 19066
mp 19053 19054 19067
+ 4990 6
= 19069 1
s 19
s 19003
= 19072 1
s 20
s 19001
= 19075 1
+ 17 9
+ 112 18692
= 19078 113
= 1 17785
subst 19080 17771 9 18739 17801
refl 19077
law 19082
subst 19079 9 17771 19081 19083
= 1 19078
addS 17 8
law 19086
subst 19085 19077 19074 19087 19083
subst 19076 19077 19047 19084 19088
= 19072 193
refl 19071
law 19091
subst 19090 19 20 1672 19092
subst 19073 19074 19047 19089 19093
addS 18 1
law 19095
subst 19070 19071 19047 19094 19096
intro 19097
gen 19098
mp 19050 19068 19099
gen 19100
gen 19101
mp 24 19045 19102
intro 19103
= 17771 15083
imp 14 19105
all 19106
= 3755 2
ind 14
+ 0 5
= 1 19110
refl 2
law 19112
subst 19111 2 1 5390 19113
subst 18510 1 2 19114 15124
mp 19108 19109 19115
= 18692 1
s 13
= 1 15086
spec 11 1 1672
spec 10 5 19120
subst 19119 15083 19118 19121 15136
= 18692 193
refl 9
law 19124
subst 19123 8 13 1672 19125
subst 19117 19118 15083 19122 19126
subst 17786 9 15083 19127 18739
intro 19128
gen 19129
mp 19107 19116 19130
gen 19131
mp 16 19104 19132
intro 19133
+ 6 193
s 17771
= 19135 19136
imp 10 19137
all 19138
+ 193 0
= 19140 15121
ind 10
+ 6 0
= 19143 1
subst 17725 1 3755 19061 17747
add0 193
law 19146
subst 19144 193 15121 19145 19147
mp 19141 19142 19148
+ 168 6
= 19150 1
s 7
s 15089
= 19153 1
s 9
s 18692
= 19156 193
refl 19155
law 19158
subst 19157 9 17771 19081 19159
= 19153 193
refl 19152
law 19162
subst 19161 7 9 1672 19163
subst 19154 19155 19136 19160 19164
addS 6 1
law 19166
subst 19151 19152 19136 19165 19167
intro 19168
gen 19169
mp 19139 19149 19170
gen 19171
mp 12 19134 19172
intro 19173
+ 0 193
= 19175 193
imp 3 19176
all 19177
= 3752 0
ind 3
mp 19179 19180 3754
+ 0 6
= 19182 1
s 2
s 19110
= 19185 193
refl 19184
law 19187
subst 19186 2 1 1672 19188
addS 0 1
law 19190
subst 19183 19184 193 19189 19191
intro 19192
gen 19193
mp 19178 19181 19194
mp 4 19174 19195"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 10
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 10 result10
    (link Peanis.Theory.pa target part10.rest 4 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n3) → False)) → False) → ((((n3 * n4) + n8) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n4 = 0) → (n5 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n4) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((n8 + n9) = n4) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (n8 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n1 = 0) → (n6 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n1) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((n8 + n9) = n1) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n1) + n9) = (n8 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, (((n2 + n8) = n6) → False)) → False) → ((n2 + n7) = n6)) → ((((∀ n8 : Nat, (((n6 + n8) = n2) → False)) → False) → (n7 = 0)) → False)) → False) → (n5 = n7)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n3)) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n3)) ∧ (((n3 * n4) + n8) = n1))))) → ((((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n4 = 0) → (n5 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n4)) → (∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ ((∃ n9 : Nat, ((n8 + n9) = n4)) ∧ (∃ n9 : Nat, (((Nat.succ n4) + n9) = (n8 * n0)))))))))) → ((((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n1 = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n1)) → (∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))))))) ∧ ((∃ n9 : Nat, ((n8 + n9) = n1)) ∧ (∃ n9 : Nat, (((Nat.succ n1) + n9) = (n8 * n0)))))))))) → ((((∃ n8 : Nat, ((n2 + n8) = n6)) → ((n2 + n7) = n6)) ∧ ((∃ n8 : Nat, ((n6 + n8) = n2)) → (n7 = 0))) → (n5 = n7)))))))))))))) :=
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
