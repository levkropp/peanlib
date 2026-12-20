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
z
= 0 1
bot
imp 2 3
imp 4 3
s 1
s 6
v n0
+ 7 8
v n3
= 9 10
imp 11 3
all 12
imp 13 3
= 8 1
imp 15 3
imp 16 3
imp 14 17
imp 18 3
imp 5 19
v n4
+ 21 8
= 22 6
imp 23 3
all 24
imp 25 3
imp 26 15
imp 2 15
= 9 21
imp 29 3
all 30
imp 31 3
+ 6 8
v n2
= 33 34
imp 35 3
all 36
imp 37 3
* 6 0
s 39
= 9 40
imp 41 3
all 42
imp 43 3
* 8 40
+ 45 6
= 34 46
imp 47 3
all 48
imp 49 3
imp 50 3
imp 44 51
imp 52 3
s 34
+ 54 8
v n6
= 55 56
imp 57 3
all 58
imp 59 3
s 0
+ 61 8
* 54 10
s 63
= 62 64
imp 65 3
all 66
imp 67 3
* 8 64
+ 69 0
= 21 70
imp 71 3
all 72
imp 73 3
imp 74 3
imp 68 75
imp 76 3
v n9
* 0 78
s 79
+ 80 8
s 54
* 82 10
s 83
= 81 84
imp 85 3
all 86
imp 87 3
* 8 84
+ 89 79
= 21 90
imp 91 3
all 92
imp 93 3
imp 94 3
imp 88 95
imp 96 3
imp 77 97
imp 60 98
all 99
all 100
s 10
+ 102 8
s 21
* 104 0
s 105
= 103 106
imp 107 3
all 108
imp 109 3
* 8 106
+ 111 10
= 34 112
imp 113 3
all 114
imp 115 3
imp 116 3
imp 110 117
imp 118 3
imp 119 3
imp 101 120
imp 121 3
imp 122 3
imp 53 123
imp 124 3
imp 125 3
all 126
imp 127 3
imp 128 3
all 129
imp 130 3
+ 0 8
= 132 10
imp 133 3
all 134
imp 135 3
v n5
* 0 137
= 103 138
imp 139 3
all 140
imp 141 3
imp 142 3
imp 136 143
imp 144 3
imp 145 3
imp 131 146
imp 147 3
imp 148 3
all 149
imp 150 3
imp 38 151
imp 32 152
imp 153 3
imp 28 154
imp 155 3
imp 156 3
imp 27 157
imp 158 3
= 8 34
imp 159 160
all 161
v n7
= 55 163
imp 164 3
all 165
imp 166 3
v n8
* 0 168
s 169
+ 170 8
= 171 84
imp 172 3
all 173
imp 174 3
+ 89 169
= 21 176
imp 177 3
all 178
imp 179 3
imp 180 3
imp 175 181
imp 182 3
imp 77 183
imp 167 184
all 185
all 186
s 137
* 188 0
s 189
= 103 190
imp 191 3
all 192
imp 193 3
* 8 190
+ 195 10
= 34 196
imp 197 3
all 198
imp 199 3
imp 200 3
imp 194 201
imp 202 3
imp 203 3
imp 187 204
imp 205 3
imp 206 3
imp 53 207
imp 208 3
imp 209 3
all 210
imp 211 3
imp 212 3
all 213
imp 214 3
= 132 34
imp 216 3
all 217
imp 218 3
imp 215 219
all 220
+ 163 6
= 55 222
imp 223 3
all 224
imp 225 3
imp 226 184
all 227
all 228
+ 137 6
s 230
* 231 0
s 232
= 103 233
imp 234 3
all 235
imp 236 3
* 8 233
+ 238 10
= 34 239
imp 240 3
all 241
imp 242 3
imp 243 3
imp 237 244
imp 245 3
imp 246 3
imp 229 247
imp 248 3
imp 249 3
imp 53 250
imp 251 3
imp 252 3
all 253
imp 254 3
imp 255 3
all 256
imp 257 3
= 55 0
imp 259 3
all 260
imp 261 3
imp 258 262
all 263
imp 264 3
imp 221 265
imp 266 3
imp 162 267
imp 267 162
imp 269 3
imp 268 270
imp 271 3
imp 20 272
all 273
all 274
all 275"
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
imp 296 191
imp 297 191
= 304 355
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
imp 1306 1607
imp 1608 89
imp 1609 89
imp 831 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1302 1615
imp 303 1616
imp 1617 89
imp 1602 1618
imp 1619 89
imp 1620 89
imp 1601 1621
imp 1622 89
imp 1623 191
all 1624
all 1625
= 330 17
imp 1627 89
all 1628
imp 1629 89
= 563 5
imp 1631 89
all 1632
imp 1633 89
imp 1394 1634
imp 1630 1635
imp 1578 1636
imp 945 1637
imp 1500 1638
all 1639
all 1640
all 1641
all 1642
all 1643
imp 562 956
imp 1394 1645
imp 1578 1646
imp 1500 1647
all 1648
all 1649
all 1650
all 1651
all 1652
imp 1500 1637
all 1654
all 1655
all 1656
all 1657
all 1658
imp 503 191
imp 505 191
imp 1394 571
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 499 1666
imp 495 1667
imp 1668 89
imp 1661 1669
imp 1670 89
imp 1671 89
imp 1660 1672
imp 1673 89
imp 1674 104
imp 584 1675
all 1676
all 1677
all 1678
all 1679
imp 359 383
imp 204 1681
all 1682
all 1683
all 1684
all 587
all 1686
all 1687
all 1688
imp 797 204
all 1690
+ 309 51
= 169 1692
imp 1693 89
all 1694
imp 1695 89
imp 1696 416
all 1697
all 1698
+ 252 51
s 1700
* 1701 5
s 1702
= 330 1703
imp 1704 89
all 1705
imp 1706 89
* 1 1703
+ 1708 112
= 17 1709
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
imp 1707 1714
imp 1715 89
imp 1716 89
imp 1699 1717
imp 1718 89
imp 1719 89
imp 232 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 186
all 1729
= 330 253
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 451 1735
imp 1736 89
imp 1737 89
imp 1394 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 387 1743
imp 495 1744
imp 1745 89
imp 394 1746
imp 1747 89
imp 1748 89
imp 1660 1749
imp 1750 89
= 1 17
imp 1751 1752
all 1753
imp 1730 1754
imp 1691 1755
all 1756
all 1757
all 1758
imp 1730 89
imp 1691 1760
imp 1761 89
imp 1762 1754
imp 1754 1762
hyp
imp 1751 89
all 1766
imp 1505 191
imp 399 1525
all 1769
all 1770
imp 1771 436
imp 1772 89
imp 1773 89
imp 232 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
= 330 691
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
imp 451 1787
imp 1788 89
imp 1789 89
imp 1782 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 387 1795
imp 1500 1796
imp 1797 89
imp 394 1798
imp 1799 89
imp 1800 89
imp 1768 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
spec 1336 17 1765
spec 1806 1 1807
imp 1448 1541
imp 1809 89
imp 1810 89
imp 232 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 451
all 1820
+ 400 51
= 169 1822
imp 1823 89
all 1824
imp 1825 89
imp 1826 527
all 1827
all 1828
+ 395 51
s 1830
* 1831 5
s 1832
= 330 1833
imp 1834 89
all 1835
imp 1836 89
* 1 1833
+ 1838 112
= 17 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 1837 1844
imp 1845 89
imp 1846 89
imp 1829 1847
imp 1848 89
imp 1849 89
imp 232 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
= 330 5
imp 1859 89
all 1860
imp 1861 89
imp 1858 1862
all 1863
imp 1864 89
imp 1821 1865
imp 1866 89
imp 503 505
imp 393 505
imp 1819 1738
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 387 1874
imp 495 1875
imp 1876 89
imp 1869 1877
imp 1878 89
imp 1879 89
imp 1868 1880
imp 1881 89
= 128 127
imp 1883 89
all 1884
imp 1885 89
imp 1505 1507
imp 505 1507
= 169 511
imp 1889 89
all 1890
imp 1891 89
imp 1892 1525
all 1893
all 1894
s 309
* 1896 5
s 1897
= 330 1898
imp 1899 89
all 1900
imp 1901 89
* 1 1898
+ 1903 112
= 17 1904
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 1902 1909
imp 1910 89
imp 1911 89
imp 1895 1912
imp 1913 89
imp 1914 89
imp 232 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
= 563 691
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
imp 562 1928
imp 1929 89
imp 1930 89
imp 1923 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 499 1936
imp 1500 1937
imp 1938 89
imp 1888 1939
imp 1940 89
imp 1941 89
imp 1887 1942
imp 1943 89
+ 395 1
= 1945 51
imp 1946 89
all 1947
imp 1948 89
= 127 0
imp 1949 1950
imp 1507 1950
= 217 395
imp 1953 89
all 1954
imp 1955 89
= 169 1509
imp 1957 89
all 1958
imp 1959 89
v n11
* 5 1961
s 1962
+ 1963 1
= 1964 258
imp 1965 89
all 1966
imp 1967 89
+ 263 1962
= 127 1969
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
imp 1968 1974
imp 1975 89
imp 251 1976
imp 1960 1977
all 1978
all 1979
s 400
* 1981 5
s 1982
= 330 1983
imp 1984 89
all 1985
imp 1986 89
* 1 1983
+ 1988 112
= 17 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1987 1994
imp 1995 89
imp 1996 89
imp 1980 1997
imp 1998 89
imp 1999 89
imp 232 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
= 1557 310
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 1556 2013
imp 2014 89
imp 2015 89
imp 2008 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 945 2021
imp 1956 2022
imp 2023 89
imp 1952 2024
imp 2025 89
imp 2026 89
imp 1951 2027
imp 2028 89
= 1501 252
imp 2030 89
all 2031
imp 2032 89
imp 1923 562
imp 2033 2034
imp 2029 2035
imp 945 2036
+ 309 1
= 2038 51
imp 2039 89
all 2040
imp 2041 89
= 252 0
imp 2042 2043
imp 1950 2043
= 217 309
imp 2046 89
all 2047
imp 2048 89
= 169 1961
imp 2050 89
all 2051
imp 2052 89
v n12
* 5 2054
s 2055
+ 2056 1
= 2057 258
imp 2058 89
all 2059
imp 2060 89
+ 263 2055
= 127 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
imp 2061 2067
imp 2068 89
imp 251 2069
imp 2053 2070
all 2071
all 2072
s 511
* 2074 5
s 2075
= 330 2076
imp 2077 89
all 2078
imp 2079 89
* 1 2076
+ 2081 112
= 17 2082
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
imp 2080 2087
imp 2088 89
imp 2089 89
imp 2073 2090
imp 2091 89
imp 2092 89
imp 232 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
= 8 395
imp 2102 89
all 2103
imp 2104 89
+ 748 1
= 2106 401
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 2105 2111
imp 2112 89
imp 2113 89
imp 2101 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 1487 2119
imp 2049 2120
imp 2121 89
imp 2045 2122
imp 2123 89
imp 2124 89
imp 2044 2125
imp 2126 89
= 25 395
imp 2128 89
all 2129
imp 2130 89
imp 399 1977
all 2132
all 2133
imp 2134 436
imp 2135 89
imp 2136 89
imp 232 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 1556
imp 2131 2146
imp 2127 2147
imp 1487 2148
all 2149
= 304 395
imp 2151 89
all 2152
imp 2153 89
+ 400 1
= 2155 51
imp 2156 89
all 2157
imp 2158 89
imp 2159 505
imp 2043 505
= 217 400
imp 2162 89
all 2163
imp 2164 89
v n13
* 5 2166
s 2167
+ 2168 1
= 2169 258
imp 2170 89
all 2171
imp 2172 89
+ 263 2167
= 127 2174
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 2173 2179
imp 2180 89
imp 251 2181
imp 1445 2182
all 2183
all 2184
imp 2185 1541
imp 2186 89
imp 2187 89
imp 232 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
= 8 309
imp 2197 89
all 2198
imp 2199 89
+ 1896 1
= 2201 512
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 2200 2206
imp 2207 89
imp 2208 89
imp 2196 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2154 2214
imp 2165 2215
imp 2216 89
imp 2161 2217
imp 2218 89
imp 2219 89
imp 2160 2220
imp 2221 89
imp 399 2070
all 2223
all 2224
imp 2225 436
imp 2226 89
imp 2227 89
imp 232 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2236 2105
imp 956 2237
imp 2222 2238
imp 2154 2239
all 2240
all 2241
+ 511 1
= 2243 51
imp 2244 89
all 2245
imp 2246 89
imp 2247 505
= 217 511
imp 2249 89
all 2250
imp 2251 89
v n14
* 5 2253
s 2254
+ 2255 1
= 2256 258
imp 2257 89
all 2258
imp 2259 89
+ 263 2254
= 127 2261
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
imp 2260 2266
imp 2267 89
imp 251 2268
imp 1445 2269
all 2270
all 2271
imp 2272 1541
imp 2273 89
imp 2274 89
imp 232 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
= 1557 1510
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
imp 1556 2288
imp 2289 89
imp 2290 89
imp 2283 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 945 2296
imp 2252 2297
imp 2298 89
imp 1508 2299
imp 2300 89
imp 2301 89
imp 2248 2302
imp 2303 89
imp 399 2182
all 2305
all 2306
imp 2307 436
imp 2308 89
imp 2309 89
imp 232 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 562
imp 956 2319
imp 2304 2320
imp 945 2321
all 2322
all 2323
all 2324
spec 1599 127 1765
spec 2325 17 2326
spec 2242 112 2327
spec 2150 112 2328
spec 2037 1 2329
= 0 17
imp 2331 89
= 2 112
imp 2333 89
all 2334
imp 2335 89
= 0 1
imp 2337 89
imp 2338 308
imp 97 2339
spec 210 0 1765
spec 2340 17 2341
spec 97 17 1765
mp 2336 2342 2343
imp 505 89
imp 2345 89
imp 1500 2346
imp 1507 89
imp 2348 89
= 127 1
imp 1505 393
imp 297 393
imp 510 1525
all 2353
all 2354
imp 2355 547
imp 2356 89
imp 2357 89
imp 232 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
= 304 691
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 1306 2371
imp 2372 89
imp 2373 89
imp 2366 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 1302 2379
imp 1500 2380
imp 2381 89
imp 2352 2382
imp 2383 89
imp 2384 89
imp 2351 2385
imp 2386 89
imp 1949 191
= 304 310
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
imp 1306 2393
imp 2394 89
imp 2395 89
imp 2145 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 1302 2401
imp 1956 2402
imp 2403 89
imp 1602 2404
imp 2405 89
imp 2406 89
imp 2388 2407
imp 2408 89
imp 2409 191
spec 1625 127 1765
spec 2410 5 2411
imp 1949 505
imp 191 505
imp 1445 1977
all 2415
all 2416
imp 2417 1541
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
= 169 310
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 204 2433
imp 2434 89
imp 2435 89
imp 2428 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 308 2441
imp 1956 2442
imp 2443 89
imp 2414 2444
imp 2445 89
imp 2446 89
imp 2413 2447
imp 2448 89
subst 2449 17 0 1765 1765
mp 2387 2412 2450
imp 2366 1931
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 499 2456
imp 1500 2457
imp 2458 89
imp 506 2459
imp 2460 89
imp 2461 89
imp 2351 2462
imp 2463 89
imp 1507 191
imp 2145 2016
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 945 2470
imp 1956 2471
imp 2472 89
imp 2465 2473
imp 2474 89
imp 2475 89
imp 2388 2476
imp 2477 89
= 1 127
imp 2478 2479
spec 2480 5 1765
mp 2464 2481 1765
refl 5
law 2483
subst 1752 5 112 2482 2484
subst 2350 5 0 2451 2485
mp 1507 1765 2486
intro 2487
mp 2349 1765 2488
mp 2345 1765 1765
intro 2490
intro 2491
mp 2347 2489 2492
intro 2493
dne 2494
mp 505 2495 1765
intro 2496
refl 0
law 2498
subst 191 0 17 1765 2499
mp 505 2497 2500
intro 2501
mp 2332 2344 2502
mp 499 2330 2503
mp 1944 2504 1765
spec 92 112 1765
mp 1886 2505 2506
mp 1819 2507 1765
intro 2508
gen 2509
mp 1821 1765 2510
+ 127 51
= 563 2512
imp 2513 89
all 2514
imp 2515 89
= 1557 1700
imp 2517 89
all 2518
imp 2519 89
+ 511 51
= 169 2521
imp 2522 89
all 2523
imp 2524 89
imp 2525 1525
all 2526
all 2527
s 1692
* 2529 5
s 2530
= 330 2531
imp 2532 89
all 2533
imp 2534 89
* 1 2531
+ 2536 112
= 17 2537
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
imp 2535 2542
imp 2543 89
imp 2544 89
imp 2528 2545
imp 2546 89
imp 2547 89
imp 232 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 1634
imp 2520 2557
imp 2029 2558
imp 1956 2559
= 2106 17
imp 2561 89
all 2562
imp 2563 89
= 1557 5
imp 2565 89
all 2566
imp 2567 89
imp 2145 2568
imp 2564 2569
imp 2127 2570
imp 2049 2571
all 2572
+ 112 51
= 2106 5
imp 2575 89
all 2576
imp 2577 89
imp 2236 2578
imp 1630 2579
imp 2222 2580
imp 2165 2581
all 2582
all 2583
imp 2318 1634
imp 1630 2585
imp 2304 2586
imp 2252 2587
all 2588
all 2589
all 2590
spec 1658 127 1765
spec 2591 17 2592
spec 2584 112 2593
spec 2573 2574 2594
spec 2560 1 2595
imp 1505 89
= 1945 5
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
= 7 395
imp 2603 89
all 2604
imp 2605 89
imp 2602 2606
spec 486 127 1765
spec 2607 51 2608
= 217 51
imp 2610 89
all 2611
imp 2612 89
spec 181 51 1765
imp 2601 1253
imp 1956 2615
imp 108 1253
imp 303 2617
all 2618
spec 125 216 1765
spec 2619 127 2620
spec 2616 51 2621
imp 2478 191
imp 1949 2623
imp 2042 191
= 330 401
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 451 2630
imp 2631 89
imp 2632 89
imp 2236 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 387 2638
imp 2049 2639
imp 2640 89
imp 394 2641
imp 2642 89
imp 2643 89
imp 2625 2644
imp 2645 89
imp 2646 191
imp 2042 2647
all 2648
spec 1594 127 1765
spec 2649 17 2650
spec 2624 5 2651
mp 1505 2652 1765
mp 2464 2653 1765
subst 2350 5 0 2654 2485
mp 1507 1765 2655
intro 2656
mp 2349 1765 2657
mp 1500 1765 1765
intro 2659
intro 2660
mp 2347 2658 2661
intro 2662
dne 2663
mp 1500 2622 2664
mp 1505 2665 1765
mp 2613 2614 2666
intro 2667
mp 2597 2609 2668
mp 1500 2596 2669
mp 1944 2670 1765
= 329 2574
= 420 1
imp 2673 2568
spec 110 329 1765
spec 2674 2574 2675
+ 51 112
= 1 2512
+ 1 127
= 128 2679
spec 15 112 1765
spec 2680 51 2681
refl 2574
law 2683
subst 2678 2574 2677 2682 2684
= 2512 1
+ 112 0
s 2687
+ 127 0
s 2689
= 2690 193
add0 112
law 2692
refl 2688
law 2694
subst 2691 2687 112 2693 2695
addS 112 0
law 2697
subst 2686 2688 329 2696 2698
subst 2678 2574 329 2699 2684
subst 2673 2574 2677 2682 2700
subst 2673 2677 2574 2685 2701
mp 2672 2676 2702
mp 2516 2671 2703
mp 1858 2704 1765
intro 2705
gen 2706
mp 1864 2511 2707
intro 2708
intro 2709
imp 1782 1931
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 499 2715
imp 1500 2716
imp 2717 89
imp 1661 2718
imp 2719 89
imp 2720 89
imp 1768 2721
imp 2722 89
= 1 112
imp 2723 2724
spec 2725 1 1765
mp 1751 2726 1765
subst 2723 1 17 2727 1765
mp 1882 2710 2728
mp 1867 1765 2729
intro 2730
gen 2731
mp 1767 1808 2732
intro 2733
dne 2734
intro 2735
mp 1764 1765 2736
imp 1819 204
all 2738
imp 1858 186
all 2740
imp 1803 2724
all 2742
imp 2741 2743
imp 2739 2744
imp 2366 204
all 2746
imp 1696 1525
all 2748
all 2749
imp 2750 1717
imp 2751 89
imp 2752 89
imp 232 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 186
all 2762
= 330 310
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
imp 451 2768
imp 2769 89
imp 2770 89
imp 2145 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 387 2776
imp 1956 2777
imp 2778 89
imp 394 2779
imp 2780 89
imp 2781 89
imp 2388 2782
imp 2783 89
imp 2784 1752
all 2785
imp 2763 2786
imp 2747 2787
all 2788
spec 1758 17 1765
spec 2789 5 2790
spec 2745 1 2791
mp 1691 1765 1765
intro 2793
intro 2794
mp 1761 1765 2795
intro 2796
dne 2797
mp 1691 2792 2798
mp 1730 1765 1765
intro 2800
intro 2801
mp 1761 1765 2802
intro 2803
dne 2804
mp 1730 2799 2805
intro 2806
mp 1763 2737 2807
intro 2808
intro 2809
gen 2810
gen 2811
gen 2812
intro 2813
imp 1819 89
all 2815
imp 1782 89
all 2817
imp 2818 89
spec 1349 112 1765
spec 2819 17 2820
= 5 112
imp 2428 2016
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 945 2827
imp 1956 2828
imp 2829 89
imp 1508 2830
imp 2831 89
imp 2832 89
imp 2413 2833
imp 2834 89
= 17 1
imp 2478 2836
imp 2835 2837
imp 2042 393
imp 1950 393
imp 510 2070
all 2841
all 2842
imp 2843 547
imp 2844 89
imp 2845 89
imp 232 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 2114
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 1487 2859
imp 2049 2860
imp 2861 89
imp 2840 2862
imp 2863 89
imp 2864 89
imp 2839 2865
imp 2866 89
imp 1950 191
imp 2236 2114
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 1487 2873
imp 2049 2874
imp 2875 89
imp 2868 2876
imp 2877 89
imp 2878 89
imp 2625 2879
imp 2880 89
imp 2881 104
imp 2867 2882
all 2883
imp 2159 393
imp 510 2182
all 2886
all 2887
imp 2888 547
imp 2889 89
imp 2890 89
imp 232 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
= 563 512
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
imp 562 2904
imp 2905 89
imp 2906 89
imp 2899 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 499 2912
imp 2165 2913
imp 2914 89
imp 506 2915
imp 2916 89
imp 2917 89
imp 2885 2918
imp 2919 89
imp 2159 191
imp 2318 2907
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 499 2926
imp 2165 2927
imp 2928 89
imp 1661 2929
imp 2930 89
imp 2931 89
imp 2921 2932
imp 2933 89
imp 2934 104
imp 2920 2935
all 2936
all 2937
spec 1679 127 1765
spec 2938 17 2939
spec 2884 5 2940
spec 2838 112 2941
mp 2464 2942 1765
imp 1927 2029
imp 562 2944
imp 1923 2945
imp 2012 2867
imp 1556 2947
imp 2145 2948
all 2949
imp 2629 2920
imp 451 2951
imp 2236 2952
all 2953
all 2954
spec 1688 127 1765
spec 2955 17 2956
spec 2950 112 2957
spec 2946 1 2958
mp 1819 2959 1765
spec 2034 1 1765
mp 1819 2961 1765
mp 451 2960 2962
* 112 309
s 2964
+ 2965 1
= 2966 1833
imp 2967 89
all 2968
imp 2969 89
+ 1838 2964
= 17 2971
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
imp 2970 2976
imp 2977 89
imp 2978 89
imp 1829 2979
imp 2980 89
imp 2981 89
imp 232 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
* 1 127
spec 2557 2991 1765
imp 1069 1525
all 2993
all 2994
* 127 400
s 2996
+ 2997 1
* 329 5
s 2999
= 2998 3000
imp 3001 89
all 3002
imp 3003 89
* 1 3000
+ 3005 2996
= 17 3006
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
imp 3004 3011
imp 3012 89
imp 3013 89
imp 2995 3014
imp 3015 89
imp 3016 89
imp 232 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
= 169 2074
imp 3026 89
all 3027
imp 3028 89
imp 3029 1525
all 3030
all 3031
* 112 400
s 3033
+ 3034 1
s 1896
* 3036 5
s 3037
= 3035 3038
imp 3039 89
all 3040
imp 3041 89
* 1 3038
+ 3043 3033
= 17 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 3042 3049
imp 3050 89
imp 3051 89
imp 3032 3052
imp 3053 89
imp 3054 89
imp 232 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 1923 3063
imp 752 1977
all 3065
all 3066
* 112 511
s 3068
+ 3069 1
= 3070 758
imp 3071 89
all 3072
imp 3073 89
+ 763 3068
= 17 3075
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 3074 3080
imp 3081 89
imp 3082 89
imp 3067 3083
imp 3084 89
imp 3085 89
imp 232 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 2145 3094
all 3095
spec 1248 127 1765
spec 3096 112 3097
spec 3064 1 3098
mp 1819 3099 1765
subst 3025 329 2574 2702 3100
mp 2990 2992 3101
mp 1734 2963 3102
mp 1944 2943 3103
mp 2822 1765 3104
intro 3105
gen 3106
mp 2816 2821 3107
intro 3108
dne 3109
intro 3110
gen 3111
intro 3112
intro 3113
gen 3114
gen 3115
gen 3116
mp 1759 2814 3117
intro 3118
imp 567 1578
imp 562 3120
imp 558 3121
imp 945 3122
imp 1500 3123
imp 1949 393
imp 510 1977
all 3126
all 3127
imp 3128 547
imp 3129 89
imp 3130 89
imp 232 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
= 2106 310
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
imp 2105 3144
imp 3145 89
imp 3146 89
imp 3139 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 1487 3152
imp 1956 3153
imp 3154 89
imp 2840 3155
imp 3156 89
imp 3157 89
imp 3125 3158
imp 3159 89
imp 1561 3160
imp 1556 3161
imp 1782 3162
imp 1487 3163
imp 1956 3164
all 3165
= 563 401
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 562 3171
imp 3172 89
imp 3173 89
imp 2854 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 499 3179
imp 2049 3180
imp 3181 89
imp 506 3182
imp 3183 89
imp 3184 89
imp 2839 3185
imp 3186 89
imp 2767 3187
imp 451 3188
imp 2145 3189
imp 499 3190
imp 2049 3191
all 3192
all 3193
spec 592 112 1765
spec 3194 17 3195
spec 3166 5 3196
spec 3124 1 3197
mp 495 3198 1765
imp 108 308
imp 387 3200
all 3201
spec 125 51 1765
spec 3202 1 3203
spec 3201 17 3204
imp 558 308
imp 1782 308
all 3207
spec 835 112 1765
= 304 216
imp 3210 89
all 3211
imp 3212 89
imp 1253 308
imp 3213 3214
spec 3202 216 3203
spec 3215 112 3216
spec 102 51 1765
mp 3213 3217 3218
mp 495 3219 1765
mp 945 3209 3220
spec 3208 5 3221
spec 3206 1 3222
mp 447 3223 1765
mp 308 3205 3224
mp 451 3225 1765
mp 499 3199 3226
mp 447 3227 1765
mp 451 3228 1765
mp 456 3229 1765
intro 3230
imp 567 1500
imp 562 3232
= 169 691
imp 3234 89
all 3235
imp 3236 89
imp 3237 1956
imp 204 3238
all 3239
spec 1684 112 1765
spec 3240 17 3241
spec 3233 1 3242
mp 451 3243 1765
mp 456 3244 1765
mp 495 3231 3245
intro 3246
intro 3247
intro 3248
gen 3249
gen 3250
gen 3251
gen 3252
mp 1689 3119 3253
intro 3254
imp 391 89
imp 1117 89
= 7 127
imp 3258 89
all 3259
imp 3260 89
imp 3257 3261
spec 486 17 1765
spec 3262 51 3263
= 169 17
imp 3265 89
all 3266
imp 3267 89
spec 181 5 1765
+ 355 1
= 3270 17
imp 3271 89
all 3272
imp 3273 89
* 17 127
= 330 3275
imp 3276 89
all 3277
imp 3278 89
+ 3275 1
= 3280 5
imp 3281 89
all 3282
imp 3283 89
imp 3284 1862
imp 3279 3285
= 563 17
imp 3287 89
all 3288
imp 3289 89
imp 108 1634
imp 3290 3291
all 3292
* 1 17
spec 125 6 1765
spec 3293 3294 3295
spec 3286 5 3296
mp 359 3297 1765
= 3270 5
imp 3299 89
all 3300
imp 3301 89
= 3280 17
imp 3303 89
all 3304
imp 3305 89
imp 108 3284
imp 3306 3307
+ 1219 1
= 3309 17
imp 3310 89
all 3311
imp 3312 89
= 3309 5
imp 3314 89
all 3315
imp 3316 89
imp 108 3317
imp 3313 3318
all 3319
spec 125 3294 1765
spec 3320 1 3321
spec 3308 5 3322
= 3270 355
imp 3324 89
all 3325
imp 3326 89
= 3280 3275
imp 3328 89
all 3329
imp 3330 89
imp 3284 3284
imp 3331 3332
spec 3320 3294 3321
spec 3333 1 3334
= 3294 3294
= 355 1
imp 3337 3284
spec 110 3294 1765
spec 3338 3294 3339
refl 3294
law 3341
mp 3336 3340 3342
mp 3327 3335 3343
* 5 51
+ 3345 1
= 3346 5
imp 3347 89
all 3348
imp 3349 89
= 3270 3345
imp 3351 89
all 3352
imp 3353 89
* 17 51
= 3280 3355
imp 3356 89
all 3357
imp 3358 89
+ 3355 1
= 3360 5
imp 3361 89
all 3362
imp 3363 89
imp 3364 3284
imp 3359 3365
spec 3320 52 3321
spec 3366 1 3367
= 25 17
imp 3369 89
all 3370
imp 3371 89
= 3280 69
imp 3373 89
all 3374
imp 3375 89
imp 1117 3376
imp 3372 3377
= 113 112
imp 3379 89
all 3380
imp 3381 89
+ 934 1
= 3383 148
imp 3384 89
all 3385
imp 3386 89
imp 108 3387
imp 3382 3388
all 3389
spec 157 1 1765
spec 156 1 3391
spec 3390 17 3392
spec 3378 51 3393
spec 92 1 1765
mp 92 3394 3395
mp 391 3396 1765
mp 3354 3368 3397
= 3345 1
imp 3399 3364
spec 110 52 1765
spec 3400 1 3401
spec 53 1 1765
mp 53 3402 3403
mp 3350 3398 3404
mp 3302 3344 3405
mp 3302 3323 3406
mp 204 3407 1765
mp 3274 3298 3408
mp 3268 3269 3409
intro 3410
mp 3256 3264 3411
intro 3412
intro 3413
gen 3414
gen 3415
gen 3416
mp 1685 3255 3417
intro 3418
imp 503 89
imp 451 2836
imp 121 3421
spec 214 5 1765
spec 3422 1 3423
imp 292 89
spec 490 1 1765
spec 489 5 3426
imp 1782 1565
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 945 3432
imp 1500 3433
imp 3434 89
imp 2465 3435
imp 3436 89
imp 3437 89
imp 1768 3438
imp 3439 89
imp 3440 3432
imp 945 3441
imp 1500 3442
imp 2784 2776
imp 387 3444
imp 1956 3445
all 3446
spec 478 112 1765
spec 3447 17 3448
spec 3443 5 3449
mp 495 3450 1765
mp 499 3451 1765
mp 584 3452 1765
= 563 127
imp 3454 89
all 3455
imp 3456 89
spec 181 112 1765
= 1557 17
imp 3459 89
all 3460
imp 3461 89
imp 108 2568
imp 3462 3463
imp 108 2578
imp 2564 3465
all 3466
spec 125 329 1765
spec 3467 1 3468
spec 3464 112 3469
imp 1507 393
imp 2366 1565
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 945 3476
imp 1500 3477
imp 3478 89
imp 3471 3479
imp 3480 89
imp 3481 89
imp 2351 3482
imp 3483 89
imp 1950 505
imp 2428 3147
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 1487 3490
imp 1956 3491
imp 3492 89
imp 3485 3493
imp 3494 89
imp 3495 89
imp 2413 3496
imp 3497 89
= 330 127
imp 3499 89
all 3500
imp 3501 89
imp 1552 2568
imp 3502 3503
imp 3498 3504
imp 1487 3505
imp 1956 3506
imp 2042 1507
imp 2043 1507
imp 1892 2070
all 3510
all 3511
imp 3512 1912
imp 3513 89
imp 3514 89
imp 232 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
= 2201 401
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
imp 2200 3528
imp 3529 89
imp 3530 89
imp 3523 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 2154 3536
imp 2049 3537
imp 3538 89
imp 3509 3539
imp 3540 89
imp 3541 89
imp 3508 3542
imp 3543 89
imp 2145 2578
imp 3290 3545
imp 3544 3546
imp 2154 3547
imp 2049 3548
all 3549
= 304 309
imp 3551 89
all 3552
imp 3553 89
= 395 0
imp 3555 505
= 8 400
imp 3557 89
all 3558
imp 3559 89
+ 1981 1
= 3561 512
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
imp 3560 3566
imp 3567 89
imp 3568 89
imp 2196 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3554 3574
imp 2165 3575
imp 3576 89
imp 3556 3577
imp 3578 89
imp 3579 89
imp 2160 3580
imp 3581 89
= 2201 5
imp 3583 89
all 3584
imp 3585 89
imp 2236 3586
imp 1630 3587
imp 3582 3588
imp 3554 3589
imp 2165 3590
all 3591
all 3592
imp 945 2587
imp 2252 3594
all 3595
all 3596
all 3597
spec 1643 127 1765
spec 3598 112 3599
spec 3593 5 3600
spec 3550 17 3601
spec 3507 1 3602
mp 1500 3603 1765
mp 945 3604 1765
mp 3484 3605 1765
mp 1201 3606 1765
mp 558 3607 1765
mp 1634 3470 3608
mp 562 3609 1765
mp 3457 3458 3610
intro 3611
mp 567 1765 1765
intro 3613
intro 3614
mp 569 1765 3615
intro 3616
dne 3617
mp 567 3612 3618
intro 3619
mp 562 1765 1765
intro 3621
intro 3622
mp 569 1765 3623
intro 3624
dne 3625
mp 562 3620 3626
intro 3627
mp 570 1765 1765
intro 3629
intro 3630
mp 572 1765 3631
intro 3632
dne 3633
mp 570 3628 3634
intro 3635
mp 558 1765 1765
intro 3637
intro 3638
mp 572 1765 3639
intro 3640
dne 3641
mp 558 3636 3642
intro 3643
mp 573 3644 1765
mp 89 1765 3645
intro 3646
gen 3647
mp 575 3453 3648
intro 3649
dne 3650
intro 3651
mp 3425 3427 3652
mp 108 3424 3653
imp 1862 89
imp 3655 451
spec 490 5 1765
spec 3656 1 3657
spec 3443 1 3449
mp 495 3659 1765
mp 499 3660 1765
mp 1674 3661 1765
imp 1949 1507
imp 1950 1507
imp 1892 1977
all 3665
all 3666
imp 3667 1912
imp 3668 89
imp 3669 89
imp 232 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 3147
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 1487 3683
imp 1956 3684
imp 3685 89
imp 3664 3686
imp 3687 89
imp 3688 89
imp 3663 3689
imp 3690 89
imp 2366 2568
imp 840 3692
imp 3691 3693
imp 1487 3694
imp 1956 3695
imp 2042 1950
imp 2043 1950
imp 1960 2070
all 3699
all 3700
imp 3701 1997
imp 3702 89
imp 3703 89
imp 232 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 3531
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 2154 3717
imp 2049 3718
imp 3719 89
imp 3698 3720
imp 3721 89
imp 3722 89
imp 3697 3723
imp 3724 89
imp 3462 3545
imp 3725 3726
imp 2154 3727
imp 2049 3728
all 3729
spec 3593 17 3600
spec 3730 5 3731
spec 3696 1 3732
mp 1500 3733 1765
mp 945 3734 1765
mp 1578 3735 1765
mp 1630 3736 1765
mp 1394 3737 1765
mp 1634 3470 3738
mp 562 3739 1765
mp 3457 3458 3740
intro 3741
mp 567 3742 3618
intro 3743
mp 562 3744 3626
intro 3745
mp 1662 1765 3631
intro 3747
dne 3748
mp 570 3746 3749
intro 3750
mp 1394 1765 1765
intro 3752
intro 3753
mp 1662 1765 3754
intro 3755
dne 3756
mp 1394 3751 3757
intro 3758
mp 1663 3759 1765
mp 89 1765 3760
intro 3761
gen 3762
mp 1665 3662 3763
intro 3764
dne 3765
intro 3766
mp 488 3658 3767
mp 204 3654 3768
intro 3769
mp 505 1765 2500
intro 3771
mp 2332 2344 3772
mp 499 3770 3773
intro 3774
= 1501 5
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
= 7 252
imp 3781 89
all 3782
imp 3783 89
imp 3780 3784
spec 486 112 1765
spec 3785 51 3786
mp 3420 3787 1765
mp 495 3775 3788
mp 104 1765 3789
intro 3790
= 1 5
= 304 253
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
imp 1306 3797
imp 3798 89
imp 3799 89
imp 1394 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 1302 3805
imp 495 3806
imp 3807 89
imp 1602 3808
imp 3809 89
imp 3810 89
imp 1660 3811
imp 3812 89
imp 1782 2374
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 1302 3818
imp 1500 3819
imp 3820 89
imp 1602 3821
imp 3822 89
imp 3823 89
imp 1768 3824
imp 3825 89
imp 3826 191
spec 1625 112 1765
spec 3827 1 3828
imp 3237 89
imp 204 3830
imp 3831 89
imp 3832 89
imp 2366 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 308 3838
imp 1500 3839
imp 3840 89
imp 855 3841
imp 3842 89
imp 3843 89
imp 2351 3844
imp 3845 89
subst 3846 17 0 1765 1765
mp 3813 3829 3847
refl 1
law 3849
subst 3792 1 0 3848 3850
imp 558 3800
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 1302 3856
imp 495 3857
imp 3858 89
imp 2352 3859
imp 3860 89
imp 3861 89
imp 504 3862
imp 3863 89
spec 3827 5 3828
imp 1552 3833
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 308 3870
imp 1500 3871
imp 3872 89
imp 2414 3873
imp 3874 89
imp 3875 89
imp 1506 3876
imp 3877 89
subst 3878 17 0 1765 1765
mp 3864 3865 3879
subst 2836 0 1 3851 3880
mp 104 1765 3881
intro 3882
mp 2345 3791 3883
intro 3884
dne 3885
mp 104 1765 3886
intro 3887
imp 3440 191
imp 1505 3889
imp 2784 191
imp 1949 3891
all 3892
spec 1594 112 1765
spec 3893 17 3894
spec 3890 1 3895
mp 503 3896 1765
mp 1674 3897 1765
subst 3792 1 0 3898 3850
spec 3890 5 3895
mp 503 3900 1765
mp 584 3901 1765
subst 2836 0 1 3899 3902
mp 104 1765 3903
intro 3904
mp 3420 3888 3905
intro 3906
dne 3907
intro 3908
intro 3909
gen 3910
gen 3911
gen 3912
gen 3913
mp 1680 3419 3914
intro 3915
imp 562 89
spec 486 1 1765
spec 485 112 3918
= 330 112
imp 3920 89
all 3921
imp 3922 89
spec 181 17 1765
imp 121 1634
imp 840 3925
all 3464
spec 125 168 1765
spec 3927 5 3928
spec 3926 17 3929
mp 1630 3930 1765
= 113 127
imp 3932 89
all 3933
imp 3934 89
imp 1556 3935
imp 2366 3936
imp 3691 3937
imp 1956 3938
= 25 252
imp 3940 89
all 3941
imp 3942 89
imp 2105 3943
imp 2145 3944
imp 3725 3945
imp 2049 3946
all 3947
imp 2200 956
imp 2236 3949
imp 3582 3950
imp 2165 3951
all 3952
all 3953
imp 2318 1645
imp 2304 3955
imp 2252 3956
all 3957
all 3958
all 3959
spec 1652 127 1765
spec 3960 112 3961
spec 3954 17 3962
spec 3948 5 3963
spec 3939 1 3964
mp 1500 3965 1765
mp 1578 3966 1765
mp 1394 3967 1765
mp 562 3968 1765
mp 956 3931 3969
mp 3923 3924 3970
intro 3971
mp 3917 3919 3972
intro 3973
intro 3974
intro 3975
intro 3976
gen 3977
gen 3978
gen 3979
gen 3980
gen 3981
mp 1659 3916 3982
intro 3983
imp 1630 89
imp 1634 89
imp 3986 562
spec 490 17 1765
spec 3987 5 3988
spec 3201 112 3204
imp 2366 308
imp 2145 308
all 3992
spec 835 127 1765
spec 3215 127 3216
mp 3213 3995 3218
mp 1500 3996 1765
mp 1487 3994 3997
spec 3993 5 3998
spec 3991 1 3999
mp 1394 4000 1765
mp 308 3990 4001
mp 562 4002 1765
mp 945 3734 4003
mp 1578 4004 1765
mp 1630 4005 1765
mp 1394 4006 1765
mp 1634 3470 4007
mp 562 4008 1765
mp 3457 3458 4009
intro 4010
mp 3985 3989 4011
intro 4012
intro 4013
intro 4014
intro 4015
gen 4016
gen 4017
gen 4018
gen 4019
gen 4020
mp 1653 3984 4021
intro 4022
imp 2145 3147
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 1487 4028
imp 1956 4029
imp 4030 89
imp 2868 4031
imp 4032 89
imp 4033 89
imp 2388 4034
imp 4035 89
imp 4036 4028
imp 1487 4037
imp 1956 4038
imp 2646 2638
imp 387 4040
imp 2049 4041
all 4042
spec 478 127 1765
spec 4043 112 4044
spec 4039 17 4045
mp 1500 4046 1765
mp 945 4047 1765
mp 1578 4048 1765
+ 691 1
= 4050 17
imp 4051 89
all 4052
imp 4053 89
* 17 309
= 2106 4055
imp 4056 89
all 4057
imp 4058 89
+ 4055 1
= 4060 5
imp 4061 89
all 4062
imp 4063 89
imp 4064 2578
imp 4059 4065
= 2201 17
imp 4067 89
all 4068
imp 4069 89
imp 108 3586
imp 4070 4071
all 4072
* 1 252
spec 125 420 1765
spec 4073 4074 4075
spec 4066 5 4076
mp 1561 4077 1765
imp 2355 1363
imp 4079 89
imp 4080 89
imp 232 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
= 169 1981
imp 4090 89
all 4091
imp 4092 89
imp 4093 1525
all 4094
all 4095
s 748
* 4097 5
s 4098
= 3035 4099
imp 4100 89
all 4101
imp 4102 89
* 1 4099
+ 4104 3033
= 17 4105
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
imp 4103 4110
imp 4111 89
imp 4112 89
imp 4096 4113
imp 4114 89
imp 4115 89
imp 232 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
= 1557 127
imp 4125 89
all 4126
imp 4127 89
imp 3029 1977
all 4129
all 4130
* 127 511
s 4132
+ 4133 1
= 4134 3038
imp 4135 89
all 4136
imp 4137 89
+ 3043 4132
= 17 4139
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
imp 4138 4144
imp 4145 89
imp 4146 89
imp 4131 4147
imp 4148 89
imp 4149 89
imp 232 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 2428 4064
imp 4158 4159
imp 4128 4160
imp 3554 4161
= 304 400
imp 4163 89
all 4164
imp 4165 89
= 2106 252
imp 4167 89
all 4168
imp 4169 89
s 1509
= 169 4171
imp 4172 89
all 4173
imp 4174 89
imp 4175 2070
all 4176
all 4177
s 1981
* 4179 5
s 4180
= 563 4181
imp 4182 89
all 4183
imp 4184 89
* 1 4181
+ 4186 127
= 17 4187
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
imp 4185 4192
imp 4193 89
imp 4194 89
imp 4178 4195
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
imp 3523 108
imp 4206 4207
imp 4170 4208
imp 4166 4209
all 4210
= 304 511
imp 4212 89
all 4213
imp 4214 89
= 2201 112
imp 4216 89
all 4217
imp 4218 89
s 1961
= 169 4220
imp 4221 89
all 4222
imp 4223 89
imp 4224 2182
all 4225
all 4226
s 2074
* 4228 5
s 4229
= 563 4230
imp 4231 89
all 4232
imp 4233 89
* 1 4230
+ 4235 127
= 17 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
imp 4234 4241
imp 4242 89
imp 4243 89
imp 4227 4244
imp 4245 89
imp 4246 89
imp 232 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 2899 108
imp 4255 4256
imp 4219 4257
imp 4215 4258
all 4259
all 4260
= 304 1509
imp 4262 89
all 4263
imp 4264 89
imp 2272 1464
imp 4266 89
imp 4267 89
imp 232 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 510 2269
all 4277
all 4278
imp 4279 547
imp 4280 89
imp 4281 89
imp 232 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 4290 108
imp 4276 4291
imp 132 4292
imp 4265 4293
all 4294
all 4295
all 4296
spec 1495 252 1765
spec 4297 329 4298
spec 4261 17 4299
spec 4211 4074 4300
spec 4162 5 4301
spec 3215 252 3216
mp 3213 4303 3218
mp 1956 4304 1765
mp 2154 4302 4305
mp 840 4306 1765
= 3070 3038
imp 4308 89
all 4309
imp 4310 89
+ 3043 3068
= 17 4312
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
imp 4311 4317
imp 4318 89
imp 4319 89
imp 4131 4320
imp 4321 89
imp 4322 89
imp 232 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 3678 4331
imp 752 2070
all 4333
all 4334
* 112 1509
s 4336
+ 4337 1
= 4338 758
imp 4339 89
all 4340
imp 4341 89
+ 763 4336
= 17 4343
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
imp 4342 4348
imp 4349 89
imp 4350 89
imp 4335 4351
imp 4352 89
imp 4353 89
imp 232 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 2236 4362
all 4363
spec 1248 252 1765
spec 4364 112 4365
spec 4332 1 4366
mp 1552 4367 1765
mp 4124 4307 4368
mp 4089 4369 1765
mp 4054 4078 4370
intro 4371
mp 1561 1765 1765
intro 4373
intro 4374
mp 1563 1765 4375
intro 4376
dne 4377
mp 1561 4372 4378
intro 4379
mp 1556 1765 1765
intro 4381
intro 4382
mp 1563 1765 4383
intro 4384
dne 4385
mp 1556 4380 4386
intro 4387
mp 1564 1765 1765
intro 4389
intro 4390
mp 1566 1765 4391
intro 4392
dne 4393
mp 1564 4388 4394
intro 4395
mp 1552 1765 1765
intro 4397
intro 4398
mp 1566 1765 4399
intro 4400
dne 4401
mp 1552 4396 4402
intro 4403
mp 1567 4404 1765
mp 3462 1765 4405
intro 4406
gen 4407
mp 1569 4049 4408
intro 4409
dne 4410
intro 4411
intro 4412
intro 4413
intro 4414
intro 4415
gen 4416
gen 4417
gen 4418
gen 4419
gen 4420
mp 1644 4023 4421
intro 4422
mp 1620 1765 1765
intro 4424
intro 4425
mp 1622 1765 4426
intro 4427
dne 4428
mp 1602 1765 1765
intro 4430
intro 4431
mp 1619 4429 4432
intro 4433
dne 4434
mp 297 4435 2499
intro 4436
gen 4437
gen 4438
mp 1626 4423 4439
intro 4440
imp 2366 1556
imp 3935 4442
imp 3691 4443
imp 1487 4444
imp 1956 4445
imp 2145 2105
imp 3943 4447
imp 3725 4448
imp 2154 4449
imp 2049 4450
all 4451
imp 2236 2200
imp 956 4453
imp 3582 4454
imp 3554 4455
imp 2165 4456
all 4457
all 4458
imp 2252 2322
all 4460
all 4461
all 4462
spec 1587 127 1765
spec 4463 112 4464
spec 4459 17 4465
spec 4452 5 4466
spec 4446 1 4467
mp 2597 2609 1765
mp 1500 4468 4469
mp 945 4470 1765
mp 1578 4471 1765
mp 956 4472 1765
mp 1394 4473 1765
mp 562 1765 4474
intro 4475
imp 236 527
all 4477
all 4478
imp 4479 343
imp 4480 89
imp 4481 89
imp 232 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 236 1525
all 4491
all 4492
imp 4493 343
imp 4494 89
imp 4495 89
imp 232 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 4504 721
spec 723 127 1765
spec 4505 1 4506
= 563 3000
imp 4508 89
all 4509
imp 4510 89
+ 3005 127
= 17 4512
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
imp 4511 4517
imp 4518 89
imp 4519 89
imp 2995 4520
imp 4521 89
imp 4522 89
imp 232 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
= 25 0
imp 4532 89
all 4533
imp 4534 89
spec 1589 5 1765
imp 4036 191
imp 1949 4537
spec 2649 112 2650
spec 4538 17 4539
mp 1505 4540 1765
mp 1578 4541 1765
subst 121 17 0 4542 1765
mp 4535 4536 4543
subst 4531 5 0 4544 1765
mp 4490 4507 4545
subst 3792 1 51 4546 3850
subst 1556 51 1 4547 1765
mp 562 1765 4548
intro 4549
mp 2597 4476 4550
intro 4551
dne 4552
intro 4553
intro 4554
intro 4555
intro 4556
gen 4557
gen 4558
gen 4559
gen 4560
gen 4561
mp 1600 4441 4562
intro 4563
mp 392 1765 1765
intro 4565
intro 4566
mp 472 1765 4567
intro 4568
dne 4569
mp 391 4570 1765
intro 4571
intro 4572
gen 4573
gen 4574
gen 4575
mp 1595 4564 4576
intro 4577
spec 214 1 1765
spec 213 0 4579
mp 1306 4580 1765
spec 97 1 1765
mp 97 4581 4582
intro 4583
gen 4584
mp 1590 4578 4585
intro 4586
= 128 17
imp 4588 89
all 4589
imp 4590 89
imp 108 1117
imp 4591 4592
all 4593
spec 125 5 1765
spec 4594 1 4595
spec 123 127 4596
= 128 252
imp 4598 89
all 4599
imp 4600 89
= 1557 1450
imp 4602 89
all 4603
imp 4604 89
+ 1455 252
= 17 4606
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
imp 4605 4611
imp 4612 89
imp 4613 89
imp 2417 4614
imp 4615 89
imp 4616 89
imp 232 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 3678 121
imp 4625 4626
imp 4601 4627
imp 3554 4628
= 1501 395
imp 4630 89
all 4631
imp 4632 89
= 563 1898
imp 4634 89
all 4635
imp 4636 89
+ 1903 127
= 17 4638
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
imp 4637 4643
imp 4644 89
imp 4645 89
imp 3512 4646
imp 4647 89
imp 4648 89
imp 232 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 3712 108
imp 4657 4658
imp 4633 4659
imp 4166 4660
all 4661
= 1945 112
imp 4663 89
all 4664
imp 4665 89
imp 1960 2182
all 4667
all 4668
= 563 1983
imp 4670 89
all 4671
imp 4672 89
+ 1988 127
= 17 4674
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
imp 4673 4679
imp 4680 89
imp 4681 89
imp 4669 4682
imp 4683 89
imp 4684 89
imp 232 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 4256
imp 4666 4694
imp 4215 4695
all 4696
all 4697
spec 4297 17 4298
spec 4698 112 4699
spec 4662 5 4700
spec 4629 1 4701
mp 2154 4702 4305
mp 3935 4703 1765
mp 4089 4704 1765
mp 1552 4705 1765
mp 108 4597 4706
mp 1556 4707 1765
intro 4708
mp 1561 4709 4378
intro 4710
mp 1556 4711 4386
intro 4712
mp 1564 4713 4394
intro 4714
mp 1552 4715 4402
intro 4716
mp 1567 4717 1765
mp 3943 1765 4718
intro 4719
gen 4720
mp 1569 4049 4721
intro 4722
dne 4723
intro 4724
intro 4725
intro 4726
intro 4727
intro 4728
gen 4729
gen 4730
gen 4731
gen 4732
gen 4733
mp 1588 4587 4734
intro 4735
= 882 5
imp 4737 89
all 4738
imp 4739 89
imp 192 121
imp 4740 4741
spec 1344 5 1765
spec 4742 1 4743
= 1501 127
imp 4745 89
all 4746
imp 4747 89
= 1557 1898
imp 4749 89
all 4750
imp 4751 89
+ 1903 252
= 17 4753
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
imp 4752 4758
imp 4759 89
imp 4760 89
imp 1895 4761
imp 4762 89
imp 4763 89
imp 232 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 1552 4740
imp 4772 4773
imp 4748 4774
= 1945 252
imp 4776 89
all 4777
imp 4778 89
imp 1980 4682
imp 4780 89
imp 4781 89
imp 232 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 3678 1341
imp 4790 4791
imp 4779 4792
all 4793
= 2038 112
imp 4795 89
all 4796
imp 4797 89
= 563 2076
imp 4799 89
all 4800
imp 4801 89
+ 2081 127
= 17 4803
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
imp 4802 4808
imp 4809 89
imp 4810 89
imp 2073 4811
imp 4812 89
imp 4813 89
imp 232 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 2854 1341
imp 4822 4823
imp 4798 4824
all 4825
all 4826
imp 2185 1464
imp 4828 89
imp 4829 89
imp 232 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 2899 1341
imp 4838 4839
imp 132 4840
all 4841
all 4842
all 4843
spec 1482 127 1765
spec 4844 112 4845
spec 4827 17 4846
spec 4794 5 4847
spec 4775 1 4848
mp 132 4849 1765
mp 1475 4850 1765
mp 558 4851 1765
mp 1341 4744 4852
imp 308 2338
spec 189 0 1765
spec 4854 1 4855
imp 1552 308
mp 1487 3994 1765
spec 3993 17 4858
spec 4857 1 4859
mp 558 4860 1765
mp 308 4856 4861
subst 3792 1 0 1765 3850
mp 2337 4862 4863
intro 4864
mp 192 4853 4865
intro 4866
intro 4867
intro 4868
intro 4869
gen 4870
gen 4871
gen 4872
gen 4873
gen 4874
mp 1496 4736 4875
intro 4876
imp 2145 89
all 4878
imp 2236 89
all 4880
imp 4881 89
spec 1349 252 1765
spec 4882 1 4883
* 127 1
= 4885 112
imp 4886 89
all 4887
imp 4888 89
* 252 1
= 4890 5
imp 4891 89
all 4892
imp 4893 89
imp 3667 4761
imp 4895 89
imp 4896 89
imp 232 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
* 395 112
s 4906
+ 4907 1
= 4908 1898
imp 4909 89
all 4910
imp 4911 89
+ 1903 4906
= 17 4913
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
imp 4912 4918
imp 4919 89
imp 4920 89
imp 3667 4921
imp 4922 89
imp 4923 89
imp 232 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
* 309 127
s 4933
+ 4934 1
= 4935 1983
imp 4936 89
all 4937
imp 4938 89
+ 1988 4933
= 17 4940
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 4939 4945
imp 4946 89
imp 4947 89
imp 3701 4948
imp 4949 89
imp 4950 89
imp 232 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
* 127 5
= 4960 1
imp 3712 4961
imp 4959 4962
imp 2053 2182
all 4964
all 4965
imp 4966 4811
imp 4967 89
imp 4968 89
imp 232 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4966 2090
imp 4978 89
imp 4979 89
imp 232 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4988 104
imp 4977 4989
all 4990
imp 4279 1363
imp 4992 89
imp 4993 89
imp 232 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 4290 104
imp 5002 5003
all 5004
all 5005
spec 1379 395 1765
spec 5006 127 5007
spec 4991 882 5008
spec 4963 17 5009
imp 1069 2070
all 5011
all 5012
= 4935 3000
imp 5014 89
all 5015
imp 5016 89
+ 3005 4933
= 17 5018
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 5017 5023
imp 5024 89
imp 5025 89
imp 5013 5026
imp 5027 89
imp 5028 89
imp 232 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
+ 1961 309
= 169 5038
imp 5039 89
all 5040
imp 5041 89
imp 5042 2070
all 5043
all 5044
* 309 112
s 5046
+ 5047 1
+ 511 252
s 5049
* 5050 5
s 5051
= 5048 5052
imp 5053 89
all 5054
imp 5055 89
* 1 5052
+ 5057 5046
= 17 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 5056 5063
imp 5064 89
imp 5065 89
imp 5045 5066
imp 5067 89
imp 5068 89
imp 232 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 2854 5077
+ 2054 395
= 169 5079
imp 5080 89
all 5081
imp 5082 89
imp 5083 2182
all 5084
all 5085
* 400 112
s 5087
+ 5088 1
+ 1509 127
s 5090
* 5091 5
s 5092
= 5089 5093
imp 5094 89
all 5095
imp 5096 89
* 1 5093
+ 5098 5087
= 17 5099
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 5097 5104
imp 5105 89
imp 5106 89
imp 5086 5107
imp 5108 89
imp 5109 89
imp 232 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 2318 5118
all 5119
= 2106 1983
imp 5121 89
all 5122
imp 5123 89
+ 1988 395
= 17 5125
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
imp 5124 5130
imp 5131 89
imp 5132 89
imp 1980 5133
imp 5134 89
imp 5135 89
imp 232 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 399 2269
all 5145
all 5146
imp 5147 436
imp 5148 89
imp 5149 89
imp 232 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
+ 2166 395
= 169 5159
imp 5160 89
all 5161
imp 5162 89
imp 5163 2269
all 5164
all 5165
+ 1961 127
s 5167
* 5168 5
s 5169
= 1405 5170
imp 5171 89
all 5172
imp 5173 89
* 1 5170
+ 5175 1403
= 17 5176
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
imp 5174 5181
imp 5182 89
imp 5183 89
imp 5166 5184
imp 5185 89
imp 5186 89
imp 232 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5158 5195
all 5196
all 5197
imp 2101 5198
v n15
* 5 5200
s 5201
+ 5202 1
= 5203 258
imp 5204 89
all 5205
imp 5206 89
+ 263 5201
= 127 5208
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
imp 5207 5213
imp 5214 89
imp 251 5215
imp 399 5216
all 5217
all 5218
imp 5219 436
imp 5220 89
imp 5221 89
imp 232 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 1399 5216
all 5231
all 5232
imp 5233 1423
imp 5234 89
imp 5235 89
imp 232 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 5230 5244
all 5245
all 5246
imp 2318 5247
all 5248
spec 1440 395 1765
spec 5249 252 5250
spec 5199 112 5251
mp 5144 5252 1765
spec 5120 5 5253
spec 5078 1 5254
mp 2145 5255 1765
subst 5037 1037 127 1765 5256
mp 4932 5010 5257
mp 4905 5258 1765
= 882 882
= 4885 4960
imp 5261 89
spec 5262 1 1765
refl 882
law 5264
mp 5260 5263 5265
intro 5266
subst 4894 882 17 5259 5267
mp 4889 1765 5268
intro 5269
gen 5270
mp 4879 4884 5271
intro 5272
dne 5273
mp 886 1765 5274
intro 5275
gen 5276
mp 131 1765 5277
intro 5278
dne 5279
intro 5280
intro 5281
intro 5282
gen 5283
gen 5284
gen 5285
gen 5286
gen 5287
mp 1483 4877 5288
intro 5289
imp 752 527
all 5291
all 5292
imp 5293 772
imp 5294 89
imp 5295 89
imp 232 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
+ 400 748
= 169 5305
imp 5306 89
all 5307
imp 5308 89
imp 5309 527
all 5310
all 5311
+ 395 420
s 5313
* 5314 5
s 5315
= 1405 5316
imp 5317 89
all 5318
imp 5319 89
* 1 5316
+ 5321 1403
= 17 5322
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
imp 5320 5327
imp 5328 89
imp 5329 89
imp 5312 5330
imp 5331 89
imp 5332 89
imp 232 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5304 5341
all 5342
imp 1436 5343
all 5344
imp 236 416
all 5346
all 5347
imp 5348 343
imp 5349 89
imp 5350 89
imp 232 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
+ 309 0
= 169 5360
imp 5361 89
all 5362
imp 5363 89
imp 5364 416
all 5365
all 5366
* 127 112
s 5368
+ 5369 1
+ 252 0
s 5371
* 5372 5
s 5373
= 5370 5374
imp 5375 89
all 5376
imp 5377 89
* 1 5374
+ 5379 5368
= 17 5380
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
imp 5378 5385
imp 5386 89
imp 5387 89
imp 5367 5388
imp 5389 89
imp 5390 89
imp 232 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5359 5399
all 5400
ind 1436
+ 400 0
= 169 5403
imp 5404 89
all 5405
imp 5406 89
imp 5407 527
all 5408
all 5409
+ 395 0
s 5411
* 5412 5
s 5413
= 330 5414
imp 5415 89
all 5416
imp 5417 89
* 1 5414
+ 5419 112
= 17 5420
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
imp 5418 5425
imp 5426 89
imp 5427 89
imp 5410 5428
imp 5429 89
imp 5430 89
imp 232 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
= 1 69
= 70 17
imp 4490 721
spec 723 112 1765
spec 5442 1 5443
mp 5359 5444 1765
subst 3792 1 51 5445 3850
spec 53 5 1765
subst 5441 51 1 5446 5447
refl 59
law 5449
subst 5440 59 5 5448 5450
imp 1069 527
all 5452
all 5453
= 1557 3000
imp 5455 89
all 5456
imp 5457 89
+ 3005 252
= 17 5459
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
imp 5458 5464
imp 5465 89
imp 5466 89
imp 5454 5467
imp 5468 89
imp 5469 89
imp 232 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
+ 17 0
= 1 2687
add0 17
law 5481
refl 5479
law 5483
subst 5480 5479 17 5482 5484
subst 5478 17 5479 5485 1765
subst 5439 5 59 5451 5486
intro 5487
gen 5488
mp 5401 5402 5489
= 5 4074
imp 5491 89
imp 2366 5492
imp 5493 89
imp 5494 89
all 5495
= 169 1896
imp 5497 89
all 5498
imp 5499 89
imp 5500 1525
all 5501
all 5502
s 531
* 5504 5
s 5505
= 330 5506
imp 5507 89
all 5508
imp 5509 89
* 1 5506
+ 5511 112
= 17 5512
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
imp 5510 5517
imp 5518 89
imp 5519 89
imp 5503 5520
imp 5521 89
imp 5522 89
imp 232 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
* 1 395
= 5 5532
imp 5533 89
imp 2428 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 5531 5539
imp 3067 772
imp 5541 89
imp 5542 89
imp 232 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
* 1 309
= 5 5552
imp 5553 89
imp 2854 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5551 5559
all 5560
spec 808 127 1765
spec 5561 5 5562
spec 5540 1 5563
mp 5304 5564 1765
+ 511 1896
= 169 5566
imp 5567 89
all 5568
imp 5569 89
imp 5570 1525
all 5571
all 5572
* 395 127
s 5574
+ 5575 1
+ 309 531
s 5577
* 5578 5
s 5579
= 5576 5580
imp 5581 89
all 5582
imp 5583 89
* 1 5580
+ 5585 5574
= 17 5586
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
imp 5584 5591
imp 5592 89
imp 5593 89
imp 5573 5594
imp 5595 89
imp 5596 89
imp 232 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
+ 1509 1981
= 169 5606
imp 5607 89
all 5608
imp 5609 89
imp 5610 1977
all 5611
all 5612
s 5305
* 5614 5
s 5615
= 330 5616
imp 5617 89
all 5618
imp 5619 89
* 1 5616
+ 5621 112
= 17 5622
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 5620 5627
imp 5628 89
imp 5629 89
imp 5613 5630
imp 5631 89
imp 5632 89
imp 232 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
* 882 252
* 4960 395
= 5643 1
* 112 4074
* 127 691
= 5646 4885
subst 1752 5 4074 1765 2484
refl 5645
law 5649
subst 5647 4074 5 5648 5650
* 1 1219
= 1 5646
= 5646 1
* 798 252
* 452 1
* 5 4885
= 5656 5657
spec 86 1 1765
spec 85 112 5659
spec 5658 252 5660
= 5643 5532
= 4885 2991
spec 66 112 1765
spec 5663 1 5664
refl 5642
law 5666
subst 5662 882 798 5665 5667
= 1 5643
* 4960 1
* 127 59
= 5670 5671
* 252 5
* 5673 1
* 252 59
= 5674 5675
all 5676
spec 86 112 1765
spec 5677 1 5678
spec 5672 252 5679
subst 5669 5642 5645 5680 5667
subst 5654 5642 5655 5668 5681
subst 5654 5655 5652 5661 5682
subst 5653 5645 5652 5683 5650
subst 5644 5655 5652 5661 5668
subst 5644 5652 5645 5684 5685
subst 5644 5645 148 5651 5686
imp 1069 1977
all 5688
all 5689
* 4933 511
s 5691
+ 5692 1
= 5693 3000
imp 5694 89
all 5695
imp 5696 89
+ 3005 5691
= 17 5698
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
imp 5697 5703
imp 5704 89
imp 5705 89
imp 5690 5706
imp 5707 89
imp 5708 89
imp 232 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
s 133
+ 127 168
+ 252 112
s 5720
= 5721 1
+ 17 127
+ 51 5723
+ 252 329
= 1 5725
= 5725 1
+ 51 17
+ 127 5728
+ 252 2677
= 5730 1
+ 51 133
+ 51 5720
= 5733 304
+ 1 252
= 1501 5735
spec 15 127 1765
spec 5736 17 5737
refl 5732
law 5739
subst 5734 133 5723 5738 5740
+ 252 304
+ 51 1501
= 5742 5743
+ 395 8
+ 5 1945
= 5745 5746
all 5747
spec 34 127 1765
spec 5748 51 5749
spec 5744 17 5750
subst 5731 5732 5724 5741 5751
= 5725 1501
= 329 1
+ 17 51
+ 1 112
= 113 5756
spec 15 17 1765
spec 5757 51 5758
= 1 2574
= 2574 1
s 5479
= 2688 193
refl 5762
law 5764
subst 5763 5479 17 5482 5765
addS 17 0
law 5767
subst 5761 5762 168 5766 5768
refl 5755
law 5770
subst 5760 5755 168 5769 5771
subst 5754 5755 5728 5759 5772
refl 5719
law 5774
subst 5753 168 5728 5773 5775
subst 5727 5729 5724 5752 5776
subst 5726 5719 5724 5777 5775
+ 5723 51
+ 112 252
+ 5780 51
= 5781 1
+ 51 127
+ 17 5783
+ 112 304
+ 51 113
= 5785 5786
+ 127 8
+ 5 128
= 5788 5789
all 5790
spec 34 17 1765
spec 5791 51 5792
spec 5787 127 5793
+ 17 2512
+ 112 1700
= 5796 113
spec 5736 51 5737
refl 5795
law 5799
subst 5797 2512 5783 5798 5800
+ 5780 1
+ 112 1501
= 5802 5803
+ 127 5
+ 5805 1
= 5806 5788
all 5807
spec 23 17 1765
spec 5808 127 5809
spec 5804 51 5810
subst 5782 5795 5784 5801 5811
subst 5782 5784 5724 5794 5812
s 5723
= 1 5781
+ 5723 0
s 5816
+ 5780 0
s 5818
= 5819 193
add0 5723
law 5821
refl 5817
law 5823
subst 5820 5816 5723 5822 5824
addS 5723 0
law 5826
subst 5782 5817 5814 5825 5827
refl 5779
law 5829
subst 5815 5779 5814 5828 5830
= 5721 193
refl 5718
law 5833
subst 5832 133 5723 5738 5834
subst 5722 5814 5779 5831 5835
subst 5722 5779 5724 5813 5836
subst 5722 5724 5719 5778 5837
+ 511 309
= 169 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 1525
all 5844
all 5845
+ 309 252
s 5847
* 5848 5
s 5849
= 4908 5850
imp 5851 89
all 5852
imp 5853 89
* 1 5850
+ 5855 4906
= 17 5856
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
imp 5854 5861
imp 5862 89
imp 5863 89
imp 5846 5864
imp 5865 89
imp 5866 89
imp 232 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
+ 1509 400
= 169 5876
imp 5877 89
all 5878
imp 5879 89
imp 5880 1977
all 5881
all 5882
s 1395
* 5884 5
s 5885
= 330 5886
imp 5887 89
all 5888
imp 5889 89
* 1 5886
+ 5891 112
= 17 5892
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
imp 5890 5897
imp 5898 89
imp 5899 89
imp 5883 5900
imp 5901 89
imp 5902 89
imp 232 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
s 5876
= 169 5912
imp 5913 89
all 5914
imp 5915 89
imp 5916 1977
all 5917
all 5918
s 5884
* 5920 5
s 5921
= 3070 5922
imp 5923 89
all 5924
imp 5925 89
* 1 5922
+ 5927 3068
= 17 5928
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
imp 5926 5933
imp 5934 89
imp 5935 89
imp 5919 5936
imp 5937 89
imp 5938 89
imp 232 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5911 5947
spec 4364 133 4365
spec 5948 882 5949
= 5048 5886
imp 5951 89
all 5952
imp 5953 89
+ 5891 5046
= 17 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5954 5960
imp 5961 89
imp 5962 89
imp 5883 5963
imp 5964 89
imp 5965 89
imp 232 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 2428 5974
spec 5975 1 1765
mp 2366 5976 1765
mp 5875 5950 5977
subst 5717 5718 5719 5838 5978
subst 5641 5642 148 5687 5979
intro 5980
mp 5491 1765 1765
intro 5982
intro 5983
mp 5493 1765 5984
intro 5985
dne 5986
mp 5491 5981 5987
intro 5988
mp 2366 1765 1765
intro 5990
intro 5991
mp 5493 1765 5992
intro 5993
dne 5994
mp 2366 5989 5995
intro 5996
mp 5494 5997 1765
mp 5605 1765 5998
intro 5999
gen 6000
mp 5496 5565 6001
intro 6002
dne 6003
intro 6004
gen 6005
intro 6006
gen 6007
mp 5345 5490 6008
intro 6009
gen 6010
gen 6011
gen 6012
mp 1441 5290 6013
intro 6014
imp 5500 416
all 6016
all 6017
= 563 5506
imp 6019 89
all 6020
imp 6021 89
+ 5511 127
= 17 6023
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
imp 6022 6028
imp 6029 89
imp 6030 89
imp 6018 6031
imp 6032 89
imp 6033 89
imp 232 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 6018 5520
imp 6043 89
imp 6044 89
imp 232 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
imp 6053 104
imp 6042 6054
all 6055
all 6056
imp 1378 6057
all 6058
= 563 219
imp 6060 89
all 6061
imp 6062 89
+ 224 127
= 17 6064
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
imp 6063 6069
imp 6070 89
imp 6071 89
imp 328 6072
imp 6073 89
imp 6074 89
imp 232 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 354 104
imp 6083 6084
all 6085
all 6086
ind 1378
imp 5359 721
spec 723 17 1765
spec 6089 1 6090
mp 354 6091 1765
subst 3792 1 51 6092 3850
spec 6089 5 6090
mp 6083 6094 1765
subst 2836 51 1 6093 6095
intro 6096
intro 6097
gen 6098
gen 6099
mp 6087 6088 6100
= 17 2991
imp 6102 89
imp 1819 6103
imp 6104 89
imp 6105 89
all 6106
imp 4093 527
all 6108
all 6109
= 330 4099
imp 6111 89
all 6112
imp 6113 89
+ 4104 112
= 17 6115
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
imp 6114 6120
imp 6121 89
imp 6122 89
imp 6110 6123
imp 6124 89
imp 6125 89
imp 232 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 1923 5492
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 6134 6139
imp 752 1525
all 6141
all 6142
imp 6143 772
imp 6144 89
imp 6145 89
imp 232 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 3139 5534
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6154 6159
all 6160
spec 808 112 1765
spec 6161 17 6162
spec 6140 5 6163
mp 6042 6164 1765
= 17 4074
imp 6166 89
imp 1923 6167
imp 6168 89
imp 6169 89
all 6170
= 563 4099
imp 6172 89
all 6173
imp 6174 89
+ 4104 127
= 17 6176
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
imp 6175 6181
imp 6182 89
imp 6183 89
imp 6110 6184
imp 6185 89
imp 6186 89
imp 232 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
= 330 3038
imp 6196 89
all 6197
imp 6198 89
+ 3043 112
= 17 6200
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
imp 6199 6205
imp 6206 89
imp 6207 89
imp 3032 6208
imp 6209 89
imp 6210 89
imp 232 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 2008 5534
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6219 6224
spec 5561 112 5562
spec 6225 5 6226
mp 6195 6227 1765
= 112 17
* 17 395
= 6230 1
mp 6166 1765 1765
intro 6232
intro 6233
mp 6168 1765 6234
intro 6235
dne 6236
refl 17
law 6238
subst 2724 17 4074 6237 6239
= 6230 5532
imp 1895 4646
imp 6242 89
imp 6243 89
imp 232 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
= 1557 1983
imp 6253 89
all 6254
imp 6255 89
+ 1988 252
= 17 6257
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
imp 6256 6262
imp 6263 89
imp 6264 89
imp 1980 6265
imp 6266 89
imp 6267 89
imp 232 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 2008 2836
imp 6276 6277
imp 2101 104
imp 4822 6279
all 6280
spec 6281 5 1765
spec 6278 1 6282
= 112 253
imp 6284 89
imp 6252 6285
mp 6252 1765 1765
intro 6287
intro 6288
mp 6286 1765 6289
intro 6290
dne 6291
mp 6252 6283 6292
mp 1923 1765 1765
intro 6294
intro 6295
mp 6168 1765 6296
intro 6297
dne 6298
mp 1923 6293 6299
refl 253
law 6301
subst 6241 5 1 6300 6302
subst 6231 4074 17 6240 6303
mp 6284 1765 1765
intro 6305
intro 6306
mp 6286 1765 6307
intro 6308
dne 6309
subst 2350 253 17 6304 6310
mp 6229 1765 6311
intro 6312
gen 6313
mp 6171 6228 6314
intro 6315
dne 6316
mp 37 1765 6317
intro 6318
gen 6319
mp 6107 6165 6320
intro 6321
dne 6322
intro 6323
intro 6324
gen 6325
gen 6326
intro 6327
gen 6328
mp 6059 6101 6329
gen 6330
mp 1380 6015 6331
intro 6332
imp 783 89
all 6334
imp 6335 89
imp 1348 6336
all 6337
imp 720 89
all 6339
imp 6340 89
ind 1348
spec 6339 51 1765
spec 287 1 1765
mp 287 6343 6344
intro 6345
mp 6341 6342 6346
imp 6053 89
all 6348
imp 6349 89
spec 6348 3294 1765
* 112 395
s 6352
+ 6353 1
= 6354 5506
imp 6355 89
all 6356
imp 6357 89
+ 5511 6352
= 17 6359
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
imp 6358 6364
imp 6365 89
imp 6366 89
imp 6018 6367
imp 6368 89
imp 6369 89
imp 232 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
imp 797 6378
= 2966 758
imp 6380 89
all 6381
imp 6382 89
+ 763 2964
= 17 6384
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
imp 6383 6389
imp 6390 89
imp 6391 89
imp 5293 6392
imp 6393 89
imp 6394 89
imp 232 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
all 6401
imp 6402 89
imp 1394 6403
all 6404
spec 1248 17 1765
spec 6405 5 6406
spec 6379 1 6407
mp 831 6408 1765
mp 1245 6351 6409
intro 6410
mp 6350 1765 6411
intro 6412
gen 6413
mp 1347 1765 6414
intro 6415
dne 6416
intro 6417
gen 6418
mp 6338 6347 6419
gen 6420
mp 1350 6333 6421
intro 6422
+ 148 1
= 6424 17
imp 6425 89
all 6426
imp 6427 89
= 113 148
imp 6429 89
all 6430
imp 6431 89
= 128 146
imp 6433 89
all 6434
imp 6435 89
= 147 5
imp 6437 89
all 6438
imp 6439 89
imp 6440 1117
imp 6436 6441
= 1501 17
imp 6443 89
all 6444
imp 6445 89
imp 108 3779
imp 6446 6447
all 6448
spec 125 17 1765
spec 6449 70 6450
spec 6442 5 6451
= 128 4960
imp 6453 89
all 6454
imp 6455 89
imp 308 6456
spec 903 17 1765
spec 6457 1 6458
spec 2340 1 2341
mp 97 6460 4582
subst 191 0 1 1765 2499
mp 191 1765 6462
intro 6463
mp 2338 6461 6464
mp 308 6459 6465
mp 6432 6452 6466
= 148 1
imp 6468 6440
spec 110 70 1765
spec 6469 5 6470
mp 1338 6471 1765
mp 6428 6467 6472
intro 6473
* 17 0
mul0 17
law 6476
= 148 882
refl 70
law 6479
subst 6478 1 0 1765 6480
subst 6468 6475 0 6477 6481
= 1 148
subst 6483 70 5 1765 6480
subst 2836 70 0 6482 6484
mp 393 1765 6485
intro 6486
mp 192 6474 6487
mp 117 1765 6488
intro 6489
gen 6490
mp 1340 1765 6491
intro 6492
dne 6493
intro 6494
intro 6495
gen 6496
gen 6497
mp 1345 6423 6498
intro 6499
imp 296 89
spec 198 1 1765
mp 192 6502 1765
imp 1674 89
all 6504
imp 6505 89
subst 1752 5 193 1765 2484
= 1265 691
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 1263 6512
imp 6513 89
imp 6514 89
imp 1782 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 1259 6520
imp 1500 6521
imp 6522 89
imp 1255 6523
imp 6524 89
imp 6525 89
imp 1768 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
spec 1291 17 1765
mp 3256 3264 1765
mp 383 6532 6533
spec 6531 1 6534
subst 1806 193 5 6507 6535
mp 6506 1765 6536
intro 6537
gen 6538
mp 196 6503 6539
intro 6540
dne 6541
mp 1335 1765 6542
intro 6543
spec 1333 0 1765
imp 391 297
imp 5359 863
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 308 6551
imp 383 6552
imp 6553 89
imp 299 6554
imp 6555 89
imp 6556 89
imp 6546 6557
imp 6558 89
spec 1328 5 1765
subst 6559 0 1 4863 6560
mp 376 6545 6561
intro 6562
mp 1335 1765 6563
intro 6564
mp 192 6544 6565
intro 6566
dne 6567
mp 1335 1765 6568
intro 6569
imp 391 6559
spec 1331 5 1765
spec 6571 1 6572
mp 296 6573 1765
mp 376 6545 6574
intro 6575
mp 1335 1765 6576
intro 6577
mp 6501 6570 6578
intro 6579
dne 6580
gen 6581
gen 6582
mp 1337 6500 6583
intro 6584
intro 2499
mp 298 1765 6586
mp 299 1765 6586
imp 121 1253
imp 383 6589
spec 2619 5 2620
spec 6590 51 6591
mp 303 6592 1765
mp 296 6593 1765
mp 2613 2614 6594
intro 6595
dne 6596
intro 6597
intro 6598
mp 370 6588 6599
intro 6600
mp 373 6587 6601
intro 6602
intro 6603
gen 6604
gen 6605
mp 1332 6585 6606
intro 6607
mp 1297 1765 6586
mp 1298 1765 6586
spec 181 0 1765
= 2 0
imp 6612 89
all 6613
imp 6614 89
imp 97 308
imp 1302 6616
spec 3202 0 3203
spec 6617 0 6618
mp 1302 6619 1765
spec 92 0 1765
mp 6615 6620 6621
mp 1302 6611 6622
intro 6623
dne 6624
intro 6625
intro 6626
mp 1322 6610 6627
intro 6628
mp 1325 6609 6629
intro 6630
gen 6631
mp 1329 6608 6632
intro 6633
s 6
= 6635 0
imp 6636 191
= 304 256
imp 6638 89
all 6639
imp 6640 89
= 8 1264
imp 6642 89
all 6643
imp 6644 89
s 1264
+ 6646 1
= 6647 452
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
imp 6645 6652
imp 6653 89
imp 6654 89
imp 447 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 6641 6660
imp 383 6661
imp 6662 89
imp 6637 6663
imp 6664 89
imp 6665 89
imp 392 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 1289 6671
all 6672
= 51 0
imp 6674 191
= 304 51
imp 6676 89
all 6677
imp 6678 89
= 217 355
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
imp 1296 6684
imp 6685 89
imp 6686 89
imp 831 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6679 6692
imp 303 6693
imp 6694 89
imp 6675 6695
imp 6696 89
imp 6697 89
imp 1601 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
ind 1289
imp 6674 297
= 217 1307
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
imp 1296 6710
imp 6711 89
imp 6712 89
imp 720 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
imp 6679 6718
imp 1253 6719
imp 6720 89
imp 6705 6721
imp 6722 89
imp 6723 89
imp 1297 6724
imp 6725 89
spec 6701 0 1765
spec 378 1 1765
spec 377 51 6728
mp 1253 6729 1765
mp 6726 6727 6730
intro 6731
mp 6703 6704 6732
= 256 0
imp 6734 191
= 304 1264
imp 6736 89
all 6737
imp 6738 89
= 8 756
imp 6740 89
all 6741
imp 6742 89
s 756
+ 6744 1
= 6745 253
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
imp 6743 6750
imp 6751 89
imp 6752 89
imp 1394 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 6739 6758
imp 495 6759
imp 6760 89
imp 6735 6761
imp 6762 89
imp 6763 89
imp 1660 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
= 304 329
imp 6770 89
all 6771
imp 6772 89
= 168 0
imp 6774 191
= 8 420
imp 6776 89
all 6777
imp 6778 89
+ 756 1
= 6780 253
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
imp 6779 6785
imp 6786 89
imp 6787 89
imp 1394 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 6773 6793
imp 495 6794
imp 6795 89
imp 6775 6796
imp 6797 89
imp 6798 89
imp 1660 6799
imp 6800 89
imp 6801 6793
imp 6773 6802
imp 495 6803
imp 1803 1795
imp 387 6805
imp 1500 6806
all 6807
spec 478 17 1765
spec 6808 6 6809
spec 6804 1 6810
mp 383 6811 1765
spec 483 5 1765
mp 1259 6812 6813
mp 1286 6814 1765
= 1264 0
imp 6816 191
= 304 756
imp 6818 89
all 6819
imp 6820 89
= 8 5504
imp 6822 89
all 6823
imp 6824 89
s 5504
+ 6826 1
= 6827 691
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
imp 6825 6832
imp 6833 89
imp 6834 89
imp 1782 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 6821 6840
imp 1500 6841
imp 6842 89
imp 6817 6843
imp 6844 89
imp 6845 89
imp 1768 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 503 1254
imp 6734 1254
imp 5500 527
all 6854
all 6855
imp 6856 5520
imp 6857 89
imp 6858 89
imp 232 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6867 6753
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 6739 6872
imp 495 6873
imp 6874 89
imp 6853 6875
imp 6876 89
imp 6877 89
imp 6852 6878
imp 6879 89
spec 6849 6 1765
imp 1505 6774
imp 191 6774
imp 4096 6123
imp 6884 89
imp 6885 89
imp 232 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
imp 6894 3833
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 308 6899
imp 1500 6900
imp 6901 89
imp 6883 6902
imp 6903 89
imp 6904 89
imp 6882 6905
imp 6906 89
+ 452 1
= 6908 1264
imp 6909 89
all 6910
imp 6911 89
* 17 252
+ 6913 1
= 6914 5
imp 6915 89
all 6916
imp 6917 89
= 8 6913
imp 6919 89
all 6920
imp 6921 89
= 452 1
imp 6922 6923
imp 6918 6924
spec 214 798 1765
spec 6925 256 6926
= 6745 5
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
imp 6932 6743
spec 490 256 1765
spec 6933 798 6934
mp 6652 6935 1765
mp 6912 6927 6936
mp 1269 6937 1765
imp 752 416
all 6939
all 6940
= 6354 758
imp 6942 89
all 6943
imp 6944 89
+ 763 6352
= 17 6946
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
imp 6945 6951
imp 6952 89
imp 6953 89
imp 6941 6954
imp 6955 89
imp 6956 89
imp 232 6957
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 6867 6907
imp 1500 6966
imp 3139 2436
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 308 6972
imp 1956 6973
imp 6974 89
imp 855 6975
imp 6976 89
imp 6977 89
imp 3125 6978
imp 6979 89
imp 1782 6980
imp 1956 6981
all 6982
spec 880 112 1765
spec 6983 6 6984
spec 6967 798 6985
mp 495 6986 1765
= 2966 5506
imp 6988 89
all 6989
imp 6990 89
+ 5511 2964
= 17 6992
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 6991 6997
imp 6998 89
imp 6999 89
imp 6856 7000
imp 7001 89
imp 7002 89
imp 232 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 558 7011
= 3035 758
imp 7013 89
all 7014
imp 7015 89
+ 763 3033
= 17 7017
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
imp 7016 7022
imp 7023 89
imp 7024 89
imp 6143 7025
imp 7026 89
imp 7027 89
imp 232 7028
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
all 7034
imp 7035 89
imp 1782 7036
all 7037
spec 1248 112 1765
spec 7038 5 7039
spec 7012 1 7040
mp 447 7041 1765
mp 6965 6987 7042
subst 6907 798 256 6938 7043
mp 6880 6881 7044
intro 7045
mp 6851 1765 7046
intro 7047
imp 6734 393
imp 558 6753
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
imp 6739 7054
imp 495 7055
imp 7056 89
imp 7049 7057
imp 7058 89
imp 7059 89
imp 504 7060
imp 7061 89
spec 6849 5 1765
imp 6816 505
imp 1552 6835
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
imp 6821 7069
imp 1500 7070
imp 7071 89
imp 7064 7072
imp 7073 89
imp 7074 89
imp 1506 7075
imp 7076 89
imp 6749 7077
imp 6743 7078
imp 558 7079
imp 6821 7080
imp 1500 7081
= 304 5504
imp 7083 89
all 7084
imp 7085 89
= 756 0
imp 7087 393
= 8 4097
imp 7089 89
all 7090
imp 7091 89
s 4097
+ 7093 1
= 7094 310
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 7092 7099
imp 7100 89
imp 7101 89
imp 3139 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
imp 7086 7107
imp 1956 7108
imp 7109 89
imp 7088 7110
imp 7111 89
imp 7112 89
imp 3125 7113
imp 7114 89
imp 6831 7115
imp 6825 7116
imp 1782 7117
imp 7086 7118
imp 1956 7119
all 7120
spec 3194 256 3195
spec 7121 5 7122
spec 7082 1 7123
mp 495 7124 1765
spec 483 168 1765
mp 6739 7125 7126
mp 447 7127 1765
= 330 1264
imp 7129 89
all 7130
imp 7131 89
= 25 420
imp 7133 89
all 7134
imp 7135 89
imp 1634 108
imp 7136 7137
spec 125 1 1765
spec 124 168 7139
spec 7138 256 7140
mp 1263 7141 1765
spec 102 168 1765
mp 7132 7142 7143
mp 6645 7128 7144
mp 6651 7145 1765
mp 7062 7063 7146
intro 7147
mp 6851 1765 7148
intro 7149
mp 6652 7048 7150
intro 7151
dne 7152
intro 7153
mp 1269 1765 1765
intro 7155
intro 7156
mp 1271 1765 7157
intro 7158
dne 7159
mp 1269 7154 7160
intro 7161
mp 1263 1765 1765
intro 7163
intro 7164
mp 1271 1765 7165
intro 7166
dne 7167
mp 1263 7162 7168
intro 7169
mp 1272 1765 1765
intro 7171
intro 7172
mp 1274 1765 7173
intro 7174
dne 7175
mp 1272 7170 7176
intro 7177
mp 447 1765 1765
intro 7179
intro 7180
mp 1274 1765 7181
intro 7182
dne 7183
mp 447 7178 7184
intro 7185
mp 1275 7186 1765
mp 6851 1765 7187
intro 7188
gen 7189
mp 1277 6815 7190
intro 7191
dne 7192
mp 6769 1765 7193
intro 7194
gen 7195
mp 1288 1765 7196
intro 7197
dne 7198
intro 7199
gen 7200
mp 6673 6733 7201
intro 7202
gen 7203
mp 1292 6634 7204
intro 7205
* 127 395
s 7207
+ 7208 1
= 7209 5506
imp 7210 89
all 7211
imp 7212 89
+ 5511 7207
= 17 7214
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 7213 7219
imp 7220 89
imp 7221 89
imp 6018 7222
imp 7223 89
imp 7224 89
imp 232 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
* 252 309
s 7234
+ 7235 1
= 7236 4099
imp 7237 89
all 7238
imp 7239 89
+ 4104 7234
= 17 7241
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
imp 7240 7246
imp 7247 89
imp 7248 89
imp 6110 7249
imp 7250 89
imp 7251 89
imp 232 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
= 7 958
imp 7261 89
all 7262
imp 7263 89
* 1 958
+ 7265 5
= 395 7266
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
imp 7264 7271
imp 7272 89
imp 7273 251
imp 4093 7274
all 7275
all 7276
imp 7277 89
imp 7248 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
all 7284
imp 1084 251
imp 3029 7286
all 7287
all 7288
imp 7289 89
imp 6207 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
= 511 1154
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
imp 1152 7303
imp 7304 89
imp 7305 251
imp 399 7306
all 7307
all 7308
imp 7309 89
imp 435 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
all 7318
all 7319
spec 1177 5 1765
spec 7320 1 7321
spec 1175 329 7322
spec 7298 3275 7323
* 395 400
s 7325
+ 7326 1
= 7327 3038
imp 7328 89
all 7329
imp 7330 89
+ 3043 7325
= 17 7332
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
imp 7331 7337
imp 7338 89
imp 7339 89
imp 3032 7340
imp 7341 89
imp 7342 89
imp 232 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 4175 1977
all 7352
all 7353
* 309 511
s 7355
+ 7356 1
= 7357 4181
imp 7358 89
all 7359
imp 7360 89
+ 4186 7355
= 17 7362
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
imp 7361 7367
imp 7368 89
imp 7369 89
imp 7354 7370
imp 7371 89
imp 7372 89
imp 232 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
= 112 225
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 223 7386
imp 7387 89
= 252 244
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
imp 242 7393
imp 7394 89
= 252 1517
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
imp 1516 7400
imp 7401 89
imp 7395 7402
imp 3029 7403
all 7404
all 7405
= 112 7332
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
imp 7331 7411
imp 7412 89
imp 7413 89
imp 7406 7414
imp 7415 89
imp 7416 89
imp 7388 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
spec 7379 5 1765
spec 7420 1 1765
* 51 112
s 7425
= 217 7426
imp 7427 89
all 7428
imp 7429 89
* 1 7426
+ 7431 51
= 127 7432
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
imp 7430 7437
imp 7438 89
= 304 748
imp 7440 89
all 7441
imp 7442 89
= 304 1896
imp 7444 89
all 7445
imp 7446 89
* 51 127
s 7448
= 7 7449
imp 7450 89
all 7451
imp 7452 89
* 1 7449
+ 7454 5
= 252 7455
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
imp 7453 7460
imp 7461 89
* 51 17
s 7463
= 7 7464
imp 7465 89
all 7466
imp 7467 89
* 1 7464
+ 7469 5
= 112 7470
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
imp 7468 7475
imp 7476 89
imp 7462 7477
imp 7447 7478
spec 7276 0 1765
spec 7479 51 7480
spec 483 252 1765
mp 7443 7481 7482
mp 7439 7483 1765
mp 232 1765 7484
= 5 309
imp 7486 89
* 256 252
s 7488
= 514 7489
imp 7490 89
all 7491
imp 7492 89
* 1 7489
+ 7494 512
= 395 7495
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
imp 7493 7500
imp 7501 89
+ 256 1
= 7503 1981
imp 7504 89
all 7505
imp 7506 89
= 1265 2074
imp 7508 89
all 7509
imp 7510 89
* 1264 395
s 7512
= 7 7513
imp 7514 89
all 7515
imp 7516 89
* 1 7513
+ 7518 5
= 309 7519
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
imp 7517 7524
imp 7525 89
* 1264 127
s 7527
= 7 7528
imp 7529 89
all 7530
imp 7531 89
* 1 7528
+ 7533 5
= 252 7534
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
imp 7532 7539
imp 7540 89
imp 7526 7541
imp 7511 7542
* 1 400
imp 1161 7273
imp 4175 7545
all 7546
spec 7547 6 1765
spec 7543 7544 7548
= 1265 6
imp 7550 89
all 7551
imp 7552 89
imp 1862 7553
spec 175 6 1765
spec 7554 309 7555
mp 1445 7556 1765
mp 7507 7549 7557
= 330 511
imp 7559 89
all 7560
imp 7561 89
* 329 395
s 7563
= 7 7564
imp 7565 89
all 7566
imp 7567 89
* 1 7564
+ 7569 5
= 309 7570
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
imp 7568 7575
imp 7576 89
= 1512 7513
imp 7578 89
all 7579
imp 7580 89
+ 7518 1510
= 309 7582
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
imp 7581 7587
imp 7588 89
imp 7577 7589
imp 7562 7590
* 256 309
s 7592
= 1964 7593
imp 7594 89
all 7595
imp 7596 89
* 1 7593
+ 7598 1962
= 400 7599
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
imp 7597 7604
imp 7605 89
imp 1161 7606
imp 1960 7607
all 7608
spec 7609 5 1765
spec 7591 1 7610
mp 1445 7611 1765
all 7547
imp 4224 1194
all 7614
all 7615
= 330 2074
imp 7617 89
all 7618
imp 7619 89
imp 683 7577
imp 7620 7621
imp 7616 7622
s 2054
= 169 7624
imp 7625 89
all 7626
imp 7627 89
* 168 511
s 7629
= 7 7630
imp 7631 89
all 7632
imp 7633 89
* 1 7630
+ 7635 5
= 1509 7636
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 7634 7641
imp 7642 89
imp 7643 1161
imp 7628 7644
all 7645
all 7646
imp 7273 1161
imp 4175 7648
imp 7647 7649
all 7650
* 168 1509
s 7652
= 7 7653
imp 7654 89
all 7655
imp 7656 89
* 1 7653
+ 7658 5
= 1961 7659
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
imp 7657 7664
imp 7665 89
imp 7666 1193
imp 1069 7667
all 7668
all 7669
imp 1084 1193
imp 1201 7671
imp 7670 7672
all 7673
all 7674
* 168 1961
s 7676
= 7 7677
imp 7678 89
all 7679
imp 7680 89
* 1 7677
+ 7682 5
= 2054 7683
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
imp 7681 7688
imp 7689 89
= 1509 1077
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
imp 1075 7695
imp 7696 89
imp 7690 7697
imp 1069 7698
all 7699
all 7700
= 400 1125
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
imp 1123 7706
imp 7707 89
imp 7708 7643
imp 1201 7709
imp 7701 7710
all 7711
all 7712
all 7713
* 168 2054
s 7715
= 7 7716
imp 7717 89
all 7718
imp 7719 89
* 1 7716
+ 7721 5
= 2166 7722
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
imp 7720 7727
imp 7728 89
imp 7729 1084
imp 1069 7730
all 7731
all 7732
imp 1208 7666
imp 1201 7734
imp 7733 7735
all 7736
all 7737
all 7738
all 7739
= 2253 1186
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
imp 1184 7745
imp 7746 89
imp 7747 1084
imp 1069 7748
all 7749
all 7750
= 2054 1077
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
imp 1075 7756
imp 7757 89
imp 1208 7758
imp 1201 7759
imp 7751 7760
all 7761
all 7762
all 7763
all 7764
all 7765
spec 1217 252 1765
spec 7766 127 7767
spec 7740 112 7768
spec 7714 17 7769
spec 7675 1896 7770
spec 7651 5 7771
spec 7623 1 7772
mp 7613 7773 1765
mp 4093 7774 1765
mp 251 7775 1765
mp 7273 7612 7776
mp 7502 7558 7777
intro 7778
= 25 400
imp 7780 89
all 7781
imp 7782 89
imp 2836 89
imp 7784 1862
imp 121 7785
spec 210 5 1765
spec 7786 309 7787
= 330 6
imp 7789 89
all 7790
imp 7791 89
imp 7792 121
spec 896 5 1765
spec 7793 309 7794
mp 4093 7795 1765
mp 7783 7788 7796
mp 7487 7797 1765
mp 1445 7779 7798
mp 526 1765 7799
intro 7800
* 17 1509
s 7802
+ 7803 1
* 6635 127
s 7805
= 7804 7806
imp 7807 89
all 7808
imp 7809 89
* 1 7806
+ 7811 7802
= 252 7812
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
imp 7810 7817
imp 7818 89
subst 1752 5 309 1765 2484
* 4228 127
s 7821
= 1512 7822
imp 7823 89
all 7824
imp 7825 89
* 1 7822
+ 7827 1510
= 252 7828
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
imp 7826 7833
imp 7834 89
* 1981 112
s 7836
= 7 7837
imp 7838 89
all 7839
imp 7840 89
* 1 7837
+ 7842 5
= 127 7843
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
imp 7841 7848
imp 7849 89
= 2201 7837
imp 7851 89
all 7852
imp 7853 89
+ 7842 309
= 127 7855
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
imp 7854 7860
imp 7861 89
* 2074 127
s 7863
= 3561 7864
imp 7865 89
all 7866
imp 7867 89
* 1 7864
+ 7869 400
= 252 7870
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
imp 7868 7875
imp 7876 89
= 7 7864
imp 7878 89
all 7879
imp 7880 89
+ 7869 5
= 252 7882
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
imp 7881 7887
imp 7888 89
= 309 1
imp 7889 7890
imp 7877 7891
* 4171 252
s 7893
= 169 7894
imp 7895 89
all 7896
imp 7897 89
* 1 7894
+ 7899 17
= 395 7900
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
imp 7898 7905
imp 7906 89
= 7 7894
imp 7908 89
all 7909
imp 7910 89
+ 7899 5
= 395 7912
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
imp 7911 7917
imp 7918 89
imp 7919 104
imp 7907 7920
all 7921
= 169 7564
imp 7923 89
all 7924
imp 7925 89
+ 7569 17
= 309 7927
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
imp 7926 7932
imp 7933 89
imp 7577 104
imp 7934 7935
all 7936
all 7937
= 400 664
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
imp 662 7943
imp 7944 89
= 400 676
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
imp 675 7950
imp 7951 89
imp 7952 104
imp 7945 7953
all 7954
all 7955
all 7956
spec 689 112 1765
spec 7957 17 7958
spec 7938 309 7959
spec 7922 395 7960
spec 7892 1 7961
* 1981 252
s 7963
= 2201 7964
imp 7965 89
all 7966
imp 7967 89
* 1 7964
+ 7969 309
= 395 7970
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
imp 7968 7975
imp 7976 89
= 3561 1981
imp 7978 89
all 7979
imp 7980 89
+ 2074 1
= 7982 2074
imp 7983 89
all 7984
imp 7985 89
* 2074 395
s 7987
= 7 7988
imp 7989 89
all 7990
imp 7991 89
* 1 7988
+ 7993 5
= 309 7994
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
imp 7992 7999
imp 8000 89
imp 8001 7889
imp 7986 8002
spec 7547 309 1765
spec 8003 395 8004
spec 92 1896 1765
mp 7981 8005 8006
mp 7977 8007 1765
mp 7862 7962 8008
= 169 1002
imp 8010 89
all 8011
imp 8012 89
* 1 1002
+ 8014 17
= 252 8015
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
imp 8013 8020
imp 8021 89
subst 8022 5 309 1765 1765
mp 7850 8009 8023
subst 7835 395 1 8024 1765
subst 7819 309 5 7820 8025
mp 526 1765 8026
intro 8027
mp 7487 7801 8028
intro 8029
dne 8030
intro 8031
intro 8032
gen 8033
gen 8034
mp 6110 1765 8035
mp 7248 8036 1765
intro 8037
mp 7251 7485 8038
intro 8039
mp 7254 7424 8040
intro 8041
mp 7422 7423 8042
intro 8043
intro 8044
mp 7277 1765 1765
intro 8046
intro 8047
mp 7279 1765 8048
intro 8049
dne 8050
mp 7277 8045 8051
intro 8052
mp 7248 1765 1765
intro 8054
intro 8055
mp 7279 1765 8056
intro 8057
dne 8058
mp 7248 8053 8059
intro 8060
mp 7280 8061 1765
mp 7381 1765 8062
intro 8063
gen 8064
mp 7282 1765 8065
intro 8066
dne 8067
mp 7351 1765 8068
intro 8069
gen 8070
mp 7285 7324 8071
intro 8072
dne 8073
intro 8074
mp 435 1765 1765
intro 8076
intro 8077
mp 821 1765 8078
intro 8079
dne 8080
mp 435 8075 8081
intro 8082
mp 820 1765 1765
intro 8084
intro 8085
mp 821 1765 8086
intro 8087
dne 8088
mp 820 8083 8089
intro 8090
mp 822 1765 1765
intro 8092
intro 8093
mp 824 1765 8094
intro 8095
dne 8096
mp 822 8091 8097
intro 8098
mp 232 1765 1765
intro 8100
intro 8101
mp 824 1765 8102
intro 8103
dne 8104
mp 232 8099 8105
intro 8106
mp 825 8107 1765
mp 7260 1765 8108
intro 8109
gen 8110
mp 827 1765 8111
intro 8112
dne 8113
mp 7233 1765 8114
intro 8115
gen 8116
mp 830 1765 8117
intro 8118
dne 8119
intro 8120
gen 8121
gen 8122
gen 8123
mp 1249 7206 8124
intro 8125
* 329 309
s 8127
= 7 8128
imp 8129 89
all 8130
imp 8131 89
* 1 8128
+ 8133 5
= 400 8134
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
imp 8132 8139
imp 8140 89
imp 8141 89
all 8142
imp 1193 89
all 8144
imp 8145 89
= 1509 244
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
imp 242 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
all 8156
spec 746 395 1765
spec 8157 252 8158
spec 8146 5 8159
= 169 8128
imp 8161 89
all 8162
imp 8163 89
+ 8133 17
= 400 8165
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
imp 8164 8170
imp 8171 89
* 420 400
s 8173
= 7 8174
imp 8175 89
all 8176
imp 8177 89
* 1 8174
+ 8179 5
= 511 8180
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
imp 8178 8185
imp 8186 89
= 169 961
imp 8188 89
all 8189
imp 8190 89
* 1 961
+ 8192 17
= 395 8193
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
imp 8191 8198
imp 8199 89
= 7 961
imp 8201 89
all 8202
imp 8203 89
+ 8192 5
= 395 8205
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 8204 8210
imp 8211 89
* 420 395
s 8213
= 169 8214
imp 8215 89
all 8216
imp 8217 89
* 1 8214
+ 8219 17
= 309 8220
imp 8221 89
all 8222
imp 8223 89
imp 8224 89
imp 8218 8225
imp 8226 89
= 7 8214
imp 8228 89
all 8229
imp 8230 89
+ 8219 5
= 309 8232
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
imp 8231 8237
imp 8238 89
imp 8239 104
imp 8227 8240
* 531 309
s 8242
= 169 8243
imp 8244 89
all 8245
imp 8246 89
* 1 8243
+ 8248 17
= 400 8249
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
imp 8247 8254
imp 8255 89
= 7 8243
imp 8257 89
all 8258
imp 8259 89
+ 8248 5
= 400 8261
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
imp 8260 8266
imp 8267 89
imp 8268 104
imp 8256 8269
all 8270
* 329 400
s 8272
= 169 8273
imp 8274 89
all 8275
imp 8276 89
* 1 8273
+ 8278 17
= 511 8279
imp 8280 89
all 8281
imp 8282 89
imp 8283 89
imp 8277 8284
imp 8285 89
= 7 8273
imp 8287 89
all 8288
imp 8289 89
+ 8278 5
= 511 8291
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
imp 8290 8296
imp 8297 89
imp 8298 104
imp 8286 8299
all 8300
all 8301
= 1509 664
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
imp 662 8307
imp 8308 89
= 1509 676
imp 8310 89
all 8311
imp 8312 89
imp 8313 89
imp 675 8314
imp 8315 89
imp 8316 104
imp 8309 8317
all 8318
all 8319
all 8320
spec 689 252 1765
spec 8321 127 8322
spec 8302 17 8323
spec 8271 1 8324
spec 8241 5 8325
= 563 252
imp 8327 89
all 8328
imp 8329 89
imp 8187 8239
imp 8330 8331
imp 399 7644
all 8333
spec 8334 17 1765
spec 8332 1 8335
mp 3502 8336 1765
mp 8141 8337 1765
mp 8212 8326 8338
mp 8200 8339 1765
subst 8187 1 5 8340 1765
mp 8172 1765 8341
intro 8342
gen 8343
mp 8143 8160 8344
intro 8345
dne 8346
intro 8347
intro 8348
intro 8349
gen 8350
gen 8351
gen 8352
gen 8353
gen 8354
gen 8355
gen 8356
mp 1218 8126 8357
intro 8358
imp 562 908
imp 308 8360
all 8361
+ 252 17
+ 8363 1
= 8364 5
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
imp 8362 8369
imp 8370 89
imp 8371 89
imp 308 8372
imp 8373 89
imp 8374 89
all 8375
+ 395 112
+ 8377 1
= 8378 5
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
imp 911 8383
imp 8384 89
imp 8385 89
imp 308 8386
imp 8387 89
imp 8388 89
all 8389
imp 8390 89
spec 921 113 1765
spec 8391 5 8392
imp 1193 251
imp 510 8394
all 8395
all 8396
imp 8397 89
imp 1362 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 8403 89
all 8404
imp 8405 89
imp 1161 1132
imp 399 8407
all 8408
all 8409
imp 8410 89
all 8411
imp 1556 908
imp 308 8413
all 8414
imp 1193 1132
imp 510 8416
all 8417
all 8418
imp 8419 89
all 8420
imp 8421 89
imp 2601 8422
imp 8415 8423
imp 308 8424
= 2038 5
imp 8426 89
all 8427
imp 8428 89
imp 7643 1132
imp 1069 8430
all 8431
all 8432
imp 8433 89
all 8434
imp 8435 89
imp 8429 8436
imp 911 8437
imp 308 8438
all 8439
= 2155 5
imp 8441 89
all 8442
imp 8443 89
= 1961 1077
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
imp 1075 8449
imp 8450 89
imp 8451 1132
imp 1069 8452
all 8453
all 8454
imp 8455 89
all 8456
imp 8457 89
imp 8444 8458
imp 911 8459
imp 308 8460
all 8461
all 8462
spec 1145 127 1765
spec 8463 112 8464
spec 8440 17 8465
spec 8425 1 8466
mp 308 8467 1765
mp 8362 8468 1765
= 1501 8363
imp 8470 89
all 8471
imp 8472 89
= 1945 8377
imp 8474 89
all 8475
imp 8476 89
imp 8382 2601
imp 8477 8478
= 2038 17
imp 8480 89
all 8481
imp 8482 89
imp 108 8429
imp 8483 8484
all 8485
spec 125 127 1765
spec 8486 5805 8487
spec 8479 1 8488
= 5805 5805
spec 8471 5 1765
refl 5805
law 8492
mp 8490 8491 8493
intro 8494
mp 8473 8489 8495
mp 8368 8496 1765
mp 3779 8469 8497
imp 7643 251
imp 1445 8499
all 8500
all 8501
imp 8502 89
imp 4613 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
all 8509
imp 8510 89
* 531 112
s 8512
= 563 8513
imp 8514 89
all 8515
imp 8516 89
* 1 8513
+ 8518 127
= 5 8519
imp 8520 89
all 8521
imp 8522 89
imp 8523 89
imp 8517 8524
imp 8525 89
= 127 7266
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
imp 7264 8531
imp 8532 89
= 112 7266
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
imp 7264 8538
imp 8539 89
imp 8533 8540
imp 510 8541
all 8542
all 8543
imp 8544 89
imp 8526 8545
imp 8546 89
imp 8547 89
all 8548
imp 1556 993
imp 308 8550
all 8551
imp 2105 1055
imp 308 8553
all 8554
* 748 127
s 8556
= 169 8557
imp 8558 89
all 8559
imp 8560 89
* 1 8557
+ 8562 17
= 5 8563
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
imp 8561 8568
imp 8569 89
= 252 1077
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
imp 1075 8575
imp 8576 89
imp 8577 1091
imp 1445 8578
all 8579
all 8580
imp 8581 89
imp 8570 8582
imp 8583 89
imp 8584 89
all 8585
imp 8586 89
imp 451 8587
imp 8555 8588
imp 499 8589
imp 451 949
imp 308 8591
all 8592
= 5 8193
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
imp 8191 8598
imp 8599 89
= 395 1154
imp 8601 89
all 8602
imp 8603 89
imp 8604 89
imp 1152 8605
imp 8606 89
= 112 1154
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
imp 1152 8612
imp 8613 89
imp 8607 8614
imp 1069 8615
all 8616
all 8617
imp 8618 89
imp 8600 8619
imp 8620 89
imp 8621 89
all 8622
imp 8623 89
imp 562 8624
imp 8593 8625
imp 945 8626
all 8627
spec 1107 1 1765
spec 1106 5 8629
spec 8628 112 8630
spec 8590 17 8631
mp 387 8632 1765
mp 8552 8633 1765
= 8378 17
imp 8635 89
all 8636
imp 8637 89
= 113 8377
imp 8639 89
all 8640
imp 8641 89
+ 309 127
= 128 8643
imp 8644 89
all 8645
imp 8646 89
+ 8643 1
= 8648 5
imp 8649 89
all 8650
imp 8651 89
imp 8652 1117
imp 8647 8653
spec 6449 8363 6450
spec 8654 5 8655
+ 17 252
= 8657 8363
spec 8640 252 1765
spec 5757 252 5758
mp 8658 8659 8660
intro 8661
mp 8642 8656 8662
mp 8638 8663 1765
mp 117 8634 8664
= 2106 1898
imp 8666 89
all 8667
imp 8668 89
+ 1903 395
= 17 8670
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
imp 8669 8675
imp 8676 89
imp 7666 251
imp 1892 8678
all 8679
all 8680
imp 8681 89
imp 8677 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
spec 8688 1 1765
imp 1193 8540
imp 510 8692
all 8693
all 8694
imp 8695 89
imp 8526 8696
imp 8697 89
spec 8506 17 1765
mp 8526 1765 1765
= 330 400
imp 8701 89
all 8702
imp 8703 89
= 252 7570
imp 8705 89
all 8706
imp 8707 89
imp 8708 89
imp 7568 8709
imp 8710 89
= 127 7570
imp 8712 89
all 8713
imp 8714 89
imp 8715 89
imp 7568 8716
imp 8717 89
imp 8711 8718
imp 8704 8719
= 252 1154
imp 8721 89
all 8722
imp 8723 89
imp 8724 89
imp 1152 8725
imp 8726 89
imp 8607 8727
imp 1892 8728
all 8729
spec 8730 5 1765
spec 8720 1 8731
mp 510 8732 1765
* 329 511
s 8734
= 7 8735
imp 8736 89
all 8737
imp 8738 89
* 1 8735
+ 8740 5
= 1509 8741
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
imp 8739 8746
imp 8747 89
imp 8748 8711
imp 8704 8749
imp 7666 8607
imp 1892 8751
all 8752
spec 8753 5 1765
spec 8750 1 8754
mp 510 8755 1765
mp 1193 8756 1765
mp 8533 8733 8757
intro 8758
intro 8759
gen 8760
gen 8761
mp 8695 8700 8762
intro 8763
mp 8698 8699 8764
intro 8765
mp 8508 8691 8766
intro 8767
intro 8768
mp 8544 1765 1765
intro 8770
intro 8771
mp 8546 1765 8772
intro 8773
dne 8774
mp 8544 8769 8775
intro 8776
intro 8700
intro 8778
mp 8546 1765 8779
intro 8780
dne 8781
mp 8526 8777 8782
intro 8783
mp 8547 8784 1765
mp 8690 1765 8785
intro 8786
gen 8787
mp 8549 8665 8788
intro 8789
dne 8790
mp 8511 1765 8791
intro 8792
gen 8793
mp 8412 8498 8794
intro 8795
dne 8796
intro 8797
mp 8368 1765 1765
intro 8799
intro 8800
mp 8370 1765 8801
intro 8802
dne 8803
mp 8368 8798 8804
intro 8805
mp 8362 1765 1765
intro 8807
intro 8808
mp 8370 1765 8809
intro 8810
dne 8811
mp 8362 8806 8812
intro 8813
mp 8371 1765 1765
intro 8815
intro 8816
mp 8373 1765 8817
intro 8818
dne 8819
mp 8371 8814 8820
intro 8821
mp 308 1765 1765
intro 8823
intro 8824
mp 8373 1765 8825
intro 8826
dne 8827
mp 308 8822 8828
intro 8829
mp 8374 8830 1765
mp 8406 1765 8831
intro 8832
gen 8833
mp 8376 8393 8834
intro 8835
dne 8836
gen 8837
gen 8838
gen 8839
gen 8840
mp 1178 8359 8841
intro 8842
= 169 127
imp 8844 89
all 8845
imp 8846 89
imp 1161 8540
imp 8847 8848
all 8849
all 8850
imp 8851 89
all 8852
imp 8853 89
imp 451 8854
all 8855
spec 8855 5 1765
spec 92 5 1765
mp 3372 8857 8858
intro 8859
= 169 420
imp 8861 89
all 8862
imp 8863 89
imp 8864 8848
all 8865
all 8866
imp 8867 89
all 8868
imp 8869 89
imp 1000 8870
imp 8855 8871
all 8872
= 2 17
imp 8874 89
all 8875
imp 8876 89
imp 236 1133
all 8878
all 8879
imp 8880 89
all 8881
imp 8882 89
imp 8877 8883
ind 8855
= 0 244
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
imp 242 8890
imp 8891 89
imp 7273 8892
imp 236 8893
all 8894
all 8895
spec 8881 0 1765
= 330 0
imp 8898 89
all 8899
imp 8900 89
imp 97 1862
imp 8901 8902
spec 3293 0 3295
spec 8903 5 8904
mp 236 8905 1765
spec 97 5 1765
mp 8877 8906 8907
mp 3268 3269 8908
intro 8909
dne 8910
intro 8911
intro 8912
gen 8913
gen 8914
mp 8896 8897 8915
intro 8916
intro 8917
mp 8884 8885 8918
mp 451 1765 1765
= 169 531
imp 8921 89
all 8922
imp 8923 89
imp 1193 1091
imp 8924 8925
all 8926
all 8927
imp 8928 89
all 8929
imp 8930 89
imp 7577 89
all 8932
imp 1161 89
all 8934
imp 8935 89
= 511 244
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
imp 242 8941
imp 8942 89
imp 8943 89
all 8944
imp 8945 89
all 8946
spec 746 252 1765
spec 8947 127 8948
spec 8936 5 8949
imp 7643 8614
imp 752 8951
all 8952
all 8953
imp 8954 89
all 8955
imp 8956 89
* 420 252
s 8958
= 169 8959
imp 8960 89
all 8961
imp 8962 89
* 1 8959
+ 8964 17
= 5 8965
imp 8966 89
all 8967
imp 8968 89
imp 8969 89
imp 8963 8970
imp 8971 89
imp 8727 8614
imp 399 8973
all 8974
all 8975
imp 8976 89
imp 8972 8977
imp 8978 89
imp 8979 89
all 8980
= 59 395
imp 8982 89
all 8983
imp 8984 89
imp 1556 8985
imp 308 8986
all 8987
* 531 395
s 8989
= 169 8990
imp 8991 89
all 8992
imp 8993 89
* 1 8990
+ 8995 17
= 5 8996
imp 8997 89
all 8998
imp 8999 89
imp 9000 89
imp 8994 9001
imp 9002 89
= 395 1186
imp 9004 89
all 9005
imp 9006 89
imp 9007 89
imp 1184 9008
imp 9009 89
= 112 1186
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
imp 1184 9015
imp 9016 89
imp 9010 9017
imp 510 9018
all 9019
all 9020
imp 9021 89
imp 9003 9022
imp 9023 89
imp 9024 89
all 9025
imp 9026 89
imp 1556 9027
imp 8988 9028
imp 1487 9029
= 59 309
imp 9031 89
all 9032
imp 9033 89
imp 451 9034
imp 308 9035
all 9036
= 5 8165
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
imp 8164 9042
imp 9043 89
= 309 7636
imp 9045 89
all 9046
imp 9047 89
imp 9048 89
imp 7634 9049
imp 9050 89
= 112 7636
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
imp 7634 9056
imp 9057 89
imp 9051 9058
imp 1069 9059
all 9060
all 9061
imp 9062 89
imp 9044 9063
imp 9064 89
imp 9065 89
all 9066
imp 9067 89
imp 2105 9068
imp 9037 9069
imp 2154 9070
all 9071
= 400 1077
imp 9073 89
all 9074
imp 9075 89
imp 9076 89
imp 1075 9077
imp 9078 89
imp 9079 1091
imp 1069 9080
all 9081
all 9082
imp 9083 89
imp 1065 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
imp 451 9089
imp 1058 9090
imp 499 9091
all 9092
all 9093
spec 1107 5 1765
spec 9094 112 9095
spec 9072 17 9096
spec 9030 1 9097
mp 945 9098 1765
imp 2200 8985
imp 308 9100
spec 9101 1 1765
mp 308 9102 1765
= 128 395
imp 9104 89
all 9105
imp 9106 89
imp 3779 108
imp 3943 9108
spec 124 112 7139
spec 9109 252 9110
mp 562 9111 1765
mp 9107 9112 1765
mp 2105 9103 9113
intro 9114
intro 9115
gen 9116
mp 952 9099 9117
= 2038 127
imp 9119 89
all 9120
imp 9121 89
imp 8444 108
imp 7783 9123
spec 124 395 7139
spec 9124 112 9125
* 420 309
s 9127
= 7 9128
imp 9129 89
all 9130
imp 9131 89
* 1 9128
+ 9133 5
= 400 9134
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
imp 9132 9139
imp 9140 89
imp 9141 3560
= 8 511
imp 9143 89
all 9144
imp 9145 89
imp 1193 9146
all 9147
= 8 1509
imp 9149 89
all 9150
imp 9151 89
imp 8153 9152
all 9153
all 9154
spec 1112 395 1765
spec 9155 252 9156
spec 9148 17 9157
spec 9142 1 9158
mp 7577 9159 1765
mp 2200 9126 9160
mp 9122 9161 1765
mp 562 9118 9162
imp 7666 9017
imp 5500 9164
all 9165
all 9166
imp 9167 89
all 9168
imp 9169 89
spec 9168 1 1765
= 5 252
imp 9172 89
= 330 309
imp 9174 89
all 9175
imp 9176 89
= 395 8291
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
imp 8290 9182
imp 9183 89
= 127 8291
imp 9185 89
all 9186
imp 9187 89
imp 9188 89
imp 8290 9189
imp 9190 89
imp 9184 9191
imp 9177 9192
= 252 7636
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
imp 7634 9198
imp 9199 89
imp 9051 9200
imp 1445 9201
all 9202
spec 9203 5 1765
spec 9193 1 9204
mp 399 9205 1765
* 329 1509
s 9207
= 7 9208
imp 9209 89
all 9210
imp 9211 89
* 1 9208
+ 9213 5
= 1961 9214
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
imp 9212 9219
imp 9220 89
imp 9221 9184
imp 9177 9222
imp 7690 9051
imp 1445 9224
all 9225
spec 9226 5 1765
spec 9223 1 9227
mp 399 9228 1765
mp 7643 9229 1765
mp 8727 9206 9230
intro 9231
spec 7786 252 7787
spec 7793 252 7794
mp 752 9234 1765
mp 2131 9233 9235
mp 9173 9236 1765
mp 399 9232 9237
mp 8614 1765 9238
intro 9239
* 6 400
s 9241
= 169 9242
imp 9243 89
all 9244
imp 9245 89
* 1 9242
+ 9247 17
= 127 9248
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
imp 9246 9253
imp 9254 89
subst 1752 5 252 1765 2484
* 748 511
s 9257
= 7 9258
imp 9259 89
all 9260
imp 9261 89
* 1 9258
+ 9263 5
= 1509 9264
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
imp 9262 9269
imp 9270 89
* 1896 400
s 9272
= 7 9273
imp 9274 89
all 9275
imp 9276 89
* 1 9273
+ 9278 5
= 127 9279
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
imp 9277 9284
imp 9285 89
= 563 9258
imp 9287 89
all 9288
imp 9289 89
+ 9263 127
= 1509 9291
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
imp 9290 9296
imp 9297 89
* 1896 1509
s 9299
= 1557 9300
imp 9301 89
all 9302
imp 9303 89
* 1 9300
+ 9305 252
= 1961 9306
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
imp 9304 9311
imp 9312 89
= 7 9300
imp 9314 89
all 9315
imp 9316 89
+ 9305 5
= 1961 9318
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
imp 9317 9323
imp 9324 89
imp 9325 2350
imp 9313 9326
* 1981 1961
s 9328
= 169 9329
imp 9330 89
all 9331
imp 9332 89
* 1 9329
+ 9334 17
= 2054 9335
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
imp 9333 9340
imp 9341 89
= 7 9329
imp 9343 89
all 9344
imp 9345 89
+ 9334 5
= 2054 9347
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
imp 9346 9352
imp 9353 89
imp 9354 104
imp 9342 9355
all 9356
* 329 2054
s 9358
= 169 9359
imp 9360 89
all 9361
imp 9362 89
* 1 9359
+ 9364 17
= 2166 9365
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
imp 9363 9370
imp 9371 89
= 7 9359
imp 9373 89
all 9374
imp 9375 89
+ 9364 5
= 2166 9377
imp 9378 89
all 9379
imp 9380 89
imp 9381 89
imp 9376 9382
imp 9383 89
imp 9384 104
imp 9372 9385
all 9386
all 9387
= 2253 664
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
imp 662 9393
imp 9394 89
= 2253 676
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
imp 675 9400
imp 9401 89
imp 9402 104
imp 9395 9403
all 9404
all 9405
all 9406
spec 689 511 1765
spec 9407 400 9408
spec 9388 252 9409
spec 9357 112 9410
spec 9327 1 9411
mp 9298 9412 1765
mp 9271 9413 1765
subst 9286 112 1 9414 1765
intro 9415
* 6 1509
s 9417
= 169 9418
imp 9419 89
all 9420
imp 9421 89
* 1 9418
+ 9423 17
= 1961 9424
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
imp 9422 9429
imp 9430 89
= 1 395
refl 252
law 9433
subst 9432 252 5 9256 9434
subst 9431 5 252 9435 1765
mp 9271 9416 9436
subst 9255 252 5 9256 9437
mp 8614 1765 9438
intro 9439
mp 9173 9240 9440
intro 9441
dne 9442
intro 9443
intro 9444
gen 9445
gen 9446
mp 8954 9171 9447
intro 9448
intro 9449
mp 8976 1765 1765
intro 9451
intro 9452
mp 8978 1765 9453
intro 9454
dne 9455
mp 8976 9450 9456
intro 9457
mp 8972 1765 1765
intro 9459
intro 9460
mp 8978 1765 9461
intro 9462
dne 9463
mp 8972 9458 9464
intro 9465
mp 8979 9466 1765
mp 9170 1765 9467
intro 9468
gen 9469
mp 8981 9163 9470
intro 9471
dne 9472
mp 8957 1765 9473
intro 9474
gen 9475
mp 8933 8950 9476
intro 9477
dne 9478
mp 8931 1765 9479
intro 9480
gen 9481
mp 8853 8920 9482
intro 9483
dne 9484
intro 9485
= 25 168
imp 9487 89
all 9488
imp 9489 89
imp 186 108
imp 9490 9491
spec 124 193 7139
spec 9492 17 9493
spec 102 1 1765
mp 102 9494 9495
mp 1000 9496 1765
mp 451 9486 9497
intro 9498
intro 9499
gen 9500
mp 8873 8919 9501
mp 8856 8860 9502
intro 9503
intro 9504
intro 9505
gen 9506
gen 9507
gen 9508
gen 9509
mp 1146 8843 9510
intro 9511
mp 248 1765 1765
intro 9513
intro 9514
mp 250 1765 9515
intro 9516
dne 9517
+ 5 243
= 9519 127
spec 3941 243 1765
* 5 658
+ 17 9522
= 9523 1
= 1 252
refl 127
law 9526
subst 9525 127 244 1765 9527
= 25 42
spec 15 5 1765
spec 9529 243 9530
subst 9524 244 127 9528 9531
mp 9520 9521 9532
intro 9533
mp 3943 1765 9534
intro 9535
gen 9536
mp 247 9518 9537
intro 9538
dne 9539
intro 9540
gen 9541
gen 9542
gen 9543
gen 9544
mp 1113 9512 9545
intro 9546
* 6 252
s 9548
* 9549 1
* 8959 17
s 9551
= 9550 9552
imp 9553 89
all 9554
imp 9555 89
imp 3261 9556
all 9557
imp 9558 89
all 9559
imp 204 949
imp 308 9561
all 9562
* 6 395
s 9564
* 9565 1
* 7564 17
s 9567
= 9566 9568
imp 9569 89
all 9570
imp 9571 89
imp 1000 9572
all 9573
imp 9574 89
all 9575
imp 9576 89
imp 9563 9577
imp 945 9578
spec 1017 17 1765
spec 9579 5 9580
mp 499 9581 1765
mp 1058 9582 1765
= 330 8959
imp 9584 89
all 9585
imp 9586 89
+ 8964 112
= 5 9588
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
imp 9587 9593
imp 9594 89
imp 1161 8614
imp 399 9596
all 9597
all 9598
imp 9599 89
imp 9595 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
* 658 5
s 9606
* 657 252
+ 9608 17
* 9607 9609
+ 252 9610
= 9611 664
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
imp 662 9616
imp 9617 89
* 8990 112
s 9619
* 8989 309
+ 9621 127
* 9620 9622
+ 309 9623
= 9624 1077
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
imp 1075 9629
imp 9630 89
imp 1084 9631
imp 1069 9632
all 9633
all 9634
imp 9635 89
imp 9618 9636
imp 9637 89
s 643
* 237 127
+ 9640 5
* 9639 9641
+ 127 9642
spec 9603 9643 1765
= 25 657
imp 9645 89
all 9646
imp 9647 89
imp 121 7792
spec 175 5 1765
spec 9649 237 9650
= 128 657
imp 9652 89
all 9653
imp 9654 89
= 25 127
imp 9656 89
all 9657
imp 9658 89
= 113 252
imp 9660 89
all 9661
imp 9662 89
imp 3779 121
imp 9663 9664
spec 4594 112 4595
spec 9665 237 9666
mp 9659 9667 1765
+ 7448 1
= 9669 657
imp 9670 89
all 9671
imp 9672 89
= 128 7448
imp 9674 89
all 9675
imp 9676 89
* 51 252
= 1501 9678
imp 9679 89
all 9680
imp 9681 89
+ 9678 1
= 9683 5
imp 9684 89
all 9685
imp 9686 89
imp 9687 3779
imp 9682 9688
= 1945 17
imp 9690 89
all 9691
imp 9692 89
imp 108 2601
imp 9693 9694
all 9695
spec 125 112 1765
spec 9696 7425 9697
spec 9689 237 9698
= 112 7425
imp 2350 3779
spec 110 112 1765
spec 9701 7425 9702
= 1 7448
spec 56 112 1765
refl 7425
law 9706
subst 9704 7425 112 9705 9707
mp 9700 9703 9708
mp 9677 9699 9709
= 304 420
imp 9711 89
all 9712
imp 9713 89
= 9683 421
imp 9715 89
all 9716
imp 9717 89
imp 3779 9718
imp 9714 9719
= 304 531
imp 9721 89
all 9722
imp 9723 89
+ 7463 1
= 9725 532
imp 9726 89
all 9727
imp 9728 89
imp 108 9729
imp 9724 9730
all 9731
= 9725 148
imp 9733 89
all 9734
imp 9735 89
imp 108 9736
imp 499 9737
all 9738
all 9739
spec 157 51 1765
spec 9740 168 9741
spec 9732 112 9742
spec 9720 112 9743
spec 483 17 1765
mp 6773 9744 9745
mp 1886 9746 2506
mp 9673 9710 9747
mp 9655 9668 9748
mp 9648 9651 9749
mp 662 1765 9750
* 1 9641
+ 9752 127
* 9753 238
+ 9754 5
= 9643 9755
spec 9613 9753 1765
s 1032
* 9758 9609
+ 252 9759
* 1 9609
+ 9761 252
* 9762 658
+ 9763 17
= 9760 9764
* 8959 1
s 9766
* 8958 395
+ 9768 5
* 9767 9769
+ 395 9770
* 1 9769
+ 9772 395
* 9773 8959
+ 9774 5
= 9771 9775
all 9776
* 8990 1
s 9778
* 8989 17
+ 9780 5
* 9779 9781
+ 17 9782
* 1 9781
+ 9784 17
* 9785 8990
+ 9786 5
= 9783 9787
all 9788
all 9789
spec 1030 237 1765
spec 9790 127 9791
spec 9777 5 9792
spec 9765 1 9793
mp 9756 9757 9794
intro 9795
mp 9615 9751 9796
intro 9797
mp 9618 1765 9798
* 1071 1
= 9800 9623
imp 9801 89
all 9802
imp 9803 89
* 8128 1
= 9805 5
imp 9806 89
all 9807
imp 9808 89
+ 400 5
= 9810 8165
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
imp 8164 9815
imp 9816 89
imp 9809 9817
imp 8172 9818
+ 9768 112
* 9552 9820
= 169 8174
imp 9822 89
all 9823
imp 9824 89
+ 8179 17
= 511 9826
imp 9827 89
all 9828
imp 9829 89
imp 9830 89
imp 9825 9831
imp 9832 89
* 8174 1
= 9834 5
imp 9835 89
all 9836
imp 9837 89
+ 511 5
= 9839 9826
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
imp 9825 9844
imp 9845 89
imp 9838 9846
imp 9833 9847
all 9848
= 169 8735
imp 9850 89
all 9851
imp 9852 89
+ 8740 17
= 1509 9854
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
imp 9853 9859
imp 9860 89
* 8735 1
= 9862 5
imp 9863 89
all 9864
imp 9865 89
+ 1509 5
= 9867 9854
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
imp 9853 9872
imp 9873 89
imp 9866 9874
imp 9861 9875
all 9876
all 9877
= 1961 664
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
imp 662 9883
imp 9884 89
+ 1961 5
= 9886 664
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
imp 662 9891
imp 9892 89
imp 1036 9893
imp 9885 9894
all 9895
all 9896
all 9897
spec 1050 395 1765
spec 9898 252 9899
spec 9878 5 9900
spec 9849 1 9901
spec 9819 9821 9902
mp 1084 9903 1765
= 9800 9620
imp 9905 89
all 9906
imp 9907 89
* 748 309
s 9909
* 9910 127
s 9911
= 9805 9912
imp 9913 89
all 9914
imp 9915 89
* 9912 5
= 9805 9917
imp 9918 89
all 9919
imp 9920 89
imp 9916 9921
= 9834 17
imp 9923 89
all 9924
imp 9925 89
= 9834 69
imp 9927 89
all 9928
imp 9929 89
imp 9926 9930
all 9931
spec 893 9549 1765
spec 9932 9552 9933
spec 9922 9820 9934
* 6 309
s 9936
* 9937 1
= 9938 9912
imp 9939 89
all 9940
imp 9941 89
imp 2606 9942
spec 9943 5 1765
mp 1069 9944 1765
mp 9908 9935 9945
mp 9804 9904 9946
intro 9947
intro 9948
gen 9949
gen 9950
mp 9635 9799 9951
intro 9952
mp 9638 9644 9953
intro 9954
mp 9605 1765 9955
intro 9956
gen 9957
mp 9560 9583 9958
intro 9959
dne 9960
intro 9961
intro 9962
intro 9963
gen 9964
gen 9965
gen 9966
gen 9967
mp 1108 9547 9968
intro 9969
mp 662 1765 1765
intro 9971
intro 9972
mp 670 1765 9973
intro 9974
dne 9975
mp 662 1765 9976
mp 668 1765 1765
intro 9978
intro 9979
mp 670 1765 9980
intro 9981
dne 9982
+ 395 17
= 9984 9588
imp 9985 89
all 9986
imp 9987 89
= 9766 17
imp 9989 89
all 9990
+ 309 112
+ 8995 127
= 9992 9993
imp 9994 89
all 9995
imp 9996 89
* 8 8959
+ 9998 112
= 9984 9999
spec 9995 8 1765
* 18 8990
+ 10002 127
= 5756 10003
* 5 8959
+ 10005 112
= 1 309
refl 395
law 10008
subst 10007 395 10006 1765 10009
* 17 8990
+ 10011 127
+ 10012 1
= 10013 10003
* 8990 5
= 1 10015
refl 9766
law 10017
subst 10016 9766 17 1765 10018
subst 2724 17 9766 10019 6239
+ 10012 10015
= 10021 1
* 127 252
* 1 10023
* 5 10023
+ 253 112
+ 10025 10026
+ 5 10027
+ 4074 10028
+ 10024 10029
+ 1 10030
= 1 10003
= 10003 1
+ 10025 253
+ 5 10034
+ 4074 10035
+ 10024 10036
+ 1 10037
+ 10038 112
* 252 395
* 5 10040
* 17 10040
+ 10042 6230
+ 17 10043
+ 691 10044
+ 10041 10045
+ 5 10046
+ 10047 127
= 10048 1
+ 10037 112
+ 1 10050
+ 10046 127
+ 5 10052
= 10053 8
= 10052 1
+ 10036 112
+ 10024 10056
+ 10045 127
+ 10041 10058
+ 10041 1
= 10059 10060
= 10058 1
+ 10035 112
+ 4074 10063
+ 10044 127
+ 691 10065
= 10066 4050
= 10065 1
+ 10034 112
+ 5 10069
+ 10043 127
+ 17 10071
= 10072 25
+ 10043 1
+ 6230 1
+ 10042 10075
= 10074 10076
* 395 309
* 112 10078
+ 10079 5
+ 10080 1
+ 10079 8
= 10081 10082
all 10083
spec 23 10025 1765
spec 10084 253 10085
spec 10077 112 10086
refl 10070
law 10088
subst 10073 10069 10027 10087 10089
+ 10044 1
+ 17 10074
= 10091 10092
+ 112 8
= 159 10094
all 10095
spec 23 5 1765
spec 10096 10034 10097
spec 10093 112 10098
subst 10068 10070 10028 10090 10099
refl 10064
law 10101
subst 10067 10063 10028 10100 10102
+ 10045 1
+ 691 10091
= 10104 10105
+ 4055 5
+ 10107 1
+ 4055 8
= 10108 10109
all 10110
spec 23 4074 1765
spec 10111 10035 10112
spec 10106 112 10113
subst 10062 10064 10029 10103 10114
refl 10057
law 10116
subst 10061 10056 10029 10115 10117
+ 10046 1
+ 10041 10104
= 10119 10120
* 17 10078
+ 10122 5
+ 10123 1
+ 10122 8
= 10124 10125
all 10126
spec 23 10024 1765
spec 10127 10036 10128
spec 10121 112 10129
subst 10055 10057 10030 10118 10130
refl 10051
law 10132
subst 10054 10050 10030 10131 10133
+ 10047 1
+ 5 10119
= 10135 10136
spec 23 1 1765
spec 22 10037 10138
spec 10137 112 10139
subst 10049 10051 10031 10134 10140
= 10003 2679
= 10002 1
+ 10023 252
+ 51 10144
* 13 10145
+ 5 17
+ 10040 395
+ 51 10148
* 10147 10149
= 10150 1
+ 10024 4074
+ 1 10152
+ 10153 10035
+ 10041 691
+ 5 10155
+ 10156 10044
= 10157 1
+ 10152 10035
+ 1 10159
+ 10155 10044
+ 5 10161
= 10162 8
+ 10155 1
+ 10041 4050
= 10164 10165
spec 10127 4074 10128
spec 10166 10035 10167
refl 10160
law 10169
subst 10163 10159 10037 10168 10170
+ 10156 1
+ 5 10164
= 10172 10173
spec 22 10152 10138
spec 10174 10035 10175
subst 10158 10160 10038 10171 10176
* 1 10145
* 5 10145
+ 10178 10179
* 5 10149
* 17 10149
+ 10181 10182
= 10183 1
+ 10153 10179
+ 10156 10182
= 10186 10172
= 10182 1
* 5 10144
+ 3345 10189
* 17 10148
+ 3355 10191
= 10192 1
+ 5 10189
+ 17 10191
= 10195 25
+ 10040 1
* 17 10197
+ 10042 70
= 10198 10199
* 112 8
+ 148 882
= 10201 10202
all 10203
spec 74 5 1765
spec 10204 10023 10205
spec 10200 252 10206
refl 10194
law 10208
subst 10196 10189 10034 10207 10209
+ 1 10191
= 10192 10211
refl 10190
law 10213
subst 10212 3345 5 5447 10214
subst 10193 10194 10035 10210 10215
* 17 304
+ 3355 70
= 10217 10218
spec 10204 51 10205
spec 10219 10144 10220
subst 10188 10190 10035 10216 10221
refl 10185
law 10223
subst 10187 10179 10035 10222 10224
+ 1 10182
= 10183 10226
= 10181 1
* 1 10144
+ 52 10229
* 5 10148
+ 3345 10231
= 10232 1
+ 1 10229
+ 5 10231
= 10235 8
* 5 10197
+ 10041 59
= 10237 10238
spec 74 1 1765
spec 73 10023 10240
spec 10239 252 10241
refl 10234
law 10243
subst 10236 10229 10152 10242 10244
+ 1 10231
= 10232 10246
refl 10230
law 10248
subst 10247 52 1 3403 10249
subst 10233 10234 10153 10245 10250
* 5 304
+ 3345 59
= 10252 10253
spec 73 51 10240
spec 10254 10144 10255
subst 10228 10230 10153 10251 10256
refl 10180
law 10258
subst 10227 10178 10153 10257 10259
subst 10184 10185 10154 10225 10260
* 10147 1
+ 59 70
= 10262 10263
spec 80 1 1765
spec 79 5 10265
spec 10264 10145 10266
subst 10151 10180 10154 10261 10267
subst 10151 10154 10038 10177 10268
* 13 8959
* 10147 8990
= 10271 10262
= 8990 1
+ 10144 51
+ 10148 51
= 10275 1
+ 51 252
+ 10023 10277
+ 10040 304
+ 51 10197
= 10279 10280
+ 10078 8
+ 10078 1
+ 5 10283
= 10282 10284
all 10285
spec 34 10023 1765
spec 10286 51 10287
spec 10281 252 10288
+ 10023 1700
+ 10040 1830
= 10291 10197
+ 1 395
= 1945 10293
spec 15 252 1765
spec 10294 51 10295
refl 10290
law 10297
subst 10292 1700 10277 10296 10298
+ 10148 1
+ 10040 1945
= 10300 10301
+ 10078 5
+ 10303 1
= 10304 10282
all 10305
spec 23 10023 1765
spec 10306 252 10307
spec 10302 51 10308
subst 10276 10290 10278 10299 10309
subst 10276 10278 10145 10289 10310
s 10144
= 1 10275
+ 10144 0
s 10314
+ 10148 0
s 10316
= 10317 193
add0 10144
law 10319
refl 10315
law 10321
subst 10318 10314 10144 10320 10322
addS 10144 0
law 10324
subst 10276 10315 10312 10323 10325
refl 10274
law 10327
subst 10313 10274 10312 10326 10328
= 8990 193
= 8989 1
* 5783 252
* 10277 395
= 10333 1
+ 252 10023
spec 10294 10023 10295
+ 9678 10023
* 51 395
+ 10338 10040
+ 1 10040
= 10339 10340
spec 56 252 1765
refl 10337
law 10343
subst 10341 9678 252 10342 10344
* 10277 1
+ 55 4890
= 10346 10347
+ 51 5
* 10349 1
+ 55 59
= 10350 10351
all 10352
spec 80 51 1765
spec 10353 127 10354
spec 10348 252 10355
subst 10334 10337 10335 10345 10356
subst 10334 10335 10144 10336 10357
= 8989 5532
= 531 1
= 1 1700
= 1700 1
= 5372 193
add0 127
law 10364
refl 2690
law 10366
subst 10363 2689 127 10365 10367
addS 127 0
law 10369
subst 10362 2690 420 10368 10370
refl 2512
law 10372
subst 10361 2512 420 10371 10373
subst 10360 2512 5783 5798 10374
refl 8958
law 10376
subst 10359 420 5783 10375 10377
subst 10331 10332 10144 10358 10378
refl 8959
law 10380
subst 10330 8958 10144 10379 10381
subst 10273 10312 10274 10329 10382
subst 10273 10274 10145 10311 10383
refl 10270
law 10385
subst 10272 8959 10145 10384 10386
= 10002 8995
spec 9529 1 9530
refl 9998
law 10390
subst 10388 8 13 10389 10391
subst 10143 10270 10146 10387 10392
subst 10143 10146 10038 10269 10393
refl 9999
law 10395
subst 10142 9998 10038 10394 10396
subst 10033 10039 10031 10141 10397
subst 10032 9999 10031 10398 10396
+ 10028 10153
+ 6230 127
+ 10042 10401
+ 17 10402
+ 10403 10156
= 10404 1
+ 4074 10027
+ 10024 10406
+ 1 10407
+ 5 10408
+ 691 10402
+ 10041 10410
+ 5 10411
+ 17 10412
= 10413 1
+ 5 10407
+ 1 10415
+ 17 10411
+ 5 10417
= 10418 8
= 10417 1
+ 5 10406
+ 10024 10421
+ 17 10410
+ 10041 10423
= 10424 10060
+ 17 4050
+ 691 25
= 10426 10427
+ 5 113
= 10094 10429
all 10430
spec 34 5 1765
spec 10431 4074 10432
spec 10428 10027 10433
refl 10422
law 10435
subst 10425 10421 10029 10434 10436
+ 17 10060
+ 10041 25
= 10438 10439
spec 10431 10024 10432
spec 10440 10406 10441
subst 10420 10422 10030 10437 10442
refl 10416
law 10444
subst 10419 10415 10030 10443 10445
spec 10431 1 10432
spec 32 10407 10447
subst 10414 10416 10031 10446 10448
+ 10027 10153
+ 5 10450
+ 10402 10156
+ 17 10452
= 10453 25
= 10452 1
+ 4074 10026
+ 10024 10456
+ 1 10457
+ 10025 10458
+ 691 10401
+ 10041 10460
+ 5 10461
+ 10042 10462
= 10463 1
+ 10025 10457
+ 1 10465
+ 10042 10461
+ 5 10467
= 10468 8
= 10467 1
+ 10025 10456
+ 10024 10471
+ 10042 10460
+ 10041 10473
= 10474 10060
+ 10042 4050
+ 10042 1
+ 691 10477
= 10476 10478
+ 10079 1
+ 5 10480
= 10082 10481
all 10482
spec 34 10025 1765
spec 10483 4074 10484
spec 10479 10026 10485
refl 10472
law 10487
subst 10475 10471 10406 10486 10488
+ 10042 10060
+ 10041 10477
= 10490 10491
spec 10483 10024 10484
spec 10492 10456 10493
subst 10470 10472 10407 10489 10494
refl 10466
law 10496
subst 10469 10465 10407 10495 10497
+ 10042 8
+ 5 10477
= 10499 10500
spec 10483 1 10484
spec 10501 10457 10502
subst 10464 10466 10408 10498 10503
+ 10026 10153
+ 10025 10505
+ 10401 10156
+ 10042 10507
= 10508 10477
= 10507 1
+ 4074 112
+ 10024 10511
+ 1 10512
+ 253 10513
+ 691 127
+ 10041 10515
+ 5 10516
+ 6230 10517
= 10518 1
+ 253 10512
+ 1 10520
+ 6230 10516
+ 5 10522
= 10523 8
= 10522 1
+ 253 10511
+ 10024 10526
+ 6230 10515
+ 10041 10528
= 10529 10060
+ 6230 4050
+ 691 10075
= 10531 10532
+ 2964 8
+ 2964 1
+ 5 10535
= 10534 10536
all 10537
spec 34 253 1765
spec 10538 4074 10539
spec 10533 112 10540
refl 10527
law 10542
subst 10530 10526 10456 10541 10543
+ 6230 10060
+ 10041 10075
= 10545 10546
spec 10538 10024 10539
spec 10547 10511 10548
subst 10525 10527 10457 10544 10549
refl 10521
law 10551
subst 10524 10520 10457 10550 10552
+ 6230 8
+ 5 10075
= 10554 10555
spec 10538 1 10539
spec 10556 10512 10557
subst 10519 10521 10458 10553 10558
+ 112 10153
+ 253 10560
+ 127 10156
+ 6230 10562
= 10563 10075
= 10562 1
+ 112 10152
+ 1 10566
+ 127 10155
+ 5 10568
= 10569 8
= 10568 1
+ 112 4074
+ 10024 10572
+ 127 691
+ 10041 10574
= 10575 10060
spec 2680 4074 2681
refl 10573
law 10578
subst 10576 10572 10511 10577 10579
+ 127 10060
+ 10041 128
= 10581 10582
+ 252 8
+ 5 1501
= 10584 10585
all 10586
spec 34 112 1765
spec 10587 10024 10588
spec 10583 4074 10589
subst 10571 10573 10512 10580 10590
refl 10567
law 10592
subst 10570 10566 10512 10591 10593
spec 10587 1 10588
spec 5790 10152 10595
subst 10565 10567 10513 10594 10596
refl 10561
law 10598
subst 10564 10560 10513 10597 10599
+ 10401 1
+ 6230 128
= 10601 10602
+ 2964 5
+ 10604 1
= 10605 10534
all 10606
spec 23 253 1765
spec 10607 112 10608
spec 10603 10153 10609
subst 10510 10561 10514 10600 10610
subst 10510 10514 10458 10559 10611
refl 10506
law 10613
subst 10509 10505 10458 10612 10614
+ 10402 1
+ 10042 10601
= 10616 10617
spec 10084 10026 10085
spec 10618 10153 10619
subst 10455 10506 10459 10615 10620
subst 10455 10459 10408 10504 10621
refl 10451
law 10623
subst 10454 10450 10408 10622 10624
+ 10403 1
+ 17 10616
= 10626 10627
spec 10096 10027 10097
spec 10628 10153 10629
subst 10405 10451 10409 10625 10630
subst 10405 10409 10031 10449 10631
+ 10028 9766
+ 10403 10015
= 10634 10626
= 10015 1
* 10145 1
* 10149 5
= 10638 1
* 10144 1
+ 55 10640
* 10148 5
+ 218 10642
= 10643 1
+ 1 10640
+ 5 10642
= 10646 8
= 10642 1
* 10023 1
+ 10649 4890
* 10040 5
* 395 5
+ 10651 10652
= 10653 1
+ 10024 4890
+ 10041 10652
= 10656 10060
* 395 1
= 10658 5532
spec 66 252 1765
spec 10659 1 10660
refl 10655
law 10662
subst 10657 4890 4074 10661 10663
+ 1 10652
= 10653 10665
= 10651 1
* 127 4074
* 252 691
= 10669 1
* 2991 252
* 253 1
* 5 4890
= 10672 10673
spec 85 127 5659
spec 10674 252 10675
* 4885 252
* 5673 395
= 10678 5532
= 4890 4074
spec 66 127 1765
spec 10680 1 10681
refl 10677
law 10683
subst 10679 4885 2991 10682 10684
= 1 10678
* 10652 1
* 395 59
= 10687 10688
all 10689
spec 86 127 1765
spec 10690 1 10691
spec 5676 252 10692
subst 10686 10677 10668 10693 10684
subst 10670 10677 10671 10685 10694
subst 10670 10671 10024 10676 10695
* 127 4890
* 252 10652
= 10698 4890
refl 10697
law 10700
subst 10699 4890 4074 10661 10701
* 10040 1
* 252 10658
= 10703 10704
spec 10690 252 10691
spec 10705 1 10706
subst 10667 10697 10668 10702 10707
subst 10667 10668 10024 10696 10708
refl 10650
law 10710
subst 10666 10649 10024 10709 10711
subst 10654 10655 10152 10664 10712
* 10148 1
+ 10703 10658
= 10714 10715
* 10303 1
* 10078 1
+ 10718 59
= 10717 10719
all 10720
spec 80 10023 1765
spec 10721 252 10722
spec 10716 1 10723
subst 10648 10650 10152 10713 10724
refl 10645
law 10726
subst 10647 10640 10152 10725 10727
+ 1 10642
= 10643 10729
spec 56 1 1765
refl 10641
law 10732
subst 10730 55 1 10731 10733
subst 10644 10645 10153 10728 10734
* 10149 1
+ 55 10714
= 10736 10737
spec 10353 10144 10354
spec 10738 1 10739
subst 10639 10641 10153 10735 10740
= 10015 64
subst 10742 8959 10145 10384 10018
subst 10636 10637 10153 10741 10743
refl 10633
law 10745
subst 10635 9766 10153 10744 10746
+ 1 10015
= 10021 10748
= 10012 1
= 10012 2679
= 10011 1
= 10011 70
refl 10005
law 10754
subst 10753 8959 10145 10384 10755
subst 10752 10179 10035 10222 10756
refl 10006
law 10758
subst 10751 10005 10035 10757 10759
subst 10750 10063 10028 10100 10760
+ 10006 9766
refl 10762
law 10763
subst 10749 10006 10028 10761 10764
subst 10022 10633 10400 10747 10765
subst 10022 10400 10031 10632 10766
subst 10022 10031 9999 10399 10767
subst 10014 9766 17 10020 10768
subst 10004 10006 395 10010 10769
mp 10000 10001 10770
intro 10771
mp 9997 1765 10772
intro 10773
gen 10774
mp 9991 1765 10775
intro 10776
dne 10777
mp 9988 1765 10778
intro 10779
gen 10780
mp 667 9983 10781
intro 10782
dne 10783
mp 1041 9977 10784
intro 10785
intro 10786
intro 10787
gen 10788
gen 10789
gen 10790
gen 10791
gen 10792
mp 1051 9970 10793
intro 10794
+ 5368 17
* 422 10796
+ 112 10797
= 10798 1
* 1 355
* 17 112
* 1 10801
* 112 112
* 17 10803
* 1 10804
+ 17 10801
+ 5 10806
+ 10805 10807
+ 10802 10808
+ 10800 10809
+ 64 10810
* 5 10796
+ 10812 112
* 10813 420
+ 10814 17
= 1 10815
= 10815 1
+ 10805 10806
+ 10802 10818
+ 10800 10819
+ 64 10820
+ 10821 5
* 5 3275
* 112 127
* 5 10824
* 127 127
* 112 10826
* 5 10827
+ 112 10824
+ 10828 10829
+ 10825 10830
+ 10823 10831
+ 1307 10832
+ 10833 17
= 10834 1
+ 10820 5
+ 64 10836
+ 10832 17
+ 1307 10838
+ 1307 1
= 10839 10840
= 10838 1
+ 10819 5
+ 10800 10843
+ 10831 17
+ 10823 10845
+ 10823 1
= 10846 10847
= 10845 1
+ 10818 5
+ 10802 10850
+ 10830 17
+ 10825 10852
+ 10825 1
= 10853 10854
= 10852 1
+ 10806 5
+ 10805 10857
+ 10829 17
+ 10828 10859
+ 10828 1
= 10860 10861
= 10859 1
+ 5 10801
+ 17 10864
+ 112 25
+ 17 113
= 10866 10867
spec 5791 5 5792
spec 10868 10801 10869
+ 10801 5
+ 17 10871
+ 10824 17
+ 112 10873
= 10874 113
+ 10824 1
+ 1 10824
= 10876 10877
spec 15 10801 1765
spec 10878 5 10879
refl 10872
law 10881
subst 10875 10871 10864 10880 10882
+ 10829 1
+ 112 10876
= 10884 10885
spec 5808 10801 5809
spec 10886 5 10887
subst 10863 10872 10865 10883 10888
subst 10863 10865 10807 10870 10889
refl 10858
law 10891
subst 10862 10857 10807 10890 10892
+ 10830 1
+ 10828 10884
= 10894 10895
* 252 252
* 127 10897
* 17 10898
+ 10899 5
+ 10900 1
+ 10899 8
= 10901 10902
all 10903
spec 23 10805 1765
spec 10904 10806 10905
spec 10896 5 10906
subst 10856 10858 10808 10893 10907
refl 10851
law 10909
subst 10855 10850 10808 10908 10910
+ 10831 1
+ 10825 10894
= 10912 10913
* 17 10023
+ 10915 5
+ 10916 1
+ 10915 8
= 10917 10918
all 10919
spec 23 10802 1765
spec 10920 10818 10921
spec 10914 5 10922
subst 10849 10851 10809 10911 10923
refl 10844
law 10925
subst 10848 10843 10809 10924 10926
+ 10832 1
+ 10823 10912
= 10928 10929
* 17 1219
+ 10931 5
+ 10932 1
+ 10931 8
= 10933 10934
all 10935
spec 23 10800 1765
spec 10936 10819 10937
spec 10930 5 10938
subst 10842 10844 10810 10927 10939
refl 10837
law 10941
subst 10841 10836 10810 10940 10942
+ 10833 1
+ 1307 10928
= 10944 10945
+ 10871 1
+ 10801 8
= 10947 10948
all 10949
spec 23 64 1765
spec 10950 10820 10951
spec 10946 5 10952
subst 10835 10837 10811 10943 10953
= 10815 42
= 10814 1
+ 10802 17
+ 64 10957
* 10958 2677
+ 10825 112
+ 1307 10960
* 10961 5783
= 10962 1
+ 64 10800
+ 10964 10819
+ 1307 10823
+ 10966 1
+ 1307 10847
= 10967 10968
spec 10950 10800 10951
spec 10969 10819 10970
* 64 2677
* 10957 2677
+ 10972 10973
* 1307 5783
* 10960 5783
+ 10975 10976
= 10977 1
+ 10964 10973
+ 10966 10976
= 10980 10967
= 10976 1
+ 10802 10805
+ 10983 10806
+ 10825 10828
+ 10985 1
+ 10825 10861
= 10986 10987
spec 10920 10805 10921
spec 10988 10806 10989
* 10802 2677
* 17 2677
+ 10991 10992
* 10825 5783
* 112 5783
+ 10994 10995
= 10996 1
+ 10983 10992
+ 10985 10995
= 10999 10986
= 10995 1
+ 3355 10801
* 112 51
+ 11003 10824
= 11004 10877
spec 53 17 1765
refl 11002
law 11007
subst 11005 3355 17 11006 11008
* 112 304
+ 11003 882
= 11010 11011
* 127 8
+ 4960 4885
= 11013 11014
all 11015
spec 74 17 1765
spec 11016 51 11017
spec 11012 112 11018
subst 11001 11002 10806 11009 11019
refl 10998
law 11021
subst 11000 10992 10806 11020 11022
+ 1 10995
= 10996 11024
= 10994 1
* 10802 51
* 10802 112
+ 11027 11028
* 10825 51
* 10825 127
+ 11030 11031
= 11032 1
+ 10802 11028
+ 10825 11031
= 11035 10854
= 11031 1
* 10801 112
* 1 11038
* 10824 127
* 5 11040
= 11041 59
* 10824 1
* 112 4885
= 11043 11044
all 5672
spec 86 17 1765
spec 11046 112 11047
spec 11045 112 11048
refl 11039
law 11050
subst 11042 11038 10804 11049 11051
* 10825 1
* 5 11043
= 11053 11054
spec 85 10801 5659
spec 11055 112 11056
subst 11037 11039 10805 11052 11057
refl 11034
law 11059
subst 11036 11028 10805 11058 11060
+ 1 11031
= 11032 11062
spec 53 10802 1765
refl 11029
law 11065
subst 11063 11027 10802 11064 11066
subst 11033 11034 10983 11061 11067
* 10825 304
+ 11030 11053
= 11069 11070
* 10915 8
* 10915 5
* 10915 1
+ 11073 11074
= 11072 11075
all 11076
spec 74 10802 1765
spec 11077 51 11078
spec 11071 112 11079
subst 11026 11029 10983 11068 11080
refl 10993
law 11082
subst 11025 10991 10983 11081 11083
subst 10997 10998 10984 11023 11084
* 10960 1
+ 11053 882
= 11086 11087
* 10916 1
+ 11074 59
= 11089 11090
all 11091
spec 80 10802 1765
spec 11092 17 11093
spec 11088 2677 11094
subst 10982 10993 10984 11085 11095
subst 10982 10984 10819 10990 11096
refl 10979
law 11098
subst 10981 10973 10819 11097 11099
+ 1 10976
= 10977 11101
= 10975 1
* 64 51
* 64 112
+ 11104 11105
* 1307 51
* 1307 127
+ 11107 11108
= 11109 1
+ 64 11105
+ 1307 11108
= 11112 10840
* 1307 1
* 5 70
= 11114 11115
spec 85 5 5659
spec 11116 112 11117
refl 11111
law 11119
subst 11113 11105 10800 11118 11120
+ 1 11108
= 11109 11122
spec 53 64 1765
refl 11106
law 11125
subst 11123 11104 64 11124 11126
subst 11110 11111 10964 11121 11127
* 1307 304
+ 11107 11114
= 11129 11130
* 10801 8
* 10801 5
* 10801 1
+ 11133 11134
= 11132 11135
all 11136
spec 74 64 1765
spec 11137 51 11138
spec 11131 112 11139
subst 11103 11106 10964 11128 11140
refl 10974
law 11142
subst 11102 10972 10964 11141 11143
subst 10978 10979 10965 11100 11144
* 10961 1
+ 11114 11086
= 11146 11147
* 10871 1
+ 11134 59
= 11149 11150
all 11151
spec 80 64 1765
spec 11152 10957 11153
spec 11148 2677 11154
subst 10963 10974 10965 11145 11155
subst 10963 10965 10821 10971 11156
* 10958 329
* 10961 420
= 11159 11146
refl 11158
law 11161
subst 11160 329 2677 2701 11162
* 1 420
= 10814 11164
= 10813 1
+ 64 10802
+ 11167 17
+ 1307 10825
+ 11169 1
+ 1307 10854
= 11170 11171
spec 10950 10802 10951
spec 11172 17 11173
= 10813 5756
= 10812 1
* 1 10864
* 5 25
+ 1307 59
= 11178 11179
spec 73 5 10240
spec 11180 10801 11181
= 10812 59
= 10796 1
= 10796 42
spec 5663 17 5664
refl 1020
law 11187
subst 11185 934 10801 11186 11188
subst 11184 10871 10864 10880 11189
refl 1023
law 11191
subst 11183 1020 10864 11190 11192
subst 11176 11177 11167 11182 11193
refl 1024
law 11195
subst 11175 1023 11167 11194 11196
subst 11166 11168 10958 11174 11197
refl 1025
law 11199
subst 11165 1024 10958 11198 11200
subst 10956 11158 10959 11163 11201
subst 10956 10959 10821 11157 11202
refl 1026
law 11204
subst 10955 1025 10821 11203 11205
subst 10817 10822 10811 10954 11206
subst 10816 1026 10811 11207 11205
+ 10805 10864
+ 10802 11209
+ 10800 11210
+ 64 11211
+ 17 11212
+ 17 10824
+ 10828 11214
+ 10825 11215
+ 10823 11216
+ 1307 11217
+ 112 11218
= 11219 1
+ 17 11211
+ 64 11221
+ 112 11217
+ 1307 11223
= 11224 10840
= 11223 1
+ 17 11210
+ 10800 11227
+ 112 11216
+ 10823 11229
= 11230 10847
= 11229 1
+ 17 11209
+ 10802 11233
+ 112 11215
+ 10825 11235
= 11236 10854
= 11235 1
+ 10805 10865
+ 112 11214
+ 10828 11240
= 11241 10861
refl 11239
law 11243
subst 11242 10865 10807 10870 11244
+ 112 10861
+ 10828 113
= 11246 11247
spec 5791 10805 5792
spec 11248 10864 11249
subst 11238 11239 10808 11245 11250
refl 11234
law 11252
subst 11237 11233 10808 11251 11253
+ 112 10854
+ 10825 113
= 11255 11256
spec 5791 10802 5792
spec 11257 11209 11258
subst 11232 11234 10809 11254 11259
refl 11228
law 11261
subst 11231 11227 10809 11260 11262
+ 112 10847
+ 10823 113
= 11264 11265
spec 5791 10800 5792
spec 11266 11210 11267
subst 11226 11228 10810 11263 11268
refl 11222
law 11270
subst 11225 11221 10810 11269 11271
+ 112 10840
+ 1307 113
= 11273 11274
spec 5791 64 5792
spec 11275 11211 11276
subst 11220 11222 10811 11272 11277
= 10798 113
= 10797 1
+ 1 798
+ 51 11281
* 11282 10864
+ 5 452
+ 51 11284
* 11285 11214
= 11286 1
+ 10800 10983
+ 64 11288
+ 10864 11289
+ 10823 10985
+ 1307 11291
+ 11214 11292
= 11293 1
+ 10805 10801
+ 10802 11295
+ 10800 11296
+ 64 11297
+ 5 11298
+ 10828 10824
+ 10825 11300
+ 10823 11301
+ 1307 11302
+ 17 11303
= 11304 1
+ 5 11297
+ 64 11306
+ 17 11302
+ 1307 11308
= 11309 10840
= 11308 1
+ 5 11296
+ 10800 11312
+ 17 11301
+ 10823 11314
= 11315 10847
= 11314 1
+ 5 11295
+ 10802 11318
+ 17 11300
+ 10825 11320
= 11321 10854
+ 17 10861
+ 10828 25
= 11323 11324
spec 10431 10805 10432
spec 11325 10801 11326
refl 11319
law 11328
subst 11322 11318 11209 11327 11329
+ 17 10854
+ 10825 25
= 11331 11332
spec 10431 10802 10432
spec 11333 11295 11334
subst 11317 11319 11210 11330 11335
refl 11313
law 11337
subst 11316 11312 11210 11336 11338
+ 17 10847
+ 10823 25
= 11340 11341
spec 10431 10800 10432
spec 11342 11296 11343
subst 11311 11313 11211 11339 11344
refl 11307
law 11346
subst 11310 11306 11211 11345 11347
+ 17 10840
+ 1307 25
= 11349 11350
spec 10431 64 10432
spec 11351 11297 11352
subst 11305 11307 11212 11348 11353
+ 10801 11289
+ 5 11355
+ 10824 11292
+ 17 11357
= 11358 25
= 11357 1
+ 10801 11288
+ 64 11361
+ 10824 11291
+ 1307 11363
= 11364 10840
= 11363 1
+ 10801 10983
+ 10800 11367
+ 10824 10985
+ 10823 11369
= 11370 10847
= 11369 1
+ 10801 10805
+ 10802 11373
+ 10824 10828
+ 10825 11375
= 11376 10854
spec 10878 10805 10879
refl 11374
law 11379
subst 11377 11373 11295 11378 11380
+ 10824 10854
+ 10825 10876
= 11382 11383
+ 10023 8
+ 10023 1
+ 5 11386
= 11385 11387
all 11388
spec 34 10801 1765
spec 11389 10802 11390
spec 11384 10805 11391
subst 11372 11374 11296 11381 11392
refl 11368
law 11394
subst 11371 11367 11296 11393 11395
+ 10824 10847
+ 10823 10876
= 11397 11398
spec 11389 10800 11390
spec 11399 10983 11400
subst 11366 11368 11297 11396 11401
refl 11362
law 11403
subst 11365 11361 11297 11402 11404
+ 10824 10840
+ 1307 10876
= 11406 11407
spec 11389 64 11390
spec 11408 11288 11409
subst 11360 11362 11298 11405 11410
refl 11356
law 11412
subst 11359 11355 11298 11411 11413
+ 11214 1
+ 17 10876
= 11415 11416
spec 10096 10801 10097
spec 11417 11289 11418
subst 11294 11356 11299 11414 11419
subst 11294 11299 11212 11354 11420
* 51 10864
* 11281 10864
+ 11422 11423
* 51 11214
* 11284 11214
+ 11425 11426
= 11427 1
+ 10864 11423
+ 11214 11426
= 11430 11415
= 11426 1
+ 10800 10805
+ 11167 11433
+ 10823 10828
+ 11169 11435
= 11436 1
+ 10802 11433
+ 64 11438
+ 10825 11435
+ 1307 11440
= 11441 10840
+ 10825 10847
+ 10823 10854
= 11443 11444
+ 10915 1
+ 5 11446
= 10918 11447
all 11448
spec 34 10802 1765
spec 11449 10800 11450
spec 11445 10805 11451
refl 11439
law 11453
subst 11442 11438 11288 11452 11454
spec 11172 11433 11173
subst 11437 11439 11289 11455 11456
* 798 10864
+ 11177 11458
* 5 11214
* 452 11214
+ 11460 11461
= 11462 1
+ 11167 11458
+ 11169 11461
= 11465 11170
= 11461 1
* 798 5
* 798 10801
+ 11468 11469
* 452 17
* 452 10824
+ 11471 11472
= 11473 1
+ 10800 11469
+ 10823 11472
= 11476 10847
= 11472 1
* 112 10801
* 1 11479
* 127 10824
* 5 11481
= 11482 59
= 11481 1
* 934 112
* 5368 127
= 11486 2991
refl 11485
law 11488
subst 11487 934 10801 11186 11489
= 1 11486
* 5368 1
* 127 882
= 11492 11493
spec 5677 17 5678
spec 11494 112 11495
subst 11491 11485 11479 11496 11489
subst 11484 11485 11038 11490 11497
subst 11484 11038 10804 11049 11498
refl 11480
law 11500
subst 11483 11479 10804 11499 11501
spec 5658 10801 5660
subst 11478 11480 10805 11502 11503
refl 11475
law 11505
subst 11477 11469 10805 11504 11506
+ 1 11472
= 11473 11508
= 11471 1
* 1 148
* 5 146
= 11512 59
spec 5663 5 5664
refl 11511
law 11515
subst 11513 148 355 11514 11516
spec 5658 5 5660
subst 11510 11511 10800 11517 11518
refl 11470
law 11520
subst 11509 11468 10800 11519 11521
subst 11474 11475 11433 11507 11522
* 452 25
+ 11471 5656
= 11524 11525
* 6913 8
* 6913 5
* 6913 1
+ 11528 11529
= 11527 11530
all 11531
spec 74 798 1765
spec 11532 5 11533
spec 11526 10801 11534
subst 11467 11470 11433 11523 11535
refl 11464
law 11537
subst 11466 11458 11433 11536 11538
+ 1 11461
= 11462 11540
refl 11459
law 11542
subst 11541 11177 11167 11182 11543
subst 11463 11464 11434 11539 11544
* 11284 1
+ 59 5656
= 11546 11547
spec 79 798 10265
spec 11548 10864 11549
subst 11432 11459 11434 11545 11550
subst 11432 11434 11289 11457 11551
refl 11429
law 11553
subst 11431 11423 11289 11552 11554
+ 1 11426
= 11427 11556
= 11425 1
* 51 10801
+ 218 11559
* 51 10824
+ 7463 11561
= 11562 1
+ 5 11559
+ 17 11561
= 11565 25
spec 56 10801 1765
refl 11564
law 11568
subst 11566 11559 10801 11567 11569
+ 1 11561
= 11562 11571
spec 56 5 1765
refl 11560
law 11574
subst 11572 218 5 11573 11575
subst 11563 11564 10864 11570 11576
* 51 25
+ 7463 55
= 11578 11579
* 51 8
+ 218 55
= 11581 11582
all 11583
spec 74 51 1765
spec 11584 5 11585
spec 11580 10801 11586
subst 11558 11560 10864 11577 11587
refl 11424
law 11589
subst 11557 11422 10864 11588 11590
subst 11428 11429 11290 11555 11591
* 11285 1
+ 55 11546
= 11593 11594
spec 10353 11281 10354
spec 11595 10864 11596
subst 11287 11424 11290 11592 11597
subst 11287 11290 11212 11421 11598
* 11282 1020
* 11285 10796
= 11601 11593
refl 11600
law 11603
subst 11602 1020 10864 11190 11604
* 1 10796
= 10797 11606
= 422 1
+ 11281 51
+ 11284 51
= 11610 1
+ 51 798
+ 1 11612
+ 5 304
+ 51 8
= 11614 11615
spec 34 1 1765
spec 33 51 11617
spec 11616 798 11618
+ 798 51
+ 1 11620
+ 452 51
+ 5 11622
= 11623 8
+ 1 452
= 6908 11625
spec 15 798 1765
spec 11626 51 11627
refl 11621
law 11629
subst 11624 11620 11612 11628 11630
+ 11284 1
+ 5 6908
= 11632 11633
spec 22 798 10138
spec 11634 51 11635
subst 11611 11621 11613 11631 11636
subst 11611 11613 11282 11619 11637
s 11281
= 1 11610
+ 11281 0
s 11641
+ 11284 0
s 11643
= 11644 193
add0 11281
law 11646
refl 11642
law 11648
subst 11645 11641 11281 11647 11649
addS 11281 0
law 11651
subst 11611 11642 11639 11650 11652
refl 11609
law 11654
subst 11640 11609 11639 11653 11655
= 422 193
= 421 1
* 2677 1
* 5783 5
= 11660 1
+ 55 882
+ 218 4960
= 11663 1
+ 1 882
+ 5 4960
= 11666 8
refl 11665
law 11668
subst 11667 882 798 5665 11669
+ 1 4960
= 11663 11671
refl 11662
law 11673
subst 11672 55 1 10731 11674
subst 11664 11665 11281 11670 11675
* 5783 1
+ 55 4885
= 11677 11678
spec 10353 112 10354
spec 11679 1 11680
subst 11661 11662 11281 11676 11681
= 421 64
refl 616
law 11684
subst 11683 329 2677 2701 11685
subst 11658 11659 11281 11682 11686
refl 1019
law 11688
subst 11657 616 11281 11687 11689
subst 11608 11639 11609 11656 11690
subst 11608 11609 11282 11638 11691
refl 1021
law 11693
subst 11607 1019 11282 11692 11694
subst 11280 11600 11283 11605 11695
subst 11280 11283 11212 11599 11696
refl 1022
law 11698
subst 11279 1021 11212 11697 11699
subst 10799 11213 10811 11278 11700
subst 10799 10811 1026 11208 11701
gen 11702
gen 11703
gen 11704
gen 11705
mp 1031 10795 11706
intro 11707
imp 1000 9556
all 11709
imp 11710 89
all 11711
imp 11712 89
imp 204 11713
all 11714
spec 11714 1 1765
mp 92 11716 3395
intro 11717
imp 628 9556
all 11719
imp 11720 89
all 11721
imp 11722 89
imp 292 11723
imp 11714 11724
all 11725
= 7 0
imp 11727 89
all 11728
imp 11729 89
imp 11730 1009
all 11731
imp 11732 89
all 11733
imp 11734 89
imp 97 11735
ind 11714
* 6 112
s 11738
* 11739 1
* 238 0
s 11741
= 11740 11742
imp 11743 89
all 11744
imp 11745 89
imp 11730 11746
all 11747
spec 11733 0 1765
spec 181 1 1765
imp 97 186
imp 236 11751
imp 108 1862
imp 1630 11753
all 11754
spec 125 193 1765
spec 11755 0 11756
spec 11752 1 11757
mp 11730 11758 1765
mp 97 11759 4582
mp 180 11750 11760
intro 11761
dne 11762
intro 11763
gen 11764
mp 11748 11749 11765
intro 11766
intro 11767
mp 11736 11737 11768
spec 9492 5 9493
mp 102 11770 9495
mp 292 11771 1765
mp 204 1765 11772
= 7 420
imp 11774 89
all 11775
imp 11776 89
* 8990 17
s 11778
= 9566 11779
imp 11780 89
all 11781
imp 11782 89
imp 11777 11783
all 11784
imp 11785 89
all 11786
imp 11787 89
* 961 5
= 11789 9767
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
all 11794
* 1071 5
= 11796 9779
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
all 11801
imp 11802 89
imp 3261 11803
imp 1886 11804
imp 8988 11805
imp 1487 11806
imp 2105 9034
imp 308 11808
all 11809
* 1148 5
s 9805
= 11811 11812
imp 11813 89
all 11814
imp 11815 89
imp 11816 89
all 11817
imp 11818 89
imp 292 11819
imp 3943 11820
imp 11810 11821
imp 2154 11822
all 11823
= 59 400
imp 11825 89
all 11826
imp 11827 89
imp 562 11828
imp 308 11829
all 11830
* 1180 5
* 8273 1
s 11833
= 11832 11834
imp 11835 89
all 11836
imp 11837 89
imp 11838 89
all 11839
imp 11840 89
imp 292 11841
imp 956 11842
imp 11831 11843
imp 3554 11844
all 11845
all 11846
spec 977 112 1765
spec 11847 17 11848
spec 11824 17 11849
spec 11807 5 11850
mp 945 11851 1765
mp 952 11852 1765
spec 92 17 1765
mp 3382 11853 11854
mp 1201 11855 1765
= 7 531
imp 11857 89
all 11858
imp 11859 89
* 9910 17
s 11861
= 9938 11862
imp 11863 89
all 11864
imp 11865 89
imp 11860 11866
all 11867
imp 11868 89
all 11869
imp 11870 89
= 7 748
imp 11872 89
all 11873
imp 11874 89
* 9242 1
* 9273 17
s 11877
= 11876 11878
imp 11879 89
all 11880
imp 11881 89
imp 11875 11882
all 11883
imp 11884 89
all 11885
imp 11886 89
* 127 11862
+ 11888 17
* 9910 11889
s 11890
= 9938 11891
imp 11892 89
all 11893
imp 11894 89
imp 11860 11895
all 11896
* 17 9767
+ 11898 1
spec 11885 11899 1765
* 1180 1
= 11901 5
imp 11902 89
all 11903
imp 11904 89
s 10015
* 9620 11906
* 112 11906
+ 11908 5
* 8990 11909
s 11910
= 1 11891
* 9910 1
s 11913
* 127 11914
+ 11915 1
* 9910 11916
s 11917
* 9912 11914
= 11918 11919
* 9273 1
s 11921
* 5 11922
+ 11923 1
* 9273 11924
s 11925
* 9273 5
s 11927
* 11928 11922
= 11926 11929
all 11930
spec 988 8990 1765
spec 11931 112 11932
spec 11920 5 11933
refl 11911
law 11935
subst 11912 11911 11907 11934 11936
imp 2479 89
* 9912 11862
= 9938 11939
imp 11940 89
all 11941
imp 11942 89
* 9273 252
s 11944
= 11901 11945
imp 11946 89
all 11947
imp 11948 89
* 11945 5
= 11901 11950
imp 11951 89
all 11952
imp 11953 89
imp 11949 11954
= 9862 17
imp 11956 89
all 11957
imp 11958 89
= 9862 69
imp 11960 89
all 11961
imp 11962 89
imp 11959 11963
all 11964
* 193 395
s 11966
spec 893 11967 1765
spec 11965 9620 11968
spec 11955 11906 11969
= 11876 11945
imp 11971 89
all 11972
imp 11973 89
imp 2606 11974
spec 11975 1 1765
spec 210 1 1765
spec 209 127 11977
spec 896 1 1765
spec 895 127 11979
mp 11860 11980 1765
mp 1556 11978 11981
mp 11938 11982 1765
mp 3784 11976 11983
mp 9942 11970 11984
mp 11943 1765 11985
intro 11986
* 9273 112
s 11988
* 11945 11989
= 11876 11990
imp 11991 89
all 11992
imp 11993 89
subst 3792 1 127 1765 3850
* 748 400
s 11996
* 11997 1
= 11998 5
imp 11999 89
all 12000
imp 12001 89
* 11906 9620
= 1 11939
* 9912 1
* 1 9912
= 12005 12006
spec 66 9620 1765
spec 12007 11906 12008
refl 11907
law 12010
subst 12004 11907 12003 12009 12011
* 8243 1
= 12013 11862
imp 12014 89
all 12015
imp 12016 89
= 11998 11989
imp 12018 89
all 12019
imp 12020 89
* 11989 5
= 11998 12022
imp 12023 89
all 12024
imp 12025 89
imp 12021 12026
* 1896 511
s 12028
* 12029 1
= 12030 17
imp 12031 89
all 12032
imp 12033 89
= 12030 69
imp 12035 89
all 12036
imp 12037 89
imp 12034 12038
all 12039
spec 893 8214 1765
spec 12040 11906 12041
spec 12027 9620 12042
* 8214 17
= 12044 11906
spec 12015 17 1765
mp 12045 12046 1765
intro 12047
mp 12017 12043 12048
subst 12002 12003 11907 12012 12049
subst 11994 127 1 11995 12050
mp 11943 1765 12051
intro 12052
mp 11938 11987 12053
intro 12054
dne 12055
subst 11905 11907 11911 11937 12056
intro 12057
gen 12058
mp 11897 11900 12059
intro 12060
mp 11887 1765 12061
intro 12062
gen 12063
mp 11792 1765 12064
intro 12065
dne 12066
mp 11871 1765 12067
intro 12068
gen 12069
mp 11795 11856 12070
intro 12071
dne 12072
mp 11788 1765 12073
intro 12074
gen 12075
mp 11712 11773 12076
intro 12077
dne 12078
intro 12079
intro 12080
gen 12081
mp 11726 11769 12082
mp 11715 11718 12083
intro 12084
intro 12085
gen 12086
gen 12087
mp 1018 11708 12088
intro 12089
s 148
* 17 12091
+ 12092 5
* 112 12093
s 12094
= 12095 1
* 17 17
* 5 12097
* 1 12098
+ 3294 1307
+ 12099 12100
+ 51 12101
s 934
* 12103 12091
= 1 12104
= 12104 1
+ 51 1307
+ 51 3294
* 12107 12108
+ 51 10801
+ 51 355
* 12110 12111
= 12112 1
+ 12099 1307
+ 12108 12114
* 5 10804
+ 12116 10801
+ 12111 12117
= 12118 1
+ 3294 12114
+ 51 12120
+ 355 12117
+ 51 12122
= 12123 304
+ 12116 1
+ 355 12125
+ 12116 3270
= 12126 12127
+ 3275 8
+ 5 3280
= 12129 12130
all 12131
spec 34 3294 1765
spec 12132 12099 12133
spec 12128 1307 12134
refl 12121
law 12136
subst 12124 12120 12101 12135 12137
+ 12111 1
+ 51 3270
= 12139 12140
+ 10349 1
= 12142 11615
all 12143
spec 23 51 1765
spec 12144 3294 12145
spec 12141 12114 12146
subst 12119 12121 12102 12138 12147
* 51 12108
* 1307 12108
+ 12149 12150
* 51 12111
* 10801 12111
+ 12152 12153
= 12154 1
+ 12108 12150
+ 12111 12153
= 12157 12139
= 12153 1
+ 1307 12099
+ 10801 1
+ 1 10801
= 12161 12162
spec 15 1307 1765
spec 12163 12099 12164
* 1307 3294
+ 11107 12166
* 10801 51
* 10801 355
+ 12168 12169
= 12170 1
+ 1307 12166
+ 10801 12169
= 12173 12161
= 12169 1
* 1 12097
* 5 12176
* 5 10803
* 17 12178
= 12179 1
* 64 12097
spec 11116 12097 11117
* 59 12097
* 69 10803
* 1 10803
= 12184 12185
= 70 3294
spec 66 5 1765
spec 12187 1 12188
refl 12183
law 12190
subst 12186 59 64 12189 12191
= 1 12184
* 148 1
* 112 59
= 12194 12195
all 12196
spec 86 5 1765
spec 12197 1 12198
spec 84 12097 12199
subst 12193 12183 12177 12200 12191
subst 12180 12183 12181 12192 12201
subst 12180 12181 12099 12182 12202
* 17 3294
* 5 12204
* 112 355
* 17 12206
= 12207 70
= 12206 1
* 3294 17
* 355 1
* 5 882
= 12211 12212
spec 85 17 5659
spec 12213 17 12214
* 70 17
* 148 112
= 12217 798
= 882 798
spec 66 17 1765
spec 12219 1 12220
refl 12216
law 12222
subst 12218 70 3294 12221 12223
= 1 12217
spec 11046 1 11047
spec 12196 17 12226
subst 12225 12216 12204 12227 12223
subst 12209 12216 12210 12224 12228
subst 12209 12210 12176 12215 12229
refl 12205
law 12231
subst 12208 12204 12176 12230 12232
* 17 882
= 11134 12234
spec 12197 17 12198
spec 12235 3294 12236
subst 12175 12205 12177 12233 12237
subst 12175 12177 12099 12203 12238
refl 12172
law 12240
subst 12174 12166 12099 12239 12241
+ 1 12169
= 12170 12243
spec 53 1307 1765
refl 12167
law 12246
subst 12244 11107 1307 12245 12247
subst 12171 12172 12160 12242 12248
* 10801 304
+ 12168 11134
= 12250 12251
* 10824 8
* 10824 5
+ 12254 11043
= 12253 12255
all 12256
spec 74 1307 1765
spec 12257 51 12258
spec 12252 3294 12259
subst 12159 12167 12160 12249 12260
subst 12159 12160 12114 12165 12261
refl 12156
law 12263
subst 12158 12150 12114 12262 12264
+ 1 12153
= 12154 12266
= 12152 1
* 51 51
* 51 3294
+ 12269 12270
* 51 355
+ 12269 12272
= 12273 1
+ 51 12270
+ 51 12272
= 12276 304
spec 56 3294 1765
refl 12275
law 12279
subst 12277 12270 3294 12278 12280
+ 1 12272
= 12273 12282
spec 56 51 1765
refl 12271
law 12285
subst 12283 12269 51 12284 12286
subst 12274 12275 12108 12281 12287
* 51 304
+ 12269 55
= 12289 12290
spec 11584 51 11585
spec 12291 3294 12292
subst 12268 12271 12108 12288 12293
refl 12151
law 12295
subst 12267 12149 12108 12294 12296
subst 12155 12156 12115 12265 12297
* 12110 1
+ 55 11134
= 12299 12300
spec 10353 1307 10354
spec 12301 12108 12302
subst 12113 12151 12115 12298 12303
subst 12113 12115 12102 12148 12304
* 12107 979
* 12110 12091
= 12307 12299
= 12091 1
+ 3294 51
+ 1 355
= 3270 12311
spec 15 3294 1765
spec 12312 51 12313
s 3294
+ 355 51
= 1 12316
= 12316 1
+ 3294 0
s 12319
+ 355 0
s 12321
= 12322 193
add0 3294
law 12324
refl 12320
law 12326
subst 12323 12319 3294 12325 12327
addS 3294 0
law 12329
subst 12318 12320 12315 12328 12330
refl 12310
law 12332
subst 12317 12310 12315 12331 12333
= 12091 193
refl 979
law 12336
subst 12335 70 3294 12221 12337
subst 12309 12315 12310 12334 12338
subst 12309 12310 12108 12314 12339
refl 12306
law 12341
subst 12308 979 12108 12340 12342
* 1 12091
= 12104 12344
= 12103 1
+ 1307 51
spec 12163 51 12164
s 1307
+ 10801 51
= 1 12350
= 12350 1
+ 1307 0
s 12353
+ 10801 0
s 12355
= 12356 193
add0 1307
law 12358
refl 12354
law 12360
subst 12357 12353 1307 12359 12361
addS 1307 0
law 12363
subst 12352 12354 12349 12362 12364
refl 12347
law 12366
subst 12351 12347 12349 12365 12367
= 12103 193
spec 12219 5 12220
refl 984
law 12371
subst 12369 69 1307 12370 12372
subst 12346 12349 12347 12368 12373
subst 12346 12347 12107 12348 12374
refl 985
law 12376
subst 12345 984 12107 12375 12377
subst 12106 12306 12109 12343 12378
subst 12106 12109 12102 12305 12379
subst 12105 985 12102 12380 12377
+ 12101 51
+ 355 10801
+ 12116 12383
+ 12384 51
= 12385 1
+ 51 12100
+ 12099 12387
+ 12116 304
+ 51 12125
= 12389 12390
* 17 10827
+ 12392 8
+ 12392 1
+ 5 12394
= 12393 12395
all 12396
spec 34 12099 1765
spec 12397 51 12398
spec 12391 12100 12399
+ 12100 51
+ 12099 12401
+ 12383 51
+ 12116 12403
= 12404 12125
= 12403 1
+ 3294 12107
+ 355 304
= 12408 12140
spec 12132 51 12133
spec 12409 1307 12410
+ 3294 12347
+ 355 12350
= 12413 3270
refl 12412
law 12415
subst 12414 12347 12107 12348 12416
+ 12383 1
+ 355 12161
= 12418 12419
+ 3275 5
+ 12421 1
= 12422 12129
all 12423
spec 23 3294 1765
spec 12424 1307 12425
spec 12420 51 12426
subst 12406 12412 12407 12417 12427
subst 12406 12407 12387 12411 12428
refl 12402
law 12430
subst 12405 12401 12387 12429 12431
+ 12384 1
+ 12116 12418
= 12433 12434
+ 12392 5
+ 12436 1
= 12437 12393
all 12438
spec 23 12099 1765
spec 12439 12100 12440
spec 12435 51 12441
subst 12386 12402 12388 12432 12442
subst 12386 12388 12102 12400 12443
s 12101
= 1 12385
+ 12101 0
s 12447
+ 12384 0
s 12449
= 12450 193
add0 12101
law 12452
refl 12448
law 12454
subst 12451 12447 12101 12453 12455
addS 12101 0
law 12457
subst 12386 12448 12445 12456 12458
refl 12382
law 12460
subst 12446 12382 12445 12459 12461
= 12095 193
= 12094 1
* 1 1307
+ 12465 5
+ 1 12466
* 17 12467
* 5 10801
+ 12469 17
+ 5 12470
* 112 12471
= 12472 1
* 17 12466
+ 70 12474
* 112 12470
+ 148 12476
= 12477 1
+ 3294 12474
+ 355 12476
= 12480 3270
= 12476 1
* 17 12465
+ 12483 69
* 112 12469
+ 12485 934
= 12486 1
+ 12099 69
+ 12116 934
= 12489 12125
refl 12488
law 12491
subst 12490 69 1307 12370 12492
+ 1 934
= 12486 12494
= 12485 1
* 17 1307
* 1 12497
* 5 11479
= 12499 59
= 11479 1
* 1307 17
spec 12235 17 12236
* 69 17
= 11485 798
refl 12504
law 12506
subst 12505 69 1307 12370 12507
= 1 11485
* 934 1
* 112 70
= 12510 12511
spec 11046 5 11047
spec 12512 17 12513
subst 12509 12504 12497 12514 12507
subst 12501 12504 12502 12508 12515
subst 12501 12502 12098 12503 12516
refl 12498
law 12518
subst 12500 12497 12098 12517 12519
* 3294 1307
spec 12213 1307 12214
* 70 1307
* 148 10801
= 12524 10802
refl 12523
law 12526
subst 12525 70 3294 12221 12527
= 1 12524
spec 12196 1307 12226
subst 12529 12523 12483 12530 12527
subst 12496 12523 12521 12528 12531
subst 12496 12521 12498 12522 12532
subst 12496 12498 12099 12520 12533
refl 12484
law 12535
subst 12495 12483 12099 12534 12536
subst 12487 12488 12114 12493 12537
+ 12469 1
* 112 12539
+ 12485 882
= 12540 12541
spec 11016 12465 11017
spec 12542 5 12543
subst 12482 12484 12114 12538 12544
refl 12479
law 12546
subst 12481 12474 12114 12545 12547
+ 1 12476
= 12477 12549
refl 12475
law 12551
subst 12550 70 3294 12221 12552
subst 12478 12479 12120 12548 12553
spec 11016 1 11017
spec 10203 12466 12555
subst 12473 12475 12120 12554 12556
subst 12473 12120 12101 12135 12557
= 12094 882
= 12093 1
+ 12466 1
+ 12470 5
= 12562 1
+ 12465 13
+ 12469 8
+ 5 12539
= 12565 12566
* 17 10824
+ 12568 8
+ 12568 1
+ 5 12570
= 12569 12571
all 12572
spec 34 12465 1765
spec 12573 1 12574
spec 12567 5 12575
+ 12465 8
+ 12469 18
= 12578 12539
refl 12577
law 12580
subst 12579 8 13 10389 12581
+ 12470 1
+ 12469 25
= 12583 12584
+ 12568 5
+ 12586 1
= 12587 12569
all 12588
spec 23 12465 1765
spec 12589 5 12590
spec 12585 1 12591
subst 12563 12577 12564 12582 12592
subst 12563 12564 12467 12576 12593
= 12093 13
= 12092 1
* 5 12108
* 17 12111
= 12598 1
+ 5 12465
spec 9529 12465 9530
* 5 3294
+ 3345 12602
* 17 355
+ 3355 12604
= 12605 1
+ 5 12602
+ 17 12604
= 12608 25
= 12604 1
* 64 17
spec 11116 17 11117
* 59 17
* 69 112
= 12614 798
refl 12613
law 12616
subst 12615 59 64 12189 12617
= 1 12614
spec 84 17 12199
subst 12619 12613 12602 12620 12617
subst 12610 12613 12611 12618 12621
subst 12610 12611 12465 12612 12622
refl 12607
law 12624
subst 12609 12602 12465 12623 12625
+ 1 12604
= 12605 12627
refl 12603
law 12629
subst 12628 3345 5 5447 12630
subst 12606 12607 12600 12626 12631
spec 10219 3294 10220
subst 12599 12603 12600 12632 12633
subst 12599 12600 12466 12601 12634
= 12092 70
refl 980
law 12637
subst 12636 979 12108 12340 12638
subst 12596 12597 12466 12635 12639
refl 981
law 12641
subst 12595 980 12466 12640 12642
subst 12560 12561 12467 12594 12643
refl 982
law 12645
subst 12559 981 12467 12644 12646
subst 12464 12468 12101 12558 12647
refl 983
law 12649
subst 12463 982 12101 12648 12650
subst 12096 12445 12382 12462 12651
subst 12096 12382 12102 12444 12652
subst 12096 12102 985 12381 12653
gen 12654
gen 12655
gen 12656
mp 989 12090 12657
intro 12658
* 7564 5
* 8214 1
s 12661
= 12660 12662
imp 12663 89
all 12664
imp 12665 89
imp 12666 89
all 12667
imp 12668 89
= 58 252
imp 12670 89
all 12671
spec 8987 193 1765
spec 483 1 1765
mp 483 12673 12674
imp 1117 186
imp 8847 12676
spec 11755 17 11756
spec 12677 112 12678
+ 193 5
= 12680 17
spec 998 5 1765
+ 6 17
= 12683 1
+ 51 13
+ 168 5
= 1 12686
= 12686 1
+ 5728 5
= 12689 1
+ 51 18
= 12691 304
refl 11615
law 12693
subst 12692 8 13 10389 12694
+ 5728 1
+ 51 25
= 12696 12697
spec 12144 5 12145
spec 12698 1 12699
subst 12690 11615 12685 12695 12700
= 12686 13
= 168 1
+ 5 51
spec 9529 51 9530
= 1 5755
= 5755 1
+ 5 0
s 12708
= 5762 193
add0 5
law 12711
refl 12709
law 12713
subst 12710 12708 5 12712 12714
addS 5 0
law 12716
subst 12707 12709 6 12715 12717
refl 12704
law 12719
subst 12706 12704 6 12718 12720
subst 12703 12704 10349 12705 12721
refl 7
law 12723
subst 12702 6 10349 12722 12724
subst 12688 12142 12685 12701 12725
subst 12687 7 12685 12726 12724
+ 304 5
spec 12144 1 12145
spec 12143 5 12729
= 12683 42
= 6 1
+ 1 51
spec 15 1 1765
spec 14 51 12734
= 1 12704
= 12704 1
+ 1 0
s 12738
= 12709 193
add0 1
law 12741
refl 12739
law 12743
subst 12740 12738 1 12742 12744
addS 1 0
law 12746
subst 12737 12739 193 12745 12747
refl 12733
law 12749
subst 12736 12733 193 12748 12750
subst 12732 12733 304 12735 12751
refl 12680
law 12753
subst 12731 193 304 12752 12754
subst 12684 12728 12685 12730 12755
subst 12684 12685 7 12727 12756
subst 12684 7 17 1765 12757
mp 12681 12682 12758
intro 12759
mp 1000 12679 12760
mp 3935 12761 1765
mp 3261 12675 12762
* 9128 5
s 12013
= 12764 12765
imp 12766 89
all 12767
imp 12768 89
imp 12769 89
all 12770
imp 12771 89
* 7564 1
* 7563 7563
* 7563 12774
s 12775
= 12773 12776
imp 12777 89
all 12778
= 304 7563
imp 12780 89
all 12781
imp 12782 89
spec 932 957 1765
= 304 421
imp 12785 89
all 12786
imp 12787 89
imp 308 12788
imp 9714 12789
spec 816 168 1765
spec 12790 252 12791
mp 6773 12792 9745
mp 2154 12793 1765
mp 12783 12784 12794
* 531 400
s 12796
* 12797 5
s 11998
= 12798 12799
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
all 12804
imp 12805 89
* 420 17
* 420 9127
* 12807 12808
+ 12809 5
* 9128 12810
= 12811 12765
imp 12812 89
all 12813
imp 12814 89
* 329 7563
* 2999 12816
+ 12817 1
spec 12804 12818 1765
* 7564 12818
* 8214 12817
s 12821
= 12820 12822
spec 12813 12817 1765
= 12811 1
* 7564 12817
+ 12826 12773
* 9128 12809
+ 12828 12764
= 12829 1
+ 12826 12776
* 9127 9127
* 9127 12832
s 12833
+ 12828 12834
= 12835 1
* 1070 12817
s 12837
+ 12826 12838
* 8127 12809
s 12840
+ 12828 12841
= 12842 1
+ 7564 1070
* 12844 12817
s 12845
+ 9128 8127
* 12847 12809
s 12848
* 1 12809
s 12850
= 12849 12851
= 1 8243
= 8243 1
+ 329 168
* 12855 395
s 12856
+ 420 329
* 12858 309
s 12859
= 12860 1
+ 7563 1070
s 12862
= 1 12847
+ 9128 1
+ 9127 1
s 12866
= 12865 12867
spec 11 7563 1765
spec 12868 1070 12869
refl 12844
law 12871
subst 12864 12844 12863 12870 12872
= 12860 193
* 12858 1
+ 600 616
= 12875 12876
+ 531 5
* 12878 1
* 531 1
+ 12880 59
= 12879 12881
all 12882
spec 80 329 1765
spec 12883 168 12884
spec 12877 395 12885
refl 12857
law 12887
subst 12874 12856 12862 12886 12888
subst 12861 12863 12844 12873 12889
s 5552
= 8243 12891
+ 329 17
s 12893
= 1 12858
addS 329 17
law 12896
refl 12855
law 12898
subst 12895 12855 12894 12897 12899
= 531 193
+ 420 112
= 1 12902
refl 12893
law 12904
subst 12903 12893 127 1765 12905
refl 420
law 12907
subst 12901 127 12893 12906 12908
subst 10360 12894 12855 12900 12909
refl 8214
law 12911
subst 12892 420 12855 12910 12912
subst 12854 12857 12844 12890 12913
subst 12853 8214 12844 12914 12912
refl 12846
law 12916
subst 12852 12844 8214 12915 12917
+ 12826 12837
s 12919
+ 12828 12840
s 12921
= 12922 193
= 1 12848
* 12847 1
* 9128 1
* 8127 1
+ 12926 12927
= 12925 12928
+ 12797 5
* 12930 1
* 12797 1
+ 12932 59
= 12931 12933
all 12934
spec 80 7564 1765
spec 12935 1070 12936
spec 12929 12817 12937
refl 12845
law 12939
subst 12924 12845 12919 12938 12940
refl 12920
law 12942
subst 12923 12919 12845 12941 12943
addS 12826 12837
law 12945
subst 12843 12920 12846 12944 12946
subst 12843 12846 12822 12918 12947
+ 12828 193
= 12835 12949
= 1 12840
= 12840 1
* 168 2999
* 395 12816
* 12953 12954
* 309 12808
* 1 12956
= 12957 12833
* 329 12807
= 1 12959
= 12959 1
* 168 5
* 329 12962
* 329 17
* 420 12964
= 12965 600
refl 12963
law 12967
subst 12966 12962 395 1765 12968
+ 12469 355
+ 1307 12970
+ 5 12971
= 1 12965
= 12965 1
+ 5 1307
* 2677 12975
* 5783 10806
= 12977 1
+ 12975 12970
+ 10806 1
+ 17 12161
= 12980 12981
spec 10096 1307 10097
spec 12982 12970 12983
* 51 12975
* 112 12975
+ 12985 12986
* 51 10806
* 127 10806
+ 12988 12989
= 12990 1
+ 12975 12986
+ 10806 12989
= 12993 12980
= 12989 1
+ 355 12469
+ 1 3275
= 3280 12997
spec 15 355 1765
spec 12998 12469 12999
* 112 1307
+ 148 13001
* 127 10801
+ 146 13003
= 13004 1
+ 355 13001
+ 3275 13003
= 13007 3280
= 13003 1
* 5 934
* 17 5368
= 13011 70
refl 13010
law 13013
subst 13012 934 10801 11186 13014
* 355 17
* 3275 1
* 17 4885
= 13017 13018
spec 12197 112 12198
spec 13019 17 13020
* 148 17
* 146 112
= 13023 798
refl 13022
law 13025
subst 13024 148 355 11514 13026
= 1 13023
* 146 1
* 127 70
= 13029 13030
spec 5677 5 5678
spec 13031 17 13032
subst 13028 13022 13001 13033 13026
subst 13009 13022 13016 13027 13034
subst 13009 13016 13010 13021 13035
subst 13009 13010 12469 13015 13036
refl 13006
law 13038
subst 13008 13001 12469 13037 13039
+ 1 13003
= 13004 13041
refl 13002
law 13043
subst 13042 148 355 11514 13044
subst 13005 13006 12996 13040 13045
* 127 25
+ 146 4885
= 13047 13048
* 252 8
+ 5673 4890
= 13050 13051
all 13052
spec 74 112 1765
spec 13053 5 13054
spec 13049 1307 13055
subst 12995 13002 12996 13046 13056
subst 12995 12996 12970 13000 13057
refl 12992
law 13059
subst 12994 12986 12970 13058 13060
+ 1 12989
= 12990 13062
= 12988 1
* 51 1307
+ 218 13065
+ 7463 11559
= 13067 1
+ 5 13065
+ 17 11559
= 13070 25
spec 56 1307 1765
refl 13069
law 13073
subst 13071 13065 1307 13072 13074
+ 1 11559
= 13067 13076
refl 13066
law 13078
subst 13077 218 5 11573 13079
subst 13068 13069 12975 13075 13080
spec 11580 1307 11586
subst 13064 13066 12975 13081 13082
refl 12987
law 13084
subst 13063 12985 12975 13083 13085
subst 12991 12992 12979 13061 13086
spec 11679 12975 11680
subst 12978 12987 12979 13087 13088
subst 12978 12979 12972 12984 13089
* 2677 12962
* 5783 12964
= 13092 11677
= 12964 1
* 5728 5
* 2677 17
= 13096 1
+ 218 69
+ 7463 934
= 13099 1
+ 5 69
+ 17 934
= 13102 25
refl 13101
law 13104
subst 13103 69 1307 12370 13105
= 13099 12494
refl 13098
law 13108
subst 13107 218 5 11573 13109
subst 13100 13101 12975 13106 13110
= 11659 11662
spec 10353 17 10354
spec 13112 5 13113
subst 13097 13098 12975 13111 13114
= 12964 3294
refl 12962
law 13117
subst 13116 168 5728 5773 13118
subst 13094 13095 12975 13115 13119
refl 13091
law 13121
subst 13093 12962 12975 13120 13122
* 1 12964
= 12965 13124
subst 13125 329 2677 2701 12968
subst 12974 13091 12976 13123 13126
subst 12974 12976 12972 13090 13127
subst 12973 12963 12972 13128 12968
+ 5 355
* 5728 13130
+ 17 3275
* 2677 13132
= 13133 1
+ 1307 12469
+ 13130 13135
+ 10801 12568
+ 13132 13137
= 13138 1
+ 355 13135
+ 5 13140
+ 3275 13137
+ 17 13142
= 13143 25
= 13142 1
+ 1307 12996
+ 3275 12568
+ 10801 13147
= 13148 12161
refl 13146
law 13150
subst 13149 12996 12970 13000 13151
+ 3275 12161
+ 10801 3280
= 13153 13154
+ 1219 8
+ 5 3309
= 13156 13157
all 13158
spec 34 355 1765
spec 13159 1307 13160
spec 13155 12469 13161
subst 13145 13146 12971 13152 13162
refl 13141
law 13164
subst 13144 13140 12971 13163 13165
+ 13132 1
+ 17 3280
= 13167 13168
spec 10096 355 10097
spec 13169 13135 13170
subst 13139 13141 12972 13166 13171
* 51 13130
* 17 13130
+ 13173 13174
* 51 13132
* 112 13132
+ 13176 13177
= 13178 1
+ 13130 13174
+ 13132 13177
= 13181 13167
= 13177 1
+ 69 12604
* 112 3275
+ 934 13185
= 13186 1
+ 1307 12604
+ 10801 13185
= 13189 12161
= 13185 1
* 1307 112
spec 12235 112 12236
* 934 127
= 13194 2991
refl 12614
law 13196
subst 13195 69 1307 12370 13197
= 1 13194
spec 12512 112 12513
subst 13199 12614 12604 13200 13197
subst 13191 12614 13192 13198 13201
subst 13191 13192 12469 13193 13202
refl 13188
law 13204
subst 13190 12604 12469 13203 13205
+ 1 13185
= 13186 13207
refl 13184
law 13209
subst 13208 69 1307 12370 13210
subst 13187 13188 13135 13206 13211
* 112 25
+ 934 882
= 13213 13214
spec 11016 5 11017
spec 13215 355 13216
subst 13183 13184 13135 13212 13217
refl 13180
law 13219
subst 13182 13174 13135 13218 13220
+ 1 13177
= 13178 13222
= 13176 1
+ 218 12272
* 51 3275
+ 7463 13226
= 13227 1
+ 5 12272
+ 17 13226
= 13230 25
spec 56 355 1765
refl 13229
law 13233
subst 13231 12272 355 13232 13234
+ 1 13226
= 13227 13236
refl 13225
law 13238
subst 13237 218 5 11573 13239
subst 13228 13229 13130 13235 13240
spec 11580 355 11586
subst 13224 13225 13130 13241 13242
refl 13175
law 13244
subst 13223 13173 13130 13243 13245
subst 13179 13180 13136 13221 13246
spec 13112 13130 13113
subst 13134 13175 13136 13247 13248
subst 13134 13136 12972 13172 13249
* 5728 2999
* 2677 12807
= 13252 11659
= 12807 1
* 2677 5
* 5783 17
= 13256 1
+ 218 148
+ 7463 146
= 13259 1
+ 5 148
+ 17 146
= 13262 25
refl 13261
law 13264
subst 13263 148 355 11514 13265
+ 1 146
= 13259 13267
refl 13258
law 13269
subst 13268 218 5 11573 13270
subst 13260 13261 13130 13266 13271
spec 11679 5 11680
subst 13257 13258 13130 13272 13273
= 12807 3294
refl 2999
law 13276
subst 13275 329 2677 2701 13277
subst 13254 13255 13130 13274 13278
refl 13251
law 13280
subst 13253 2999 13130 13279 13281
* 1 12807
= 12959 13283
refl 12953
law 13285
subst 13284 168 5728 5773 13286
subst 12961 13251 13131 13282 13287
subst 12961 13131 12972 13250 13288
subst 12961 12972 12963 13129 13289
subst 12961 12963 7563 12969 13290
subst 12960 12953 7563 13291 13286
* 9127 1
= 13293 12833
= 1 12956
= 12956 1
* 395 329
* 13297 7563
* 309 420
* 13299 9127
* 1 9127
= 13300 13301
* 309 1
= 13303 5552
spec 66 395 1765
spec 13304 329 13305
refl 13298
law 13307
subst 13302 13297 7563 13306 13308
= 1 13300
* 13299 1
* 309 600
= 13311 13312
* 400 5
* 13314 1
* 400 59
= 13315 13316
all 13317
spec 86 395 1765
spec 13318 329 13319
spec 13313 7563 13320
subst 13310 13298 12954 13321 13308
subst 13296 13298 12774 13309 13322
refl 12954
law 13324
subst 13295 12954 12774 13323 13325
refl 12775
law 13327
subst 13294 12774 12954 13326 13328
subst 12958 7563 12953 13292 13329
* 12807 1
* 8127 13331
* 12959 13303
= 13332 13333
* 8173 59
* 400 1
* 421 13336
= 13335 13337
all 13338
* 531 17
* 13340 59
* 532 70
= 13341 13342
all 13343
all 13344
spec 940 168 1765
spec 13345 395 13346
spec 13339 2999 13347
spec 13334 12816 13348
subst 12952 12955 12775 13330 13349
refl 12837
law 13351
subst 12951 12837 12775 13350 13352
refl 12831
law 13354
subst 12950 12775 12837 13353 13355
subst 12836 12839 12822 12948 13356
+ 12828 1
= 12829 13358
refl 12827
law 13360
subst 13359 12773 12776 1765 13361
subst 12830 12831 12822 13357 13362
+ 12809 1
* 9128 13364
+ 12828 12926
= 13365 13366
* 12797 8
+ 12798 12932
= 13368 13369
all 13370
spec 74 7564 1765
spec 13371 12817 13372
spec 13367 1 13373
subst 12825 12827 12822 13363 13374
mp 12823 12824 13375
intro 13376
mp 12815 12819 13377
intro 13378
mp 12806 1765 13379
intro 13380
gen 13381
mp 12779 12795 13382
intro 13383
dne 13384
mp 12772 1765 13385
intro 13386
gen 13387
mp 12672 12763 13388
intro 13389
dne 13390
mp 12669 1765 13391
intro 13392
gen 13393
mp 291 1765 13394
intro 13395
dne 13396
intro 13397
intro 13398
intro 13399
intro 13400
gen 13401
gen 13402
gen 13403
gen 13404
mp 978 12659 13405
intro 13406
* 5368 69
= 13408 1
* 112 83
* 112 69
* 127 13411
= 13412 1
* 112 11115
* 146 148
= 1 13415
spec 13031 70 13032
refl 936
law 13418
subst 13416 936 13414 13417 13419
= 13412 4885
= 13411 1
* 17 148
= 1 13423
= 13423 1
= 13423 70
refl 11115
law 13427
subst 13426 70 3294 12221 13428
subst 13425 12602 12465 12623 13429
subst 13424 11115 12465 13430 13428
* 17 64
= 13001 1
* 1 69
= 13010 59
refl 13434
law 13436
subst 13435 69 1307 12370 13437
* 3294 5
spec 12213 5 12214
* 70 5
= 13022 3294
refl 13441
law 13443
subst 13442 70 3294 12221 13444
= 1 13022
spec 12196 5 12226
subst 13446 13441 13432 13447 13444
subst 13433 13441 13439 13445 13448
subst 13433 13439 13434 13440 13449
subst 13433 13434 12465 13438 13450
= 13411 882
refl 83
law 13453
subst 13452 59 64 12189 13454
subst 13422 13432 12465 13451 13455
subst 13422 12465 11115 13431 13456
refl 13410
law 13458
subst 13421 83 11115 13457 13459
subst 13413 13414 936 13420 13460
spec 11494 59 11495
subst 13409 13410 936 13461 13462
gen 13463
gen 13464
gen 13465
gen 13466
mp 941 13407 13467
intro 13468
spec 923 1 1765
mp 308 13470 1765
* 168 1
* 17 12097
s 13473
= 13472 13474
imp 13475 89
all 13476
imp 13477 89
s 59
* 6 13479
= 13480 927
spec 13476 13479 1765
s 64
* 193 13483
* 1 1
* 1 13485
s 13486
= 13484 13487
* 6 5
s 13489
* 6635 13490
= 13491 1
+ 13485 13486
+ 13485 13493
+ 13485 13494
+ 1 13495
+ 1 13496
+ 1 13497
+ 51 13498
+ 51 13499
* 193 193
* 193 13501
s 13502
* 6 6
* 6 13504
s 13505
= 1 13506
= 13506 1
+ 13499 51
+ 925 926
+ 925 13510
+ 925 13511
+ 5 13512
+ 5 13513
+ 5 13514
+ 51 13515
+ 13516 51
= 13517 1
+ 13498 51
+ 51 13519
+ 13515 51
+ 51 13521
= 13522 304
= 13521 1
+ 51 13497
+ 1 13525
spec 11616 13497 11618
+ 13497 51
+ 1 13528
+ 13514 51
+ 5 13530
= 13531 8
= 13530 1
+ 51 13496
+ 1 13534
spec 11616 13496 11618
+ 13496 51
+ 1 13537
+ 13513 51
+ 5 13539
= 13540 8
= 13539 1
+ 51 13495
+ 1 13543
spec 11616 13495 11618
+ 13495 51
+ 1 13546
+ 13512 51
+ 5 13548
= 13549 8
= 13548 1
+ 51 13494
+ 13485 13552
+ 925 304
+ 925 1
+ 51 13555
= 13554 13556
+ 12097 8
+ 12097 1
+ 5 13559
= 13558 13560
all 13561
spec 34 13485 1765
spec 13562 51 13563
spec 13557 13494 13564
+ 13494 51
+ 13485 13566
+ 13511 51
+ 925 13568
= 13569 13555
= 13568 1
+ 51 13493
+ 13485 13572
spec 13557 13493 13564
+ 13493 51
+ 13485 13575
+ 13510 51
+ 925 13577
= 13578 13555
= 13577 1
+ 51 13486
+ 13485 13581
spec 13557 13486 13564
+ 13486 51
+ 13485 13584
+ 926 51
+ 925 13586
= 13587 13555
+ 926 1
+ 1 926
= 13589 13590
spec 15 13486 1765
spec 13591 51 13592
refl 13585
law 13594
subst 13588 13584 13581 13593 13595
+ 13510 1
+ 925 13589
= 13597 13598
+ 12097 5
+ 13600 1
= 13601 13558
all 13602
spec 23 13485 1765
spec 13603 13486 13604
spec 13599 51 13605
subst 13580 13585 13582 13596 13606
subst 13580 13582 13572 13583 13607
refl 13576
law 13609
subst 13579 13575 13572 13608 13610
+ 13511 1
+ 925 13597
= 13612 13613
spec 13603 13493 13604
spec 13614 51 13615
subst 13571 13576 13573 13611 13616
subst 13571 13573 13552 13574 13617
refl 13567
law 13619
subst 13570 13566 13552 13618 13620
+ 13512 1
+ 925 13612
= 13622 13623
spec 13603 13494 13604
spec 13624 51 13625
subst 13551 13567 13553 13621 13626
subst 13551 13553 13543 13565 13627
refl 13547
law 13629
subst 13550 13546 13543 13628 13630
+ 13513 1
+ 5 13622
= 13632 13633
spec 22 13495 10138
spec 13634 51 13635
subst 13542 13547 13544 13631 13636
subst 13542 13544 13534 13545 13637
refl 13538
law 13639
subst 13541 13537 13534 13638 13640
+ 13514 1
+ 5 13632
= 13642 13643
spec 22 13496 10138
spec 13644 51 13645
subst 13533 13538 13535 13641 13646
subst 13533 13535 13525 13536 13647
refl 13529
law 13649
subst 13532 13528 13525 13648 13650
+ 13515 1
+ 5 13642
= 13652 13653
spec 22 13497 10138
spec 13654 51 13655
subst 13524 13529 13526 13651 13656
subst 13524 13526 13499 13527 13657
refl 13520
law 13659
subst 13523 13519 13499 13658 13660
+ 13516 1
+ 51 13652
= 13662 13663
spec 12144 13498 12145
spec 13664 51 13665
subst 13518 13520 13500 13661 13666
s 13499
= 1 13517
+ 13499 0
s 13670
+ 13516 0
s 13672
= 13673 193
add0 13499
law 13675
refl 13671
law 13677
subst 13674 13670 13499 13676 13678
addS 13499 0
law 13680
subst 13518 13671 13668 13679 13681
refl 13509
law 13683
subst 13669 13509 13668 13682 13684
= 13506 193
= 13505 1
+ 1 13485
+ 1 13688
+ 51 13689
* 304 13690
+ 5 925
+ 5 13692
+ 51 13693
* 10349 13694
= 13695 1
+ 1 13494
+ 13690 13697
+ 5 13511
+ 13694 13699
= 13700 1
+ 13689 13697
+ 51 13702
+ 13693 13699
+ 51 13704
= 13705 304
= 13704 1
+ 13688 13697
+ 1 13708
+ 13692 13699
+ 5 13710
= 13711 8
= 13710 1
+ 13485 13697
+ 1 13714
+ 925 13699
+ 5 13716
= 13717 8
+ 925 8
+ 5 13555
= 13719 13720
spec 13562 1 13563
spec 13721 13494 13722
refl 13715
law 13724
subst 13718 13714 13496 13723 13725
+ 13692 1
= 13727 13720
spec 22 13485 10138
spec 13728 13697 13729
subst 13713 13715 13497 13726 13730
refl 13709
law 13732
subst 13712 13708 13497 13731 13733
+ 13693 1
+ 5 13727
= 13735 13736
spec 22 13688 10138
spec 13737 13697 13738
subst 13707 13709 13498 13734 13739
refl 13703
law 13741
subst 13706 13702 13498 13740 13742
+ 13694 1
+ 51 13735
= 13744 13745
spec 12144 13689 12145
spec 13746 13697 13747
subst 13701 13703 13499 13743 13748
* 51 13690
* 1 13690
+ 13750 13751
* 51 13694
* 5 13694
+ 13753 13754
= 13755 1
+ 13690 13751
+ 13694 13754
= 13758 13744
= 13754 1
* 1 13689
+ 52 13761
* 5 13693
+ 3345 13763
= 13764 1
+ 1 13761
+ 5 13763
= 13767 8
= 13763 1
* 1 13688
+ 13485 13770
* 5 13692
+ 925 13772
= 13773 13555
* 5 8
+ 925 59
= 13775 13776
spec 73 1 10240
spec 13777 13485 13778
refl 13771
law 13780
subst 13774 13770 13493 13779 13781
spec 13777 13688 13778
subst 13769 13771 13494 13782 13783
refl 13766
law 13785
subst 13768 13761 13494 13784 13786
+ 1 13763
= 13764 13788
refl 13762
law 13790
subst 13789 52 1 3403 13791
subst 13765 13766 13697 13787 13792
spec 10254 13689 10255
subst 13760 13762 13697 13793 13794
refl 13757
law 13796
subst 13759 13751 13697 13795 13797
+ 1 13754
= 13755 13799
= 13753 1
* 51 13689
+ 12269 13802
* 51 13693
+ 12269 13804
= 13805 1
+ 51 13802
+ 51 13804
= 13808 304
= 13804 1
* 51 13688
+ 55 13811
* 51 13692
+ 218 13813
= 13814 1
+ 1 13811
+ 5 13813
= 13817 8
= 13813 1
* 51 13485
+ 55 13820
* 51 925
+ 218 13822
= 13823 1
+ 1 13820
+ 5 13822
= 13826 8
spec 56 13485 1765
refl 13825
law 13829
subst 13827 13820 13485 13828 13830
+ 1 13822
= 13823 13832
refl 13821
law 13834
subst 13833 55 1 10731 13835
subst 13824 13825 13688 13831 13836
spec 11584 1 11585
spec 11583 13485 13838
subst 13819 13821 13688 13837 13839
refl 13816
law 13841
subst 13818 13811 13688 13840 13842
+ 1 13813
= 13814 13844
refl 13812
law 13846
subst 13845 55 1 10731 13847
subst 13815 13816 13689 13843 13848
spec 11583 13688 13838
subst 13810 13812 13689 13849 13850
refl 13807
law 13852
subst 13809 13802 13689 13851 13853
+ 1 13804
= 13805 13855
refl 13803
law 13857
subst 13856 12269 51 12284 13858
subst 13806 13807 13690 13854 13859
spec 12291 13689 12292
subst 13801 13803 13690 13860 13861
refl 13752
law 13863
subst 13800 13750 13690 13862 13864
subst 13756 13757 13698 13798 13865
spec 10353 1 10354
spec 10352 13690 13867
subst 13696 13752 13698 13866 13868
subst 13696 13698 13499 13749 13869
* 304 13501
* 10349 13504
= 13872 10350
= 13504 1
* 304 304
* 10349 10349
= 13876 1
+ 304 13688
spec 12143 13688 12729
* 1 304
+ 12289 13880
* 51 10349
* 5 10349
+ 13882 13883
= 13884 1
+ 304 13880
+ 10349 13883
= 13887 12142
= 13883 1
+ 52 13485
+ 3345 925
+ 1 925
= 13891 13892
refl 13890
law 13894
subst 13893 52 1 3403 13895
spec 10254 1 10255
subst 13889 13890 13688 13896 13897
refl 13886
law 13899
subst 13888 13880 13688 13898 13900
+ 1 13883
= 13884 13902
= 13882 1
+ 12269 218
= 13905 1
+ 51 55
+ 51 218
= 13908 304
refl 13907
law 13910
subst 13909 55 1 10731 13911
+ 1 218
= 13905 13913
refl 12290
law 13915
subst 13914 12269 51 12284 13916
subst 13906 13907 304 13912 13917
spec 12291 1 12292
subst 13904 12290 304 13918 13919
refl 13881
law 13921
subst 13903 12289 304 13920 13922
subst 13885 13886 13878 13901 13923
spec 10352 304 13867
subst 13877 13881 13878 13924 13925
subst 13877 13878 13690 13879 13926
* 304 193
* 10349 6
= 13929 10350
refl 13928
law 13931
subst 13930 193 304 12752 13932
* 1 6
= 13504 13934
refl 13501
law 13936
subst 13935 193 304 12752 13937
subst 13874 13928 13875 13933 13938
subst 13874 13875 13690 13927 13939
refl 13871
law 13941
subst 13873 13501 13690 13940 13942
* 1 13504
= 13505 13944
refl 13502
law 13946
subst 13945 193 304 12752 13947
subst 13687 13871 13691 13943 13948
subst 13687 13691 13499 13870 13949
refl 13503
law 13951
subst 13686 13502 13499 13950 13952
subst 13508 13668 13509 13685 13953
subst 13508 13509 13500 13667 13954
subst 13507 13503 13500 13955 13952
+ 51 304
+ 51 13688
* 13957 13958
+ 51 10349
+ 51 13692
* 13960 13961
= 13962 1
+ 1 13697
+ 51 13964
+ 13958 13965
+ 5 13699
+ 51 13967
+ 13961 13968
= 13969 1
+ 13688 13965
+ 51 13971
+ 13692 13968
+ 51 13973
= 13974 304
= 13973 1
+ 13485 13965
+ 1 13977
+ 925 13968
+ 5 13979
= 13980 8
= 13979 1
+ 13485 13964
+ 51 13983
+ 925 13967
+ 51 13985
= 13986 304
= 13985 1
spec 13721 13697 13722
subst 13988 13715 13497 13726 13989
refl 13984
law 13991
subst 13987 13983 13497 13990 13992
spec 13557 13964 13564
subst 13982 13984 13525 13993 13994
refl 13978
law 13996
subst 13981 13977 13525 13995 13997
spec 13728 13965 13729
subst 13976 13978 13526 13998 13999
subst 13976 13526 13499 13527 14000
refl 13972
law 14002
subst 13975 13971 13499 14001 14003
+ 13961 1
+ 51 13727
= 14005 14006
spec 12144 13688 12145
spec 14007 13965 14008
subst 13970 13972 13500 14004 14009
* 51 13958
* 304 13958
+ 14011 14012
* 51 13961
* 10349 13961
+ 14014 14015
= 14016 1
+ 13958 14012
+ 13961 14015
= 14019 14005
= 14015 1
+ 1 13493
+ 13958 14022
+ 5 13510
+ 13961 14024
= 14025 1
+ 13688 14022
+ 51 14027
+ 13692 14024
+ 51 14029
= 14030 304
= 14029 1
+ 13485 14022
+ 1 14033
+ 925 14024
+ 5 14035
= 14036 8
spec 13721 13493 13722
refl 14034
law 14039
subst 14037 14033 13697 14038 14040
spec 13728 14022 13729
subst 14032 14034 13964 14041 14042
refl 14028
law 14044
subst 14031 14027 13964 14043 14045
spec 14007 14022 14008
subst 14026 14028 13965 14046 14047
* 1 13958
+ 14011 14049
* 5 13961
+ 14014 14051
= 14052 1
+ 13958 14049
+ 13961 14051
= 14055 14005
= 14051 1
+ 52 13770
+ 3345 13772
= 14059 1
+ 1 13770
+ 5 13772
= 14062 8
refl 14061
law 14064
subst 14063 13770 13493 13779 14065
+ 1 13772
= 14059 14067
refl 14058
law 14069
subst 14068 52 1 3403 14070
subst 14060 14061 14022 14066 14071
spec 10254 13688 10255
subst 14057 14058 14022 14072 14073
refl 14054
law 14075
subst 14056 14049 14022 14074 14076
+ 1 14051
= 14052 14078
= 14014 1
+ 12269 13811
+ 12269 13813
= 14082 1
+ 51 13811
+ 51 13813
= 14085 304
refl 14084
law 14087
subst 14086 13811 13688 13840 14088
= 14082 13844
refl 14081
law 14091
subst 14090 12269 51 12284 14092
subst 14083 14084 13958 14089 14093
spec 12291 13688 12292
subst 14080 14081 13958 14094 14095
refl 14050
law 14097
subst 14079 14011 13958 14096 14098
subst 14053 14054 14023 14077 14099
spec 10352 13958 13867
subst 14021 14050 14023 14100 14101
subst 14021 14023 13965 14048 14102
refl 14018
law 14104
subst 14020 14012 13965 14103 14105
+ 1 14015
= 14016 14107
refl 14013
law 14109
subst 14108 14011 13958 14096 14110
subst 14017 14018 13966 14106 14111
* 13960 1
+ 55 10350
= 14113 14114
spec 10353 304 10354
spec 14115 13958 14116
subst 13963 14013 13966 14112 14117
subst 13963 13966 13500 14010 14118
* 193 1
s 14120
* 13957 14121
* 13960 13490
= 14123 14113
= 13490 1
+ 13688 51
+ 13692 51
= 14127 1
+ 51 13485
+ 1 14129
spec 11616 13485 11618
+ 13485 51
+ 1 14132
+ 925 51
+ 5 14134
= 14135 8
= 13555 13892
spec 15 13485 1765
spec 14137 51 14138
refl 14133
law 14140
subst 14136 14132 14129 14139 14141
spec 13728 51 13729
subst 14128 14133 14130 14142 14143
subst 14128 14130 13958 14131 14144
s 13688
= 1 14127
+ 13688 0
s 14148
+ 13692 0
s 14150
= 14151 193
add0 13688
law 14153
refl 14149
law 14155
subst 14152 14148 13688 14154 14156
addS 13688 0
law 14158
subst 14128 14149 14146 14157 14159
refl 14126
law 14161
subst 14147 14126 14146 14160 14162
= 13490 193
= 13489 1
* 304 1
* 10349 5
= 14167 1
+ 55 13485
+ 218 925
= 14170 13892
refl 14169
law 14172
subst 14171 55 1 10731 14173
spec 10352 1 13867
subst 14168 14169 13688 14174 14175
= 13489 64
refl 14120
law 14178
subst 14177 193 304 12752 14179
subst 14165 14166 13688 14176 14180
refl 14121
law 14182
subst 14164 14120 13688 14181 14183
subst 14125 14146 14126 14163 14184
subst 14125 14126 13958 14145 14185
refl 14122
law 14187
subst 14124 14121 13958 14186 14188
* 1 13490
= 13491 14190
s 193
= 6635 1
+ 304 51
+ 10349 51
= 14195 1
+ 51 12733
+ 51 12704
= 14198 304
refl 14197
law 14200
subst 14199 12733 304 12735 14201
spec 12143 51 12729
subst 14196 14197 13957 14202 14203
s 304
= 1 14195
+ 304 0
s 14207
+ 10349 0
s 14209
= 14210 193
add0 304
law 14212
refl 14208
law 14214
subst 14211 14207 304 14213 14215
addS 304 0
law 14217
subst 14196 14208 14205 14216 14218
refl 14194
law 14220
subst 14206 14194 14205 14219 14221
= 6635 193
refl 14192
law 14224
subst 14223 193 304 12752 14225
subst 14193 14205 14194 14222 14226
subst 14193 14194 13957 14204 14227
* 14192 14121
refl 14229
law 14230
subst 14191 14192 13957 14228 14231
subst 13492 14122 13959 14189 14232
subst 13492 13959 13500 14119 14233
subst 13492 13500 13503 13956 14234
subst 13488 193 5 6507 14235
mp 13481 13482 14236
intro 14237
mp 13478 1765 14238
intro 14239
gen 14240
mp 196 13471 14241
intro 14242
dne 14243
intro 14244
gen 14245
mp 933 13469 14246
intro 14247
mp 308 4856 1765
mp 2337 14249 4863
intro 14250
mp 192 6502 14251
intro 14252
gen 14253
mp 924 14248 14254
intro 14255
imp 1263 908
imp 308 14257
all 14258
imp 14259 912
imp 14260 89
imp 14261 89
imp 308 14262
imp 14263 89
imp 14264 89
all 14265
imp 14266 89
imp 920 14267
all 14268
imp 1306 908
imp 308 14270
all 14271
imp 14272 200
imp 14273 89
imp 14274 89
imp 308 14275
imp 14276 89
imp 14277 89
all 14278
imp 14279 89
ind 920
= 59 168
imp 14282 89
all 14283
imp 14284 89
imp 1306 14285
imp 308 14286
all 14287
imp 102 89
imp 14288 14289
imp 14290 89
imp 14291 89
imp 483 14292
imp 14293 89
spec 14278 193 1765
mp 483 1765 12674
spec 3201 0 3204
mp 308 14297 1765
mp 1306 14298 1765
mp 1302 6611 14299
intro 14300
dne 14301
intro 14302
intro 14303
gen 14304
mp 14288 1765 14305
mp 102 14306 9495
intro 14307
mp 14291 14296 14308
intro 14309
mp 14294 14295 14310
intro 14311
mp 14280 14281 14312
imp 6779 908
imp 308 14314
all 14315
imp 14316 3257
imp 14317 89
imp 14318 89
imp 308 14319
imp 14320 89
imp 14321 89
all 14322
imp 14323 89
* 5 168
= 304 14325
imp 14326 89
all 14327
imp 14328 89
* 17 329
= 59 14330
imp 14331 89
all 14332
imp 14333 89
imp 1263 14334
imp 308 14335
all 14336
= 113 14325
imp 14338 89
all 14339
imp 14340 89
imp 14341 89
imp 14337 14342
imp 14343 89
imp 14344 89
imp 14329 14345
imp 14346 89
spec 14322 13934 1765
spec 816 1 1765
spec 815 6 14349
mp 308 14350 1765
mp 1259 14351 6813
mp 14329 1765 14352
= 1 168
imp 14354 89
= 70 112
imp 14356 89
all 14357
imp 14358 89
= 70 148
imp 14360 89
all 14361
imp 14362 89
imp 14359 14363
spec 893 1 1765
spec 892 5 14365
spec 14364 168 14366
imp 562 993
imp 308 14368
spec 14369 1 1765
mp 308 14370 1765
spec 895 17 11979
spec 209 168 11977
mp 1263 14373 1765
mp 14355 14374 1765
mp 628 14372 14375
mp 451 14371 14376
mp 908 14367 14377
mp 14334 1765 14378
intro 14379
= 64 14325
spec 14332 5 1765
= 3294 14330
subst 3792 1 168 1765 3850
* 1 329
= 616 14385
spec 66 168 1765
spec 14386 5 14387
subst 14383 168 1 14384 14388
mp 14381 14382 14389
intro 14390
mp 14334 1765 14391
intro 14392
mp 14355 14380 14393
intro 14394
dne 14395
intro 14396
intro 14397
gen 14398
mp 14337 1765 14399
= 8 14325
imp 14401 89
all 14402
imp 14403 89
spec 6449 1 6450
spec 4593 13934 14405
mp 121 14406 1765
spec 903 1 1765
spec 902 6 14408
mp 1259 14409 6813
mp 14404 14407 14410
mp 14341 14400 14411
intro 14412
mp 14344 14353 14413
intro 14414
mp 14347 14348 14415
intro 14416
intro 14417
mp 121 1765 1765
intro 14419
intro 14420
mp 913 1765 14421
intro 14422
dne 14423
mp 121 14418 14424
intro 14425
mp 911 1765 1765
intro 14427
intro 14428
mp 913 1765 14429
intro 14430
dne 14431
mp 911 14426 14432
intro 14433
mp 914 1765 1765
intro 14435
intro 14436
mp 916 1765 14437
intro 14438
dne 14439
mp 914 14434 14440
intro 14441
mp 916 1765 8825
intro 14443
dne 14444
mp 308 14442 14445
intro 14446
mp 917 14447 1765
mp 14324 1765 14448
intro 14449
gen 14450
mp 919 1765 14451
intro 14452
dne 14453
intro 14454
gen 14455
mp 14269 14313 14456
gen 14457
mp 922 14256 14458
intro 14459
= 3360 69
imp 14461 89
all 14462
imp 14463 89
= 25 3355
imp 14465 89
all 14466
imp 14467 89
= 113 11003
imp 14469 89
all 14470
imp 14471 89
+ 11003 1
= 14473 5
imp 14474 89
all 14475
imp 14476 89
imp 14477 121
imp 14472 14478
spec 4594 3345 4595
spec 14479 59 14480
= 5 3345
imp 2836 121
spec 110 5 1765
spec 14483 3345 14484
= 1 3355
refl 3345
law 14487
subst 14486 3345 5 5447 14488
mp 14482 14485 14489
mp 14468 14481 14490
= 14473 148
imp 14492 89
all 14493
imp 14494 89
imp 308 14495
imp 3382 14496
= 147 4960
imp 14498 89
all 14499
imp 14500 89
imp 108 14501
imp 1886 14502
all 14503
= 1501 112
imp 14505 89
all 14506
imp 14507 89
* 252 17
+ 14509 1
= 14510 148
imp 14511 89
all 14512
imp 14513 89
imp 108 14514
imp 14508 14515
all 14516
all 14517
spec 157 5 1765
spec 14518 5 14519
spec 14504 51 14520
spec 14497 1 14521
mp 3372 14522 8858
mp 308 14523 1765
mp 14464 14491 14524
intro 14525
gen 14526
gen 14527
mp 904 14460 14528
intro 14529
+ 5755 1
= 14531 12704
imp 14532 89
all 14533
imp 14534 89
= 5806 18
imp 14536 89
all 14537
imp 14538 89
imp 14539 4591
all 14540
spec 166 5 1765
spec 14541 1 14542
spec 164 51 14543
= 169 12704
imp 14545 89
all 14546
imp 14547 89
= 14531 168
imp 14549 89
all 14550
imp 14551 89
+ 2574 1
= 14553 329
imp 14554 89
all 14555
imp 14556 89
= 14553 5
imp 14558 89
all 14559
imp 14560 89
imp 1862 14561
imp 14557 14562
+ 2512 1
= 14564 17
imp 14565 89
all 14566
imp 14567 89
= 14564 5
imp 14569 89
all 14570
imp 14571 89
imp 108 14572
imp 14568 14573
all 14574
spec 125 12704 1765
spec 14575 6 14576
spec 14563 12733 14577
= 12704 6
imp 12707 14561
spec 110 12704 1765
spec 14580 6 14581
refl 6
law 14583
subst 14354 6 10349 12722 14584
subst 12707 10349 6 14585 12705
mp 14579 14582 14586
mp 14552 14578 14587
= 7 12704
imp 14589 89
all 14590
imp 14591 89
= 330 168
imp 14593 89
all 14594
imp 14595 89
imp 186 1862
imp 14596 14597
spec 3293 193 3295
spec 14598 12733 14599
mp 173 14600 1765
= 193 12733
imp 12732 186
spec 110 193 1765
spec 14603 12733 14604
subst 12736 12733 304 12735 12750
subst 12732 304 12733 14606 12752
mp 14602 14605 14607
mp 14592 14601 14608
mp 14548 14588 14609
mp 14535 14544 14610
intro 14611
gen 14612
gen 14613
mp 897 14530 14614
intro 14615
= 4885 934
imp 14617 89
all 14618
imp 14619 89
* 112 64
= 14621 69
spec 14618 64 1765
* 127 1307
= 14624 1
* 882 5
* 4960 17
= 14627 3294
refl 14626
law 14629
subst 14628 882 17 1765 14630
= 1 14627
spec 5672 5 5679
subst 14632 14626 14621 14633 14630
subst 14625 14626 69 14631 14634
mp 14622 14623 14635
intro 14636
mp 14620 1765 14637
intro 14638
gen 14639
mp 885 1765 14640
intro 14641
dne 14642
intro 14643
gen 14644
gen 14645
gen 14646
mp 894 14616 14647
intro 14648
= 7 355
imp 14650 89
all 14651
imp 14652 89
imp 859 1882
imp 204 14654
imp 797 14655
imp 387 14656
imp 495 14657
imp 1734 2464
imp 451 14659
imp 1394 14660
imp 499 14661
imp 1500 14662
all 14663
= 563 310
imp 14665 89
all 14666
imp 14667 89
imp 14668 89
imp 562 14669
imp 14670 89
imp 14671 89
imp 3139 14672
imp 14673 89
imp 14674 89
all 14675
imp 14676 89
imp 499 14677
imp 1956 14678
imp 14679 89
imp 506 14680
imp 14681 89
imp 14682 89
imp 3125 14683
imp 14684 89
imp 1786 14685
imp 451 14686
imp 1782 14687
imp 499 14688
imp 1956 14689
all 14690
all 14691
spec 592 17 1765
spec 14692 1 14693
spec 14664 5 14694
spec 14658 1 14695
mp 383 14696 1765
imp 797 308
imp 1394 308
all 14699
spec 835 17 1765
spec 3215 17 3216
mp 3213 14702 3218
mp 383 14703 1765
mp 499 14701 14704
spec 14700 5 14705
spec 14698 1 14706
mp 831 14707 1765
mp 308 14697 14708
mp 831 14709 1765
mp 92 14710 3395
+ 219 1
= 14712 355
imp 14713 89
all 14714
imp 14715 89
= 7 219
imp 14717 89
all 14718
imp 14719 89
= 169 7464
imp 14721 89
all 14722
imp 14723 89
+ 7464 1
= 14725 5
imp 14726 89
all 14727
imp 14728 89
imp 14729 186
imp 14724 14730
s 55
spec 11755 14732 11756
spec 14731 3294 14733
= 193 14732
spec 14603 14732 14604
= 1 219
= 219 1
= 219 193
refl 14732
law 14740
subst 14739 55 1 10731 14741
subst 14738 193 12733 12751 14742
subst 14738 12733 304 12735 14743
subst 14737 14732 304 14744 14741
subst 12732 304 14732 14745 12752
mp 14735 14736 14746
mp 14720 14734 14747
= 6424 355
imp 14749 89
all 14750
imp 14751 89
= 14712 148
imp 14753 89
all 14754
imp 14755 89
= 14725 146
imp 14757 89
all 14758
imp 14759 89
imp 6440 14729
imp 14760 14761
+ 7426 1
= 14763 17
imp 14764 89
all 14765
imp 14766 89
= 14763 5
imp 14768 89
all 14769
imp 14770 89
imp 108 14771
imp 14767 14772
all 14773
spec 125 14732 1765
spec 14774 70 14775
spec 14762 3294 14776
= 14725 4960
imp 14778 89
all 14779
imp 14780 89
imp 108 14781
imp 387 14782
imp 495 14783
= 14725 5673
imp 14785 89
all 14786
imp 14787 89
imp 108 14788
imp 387 14789
imp 1500 14790
all 14791
= 14725 148
imp 14793 89
all 14794
imp 14795 89
imp 108 14796
imp 387 14797
imp 383 14798
all 14799
all 14800
spec 852 51 1765
spec 14801 17 14802
spec 14792 1 14803
spec 14784 1 14804
mp 383 14805 1765
mp 308 14806 14708
mp 92 14807 3395
mp 14756 14777 14808
spec 6469 3294 6470
mp 12187 14810 12221
mp 14752 14809 14811
mp 14716 14748 14812
mp 14653 14711 14813
intro 14814
intro 14815
gen 14816
gen 14817
gen 14818
mp 881 14649 14819
intro 14820
+ 12807 1
= 14822 148
imp 14823 89
all 14824
imp 14825 89
= 842 12807
imp 14827 89
all 14828
imp 14829 89
= 1405 8512
imp 14831 89
all 14832
imp 14833 89
+ 8512 1
= 14835 5
imp 14836 89
all 14837
imp 14838 89
= 1405 5
imp 14840 89
all 14841
imp 14842 89
imp 14839 14843
imp 14834 14844
= 5576 17
imp 14846 89
all 14847
imp 14848 89
= 5576 5
imp 14850 89
all 14851
imp 14852 89
imp 108 14853
imp 14849 14854
all 14855
spec 125 12091 1765
spec 14856 2999 14857
spec 14845 70 14858
+ 146 51
+ 14860 1
= 14861 12807
imp 14862 89
all 14863
imp 14864 89
= 842 14860
imp 14866 89
all 14867
imp 14868 89
+ 1403 51
= 1405 14870
imp 14871 89
all 14872
imp 14873 89
+ 14870 1
= 14875 5
imp 14876 89
all 14877
imp 14878 89
imp 14879 14843
imp 14874 14880
+ 148 51
spec 14856 14882 14857
spec 14881 2999 14883
= 12091 14882
= 841 1
imp 14886 14843
spec 110 12091 1765
spec 14887 14882 14888
= 1 14860
= 14860 1
spec 12998 51 12999
= 14860 12733
refl 14882
law 14894
subst 14893 148 355 11514 14895
subst 14891 12316 12111 14892 14896
subst 14890 14882 12111 14897 14895
s 355
+ 3275 51
= 1 14900
= 14900 1
+ 3275 0
s 14903
= 14904 193
add0 355
law 14906
refl 12322
law 14908
subst 14905 12321 355 14907 14909
addS 355 0
law 14911
subst 14902 12322 14899 14910 14912
refl 12316
law 14914
subst 14901 12316 14899 14913 14915
= 841 193
refl 12091
law 14918
subst 14917 148 355 11514 14919
subst 14886 14899 12316 14916 14920
subst 14886 12316 12111 14892 14921
subst 14886 12111 14882 14898 14922
mp 14885 14889 14923
mp 14869 14884 14924
+ 146 17
+ 14926 1
= 14927 12807
imp 14928 89
all 14929
imp 14930 89
= 14861 14926
imp 14932 89
all 14933
imp 14934 89
+ 1403 112
= 14875 14936
imp 14937 89
all 14938
imp 14939 89
+ 14936 1
= 14941 5
imp 14942 89
all 14943
imp 14944 89
imp 14945 14879
imp 14940 14946
+ 5574 51
+ 14948 1
= 14949 17
imp 14950 89
all 14951
imp 14952 89
= 14949 5
imp 14954 89
all 14955
imp 14956 89
imp 108 14957
imp 14953 14958
all 14959
+ 148 5
spec 125 14882 1765
spec 14960 14961 14962
spec 14947 2999 14963
= 147 146
imp 14965 89
all 14966
imp 14967 89
+ 1403 1
= 14969 1403
imp 14970 89
all 14971
imp 14972 89
+ 1403 5
= 14875 14974
imp 14975 89
all 14976
imp 14977 89
imp 308 14978
imp 14973 14979
+ 5574 1
= 14981 5574
imp 14982 89
all 14983
imp 14984 89
+ 5574 17
+ 14986 1
+ 5574 5
= 14987 14988
imp 14989 89
all 14990
imp 14991 89
imp 108 14992
imp 14985 14993
all 14994
* 309 252
+ 14996 1
= 14997 112
imp 14998 89
all 14999
imp 15000 89
+ 14996 17
+ 15002 1
= 15003 135
imp 15004 89
all 15005
imp 15006 89
imp 108 15007
imp 15001 15008
all 15009
all 15010
spec 144 148 1765
spec 15011 148 15012
spec 14995 51 15013
spec 14980 5 15014
spec 92 148 1765
mp 14968 15015 15016
mp 387 15017 1765
mp 14935 14964 15018
= 14961 2999
= 14926 1
imp 15021 14945
spec 110 14961 1765
spec 15022 2999 15023
= 1 12807
subst 15025 2999 13130 13279 13277
+ 355 5
spec 12998 5 12999
= 14926 42
refl 14961
law 15030
subst 15029 148 355 11514 15031
subst 15021 15027 13130 15028 15032
subst 15021 13130 2999 15026 15033
mp 15020 15024 15034
mp 14931 15019 15035
mp 14865 14925 15036
mp 14830 14859 15037
= 14835 4960
imp 15039 89
all 15040
imp 15041 89
imp 121 15042
imp 4128 15043
* 748 17
+ 15045 1
= 15046 5673
imp 15047 89
all 15048
imp 15049 89
imp 108 15050
imp 4170 15051
all 15052
* 1896 17
+ 15054 1
= 15055 148
imp 15056 89
all 15057
imp 15058 89
imp 108 15059
imp 4219 15060
all 15061
all 15062
spec 157 329 1765
spec 15063 17 15064
spec 15053 5 15065
spec 15044 1 15066
mp 840 15067 1765
mp 108 15068 1765
mp 14826 15038 15069
intro 15070
intro 15071
intro 15072
gen 15073
gen 15074
gen 15075
gen 15076
mp 853 14821 15077
intro 15078
imp 783 308
all 15080
imp 833 15081
all 15082
imp 720 308
all 15084
ind 833
imp 354 721
spec 723 5 1765
spec 15087 1 15088
mp 720 15089 1765
subst 3792 1 51 15090 3850
spec 92 51 1765
subst 308 51 1 15091 15092
intro 15093
gen 15094
mp 15085 15086 15095
= 5 2991
imp 15097 89
imp 1819 15098
imp 15099 89
imp 15100 89
all 15101
imp 15102 89
imp 6053 15103
imp 5496 89
imp 5304 15105
all 15106
spec 808 17 1765
spec 15107 5 15108
spec 15104 1 15109
mp 783 15110 1765
mp 799 1765 1765
intro 15112
intro 15113
mp 801 1765 15114
intro 15115
dne 15116
subst 1752 5 798 15117 2484
spec 815 112 14349
imp 1819 308
spec 15120 1 1765
mp 797 1765 1765
intro 15122
intro 15123
mp 801 1765 15124
intro 15125
dne 15126
mp 797 15121 15127
mp 308 15119 15128
mp 945 15129 1765
subst 308 798 5 15118 15130
mp 387 1765 15131
intro 15132
gen 15133
mp 804 15111 15134
intro 15135
dne 15136
intro 15137
gen 15138
intro 15139
gen 15140
mp 15083 15096 15141
intro 15142
gen 15143
mp 836 15079 15144
intro 15145
+ 12269 1
= 15147 69
imp 15148 89
all 15149
imp 15150 89
= 304 12269
imp 15152 89
all 15153
imp 15154 89
= 15147 5
imp 15156 89
all 15157
imp 15158 89
imp 15159 308
imp 15155 15160
spec 3202 12269 3203
spec 15161 59 15162
= 51 12269
= 51 1
imp 15165 308
spec 110 51 1765
spec 15166 12269 15167
= 1 12269
refl 12269
law 15170
subst 15169 12269 51 12284 15171
mp 15164 15168 15172
mp 15155 15163 15173
= 15147 148
imp 15175 89
all 15176
imp 15177 89
imp 308 15178
imp 499 15179
= 9725 4960
imp 15181 89
all 15182
imp 15183 89
imp 108 15184
imp 945 15185
all 15186
spec 9740 5 9741
spec 15187 51 15188
spec 15180 1 15189
mp 387 15190 1765
mp 308 15191 1765
mp 15151 15174 15192
intro 15193
intro 15194
gen 15195
gen 15196
mp 817 15146 15197
intro 15198
imp 6107 89
= 112 4074
imp 15201 89
imp 1923 15202
imp 15203 89
imp 15204 89
all 15205
imp 15206 89
s 13340
= 7 15208
imp 15209 89
all 15210
imp 15211 89
* 1 15208
+ 15213 5
= 112 15214
imp 15215 89
all 15216
imp 15217 89
imp 15218 89
imp 15212 15219
imp 15220 89
imp 15221 89
all 15222
imp 7395 89
all 15224
imp 15225 89
all 15226
spec 746 5 1765
spec 15227 1 15228
spec 744 112 15229
= 127 5532
imp 15231 89
imp 2008 15232
imp 15233 89
imp 15234 89
all 15235
imp 15236 89
spec 15235 1 1765
= 127 225
imp 15239 89
all 15240
imp 15241 89
imp 15242 89
imp 223 15243
imp 15244 89
= 395 244
imp 15246 89
all 15247
imp 15248 89
imp 15249 89
imp 242 15250
imp 15251 89
= 395 519
imp 15253 89
all 15254
imp 15255 89
imp 15256 89
imp 518 15257
imp 15258 89
imp 15252 15259
imp 1445 15260
all 15261
all 15262
= 169 1450
imp 15264 89
all 15265
imp 15266 89
+ 1455 17
= 127 15268
imp 15269 89
all 15270
imp 15271 89
imp 15272 89
imp 15267 15273
imp 15274 89
imp 15275 89
imp 15263 15276
imp 15277 89
imp 15278 89
imp 15245 15279
imp 15280 89
imp 15281 89
all 15282
imp 15283 89
spec 1921 17 1765
= 217 7464
imp 15286 89
all 15287
imp 15288 89
+ 7469 51
= 112 15290
imp 15291 89
all 15292
imp 15293 89
imp 15294 89
imp 15289 15295
imp 15296 89
* 256 127
s 15298
= 403 15299
imp 15300 89
all 15301
imp 15302 89
* 1 15299
+ 15304 401
= 252 15305
imp 15306 89
all 15307
imp 15308 89
imp 15309 89
imp 15303 15310
imp 15311 89
imp 1208 15312
imp 510 15313
all 15314
all 15315
imp 15316 15222
imp 15317 89
imp 15318 89
imp 15297 15319
imp 15320 89
spec 15282 5 1765
mp 15297 1765 1765
= 330 1981
imp 15324 89
all 15325
imp 15326 89
* 1264 252
s 15328
= 514 15329
imp 15330 89
all 15331
imp 15332 89
* 1 15329
+ 15334 512
= 395 15335
imp 15336 89
all 15337
imp 15338 89
imp 15339 89
imp 15333 15340
imp 15341 89
imp 8212 15342
imp 15327 15343
* 256 395
s 15345
= 1512 15346
imp 15347 89
all 15348
imp 15349 89
* 1 15346
+ 15351 1510
= 309 15352
imp 15353 89
all 15354
imp 15355 89
imp 15356 89
imp 15350 15357
imp 15358 89
imp 1084 15359
imp 3029 15360
all 15361
spec 15362 5 1765
spec 15344 1 15363
= 2038 1896
imp 15365 89
all 15366
imp 15367 89
imp 8444 1862
imp 8704 15369
spec 3293 395 3295
spec 15370 748 15371
mp 510 15372 1765
spec 102 395 1765
mp 15368 15373 15374
mp 5500 15364 15375
mp 1208 15376 1765
intro 15377
intro 15378
gen 15379
gen 15380
mp 15316 1765 15381
mp 15221 15382 1765
intro 15383
mp 15318 15323 15384
intro 15385
mp 15321 15322 15386
intro 15387
mp 15284 15285 15388
intro 15389
mp 1923 1765 15390
* 5504 17
s 15392
= 693 15393
imp 15394 89
all 15395
imp 15396 89
* 1 15393
+ 15398 691
= 112 15399
imp 15400 89
all 15401
imp 15402 89
imp 15403 89
imp 15397 15404
imp 15405 89
= 563 15393
imp 15407 89
all 15408
imp 15409 89
+ 15398 127
= 112 15411
imp 15412 89
all 15413
imp 15414 89
imp 15415 89
imp 15410 15416
imp 15417 89
* 4097 112
s 15419
= 1557 15420
imp 15421 89
all 15422
imp 15423 89
* 1 15420
+ 15425 252
= 127 15426
imp 15427 89
all 15428
imp 15429 89
imp 15430 89
imp 15424 15431
imp 15432 89
= 7 15420
imp 15434 89
all 15435
imp 15436 89
+ 15425 5
= 127 15438
imp 15439 89
all 15440
imp 15441 89
imp 15442 89
imp 15437 15443
imp 15444 89
imp 15445 2350
imp 15433 15446
* 3036 127
s 15448
= 169 15449
imp 15450 89
all 15451
imp 15452 89
* 1 15449
+ 15454 17
= 252 15455
imp 15456 89
all 15457
imp 15458 89
imp 15459 89
imp 15453 15460
imp 15461 89
= 7 15449
imp 15463 89
all 15464
imp 15465 89
+ 15454 5
= 252 15467
imp 15468 89
all 15469
imp 15470 89
imp 15471 89
imp 15466 15472
imp 15473 89
imp 15474 104
imp 15462 15475
all 15476
imp 8212 104
imp 8200 15478
all 15479
all 15480
= 309 664
imp 15482 89
all 15483
imp 15484 89
imp 15485 89
imp 662 15486
imp 15487 89
= 309 676
imp 15489 89
all 15490
imp 15491 89
imp 15492 89
imp 675 15493
imp 15494 89
imp 15495 104
imp 15488 15496
all 15497
all 15498
all 15499
spec 689 17 1765
spec 15500 5 15501
spec 15481 420 15502
spec 15477 112 15503
spec 15447 4074 15504
mp 15418 15505 1765
= 1557 531
imp 15507 89
all 15508
imp 15509 89
= 2106 748
imp 15511 89
all 15512
imp 15513 89
* 748 112
s 15515
= 7 15516
imp 15517 89
all 15518
imp 15519 89
* 1 15516
+ 15521 5
= 127 15522
imp 15523 89
all 15524
imp 15525 89
imp 15526 89
imp 15520 15527
imp 15528 89
= 312 15420
imp 15530 89
all 15531
imp 15532 89
+ 15425 310
= 127 15534
imp 15535 89
all 15536
imp 15537 89
imp 15538 89
imp 15533 15539
imp 15540 89
imp 15529 15541
imp 15514 15542
imp 5500 15313
all 15544
spec 15545 127 1765
spec 15543 1 15546
spec 92 420 1765
mp 15510 15547 15548
mp 15221 15549 1765
mp 15406 15506 15550
mp 15201 15391 15551
intro 15552
mp 15204 15238 15553
intro 15554
mp 15237 1765 15555
intro 15556
gen 15557
mp 15223 15230 15558
intro 15559
dne 15560
intro 15561
mp 771 1765 1765
intro 15563
intro 15564
mp 773 1765 15565
intro 15566
dne 15567
mp 771 15562 15568
intro 15569
mp 755 1765 1765
intro 15571
intro 15572
mp 773 1765 15573
intro 15574
dne 15575
mp 755 15570 15576
intro 15577
mp 774 1765 1765
intro 15579
intro 15580
mp 776 1765 15581
intro 15582
dne 15583
mp 774 15578 15584
intro 15585
mp 776 1765 8102
intro 15587
dne 15588
mp 232 15586 15589
intro 15590
mp 777 15591 1765
mp 15207 1765 15592
intro 15593
gen 15594
mp 779 1765 15595
intro 15596
dne 15597
mp 15200 1765 15598
intro 15599
gen 15600
mp 782 1765 15601
intro 15602
dne 15603
intro 15604
gen 15605
gen 15606
gen 15607
mp 809 15199 15608
intro 15609
imp 651 89
all 15611
+ 1032 5
= 15613 17
imp 15614 89
all 15615
imp 15616 89
imp 15617 89
imp 675 15618
imp 15619 89
imp 15620 89
all 15621
imp 15622 89
* 193 5
spec 735 15624 1765
spec 15623 17 15625
imp 683 89
all 15627
imp 15628 89
spec 15627 1 1765
= 15613 252
imp 15631 89
all 15632
imp 15633 89
imp 15634 89
imp 675 15635
imp 15636 89
imp 15637 683
* 958 1
+ 15639 5
= 15640 395
imp 15641 89
all 15642
imp 15643 89
imp 15644 89
imp 7264 15645
imp 15646 89
imp 15647 7273
all 15648
= 644 309
imp 15650 89
all 15651
imp 15652 89
imp 15653 89
imp 242 15654
imp 15655 89
= 309 244
imp 15657 89
all 15658
imp 15659 89
imp 15660 89
imp 242 15661
imp 15662 89
imp 15656 15663
all 15664
all 15665
spec 740 112 1765
spec 15666 17 15667
spec 15649 5 15668
spec 15638 1 15669
mp 651 15670 1765
mp 251 15630 15671
intro 15672
mp 15629 1765 15673
intro 15674
gen 15675
mp 15612 15626 15676
intro 15677
dne 15678
gen 15679
gen 15680
gen 15681
mp 747 15610 15682
intro 15683
mp 242 1765 1765
intro 15685
intro 15686
mp 650 1765 15687
intro 15688
dne 15689
mp 242 1765 15690
mp 648 1765 1765
intro 15692
intro 15693
mp 650 1765 15694
intro 15695
dne 15696
spec 666 1 1765
= 252 1
+ 9606 17
= 15700 42
= 1032 663
spec 66 238 1765
spec 15702 1 15703
refl 644
law 15705
subst 15701 643 243 15704 15706
= 1 15700
subst 15708 644 127 1765 15706
subst 15699 644 244 15707 15709
mp 245 15698 15710
intro 15711
mp 668 1765 15712
intro 15713
gen 15714
mp 647 15697 15715
intro 15716
dne 15717
mp 248 15691 15718
intro 15719
intro 15720
gen 15721
gen 15722
gen 15723
gen 15724
mp 741 15684 15725
intro 15726
= 629 168
imp 15728 89
all 15729
imp 15730 89
imp 15731 89
imp 628 15732
imp 15733 89
imp 15734 89
all 15735
imp 15736 89
imp 734 15737
all 15738
= 7 168
imp 15740 89
all 15741
imp 15742 89
+ 13472 5
= 15744 0
imp 15745 89
all 15746
imp 15747 89
imp 15748 89
imp 15743 15749
imp 15750 89
imp 15751 89
all 15752
imp 15753 89
ind 734
+ 58 0
= 15756 0
imp 15757 89
all 15758
imp 15759 89
imp 15760 89
imp 483 15761
imp 15762 89
spec 15752 0 1765
* 193 0
+ 15765 0
= 15766 0
spec 15758 0 1765
* 6 0
+ 15769 0
= 15770 1
mul0 193
law 15772
add0 15765
law 15774
subst 15771 15765 0 15773 15775
mp 15767 15768 15776
intro 15777
mp 15760 14296 15778
intro 15779
mp 15763 15764 15780
intro 15781
mp 15754 15755 15782
+ 600 5
= 15784 329
imp 15785 89
all 15786
imp 15787 89
imp 15788 89
imp 11777 15789
imp 15790 89
imp 15791 89
all 15792
imp 15793 89
mp 728 1765 1765
intro 15795
intro 15796
mp 730 1765 15797
intro 15798
dne 15799
+ 12880 5
= 15801 420
imp 15802 89
all 15803
imp 15804 89
imp 15805 89
imp 11860 15806
imp 15807 89
imp 15808 89
all 15809
imp 15810 89
= 6 329
imp 15812 89
= 7503 420
imp 15814 89
all 15815
imp 15816 89
+ 600 168
= 15818 329
imp 15819 89
all 15820
imp 15821 89
imp 15822 89
imp 15817 15823
imp 15824 89
spec 15809 6 1765
imp 12703 89
= 1265 5
imp 15828 89
all 15829
imp 15830 89
imp 15827 15831
imp 1862 15832
spec 210 6 1765
spec 15833 329 15834
mp 8864 15835 1765
mp 15813 15836 1765
mp 15817 1765 15837
+ 616 6
= 15839 168
spec 15820 1 1765
+ 421 168
= 15842 1
s 629
+ 421 17
s 15845
= 15846 193
refl 15844
law 15848
subst 15847 629 17 1765 15849
addS 616 5
law 15851
subst 15843 15844 168 15850 15852
mp 15840 15841 15853
intro 15854
mp 15822 15838 15855
intro 15856
mp 15825 15826 15857
intro 15858
mp 15811 1765 15859
intro 15860
+ 600 0
= 15862 329
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
imp 9714 15867
imp 15868 89
spec 15809 0 1765
spec 483 112 1765
mp 9714 1765 15871
* 329 193
+ 15873 0
= 15874 168
spec 15864 193 1765
* 420 6
+ 15877 0
= 15878 1
+ 616 329
+ 421 420
= 15881 1
+ 64 1
+ 64 168
= 15883 15884
= 1 420
subst 14354 6 329 1765 14584
refl 329
law 15888
subst 15886 329 6 15887 15889
+ 58 6
refl 15891
law 15892
subst 15885 6 329 15890 15893
subst 15882 15839 168 15853 15894
mulS 329 1
law 15896
add0 15873
law 15898
subst 15879 15873 15880 15897 15899
subst 15879 15880 168 15895 15900
mp 15875 15876 15901
intro 15902
mp 15866 15872 15903
intro 15904
mp 15869 15870 15905
intro 15906
mp 15811 1765 15907
intro 15908
mp 15813 15861 15909
intro 15910
dne 15911
mp 15811 1765 15912
intro 15913
gen 15914
mp 727 15800 15915
intro 15916
dne 15917
intro 15918
mp 628 1765 1765
intro 15920
intro 15921
mp 730 1765 15922
intro 15923
dne 15924
mp 628 15919 15925
mp 15794 1765 15926
intro 15927
gen 15928
mp 733 1765 15929
intro 15930
dne 15931
intro 15932
gen 15933
mp 15739 15783 15934
gen 15935
mp 736 15727 15936
intro 15937
= 5 51
= 17 51
= 563 7464
imp 15941 89
all 15942
imp 15943 89
+ 7469 127
= 112 15945
imp 15946 89
all 15947
imp 15948 89
imp 15949 89
imp 15944 15950
imp 15951 89
= 112 1
imp 7477 15953
imp 15952 15954
= 169 7426
imp 15956 89
all 15957
imp 15958 89
+ 7431 17
= 127 15960
imp 15961 89
all 15962
imp 15963 89
imp 15964 89
imp 15959 15965
imp 15966 89
= 7 7426
imp 15968 89
all 15969
imp 15970 89
+ 7431 5
= 127 15972
imp 15973 89
all 15974
imp 15975 89
imp 15976 89
imp 15971 15977
imp 15978 89
imp 15979 104
imp 15967 15980
all 15981
= 395 664
imp 15983 89
all 15984
imp 15985 89
imp 15986 89
imp 662 15987
imp 15988 89
= 395 676
imp 15990 89
all 15991
imp 15992 89
imp 15993 89
imp 675 15994
imp 15995 89
imp 15996 104
imp 15989 15997
all 15998
all 15999
all 16000
spec 689 5 1765
spec 16001 1 16002
spec 687 0 16003
spec 15982 17 16004
spec 15955 51 16005
mp 342 16006 1765
mp 232 16007 1765
intro 16008
mp 342 1765 1765
intro 16010
intro 16011
mp 710 1765 16012
intro 16013
dne 16014
mp 342 16009 16015
intro 16016
mp 709 1765 1765
intro 16018
intro 16019
mp 710 1765 16020
intro 16021
dne 16022
mp 709 16017 16023
intro 16024
mp 711 1765 1765
intro 16026
intro 16027
mp 713 1765 16028
intro 16029
dne 16030
mp 711 16025 16031
intro 16032
mp 713 1765 8102
intro 16034
dne 16035
mp 232 16033 16036
intro 16037
mp 714 16038 1765
mp 15940 1765 16039
intro 16040
gen 16041
mp 716 1765 16042
intro 16043
dne 16044
mp 15939 1765 16045
intro 16046
gen 16047
mp 719 1765 16048
intro 16049
dne 16050
intro 16051
gen 16052
gen 16053
mp 724 15938 16054
intro 16055
+ 1032 17
= 16057 252
imp 16058 89
all 16059
imp 16060 89
imp 16061 89
imp 662 16062
imp 16063 89
+ 9766 112
= 16065 395
imp 16066 89
all 16067
imp 16068 89
imp 16069 89
imp 9587 16070
imp 16071 89
= 7 8959
imp 16073 89
all 16074
imp 16075 89
+ 9766 5
= 16077 395
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
imp 16076 16082
imp 16083 89
imp 16084 2836
imp 16072 16085
+ 9778 17
= 16087 309
imp 16088 89
all 16089
imp 16090 89
imp 16091 89
imp 8994 16092
imp 16093 89
= 7 8990
imp 16095 89
all 16096
imp 16097 89
+ 9778 5
= 16099 309
imp 16100 89
all 16101
imp 16102 89
imp 16103 89
imp 16098 16104
imp 16105 89
imp 16106 104
imp 16094 16107
all 16108
= 617 400
imp 16110 89
all 16111
imp 16112 89
imp 16113 89
imp 615 16114
imp 16115 89
= 629 400
imp 16117 89
all 16118
imp 16119 89
imp 16120 89
imp 628 16121
imp 16122 89
imp 16123 104
imp 16116 16124
all 16125
all 16126
spec 641 127 1765
spec 16127 237 16128
spec 16109 5 16129
spec 16086 1 16130
+ 8964 5
= 395 16132
imp 16133 89
all 16134
imp 16135 89
imp 16136 89
imp 16076 16137
imp 16138 89
imp 16139 16084
+ 9800 5
= 16141 309
imp 16142 89
all 16143
imp 16144 89
imp 16145 89
imp 1075 16146
imp 16147 89
imp 1084 16148
all 16149
= 400 244
imp 16151 89
all 16152
imp 16153 89
imp 16154 89
imp 242 16155
imp 16156 89
= 644 400
imp 16158 89
all 16159
imp 16160 89
imp 16161 89
imp 242 16162
imp 16163 89
imp 16157 16164
all 16165
all 16166
spec 655 127 1765
spec 16167 112 16168
spec 16150 17 16169
spec 16140 5 16170
mp 671 16171 1765
mp 16064 16131 16172
spec 16140 1 16170
mp 683 16174 1765
mp 15637 16173 16175
intro 16176
intro 16177
gen 16178
gen 16179
gen 16180
gen 16181
gen 16182
mp 690 16056 16183
intro 16184
mp 250 1765 15687
intro 16186
dne 16187
mp 242 1765 16188
spec 16059 1 1765
= 15700 1
subst 16191 244 127 9528 15707
mp 645 16190 16192
intro 16193
mp 16061 1765 16194
intro 16195
gen 16196
mp 247 9518 16197
intro 16198
dne 16199
mp 648 16189 16200
intro 16201
intro 16202
gen 16203
gen 16204
gen 16205
gen 16206
mp 656 16185 16207
intro 16208
imp 602 89
all 16210
= 598 15845
= 2679 5756
= 127 112
imp 16213 16214
= 5735 13
= 252 5
imp 16216 16217
all 16218
spec 46 112 1765
spec 16219 17 16220
spec 16215 421 16221
+ 13340 127
= 16223 1
= 395 1
+ 12880 112
+ 13340 112
= 16226 16227
= 330 531
imp 16229 89
all 16230
imp 16231 89
= 563 748
imp 16233 89
all 16234
imp 16235 89
+ 532 112
= 16237 395
+ 12880 127
= 16239 395
imp 16240 204
imp 16238 16241
imp 16236 16242
= 1557 1896
imp 16244 89
all 16245
imp 16246 89
+ 1449 127
= 16248 309
* 748 1
+ 16250 252
= 16251 309
imp 16252 204
imp 16249 16253
imp 16247 16254
all 16255
= 2106 1981
imp 16257 89
all 16258
imp 16259 89
+ 1897 252
= 16261 400
* 1896 1
+ 16263 17
= 16264 400
imp 16265 204
imp 16262 16266
imp 16260 16267
all 16268
all 16269
= 563 2074
imp 16271 89
all 16272
imp 16273 89
+ 1982 112
= 16275 511
* 1981 1
+ 16277 17
= 16278 511
imp 16279 204
imp 16276 16280
imp 16274 16281
all 16282
all 16283
all 16284
= 598 1509
= 601 1509
imp 16287 204
imp 16286 16288
imp 597 16289
all 16290
all 16291
all 16292
all 16293
spec 610 252 1765
spec 16294 127 16295
spec 16285 17 16296
spec 16270 112 16297
spec 16256 1 16298
spec 16243 5 16299
mp 16232 16300 1765
mp 602 16301 1765
mp 599 16302 1765
mp 108 3424 16303
= 1557 748
imp 16305 89
all 16306
imp 16307 89
= 16223 395
= 16226 395
imp 16310 451
imp 16309 16311
imp 16308 16312
= 2106 1896
imp 16314 89
all 16315
imp 16316 89
+ 1449 252
= 16318 309
+ 16250 127
= 16320 309
imp 16321 204
imp 16319 16322
imp 16317 16323
all 16324
= 2201 1981
imp 16326 89
all 16327
imp 16328 89
+ 1897 395
= 16330 400
imp 16331 16266
imp 16329 16332
all 16333
all 16334
spec 16285 112 16296
spec 16335 17 16336
spec 16325 5 16337
spec 16313 1 16338
mp 597 16339 1765
mp 599 16340 1765
mp 602 16341 1765
mp 204 16304 16342
subst 1752 5 1 16343 2484
subst 3792 1 5 16344 3850
refl 15845
law 16346
subst 16228 5 1 16345 16347
= 1 16237
refl 601
law 16350
subst 16349 601 252 1765 16351
subst 16225 601 15845 16348 16352
subst 16224 252 15845 16353 1765
mp 16212 16222 16354
mp 6229 1765 16355
intro 16356
gen 16357
mp 16211 1765 16358
intro 16359
dne 16360
mp 37 1765 16361
intro 16362
gen 16363
mp 620 1765 16364
intro 16365
dne 16366
intro 16367
mp 633 1765 1765
intro 16369
intro 16370
mp 635 1765 16371
intro 16372
dne 16373
mp 633 16368 16374
intro 16375
mp 635 1765 15922
intro 16377
dne 16378
mp 628 16376 16379
intro 16380
mp 636 16381 1765
intro 16382
mp 621 1765 1765
intro 16384
intro 16385
mp 623 1765 16386
intro 16387
dne 16388
mp 621 16383 16389
intro 16390
mp 615 1765 1765
intro 16392
intro 16393
mp 623 1765 16394
intro 16395
dne 16396
mp 615 16391 16397
intro 16398
mp 624 16399 1765
intro 16400
intro 16401
gen 16402
gen 16403
gen 16404
gen 16405
mp 642 16209 16406
intro 16407
s 16223
+ 16409 1
= 16410 16223
imp 16411 89
all 16412
imp 16413 89
spec 181 598 1765
+ 16237 1
= 16416 16223
imp 16417 89
all 16418
imp 16419 89
= 16410 16237
imp 16421 89
all 16422
imp 16423 89
+ 15515 252
s 16425
+ 16426 1
+ 15045 127
= 16427 16428
imp 16429 89
all 16430
imp 16431 89
+ 16428 1
= 16433 5
imp 16434 89
all 16435
imp 16436 89
= 16427 5
imp 16438 89
all 16439
imp 16440 89
imp 16437 16441
imp 16432 16442
* 1896 127
+ 16444 395
s 16445
+ 16446 1
= 16447 17
imp 16448 89
all 16449
imp 16450 89
= 16447 5
imp 16452 89
all 16453
imp 16454 89
imp 108 16455
imp 16451 16456
all 16457
s 598
spec 125 16459 1765
spec 16458 601 16460
spec 16443 598 16461
+ 13340 531
+ 16463 1
= 16464 16237
imp 16465 89
all 16466
imp 16467 89
= 16410 16463
imp 16469 89
all 16470
imp 16471 89
+ 15515 748
= 16427 16473
imp 16474 89
all 16475
imp 16476 89
+ 16473 1
= 16478 5
imp 16479 89
all 16480
imp 16481 89
imp 16482 16441
imp 16477 16483
spec 16458 15881 16460
spec 16484 601 16485
+ 13340 420
+ 16487 1
= 16488 16463
imp 16489 89
all 16490
imp 16491 89
= 16410 16487
imp 16493 89
all 16494
imp 16495 89
+ 15515 531
= 16427 16497
imp 16498 89
all 16499
imp 16500 89
+ 16497 1
= 16502 5
imp 16503 89
all 16504
imp 16505 89
imp 16506 16441
imp 16501 16507
+ 421 329
spec 16458 16509 16460
spec 16508 15881 16510
= 16459 16509
= 16409 1
imp 16513 16441
spec 110 16459 1765
spec 16514 16509 16515
= 1 16487
addS 421 112
law 16518
refl 16509
law 16520
subst 16517 16509 16459 16519 16521
mp 16512 16516 16522
mp 16496 16511 16523
+ 13340 1
= 16525 13340
imp 16526 89
all 16527
imp 16528 89
+ 15515 1
= 16530 15515
imp 16531 89
all 16532
imp 16533 89
+ 15515 5
= 16502 16535
imp 16536 89
all 16537
imp 16538 89
imp 2568 16539
imp 16534 16540
+ 16444 1
= 16542 16444
imp 16543 89
all 16544
imp 16545 89
+ 16444 17
+ 16547 1
+ 16444 5
= 16548 16549
imp 16550 89
all 16551
imp 16552 89
imp 108 16553
imp 16546 16554
all 16555
+ 7963 1
= 16557 112
imp 16558 89
all 16559
imp 16560 89
+ 7963 17
+ 16562 1
= 16563 135
imp 16564 89
all 16565
imp 16566 89
imp 108 16567
imp 16561 16568
all 16569
all 16570
spec 144 421 1765
spec 16571 421 16572
spec 16556 329 16573
spec 16541 420 16574
spec 92 421 1765
mp 16529 16575 16576
mp 597 16577 1765
mp 16492 16524 16578
mp 16472 16486 16579
+ 532 1
= 16581 16237
imp 16582 89
all 16583
imp 16584 89
= 16464 532
imp 16586 89
all 16587
imp 16588 89
= 16478 15045
imp 16590 89
all 16591
imp 16592 89
= 15046 5
imp 16594 89
all 16595
imp 16596 89
imp 16597 16482
imp 16593 16598
+ 16444 1896
+ 16600 1
= 16601 17
imp 16602 89
all 16603
imp 16604 89
= 16601 5
imp 16606 89
all 16607
imp 16608 89
imp 108 16609
imp 16605 16610
all 16611
spec 125 15881 1765
spec 16612 600 16613
spec 16599 601 16614
* 531 168
+ 16616 1
= 16617 532
imp 16618 89
all 16619
imp 16620 89
= 16464 16616
imp 16622 89
all 16623
imp 16624 89
* 748 329
= 16478 16626
imp 16627 89
all 16628
imp 16629 89
+ 16626 1
= 16631 5
imp 16632 89
all 16633
imp 16634 89
imp 16635 16482
imp 16630 16636
spec 16612 15877 16613
spec 16637 600 16638
= 15881 15877
= 16463 1
imp 16641 16482
spec 110 15881 1765
spec 16642 15877 16643
= 1 16616
mulS 420 5
law 16646
refl 15877
law 16648
subst 16645 15877 15881 16647 16649
mp 16640 16644 16650
mp 16625 16639 16651
= 16631 1449
imp 16653 89
all 16654
imp 16655 89
imp 1862 16656
imp 15514 16657
= 2201 1896
imp 16659 89
all 16660
imp 16661 89
= 15055 1897
imp 16663 89
all 16664
imp 16665 89
imp 108 16666
imp 16662 16667
all 16668
= 3561 112
imp 16670 89
all 16671
imp 16672 89
* 1981 17
+ 16674 1
= 16675 148
imp 16676 89
all 16677
imp 16678 89
imp 108 16679
imp 16673 16680
all 16681
all 16682
spec 157 420 1765
spec 16683 420 16684
spec 16669 6 16685
spec 16658 1 16686
mp 15510 16687 15548
mp 186 16688 1765
mp 16621 16652 16689
mp 16589 16615 16690
= 601 601
spec 16583 17 1765
mp 16692 16693 16351
intro 16694
mp 16585 16691 16695
mp 16468 16580 16696
mp 16424 16462 16697
= 601 598
= 16237 1
imp 16700 16437
spec 110 601 1765
spec 16701 598 16702
= 1 16223
refl 598
law 16705
subst 16704 598 252 1765 16706
subst 16700 252 598 16707 1765
mp 16699 16703 16708
mp 16420 16698 16709
mp 16414 16415 16710
intro 16711
imp 204 89
spec 485 5 3918
mp 16713 16714 1765
mp 186 16712 16715
intro 16716
dne 16717
intro 16718
intro 16719
intro 16720
gen 16721
gen 16722
gen 16723
gen 16724
gen 16725
gen 16726
mp 611 16408 16727
intro 16728
imp 3779 1253
imp 1500 16730
spec 2619 112 2620
spec 16731 51 16732
mp 495 16733 1765
mp 503 16734 1765
mp 2613 2614 16735
intro 16736
dne 16737
intro 16738
mp 504 1765 16739
= 113 0
imp 16741 89
all 16742
imp 16743 89
imp 1117 308
imp 945 16745
spec 3202 17 3203
spec 16746 0 16747
mp 499 16748 1765
imp 15953 1117
spec 110 17 1765
spec 16750 0 16751
mp 505 16752 1765
mp 16744 16749 16753
mp 1302 6611 16754
intro 16755
dne 16756
intro 16757
mp 506 1765 16758
spec 574 1 1765
mp 456 8920 1765
intro 16761
mp 459 7179 16762
intro 16763
mp 462 16760 16764
intro 16765
intro 16766
intro 16767
mp 578 16759 16768
intro 16769
mp 581 16740 16770
intro 16771
intro 16772
intro 16773
intro 16774
intro 16775
intro 16776
gen 16777
gen 16778
gen 16779
gen 16780
mp 593 16729 16781
intro 16782
mp 186 1765 16715
intro 16784
dne 16785
intro 16786
gen 16787
gen 16788
mp 491 16783 16789
intro 16790
imp 3792 89
spec 209 5 11977
imp 912 451
spec 206 5 1765
spec 16794 1 16795
mp 200 16796 1765
mp 204 16793 16797
spec 14483 1 14484
subst 3792 1 5 1765 3850
mp 104 16799 16800
mp 108 1765 16801
intro 16802
mp 16792 16798 16803
intro 16804
gen 16805
gen 16806
mp 487 16791 16807
intro 16808
imp 97 483
spec 175 0 1765
spec 16810 1 16811
mp 97 16812 4582
gen 16813
mp 484 16809 16814
intro 16815
mp 470 1765 1765
intro 16817
intro 16818
mp 472 1765 16819
intro 16820
dne 16821
mp 467 1765 1765
intro 16823
intro 16824
mp 469 16822 16825
intro 16826
dne 16827
mp 383 16828 1765
mp 387 16829 1765
intro 16830
intro 16831
intro 16832
gen 16833
gen 16834
gen 16835
mp 479 16816 16836
intro 16837
imp 709 276
imp 16839 89
imp 16840 89
imp 232 16841
imp 16842 89
imp 16843 89
all 16844
imp 16845 89
imp 16846 89
all 16847
imp 16848 89
= 7 7463
imp 16850 89
all 16851
imp 16852 89
imp 16853 89
imp 308 16854
imp 16855 89
imp 16856 89
imp 16849 16857
imp 16858 89
spec 366 51 1765
spec 287 5 1765
mp 16849 1765 16861
= 1 7463
refl 218
law 16864
subst 16863 218 5 11573 16865
subst 186 5 218 16866 1765
mp 16853 8823 16867
intro 16868
mp 16856 16862 16869
intro 16870
mp 16859 16860 16871
intro 16872
intro 16873
intro 16874
mp 370 6588 16875
intro 16876
mp 373 6587 16877
intro 16878
intro 16879
gen 16880
gen 16881
mp 379 16838 16882
intro 16883
= 51 225
imp 16885 89
all 16886
imp 16887 89
imp 16888 89
imp 223 16889
imp 16890 89
= 51 244
imp 16892 89
all 16893
imp 16894 89
imp 16895 89
imp 242 16896
imp 16897 89
s 452
+ 16899 1
= 16900 258
imp 16901 89
all 16902
imp 16903 89
+ 263 452
= 51 16905
imp 16906 89
all 16907
imp 16908 89
imp 16909 89
imp 16904 16910
imp 16911 89
imp 16898 16912
imp 236 16913
all 16914
all 16915
imp 16891 89
imp 16916 16917
imp 16918 89
imp 16919 89
imp 16891 16920
imp 16921 89
imp 16922 89
all 16923
imp 16924 89
spec 285 51 1765
s 12269
= 217 16927
imp 16928 89
all 16929
imp 16930 89
* 1 16927
+ 16932 51
= 51 16933
imp 16934 89
all 16935
imp 16936 89
imp 16937 89
imp 16931 16938
imp 16939 89
* 168 51
s 16941
= 7 16942
imp 16943 89
all 16944
imp 16945 89
* 1 16942
+ 16947 5
= 51 16948
imp 16949 89
all 16950
imp 16951 89
imp 16952 89
imp 16946 16953
imp 16954 89
+ 14899 1
* 256 51
s 16957
= 16956 16958
imp 16959 89
all 16960
imp 16961 89
* 1 16958
+ 16963 355
= 51 16964
imp 16965 89
all 16966
imp 16967 89
imp 16968 89
imp 16962 16969
imp 16970 89
imp 16955 16971
imp 236 16972
all 16973
all 16974
imp 16940 89
imp 16975 16976
imp 16977 89
imp 16978 89
imp 16940 16979
imp 16980 89
spec 16923 51 1765
+ 216 0
= 16983 16927
spec 16929 0 1765
= 16983 1
+ 51 51
= 1 16927
= 16927 1
= 1 16987
= 16987 1
+ 51 0
s 16992
= 16993 193
add0 51
law 16995
refl 16993
law 16997
subst 16994 16992 51 16996 16998
addS 51 0
law 17000
subst 16991 16993 216 16999 17001
refl 16987
law 17003
subst 16990 16987 216 17002 17004
= 16927 193
refl 16927
law 17007
subst 17006 12269 51 12284 17008
subst 16989 216 16987 17005 17009
subst 16988 16927 16987 17010 17008
+ 16987 0
add0 16987
law 17013
= 16983 12738
refl 16983
law 17016
subst 17015 216 16987 17005 17017
subst 16986 17012 16987 17014 17018
subst 16986 16987 16927 17011 17019
mp 16984 16985 17020
intro 17021
mp 16931 1765 17022
* 0 16927
+ 17024 51
= 51 17025
spec 16935 0 1765
= 1 17025
= 17025 1
+ 0 51
spec 3 51 1765
= 17025 12733
= 17024 1
* 0 16987
spec 49 16987 1765
= 17024 48
refl 17024
law 17037
subst 17036 16927 16987 17010 17038
subst 17033 17034 0 17035 17039
refl 17025
law 17041
subst 17032 17024 0 17040 17042
subst 17029 17030 51 17031 17043
subst 17028 17025 51 17044 17042
mp 17026 17027 17045
intro 17046
mp 16937 17023 17047
intro 17048
mp 16940 1765 17049
mp 16975 1765 8915
mp 16940 17051 17049
intro 17052
mp 16978 17050 17053
intro 17054
mp 16981 16982 17055
intro 17056
mp 16925 16926 17057
intro 17058
gen 17059
mp 288 16884 17060
intro 17061
spec 3293 1 3295
spec 11754 5 17063
spec 7786 1 7787
mp 108 17065 1765
mp 187 17066 1765
mp 186 17064 17067
mp 204 17068 1765
mp 3268 3269 17069
intro 17070
dne 17071
intro 17072
intro 17073
gen 17074
gen 17075
mp 215 17062 17076
intro 17077
spec 838 1 1765
+ 420 5
= 17080 1
= 1 133
refl 135
law 17083
subst 17082 135 17 1765 17084
subst 2724 17 135 17085 6239
= 17080 128
+ 51 5756
+ 112 193
+ 127 6
= 1 17090
= 17090 1
+ 127 10349
= 17093 1
+ 51 5805
= 17095 304
spec 2680 1 2681
refl 5786
law 17098
subst 17096 113 5756 17097 17099
+ 127 304
+ 51 128
= 17101 17102
spec 10587 51 10588
spec 17103 1 17104
subst 17094 5786 17088 17100 17105
= 17090 128
refl 17089
law 17108
subst 17107 193 304 12752 17109
subst 17092 5785 17088 17106 17110
subst 17091 17089 17088 17111 17109
+ 2677 1
+ 5783 5
= 17114 1
+ 5783 1
= 17116 17102
spec 12144 112 12145
spec 17117 1 17118
subst 17115 5786 17088 17100 17119
= 17080 13
refl 330
law 17122
subst 17121 329 2677 2701 17123
subst 17081 17113 17088 17120 17124
subst 17081 17088 17089 17112 17125
subst 17087 193 5 6507 17126
subst 17081 135 17 17086 17127
mp 1627 17079 17128
intro 17129
mp 840 1765 17130
intro 17131
gen 17132
mp 196 6503 17133
intro 17134
dne 17135
mp 1630 1765 17136
intro 17137
= 112 113
subst 17139 0 1 4863 5485
subst 15953 25 5 1765 17140
mp 37 1765 17141
intro 17142
dne 17143
mp 1630 1765 17144
intro 17145
mp 192 17138 17146
intro 17147
dne 17148
mp 1630 1765 17149
intro 17150
gen 17151
mp 107 1765 17152
intro 17153
dne 17154
intro 17155
intro 17156
gen 17157
gen 17158
mp 211 17078 17159
intro 17160
= 8 168
imp 17162 89
all 17163
imp 17164 89
imp 488 17165
all 17166
imp 206 17167
all 17168
imp 97 89
imp 17170 1306
all 17171
ind 206
mp 97 1765 4582
intro 17174
dne 17175
intro 17176
gen 17177
mp 17172 17173 17178
= 25 329
imp 17180 89
all 17181
imp 17182 89
spec 175 1 1765
spec 174 17 17184
imp 3257 562
spec 17186 1 1765
= 563 6
imp 17188 89
all 17189
imp 17190 89
imp 1117 17191
spec 175 17 1765
spec 17192 1 17193
mp 121 17194 1765
subst 1634 193 5 6507 17195
mp 1630 1765 17196
intro 17197
mp 912 17187 17198
mp 451 17185 17199
subst 6779 193 5 6507 17200
mp 17183 1765 17201
intro 17202
gen 17203
mp 196 6503 17204
intro 17205
dne 17206
mp 17165 1765 17207
intro 17208
spec 97 6 1765
subst 1263 0 1 4863 17210
mp 17165 1765 17211
intro 17212
mp 192 17209 17213
intro 17214
dne 17215
intro 17216
gen 17217
intro 17218
gen 17219
mp 17169 17179 17220
mp 207 17161 17221
intro 17222
= 193 0
imp 17224 89
= 6 193
imp 17226 89
all 17227
imp 17228 89
imp 17225 17229
imp 198 17230
all 17231
imp 297 89
= 0 193
imp 17234 89
all 17235
imp 17236 89
imp 17233 17237
ind 198
mp 297 1765 2499
intro 17240
dne 17241
intro 17242
mp 17238 17239 17243
= 193 193
spec 17227 1 1765
refl 193
law 17247
mp 17245 17246 17248
intro 17249
intro 17250
intro 17251
gen 17252
mp 17232 17244 17253
mp 199 17223 17254
intro 17255
mp 186 17064 1765
spec 110 1 1765
spec 109 5 17258
subst 1752 5 1 1765 2484
mp 3792 17259 17260
mp 204 17257 17261
mp 3268 3269 17262
intro 17263
intro 17264
gen 17265
gen 17266
mp 190 17256 17267
intro 17268
nz 1
law 17270
+ 5 193
= 17272 12708
+ 1 6
= 17274 12738
imp 17275 1254
+ 1 168
= 17277 13
= 168 5
imp 17278 17279
all 17280
spec 46 193 1765
spec 17281 0 17282
spec 17276 5 17283
+ 17 6
= 17285 1
= 1 5479
refl 12708
law 17288
subst 17287 12708 5 12712 17289
subst 12688 5 12708 17290 1765
+ 17 10349
= 17292 1
+ 17 304
= 17294 12697
spec 10431 51 10432
spec 17295 1 17296
subst 17293 11615 12685 12695 17297
= 17285 25
refl 17272
law 17300
subst 17299 193 304 12752 17301
subst 17286 11614 12685 17298 17302
subst 17286 12685 7 12727 17303
subst 17286 7 12708 17291 17304
mp 17273 17284 17305
mp 17224 17271 17306
mp 89 1765 17307
intro 17308
gen 17309
mp 179 1765 17310
intro 17311
dne 17312
intro 17313
gen 17314
mp 182 17269 17315
intro 17316
spec 14594 1 1765
+ 329 5
= 17319 193
= 1 135
refl 25
law 17322
subst 17321 25 5 1765 17323
subst 1752 5 25 17324 2484
= 17319 1
+ 51 42
s 25
s 135
= 1 17329
= 17329 1
+ 42 51
+ 5 112
+ 17333 51
= 17334 1
+ 1 5728
spec 11616 17 11618
+ 1 5755
+ 5 2574
= 17339 8
refl 17338
law 17341
subst 17340 5755 5728 5759 17342
+ 17333 1
= 17344 10429
spec 22 17 10138
spec 17345 51 17346
subst 17335 17338 17336 17343 17347
subst 17335 17336 17327 17337 17348
s 42
= 1 17334
+ 42 0
s 17352
+ 17333 0
s 17354
= 17355 193
add0 42
law 17357
refl 17353
law 17359
subst 17356 17352 42 17358 17360
addS 42 0
law 17362
subst 17335 17353 17350 17361 17363
refl 17332
law 17365
subst 17351 17332 17350 17364 17366
= 17329 193
spec 5757 1 5758
refl 17328
law 17370
subst 17368 25 42 17369 17371
subst 17331 17350 17332 17367 17372
subst 17331 17332 17327 17349 17373
subst 17330 17328 17327 17374 17371
+ 2677 5
= 17376 1
+ 51 135
= 17378 304
refl 12697
law 17380
subst 17379 25 42 17369 17381
= 17113 5786
spec 12144 17 12145
spec 17383 1 17384
subst 17377 12697 17327 17382 17385
= 17319 13
refl 169
law 17388
subst 17387 168 5728 5773 17389
subst 17326 12696 17327 17386 17390
subst 17326 17327 17328 17375 17391
subst 17320 25 5 17325 17392
mp 170 17318 17393
intro 17394
mp 14596 1765 17395
intro 17396
gen 17397
mp 107 1765 17398
intro 17399
dne 17400
intro 17401
gen 17402
gen 17403
mp 176 17317 17404
intro 17405
spec 130 1 1765
+ 113 5
= 17408 18
= 5806 113
= 5805 112
imp 17410 17411
= 8364 8
= 8363 5
imp 17413 17414
all 17415
spec 40 113 1765
spec 17416 17 17417
spec 17412 5 17418
+ 5805 17
= 17420 1
+ 1 17333
+ 133 5
= 1 17423
= 17423 1
+ 5723 5
= 17426 1
+ 5 5756
spec 32 112 10447
+ 17 5805
= 17430 25
refl 10429
law 17432
subst 17431 113 5756 17097 17433
+ 5723 1
+ 17 128
= 17435 17436
spec 10096 112 10097
spec 17437 1 17438
subst 17427 10429 17428 17434 17439
subst 17427 17428 17422 17429 17440
= 17423 13
spec 2680 5 2681
refl 159
law 17444
subst 17442 135 17333 17443 17445
subst 17425 17344 17422 17441 17446
subst 17424 159 17422 17447 17445
+ 5756 5
+ 5 127
+ 17450 17
= 17451 1
+ 1 135
+ 5 133
= 17454 8
refl 17453
law 17456
subst 17455 135 17333 17443 17457
+ 17450 1
= 17459 5789
spec 22 112 10138
spec 17460 5 17461
subst 17452 17453 17422 17458 17462
= 17420 42
refl 17408
law 17465
subst 17464 113 5756 17097 17466
subst 17421 17449 17422 17463 17467
subst 17421 17422 159 17448 17468
subst 17421 159 18 1765 17469
mp 17409 17419 17470
mp 114 17407 17471
intro 17472
mp 132 1765 17473
intro 17474
gen 17475
mp 162 1765 17476
intro 17477
dne 17478
intro 17479
gen 17480
gen 17481
gen 17482
mp 167 17406 17483
intro 17484
= 14969 146
imp 17486 89
all 17487
imp 17488 89
= 14981 1403
imp 17490 89
all 17491
imp 17492 89
+ 355 4885
+ 1403 17494
= 17495 146
spec 17491 17494 1765
+ 3275 64
+ 5574 17498
= 17499 798
= 1 9984
refl 1037
law 17502
subst 17501 1037 127 1765 17503
subst 9525 127 1037 17504 9527
* 9984 5
+ 3275 17506
+ 5574 17507
* 9984 1
= 17508 17509
= 1 5805
refl 113
law 17512
subst 17511 113 17 1765 17513
subst 2724 17 113 17514 6239
= 17508 1
+ 355 1219
+ 4074 17517
+ 64 17518
* 1037 113
* 9984 5805
= 1 17521
= 17521 1
+ 5 252
* 17524 5756
+ 17 395
* 17526 17450
= 17527 1
+ 64 355
+ 4074 1219
+ 17529 17530
+ 1307 3275
+ 691 7207
+ 17532 17533
= 17534 1
+ 355 17530
+ 64 17536
+ 3275 17533
+ 1307 17538
= 17539 10840
+ 3275 4050
+ 691 3280
= 17541 17542
spec 13159 4074 13160
spec 17543 1219 17544
refl 17537
law 17546
subst 17540 17536 17518 17545 17547
+ 17532 1
+ 1307 3280
= 17549 17550
spec 10950 355 10951
spec 17551 17530 17552
subst 17535 17537 17519 17548 17553
* 5 5756
* 252 5756
+ 17555 17556
* 17 17450
* 395 17450
+ 17558 17559
= 17560 1
+ 17529 17556
+ 17532 17559
= 17563 17549
= 17559 1
+ 4890 1403
+ 10652 5574
= 17567 1
+ 4074 1403
+ 691 5574
= 17570 4050
spec 10659 112 10660
refl 17569
law 17573
subst 17571 1403 1219 17572 17574
+ 1 5574
= 17567 17576
refl 17566
law 17578
subst 17577 4890 4074 10661 17579
subst 17568 17569 17530 17575 17580
* 395 8
+ 10652 10658
= 17582 17583
* 309 8
* 309 5
+ 17586 13303
= 17585 17587
all 17588
spec 74 252 1765
spec 17589 1 17590
spec 17584 112 17591
subst 17565 17566 17530 17581 17592
refl 17562
law 17594
subst 17564 17556 17530 17593 17595
+ 1 17559
= 17560 17597
= 17558 1
+ 59 355
+ 69 3275
= 17601 12997
refl 17600
law 17603
subst 17602 59 64 12189 17604
spec 10204 1 10205
spec 72 112 17606
subst 17599 17600 17529 17605 17607
refl 17557
law 17609
subst 17598 17555 17529 17608 17610
subst 17561 17562 17531 17596 17611
* 17526 1
+ 70 10658
= 17613 17614
* 135 1
+ 882 59
= 17616 17617
all 17618
spec 80 5 1765
spec 17619 252 17620
spec 17615 5756 17621
subst 17528 17557 17531 17612 17622
subst 17528 17531 17519 17554 17623
* 17524 113
* 17526 5805
= 17626 17613
refl 17625
law 17628
subst 17627 113 5756 17097 17629
* 1 5805
= 17521 17631
spec 10294 5 10295
refl 17520
law 17634
subst 17632 1037 17524 17633 17635
subst 17523 17625 17525 17630 17636
subst 17523 17525 17519 17624 17637
subst 17522 17520 17519 17638 17635
+ 4074 355
+ 64 17640
+ 1219 17641
+ 691 3275
+ 1307 17643
+ 7207 17644
= 17645 1
+ 1219 17640
+ 64 17647
+ 7207 17643
+ 1307 17649
= 17650 10840
= 17649 1
+ 1219 355
+ 4074 17653
+ 7207 3275
+ 691 17655
= 17656 4050
+ 7207 1
+ 1 7207
= 17658 17659
spec 15 1219 1765
spec 17660 355 17661
refl 17654
law 17663
subst 17657 17653 17517 17662 17664
+ 7207 4050
+ 691 17658
= 17666 17667
+ 7234 8
+ 7234 1
+ 5 17670
= 17669 17671
all 17672
spec 34 1219 1765
spec 17673 4074 17674
spec 17668 355 17675
subst 17652 17654 17518 17665 17676
refl 17648
law 17678
subst 17651 17647 17518 17677 17679
+ 7207 10840
+ 1307 17658
= 17681 17682
spec 17673 64 17674
spec 17683 17640 17684
subst 17646 17648 17519 17680 17685
* 1037 1
+ 355 17687
+ 1219 17688
+ 7207 17507
= 17690 17658
= 17507 1
+ 64 4074
+ 355 17693
+ 1307 691
+ 3275 17695
= 17696 1
+ 355 4074
+ 64 17698
+ 3275 691
+ 1307 17700
= 17701 10840
spec 12998 4074 12999
refl 17699
law 17704
subst 17702 17698 17640 17703 17705
+ 3275 10840
= 17707 17550
spec 13159 64 13160
spec 17708 4074 17709
subst 17697 17699 17641 17706 17710
= 17507 3280
= 17506 1
* 17524 1
* 17526 5
= 17715 1
+ 59 4890
+ 69 10652
= 17718 1
+ 64 4890
+ 1307 10652
= 17721 10840
refl 17720
law 17723
subst 17722 4890 4074 10661 17724
= 17718 10665
refl 17717
law 17727
subst 17726 59 64 12189 17728
subst 17719 17720 17693 17725 17729
spec 17615 1 17621
subst 17716 17717 17693 17730 17731
= 17506 64
refl 17687
law 17734
subst 17733 1037 17524 17633 17735
subst 17713 17714 17693 17732 17736
refl 17688
law 17738
subst 17712 17687 17693 17737 17739
subst 17692 17694 17641 17711 17740
refl 17689
law 17742
subst 17691 17688 17641 17741 17743
+ 1 17507
= 17508 17745
+ 1403 17688
refl 17747
law 17748
subst 17746 1403 1219 17572 17749
subst 17516 17689 17642 17744 17750
subst 17516 17642 17519 17686 17751
subst 17516 17519 17520 17639 17752
subst 17510 113 17 17515 17753
subst 17500 1037 127 17505 17754
mp 17496 17497 17755
intro 17756
mp 17493 1765 17757
intro 17758
gen 17759
mp 116 1765 17760
intro 17761
dne 17762
mp 17489 1765 17763
intro 17764
gen 17765
mp 131 1765 17766
intro 17767
dne 17768
intro 17769
intro 17770
gen 17771
gen 17772
gen 17773
gen 17774
mp 158 17485 17775
intro 17776
+ 5720 1
= 17778 133
imp 17779 89
all 17780
imp 17781 89
+ 1406 1
= 17783 5720
imp 17784 89
all 17785
imp 17786 89
+ 5720 8
= 17788 133
spec 17785 8 1765
+ 1406 18
= 17791 5756
+ 9984 1
= 17791 17793
= 17791 1
+ 5 5780
+ 1 17796
+ 1037 113
+ 9984 5805
= 1 17799
= 17799 1
+ 17524 5756
+ 17526 17450
= 17803 1
+ 1 5780
+ 5 17805
spec 32 5780 10447
+ 252 5756
+ 5 17808
+ 395 17450
+ 17 17810
= 17811 25
= 17810 1
+ 1 5720
+ 5 1406
= 17815 8
spec 10294 112 10295
refl 17814
law 17818
subst 17816 5720 5780 17817 17819
+ 309 8
+ 5 2038
= 17821 17822
all 17823
spec 34 252 1765
spec 17824 1 17825
spec 5747 112 17826
subst 17813 17814 17805 17820 17827
refl 17809
law 17829
subst 17812 17808 17805 17828 17830
+ 17526 1
+ 17 1945
= 17832 17833
spec 10096 252 10097
spec 17834 5756 17835
subst 17804 17809 17806 17831 17836
subst 17804 17806 17797 17807 17837
+ 17524 113
+ 17526 5805
= 17840 17832
refl 17839
law 17842
subst 17841 113 5756 17097 17843
+ 1 5805
= 17799 17845
refl 17798
law 17847
subst 17846 1037 17524 17633 17848
subst 17801 17839 17802 17844 17849
subst 17801 17802 17797 17838 17850
subst 17800 17798 17797 17851 17848
+ 5780 13
+ 127 395
+ 17854 10147
= 17855 1
+ 1 17524
+ 112 17857
+ 5 17526
+ 127 17859
= 17860 1
+ 112 17524
+ 1 17862
+ 127 17526
+ 5 17864
= 17865 8
+ 127 25
= 17867 17436
spec 10587 5 10588
spec 17868 252 17869
refl 17863
law 17871
subst 17866 17862 17796 17870 17872
spec 5790 17524 10595
subst 17861 17863 17797 17873 17874
+ 252 13
+ 112 17876
+ 395 10147
+ 127 17878
= 17879 128
= 17878 1
+ 1 1037
+ 5 9984
= 17883 8
refl 17882
law 17885
subst 17884 1037 17524 17633 17886
spec 5747 5 17826
subst 17881 17882 17857 17887 17888
refl 17877
law 17890
subst 17880 17876 17857 17889 17891
+ 17854 1
+ 127 1945
= 17893 17894
+ 1037 1
= 17896 10584
all 17897
spec 23 112 1765
spec 17898 252 17899
spec 17895 13 17900
subst 17856 17877 17858 17892 17901
subst 17856 17858 17797 17875 17902
+ 5780 8
+ 17854 18
= 17905 17893
refl 17904
law 17907
subst 17906 8 13 10389 17908
+ 1 18
= 17791 17910
refl 17788
law 17912
subst 17911 5720 5780 17817 17913
subst 17795 17904 17853 17909 17914
subst 17795 17853 17797 17903 17915
subst 17795 17797 17798 17852 17916
subst 17794 113 17 17515 17917
subst 17792 1037 127 17505 17918
mp 17789 17790 17919
intro 17920
mp 17787 1765 17921
intro 17922
gen 17923
mp 116 1765 17924
intro 17925
dne 17926
mp 17782 1765 17927
intro 17928
gen 17929
mp 131 1765 17930
intro 17931
dne 17932
intro 17933
intro 17934
gen 17935
gen 17936
gen 17937
gen 17938
mp 145 17777 17939
intro 17940
= 5788 17
spec 14506 8 1765
+ 252 18
= 17944 1
= 17944 13
= 1 8363
subst 17947 5805 112 1765 8493
refl 112
law 17949
subst 2479 112 5805 17948 17950
+ 1 17450
+ 8363 5
= 1 17953
= 17953 1
+ 8657 5
= 17956 1
+ 5 2679
spec 32 127 10447
+ 17 1037
= 17960 25
spec 5736 1 5737
refl 5789
law 17963
subst 17961 128 2679 17962 17964
+ 8657 1
+ 17 1501
= 17966 17967
spec 10096 127 10097
spec 17968 1 17969
subst 17957 5789 17958 17965 17970
subst 17957 17958 17952 17959 17971
= 17953 13
spec 5736 5 5737
refl 5806
law 17975
subst 17973 5805 17450 17974 17976
subst 17955 17459 17952 17972 17977
subst 17954 5806 17952 17978 17976
+ 127 13
+ 252 10147
= 17981 1
+ 5 8363
= 17983 8
refl 17845
law 17985
subst 17984 5805 17450 17974 17986
spec 5748 1 5749
spec 10586 5 17988
subst 17982 17845 17952 17987 17989
= 17944 1501
refl 5788
law 17992
subst 17991 8 13 10389 17993
subst 17945 17980 17952 17990 17994
subst 17945 17952 5806 17979 17995
subst 17946 5805 112 17951 17996
subst 17945 113 17 17515 17997
mp 17942 17943 17998
intro 17999
mp 14508 1765 18000
intro 18001
gen 18002
mp 116 1765 18003
intro 18004
dne 18005
mp 4591 1765 18006
intro 18007
gen 18008
mp 116 1765 18009
intro 18010
dne 18011
intro 18012
intro 18013
gen 18014
gen 18015
gen 18016
mp 126 17941 18017
intro 18018
= 12708 1
spec 106 0 1765
= 5479 1
subst 18022 5 1 1765 12712
mp 18020 18021 18023
intro 18024
intro 18025
gen 18026
gen 18027
mp 111 18019 18028
intro 18029
= 12733 193
spec 100 51 1765
= 1 6
subst 18033 193 304 12752 17248
subst 12737 304 193 18034 12735
mp 18031 18032 18035
intro 18036
gen 18037
mp 103 18030 18038
intro 18039
spec 95 1 1765
spec 3 1 1765
mp 3 18041 18042
intro 18043
gen 18044
mp 98 18040 18045
intro 18046
= 12738 1
spec 90 0 1765
mp 18048 18049 12742
intro 18050
gen 18051
mp 93 18047 18052
intro 18053
* 69 193
* 5 193
* 17 18056
= 18055 18057
imp 84 18058
all 18059
* 59 0
* 1 0
* 5 18062
= 18061 18063
ind 84
* 69 0
= 18066 1
* 5 0
= 6475 70
= 1 18068
mul0 1
law 18071
refl 18062
law 18073
subst 18070 18062 0 18072 18074
refl 18068
law 18076
subst 18069 0 18062 18075 18077
= 1 6475
mul0 5
law 18080
subst 18079 18068 0 18081 18077
subst 2337 18068 18063 18078 18082
mul0 59
law 18084
subst 18067 0 18063 18083 18085
mp 18064 18065 18086
* 934 6
= 18088 1
+ 82 69
* 934 5
+ 18091 934
= 18092 1
+ 83 69
+ 13411 934
= 18095 1
+ 59 5
* 17 18097
+ 69 17
* 112 18099
= 18100 882
* 17 6
= 1 18102
mulS 5 1
law 18104
refl 18056
law 18106
subst 18103 18056 18097 18105 18107
refl 18098
law 18109
subst 18101 18097 18056 18108 18110
= 1 18100
+ 69 1
* 112 18113
+ 13411 882
= 18114 18115
spec 11016 59 11017
spec 18116 5 18117
subst 18112 18098 18094 18118 18110
subst 18096 18098 18057 18111 18119
= 18092 12494
refl 18090
law 18122
subst 18121 82 83 1765 18123
subst 18093 18094 18057 18120 18124
mulS 69 1
law 18126
subst 18089 18090 18057 18125 18127
intro 18128
gen 18129
mp 18060 18087 18130
gen 18131
gen 18132
mp 87 18054 18133
intro 18134
+ 112 17
* 18136 5
= 18137 1
* 1 18
* 5 18136
= 18140 1
+ 3294 64
+ 355 1307
= 18143 1
+ 70 64
+ 148 1307
= 18146 6424
spec 66 1 1765
spec 65 5 18148
refl 18145
law 18150
subst 18147 64 59 18149 18151
+ 1 1307
= 18143 18153
spec 65 17 18148
refl 18142
law 18156
subst 18154 3294 70 18155 18157
subst 18144 18145 77 18152 18158
* 5 113
+ 355 59
= 18160 18161
spec 73 17 10240
spec 18162 5 18163
subst 18141 18142 77 18159 18164
* 18136 1
* 1 18136
= 18166 18167
spec 66 18 1765
spec 18168 1 18169
subst 18138 18139 77 18165 18170
gen 18171
gen 18172
gen 18173
mp 81 18135 18174
intro 18175
* 17 17272
* 17 193
+ 69 18178
= 18177 18179
imp 72 18180
all 18181
* 5 12738
+ 59 18068
= 18183 18184
ind 72
* 17 12708
= 18187 1
= 69 1
+ 59 0
+ 69 0
= 18191 18113
refl 18190
law 18193
subst 18192 0 18068 18082 18194
= 1 18191
add0 59
law 18197
subst 18196 18190 59 18198 18194
subst 18189 18190 18184 18195 18199
= 18187 70
refl 18183
law 18202
subst 18201 12738 1 12742 18203
subst 18188 59 18184 18200 18204
mp 18185 18186 18205
* 112 17285
= 18207 1
* 17 9
s 18
* 112 18210
= 18211 1
+ 68 17
* 112 18
+ 18214 112
= 18215 1
+ 71 17
+ 934 148
+ 18218 112
= 18219 1
+ 70 17
+ 69 18221
+ 148 112
+ 934 18223
= 18224 3383
* 112 6
= 1 18226
mulS 17 1
law 18228
refl 18178
law 18230
subst 18227 18178 18221 18229 18231
refl 18222
law 18233
subst 18225 18221 18178 18232 18234
+ 18218 1
+ 934 6424
= 18236 18237
+ 5368 5
+ 18239 1
+ 5368 8
= 18240 18241
all 18242
spec 23 69 1765
spec 18243 70 18244
spec 18238 17 18245
subst 18220 18222 18179 18235 18246
= 18215 5756
refl 18213
law 18249
subst 18248 68 71 1765 18250
subst 18216 18217 18179 18247 18251
mulS 17 8
law 18253
subst 18212 18213 18179 18252 18254
= 18207 882
addS 5 1
law 18257
refl 18177
law 18259
subst 18256 17272 9 18258 18260
subst 18208 18209 18179 18255 18261
intro 18262
gen 18263
mp 18182 18206 18264
gen 18265
gen 18266
mp 75 18176 18267
intro 18268
= 18056 15624
imp 65 18270
all 18271
= 18062 48
ind 65
= 18068 1
* 0 5
= 1 18276
spec 49 1 1765
refl 48
law 18279
subst 18277 48 0 18278 18280
subst 18275 0 48 18281 18072
mp 18273 18274 18282
= 18102 1
= 18099 1
+ 64 5
* 6 17
= 1 18287
spec 62 1 1765
spec 61 5 18289
refl 15624
law 18291
subst 18288 15624 18286 18290 18292
= 18099 42
refl 18097
law 18295
subst 18294 59 64 1765 18296
subst 18285 18286 15624 18293 18297
subst 18284 18097 15624 18298 18105
intro 18299
gen 18300
mp 18272 18283 18301
gen 18302
mp 67 18269 18303
intro 18304
* 6 193
+ 18056 193
= 18306 18307
imp 61 18308
all 18309
+ 18062 0
= 15765 18311
ind 61
= 15769 1
+ 18068 0
= 1 18315
add0 18062
law 18317
refl 18311
law 18319
subst 18316 18311 18062 18318 18320
subst 2337 18062 18311 18321 18075
subst 18314 0 18311 18322 15773
mp 18312 18313 18323
* 168 6
= 18325 1
+ 12962 168
= 18327 1
+ 60 6
+ 69 5
+ 18330 168
= 18331 1
+ 60 5
s 18333
+ 18330 17
s 18335
= 18336 1
+ 18097 1
s 18338
+ 18099 5
s 18340
= 18341 1
+ 18097 193
+ 18099 6
= 18344 17274
refl 18343
law 18346
subst 18345 18097 18056 18108 18347
= 1 18344
addS 18097 1
law 18350
subst 18349 18343 18339 18351 18347
subst 18342 18343 18307 18348 18352
= 18336 193
+ 18330 1
+ 18113 5
= 18355 18356
+ 1020 1
+ 3383 5
= 18358 18359
all 18360
spec 29 59 1765
spec 18361 1 18362
spec 18357 5 18363
refl 18334
law 18365
subst 18354 18333 18338 18364 18366
subst 18337 18339 18307 18353 18367
addS 60 5
law 18369
subst 18332 18334 18307 18368 18370
= 18327 17277
subst 18372 58 60 1765 15893
subst 18328 18329 18307 18371 18373
mulS 6 1
law 18375
subst 18326 15891 18307 18374 18376
intro 18377
gen 18378
mp 18310 18324 18379
gen 18380
mp 63 18305 18381
intro 18382
* 51 193
= 18384 193
imp 56 18385
all 18386
* 51 0
= 18388 0
ind 56
mul0 51
law 18391
mp 18389 18390 18392
* 51 6
= 18394 1
+ 55 51
+ 218 51
= 18397 1
+ 55 0
s 18399
+ 218 0
s 18401
= 18402 1
subst 14739 55 1 1765 14741
= 18402 193
add0 55
law 18406
refl 18400
law 18408
subst 18405 18399 55 18407 18409
subst 18403 14732 193 18404 18410
addS 55 0
law 18412
subst 18398 18400 193 18411 18413
mulS 51 1
law 18415
subst 18395 18396 193 18414 18416
intro 18417
gen 18418
mp 18387 18393 18419
mp 57 18383 18420
intro 18421
+ 18062 1
+ 18068 5
= 18424 1
= 18424 13
refl 18423
law 18427
subst 18426 18062 0 18072 18428
subst 18425 2 1 18042 18429
mulS 1 0
law 18431
subst 3399 18423 1 18430 18432
gen 18433
mp 54 18422 18434
intro 18435
* 0 193
= 18437 0
imp 49 18438
all 18439
* 0 0
= 18441 0
ind 49
mul0 0
law 18444
mp 18442 18443 18445
* 0 6
= 18447 1
+ 48 0
+ 18276 0
= 18450 1
add0 48
law 18452
subst 18451 48 0 1765 18453
mulS 0 1
law 18455
subst 18448 18449 0 18454 18456
intro 18457
gen 18458
mp 18440 18446 18459
mp 50 18436 18460
intro 18461
= 113 25
imp 18463 6229
= 128 8
= 127 5
imp 18465 18466
all 18467
spec 40 17 1765
spec 18468 5 18469
spec 18464 1 18470
= 135 1
= 17333 1
spec 14 5 12734
subst 18473 13 8 18474 1765
subst 18472 42 8 18475 17369
mp 36 18471 18476
intro 18477
gen 18478
gen 18479
gen 18480
mp 47 18462 18481
intro 18482
+ 17 193
= 18484 17272
imp 18485 37
imp 38 18486
all 18487
= 12708 12738
imp 18489 104
ind 38
subst 18022 12738 1 12742 1765
subst 2836 12708 1 18492 17290
intro 18493
mp 18490 18491 18494
= 17328 9
inj 25 8
law 18497
+ 112 6
= 18499 1
subst 18500 17272 9 18258 1765
= 1 18499
addS 17 1
law 18503
refl 18484
law 18505
subst 18502 18484 17328 18504 18506
subst 17331 18484 9 18501 18507
mp 18496 18498 18508
mp 36 1765 18509
intro 18510
intro 18511
gen 18512
mp 18488 18495 18513
gen 18514
gen 18515
mp 41 18483 18516
intro 18517
+ 112 18
= 18519 1
+ 18136 5
= 18521 1
+ 10147 1
+ 17 112
+ 18524 1
= 18525 10867
spec 10096 17 10097
spec 18526 1 18527
= 18521 13
spec 5757 5 5758
refl 19
law 18531
subst 18529 18 10147 18530 18532
subst 18522 18523 31 18528 18533
= 1 18521
+ 18136 1
= 18536 10866
spec 5808 5 5809
spec 18537 1 18538
subst 18535 19 20 18539 18532
subst 18520 19 31 18534 18540
gen 18541
gen 18542
gen 18543
mp 35 18518 18544
intro 18545
+ 17 13
+ 135 17
= 1 18548
spec 5808 1 5809
spec 10095 5 18550
refl 26
law 18552
subst 18549 26 18547 18551 18553
= 18519 113
refl 20
law 18556
subst 18555 8 13 10389 18557
subst 18520 18547 26 18554 18558
subst 18522 20 26 18559 18539
gen 18560
gen 18561
gen 18562
mp 30 18546 18563
intro 18564
+ 18 193
+ 17 17272
= 18566 18567
imp 21 18568
all 18569
+ 8 0
+ 5 12738
= 18571 18572
ind 21
+ 18 0
= 18575 1
= 18 25
= 1 12708
refl 12738
law 18579
subst 18578 12738 1 12742 18580
refl 8
law 18582
subst 18577 1 12738 18581 18583
add0 8
law 18585
subst 18576 8 18572 18584 18586
mp 18573 18574 18587
+ 18136 6
= 18589 1
s 19
s 18521
= 18592 1
s 20
s 18519
= 18595 1
+ 17 9
+ 112 18210
= 18598 113
= 1 17285
subst 18600 17272 9 18258 17301
refl 18597
law 18602
subst 18599 9 17272 18601 18603
= 1 18598
addS 17 8
law 18606
subst 18605 18597 18594 18607 18603
subst 18596 18597 18567 18604 18608
= 18592 193
refl 18591
law 18611
subst 18610 19 20 1765 18612
subst 18593 18594 18567 18609 18613
addS 18 1
law 18615
subst 18590 18591 18567 18614 18616
intro 18617
gen 18618
mp 18570 18588 18619
gen 18620
gen 18621
mp 24 18565 18622
intro 18623
= 17272 12680
imp 14 18625
all 18626
= 12738 2
ind 14
+ 0 5
= 1 18630
refl 2
law 18632
subst 18631 2 1 18042 18633
subst 18020 1 2 18634 12742
mp 18628 18629 18635
= 18210 1
s 13
= 1 12683
spec 11 1 1765
spec 10 5 18640
subst 18639 12680 18638 18641 12754
= 18210 193
refl 9
law 18644
subst 18643 8 13 1765 18645
subst 18637 18638 12680 18642 18646
subst 17286 9 12680 18647 18258
intro 18648
gen 18649
mp 18627 18636 18650
gen 18651
mp 16 18624 18652
intro 18653
+ 6 193
s 17272
= 18655 18656
imp 10 18657
all 18658
+ 193 0
= 18660 12739
ind 10
+ 6 0
= 18663 1
subst 17226 1 12738 18581 17248
add0 193
law 18666
subst 18664 193 12739 18665 18667
mp 18661 18662 18668
+ 168 6
= 18670 1
s 7
s 12686
= 18673 1
s 9
s 18210
= 18676 193
refl 18675
law 18678
subst 18677 9 17272 18601 18679
= 18673 193
refl 18672
law 18682
subst 18681 7 9 1765 18683
subst 18674 18675 18656 18680 18684
addS 6 1
law 18686
subst 18671 18672 18656 18685 18687
intro 18688
gen 18689
mp 18659 18669 18690
gen 18691
mp 12 18654 18692
intro 18693
+ 0 193
= 18695 193
imp 3 18696
all 18697
+ 0 0
= 18699 0
ind 3
add0 0
law 18702
mp 18700 18701 18703
+ 0 6
= 18705 1
s 2
s 18630
= 18708 193
refl 18707
law 18710
subst 18709 2 1 1765 18711
addS 0 1
law 18713
subst 18706 18707 193 18712 18714
intro 18715
gen 18716
mp 18698 18704 18717
mp 4 18694 18718"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 10
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 2
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part9.rest 10 result10
    (link Peanis.Theory.pa target part10.rest 2 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → False) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((n2 = 0) → False) → False)) → False)) → ((((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n3 = n1))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False))) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n1 + (Nat.succ 0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False))) → False)) → False)) → (((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False))) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n1 + (Nat.succ 0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False))) → False)) → False) → (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n3 = n1)))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → False) → False) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ ((n2 = 0) → False))) → (((∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n2)) ∧ (∃ n5 : Nat, (((Nat.succ n2) + n5) = (n4 * n0)))))))))) → (n3 = n1))) → ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 + n4) = n2)))) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n1 + (Nat.succ 0)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))))) ∧ (((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 + n4) = n2)))) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n1 + (Nat.succ 0)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3))))) → (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n2)) ∧ (∃ n5 : Nat, (((Nat.succ n2) + n5) = (n4 * n0)))))))))) → (n3 = n1))))))))) :=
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
