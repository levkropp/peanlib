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
v n7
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
v n8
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
s 32
+ 73 3
v n5
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 32
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 72 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
+ 5 3
= 104 13
imp 105 9
all 106
imp 107 9
imp 103 108
all 109
+ 25 1
= 24 111
imp 112 9
all 113
imp 114 9
imp 115 69
all 116
all 117
+ 75 1
s 119
* 120 5
s 121
= 74 122
imp 123 9
all 124
imp 125 9
* 3 122
+ 127 32
= 13 128
imp 129 9
all 130
imp 131 9
imp 132 9
imp 126 133
imp 134 9
imp 135 9
imp 118 136
imp 137 9
imp 138 9
imp 22 139
imp 140 9
imp 141 9
all 142
imp 143 9
imp 144 9
all 145
imp 146 9
= 24 5
imp 148 9
all 149
imp 150 9
imp 147 151
all 152
+ 39 3
= 154 1
imp 155 9
all 156
imp 157 9
= 3 0
imp 158 159
= 5 0
imp 161 159
= 4 39
imp 163 9
all 164
imp 165 9
+ 1 3
= 167 13
imp 168 9
all 169
imp 170 9
v n6
= 24 172
imp 173 9
all 174
imp 175 9
v n9
* 5 177
s 178
+ 179 3
= 180 55
imp 181 9
all 182
imp 183 9
+ 60 178
= 39 185
imp 186 9
all 187
imp 188 9
imp 189 9
imp 184 190
imp 191 9
imp 48 192
imp 176 193
all 194
all 195
s 39
* 197 5
s 198
= 74 199
imp 200 9
all 201
imp 202 9
* 3 199
+ 204 32
= 13 205
imp 206 9
all 207
imp 208 9
imp 209 9
imp 203 210
imp 211 9
imp 212 9
imp 196 213
imp 214 9
imp 215 9
imp 22 216
imp 217 9
imp 218 9
all 219
imp 220 9
imp 221 9
all 222
imp 223 9
= 104 32
imp 225 9
all 226
imp 227 9
* 5 75
= 74 229
imp 230 9
all 231
imp 232 9
imp 233 9
imp 228 234
imp 235 9
imp 236 9
imp 224 237
imp 238 9
imp 239 9
all 240
imp 241 9
imp 171 242
imp 166 243
imp 244 9
imp 162 245
imp 246 9
imp 247 9
imp 160 248
imp 249 9
= 3 13
imp 250 251
all 252
imp 153 253
imp 110 254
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
= 25 51
imp 1374 89
all 1375
imp 1376 89
imp 1377 191
= 0 0
imp 1379 191
= 217 17
imp 1381 89
all 1382
imp 1383 89
= 289 0
imp 1385 89
all 1386
imp 1387 89
= 8 0
imp 1389 89
all 1390
imp 1391 89
* 5 112
= 289 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1392 1398
imp 1399 89
imp 1400 89
imp 845 1401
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
imp 960 191
imp 905 1418
all 1419
all 1420
all 1421
= 128 51
imp 1423 89
all 1424
imp 1425 89
imp 1426 907
imp 1282 907
= 217 127
imp 1429 89
all 1430
imp 1431 89
= 619 253
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 421 1437
imp 1438 89
imp 1439 89
imp 1246 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 550 1445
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
imp 550 1460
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
= 169 1393
imp 1475 89
all 1476
imp 1477 89
imp 1478 901
imp 204 1479
all 1480
all 1481
all 1482
imp 943 1453
imp 337 1484
imp 938 1485
imp 550 1486
imp 1432 1487
all 1488
all 1489
all 1490
all 1491
all 1486
all 1493
all 1494
all 1495
imp 1205 1318
imp 1497 89
imp 1498 89
imp 232 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
all 1508
imp 740 1302
all 1510
all 1511
imp 1512 834
imp 1513 89
imp 1514 89
imp 232 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
hyp
spec 892 112 1527
spec 1526 17 1528
= 5 112
imp 1281 1284
imp 1282 1284
= 169 780
imp 1533 89
all 1534
imp 1535 89
imp 1536 1302
all 1537
all 1538
s 576
* 1540 5
s 1541
= 722 1542
imp 1543 89
all 1544
imp 1545 89
* 1 1542
+ 1547 112
= 17 1548
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
imp 1546 1553
imp 1554 89
imp 1555 89
imp 1539 1556
imp 1557 89
imp 1558 89
imp 232 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
= 619 975
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 421 1572
imp 1573 89
imp 1574 89
imp 1567 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 550 1580
imp 1276 1581
imp 1582 89
imp 1532 1583
imp 1584 89
imp 1585 89
imp 1531 1586
imp 1587 89
imp 1281 907
imp 1049 1302
all 1590
all 1591
imp 1592 1068
imp 1593 89
imp 1594 89
imp 232 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 1575
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 550 1608
imp 1276 1609
imp 1610 89
imp 1428 1611
imp 1612 89
imp 1613 89
imp 1589 1614
imp 1615 89
+ 569 1
= 1617 51
imp 1618 89
all 1619
imp 1620 89
imp 1621 1282
= 217 569
imp 1623 89
all 1624
imp 1625 89
v n11
* 5 1627
s 1628
+ 1629 1
= 1630 258
imp 1631 89
all 1632
imp 1633 89
+ 263 1628
= 127 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1634 1640
imp 1641 89
imp 251 1642
imp 1202 1643
all 1644
all 1645
imp 1646 1318
imp 1647 89
imp 1648 89
imp 232 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
= 1334 815
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1333 1662
imp 1663 89
imp 1664 89
imp 1657 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 417 1670
imp 1626 1671
imp 1672 89
imp 1285 1673
imp 1674 89
imp 1675 89
imp 1622 1676
imp 1677 89
imp 1621 191
imp 1284 191
imp 740 1643
all 1681
all 1682
imp 1683 834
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
imp 1694 1665
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 417 1699
imp 1626 1700
imp 1701 89
imp 1680 1702
imp 1703 89
imp 1704 89
imp 1679 1705
imp 1706 89
= 17 1
imp 1707 1708
imp 1678 1709
+ 576 1
= 1711 51
imp 1712 89
all 1713
imp 1714 89
imp 1715 907
= 127 0
imp 1717 907
= 217 576
imp 1719 89
all 1720
imp 1721 89
v n12
* 5 1723
s 1724
+ 1725 1
= 1726 258
imp 1727 89
all 1728
imp 1729 89
+ 263 1724
= 127 1731
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
imp 1730 1736
imp 1737 89
imp 251 1738
imp 1049 1739
all 1740
all 1741
imp 1742 1068
imp 1743 89
imp 1744 89
imp 232 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
= 8 569
imp 1754 89
all 1755
imp 1756 89
+ 846 1
= 1758 909
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 1757 1763
imp 1764 89
imp 1765 89
imp 1753 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1263 1771
imp 1722 1772
imp 1773 89
imp 1718 1774
imp 1775 89
imp 1776 89
imp 1716 1777
imp 1778 89
imp 1715 191
imp 1717 191
imp 740 1739
all 1782
all 1783
imp 1784 834
imp 1785 89
imp 1786 89
imp 232 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1795 1766
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 1263 1800
imp 1722 1801
imp 1802 89
imp 1781 1803
imp 1804 89
imp 1805 89
imp 1780 1806
imp 1807 89
imp 1808 104
imp 1779 1809
all 1810
+ 747 1
= 1812 51
imp 1813 89
all 1814
imp 1815 89
imp 1816 907
= 217 747
imp 1818 89
all 1819
imp 1820 89
v n13
* 5 1822
s 1823
+ 1824 1
= 1825 258
imp 1826 89
all 1827
imp 1828 89
+ 263 1823
= 127 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 1829 1835
imp 1836 89
imp 251 1837
imp 1049 1838
all 1839
all 1840
imp 1841 1068
imp 1842 89
imp 1843 89
imp 232 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
= 619 1122
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
imp 421 1857
imp 1858 89
imp 1859 89
imp 1852 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 550 1865
imp 1821 1866
imp 1867 89
imp 1428 1868
imp 1869 89
imp 1870 89
imp 1817 1871
imp 1872 89
imp 1816 191
imp 740 1838
all 1875
all 1876
imp 1877 834
imp 1878 89
imp 1879 89
imp 232 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 1860
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 550 1893
imp 1821 1894
imp 1895 89
imp 1455 1896
imp 1897 89
imp 1898 89
imp 1874 1899
imp 1900 89
imp 1901 104
imp 1873 1902
all 1903
all 1904
spec 1473 127 1527
spec 1905 17 1906
spec 1811 5 1907
spec 1710 112 1908
mp 1616 1909 1527
= 722 253
imp 1911 89
all 1912
imp 1913 89
imp 1621 1717
imp 1284 1717
= 169 1286
imp 1917 89
all 1918
imp 1919 89
imp 1920 1643
all 1921
all 1922
s 747
* 1924 5
s 1925
= 722 1926
imp 1927 89
all 1928
imp 1929 89
* 1 1926
+ 1931 112
= 17 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1930 1937
imp 1938 89
imp 1939 89
imp 1923 1940
imp 1941 89
imp 1942 89
imp 232 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1951 1665
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 417 1956
imp 1626 1957
imp 1958 89
imp 1916 1959
imp 1960 89
imp 1961 89
imp 1915 1962
imp 1963 89
imp 1571 1964
imp 421 1965
imp 1567 1966
imp 1661 1779
imp 1333 1968
imp 1694 1969
all 1970
= 722 909
imp 1972 89
all 1973
imp 1974 89
imp 1975 1873
imp 337 1976
imp 1795 1977
all 1978
all 1979
spec 1495 127 1527
spec 1980 17 1981
spec 1971 112 1982
spec 1967 1 1983
mp 1507 1984 1527
imp 1567 421
spec 1986 1 1527
mp 1507 1987 1527
mp 337 1985 1988
+ 747 51
= 169 1990
imp 1991 89
all 1992
imp 1993 89
imp 1994 1137
all 1995
all 1996
* 112 576
s 1998
+ 1999 1
+ 569 51
s 2001
* 2002 5
s 2003
= 2000 2004
imp 2005 89
all 2006
imp 2007 89
* 1 2004
+ 2009 1998
= 17 2010
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
imp 2008 2015
imp 2016 89
imp 2017 89
imp 1997 2018
imp 2019 89
imp 2020 89
imp 232 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
+ 780 51
= 169 2030
imp 2031 89
all 2032
imp 2033 89
imp 2034 1302
all 2035
all 2036
+ 576 51
s 2038
* 2039 5
s 2040
= 722 2041
imp 2042 89
all 2043
imp 2044 89
* 1 2041
+ 2046 112
= 17 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2045 2052
imp 2053 89
imp 2054 89
imp 2037 2055
imp 2056 89
imp 2057 89
imp 232 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 1363
* 1 127
spec 2067 2068 1527
imp 568 1302
all 2070
all 2071
* 127 747
s 2073
+ 2074 1
* 356 5
s 2076
= 2075 2077
imp 2078 89
all 2079
imp 2080 89
* 1 2077
+ 2082 2073
= 17 2083
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
imp 2081 2088
imp 2089 89
imp 2090 89
imp 2072 2091
imp 2092 89
imp 2093 89
imp 232 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
+ 112 51
= 618 1
+ 51 112
+ 127 51
= 1 2106
+ 1 127
= 128 2108
spec 15 112 1527
spec 2109 51 2110
refl 2103
law 2112
subst 2107 2103 2105 2111 2113
= 2106 1
+ 112 0
s 2116
+ 127 0
s 2118
= 2119 193
add0 112
law 2121
refl 2117
law 2123
subst 2120 2116 112 2122 2124
addS 112 0
law 2126
subst 2115 2117 356 2125 2127
subst 2107 2103 356 2128 2113
subst 2104 2103 2105 2111 2129
subst 2104 2105 2103 2114 2130
s 780
= 169 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 1302
all 2137
all 2138
* 112 747
s 2140
+ 2141 1
s 1540
* 2143 5
s 2144
= 2142 2145
imp 2146 89
all 2147
imp 2148 89
* 1 2145
+ 2150 2140
= 17 2151
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
imp 2149 2156
imp 2157 89
imp 2158 89
imp 2139 2159
imp 2160 89
imp 2161 89
imp 232 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 1567 2170
imp 850 1643
all 2172
all 2173
* 112 780
s 2175
+ 2176 1
= 2177 859
imp 2178 89
all 2179
imp 2180 89
+ 864 2175
= 17 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 2181 2187
imp 2188 89
imp 2189 89
imp 2174 2190
imp 2191 89
imp 2192 89
imp 232 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 1694 2201
all 2202
spec 887 127 1527
spec 2203 112 2204
spec 2171 1 2205
mp 1507 2206 1527
subst 2102 356 2103 2131 2207
mp 2029 2069 2208
mp 1914 1989 2209
mp 1588 1910 2210
mp 1530 1527 2211
intro 2212
gen 2213
mp 1509 1529 2214
intro 2215
dne 2216
intro 2217
gen 2218
intro 2219
intro 2220
gen 2221
gen 2222
gen 2223
intro 2224
imp 1436 1355
imp 421 2226
imp 1246 2227
imp 417 2228
imp 1276 2229
imp 1621 907
imp 1049 1643
all 2232
all 2233
imp 2234 1068
imp 2235 89
imp 2236 89
imp 232 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
= 1758 815
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
imp 1757 2250
imp 2251 89
imp 2252 89
imp 2245 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 1263 2258
imp 1626 2259
imp 2260 89
imp 1718 2261
imp 2262 89
imp 2263 89
imp 2231 2264
imp 2265 89
imp 1338 2266
imp 1333 2267
imp 1523 2268
imp 1263 2269
imp 1626 2270
all 2271
= 722 815
imp 2273 89
all 2274
imp 2275 89
= 619 909
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
imp 421 2281
imp 2282 89
imp 2283 89
imp 1753 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 550 2289
imp 1722 2290
imp 2291 89
imp 1428 2292
imp 2293 89
imp 2294 89
imp 1716 2295
imp 2296 89
imp 2276 2297
imp 337 2298
imp 1694 2299
imp 550 2300
imp 1722 2301
all 2302
all 2303
spec 1491 112 1527
spec 2304 17 2305
spec 2272 5 2306
spec 2230 1 2307
mp 1432 2308 1527
imp 108 302
imp 298 2310
all 2311
spec 125 51 1527
spec 2312 1 2313
spec 2311 17 2314
imp 1246 302
imp 1523 302
all 2317
spec 1258 112 1527
= 289 216
imp 2320 89
all 2321
imp 2322 89
= 217 5
imp 2324 89
all 2325
imp 2326 89
imp 2327 302
imp 2323 2328
spec 2312 216 2313
spec 2329 112 2330
spec 102 51 1527
mp 2323 2331 2332
mp 1432 2333 1527
mp 417 2319 2334
spec 2318 5 2335
spec 2316 1 2336
mp 938 2337 1527
mp 302 2315 2338
mp 337 2339 1527
mp 550 2309 2340
mp 938 2341 1527
mp 337 2342 1527
mp 943 2343 1527
intro 2344
imp 1436 1276
imp 421 2346
= 169 975
imp 2348 89
all 2349
imp 2350 89
imp 2351 1626
imp 204 2352
all 2353
spec 1482 112 1527
spec 2354 17 2355
spec 2347 1 2356
mp 337 2357 1527
mp 943 2358 1527
mp 1432 2345 2359
intro 2360
intro 2361
intro 2362
gen 2363
gen 2364
gen 2365
gen 2366
mp 1496 2225 2367
intro 2368
= 217 51
imp 2370 89
all 2371
imp 2372 89
spec 181 51 1527
= 1277 5
imp 2375 89
all 2376
imp 2377 89
imp 2378 2327
imp 1276 2379
imp 108 2327
imp 1384 2381
all 2382
spec 125 216 1527
spec 2383 112 2384
spec 2380 51 2385
mp 1432 2386 1527
mp 1426 2387 1527
mp 2373 2374 2388
intro 2389
dne 2390
intro 2391
mp 1427 1527 2392
spec 181 0 1527
= 113 0
imp 2395 89
all 2396
imp 2397 89
imp 692 302
imp 417 2399
spec 2312 17 2313
spec 2400 0 2401
mp 550 2402 1527
= 112 1
imp 2404 692
spec 110 17 1527
spec 2405 0 2406
mp 1282 2407 1527
mp 2398 2403 2408
mp 1388 2394 2409
intro 2410
dne 2411
intro 2412
mp 1428 1527 2413
spec 1443 1 1527
mp 938 1527 1527
mp 337 1527 1527
mp 943 2417 1527
intro 2418
mp 946 2416 2419
intro 2420
mp 949 2415 2421
intro 2422
intro 2423
intro 2424
mp 1447 2414 2425
intro 2426
mp 1450 2393 2427
intro 2428
intro 2429
intro 2430
intro 2431
intro 2432
intro 2433
gen 2434
gen 2435
gen 2436
gen 2437
mp 1492 2369 2438
intro 2439
imp 905 89
imp 692 89
= 7 127
imp 2443 89
all 2444
imp 2445 89
imp 2442 2446
spec 616 17 1527
spec 2447 51 2448
= 169 17
imp 2450 89
all 2451
imp 2452 89
spec 181 5 1527
+ 1393 1
= 2455 17
imp 2456 89
all 2457
imp 2458 89
* 17 127
= 722 2460
imp 2461 89
all 2462
imp 2463 89
+ 2460 1
= 2465 5
imp 2466 89
all 2467
imp 2468 89
= 722 5
imp 2470 89
all 2471
imp 2472 89
imp 2469 2473
imp 2464 2474
= 619 17
imp 2476 89
all 2477
imp 2478 89
imp 108 1363
imp 2479 2480
all 2481
* 1 17
spec 125 6 1527
spec 2482 2483 2484
spec 2475 5 2485
mp 1478 2486 1527
= 2455 5
imp 2488 89
all 2489
imp 2490 89
= 2465 17
imp 2492 89
all 2493
imp 2494 89
imp 108 2469
imp 2495 2496
+ 854 1
= 2498 17
imp 2499 89
all 2500
imp 2501 89
= 2498 5
imp 2503 89
all 2504
imp 2505 89
imp 108 2506
imp 2502 2507
all 2508
spec 125 2483 1527
spec 2509 1 2510
spec 2497 5 2511
= 2455 1393
imp 2513 89
all 2514
imp 2515 89
= 2465 2460
imp 2517 89
all 2518
imp 2519 89
imp 2469 2469
imp 2520 2521
spec 2509 2483 2510
spec 2522 1 2523
= 2483 2483
= 1393 1
imp 2526 2469
spec 110 2483 1527
spec 2527 2483 2528
refl 2483
law 2530
mp 2525 2529 2531
mp 2516 2524 2532
* 5 51
+ 2534 1
= 2535 5
imp 2536 89
all 2537
imp 2538 89
= 2455 2534
imp 2540 89
all 2541
imp 2542 89
* 17 51
= 2465 2544
imp 2545 89
all 2546
imp 2547 89
+ 2544 1
= 2549 5
imp 2550 89
all 2551
imp 2552 89
imp 2553 2469
imp 2548 2554
spec 2509 52 2510
spec 2555 1 2556
= 25 17
imp 2558 89
all 2559
imp 2560 89
= 2465 69
imp 2562 89
all 2563
imp 2564 89
imp 692 2565
imp 2561 2566
= 113 112
imp 2568 89
all 2569
imp 2570 89
+ 406 1
= 2572 148
imp 2573 89
all 2574
imp 2575 89
imp 108 2576
imp 2571 2577
all 2578
spec 157 1 1527
spec 156 1 2580
spec 2579 17 2581
spec 2567 51 2582
spec 92 1 1527
mp 92 2583 2584
mp 905 2585 1527
mp 2543 2557 2586
= 2534 1
imp 2588 2553
spec 110 52 1527
spec 2589 1 2590
spec 53 1 1527
mp 53 2591 2592
mp 2539 2587 2593
mp 2491 2533 2594
mp 2491 2512 2595
mp 204 2596 1527
mp 2459 2487 2597
mp 2453 2454 2598
intro 2599
mp 2441 2449 2600
intro 2601
intro 2602
gen 2603
gen 2604
gen 2605
mp 1483 2440 2606
intro 2607
imp 1426 89
imp 1282 89
imp 337 1708
imp 121 2611
spec 214 5 1527
spec 2612 1 2613
imp 436 89
spec 896 1 1527
spec 895 5 2616
imp 1281 191
imp 1523 1342
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 417 2623
imp 1276 2624
imp 2625 89
imp 1680 2626
imp 2627 89
imp 2628 89
imp 2618 2629
imp 2630 89
imp 2631 2623
imp 417 2632
imp 1276 2633
imp 2276 89
imp 337 2635
imp 2636 89
imp 2637 89
imp 1694 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 298 2643
imp 1626 2644
imp 2645 89
imp 908 2646
imp 2647 89
imp 2648 89
imp 1679 2649
imp 2650 89
imp 2651 2643
imp 298 2652
imp 1626 2653
all 2654
spec 965 112 1527
spec 2655 17 2656
spec 2634 5 2657
mp 1432 2658 1527
mp 550 2659 1527
mp 1453 2660 1527
= 619 127
imp 2662 89
all 2663
imp 2664 89
spec 181 112 1527
= 1334 17
imp 2667 89
all 2668
imp 2669 89
= 1334 5
imp 2671 89
all 2672
imp 2673 89
imp 108 2674
imp 2670 2675
= 1758 17
imp 2677 89
all 2678
imp 2679 89
= 1758 5
imp 2681 89
all 2682
imp 2683 89
imp 108 2684
imp 2680 2685
all 2686
spec 125 356 1527
spec 2687 1 2688
spec 2676 112 2689
imp 1284 907
imp 1603 1342
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 417 2696
imp 1276 2697
imp 2698 89
imp 2691 2699
imp 2700 89
imp 2701 89
imp 1589 2702
imp 2703 89
imp 1717 1282
imp 1657 2253
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 1263 2710
imp 1626 2711
imp 2712 89
imp 2705 2713
imp 2714 89
imp 2715 89
imp 1622 2716
imp 2717 89
= 722 127
imp 2719 89
all 2720
imp 2721 89
imp 1329 2674
imp 2722 2723
imp 2718 2724
imp 1263 2725
imp 1626 2726
= 289 569
imp 2728 89
all 2729
imp 2730 89
imp 1715 1284
= 252 0
imp 2733 1284
imp 1536 1739
all 2735
all 2736
imp 2737 1556
imp 2738 89
imp 2739 89
imp 232 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
= 8 576
imp 2749 89
all 2750
imp 2751 89
+ 1540 1
= 2753 909
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
imp 2752 2758
imp 2759 89
imp 2760 89
imp 2748 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2731 2766
imp 1722 2767
imp 2768 89
imp 2734 2769
imp 2770 89
imp 2771 89
imp 2732 2772
imp 2773 89
imp 1694 2684
imp 2479 2775
imp 2774 2776
imp 2731 2777
imp 1722 2778
all 2779
= 289 576
imp 2781 89
all 2782
imp 2783 89
imp 1816 1282
= 569 0
imp 2786 1282
imp 1202 1838
all 2788
all 2789
imp 2790 1318
imp 2791 89
imp 2792 89
imp 232 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
= 8 747
imp 2802 89
all 2803
imp 2804 89
+ 1924 1
= 2806 1122
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
imp 2805 2811
imp 2812 89
imp 2813 89
imp 2801 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 2784 2819
imp 1821 2820
imp 2821 89
imp 2787 2822
imp 2823 89
imp 2824 89
imp 2785 2825
imp 2826 89
= 2753 5
imp 2828 89
all 2829
imp 2830 89
imp 1795 2831
imp 1359 2832
imp 2827 2833
imp 2784 2834
imp 1821 2835
all 2836
all 2837
= 217 780
imp 2839 89
all 2840
imp 2841 89
+ 780 1
= 2843 51
imp 2844 89
all 2845
imp 2846 89
imp 2847 1282
v n14
* 5 2849
s 2850
+ 2851 1
= 2852 258
imp 2853 89
all 2854
imp 2855 89
+ 263 2850
= 127 2857
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
imp 2856 2862
imp 2863 89
imp 251 2864
imp 1202 2865
all 2866
all 2867
imp 2868 1318
imp 2869 89
imp 2870 89
imp 232 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
= 1334 1287
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 1333 2884
imp 2885 89
imp 2886 89
imp 2879 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 417 2892
imp 2842 2893
imp 2894 89
imp 1285 2895
imp 2896 89
imp 2897 89
imp 2848 2898
imp 2899 89
imp 1888 1363
imp 1359 2901
imp 2900 2902
imp 417 2903
imp 2842 2904
all 2905
all 2906
all 2907
spec 1372 127 1527
spec 2908 112 2909
spec 2838 5 2910
spec 2780 17 2911
spec 2727 1 2912
mp 1276 2913 1527
mp 417 2914 1527
mp 2704 2915 1527
mp 797 2916 1527
mp 1246 2917 1527
mp 1363 2690 2918
mp 421 2919 1527
mp 2665 2666 2920
intro 2921
mp 1436 1527 1527
intro 2923
intro 2924
mp 1438 1527 2925
intro 2926
dne 2927
mp 1436 2922 2928
intro 2929
mp 421 1527 1527
intro 2931
intro 2932
mp 1438 1527 2933
intro 2934
dne 2935
mp 421 2930 2936
intro 2937
mp 1439 1527 1527
intro 2939
intro 2940
mp 1441 1527 2941
intro 2942
dne 2943
mp 1439 2938 2944
intro 2945
mp 1246 1527 1527
intro 2947
intro 2948
mp 1441 1527 2949
intro 2950
dne 2951
mp 1246 2946 2952
intro 2953
mp 1442 2954 1527
mp 89 1527 2955
intro 2956
gen 2957
mp 1444 2661 2958
intro 2959
dne 2960
intro 2961
mp 2615 2617 2962
mp 108 2614 2963
imp 2473 89
imp 2965 337
spec 896 5 1527
spec 2966 1 2967
spec 2634 1 2657
mp 1432 2969 1527
mp 550 2970 1527
mp 1468 2971 1527
imp 1621 1284
imp 1717 1284
imp 1536 1643
all 2975
all 2976
imp 2977 1556
imp 2978 89
imp 2979 89
imp 232 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 2253
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 1263 2993
imp 1626 2994
imp 2995 89
imp 2974 2996
imp 2997 89
imp 2998 89
imp 2973 2999
imp 3000 89
= 619 112
imp 3002 89
all 3003
imp 3004 89
imp 1603 2674
imp 3005 3006
imp 3001 3007
imp 1263 3008
imp 1626 3009
imp 1715 1717
imp 2733 1717
imp 1920 1739
all 3013
all 3014
imp 3015 1940
imp 3016 89
imp 3017 89
imp 232 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 2761
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 2731 3031
imp 1722 3032
imp 3033 89
imp 3012 3034
imp 3035 89
imp 3036 89
imp 3011 3037
imp 3038 89
imp 2670 2775
imp 3039 3040
imp 2731 3041
imp 1722 3042
all 3043
spec 2838 17 2910
spec 3044 5 3045
spec 3010 1 3046
mp 1276 3047 1527
mp 417 3048 1527
mp 1355 3049 1527
mp 1359 3050 1527
mp 1151 3051 1527
mp 1363 2690 3052
mp 421 3053 1527
mp 2665 2666 3054
intro 3055
mp 1436 3056 2928
intro 3057
mp 421 3058 2936
intro 3059
mp 1456 1527 2941
intro 3061
dne 3062
mp 1439 3060 3063
intro 3064
mp 1151 1527 1527
intro 3066
intro 3067
mp 1456 1527 3068
intro 3069
dne 3070
mp 1151 3065 3071
intro 3072
mp 1457 3073 1527
mp 89 1527 3074
intro 3075
gen 3076
mp 1459 2972 3077
intro 3078
dne 3079
intro 3080
mp 894 2968 3081
mp 204 2964 3082
intro 3083
= 0 17
imp 3085 89
= 2 112
imp 3087 89
all 3088
imp 3089 89
= 0 1
imp 3091 89
imp 3092 302
imp 97 3093
spec 210 0 1527
spec 3094 17 3095
spec 97 17 1527
mp 3090 3096 3097
refl 0
law 3099
subst 191 0 17 1527 3100
mp 1282 1527 3101
intro 3102
mp 3086 3098 3103
mp 550 3084 3104
intro 3105
imp 2378 89
= 7 252
imp 3108 89
all 3109
imp 3110 89
imp 3107 3111
spec 616 112 1527
spec 3112 51 3113
mp 2609 3114 1527
mp 1432 3106 3115
mp 104 1527 3116
intro 3117
= 1 5
= 289 253
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
imp 1392 3124
imp 3125 89
imp 3126 89
imp 1151 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 1388 3132
imp 1432 3133
imp 3134 89
imp 1380 3135
imp 3136 89
imp 3137 89
imp 1454 3138
imp 3139 89
= 289 975
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 1392 3145
imp 3146 89
imp 3147 89
imp 1523 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 1388 3153
imp 1276 3154
imp 3155 89
imp 1380 3156
imp 3157 89
imp 3158 89
imp 2618 3159
imp 3160 89
imp 3161 191
spec 1416 112 1527
spec 3162 1 3163
imp 191 907
imp 2351 89
imp 204 3166
imp 3167 89
imp 3168 89
imp 1603 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 302 3174
imp 1276 3175
imp 3176 89
imp 3165 3177
imp 3178 89
imp 3179 89
imp 1589 3180
imp 3181 89
subst 3182 17 0 1527 1527
mp 3140 3164 3183
refl 1
law 3185
subst 3119 1 0 3184 3186
imp 1379 907
imp 1246 3127
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 1388 3193
imp 1432 3194
imp 3195 89
imp 3188 3196
imp 3197 89
imp 3198 89
imp 1427 3199
imp 3200 89
spec 3162 5 3163
imp 191 1282
imp 1329 3169
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 302 3208
imp 1276 3209
imp 3210 89
imp 3203 3211
imp 3212 89
imp 3213 89
imp 1283 3214
imp 3215 89
subst 3216 17 0 1527 1527
mp 3201 3202 3217
subst 1708 0 1 3187 3218
mp 104 1527 3219
intro 3220
mp 2610 3118 3221
intro 3222
dne 3223
mp 104 1527 3224
intro 3225
imp 2631 191
imp 1281 3227
imp 2651 191
imp 1621 3229
all 3230
spec 1421 112 1527
spec 3231 17 3232
spec 3228 1 3233
mp 1426 3234 1527
mp 1468 3235 1527
subst 3119 1 0 3236 3186
spec 3228 5 3233
mp 1426 3238 1527
mp 1453 3239 1527
subst 1708 0 1 3237 3240
mp 104 1527 3241
intro 3242
mp 2609 3226 3243
intro 3244
dne 3245
intro 3246
intro 3247
gen 3248
gen 3249
gen 3250
gen 3251
mp 1474 2608 3252
intro 3253
mp 906 1527 1527
intro 3255
intro 3256
mp 959 1527 3257
intro 3258
dne 3259
mp 905 3260 1527
intro 3261
intro 3262
gen 3263
gen 3264
gen 3265
mp 1422 3254 3266
intro 3267
mp 1411 1527 1527
intro 3269
intro 3270
mp 1413 1527 3271
intro 3272
dne 3273
mp 1380 1527 1527
intro 3275
intro 3276
mp 1410 3274 3277
intro 3278
dne 3279
mp 1379 3280 3100
intro 3281
gen 3282
gen 3283
mp 1417 3268 3284
intro 3285
imp 1694 2253
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 1263 3291
imp 1626 3292
imp 3293 89
imp 1781 3294
imp 3295 89
imp 3296 89
imp 1679 3297
imp 3298 89
imp 3299 3291
imp 1263 3300
imp 1626 3301
imp 1975 89
imp 337 3303
imp 3304 89
imp 3305 89
imp 1795 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 298 3311
imp 1722 3312
imp 3313 89
imp 908 3314
imp 3315 89
imp 3316 89
imp 1780 3317
imp 3318 89
imp 3319 3311
imp 298 3320
imp 1722 3321
all 3322
spec 965 127 1527
spec 3323 112 3324
spec 3302 17 3325
mp 1276 3326 1527
mp 417 3327 1527
mp 1355 3328 1527
+ 975 1
= 3330 17
imp 3331 89
all 3332
imp 3333 89
* 17 576
= 1758 3335
imp 3336 89
all 3337
imp 3338 89
+ 3335 1
= 3340 5
imp 3341 89
all 3342
imp 3343 89
imp 3344 2684
imp 3339 3345
= 2753 17
imp 3347 89
all 3348
imp 3349 89
imp 108 2831
imp 3350 3351
all 3352
* 1 252
spec 125 618 1527
spec 3353 3354 3355
spec 3346 5 3356
mp 1338 3357 1527
imp 1592 1104
imp 3359 89
imp 3360 89
imp 232 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
= 169 1924
imp 3370 89
all 3371
imp 3372 89
imp 3373 1302
all 3374
all 3375
s 846
* 3377 5
s 3378
= 2142 3379
imp 3380 89
all 3381
imp 3382 89
* 1 3379
+ 3384 2140
= 17 3385
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
imp 3383 3390
imp 3391 89
imp 3392 89
imp 3376 3393
imp 3394 89
imp 3395 89
imp 232 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
= 1334 127
imp 3405 89
all 3406
imp 3407 89
imp 2136 1643
all 3409
all 3410
* 127 780
s 3412
+ 3413 1
= 3414 2145
imp 3415 89
all 3416
imp 3417 89
+ 2150 3412
= 17 3419
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
imp 3418 3424
imp 3425 89
imp 3426 89
imp 3411 3427
imp 3428 89
imp 3429 89
imp 232 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 1657 3344
imp 3438 3439
imp 3408 3440
imp 2784 3441
= 289 747
imp 3443 89
all 3444
imp 3445 89
= 1758 252
imp 3447 89
all 3448
imp 3449 89
s 1286
= 169 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 1739
all 3456
all 3457
s 1924
* 3459 5
s 3460
= 619 3461
imp 3462 89
all 3463
imp 3464 89
* 1 3461
+ 3466 127
= 17 3467
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
imp 3465 3472
imp 3473 89
imp 3474 89
imp 3458 3475
imp 3476 89
imp 3477 89
imp 232 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 2748 108
imp 3486 3487
imp 3450 3488
imp 3446 3489
all 3490
= 289 780
imp 3492 89
all 3493
imp 3494 89
= 2753 112
imp 3496 89
all 3497
imp 3498 89
s 1627
= 169 3500
imp 3501 89
all 3502
imp 3503 89
imp 3504 1838
all 3505
all 3506
s 2132
* 3508 5
s 3509
= 619 3510
imp 3511 89
all 3512
imp 3513 89
* 1 3510
+ 3515 127
= 17 3516
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
imp 3514 3521
imp 3522 89
imp 3523 89
imp 3507 3524
imp 3525 89
imp 3526 89
imp 232 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 1852 108
imp 3535 3536
imp 3499 3537
imp 3495 3538
all 3539
all 3540
= 289 1286
imp 3542 89
all 3543
imp 3544 89
imp 2868 1221
imp 3546 89
imp 3547 89
imp 232 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 1049 2865
all 3557
all 3558
imp 3559 1068
imp 3560 89
imp 3561 89
imp 232 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 108
imp 3556 3571
imp 132 3572
imp 3545 3573
all 3574
all 3575
all 3576
spec 1271 252 1527
spec 3577 356 3578
spec 3541 17 3579
spec 3491 3354 3580
spec 3442 5 3581
spec 2329 252 2330
mp 2323 3583 2332
mp 1626 3584 1527
mp 2731 3582 3585
mp 3005 3586 1527
= 2177 2145
imp 3588 89
all 3589
imp 3590 89
+ 2150 2175
= 17 3592
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 3591 3597
imp 3598 89
imp 3599 89
imp 3411 3600
imp 3601 89
imp 3602 89
imp 232 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 2988 3611
imp 850 1739
all 3613
all 3614
* 112 1286
s 3616
+ 3617 1
= 3618 859
imp 3619 89
all 3620
imp 3621 89
+ 864 3616
= 17 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3622 3628
imp 3629 89
imp 3630 89
imp 3615 3631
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
imp 1795 3642
all 3643
spec 887 252 1527
spec 3644 112 3645
spec 3612 1 3646
mp 1329 3647 1527
mp 3404 3587 3648
mp 3369 3649 1527
mp 3334 3358 3650
intro 3651
mp 1338 1527 1527
intro 3653
intro 3654
mp 1340 1527 3655
intro 3656
dne 3657
mp 1338 3652 3658
intro 3659
mp 1333 1527 1527
intro 3661
intro 3662
mp 1340 1527 3663
intro 3664
dne 3665
mp 1333 3660 3666
intro 3667
mp 1341 1527 1527
intro 3669
intro 3670
mp 1343 1527 3671
intro 3672
dne 3673
mp 1341 3668 3674
intro 3675
mp 1329 1527 1527
intro 3677
intro 3678
mp 1343 1527 3679
intro 3680
dne 3681
mp 1329 3676 3682
intro 3683
mp 1344 3684 1527
mp 2670 1527 3685
intro 3686
gen 3687
mp 1346 3329 3688
intro 3689
dne 3690
intro 3691
intro 3692
intro 3693
intro 3694
intro 3695
gen 3696
gen 3697
gen 3698
gen 3699
gen 3700
mp 1373 3286 3701
intro 3702
= 311 5
imp 3704 89
all 3705
imp 3706 89
imp 192 121
imp 3707 3708
spec 973 5 1527
spec 3709 1 3710
= 1277 127
imp 3712 89
all 3713
imp 3714 89
= 1334 1542
imp 3716 89
all 3717
imp 3718 89
+ 1547 252
= 17 3720
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 3719 3725
imp 3726 89
imp 3727 89
imp 1539 3728
imp 3729 89
imp 3730 89
imp 232 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 1329 3707
imp 3739 3740
imp 3715 3741
= 1617 252
imp 3743 89
all 3744
imp 3745 89
= 619 1926
imp 3747 89
all 3748
imp 3749 89
+ 1931 127
= 17 3751
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
imp 3750 3756
imp 3757 89
imp 3758 89
imp 1923 3759
imp 3760 89
imp 3761 89
imp 232 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 2988 970
imp 3770 3771
imp 3746 3772
all 3773
= 1711 112
imp 3775 89
all 3776
imp 3777 89
= 169 1627
imp 3779 89
all 3780
imp 3781 89
imp 3782 1739
all 3783
all 3784
* 2132 5
s 3786
= 619 3787
imp 3788 89
all 3789
imp 3790 89
* 1 3787
+ 3792 127
= 17 3793
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
imp 3791 3798
imp 3799 89
imp 3800 89
imp 3785 3801
imp 3802 89
imp 3803 89
imp 232 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 1753 970
imp 3812 3813
imp 3778 3814
all 3815
all 3816
imp 2790 1221
imp 3818 89
imp 3819 89
imp 232 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 1852 970
imp 3828 3829
imp 132 3830
all 3831
all 3832
all 3833
spec 1253 127 1527
spec 3834 112 3835
spec 3817 17 3836
spec 3774 5 3837
spec 3742 1 3838
mp 132 3839 1527
mp 1232 3840 1527
mp 1246 3841 1527
mp 970 3711 3842
imp 302 3092
spec 189 0 1527
spec 3844 1 3845
imp 1329 302
imp 1694 302
all 3848
spec 1258 127 1527
mp 1263 3850 1527
spec 3849 17 3851
spec 3847 1 3852
mp 1246 3853 1527
mp 302 3846 3854
subst 3119 1 0 1527 3186
mp 3091 3855 3856
intro 3857
mp 192 3843 3858
intro 3859
intro 3860
intro 3861
intro 3862
gen 3863
gen 3864
gen 3865
gen 3866
gen 3867
mp 1272 3703 3868
intro 3869
imp 1045 302
all 3871
imp 1256 3872
all 3873
imp 1017 302
all 3875
ind 1256
imp 236 830
all 3878
all 3879
imp 3880 1006
imp 3881 89
imp 3882 89
imp 232 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3891 1018
spec 1020 5 1527
spec 3892 1 3893
mp 1017 3894 1527
subst 3119 1 51 3895 3186
spec 92 51 1527
subst 302 51 1 3896 3897
intro 3898
gen 3899
mp 3876 3877 3900
= 169 1540
imp 3902 89
all 3903
imp 3904 89
imp 3905 924
all 3906
all 3907
s 620
* 3909 5
s 3910
= 722 3911
imp 3912 89
all 3913
imp 3914 89
* 1 3911
+ 3916 112
= 17 3917
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
imp 3915 3922
imp 3923 89
imp 3924 89
imp 3908 3925
imp 3926 89
imp 3927 89
imp 232 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
= 5 2068
imp 3937 89
imp 1507 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3936 3943
imp 850 1137
all 3945
all 3946
imp 3947 1034
imp 3948 89
imp 3949 89
imp 232 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
= 5 3354
imp 3959 89
imp 1603 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3958 3965
all 3966
spec 1090 17 1527
spec 3967 5 3968
spec 3944 1 3969
mp 1045 3970 1527
= 1 17
mp 1081 1527 1527
intro 3973
intro 3974
mp 1083 1527 3975
intro 3976
dne 3977
refl 5
law 3979
subst 3972 5 1080 3978 3980
spec 309 1 1527
spec 308 112 3982
imp 1507 302
spec 3984 1 1527
mp 1079 1527 1527
intro 3986
intro 3987
mp 1083 1527 3988
intro 3989
dne 3990
mp 1079 3985 3991
mp 302 3983 3992
mp 417 3993 1527
subst 302 1080 5 3981 3994
mp 298 1527 3995
intro 3996
gen 3997
mp 1086 3971 3998
intro 3999
dne 4000
intro 4001
gen 4002
intro 4003
gen 4004
mp 3874 3901 4005
intro 4006
gen 4007
mp 1259 3870 4008
intro 4009
imp 1694 89
all 4011
imp 1795 89
all 4013
imp 4014 89
spec 892 252 1527
spec 4015 1 4016
* 127 1
= 4018 112
imp 4019 89
all 4020
imp 4021 89
* 252 1
= 4023 5
imp 4024 89
all 4025
imp 4026 89
imp 2977 3728
imp 4028 89
imp 4029 89
imp 232 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
* 569 112
s 4039
+ 4040 1
= 4041 1542
imp 4042 89
all 4043
imp 4044 89
+ 1547 4039
= 17 4046
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 4045 4051
imp 4052 89
imp 4053 89
imp 2977 4054
imp 4055 89
imp 4056 89
imp 232 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
* 576 127
s 4066
+ 4067 1
= 4068 1926
imp 4069 89
all 4070
imp 4071 89
+ 1931 4066
= 17 4073
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 4072 4078
imp 4079 89
imp 4080 89
imp 3015 4081
imp 4082 89
imp 4083 89
imp 232 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
* 127 5
= 4093 1
imp 3026 4094
imp 4092 4095
imp 3782 1838
all 4097
all 4098
imp 4099 3801
imp 4100 89
imp 4101 89
imp 232 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
= 722 3787
imp 4111 89
all 4112
imp 4113 89
+ 3792 112
= 17 4115
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
imp 4114 4120
imp 4121 89
imp 4122 89
imp 4099 4123
imp 4124 89
imp 4125 89
imp 232 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 104
imp 4110 4135
all 4136
imp 3559 1104
imp 4138 89
imp 4139 89
imp 232 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 3570 104
imp 4148 4149
all 4150
all 4151
spec 1120 569 1527
spec 4152 127 4153
spec 4137 311 4154
spec 4096 17 4155
imp 568 1739
all 4157
all 4158
= 4068 2077
imp 4160 89
all 4161
imp 4162 89
+ 2082 4066
= 17 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4163 4169
imp 4170 89
imp 4171 89
imp 4159 4172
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
+ 1627 576
= 169 4184
imp 4185 89
all 4186
imp 4187 89
imp 4188 1739
all 4189
all 4190
* 576 112
s 4192
+ 4193 1
+ 780 252
s 4195
* 4196 5
s 4197
= 4194 4198
imp 4199 89
all 4200
imp 4201 89
* 1 4198
+ 4203 4192
= 17 4204
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 4202 4209
imp 4210 89
imp 4211 89
imp 4191 4212
imp 4213 89
imp 4214 89
imp 232 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 1753 4223
+ 1723 569
= 169 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 1838
all 4230
all 4231
* 747 112
s 4233
+ 4234 1
+ 1286 127
s 4236
* 4237 5
s 4238
= 4235 4239
imp 4240 89
all 4241
imp 4242 89
* 1 4239
+ 4244 4233
= 17 4245
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
imp 4243 4250
imp 4251 89
imp 4252 89
imp 4232 4253
imp 4254 89
imp 4255 89
imp 232 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 1888 4264
all 4265
= 1758 1926
imp 4267 89
all 4268
imp 4269 89
+ 1931 569
= 17 4271
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 4270 4276
imp 4277 89
imp 4278 89
imp 1923 4279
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
imp 3785 4123
imp 4291 89
imp 4292 89
imp 232 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 740 2865
all 4302
all 4303
imp 4304 834
imp 4305 89
imp 4306 89
imp 232 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
+ 1822 569
= 169 4316
imp 4317 89
all 4318
imp 4319 89
imp 4320 2865
all 4321
all 4322
+ 1627 127
s 4324
* 4325 5
s 4326
= 1162 4327
imp 4328 89
all 4329
imp 4330 89
* 1 4327
+ 4332 1160
= 17 4333
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
imp 4331 4338
imp 4339 89
imp 4340 89
imp 4323 4341
imp 4342 89
imp 4343 89
imp 232 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4315 4352
all 4353
all 4354
imp 4301 4355
v n15
* 5 4357
s 4358
+ 4359 1
= 4360 258
imp 4361 89
all 4362
imp 4363 89
+ 263 4358
= 127 4365
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
imp 4364 4370
imp 4371 89
imp 251 4372
imp 740 4373
all 4374
all 4375
imp 4376 834
imp 4377 89
imp 4378 89
imp 232 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 1156 4373
all 4388
all 4389
imp 4390 1180
imp 4391 89
imp 4392 89
imp 232 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4387 4401
all 4402
all 4403
imp 1888 4404
all 4405
spec 1197 569 1527
spec 4406 252 4407
spec 4356 112 4408
mp 4290 4409 1527
spec 4266 5 4410
spec 4224 1 4411
mp 1694 4412 1527
subst 4183 532 127 1527 4413
mp 4065 4156 4414
mp 4038 4415 1527
= 311 311
= 4018 4093
imp 4418 89
spec 4419 1 1527
refl 311
law 4421
mp 4417 4420 4422
intro 4423
subst 4027 311 17 4416 4424
mp 4022 1527 4425
intro 4426
gen 4427
mp 4012 4017 4428
intro 4429
dne 4430
mp 315 1527 4431
intro 4432
gen 4433
mp 131 1527 4434
intro 4435
dne 4436
intro 4437
intro 4438
intro 4439
gen 4440
gen 4441
gen 4442
gen 4443
gen 4444
mp 1254 4010 4445
intro 4446
+ 747 846
= 169 4448
imp 4449 89
all 4450
imp 4451 89
imp 4452 1137
all 4453
all 4454
+ 569 618
s 4456
* 4457 5
s 4458
= 1162 4459
imp 4460 89
all 4461
imp 4462 89
* 1 4459
+ 4464 1160
= 17 4465
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
imp 4463 4470
imp 4471 89
imp 4472 89
imp 4455 4473
imp 4474 89
imp 4475 89
imp 232 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 3958 4484
all 4485
imp 1193 4486
all 4487
imp 236 924
all 4489
all 4490
imp 4491 1006
imp 4492 89
imp 4493 89
imp 232 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
+ 576 0
= 169 4503
imp 4504 89
all 4505
imp 4506 89
imp 4507 924
all 4508
all 4509
* 127 112
s 4511
+ 4512 1
+ 252 0
s 4514
* 4515 5
s 4516
= 4513 4517
imp 4518 89
all 4519
imp 4520 89
* 1 4517
+ 4522 4511
= 17 4523
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
imp 4521 4528
imp 4529 89
imp 4530 89
imp 4510 4531
imp 4532 89
imp 4533 89
imp 232 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4502 4542
all 4543
ind 1193
+ 747 0
= 169 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 1137
all 4551
all 4552
+ 569 0
s 4554
* 4555 5
s 4556
= 722 4557
imp 4558 89
all 4559
imp 4560 89
* 1 4557
+ 4562 112
= 17 4563
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
imp 4561 4568
imp 4569 89
imp 4570 89
imp 4553 4571
imp 4572 89
imp 4573 89
imp 232 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
= 1 69
= 70 17
imp 236 1137
all 4585
all 4586
imp 4587 1006
imp 4588 89
imp 4589 89
imp 232 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4598 1018
spec 1020 112 1527
spec 4599 1 4600
mp 4502 4601 1527
subst 3119 1 51 4602 3186
spec 53 5 1527
subst 4584 51 1 4603 4604
refl 59
law 4606
subst 4583 59 5 4605 4607
imp 568 1137
all 4609
all 4610
= 1334 2077
imp 4612 89
all 4613
imp 4614 89
+ 2082 252
= 17 4616
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
imp 4615 4621
imp 4622 89
imp 4623 89
imp 4611 4624
imp 4625 89
imp 4626 89
imp 232 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
+ 17 0
= 1 2116
add0 17
law 4638
refl 4636
law 4640
subst 4637 4636 17 4639 4641
subst 4635 17 4636 4642 1527
subst 4582 5 59 4608 4643
intro 4644
gen 4645
mp 4544 4545 4646
imp 3905 1302
all 4648
all 4649
imp 4650 3925
imp 4651 89
imp 4652 89
imp 232 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
* 1 569
= 5 4662
imp 4663 89
imp 1657 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4661 4669
imp 2174 1034
imp 4671 89
imp 4672 89
imp 232 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
* 1 576
= 5 4682
imp 4683 89
imp 1753 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4681 4689
all 4690
spec 1090 127 1527
spec 4691 5 4692
spec 4670 1 4693
mp 3958 4694 1527
+ 780 1540
= 169 4696
imp 4697 89
all 4698
imp 4699 89
imp 4700 1302
all 4701
all 4702
* 569 127
s 4704
+ 4705 1
+ 576 620
s 4707
* 4708 5
s 4709
= 4706 4710
imp 4711 89
all 4712
imp 4713 89
* 1 4710
+ 4715 4704
= 17 4716
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
imp 4714 4721
imp 4722 89
imp 4723 89
imp 4703 4724
imp 4725 89
imp 4726 89
imp 232 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
+ 1286 1924
= 169 4736
imp 4737 89
all 4738
imp 4739 89
imp 4740 1643
all 4741
all 4742
s 4448
* 4744 5
s 4745
= 722 4746
imp 4747 89
all 4748
imp 4749 89
* 1 4746
+ 4751 112
= 17 4752
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
imp 4750 4757
imp 4758 89
imp 4759 89
imp 4743 4760
imp 4761 89
imp 4762 89
imp 232 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
* 311 252
* 4093 569
= 4773 1
* 112 3354
* 127 975
= 4776 4018
subst 3972 5 3354 1527 3980
refl 4775
law 4779
subst 4777 3354 5 4778 4780
* 1 854
= 1 4776
= 4776 1
* 1080 252
* 939 1
* 5 4018
= 4786 4787
spec 86 1 1527
spec 85 112 4789
spec 4788 252 4790
= 4773 4662
= 4018 2068
spec 66 112 1527
spec 4793 1 4794
refl 4772
law 4796
subst 4792 311 1080 4795 4797
= 1 4773
* 4093 1
* 127 59
= 4800 4801
* 252 5
* 4803 1
* 252 59
= 4804 4805
all 4806
spec 86 112 1527
spec 4807 1 4808
spec 4802 252 4809
subst 4799 4772 4775 4810 4797
subst 4784 4772 4785 4798 4811
subst 4784 4785 4782 4791 4812
subst 4783 4775 4782 4813 4780
subst 4774 4785 4782 4791 4798
subst 4774 4782 4775 4814 4815
subst 4774 4775 148 4781 4816
imp 568 1643
all 4818
all 4819
* 4066 780
s 4821
+ 4822 1
= 4823 2077
imp 4824 89
all 4825
imp 4826 89
+ 2082 4821
= 17 4828
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 4827 4833
imp 4834 89
imp 4835 89
imp 4820 4836
imp 4837 89
imp 4838 89
imp 232 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
s 133
+ 127 168
+ 252 112
s 4850
= 4851 1
+ 17 127
+ 51 4853
+ 252 356
= 1 4855
= 4855 1
+ 51 17
+ 127 4858
+ 252 2105
= 4860 1
+ 51 133
+ 51 4850
= 4863 289
+ 1 252
= 1277 4865
spec 15 127 1527
spec 4866 17 4867
refl 4862
law 4869
subst 4864 133 4853 4868 4870
+ 252 289
+ 51 1277
= 4872 4873
+ 569 8
+ 5 1617
= 4875 4876
all 4877
spec 34 127 1527
spec 4878 51 4879
spec 4874 17 4880
subst 4861 4862 4854 4871 4881
= 4855 1277
= 356 1
+ 17 51
+ 1 112
= 113 4886
spec 15 17 1527
spec 4887 51 4888
= 1 2103
= 2103 1
s 4636
= 2117 193
refl 4892
law 4894
subst 4893 4636 17 4639 4895
addS 17 0
law 4897
subst 4891 4892 168 4896 4898
refl 4885
law 4900
subst 4890 4885 168 4899 4901
subst 4884 4885 4858 4889 4902
refl 4849
law 4904
subst 4883 168 4858 4903 4905
subst 4857 4859 4854 4882 4906
subst 4856 4849 4854 4907 4905
+ 4853 51
+ 112 252
+ 4910 51
= 4911 1
+ 51 127
+ 17 4913
+ 112 289
+ 51 113
= 4915 4916
+ 127 8
+ 5 128
= 4918 4919
all 4920
spec 34 17 1527
spec 4921 51 4922
spec 4917 127 4923
+ 17 2106
+ 252 51
+ 112 4926
= 4927 113
spec 4866 51 4867
refl 4925
law 4930
subst 4928 2106 4913 4929 4931
+ 4910 1
+ 112 1277
= 4933 4934
+ 127 5
+ 4936 1
= 4937 4918
all 4938
spec 23 17 1527
spec 4939 127 4940
spec 4935 51 4941
subst 4912 4925 4914 4932 4942
subst 4912 4914 4854 4924 4943
s 4853
= 1 4911
+ 4853 0
s 4947
+ 4910 0
s 4949
= 4950 193
add0 4853
law 4952
refl 4948
law 4954
subst 4951 4947 4853 4953 4955
addS 4853 0
law 4957
subst 4912 4948 4945 4956 4958
refl 4909
law 4960
subst 4946 4909 4945 4959 4961
= 4851 193
refl 4848
law 4964
subst 4963 133 4853 4868 4965
subst 4852 4945 4909 4962 4966
subst 4852 4909 4854 4944 4967
subst 4852 4854 4849 4908 4968
+ 780 576
= 169 4970
imp 4971 89
all 4972
imp 4973 89
imp 4974 1302
all 4975
all 4976
+ 576 252
s 4978
* 4979 5
s 4980
= 4041 4981
imp 4982 89
all 4983
imp 4984 89
* 1 4981
+ 4986 4039
= 17 4987
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
imp 4985 4992
imp 4993 89
imp 4994 89
imp 4977 4995
imp 4996 89
imp 4997 89
imp 232 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
+ 1286 747
= 169 5007
imp 5008 89
all 5009
imp 5010 89
imp 5011 1643
all 5012
all 5013
s 1152
* 5015 5
s 5016
= 722 5017
imp 5018 89
all 5019
imp 5020 89
* 1 5017
+ 5022 112
= 17 5023
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
imp 5021 5028
imp 5029 89
imp 5030 89
imp 5014 5031
imp 5032 89
imp 5033 89
imp 232 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
s 5007
= 169 5043
imp 5044 89
all 5045
imp 5046 89
imp 5047 1643
all 5048
all 5049
s 5015
* 5051 5
s 5052
= 2177 5053
imp 5054 89
all 5055
imp 5056 89
* 1 5053
+ 5058 2175
= 17 5059
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
imp 5057 5064
imp 5065 89
imp 5066 89
imp 5050 5067
imp 5068 89
imp 5069 89
imp 232 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5042 5078
spec 3644 133 3645
spec 5079 311 5080
= 4194 5017
imp 5082 89
all 5083
imp 5084 89
+ 5022 4192
= 17 5086
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
imp 5085 5091
imp 5092 89
imp 5093 89
imp 5014 5094
imp 5095 89
imp 5096 89
imp 232 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 1657 5105
spec 5106 1 1527
mp 1603 5107 1527
mp 5006 5081 5108
subst 4847 4848 4849 4969 5109
subst 4771 4772 148 4817 5110
intro 5111
mp 3959 1527 1527
intro 5113
intro 5114
mp 3961 1527 5115
intro 5116
dne 5117
mp 3959 5112 5118
intro 5119
mp 1603 1527 1527
intro 5121
intro 5122
mp 3961 1527 5123
intro 5124
dne 5125
mp 1603 5120 5126
intro 5127
mp 3962 5128 1527
mp 4735 1527 5129
intro 5130
gen 5131
mp 3964 4695 5132
intro 5133
dne 5134
intro 5135
gen 5136
intro 5137
gen 5138
mp 4488 4647 5139
intro 5140
gen 5141
gen 5142
gen 5143
mp 1198 4447 5144
intro 5145
= 619 3911
imp 5147 89
all 5148
imp 5149 89
+ 3916 127
= 17 5151
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
imp 5150 5156
imp 5157 89
imp 5158 89
imp 3908 5159
imp 5160 89
imp 5161 89
imp 232 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 3936 104
imp 5170 5171
all 5172
all 5173
imp 1119 5174
all 5175
= 619 219
imp 5177 89
all 5178
imp 5179 89
+ 224 127
= 17 5181
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
imp 5180 5186
imp 5187 89
imp 5188 89
imp 3880 5189
imp 5190 89
imp 5191 89
imp 232 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 3891 104
imp 5200 5201
all 5202
all 5203
ind 1119
imp 4502 1018
spec 1020 17 1527
spec 5206 1 5207
mp 3891 5208 1527
subst 3119 1 51 5209 3186
spec 5206 5 5207
mp 5200 5211 1527
subst 1708 51 1 5210 5212
intro 5213
intro 5214
gen 5215
gen 5216
mp 5204 5205 5217
= 17 2068
imp 5219 89
imp 1507 5220
imp 5221 89
imp 5222 89
all 5223
imp 3373 1137
all 5225
all 5226
= 722 3379
imp 5228 89
all 5229
imp 5230 89
+ 3384 112
= 17 5232
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
imp 5231 5237
imp 5238 89
imp 5239 89
imp 5227 5240
imp 5241 89
imp 5242 89
imp 232 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 1567 3960
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 5251 5256
imp 850 1302
all 5258
all 5259
imp 5260 1034
imp 5261 89
imp 5262 89
imp 232 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 2245 4664
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5271 5276
all 5277
spec 1090 112 1527
spec 5278 17 5279
spec 5257 5 5280
mp 5170 5281 1527
= 17 3354
imp 5283 89
imp 1567 5284
imp 5285 89
imp 5286 89
all 5287
= 619 3379
imp 5289 89
all 5290
imp 5291 89
+ 3384 127
= 17 5293
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
imp 5292 5298
imp 5299 89
imp 5300 89
imp 5227 5301
imp 5302 89
imp 5303 89
imp 232 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
= 722 2145
imp 5313 89
all 5314
imp 5315 89
+ 2150 112
= 17 5317
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
imp 5316 5322
imp 5323 89
imp 5324 89
imp 2139 5325
imp 5326 89
imp 5327 89
imp 232 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 1951 4664
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5336 5341
spec 4691 112 4692
spec 5342 5 5343
mp 5312 5344 1527
= 112 17
= 127 1
* 17 569
= 5348 1
= 1 112
mp 5283 1527 1527
intro 5351
intro 5352
mp 5285 1527 5353
intro 5354
dne 5355
refl 17
law 5357
subst 5350 17 3354 5356 5358
= 5348 4662
= 619 1542
imp 5361 89
all 5362
imp 5363 89
+ 1547 127
= 17 5365
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
imp 5364 5370
imp 5371 89
imp 5372 89
imp 1539 5373
imp 5374 89
imp 5375 89
imp 232 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
= 1334 1926
imp 5385 89
all 5386
imp 5387 89
+ 1931 252
= 17 5389
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
imp 5388 5394
imp 5395 89
imp 5396 89
imp 1923 5397
imp 5398 89
imp 5399 89
imp 232 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 1951 1708
imp 5408 5409
imp 4301 104
imp 3812 5411
all 5412
spec 5413 5 1527
spec 5410 1 5414
= 112 253
imp 5416 89
imp 5384 5417
mp 5384 1527 1527
intro 5419
intro 5420
mp 5418 1527 5421
intro 5422
dne 5423
mp 5384 5415 5424
mp 1567 1527 1527
intro 5426
intro 5427
mp 5285 1527 5428
intro 5429
dne 5430
mp 1567 5425 5431
refl 253
law 5433
subst 5360 5 1 5432 5434
subst 5349 3354 17 5359 5435
mp 5416 1527 1527
intro 5437
intro 5438
mp 5418 1527 5439
intro 5440
dne 5441
subst 5347 253 17 5436 5442
mp 5346 1527 5443
intro 5444
gen 5445
mp 5288 5345 5446
intro 5447
dne 5448
mp 37 1527 5449
intro 5450
gen 5451
mp 5224 5282 5452
intro 5453
dne 5454
intro 5455
intro 5456
gen 5457
gen 5458
intro 5459
gen 5460
mp 5176 5218 5461
gen 5462
mp 1121 5146 5463
intro 5464
imp 5224 89
= 112 3354
imp 5467 89
imp 1567 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
* 620 17
s 5474
= 7 5475
imp 5476 89
all 5477
imp 5478 89
* 1 5475
+ 5480 5
= 112 5481
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
imp 5479 5486
imp 5487 89
imp 5488 89
all 5489
= 252 244
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
imp 242 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
all 5500
spec 393 5 1527
spec 5501 1 5502
spec 391 112 5503
= 127 4662
imp 5505 89
imp 1951 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
spec 5509 1 1527
= 127 225
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
imp 223 5517
imp 5518 89
= 569 244
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 242 5524
imp 5525 89
= 569 1129
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
imp 1128 5531
imp 5532 89
imp 5526 5533
imp 1202 5534
all 5535
all 5536
= 169 1207
imp 5538 89
all 5539
imp 5540 89
+ 1212 17
= 127 5542
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 5541 5547
imp 5548 89
imp 5549 89
imp 5537 5550
imp 5551 89
imp 5552 89
imp 5519 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
spec 1565 17 1527
* 51 17
s 5560
= 217 5561
imp 5562 89
all 5563
imp 5564 89
* 1 5561
+ 5566 51
= 112 5567
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
imp 5565 5572
imp 5573 89
* 256 127
s 5575
= 911 5576
imp 5577 89
all 5578
imp 5579 89
* 1 5576
+ 5581 909
= 252 5582
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
imp 5580 5587
imp 5588 89
imp 804 5589
imp 1049 5590
all 5591
all 5592
imp 5593 5489
imp 5594 89
imp 5595 89
imp 5574 5596
imp 5597 89
spec 5556 5 1527
mp 5574 1527 1527
= 722 1924
imp 5601 89
all 5602
imp 5603 89
= 7 441
imp 5605 89
all 5606
imp 5607 89
* 1 441
+ 5609 5
= 569 5610
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
imp 5608 5615
imp 5616 89
s 356
* 5618 252
s 5619
= 1124 5620
imp 5621 89
all 5622
imp 5623 89
* 1 5620
+ 5625 1122
= 569 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
imp 5624 5631
imp 5632 89
imp 5617 5633
imp 5604 5634
* 256 569
s 5636
= 1289 5637
imp 5638 89
all 5639
imp 5640 89
* 1 5637
+ 5642 1287
= 576 5643
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
imp 5641 5648
imp 5649 89
imp 585 5650
imp 2136 5651
all 5652
spec 5653 5 1527
spec 5635 1 5654
= 1711 1540
imp 5656 89
all 5657
imp 5658 89
= 722 747
imp 5660 89
all 5661
imp 5662 89
= 1812 5
imp 5664 89
all 5665
imp 5666 89
imp 5667 2473
imp 5663 5668
spec 2482 569 2484
spec 5669 846 5670
mp 1049 5671 1527
spec 102 569 1527
mp 5659 5672 5673
mp 3905 5655 5674
mp 804 5675 1527
intro 5676
intro 5677
gen 5678
gen 5679
mp 5593 1527 5680
mp 5488 5681 1527
intro 5682
mp 5595 5600 5683
intro 5684
mp 5598 5599 5685
intro 5686
mp 5558 5559 5687
intro 5688
mp 1567 1527 5689
* 3909 17
s 5691
= 977 5692
imp 5693 89
all 5694
imp 5695 89
* 1 5692
+ 5697 975
= 112 5698
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
imp 5696 5703
imp 5704 89
= 619 5692
imp 5706 89
all 5707
imp 5708 89
+ 5697 127
= 112 5710
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
imp 5709 5715
imp 5716 89
* 3377 112
s 5718
= 1334 5719
imp 5720 89
all 5721
imp 5722 89
* 1 5719
+ 5724 252
= 127 5725
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
imp 5723 5730
imp 5731 89
= 7 5719
imp 5733 89
all 5734
imp 5735 89
+ 5724 5
= 127 5737
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 5736 5742
imp 5743 89
imp 5744 5347
imp 5732 5745
* 2143 127
s 5747
= 169 5748
imp 5749 89
all 5750
imp 5751 89
* 1 5748
+ 5753 17
= 252 5754
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
imp 5752 5759
imp 5760 89
= 7 5748
imp 5762 89
all 5763
imp 5764 89
+ 5753 5
= 252 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5765 5771
imp 5772 89
imp 5773 104
imp 5761 5774
all 5775
= 169 441
imp 5777 89
all 5778
imp 5779 89
+ 5609 17
= 569 5781
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
imp 5780 5786
imp 5787 89
imp 5617 104
imp 5788 5789
all 5790
all 5791
= 576 519
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
imp 517 5797
imp 5798 89
= 576 674
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
imp 673 5804
imp 5805 89
imp 5806 104
imp 5799 5807
all 5808
all 5809
all 5810
spec 687 17 1527
spec 5811 5 5812
spec 5792 618 5813
spec 5776 112 5814
spec 5746 3354 5815
mp 5717 5816 1527
= 1334 620
imp 5818 89
all 5819
imp 5820 89
= 1758 846
imp 5822 89
all 5823
imp 5824 89
* 846 112
s 5826
= 7 5827
imp 5828 89
all 5829
imp 5830 89
* 1 5827
+ 5832 5
= 127 5833
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 5831 5838
imp 5839 89
= 817 5719
imp 5841 89
all 5842
imp 5843 89
+ 5724 815
= 127 5845
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
imp 5844 5850
imp 5851 89
imp 5840 5852
imp 5825 5853
imp 3905 5590
all 5855
spec 5856 127 1527
spec 5854 1 5857
spec 92 618 1527
mp 5821 5858 5859
mp 5488 5860 1527
mp 5705 5817 5861
mp 5467 5690 5862
intro 5863
mp 5470 5512 5864
intro 5865
mp 5511 1527 5866
intro 5867
gen 5868
mp 5490 5504 5869
intro 5870
dne 5871
intro 5872
mp 1033 1527 1527
intro 5874
intro 5875
mp 1035 1527 5876
intro 5877
dne 5878
mp 1033 5873 5879
intro 5880
mp 853 1527 1527
intro 5882
intro 5883
mp 1035 1527 5884
intro 5885
dne 5886
mp 853 5881 5887
intro 5888
mp 1036 1527 1527
intro 5890
intro 5891
mp 1038 1527 5892
intro 5893
dne 5894
mp 1036 5889 5895
intro 5896
mp 232 1527 1527
intro 5898
intro 5899
mp 1038 1527 5900
intro 5901
dne 5902
mp 232 5897 5903
intro 5904
mp 1039 5905 1527
mp 5473 1527 5906
intro 5907
gen 5908
mp 1041 1527 5909
intro 5910
dne 5911
mp 5466 1527 5912
intro 5913
gen 5914
mp 1044 1527 5915
intro 5916
dne 5917
intro 5918
gen 5919
gen 5920
gen 5921
mp 1091 5465 5922
intro 5923
= 5 51
= 17 51
= 619 5561
imp 5927 89
all 5928
imp 5929 89
+ 5566 127
= 112 5931
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
imp 5930 5936
imp 5937 89
= 7 5561
imp 5939 89
all 5940
imp 5941 89
+ 5566 5
= 112 5943
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
imp 5942 5948
imp 5949 89
imp 5950 2404
imp 5938 5951
* 51 112
s 5953
= 169 5954
imp 5955 89
all 5956
imp 5957 89
* 1 5954
+ 5959 17
= 127 5960
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
imp 5958 5965
imp 5966 89
= 7 5954
imp 5968 89
all 5969
imp 5970 89
+ 5959 5
= 127 5972
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
imp 5971 5977
imp 5978 89
imp 5979 104
imp 5967 5980
all 5981
= 569 519
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 517 5987
imp 5988 89
= 569 674
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
imp 673 5994
imp 5995 89
imp 5996 104
imp 5989 5997
all 5998
all 5999
all 6000
spec 687 5 1527
spec 6001 1 6002
spec 685 0 6003
spec 5982 17 6004
spec 5952 51 6005
mp 1005 6006 1527
mp 232 6007 1527
intro 6008
mp 1005 1527 1527
intro 6010
intro 6011
mp 1007 1527 6012
intro 6013
dne 6014
mp 1005 6009 6015
intro 6016
mp 993 1527 1527
intro 6018
intro 6019
mp 1007 1527 6020
intro 6021
dne 6022
mp 993 6017 6023
intro 6024
mp 1008 1527 1527
intro 6026
intro 6027
mp 1010 1527 6028
intro 6029
dne 6030
mp 1008 6025 6031
intro 6032
mp 1010 1527 5900
intro 6034
dne 6035
mp 232 6033 6036
intro 6037
mp 1011 6038 1527
mp 5926 1527 6039
intro 6040
gen 6041
mp 1013 1527 6042
intro 6043
dne 6044
mp 5925 1527 6045
intro 6046
gen 6047
mp 1016 1527 6048
intro 6049
dne 6050
intro 6051
gen 6052
gen 6053
mp 1021 5924 6054
intro 6055
+ 148 1
= 6057 17
imp 6058 89
all 6059
imp 6060 89
= 113 148
imp 6062 89
all 6063
imp 6064 89
= 128 146
imp 6066 89
all 6067
imp 6068 89
= 147 5
imp 6070 89
all 6071
imp 6072 89
imp 6073 692
imp 6069 6074
= 1277 17
imp 6076 89
all 6077
imp 6078 89
imp 108 2378
imp 6079 6080
all 6081
spec 125 17 1527
spec 6082 70 6083
spec 6075 5 6084
= 128 4093
imp 6086 89
all 6087
imp 6088 89
imp 302 6089
spec 332 17 1527
spec 6090 1 6091
spec 3094 1 3095
spec 97 1 1527
mp 97 6093 6094
subst 191 0 1 1527 3100
mp 191 1527 6096
intro 6097
mp 3092 6095 6098
mp 302 6092 6099
mp 6065 6085 6100
= 148 1
imp 6102 6073
spec 110 70 1527
spec 6103 5 6104
mp 967 6105 1527
mp 6061 6101 6106
intro 6107
* 17 0
mul0 17
law 6110
= 148 311
refl 70
law 6113
subst 6112 1 0 1527 6114
subst 6102 6109 0 6111 6115
= 1 148
subst 6117 70 5 1527 6114
subst 1708 70 0 6116 6118
mp 907 1527 6119
intro 6120
mp 192 6108 6121
mp 117 1527 6122
intro 6123
gen 6124
mp 969 1527 6125
intro 6126
dne 6127
intro 6128
intro 6129
gen 6130
gen 6131
mp 974 6056 6132
intro 6133
mp 957 1527 1527
intro 6135
intro 6136
mp 959 1527 6137
intro 6138
dne 6139
mp 954 1527 1527
intro 6141
intro 6142
mp 956 6140 6143
intro 6144
dne 6145
mp 901 6146 1527
mp 298 6147 1527
intro 6148
intro 6149
intro 6150
gen 6151
gen 6152
gen 6153
mp 966 6134 6154
intro 6155
imp 204 89
spec 616 1 1527
spec 615 5 6158
mp 6157 6159 1527
mp 186 1527 6160
intro 6161
dne 6162
intro 6163
gen 6164
gen 6165
mp 897 6156 6166
intro 6167
imp 1045 89
all 6169
imp 6170 89
imp 891 6171
all 6172
imp 1017 89
all 6174
imp 6175 89
ind 891
spec 6174 51 1527
spec 287 1 1527
mp 287 6178 6179
intro 6180
mp 6176 6177 6181
imp 3936 89
all 6183
imp 6184 89
spec 6183 2483 1527
* 112 569
s 6187
+ 6188 1
= 6189 3911
imp 6190 89
all 6191
imp 6192 89
+ 3916 6187
= 17 6194
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
imp 6193 6199
imp 6200 89
imp 6201 89
imp 3908 6202
imp 6203 89
imp 6204 89
imp 232 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
imp 1079 6213
= 2000 859
imp 6215 89
all 6216
imp 6217 89
+ 864 1998
= 17 6219
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
imp 6218 6224
imp 6225 89
imp 6226 89
imp 3947 6227
imp 6228 89
imp 6229 89
imp 232 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 1151 6238
all 6239
spec 887 17 1527
spec 6240 5 6241
spec 6214 1 6242
mp 845 6243 1527
mp 884 6186 6244
intro 6245
mp 6185 1527 6246
intro 6247
gen 6248
mp 890 1527 6249
intro 6250
dne 6251
intro 6252
gen 6253
mp 6173 6182 6254
gen 6255
mp 893 6168 6256
intro 6257
* 127 569
s 6259
+ 6260 1
= 6261 3911
imp 6262 89
all 6263
imp 6264 89
+ 3916 6259
= 17 6266
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
imp 6265 6271
imp 6272 89
imp 6273 89
imp 3908 6274
imp 6275 89
imp 6276 89
imp 232 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
* 252 576
s 6286
+ 6287 1
= 6288 3379
imp 6289 89
all 6290
imp 6291 89
+ 3384 6286
= 17 6293
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
imp 6292 6298
imp 6299 89
imp 6300 89
imp 5227 6301
imp 6302 89
imp 6303 89
imp 232 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
= 7 438
imp 6313 89
all 6314
imp 6315 89
* 1 438
+ 6317 5
= 569 6318
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
imp 6316 6323
imp 6324 89
imp 6325 251
imp 3373 6326
all 6327
all 6328
imp 6329 89
imp 6300 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
all 6336
imp 585 251
imp 2136 6338
all 6339
all 6340
imp 6341 89
imp 5324 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
= 780 749
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 746 6355
imp 6356 89
imp 6357 251
imp 740 6358
all 6359
all 6360
imp 6361 89
imp 736 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
all 6370
all 6371
spec 772 5 1527
spec 6372 1 6373
spec 770 356 6374
spec 6350 2460 6375
* 569 747
s 6377
+ 6378 1
= 6379 2145
imp 6380 89
all 6381
imp 6382 89
+ 2150 6377
= 17 6384
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
imp 6383 6389
imp 6390 89
imp 6391 89
imp 2139 6392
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
imp 3455 1643
all 6404
all 6405
* 576 780
s 6407
+ 6408 1
= 6409 3461
imp 6410 89
all 6411
imp 6412 89
+ 3466 6407
= 17 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6413 6419
imp 6420 89
imp 6421 89
imp 6406 6422
imp 6423 89
imp 6424 89
imp 232 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
= 112 225
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
imp 223 6438
imp 6439 89
= 252 1294
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
imp 1293 6445
imp 6446 89
imp 5497 6447
imp 2136 6448
all 6449
all 6450
= 112 6384
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
imp 6383 6456
imp 6457 89
imp 6458 89
imp 6451 6459
imp 6460 89
imp 6461 89
imp 6440 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
spec 6431 5 1527
spec 6465 1 1527
= 217 5954
imp 6470 89
all 6471
imp 6472 89
+ 5959 51
= 127 6474
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
imp 6473 6479
imp 6480 89
= 289 846
imp 6482 89
all 6483
imp 6484 89
= 289 1540
imp 6486 89
all 6487
imp 6488 89
* 51 127
s 6490
= 7 6491
imp 6492 89
all 6493
imp 6494 89
* 1 6491
+ 6496 5
= 252 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 6495 6502
imp 6503 89
imp 6504 5950
imp 6489 6505
spec 6328 0 1527
spec 6506 51 6507
spec 293 252 1527
mp 6485 6508 6509
mp 6481 6510 1527
mp 232 1527 6511
= 5 576
imp 6513 89
* 256 252
s 6515
= 1124 6516
imp 6517 89
all 6518
imp 6519 89
* 1 6516
+ 6521 1122
= 569 6522
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
imp 6520 6527
imp 6528 89
+ 256 1
= 6530 1924
imp 6531 89
all 6532
imp 6533 89
+ 5618 1
= 6535 2132
imp 6536 89
all 6537
imp 6538 89
* 5618 569
s 6540
= 7 6541
imp 6542 89
all 6543
imp 6544 89
* 1 6541
+ 6546 5
= 576 6547
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
imp 6545 6552
imp 6553 89
* 5618 127
s 6555
= 7 6556
imp 6557 89
all 6558
imp 6559 89
* 1 6556
+ 6561 5
= 252 6562
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
imp 6560 6567
imp 6568 89
imp 6554 6569
imp 6539 6570
* 1 747
imp 756 6325
imp 3455 6573
all 6574
spec 6575 6 1527
spec 6571 6572 6576
= 6535 6
imp 6578 89
all 6579
imp 6580 89
imp 2473 6581
spec 175 6 1527
spec 6582 576 6583
mp 1202 6584 1527
mp 6534 6577 6585
= 722 780
imp 6587 89
all 6588
imp 6589 89
* 356 569
s 6591
= 7 6592
imp 6593 89
all 6594
imp 6595 89
* 1 6592
+ 6597 5
= 576 6598
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
imp 6596 6603
imp 6604 89
= 1289 6541
imp 6606 89
all 6607
imp 6608 89
+ 6546 1287
= 576 6610
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
imp 6609 6615
imp 6616 89
imp 6605 6617
imp 6590 6618
* 256 576
s 6620
= 1630 6621
imp 6622 89
all 6623
imp 6624 89
* 1 6621
+ 6626 1628
= 747 6627
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
imp 6625 6632
imp 6633 89
imp 756 6634
imp 1920 6635
all 6636
spec 6637 5 1527
spec 6619 1 6638
mp 1202 6639 1527
all 6575
imp 3504 790
all 6642
all 6643
= 722 2132
imp 6645 89
all 6646
imp 6647 89
imp 681 6605
imp 6648 6649
imp 6644 6650
s 1723
= 169 6652
imp 6653 89
all 6654
imp 6655 89
* 168 780
s 6657
= 7 6658
imp 6659 89
all 6660
imp 6661 89
* 1 6658
+ 6663 5
= 1286 6664
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
imp 6662 6669
imp 6670 89
imp 6671 756
imp 6656 6672
all 6673
all 6674
imp 6325 756
imp 3455 6676
imp 6675 6677
all 6678
* 168 1286
s 6680
= 7 6681
imp 6682 89
all 6683
imp 6684 89
* 1 6681
+ 6686 5
= 1627 6687
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
imp 6685 6692
imp 6693 89
imp 6694 789
imp 568 6695
all 6696
all 6697
imp 585 789
imp 797 6699
imp 6698 6700
all 6701
all 6702
* 168 1627
s 6704
= 7 6705
imp 6706 89
all 6707
imp 6708 89
* 1 6705
+ 6710 5
= 1723 6711
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
imp 6709 6716
imp 6717 89
= 1286 578
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
imp 575 6723
imp 6724 89
imp 6718 6725
imp 568 6726
all 6727
all 6728
= 747 700
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
imp 698 6734
imp 6735 89
imp 6736 6671
imp 797 6737
imp 6729 6738
all 6739
all 6740
all 6741
* 168 1723
s 6743
= 7 6744
imp 6745 89
all 6746
imp 6747 89
* 1 6744
+ 6749 5
= 1822 6750
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 6748 6755
imp 6756 89
imp 6757 585
imp 568 6758
all 6759
all 6760
imp 804 6694
imp 797 6762
imp 6761 6763
all 6764
all 6765
all 6766
all 6767
= 2849 782
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
imp 779 6773
imp 6774 89
imp 6775 585
imp 568 6776
all 6777
all 6778
= 1723 578
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
imp 575 6784
imp 6785 89
imp 804 6786
imp 797 6787
imp 6779 6788
all 6789
all 6790
all 6791
all 6792
all 6793
spec 813 252 1527
spec 6794 127 6795
spec 6768 112 6796
spec 6742 17 6797
spec 6703 1540 6798
spec 6679 5 6799
spec 6651 1 6800
mp 6641 6801 1527
mp 3373 6802 1527
mp 251 6803 1527
mp 6325 6640 6804
mp 6529 6586 6805
intro 6806
= 25 747
imp 6808 89
all 6809
imp 6810 89
imp 1708 89
imp 6812 2473
imp 121 6813
spec 210 5 1527
spec 6814 576 6815
= 722 6
imp 6817 89
all 6818
imp 6819 89
imp 6820 121
spec 325 5 1527
spec 6821 576 6822
mp 3373 6823 1527
mp 6811 6816 6824
mp 6514 6825 1527
mp 1202 6807 6826
mp 1136 1527 6827
intro 6828
* 17 1286
s 6830
+ 6831 1
s 6
* 6833 127
s 6834
= 6832 6835
imp 6836 89
all 6837
imp 6838 89
* 1 6835
+ 6840 6830
= 252 6841
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
imp 6839 6846
imp 6847 89
subst 3972 5 576 1527 3980
* 3508 127
s 6850
= 1289 6851
imp 6852 89
all 6853
imp 6854 89
* 1 6851
+ 6856 1287
= 252 6857
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 6855 6862
imp 6863 89
* 1924 112
s 6865
= 7 6866
imp 6867 89
all 6868
imp 6869 89
* 1 6866
+ 6871 5
= 127 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
imp 6870 6877
imp 6878 89
= 2753 6866
imp 6880 89
all 6881
imp 6882 89
+ 6871 576
= 127 6884
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
imp 6883 6889
imp 6890 89
* 2132 127
s 6892
= 2806 6893
imp 6894 89
all 6895
imp 6896 89
* 1 6893
+ 6898 747
= 252 6899
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
imp 6897 6904
imp 6905 89
= 7 6893
imp 6907 89
all 6908
imp 6909 89
+ 6898 5
= 252 6911
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
imp 6910 6916
imp 6917 89
= 576 1
imp 6918 6919
imp 6906 6920
* 3451 252
s 6922
= 169 6923
imp 6924 89
all 6925
imp 6926 89
* 1 6923
+ 6928 17
= 569 6929
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 6927 6934
imp 6935 89
= 7 6923
imp 6937 89
all 6938
imp 6939 89
+ 6928 5
= 569 6941
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
imp 6940 6946
imp 6947 89
imp 6948 104
imp 6936 6949
all 6950
= 169 6592
imp 6952 89
all 6953
imp 6954 89
+ 6597 17
= 576 6956
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
imp 6955 6961
imp 6962 89
imp 6605 104
imp 6963 6964
all 6965
all 6966
= 747 519
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
imp 517 6972
imp 6973 89
= 747 674
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 673 6979
imp 6980 89
imp 6981 104
imp 6974 6982
all 6983
all 6984
all 6985
spec 687 112 1527
spec 6986 17 6987
spec 6967 576 6988
spec 6951 569 6989
spec 6921 1 6990
* 1924 252
s 6992
= 2753 6993
imp 6994 89
all 6995
imp 6996 89
* 1 6993
+ 6998 576
= 569 6999
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
imp 6997 7004
imp 7005 89
= 2806 1924
imp 7007 89
all 7008
imp 7009 89
+ 2132 1
= 7011 2132
imp 7012 89
all 7013
imp 7014 89
* 2132 569
s 7016
= 7 7017
imp 7018 89
all 7019
imp 7020 89
* 1 7017
+ 7022 5
= 576 7023
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
imp 7021 7028
imp 7029 89
imp 7030 6918
imp 7015 7031
spec 6575 576 1527
spec 7032 569 7033
spec 92 1540 1527
mp 7010 7034 7035
mp 7006 7036 1527
mp 6891 6991 7037
= 169 482
imp 7039 89
all 7040
imp 7041 89
* 1 482
+ 7043 17
= 252 7044
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 7042 7049
imp 7050 89
subst 7051 5 576 1527 1527
mp 6879 7038 7052
subst 6864 569 1 7053 1527
subst 6848 576 5 6849 7054
mp 1136 1527 7055
intro 7056
mp 6514 6829 7057
intro 7058
dne 7059
intro 7060
intro 7061
gen 7062
gen 7063
mp 5227 1527 7064
mp 6300 7065 1527
intro 7066
mp 6303 6512 7067
intro 7068
mp 6306 6469 7069
intro 7070
mp 6467 6468 7071
intro 7072
intro 7073
mp 6329 1527 1527
intro 7075
intro 7076
mp 6331 1527 7077
intro 7078
dne 7079
mp 6329 7074 7080
intro 7081
mp 6300 1527 1527
intro 7083
intro 7084
mp 6331 1527 7085
intro 7086
dne 7087
mp 6300 7082 7088
intro 7089
mp 6332 7090 1527
mp 6433 1527 7091
intro 7092
gen 7093
mp 6334 1527 7094
intro 7095
dne 7096
mp 6403 1527 7097
intro 7098
gen 7099
mp 6337 6376 7100
intro 7101
dne 7102
intro 7103
mp 736 1527 1527
intro 7105
intro 7106
mp 835 1527 7107
intro 7108
dne 7109
mp 736 7104 7110
intro 7111
mp 833 1527 1527
intro 7113
intro 7114
mp 835 1527 7115
intro 7116
dne 7117
mp 833 7112 7118
intro 7119
mp 836 1527 1527
intro 7121
intro 7122
mp 838 1527 7123
intro 7124
dne 7125
mp 836 7120 7126
intro 7127
mp 838 1527 5900
intro 7129
dne 7130
mp 232 7128 7131
intro 7132
mp 839 7133 1527
mp 6312 1527 7134
intro 7135
gen 7136
mp 841 1527 7137
intro 7138
dne 7139
mp 6285 1527 7140
intro 7141
gen 7142
mp 844 1527 7143
intro 7144
dne 7145
intro 7146
gen 7147
gen 7148
gen 7149
mp 888 6258 7150
intro 7151
* 356 576
s 7153
= 7 7154
imp 7155 89
all 7156
imp 7157 89
* 1 7154
+ 7159 5
= 747 7160
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 7158 7165
imp 7166 89
imp 7167 89
all 7168
imp 789 89
all 7170
imp 7171 89
= 1286 244
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
imp 242 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
all 7182
spec 393 569 1527
spec 7183 252 7184
spec 7172 5 7185
= 169 7154
imp 7187 89
all 7188
imp 7189 89
+ 7159 17
= 747 7191
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
imp 7190 7196
imp 7197 89
* 618 747
s 7199
= 7 7200
imp 7201 89
all 7202
imp 7203 89
* 1 7200
+ 7205 5
= 780 7206
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
imp 7204 7211
imp 7212 89
* 618 569
s 7214
= 169 7215
imp 7216 89
all 7217
imp 7218 89
* 1 7215
+ 7220 17
= 576 7221
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
imp 7219 7226
imp 7227 89
= 7 7215
imp 7229 89
all 7230
imp 7231 89
+ 7220 5
= 576 7233
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
imp 7232 7238
imp 7239 89
imp 7240 104
imp 7228 7241
* 620 576
s 7243
= 169 7244
imp 7245 89
all 7246
imp 7247 89
* 1 7244
+ 7249 17
= 747 7250
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 7248 7255
imp 7256 89
= 7 7244
imp 7258 89
all 7259
imp 7260 89
+ 7249 5
= 747 7262
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
imp 7261 7267
imp 7268 89
imp 7269 104
imp 7257 7270
all 7271
* 356 747
s 7273
= 169 7274
imp 7275 89
all 7276
imp 7277 89
* 1 7274
+ 7279 17
= 780 7280
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
imp 7278 7285
imp 7286 89
= 7 7274
imp 7288 89
all 7289
imp 7290 89
+ 7279 5
= 780 7292
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
imp 7291 7297
imp 7298 89
imp 7299 104
imp 7287 7300
all 7301
all 7302
= 1286 519
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
imp 517 7308
imp 7309 89
= 1286 674
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
imp 673 7315
imp 7316 89
imp 7317 104
imp 7310 7318
all 7319
all 7320
all 7321
spec 687 252 1527
spec 7322 127 7323
spec 7303 17 7324
spec 7272 1 7325
spec 7242 5 7326
= 619 252
imp 7328 89
all 7329
imp 7330 89
imp 7213 7240
imp 7331 7332
imp 740 6672
all 7334
spec 7335 17 1527
spec 7333 1 7336
mp 2722 7337 1527
mp 7167 7338 1527
mp 5617 7327 7339
mp 5788 7340 1527
subst 7213 1 5 7341 1527
mp 7198 1527 7342
intro 7343
gen 7344
mp 7169 7186 7345
intro 7346
dne 7347
intro 7348
intro 7349
intro 7350
gen 7351
gen 7352
gen 7353
gen 7354
gen 7355
gen 7356
gen 7357
mp 814 7152 7358
intro 7359
imp 421 341
imp 302 7361
all 7362
+ 252 17
+ 7364 1
= 7365 5
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
imp 7363 7370
imp 7371 89
imp 7372 89
imp 302 7373
imp 7374 89
imp 7375 89
all 7376
+ 569 112
+ 7378 1
= 7379 5
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
imp 344 7384
imp 7385 89
imp 7386 89
imp 302 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
spec 354 113 1527
spec 7392 5 7393
imp 789 251
imp 1049 7395
all 7396
all 7397
imp 7398 89
imp 1103 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 756 707
imp 740 7408
all 7409
all 7410
imp 7411 89
all 7412
imp 1333 341
imp 302 7414
all 7415
= 1617 5
imp 7417 89
all 7418
imp 7419 89
imp 789 707
imp 1049 7421
all 7422
all 7423
imp 7424 89
all 7425
imp 7426 89
imp 7420 7427
imp 7416 7428
imp 302 7429
= 1711 5
imp 7431 89
all 7432
imp 7433 89
imp 6671 707
imp 568 7435
all 7436
all 7437
imp 7438 89
all 7439
imp 7440 89
imp 7434 7441
imp 344 7442
imp 302 7443
all 7444
= 1627 578
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
imp 575 7450
imp 7451 89
imp 7452 707
imp 568 7453
all 7454
all 7455
imp 7456 89
all 7457
imp 7458 89
imp 5667 7459
imp 344 7460
imp 302 7461
all 7462
all 7463
spec 720 127 1527
spec 7464 112 7465
spec 7445 17 7466
spec 7430 1 7467
mp 302 7468 1527
mp 7363 7469 1527
= 1277 7364
imp 7471 89
all 7472
imp 7473 89
= 1617 7378
imp 7475 89
all 7476
imp 7477 89
imp 7383 7420
imp 7478 7479
= 1711 17
imp 7481 89
all 7482
imp 7483 89
imp 108 7434
imp 7484 7485
all 7486
spec 125 127 1527
spec 7487 4936 7488
spec 7480 1 7489
= 4936 4936
spec 7472 5 1527
refl 4936
law 7493
mp 7491 7492 7494
intro 7495
mp 7474 7490 7496
mp 7369 7497 1527
mp 2378 7470 7498
= 1334 1207
imp 7500 89
all 7501
imp 7502 89
+ 1212 252
= 17 7504
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 7503 7509
imp 7510 89
imp 6671 251
imp 1202 7512
all 7513
all 7514
imp 7515 89
imp 7511 7516
imp 7517 89
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
all 7522
imp 7523 89
* 620 112
s 7525
= 619 7526
imp 7527 89
all 7528
imp 7529 89
* 1 7526
+ 7531 127
= 5 7532
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
imp 7530 7537
imp 7538 89
= 127 6318
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
imp 6316 7544
imp 7545 89
= 112 6318
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
imp 6316 7551
imp 7552 89
imp 7546 7553
imp 1049 7554
all 7555
all 7556
imp 7557 89
imp 7539 7558
imp 7559 89
imp 7560 89
all 7561
imp 1333 473
imp 302 7563
all 7564
imp 1757 554
imp 302 7566
all 7567
* 846 127
s 7569
= 169 7570
imp 7571 89
all 7572
imp 7573 89
* 1 7570
+ 7575 17
= 5 7576
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
imp 7574 7581
imp 7582 89
= 252 578
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
imp 575 7588
imp 7589 89
imp 7590 592
imp 1202 7591
all 7592
all 7593
imp 7594 89
imp 7583 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 337 7600
imp 7568 7601
imp 550 7602
imp 337 425
imp 302 7604
all 7605
= 5 5781
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
imp 5780 7611
imp 7612 89
= 569 749
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
imp 746 7618
imp 7619 89
= 112 749
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
imp 746 7625
imp 7626 89
imp 7620 7627
imp 568 7628
all 7629
all 7630
imp 7631 89
imp 7613 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
imp 421 7637
imp 7606 7638
imp 417 7639
all 7640
spec 608 1 1527
spec 607 5 7642
spec 7641 112 7643
spec 7603 17 7644
mp 298 7645 1527
mp 7565 7646 1527
= 7379 17
imp 7648 89
all 7649
imp 7650 89
= 113 7378
imp 7652 89
all 7653
imp 7654 89
+ 576 127
= 128 7656
imp 7657 89
all 7658
imp 7659 89
+ 7656 1
= 7661 5
imp 7662 89
all 7663
imp 7664 89
imp 7665 692
imp 7660 7666
spec 6082 7364 6083
spec 7667 5 7668
+ 17 252
= 7670 7364
spec 7653 252 1527
spec 4887 252 4888
mp 7671 7672 7673
intro 7674
mp 7655 7669 7675
mp 7651 7676 1527
mp 117 7647 7677
= 1758 1542
imp 7679 89
all 7680
imp 7681 89
+ 1547 569
= 17 7683
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
imp 7682 7688
imp 7689 89
imp 6694 251
imp 1536 7691
all 7692
all 7693
imp 7694 89
imp 7690 7695
imp 7696 89
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
spec 7701 1 1527
imp 789 7553
imp 1049 7705
all 7706
all 7707
imp 7708 89
imp 7539 7709
imp 7710 89
spec 7519 17 1527
mp 7539 1527 1527
= 252 6598
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
imp 6596 7718
imp 7719 89
= 127 6598
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
imp 6596 7725
imp 7726 89
imp 7720 7727
imp 5663 7728
= 252 749
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
imp 746 7734
imp 7735 89
imp 7620 7736
imp 1536 7737
all 7738
spec 7739 5 1527
spec 7729 1 7740
mp 1049 7741 1527
* 356 780
s 7743
= 7 7744
imp 7745 89
all 7746
imp 7747 89
* 1 7744
+ 7749 5
= 1286 7750
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
imp 7748 7755
imp 7756 89
imp 7757 7720
imp 5663 7758
imp 6694 7620
imp 1536 7760
all 7761
spec 7762 5 1527
spec 7759 1 7763
mp 1049 7764 1527
mp 789 7765 1527
mp 7546 7742 7766
intro 7767
intro 7768
gen 7769
gen 7770
mp 7708 7713 7771
intro 7772
mp 7711 7712 7773
intro 7774
mp 7521 7704 7775
intro 7776
intro 7777
mp 7557 1527 1527
intro 7779
intro 7780
mp 7559 1527 7781
intro 7782
dne 7783
mp 7557 7778 7784
intro 7785
intro 7713
intro 7787
mp 7559 1527 7788
intro 7789
dne 7790
mp 7539 7786 7791
intro 7792
mp 7560 7793 1527
mp 7703 1527 7794
intro 7795
gen 7796
mp 7562 7678 7797
intro 7798
dne 7799
mp 7524 1527 7800
intro 7801
gen 7802
mp 7413 7499 7803
intro 7804
dne 7805
intro 7806
mp 7369 1527 1527
intro 7808
intro 7809
mp 7371 1527 7810
intro 7811
dne 7812
mp 7369 7807 7813
intro 7814
mp 7363 1527 1527
intro 7816
intro 7817
mp 7371 1527 7818
intro 7819
dne 7820
mp 7363 7815 7821
intro 7822
mp 7372 1527 1527
intro 7824
intro 7825
mp 7374 1527 7826
intro 7827
dne 7828
mp 7372 7823 7829
intro 7830
mp 302 1527 1527
intro 7832
intro 7833
mp 7374 1527 7834
intro 7835
dne 7836
mp 302 7831 7837
intro 7838
mp 7375 7839 1527
mp 7407 1527 7840
intro 7841
gen 7842
mp 7377 7394 7843
intro 7844
dne 7845
gen 7846
gen 7847
gen 7848
gen 7849
mp 773 7360 7850
intro 7851
= 169 127
imp 7853 89
all 7854
imp 7855 89
imp 756 7553
imp 7856 7857
all 7858
all 7859
imp 7860 89
all 7861
imp 7862 89
imp 337 7863
all 7864
spec 7864 5 1527
spec 92 5 1527
mp 2561 7866 7867
intro 7868
= 169 618
imp 7870 89
all 7871
imp 7872 89
imp 7873 7857
all 7874
all 7875
imp 7876 89
all 7877
imp 7878 89
imp 480 7879
imp 7864 7880
all 7881
= 2 17
imp 7883 89
all 7884
imp 7885 89
imp 236 708
all 7887
all 7888
imp 7889 89
all 7890
imp 7891 89
imp 7886 7892
ind 7864
= 0 244
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
imp 242 7899
imp 7900 89
imp 6325 7901
imp 236 7902
all 7903
all 7904
spec 7890 0 1527
= 722 0
imp 7907 89
all 7908
imp 7909 89
imp 97 2473
imp 7910 7911
spec 2482 0 2484
spec 7912 5 7913
mp 236 7914 1527
spec 97 5 1527
mp 7886 7915 7916
mp 2453 2454 7917
intro 7918
dne 7919
intro 7920
intro 7921
gen 7922
gen 7923
mp 7905 7906 7924
intro 7925
intro 7926
mp 7893 7894 7927
= 169 620
imp 7929 89
all 7930
imp 7931 89
imp 789 592
imp 7932 7933
all 7934
all 7935
imp 7936 89
all 7937
imp 7938 89
imp 6605 89
all 7940
imp 756 89
all 7942
imp 7943 89
= 780 244
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
imp 242 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
all 7954
spec 393 252 1527
spec 7955 127 7956
spec 7944 5 7957
imp 6671 7627
imp 850 7959
all 7960
all 7961
imp 7962 89
all 7963
imp 7964 89
* 618 252
s 7966
= 169 7967
imp 7968 89
all 7969
imp 7970 89
* 1 7967
+ 7972 17
= 5 7973
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
imp 7971 7978
imp 7979 89
imp 7736 7627
imp 740 7981
all 7982
all 7983
imp 7984 89
imp 7980 7985
imp 7986 89
imp 7987 89
all 7988
= 59 569
imp 7990 89
all 7991
imp 7992 89
imp 1333 7993
imp 302 7994
all 7995
* 620 569
s 7997
= 169 7998
imp 7999 89
all 8000
imp 8001 89
* 1 7998
+ 8003 17
= 5 8004
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
imp 8002 8009
imp 8010 89
= 569 782
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
imp 779 8016
imp 8017 89
= 112 782
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
imp 779 8023
imp 8024 89
imp 8018 8025
imp 1049 8026
all 8027
all 8028
imp 8029 89
imp 8011 8030
imp 8031 89
imp 8032 89
all 8033
imp 8034 89
imp 1333 8035
imp 7996 8036
imp 1263 8037
= 59 576
imp 8039 89
all 8040
imp 8041 89
imp 337 8042
imp 302 8043
all 8044
= 5 7191
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
imp 7190 8050
imp 8051 89
= 576 6664
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
imp 6662 8057
imp 8058 89
= 112 6664
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
imp 6662 8064
imp 8065 89
imp 8059 8066
imp 568 8067
all 8068
all 8069
imp 8070 89
imp 8052 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
imp 1757 8076
imp 8045 8077
imp 2731 8078
all 8079
= 747 578
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
imp 575 8085
imp 8086 89
imp 8087 592
imp 568 8088
all 8089
all 8090
imp 8091 89
imp 564 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 337 8097
imp 557 8098
imp 550 8099
all 8100
all 8101
spec 608 5 1527
spec 8102 112 8103
spec 8080 17 8104
spec 8038 1 8105
mp 417 8106 1527
imp 2752 7993
imp 302 8108
spec 8109 1 1527
mp 302 8110 1527
= 128 569
imp 8112 89
all 8113
imp 8114 89
= 25 252
imp 8116 89
all 8117
imp 8118 89
imp 2378 108
imp 8119 8120
spec 125 1 1527
spec 124 112 8122
spec 8121 252 8123
mp 421 8124 1527
mp 8115 8125 1527
mp 1757 8111 8126
intro 8127
intro 8128
gen 8129
mp 428 8107 8130
= 1711 127
imp 8132 89
all 8133
imp 8134 89
imp 5667 108
imp 6811 8136
spec 124 569 8122
spec 8137 112 8138
* 618 576
s 8140
= 7 8141
imp 8142 89
all 8143
imp 8144 89
* 1 8141
+ 8146 5
= 747 8147
imp 8148 89
all 8149
imp 8150 89
imp 8151 89
imp 8145 8152
imp 8153 89
imp 8154 2805
= 8 780
imp 8156 89
all 8157
imp 8158 89
imp 789 8159
all 8160
= 8 1286
imp 8162 89
all 8163
imp 8164 89
imp 7179 8165
all 8166
all 8167
spec 613 569 1527
spec 8168 252 8169
spec 8161 17 8170
spec 8155 1 8171
mp 6605 8172 1527
mp 2752 8139 8173
mp 8135 8174 1527
mp 421 8131 8175
imp 6694 8025
imp 3905 8177
all 8178
all 8179
imp 8180 89
all 8181
imp 8182 89
spec 8181 1 1527
= 5 252
imp 8185 89
= 722 576
imp 8187 89
all 8188
imp 8189 89
= 569 7292
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
imp 7291 8195
imp 8196 89
= 127 7292
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
imp 7291 8202
imp 8203 89
imp 8197 8204
imp 8190 8205
= 252 6664
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
imp 6662 8211
imp 8212 89
imp 8059 8213
imp 1202 8214
all 8215
spec 8216 5 1527
spec 8206 1 8217
mp 740 8218 1527
* 356 1286
s 8220
= 7 8221
imp 8222 89
all 8223
imp 8224 89
* 1 8221
+ 8226 5
= 1627 8227
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
imp 8225 8232
imp 8233 89
imp 8234 8197
imp 8190 8235
imp 6718 8059
imp 1202 8237
all 8238
spec 8239 5 1527
spec 8236 1 8240
mp 740 8241 1527
mp 6671 8242 1527
mp 7736 8219 8243
intro 8244
= 25 569
imp 8246 89
all 8247
imp 8248 89
spec 6814 252 6815
spec 6821 252 6822
mp 850 8251 1527
mp 8249 8250 8252
mp 8186 8253 1527
mp 740 8245 8254
mp 7627 1527 8255
intro 8256
* 6 747
s 8258
= 169 8259
imp 8260 89
all 8261
imp 8262 89
* 1 8259
+ 8264 17
= 127 8265
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
imp 8263 8270
imp 8271 89
subst 3972 5 252 1527 3980
* 846 780
s 8274
= 7 8275
imp 8276 89
all 8277
imp 8278 89
* 1 8275
+ 8280 5
= 1286 8281
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
imp 8279 8286
imp 8287 89
* 1540 747
s 8289
= 7 8290
imp 8291 89
all 8292
imp 8293 89
* 1 8290
+ 8295 5
= 127 8296
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
imp 8294 8301
imp 8302 89
= 619 8275
imp 8304 89
all 8305
imp 8306 89
+ 8280 127
= 1286 8308
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
imp 8307 8313
imp 8314 89
* 1540 1286
s 8316
= 1334 8317
imp 8318 89
all 8319
imp 8320 89
* 1 8317
+ 8322 252
= 1627 8323
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
imp 8321 8328
imp 8329 89
= 7 8317
imp 8331 89
all 8332
imp 8333 89
+ 8322 5
= 1627 8335
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 8334 8340
imp 8341 89
imp 8342 5347
imp 8330 8343
* 1924 1627
s 8345
= 169 8346
imp 8347 89
all 8348
imp 8349 89
* 1 8346
+ 8351 17
= 1723 8352
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 8350 8357
imp 8358 89
= 7 8346
imp 8360 89
all 8361
imp 8362 89
+ 8351 5
= 1723 8364
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
imp 8363 8369
imp 8370 89
imp 8371 104
imp 8359 8372
all 8373
* 356 1723
s 8375
= 169 8376
imp 8377 89
all 8378
imp 8379 89
* 1 8376
+ 8381 17
= 1822 8382
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 8380 8387
imp 8388 89
= 7 8376
imp 8390 89
all 8391
imp 8392 89
+ 8381 5
= 1822 8394
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
imp 8393 8399
imp 8400 89
imp 8401 104
imp 8389 8402
all 8403
all 8404
= 2849 519
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
imp 517 8410
imp 8411 89
= 2849 674
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
imp 673 8417
imp 8418 89
imp 8419 104
imp 8412 8420
all 8421
all 8422
all 8423
spec 687 780 1527
spec 8424 747 8425
spec 8405 252 8426
spec 8374 112 8427
spec 8344 1 8428
mp 8315 8429 1527
mp 8288 8430 1527
subst 8303 112 1 8431 1527
intro 8432
* 6 1286
s 8434
= 169 8435
imp 8436 89
all 8437
imp 8438 89
* 1 8435
+ 8440 17
= 1627 8441
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
imp 8439 8446
imp 8447 89
= 1 569
refl 252
law 8450
subst 8449 252 5 8273 8451
subst 8448 5 252 8452 1527
mp 8288 8433 8453
subst 8272 252 5 8273 8454
mp 7627 1527 8455
intro 8456
mp 8186 8257 8457
intro 8458
dne 8459
intro 8460
intro 8461
gen 8462
gen 8463
mp 7962 8184 8464
intro 8465
intro 8466
mp 7984 1527 1527
intro 8468
intro 8469
mp 7986 1527 8470
intro 8471
dne 8472
mp 7984 8467 8473
intro 8474
mp 7980 1527 1527
intro 8476
intro 8477
mp 7986 1527 8478
intro 8479
dne 8480
mp 7980 8475 8481
intro 8482
mp 7987 8483 1527
mp 8183 1527 8484
intro 8485
gen 8486
mp 7989 8176 8487
intro 8488
dne 8489
mp 7965 1527 8490
intro 8491
gen 8492
mp 7941 7958 8493
intro 8494
dne 8495
mp 7939 1527 8496
intro 8497
gen 8498
mp 7862 2417 8499
intro 8500
dne 8501
intro 8502
= 25 168
imp 8504 89
all 8505
imp 8506 89
imp 186 108
imp 8507 8508
spec 124 193 8122
spec 8509 17 8510
spec 102 1 1527
mp 102 8511 8512
mp 480 8513 1527
mp 337 8503 8514
intro 8515
intro 8516
gen 8517
mp 7882 7928 8518
mp 7865 7869 8519
intro 8520
intro 8521
intro 8522
gen 8523
gen 8524
gen 8525
gen 8526
mp 721 7852 8527
intro 8528
+ 527 5
= 8530 252
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
imp 673 8535
imp 8536 89
+ 527 17
= 8538 252
imp 8539 89
all 8540
imp 8541 89
imp 8542 89
imp 517 8543
imp 8544 89
= 722 7967
imp 8546 89
all 8547
imp 8548 89
* 7967 1
+ 8550 112
= 8551 569
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
imp 8549 8556
imp 8557 89
= 7 7967
imp 8559 89
all 8560
imp 8561 89
+ 8550 5
= 8563 569
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
imp 8562 8568
imp 8569 89
imp 8570 1708
imp 8558 8571
* 7998 1
+ 8573 17
= 8574 576
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
imp 8002 8579
imp 8580 89
= 7 7998
imp 8582 89
all 8583
imp 8584 89
+ 8573 5
= 8586 576
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
imp 8585 8591
imp 8592 89
imp 8593 104
imp 8581 8594
all 8595
= 644 747
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
imp 643 8601
imp 8602 89
= 362 747
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
imp 360 8608
imp 8609 89
imp 8610 104
imp 8603 8611
all 8612
all 8613
spec 663 127 1527
spec 8614 237 8615
spec 8596 5 8616
spec 8572 1 8617
+ 7972 5
= 569 8619
imp 8620 89
all 8621
imp 8622 89
imp 8623 89
imp 8562 8624
imp 8625 89
imp 8626 8570
* 571 1
+ 8628 5
= 8629 576
imp 8630 89
all 8631
imp 8632 89
imp 8633 89
imp 575 8634
imp 8635 89
imp 585 8636
all 8637
= 747 244
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
imp 242 8643
imp 8644 89
= 376 747
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
imp 242 8650
imp 8651 89
imp 8645 8652
all 8653
all 8654
spec 668 127 1527
spec 8655 112 8656
spec 8638 17 8657
spec 8627 5 8658
mp 526 8659 1527
mp 8545 8618 8660
spec 8627 1 8658
mp 681 8662 1527
mp 8537 8661 8663
intro 8664
intro 8665
gen 8666
gen 8667
gen 8668
gen 8669
gen 8670
mp 688 8529 8671
intro 8672
mp 242 1527 1527
intro 8674
intro 8675
mp 250 1527 8676
intro 8677
dne 8678
mp 242 1527 8679
mp 248 1527 1527
intro 8681
intro 8682
mp 250 1527 8683
intro 8684
dne 8685
spec 8540 1 1527
* 485 5
+ 8688 17
= 8689 1
= 1 252
refl 127
law 8692
subst 8691 127 244 1527 8693
= 8689 42
= 527 518
spec 66 238 1527
spec 8696 1 8697
refl 376
law 8699
subst 8695 375 243 8698 8700
subst 8690 244 127 8694 8701
mp 377 8687 8702
intro 8703
mp 8542 1527 8704
intro 8705
gen 8706
mp 247 8686 8707
intro 8708
dne 8709
mp 380 8680 8710
intro 8711
intro 8712
gen 8713
gen 8714
gen 8715
gen 8716
mp 669 8673 8717
intro 8718
imp 630 89
all 8720
+ 625 17
= 626 8722
= 2108 4886
= 127 112
imp 8724 8725
= 4865 13
= 252 5
imp 8727 8728
all 8729
spec 46 112 1527
spec 8730 17 8731
spec 8726 625 8732
+ 5474 127
= 8734 1
= 569 1
* 620 1
+ 8737 112
+ 5474 112
= 8738 8739
= 722 620
imp 8741 89
all 8742
imp 8743 89
= 619 846
imp 8745 89
all 8746
imp 8747 89
+ 1053 112
= 8749 569
+ 8737 127
= 8751 569
imp 8752 204
imp 8750 8753
imp 8748 8754
= 1334 1540
imp 8756 89
all 8757
imp 8758 89
+ 1206 127
= 8760 576
* 846 1
+ 8762 252
= 8763 576
imp 8764 204
imp 8761 8765
imp 8759 8766
all 8767
= 1758 1924
imp 8769 89
all 8770
imp 8771 89
+ 1541 252
= 8773 747
* 1540 1
+ 8775 17
= 8776 747
imp 8777 204
imp 8774 8778
imp 8772 8779
all 8780
all 8781
= 619 2132
imp 8783 89
all 8784
imp 8785 89
+ 1925 112
= 8787 780
* 1924 1
+ 8789 17
= 8790 780
imp 8791 204
imp 8788 8792
imp 8786 8793
all 8794
all 8795
all 8796
= 626 1286
= 629 1286
imp 8799 204
imp 8798 8800
imp 624 8801
all 8802
all 8803
all 8804
all 8805
spec 638 252 1527
spec 8806 127 8807
spec 8797 17 8808
spec 8782 112 8809
spec 8768 1 8810
spec 8755 5 8811
mp 8744 8812 1527
mp 630 8813 1527
mp 627 8814 1527
mp 108 2614 8815
= 1334 846
imp 8817 89
all 8818
imp 8819 89
= 8734 569
= 8738 569
imp 8822 337
imp 8821 8823
imp 8820 8824
= 1758 1540
imp 8826 89
all 8827
imp 8828 89
+ 1206 252
= 8830 576
+ 8762 127
= 8832 576
imp 8833 204
imp 8831 8834
imp 8829 8835
all 8836
= 2753 1924
imp 8838 89
all 8839
imp 8840 89
+ 1541 569
= 8842 747
imp 8843 8778
imp 8841 8844
all 8845
all 8846
spec 8797 112 8808
spec 8847 17 8848
spec 8837 5 8849
spec 8825 1 8850
mp 624 8851 1527
mp 627 8852 1527
mp 630 8853 1527
mp 204 8816 8854
subst 3972 5 1 8855 3980
subst 3119 1 5 8856 3186
refl 8722
law 8858
subst 8740 5 1 8857 8859
= 1 8749
refl 629
law 8862
subst 8861 629 252 1527 8863
subst 8736 629 8722 8860 8864
subst 8735 252 8722 8865 1527
mp 8723 8733 8866
mp 5346 1527 8867
intro 8868
gen 8869
mp 8721 1527 8870
intro 8871
dne 8872
mp 37 1527 8873
intro 8874
gen 8875
mp 647 1527 8876
intro 8877
dne 8878
intro 8879
mp 655 1527 1527
intro 8881
intro 8882
mp 657 1527 8883
intro 8884
dne 8885
mp 655 8880 8886
intro 8887
mp 360 1527 1527
intro 8889
intro 8890
mp 657 1527 8891
intro 8892
dne 8893
mp 360 8888 8894
intro 8895
mp 658 8896 1527
intro 8897
mp 648 1527 1527
intro 8899
intro 8900
mp 650 1527 8901
intro 8902
dne 8903
mp 648 8898 8904
intro 8905
mp 643 1527 1527
intro 8907
intro 8908
mp 650 1527 8909
intro 8910
dne 8911
mp 643 8906 8912
intro 8913
mp 651 8914 1527
intro 8915
intro 8916
gen 8917
gen 8918
gen 8919
gen 8920
mp 664 8719 8921
intro 8922
s 8734
+ 8924 1
= 8925 8734
imp 8926 89
all 8927
imp 8928 89
spec 181 626 1527
+ 8749 1
= 8931 8734
imp 8932 89
all 8933
imp 8934 89
= 8925 8749
imp 8936 89
all 8937
imp 8938 89
+ 5826 252
s 8940
+ 8941 1
* 846 17
+ 8943 127
= 8942 8944
imp 8945 89
all 8946
imp 8947 89
+ 8944 1
= 8949 5
imp 8950 89
all 8951
imp 8952 89
= 8942 5
imp 8954 89
all 8955
imp 8956 89
imp 8953 8957
imp 8948 8958
* 1540 127
+ 8960 569
s 8961
+ 8962 1
= 8963 17
imp 8964 89
all 8965
imp 8966 89
= 8963 5
imp 8968 89
all 8969
imp 8970 89
imp 108 8971
imp 8967 8972
all 8973
s 626
spec 125 8975 1527
spec 8974 629 8976
spec 8959 626 8977
+ 5474 620
+ 8979 1
= 8980 8749
imp 8981 89
all 8982
imp 8983 89
= 8925 8979
imp 8985 89
all 8986
imp 8987 89
+ 5826 846
= 8942 8989
imp 8990 89
all 8991
imp 8992 89
+ 8989 1
= 8994 5
imp 8995 89
all 8996
imp 8997 89
imp 8998 8957
imp 8993 8999
+ 625 618
spec 8974 9001 8976
spec 9000 629 9002
+ 5474 618
+ 9004 1
= 9005 8979
imp 9006 89
all 9007
imp 9008 89
= 8925 9004
imp 9010 89
all 9011
imp 9012 89
+ 5826 620
= 8942 9014
imp 9015 89
all 9016
imp 9017 89
+ 9014 1
= 9019 5
imp 9020 89
all 9021
imp 9022 89
imp 9023 8957
imp 9018 9024
+ 625 356
spec 8974 9026 8976
spec 9025 9001 9027
= 8975 9026
= 8924 1
imp 9030 8957
spec 110 8975 1527
spec 9031 9026 9032
= 1 9004
addS 625 112
law 9035
refl 9026
law 9037
subst 9034 9026 8975 9036 9038
mp 9029 9033 9039
mp 9013 9028 9040
+ 5474 1
= 9042 5474
imp 9043 89
all 9044
imp 9045 89
+ 5826 1
= 9047 5826
imp 9048 89
all 9049
imp 9050 89
+ 5826 5
= 9019 9052
imp 9053 89
all 9054
imp 9055 89
imp 2674 9056
imp 9051 9057
+ 8960 1
= 9059 8960
imp 9060 89
all 9061
imp 9062 89
+ 8960 17
+ 9064 1
+ 8960 5
= 9065 9066
imp 9067 89
all 9068
imp 9069 89
imp 108 9070
imp 9063 9071
all 9072
+ 6992 1
= 9074 112
imp 9075 89
all 9076
imp 9077 89
+ 6992 17
+ 9079 1
= 9080 135
imp 9081 89
all 9082
imp 9083 89
imp 108 9084
imp 9078 9085
all 9086
all 9087
spec 144 625 1527
spec 9088 625 9089
spec 9073 356 9090
spec 9058 618 9091
spec 92 625 1527
mp 9046 9092 9093
mp 624 9094 1527
mp 9009 9041 9095
mp 8988 9003 9096
+ 1053 1
= 9098 8749
imp 9099 89
all 9100
imp 9101 89
= 8980 1053
imp 9103 89
all 9104
imp 9105 89
= 8994 8943
imp 9107 89
all 9108
imp 9109 89
+ 8943 1
= 9111 5
imp 9112 89
all 9113
imp 9114 89
imp 9115 8998
imp 9110 9116
+ 8960 1540
+ 9118 1
= 9119 17
imp 9120 89
all 9121
imp 9122 89
= 9119 5
imp 9124 89
all 9125
imp 9126 89
imp 108 9127
imp 9123 9128
all 9129
spec 125 9001 1527
spec 9130 628 9131
spec 9117 629 9132
* 620 168
+ 9134 1
= 9135 1053
imp 9136 89
all 9137
imp 9138 89
= 8980 9134
imp 9140 89
all 9141
imp 9142 89
* 846 356
= 8994 9144
imp 9145 89
all 9146
imp 9147 89
+ 9144 1
= 9149 5
imp 9150 89
all 9151
imp 9152 89
imp 9153 8998
imp 9148 9154
* 618 6
spec 9130 9156 9131
spec 9155 628 9157
= 9001 9156
= 8979 1
imp 9160 8998
spec 110 9001 1527
spec 9161 9156 9162
= 1 9134
mulS 618 5
law 9165
refl 9156
law 9167
subst 9164 9156 9001 9166 9168
mp 9159 9163 9169
mp 9143 9158 9170
= 9149 1206
imp 9172 89
all 9173
imp 9174 89
imp 2473 9175
imp 5825 9176
= 2753 1540
imp 9178 89
all 9179
imp 9180 89
* 1540 17
+ 9182 1
= 9183 1541
imp 9184 89
all 9185
imp 9186 89
imp 108 9187
imp 9181 9188
all 9189
= 2806 112
imp 9191 89
all 9192
imp 9193 89
* 1924 17
+ 9195 1
= 9196 148
imp 9197 89
all 9198
imp 9199 89
imp 108 9200
imp 9194 9201
all 9202
all 9203
spec 157 618 1527
spec 9204 618 9205
spec 9190 6 9206
spec 9177 1 9207
mp 5821 9208 5859
mp 186 9209 1527
mp 9139 9171 9210
mp 9106 9133 9211
= 629 629
spec 9100 17 1527
mp 9213 9214 8863
intro 9215
mp 9102 9212 9216
mp 8984 9097 9217
mp 8939 8978 9218
= 629 626
= 8749 1
imp 9221 8953
spec 110 629 1527
spec 9222 626 9223
= 1 8734
refl 626
law 9226
subst 9225 626 252 1527 9227
subst 9221 252 626 9228 1527
mp 9220 9224 9229
mp 8935 9219 9230
mp 8929 8930 9231
intro 9232
mp 186 9233 6160
intro 9234
dne 9235
intro 9236
intro 9237
intro 9238
gen 9239
gen 9240
gen 9241
gen 9242
gen 9243
gen 9244
mp 639 8923 9245
intro 9246
imp 3119 89
spec 210 1 1527
spec 209 5 9249
imp 345 337
spec 206 5 1527
spec 9251 1 9252
mp 200 9253 1527
mp 204 9250 9254
imp 1708 121
spec 110 5 1527
spec 9256 1 9257
subst 3119 1 5 1527 3186
mp 104 9258 9259
mp 108 1527 9260
intro 9261
mp 9248 9255 9262
intro 9263
gen 9264
gen 9265
mp 617 9247 9266
intro 9267
+ 5 243
= 9269 127
spec 8117 243 1527
* 5 485
+ 17 9272
= 9273 1
= 25 42
spec 15 5 1527
spec 9275 243 9276
subst 9274 244 127 8694 9277
mp 9270 9271 9278
intro 9279
mp 8119 1527 9280
intro 9281
gen 9282
mp 247 8686 9283
intro 9284
dne 9285
intro 9286
gen 9287
gen 9288
gen 9289
gen 9290
mp 614 9268 9291
intro 9292
* 6 252
s 9294
* 9295 1
* 7967 17
s 9297
= 9296 9298
imp 9299 89
all 9300
imp 9301 89
imp 2446 9302
all 9303
imp 9304 89
all 9305
imp 204 425
imp 302 9307
all 9308
* 6 569
s 9310
* 9311 1
* 6592 17
s 9313
= 9312 9314
imp 9315 89
all 9316
imp 9317 89
imp 480 9318
all 9319
imp 9320 89
all 9321
imp 9322 89
imp 9309 9323
imp 417 9324
spec 499 17 1527
spec 9325 5 9326
mp 550 9327 1527
mp 557 9328 1527
+ 7972 112
= 5 9330
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
imp 8549 9335
imp 9336 89
imp 756 7627
imp 740 9338
all 9339
all 9340
imp 9341 89
imp 9337 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
s 8688
* 484 252
+ 9349 17
* 9348 9350
+ 252 9351
= 9352 519
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
imp 517 9357
imp 9358 89
* 7998 112
s 9360
* 7997 576
+ 9362 127
* 9361 9363
+ 576 9364
= 9365 578
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
imp 575 9370
imp 9371 89
imp 585 9372
imp 568 9373
all 9374
all 9375
imp 9376 89
imp 9359 9377
imp 9378 89
s 375
* 237 127
+ 9381 5
* 9380 9382
+ 127 9383
spec 9345 9384 1527
= 25 484
imp 9386 89
all 9387
imp 9388 89
imp 121 6820
spec 175 5 1527
spec 9390 237 9391
= 128 484
imp 9393 89
all 9394
imp 9395 89
= 25 127
imp 9397 89
all 9398
imp 9399 89
= 113 252
imp 9401 89
all 9402
imp 9403 89
imp 2378 121
imp 9404 9405
= 128 17
imp 9407 89
all 9408
imp 9409 89
imp 108 692
imp 9410 9411
all 9412
spec 125 5 1527
spec 9413 112 9414
spec 9406 237 9415
mp 9400 9416 1527
+ 6490 1
= 9418 484
imp 9419 89
all 9420
imp 9421 89
= 128 6490
imp 9423 89
all 9424
imp 9425 89
* 51 252
= 1277 9427
imp 9428 89
all 9429
imp 9430 89
+ 9427 1
= 9432 5
imp 9433 89
all 9434
imp 9435 89
imp 9436 2378
imp 9431 9437
= 1617 17
imp 9439 89
all 9440
imp 9441 89
imp 108 7420
imp 9442 9443
all 9444
spec 125 112 1527
spec 9445 5953 9446
spec 9438 237 9447
= 112 5953
imp 5347 2378
spec 110 112 1527
spec 9450 5953 9451
= 1 6490
spec 56 112 1527
refl 5953
law 9455
subst 9453 5953 112 9454 9456
mp 9449 9452 9457
mp 9426 9448 9458
= 128 127
imp 9460 89
all 9461
imp 9462 89
= 289 356
imp 9464 89
all 9465
imp 9466 89
= 289 618
imp 9468 89
all 9469
imp 9470 89
= 9432 625
imp 9472 89
all 9473
imp 9474 89
imp 2378 9475
imp 9471 9476
= 289 620
imp 9478 89
all 9479
imp 9480 89
+ 5560 1
= 9482 1053
imp 9483 89
all 9484
imp 9485 89
imp 108 9486
imp 9481 9487
all 9488
= 9482 148
imp 9490 89
all 9491
imp 9492 89
imp 108 9493
imp 550 9494
all 9495
all 9496
spec 157 51 1527
spec 9497 168 9498
spec 9489 112 9499
spec 9477 112 9500
spec 293 17 1527
mp 9467 9501 9502
spec 92 112 1527
mp 9463 9503 9504
mp 9422 9459 9505
mp 9396 9417 9506
mp 9389 9392 9507
mp 517 1527 9508
* 1 9382
+ 9510 127
* 9511 238
+ 9512 5
= 9384 9513
spec 9354 9511 1527
s 527
* 9516 9350
+ 252 9517
* 1 9350
+ 9519 252
* 9520 485
+ 9521 17
= 9518 9522
s 8550
* 7966 569
+ 9525 5
* 9524 9526
+ 569 9527
* 1 9526
+ 9529 569
* 9530 7967
+ 9531 5
= 9528 9532
all 9533
s 8573
* 7997 17
+ 9536 5
* 9535 9537
+ 17 9538
* 1 9537
+ 9540 17
* 9541 7998
+ 9542 5
= 9539 9543
all 9544
all 9545
spec 512 237 1527
spec 9546 127 9547
spec 9534 5 9548
spec 9523 1 9549
mp 9514 9515 9550
intro 9551
mp 9356 9509 9552
intro 9553
mp 9359 1527 9554
= 8628 9364
imp 9556 89
all 9557
imp 9558 89
* 7154 1
= 9560 5
imp 9561 89
all 9562
imp 9563 89
+ 747 5
= 9565 7191
imp 9566 89
all 9567
imp 9568 89
imp 9569 89
imp 7190 9570
imp 9571 89
imp 9564 9572
imp 7198 9573
+ 9525 112
* 9298 9575
= 169 7200
imp 9577 89
all 9578
imp 9579 89
+ 7205 17
= 780 9581
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
imp 9580 9586
imp 9587 89
* 7200 1
= 9589 5
imp 9590 89
all 9591
imp 9592 89
+ 780 5
= 9594 9581
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
imp 9580 9599
imp 9600 89
imp 9593 9601
imp 9588 9602
all 9603
= 169 7744
imp 9605 89
all 9606
imp 9607 89
+ 7749 17
= 1286 9609
imp 9610 89
all 9611
imp 9612 89
imp 9613 89
imp 9608 9614
imp 9615 89
* 7744 1
= 9617 5
imp 9618 89
all 9619
imp 9620 89
+ 1286 5
= 9622 9609
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
imp 9608 9627
imp 9628 89
imp 9621 9629
imp 9616 9630
all 9631
all 9632
= 1627 519
imp 9634 89
all 9635
imp 9636 89
imp 9637 89
imp 517 9638
imp 9639 89
+ 1627 5
= 9641 519
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
imp 517 9646
imp 9647 89
imp 531 9648
imp 9640 9649
all 9650
all 9651
all 9652
spec 545 569 1527
spec 9653 252 9654
spec 9633 5 9655
spec 9604 1 9656
spec 9574 9576 9657
mp 585 9658 1527
= 8628 9361
imp 9660 89
all 9661
imp 9662 89
* 846 576
s 9664
* 9665 127
s 9666
= 9560 9667
imp 9668 89
all 9669
imp 9670 89
* 9667 5
= 9560 9672
imp 9673 89
all 9674
imp 9675 89
imp 9671 9676
= 9589 17
imp 9678 89
all 9679
imp 9680 89
= 9589 69
imp 9682 89
all 9683
imp 9684 89
imp 9681 9685
all 9686
spec 322 9295 1527
spec 9687 9298 9688
spec 9677 9575 9689
= 7 569
imp 9691 89
all 9692
imp 9693 89
* 6 576
s 9695
* 9696 1
= 9697 9667
imp 9698 89
all 9699
imp 9700 89
imp 9694 9701
spec 9702 5 1527
mp 568 9703 1527
mp 9663 9690 9704
mp 9559 9659 9705
intro 9706
intro 9707
gen 9708
gen 9709
mp 9376 9555 9710
intro 9711
mp 9379 9385 9712
intro 9713
mp 9347 1527 9714
intro 9715
gen 9716
mp 9306 9329 9717
intro 9718
dne 9719
intro 9720
intro 9721
intro 9722
gen 9723
gen 9724
gen 9725
gen 9726
mp 609 9293 9727
intro 9728
mp 517 1527 1527
intro 9730
intro 9731
mp 525 1527 9732
intro 9733
dne 9734
mp 517 1527 9735
mp 523 1527 1527
intro 9737
intro 9738
mp 525 1527 9739
intro 9740
dne 9741
+ 569 17
= 9743 9330
imp 9744 89
all 9745
imp 9746 89
= 8550 17
imp 9748 89
all 9749
+ 576 112
+ 8003 127
= 9751 9752
imp 9753 89
all 9754
imp 9755 89
* 8 7967
+ 9757 112
= 9743 9758
spec 9754 8 1527
* 18 7998
+ 9761 127
= 4886 9762
* 5 7967
+ 9764 112
= 1 576
refl 569
law 9767
subst 9766 569 9765 1527 9768
* 17 7998
+ 9770 127
+ 9771 1
= 9772 9762
* 7998 5
= 1 9774
refl 8550
law 9776
subst 9775 8550 17 1527 9777
subst 5350 17 8550 9778 5358
+ 9771 9774
= 9780 1
* 127 252
* 1 9782
* 5 9782
+ 253 112
+ 9784 9785
+ 5 9786
+ 3354 9787
+ 9783 9788
+ 1 9789
= 1 9762
= 9762 1
+ 9784 253
+ 5 9793
+ 3354 9794
+ 9783 9795
+ 1 9796
+ 9797 112
* 252 569
* 5 9799
* 17 9799
+ 9801 5348
+ 17 9802
+ 975 9803
+ 9800 9804
+ 5 9805
+ 9806 127
= 9807 1
+ 9796 112
+ 1 9809
+ 9805 127
+ 5 9811
= 9812 8
= 9811 1
+ 9795 112
+ 9783 9815
+ 9804 127
+ 9800 9817
+ 9800 1
= 9818 9819
= 9817 1
+ 9794 112
+ 3354 9822
+ 9803 127
+ 975 9824
= 9825 3330
= 9824 1
+ 9793 112
+ 5 9828
+ 9802 127
+ 17 9830
= 9831 25
+ 9802 1
+ 5348 1
+ 9801 9834
= 9833 9835
* 569 576
* 112 9837
+ 9838 5
+ 9839 1
+ 9838 8
= 9840 9841
all 9842
spec 23 9784 1527
spec 9843 253 9844
spec 9836 112 9845
refl 9829
law 9847
subst 9832 9828 9786 9846 9848
+ 9803 1
+ 17 9833
= 9850 9851
+ 112 8
= 159 9853
all 9854
spec 23 5 1527
spec 9855 9793 9856
spec 9852 112 9857
subst 9827 9829 9787 9849 9858
refl 9823
law 9860
subst 9826 9822 9787 9859 9861
+ 9804 1
+ 975 9850
= 9863 9864
+ 3335 5
+ 9866 1
+ 3335 8
= 9867 9868
all 9869
spec 23 3354 1527
spec 9870 9794 9871
spec 9865 112 9872
subst 9821 9823 9788 9862 9873
refl 9816
law 9875
subst 9820 9815 9788 9874 9876
+ 9805 1
+ 9800 9863
= 9878 9879
* 17 9837
+ 9881 5
+ 9882 1
+ 9881 8
= 9883 9884
all 9885
spec 23 9783 1527
spec 9886 9795 9887
spec 9880 112 9888
subst 9814 9816 9789 9877 9889
refl 9810
law 9891
subst 9813 9809 9789 9890 9892
+ 9806 1
+ 5 9878
= 9894 9895
spec 23 1 1527
spec 22 9796 9897
spec 9896 112 9898
subst 9808 9810 9790 9893 9899
= 9762 2108
= 9761 1
+ 9782 252
+ 51 9903
* 13 9904
+ 5 17
+ 9799 569
+ 51 9907
* 9906 9908
= 9909 1
+ 9783 3354
+ 1 9911
+ 9912 9794
+ 9800 975
+ 5 9914
+ 9915 9803
= 9916 1
+ 9911 9794
+ 1 9918
+ 9914 9803
+ 5 9920
= 9921 8
+ 9914 1
+ 9800 3330
= 9923 9924
spec 9886 3354 9887
spec 9925 9794 9926
refl 9919
law 9928
subst 9922 9918 9796 9927 9929
+ 9915 1
+ 5 9923
= 9931 9932
spec 22 9911 9897
spec 9933 9794 9934
subst 9917 9919 9797 9930 9935
* 1 9904
* 5 9904
+ 9937 9938
* 5 9908
* 17 9908
+ 9940 9941
= 9942 1
+ 9912 9938
+ 9915 9941
= 9945 9931
= 9941 1
* 5 9903
+ 2534 9948
* 17 9907
+ 2544 9950
= 9951 1
+ 5 9948
+ 17 9950
= 9954 25
+ 9799 1
* 17 9956
+ 9801 70
= 9957 9958
* 112 8
+ 148 311
= 9960 9961
all 9962
spec 74 5 1527
spec 9963 9782 9964
spec 9959 252 9965
refl 9953
law 9967
subst 9955 9948 9793 9966 9968
+ 1 9950
= 9951 9970
refl 9949
law 9972
subst 9971 2534 5 4604 9973
subst 9952 9953 9794 9969 9974
* 17 289
+ 2544 70
= 9976 9977
spec 9963 51 9964
spec 9978 9903 9979
subst 9947 9949 9794 9975 9980
refl 9944
law 9982
subst 9946 9938 9794 9981 9983
+ 1 9941
= 9942 9985
= 9940 1
* 1 9903
+ 52 9988
* 5 9907
+ 2534 9990
= 9991 1
+ 1 9988
+ 5 9990
= 9994 8
* 5 9956
+ 9800 59
= 9996 9997
spec 74 1 1527
spec 73 9782 9999
spec 9998 252 10000
refl 9993
law 10002
subst 9995 9988 9911 10001 10003
+ 1 9990
= 9991 10005
refl 9989
law 10007
subst 10006 52 1 2592 10008
subst 9992 9993 9912 10004 10009
* 5 289
+ 2534 59
= 10011 10012
spec 73 51 9999
spec 10013 9903 10014
subst 9987 9989 9912 10010 10015
refl 9939
law 10017
subst 9986 9937 9912 10016 10018
subst 9943 9944 9913 9984 10019
* 9906 1
+ 59 70
= 10021 10022
spec 80 1 1527
spec 79 5 10024
spec 10023 9904 10025
subst 9910 9939 9913 10020 10026
subst 9910 9913 9797 9936 10027
* 13 7967
* 9906 7998
= 10030 10021
= 7998 1
+ 9903 51
+ 9907 51
= 10034 1
+ 51 252
+ 9782 10036
+ 9799 289
+ 51 9956
= 10038 10039
+ 9837 8
+ 9837 1
+ 5 10042
= 10041 10043
all 10044
spec 34 9782 1527
spec 10045 51 10046
spec 10040 252 10047
+ 9782 4926
+ 9799 2001
= 10050 9956
+ 1 569
= 1617 10052
spec 15 252 1527
spec 10053 51 10054
refl 10049
law 10056
subst 10051 4926 10036 10055 10057
+ 9907 1
+ 9799 1617
= 10059 10060
+ 9837 5
+ 10062 1
= 10063 10041
all 10064
spec 23 9782 1527
spec 10065 252 10066
spec 10061 51 10067
subst 10035 10049 10037 10058 10068
subst 10035 10037 9904 10048 10069
s 9903
= 1 10034
+ 9903 0
s 10073
+ 9907 0
s 10075
= 10076 193
add0 9903
law 10078
refl 10074
law 10080
subst 10077 10073 9903 10079 10081
addS 9903 0
law 10083
subst 10035 10074 10071 10082 10084
refl 10033
law 10086
subst 10072 10033 10071 10085 10087
= 7998 193
= 7997 1
* 4913 252
* 10036 569
= 10092 1
+ 252 9782
spec 10053 9782 10054
+ 9427 9782
* 51 569
+ 10097 9799
+ 1 9799
= 10098 10099
spec 56 252 1527
refl 10096
law 10102
subst 10100 9427 252 10101 10103
* 10036 1
+ 55 4023
= 10105 10106
+ 51 5
* 10108 1
+ 55 59
= 10109 10110
all 10111
spec 80 51 1527
spec 10112 127 10113
spec 10107 252 10114
subst 10093 10096 10094 10104 10115
subst 10093 10094 9903 10095 10116
= 7997 4662
= 620 1
= 1 4926
= 4926 1
= 4515 193
add0 127
law 10123
refl 2119
law 10125
subst 10122 2118 127 10124 10126
addS 127 0
law 10128
subst 10121 2119 618 10127 10129
refl 2106
law 10131
subst 10120 2106 618 10130 10132
subst 10119 2106 4913 4929 10133
refl 7966
law 10135
subst 10118 618 4913 10134 10136
subst 10090 10091 9903 10117 10137
refl 7967
law 10139
subst 10089 7966 9903 10138 10140
subst 10032 10071 10033 10088 10141
subst 10032 10033 9904 10070 10142
refl 10029
law 10144
subst 10031 7967 9904 10143 10145
= 9761 8003
spec 9275 1 9276
refl 9757
law 10149
subst 10147 8 13 10148 10150
subst 9902 10029 9905 10146 10151
subst 9902 9905 9797 10028 10152
refl 9758
law 10154
subst 9901 9757 9797 10153 10155
subst 9792 9798 9790 9900 10156
subst 9791 9758 9790 10157 10155
+ 9787 9912
+ 5348 127
+ 9801 10160
+ 17 10161
+ 10162 9915
= 10163 1
+ 3354 9786
+ 9783 10165
+ 1 10166
+ 5 10167
+ 975 10161
+ 9800 10169
+ 5 10170
+ 17 10171
= 10172 1
+ 5 10166
+ 1 10174
+ 17 10170
+ 5 10176
= 10177 8
= 10176 1
+ 5 10165
+ 9783 10180
+ 17 10169
+ 9800 10182
= 10183 9819
+ 17 3330
+ 975 25
= 10185 10186
+ 5 113
= 9853 10188
all 10189
spec 34 5 1527
spec 10190 3354 10191
spec 10187 9786 10192
refl 10181
law 10194
subst 10184 10180 9788 10193 10195
+ 17 9819
+ 9800 25
= 10197 10198
spec 10190 9783 10191
spec 10199 10165 10200
subst 10179 10181 9789 10196 10201
refl 10175
law 10203
subst 10178 10174 9789 10202 10204
spec 10190 1 10191
spec 32 10166 10206
subst 10173 10175 9790 10205 10207
+ 9786 9912
+ 5 10209
+ 10161 9915
+ 17 10211
= 10212 25
= 10211 1
+ 3354 9785
+ 9783 10215
+ 1 10216
+ 9784 10217
+ 975 10160
+ 9800 10219
+ 5 10220
+ 9801 10221
= 10222 1
+ 9784 10216
+ 1 10224
+ 9801 10220
+ 5 10226
= 10227 8
= 10226 1
+ 9784 10215
+ 9783 10230
+ 9801 10219
+ 9800 10232
= 10233 9819
+ 9801 3330
+ 9801 1
+ 975 10236
= 10235 10237
+ 9838 1
+ 5 10239
= 9841 10240
all 10241
spec 34 9784 1527
spec 10242 3354 10243
spec 10238 9785 10244
refl 10231
law 10246
subst 10234 10230 10165 10245 10247
+ 9801 9819
+ 9800 10236
= 10249 10250
spec 10242 9783 10243
spec 10251 10215 10252
subst 10229 10231 10166 10248 10253
refl 10225
law 10255
subst 10228 10224 10166 10254 10256
+ 9801 8
+ 5 10236
= 10258 10259
spec 10242 1 10243
spec 10260 10216 10261
subst 10223 10225 10167 10257 10262
+ 9785 9912
+ 9784 10264
+ 10160 9915
+ 9801 10266
= 10267 10236
= 10266 1
+ 3354 112
+ 9783 10270
+ 1 10271
+ 253 10272
+ 975 127
+ 9800 10274
+ 5 10275
+ 5348 10276
= 10277 1
+ 253 10271
+ 1 10279
+ 5348 10275
+ 5 10281
= 10282 8
= 10281 1
+ 253 10270
+ 9783 10285
+ 5348 10274
+ 9800 10287
= 10288 9819
+ 5348 3330
+ 975 9834
= 10290 10291
+ 1998 8
+ 1998 1
+ 5 10294
= 10293 10295
all 10296
spec 34 253 1527
spec 10297 3354 10298
spec 10292 112 10299
refl 10286
law 10301
subst 10289 10285 10215 10300 10302
+ 5348 9819
+ 9800 9834
= 10304 10305
spec 10297 9783 10298
spec 10306 10270 10307
subst 10284 10286 10216 10303 10308
refl 10280
law 10310
subst 10283 10279 10216 10309 10311
+ 5348 8
+ 5 9834
= 10313 10314
spec 10297 1 10298
spec 10315 10271 10316
subst 10278 10280 10217 10312 10317
+ 112 9912
+ 253 10319
+ 127 9915
+ 5348 10321
= 10322 9834
= 10321 1
+ 112 9911
+ 1 10325
+ 127 9914
+ 5 10327
= 10328 8
= 10327 1
+ 112 3354
+ 9783 10331
+ 127 975
+ 9800 10333
= 10334 9819
spec 2109 3354 2110
refl 10332
law 10337
subst 10335 10331 10270 10336 10338
+ 127 9819
+ 9800 128
= 10340 10341
+ 252 8
+ 5 1277
= 10343 10344
all 10345
spec 34 112 1527
spec 10346 9783 10347
spec 10342 3354 10348
subst 10330 10332 10271 10339 10349
refl 10326
law 10351
subst 10329 10325 10271 10350 10352
spec 10346 1 10347
spec 4920 9911 10354
subst 10324 10326 10272 10353 10355
refl 10320
law 10357
subst 10323 10319 10272 10356 10358
+ 10160 1
+ 5348 128
= 10360 10361
+ 1998 5
+ 10363 1
= 10364 10293
all 10365
spec 23 253 1527
spec 10366 112 10367
spec 10362 9912 10368
subst 10269 10320 10273 10359 10369
subst 10269 10273 10217 10318 10370
refl 10265
law 10372
subst 10268 10264 10217 10371 10373
+ 10161 1
+ 9801 10360
= 10375 10376
spec 9843 9785 9844
spec 10377 9912 10378
subst 10214 10265 10218 10374 10379
subst 10214 10218 10167 10263 10380
refl 10210
law 10382
subst 10213 10209 10167 10381 10383
+ 10162 1
+ 17 10375
= 10385 10386
spec 9855 9786 9856
spec 10387 9912 10388
subst 10164 10210 10168 10384 10389
subst 10164 10168 9790 10208 10390
+ 9787 8550
+ 10162 9774
= 10393 10385
= 9774 1
* 9904 1
* 9908 5
= 10397 1
* 9903 1
+ 55 10399
* 9907 5
+ 218 10401
= 10402 1
+ 1 10399
+ 5 10401
= 10405 8
= 10401 1
* 9782 1
+ 10408 4023
* 9799 5
* 569 5
+ 10410 10411
= 10412 1
+ 9783 4023
+ 9800 10411
= 10415 9819
* 569 1
= 10417 4662
spec 66 252 1527
spec 10418 1 10419
refl 10414
law 10421
subst 10416 4023 3354 10420 10422
+ 1 10411
= 10412 10424
= 10410 1
* 127 3354
* 252 975
= 10428 1
* 2068 252
* 253 1
* 5 4023
= 10431 10432
spec 85 127 4789
spec 10433 252 10434
* 4018 252
* 4803 569
= 10437 4662
= 4023 3354
spec 66 127 1527
spec 10439 1 10440
refl 10436
law 10442
subst 10438 4018 2068 10441 10443
= 1 10437
* 10411 1
* 569 59
= 10446 10447
all 10448
spec 86 127 1527
spec 10449 1 10450
spec 4806 252 10451
subst 10445 10436 10427 10452 10443
subst 10429 10436 10430 10444 10453
subst 10429 10430 9783 10435 10454
* 127 4023
* 252 10411
= 10457 4023
refl 10456
law 10459
subst 10458 4023 3354 10420 10460
* 9799 1
* 252 10417
= 10462 10463
spec 10449 252 10450
spec 10464 1 10465
subst 10426 10456 10427 10461 10466
subst 10426 10427 9783 10455 10467
refl 10409
law 10469
subst 10425 10408 9783 10468 10470
subst 10413 10414 9911 10423 10471
* 9907 1
+ 10462 10417
= 10473 10474
* 10062 1
* 9837 1
+ 10477 59
= 10476 10478
all 10479
spec 80 9782 1527
spec 10480 252 10481
spec 10475 1 10482
subst 10407 10409 9911 10472 10483
refl 10404
law 10485
subst 10406 10399 9911 10484 10486
+ 1 10401
= 10402 10488
spec 56 1 1527
refl 10400
law 10491
subst 10489 55 1 10490 10492
subst 10403 10404 9912 10487 10493
* 9908 1
+ 55 10473
= 10495 10496
spec 10112 9903 10113
spec 10497 1 10498
subst 10398 10400 9912 10494 10499
= 9774 64
subst 10501 7967 9904 10143 9777
subst 10395 10396 9912 10500 10502
refl 10392
law 10504
subst 10394 8550 9912 10503 10505
+ 1 9774
= 9780 10507
= 9771 1
= 9771 2108
= 9770 1
= 9770 70
refl 9764
law 10513
subst 10512 7967 9904 10143 10514
subst 10511 9938 9794 9981 10515
refl 9765
law 10517
subst 10510 9764 9794 10516 10518
subst 10509 9822 9787 9859 10519
+ 9765 8550
refl 10521
law 10522
subst 10508 9765 9787 10520 10523
subst 9781 10392 10159 10506 10524
subst 9781 10159 9790 10391 10525
subst 9781 9790 9758 10158 10526
subst 9773 8550 17 9779 10527
subst 9763 9765 569 9769 10528
mp 9759 9760 10529
intro 10530
mp 9756 1527 10531
intro 10532
gen 10533
mp 9750 1527 10534
intro 10535
dne 10536
mp 9747 1527 10537
intro 10538
gen 10539
mp 522 9742 10540
intro 10541
dne 10542
mp 536 9736 10543
intro 10544
intro 10545
intro 10546
gen 10547
gen 10548
gen 10549
gen 10550
gen 10551
mp 546 9729 10552
intro 10553
+ 4511 17
* 723 10555
+ 112 10556
= 10557 1
* 1 1393
* 17 112
* 1 10560
* 112 112
* 17 10562
* 1 10563
+ 17 10560
+ 5 10565
+ 10564 10566
+ 10561 10567
+ 10559 10568
+ 64 10569
* 5 10555
+ 10571 112
* 10572 618
+ 10573 17
= 1 10574
= 10574 1
+ 10564 10565
+ 10561 10577
+ 10559 10578
+ 64 10579
+ 10580 5
* 5 17
* 5 2460
* 112 127
* 5 10584
* 127 127
* 112 10586
* 5 10587
+ 112 10584
+ 10588 10589
+ 10585 10590
+ 10583 10591
+ 10582 10592
+ 10593 17
= 10594 1
+ 10579 5
+ 64 10596
+ 10592 17
+ 10582 10598
+ 10582 1
= 10599 10600
= 10598 1
+ 10578 5
+ 10559 10603
+ 10591 17
+ 10583 10605
+ 10583 1
= 10606 10607
= 10605 1
+ 10577 5
+ 10561 10610
+ 10590 17
+ 10585 10612
+ 10585 1
= 10613 10614
= 10612 1
+ 10565 5
+ 10564 10617
+ 10589 17
+ 10588 10619
+ 10588 1
= 10620 10621
= 10619 1
+ 5 10560
+ 17 10624
+ 112 25
+ 17 113
= 10626 10627
spec 4921 5 4922
spec 10628 10560 10629
+ 10560 5
+ 17 10631
+ 10584 17
+ 112 10633
= 10634 113
+ 10584 1
+ 1 10584
= 10636 10637
spec 15 10560 1527
spec 10638 5 10639
refl 10632
law 10641
subst 10635 10631 10624 10640 10642
+ 10589 1
+ 112 10636
= 10644 10645
spec 4939 10560 4940
spec 10646 5 10647
subst 10623 10632 10625 10643 10648
subst 10623 10625 10566 10630 10649
refl 10618
law 10651
subst 10622 10617 10566 10650 10652
+ 10590 1
+ 10588 10644
= 10654 10655
* 252 252
* 127 10657
* 17 10658
+ 10659 5
+ 10660 1
+ 10659 8
= 10661 10662
all 10663
spec 23 10564 1527
spec 10664 10565 10665
spec 10656 5 10666
subst 10616 10618 10567 10653 10667
refl 10611
law 10669
subst 10615 10610 10567 10668 10670
+ 10591 1
+ 10585 10654
= 10672 10673
* 17 9782
+ 10675 5
+ 10676 1
+ 10675 8
= 10677 10678
all 10679
spec 23 10561 1527
spec 10680 10577 10681
spec 10674 5 10682
subst 10609 10611 10568 10671 10683
refl 10604
law 10685
subst 10608 10603 10568 10684 10686
+ 10592 1
+ 10583 10672
= 10688 10689
* 17 854
+ 10691 5
+ 10692 1
+ 10691 8
= 10693 10694
all 10695
spec 23 10559 1527
spec 10696 10578 10697
spec 10690 5 10698
subst 10602 10604 10569 10687 10699
refl 10597
law 10701
subst 10601 10596 10569 10700 10702
+ 10593 1
+ 10582 10688
= 10704 10705
+ 10631 1
+ 10560 8
= 10707 10708
all 10709
spec 23 64 1527
spec 10710 10579 10711
spec 10706 5 10712
subst 10595 10597 10570 10703 10713
= 10574 42
= 10573 1
+ 10561 17
+ 64 10717
* 10718 2105
+ 10585 112
+ 10582 10720
* 10721 4913
= 10722 1
+ 64 10559
+ 10724 10578
+ 10582 10583
+ 10726 1
+ 10582 10607
= 10727 10728
spec 10710 10559 10711
spec 10729 10578 10730
* 64 2105
* 10717 2105
+ 10732 10733
* 10582 4913
* 10720 4913
+ 10735 10736
= 10737 1
+ 10724 10733
+ 10726 10736
= 10740 10727
= 10736 1
+ 10561 10564
+ 10743 10565
+ 10585 10588
+ 10745 1
+ 10585 10621
= 10746 10747
spec 10680 10564 10681
spec 10748 10565 10749
* 10561 2105
* 17 2105
+ 10751 10752
* 10585 4913
* 112 4913
+ 10754 10755
= 10756 1
+ 10743 10752
+ 10745 10755
= 10759 10746
= 10755 1
+ 2544 10560
* 112 51
+ 10763 10584
= 10764 10637
spec 53 17 1527
refl 10762
law 10767
subst 10765 2544 17 10766 10768
* 112 289
+ 10763 311
= 10770 10771
* 127 8
+ 4093 4018
= 10773 10774
all 10775
spec 74 17 1527
spec 10776 51 10777
spec 10772 112 10778
subst 10761 10762 10565 10769 10779
refl 10758
law 10781
subst 10760 10752 10565 10780 10782
+ 1 10755
= 10756 10784
= 10754 1
* 10561 51
* 10561 112
+ 10787 10788
* 10585 51
* 10585 127
+ 10790 10791
= 10792 1
+ 10561 10788
+ 10585 10791
= 10795 10614
= 10791 1
* 10560 112
* 1 10798
* 10584 127
* 5 10800
= 10801 59
* 10584 1
* 112 4018
= 10803 10804
all 4802
spec 86 17 1527
spec 10806 112 10807
spec 10805 112 10808
refl 10799
law 10810
subst 10802 10798 10563 10809 10811
* 10585 1
* 5 10803
= 10813 10814
spec 85 10560 4789
spec 10815 112 10816
subst 10797 10799 10564 10812 10817
refl 10794
law 10819
subst 10796 10788 10564 10818 10820
+ 1 10791
= 10792 10822
spec 53 10561 1527
refl 10789
law 10825
subst 10823 10787 10561 10824 10826
subst 10793 10794 10743 10821 10827
* 10585 289
+ 10790 10813
= 10829 10830
* 10675 8
* 10675 5
* 10675 1
+ 10833 10834
= 10832 10835
all 10836
spec 74 10561 1527
spec 10837 51 10838
spec 10831 112 10839
subst 10786 10789 10743 10828 10840
refl 10753
law 10842
subst 10785 10751 10743 10841 10843
subst 10757 10758 10744 10783 10844
* 10720 1
+ 10813 311
= 10846 10847
* 10676 1
+ 10834 59
= 10849 10850
all 10851
spec 80 10561 1527
spec 10852 17 10853
spec 10848 2105 10854
subst 10742 10753 10744 10845 10855
subst 10742 10744 10578 10750 10856
refl 10739
law 10858
subst 10741 10733 10578 10857 10859
+ 1 10736
= 10737 10861
= 10735 1
* 64 51
* 64 112
+ 10864 10865
* 10582 51
* 10582 127
+ 10867 10868
= 10869 1
+ 64 10865
+ 10582 10868
= 10872 10600
* 10582 1
* 5 70
= 10874 10875
spec 85 5 4789
spec 10876 112 10877
refl 10871
law 10879
subst 10873 10865 10559 10878 10880
+ 1 10868
= 10869 10882
spec 53 64 1527
refl 10866
law 10885
subst 10883 10864 64 10884 10886
subst 10870 10871 10724 10881 10887
* 10582 289
+ 10867 10874
= 10889 10890
* 10560 8
* 10560 5
* 10560 1
+ 10893 10894
= 10892 10895
all 10896
spec 74 64 1527
spec 10897 51 10898
spec 10891 112 10899
subst 10863 10866 10724 10888 10900
refl 10734
law 10902
subst 10862 10732 10724 10901 10903
subst 10738 10739 10725 10860 10904
* 10721 1
+ 10874 10846
= 10906 10907
* 10631 1
+ 10894 59
= 10909 10910
all 10911
spec 80 64 1527
spec 10912 10717 10913
spec 10908 2105 10914
subst 10723 10734 10725 10905 10915
subst 10723 10725 10580 10731 10916
* 10718 356
* 10721 618
= 10919 10906
refl 10918
law 10921
subst 10920 356 2105 2130 10922
* 1 618
= 10573 10924
= 10572 1
+ 64 10561
+ 10927 17
+ 10582 10585
+ 10929 1
+ 10582 10614
= 10930 10931
spec 10710 10561 10711
spec 10932 17 10933
= 10572 4886
= 10571 1
* 1 10624
* 5 25
+ 10582 59
= 10938 10939
spec 73 5 9999
spec 10940 10560 10941
= 10571 59
= 10555 1
= 10555 42
spec 4793 17 4794
refl 502
law 10947
subst 10945 406 10560 10946 10948
subst 10944 10631 10624 10640 10949
refl 505
law 10951
subst 10943 502 10624 10950 10952
subst 10936 10937 10927 10942 10953
refl 506
law 10955
subst 10935 505 10927 10954 10956
subst 10926 10928 10718 10934 10957
refl 507
law 10959
subst 10925 506 10718 10958 10960
subst 10716 10918 10719 10923 10961
subst 10716 10719 10580 10917 10962
refl 508
law 10964
subst 10715 507 10580 10963 10965
subst 10576 10581 10570 10714 10966
subst 10575 508 10570 10967 10965
+ 10564 10624
+ 10561 10969
+ 10559 10970
+ 64 10971
+ 17 10972
+ 17 10584
+ 10588 10974
+ 10585 10975
+ 10583 10976
+ 10582 10977
+ 112 10978
= 10979 1
+ 17 10971
+ 64 10981
+ 112 10977
+ 10582 10983
= 10984 10600
= 10983 1
+ 17 10970
+ 10559 10987
+ 112 10976
+ 10583 10989
= 10990 10607
= 10989 1
+ 17 10969
+ 10561 10993
+ 112 10975
+ 10585 10995
= 10996 10614
= 10995 1
+ 10564 10625
+ 112 10974
+ 10588 11000
= 11001 10621
refl 10999
law 11003
subst 11002 10625 10566 10630 11004
+ 112 10621
+ 10588 113
= 11006 11007
spec 4921 10564 4922
spec 11008 10624 11009
subst 10998 10999 10567 11005 11010
refl 10994
law 11012
subst 10997 10993 10567 11011 11013
+ 112 10614
+ 10585 113
= 11015 11016
spec 4921 10561 4922
spec 11017 10969 11018
subst 10992 10994 10568 11014 11019
refl 10988
law 11021
subst 10991 10987 10568 11020 11022
+ 112 10607
+ 10583 113
= 11024 11025
spec 4921 10559 4922
spec 11026 10970 11027
subst 10986 10988 10569 11023 11028
refl 10982
law 11030
subst 10985 10981 10569 11029 11031
+ 112 10600
+ 10582 113
= 11033 11034
spec 4921 64 4922
spec 11035 10971 11036
subst 10980 10982 10570 11032 11037
= 10557 113
= 10556 1
+ 1 1080
+ 51 11041
* 11042 10624
+ 5 939
+ 51 11044
* 11045 10974
= 11046 1
+ 10559 10743
+ 64 11048
+ 10624 11049
+ 10583 10745
+ 10582 11051
+ 10974 11052
= 11053 1
+ 10564 10560
+ 10561 11055
+ 10559 11056
+ 64 11057
+ 5 11058
+ 10588 10584
+ 10585 11060
+ 10583 11061
+ 10582 11062
+ 17 11063
= 11064 1
+ 5 11057
+ 64 11066
+ 17 11062
+ 10582 11068
= 11069 10600
= 11068 1
+ 5 11056
+ 10559 11072
+ 17 11061
+ 10583 11074
= 11075 10607
= 11074 1
+ 5 11055
+ 10561 11078
+ 17 11060
+ 10585 11080
= 11081 10614
+ 17 10621
+ 10588 25
= 11083 11084
spec 10190 10564 10191
spec 11085 10560 11086
refl 11079
law 11088
subst 11082 11078 10969 11087 11089
+ 17 10614
+ 10585 25
= 11091 11092
spec 10190 10561 10191
spec 11093 11055 11094
subst 11077 11079 10970 11090 11095
refl 11073
law 11097
subst 11076 11072 10970 11096 11098
+ 17 10607
+ 10583 25
= 11100 11101
spec 10190 10559 10191
spec 11102 11056 11103
subst 11071 11073 10971 11099 11104
refl 11067
law 11106
subst 11070 11066 10971 11105 11107
+ 17 10600
+ 10582 25
= 11109 11110
spec 10190 64 10191
spec 11111 11057 11112
subst 11065 11067 10972 11108 11113
+ 10560 11049
+ 5 11115
+ 10584 11052
+ 17 11117
= 11118 25
= 11117 1
+ 10560 11048
+ 64 11121
+ 10584 11051
+ 10582 11123
= 11124 10600
= 11123 1
+ 10560 10743
+ 10559 11127
+ 10584 10745
+ 10583 11129
= 11130 10607
= 11129 1
+ 10560 10564
+ 10561 11133
+ 10584 10588
+ 10585 11135
= 11136 10614
spec 10638 10564 10639
refl 11134
law 11139
subst 11137 11133 11055 11138 11140
+ 10584 10614
+ 10585 10636
= 11142 11143
+ 9782 8
+ 9782 1
+ 5 11146
= 11145 11147
all 11148
spec 34 10560 1527
spec 11149 10561 11150
spec 11144 10564 11151
subst 11132 11134 11056 11141 11152
refl 11128
law 11154
subst 11131 11127 11056 11153 11155
+ 10584 10607
+ 10583 10636
= 11157 11158
spec 11149 10559 11150
spec 11159 10743 11160
subst 11126 11128 11057 11156 11161
refl 11122
law 11163
subst 11125 11121 11057 11162 11164
+ 10584 10600
+ 10582 10636
= 11166 11167
spec 11149 64 11150
spec 11168 11048 11169
subst 11120 11122 11058 11165 11170
refl 11116
law 11172
subst 11119 11115 11058 11171 11173
+ 10974 1
+ 17 10636
= 11175 11176
spec 9855 10560 9856
spec 11177 11049 11178
subst 11054 11116 11059 11174 11179
subst 11054 11059 10972 11114 11180
* 51 10624
* 11041 10624
+ 11182 11183
* 51 10974
* 11044 10974
+ 11185 11186
= 11187 1
+ 10624 11183
+ 10974 11186
= 11190 11175
= 11186 1
+ 10559 10564
+ 10927 11193
+ 10583 10588
+ 10929 11195
= 11196 1
+ 10561 11193
+ 64 11198
+ 10585 11195
+ 10582 11200
= 11201 10600
+ 10585 10607
+ 10583 10614
= 11203 11204
+ 10675 1
+ 5 11206
= 10678 11207
all 11208
spec 34 10561 1527
spec 11209 10559 11210
spec 11205 10564 11211
refl 11199
law 11213
subst 11202 11198 11048 11212 11214
spec 10932 11193 10933
subst 11197 11199 11049 11215 11216
* 1080 10624
+ 10937 11218
* 5 10974
* 939 10974
+ 11220 11221
= 11222 1
+ 10927 11218
+ 10929 11221
= 11225 10930
= 11221 1
* 1080 5
* 1080 10560
+ 11228 11229
* 939 17
* 939 10584
+ 11231 11232
= 11233 1
+ 10559 11229
+ 10583 11232
= 11236 10607
= 11232 1
* 112 10560
* 1 11239
* 127 10584
* 5 11241
= 11242 59
= 11241 1
* 406 112
* 4511 127
= 11246 2068
refl 11245
law 11248
subst 11247 406 10560 10946 11249
= 1 11246
* 4511 1
* 127 311
= 11252 11253
spec 4807 17 4808
spec 11254 112 11255
subst 11251 11245 11239 11256 11249
subst 11244 11245 10798 11250 11257
subst 11244 10798 10563 10809 11258
refl 11240
law 11260
subst 11243 11239 10563 11259 11261
spec 4788 10560 4790
subst 11238 11240 10564 11262 11263
refl 11235
law 11265
subst 11237 11229 10564 11264 11266
+ 1 11232
= 11233 11268
= 11231 1
* 1 148
* 5 146
= 11272 59
spec 4793 5 4794
refl 11271
law 11275
subst 11273 148 1393 11274 11276
spec 4788 5 4790
subst 11270 11271 10559 11277 11278
refl 11230
law 11280
subst 11269 11228 10559 11279 11281
subst 11234 11235 11193 11267 11282
* 939 25
+ 11231 4786
= 11284 11285
* 17 252
* 11287 8
* 11287 5
* 11287 1
+ 11289 11290
= 11288 11291
all 11292
spec 74 1080 1527
spec 11293 5 11294
spec 11286 10560 11295
subst 11227 11230 11193 11283 11296
refl 11224
law 11298
subst 11226 11218 11193 11297 11299
+ 1 11221
= 11222 11301
refl 11219
law 11303
subst 11302 10937 10927 10942 11304
subst 11223 11224 11194 11300 11305
* 11044 1
+ 59 4786
= 11307 11308
spec 79 1080 10024
spec 11309 10624 11310
subst 11192 11219 11194 11306 11311
subst 11192 11194 11049 11217 11312
refl 11189
law 11314
subst 11191 11183 11049 11313 11315
+ 1 11186
= 11187 11317
= 11185 1
* 51 10560
+ 218 11320
* 51 10584
+ 5560 11322
= 11323 1
+ 5 11320
+ 17 11322
= 11326 25
spec 56 10560 1527
refl 11325
law 11329
subst 11327 11320 10560 11328 11330
+ 1 11322
= 11323 11332
spec 56 5 1527
refl 11321
law 11335
subst 11333 218 5 11334 11336
subst 11324 11325 10624 11331 11337
* 51 25
+ 5560 55
= 11339 11340
* 51 8
+ 218 55
= 11342 11343
all 11344
spec 74 51 1527
spec 11345 5 11346
spec 11341 10560 11347
subst 11319 11321 10624 11338 11348
refl 11184
law 11350
subst 11318 11182 10624 11349 11351
subst 11188 11189 11050 11316 11352
* 11045 1
+ 55 11307
= 11354 11355
spec 10112 11041 10113
spec 11356 10624 11357
subst 11047 11184 11050 11353 11358
subst 11047 11050 10972 11181 11359
* 11042 502
* 11045 10555
= 11362 11354
refl 11361
law 11364
subst 11363 502 10624 10950 11365
* 1 10555
= 10556 11367
= 723 1
+ 11041 51
+ 11044 51
= 11371 1
+ 51 1080
+ 1 11373
+ 5 289
+ 51 8
= 11375 11376
spec 34 1 1527
spec 33 51 11378
spec 11377 1080 11379
+ 1080 51
+ 1 11381
+ 939 51
+ 5 11383
= 11384 8
+ 939 1
+ 1 939
= 11386 11387
spec 15 1080 1527
spec 11388 51 11389
refl 11382
law 11391
subst 11385 11381 11373 11390 11392
+ 11044 1
+ 5 11386
= 11394 11395
spec 22 1080 9897
spec 11396 51 11397
subst 11372 11382 11374 11393 11398
subst 11372 11374 11042 11380 11399
s 11041
= 1 11371
+ 11041 0
s 11403
+ 11044 0
s 11405
= 11406 193
add0 11041
law 11408
refl 11404
law 11410
subst 11407 11403 11041 11409 11411
addS 11041 0
law 11413
subst 11372 11404 11401 11412 11414
refl 11370
law 11416
subst 11402 11370 11401 11415 11417
= 723 193
= 625 1
* 2105 1
* 4913 5
= 11422 1
+ 55 311
+ 218 4093
= 11425 1
+ 1 311
+ 5 4093
= 11428 8
refl 11427
law 11430
subst 11429 311 1080 4795 11431
+ 1 4093
= 11425 11433
refl 11424
law 11435
subst 11434 55 1 10490 11436
subst 11426 11427 11041 11432 11437
* 4913 1
+ 55 4018
= 11439 11440
spec 10112 112 10113
spec 11441 1 11442
subst 11423 11424 11041 11438 11443
= 625 64
refl 361
law 11446
subst 11445 356 2105 2130 11447
subst 11420 11421 11041 11444 11448
refl 501
law 11450
subst 11419 361 11041 11449 11451
subst 11369 11401 11370 11418 11452
subst 11369 11370 11042 11400 11453
refl 503
law 11455
subst 11368 501 11042 11454 11456
subst 11040 11361 11043 11366 11457
subst 11040 11043 10972 11360 11458
refl 504
law 11460
subst 11039 503 10972 11459 11461
subst 10558 10973 10570 11038 11462
subst 10558 10570 508 10968 11463
gen 11464
gen 11465
gen 11466
gen 11467
mp 513 10554 11468
intro 11469
imp 480 9302
all 11471
imp 11472 89
all 11473
imp 11474 89
imp 204 11475
all 11476
spec 11476 1 1527
mp 92 11478 2584
intro 11479
imp 360 9302
all 11481
imp 11482 89
all 11483
imp 11484 89
imp 436 11485
imp 11476 11486
all 11487
= 7 0
imp 11489 89
all 11490
imp 11491 89
imp 11492 491
all 11493
imp 11494 89
all 11495
imp 11496 89
imp 97 11497
ind 11476
* 6 112
s 11500
* 11501 1
* 238 0
s 11503
= 11502 11504
imp 11505 89
all 11506
imp 11507 89
imp 11492 11508
all 11509
spec 11495 0 1527
spec 181 1 1527
imp 97 186
imp 236 11513
imp 108 2473
imp 1359 11515
all 11516
spec 125 193 1527
spec 11517 0 11518
spec 11514 1 11519
mp 11492 11520 1527
mp 97 11521 6094
mp 180 11512 11522
intro 11523
dne 11524
intro 11525
gen 11526
mp 11510 11511 11527
intro 11528
intro 11529
mp 11498 11499 11530
spec 8509 5 8510
mp 102 11532 8512
mp 436 11533 1527
mp 204 1527 11534
= 7 618
imp 11536 89
all 11537
imp 11538 89
* 7998 17
s 11540
= 9312 11541
imp 11542 89
all 11543
imp 11544 89
imp 11539 11545
all 11546
imp 11547 89
all 11548
imp 11549 89
* 441 5
= 11551 9524
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
all 11556
* 571 5
= 11558 9535
imp 11559 89
all 11560
imp 11561 89
imp 11562 89
all 11563
imp 11564 89
imp 2446 11565
imp 9463 11566
imp 7996 11567
imp 1263 11568
imp 1757 8042
imp 302 11570
all 11571
* 742 5
s 9560
= 11573 11574
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
all 11579
imp 11580 89
imp 436 11581
imp 8119 11582
imp 11572 11583
imp 2731 11584
all 11585
= 59 747
imp 11587 89
all 11588
imp 11589 89
imp 421 11590
imp 302 11591
all 11592
* 775 5
* 7274 1
s 11595
= 11594 11596
imp 11597 89
all 11598
imp 11599 89
imp 11600 89
all 11601
imp 11602 89
imp 436 11603
imp 432 11604
imp 11593 11605
imp 2784 11606
all 11607
all 11608
spec 457 112 1527
spec 11609 17 11610
spec 11586 17 11611
spec 11569 5 11612
mp 417 11613 1527
mp 428 11614 1527
spec 92 17 1527
mp 2571 11615 11616
mp 797 11617 1527
= 7 620
imp 11619 89
all 11620
imp 11621 89
* 9665 17
s 11623
= 9697 11624
imp 11625 89
all 11626
imp 11627 89
imp 11622 11628
all 11629
imp 11630 89
all 11631
imp 11632 89
= 7 846
imp 11634 89
all 11635
imp 11636 89
* 8259 1
* 8290 17
s 11639
= 11638 11640
imp 11641 89
all 11642
imp 11643 89
imp 11637 11644
all 11645
imp 11646 89
all 11647
imp 11648 89
* 127 11624
+ 11650 17
* 9665 11651
s 11652
= 9697 11653
imp 11654 89
all 11655
imp 11656 89
imp 11622 11657
all 11658
* 17 9524
+ 11660 1
spec 11647 11661 1527
* 775 1
= 11663 5
imp 11664 89
all 11665
imp 11666 89
s 9774
* 9361 11668
* 112 11668
+ 11670 5
* 7998 11671
s 11672
= 1 11653
* 9665 1
s 11675
* 127 11676
+ 11677 1
* 9665 11678
s 11679
* 9667 11676
= 11680 11681
* 8290 1
s 11683
* 5 11684
+ 11685 1
* 8290 11686
s 11687
* 8290 5
s 11689
* 11690 11684
= 11688 11691
all 11692
spec 468 7998 1527
spec 11693 112 11694
spec 11682 5 11695
refl 11673
law 11697
subst 11674 11673 11669 11696 11698
= 1 127
imp 11700 89
* 9667 11624
= 9697 11702
imp 11703 89
all 11704
imp 11705 89
* 8290 252
s 11707
= 11663 11708
imp 11709 89
all 11710
imp 11711 89
* 11708 5
= 11663 11713
imp 11714 89
all 11715
imp 11716 89
imp 11712 11717
= 9617 17
imp 11719 89
all 11720
imp 11721 89
= 9617 69
imp 11723 89
all 11724
imp 11725 89
imp 11722 11726
all 11727
* 193 569
s 11729
spec 322 11730 1527
spec 11728 9361 11731
spec 11718 11668 11732
= 11638 11708
imp 11734 89
all 11735
imp 11736 89
imp 9694 11737
spec 11738 1 1527
spec 209 127 9249
spec 325 1 1527
spec 324 127 11741
mp 11622 11742 1527
mp 1333 11740 11743
mp 11701 11744 1527
mp 3111 11739 11745
mp 9701 11733 11746
mp 11706 1527 11747
intro 11748
* 8290 112
s 11750
* 11708 11751
= 11638 11752
imp 11753 89
all 11754
imp 11755 89
subst 3119 1 127 1527 3186
* 846 747
s 11758
* 11759 1
= 11760 5
imp 11761 89
all 11762
imp 11763 89
* 11668 9361
= 1 11702
* 9667 1
* 1 9667
= 11767 11768
spec 66 9361 1527
spec 11769 11668 11770
refl 11669
law 11772
subst 11766 11669 11765 11771 11773
* 7244 1
= 11775 11624
imp 11776 89
all 11777
imp 11778 89
= 11760 11751
imp 11780 89
all 11781
imp 11782 89
* 11751 5
= 11760 11784
imp 11785 89
all 11786
imp 11787 89
imp 11783 11788
* 1540 780
s 11790
* 11791 1
= 11792 17
imp 11793 89
all 11794
imp 11795 89
= 11792 69
imp 11797 89
all 11798
imp 11799 89
imp 11796 11800
all 11801
spec 322 7215 1527
spec 11802 11668 11803
spec 11789 9361 11804
* 7215 17
= 11806 11668
spec 11777 17 1527
mp 11807 11808 1527
intro 11809
mp 11779 11805 11810
subst 11764 11765 11669 11774 11811
subst 11756 127 1 11757 11812
mp 11706 1527 11813
intro 11814
mp 11701 11749 11815
intro 11816
dne 11817
subst 11667 11669 11673 11699 11818
intro 11819
gen 11820
mp 11659 11662 11821
intro 11822
mp 11649 1527 11823
intro 11824
gen 11825
mp 11554 1527 11826
intro 11827
dne 11828
mp 11633 1527 11829
intro 11830
gen 11831
mp 11557 11618 11832
intro 11833
dne 11834
mp 11550 1527 11835
intro 11836
gen 11837
mp 11474 11535 11838
intro 11839
dne 11840
intro 11841
intro 11842
gen 11843
mp 11488 11531 11844
mp 11477 11480 11845
intro 11846
intro 11847
gen 11848
gen 11849
mp 500 11470 11850
intro 11851
s 148
* 17 11853
+ 11854 5
* 112 11855
s 11856
= 11857 1
* 17 17
* 5 11859
* 1 11860
+ 2483 10582
+ 11861 11862
+ 51 11863
s 406
* 11865 11853
= 1 11866
= 11866 1
+ 51 10582
+ 51 2483
* 11869 11870
+ 51 10560
+ 51 1393
* 11872 11873
= 11874 1
+ 11861 10582
+ 11870 11876
* 5 10563
+ 11878 10560
+ 11873 11879
= 11880 1
+ 2483 11876
+ 51 11882
+ 1393 11879
+ 51 11884
= 11885 289
+ 11878 1
+ 1393 11887
+ 11878 2455
= 11888 11889
+ 2460 8
+ 5 2465
= 11891 11892
all 11893
spec 34 2483 1527
spec 11894 11861 11895
spec 11890 10582 11896
refl 11883
law 11898
subst 11886 11882 11863 11897 11899
+ 11873 1
+ 51 2455
= 11901 11902
+ 10108 1
= 11904 11376
all 11905
spec 23 51 1527
spec 11906 2483 11907
spec 11903 11876 11908
subst 11881 11883 11864 11900 11909
* 51 11870
* 10582 11870
+ 11911 11912
* 51 11873
* 10560 11873
+ 11914 11915
= 11916 1
+ 11870 11912
+ 11873 11915
= 11919 11901
= 11915 1
+ 10582 11861
+ 10560 1
+ 1 10560
= 11923 11924
spec 15 10582 1527
spec 11925 11861 11926
* 10582 2483
+ 10867 11928
* 10560 51
* 10560 1393
+ 11930 11931
= 11932 1
+ 10582 11928
+ 10560 11931
= 11935 11923
= 11931 1
* 1 11859
* 5 11938
* 5 10562
* 17 11940
= 11941 1
* 64 11859
spec 10876 11859 10877
* 59 11859
* 69 10562
* 1 10562
= 11946 11947
= 70 2483
spec 66 5 1527
spec 11949 1 11950
refl 11945
law 11952
subst 11948 59 64 11951 11953
= 1 11946
* 148 1
* 112 59
= 11956 11957
all 11958
spec 86 5 1527
spec 11959 1 11960
spec 84 11859 11961
subst 11955 11945 11939 11962 11953
subst 11942 11945 11943 11954 11963
subst 11942 11943 11861 11944 11964
* 17 2483
* 5 11966
* 112 1393
* 17 11968
= 11969 70
= 11968 1
* 2483 17
* 1393 1
* 5 311
= 11973 11974
spec 85 17 4789
spec 11975 17 11976
* 70 17
* 148 112
= 11979 1080
= 311 1080
spec 66 17 1527
spec 11981 1 11982
refl 11978
law 11984
subst 11980 70 2483 11983 11985
= 1 11979
spec 10806 1 10807
spec 11958 17 11988
subst 11987 11978 11966 11989 11985
subst 11971 11978 11972 11986 11990
subst 11971 11972 11938 11977 11991
refl 11967
law 11993
subst 11970 11966 11938 11992 11994
* 17 311
= 10894 11996
spec 11959 17 11960
spec 11997 2483 11998
subst 11937 11967 11939 11995 11999
subst 11937 11939 11861 11965 12000
refl 11934
law 12002
subst 11936 11928 11861 12001 12003
+ 1 11931
= 11932 12005
spec 53 10582 1527
refl 11929
law 12008
subst 12006 10867 10582 12007 12009
subst 11933 11934 11922 12004 12010
* 10560 289
+ 11930 10894
= 12012 12013
* 10584 8
* 10584 5
+ 12016 10803
= 12015 12017
all 12018
spec 74 10582 1527
spec 12019 51 12020
spec 12014 2483 12021
subst 11921 11929 11922 12011 12022
subst 11921 11922 11876 11927 12023
refl 11918
law 12025
subst 11920 11912 11876 12024 12026
+ 1 11915
= 11916 12028
= 11914 1
* 51 51
* 51 2483
+ 12031 12032
* 51 1393
+ 12031 12034
= 12035 1
+ 51 12032
+ 51 12034
= 12038 289
spec 56 2483 1527
refl 12037
law 12041
subst 12039 12032 2483 12040 12042
+ 1 12034
= 12035 12044
spec 56 51 1527
refl 12033
law 12047
subst 12045 12031 51 12046 12048
subst 12036 12037 11870 12043 12049
* 51 289
+ 12031 55
= 12051 12052
spec 11345 51 11346
spec 12053 2483 12054
subst 12030 12033 11870 12050 12055
refl 11913
law 12057
subst 12029 11911 11870 12056 12058
subst 11917 11918 11877 12027 12059
* 11872 1
+ 55 10894
= 12061 12062
spec 10112 10582 10113
spec 12063 11870 12064
subst 11875 11913 11877 12060 12065
subst 11875 11877 11864 11910 12066
* 11869 459
* 11872 11853
= 12069 12061
= 11853 1
+ 2483 51
+ 1 1393
= 2455 12073
spec 15 2483 1527
spec 12074 51 12075
s 2483
+ 1393 51
= 1 12078
= 12078 1
+ 2483 0
s 12081
+ 1393 0
s 12083
= 12084 193
add0 2483
law 12086
refl 12082
law 12088
subst 12085 12081 2483 12087 12089
addS 2483 0
law 12091
subst 12080 12082 12077 12090 12092
refl 12072
law 12094
subst 12079 12072 12077 12093 12095
= 11853 193
refl 459
law 12098
subst 12097 70 2483 11983 12099
subst 12071 12077 12072 12096 12100
subst 12071 12072 11870 12076 12101
refl 12068
law 12103
subst 12070 459 11870 12102 12104
* 1 11853
= 11866 12106
= 11865 1
+ 10582 51
spec 11925 51 11926
s 10582
+ 10560 51
= 1 12112
= 12112 1
+ 10582 0
s 12115
+ 10560 0
s 12117
= 12118 193
add0 10582
law 12120
refl 12116
law 12122
subst 12119 12115 10582 12121 12123
addS 10582 0
law 12125
subst 12114 12116 12111 12124 12126
refl 12109
law 12128
subst 12113 12109 12111 12127 12129
= 11865 193
spec 11981 5 11982
refl 464
law 12133
subst 12131 69 10582 12132 12134
subst 12108 12111 12109 12130 12135
subst 12108 12109 11869 12110 12136
refl 465
law 12138
subst 12107 464 11869 12137 12139
subst 11868 12068 11871 12105 12140
subst 11868 11871 11864 12067 12141
subst 11867 465 11864 12142 12139
+ 11863 51
+ 1393 10560
+ 11878 12145
+ 12146 51
= 12147 1
+ 51 11862
+ 11861 12149
+ 11878 289
+ 51 11887
= 12151 12152
* 17 10587
+ 12154 8
+ 12154 1
+ 5 12156
= 12155 12157
all 12158
spec 34 11861 1527
spec 12159 51 12160
spec 12153 11862 12161
+ 11862 51
+ 11861 12163
+ 12145 51
+ 11878 12165
= 12166 11887
= 12165 1
+ 2483 11869
+ 1393 289
= 12170 11902
spec 11894 51 11895
spec 12171 10582 12172
+ 2483 12109
+ 1393 12112
= 12175 2455
refl 12174
law 12177
subst 12176 12109 11869 12110 12178
+ 12145 1
+ 1393 11923
= 12180 12181
+ 2460 5
+ 12183 1
= 12184 11891
all 12185
spec 23 2483 1527
spec 12186 10582 12187
spec 12182 51 12188
subst 12168 12174 12169 12179 12189
subst 12168 12169 12149 12173 12190
refl 12164
law 12192
subst 12167 12163 12149 12191 12193
+ 12146 1
+ 11878 12180
= 12195 12196
+ 12154 5
+ 12198 1
= 12199 12155
all 12200
spec 23 11861 1527
spec 12201 11862 12202
spec 12197 51 12203
subst 12148 12164 12150 12194 12204
subst 12148 12150 11864 12162 12205
s 11863
= 1 12147
+ 11863 0
s 12209
+ 12146 0
s 12211
= 12212 193
add0 11863
law 12214
refl 12210
law 12216
subst 12213 12209 11863 12215 12217
addS 11863 0
law 12219
subst 12148 12210 12207 12218 12220
refl 12144
law 12222
subst 12208 12144 12207 12221 12223
= 11857 193
= 11856 1
* 1 10582
+ 12227 5
+ 1 12228
* 17 12229
* 5 10560
+ 12231 17
+ 5 12232
* 112 12233
= 12234 1
* 17 12228
+ 70 12236
* 112 12232
+ 148 12238
= 12239 1
+ 2483 12236
+ 1393 12238
= 12242 2455
= 12238 1
* 17 12227
+ 12245 69
* 112 12231
+ 12247 406
= 12248 1
+ 11861 69
+ 11878 406
= 12251 11887
refl 12250
law 12253
subst 12252 69 10582 12132 12254
+ 1 406
= 12248 12256
= 12247 1
* 17 10582
* 1 12259
* 5 11239
= 12261 59
= 11239 1
* 10582 17
spec 11997 17 11998
* 69 17
= 11245 1080
refl 12266
law 12268
subst 12267 69 10582 12132 12269
= 1 11245
* 406 1
* 112 70
= 12272 12273
spec 10806 5 10807
spec 12274 17 12275
subst 12271 12266 12259 12276 12269
subst 12263 12266 12264 12270 12277
subst 12263 12264 11860 12265 12278
refl 12260
law 12280
subst 12262 12259 11860 12279 12281
* 2483 10582
spec 11975 10582 11976
* 70 10582
* 148 10560
= 12286 10561
refl 12285
law 12288
subst 12287 70 2483 11983 12289
= 1 12286
spec 11958 10582 11988
subst 12291 12285 12245 12292 12289
subst 12258 12285 12283 12290 12293
subst 12258 12283 12260 12284 12294
subst 12258 12260 11861 12282 12295
refl 12246
law 12297
subst 12257 12245 11861 12296 12298
subst 12249 12250 11876 12255 12299
+ 12231 1
* 112 12301
+ 12247 311
= 12302 12303
spec 10776 12227 10777
spec 12304 5 12305
subst 12244 12246 11876 12300 12306
refl 12241
law 12308
subst 12243 12236 11876 12307 12309
+ 1 12238
= 12239 12311
refl 12237
law 12313
subst 12312 70 2483 11983 12314
subst 12240 12241 11882 12310 12315
spec 10776 1 10777
spec 9962 12228 12317
subst 12235 12237 11882 12316 12318
subst 12235 11882 11863 11897 12319
= 11856 311
= 11855 1
+ 12228 1
+ 12232 5
= 12324 1
+ 12227 13
+ 12231 8
+ 5 12301
= 12327 12328
* 17 10584
+ 12330 8
+ 12330 1
+ 5 12332
= 12331 12333
all 12334
spec 34 12227 1527
spec 12335 1 12336
spec 12329 5 12337
+ 12227 8
+ 12231 18
= 12340 12301
refl 12339
law 12342
subst 12341 8 13 10148 12343
+ 12232 1
+ 12231 25
= 12345 12346
+ 12330 5
+ 12348 1
= 12349 12331
all 12350
spec 23 12227 1527
spec 12351 5 12352
spec 12347 1 12353
subst 12325 12339 12326 12344 12354
subst 12325 12326 12229 12338 12355
= 11855 13
= 11854 1
* 5 11870
* 17 11873
= 12360 1
+ 5 12227
spec 9275 12227 9276
* 5 2483
+ 2534 12364
* 17 1393
+ 2544 12366
= 12367 1
+ 5 12364
+ 17 12366
= 12370 25
= 12366 1
* 64 17
spec 10876 17 10877
* 59 17
* 69 112
= 12376 1080
refl 12375
law 12378
subst 12377 59 64 11951 12379
= 1 12376
spec 84 17 11961
subst 12381 12375 12364 12382 12379
subst 12372 12375 12373 12380 12383
subst 12372 12373 12227 12374 12384
refl 12369
law 12386
subst 12371 12364 12227 12385 12387
+ 1 12366
= 12367 12389
refl 12365
law 12391
subst 12390 2534 5 4604 12392
subst 12368 12369 12362 12388 12393
spec 9978 2483 9979
subst 12361 12365 12362 12394 12395
subst 12361 12362 12228 12363 12396
= 11854 70
refl 460
law 12399
subst 12398 459 11870 12102 12400
subst 12358 12359 12228 12397 12401
refl 461
law 12403
subst 12357 460 12228 12402 12404
subst 12322 12323 12229 12356 12405
refl 462
law 12407
subst 12321 461 12229 12406 12408
subst 12226 12230 11863 12320 12409
refl 463
law 12411
subst 12225 462 11863 12410 12412
subst 11858 12207 12144 12224 12413
subst 11858 12144 11864 12206 12414
subst 11858 11864 465 12143 12415
gen 12416
gen 12417
gen 12418
mp 469 11852 12419
intro 12420
* 6592 5
* 7215 1
s 12423
= 12422 12424
imp 12425 89
all 12426
imp 12427 89
imp 12428 89
all 12429
imp 12430 89
= 58 252
imp 12432 89
all 12433
spec 7995 193 1527
spec 293 1 1527
mp 293 12435 12436
= 113 127
imp 12438 89
all 12439
imp 12440 89
imp 692 186
imp 7856 12442
spec 11517 17 11518
spec 12443 112 12444
+ 193 5
= 12446 17
spec 478 5 1527
+ 6 17
= 12449 1
+ 51 13
+ 168 5
= 1 12452
= 12452 1
+ 4858 5
= 12455 1
+ 51 18
= 12457 289
refl 11376
law 12459
subst 12458 8 13 10148 12460
+ 4858 1
+ 51 25
= 12462 12463
spec 11906 5 11907
spec 12464 1 12465
subst 12456 11376 12451 12461 12466
= 12452 13
= 168 1
+ 5 51
spec 9275 51 9276
= 1 4885
= 4885 1
+ 5 0
s 12474
= 4892 193
add0 5
law 12477
refl 12475
law 12479
subst 12476 12474 5 12478 12480
addS 5 0
law 12482
subst 12473 12475 6 12481 12483
refl 12470
law 12485
subst 12472 12470 6 12484 12486
subst 12469 12470 10108 12471 12487
refl 7
law 12489
subst 12468 6 10108 12488 12490
subst 12454 11904 12451 12467 12491
subst 12453 7 12451 12492 12490
+ 289 5
spec 11906 1 11907
spec 11905 5 12495
= 12449 42
= 6 1
+ 1 51
spec 15 1 1527
spec 14 51 12500
= 1 12470
= 12470 1
+ 1 0
s 12504
= 12475 193
add0 1
law 12507
refl 12505
law 12509
subst 12506 12504 1 12508 12510
addS 1 0
law 12512
subst 12503 12505 193 12511 12513
refl 12499
law 12515
subst 12502 12499 193 12514 12516
subst 12498 12499 289 12501 12517
refl 12446
law 12519
subst 12497 193 289 12518 12520
subst 12450 12494 12451 12496 12521
subst 12450 12451 7 12493 12522
subst 12450 7 17 1527 12523
mp 12447 12448 12524
intro 12525
mp 480 12445 12526
mp 12441 12527 1527
mp 2446 12437 12528
* 8141 5
s 11775
= 12530 12531
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
all 12536
imp 12537 89
* 6592 1
* 6591 6591
* 6591 12540
s 12541
= 12539 12542
imp 12543 89
all 12544
= 289 6591
imp 12546 89
all 12547
imp 12548 89
spec 404 437 1527
= 289 625
imp 12551 89
all 12552
imp 12553 89
imp 302 12554
imp 9471 12555
spec 309 168 1527
spec 12556 252 12557
mp 9467 12558 9502
mp 2731 12559 1527
mp 12549 12550 12560
* 620 747
s 12562
* 12563 5
s 11760
= 12564 12565
imp 12566 89
all 12567
imp 12568 89
imp 12569 89
all 12570
imp 12571 89
* 618 17
* 618 8140
* 12573 12574
+ 12575 5
* 8141 12576
= 12577 12531
imp 12578 89
all 12579
imp 12580 89
* 356 6591
* 2076 12582
+ 12583 1
spec 12570 12584 1527
* 6592 12584
* 7215 12583
s 12587
= 12586 12588
spec 12579 12583 1527
= 12577 1
* 6592 12583
+ 12592 12539
* 8141 12575
+ 12594 12530
= 12595 1
+ 12592 12542
* 8140 8140
* 8140 12598
s 12599
+ 12594 12600
= 12601 1
* 570 12583
s 12603
+ 12592 12604
* 7153 12575
s 12606
+ 12594 12607
= 12608 1
+ 6592 570
* 12610 12583
s 12611
+ 8141 7153
* 12613 12575
s 12614
* 1 12575
s 12616
= 12615 12617
= 1 7244
= 7244 1
+ 356 168
* 12621 569
s 12622
+ 618 356
* 12624 576
s 12625
= 12626 1
+ 6591 570
s 12628
= 1 12613
+ 8141 1
+ 8140 1
s 12632
= 12631 12633
spec 11 6591 1527
spec 12634 570 12635
refl 12610
law 12637
subst 12630 12610 12629 12636 12638
= 12626 193
* 12624 1
+ 628 361
= 12641 12642
+ 620 5
* 12644 1
+ 8737 59
= 12645 12646
all 12647
spec 80 356 1527
spec 12648 168 12649
spec 12643 569 12650
refl 12623
law 12652
subst 12640 12622 12628 12651 12653
subst 12627 12629 12610 12639 12654
s 4682
= 7244 12656
+ 356 17
s 12658
= 1 12624
addS 356 17
law 12661
refl 12621
law 12663
subst 12660 12621 12659 12662 12664
= 620 193
+ 618 112
= 1 12667
refl 12658
law 12669
subst 12668 12658 127 1527 12670
refl 618
law 12672
subst 12666 127 12658 12671 12673
subst 10119 12659 12621 12665 12674
refl 7215
law 12676
subst 12657 618 12621 12675 12677
subst 12620 12623 12610 12655 12678
subst 12619 7215 12610 12679 12677
refl 12612
law 12681
subst 12618 12610 7215 12680 12682
+ 12592 12603
s 12684
+ 12594 12606
s 12686
= 12687 193
= 1 12614
* 12613 1
* 8141 1
* 7153 1
+ 12691 12692
= 12690 12693
+ 12563 5
* 12695 1
* 12563 1
+ 12697 59
= 12696 12698
all 12699
spec 80 6592 1527
spec 12700 570 12701
spec 12694 12583 12702
refl 12611
law 12704
subst 12689 12611 12684 12703 12705
refl 12685
law 12707
subst 12688 12684 12611 12706 12708
addS 12592 12603
law 12710
subst 12609 12685 12612 12709 12711
subst 12609 12612 12588 12683 12712
+ 12594 193
= 12601 12714
= 1 12606
= 12606 1
* 168 2076
* 569 12582
* 12718 12719
* 576 12574
* 1 12721
= 12722 12599
* 356 12573
= 1 12724
= 12724 1
* 168 5
* 356 12727
* 356 17
* 618 12729
= 12730 628
refl 12728
law 12732
subst 12731 12727 569 1527 12733
+ 12231 1393
+ 10582 12735
+ 5 12736
= 1 12730
= 12730 1
+ 5 10582
* 2105 12740
* 4913 10565
= 12742 1
+ 12740 12735
+ 10565 1
+ 17 11923
= 12745 12746
spec 9855 10582 9856
spec 12747 12735 12748
* 51 12740
* 112 12740
+ 12750 12751
* 51 10565
* 127 10565
+ 12753 12754
= 12755 1
+ 12740 12751
+ 10565 12754
= 12758 12745
= 12754 1
+ 1393 12231
+ 1 2460
= 2465 12762
spec 15 1393 1527
spec 12763 12231 12764
* 112 10582
+ 148 12766
* 127 10560
+ 146 12768
= 12769 1
+ 1393 12766
+ 2460 12768
= 12772 2465
= 12768 1
* 5 406
* 17 4511
= 12776 70
refl 12775
law 12778
subst 12777 406 10560 10946 12779
* 1393 17
* 2460 1
* 17 4018
= 12782 12783
spec 11959 112 11960
spec 12784 17 12785
* 148 17
* 146 112
= 12788 1080
refl 12787
law 12790
subst 12789 148 1393 11274 12791
= 1 12788
* 146 1
* 127 70
= 12794 12795
spec 4807 5 4808
spec 12796 17 12797
subst 12793 12787 12766 12798 12791
subst 12774 12787 12781 12792 12799
subst 12774 12781 12775 12786 12800
subst 12774 12775 12231 12780 12801
refl 12771
law 12803
subst 12773 12766 12231 12802 12804
+ 1 12768
= 12769 12806
refl 12767
law 12808
subst 12807 148 1393 11274 12809
subst 12770 12771 12761 12805 12810
* 127 25
+ 146 4018
= 12812 12813
* 252 8
+ 4803 4023
= 12815 12816
all 12817
spec 74 112 1527
spec 12818 5 12819
spec 12814 10582 12820
subst 12760 12767 12761 12811 12821
subst 12760 12761 12735 12765 12822
refl 12757
law 12824
subst 12759 12751 12735 12823 12825
+ 1 12754
= 12755 12827
= 12753 1
* 51 10582
+ 218 12830
+ 5560 11320
= 12832 1
+ 5 12830
+ 17 11320
= 12835 25
spec 56 10582 1527
refl 12834
law 12838
subst 12836 12830 10582 12837 12839
+ 1 11320
= 12832 12841
refl 12831
law 12843
subst 12842 218 5 11334 12844
subst 12833 12834 12740 12840 12845
spec 11341 10582 11347
subst 12829 12831 12740 12846 12847
refl 12752
law 12849
subst 12828 12750 12740 12848 12850
subst 12756 12757 12744 12826 12851
spec 11441 12740 11442
subst 12743 12752 12744 12852 12853
subst 12743 12744 12737 12749 12854
* 2105 12727
* 4913 12729
= 12857 11439
= 12729 1
* 4858 5
* 2105 17
= 12861 1
+ 218 69
+ 5560 406
= 12864 1
+ 5 69
+ 17 406
= 12867 25
refl 12866
law 12869
subst 12868 69 10582 12132 12870
= 12864 12256
refl 12863
law 12873
subst 12872 218 5 11334 12874
subst 12865 12866 12740 12871 12875
= 11421 11424
spec 10112 17 10113
spec 12877 5 12878
subst 12862 12863 12740 12876 12879
= 12729 2483
refl 12727
law 12882
subst 12881 168 4858 4903 12883
subst 12859 12860 12740 12880 12884
refl 12856
law 12886
subst 12858 12727 12740 12885 12887
* 1 12729
= 12730 12889
subst 12890 356 2105 2130 12733
subst 12739 12856 12741 12888 12891
subst 12739 12741 12737 12855 12892
subst 12738 12728 12737 12893 12733
+ 5 1393
* 4858 12895
+ 17 2460
* 2105 12897
= 12898 1
+ 10582 12231
+ 12895 12900
+ 10560 12330
+ 12897 12902
= 12903 1
+ 1393 12900
+ 5 12905
+ 2460 12902
+ 17 12907
= 12908 25
= 12907 1
+ 10582 12761
+ 2460 12330
+ 10560 12912
= 12913 11923
refl 12911
law 12915
subst 12914 12761 12735 12765 12916
+ 2460 11923
+ 10560 2465
= 12918 12919
+ 854 8
+ 5 2498
= 12921 12922
all 12923
spec 34 1393 1527
spec 12924 10582 12925
spec 12920 12231 12926
subst 12910 12911 12736 12917 12927
refl 12906
law 12929
subst 12909 12905 12736 12928 12930
+ 12897 1
+ 17 2465
= 12932 12933
spec 9855 1393 9856
spec 12934 12900 12935
subst 12904 12906 12737 12931 12936
* 51 12895
* 17 12895
+ 12938 12939
* 51 12897
* 112 12897
+ 12941 12942
= 12943 1
+ 12895 12939
+ 12897 12942
= 12946 12932
= 12942 1
+ 69 12366
* 112 2460
+ 406 12950
= 12951 1
+ 10582 12366
+ 10560 12950
= 12954 11923
= 12950 1
* 10582 112
spec 11997 112 11998
* 406 127
= 12959 2068
refl 12376
law 12961
subst 12960 69 10582 12132 12962
= 1 12959
spec 12274 112 12275
subst 12964 12376 12366 12965 12962
subst 12956 12376 12957 12963 12966
subst 12956 12957 12231 12958 12967
refl 12953
law 12969
subst 12955 12366 12231 12968 12970
+ 1 12950
= 12951 12972
refl 12949
law 12974
subst 12973 69 10582 12132 12975
subst 12952 12953 12900 12971 12976
* 112 25
+ 406 311
= 12978 12979
spec 10776 5 10777
spec 12980 1393 12981
subst 12948 12949 12900 12977 12982
refl 12945
law 12984
subst 12947 12939 12900 12983 12985
+ 1 12942
= 12943 12987
= 12941 1
+ 218 12034
* 51 2460
+ 5560 12991
= 12992 1
+ 5 12034
+ 17 12991
= 12995 25
spec 56 1393 1527
refl 12994
law 12998
subst 12996 12034 1393 12997 12999
+ 1 12991
= 12992 13001
refl 12990
law 13003
subst 13002 218 5 11334 13004
subst 12993 12994 12895 13000 13005
spec 11341 1393 11347
subst 12989 12990 12895 13006 13007
refl 12940
law 13009
subst 12988 12938 12895 13008 13010
subst 12944 12945 12901 12986 13011
spec 12877 12895 12878
subst 12899 12940 12901 13012 13013
subst 12899 12901 12737 12937 13014
* 4858 2076
* 2105 12573
= 13017 11421
= 12573 1
* 2105 5
* 4913 17
= 13021 1
+ 218 148
+ 5560 146
= 13024 1
+ 5 148
+ 17 146
= 13027 25
refl 13026
law 13029
subst 13028 148 1393 11274 13030
+ 1 146
= 13024 13032
refl 13023
law 13034
subst 13033 218 5 11334 13035
subst 13025 13026 12895 13031 13036
spec 11441 5 11442
subst 13022 13023 12895 13037 13038
= 12573 2483
refl 2076
law 13041
subst 13040 356 2105 2130 13042
subst 13019 13020 12895 13039 13043
refl 13016
law 13045
subst 13018 2076 12895 13044 13046
* 1 12573
= 12724 13048
refl 12718
law 13050
subst 13049 168 4858 4903 13051
subst 12726 13016 12896 13047 13052
subst 12726 12896 12737 13015 13053
subst 12726 12737 12728 12894 13054
subst 12726 12728 6591 12734 13055
subst 12725 12718 6591 13056 13051
* 8140 1
= 13058 12599
= 1 12721
= 12721 1
* 569 356
* 13062 6591
* 576 618
* 13064 8140
* 1 8140
= 13065 13066
* 576 1
= 13068 4682
spec 66 569 1527
spec 13069 356 13070
refl 13063
law 13072
subst 13067 13062 6591 13071 13073
= 1 13065
* 13064 1
* 576 628
= 13076 13077
* 747 5
* 13079 1
* 747 59
= 13080 13081
all 13082
spec 86 569 1527
spec 13083 356 13084
spec 13078 6591 13085
subst 13075 13063 12719 13086 13073
subst 13061 13063 12540 13074 13087
refl 12719
law 13089
subst 13060 12719 12540 13088 13090
refl 12541
law 13092
subst 13059 12540 12719 13091 13093
subst 12723 6591 12718 13057 13094
* 12573 1
* 7153 13096
* 12724 13068
= 13097 13098
* 7199 59
* 747 1
* 625 13101
= 13100 13102
all 13103
* 5474 59
* 1053 70
= 13105 13106
all 13107
all 13108
spec 412 168 1527
spec 13109 569 13110
spec 13104 2076 13111
spec 13099 12582 13112
subst 12717 12720 12541 13095 13113
refl 12603
law 13115
subst 12716 12603 12541 13114 13116
refl 12597
law 13118
subst 12715 12541 12603 13117 13119
subst 12602 12605 12588 12713 13120
+ 12594 1
= 12595 13122
refl 12593
law 13124
subst 13123 12539 12542 1527 13125
subst 12596 12597 12588 13121 13126
+ 12575 1
* 8141 13128
+ 12594 12691
= 13129 13130
* 12563 8
+ 12564 12697
= 13132 13133
all 13134
spec 74 6592 1527
spec 13135 12583 13136
spec 13131 1 13137
subst 12591 12593 12588 13127 13138
mp 12589 12590 13139
intro 13140
mp 12581 12585 13141
intro 13142
mp 12572 1527 13143
intro 13144
gen 13145
mp 12545 12561 13146
intro 13147
dne 13148
mp 12538 1527 13149
intro 13150
gen 13151
mp 12434 12529 13152
intro 13153
dne 13154
mp 12431 1527 13155
intro 13156
gen 13157
mp 435 1527 13158
intro 13159
dne 13160
intro 13161
intro 13162
intro 13163
intro 13164
gen 13165
gen 13166
gen 13167
gen 13168
mp 458 12421 13169
intro 13170
* 4511 69
= 13172 1
* 112 83
* 112 69
* 127 13175
= 13176 1
* 112 10875
* 146 148
= 1 13179
spec 12796 70 12797
refl 408
law 13182
subst 13180 408 13178 13181 13183
= 13176 4018
= 13175 1
* 17 148
= 1 13187
= 13187 1
= 13187 70
refl 10875
law 13191
subst 13190 70 2483 11983 13192
subst 13189 12364 12227 12385 13193
subst 13188 10875 12227 13194 13192
* 17 64
= 12766 1
* 1 69
= 12775 59
refl 13198
law 13200
subst 13199 69 10582 12132 13201
* 2483 5
spec 11975 5 11976
* 70 5
= 12787 2483
refl 13205
law 13207
subst 13206 70 2483 11983 13208
= 1 12787
spec 11958 5 11988
subst 13210 13205 13196 13211 13208
subst 13197 13205 13203 13209 13212
subst 13197 13203 13198 13204 13213
subst 13197 13198 12227 13202 13214
= 13175 311
refl 83
law 13217
subst 13216 59 64 11951 13218
subst 13186 13196 12227 13215 13219
subst 13186 12227 10875 13195 13220
refl 13174
law 13222
subst 13185 83 10875 13221 13223
subst 13177 13178 408 13184 13224
spec 11254 59 11255
subst 13173 13174 408 13225 13226
gen 13227
gen 13228
gen 13229
gen 13230
mp 413 13171 13231
intro 13232
spec 395 1 1527
mp 302 13234 1527
* 168 1
* 17 11859
s 13237
= 13236 13238
imp 13239 89
all 13240
imp 13241 89
s 59
* 6 13243
= 13244 399
spec 13240 13243 1527
s 64
* 193 13247
* 1 1
* 1 13249
s 13250
= 13248 13251
subst 3972 5 193 1527 3980
* 6 5
s 13254
* 6833 13255
= 13256 1
+ 13249 13250
+ 13249 13258
+ 13249 13259
+ 1 13260
+ 1 13261
+ 1 13262
+ 51 13263
+ 51 13264
* 193 193
* 193 13266
s 13267
* 6 6
* 6 13269
s 13270
= 1 13271
= 13271 1
+ 13264 51
+ 397 398
+ 397 13275
+ 397 13276
+ 5 13277
+ 5 13278
+ 5 13279
+ 51 13280
+ 13281 51
= 13282 1
+ 13263 51
+ 51 13284
+ 13280 51
+ 51 13286
= 13287 289
= 13286 1
+ 51 13262
+ 1 13290
spec 11377 13262 11379
+ 13262 51
+ 1 13293
+ 13279 51
+ 5 13295
= 13296 8
= 13295 1
+ 51 13261
+ 1 13299
spec 11377 13261 11379
+ 13261 51
+ 1 13302
+ 13278 51
+ 5 13304
= 13305 8
= 13304 1
+ 51 13260
+ 1 13308
spec 11377 13260 11379
+ 13260 51
+ 1 13311
+ 13277 51
+ 5 13313
= 13314 8
= 13313 1
+ 51 13259
+ 13249 13317
+ 397 289
+ 397 1
+ 51 13320
= 13319 13321
+ 11859 8
+ 11859 1
+ 5 13324
= 13323 13325
all 13326
spec 34 13249 1527
spec 13327 51 13328
spec 13322 13259 13329
+ 13259 51
+ 13249 13331
+ 13276 51
+ 397 13333
= 13334 13320
= 13333 1
+ 51 13258
+ 13249 13337
spec 13322 13258 13329
+ 13258 51
+ 13249 13340
+ 13275 51
+ 397 13342
= 13343 13320
= 13342 1
+ 51 13250
+ 13249 13346
spec 13322 13250 13329
+ 13250 51
+ 13249 13349
+ 398 51
+ 397 13351
= 13352 13320
+ 398 1
+ 1 398
= 13354 13355
spec 15 13250 1527
spec 13356 51 13357
refl 13350
law 13359
subst 13353 13349 13346 13358 13360
+ 13275 1
+ 397 13354
= 13362 13363
+ 11859 5
+ 13365 1
= 13366 13323
all 13367
spec 23 13249 1527
spec 13368 13250 13369
spec 13364 51 13370
subst 13345 13350 13347 13361 13371
subst 13345 13347 13337 13348 13372
refl 13341
law 13374
subst 13344 13340 13337 13373 13375
+ 13276 1
+ 397 13362
= 13377 13378
spec 13368 13258 13369
spec 13379 51 13380
subst 13336 13341 13338 13376 13381
subst 13336 13338 13317 13339 13382
refl 13332
law 13384
subst 13335 13331 13317 13383 13385
+ 13277 1
+ 397 13377
= 13387 13388
spec 13368 13259 13369
spec 13389 51 13390
subst 13316 13332 13318 13386 13391
subst 13316 13318 13308 13330 13392
refl 13312
law 13394
subst 13315 13311 13308 13393 13395
+ 13278 1
+ 5 13387
= 13397 13398
spec 22 13260 9897
spec 13399 51 13400
subst 13307 13312 13309 13396 13401
subst 13307 13309 13299 13310 13402
refl 13303
law 13404
subst 13306 13302 13299 13403 13405
+ 13279 1
+ 5 13397
= 13407 13408
spec 22 13261 9897
spec 13409 51 13410
subst 13298 13303 13300 13406 13411
subst 13298 13300 13290 13301 13412
refl 13294
law 13414
subst 13297 13293 13290 13413 13415
+ 13280 1
+ 5 13407
= 13417 13418
spec 22 13262 9897
spec 13419 51 13420
subst 13289 13294 13291 13416 13421
subst 13289 13291 13264 13292 13422
refl 13285
law 13424
subst 13288 13284 13264 13423 13425
+ 13281 1
+ 51 13417
= 13427 13428
spec 11906 13263 11907
spec 13429 51 13430
subst 13283 13285 13265 13426 13431
s 13264
= 1 13282
+ 13264 0
s 13435
+ 13281 0
s 13437
= 13438 193
add0 13264
law 13440
refl 13436
law 13442
subst 13439 13435 13264 13441 13443
addS 13264 0
law 13445
subst 13283 13436 13433 13444 13446
refl 13274
law 13448
subst 13434 13274 13433 13447 13449
= 13271 193
= 13270 1
+ 1 13249
+ 1 13453
+ 51 13454
* 289 13455
+ 5 397
+ 5 13457
+ 51 13458
* 10108 13459
= 13460 1
+ 1 13259
+ 13455 13462
+ 5 13276
+ 13459 13464
= 13465 1
+ 13454 13462
+ 51 13467
+ 13458 13464
+ 51 13469
= 13470 289
= 13469 1
+ 13453 13462
+ 1 13473
+ 13457 13464
+ 5 13475
= 13476 8
= 13475 1
+ 13249 13462
+ 1 13479
+ 397 13464
+ 5 13481
= 13482 8
+ 397 8
+ 5 13320
= 13484 13485
spec 13327 1 13328
spec 13486 13259 13487
refl 13480
law 13489
subst 13483 13479 13261 13488 13490
+ 13457 1
= 13492 13485
spec 22 13249 9897
spec 13493 13462 13494
subst 13478 13480 13262 13491 13495
refl 13474
law 13497
subst 13477 13473 13262 13496 13498
+ 13458 1
+ 5 13492
= 13500 13501
spec 22 13453 9897
spec 13502 13462 13503
subst 13472 13474 13263 13499 13504
refl 13468
law 13506
subst 13471 13467 13263 13505 13507
+ 13459 1
+ 51 13500
= 13509 13510
spec 11906 13454 11907
spec 13511 13462 13512
subst 13466 13468 13264 13508 13513
* 51 13455
* 1 13455
+ 13515 13516
* 51 13459
* 5 13459
+ 13518 13519
= 13520 1
+ 13455 13516
+ 13459 13519
= 13523 13509
= 13519 1
* 1 13454
+ 52 13526
* 5 13458
+ 2534 13528
= 13529 1
+ 1 13526
+ 5 13528
= 13532 8
= 13528 1
* 1 13453
+ 13249 13535
* 5 13457
+ 397 13537
= 13538 13320
* 5 8
+ 397 59
= 13540 13541
spec 73 1 9999
spec 13542 13249 13543
refl 13536
law 13545
subst 13539 13535 13258 13544 13546
spec 13542 13453 13543
subst 13534 13536 13259 13547 13548
refl 13531
law 13550
subst 13533 13526 13259 13549 13551
+ 1 13528
= 13529 13553
refl 13527
law 13555
subst 13554 52 1 2592 13556
subst 13530 13531 13462 13552 13557
spec 10013 13454 10014
subst 13525 13527 13462 13558 13559
refl 13522
law 13561
subst 13524 13516 13462 13560 13562
+ 1 13519
= 13520 13564
= 13518 1
* 51 13454
+ 12031 13567
* 51 13458
+ 12031 13569
= 13570 1
+ 51 13567
+ 51 13569
= 13573 289
= 13569 1
* 51 13453
+ 55 13576
* 51 13457
+ 218 13578
= 13579 1
+ 1 13576
+ 5 13578
= 13582 8
= 13578 1
* 51 13249
+ 55 13585
* 51 397
+ 218 13587
= 13588 1
+ 1 13585
+ 5 13587
= 13591 8
spec 56 13249 1527
refl 13590
law 13594
subst 13592 13585 13249 13593 13595
+ 1 13587
= 13588 13597
refl 13586
law 13599
subst 13598 55 1 10490 13600
subst 13589 13590 13453 13596 13601
spec 11345 1 11346
spec 11344 13249 13603
subst 13584 13586 13453 13602 13604
refl 13581
law 13606
subst 13583 13576 13453 13605 13607
+ 1 13578
= 13579 13609
refl 13577
law 13611
subst 13610 55 1 10490 13612
subst 13580 13581 13454 13608 13613
spec 11344 13453 13603
subst 13575 13577 13454 13614 13615
refl 13572
law 13617
subst 13574 13567 13454 13616 13618
+ 1 13569
= 13570 13620
refl 13568
law 13622
subst 13621 12031 51 12046 13623
subst 13571 13572 13455 13619 13624
spec 12053 13454 12054
subst 13566 13568 13455 13625 13626
refl 13517
law 13628
subst 13565 13515 13455 13627 13629
subst 13521 13522 13463 13563 13630
spec 10112 1 10113
spec 10111 13455 13632
subst 13461 13517 13463 13631 13633
subst 13461 13463 13264 13514 13634
* 289 13266
* 10108 13269
= 13637 10109
= 13269 1
* 289 289
* 10108 10108
= 13641 1
+ 289 13453
spec 11905 13453 12495
* 1 289
+ 12051 13645
* 51 10108
* 5 10108
+ 13647 13648
= 13649 1
+ 289 13645
+ 10108 13648
= 13652 11904
= 13648 1
+ 52 13249
+ 2534 397
+ 1 397
= 13656 13657
refl 13655
law 13659
subst 13658 52 1 2592 13660
spec 10013 1 10014
subst 13654 13655 13453 13661 13662
refl 13651
law 13664
subst 13653 13645 13453 13663 13665
+ 1 13648
= 13649 13667
= 13647 1
+ 12031 218
= 13670 1
+ 51 55
+ 51 218
= 13673 289
refl 13672
law 13675
subst 13674 55 1 10490 13676
+ 1 218
= 13670 13678
refl 12052
law 13680
subst 13679 12031 51 12046 13681
subst 13671 13672 289 13677 13682
spec 12053 1 12054
subst 13669 12052 289 13683 13684
refl 13646
law 13686
subst 13668 12051 289 13685 13687
subst 13650 13651 13643 13666 13688
spec 10111 289 13632
subst 13642 13646 13643 13689 13690
subst 13642 13643 13455 13644 13691
* 289 193
* 10108 6
= 13694 10109
refl 13693
law 13696
subst 13695 193 289 12518 13697
* 1 6
= 13269 13699
refl 13266
law 13701
subst 13700 193 289 12518 13702
subst 13639 13693 13640 13698 13703
subst 13639 13640 13455 13692 13704
refl 13636
law 13706
subst 13638 13266 13455 13705 13707
* 1 13269
= 13270 13709
refl 13267
law 13711
subst 13710 193 289 12518 13712
subst 13452 13636 13456 13708 13713
subst 13452 13456 13264 13635 13714
refl 13268
law 13716
subst 13451 13267 13264 13715 13717
subst 13273 13433 13274 13450 13718
subst 13273 13274 13265 13432 13719
subst 13272 13268 13265 13720 13717
+ 51 289
+ 51 13453
* 13722 13723
+ 51 10108
+ 51 13457
* 13725 13726
= 13727 1
+ 1 13462
+ 51 13729
+ 13723 13730
+ 5 13464
+ 51 13732
+ 13726 13733
= 13734 1
+ 13453 13730
+ 51 13736
+ 13457 13733
+ 51 13738
= 13739 289
= 13738 1
+ 13249 13730
+ 1 13742
+ 397 13733
+ 5 13744
= 13745 8
= 13744 1
+ 13249 13729
+ 51 13748
+ 397 13732
+ 51 13750
= 13751 289
= 13750 1
spec 13486 13462 13487
subst 13753 13480 13262 13491 13754
refl 13749
law 13756
subst 13752 13748 13262 13755 13757
spec 13322 13729 13329
subst 13747 13749 13290 13758 13759
refl 13743
law 13761
subst 13746 13742 13290 13760 13762
spec 13493 13730 13494
subst 13741 13743 13291 13763 13764
subst 13741 13291 13264 13292 13765
refl 13737
law 13767
subst 13740 13736 13264 13766 13768
+ 13726 1
+ 51 13492
= 13770 13771
spec 11906 13453 11907
spec 13772 13730 13773
subst 13735 13737 13265 13769 13774
* 51 13723
* 289 13723
+ 13776 13777
* 51 13726
* 10108 13726
+ 13779 13780
= 13781 1
+ 13723 13777
+ 13726 13780
= 13784 13770
= 13780 1
+ 1 13258
+ 13723 13787
+ 5 13275
+ 13726 13789
= 13790 1
+ 13453 13787
+ 51 13792
+ 13457 13789
+ 51 13794
= 13795 289
= 13794 1
+ 13249 13787
+ 1 13798
+ 397 13789
+ 5 13800
= 13801 8
spec 13486 13258 13487
refl 13799
law 13804
subst 13802 13798 13462 13803 13805
spec 13493 13787 13494
subst 13797 13799 13729 13806 13807
refl 13793
law 13809
subst 13796 13792 13729 13808 13810
spec 13772 13787 13773
subst 13791 13793 13730 13811 13812
* 1 13723
+ 13776 13814
* 5 13726
+ 13779 13816
= 13817 1
+ 13723 13814
+ 13726 13816
= 13820 13770
= 13816 1
+ 52 13535
+ 2534 13537
= 13824 1
+ 1 13535
+ 5 13537
= 13827 8
refl 13826
law 13829
subst 13828 13535 13258 13544 13830
+ 1 13537
= 13824 13832
refl 13823
law 13834
subst 13833 52 1 2592 13835
subst 13825 13826 13787 13831 13836
spec 10013 13453 10014
subst 13822 13823 13787 13837 13838
refl 13819
law 13840
subst 13821 13814 13787 13839 13841
+ 1 13816
= 13817 13843
= 13779 1
+ 12031 13576
+ 12031 13578
= 13847 1
+ 51 13576
+ 51 13578
= 13850 289
refl 13849
law 13852
subst 13851 13576 13453 13605 13853
= 13847 13609
refl 13846
law 13856
subst 13855 12031 51 12046 13857
subst 13848 13849 13723 13854 13858
spec 12053 13453 12054
subst 13845 13846 13723 13859 13860
refl 13815
law 13862
subst 13844 13776 13723 13861 13863
subst 13818 13819 13788 13842 13864
spec 10111 13723 13632
subst 13786 13815 13788 13865 13866
subst 13786 13788 13730 13813 13867
refl 13783
law 13869
subst 13785 13777 13730 13868 13870
+ 1 13780
= 13781 13872
refl 13778
law 13874
subst 13873 13776 13723 13861 13875
subst 13782 13783 13731 13871 13876
* 13725 1
+ 55 10109
= 13878 13879
spec 10112 289 10113
spec 13880 13723 13881
subst 13728 13778 13731 13877 13882
subst 13728 13731 13265 13775 13883
* 193 1
s 13885
* 13722 13886
* 13725 13255
= 13888 13878
= 13255 1
+ 13453 51
+ 13457 51
= 13892 1
+ 51 13249
+ 1 13894
spec 11377 13249 11379
+ 13249 51
+ 1 13897
+ 397 51
+ 5 13899
= 13900 8
= 13320 13657
spec 15 13249 1527
spec 13902 51 13903
refl 13898
law 13905
subst 13901 13897 13894 13904 13906
spec 13493 51 13494
subst 13893 13898 13895 13907 13908
subst 13893 13895 13723 13896 13909
s 13453
= 1 13892
+ 13453 0
s 13913
+ 13457 0
s 13915
= 13916 193
add0 13453
law 13918
refl 13914
law 13920
subst 13917 13913 13453 13919 13921
addS 13453 0
law 13923
subst 13893 13914 13911 13922 13924
refl 13891
law 13926
subst 13912 13891 13911 13925 13927
= 13255 193
= 13254 1
* 289 1
* 10108 5
= 13932 1
+ 55 13249
+ 218 397
= 13935 13657
refl 13934
law 13937
subst 13936 55 1 10490 13938
spec 10111 1 13632
subst 13933 13934 13453 13939 13940
= 13254 64
refl 13885
law 13943
subst 13942 193 289 12518 13944
subst 13930 13931 13453 13941 13945
refl 13886
law 13947
subst 13929 13885 13453 13946 13948
subst 13890 13911 13891 13928 13949
subst 13890 13891 13723 13910 13950
refl 13887
law 13952
subst 13889 13886 13723 13951 13953
* 1 13255
= 13256 13955
s 193
= 6833 1
+ 289 51
+ 10108 51
= 13960 1
+ 51 12499
+ 51 12470
= 13963 289
refl 13962
law 13965
subst 13964 12499 289 12501 13966
spec 11905 51 12495
subst 13961 13962 13722 13967 13968
s 289
= 1 13960
+ 289 0
s 13972
+ 10108 0
s 13974
= 13975 193
add0 289
law 13977
refl 13973
law 13979
subst 13976 13972 289 13978 13980
addS 289 0
law 13982
subst 13961 13973 13970 13981 13983
refl 13959
law 13985
subst 13971 13959 13970 13984 13986
= 6833 193
refl 13957
law 13989
subst 13988 193 289 12518 13990
subst 13958 13970 13959 13987 13991
subst 13958 13959 13722 13969 13992
* 13957 13886
refl 13994
law 13995
subst 13956 13957 13722 13993 13996
subst 13257 13887 13724 13954 13997
subst 13257 13724 13265 13884 13998
subst 13257 13265 13268 13721 13999
subst 13252 193 5 13253 14000
mp 13245 13246 14001
intro 14002
mp 13242 1527 14003
intro 14004
gen 14005
mp 196 13235 14006
intro 14007
dne 14008
intro 14009
gen 14010
mp 405 13233 14011
intro 14012
spec 198 1 1527
mp 302 3846 1527
mp 3091 14015 3856
intro 14016
mp 192 14014 14017
intro 14018
gen 14019
mp 396 14013 14020
intro 14021
imp 383 89
all 14023
= 8530 17
imp 14025 89
all 14026
imp 14027 89
imp 14028 89
imp 673 14029
imp 14030 89
imp 14031 89
all 14032
imp 14033 89
* 193 5
spec 373 14035 1527
spec 14034 17 14036
imp 681 89
all 14038
imp 14039 89
spec 14038 1 1527
imp 8537 681
* 438 1
+ 14043 5
= 14044 569
imp 14045 89
all 14046
imp 14047 89
imp 14048 89
imp 6316 14049
imp 14050 89
imp 14051 6325
all 14052
= 376 576
imp 14054 89
all 14055
imp 14056 89
imp 14057 89
imp 242 14058
imp 14059 89
= 576 244
imp 14061 89
all 14062
imp 14063 89
imp 14064 89
imp 242 14065
imp 14066 89
imp 14060 14067
all 14068
all 14069
spec 387 112 1527
spec 14070 17 14071
spec 14053 5 14072
spec 14042 1 14073
mp 383 14074 1527
mp 251 14041 14075
intro 14076
mp 14040 1527 14077
intro 14078
gen 14079
mp 14024 14037 14080
intro 14081
dne 14082
gen 14083
gen 14084
gen 14085
mp 394 14022 14086
intro 14087
mp 382 1527 8676
intro 14089
dne 14090
mp 242 1527 14091
mp 380 1527 1527
intro 14093
intro 14094
mp 382 1527 14095
intro 14096
dne 14097
spec 521 1 1527
= 252 1
= 1 8689
subst 14101 376 127 1527 8700
subst 14100 376 244 8701 14102
mp 245 14099 14103
intro 14104
mp 523 1527 14105
intro 14106
gen 14107
mp 379 14098 14108
intro 14109
dne 14110
mp 248 14092 14111
intro 14112
intro 14113
gen 14114
gen 14115
gen 14116
gen 14117
mp 388 14088 14118
intro 14119
= 362 168
imp 14121 89
all 14122
imp 14123 89
imp 14124 89
imp 360 14125
imp 14126 89
imp 14127 89
all 14128
imp 14129 89
imp 372 14130
all 14131
= 7 168
imp 14133 89
all 14134
imp 14135 89
+ 13236 5
= 14137 0
imp 14138 89
all 14139
imp 14140 89
imp 14141 89
imp 14136 14142
imp 14143 89
imp 14144 89
all 14145
imp 14146 89
ind 372
+ 58 0
= 14149 0
imp 14150 89
all 14151
imp 14152 89
imp 14153 89
imp 293 14154
imp 14155 89
spec 14145 0 1527
mp 293 1527 12436
* 193 0
+ 14159 0
= 14160 0
spec 14151 0 1527
* 6 0
+ 14163 0
= 14164 1
mul0 193
law 14166
add0 14159
law 14168
subst 14165 14159 0 14167 14169
mp 14161 14162 14170
intro 14171
mp 14153 14158 14172
intro 14173
mp 14156 14157 14174
intro 14175
mp 14147 14148 14176
+ 628 5
= 14178 356
imp 14179 89
all 14180
imp 14181 89
imp 14182 89
imp 11539 14183
imp 14184 89
imp 14185 89
all 14186
imp 14187 89
mp 366 1527 1527
intro 14189
intro 14190
mp 368 1527 14191
intro 14192
dne 14193
+ 8737 5
= 14195 618
imp 14196 89
all 14197
imp 14198 89
imp 14199 89
imp 11622 14200
imp 14201 89
imp 14202 89
all 14203
imp 14204 89
= 6 356
imp 14206 89
= 6530 618
imp 14208 89
all 14209
imp 14210 89
+ 628 168
= 14212 356
imp 14213 89
all 14214
imp 14215 89
imp 14216 89
imp 14211 14217
imp 14218 89
spec 14203 6 1527
imp 12469 89
= 6535 5
imp 14222 89
all 14223
imp 14224 89
imp 14221 14225
imp 2473 14226
spec 210 6 1527
spec 14227 356 14228
mp 7873 14229 1527
mp 14207 14230 1527
mp 14211 1527 14231
+ 361 6
= 14233 168
spec 14214 1 1527
+ 625 168
= 14236 1
s 362
s 8722
= 14239 193
refl 14238
law 14241
subst 14240 362 17 1527 14242
addS 361 5
law 14244
subst 14237 14238 168 14243 14245
mp 14234 14235 14246
intro 14247
mp 14216 14232 14248
intro 14249
mp 14219 14220 14250
intro 14251
mp 14205 1527 14252
intro 14253
+ 628 0
= 14255 356
imp 14256 89
all 14257
imp 14258 89
imp 14259 89
imp 9471 14260
imp 14261 89
spec 14203 0 1527
spec 293 112 1527
mp 9471 1527 14264
* 356 193
+ 14266 0
= 14267 168
spec 14257 193 1527
+ 9156 0
= 14270 1
+ 361 356
= 9001 1
+ 64 1
+ 64 168
= 14274 14275
= 1 618
= 1 168
refl 6
law 14279
subst 14278 6 356 1527 14280
refl 356
law 14282
subst 14277 356 6 14281 14283
+ 58 6
refl 14285
law 14286
subst 14276 6 356 14284 14287
subst 14273 14233 168 14246 14288
mulS 356 1
law 14290
add0 14266
law 14292
subst 14271 14266 14272 14291 14293
subst 14271 14272 168 14289 14294
mp 14268 14269 14295
intro 14296
mp 14259 14265 14297
intro 14298
mp 14262 14263 14299
intro 14300
mp 14205 1527 14301
intro 14302
mp 14207 14254 14303
intro 14304
dne 14305
mp 14205 1527 14306
intro 14307
gen 14308
mp 365 14194 14309
intro 14310
dne 14311
intro 14312
mp 368 1527 8891
intro 14314
dne 14315
mp 360 14313 14316
mp 14188 1527 14317
intro 14318
gen 14319
mp 371 1527 14320
intro 14321
dne 14322
intro 14323
gen 14324
mp 14132 14177 14325
gen 14326
mp 374 14120 14327
intro 14328
= 8 356
imp 14330 89
all 14331
imp 14332 89
imp 14333 341
imp 302 14334
all 14335
imp 14336 345
imp 14337 89
imp 14338 89
imp 302 14339
imp 14340 89
imp 14341 89
all 14342
imp 14343 89
imp 353 14344
all 14345
imp 1392 341
imp 302 14347
all 14348
imp 14349 200
imp 14350 89
imp 14351 89
imp 302 14352
imp 14353 89
imp 14354 89
all 14355
imp 14356 89
ind 353
= 59 168
imp 14359 89
all 14360
imp 14361 89
imp 1392 14362
imp 302 14363
all 14364
imp 102 89
imp 14365 14366
imp 14367 89
imp 14368 89
imp 293 14369
imp 14370 89
spec 14355 193 1527
spec 2311 0 2314
mp 302 14373 1527
mp 1392 14374 1527
mp 1388 2394 14375
intro 14376
dne 14377
intro 14378
intro 14379
gen 14380
mp 14365 1527 14381
mp 102 14382 8512
intro 14383
mp 14368 14158 14384
intro 14385
mp 14371 14372 14386
intro 14387
mp 14357 14358 14388
= 8 618
imp 14390 89
all 14391
imp 14392 89
imp 14393 341
imp 302 14394
all 14395
imp 14396 2442
imp 14397 89
imp 14398 89
imp 302 14399
imp 14400 89
imp 14401 89
all 14402
imp 14403 89
* 5 168
= 289 14405
imp 14406 89
all 14407
imp 14408 89
* 17 356
= 59 14410
imp 14411 89
all 14412
imp 14413 89
imp 14333 14414
imp 302 14415
all 14416
= 113 14405
imp 14418 89
all 14419
imp 14420 89
imp 14421 89
imp 14417 14422
imp 14423 89
imp 14424 89
imp 14409 14425
imp 14426 89
spec 14402 13699 1527
= 289 168
imp 14429 89
all 14430
imp 14431 89
spec 308 6 3982
mp 302 14433 1527
spec 293 5 1527
mp 14432 14434 14435
mp 14409 1527 14436
imp 14278 89
= 70 112
imp 14439 89
all 14440
imp 14441 89
= 70 148
imp 14443 89
all 14444
imp 14445 89
imp 14442 14446
spec 322 1 1527
spec 321 5 14448
spec 14447 168 14449
imp 421 473
imp 302 14451
spec 14452 1 1527
mp 302 14453 1527
spec 324 17 11741
spec 209 168 9249
mp 14333 14456 1527
mp 14438 14457 1527
mp 360 14455 14458
mp 337 14454 14459
mp 341 14450 14460
mp 14414 1527 14461
intro 14462
= 64 14405
spec 14412 5 1527
= 2483 14410
subst 3119 1 168 1527 3186
* 1 356
= 361 14468
spec 66 168 1527
spec 14469 5 14470
subst 14466 168 1 14467 14471
mp 14464 14465 14472
intro 14473
mp 14414 1527 14474
intro 14475
mp 14438 14463 14476
intro 14477
dne 14478
intro 14479
intro 14480
gen 14481
mp 14417 1527 14482
= 8 14405
imp 14484 89
all 14485
imp 14486 89
spec 6082 1 6083
spec 9412 13699 14488
mp 121 14489 1527
spec 332 1 1527
spec 331 6 14491
mp 14432 14492 14435
mp 14487 14490 14493
mp 14421 14483 14494
intro 14495
mp 14424 14437 14496
intro 14497
mp 14427 14428 14498
intro 14499
intro 14500
mp 121 1527 1527
intro 14502
intro 14503
mp 346 1527 14504
intro 14505
dne 14506
mp 121 14501 14507
intro 14508
mp 344 1527 1527
intro 14510
intro 14511
mp 346 1527 14512
intro 14513
dne 14514
mp 344 14509 14515
intro 14516
mp 347 1527 1527
intro 14518
intro 14519
mp 349 1527 14520
intro 14521
dne 14522
mp 347 14517 14523
intro 14524
mp 349 1527 7834
intro 14526
dne 14527
mp 302 14525 14528
intro 14529
mp 350 14530 1527
mp 14404 1527 14531
intro 14532
gen 14533
mp 352 1527 14534
intro 14535
dne 14536
intro 14537
gen 14538
mp 14346 14389 14539
gen 14540
mp 355 14329 14541
intro 14542
= 2549 69
imp 14544 89
all 14545
imp 14546 89
= 25 2544
imp 14548 89
all 14549
imp 14550 89
= 113 10763
imp 14552 89
all 14553
imp 14554 89
+ 10763 1
= 14556 5
imp 14557 89
all 14558
imp 14559 89
imp 14560 121
imp 14555 14561
spec 9413 2534 9414
spec 14562 59 14563
= 5 2534
spec 9256 2534 9257
= 1 2544
refl 2534
law 14568
subst 14567 2534 5 4604 14569
mp 14565 14566 14570
mp 14551 14564 14571
= 14556 148
imp 14573 89
all 14574
imp 14575 89
imp 302 14576
imp 2571 14577
= 147 4093
imp 14579 89
all 14580
imp 14581 89
imp 108 14582
imp 9463 14583
all 14584
= 1277 112
imp 14586 89
all 14587
imp 14588 89
* 252 17
+ 14590 1
= 14591 148
imp 14592 89
all 14593
imp 14594 89
imp 108 14595
imp 14589 14596
all 14597
all 14598
spec 157 5 1527
spec 14599 5 14600
spec 14585 51 14601
spec 14578 1 14602
mp 2561 14603 7867
mp 302 14604 1527
mp 14547 14572 14605
intro 14606
gen 14607
gen 14608
mp 333 14543 14609
intro 14610
+ 4885 1
= 14612 12470
imp 14613 89
all 14614
imp 14615 89
= 4937 18
imp 14617 89
all 14618
imp 14619 89
imp 14620 9410
all 14621
spec 166 5 1527
spec 14622 1 14623
spec 164 51 14624
= 169 12470
imp 14626 89
all 14627
imp 14628 89
= 14612 168
imp 14630 89
all 14631
imp 14632 89
+ 2103 1
= 14634 356
imp 14635 89
all 14636
imp 14637 89
= 14634 5
imp 14639 89
all 14640
imp 14641 89
imp 2473 14642
imp 14638 14643
+ 2106 1
= 14645 17
imp 14646 89
all 14647
imp 14648 89
= 14645 5
imp 14650 89
all 14651
imp 14652 89
imp 108 14653
imp 14649 14654
all 14655
spec 125 12470 1527
spec 14656 6 14657
spec 14644 12499 14658
= 12470 6
imp 12473 14642
spec 110 12470 1527
spec 14661 6 14662
subst 14278 6 10108 12488 14280
subst 12473 10108 6 14664 12471
mp 14660 14663 14665
mp 14633 14659 14666
= 7 12470
imp 14668 89
all 14669
imp 14670 89
= 722 168
imp 14672 89
all 14673
imp 14674 89
imp 186 2473
imp 14675 14676
spec 2482 193 2484
spec 14677 12499 14678
mp 173 14679 1527
= 193 12499
imp 12498 186
spec 110 193 1527
spec 14682 12499 14683
subst 12502 12499 289 12501 12516
subst 12498 289 12499 14685 12518
mp 14681 14684 14686
mp 14671 14680 14687
mp 14629 14667 14688
mp 14616 14625 14689
intro 14690
gen 14691
gen 14692
mp 326 14611 14693
intro 14694
= 4018 406
imp 14696 89
all 14697
imp 14698 89
* 112 64
= 14700 69
spec 14697 64 1527
* 127 10582
= 14703 1
* 311 5
* 4093 17
= 14706 2483
refl 14705
law 14708
subst 14707 311 17 1527 14709
= 1 14706
spec 4802 5 4809
subst 14711 14705 14700 14712 14709
subst 14704 14705 69 14710 14713
mp 14701 14702 14714
intro 14715
mp 14699 1527 14716
intro 14717
gen 14718
mp 314 1527 14719
intro 14720
dne 14721
intro 14722
gen 14723
gen 14724
gen 14725
mp 323 14695 14726
intro 14727
+ 12031 1
= 14729 69
imp 14730 89
all 14731
imp 14732 89
= 289 12031
imp 14734 89
all 14735
imp 14736 89
= 14729 5
imp 14738 89
all 14739
imp 14740 89
imp 14741 302
imp 14737 14742
spec 2312 12031 2313
spec 14743 59 14744
= 51 12031
= 51 1
imp 14747 302
spec 110 51 1527
spec 14748 12031 14749
= 1 12031
refl 12031
law 14752
subst 14751 12031 51 12046 14753
mp 14746 14750 14754
mp 14737 14745 14755
= 14729 148
imp 14757 89
all 14758
imp 14759 89
imp 302 14760
imp 550 14761
= 9482 4093
imp 14763 89
all 14764
imp 14765 89
imp 108 14766
imp 417 14767
all 14768
spec 9497 5 9498
spec 14769 51 14770
spec 14762 1 14771
mp 298 14772 1527
mp 302 14773 1527
mp 14733 14756 14774
intro 14775
intro 14776
gen 14777
gen 14778
mp 310 14728 14779
intro 14780
imp 97 293
spec 175 0 1527
spec 14782 1 14783
mp 97 14784 6094
gen 14785
mp 294 14781 14786
intro 14787
= 51 225
imp 14789 89
all 14790
imp 14791 89
imp 14792 89
imp 223 14793
imp 14794 89
= 51 244
imp 14796 89
all 14797
imp 14798 89
imp 14799 89
imp 242 14800
imp 14801 89
s 939
+ 14803 1
= 14804 258
imp 14805 89
all 14806
imp 14807 89
+ 263 939
= 51 14809
imp 14810 89
all 14811
imp 14812 89
imp 14813 89
imp 14808 14814
imp 14815 89
imp 14802 14816
imp 236 14817
all 14818
all 14819
imp 14795 89
imp 14820 14821
imp 14822 89
imp 14823 89
imp 14795 14824
imp 14825 89
imp 14826 89
all 14827
imp 14828 89
spec 285 51 1527
s 12031
= 217 14831
imp 14832 89
all 14833
imp 14834 89
* 1 14831
+ 14836 51
= 51 14837
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
imp 14835 14842
imp 14843 89
* 168 51
s 14845
= 7 14846
imp 14847 89
all 14848
imp 14849 89
* 1 14846
+ 14851 5
= 51 14852
imp 14853 89
all 14854
imp 14855 89
imp 14856 89
imp 14850 14857
imp 14858 89
s 1393
+ 14860 1
* 256 51
s 14862
= 14861 14863
imp 14864 89
all 14865
imp 14866 89
* 1 14863
+ 14868 1393
= 51 14869
imp 14870 89
all 14871
imp 14872 89
imp 14873 89
imp 14867 14874
imp 14875 89
imp 14859 14876
imp 236 14877
all 14878
all 14879
imp 14844 89
imp 14880 14881
imp 14882 89
imp 14883 89
imp 14844 14884
imp 14885 89
spec 14827 51 1527
+ 216 0
= 14888 14831
spec 14833 0 1527
= 14888 1
+ 51 51
= 1 14831
= 14831 1
= 1 14892
= 14892 1
+ 51 0
s 14897
= 14898 193
add0 51
law 14900
refl 14898
law 14902
subst 14899 14897 51 14901 14903
addS 51 0
law 14905
subst 14896 14898 216 14904 14906
refl 14892
law 14908
subst 14895 14892 216 14907 14909
= 14831 193
refl 14831
law 14912
subst 14911 12031 51 12046 14913
subst 14894 216 14892 14910 14914
subst 14893 14831 14892 14915 14913
+ 14892 0
add0 14892
law 14918
= 14888 12504
refl 14888
law 14921
subst 14920 216 14892 14910 14922
subst 14891 14917 14892 14919 14923
subst 14891 14892 14831 14916 14924
mp 14889 14890 14925
intro 14926
mp 14835 1527 14927
* 0 14831
+ 14929 51
= 51 14930
spec 14839 0 1527
= 1 14930
= 14930 1
+ 0 51
spec 3 51 1527
= 14930 12499
= 14929 1
* 0 14892
spec 49 14892 1527
= 14929 48
refl 14929
law 14942
subst 14941 14831 14892 14915 14943
subst 14938 14939 0 14940 14944
refl 14930
law 14946
subst 14937 14929 0 14945 14947
subst 14934 14935 51 14936 14948
subst 14933 14930 51 14949 14947
mp 14931 14932 14950
intro 14951
mp 14841 14928 14952
intro 14953
mp 14844 1527 14954
mp 14880 1527 7924
mp 14844 14956 14954
intro 14957
mp 14883 14955 14958
intro 14959
mp 14886 14887 14960
intro 14961
mp 14829 14830 14962
intro 14963
gen 14964
mp 288 14788 14965
intro 14966
spec 2482 1 2484
spec 11516 5 14968
spec 6814 1 6815
mp 108 14970 1527
mp 187 14971 1527
mp 186 14969 14972
mp 204 14973 1527
mp 2453 2454 14974
intro 14975
dne 14976
intro 14977
intro 14978
gen 14979
gen 14980
mp 215 14967 14981
intro 14982
mp 192 14014 1527
spec 3003 1 1527
+ 618 5
= 14986 1
= 1 133
refl 135
law 14989
subst 14988 135 17 1527 14990
subst 5350 17 135 14991 5358
= 14986 128
+ 51 4886
+ 112 193
+ 127 6
= 1 14996
= 14996 1
+ 127 10108
= 14999 1
+ 51 4936
= 15001 289
spec 2109 1 2110
refl 4916
law 15004
subst 15002 113 4886 15003 15005
+ 127 289
+ 51 128
= 15007 15008
spec 10346 51 10347
spec 15009 1 15010
subst 15000 4916 14994 15006 15011
= 14996 128
refl 14995
law 15014
subst 15013 193 289 12518 15015
subst 14998 4915 14994 15012 15016
subst 14997 14995 14994 15017 15015
+ 2105 1
+ 4913 5
= 15020 1
+ 4913 1
= 15022 15008
spec 11906 112 11907
spec 15023 1 15024
subst 15021 4916 14994 15006 15025
= 14986 13
refl 722
law 15028
subst 15027 356 2105 2130 15029
subst 14987 15019 14994 15026 15030
subst 14987 14994 14995 15018 15031
subst 14993 193 5 13253 15032
subst 14987 135 17 14992 15033
mp 1356 14985 15034
intro 15035
mp 3005 1527 15036
intro 15037
gen 15038
mp 196 14984 15039
intro 15040
dne 15041
mp 1359 1527 15042
intro 15043
= 112 113
subst 15045 0 1 3856 4642
subst 2404 25 5 1527 15046
mp 37 1527 15047
intro 15048
dne 15049
mp 1359 1527 15050
intro 15051
mp 192 15044 15052
intro 15053
dne 15054
mp 1359 1527 15055
intro 15056
gen 15057
mp 107 1527 15058
intro 15059
dne 15060
intro 15061
intro 15062
gen 15063
gen 15064
mp 211 14983 15065
intro 15066
= 8 168
imp 15068 89
all 15069
imp 15070 89
imp 894 15071
all 15072
imp 206 15073
all 15074
imp 97 89
imp 15076 1392
all 15077
ind 206
mp 97 1527 6094
intro 15080
dne 15081
intro 15082
gen 15083
mp 15078 15079 15084
= 25 356
imp 15086 89
all 15087
imp 15088 89
spec 175 1 1527
spec 174 17 15090
imp 2442 421
spec 15092 1 1527
= 619 6
imp 15094 89
all 15095
imp 15096 89
imp 692 15097
spec 175 17 1527
spec 15098 1 15099
mp 121 15100 1527
subst 1363 193 5 13253 15101
mp 1359 1527 15102
intro 15103
mp 345 15093 15104
mp 337 15091 15105
subst 14393 193 5 13253 15106
mp 15089 1527 15107
intro 15108
gen 15109
mp 196 14984 15110
intro 15111
dne 15112
mp 15071 1527 15113
intro 15114
spec 97 6 1527
subst 14333 0 1 3856 15116
mp 15071 1527 15117
intro 15118
mp 192 15115 15119
intro 15120
dne 15121
intro 15122
gen 15123
intro 15124
gen 15125
mp 15075 15085 15126
mp 207 15067 15127
intro 15128
= 193 0
imp 15130 89
= 6 193
imp 15132 89
all 15133
imp 15134 89
imp 15131 15135
imp 198 15136
all 15137
imp 1379 89
= 0 193
imp 15140 89
all 15141
imp 15142 89
imp 15139 15143
ind 198
mp 1379 1527 3100
intro 15146
dne 15147
intro 15148
mp 15144 15145 15149
= 193 193
spec 15133 1 1527
refl 193
law 15153
mp 15151 15152 15154
intro 15155
intro 15156
intro 15157
gen 15158
mp 15138 15150 15159
mp 199 15129 15160
intro 15161
mp 186 14969 1527
spec 110 1 1527
spec 109 5 15164
subst 3972 5 1 1527 3980
mp 3119 15165 15166
mp 204 15163 15167
mp 2453 2454 15168
intro 15169
intro 15170
gen 15171
gen 15172
mp 190 15162 15173
intro 15174
nz 1
law 15176
+ 5 193
= 15178 12474
+ 1 6
= 15180 12504
= 6 0
imp 15181 15182
+ 1 168
= 15184 13
= 168 5
imp 15185 15186
all 15187
spec 46 193 1527
spec 15188 0 15189
spec 15183 5 15190
+ 17 6
= 15192 1
= 1 4636
refl 12474
law 15195
subst 15194 12474 5 12478 15196
subst 12454 5 12474 15197 1527
+ 17 10108
= 15199 1
+ 17 289
= 15201 12463
spec 10190 51 10191
spec 15202 1 15203
subst 15200 11376 12451 12461 15204
= 15192 25
refl 15178
law 15207
subst 15206 193 289 12518 15208
subst 15193 11375 12451 15205 15209
subst 15193 12451 7 12493 15210
subst 15193 7 12474 15198 15211
mp 15179 15191 15212
mp 15130 15177 15213
mp 89 1527 15214
intro 15215
gen 15216
mp 179 1527 15217
intro 15218
dne 15219
intro 15220
gen 15221
mp 182 15175 15222
intro 15223
spec 14673 1 1527
+ 356 5
= 15226 193
= 1 135
refl 25
law 15229
subst 15228 25 5 1527 15230
subst 3972 5 25 15231 3980
= 15226 1
+ 51 42
s 25
s 135
= 1 15236
= 15236 1
+ 42 51
+ 5 112
+ 15240 51
= 15241 1
+ 1 4858
spec 11377 17 11379
+ 1 4885
+ 5 2103
= 15246 8
refl 15245
law 15248
subst 15247 4885 4858 4889 15249
+ 15240 1
= 15251 10188
spec 22 17 9897
spec 15252 51 15253
subst 15242 15245 15243 15250 15254
subst 15242 15243 15234 15244 15255
s 42
= 1 15241
+ 42 0
s 15259
+ 15240 0
s 15261
= 15262 193
add0 42
law 15264
refl 15260
law 15266
subst 15263 15259 42 15265 15267
addS 42 0
law 15269
subst 15242 15260 15257 15268 15270
refl 15239
law 15272
subst 15258 15239 15257 15271 15273
= 15236 193
spec 4887 1 4888
refl 15235
law 15277
subst 15275 25 42 15276 15278
subst 15238 15257 15239 15274 15279
subst 15238 15239 15234 15256 15280
subst 15237 15235 15234 15281 15278
+ 2105 5
= 15283 1
+ 51 135
= 15285 289
refl 12463
law 15287
subst 15286 25 42 15276 15288
= 15019 4916
spec 11906 17 11907
spec 15290 1 15291
subst 15284 12463 15234 15289 15292
= 15226 13
refl 169
law 15295
subst 15294 168 4858 4903 15296
subst 15233 12462 15234 15293 15297
subst 15233 15234 15235 15282 15298
subst 15227 25 5 15232 15299
mp 170 15225 15300
intro 15301
mp 14675 1527 15302
intro 15303
gen 15304
mp 107 1527 15305
intro 15306
dne 15307
intro 15308
gen 15309
gen 15310
mp 176 15224 15311
intro 15312
spec 130 1 1527
+ 113 5
= 15315 18
= 4937 113
= 4936 112
imp 15317 15318
= 7365 8
= 7364 5
imp 15320 15321
all 15322
spec 40 113 1527
spec 15323 17 15324
spec 15319 5 15325
+ 4936 17
= 15327 1
+ 1 15240
+ 133 5
= 1 15330
= 15330 1
+ 4853 5
= 15333 1
+ 5 4886
spec 32 112 10206
+ 17 4936
= 15337 25
refl 10188
law 15339
subst 15338 113 4886 15003 15340
+ 4853 1
+ 17 128
= 15342 15343
spec 9855 112 9856
spec 15344 1 15345
subst 15334 10188 15335 15341 15346
subst 15334 15335 15329 15336 15347
= 15330 13
spec 2109 5 2110
refl 159
law 15351
subst 15349 135 15240 15350 15352
subst 15332 15251 15329 15348 15353
subst 15331 159 15329 15354 15352
+ 4886 5
+ 5 127
+ 15357 17
= 15358 1
+ 1 135
+ 5 133
= 15361 8
refl 15360
law 15363
subst 15362 135 15240 15350 15364
+ 15357 1
= 15366 4919
spec 22 112 9897
spec 15367 5 15368
subst 15359 15360 15329 15365 15369
= 15327 42
refl 15315
law 15372
subst 15371 113 4886 15003 15373
subst 15328 15356 15329 15370 15374
subst 15328 15329 159 15355 15375
subst 15328 159 18 1527 15376
mp 15316 15326 15377
mp 114 15314 15378
intro 15379
mp 132 1527 15380
intro 15381
gen 15382
mp 162 1527 15383
intro 15384
dne 15385
intro 15386
gen 15387
gen 15388
gen 15389
mp 167 15313 15390
intro 15391
+ 1160 1
= 15393 146
imp 15394 89
all 15395
imp 15396 89
+ 4704 1
= 15398 1160
imp 15399 89
all 15400
imp 15401 89
+ 1393 4018
+ 1160 15403
= 15404 146
spec 15400 15403 1527
+ 2460 64
+ 4704 15407
= 15408 1080
= 1 9743
refl 532
law 15411
subst 15410 532 127 1527 15412
subst 8691 127 532 15413 8693
* 9743 5
+ 2460 15415
+ 4704 15416
* 9743 1
= 15417 15418
= 1 4936
refl 113
law 15421
subst 15420 113 17 1527 15422
subst 5350 17 113 15423 5358
= 15417 1
+ 1393 854
+ 3354 15426
+ 64 15427
* 532 113
* 9743 4936
= 1 15430
= 15430 1
+ 5 252
* 15433 4886
+ 17 569
* 15435 15357
= 15436 1
+ 64 1393
+ 3354 854
+ 15438 15439
+ 10582 2460
+ 975 6259
+ 15441 15442
= 15443 1
+ 1393 15439
+ 64 15445
+ 2460 15442
+ 10582 15447
= 15448 10600
+ 2460 3330
+ 975 2465
= 15450 15451
spec 12924 3354 12925
spec 15452 854 15453
refl 15446
law 15455
subst 15449 15445 15427 15454 15456
+ 15441 1
+ 10582 2465
= 15458 15459
spec 10710 1393 10711
spec 15460 15439 15461
subst 15444 15446 15428 15457 15462
* 5 4886
* 252 4886
+ 15464 15465
* 17 15357
* 569 15357
+ 15467 15468
= 15469 1
+ 15438 15465
+ 15441 15468
= 15472 15458
= 15468 1
+ 4023 1160
+ 10411 4704
= 15476 1
+ 3354 1160
+ 975 4704
= 15479 3330
spec 10418 112 10419
refl 15478
law 15482
subst 15480 1160 854 15481 15483
+ 1 4704
= 15476 15485
refl 15475
law 15487
subst 15486 4023 3354 10420 15488
subst 15477 15478 15439 15484 15489
* 569 8
+ 10411 10417
= 15491 15492
* 576 8
* 576 5
+ 15495 13068
= 15494 15496
all 15497
spec 74 252 1527
spec 15498 1 15499
spec 15493 112 15500
subst 15474 15475 15439 15490 15501
refl 15471
law 15503
subst 15473 15465 15439 15502 15504
+ 1 15468
= 15469 15506
= 15467 1
+ 59 1393
+ 69 2460
= 15510 12762
refl 15509
law 15512
subst 15511 59 64 11951 15513
spec 9963 1 9964
spec 72 112 15515
subst 15508 15509 15438 15514 15516
refl 15466
law 15518
subst 15507 15464 15438 15517 15519
subst 15470 15471 15440 15505 15520
* 15435 1
+ 70 10417
= 15522 15523
* 135 1
+ 311 59
= 15525 15526
all 15527
spec 80 5 1527
spec 15528 252 15529
spec 15524 4886 15530
subst 15437 15466 15440 15521 15531
subst 15437 15440 15428 15463 15532
* 15433 113
* 15435 4936
= 15535 15522
refl 15534
law 15537
subst 15536 113 4886 15003 15538
* 1 4936
= 15430 15540
spec 10053 5 10054
refl 15429
law 15543
subst 15541 532 15433 15542 15544
subst 15432 15534 15434 15539 15545
subst 15432 15434 15428 15533 15546
subst 15431 15429 15428 15547 15544
+ 3354 1393
+ 64 15549
+ 854 15550
+ 975 2460
+ 10582 15552
+ 6259 15553
= 15554 1
+ 854 15549
+ 64 15556
+ 6259 15552
+ 10582 15558
= 15559 10600
= 15558 1
+ 854 1393
+ 3354 15562
+ 6259 2460
+ 975 15564
= 15565 3330
+ 6259 1
+ 1 6259
= 15567 15568
spec 15 854 1527
spec 15569 1393 15570
refl 15563
law 15572
subst 15566 15562 15426 15571 15573
+ 6259 3330
+ 975 15567
= 15575 15576
+ 6286 8
+ 6286 1
+ 5 15579
= 15578 15580
all 15581
spec 34 854 1527
spec 15582 3354 15583
spec 15577 1393 15584
subst 15561 15563 15427 15574 15585
refl 15557
law 15587
subst 15560 15556 15427 15586 15588
+ 6259 10600
+ 10582 15567
= 15590 15591
spec 15582 64 15583
spec 15592 15549 15593
subst 15555 15557 15428 15589 15594
* 532 1
+ 1393 15596
+ 854 15597
+ 6259 15416
= 15599 15567
= 15416 1
+ 64 3354
+ 1393 15602
+ 10582 975
+ 2460 15604
= 15605 1
+ 1393 3354
+ 64 15607
+ 2460 975
+ 10582 15609
= 15610 10600
spec 12763 3354 12764
refl 15608
law 15613
subst 15611 15607 15549 15612 15614
+ 2460 10600
= 15616 15459
spec 12924 64 12925
spec 15617 3354 15618
subst 15606 15608 15550 15615 15619
= 15416 2465
= 15415 1
* 15433 1
* 15435 5
= 15624 1
+ 59 4023
+ 69 10411
= 15627 1
+ 64 4023
+ 10582 10411
= 15630 10600
refl 15629
law 15632
subst 15631 4023 3354 10420 15633
= 15627 10424
refl 15626
law 15636
subst 15635 59 64 11951 15637
subst 15628 15629 15602 15634 15638
spec 15524 1 15530
subst 15625 15626 15602 15639 15640
= 15415 64
refl 15596
law 15643
subst 15642 532 15433 15542 15644
subst 15622 15623 15602 15641 15645
refl 15597
law 15647
subst 15621 15596 15602 15646 15648
subst 15601 15603 15550 15620 15649
refl 15598
law 15651
subst 15600 15597 15550 15650 15652
+ 1 15416
= 15417 15654
+ 1160 15597
refl 15656
law 15657
subst 15655 1160 854 15481 15658
subst 15425 15598 15551 15653 15659
subst 15425 15551 15428 15595 15660
subst 15425 15428 15429 15548 15661
subst 15419 113 17 15424 15662
subst 15409 532 127 15414 15663
mp 15405 15406 15664
intro 15665
mp 15402 1527 15666
intro 15667
gen 15668
mp 116 1527 15669
intro 15670
dne 15671
mp 15397 1527 15672
intro 15673
gen 15674
mp 131 1527 15675
intro 15676
dne 15677
intro 15678
intro 15679
gen 15680
gen 15681
gen 15682
gen 15683
mp 158 15392 15684
intro 15685
+ 4850 1
= 15687 133
imp 15688 89
all 15689
imp 15690 89
+ 1163 1
= 15692 4850
imp 15693 89
all 15694
imp 15695 89
+ 4850 8
= 15697 133
spec 15694 8 1527
+ 1163 18
= 15700 4886
+ 9743 1
= 15700 15702
= 15700 1
+ 5 4910
+ 1 15705
+ 532 113
+ 9743 4936
= 1 15708
= 15708 1
+ 15433 4886
+ 15435 15357
= 15712 1
+ 1 4910
+ 5 15714
spec 32 4910 10206
+ 252 4886
+ 5 15717
+ 569 15357
+ 17 15719
= 15720 25
= 15719 1
+ 1 4850
+ 5 1163
= 15724 8
spec 10053 112 10054
refl 15723
law 15727
subst 15725 4850 4910 15726 15728
+ 576 8
+ 5 1711
= 15730 15731
all 15732
spec 34 252 1527
spec 15733 1 15734
spec 4877 112 15735
subst 15722 15723 15714 15729 15736
refl 15718
law 15738
subst 15721 15717 15714 15737 15739
+ 15435 1
+ 17 1617
= 15741 15742
spec 9855 252 9856
spec 15743 4886 15744
subst 15713 15718 15715 15740 15745
subst 15713 15715 15706 15716 15746
+ 15433 113
+ 15435 4936
= 15749 15741
refl 15748
law 15751
subst 15750 113 4886 15003 15752
+ 1 4936
= 15708 15754
refl 15707
law 15756
subst 15755 532 15433 15542 15757
subst 15710 15748 15711 15753 15758
subst 15710 15711 15706 15747 15759
subst 15709 15707 15706 15760 15757
+ 4910 13
+ 127 569
+ 15763 9906
= 15764 1
+ 1 15433
+ 112 15766
+ 5 15435
+ 127 15768
= 15769 1
+ 112 15433
+ 1 15771
+ 127 15435
+ 5 15773
= 15774 8
+ 127 25
= 15776 15343
spec 10346 5 10347
spec 15777 252 15778
refl 15772
law 15780
subst 15775 15771 15705 15779 15781
spec 4920 15433 10354
subst 15770 15772 15706 15782 15783
+ 252 13
+ 112 15785
+ 569 9906
+ 127 15787
= 15788 128
= 15787 1
+ 1 532
+ 5 9743
= 15792 8
refl 15791
law 15794
subst 15793 532 15433 15542 15795
spec 4877 5 15735
subst 15790 15791 15766 15796 15797
refl 15786
law 15799
subst 15789 15785 15766 15798 15800
+ 15763 1
+ 127 1617
= 15802 15803
+ 532 1
= 15805 10343
all 15806
spec 23 112 1527
spec 15807 252 15808
spec 15804 13 15809
subst 15765 15786 15767 15801 15810
subst 15765 15767 15706 15784 15811
+ 4910 8
+ 15763 18
= 15814 15802
refl 15813
law 15816
subst 15815 8 13 10148 15817
+ 1 18
= 15700 15819
refl 15697
law 15821
subst 15820 4850 4910 15726 15822
subst 15704 15813 15762 15818 15823
subst 15704 15762 15706 15812 15824
subst 15704 15706 15707 15761 15825
subst 15703 113 17 15424 15826
subst 15701 532 127 15414 15827
mp 15698 15699 15828
intro 15829
mp 15696 1527 15830
intro 15831
gen 15832
mp 116 1527 15833
intro 15834
dne 15835
mp 15691 1527 15836
intro 15837
gen 15838
mp 131 1527 15839
intro 15840
dne 15841
intro 15842
intro 15843
gen 15844
gen 15845
gen 15846
gen 15847
mp 145 15686 15848
intro 15849
= 4918 17
spec 14587 8 1527
+ 252 18
= 15853 1
= 15853 13
= 1 7364
subst 15856 4936 112 1527 7494
refl 112
law 15858
subst 11700 112 4936 15857 15859
+ 1 15357
+ 7364 5
= 1 15862
= 15862 1
+ 7670 5
= 15865 1
+ 5 2108
spec 32 127 10206
+ 17 532
= 15869 25
spec 4866 1 4867
refl 4919
law 15872
subst 15870 128 2108 15871 15873
+ 7670 1
+ 17 1277
= 15875 15876
spec 9855 127 9856
spec 15877 1 15878
subst 15866 4919 15867 15874 15879
subst 15866 15867 15861 15868 15880
= 15862 13
spec 4866 5 4867
refl 4937
law 15884
subst 15882 4936 15357 15883 15885
subst 15864 15366 15861 15881 15886
subst 15863 4937 15861 15887 15885
+ 127 13
+ 252 9906
= 15890 1
+ 5 7364
= 15892 8
refl 15754
law 15894
subst 15893 4936 15357 15883 15895
spec 4878 1 4879
spec 10345 5 15897
subst 15891 15754 15861 15896 15898
= 15853 1277
refl 4918
law 15901
subst 15900 8 13 10148 15902
subst 15854 15889 15861 15899 15903
subst 15854 15861 4937 15888 15904
subst 15855 4936 112 15860 15905
subst 15854 113 17 15424 15906
mp 15851 15852 15907
intro 15908
mp 14589 1527 15909
intro 15910
gen 15911
mp 116 1527 15912
intro 15913
dne 15914
mp 9410 1527 15915
intro 15916
gen 15917
mp 116 1527 15918
intro 15919
dne 15920
intro 15921
intro 15922
gen 15923
gen 15924
gen 15925
mp 126 15850 15926
intro 15927
= 12474 1
spec 106 0 1527
= 4636 1
subst 15931 5 1 1527 12478
mp 15929 15930 15932
intro 15933
intro 15934
gen 15935
gen 15936
mp 111 15928 15937
intro 15938
= 12499 193
spec 100 51 1527
= 1 6
subst 15942 193 289 12518 15154
subst 12503 289 193 15943 12501
mp 15940 15941 15944
intro 15945
gen 15946
mp 103 15939 15947
intro 15948
spec 95 1 1527
spec 3 1 1527
mp 3 15950 15951
intro 15952
gen 15953
mp 98 15949 15954
intro 15955
= 12504 1
spec 90 0 1527
mp 15957 15958 12508
intro 15959
gen 15960
mp 93 15956 15961
intro 15962
* 69 193
* 5 193
* 17 15965
= 15964 15966
imp 84 15967
all 15968
* 59 0
* 1 0
* 5 15971
= 15970 15972
ind 84
* 69 0
= 15975 1
* 5 0
= 6109 70
= 1 15977
mul0 1
law 15980
refl 15971
law 15982
subst 15979 15971 0 15981 15983
refl 15977
law 15985
subst 15978 0 15971 15984 15986
= 1 6109
mul0 5
law 15989
subst 15988 15977 0 15990 15986
subst 3091 15977 15972 15987 15991
mul0 59
law 15993
subst 15976 0 15972 15992 15994
mp 15973 15974 15995
* 406 6
= 15997 1
+ 82 69
* 406 5
+ 16000 406
= 16001 1
+ 83 69
+ 13175 406
= 16004 1
+ 59 5
* 17 16006
+ 69 17
* 112 16008
= 16009 311
* 17 6
= 1 16011
mulS 5 1
law 16013
refl 15965
law 16015
subst 16012 15965 16006 16014 16016
refl 16007
law 16018
subst 16010 16006 15965 16017 16019
= 1 16009
+ 69 1
* 112 16022
+ 13175 311
= 16023 16024
spec 10776 59 10777
spec 16025 5 16026
subst 16021 16007 16003 16027 16019
subst 16005 16007 15966 16020 16028
= 16001 12256
refl 15999
law 16031
subst 16030 82 83 1527 16032
subst 16002 16003 15966 16029 16033
mulS 69 1
law 16035
subst 15998 15999 15966 16034 16036
intro 16037
gen 16038
mp 15969 15996 16039
gen 16040
gen 16041
mp 87 15963 16042
intro 16043
+ 112 17
* 16045 5
= 16046 1
* 1 18
* 5 16045
= 16049 1
+ 2483 64
+ 1393 10582
= 16052 1
+ 70 64
+ 148 10582
= 16055 6057
spec 66 1 1527
spec 65 5 16057
refl 16054
law 16059
subst 16056 64 59 16058 16060
+ 1 10582
= 16052 16062
spec 65 17 16057
refl 16051
law 16065
subst 16063 2483 70 16064 16066
subst 16053 16054 77 16061 16067
* 5 113
+ 1393 59
= 16069 16070
spec 73 17 9999
spec 16071 5 16072
subst 16050 16051 77 16068 16073
* 16045 1
* 1 16045
= 16075 16076
spec 66 18 1527
spec 16077 1 16078
subst 16047 16048 77 16074 16079
gen 16080
gen 16081
gen 16082
mp 81 16044 16083
intro 16084
* 17 15178
* 17 193
+ 69 16087
= 16086 16088
imp 72 16089
all 16090
* 5 12504
+ 59 15977
= 16092 16093
ind 72
* 17 12474
= 16096 1
= 69 1
+ 59 0
+ 69 0
= 16100 16022
refl 16099
law 16102
subst 16101 0 15977 15991 16103
= 1 16100
add0 59
law 16106
subst 16105 16099 59 16107 16103
subst 16098 16099 16093 16104 16108
= 16096 70
refl 16092
law 16111
subst 16110 12504 1 12508 16112
subst 16097 59 16093 16109 16113
mp 16094 16095 16114
* 112 15192
= 16116 1
* 17 9
s 18
* 112 16119
= 16120 1
+ 68 17
* 112 18
+ 16123 112
= 16124 1
+ 71 17
+ 406 148
+ 16127 112
= 16128 1
+ 70 17
+ 69 16130
+ 148 112
+ 406 16132
= 16133 2572
* 112 6
= 1 16135
mulS 17 1
law 16137
refl 16087
law 16139
subst 16136 16087 16130 16138 16140
refl 16131
law 16142
subst 16134 16130 16087 16141 16143
+ 16127 1
+ 406 6057
= 16145 16146
+ 4511 5
+ 16148 1
+ 4511 8
= 16149 16150
all 16151
spec 23 69 1527
spec 16152 70 16153
spec 16147 17 16154
subst 16129 16131 16088 16144 16155
= 16124 4886
refl 16122
law 16158
subst 16157 68 71 1527 16159
subst 16125 16126 16088 16156 16160
mulS 17 8
law 16162
subst 16121 16122 16088 16161 16163
= 16116 311
addS 5 1
law 16166
refl 16086
law 16168
subst 16165 15178 9 16167 16169
subst 16117 16118 16088 16164 16170
intro 16171
gen 16172
mp 16091 16115 16173
gen 16174
gen 16175
mp 75 16085 16176
intro 16177
= 15965 14035
imp 65 16179
all 16180
= 15971 48
ind 65
= 15977 1
* 0 5
= 1 16185
spec 49 1 1527
refl 48
law 16188
subst 16186 48 0 16187 16189
subst 16184 0 48 16190 15981
mp 16182 16183 16191
= 16011 1
= 16008 1
+ 64 5
* 6 17
= 1 16196
spec 62 1 1527
spec 61 5 16198
refl 14035
law 16200
subst 16197 14035 16195 16199 16201
= 16008 42
refl 16006
law 16204
subst 16203 59 64 1527 16205
subst 16194 16195 14035 16202 16206
subst 16193 16006 14035 16207 16014
intro 16208
gen 16209
mp 16181 16192 16210
gen 16211
mp 67 16178 16212
intro 16213
* 6 193
+ 15965 193
= 16215 16216
imp 61 16217
all 16218
+ 15971 0
= 14159 16220
ind 61
= 14163 1
+ 15977 0
= 1 16224
add0 15971
law 16226
refl 16220
law 16228
subst 16225 16220 15971 16227 16229
subst 3091 15971 16220 16230 15984
subst 16223 0 16220 16231 14167
mp 16221 16222 16232
* 168 6
= 16234 1
+ 12727 168
= 16236 1
+ 60 6
+ 69 5
+ 16239 168
= 16240 1
+ 60 5
s 16242
+ 16239 17
s 16244
= 16245 1
+ 16006 1
s 16247
+ 16008 5
s 16249
= 16250 1
+ 16006 193
+ 16008 6
= 16253 15180
refl 16252
law 16255
subst 16254 16006 15965 16017 16256
= 1 16253
addS 16006 1
law 16259
subst 16258 16252 16248 16260 16256
subst 16251 16252 16216 16257 16261
= 16245 193
+ 16239 1
+ 16022 5
= 16264 16265
+ 502 1
+ 2572 5
= 16267 16268
all 16269
spec 29 59 1527
spec 16270 1 16271
spec 16266 5 16272
refl 16243
law 16274
subst 16263 16242 16247 16273 16275
subst 16246 16248 16216 16262 16276
addS 60 5
law 16278
subst 16241 16243 16216 16277 16279
= 16236 15184
subst 16281 58 60 1527 14287
subst 16237 16238 16216 16280 16282
mulS 6 1
law 16284
subst 16235 14285 16216 16283 16285
intro 16286
gen 16287
mp 16219 16233 16288
gen 16289
mp 63 16214 16290
intro 16291
* 51 193
= 16293 193
imp 56 16294
all 16295
* 51 0
= 16297 0
ind 56
mul0 51
law 16300
mp 16298 16299 16301
* 51 6
= 16303 1
+ 55 51
+ 218 51
= 16306 1
+ 55 0
s 16308
+ 218 0
s 16310
= 16311 1
s 55
= 219 193
refl 16313
law 16315
subst 16314 55 1 1527 16316
= 16311 193
add0 55
law 16319
refl 16309
law 16321
subst 16318 16308 55 16320 16322
subst 16312 16313 193 16317 16323
addS 55 0
law 16325
subst 16307 16309 193 16324 16326
mulS 51 1
law 16328
subst 16304 16305 193 16327 16329
intro 16330
gen 16331
mp 16296 16302 16332
mp 57 16292 16333
intro 16334
+ 15971 1
+ 15977 5
= 16337 1
= 16337 13
refl 16336
law 16340
subst 16339 15971 0 15981 16341
subst 16338 2 1 15951 16342
mulS 1 0
law 16344
subst 2588 16336 1 16343 16345
gen 16346
mp 54 16335 16347
intro 16348
* 0 193
= 16350 0
imp 49 16351
all 16352
* 0 0
= 16354 0
ind 49
mul0 0
law 16357
mp 16355 16356 16358
* 0 6
= 16360 1
+ 48 0
+ 16185 0
= 16363 1
add0 48
law 16365
subst 16364 48 0 1527 16366
mulS 0 1
law 16368
subst 16361 16362 0 16367 16369
intro 16370
gen 16371
mp 16353 16359 16372
mp 50 16349 16373
intro 16374
= 113 25
imp 16376 5346
= 128 8
= 127 5
imp 16378 16379
all 16380
spec 40 17 1527
spec 16381 5 16382
spec 16377 1 16383
= 135 1
= 15240 1
spec 14 5 12500
subst 16386 13 8 16387 1527
subst 16385 42 8 16388 15276
mp 36 16384 16389
intro 16390
gen 16391
gen 16392
gen 16393
mp 47 16375 16394
intro 16395
+ 17 193
= 16397 15178
imp 16398 37
imp 38 16399
all 16400
= 12474 12504
imp 16402 104
ind 38
subst 15931 12504 1 12508 1527
subst 1708 12474 1 16405 15197
intro 16406
mp 16403 16404 16407
= 15235 9
inj 25 8
law 16410
+ 112 6
= 16412 1
subst 16413 15178 9 16167 1527
= 1 16412
addS 17 1
law 16416
refl 16397
law 16418
subst 16415 16397 15235 16417 16419
subst 15238 16397 9 16414 16420
mp 16409 16411 16421
mp 36 1527 16422
intro 16423
intro 16424
gen 16425
mp 16401 16408 16426
gen 16427
gen 16428
mp 41 16396 16429
intro 16430
+ 112 18
= 16432 1
+ 16045 5
= 16434 1
+ 9906 1
+ 17 112
+ 16437 1
= 16438 10627
spec 9855 17 9856
spec 16439 1 16440
= 16434 13
spec 4887 5 4888
refl 19
law 16444
subst 16442 18 9906 16443 16445
subst 16435 16436 31 16441 16446
= 1 16434
+ 16045 1
= 16449 10626
spec 4939 5 4940
spec 16450 1 16451
subst 16448 19 20 16452 16445
subst 16433 19 31 16447 16453
gen 16454
gen 16455
gen 16456
mp 35 16431 16457
intro 16458
+ 17 13
+ 135 17
= 1 16461
spec 4939 1 4940
spec 9854 5 16463
refl 26
law 16465
subst 16462 26 16460 16464 16466
= 16432 113
refl 20
law 16469
subst 16468 8 13 10148 16470
subst 16433 16460 26 16467 16471
subst 16435 20 26 16472 16452
gen 16473
gen 16474
gen 16475
mp 30 16459 16476
intro 16477
+ 18 193
+ 17 15178
= 16479 16480
imp 21 16481
all 16482
+ 8 0
+ 5 12504
= 16484 16485
ind 21
+ 18 0
= 16488 1
= 18 25
= 1 12474
refl 12504
law 16492
subst 16491 12504 1 12508 16493
refl 8
law 16495
subst 16490 1 12504 16494 16496
add0 8
law 16498
subst 16489 8 16485 16497 16499
mp 16486 16487 16500
+ 16045 6
= 16502 1
s 19
s 16434
= 16505 1
s 20
s 16432
= 16508 1
+ 17 9
+ 112 16119
= 16511 113
= 1 15192
subst 16513 15178 9 16167 15208
refl 16510
law 16515
subst 16512 9 15178 16514 16516
= 1 16511
addS 17 8
law 16519
subst 16518 16510 16507 16520 16516
subst 16509 16510 16480 16517 16521
= 16505 193
refl 16504
law 16524
subst 16523 19 20 1527 16525
subst 16506 16507 16480 16522 16526
addS 18 1
law 16528
subst 16503 16504 16480 16527 16529
intro 16530
gen 16531
mp 16483 16501 16532
gen 16533
gen 16534
mp 24 16478 16535
intro 16536
= 15178 12446
imp 14 16538
all 16539
= 12504 2
ind 14
+ 0 5
= 1 16543
refl 2
law 16545
subst 16544 2 1 15951 16546
subst 15929 1 2 16547 12508
mp 16541 16542 16548
= 16119 1
s 13
= 1 12449
spec 11 1 1527
spec 10 5 16553
subst 16552 12446 16551 16554 12520
= 16119 193
refl 9
law 16557
subst 16556 8 13 1527 16558
subst 16550 16551 12446 16555 16559
subst 15193 9 12446 16560 16167
intro 16561
gen 16562
mp 16540 16549 16563
gen 16564
mp 16 16537 16565
intro 16566
+ 6 193
s 15178
= 16568 16569
imp 10 16570
all 16571
+ 193 0
= 16573 12505
ind 10
+ 6 0
= 16576 1
subst 15132 1 12504 16494 15154
add0 193
law 16579
subst 16577 193 12505 16578 16580
mp 16574 16575 16581
+ 168 6
= 16583 1
s 7
s 12452
= 16586 1
s 9
s 16119
= 16589 193
refl 16588
law 16591
subst 16590 9 15178 16514 16592
= 16586 193
refl 16585
law 16595
subst 16594 7 9 1527 16596
subst 16587 16588 16569 16593 16597
addS 6 1
law 16599
subst 16584 16585 16569 16598 16600
intro 16601
gen 16602
mp 16572 16582 16603
gen 16604
mp 12 16567 16605
intro 16606
+ 0 193
= 16608 193
imp 3 16609
all 16610
+ 0 0
= 16612 0
ind 3
add0 0
law 16615
mp 16613 16614 16616
+ 0 6
= 16618 1
s 2
s 16543
= 16621 193
refl 16620
law 16623
subst 16622 2 1 1527 16624
addS 0 1
law 16626
subst 16619 16620 193 16625 16627
intro 16628
gen 16629
mp 16611 16617 16630
mp 4 16607 16631"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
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
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 3 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False))) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n1 + (Nat.succ 0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False))) → (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n3 = n1)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 + n4) = n2)))) → ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n1 + (Nat.succ 0)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))) → (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n2)) ∧ (∃ n5 : Nat, (((Nat.succ n2) + n5) = (n4 * n0)))))))))) → (n3 = n1)))))))) :=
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
