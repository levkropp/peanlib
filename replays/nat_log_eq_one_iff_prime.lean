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
  peanis_table% "v n3
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
= 1 3
imp 9 10
v n1
= 12 3
imp 13 10
s 4
+ 15 1
= 16 0
imp 17 6
all 18
imp 19 6
+ 4 1
v n2
= 21 22
imp 23 6
all 24
imp 25 6
* 4 12
s 27
= 16 28
imp 29 6
all 30
imp 31 6
* 1 28
+ 33 4
= 22 34
imp 35 6
all 36
imp 37 6
imp 38 6
imp 32 39
imp 40 6
s 22
+ 42 1
v n6
= 43 44
imp 45 6
all 46
imp 47 6
s 12
+ 49 1
* 42 0
s 51
= 50 52
imp 53 6
all 54
imp 55 6
v n4
* 1 52
+ 58 12
= 57 59
imp 60 6
all 61
imp 62 6
imp 63 6
imp 56 64
imp 65 6
v n8
* 12 67
s 68
+ 69 1
s 42
* 71 0
s 72
= 70 73
imp 74 6
all 75
imp 76 6
* 1 73
+ 78 68
= 57 79
imp 80 6
all 81
imp 82 6
imp 83 6
imp 77 84
imp 85 6
imp 66 86
imp 48 87
all 88
all 89
s 0
+ 91 1
s 57
* 93 12
s 94
= 92 95
imp 96 6
all 97
imp 98 6
* 1 95
+ 100 0
= 22 101
imp 102 6
all 103
imp 104 6
imp 105 6
imp 99 106
imp 107 6
imp 108 6
imp 90 109
imp 110 6
imp 111 6
imp 41 112
imp 113 6
imp 114 6
all 115
imp 116 6
imp 117 6
all 118
imp 119 6
+ 12 1
= 121 0
imp 122 6
all 123
imp 124 6
* 12 57
= 92 126
imp 127 6
all 128
imp 129 6
imp 130 6
imp 125 131
imp 132 6
imp 133 6
imp 120 134
imp 135 6
imp 136 6
all 137
imp 138 6
imp 26 139
imp 20 140
imp 141 6
imp 14 142
imp 143 6
imp 144 6
imp 11 145
imp 146 6
= 1 4
imp 147 148
all 149
+ 22 1
= 151 12
imp 152 6
all 153
imp 154 6
* 22 22
= 50 156
imp 157 6
all 158
imp 159 6
imp 160 6
imp 155 161
imp 162 6
imp 150 163
imp 163 150
imp 165 6
imp 164 166
imp 167 6
all 168
all 169"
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
= 169 51
imp 1627 89
all 1628
imp 1629 89
imp 1630 272
all 1631
all 1632
* 216 5
s 1634
= 330 1635
imp 1636 89
all 1637
imp 1638 89
* 1 1635
+ 1640 112
= 17 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1639 1646
imp 1647 89
imp 1648 89
imp 1633 1649
imp 1650 89
imp 1651 89
imp 232 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
all 1660
= 330 17
imp 1662 89
all 1663
imp 1664 89
= 563 5
imp 1666 89
all 1667
imp 1668 89
imp 1394 1669
imp 1665 1670
imp 1578 1671
imp 945 1672
imp 1500 1673
all 1674
all 1675
all 1676
all 1677
all 1678
imp 562 956
imp 1394 1680
imp 1578 1681
imp 1500 1682
all 1683
all 1684
all 1685
all 1686
all 1687
imp 1500 1672
all 1689
all 1690
all 1691
all 1692
all 1693
= 169 216
imp 1695 89
all 1696
imp 1697 89
imp 1698 272
all 1699
all 1700
* 112 112
s 1702
+ 1703 1
s 216
* 1705 5
s 1706
= 1704 1707
imp 1708 89
all 1709
imp 1710 89
* 1 1707
+ 1712 1702
= 17 1713
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
imp 1711 1718
imp 1719 89
imp 1720 89
imp 1701 1721
imp 1722 89
imp 1723 89
imp 232 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
all 1732
imp 503 191
imp 505 191
imp 1394 571
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 499 1740
imp 495 1741
imp 1742 89
imp 1735 1743
imp 1744 89
imp 1745 89
imp 1734 1746
imp 1747 89
imp 1748 104
imp 584 1749
all 1750
all 1751
all 1752
all 1753
imp 359 383
imp 204 1755
all 1756
all 1757
all 1758
all 587
all 1760
all 1761
all 1762
* 17 17
= 7 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 108 1769
imp 1770 89
imp 473 721
all 1772
imp 1771 1773
imp 1773 1771
hyp
= 330 253
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 451 1781
imp 1782 89
imp 1783 89
imp 1394 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 387 1789
imp 495 1790
imp 1791 89
imp 394 1792
imp 1793 89
imp 1794 89
imp 1734 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
spec 1336 5 1776
spec 1800 1 1801
= 169 1702
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 117 1807
imp 1808 89
= 51 0
imp 391 1810
imp 393 1810
imp 1630 416
all 1813
all 1814
imp 1815 1649
imp 1816 89
imp 1817 89
imp 232 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 460
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 387 1831
imp 383 1832
imp 1833 89
imp 1812 1834
imp 1835 89
imp 1836 89
imp 1811 1837
imp 1838 89
imp 1630 325
all 1840
all 1841
= 1557 1635
imp 1843 89
all 1844
imp 1845 89
+ 1640 252
= 17 1847
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 1846 1852
imp 1853 89
imp 1854 89
imp 1842 1855
imp 1856 89
imp 1857 89
imp 232 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
= 304 51
imp 1867 89
all 1868
imp 1869 89
imp 503 1810
imp 505 1810
imp 1630 527
all 1873
all 1874
imp 1875 1649
imp 1876 89
imp 1877 89
imp 232 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
imp 1886 571
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 499 1891
imp 495 1892
imp 1893 89
imp 1872 1894
imp 1895 89
imp 1896 89
imp 1871 1897
imp 1898 89
imp 1826 451
imp 1870 1900
imp 1899 1901
imp 499 1902
imp 1505 1810
imp 1507 1810
imp 1630 1525
all 1906
all 1907
imp 1908 1649
imp 1909 89
imp 1910 89
imp 232 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1919 1565
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 945 1924
imp 1500 1925
imp 1926 89
imp 1905 1927
imp 1928 89
imp 1929 89
imp 1904 1930
imp 1931 89
imp 296 1579
imp 1932 1933
imp 945 1934
all 1935
+ 395 1
= 1937 51
imp 1938 89
all 1939
imp 1940 89
imp 1941 505
= 127 0
imp 1943 505
= 217 395
imp 1945 89
all 1946
imp 1947 89
v n11
* 5 1949
s 1950
+ 1951 1
= 1952 258
imp 1953 89
all 1954
imp 1955 89
+ 263 1950
= 127 1957
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
imp 1956 1962
imp 1963 89
imp 251 1964
imp 1445 1965
all 1966
all 1967
imp 1968 1541
imp 1969 89
imp 1970 89
imp 232 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
= 8 395
imp 1980 89
all 1981
imp 1982 89
+ 748 1
= 1984 310
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
imp 1983 1989
imp 1990 89
imp 1991 89
imp 1979 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 1487 1997
imp 1948 1998
imp 1999 89
imp 1944 2000
imp 2001 89
imp 2002 89
imp 1942 2003
imp 2004 89
imp 399 1525
all 2006
all 2007
imp 2008 436
imp 2009 89
imp 2010 89
imp 232 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 1556
imp 956 2020
imp 2005 2021
imp 1487 2022
all 2023
all 2024
+ 309 1
= 2026 51
imp 2027 89
all 2028
imp 2029 89
imp 2030 505
= 217 309
imp 2032 89
all 2033
imp 2034 89
v n12
* 5 2036
s 2037
+ 2038 1
= 2039 258
imp 2040 89
all 2041
imp 2042 89
+ 263 2037
= 127 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2043 2049
imp 2050 89
imp 251 2051
imp 1445 2052
all 2053
all 2054
imp 2055 1541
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
= 1557 401
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
imp 1556 2071
imp 2072 89
imp 2073 89
imp 2066 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 945 2079
imp 2035 2080
imp 2081 89
imp 1508 2082
imp 2083 89
imp 2084 89
imp 2031 2085
imp 2086 89
imp 399 1965
all 2088
all 2089
imp 2090 436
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
imp 2101 562
imp 956 2102
imp 2087 2103
imp 945 2104
all 2105
all 2106
all 2107
spec 1599 17 1776
spec 2108 5 2109
spec 2025 51 2110
spec 1936 51 2111
spec 1903 17 2112
= 0 5
imp 2114 89
= 2 17
imp 2116 89
all 2117
imp 2118 89
= 0 1
imp 2120 89
imp 2121 308
imp 97 2122
spec 210 0 1776
spec 2123 5 2124
spec 97 5 1776
mp 2119 2125 2126
nz 0
law 2128
imp 297 1810
= 304 452
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 1306 2135
imp 2136 89
imp 2137 89
imp 1826 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 1302 2143
imp 383 2144
imp 2145 89
imp 2130 2146
imp 2147 89
imp 2148 89
imp 1811 2149
imp 2150 89
= 304 253
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
imp 1306 2156
imp 2157 89
imp 2158 89
imp 1394 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 1302 2164
imp 495 2165
imp 2166 89
imp 1602 2167
imp 2168 89
imp 2169 89
imp 1734 2170
imp 2171 89
imp 2172 191
spec 1625 17 1776
spec 2173 51 2174
imp 191 1810
= 169 253
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 204 2181
imp 2182 89
imp 2183 89
imp 1886 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 308 2189
imp 495 2190
imp 2191 89
imp 2176 2192
imp 2193 89
imp 2194 89
imp 1871 2195
imp 2196 89
subst 2197 5 0 1776 1776
mp 2151 2175 2198
mp 1810 2129 2199
intro 2200
refl 0
law 2202
subst 191 0 5 1776 2203
mp 393 2201 2204
intro 2205
mp 2115 2127 2206
mp 387 2113 2207
mp 1839 2208 1776
spec 92 51 1776
mp 1870 2209 2210
spec 1660 17 1776
mp 1866 2211 2212
mp 117 1776 2213
imp 1698 325
all 2215
all 2216
* 252 252
s 2218
+ 2219 1
= 2220 1707
imp 2221 89
all 2222
imp 2223 89
+ 1712 2218
= 17 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2224 2230
imp 2231 89
imp 2232 89
imp 2217 2233
imp 2234 89
imp 2235 89
imp 232 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
= 217 216
imp 2245 89
all 2246
imp 2247 89
imp 1698 416
all 2249
all 2250
= 330 1707
imp 2252 89
all 2253
imp 2254 89
+ 1712 112
= 17 2256
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
imp 2255 2261
imp 2262 89
imp 2263 89
imp 2251 2264
imp 2265 89
imp 2266 89
imp 232 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
= 330 5
imp 2276 89
all 2277
imp 2278 89
imp 2275 2279
imp 2248 2280
imp 1899 2281
imp 495 2282
imp 303 1670
imp 1932 2284
imp 1500 2285
all 2286
= 1557 5
imp 2288 89
all 2289
imp 2290 89
imp 2019 2291
imp 1665 2292
imp 2005 2293
imp 1948 2294
all 2295
all 2296
imp 2101 1669
imp 1665 2298
imp 2087 2299
imp 2035 2300
all 2301
all 2302
all 2303
spec 1693 17 1776
spec 2304 5 2305
spec 2297 51 2306
spec 2287 216 2307
spec 2283 1764 2308
imp 391 89
imp 1117 89
= 7 127
imp 2312 89
all 2313
imp 2314 89
imp 2311 2315
spec 486 17 1776
spec 2316 51 2317
imp 1748 191
imp 503 2319
imp 1505 191
= 330 691
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
imp 451 2326
imp 2327 89
imp 2328 89
imp 2019 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 387 2334
imp 1500 2335
imp 2336 89
imp 394 2337
imp 2338 89
imp 2339 89
imp 2321 2340
imp 2341 89
imp 2342 191
imp 1505 2343
all 2344
spec 1594 17 1776
spec 2345 5 2346
spec 2320 51 2347
mp 391 2348 1776
mp 1839 2349 1776
mp 1810 2129 2350
intro 2351
mp 2310 2318 2352
mp 383 2309 2353
mp 1839 2354 1776
spec 92 216 1776
mp 2248 2355 2356
spec 1732 17 1776
mp 2244 2357 2358
mp 1806 2214 2359
intro 2360
intro 2361
imp 1748 721
spec 2363 1 1776
mp 473 2364 1776
subst 1748 1 51 2365 1776
mp 1839 2362 2366
mp 1809 1776 2367
intro 2368
gen 2369
mp 1334 1802 2370
intro 2371
dne 2372
intro 2373
mp 1775 1776 2374
imp 1505 393
imp 1507 393
imp 510 1525
all 2378
all 2379
imp 2380 547
imp 2381 89
imp 2382 89
imp 232 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 1565
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 945 2396
imp 1500 2397
imp 2398 89
imp 2377 2399
imp 2400 89
imp 2401 89
imp 2376 2402
imp 2403 89
imp 1507 191
imp 2019 1565
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 945 2410
imp 1500 2411
imp 2412 89
imp 2405 2413
imp 2414 89
imp 2415 89
imp 2321 2416
imp 2417 89
imp 2418 104
imp 2404 2419
all 2420
imp 1941 393
imp 510 1965
all 2423
all 2424
imp 2425 547
imp 2426 89
imp 2427 89
imp 232 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
= 563 310
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 562 2441
imp 2442 89
imp 2443 89
imp 2436 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 499 2449
imp 1948 2450
imp 2451 89
imp 506 2452
imp 2453 89
imp 2454 89
imp 2422 2455
imp 2456 89
imp 1941 191
imp 2101 2444
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 499 2463
imp 1948 2464
imp 2465 89
imp 1735 2466
imp 2467 89
imp 2468 89
imp 2458 2469
imp 2470 89
imp 2471 104
imp 2457 2472
all 2473
all 2474
spec 1753 17 1776
spec 2475 5 2476
spec 2421 1 2477
spec 1750 51 2478
mp 473 2479 1776
imp 456 1899
imp 451 2481
imp 1826 2482
imp 567 2404
imp 562 2484
imp 1394 2485
all 2486
imp 2325 2457
imp 451 2488
imp 2019 2489
all 2490
all 2491
spec 1762 17 1776
spec 2492 5 2493
spec 2487 51 2494
spec 2483 17 2495
mp 1866 2496 2212
mp 117 1776 1776
intro 2498
intro 2499
mp 1808 1776 2500
intro 2501
dne 2502
mp 117 2497 2503
mp 1806 1776 1776
intro 2505
intro 2506
mp 1808 1776 2507
intro 2508
dne 2509
mp 1806 2504 2510
mp 1839 2480 2511
intro 2512
gen 2513
intro 2514
mp 1774 2375 2515
intro 2516
gen 2517
gen 2518
intro 2519
imp 567 1578
imp 562 2521
imp 558 2522
imp 945 2523
imp 1500 2524
imp 1943 393
imp 2436 1992
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 1487 2531
imp 1948 2532
imp 2533 89
imp 2526 2534
imp 2535 89
imp 2536 89
imp 2422 2537
imp 2538 89
imp 1561 2539
imp 1556 2540
imp 2019 2541
imp 1487 2542
imp 1948 2543
all 2544
= 330 310
imp 2546 89
all 2547
imp 2548 89
imp 2030 393
imp 510 2052
all 2551
all 2552
imp 2553 547
imp 2554 89
imp 2555 89
imp 232 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
= 563 401
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
imp 562 2569
imp 2570 89
imp 2571 89
imp 2564 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 499 2577
imp 2035 2578
imp 2579 89
imp 506 2580
imp 2581 89
imp 2582 89
imp 2550 2583
imp 2584 89
imp 2549 2585
imp 451 2586
imp 2101 2587
imp 499 2588
imp 2035 2589
all 2590
all 2591
spec 592 112 1776
spec 2592 17 2593
spec 2545 5 2594
spec 2525 1 2595
mp 495 2596 1776
imp 108 308
imp 387 2598
all 2599
spec 125 51 1776
spec 2600 1 2601
spec 2599 17 2602
imp 558 308
imp 2019 308
all 2605
spec 835 112 1776
= 304 216
imp 2608 89
all 2609
imp 2610 89
imp 1253 308
imp 2611 2612
spec 2600 216 2601
spec 2613 112 2614
spec 102 51 1776
mp 2611 2615 2616
mp 495 2617 1776
mp 945 2607 2618
spec 2606 5 2619
spec 2604 1 2620
mp 447 2621 1776
mp 308 2603 2622
mp 451 2623 1776
mp 499 2597 2624
mp 447 2625 1776
mp 451 2626 1776
mp 456 2627 1776
intro 2628
imp 567 1500
imp 562 2630
= 169 691
imp 2632 89
all 2633
imp 2634 89
imp 2635 1948
imp 204 2636
all 2637
spec 1758 112 1776
spec 2638 17 2639
spec 2631 1 2640
mp 451 2641 1776
mp 456 2642 1776
mp 495 2629 2643
intro 2644
intro 2645
intro 2646
gen 2647
gen 2648
gen 2649
gen 2650
mp 1763 2520 2651
intro 2652
= 169 17
imp 2654 89
all 2655
imp 2656 89
spec 181 5 1776
+ 355 1
= 2659 17
imp 2660 89
all 2661
imp 2662 89
* 17 127
= 330 2664
imp 2665 89
all 2666
imp 2667 89
+ 2664 1
= 2669 5
imp 2670 89
all 2671
imp 2672 89
imp 2673 2279
imp 2668 2674
= 563 17
imp 2676 89
all 2677
imp 2678 89
imp 108 1669
imp 2679 2680
all 2681
* 1 17
spec 125 6 1776
spec 2682 2683 2684
spec 2675 5 2685
mp 359 2686 1776
= 2659 5
imp 2688 89
all 2689
imp 2690 89
= 2669 17
imp 2692 89
all 2693
imp 2694 89
imp 108 2673
imp 2695 2696
+ 1219 1
= 2698 17
imp 2699 89
all 2700
imp 2701 89
= 2698 5
imp 2703 89
all 2704
imp 2705 89
imp 108 2706
imp 2702 2707
all 2708
spec 125 2683 1776
spec 2709 1 2710
spec 2697 5 2711
= 2659 355
imp 2713 89
all 2714
imp 2715 89
= 2669 2664
imp 2717 89
all 2718
imp 2719 89
imp 2673 2673
imp 2720 2721
spec 2709 2683 2710
spec 2722 1 2723
= 2683 2683
= 355 1
imp 2726 2673
spec 110 2683 1776
spec 2727 2683 2728
refl 2683
law 2730
mp 2725 2729 2731
mp 2716 2724 2732
* 5 51
+ 2734 1
= 2735 5
imp 2736 89
all 2737
imp 2738 89
= 2659 2734
imp 2740 89
all 2741
imp 2742 89
* 17 51
= 2669 2744
imp 2745 89
all 2746
imp 2747 89
+ 2744 1
= 2749 5
imp 2750 89
all 2751
imp 2752 89
imp 2753 2673
imp 2748 2754
spec 2709 52 2710
spec 2755 1 2756
= 25 17
imp 2758 89
all 2759
imp 2760 89
= 2669 69
imp 2762 89
all 2763
imp 2764 89
imp 1117 2765
imp 2761 2766
= 113 112
imp 2768 89
all 2769
imp 2770 89
+ 934 1
= 2772 148
imp 2773 89
all 2774
imp 2775 89
imp 108 2776
imp 2771 2777
all 2778
spec 157 1 1776
spec 156 1 2780
spec 2779 17 2781
spec 2767 51 2782
spec 92 1 1776
mp 92 2783 2784
mp 391 2785 1776
mp 2743 2757 2786
= 2734 1
imp 2788 2753
spec 110 52 1776
spec 2789 1 2790
spec 53 1 1776
mp 53 2791 2792
mp 2739 2787 2793
mp 2691 2733 2794
mp 2691 2712 2795
mp 204 2796 1776
mp 2663 2687 2797
mp 2657 2658 2798
intro 2799
mp 2310 2318 2800
intro 2801
intro 2802
gen 2803
gen 2804
gen 2805
mp 1759 2653 2806
intro 2807
imp 503 89
imp 505 89
= 17 1
imp 451 2811
imp 121 2812
spec 214 5 1776
spec 2813 1 2814
imp 292 89
spec 490 1 1776
spec 489 5 2817
imp 2418 2410
imp 945 2819
imp 1500 2820
imp 2549 89
imp 451 2822
imp 2823 89
imp 2824 89
imp 2101 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 387 2830
imp 1948 2831
imp 2832 89
imp 394 2833
imp 2834 89
imp 2835 89
imp 2458 2836
imp 2837 89
imp 2838 2830
imp 387 2839
imp 1948 2840
all 2841
spec 478 112 1776
spec 2842 17 2843
spec 2821 5 2844
mp 495 2845 1776
mp 499 2846 1776
mp 584 2847 1776
= 563 127
imp 2849 89
all 2850
imp 2851 89
spec 181 112 1776
= 1557 17
imp 2854 89
all 2855
imp 2856 89
imp 108 2291
imp 2857 2858
= 1984 17
imp 2860 89
all 2861
imp 2862 89
= 1984 5
imp 2864 89
all 2865
imp 2866 89
imp 108 2867
imp 2863 2868
all 2869
spec 125 329 1776
spec 2870 1 2871
spec 2859 112 2872
= 330 127
imp 2874 89
all 2875
imp 2876 89
imp 1552 2291
imp 2877 2878
imp 2005 2879
imp 1487 2880
imp 1948 2881
= 304 395
imp 2883 89
all 2884
imp 2885 89
imp 2030 1507
= 252 0
imp 2888 1507
= 169 511
imp 2890 89
all 2891
imp 2892 89
imp 2893 2052
all 2894
all 2895
s 309
* 2897 5
s 2898
= 330 2899
imp 2900 89
all 2901
imp 2902 89
* 1 2899
+ 2904 112
= 17 2905
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
imp 2903 2910
imp 2911 89
imp 2912 89
imp 2896 2913
imp 2914 89
imp 2915 89
imp 232 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
= 8 309
imp 2925 89
all 2926
imp 2927 89
+ 2897 1
= 2929 401
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2928 2934
imp 2935 89
imp 2936 89
imp 2924 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2886 2942
imp 2035 2943
imp 2944 89
imp 2889 2945
imp 2946 89
imp 2947 89
imp 2887 2948
imp 2949 89
imp 2101 2867
imp 2679 2951
imp 2950 2952
imp 2886 2953
imp 2035 2954
all 2955
= 217 400
imp 2957 89
all 2958
imp 2959 89
= 304 309
imp 2961 89
all 2962
imp 2963 89
+ 400 1
= 2965 51
imp 2966 89
all 2967
imp 2968 89
imp 2969 505
= 395 0
imp 2971 505
v n13
* 5 2973
s 2974
+ 2975 1
= 2976 258
imp 2977 89
all 2978
imp 2979 89
+ 263 2974
= 127 2981
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 2980 2986
imp 2987 89
imp 251 2988
imp 1445 2989
all 2990
all 2991
imp 2992 1541
imp 2993 89
imp 2994 89
imp 232 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
= 8 400
imp 3004 89
all 3005
imp 3006 89
s 400
+ 3008 1
= 3009 512
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
imp 3007 3014
imp 3015 89
imp 3016 89
imp 3003 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 2964 3022
imp 2960 3023
imp 3024 89
imp 2972 3025
imp 3026 89
imp 3027 89
imp 2970 3028
imp 3029 89
imp 399 2052
all 3031
all 3032
imp 3033 436
imp 3034 89
imp 3035 89
imp 232 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
= 2929 5
imp 3045 89
all 3046
imp 3047 89
imp 3044 3048
imp 1665 3049
imp 3030 3050
imp 2964 3051
imp 2960 3052
all 3053
all 3054
= 217 511
imp 3056 89
all 3057
imp 3058 89
+ 511 1
= 3060 51
imp 3061 89
all 3062
imp 3063 89
imp 3064 505
v n14
* 5 3066
s 3067
+ 3068 1
= 3069 258
imp 3070 89
all 3071
imp 3072 89
+ 263 3067
= 127 3074
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
imp 3073 3079
imp 3080 89
imp 251 3081
imp 1445 3082
all 3083
all 3084
imp 3085 1541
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
= 1557 1510
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 1556 3101
imp 3102 89
imp 3103 89
imp 3096 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 945 3109
imp 3059 3110
imp 3111 89
imp 1508 3112
imp 3113 89
imp 3114 89
imp 3065 3115
imp 3116 89
imp 399 2989
all 3118
all 3119
imp 3120 436
imp 3121 89
imp 3122 89
imp 232 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 1669
imp 1665 3132
imp 3117 3133
imp 945 3134
imp 3059 3135
all 3136
all 3137
all 3138
spec 1678 127 1776
spec 3139 112 3140
spec 3055 5 3141
spec 2956 17 3142
spec 2882 1 3143
mp 1500 3144 1776
mp 945 3145 1776
mp 2404 3146 1776
mp 1201 3147 1776
mp 558 3148 1776
mp 1669 2873 3149
mp 562 3150 1776
mp 2852 2853 3151
intro 3152
mp 567 1776 1776
intro 3154
intro 3155
mp 569 1776 3156
intro 3157
dne 3158
mp 567 3153 3159
intro 3160
mp 562 1776 1776
intro 3162
intro 3163
mp 569 1776 3164
intro 3165
dne 3166
mp 562 3161 3167
intro 3168
mp 570 1776 1776
intro 3170
intro 3171
mp 572 1776 3172
intro 3173
dne 3174
mp 570 3169 3175
intro 3176
mp 558 1776 1776
intro 3178
intro 3179
mp 572 1776 3180
intro 3181
dne 3182
mp 558 3177 3183
intro 3184
mp 573 3185 1776
mp 89 1776 3186
intro 3187
gen 3188
mp 575 2848 3189
intro 3190
dne 3191
intro 3192
mp 2816 2818 3193
mp 108 2815 3194
imp 2279 89
imp 3196 451
spec 490 5 1776
spec 3197 1 3198
spec 2821 1 2844
mp 495 3200 1776
mp 499 3201 1776
mp 1748 3202 1776
imp 1941 1507
imp 1943 1507
imp 2893 1965
all 3206
all 3207
imp 3208 2913
imp 3209 89
imp 3210 89
imp 232 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3219 1992
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 1487 3224
imp 1948 3225
imp 3226 89
imp 3205 3227
imp 3228 89
imp 3229 89
imp 3204 3230
imp 3231 89
imp 2391 2291
imp 840 3233
imp 3232 3234
imp 1487 3235
imp 1948 3236
imp 2030 1943
imp 2888 1943
= 169 1509
imp 3240 89
all 3241
imp 3242 89
imp 3243 2052
all 3244
all 3245
* 3008 5
s 3247
= 330 3248
imp 3249 89
all 3250
imp 3251 89
* 1 3248
+ 3253 112
= 17 3254
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
imp 3252 3259
imp 3260 89
imp 3261 89
imp 3246 3262
imp 3263 89
imp 3264 89
imp 232 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3273 2937
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 2886 3278
imp 2035 3279
imp 3280 89
imp 3239 3281
imp 3282 89
imp 3283 89
imp 3238 3284
imp 3285 89
imp 2857 2951
imp 3286 3287
imp 2886 3288
imp 2035 3289
all 3290
spec 3055 17 3141
spec 3291 5 3292
spec 3237 1 3293
mp 1500 3294 1776
mp 945 3295 1776
mp 1578 3296 1776
mp 1665 3297 1776
mp 1394 3298 1776
mp 1669 2873 3299
mp 562 3300 1776
mp 2852 2853 3301
intro 3302
mp 567 3303 3159
intro 3304
mp 562 3305 3167
intro 3306
mp 1736 1776 3172
intro 3308
dne 3309
mp 570 3307 3310
intro 3311
mp 1394 1776 1776
intro 3313
intro 3314
mp 1736 1776 3315
intro 3316
dne 3317
mp 1394 3312 3318
intro 3319
mp 1737 3320 1776
mp 89 1776 3321
intro 3322
gen 3323
mp 1739 3203 3324
intro 3325
dne 3326
intro 3327
mp 488 3199 3328
mp 204 3195 3329
intro 3330
= 0 17
imp 3332 89
= 2 112
imp 3334 89
all 3335
imp 3336 89
spec 2123 17 2124
spec 97 17 1776
mp 3337 3338 3339
subst 191 0 17 1776 2203
mp 505 1776 3341
intro 3342
mp 3333 3340 3343
mp 499 3331 3344
intro 3345
= 1501 5
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
= 7 252
imp 3352 89
all 3353
imp 3354 89
imp 3351 3355
spec 486 112 1776
spec 3356 51 3357
mp 2809 3358 1776
mp 495 3346 3359
mp 104 1776 3360
intro 3361
= 1 5
= 304 691
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
imp 1306 3368
imp 3369 89
imp 3370 89
imp 2019 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 1302 3376
imp 1500 3377
imp 3378 89
imp 1602 3379
imp 3380 89
imp 3381 89
imp 2321 3382
imp 3383 89
imp 3384 191
spec 1625 112 1776
spec 3385 1 3386
imp 2635 89
imp 204 3388
imp 3389 89
imp 3390 89
imp 2391 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 308 3396
imp 1500 3397
imp 3398 89
imp 855 3399
imp 3400 89
imp 3401 89
imp 2376 3402
imp 3403 89
subst 3404 17 0 1776 1776
mp 2172 3387 3405
refl 1
law 3407
subst 3363 1 0 3406 3408
imp 297 393
imp 558 2159
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 1302 3415
imp 495 3416
imp 3417 89
imp 3410 3418
imp 3419 89
imp 3420 89
imp 504 3421
imp 3422 89
spec 3385 5 3386
imp 191 505
imp 1552 3391
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 308 3430
imp 1500 3431
imp 3432 89
imp 3425 3433
imp 3434 89
imp 3435 89
imp 1506 3436
imp 3437 89
subst 3438 17 0 1776 1776
mp 3423 3424 3439
subst 2811 0 1 3409 3440
mp 104 1776 3441
intro 3442
mp 2810 3362 3443
intro 3444
dne 3445
mp 104 1776 3446
intro 3447
imp 2418 191
imp 1505 3449
imp 2838 191
imp 1941 3451
all 3452
spec 1594 112 1776
spec 3453 17 3454
spec 3450 1 3455
mp 503 3456 1776
mp 1748 3457 1776
subst 3363 1 0 3458 3408
spec 3450 5 3455
mp 503 3460 1776
mp 584 3461 1776
subst 2811 0 1 3459 3462
mp 104 1776 3463
intro 3464
mp 2809 3448 3465
intro 3466
dne 3467
intro 3468
intro 3469
gen 3470
gen 3471
gen 3472
gen 3473
mp 1754 2808 3474
intro 3475
imp 1630 706
all 3477
all 3478
imp 3479 1649
imp 3480 89
imp 3481 89
imp 232 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 1698 706
all 3491
all 3492
* 112 127
s 3494
+ 3495 1
= 3496 1707
imp 3497 89
all 3498
imp 3499 89
+ 1712 3494
= 17 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 3500 3506
imp 3507 89
imp 3508 89
imp 3493 3509
imp 3510 89
imp 3511 89
imp 232 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3490 3520
spec 1248 1 1776
spec 1247 51 3522
spec 3521 1 3523
spec 1660 1 1776
mp 1660 3524 3525
gen 3526
mp 1733 3476 3527
intro 3528
imp 562 89
spec 486 1 1776
spec 485 112 3531
= 330 112
imp 3533 89
all 3534
imp 3535 89
spec 181 17 1776
imp 121 1669
imp 840 3538
all 2859
spec 125 168 1776
spec 3540 5 3541
spec 3539 17 3542
mp 1665 3543 1776
= 113 127
imp 3545 89
all 3546
imp 3547 89
imp 1556 3548
imp 2391 3549
imp 3232 3550
imp 1948 3551
= 25 252
imp 3553 89
all 3554
imp 3555 89
imp 1983 3556
imp 2101 3557
imp 3286 3558
imp 2035 3559
all 3560
imp 2928 956
imp 3044 3562
imp 3030 3563
imp 2960 3564
all 3565
all 3566
imp 3131 1680
imp 3117 3568
imp 3059 3569
all 3570
all 3571
all 3572
spec 1687 127 1776
spec 3573 112 3574
spec 3567 17 3575
spec 3561 5 3576
spec 3552 1 3577
mp 1500 3578 1776
mp 1578 3579 1776
mp 1394 3580 1776
mp 562 3581 1776
mp 956 3544 3582
mp 3536 3537 3583
intro 3584
mp 3530 3532 3585
intro 3586
intro 3587
intro 3588
intro 3589
gen 3590
gen 3591
gen 3592
gen 3593
gen 3594
mp 1694 3529 3595
intro 3596
imp 1665 89
imp 1669 89
imp 3599 562
spec 490 17 1776
spec 3600 5 3601
spec 2599 112 2602
imp 2391 308
imp 2101 308
all 3605
spec 835 127 1776
spec 2613 127 2614
mp 2611 3608 2616
mp 1500 3609 1776
mp 1487 3607 3610
spec 3606 5 3611
spec 3604 1 3612
mp 1394 3613 1776
mp 308 3603 3614
mp 562 3615 1776
mp 945 3295 3616
mp 1578 3617 1776
mp 1665 3618 1776
mp 1394 3619 1776
mp 1669 2873 3620
mp 562 3621 1776
mp 2852 2853 3622
intro 3623
mp 3598 3602 3624
intro 3625
intro 3626
intro 3627
intro 3628
gen 3629
gen 3630
gen 3631
gen 3632
gen 3633
mp 1688 3597 3634
intro 3635
imp 1943 191
imp 2101 1992
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 1487 3642
imp 1948 3643
imp 3644 89
imp 3637 3645
imp 3646 89
imp 3647 89
imp 2458 3648
imp 3649 89
imp 3650 3642
imp 1487 3651
imp 1948 3652
imp 2030 191
= 330 401
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 451 3659
imp 3660 89
imp 3661 89
imp 3044 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 387 3667
imp 2035 3668
imp 3669 89
imp 394 3670
imp 3671 89
imp 3672 89
imp 3654 3673
imp 3674 89
imp 3675 3667
imp 387 3676
imp 2035 3677
all 3678
spec 478 127 1776
spec 3679 112 3680
spec 3653 17 3681
mp 1500 3682 1776
mp 945 3683 1776
mp 1578 3684 1776
+ 691 1
= 3686 17
imp 3687 89
all 3688
imp 3689 89
* 17 309
= 1984 3691
imp 3692 89
all 3693
imp 3694 89
+ 3691 1
= 3696 5
imp 3697 89
all 3698
imp 3699 89
imp 3700 2867
imp 3695 3701
= 2929 17
imp 3703 89
all 3704
imp 3705 89
imp 108 3048
imp 3706 3707
all 3708
* 1 252
spec 125 420 1776
spec 3709 3710 3711
spec 3702 5 3712
mp 1561 3713 1776
imp 2380 1363
imp 3715 89
imp 3716 89
imp 232 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
= 169 3008
imp 3726 89
all 3727
imp 3728 89
imp 3729 1525
all 3730
all 3731
* 112 400
s 3733
+ 3734 1
s 748
* 3736 5
s 3737
= 3735 3738
imp 3739 89
all 3740
imp 3741 89
* 1 3738
+ 3743 3733
= 17 3744
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
imp 3742 3749
imp 3750 89
imp 3751 89
imp 3732 3752
imp 3753 89
imp 3754 89
imp 232 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
= 1557 127
imp 3764 89
all 3765
imp 3766 89
s 511
= 169 3768
imp 3769 89
all 3770
imp 3771 89
imp 3772 1965
all 3773
all 3774
* 127 511
s 3776
+ 3777 1
s 2897
* 3779 5
s 3780
= 3778 3781
imp 3782 89
all 3783
imp 3784 89
* 1 3781
+ 3786 3776
= 17 3787
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
imp 3785 3792
imp 3793 89
imp 3794 89
imp 3775 3795
imp 3796 89
imp 3797 89
imp 232 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 1979 3700
imp 3806 3807
imp 3767 3808
imp 2964 3809
= 304 400
imp 3811 89
all 3812
imp 3813 89
= 1984 252
imp 3815 89
all 3816
imp 3817 89
s 1509
= 169 3819
imp 3820 89
all 3821
imp 3822 89
imp 3823 2052
all 3824
all 3825
s 3008
* 3827 5
s 3828
= 563 3829
imp 3830 89
all 3831
imp 3832 89
* 1 3829
+ 3834 127
= 17 3835
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
imp 3833 3840
imp 3841 89
imp 3842 89
imp 3826 3843
imp 3844 89
imp 3845 89
imp 232 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 2924 108
imp 3854 3855
imp 3818 3856
imp 3814 3857
all 3858
= 304 511
imp 3860 89
all 3861
imp 3862 89
= 2929 112
imp 3864 89
all 3865
imp 3866 89
s 1949
= 169 3868
imp 3869 89
all 3870
imp 3871 89
imp 3872 2989
all 3873
all 3874
s 3768
* 3876 5
s 3877
= 563 3878
imp 3879 89
all 3880
imp 3881 89
* 1 3878
+ 3883 127
= 17 3884
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
imp 3882 3889
imp 3890 89
imp 3891 89
imp 3875 3892
imp 3893 89
imp 3894 89
imp 232 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 510 2989
all 3904
all 3905
imp 3906 547
imp 3907 89
imp 3908 89
imp 232 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 108
imp 3903 3918
imp 3867 3919
imp 3863 3920
all 3921
all 3922
= 304 1509
imp 3924 89
all 3925
imp 3926 89
imp 3085 1464
imp 3928 89
imp 3929 89
imp 232 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 510 3082
all 3939
all 3940
imp 3941 547
imp 3942 89
imp 3943 89
imp 232 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 108
imp 3938 3953
imp 132 3954
imp 3927 3955
all 3956
all 3957
all 3958
spec 1495 252 1776
spec 3959 329 3960
spec 3923 17 3961
spec 3859 3710 3962
spec 3810 5 3963
spec 2613 252 2614
mp 2611 3965 2616
mp 1948 3966 1776
mp 2886 3964 3967
mp 840 3968 1776
* 112 511
s 3970
+ 3971 1
= 3972 3781
imp 3973 89
all 3974
imp 3975 89
+ 3786 3970
= 17 3977
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
imp 3976 3982
imp 3983 89
imp 3984 89
imp 3775 3985
imp 3986 89
imp 3987 89
imp 232 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3219 3996
imp 752 2052
all 3998
all 3999
* 112 1509
s 4001
+ 4002 1
= 4003 758
imp 4004 89
all 4005
imp 4006 89
+ 763 4001
= 17 4008
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
imp 4007 4013
imp 4014 89
imp 4015 89
imp 4000 4016
imp 4017 89
imp 4018 89
imp 232 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 3044 4027
all 4028
spec 1248 252 1776
spec 4029 112 4030
spec 3997 1 4031
mp 1552 4032 1776
mp 3763 3969 4033
mp 3725 4034 1776
mp 3690 3714 4035
intro 4036
mp 1561 1776 1776
intro 4038
intro 4039
mp 1563 1776 4040
intro 4041
dne 4042
mp 1561 4037 4043
intro 4044
mp 1556 1776 1776
intro 4046
intro 4047
mp 1563 1776 4048
intro 4049
dne 4050
mp 1556 4045 4051
intro 4052
mp 1564 1776 1776
intro 4054
intro 4055
mp 1566 1776 4056
intro 4057
dne 4058
mp 1564 4053 4059
intro 4060
mp 1552 1776 1776
intro 4062
intro 4063
mp 1566 1776 4064
intro 4065
dne 4066
mp 1552 4061 4067
intro 4068
mp 1567 4069 1776
mp 2857 1776 4070
intro 4071
gen 4072
mp 1569 3685 4073
intro 4074
dne 4075
intro 4076
intro 4077
intro 4078
intro 4079
intro 4080
gen 4081
gen 4082
gen 4083
gen 4084
gen 4085
mp 1679 3636 4086
intro 4087
spec 56 1 1776
= 3496 1635
imp 4090 89
all 4091
imp 4092 89
+ 1640 3494
= 17 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 4093 4099
imp 4100 89
imp 4101 89
imp 3479 4102
imp 4103 89
imp 4104 89
imp 232 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 720 4113
spec 1247 0 3522
spec 4114 51 4115
spec 287 1 1776
mp 287 4116 4117
subst 3490 55 1 4089 4118
gen 4119
mp 1661 4088 4120
intro 4121
mp 1620 1776 1776
intro 4123
intro 4124
mp 1622 1776 4125
intro 4126
dne 4127
mp 1602 1776 1776
intro 4129
intro 4130
mp 1619 4128 4131
intro 4132
dne 4133
mp 297 4134 2203
intro 4135
gen 4136
gen 4137
mp 1626 4122 4138
intro 4139
imp 1505 89
imp 2391 1556
imp 3548 4142
imp 3232 4143
imp 1487 4144
imp 1948 4145
imp 2101 1983
imp 3556 4147
imp 3286 4148
imp 2886 4149
imp 2035 4150
all 4151
imp 3044 2928
imp 956 4153
imp 3030 4154
imp 2964 4155
imp 2960 4156
all 4157
all 4158
imp 3131 562
imp 956 4160
imp 3117 4161
imp 945 4162
imp 3059 4163
all 4164
all 4165
all 4166
spec 1587 127 1776
spec 4167 112 4168
spec 4159 17 4169
spec 4152 5 4170
spec 4146 1 4171
= 1937 5
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
= 7 395
imp 4178 89
all 4179
imp 4180 89
imp 4177 4181
spec 486 127 1776
spec 4182 51 4183
mp 4141 4184 1776
mp 1500 4172 4185
mp 945 4186 1776
mp 1578 4187 1776
mp 956 4188 1776
mp 1394 4189 1776
mp 562 1776 4190
intro 4191
imp 236 527
all 4193
all 4194
imp 4195 343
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
imp 236 1525
all 4207
all 4208
imp 4209 343
imp 4210 89
imp 4211 89
imp 232 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4220 721
spec 723 127 1776
spec 4221 1 4222
imp 1069 1525
all 4224
all 4225
* 329 5
s 4227
= 563 4228
imp 4229 89
all 4230
imp 4231 89
* 1 4228
+ 4233 127
= 17 4234
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
imp 4232 4239
imp 4240 89
imp 4241 89
imp 4226 4242
imp 4243 89
imp 4244 89
imp 232 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
= 25 0
imp 4254 89
all 4255
imp 4256 89
spec 1589 5 1776
imp 3650 191
imp 1941 4259
imp 3675 191
imp 2030 4261
all 4262
spec 1594 127 1776
spec 4263 112 4264
spec 4260 17 4265
mp 1505 4266 1776
mp 1578 4267 1776
subst 121 17 0 4268 1776
mp 4257 4258 4269
subst 4253 5 0 4270 1776
mp 4206 4223 4271
subst 3363 1 51 4272 3408
subst 1556 51 1 4273 1776
mp 562 1776 4274
intro 4275
mp 4141 4192 4276
intro 4277
dne 4278
intro 4279
intro 4280
intro 4281
intro 4282
gen 4283
gen 4284
gen 4285
gen 4286
gen 4287
mp 1600 4140 4288
intro 4289
mp 392 1776 1776
intro 4291
intro 4292
mp 472 1776 4293
intro 4294
dne 4295
mp 391 4296 1776
intro 4297
intro 4298
gen 4299
gen 4300
gen 4301
mp 1595 4290 4302
intro 4303
spec 214 1 1776
spec 213 0 4305
mp 1306 4306 1776
spec 97 1 1776
mp 97 4307 4308
intro 4309
gen 4310
mp 1590 4304 4311
intro 4312
= 128 17
imp 4314 89
all 4315
imp 4316 89
imp 108 1117
imp 4317 4318
all 4319
spec 125 5 1776
spec 4320 1 4321
spec 123 127 4322
= 128 252
imp 4324 89
all 4325
imp 4326 89
= 1557 1450
imp 4328 89
all 4329
imp 4330 89
+ 1455 252
= 17 4332
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
imp 4331 4337
imp 4338 89
imp 4339 89
imp 1968 4340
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
imp 3219 121
imp 4351 4352
imp 4327 4353
imp 2964 4354
= 1501 395
imp 4356 89
all 4357
imp 4358 89
= 563 2899
imp 4360 89
all 4361
imp 4362 89
+ 2904 127
= 17 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
imp 4363 4369
imp 4370 89
imp 4371 89
imp 2896 4372
imp 4373 89
imp 4374 89
imp 232 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 3273 108
imp 4383 4384
imp 4359 4385
imp 3814 4386
all 4387
= 1937 112
imp 4389 89
all 4390
imp 4391 89
imp 3243 2989
all 4393
all 4394
= 563 3248
imp 4396 89
all 4397
imp 4398 89
+ 3253 127
= 17 4400
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
imp 4399 4405
imp 4406 89
imp 4407 89
imp 4395 4408
imp 4409 89
imp 4410 89
imp 232 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4419 3918
imp 4392 4420
imp 3863 4421
all 4422
all 4423
spec 3959 17 3960
spec 4424 112 4425
spec 4388 5 4426
spec 4355 1 4427
mp 2886 4428 3967
mp 3548 4429 1776
mp 3725 4430 1776
mp 1552 4431 1776
mp 108 4323 4432
mp 1556 4433 1776
intro 4434
mp 1561 4435 4043
intro 4436
mp 1556 4437 4051
intro 4438
mp 1564 4439 4059
intro 4440
mp 1552 4441 4067
intro 4442
mp 1567 4443 1776
mp 3556 1776 4444
intro 4445
gen 4446
mp 1569 3685 4447
intro 4448
dne 4449
intro 4450
intro 4451
intro 4452
intro 4453
intro 4454
gen 4455
gen 4456
gen 4457
gen 4458
gen 4459
mp 1588 4313 4460
intro 4461
= 882 5
imp 4463 89
all 4464
imp 4465 89
imp 192 121
imp 4466 4467
spec 1344 5 1776
spec 4468 1 4469
= 1501 127
imp 4471 89
all 4472
imp 4473 89
imp 2893 1525
all 4475
all 4476
= 1557 2899
imp 4478 89
all 4479
imp 4480 89
+ 2904 252
= 17 4482
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
imp 4481 4487
imp 4488 89
imp 4489 89
imp 4477 4490
imp 4491 89
imp 4492 89
imp 232 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 1552 4466
imp 4501 4502
imp 4474 4503
= 1937 252
imp 4505 89
all 4506
imp 4507 89
imp 3243 1965
all 4509
all 4510
imp 4511 4408
imp 4512 89
imp 4513 89
imp 232 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 3219 1341
imp 4522 4523
imp 4508 4524
all 4525
= 2026 112
imp 4527 89
all 4528
imp 4529 89
= 169 1949
imp 4531 89
all 4532
imp 4533 89
imp 4534 2052
all 4535
all 4536
* 3768 5
s 4538
= 563 4539
imp 4540 89
all 4541
imp 4542 89
* 1 4539
+ 4544 127
= 17 4545
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
imp 4543 4550
imp 4551 89
imp 4552 89
imp 4537 4553
imp 4554 89
imp 4555 89
imp 232 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 2564 1341
imp 4564 4565
imp 4530 4566
all 4567
all 4568
imp 2992 1464
imp 4570 89
imp 4571 89
imp 232 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 3917 1341
imp 4580 4581
imp 132 4582
all 4583
all 4584
all 4585
spec 1482 127 1776
spec 4586 112 4587
spec 4569 17 4588
spec 4526 5 4589
spec 4504 1 4590
mp 132 4591 1776
mp 1475 4592 1776
mp 558 4593 1776
mp 1341 4470 4594
imp 308 2121
spec 189 0 1776
spec 4596 1 4597
imp 1552 308
mp 1487 3607 1776
spec 3606 17 4600
spec 4599 1 4601
mp 558 4602 1776
mp 308 4598 4603
subst 3363 1 0 1776 3408
mp 2120 4604 4605
intro 4606
mp 192 4595 4607
intro 4608
intro 4609
intro 4610
intro 4611
gen 4612
gen 4613
gen 4614
gen 4615
gen 4616
mp 1496 4462 4617
intro 4618
imp 2101 89
all 4620
imp 3044 89
all 4622
imp 4623 89
spec 1349 252 1776
spec 4624 1 4625
* 127 1
= 4627 112
imp 4628 89
all 4629
imp 4630 89
* 252 1
= 4632 5
imp 4633 89
all 4634
imp 4635 89
imp 3208 4490
imp 4637 89
imp 4638 89
imp 232 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
* 395 112
s 4648
+ 4649 1
= 4650 2899
imp 4651 89
all 4652
imp 4653 89
+ 2904 4648
= 17 4655
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
imp 4654 4660
imp 4661 89
imp 4662 89
imp 3208 4663
imp 4664 89
imp 4665 89
imp 232 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
* 309 127
s 4675
+ 4676 1
= 4677 3248
imp 4678 89
all 4679
imp 4680 89
+ 3253 4675
= 17 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 4681 4687
imp 4688 89
imp 4689 89
imp 3246 4690
imp 4691 89
imp 4692 89
imp 232 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
* 127 5
= 4702 1
imp 3273 4703
imp 4701 4704
imp 4534 2989
all 4706
all 4707
imp 4708 4553
imp 4709 89
imp 4710 89
imp 232 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
= 330 4539
imp 4720 89
all 4721
imp 4722 89
+ 4544 112
= 17 4724
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
imp 4723 4729
imp 4730 89
imp 4731 89
imp 4708 4732
imp 4733 89
imp 4734 89
imp 232 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 4743 104
imp 4719 4744
all 4745
imp 3941 1363
imp 4747 89
imp 4748 89
imp 232 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 3952 104
imp 4757 4758
all 4759
all 4760
spec 1379 395 1776
spec 4761 127 4762
spec 4746 882 4763
spec 4705 17 4764
imp 1069 2052
all 4766
all 4767
= 4677 4228
imp 4769 89
all 4770
imp 4771 89
+ 4233 4675
= 17 4773
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 4772 4778
imp 4779 89
imp 4780 89
imp 4768 4781
imp 4782 89
imp 4783 89
imp 232 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
+ 1949 309
= 169 4793
imp 4794 89
all 4795
imp 4796 89
imp 4797 2052
all 4798
all 4799
* 309 112
s 4801
+ 4802 1
+ 511 252
s 4804
* 4805 5
s 4806
= 4803 4807
imp 4808 89
all 4809
imp 4810 89
* 1 4807
+ 4812 4801
= 17 4813
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
imp 4811 4818
imp 4819 89
imp 4820 89
imp 4800 4821
imp 4822 89
imp 4823 89
imp 232 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 2564 4832
+ 2036 395
= 169 4834
imp 4835 89
all 4836
imp 4837 89
imp 4838 2989
all 4839
all 4840
* 400 112
s 4842
+ 4843 1
+ 1509 127
s 4845
* 4846 5
s 4847
= 4844 4848
imp 4849 89
all 4850
imp 4851 89
* 1 4848
+ 4853 4842
= 17 4854
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
imp 4852 4859
imp 4860 89
imp 4861 89
imp 4841 4862
imp 4863 89
imp 4864 89
imp 232 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 3131 4873
all 4874
= 1984 3248
imp 4876 89
all 4877
imp 4878 89
+ 3253 395
= 17 4880
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
imp 4879 4885
imp 4886 89
imp 4887 89
imp 4511 4888
imp 4889 89
imp 4890 89
imp 232 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4537 4732
imp 4900 89
imp 4901 89
imp 232 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 399 3082
all 4911
all 4912
imp 4913 436
imp 4914 89
imp 4915 89
imp 232 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
+ 2973 395
= 169 4925
imp 4926 89
all 4927
imp 4928 89
imp 4929 3082
all 4930
all 4931
+ 1949 127
s 4933
* 4934 5
s 4935
= 1405 4936
imp 4937 89
all 4938
imp 4939 89
* 1 4936
+ 4941 1403
= 17 4942
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
imp 4940 4947
imp 4948 89
imp 4949 89
imp 4932 4950
imp 4951 89
imp 4952 89
imp 232 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4924 4961
all 4962
all 4963
imp 4910 4964
v n15
* 5 4966
s 4967
+ 4968 1
= 4969 258
imp 4970 89
all 4971
imp 4972 89
+ 263 4967
= 127 4974
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
imp 4973 4979
imp 4980 89
imp 251 4981
imp 399 4982
all 4983
all 4984
imp 4985 436
imp 4986 89
imp 4987 89
imp 232 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 1399 4982
all 4997
all 4998
imp 4999 1423
imp 5000 89
imp 5001 89
imp 232 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 4996 5010
all 5011
all 5012
imp 3131 5013
all 5014
spec 1440 395 1776
spec 5015 252 5016
spec 4965 112 5017
mp 4899 5018 1776
spec 4875 5 5019
spec 4833 1 5020
mp 2101 5021 1776
subst 4792 1037 127 1776 5022
mp 4674 4765 5023
mp 4647 5024 1776
= 882 882
= 4627 4702
imp 5027 89
spec 5028 1 1776
refl 882
law 5030
mp 5026 5029 5031
intro 5032
subst 4636 882 17 5025 5033
mp 4631 1776 5034
intro 5035
gen 5036
mp 4621 4626 5037
intro 5038
dne 5039
mp 886 1776 5040
intro 5041
gen 5042
mp 131 1776 5043
intro 5044
dne 5045
intro 5046
intro 5047
intro 5048
gen 5049
gen 5050
gen 5051
gen 5052
gen 5053
mp 1483 4619 5054
intro 5055
imp 752 527
all 5057
all 5058
imp 5059 772
imp 5060 89
imp 5061 89
imp 232 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
+ 400 748
= 169 5071
imp 5072 89
all 5073
imp 5074 89
imp 5075 527
all 5076
all 5077
+ 395 420
s 5079
* 5080 5
s 5081
= 1405 5082
imp 5083 89
all 5084
imp 5085 89
* 1 5082
+ 5087 1403
= 17 5088
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
imp 5086 5093
imp 5094 89
imp 5095 89
imp 5078 5096
imp 5097 89
imp 5098 89
imp 232 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5070 5107
all 5108
imp 1436 5109
all 5110
imp 236 416
all 5112
all 5113
imp 5114 343
imp 5115 89
imp 5116 89
imp 232 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
+ 309 0
= 169 5126
imp 5127 89
all 5128
imp 5129 89
imp 5130 416
all 5131
all 5132
* 127 112
s 5134
+ 5135 1
+ 252 0
s 5137
* 5138 5
s 5139
= 5136 5140
imp 5141 89
all 5142
imp 5143 89
* 1 5140
+ 5145 5134
= 17 5146
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
imp 5144 5151
imp 5152 89
imp 5153 89
imp 5133 5154
imp 5155 89
imp 5156 89
imp 232 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5125 5165
all 5166
ind 1436
+ 400 0
= 169 5169
imp 5170 89
all 5171
imp 5172 89
imp 5173 527
all 5174
all 5175
+ 395 0
s 5177
* 5178 5
s 5179
= 330 5180
imp 5181 89
all 5182
imp 5183 89
* 1 5180
+ 5185 112
= 17 5186
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
imp 5184 5191
imp 5192 89
imp 5193 89
imp 5176 5194
imp 5195 89
imp 5196 89
imp 232 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
= 1 69
= 70 17
imp 4206 721
spec 723 112 1776
spec 5208 1 5209
mp 5125 5210 1776
subst 3363 1 51 5211 3408
spec 53 5 1776
subst 5207 51 1 5212 5213
refl 59
law 5215
subst 5206 59 5 5214 5216
imp 1069 527
all 5218
all 5219
= 1557 4228
imp 5221 89
all 5222
imp 5223 89
+ 4233 252
= 17 5225
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
imp 5224 5230
imp 5231 89
imp 5232 89
imp 5220 5233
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
+ 17 0
+ 112 0
= 1 5246
add0 17
law 5248
refl 5245
law 5250
subst 5247 5245 17 5249 5251
subst 5244 17 5245 5252 1776
subst 5205 5 59 5217 5253
intro 5254
gen 5255
mp 5167 5168 5256
= 5 3710
imp 5258 89
imp 2391 5259
imp 5260 89
imp 5261 89
all 5262
= 169 2897
imp 5264 89
all 5265
imp 5266 89
imp 5267 1525
all 5268
all 5269
s 531
* 5271 5
s 5272
= 330 5273
imp 5274 89
all 5275
imp 5276 89
* 1 5273
+ 5278 112
= 17 5279
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
imp 5277 5284
imp 5285 89
imp 5286 89
imp 5270 5287
imp 5288 89
imp 5289 89
imp 232 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
* 1 395
= 5 5299
imp 5300 89
imp 1979 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5298 5306
imp 752 1965
all 5308
all 5309
imp 5310 772
imp 5311 89
imp 5312 89
imp 232 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
* 1 309
= 5 5322
imp 5323 89
imp 2564 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5321 5329
all 5330
spec 808 127 1776
spec 5331 5 5332
spec 5307 1 5333
mp 5070 5334 1776
+ 511 2897
= 169 5336
imp 5337 89
all 5338
imp 5339 89
imp 5340 1525
all 5341
all 5342
* 395 127
s 5344
+ 5345 1
+ 309 531
s 5347
* 5348 5
s 5349
= 5346 5350
imp 5351 89
all 5352
imp 5353 89
* 1 5350
+ 5355 5344
= 17 5356
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
imp 5354 5361
imp 5362 89
imp 5363 89
imp 5343 5364
imp 5365 89
imp 5366 89
imp 232 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
+ 1509 3008
= 169 5376
imp 5377 89
all 5378
imp 5379 89
imp 5380 1965
all 5381
all 5382
s 5071
* 5384 5
s 5385
= 330 5386
imp 5387 89
all 5388
imp 5389 89
* 1 5386
+ 5391 112
= 17 5392
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
imp 5390 5397
imp 5398 89
imp 5399 89
imp 5383 5400
imp 5401 89
imp 5402 89
imp 232 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
* 882 252
* 4702 395
= 5413 1
* 112 3710
* 127 691
= 5416 4627
= 1 17
refl 5
law 5419
subst 5418 5 3710 1776 5420
refl 5415
law 5422
subst 5417 3710 5 5421 5423
* 1 1219
= 1 5416
= 5416 1
* 798 252
* 452 1
* 5 4627
= 5429 5430
spec 86 1 1776
spec 85 112 5432
spec 5431 252 5433
= 5413 5299
* 1 127
= 4627 5436
spec 66 112 1776
spec 5437 1 5438
refl 5412
law 5440
subst 5435 882 798 5439 5441
= 1 5413
* 4702 1
* 127 59
= 5444 5445
* 252 5
* 5447 1
* 252 59
= 5448 5449
all 5450
spec 86 112 1776
spec 5451 1 5452
spec 5446 252 5453
subst 5443 5412 5415 5454 5441
subst 5427 5412 5428 5442 5455
subst 5427 5428 5425 5434 5456
subst 5426 5415 5425 5457 5423
subst 5414 5428 5425 5434 5442
subst 5414 5425 5415 5458 5459
subst 5414 5415 148 5424 5460
imp 1069 1965
all 5462
all 5463
* 4675 511
s 5465
+ 5466 1
= 5467 4228
imp 5468 89
all 5469
imp 5470 89
+ 4233 5465
= 17 5472
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
imp 5471 5477
imp 5478 89
imp 5479 89
imp 5464 5480
imp 5481 89
imp 5482 89
imp 232 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
s 133
+ 127 168
+ 252 112
s 5494
= 5495 1
+ 17 127
+ 51 5497
+ 252 329
= 1 5499
= 5499 1
+ 51 17
+ 127 5502
+ 51 112
+ 252 5504
= 5505 1
+ 51 133
+ 51 5494
= 5508 304
+ 1 252
= 1501 5510
spec 15 127 1776
spec 5511 17 5512
refl 5507
law 5514
subst 5509 133 5497 5513 5515
+ 252 304
+ 51 1501
= 5517 5518
+ 395 8
+ 5 1937
= 5520 5521
all 5522
spec 34 127 1776
spec 5523 51 5524
spec 5519 17 5525
subst 5506 5507 5498 5516 5526
= 5499 1501
= 329 1
+ 17 51
+ 1 112
= 113 5531
spec 15 17 1776
spec 5532 51 5533
+ 112 51
= 1 5535
= 5535 1
s 5245
s 5246
= 5539 193
refl 5538
law 5541
subst 5540 5245 17 5249 5542
addS 17 0
law 5544
subst 5537 5538 168 5543 5545
refl 5530
law 5547
subst 5536 5530 168 5546 5548
subst 5529 5530 5502 5534 5549
refl 5493
law 5551
subst 5528 168 5502 5550 5552
subst 5501 5503 5498 5527 5553
subst 5500 5493 5498 5554 5552
+ 5497 51
+ 112 252
+ 5557 51
= 5558 1
+ 51 127
+ 17 5560
+ 112 304
+ 51 113
= 5562 5563
+ 127 8
+ 5 128
= 5565 5566
all 5567
spec 34 17 1776
spec 5568 51 5569
spec 5564 127 5570
+ 127 51
+ 17 5572
+ 252 51
+ 112 5574
= 5575 113
spec 5511 51 5512
refl 5573
law 5578
subst 5576 5572 5560 5577 5579
+ 5557 1
+ 112 1501
= 5581 5582
+ 127 5
+ 5584 1
= 5585 5565
all 5586
spec 23 17 1776
spec 5587 127 5588
spec 5583 51 5589
subst 5559 5573 5561 5580 5590
subst 5559 5561 5498 5571 5591
s 5497
= 1 5558
+ 5497 0
s 5595
+ 5557 0
s 5597
= 5598 193
add0 5497
law 5600
refl 5596
law 5602
subst 5599 5595 5497 5601 5603
addS 5497 0
law 5605
subst 5559 5596 5593 5604 5606
refl 5556
law 5608
subst 5594 5556 5593 5607 5609
= 5495 193
refl 5492
law 5612
subst 5611 133 5497 5513 5613
subst 5496 5593 5556 5610 5614
subst 5496 5556 5498 5592 5615
subst 5496 5498 5493 5555 5616
+ 511 309
= 169 5618
imp 5619 89
all 5620
imp 5621 89
imp 5622 1525
all 5623
all 5624
+ 309 252
s 5626
* 5627 5
s 5628
= 4650 5629
imp 5630 89
all 5631
imp 5632 89
* 1 5629
+ 5634 4648
= 17 5635
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
imp 5633 5640
imp 5641 89
imp 5642 89
imp 5625 5643
imp 5644 89
imp 5645 89
imp 232 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
+ 1509 400
= 169 5655
imp 5656 89
all 5657
imp 5658 89
imp 5659 1965
all 5660
all 5661
s 1395
* 5663 5
s 5664
= 330 5665
imp 5666 89
all 5667
imp 5668 89
* 1 5665
+ 5670 112
= 17 5671
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 5669 5676
imp 5677 89
imp 5678 89
imp 5662 5679
imp 5680 89
imp 5681 89
imp 232 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
s 5655
= 169 5691
imp 5692 89
all 5693
imp 5694 89
imp 5695 1965
all 5696
all 5697
s 5663
* 5699 5
s 5700
= 3972 5701
imp 5702 89
all 5703
imp 5704 89
* 1 5701
+ 5706 3970
= 17 5707
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
imp 5705 5712
imp 5713 89
imp 5714 89
imp 5698 5715
imp 5716 89
imp 5717 89
imp 232 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 5690 5726
spec 4029 133 4030
spec 5727 882 5728
= 4803 5665
imp 5730 89
all 5731
imp 5732 89
+ 5670 4801
= 17 5734
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
imp 5733 5739
imp 5740 89
imp 5741 89
imp 5662 5742
imp 5743 89
imp 5744 89
imp 232 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 1979 5753
spec 5754 1 1776
mp 2391 5755 1776
mp 5654 5729 5756
subst 5491 5492 5493 5617 5757
subst 5411 5412 148 5461 5758
intro 5759
mp 5258 1776 1776
intro 5761
intro 5762
mp 5260 1776 5763
intro 5764
dne 5765
mp 5258 5760 5766
intro 5767
mp 2391 1776 1776
intro 5769
intro 5770
mp 5260 1776 5771
intro 5772
dne 5773
mp 2391 5768 5774
intro 5775
mp 5261 5776 1776
mp 5375 1776 5777
intro 5778
gen 5779
mp 5263 5335 5780
intro 5781
dne 5782
intro 5783
gen 5784
intro 5785
gen 5786
mp 5111 5257 5787
intro 5788
gen 5789
gen 5790
gen 5791
mp 1441 5056 5792
intro 5793
imp 5267 416
all 5795
all 5796
= 563 5273
imp 5798 89
all 5799
imp 5800 89
+ 5278 127
= 17 5802
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
imp 5801 5807
imp 5808 89
imp 5809 89
imp 5797 5810
imp 5811 89
imp 5812 89
imp 232 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 5797 5287
imp 5822 89
imp 5823 89
imp 232 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 104
imp 5821 5833
all 5834
all 5835
imp 1378 5836
all 5837
= 563 219
imp 5839 89
all 5840
imp 5841 89
+ 224 127
= 17 5843
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 5842 5848
imp 5849 89
imp 5850 89
imp 328 5851
imp 5852 89
imp 5853 89
imp 232 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 354 104
imp 5862 5863
all 5864
all 5865
ind 1378
imp 5125 721
spec 723 17 1776
spec 5868 1 5869
mp 354 5870 1776
subst 3363 1 51 5871 3408
spec 5868 5 5869
mp 5862 5873 1776
subst 2811 51 1 5872 5874
intro 5875
intro 5876
gen 5877
gen 5878
mp 5866 5867 5879
imp 1448 1541
imp 5881 89
imp 5882 89
imp 232 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
= 17 5436
imp 5892 89
imp 5891 5893
imp 5894 89
imp 5895 89
all 5896
imp 3729 527
all 5898
all 5899
= 330 3738
imp 5901 89
all 5902
imp 5903 89
+ 3743 112
= 17 5905
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
imp 5904 5910
imp 5911 89
imp 5912 89
imp 5900 5913
imp 5914 89
imp 5915 89
imp 232 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 4477 2913
imp 5925 89
imp 5926 89
imp 232 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 5935 5259
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5924 5940
imp 752 1525
all 5942
all 5943
imp 5944 772
imp 5945 89
imp 5946 89
imp 232 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 2436 5301
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5955 5960
all 5961
spec 808 112 1776
spec 5962 17 5963
spec 5941 5 5964
mp 5821 5965 1776
= 17 3710
imp 5967 89
imp 5935 5968
imp 5969 89
imp 5970 89
all 5971
= 563 3738
imp 5973 89
all 5974
imp 5975 89
+ 3743 127
= 17 5977
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
imp 5976 5982
imp 5983 89
imp 5984 89
imp 5900 5985
imp 5986 89
imp 5987 89
imp 232 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 3772 1525
all 5997
all 5998
= 330 3781
imp 6000 89
all 6001
imp 6002 89
+ 3786 112
= 17 6004
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
imp 6003 6009
imp 6010 89
imp 6011 89
imp 5999 6012
imp 6013 89
imp 6014 89
imp 232 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 4511 3262
imp 6024 89
imp 6025 89
imp 232 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 5301
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6023 6039
spec 5331 112 5332
spec 6040 5 6041
mp 5996 6042 1776
= 112 17
= 127 1
* 17 395
= 6046 1
= 1 112
mp 5967 1776 1776
intro 6049
intro 6050
mp 5969 1776 6051
intro 6052
dne 6053
refl 17
law 6055
subst 6048 17 3710 6054 6056
= 6046 5299
imp 4477 4372
imp 6059 89
imp 6060 89
imp 232 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
= 1557 3248
imp 6070 89
all 6071
imp 6072 89
+ 3253 252
= 17 6074
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
imp 6073 6079
imp 6080 89
imp 6081 89
imp 4511 6082
imp 6083 89
imp 6084 89
imp 232 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6034 2811
imp 6093 6094
imp 4910 104
imp 4564 6096
all 6097
spec 6098 5 1776
spec 6095 1 6099
= 112 253
imp 6101 89
imp 6069 6102
mp 6069 1776 1776
intro 6104
intro 6105
mp 6103 1776 6106
intro 6107
dne 6108
mp 6069 6100 6109
mp 5935 1776 1776
intro 6111
intro 6112
mp 5969 1776 6113
intro 6114
dne 6115
mp 5935 6110 6116
refl 253
law 6118
subst 6058 5 1 6117 6119
subst 6047 3710 17 6057 6120
mp 6101 1776 1776
intro 6122
intro 6123
mp 6103 1776 6124
intro 6125
dne 6126
subst 6045 253 17 6121 6127
mp 6044 1776 6128
intro 6129
gen 6130
mp 5972 6043 6131
intro 6132
dne 6133
mp 37 1776 6134
intro 6135
gen 6136
mp 5897 5966 6137
intro 6138
dne 6139
intro 6140
intro 6141
gen 6142
gen 6143
intro 6144
gen 6145
mp 5838 5880 6146
gen 6147
mp 1380 5794 6148
intro 6149
imp 783 89
all 6151
imp 6152 89
imp 1348 6153
all 6154
imp 720 89
all 6156
imp 6157 89
ind 1348
spec 6156 51 1776
mp 287 6160 4117
intro 6161
mp 6158 6159 6162
imp 5832 89
all 6164
imp 6165 89
spec 6164 2683 1776
* 112 395
s 6168
+ 6169 1
= 6170 5273
imp 6171 89
all 6172
imp 6173 89
+ 5278 6168
= 17 6175
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 6174 6180
imp 6181 89
imp 6182 89
imp 5797 6183
imp 6184 89
imp 6185 89
imp 232 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 797 6194
* 112 309
s 6196
+ 6197 1
= 6198 758
imp 6199 89
all 6200
imp 6201 89
+ 763 6196
= 17 6203
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
imp 6202 6208
imp 6209 89
imp 6210 89
imp 5059 6211
imp 6212 89
imp 6213 89
imp 232 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 1394 6222
all 6223
spec 1248 17 1776
spec 6224 5 6225
spec 6195 1 6226
mp 831 6227 1776
mp 1245 6167 6228
intro 6229
mp 6166 1776 6230
intro 6231
gen 6232
mp 1347 1776 6233
intro 6234
dne 6235
intro 6236
gen 6237
mp 6155 6163 6238
gen 6239
mp 1350 6150 6240
intro 6241
+ 148 1
= 6243 17
imp 6244 89
all 6245
imp 6246 89
= 113 148
imp 6248 89
all 6249
imp 6250 89
= 128 146
imp 6252 89
all 6253
imp 6254 89
= 147 5
imp 6256 89
all 6257
imp 6258 89
imp 6259 1117
imp 6255 6260
= 1501 17
imp 6262 89
all 6263
imp 6264 89
imp 108 3350
imp 6265 6266
all 6267
spec 125 17 1776
spec 6268 70 6269
spec 6261 5 6270
= 128 4702
imp 6272 89
all 6273
imp 6274 89
imp 308 6275
spec 903 17 1776
spec 6276 1 6277
spec 2123 1 2124
mp 97 6279 4308
subst 191 0 1 1776 2203
mp 191 1776 6281
intro 6282
mp 2121 6280 6283
mp 308 6278 6284
mp 6251 6271 6285
= 148 1
imp 6287 6259
spec 110 70 1776
spec 6288 5 6289
mp 1338 6290 1776
mp 6247 6286 6291
intro 6292
* 17 0
mul0 17
law 6295
= 148 882
refl 70
law 6298
subst 6297 1 0 1776 6299
subst 6287 6294 0 6296 6300
= 1 148
subst 6302 70 5 1776 6299
subst 2811 70 0 6301 6303
mp 393 1776 6304
intro 6305
mp 192 6293 6306
mp 117 1776 6307
intro 6308
gen 6309
mp 1340 1776 6310
intro 6311
dne 6312
intro 6313
intro 6314
gen 6315
gen 6316
mp 1345 6242 6317
intro 6318
imp 296 89
spec 198 1 1776
mp 192 6321 1776
imp 1748 89
all 6323
imp 6324 89
imp 2342 89
all 6326
imp 6327 89
subst 5418 5 193 1776 5420
= 1265 691
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 1263 6334
imp 6335 89
imp 6336 89
imp 2019 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 1259 6342
imp 1500 6343
imp 6344 89
imp 1255 6345
imp 6346 89
imp 6347 89
imp 2321 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
spec 1291 17 1776
mp 2310 2318 1776
mp 383 6354 6355
spec 6353 1 6356
subst 6328 193 5 6329 6357
mp 6325 1776 6358
intro 6359
gen 6360
mp 196 6322 6361
intro 6362
dne 6363
mp 1335 1776 6364
intro 6365
spec 1333 0 1776
imp 391 297
imp 5125 863
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
imp 308 6373
imp 383 6374
imp 6375 89
imp 299 6376
imp 6377 89
imp 6378 89
imp 6368 6379
imp 6380 89
spec 1328 5 1776
subst 6381 0 1 4605 6382
mp 376 6367 6383
intro 6384
mp 1335 1776 6385
intro 6386
mp 192 6366 6387
intro 6388
dne 6389
mp 1335 1776 6390
intro 6391
imp 391 6381
spec 1331 5 1776
spec 6393 1 6394
mp 296 6395 1776
mp 376 6367 6396
intro 6397
mp 1335 1776 6398
intro 6399
mp 6320 6392 6400
intro 6401
dne 6402
gen 6403
gen 6404
mp 1337 6319 6405
intro 6406
intro 2203
mp 298 1776 6408
mp 299 1776 6408
= 217 51
imp 6411 89
all 6412
imp 6413 89
spec 181 51 1776
imp 121 1253
imp 383 6416
imp 108 1253
imp 303 6418
all 6419
spec 125 216 1776
spec 6420 5 6421
spec 6417 51 6422
mp 303 6423 1776
mp 296 6424 1776
mp 6414 6415 6425
intro 6426
dne 6427
intro 6428
intro 6429
mp 370 6410 6430
intro 6431
mp 373 6409 6432
intro 6433
intro 6434
gen 6435
gen 6436
mp 1332 6407 6437
intro 6438
mp 1297 1776 6408
mp 1298 1776 6408
spec 181 0 1776
= 2 0
imp 6443 89
all 6444
imp 6445 89
imp 97 308
imp 1302 6447
spec 2600 0 2601
spec 6448 0 6449
mp 1302 6450 1776
spec 92 0 1776
mp 6446 6451 6452
mp 1302 6442 6453
intro 6454
dne 6455
intro 6456
intro 6457
mp 1322 6441 6458
intro 6459
mp 1325 6440 6460
intro 6461
gen 6462
mp 1329 6439 6463
intro 6464
s 6
= 6466 0
imp 6467 191
= 304 256
imp 6469 89
all 6470
imp 6471 89
= 8 1264
imp 6473 89
all 6474
imp 6475 89
s 1264
+ 6477 1
= 6478 452
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
imp 6476 6483
imp 6484 89
imp 6485 89
imp 447 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 6472 6491
imp 383 6492
imp 6493 89
imp 6468 6494
imp 6495 89
imp 6496 89
imp 392 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 1289 6502
all 6503
imp 1810 191
= 217 355
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
imp 1296 6510
imp 6511 89
imp 6512 89
imp 831 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 1870 6518
imp 303 6519
imp 6520 89
imp 6505 6521
imp 6522 89
imp 6523 89
imp 1601 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
ind 1289
imp 1810 297
= 217 1307
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
imp 1296 6536
imp 6537 89
imp 6538 89
imp 720 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 1870 6544
imp 1253 6545
imp 6546 89
imp 6531 6547
imp 6548 89
imp 6549 89
imp 1297 6550
imp 6551 89
spec 6527 0 1776
spec 378 1 1776
spec 377 51 6554
mp 1253 6555 1776
mp 6552 6553 6556
intro 6557
mp 6529 6530 6558
= 256 0
imp 6560 191
= 304 1264
imp 6562 89
all 6563
imp 6564 89
= 8 756
imp 6566 89
all 6567
imp 6568 89
s 756
+ 6570 1
= 6571 253
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 6569 6576
imp 6577 89
imp 6578 89
imp 1394 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 6565 6584
imp 495 6585
imp 6586 89
imp 6561 6587
imp 6588 89
imp 6589 89
imp 1734 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
= 304 329
imp 6596 89
all 6597
imp 6598 89
= 168 0
imp 6600 191
= 8 420
imp 6602 89
all 6603
imp 6604 89
+ 756 1
= 6606 253
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
imp 6605 6611
imp 6612 89
imp 6613 89
imp 1394 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6599 6619
imp 495 6620
imp 6621 89
imp 6601 6622
imp 6623 89
imp 6624 89
imp 1734 6625
imp 6626 89
imp 6627 6619
imp 6599 6628
imp 495 6629
imp 2342 2334
imp 387 6631
imp 1500 6632
all 6633
spec 478 17 1776
spec 6634 6 6635
spec 6630 1 6636
mp 383 6637 1776
spec 483 5 1776
mp 1259 6638 6639
mp 1286 6640 1776
= 1264 0
imp 6642 191
= 304 756
imp 6644 89
all 6645
imp 6646 89
= 8 5271
imp 6648 89
all 6649
imp 6650 89
s 5271
+ 6652 1
= 6653 691
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 6651 6658
imp 6659 89
imp 6660 89
imp 2019 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 6647 6666
imp 1500 6667
imp 6668 89
imp 6643 6669
imp 6670 89
imp 6671 89
imp 2321 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 503 1254
imp 6560 1254
imp 5267 527
all 6680
all 6681
imp 6682 5287
imp 6683 89
imp 6684 89
imp 232 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 6693 6579
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
imp 6565 6698
imp 495 6699
imp 6700 89
imp 6679 6701
imp 6702 89
imp 6703 89
imp 6678 6704
imp 6705 89
spec 6675 6 1776
imp 1505 6600
imp 191 6600
imp 3732 5913
imp 6710 89
imp 6711 89
imp 232 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
imp 6720 3391
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 308 6725
imp 1500 6726
imp 6727 89
imp 6709 6728
imp 6729 89
imp 6730 89
imp 6708 6731
imp 6732 89
+ 452 1
= 6734 1264
imp 6735 89
all 6736
imp 6737 89
* 17 252
+ 6739 1
= 6740 5
imp 6741 89
all 6742
imp 6743 89
= 8 6739
imp 6745 89
all 6746
imp 6747 89
= 452 1
imp 6748 6749
imp 6744 6750
spec 214 798 1776
spec 6751 256 6752
= 6571 5
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
imp 6758 6569
spec 490 256 1776
spec 6759 798 6760
mp 6483 6761 1776
mp 6738 6753 6762
mp 1269 6763 1776
imp 752 416
all 6765
all 6766
= 6170 758
imp 6768 89
all 6769
imp 6770 89
+ 763 6168
= 17 6772
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
imp 6771 6777
imp 6778 89
imp 6779 89
imp 6767 6780
imp 6781 89
imp 6782 89
imp 232 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 6693 6733
imp 1500 6792
= 169 310
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
imp 204 6798
imp 6799 89
imp 6800 89
imp 2436 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
imp 308 6806
imp 1948 6807
imp 6808 89
imp 855 6809
imp 6810 89
imp 6811 89
imp 2422 6812
imp 6813 89
imp 2019 6814
imp 1948 6815
all 6816
spec 880 112 1776
spec 6817 6 6818
spec 6793 798 6819
mp 495 6820 1776
= 6198 5273
imp 6822 89
all 6823
imp 6824 89
+ 5278 6196
= 17 6826
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
imp 6825 6831
imp 6832 89
imp 6833 89
imp 6682 6834
imp 6835 89
imp 6836 89
imp 232 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 558 6845
= 3735 758
imp 6847 89
all 6848
imp 6849 89
+ 763 3733
= 17 6851
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
imp 6850 6856
imp 6857 89
imp 6858 89
imp 5944 6859
imp 6860 89
imp 6861 89
imp 232 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 2019 6870
all 6871
spec 1248 112 1776
spec 6872 5 6873
spec 6846 1 6874
mp 447 6875 1776
mp 6791 6821 6876
subst 6733 798 256 6764 6877
mp 6706 6707 6878
intro 6879
mp 6677 1776 6880
intro 6881
imp 6560 393
imp 558 6579
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
imp 6565 6888
imp 495 6889
imp 6890 89
imp 6883 6891
imp 6892 89
imp 6893 89
imp 504 6894
imp 6895 89
spec 6675 5 1776
imp 6642 505
imp 1552 6661
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 6647 6903
imp 1500 6904
imp 6905 89
imp 6898 6906
imp 6907 89
imp 6908 89
imp 1506 6909
imp 6910 89
imp 6575 6911
imp 6569 6912
imp 558 6913
imp 6647 6914
imp 1500 6915
= 304 5271
imp 6917 89
all 6918
imp 6919 89
= 756 0
imp 6921 393
= 8 3736
imp 6923 89
all 6924
imp 6925 89
s 3736
+ 6927 1
= 6928 310
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 6926 6933
imp 6934 89
imp 6935 89
imp 2436 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 6920 6941
imp 1948 6942
imp 6943 89
imp 6922 6944
imp 6945 89
imp 6946 89
imp 2422 6947
imp 6948 89
imp 6657 6949
imp 6651 6950
imp 2019 6951
imp 6920 6952
imp 1948 6953
all 6954
spec 2592 256 2593
spec 6955 5 6956
spec 6916 1 6957
mp 495 6958 1776
spec 483 168 1776
mp 6565 6959 6960
mp 447 6961 1776
= 330 1264
imp 6963 89
all 6964
imp 6965 89
= 25 420
imp 6967 89
all 6968
imp 6969 89
imp 1669 108
imp 6970 6971
spec 125 1 1776
spec 124 168 6973
spec 6972 256 6974
mp 1263 6975 1776
spec 102 168 1776
mp 6966 6976 6977
mp 6476 6962 6978
mp 6482 6979 1776
mp 6896 6897 6980
intro 6981
mp 6677 1776 6982
intro 6983
mp 6483 6882 6984
intro 6985
dne 6986
intro 6987
mp 1269 1776 1776
intro 6989
intro 6990
mp 1271 1776 6991
intro 6992
dne 6993
mp 1269 6988 6994
intro 6995
mp 1263 1776 1776
intro 6997
intro 6998
mp 1271 1776 6999
intro 7000
dne 7001
mp 1263 6996 7002
intro 7003
mp 1272 1776 1776
intro 7005
intro 7006
mp 1274 1776 7007
intro 7008
dne 7009
mp 1272 7004 7010
intro 7011
mp 447 1776 1776
intro 7013
intro 7014
mp 1274 1776 7015
intro 7016
dne 7017
mp 447 7012 7018
intro 7019
mp 1275 7020 1776
mp 6677 1776 7021
intro 7022
gen 7023
mp 1277 6641 7024
intro 7025
dne 7026
mp 6595 1776 7027
intro 7028
gen 7029
mp 1288 1776 7030
intro 7031
dne 7032
intro 7033
gen 7034
mp 6504 6559 7035
intro 7036
gen 7037
mp 1292 6465 7038
intro 7039
* 127 395
s 7041
+ 7042 1
= 7043 5273
imp 7044 89
all 7045
imp 7046 89
+ 5278 7041
= 17 7048
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
imp 7047 7053
imp 7054 89
imp 7055 89
imp 5797 7056
imp 7057 89
imp 7058 89
imp 232 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
* 252 309
s 7068
+ 7069 1
= 7070 3738
imp 7071 89
all 7072
imp 7073 89
+ 3743 7068
= 17 7075
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
imp 7074 7080
imp 7081 89
imp 7082 89
imp 5900 7083
imp 7084 89
imp 7085 89
imp 232 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
= 7 958
imp 7095 89
all 7096
imp 7097 89
* 1 958
+ 7099 5
= 395 7100
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 7098 7105
imp 7106 89
imp 7107 251
imp 3729 7108
all 7109
all 7110
imp 7111 89
imp 7082 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
all 7118
imp 1084 251
imp 3772 7120
all 7121
all 7122
imp 7123 89
imp 6011 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
= 511 1154
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 1152 7137
imp 7138 89
imp 7139 251
imp 399 7140
all 7141
all 7142
imp 7143 89
imp 435 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
all 7152
all 7153
spec 1177 5 1776
spec 7154 1 7155
spec 1175 329 7156
spec 7132 2664 7157
* 395 400
s 7159
+ 7160 1
= 7161 3781
imp 7162 89
all 7163
imp 7164 89
+ 3786 7159
= 17 7166
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 7165 7171
imp 7172 89
imp 7173 89
imp 5999 7174
imp 7175 89
imp 7176 89
imp 232 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 3823 1965
all 7186
all 7187
* 309 511
s 7189
+ 7190 1
= 7191 3829
imp 7192 89
all 7193
imp 7194 89
+ 3834 7189
= 17 7196
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
imp 7195 7201
imp 7202 89
imp 7203 89
imp 7188 7204
imp 7205 89
imp 7206 89
imp 232 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
= 112 225
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 223 7220
imp 7221 89
= 252 244
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
imp 242 7227
imp 7228 89
= 252 1517
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 1516 7234
imp 7235 89
imp 7229 7236
imp 3772 7237
all 7238
all 7239
= 112 7166
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
imp 7165 7245
imp 7246 89
imp 7247 89
imp 7240 7248
imp 7249 89
imp 7250 89
imp 7222 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
spec 7213 5 1776
spec 7254 1 1776
* 51 112
s 7259
= 217 7260
imp 7261 89
all 7262
imp 7263 89
* 1 7260
+ 7265 51
= 127 7266
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
imp 7264 7271
imp 7272 89
= 304 748
imp 7274 89
all 7275
imp 7276 89
= 304 2897
imp 7278 89
all 7279
imp 7280 89
* 51 127
s 7282
= 7 7283
imp 7284 89
all 7285
imp 7286 89
* 1 7283
+ 7288 5
= 252 7289
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
imp 7287 7294
imp 7295 89
* 51 17
s 7297
= 7 7298
imp 7299 89
all 7300
imp 7301 89
* 1 7298
+ 7303 5
= 112 7304
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
imp 7302 7309
imp 7310 89
imp 7296 7311
imp 7281 7312
spec 7110 0 1776
spec 7313 51 7314
spec 483 252 1776
mp 7277 7315 7316
mp 7273 7317 1776
mp 232 1776 7318
= 5 309
imp 7320 89
* 256 252
s 7322
= 514 7323
imp 7324 89
all 7325
imp 7326 89
* 1 7323
+ 7328 512
= 395 7329
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
imp 7327 7334
imp 7335 89
+ 256 1
= 7337 3008
imp 7338 89
all 7339
imp 7340 89
= 1265 3768
imp 7342 89
all 7343
imp 7344 89
* 1264 395
s 7346
= 7 7347
imp 7348 89
all 7349
imp 7350 89
* 1 7347
+ 7352 5
= 309 7353
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
imp 7351 7358
imp 7359 89
* 1264 127
s 7361
= 7 7362
imp 7363 89
all 7364
imp 7365 89
* 1 7362
+ 7367 5
= 252 7368
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
imp 7366 7373
imp 7374 89
imp 7360 7375
imp 7345 7376
* 1 400
imp 1161 7107
imp 3823 7379
all 7380
spec 7381 6 1776
spec 7377 7378 7382
= 1265 6
imp 7384 89
all 7385
imp 7386 89
imp 2279 7387
spec 175 6 1776
spec 7388 309 7389
mp 1445 7390 1776
mp 7341 7383 7391
= 330 511
imp 7393 89
all 7394
imp 7395 89
* 329 395
s 7397
= 7 7398
imp 7399 89
all 7400
imp 7401 89
* 1 7398
+ 7403 5
= 309 7404
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
imp 7402 7409
imp 7410 89
= 1512 7347
imp 7412 89
all 7413
imp 7414 89
+ 7352 1510
= 309 7416
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
imp 7415 7421
imp 7422 89
imp 7411 7423
imp 7396 7424
* 256 309
s 7426
= 1952 7427
imp 7428 89
all 7429
imp 7430 89
* 1 7427
+ 7432 1950
= 400 7433
imp 7434 89
all 7435
imp 7436 89
imp 7437 89
imp 7431 7438
imp 7439 89
imp 1161 7440
imp 3243 7441
all 7442
spec 7443 5 1776
spec 7425 1 7444
mp 1445 7445 1776
all 7381
imp 3872 1194
all 7448
all 7449
= 330 3768
imp 7451 89
all 7452
imp 7453 89
imp 683 7411
imp 7454 7455
imp 7450 7456
s 2036
= 169 7458
imp 7459 89
all 7460
imp 7461 89
* 168 511
s 7463
= 7 7464
imp 7465 89
all 7466
imp 7467 89
* 1 7464
+ 7469 5
= 1509 7470
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
imp 7468 7475
imp 7476 89
imp 7477 1161
imp 7462 7478
all 7479
all 7480
imp 7107 1161
imp 3823 7482
imp 7481 7483
all 7484
* 168 1509
s 7486
= 7 7487
imp 7488 89
all 7489
imp 7490 89
* 1 7487
+ 7492 5
= 1949 7493
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
imp 7491 7498
imp 7499 89
imp 7500 1193
imp 1069 7501
all 7502
all 7503
imp 1084 1193
imp 1201 7505
imp 7504 7506
all 7507
all 7508
* 168 1949
s 7510
= 7 7511
imp 7512 89
all 7513
imp 7514 89
* 1 7511
+ 7516 5
= 2036 7517
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
imp 7515 7522
imp 7523 89
= 1509 1077
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 1075 7529
imp 7530 89
imp 7524 7531
imp 1069 7532
all 7533
all 7534
= 400 1125
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
imp 1123 7540
imp 7541 89
imp 7542 7477
imp 1201 7543
imp 7535 7544
all 7545
all 7546
all 7547
* 168 2036
s 7549
= 7 7550
imp 7551 89
all 7552
imp 7553 89
* 1 7550
+ 7555 5
= 2973 7556
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
imp 7554 7561
imp 7562 89
imp 7563 1084
imp 1069 7564
all 7565
all 7566
imp 1208 7500
imp 1201 7568
imp 7567 7569
all 7570
all 7571
all 7572
all 7573
= 3066 1186
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
imp 1184 7579
imp 7580 89
imp 7581 1084
imp 1069 7582
all 7583
all 7584
= 2036 1077
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
imp 1075 7590
imp 7591 89
imp 1208 7592
imp 1201 7593
imp 7585 7594
all 7595
all 7596
all 7597
all 7598
all 7599
spec 1217 252 1776
spec 7600 127 7601
spec 7574 112 7602
spec 7548 17 7603
spec 7509 2897 7604
spec 7485 5 7605
spec 7457 1 7606
mp 7447 7607 1776
mp 3729 7608 1776
mp 251 7609 1776
mp 7107 7446 7610
mp 7336 7392 7611
intro 7612
= 25 400
imp 7614 89
all 7615
imp 7616 89
imp 2811 89
imp 7618 2279
imp 121 7619
spec 210 5 1776
spec 7620 309 7621
= 330 6
imp 7623 89
all 7624
imp 7625 89
imp 7626 121
spec 896 5 1776
spec 7627 309 7628
mp 3729 7629 1776
mp 7617 7622 7630
mp 7321 7631 1776
mp 1445 7613 7632
mp 526 1776 7633
intro 7634
* 17 1509
s 7636
+ 7637 1
* 6466 127
s 7639
= 7638 7640
imp 7641 89
all 7642
imp 7643 89
* 1 7640
+ 7645 7636
= 252 7646
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
imp 7644 7651
imp 7652 89
subst 5418 5 309 1776 5420
* 3876 127
s 7655
= 1512 7656
imp 7657 89
all 7658
imp 7659 89
* 1 7656
+ 7661 1510
= 252 7662
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
imp 7660 7667
imp 7668 89
* 3008 112
s 7670
= 7 7671
imp 7672 89
all 7673
imp 7674 89
* 1 7671
+ 7676 5
= 127 7677
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
imp 7675 7682
imp 7683 89
= 2929 7671
imp 7685 89
all 7686
imp 7687 89
+ 7676 309
= 127 7689
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
imp 7688 7694
imp 7695 89
* 3768 127
s 7697
= 3009 7698
imp 7699 89
all 7700
imp 7701 89
* 1 7698
+ 7703 400
= 252 7704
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
= 252 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 7715 7721
imp 7722 89
= 309 1
imp 7723 7724
imp 7711 7725
* 3819 252
s 7727
= 169 7728
imp 7729 89
all 7730
imp 7731 89
* 1 7728
+ 7733 17
= 395 7734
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
= 395 7746
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
imp 7745 7751
imp 7752 89
imp 7753 104
imp 7741 7754
all 7755
= 169 7398
imp 7757 89
all 7758
imp 7759 89
+ 7403 17
= 309 7761
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
imp 7760 7766
imp 7767 89
imp 7411 104
imp 7768 7769
all 7770
all 7771
= 400 664
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
imp 662 7777
imp 7778 89
= 400 676
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
imp 675 7784
imp 7785 89
imp 7786 104
imp 7779 7787
all 7788
all 7789
all 7790
spec 689 112 1776
spec 7791 17 7792
spec 7772 309 7793
spec 7756 395 7794
spec 7726 1 7795
* 3008 252
s 7797
= 2929 7798
imp 7799 89
all 7800
imp 7801 89
* 1 7798
+ 7803 309
= 395 7804
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
imp 7802 7809
imp 7810 89
= 3009 3008
imp 7812 89
all 7813
imp 7814 89
+ 3768 1
= 7816 3768
imp 7817 89
all 7818
imp 7819 89
* 3768 395
s 7821
= 7 7822
imp 7823 89
all 7824
imp 7825 89
* 1 7822
+ 7827 5
= 309 7828
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
imp 7826 7833
imp 7834 89
imp 7835 7723
imp 7820 7836
spec 7381 309 1776
spec 7837 395 7838
spec 92 2897 1776
mp 7815 7839 7840
mp 7811 7841 1776
mp 7696 7796 7842
= 169 1002
imp 7844 89
all 7845
imp 7846 89
* 1 1002
+ 7848 17
= 252 7849
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
imp 7847 7854
imp 7855 89
subst 7856 5 309 1776 1776
mp 7684 7843 7857
subst 7669 395 1 7858 1776
subst 7653 309 5 7654 7859
mp 526 1776 7860
intro 7861
mp 7321 7635 7862
intro 7863
dne 7864
intro 7865
intro 7866
gen 7867
gen 7868
mp 5900 1776 7869
mp 7082 7870 1776
intro 7871
mp 7085 7319 7872
intro 7873
mp 7088 7258 7874
intro 7875
mp 7256 7257 7876
intro 7877
intro 7878
mp 7111 1776 1776
intro 7880
intro 7881
mp 7113 1776 7882
intro 7883
dne 7884
mp 7111 7879 7885
intro 7886
mp 7082 1776 1776
intro 7888
intro 7889
mp 7113 1776 7890
intro 7891
dne 7892
mp 7082 7887 7893
intro 7894
mp 7114 7895 1776
mp 7215 1776 7896
intro 7897
gen 7898
mp 7116 1776 7899
intro 7900
dne 7901
mp 7185 1776 7902
intro 7903
gen 7904
mp 7119 7158 7905
intro 7906
dne 7907
intro 7908
mp 435 1776 1776
intro 7910
intro 7911
mp 821 1776 7912
intro 7913
dne 7914
mp 435 7909 7915
intro 7916
mp 820 1776 1776
intro 7918
intro 7919
mp 821 1776 7920
intro 7921
dne 7922
mp 820 7917 7923
intro 7924
mp 822 1776 1776
intro 7926
intro 7927
mp 824 1776 7928
intro 7929
dne 7930
mp 822 7925 7931
intro 7932
mp 232 1776 1776
intro 7934
intro 7935
mp 824 1776 7936
intro 7937
dne 7938
mp 232 7933 7939
intro 7940
mp 825 7941 1776
mp 7094 1776 7942
intro 7943
gen 7944
mp 827 1776 7945
intro 7946
dne 7947
mp 7067 1776 7948
intro 7949
gen 7950
mp 830 1776 7951
intro 7952
dne 7953
intro 7954
gen 7955
gen 7956
gen 7957
mp 1249 7040 7958
intro 7959
* 329 309
s 7961
= 7 7962
imp 7963 89
all 7964
imp 7965 89
* 1 7962
+ 7967 5
= 400 7968
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
imp 7966 7973
imp 7974 89
imp 7975 89
all 7976
imp 1193 89
all 7978
imp 7979 89
= 1509 244
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
imp 242 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
all 7990
spec 746 395 1776
spec 7991 252 7992
spec 7980 5 7993
= 169 7962
imp 7995 89
all 7996
imp 7997 89
+ 7967 17
= 400 7999
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
imp 7998 8004
imp 8005 89
* 420 400
s 8007
= 7 8008
imp 8009 89
all 8010
imp 8011 89
* 1 8008
+ 8013 5
= 511 8014
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
imp 8012 8019
imp 8020 89
= 169 961
imp 8022 89
all 8023
imp 8024 89
* 1 961
+ 8026 17
= 395 8027
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
imp 8025 8032
imp 8033 89
= 7 961
imp 8035 89
all 8036
imp 8037 89
+ 8026 5
= 395 8039
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
imp 8038 8044
imp 8045 89
* 420 395
s 8047
= 169 8048
imp 8049 89
all 8050
imp 8051 89
* 1 8048
+ 8053 17
= 309 8054
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
imp 8052 8059
imp 8060 89
= 7 8048
imp 8062 89
all 8063
imp 8064 89
+ 8053 5
= 309 8066
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
imp 8065 8071
imp 8072 89
imp 8073 104
imp 8061 8074
* 531 309
s 8076
= 169 8077
imp 8078 89
all 8079
imp 8080 89
* 1 8077
+ 8082 17
= 400 8083
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
imp 8081 8088
imp 8089 89
= 7 8077
imp 8091 89
all 8092
imp 8093 89
+ 8082 5
= 400 8095
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
imp 8094 8100
imp 8101 89
imp 8102 104
imp 8090 8103
all 8104
* 329 400
s 8106
= 169 8107
imp 8108 89
all 8109
imp 8110 89
* 1 8107
+ 8112 17
= 511 8113
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
imp 8111 8118
imp 8119 89
= 7 8107
imp 8121 89
all 8122
imp 8123 89
+ 8112 5
= 511 8125
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
imp 8124 8130
imp 8131 89
imp 8132 104
imp 8120 8133
all 8134
all 8135
= 1509 664
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
imp 662 8141
imp 8142 89
= 1509 676
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
imp 675 8148
imp 8149 89
imp 8150 104
imp 8143 8151
all 8152
all 8153
all 8154
spec 689 252 1776
spec 8155 127 8156
spec 8136 17 8157
spec 8105 1 8158
spec 8075 5 8159
= 563 252
imp 8161 89
all 8162
imp 8163 89
imp 8021 8073
imp 8164 8165
imp 399 7478
all 8167
spec 8168 17 1776
spec 8166 1 8169
mp 2877 8170 1776
mp 7975 8171 1776
mp 8046 8160 8172
mp 8034 8173 1776
subst 8021 1 5 8174 1776
mp 8006 1776 8175
intro 8176
gen 8177
mp 7977 7994 8178
intro 8179
dne 8180
intro 8181
intro 8182
intro 8183
gen 8184
gen 8185
gen 8186
gen 8187
gen 8188
gen 8189
gen 8190
mp 1218 7960 8191
intro 8192
imp 562 908
imp 308 8194
all 8195
+ 252 17
+ 8197 1
= 8198 5
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
imp 8196 8203
imp 8204 89
imp 8205 89
imp 308 8206
imp 8207 89
imp 8208 89
all 8209
+ 395 112
+ 8211 1
= 8212 5
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
imp 911 8217
imp 8218 89
imp 8219 89
imp 308 8220
imp 8221 89
imp 8222 89
all 8223
imp 8224 89
spec 921 113 1776
spec 8225 5 8226
imp 1193 251
imp 510 8228
all 8229
all 8230
imp 8231 89
imp 1362 8232
imp 8233 89
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
imp 1161 1132
imp 399 8241
all 8242
all 8243
imp 8244 89
all 8245
imp 1556 908
imp 308 8247
all 8248
imp 1193 1132
imp 510 8250
all 8251
all 8252
imp 8253 89
all 8254
imp 8255 89
imp 4176 8256
imp 8249 8257
imp 308 8258
= 2026 5
imp 8260 89
all 8261
imp 8262 89
imp 7477 1132
imp 1069 8264
all 8265
all 8266
imp 8267 89
all 8268
imp 8269 89
imp 8263 8270
imp 911 8271
imp 308 8272
all 8273
= 2965 5
imp 8275 89
all 8276
imp 8277 89
= 1949 1077
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
imp 1075 8283
imp 8284 89
imp 8285 1132
imp 1069 8286
all 8287
all 8288
imp 8289 89
all 8290
imp 8291 89
imp 8278 8292
imp 911 8293
imp 308 8294
all 8295
all 8296
spec 1145 127 1776
spec 8297 112 8298
spec 8274 17 8299
spec 8259 1 8300
mp 308 8301 1776
mp 8196 8302 1776
= 1501 8197
imp 8304 89
all 8305
imp 8306 89
= 1937 8211
imp 8308 89
all 8309
imp 8310 89
imp 8216 4176
imp 8311 8312
= 2026 17
imp 8314 89
all 8315
imp 8316 89
imp 108 8263
imp 8317 8318
all 8319
spec 125 127 1776
spec 8320 5584 8321
spec 8313 1 8322
= 5584 5584
spec 8305 5 1776
refl 5584
law 8326
mp 8324 8325 8327
intro 8328
mp 8307 8323 8329
mp 8202 8330 1776
mp 3350 8303 8331
imp 7477 251
imp 1445 8333
all 8334
all 8335
imp 8336 89
imp 4339 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
* 531 112
s 8346
= 563 8347
imp 8348 89
all 8349
imp 8350 89
* 1 8347
+ 8352 127
= 5 8353
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
imp 8351 8358
imp 8359 89
= 127 7100
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
imp 7098 8365
imp 8366 89
= 112 7100
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
imp 7098 8372
imp 8373 89
imp 8367 8374
imp 510 8375
all 8376
all 8377
imp 8378 89
imp 8360 8379
imp 8380 89
imp 8381 89
all 8382
imp 1556 993
imp 308 8384
all 8385
imp 1983 1055
imp 308 8387
all 8388
* 748 127
s 8390
= 169 8391
imp 8392 89
all 8393
imp 8394 89
* 1 8391
+ 8396 17
= 5 8397
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
imp 8395 8402
imp 8403 89
= 252 1077
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
imp 1075 8409
imp 8410 89
imp 8411 1091
imp 1445 8412
all 8413
all 8414
imp 8415 89
imp 8404 8416
imp 8417 89
imp 8418 89
all 8419
imp 8420 89
imp 451 8421
imp 8389 8422
imp 499 8423
imp 451 949
imp 308 8425
all 8426
= 5 8027
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
imp 8025 8432
imp 8433 89
= 395 1154
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
imp 1152 8439
imp 8440 89
= 112 1154
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
imp 1152 8446
imp 8447 89
imp 8441 8448
imp 1069 8449
all 8450
all 8451
imp 8452 89
imp 8434 8453
imp 8454 89
imp 8455 89
all 8456
imp 8457 89
imp 562 8458
imp 8427 8459
imp 945 8460
all 8461
spec 1107 1 1776
spec 1106 5 8463
spec 8462 112 8464
spec 8424 17 8465
mp 387 8466 1776
mp 8386 8467 1776
= 8212 17
imp 8469 89
all 8470
imp 8471 89
= 113 8211
imp 8473 89
all 8474
imp 8475 89
+ 309 127
= 128 8477
imp 8478 89
all 8479
imp 8480 89
+ 8477 1
= 8482 5
imp 8483 89
all 8484
imp 8485 89
imp 8486 1117
imp 8481 8487
spec 6268 8197 6269
spec 8488 5 8489
+ 17 252
= 8491 8197
spec 8474 252 1776
spec 5532 252 5533
mp 8492 8493 8494
intro 8495
mp 8476 8490 8496
mp 8472 8497 1776
mp 117 8468 8498
= 1984 2899
imp 8500 89
all 8501
imp 8502 89
+ 2904 395
= 17 8504
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
imp 8503 8509
imp 8510 89
imp 7500 251
imp 2893 8512
all 8513
all 8514
imp 8515 89
imp 8511 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
spec 8522 1 1776
imp 1193 8374
imp 510 8526
all 8527
all 8528
imp 8529 89
imp 8360 8530
imp 8531 89
spec 8340 17 1776
mp 8360 1776 1776
= 330 400
imp 8535 89
all 8536
imp 8537 89
= 252 7404
imp 8539 89
all 8540
imp 8541 89
imp 8542 89
imp 7402 8543
imp 8544 89
= 127 7404
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
imp 7402 8550
imp 8551 89
imp 8545 8552
imp 8538 8553
= 252 1154
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
imp 1152 8559
imp 8560 89
imp 8441 8561
imp 2893 8562
all 8563
spec 8564 5 1776
spec 8554 1 8565
mp 510 8566 1776
* 329 511
s 8568
= 7 8569
imp 8570 89
all 8571
imp 8572 89
* 1 8569
+ 8574 5
= 1509 8575
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
imp 8573 8580
imp 8581 89
imp 8582 8545
imp 8538 8583
imp 7500 8441
imp 2893 8585
all 8586
spec 8587 5 1776
spec 8584 1 8588
mp 510 8589 1776
mp 1193 8590 1776
mp 8367 8567 8591
intro 8592
intro 8593
gen 8594
gen 8595
mp 8529 8534 8596
intro 8597
mp 8532 8533 8598
intro 8599
mp 8342 8525 8600
intro 8601
intro 8602
mp 8378 1776 1776
intro 8604
intro 8605
mp 8380 1776 8606
intro 8607
dne 8608
mp 8378 8603 8609
intro 8610
intro 8534
intro 8612
mp 8380 1776 8613
intro 8614
dne 8615
mp 8360 8611 8616
intro 8617
mp 8381 8618 1776
mp 8524 1776 8619
intro 8620
gen 8621
mp 8383 8499 8622
intro 8623
dne 8624
mp 8345 1776 8625
intro 8626
gen 8627
mp 8246 8332 8628
intro 8629
dne 8630
intro 8631
mp 8202 1776 1776
intro 8633
intro 8634
mp 8204 1776 8635
intro 8636
dne 8637
mp 8202 8632 8638
intro 8639
mp 8196 1776 1776
intro 8641
intro 8642
mp 8204 1776 8643
intro 8644
dne 8645
mp 8196 8640 8646
intro 8647
mp 8205 1776 1776
intro 8649
intro 8650
mp 8207 1776 8651
intro 8652
dne 8653
mp 8205 8648 8654
intro 8655
mp 308 1776 1776
intro 8657
intro 8658
mp 8207 1776 8659
intro 8660
dne 8661
mp 308 8656 8662
intro 8663
mp 8208 8664 1776
mp 8240 1776 8665
intro 8666
gen 8667
mp 8210 8227 8668
intro 8669
dne 8670
gen 8671
gen 8672
gen 8673
gen 8674
mp 1178 8193 8675
intro 8676
= 169 127
imp 8678 89
all 8679
imp 8680 89
imp 1161 8374
imp 8681 8682
all 8683
all 8684
imp 8685 89
all 8686
imp 8687 89
imp 451 8688
all 8689
spec 8689 5 1776
spec 92 5 1776
mp 2761 8691 8692
intro 8693
= 169 420
imp 8695 89
all 8696
imp 8697 89
imp 8698 8682
all 8699
all 8700
imp 8701 89
all 8702
imp 8703 89
imp 1000 8704
imp 8689 8705
all 8706
imp 236 1133
all 8708
all 8709
imp 8710 89
all 8711
imp 8712 89
imp 2119 8713
ind 8689
= 0 244
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
imp 242 8720
imp 8721 89
imp 7107 8722
imp 236 8723
all 8724
all 8725
spec 8711 0 1776
= 330 0
imp 8728 89
all 8729
imp 8730 89
imp 97 2279
imp 8731 8732
spec 2682 0 2684
spec 8733 5 8734
mp 236 8735 1776
mp 2119 8736 2126
mp 2657 2658 8737
intro 8738
dne 8739
intro 8740
intro 8741
gen 8742
gen 8743
mp 8726 8727 8744
intro 8745
intro 8746
mp 8714 8715 8747
mp 451 1776 1776
= 169 531
imp 8750 89
all 8751
imp 8752 89
imp 1193 1091
imp 8753 8754
all 8755
all 8756
imp 8757 89
all 8758
imp 8759 89
imp 7411 89
all 8761
imp 1161 89
all 8763
imp 8764 89
= 511 244
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
imp 242 8770
imp 8771 89
imp 8772 89
all 8773
imp 8774 89
all 8775
spec 746 252 1776
spec 8776 127 8777
spec 8765 5 8778
imp 7477 8448
imp 752 8780
all 8781
all 8782
imp 8783 89
all 8784
imp 8785 89
* 420 252
s 8787
= 169 8788
imp 8789 89
all 8790
imp 8791 89
* 1 8788
+ 8793 17
= 5 8794
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
imp 8792 8799
imp 8800 89
imp 8561 8448
imp 399 8802
all 8803
all 8804
imp 8805 89
imp 8801 8806
imp 8807 89
imp 8808 89
all 8809
= 59 395
imp 8811 89
all 8812
imp 8813 89
imp 1556 8814
imp 308 8815
all 8816
* 531 395
s 8818
= 169 8819
imp 8820 89
all 8821
imp 8822 89
* 1 8819
+ 8824 17
= 5 8825
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 8823 8830
imp 8831 89
= 395 1186
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
imp 1184 8837
imp 8838 89
= 112 1186
imp 8840 89
all 8841
imp 8842 89
imp 8843 89
imp 1184 8844
imp 8845 89
imp 8839 8846
imp 510 8847
all 8848
all 8849
imp 8850 89
imp 8832 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
imp 1556 8856
imp 8817 8857
imp 1487 8858
= 59 309
imp 8860 89
all 8861
imp 8862 89
imp 451 8863
imp 308 8864
all 8865
= 5 7999
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
imp 7998 8871
imp 8872 89
= 309 7470
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
imp 7468 8878
imp 8879 89
= 112 7470
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
imp 7468 8885
imp 8886 89
imp 8880 8887
imp 1069 8888
all 8889
all 8890
imp 8891 89
imp 8873 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
imp 1983 8897
imp 8866 8898
imp 2886 8899
all 8900
= 400 1077
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
imp 1075 8906
imp 8907 89
imp 8908 1091
imp 1069 8909
all 8910
all 8911
imp 8912 89
imp 1065 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
imp 451 8918
imp 1058 8919
imp 499 8920
all 8921
all 8922
spec 1107 5 1776
spec 8923 112 8924
spec 8901 17 8925
spec 8859 1 8926
mp 945 8927 1776
imp 2928 8814
imp 308 8929
spec 8930 1 1776
mp 308 8931 1776
= 128 395
imp 8933 89
all 8934
imp 8935 89
imp 3350 108
imp 3556 8937
spec 124 112 6973
spec 8938 252 8939
mp 562 8940 1776
mp 8936 8941 1776
mp 1983 8932 8942
intro 8943
intro 8944
gen 8945
mp 952 8928 8946
= 2026 127
imp 8948 89
all 8949
imp 8950 89
imp 8278 108
imp 7617 8952
spec 124 395 6973
spec 8953 112 8954
* 420 309
s 8956
= 7 8957
imp 8958 89
all 8959
imp 8960 89
* 1 8957
+ 8962 5
= 400 8963
imp 8964 89
all 8965
imp 8966 89
imp 8967 89
imp 8961 8968
imp 8969 89
imp 8970 3007
= 8 511
imp 8972 89
all 8973
imp 8974 89
imp 1193 8975
all 8976
= 8 1509
imp 8978 89
all 8979
imp 8980 89
imp 7987 8981
all 8982
all 8983
spec 1112 395 1776
spec 8984 252 8985
spec 8977 17 8986
spec 8971 1 8987
mp 7411 8988 1776
mp 2928 8955 8989
mp 8951 8990 1776
mp 562 8947 8991
imp 7500 8846
imp 5267 8993
all 8994
all 8995
imp 8996 89
all 8997
imp 8998 89
spec 8997 1 1776
= 5 252
imp 9001 89
= 330 309
imp 9003 89
all 9004
imp 9005 89
= 395 8125
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
imp 8124 9011
imp 9012 89
= 127 8125
imp 9014 89
all 9015
imp 9016 89
imp 9017 89
imp 8124 9018
imp 9019 89
imp 9013 9020
imp 9006 9021
= 252 7470
imp 9023 89
all 9024
imp 9025 89
imp 9026 89
imp 7468 9027
imp 9028 89
imp 8880 9029
imp 1445 9030
all 9031
spec 9032 5 1776
spec 9022 1 9033
mp 399 9034 1776
* 329 1509
s 9036
= 7 9037
imp 9038 89
all 9039
imp 9040 89
* 1 9037
+ 9042 5
= 1949 9043
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
imp 9041 9048
imp 9049 89
imp 9050 9013
imp 9006 9051
imp 7524 8880
imp 1445 9053
all 9054
spec 9055 5 1776
spec 9052 1 9056
mp 399 9057 1776
mp 7477 9058 1776
mp 8561 9035 9059
intro 9060
= 25 395
imp 9062 89
all 9063
imp 9064 89
spec 7620 252 7621
spec 7627 252 7628
mp 752 9067 1776
mp 9065 9066 9068
mp 9002 9069 1776
mp 399 9061 9070
mp 8448 1776 9071
intro 9072
* 6 400
s 9074
= 169 9075
imp 9076 89
all 9077
imp 9078 89
* 1 9075
+ 9080 17
= 127 9081
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
imp 9079 9086
imp 9087 89
subst 5418 5 252 1776 5420
* 748 511
s 9090
= 7 9091
imp 9092 89
all 9093
imp 9094 89
* 1 9091
+ 9096 5
= 1509 9097
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
imp 9095 9102
imp 9103 89
* 2897 400
s 9105
= 7 9106
imp 9107 89
all 9108
imp 9109 89
* 1 9106
+ 9111 5
= 127 9112
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
imp 9110 9117
imp 9118 89
= 563 9091
imp 9120 89
all 9121
imp 9122 89
+ 9096 127
= 1509 9124
imp 9125 89
all 9126
imp 9127 89
imp 9128 89
imp 9123 9129
imp 9130 89
* 2897 1509
s 9132
= 1557 9133
imp 9134 89
all 9135
imp 9136 89
* 1 9133
+ 9138 252
= 1949 9139
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
imp 9137 9144
imp 9145 89
= 7 9133
imp 9147 89
all 9148
imp 9149 89
+ 9138 5
= 1949 9151
imp 9152 89
all 9153
imp 9154 89
imp 9155 89
imp 9150 9156
imp 9157 89
imp 9158 6045
imp 9146 9159
* 3008 1949
s 9161
= 169 9162
imp 9163 89
all 9164
imp 9165 89
* 1 9162
+ 9167 17
= 2036 9168
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
imp 9166 9173
imp 9174 89
= 7 9162
imp 9176 89
all 9177
imp 9178 89
+ 9167 5
= 2036 9180
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
imp 9179 9185
imp 9186 89
imp 9187 104
imp 9175 9188
all 9189
* 329 2036
s 9191
= 169 9192
imp 9193 89
all 9194
imp 9195 89
* 1 9192
+ 9197 17
= 2973 9198
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
imp 9196 9203
imp 9204 89
= 7 9192
imp 9206 89
all 9207
imp 9208 89
+ 9197 5
= 2973 9210
imp 9211 89
all 9212
imp 9213 89
imp 9214 89
imp 9209 9215
imp 9216 89
imp 9217 104
imp 9205 9218
all 9219
all 9220
= 3066 664
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
imp 662 9226
imp 9227 89
= 3066 676
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
imp 675 9233
imp 9234 89
imp 9235 104
imp 9228 9236
all 9237
all 9238
all 9239
spec 689 511 1776
spec 9240 400 9241
spec 9221 252 9242
spec 9190 112 9243
spec 9160 1 9244
mp 9131 9245 1776
mp 9104 9246 1776
subst 9119 112 1 9247 1776
intro 9248
* 6 1509
s 9250
= 169 9251
imp 9252 89
all 9253
imp 9254 89
* 1 9251
+ 9256 17
= 1949 9257
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
imp 9255 9262
imp 9263 89
= 1 395
refl 252
law 9266
subst 9265 252 5 9089 9267
subst 9264 5 252 9268 1776
mp 9104 9249 9269
subst 9088 252 5 9089 9270
mp 8448 1776 9271
intro 9272
mp 9002 9073 9273
intro 9274
dne 9275
intro 9276
intro 9277
gen 9278
gen 9279
mp 8783 9000 9280
intro 9281
intro 9282
mp 8805 1776 1776
intro 9284
intro 9285
mp 8807 1776 9286
intro 9287
dne 9288
mp 8805 9283 9289
intro 9290
mp 8801 1776 1776
intro 9292
intro 9293
mp 8807 1776 9294
intro 9295
dne 9296
mp 8801 9291 9297
intro 9298
mp 8808 9299 1776
mp 8999 1776 9300
intro 9301
gen 9302
mp 8810 8992 9303
intro 9304
dne 9305
mp 8786 1776 9306
intro 9307
gen 9308
mp 8762 8779 9309
intro 9310
dne 9311
mp 8760 1776 9312
intro 9313
gen 9314
mp 8687 8749 9315
intro 9316
dne 9317
intro 9318
= 25 168
imp 9320 89
all 9321
imp 9322 89
imp 186 108
imp 9323 9324
spec 124 193 6973
spec 9325 17 9326
spec 102 1 1776
mp 102 9327 9328
mp 1000 9329 1776
mp 451 9319 9330
intro 9331
intro 9332
gen 9333
mp 8707 8748 9334
mp 8690 8694 9335
intro 9336
intro 9337
intro 9338
gen 9339
gen 9340
gen 9341
gen 9342
mp 1146 8677 9343
intro 9344
mp 248 1776 1776
intro 9346
intro 9347
mp 250 1776 9348
intro 9349
dne 9350
+ 5 243
= 9352 127
spec 3554 243 1776
* 5 658
+ 17 9355
= 9356 1
= 1 252
refl 127
law 9359
subst 9358 127 244 1776 9360
= 25 42
spec 15 5 1776
spec 9362 243 9363
subst 9357 244 127 9361 9364
mp 9353 9354 9365
intro 9366
mp 3556 1776 9367
intro 9368
gen 9369
mp 247 9351 9370
intro 9371
dne 9372
intro 9373
gen 9374
gen 9375
gen 9376
gen 9377
mp 1113 9345 9378
intro 9379
* 6 252
s 9381
* 9382 1
* 8788 17
s 9384
= 9383 9385
imp 9386 89
all 9387
imp 9388 89
imp 2315 9389
all 9390
imp 9391 89
all 9392
imp 204 949
imp 308 9394
all 9395
* 6 395
s 9397
* 9398 1
* 7398 17
s 9400
= 9399 9401
imp 9402 89
all 9403
imp 9404 89
imp 1000 9405
all 9406
imp 9407 89
all 9408
imp 9409 89
imp 9396 9410
imp 945 9411
spec 1017 17 1776
spec 9412 5 9413
mp 499 9414 1776
mp 1058 9415 1776
= 330 8788
imp 9417 89
all 9418
imp 9419 89
+ 8793 112
= 5 9421
imp 9422 89
all 9423
imp 9424 89
imp 9425 89
imp 9420 9426
imp 9427 89
imp 1161 8448
imp 399 9429
all 9430
all 9431
imp 9432 89
imp 9428 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
* 658 5
s 9439
* 657 252
+ 9441 17
* 9440 9442
+ 252 9443
= 9444 664
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
imp 662 9449
imp 9450 89
* 8819 112
s 9452
* 8818 309
+ 9454 127
* 9453 9455
+ 309 9456
= 9457 1077
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
imp 1075 9462
imp 9463 89
imp 1084 9464
imp 1069 9465
all 9466
all 9467
imp 9468 89
imp 9451 9469
imp 9470 89
s 643
* 237 127
+ 9473 5
* 9472 9474
+ 127 9475
spec 9436 9476 1776
= 25 657
imp 9478 89
all 9479
imp 9480 89
imp 121 7626
spec 175 5 1776
spec 9482 237 9483
= 128 657
imp 9485 89
all 9486
imp 9487 89
= 25 127
imp 9489 89
all 9490
imp 9491 89
= 113 252
imp 9493 89
all 9494
imp 9495 89
imp 3350 121
imp 9496 9497
spec 4320 112 4321
spec 9498 237 9499
mp 9492 9500 1776
+ 7282 1
= 9502 657
imp 9503 89
all 9504
imp 9505 89
= 128 7282
imp 9507 89
all 9508
imp 9509 89
* 51 252
= 1501 9511
imp 9512 89
all 9513
imp 9514 89
+ 9511 1
= 9516 5
imp 9517 89
all 9518
imp 9519 89
imp 9520 3350
imp 9515 9521
= 1937 17
imp 9523 89
all 9524
imp 9525 89
imp 108 4176
imp 9526 9527
all 9528
spec 125 112 1776
spec 9529 7259 9530
spec 9522 237 9531
= 112 7259
imp 6045 3350
spec 110 112 1776
spec 9534 7259 9535
= 1 7282
spec 56 112 1776
refl 7259
law 9539
subst 9537 7259 112 9538 9540
mp 9533 9536 9541
mp 9510 9532 9542
= 128 127
imp 9544 89
all 9545
imp 9546 89
= 304 420
imp 9548 89
all 9549
imp 9550 89
= 9516 421
imp 9552 89
all 9553
imp 9554 89
imp 3350 9555
imp 9551 9556
= 304 531
imp 9558 89
all 9559
imp 9560 89
+ 7297 1
= 9562 532
imp 9563 89
all 9564
imp 9565 89
imp 108 9566
imp 9561 9567
all 9568
= 9562 148
imp 9570 89
all 9571
imp 9572 89
imp 108 9573
imp 499 9574
all 9575
all 9576
spec 157 51 1776
spec 9577 168 9578
spec 9569 112 9579
spec 9557 112 9580
spec 483 17 1776
mp 6599 9581 9582
spec 92 112 1776
mp 9547 9583 9584
mp 9506 9543 9585
mp 9488 9501 9586
mp 9481 9484 9587
mp 662 1776 9588
* 1 9474
+ 9590 127
* 9591 238
+ 9592 5
= 9476 9593
spec 9446 9591 1776
s 1032
* 9596 9442
+ 252 9597
* 1 9442
+ 9599 252
* 9600 658
+ 9601 17
= 9598 9602
* 8788 1
s 9604
* 8787 395
+ 9606 5
* 9605 9607
+ 395 9608
* 1 9607
+ 9610 395
* 9611 8788
+ 9612 5
= 9609 9613
all 9614
* 8819 1
s 9616
* 8818 17
+ 9618 5
* 9617 9619
+ 17 9620
* 1 9619
+ 9622 17
* 9623 8819
+ 9624 5
= 9621 9625
all 9626
all 9627
spec 1030 237 1776
spec 9628 127 9629
spec 9615 5 9630
spec 9603 1 9631
mp 9594 9595 9632
intro 9633
mp 9448 9589 9634
intro 9635
mp 9451 1776 9636
* 1071 1
= 9638 9456
imp 9639 89
all 9640
imp 9641 89
* 7962 1
= 9643 5
imp 9644 89
all 9645
imp 9646 89
+ 400 5
= 9648 7999
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
imp 7998 9653
imp 9654 89
imp 9647 9655
imp 8006 9656
+ 9606 112
* 9385 9658
= 169 8008
imp 9660 89
all 9661
imp 9662 89
+ 8013 17
= 511 9664
imp 9665 89
all 9666
imp 9667 89
imp 9668 89
imp 9663 9669
imp 9670 89
* 8008 1
= 9672 5
imp 9673 89
all 9674
imp 9675 89
+ 511 5
= 9677 9664
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
imp 9663 9682
imp 9683 89
imp 9676 9684
imp 9671 9685
all 9686
= 169 8569
imp 9688 89
all 9689
imp 9690 89
+ 8574 17
= 1509 9692
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
imp 9691 9697
imp 9698 89
* 8569 1
= 9700 5
imp 9701 89
all 9702
imp 9703 89
+ 1509 5
= 9705 9692
imp 9706 89
all 9707
imp 9708 89
imp 9709 89
imp 9691 9710
imp 9711 89
imp 9704 9712
imp 9699 9713
all 9714
all 9715
= 1949 664
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
imp 662 9721
imp 9722 89
+ 1949 5
= 9724 664
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
imp 662 9729
imp 9730 89
imp 1036 9731
imp 9723 9732
all 9733
all 9734
all 9735
spec 1050 395 1776
spec 9736 252 9737
spec 9716 5 9738
spec 9687 1 9739
spec 9657 9659 9740
mp 1084 9741 1776
= 9638 9453
imp 9743 89
all 9744
imp 9745 89
* 748 309
s 9747
* 9748 127
s 9749
= 9643 9750
imp 9751 89
all 9752
imp 9753 89
* 9750 5
= 9643 9755
imp 9756 89
all 9757
imp 9758 89
imp 9754 9759
= 9672 17
imp 9761 89
all 9762
imp 9763 89
= 9672 69
imp 9765 89
all 9766
imp 9767 89
imp 9764 9768
all 9769
spec 893 9382 1776
spec 9770 9385 9771
spec 9760 9658 9772
* 6 309
s 9774
* 9775 1
= 9776 9750
imp 9777 89
all 9778
imp 9779 89
imp 4181 9780
spec 9781 5 1776
mp 1069 9782 1776
mp 9746 9773 9783
mp 9642 9742 9784
intro 9785
intro 9786
gen 9787
gen 9788
mp 9468 9637 9789
intro 9790
mp 9471 9477 9791
intro 9792
mp 9438 1776 9793
intro 9794
gen 9795
mp 9393 9416 9796
intro 9797
dne 9798
intro 9799
intro 9800
intro 9801
gen 9802
gen 9803
gen 9804
gen 9805
mp 1108 9380 9806
intro 9807
mp 662 1776 1776
intro 9809
intro 9810
mp 670 1776 9811
intro 9812
dne 9813
mp 662 1776 9814
mp 668 1776 1776
intro 9816
intro 9817
mp 670 1776 9818
intro 9819
dne 9820
+ 395 17
= 9822 9421
imp 9823 89
all 9824
imp 9825 89
= 9604 17
imp 9827 89
all 9828
+ 309 112
+ 8824 127
= 9830 9831
imp 9832 89
all 9833
imp 9834 89
* 8 8788
+ 9836 112
= 9822 9837
spec 9833 8 1776
* 18 8819
+ 9840 127
= 5531 9841
* 5 8788
+ 9843 112
= 1 309
refl 395
law 9846
subst 9845 395 9844 1776 9847
* 17 8819
+ 9849 127
+ 9850 1
= 9851 9841
* 8819 5
= 1 9853
refl 9604
law 9855
subst 9854 9604 17 1776 9856
subst 6048 17 9604 9857 6056
+ 9850 9853
= 9859 1
* 127 252
* 1 9861
* 5 9861
+ 253 112
+ 9863 9864
+ 5 9865
+ 3710 9866
+ 9862 9867
+ 1 9868
= 1 9841
= 9841 1
+ 9863 253
+ 5 9872
+ 3710 9873
+ 9862 9874
+ 1 9875
+ 9876 112
* 252 395
* 5 9878
* 17 9878
+ 9880 6046
+ 17 9881
+ 691 9882
+ 9879 9883
+ 5 9884
+ 9885 127
= 9886 1
+ 9875 112
+ 1 9888
+ 9884 127
+ 5 9890
= 9891 8
= 9890 1
+ 9874 112
+ 9862 9894
+ 9883 127
+ 9879 9896
+ 9879 1
= 9897 9898
= 9896 1
+ 9873 112
+ 3710 9901
+ 9882 127
+ 691 9903
= 9904 3686
= 9903 1
+ 9872 112
+ 5 9907
+ 9881 127
+ 17 9909
= 9910 25
+ 9881 1
+ 6046 1
+ 9880 9913
= 9912 9914
* 395 309
* 112 9916
+ 9917 5
+ 9918 1
+ 9917 8
= 9919 9920
all 9921
spec 23 9863 1776
spec 9922 253 9923
spec 9915 112 9924
refl 9908
law 9926
subst 9911 9907 9865 9925 9927
+ 9882 1
+ 17 9912
= 9929 9930
+ 112 8
= 159 9932
all 9933
spec 23 5 1776
spec 9934 9872 9935
spec 9931 112 9936
subst 9906 9908 9866 9928 9937
refl 9902
law 9939
subst 9905 9901 9866 9938 9940
+ 9883 1
+ 691 9929
= 9942 9943
+ 3691 5
+ 9945 1
+ 3691 8
= 9946 9947
all 9948
spec 23 3710 1776
spec 9949 9873 9950
spec 9944 112 9951
subst 9900 9902 9867 9941 9952
refl 9895
law 9954
subst 9899 9894 9867 9953 9955
+ 9884 1
+ 9879 9942
= 9957 9958
* 17 9916
+ 9960 5
+ 9961 1
+ 9960 8
= 9962 9963
all 9964
spec 23 9862 1776
spec 9965 9874 9966
spec 9959 112 9967
subst 9893 9895 9868 9956 9968
refl 9889
law 9970
subst 9892 9888 9868 9969 9971
+ 9885 1
+ 5 9957
= 9973 9974
spec 23 1 1776
spec 22 9875 9976
spec 9975 112 9977
subst 9887 9889 9869 9972 9978
+ 1 127
= 9841 9980
= 9840 1
+ 9861 252
+ 51 9983
* 13 9984
+ 5 17
+ 9878 395
+ 51 9987
* 9986 9988
= 9989 1
+ 9862 3710
+ 1 9991
+ 9992 9873
+ 9879 691
+ 5 9994
+ 9995 9882
= 9996 1
+ 9991 9873
+ 1 9998
+ 9994 9882
+ 5 10000
= 10001 8
+ 9994 1
+ 9879 3686
= 10003 10004
spec 9965 3710 9966
spec 10005 9873 10006
refl 9999
law 10008
subst 10002 9998 9875 10007 10009
+ 9995 1
+ 5 10003
= 10011 10012
spec 22 9991 9976
spec 10013 9873 10014
subst 9997 9999 9876 10010 10015
* 1 9984
* 5 9984
+ 10017 10018
* 5 9988
* 17 9988
+ 10020 10021
= 10022 1
+ 9992 10018
+ 9995 10021
= 10025 10011
= 10021 1
* 5 9983
+ 2734 10028
* 17 9987
+ 2744 10030
= 10031 1
+ 5 10028
+ 17 10030
= 10034 25
+ 9878 1
* 17 10036
+ 9880 70
= 10037 10038
* 112 8
+ 148 882
= 10040 10041
all 10042
spec 74 5 1776
spec 10043 9861 10044
spec 10039 252 10045
refl 10033
law 10047
subst 10035 10028 9872 10046 10048
+ 1 10030
= 10031 10050
refl 10029
law 10052
subst 10051 2734 5 5213 10053
subst 10032 10033 9873 10049 10054
* 17 304
+ 2744 70
= 10056 10057
spec 10043 51 10044
spec 10058 9983 10059
subst 10027 10029 9873 10055 10060
refl 10024
law 10062
subst 10026 10018 9873 10061 10063
+ 1 10021
= 10022 10065
= 10020 1
* 1 9983
+ 52 10068
* 5 9987
+ 2734 10070
= 10071 1
+ 1 10068
+ 5 10070
= 10074 8
* 5 10036
+ 9879 59
= 10076 10077
spec 74 1 1776
spec 73 9861 10079
spec 10078 252 10080
refl 10073
law 10082
subst 10075 10068 9991 10081 10083
+ 1 10070
= 10071 10085
refl 10069
law 10087
subst 10086 52 1 2792 10088
subst 10072 10073 9992 10084 10089
* 5 304
+ 2734 59
= 10091 10092
spec 73 51 10079
spec 10093 9983 10094
subst 10067 10069 9992 10090 10095
refl 10019
law 10097
subst 10066 10017 9992 10096 10098
subst 10023 10024 9993 10064 10099
* 9986 1
+ 59 70
= 10101 10102
spec 80 1 1776
spec 79 5 10104
spec 10103 9984 10105
subst 9990 10019 9993 10100 10106
subst 9990 9993 9876 10016 10107
* 13 8788
* 9986 8819
= 10110 10101
= 8819 1
+ 9983 51
+ 9987 51
= 10114 1
+ 51 252
+ 9861 10116
+ 9878 304
+ 51 10036
= 10118 10119
+ 9916 8
+ 9916 1
+ 5 10122
= 10121 10123
all 10124
spec 34 9861 1776
spec 10125 51 10126
spec 10120 252 10127
+ 9861 5574
+ 395 51
+ 9878 10130
= 10131 10036
+ 1 395
= 1937 10133
spec 15 252 1776
spec 10134 51 10135
refl 10129
law 10137
subst 10132 5574 10116 10136 10138
+ 9987 1
+ 9878 1937
= 10140 10141
+ 9916 5
+ 10143 1
= 10144 10121
all 10145
spec 23 9861 1776
spec 10146 252 10147
spec 10142 51 10148
subst 10115 10129 10117 10139 10149
subst 10115 10117 9984 10128 10150
s 9983
= 1 10114
+ 9983 0
s 10154
+ 9987 0
s 10156
= 10157 193
add0 9983
law 10159
refl 10155
law 10161
subst 10158 10154 9983 10160 10162
addS 9983 0
law 10164
subst 10115 10155 10152 10163 10165
refl 10113
law 10167
subst 10153 10113 10152 10166 10168
= 8819 193
= 8818 1
* 5560 252
* 10116 395
= 10173 1
+ 252 9861
spec 10134 9861 10135
+ 9511 9861
* 51 395
+ 10178 9878
+ 1 9878
= 10179 10180
spec 56 252 1776
refl 10177
law 10183
subst 10181 9511 252 10182 10184
* 10116 1
+ 55 4632
= 10186 10187
+ 51 5
* 10189 1
+ 55 59
= 10190 10191
all 10192
spec 80 51 1776
spec 10193 127 10194
spec 10188 252 10195
subst 10174 10177 10175 10185 10196
subst 10174 10175 9983 10176 10197
= 8818 5299
= 531 1
= 1 5574
= 5574 1
+ 127 0
s 10203
= 5138 193
add0 127
law 10206
refl 10204
law 10208
subst 10205 10203 127 10207 10209
addS 127 0
law 10211
subst 10202 10204 420 10210 10212
refl 5572
law 10214
subst 10201 5572 420 10213 10215
subst 10200 5572 5560 5577 10216
refl 8787
law 10218
subst 10199 420 5560 10217 10219
subst 10171 10172 9983 10198 10220
refl 8788
law 10222
subst 10170 8787 9983 10221 10223
subst 10112 10152 10113 10169 10224
subst 10112 10113 9984 10151 10225
refl 10109
law 10227
subst 10111 8788 9984 10226 10228
= 9840 8824
spec 9362 1 9363
refl 9836
law 10232
subst 10230 8 13 10231 10233
subst 9982 10109 9985 10229 10234
subst 9982 9985 9876 10108 10235
refl 9837
law 10237
subst 9981 9836 9876 10236 10238
subst 9871 9877 9869 9979 10239
subst 9870 9837 9869 10240 10238
+ 9866 9992
+ 6046 127
+ 9880 10243
+ 17 10244
+ 10245 9995
= 10246 1
+ 3710 9865
+ 9862 10248
+ 1 10249
+ 5 10250
+ 691 10244
+ 9879 10252
+ 5 10253
+ 17 10254
= 10255 1
+ 5 10249
+ 1 10257
+ 17 10253
+ 5 10259
= 10260 8
= 10259 1
+ 5 10248
+ 9862 10263
+ 17 10252
+ 9879 10265
= 10266 9898
+ 17 3686
+ 691 25
= 10268 10269
+ 5 113
= 9932 10271
all 10272
spec 34 5 1776
spec 10273 3710 10274
spec 10270 9865 10275
refl 10264
law 10277
subst 10267 10263 9867 10276 10278
+ 17 9898
+ 9879 25
= 10280 10281
spec 10273 9862 10274
spec 10282 10248 10283
subst 10262 10264 9868 10279 10284
refl 10258
law 10286
subst 10261 10257 9868 10285 10287
spec 10273 1 10274
spec 32 10249 10289
subst 10256 10258 9869 10288 10290
+ 9865 9992
+ 5 10292
+ 10244 9995
+ 17 10294
= 10295 25
= 10294 1
+ 3710 9864
+ 9862 10298
+ 1 10299
+ 9863 10300
+ 691 10243
+ 9879 10302
+ 5 10303
+ 9880 10304
= 10305 1
+ 9863 10299
+ 1 10307
+ 9880 10303
+ 5 10309
= 10310 8
= 10309 1
+ 9863 10298
+ 9862 10313
+ 9880 10302
+ 9879 10315
= 10316 9898
+ 9880 3686
+ 9880 1
+ 691 10319
= 10318 10320
+ 9917 1
+ 5 10322
= 9920 10323
all 10324
spec 34 9863 1776
spec 10325 3710 10326
spec 10321 9864 10327
refl 10314
law 10329
subst 10317 10313 10248 10328 10330
+ 9880 9898
+ 9879 10319
= 10332 10333
spec 10325 9862 10326
spec 10334 10298 10335
subst 10312 10314 10249 10331 10336
refl 10308
law 10338
subst 10311 10307 10249 10337 10339
+ 9880 8
+ 5 10319
= 10341 10342
spec 10325 1 10326
spec 10343 10299 10344
subst 10306 10308 10250 10340 10345
+ 9864 9992
+ 9863 10347
+ 10243 9995
+ 9880 10349
= 10350 10319
= 10349 1
+ 3710 112
+ 9862 10353
+ 1 10354
+ 253 10355
+ 691 127
+ 9879 10357
+ 5 10358
+ 6046 10359
= 10360 1
+ 253 10354
+ 1 10362
+ 6046 10358
+ 5 10364
= 10365 8
= 10364 1
+ 253 10353
+ 9862 10368
+ 6046 10357
+ 9879 10370
= 10371 9898
+ 6046 3686
+ 691 9913
= 10373 10374
+ 6196 8
+ 6196 1
+ 5 10377
= 10376 10378
all 10379
spec 34 253 1776
spec 10380 3710 10381
spec 10375 112 10382
refl 10369
law 10384
subst 10372 10368 10298 10383 10385
+ 6046 9898
+ 9879 9913
= 10387 10388
spec 10380 9862 10381
spec 10389 10353 10390
subst 10367 10369 10299 10386 10391
refl 10363
law 10393
subst 10366 10362 10299 10392 10394
+ 6046 8
+ 5 9913
= 10396 10397
spec 10380 1 10381
spec 10398 10354 10399
subst 10361 10363 10300 10395 10400
+ 112 9992
+ 253 10402
+ 127 9995
+ 6046 10404
= 10405 9913
= 10404 1
+ 112 9991
+ 1 10408
+ 127 9994
+ 5 10410
= 10411 8
= 10410 1
+ 112 3710
+ 9862 10414
+ 127 691
+ 9879 10416
= 10417 9898
= 128 9980
spec 15 112 1776
spec 10419 3710 10420
refl 10415
law 10422
subst 10418 10414 10353 10421 10423
+ 127 9898
+ 9879 128
= 10425 10426
+ 252 8
+ 5 1501
= 10428 10429
all 10430
spec 34 112 1776
spec 10431 9862 10432
spec 10427 3710 10433
subst 10413 10415 10354 10424 10434
refl 10409
law 10436
subst 10412 10408 10354 10435 10437
spec 10431 1 10432
spec 5567 9991 10439
subst 10407 10409 10355 10438 10440
refl 10403
law 10442
subst 10406 10402 10355 10441 10443
+ 10243 1
+ 6046 128
= 10445 10446
+ 6196 5
+ 10448 1
= 10449 10376
all 10450
spec 23 253 1776
spec 10451 112 10452
spec 10447 9992 10453
subst 10352 10403 10356 10444 10454
subst 10352 10356 10300 10401 10455
refl 10348
law 10457
subst 10351 10347 10300 10456 10458
+ 10244 1
+ 9880 10445
= 10460 10461
spec 9922 9864 9923
spec 10462 9992 10463
subst 10297 10348 10301 10459 10464
subst 10297 10301 10250 10346 10465
refl 10293
law 10467
subst 10296 10292 10250 10466 10468
+ 10245 1
+ 17 10460
= 10470 10471
spec 9934 9865 9935
spec 10472 9992 10473
subst 10247 10293 10251 10469 10474
subst 10247 10251 9869 10291 10475
+ 9866 9604
+ 10245 9853
= 10478 10470
= 9853 1
* 9984 1
* 9988 5
= 10482 1
* 9983 1
+ 55 10484
* 9987 5
+ 218 10486
= 10487 1
+ 1 10484
+ 5 10486
= 10490 8
= 10486 1
* 9861 1
+ 10493 4632
* 9878 5
* 395 5
+ 10495 10496
= 10497 1
+ 9862 4632
+ 9879 10496
= 10500 9898
* 395 1
= 10502 5299
spec 66 252 1776
spec 10503 1 10504
refl 10499
law 10506
subst 10501 4632 3710 10505 10507
+ 1 10496
= 10497 10509
= 10495 1
* 127 3710
* 252 691
= 10513 1
* 5436 252
* 253 1
* 5 4632
= 10516 10517
spec 85 127 5432
spec 10518 252 10519
* 4627 252
* 5447 395
= 10522 5299
= 4632 3710
spec 66 127 1776
spec 10524 1 10525
refl 10521
law 10527
subst 10523 4627 5436 10526 10528
= 1 10522
* 10496 1
* 395 59
= 10531 10532
all 10533
spec 86 127 1776
spec 10534 1 10535
spec 5450 252 10536
subst 10530 10521 10512 10537 10528
subst 10514 10521 10515 10529 10538
subst 10514 10515 9862 10520 10539
* 127 4632
* 252 10496
= 10542 4632
refl 10541
law 10544
subst 10543 4632 3710 10505 10545
* 9878 1
* 252 10502
= 10547 10548
spec 10534 252 10535
spec 10549 1 10550
subst 10511 10541 10512 10546 10551
subst 10511 10512 9862 10540 10552
refl 10494
law 10554
subst 10510 10493 9862 10553 10555
subst 10498 10499 9991 10508 10556
* 9987 1
+ 10547 10502
= 10558 10559
* 10143 1
* 9916 1
+ 10562 59
= 10561 10563
all 10564
spec 80 9861 1776
spec 10565 252 10566
spec 10560 1 10567
subst 10492 10494 9991 10557 10568
refl 10489
law 10570
subst 10491 10484 9991 10569 10571
+ 1 10486
= 10487 10573
refl 10485
law 10575
subst 10574 55 1 4089 10576
subst 10488 10489 9992 10572 10577
* 9988 1
+ 55 10558
= 10579 10580
spec 10193 9983 10194
spec 10581 1 10582
subst 10483 10485 9992 10578 10583
= 9853 64
subst 10585 8788 9984 10226 9856
subst 10480 10481 9992 10584 10586
refl 10477
law 10588
subst 10479 9604 9992 10587 10589
+ 1 9853
= 9859 10591
= 9850 1
= 9850 9980
= 9849 1
= 9849 70
refl 9843
law 10597
subst 10596 8788 9984 10226 10598
subst 10595 10018 9873 10061 10599
refl 9844
law 10601
subst 10594 9843 9873 10600 10602
subst 10593 9901 9866 9938 10603
+ 9844 9604
refl 10605
law 10606
subst 10592 9844 9866 10604 10607
subst 9860 10477 10242 10590 10608
subst 9860 10242 9869 10476 10609
subst 9860 9869 9837 10241 10610
subst 9852 9604 17 9858 10611
subst 9842 9844 395 9848 10612
mp 9838 9839 10613
intro 10614
mp 9835 1776 10615
intro 10616
gen 10617
mp 9829 1776 10618
intro 10619
dne 10620
mp 9826 1776 10621
intro 10622
gen 10623
mp 667 9821 10624
intro 10625
dne 10626
mp 1041 9815 10627
intro 10628
intro 10629
intro 10630
gen 10631
gen 10632
gen 10633
gen 10634
gen 10635
mp 1051 9808 10636
intro 10637
+ 5134 17
* 422 10639
+ 112 10640
= 10641 1
* 1 355
* 17 112
* 1 10644
* 17 1702
* 1 10646
+ 17 10644
+ 5 10648
+ 10647 10649
+ 10645 10650
+ 10643 10651
+ 64 10652
* 5 10639
+ 10654 112
* 10655 420
+ 10656 17
= 1 10657
= 10657 1
+ 10647 10648
+ 10645 10660
+ 10643 10661
+ 64 10662
+ 10663 5
* 5 2664
* 5 3494
* 127 127
* 112 10667
* 5 10668
+ 112 3494
+ 10669 10670
+ 10666 10671
+ 10665 10672
+ 1307 10673
+ 10674 17
= 10675 1
+ 10662 5
+ 64 10677
+ 10673 17
+ 1307 10679
+ 1307 1
= 10680 10681
= 10679 1
+ 10661 5
+ 10643 10684
+ 10672 17
+ 10665 10686
+ 10665 1
= 10687 10688
= 10686 1
+ 10660 5
+ 10645 10691
+ 10671 17
+ 10666 10693
+ 10666 1
= 10694 10695
= 10693 1
+ 10648 5
+ 10647 10698
+ 10670 17
+ 10669 10700
+ 10669 1
= 10701 10702
= 10700 1
+ 5 10644
+ 17 10705
+ 112 25
+ 17 113
= 10707 10708
spec 5568 5 5569
spec 10709 10644 10710
+ 10644 5
+ 17 10712
+ 3494 17
+ 112 10714
= 10715 113
+ 3494 1
+ 1 3494
= 10717 10718
spec 15 10644 1776
spec 10719 5 10720
refl 10713
law 10722
subst 10716 10712 10705 10721 10723
+ 10670 1
+ 112 10717
= 10725 10726
spec 5587 10644 5588
spec 10727 5 10728
subst 10704 10713 10706 10724 10729
subst 10704 10706 10649 10711 10730
refl 10699
law 10732
subst 10703 10698 10649 10731 10733
+ 10671 1
+ 10669 10725
= 10735 10736
* 127 2218
* 17 10738
+ 10739 5
+ 10740 1
+ 10739 8
= 10741 10742
all 10743
spec 23 10647 1776
spec 10744 10648 10745
spec 10737 5 10746
subst 10697 10699 10650 10734 10747
refl 10692
law 10749
subst 10696 10691 10650 10748 10750
+ 10672 1
+ 10666 10735
= 10752 10753
* 17 9861
+ 10755 5
+ 10756 1
+ 10755 8
= 10757 10758
all 10759
spec 23 10645 1776
spec 10760 10660 10761
spec 10754 5 10762
subst 10690 10692 10651 10751 10763
refl 10685
law 10765
subst 10689 10684 10651 10764 10766
+ 10673 1
+ 10665 10752
= 10768 10769
* 17 1219
+ 10771 5
+ 10772 1
+ 10771 8
= 10773 10774
all 10775
spec 23 10643 1776
spec 10776 10661 10777
spec 10770 5 10778
subst 10683 10685 10652 10767 10779
refl 10678
law 10781
subst 10682 10677 10652 10780 10782
+ 10674 1
+ 1307 10768
= 10784 10785
+ 10712 1
+ 10644 8
= 10787 10788
all 10789
spec 23 64 1776
spec 10790 10662 10791
spec 10786 5 10792
subst 10676 10678 10653 10783 10793
= 10657 42
= 10656 1
+ 10645 17
+ 64 10797
* 10798 5504
+ 10666 112
+ 1307 10800
* 10801 5560
= 10802 1
+ 64 10643
+ 10804 10661
+ 1307 10665
+ 10806 1
+ 1307 10688
= 10807 10808
spec 10790 10643 10791
spec 10809 10661 10810
* 64 5504
* 10797 5504
+ 10812 10813
* 1307 5560
* 10800 5560
+ 10815 10816
= 10817 1
+ 10804 10813
+ 10806 10816
= 10820 10807
= 10816 1
+ 10645 10647
+ 10823 10648
+ 10666 10669
+ 10825 1
+ 10666 10702
= 10826 10827
spec 10760 10647 10761
spec 10828 10648 10829
* 10645 5504
* 17 5504
+ 10831 10832
* 10666 5560
* 112 5560
+ 10834 10835
= 10836 1
+ 10823 10832
+ 10825 10835
= 10839 10826
= 10835 1
+ 2744 10644
* 112 51
+ 10843 3494
= 10844 10718
spec 53 17 1776
refl 10842
law 10847
subst 10845 2744 17 10846 10848
* 112 304
+ 10843 882
= 10850 10851
* 127 8
+ 4702 4627
= 10853 10854
all 10855
spec 74 17 1776
spec 10856 51 10857
spec 10852 112 10858
subst 10841 10842 10648 10849 10859
refl 10838
law 10861
subst 10840 10832 10648 10860 10862
+ 1 10835
= 10836 10864
= 10834 1
* 10645 51
* 10645 112
+ 10867 10868
* 10666 51
* 10666 127
+ 10870 10871
= 10872 1
+ 10645 10868
+ 10666 10871
= 10875 10695
= 10871 1
* 10644 112
* 1 10878
* 3494 127
* 5 10880
= 10881 59
* 3494 1
* 112 4627
= 10883 10884
all 5446
spec 86 17 1776
spec 10886 112 10887
spec 10885 112 10888
refl 10879
law 10890
subst 10882 10878 10646 10889 10891
* 10666 1
* 5 10883
= 10893 10894
spec 85 10644 5432
spec 10895 112 10896
subst 10877 10879 10647 10892 10897
refl 10874
law 10899
subst 10876 10868 10647 10898 10900
+ 1 10871
= 10872 10902
spec 53 10645 1776
refl 10869
law 10905
subst 10903 10867 10645 10904 10906
subst 10873 10874 10823 10901 10907
* 10666 304
+ 10870 10893
= 10909 10910
* 10755 8
* 10755 5
* 10755 1
+ 10913 10914
= 10912 10915
all 10916
spec 74 10645 1776
spec 10917 51 10918
spec 10911 112 10919
subst 10866 10869 10823 10908 10920
refl 10833
law 10922
subst 10865 10831 10823 10921 10923
subst 10837 10838 10824 10863 10924
* 10800 1
+ 10893 882
= 10926 10927
* 10756 1
+ 10914 59
= 10929 10930
all 10931
spec 80 10645 1776
spec 10932 17 10933
spec 10928 5504 10934
subst 10822 10833 10824 10925 10935
subst 10822 10824 10661 10830 10936
refl 10819
law 10938
subst 10821 10813 10661 10937 10939
+ 1 10816
= 10817 10941
= 10815 1
* 64 51
* 64 112
+ 10944 10945
* 1307 51
* 1307 127
+ 10947 10948
= 10949 1
+ 64 10945
+ 1307 10948
= 10952 10681
* 1307 1
* 5 70
= 10954 10955
spec 85 5 5432
spec 10956 112 10957
refl 10951
law 10959
subst 10953 10945 10643 10958 10960
+ 1 10948
= 10949 10962
spec 53 64 1776
refl 10946
law 10965
subst 10963 10944 64 10964 10966
subst 10950 10951 10804 10961 10967
* 1307 304
+ 10947 10954
= 10969 10970
* 10644 8
* 10644 5
* 10644 1
+ 10973 10974
= 10972 10975
all 10976
spec 74 64 1776
spec 10977 51 10978
spec 10971 112 10979
subst 10943 10946 10804 10968 10980
refl 10814
law 10982
subst 10942 10812 10804 10981 10983
subst 10818 10819 10805 10940 10984
* 10801 1
+ 10954 10926
= 10986 10987
* 10712 1
+ 10974 59
= 10989 10990
all 10991
spec 80 64 1776
spec 10992 10797 10993
spec 10988 5504 10994
subst 10803 10814 10805 10985 10995
subst 10803 10805 10663 10811 10996
* 10798 329
* 10801 420
= 10999 10986
= 420 1
spec 10419 51 10420
= 1 5572
= 5572 1
= 10204 193
add0 112
law 11006
refl 5539
law 11008
subst 11005 5246 112 11007 11009
addS 112 0
law 11011
subst 11004 5539 329 11010 11012
refl 5535
law 11014
subst 11003 5535 329 11013 11015
subst 11001 5535 5504 11002 11016
refl 10998
law 11018
subst 11000 329 5504 11017 11019
* 1 420
= 10656 11021
= 10655 1
+ 64 10645
+ 11024 17
+ 1307 10666
+ 11026 1
+ 1307 10695
= 11027 11028
spec 10790 10645 10791
spec 11029 17 11030
= 10655 5531
= 10654 1
* 1 10705
* 5 25
+ 1307 59
= 11035 11036
spec 73 5 10079
spec 11037 10644 11038
= 10654 59
= 10639 1
= 10639 42
spec 5437 17 5438
refl 1020
law 11044
subst 11042 934 10644 11043 11045
subst 11041 10712 10705 10721 11046
refl 1023
law 11048
subst 11040 1020 10705 11047 11049
subst 11033 11034 11024 11039 11050
refl 1024
law 11052
subst 11032 1023 11024 11051 11053
subst 11023 11025 10798 11031 11054
refl 1025
law 11056
subst 11022 1024 10798 11055 11057
subst 10796 10998 10799 11020 11058
subst 10796 10799 10663 10997 11059
refl 1026
law 11061
subst 10795 1025 10663 11060 11062
subst 10659 10664 10653 10794 11063
subst 10658 1026 10653 11064 11062
+ 10647 10705
+ 10645 11066
+ 10643 11067
+ 64 11068
+ 17 11069
+ 17 3494
+ 10669 11071
+ 10666 11072
+ 10665 11073
+ 1307 11074
+ 112 11075
= 11076 1
+ 17 11068
+ 64 11078
+ 112 11074
+ 1307 11080
= 11081 10681
= 11080 1
+ 17 11067
+ 10643 11084
+ 112 11073
+ 10665 11086
= 11087 10688
= 11086 1
+ 17 11066
+ 10645 11090
+ 112 11072
+ 10666 11092
= 11093 10695
= 11092 1
+ 10647 10706
+ 112 11071
+ 10669 11097
= 11098 10702
refl 11096
law 11100
subst 11099 10706 10649 10711 11101
+ 112 10702
+ 10669 113
= 11103 11104
spec 5568 10647 5569
spec 11105 10705 11106
subst 11095 11096 10650 11102 11107
refl 11091
law 11109
subst 11094 11090 10650 11108 11110
+ 112 10695
+ 10666 113
= 11112 11113
spec 5568 10645 5569
spec 11114 11066 11115
subst 11089 11091 10651 11111 11116
refl 11085
law 11118
subst 11088 11084 10651 11117 11119
+ 112 10688
+ 10665 113
= 11121 11122
spec 5568 10643 5569
spec 11123 11067 11124
subst 11083 11085 10652 11120 11125
refl 11079
law 11127
subst 11082 11078 10652 11126 11128
+ 112 10681
+ 1307 113
= 11130 11131
spec 5568 64 5569
spec 11132 11068 11133
subst 11077 11079 10653 11129 11134
= 10641 113
= 10640 1
+ 1 798
+ 51 11138
* 11139 10705
+ 5 452
+ 51 11141
* 11142 11071
= 11143 1
+ 10643 10823
+ 64 11145
+ 10705 11146
+ 10665 10825
+ 1307 11148
+ 11071 11149
= 11150 1
+ 10647 10644
+ 10645 11152
+ 10643 11153
+ 64 11154
+ 5 11155
+ 10669 3494
+ 10666 11157
+ 10665 11158
+ 1307 11159
+ 17 11160
= 11161 1
+ 5 11154
+ 64 11163
+ 17 11159
+ 1307 11165
= 11166 10681
= 11165 1
+ 5 11153
+ 10643 11169
+ 17 11158
+ 10665 11171
= 11172 10688
= 11171 1
+ 5 11152
+ 10645 11175
+ 17 11157
+ 10666 11177
= 11178 10695
+ 17 10702
+ 10669 25
= 11180 11181
spec 10273 10647 10274
spec 11182 10644 11183
refl 11176
law 11185
subst 11179 11175 11066 11184 11186
+ 17 10695
+ 10666 25
= 11188 11189
spec 10273 10645 10274
spec 11190 11152 11191
subst 11174 11176 11067 11187 11192
refl 11170
law 11194
subst 11173 11169 11067 11193 11195
+ 17 10688
+ 10665 25
= 11197 11198
spec 10273 10643 10274
spec 11199 11153 11200
subst 11168 11170 11068 11196 11201
refl 11164
law 11203
subst 11167 11163 11068 11202 11204
+ 17 10681
+ 1307 25
= 11206 11207
spec 10273 64 10274
spec 11208 11154 11209
subst 11162 11164 11069 11205 11210
+ 10644 11146
+ 5 11212
+ 3494 11149
+ 17 11214
= 11215 25
= 11214 1
+ 10644 11145
+ 64 11218
+ 3494 11148
+ 1307 11220
= 11221 10681
= 11220 1
+ 10644 10823
+ 10643 11224
+ 3494 10825
+ 10665 11226
= 11227 10688
= 11226 1
+ 10644 10647
+ 10645 11230
+ 3494 10669
+ 10666 11232
= 11233 10695
spec 10719 10647 10720
refl 11231
law 11236
subst 11234 11230 11152 11235 11237
+ 3494 10695
+ 10666 10717
= 11239 11240
+ 9861 8
+ 9861 1
+ 5 11243
= 11242 11244
all 11245
spec 34 10644 1776
spec 11246 10645 11247
spec 11241 10647 11248
subst 11229 11231 11153 11238 11249
refl 11225
law 11251
subst 11228 11224 11153 11250 11252
+ 3494 10688
+ 10665 10717
= 11254 11255
spec 11246 10643 11247
spec 11256 10823 11257
subst 11223 11225 11154 11253 11258
refl 11219
law 11260
subst 11222 11218 11154 11259 11261
+ 3494 10681
+ 1307 10717
= 11263 11264
spec 11246 64 11247
spec 11265 11145 11266
subst 11217 11219 11155 11262 11267
refl 11213
law 11269
subst 11216 11212 11155 11268 11270
+ 11071 1
+ 17 10717
= 11272 11273
spec 9934 10644 9935
spec 11274 11146 11275
subst 11151 11213 11156 11271 11276
subst 11151 11156 11069 11211 11277
* 51 10705
* 11138 10705
+ 11279 11280
* 51 11071
* 11141 11071
+ 11282 11283
= 11284 1
+ 10705 11280
+ 11071 11283
= 11287 11272
= 11283 1
+ 10643 10647
+ 11024 11290
+ 10665 10669
+ 11026 11292
= 11293 1
+ 10645 11290
+ 64 11295
+ 10666 11292
+ 1307 11297
= 11298 10681
+ 10666 10688
+ 10665 10695
= 11300 11301
+ 10755 1
+ 5 11303
= 10758 11304
all 11305
spec 34 10645 1776
spec 11306 10643 11307
spec 11302 10647 11308
refl 11296
law 11310
subst 11299 11295 11145 11309 11311
spec 11029 11290 11030
subst 11294 11296 11146 11312 11313
* 798 10705
+ 11034 11315
* 5 11071
* 452 11071
+ 11317 11318
= 11319 1
+ 11024 11315
+ 11026 11318
= 11322 11027
= 11318 1
* 798 5
* 798 10644
+ 11325 11326
* 452 17
* 452 3494
+ 11328 11329
= 11330 1
+ 10643 11326
+ 10665 11329
= 11333 10688
= 11329 1
* 112 10644
* 1 11336
* 127 3494
* 5 11338
= 11339 59
= 11338 1
* 934 112
* 5134 127
= 11343 5436
refl 11342
law 11345
subst 11344 934 10644 11043 11346
= 1 11343
* 5134 1
* 127 882
= 11349 11350
spec 5451 17 5452
spec 11351 112 11352
subst 11348 11342 11336 11353 11346
subst 11341 11342 10878 11347 11354
subst 11341 10878 10646 10889 11355
refl 11337
law 11357
subst 11340 11336 10646 11356 11358
spec 5431 10644 5433
subst 11335 11337 10647 11359 11360
refl 11332
law 11362
subst 11334 11326 10647 11361 11363
+ 1 11329
= 11330 11365
= 11328 1
* 1 148
* 5 146
= 11369 59
spec 5437 5 5438
refl 11368
law 11372
subst 11370 148 355 11371 11373
spec 5431 5 5433
subst 11367 11368 10643 11374 11375
refl 11327
law 11377
subst 11366 11325 10643 11376 11378
subst 11331 11332 11290 11364 11379
* 452 25
+ 11328 5429
= 11381 11382
* 6739 8
* 6739 5
* 6739 1
+ 11385 11386
= 11384 11387
all 11388
spec 74 798 1776
spec 11389 5 11390
spec 11383 10644 11391
subst 11324 11327 11290 11380 11392
refl 11321
law 11394
subst 11323 11315 11290 11393 11395
+ 1 11318
= 11319 11397
refl 11316
law 11399
subst 11398 11034 11024 11039 11400
subst 11320 11321 11291 11396 11401
* 11141 1
+ 59 5429
= 11403 11404
spec 79 798 10104
spec 11405 10705 11406
subst 11289 11316 11291 11402 11407
subst 11289 11291 11146 11314 11408
refl 11286
law 11410
subst 11288 11280 11146 11409 11411
+ 1 11283
= 11284 11413
= 11282 1
* 51 10644
+ 218 11416
* 51 3494
+ 7297 11418
= 11419 1
+ 5 11416
+ 17 11418
= 11422 25
spec 56 10644 1776
refl 11421
law 11425
subst 11423 11416 10644 11424 11426
+ 1 11418
= 11419 11428
spec 56 5 1776
refl 11417
law 11431
subst 11429 218 5 11430 11432
subst 11420 11421 10705 11427 11433
* 51 25
+ 7297 55
= 11435 11436
* 51 8
+ 218 55
= 11438 11439
all 11440
spec 74 51 1776
spec 11441 5 11442
spec 11437 10644 11443
subst 11415 11417 10705 11434 11444
refl 11281
law 11446
subst 11414 11279 10705 11445 11447
subst 11285 11286 11147 11412 11448
* 11142 1
+ 55 11403
= 11450 11451
spec 10193 11138 10194
spec 11452 10705 11453
subst 11144 11281 11147 11449 11454
subst 11144 11147 11069 11278 11455
* 11139 1020
* 11142 10639
= 11458 11450
refl 11457
law 11460
subst 11459 1020 10705 11047 11461
* 1 10639
= 10640 11463
= 422 1
+ 11138 51
+ 11141 51
= 11467 1
+ 51 798
+ 1 11469
+ 5 304
+ 51 8
= 11471 11472
spec 34 1 1776
spec 33 51 11474
spec 11473 798 11475
+ 798 51
+ 1 11477
+ 452 51
+ 5 11479
= 11480 8
+ 1 452
= 6734 11482
spec 15 798 1776
spec 11483 51 11484
refl 11478
law 11486
subst 11481 11477 11469 11485 11487
+ 11141 1
+ 5 6734
= 11489 11490
spec 22 798 9976
spec 11491 51 11492
subst 11468 11478 11470 11488 11493
subst 11468 11470 11139 11476 11494
s 11138
= 1 11467
+ 11138 0
s 11498
+ 11141 0
s 11500
= 11501 193
add0 11138
law 11503
refl 11499
law 11505
subst 11502 11498 11138 11504 11506
addS 11138 0
law 11508
subst 11468 11499 11496 11507 11509
refl 11466
law 11511
subst 11497 11466 11496 11510 11512
= 422 193
= 421 1
* 5504 1
* 5560 5
= 11517 1
+ 55 882
+ 218 4702
= 11520 1
+ 1 882
+ 5 4702
= 11523 8
refl 11522
law 11525
subst 11524 882 798 5439 11526
+ 1 4702
= 11520 11528
refl 11519
law 11530
subst 11529 55 1 4089 11531
subst 11521 11522 11138 11527 11532
* 5560 1
+ 55 4627
= 11534 11535
spec 10193 112 10194
spec 11536 1 11537
subst 11518 11519 11138 11533 11538
= 421 64
refl 616
law 11541
subst 11540 329 5504 11017 11542
subst 11515 11516 11138 11539 11543
refl 1019
law 11545
subst 11514 616 11138 11544 11546
subst 11465 11496 11466 11513 11547
subst 11465 11466 11139 11495 11548
refl 1021
law 11550
subst 11464 1019 11139 11549 11551
subst 11137 11457 11140 11462 11552
subst 11137 11140 11069 11456 11553
refl 1022
law 11555
subst 11136 1021 11069 11554 11556
subst 10642 11070 10653 11135 11557
subst 10642 10653 1026 11065 11558
gen 11559
gen 11560
gen 11561
gen 11562
mp 1031 10638 11563
intro 11564
imp 1000 9389
all 11566
imp 11567 89
all 11568
imp 11569 89
imp 204 11570
all 11571
spec 11571 1 1776
mp 92 11573 2784
intro 11574
imp 628 9389
all 11576
imp 11577 89
all 11578
imp 11579 89
imp 292 11580
imp 11571 11581
all 11582
= 7 0
imp 11584 89
all 11585
imp 11586 89
imp 11587 1009
all 11588
imp 11589 89
all 11590
imp 11591 89
imp 97 11592
ind 11571
* 6 112
s 11595
* 11596 1
* 238 0
s 11598
= 11597 11599
imp 11600 89
all 11601
imp 11602 89
imp 11587 11603
all 11604
spec 11590 0 1776
spec 181 1 1776
imp 97 186
imp 236 11608
imp 108 2279
imp 1665 11610
all 11611
spec 125 193 1776
spec 11612 0 11613
spec 11609 1 11614
mp 11587 11615 1776
mp 97 11616 4308
mp 180 11607 11617
intro 11618
dne 11619
intro 11620
gen 11621
mp 11605 11606 11622
intro 11623
intro 11624
mp 11593 11594 11625
spec 9325 5 9326
mp 102 11627 9328
mp 292 11628 1776
mp 204 1776 11629
= 7 420
imp 11631 89
all 11632
imp 11633 89
* 8819 17
s 11635
= 9399 11636
imp 11637 89
all 11638
imp 11639 89
imp 11634 11640
all 11641
imp 11642 89
all 11643
imp 11644 89
* 961 5
= 11646 9605
imp 11647 89
all 11648
imp 11649 89
imp 11650 89
all 11651
* 1071 5
= 11653 9617
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
all 11658
imp 11659 89
imp 2315 11660
imp 9547 11661
imp 8817 11662
imp 1487 11663
imp 1983 8863
imp 308 11665
all 11666
* 1148 5
s 9643
= 11668 11669
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
all 11674
imp 11675 89
imp 292 11676
imp 3556 11677
imp 11667 11678
imp 2886 11679
all 11680
= 59 400
imp 11682 89
all 11683
imp 11684 89
imp 562 11685
imp 308 11686
all 11687
* 1180 5
* 8107 1
s 11690
= 11689 11691
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
all 11696
imp 11697 89
imp 292 11698
imp 956 11699
imp 11688 11700
imp 2964 11701
all 11702
all 11703
spec 977 112 1776
spec 11704 17 11705
spec 11681 17 11706
spec 11664 5 11707
mp 945 11708 1776
mp 952 11709 1776
spec 92 17 1776
mp 2771 11710 11711
mp 1201 11712 1776
= 7 531
imp 11714 89
all 11715
imp 11716 89
* 9748 17
s 11718
= 9776 11719
imp 11720 89
all 11721
imp 11722 89
imp 11717 11723
all 11724
imp 11725 89
all 11726
imp 11727 89
= 7 748
imp 11729 89
all 11730
imp 11731 89
* 9075 1
* 9106 17
s 11734
= 11733 11735
imp 11736 89
all 11737
imp 11738 89
imp 11732 11739
all 11740
imp 11741 89
all 11742
imp 11743 89
* 127 11719
+ 11745 17
* 9748 11746
s 11747
= 9776 11748
imp 11749 89
all 11750
imp 11751 89
imp 11717 11752
all 11753
* 17 9605
+ 11755 1
spec 11742 11756 1776
* 1180 1
= 11758 5
imp 11759 89
all 11760
imp 11761 89
s 9853
* 9453 11763
* 112 11763
+ 11765 5
* 8819 11766
s 11767
= 1 11748
* 9748 1
s 11770
* 127 11771
+ 11772 1
* 9748 11773
s 11774
* 9750 11771
= 11775 11776
* 9106 1
s 11778
* 5 11779
+ 11780 1
* 9106 11781
s 11782
* 9106 5
s 11784
* 11785 11779
= 11783 11786
all 11787
spec 988 8819 1776
spec 11788 112 11789
spec 11777 5 11790
refl 11768
law 11792
subst 11769 11768 11764 11791 11793
= 1 127
imp 11795 89
* 9750 11719
= 9776 11797
imp 11798 89
all 11799
imp 11800 89
* 9106 252
s 11802
= 11758 11803
imp 11804 89
all 11805
imp 11806 89
* 11803 5
= 11758 11808
imp 11809 89
all 11810
imp 11811 89
imp 11807 11812
= 9700 17
imp 11814 89
all 11815
imp 11816 89
= 9700 69
imp 11818 89
all 11819
imp 11820 89
imp 11817 11821
all 11822
* 193 395
s 11824
spec 893 11825 1776
spec 11823 9453 11826
spec 11813 11763 11827
= 11733 11803
imp 11829 89
all 11830
imp 11831 89
imp 4181 11832
spec 11833 1 1776
spec 210 1 1776
spec 209 127 11835
spec 896 1 1776
spec 895 127 11837
mp 11717 11838 1776
mp 1556 11836 11839
mp 11796 11840 1776
mp 3355 11834 11841
mp 9780 11828 11842
mp 11801 1776 11843
intro 11844
* 9106 112
s 11846
* 11803 11847
= 11733 11848
imp 11849 89
all 11850
imp 11851 89
subst 3363 1 127 1776 3408
* 748 400
s 11854
* 11855 1
= 11856 5
imp 11857 89
all 11858
imp 11859 89
* 11763 9453
= 1 11797
* 9750 1
* 1 9750
= 11863 11864
spec 66 9453 1776
spec 11865 11763 11866
refl 11764
law 11868
subst 11862 11764 11861 11867 11869
* 8077 1
= 11871 11719
imp 11872 89
all 11873
imp 11874 89
= 11856 11847
imp 11876 89
all 11877
imp 11878 89
* 11847 5
= 11856 11880
imp 11881 89
all 11882
imp 11883 89
imp 11879 11884
* 2897 511
s 11886
* 11887 1
= 11888 17
imp 11889 89
all 11890
imp 11891 89
= 11888 69
imp 11893 89
all 11894
imp 11895 89
imp 11892 11896
all 11897
spec 893 8048 1776
spec 11898 11763 11899
spec 11885 9453 11900
* 8048 17
= 11902 11763
spec 11873 17 1776
mp 11903 11904 1776
intro 11905
mp 11875 11901 11906
subst 11860 11861 11764 11870 11907
subst 11852 127 1 11853 11908
mp 11801 1776 11909
intro 11910
mp 11796 11845 11911
intro 11912
dne 11913
subst 11762 11764 11768 11794 11914
intro 11915
gen 11916
mp 11754 11757 11917
intro 11918
mp 11744 1776 11919
intro 11920
gen 11921
mp 11649 1776 11922
intro 11923
dne 11924
mp 11728 1776 11925
intro 11926
gen 11927
mp 11652 11713 11928
intro 11929
dne 11930
mp 11645 1776 11931
intro 11932
gen 11933
mp 11569 11630 11934
intro 11935
dne 11936
intro 11937
intro 11938
gen 11939
mp 11583 11626 11940
mp 11572 11575 11941
intro 11942
intro 11943
gen 11944
gen 11945
mp 1018 11565 11946
intro 11947
s 148
* 17 11949
+ 11950 5
* 112 11951
s 11952
= 11953 1
* 5 1764
* 1 11955
+ 2683 1307
+ 11956 11957
+ 51 11958
s 934
* 11960 11949
= 1 11961
= 11961 1
+ 51 1307
+ 51 2683
* 11964 11965
+ 51 10644
+ 51 355
* 11967 11968
= 11969 1
+ 11956 1307
+ 11965 11971
* 5 10646
+ 11973 10644
+ 11968 11974
= 11975 1
+ 2683 11971
+ 51 11977
+ 355 11974
+ 51 11979
= 11980 304
+ 11973 1
+ 355 11982
+ 11973 2659
= 11983 11984
+ 2664 8
+ 5 2669
= 11986 11987
all 11988
spec 34 2683 1776
spec 11989 11956 11990
spec 11985 1307 11991
refl 11978
law 11993
subst 11981 11977 11958 11992 11994
+ 11968 1
+ 51 2659
= 11996 11997
+ 10189 1
= 11999 11472
all 12000
spec 23 51 1776
spec 12001 2683 12002
spec 11998 11971 12003
subst 11976 11978 11959 11995 12004
* 51 11965
* 1307 11965
+ 12006 12007
* 51 11968
* 10644 11968
+ 12009 12010
= 12011 1
+ 11965 12007
+ 11968 12010
= 12014 11996
= 12010 1
+ 1307 11956
+ 10644 1
+ 1 10644
= 12018 12019
spec 15 1307 1776
spec 12020 11956 12021
* 1307 2683
+ 10947 12023
* 10644 51
* 10644 355
+ 12025 12026
= 12027 1
+ 1307 12023
+ 10644 12026
= 12030 12018
= 12026 1
* 1 1764
* 5 12033
* 5 1702
* 17 12035
= 12036 1
* 64 1764
spec 10956 1764 10957
* 59 1764
* 69 1702
* 1 1702
= 12041 12042
= 70 2683
spec 66 5 1776
spec 12044 1 12045
refl 12040
law 12047
subst 12043 59 64 12046 12048
= 1 12041
* 148 1
* 112 59
= 12051 12052
all 12053
spec 86 5 1776
spec 12054 1 12055
spec 84 1764 12056
subst 12050 12040 12034 12057 12048
subst 12037 12040 12038 12049 12058
subst 12037 12038 11956 12039 12059
* 17 2683
* 5 12061
* 112 355
* 17 12063
= 12064 70
= 12063 1
* 2683 17
* 355 1
* 5 882
= 12068 12069
spec 85 17 5432
spec 12070 17 12071
* 70 17
* 148 112
= 12074 798
= 882 798
spec 66 17 1776
spec 12076 1 12077
refl 12073
law 12079
subst 12075 70 2683 12078 12080
= 1 12074
spec 10886 1 10887
spec 12053 17 12083
subst 12082 12073 12061 12084 12080
subst 12066 12073 12067 12081 12085
subst 12066 12067 12033 12072 12086
refl 12062
law 12088
subst 12065 12061 12033 12087 12089
* 17 882
= 10974 12091
spec 12054 17 12055
spec 12092 2683 12093
subst 12032 12062 12034 12090 12094
subst 12032 12034 11956 12060 12095
refl 12029
law 12097
subst 12031 12023 11956 12096 12098
+ 1 12026
= 12027 12100
spec 53 1307 1776
refl 12024
law 12103
subst 12101 10947 1307 12102 12104
subst 12028 12029 12017 12099 12105
* 10644 304
+ 12025 10974
= 12107 12108
* 3494 8
* 3494 5
+ 12111 10883
= 12110 12112
all 12113
spec 74 1307 1776
spec 12114 51 12115
spec 12109 2683 12116
subst 12016 12024 12017 12106 12117
subst 12016 12017 11971 12022 12118
refl 12013
law 12120
subst 12015 12007 11971 12119 12121
+ 1 12010
= 12011 12123
= 12009 1
* 51 51
* 51 2683
+ 12126 12127
* 51 355
+ 12126 12129
= 12130 1
+ 51 12127
+ 51 12129
= 12133 304
spec 56 2683 1776
refl 12132
law 12136
subst 12134 12127 2683 12135 12137
+ 1 12129
= 12130 12139
spec 56 51 1776
refl 12128
law 12142
subst 12140 12126 51 12141 12143
subst 12131 12132 11965 12138 12144
* 51 304
+ 12126 55
= 12146 12147
spec 11441 51 11442
spec 12148 2683 12149
subst 12125 12128 11965 12145 12150
refl 12008
law 12152
subst 12124 12006 11965 12151 12153
subst 12012 12013 11972 12122 12154
* 11967 1
+ 55 10974
= 12156 12157
spec 10193 1307 10194
spec 12158 11965 12159
subst 11970 12008 11972 12155 12160
subst 11970 11972 11959 12005 12161
* 11964 979
* 11967 11949
= 12164 12156
= 11949 1
+ 2683 51
+ 1 355
= 2659 12168
spec 15 2683 1776
spec 12169 51 12170
s 2683
+ 355 51
= 1 12173
= 12173 1
+ 2683 0
s 12176
+ 355 0
s 12178
= 12179 193
add0 2683
law 12181
refl 12177
law 12183
subst 12180 12176 2683 12182 12184
addS 2683 0
law 12186
subst 12175 12177 12172 12185 12187
refl 12167
law 12189
subst 12174 12167 12172 12188 12190
= 11949 193
refl 979
law 12193
subst 12192 70 2683 12078 12194
subst 12166 12172 12167 12191 12195
subst 12166 12167 11965 12171 12196
refl 12163
law 12198
subst 12165 979 11965 12197 12199
* 1 11949
= 11961 12201
= 11960 1
+ 1307 51
spec 12020 51 12021
s 1307
+ 10644 51
= 1 12207
= 12207 1
+ 1307 0
s 12210
+ 10644 0
s 12212
= 12213 193
add0 1307
law 12215
refl 12211
law 12217
subst 12214 12210 1307 12216 12218
addS 1307 0
law 12220
subst 12209 12211 12206 12219 12221
refl 12204
law 12223
subst 12208 12204 12206 12222 12224
= 11960 193
spec 12076 5 12077
refl 984
law 12228
subst 12226 69 1307 12227 12229
subst 12203 12206 12204 12225 12230
subst 12203 12204 11964 12205 12231
refl 985
law 12233
subst 12202 984 11964 12232 12234
subst 11963 12163 11966 12200 12235
subst 11963 11966 11959 12162 12236
subst 11962 985 11959 12237 12234
+ 11958 51
+ 355 10644
+ 11973 12240
+ 12241 51
= 12242 1
+ 51 11957
+ 11956 12244
+ 11973 304
+ 51 11982
= 12246 12247
* 17 10668
+ 12249 8
+ 12249 1
+ 5 12251
= 12250 12252
all 12253
spec 34 11956 1776
spec 12254 51 12255
spec 12248 11957 12256
+ 11957 51
+ 11956 12258
+ 12240 51
+ 11973 12260
= 12261 11982
= 12260 1
+ 2683 11964
+ 355 304
= 12265 11997
spec 11989 51 11990
spec 12266 1307 12267
+ 2683 12204
+ 355 12207
= 12270 2659
refl 12269
law 12272
subst 12271 12204 11964 12205 12273
+ 12240 1
+ 355 12018
= 12275 12276
+ 2664 5
+ 12278 1
= 12279 11986
all 12280
spec 23 2683 1776
spec 12281 1307 12282
spec 12277 51 12283
subst 12263 12269 12264 12274 12284
subst 12263 12264 12244 12268 12285
refl 12259
law 12287
subst 12262 12258 12244 12286 12288
+ 12241 1
+ 11973 12275
= 12290 12291
+ 12249 5
+ 12293 1
= 12294 12250
all 12295
spec 23 11956 1776
spec 12296 11957 12297
spec 12292 51 12298
subst 12243 12259 12245 12289 12299
subst 12243 12245 11959 12257 12300
s 11958
= 1 12242
+ 11958 0
s 12304
+ 12241 0
s 12306
= 12307 193
add0 11958
law 12309
refl 12305
law 12311
subst 12308 12304 11958 12310 12312
addS 11958 0
law 12314
subst 12243 12305 12302 12313 12315
refl 12239
law 12317
subst 12303 12239 12302 12316 12318
= 11953 193
= 11952 1
* 1 1307
+ 12322 5
+ 1 12323
* 17 12324
* 5 10644
+ 12326 17
+ 5 12327
* 112 12328
= 12329 1
* 17 12323
+ 70 12331
* 112 12327
+ 148 12333
= 12334 1
+ 2683 12331
+ 355 12333
= 12337 2659
= 12333 1
* 17 12322
+ 12340 69
* 112 12326
+ 12342 934
= 12343 1
+ 11956 69
+ 11973 934
= 12346 11982
refl 12345
law 12348
subst 12347 69 1307 12227 12349
+ 1 934
= 12343 12351
= 12342 1
* 17 1307
* 1 12354
* 5 11336
= 12356 59
= 11336 1
* 1307 17
spec 12092 17 12093
* 69 17
= 11342 798
refl 12361
law 12363
subst 12362 69 1307 12227 12364
= 1 11342
* 934 1
* 112 70
= 12367 12368
spec 10886 5 10887
spec 12369 17 12370
subst 12366 12361 12354 12371 12364
subst 12358 12361 12359 12365 12372
subst 12358 12359 11955 12360 12373
refl 12355
law 12375
subst 12357 12354 11955 12374 12376
* 2683 1307
spec 12070 1307 12071
* 70 1307
* 148 10644
= 12381 10645
refl 12380
law 12383
subst 12382 70 2683 12078 12384
= 1 12381
spec 12053 1307 12083
subst 12386 12380 12340 12387 12384
subst 12353 12380 12378 12385 12388
subst 12353 12378 12355 12379 12389
subst 12353 12355 11956 12377 12390
refl 12341
law 12392
subst 12352 12340 11956 12391 12393
subst 12344 12345 11971 12350 12394
+ 12326 1
* 112 12396
+ 12342 882
= 12397 12398
spec 10856 12322 10857
spec 12399 5 12400
subst 12339 12341 11971 12395 12401
refl 12336
law 12403
subst 12338 12331 11971 12402 12404
+ 1 12333
= 12334 12406
refl 12332
law 12408
subst 12407 70 2683 12078 12409
subst 12335 12336 11977 12405 12410
spec 10856 1 10857
spec 10042 12323 12412
subst 12330 12332 11977 12411 12413
subst 12330 11977 11958 11992 12414
= 11952 882
= 11951 1
+ 12323 1
+ 12327 5
= 12419 1
+ 12322 13
+ 12326 8
+ 5 12396
= 12422 12423
* 17 3494
+ 12425 8
+ 12425 1
+ 5 12427
= 12426 12428
all 12429
spec 34 12322 1776
spec 12430 1 12431
spec 12424 5 12432
+ 12322 8
+ 12326 18
= 12435 12396
refl 12434
law 12437
subst 12436 8 13 10231 12438
+ 12327 1
+ 12326 25
= 12440 12441
+ 12425 5
+ 12443 1
= 12444 12426
all 12445
spec 23 12322 1776
spec 12446 5 12447
spec 12442 1 12448
subst 12420 12434 12421 12439 12449
subst 12420 12421 12324 12433 12450
= 11951 13
= 11950 1
* 5 11965
* 17 11968
= 12455 1
+ 5 12322
spec 9362 12322 9363
* 5 2683
+ 2734 12459
* 17 355
+ 2744 12461
= 12462 1
+ 5 12459
+ 17 12461
= 12465 25
= 12461 1
* 64 17
spec 10956 17 10957
* 59 17
* 69 112
= 12471 798
refl 12470
law 12473
subst 12472 59 64 12046 12474
= 1 12471
spec 84 17 12056
subst 12476 12470 12459 12477 12474
subst 12467 12470 12468 12475 12478
subst 12467 12468 12322 12469 12479
refl 12464
law 12481
subst 12466 12459 12322 12480 12482
+ 1 12461
= 12462 12484
refl 12460
law 12486
subst 12485 2734 5 5213 12487
subst 12463 12464 12457 12483 12488
spec 10058 2683 10059
subst 12456 12460 12457 12489 12490
subst 12456 12457 12323 12458 12491
= 11950 70
refl 980
law 12494
subst 12493 979 11965 12197 12495
subst 12453 12454 12323 12492 12496
refl 981
law 12498
subst 12452 980 12323 12497 12499
subst 12417 12418 12324 12451 12500
refl 982
law 12502
subst 12416 981 12324 12501 12503
subst 12321 12325 11958 12415 12504
refl 983
law 12506
subst 12320 982 11958 12505 12507
subst 11954 12302 12239 12319 12508
subst 11954 12239 11959 12301 12509
subst 11954 11959 985 12238 12510
gen 12511
gen 12512
gen 12513
mp 989 11948 12514
intro 12515
* 7398 5
* 8048 1
s 12518
= 12517 12519
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
= 58 252
imp 12527 89
all 12528
spec 8816 193 1776
spec 483 1 1776
mp 483 12530 12531
imp 1117 186
imp 8681 12533
spec 11612 17 11613
spec 12534 112 12535
+ 193 5
= 12537 17
spec 998 5 1776
+ 6 17
= 12540 1
+ 51 13
+ 168 5
= 1 12543
= 12543 1
+ 5502 5
= 12546 1
+ 51 18
= 12548 304
refl 11472
law 12550
subst 12549 8 13 10231 12551
+ 5502 1
+ 51 25
= 12553 12554
spec 12001 5 12002
spec 12555 1 12556
subst 12547 11472 12542 12552 12557
= 12543 13
= 168 1
+ 5 51
spec 9362 51 9363
= 1 5530
= 5530 1
+ 5 0
s 12565
= 5538 193
add0 5
law 12568
refl 12566
law 12570
subst 12567 12565 5 12569 12571
addS 5 0
law 12573
subst 12564 12566 6 12572 12574
refl 12561
law 12576
subst 12563 12561 6 12575 12577
subst 12560 12561 10189 12562 12578
refl 7
law 12580
subst 12559 6 10189 12579 12581
subst 12545 11999 12542 12558 12582
subst 12544 7 12542 12583 12581
+ 304 5
spec 12001 1 12002
spec 12000 5 12586
= 12540 42
= 6 1
+ 1 51
spec 15 1 1776
spec 14 51 12591
= 1 12561
= 12561 1
+ 1 0
s 12595
= 12566 193
add0 1
law 12598
refl 12596
law 12600
subst 12597 12595 1 12599 12601
addS 1 0
law 12603
subst 12594 12596 193 12602 12604
refl 12590
law 12606
subst 12593 12590 193 12605 12607
subst 12589 12590 304 12592 12608
refl 12537
law 12610
subst 12588 193 304 12609 12611
subst 12541 12585 12542 12587 12612
subst 12541 12542 7 12584 12613
subst 12541 7 17 1776 12614
mp 12538 12539 12615
intro 12616
mp 1000 12536 12617
mp 3548 12618 1776
mp 2315 12532 12619
* 8957 5
s 11871
= 12621 12622
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
all 12627
imp 12628 89
* 7398 1
* 7397 7397
* 7397 12631
s 12632
= 12630 12633
imp 12634 89
all 12635
= 304 7397
imp 12637 89
all 12638
imp 12639 89
spec 932 957 1776
= 304 421
imp 12642 89
all 12643
imp 12644 89
imp 308 12645
imp 9551 12646
spec 816 168 1776
spec 12647 252 12648
mp 6599 12649 9582
mp 2886 12650 1776
mp 12640 12641 12651
* 531 400
s 12653
* 12654 5
s 11856
= 12655 12656
imp 12657 89
all 12658
imp 12659 89
imp 12660 89
all 12661
imp 12662 89
* 420 17
* 420 8956
* 12664 12665
+ 12666 5
* 8957 12667
= 12668 12622
imp 12669 89
all 12670
imp 12671 89
* 329 7397
* 4227 12673
+ 12674 1
spec 12661 12675 1776
* 7398 12675
* 8048 12674
s 12678
= 12677 12679
spec 12670 12674 1776
= 12668 1
* 7398 12674
+ 12683 12630
* 8957 12666
+ 12685 12621
= 12686 1
+ 12683 12633
* 8956 8956
* 8956 12689
s 12690
+ 12685 12691
= 12692 1
* 1070 12674
s 12694
+ 12683 12695
* 7961 12666
s 12697
+ 12685 12698
= 12699 1
+ 7398 1070
* 12701 12674
s 12702
+ 8957 7961
* 12704 12666
s 12705
* 1 12666
s 12707
= 12706 12708
= 1 8077
= 8077 1
+ 329 168
* 12712 395
s 12713
+ 420 329
* 12715 309
s 12716
= 12717 1
+ 7397 1070
s 12719
= 1 12704
+ 8957 1
+ 8956 1
s 12723
= 12722 12724
spec 11 7397 1776
spec 12725 1070 12726
refl 12701
law 12728
subst 12721 12701 12720 12727 12729
= 12717 193
* 12715 1
+ 600 616
= 12732 12733
+ 531 5
* 12735 1
* 531 1
+ 12737 59
= 12736 12738
all 12739
spec 80 329 1776
spec 12740 168 12741
spec 12734 395 12742
refl 12714
law 12744
subst 12731 12713 12719 12743 12745
subst 12718 12720 12701 12730 12746
s 5322
= 8077 12748
+ 329 17
s 12750
= 1 12715
addS 329 17
law 12753
refl 12712
law 12755
subst 12752 12712 12751 12754 12756
= 531 193
+ 420 112
= 1 12759
refl 12750
law 12761
subst 12760 12750 127 1776 12762
refl 420
law 12764
subst 12758 127 12750 12763 12765
subst 10200 12751 12712 12757 12766
refl 8048
law 12768
subst 12749 420 12712 12767 12769
subst 12711 12714 12701 12747 12770
subst 12710 8048 12701 12771 12769
refl 12703
law 12773
subst 12709 12701 8048 12772 12774
+ 12683 12694
s 12776
+ 12685 12697
s 12778
= 12779 193
= 1 12705
* 12704 1
* 8957 1
* 7961 1
+ 12783 12784
= 12782 12785
+ 12654 5
* 12787 1
* 12654 1
+ 12789 59
= 12788 12790
all 12791
spec 80 7398 1776
spec 12792 1070 12793
spec 12786 12674 12794
refl 12702
law 12796
subst 12781 12702 12776 12795 12797
refl 12777
law 12799
subst 12780 12776 12702 12798 12800
addS 12683 12694
law 12802
subst 12700 12777 12703 12801 12803
subst 12700 12703 12679 12775 12804
+ 12685 193
= 12692 12806
= 1 12697
= 12697 1
* 168 4227
* 395 12673
* 12810 12811
* 309 12665
* 1 12813
= 12814 12690
* 329 12664
= 1 12816
= 12816 1
* 168 5
* 329 12819
* 329 17
* 420 12821
= 12822 600
refl 12820
law 12824
subst 12823 12819 395 1776 12825
+ 12326 355
+ 1307 12827
+ 5 12828
= 1 12822
= 12822 1
+ 5 1307
* 5504 12832
* 5560 10648
= 12834 1
+ 12832 12827
+ 10648 1
+ 17 12018
= 12837 12838
spec 9934 1307 9935
spec 12839 12827 12840
* 51 12832
* 112 12832
+ 12842 12843
* 51 10648
* 127 10648
+ 12845 12846
= 12847 1
+ 12832 12843
+ 10648 12846
= 12850 12837
= 12846 1
+ 355 12326
+ 1 2664
= 2669 12854
spec 15 355 1776
spec 12855 12326 12856
* 112 1307
+ 148 12858
* 127 10644
+ 146 12860
= 12861 1
+ 355 12858
+ 2664 12860
= 12864 2669
= 12860 1
* 5 934
* 17 5134
= 12868 70
refl 12867
law 12870
subst 12869 934 10644 11043 12871
* 355 17
* 2664 1
* 17 4627
= 12874 12875
spec 12054 112 12055
spec 12876 17 12877
* 148 17
* 146 112
= 12880 798
refl 12879
law 12882
subst 12881 148 355 11371 12883
= 1 12880
* 146 1
* 127 70
= 12886 12887
spec 5451 5 5452
spec 12888 17 12889
subst 12885 12879 12858 12890 12883
subst 12866 12879 12873 12884 12891
subst 12866 12873 12867 12878 12892
subst 12866 12867 12326 12872 12893
refl 12863
law 12895
subst 12865 12858 12326 12894 12896
+ 1 12860
= 12861 12898
refl 12859
law 12900
subst 12899 148 355 11371 12901
subst 12862 12863 12853 12897 12902
* 127 25
+ 146 4627
= 12904 12905
* 252 8
+ 5447 4632
= 12907 12908
all 12909
spec 74 112 1776
spec 12910 5 12911
spec 12906 1307 12912
subst 12852 12859 12853 12903 12913
subst 12852 12853 12827 12857 12914
refl 12849
law 12916
subst 12851 12843 12827 12915 12917
+ 1 12846
= 12847 12919
= 12845 1
* 51 1307
+ 218 12922
+ 7297 11416
= 12924 1
+ 5 12922
+ 17 11416
= 12927 25
spec 56 1307 1776
refl 12926
law 12930
subst 12928 12922 1307 12929 12931
+ 1 11416
= 12924 12933
refl 12923
law 12935
subst 12934 218 5 11430 12936
subst 12925 12926 12832 12932 12937
spec 11437 1307 11443
subst 12921 12923 12832 12938 12939
refl 12844
law 12941
subst 12920 12842 12832 12940 12942
subst 12848 12849 12836 12918 12943
spec 11536 12832 11537
subst 12835 12844 12836 12944 12945
subst 12835 12836 12829 12841 12946
* 5504 12819
* 5560 12821
= 12949 11534
= 12821 1
* 5502 5
* 5504 17
= 12953 1
+ 218 69
+ 7297 934
= 12956 1
+ 5 69
+ 17 934
= 12959 25
refl 12958
law 12961
subst 12960 69 1307 12227 12962
= 12956 12351
refl 12955
law 12965
subst 12964 218 5 11430 12966
subst 12957 12958 12832 12963 12967
= 11516 11519
spec 10193 17 10194
spec 12969 5 12970
subst 12954 12955 12832 12968 12971
= 12821 2683
refl 12819
law 12974
subst 12973 168 5502 5550 12975
subst 12951 12952 12832 12972 12976
refl 12948
law 12978
subst 12950 12819 12832 12977 12979
* 1 12821
= 12822 12981
subst 12982 329 5504 11017 12825
subst 12831 12948 12833 12980 12983
subst 12831 12833 12829 12947 12984
subst 12830 12820 12829 12985 12825
+ 5 355
* 5502 12987
+ 17 2664
* 5504 12989
= 12990 1
+ 1307 12326
+ 12987 12992
+ 10644 12425
+ 12989 12994
= 12995 1
+ 355 12992
+ 5 12997
+ 2664 12994
+ 17 12999
= 13000 25
= 12999 1
+ 1307 12853
+ 2664 12425
+ 10644 13004
= 13005 12018
refl 13003
law 13007
subst 13006 12853 12827 12857 13008
+ 2664 12018
+ 10644 2669
= 13010 13011
+ 1219 8
+ 5 2698
= 13013 13014
all 13015
spec 34 355 1776
spec 13016 1307 13017
spec 13012 12326 13018
subst 13002 13003 12828 13009 13019
refl 12998
law 13021
subst 13001 12997 12828 13020 13022
+ 12989 1
+ 17 2669
= 13024 13025
spec 9934 355 9935
spec 13026 12992 13027
subst 12996 12998 12829 13023 13028
* 51 12987
* 17 12987
+ 13030 13031
* 51 12989
* 112 12989
+ 13033 13034
= 13035 1
+ 12987 13031
+ 12989 13034
= 13038 13024
= 13034 1
+ 69 12461
* 112 2664
+ 934 13042
= 13043 1
+ 1307 12461
+ 10644 13042
= 13046 12018
= 13042 1
* 1307 112
spec 12092 112 12093
* 934 127
= 13051 5436
refl 12471
law 13053
subst 13052 69 1307 12227 13054
= 1 13051
spec 12369 112 12370
subst 13056 12471 12461 13057 13054
subst 13048 12471 13049 13055 13058
subst 13048 13049 12326 13050 13059
refl 13045
law 13061
subst 13047 12461 12326 13060 13062
+ 1 13042
= 13043 13064
refl 13041
law 13066
subst 13065 69 1307 12227 13067
subst 13044 13045 12992 13063 13068
* 112 25
+ 934 882
= 13070 13071
spec 10856 5 10857
spec 13072 355 13073
subst 13040 13041 12992 13069 13074
refl 13037
law 13076
subst 13039 13031 12992 13075 13077
+ 1 13034
= 13035 13079
= 13033 1
+ 218 12129
* 51 2664
+ 7297 13083
= 13084 1
+ 5 12129
+ 17 13083
= 13087 25
spec 56 355 1776
refl 13086
law 13090
subst 13088 12129 355 13089 13091
+ 1 13083
= 13084 13093
refl 13082
law 13095
subst 13094 218 5 11430 13096
subst 13085 13086 12987 13092 13097
spec 11437 355 11443
subst 13081 13082 12987 13098 13099
refl 13032
law 13101
subst 13080 13030 12987 13100 13102
subst 13036 13037 12993 13078 13103
spec 12969 12987 12970
subst 12991 13032 12993 13104 13105
subst 12991 12993 12829 13029 13106
* 5502 4227
* 5504 12664
= 13109 11516
= 12664 1
* 5504 5
* 5560 17
= 13113 1
+ 218 148
+ 7297 146
= 13116 1
+ 5 148
+ 17 146
= 13119 25
refl 13118
law 13121
subst 13120 148 355 11371 13122
+ 1 146
= 13116 13124
refl 13115
law 13126
subst 13125 218 5 11430 13127
subst 13117 13118 12987 13123 13128
spec 11536 5 11537
subst 13114 13115 12987 13129 13130
= 12664 2683
refl 4227
law 13133
subst 13132 329 5504 11017 13134
subst 13111 13112 12987 13131 13135
refl 13108
law 13137
subst 13110 4227 12987 13136 13138
* 1 12664
= 12816 13140
refl 12810
law 13142
subst 13141 168 5502 5550 13143
subst 12818 13108 12988 13139 13144
subst 12818 12988 12829 13107 13145
subst 12818 12829 12820 12986 13146
subst 12818 12820 7397 12826 13147
subst 12817 12810 7397 13148 13143
* 8956 1
= 13150 12690
= 1 12813
= 12813 1
* 395 329
* 13154 7397
* 309 420
* 13156 8956
* 1 8956
= 13157 13158
* 309 1
= 13160 5322
spec 66 395 1776
spec 13161 329 13162
refl 13155
law 13164
subst 13159 13154 7397 13163 13165
= 1 13157
* 13156 1
* 309 600
= 13168 13169
* 400 5
* 13171 1
* 400 59
= 13172 13173
all 13174
spec 86 395 1776
spec 13175 329 13176
spec 13170 7397 13177
subst 13167 13155 12811 13178 13165
subst 13153 13155 12631 13166 13179
refl 12811
law 13181
subst 13152 12811 12631 13180 13182
refl 12632
law 13184
subst 13151 12631 12811 13183 13185
subst 12815 7397 12810 13149 13186
* 12664 1
* 7961 13188
* 12816 13160
= 13189 13190
* 8007 59
* 400 1
* 421 13193
= 13192 13194
all 13195
* 531 17
* 13197 59
* 532 70
= 13198 13199
all 13200
all 13201
spec 940 168 1776
spec 13202 395 13203
spec 13196 4227 13204
spec 13191 12673 13205
subst 12809 12812 12632 13187 13206
refl 12694
law 13208
subst 12808 12694 12632 13207 13209
refl 12688
law 13211
subst 12807 12632 12694 13210 13212
subst 12693 12696 12679 12805 13213
+ 12685 1
= 12686 13215
refl 12684
law 13217
subst 13216 12630 12633 1776 13218
subst 12687 12688 12679 13214 13219
+ 12666 1
* 8957 13221
+ 12685 12783
= 13222 13223
* 12654 8
+ 12655 12789
= 13225 13226
all 13227
spec 74 7398 1776
spec 13228 12674 13229
spec 13224 1 13230
subst 12682 12684 12679 13220 13231
mp 12680 12681 13232
intro 13233
mp 12672 12676 13234
intro 13235
mp 12663 1776 13236
intro 13237
gen 13238
mp 12636 12652 13239
intro 13240
dne 13241
mp 12629 1776 13242
intro 13243
gen 13244
mp 12529 12620 13245
intro 13246
dne 13247
mp 12526 1776 13248
intro 13249
gen 13250
mp 291 1776 13251
intro 13252
dne 13253
intro 13254
intro 13255
intro 13256
intro 13257
gen 13258
gen 13259
gen 13260
gen 13261
mp 978 12516 13262
intro 13263
* 5134 69
= 13265 1
* 112 83
* 112 69
* 127 13268
= 13269 1
* 112 10955
* 146 148
= 1 13272
spec 12888 70 12889
refl 936
law 13275
subst 13273 936 13271 13274 13276
= 13269 4627
= 13268 1
* 17 148
= 1 13280
= 13280 1
= 13280 70
refl 10955
law 13284
subst 13283 70 2683 12078 13285
subst 13282 12459 12322 12480 13286
subst 13281 10955 12322 13287 13285
* 17 64
= 12858 1
* 1 69
= 12867 59
refl 13291
law 13293
subst 13292 69 1307 12227 13294
* 2683 5
spec 12070 5 12071
* 70 5
= 12879 2683
refl 13298
law 13300
subst 13299 70 2683 12078 13301
= 1 12879
spec 12053 5 12083
subst 13303 13298 13289 13304 13301
subst 13290 13298 13296 13302 13305
subst 13290 13296 13291 13297 13306
subst 13290 13291 12322 13295 13307
= 13268 882
refl 83
law 13310
subst 13309 59 64 12046 13311
subst 13279 13289 12322 13308 13312
subst 13279 12322 10955 13288 13313
refl 13267
law 13315
subst 13278 83 10955 13314 13316
subst 13270 13271 936 13277 13317
spec 11351 59 11352
subst 13266 13267 936 13318 13319
gen 13320
gen 13321
gen 13322
gen 13323
mp 941 13264 13324
intro 13325
spec 923 1 1776
mp 308 13327 1776
* 168 1
* 17 1764
s 13330
= 13329 13331
imp 13332 89
all 13333
imp 13334 89
s 59
* 6 13336
= 13337 927
spec 13333 13336 1776
s 64
* 193 13340
* 1 1
* 1 13342
s 13343
= 13341 13344
* 6 5
s 13346
* 6466 13347
= 13348 1
+ 13342 13343
+ 13342 13350
+ 13342 13351
+ 1 13352
+ 1 13353
+ 1 13354
+ 51 13355
+ 51 13356
* 193 193
* 193 13358
s 13359
* 6 6
* 6 13361
s 13362
= 1 13363
= 13363 1
+ 13356 51
+ 925 926
+ 925 13367
+ 925 13368
+ 5 13369
+ 5 13370
+ 5 13371
+ 51 13372
+ 13373 51
= 13374 1
+ 13355 51
+ 51 13376
+ 13372 51
+ 51 13378
= 13379 304
= 13378 1
+ 51 13354
+ 1 13382
spec 11473 13354 11475
+ 13354 51
+ 1 13385
+ 13371 51
+ 5 13387
= 13388 8
= 13387 1
+ 51 13353
+ 1 13391
spec 11473 13353 11475
+ 13353 51
+ 1 13394
+ 13370 51
+ 5 13396
= 13397 8
= 13396 1
+ 51 13352
+ 1 13400
spec 11473 13352 11475
+ 13352 51
+ 1 13403
+ 13369 51
+ 5 13405
= 13406 8
= 13405 1
+ 51 13351
+ 13342 13409
+ 925 304
+ 925 1
+ 51 13412
= 13411 13413
+ 1764 8
+ 1764 1
+ 5 13416
= 13415 13417
all 13418
spec 34 13342 1776
spec 13419 51 13420
spec 13414 13351 13421
+ 13351 51
+ 13342 13423
+ 13368 51
+ 925 13425
= 13426 13412
= 13425 1
+ 51 13350
+ 13342 13429
spec 13414 13350 13421
+ 13350 51
+ 13342 13432
+ 13367 51
+ 925 13434
= 13435 13412
= 13434 1
+ 51 13343
+ 13342 13438
spec 13414 13343 13421
+ 13343 51
+ 13342 13441
+ 926 51
+ 925 13443
= 13444 13412
+ 926 1
+ 1 926
= 13446 13447
spec 15 13343 1776
spec 13448 51 13449
refl 13442
law 13451
subst 13445 13441 13438 13450 13452
+ 13367 1
+ 925 13446
= 13454 13455
+ 1764 5
+ 13457 1
= 13458 13415
all 13459
spec 23 13342 1776
spec 13460 13343 13461
spec 13456 51 13462
subst 13437 13442 13439 13453 13463
subst 13437 13439 13429 13440 13464
refl 13433
law 13466
subst 13436 13432 13429 13465 13467
+ 13368 1
+ 925 13454
= 13469 13470
spec 13460 13350 13461
spec 13471 51 13472
subst 13428 13433 13430 13468 13473
subst 13428 13430 13409 13431 13474
refl 13424
law 13476
subst 13427 13423 13409 13475 13477
+ 13369 1
+ 925 13469
= 13479 13480
spec 13460 13351 13461
spec 13481 51 13482
subst 13408 13424 13410 13478 13483
subst 13408 13410 13400 13422 13484
refl 13404
law 13486
subst 13407 13403 13400 13485 13487
+ 13370 1
+ 5 13479
= 13489 13490
spec 22 13352 9976
spec 13491 51 13492
subst 13399 13404 13401 13488 13493
subst 13399 13401 13391 13402 13494
refl 13395
law 13496
subst 13398 13394 13391 13495 13497
+ 13371 1
+ 5 13489
= 13499 13500
spec 22 13353 9976
spec 13501 51 13502
subst 13390 13395 13392 13498 13503
subst 13390 13392 13382 13393 13504
refl 13386
law 13506
subst 13389 13385 13382 13505 13507
+ 13372 1
+ 5 13499
= 13509 13510
spec 22 13354 9976
spec 13511 51 13512
subst 13381 13386 13383 13508 13513
subst 13381 13383 13356 13384 13514
refl 13377
law 13516
subst 13380 13376 13356 13515 13517
+ 13373 1
+ 51 13509
= 13519 13520
spec 12001 13355 12002
spec 13521 51 13522
subst 13375 13377 13357 13518 13523
s 13356
= 1 13374
+ 13356 0
s 13527
+ 13373 0
s 13529
= 13530 193
add0 13356
law 13532
refl 13528
law 13534
subst 13531 13527 13356 13533 13535
addS 13356 0
law 13537
subst 13375 13528 13525 13536 13538
refl 13366
law 13540
subst 13526 13366 13525 13539 13541
= 13363 193
= 13362 1
+ 1 13342
+ 1 13545
+ 51 13546
* 304 13547
+ 5 925
+ 5 13549
+ 51 13550
* 10189 13551
= 13552 1
+ 1 13351
+ 13547 13554
+ 5 13368
+ 13551 13556
= 13557 1
+ 13546 13554
+ 51 13559
+ 13550 13556
+ 51 13561
= 13562 304
= 13561 1
+ 13545 13554
+ 1 13565
+ 13549 13556
+ 5 13567
= 13568 8
= 13567 1
+ 13342 13554
+ 1 13571
+ 925 13556
+ 5 13573
= 13574 8
+ 925 8
+ 5 13412
= 13576 13577
spec 13419 1 13420
spec 13578 13351 13579
refl 13572
law 13581
subst 13575 13571 13353 13580 13582
+ 13549 1
= 13584 13577
spec 22 13342 9976
spec 13585 13554 13586
subst 13570 13572 13354 13583 13587
refl 13566
law 13589
subst 13569 13565 13354 13588 13590
+ 13550 1
+ 5 13584
= 13592 13593
spec 22 13545 9976
spec 13594 13554 13595
subst 13564 13566 13355 13591 13596
refl 13560
law 13598
subst 13563 13559 13355 13597 13599
+ 13551 1
+ 51 13592
= 13601 13602
spec 12001 13546 12002
spec 13603 13554 13604
subst 13558 13560 13356 13600 13605
* 51 13547
* 1 13547
+ 13607 13608
* 51 13551
* 5 13551
+ 13610 13611
= 13612 1
+ 13547 13608
+ 13551 13611
= 13615 13601
= 13611 1
* 1 13546
+ 52 13618
* 5 13550
+ 2734 13620
= 13621 1
+ 1 13618
+ 5 13620
= 13624 8
= 13620 1
* 1 13545
+ 13342 13627
* 5 13549
+ 925 13629
= 13630 13412
* 5 8
+ 925 59
= 13632 13633
spec 73 1 10079
spec 13634 13342 13635
refl 13628
law 13637
subst 13631 13627 13350 13636 13638
spec 13634 13545 13635
subst 13626 13628 13351 13639 13640
refl 13623
law 13642
subst 13625 13618 13351 13641 13643
+ 1 13620
= 13621 13645
refl 13619
law 13647
subst 13646 52 1 2792 13648
subst 13622 13623 13554 13644 13649
spec 10093 13546 10094
subst 13617 13619 13554 13650 13651
refl 13614
law 13653
subst 13616 13608 13554 13652 13654
+ 1 13611
= 13612 13656
= 13610 1
* 51 13546
+ 12126 13659
* 51 13550
+ 12126 13661
= 13662 1
+ 51 13659
+ 51 13661
= 13665 304
= 13661 1
* 51 13545
+ 55 13668
* 51 13549
+ 218 13670
= 13671 1
+ 1 13668
+ 5 13670
= 13674 8
= 13670 1
* 51 13342
+ 55 13677
* 51 925
+ 218 13679
= 13680 1
+ 1 13677
+ 5 13679
= 13683 8
spec 56 13342 1776
refl 13682
law 13686
subst 13684 13677 13342 13685 13687
+ 1 13679
= 13680 13689
refl 13678
law 13691
subst 13690 55 1 4089 13692
subst 13681 13682 13545 13688 13693
spec 11441 1 11442
spec 11440 13342 13695
subst 13676 13678 13545 13694 13696
refl 13673
law 13698
subst 13675 13668 13545 13697 13699
+ 1 13670
= 13671 13701
refl 13669
law 13703
subst 13702 55 1 4089 13704
subst 13672 13673 13546 13700 13705
spec 11440 13545 13695
subst 13667 13669 13546 13706 13707
refl 13664
law 13709
subst 13666 13659 13546 13708 13710
+ 1 13661
= 13662 13712
refl 13660
law 13714
subst 13713 12126 51 12141 13715
subst 13663 13664 13547 13711 13716
spec 12148 13546 12149
subst 13658 13660 13547 13717 13718
refl 13609
law 13720
subst 13657 13607 13547 13719 13721
subst 13613 13614 13555 13655 13722
spec 10193 1 10194
spec 10192 13547 13724
subst 13553 13609 13555 13723 13725
subst 13553 13555 13356 13606 13726
* 304 13358
* 10189 13361
= 13729 10190
= 13361 1
* 304 304
* 10189 10189
= 13733 1
+ 304 13545
spec 12000 13545 12586
* 1 304
+ 12146 13737
* 51 10189
* 5 10189
+ 13739 13740
= 13741 1
+ 304 13737
+ 10189 13740
= 13744 11999
= 13740 1
+ 52 13342
+ 2734 925
+ 1 925
= 13748 13749
refl 13747
law 13751
subst 13750 52 1 2792 13752
spec 10093 1 10094
subst 13746 13747 13545 13753 13754
refl 13743
law 13756
subst 13745 13737 13545 13755 13757
+ 1 13740
= 13741 13759
= 13739 1
+ 12126 218
= 13762 1
+ 51 55
+ 51 218
= 13765 304
refl 13764
law 13767
subst 13766 55 1 4089 13768
+ 1 218
= 13762 13770
refl 12147
law 13772
subst 13771 12126 51 12141 13773
subst 13763 13764 304 13769 13774
spec 12148 1 12149
subst 13761 12147 304 13775 13776
refl 13738
law 13778
subst 13760 12146 304 13777 13779
subst 13742 13743 13735 13758 13780
spec 10192 304 13724
subst 13734 13738 13735 13781 13782
subst 13734 13735 13547 13736 13783
* 304 193
* 10189 6
= 13786 10190
refl 13785
law 13788
subst 13787 193 304 12609 13789
* 1 6
= 13361 13791
refl 13358
law 13793
subst 13792 193 304 12609 13794
subst 13731 13785 13732 13790 13795
subst 13731 13732 13547 13784 13796
refl 13728
law 13798
subst 13730 13358 13547 13797 13799
* 1 13361
= 13362 13801
refl 13359
law 13803
subst 13802 193 304 12609 13804
subst 13544 13728 13548 13800 13805
subst 13544 13548 13356 13727 13806
refl 13360
law 13808
subst 13543 13359 13356 13807 13809
subst 13365 13525 13366 13542 13810
subst 13365 13366 13357 13524 13811
subst 13364 13360 13357 13812 13809
+ 51 304
+ 51 13545
* 13814 13815
+ 51 10189
+ 51 13549
* 13817 13818
= 13819 1
+ 1 13554
+ 51 13821
+ 13815 13822
+ 5 13556
+ 51 13824
+ 13818 13825
= 13826 1
+ 13545 13822
+ 51 13828
+ 13549 13825
+ 51 13830
= 13831 304
= 13830 1
+ 13342 13822
+ 1 13834
+ 925 13825
+ 5 13836
= 13837 8
= 13836 1
+ 13342 13821
+ 51 13840
+ 925 13824
+ 51 13842
= 13843 304
= 13842 1
spec 13578 13554 13579
subst 13845 13572 13354 13583 13846
refl 13841
law 13848
subst 13844 13840 13354 13847 13849
spec 13414 13821 13421
subst 13839 13841 13382 13850 13851
refl 13835
law 13853
subst 13838 13834 13382 13852 13854
spec 13585 13822 13586
subst 13833 13835 13383 13855 13856
subst 13833 13383 13356 13384 13857
refl 13829
law 13859
subst 13832 13828 13356 13858 13860
+ 13818 1
+ 51 13584
= 13862 13863
spec 12001 13545 12002
spec 13864 13822 13865
subst 13827 13829 13357 13861 13866
* 51 13815
* 304 13815
+ 13868 13869
* 51 13818
* 10189 13818
+ 13871 13872
= 13873 1
+ 13815 13869
+ 13818 13872
= 13876 13862
= 13872 1
+ 1 13350
+ 13815 13879
+ 5 13367
+ 13818 13881
= 13882 1
+ 13545 13879
+ 51 13884
+ 13549 13881
+ 51 13886
= 13887 304
= 13886 1
+ 13342 13879
+ 1 13890
+ 925 13881
+ 5 13892
= 13893 8
spec 13578 13350 13579
refl 13891
law 13896
subst 13894 13890 13554 13895 13897
spec 13585 13879 13586
subst 13889 13891 13821 13898 13899
refl 13885
law 13901
subst 13888 13884 13821 13900 13902
spec 13864 13879 13865
subst 13883 13885 13822 13903 13904
* 1 13815
+ 13868 13906
* 5 13818
+ 13871 13908
= 13909 1
+ 13815 13906
+ 13818 13908
= 13912 13862
= 13908 1
+ 52 13627
+ 2734 13629
= 13916 1
+ 1 13627
+ 5 13629
= 13919 8
refl 13918
law 13921
subst 13920 13627 13350 13636 13922
+ 1 13629
= 13916 13924
refl 13915
law 13926
subst 13925 52 1 2792 13927
subst 13917 13918 13879 13923 13928
spec 10093 13545 10094
subst 13914 13915 13879 13929 13930
refl 13911
law 13932
subst 13913 13906 13879 13931 13933
+ 1 13908
= 13909 13935
= 13871 1
+ 12126 13668
+ 12126 13670
= 13939 1
+ 51 13668
+ 51 13670
= 13942 304
refl 13941
law 13944
subst 13943 13668 13545 13697 13945
= 13939 13701
refl 13938
law 13948
subst 13947 12126 51 12141 13949
subst 13940 13941 13815 13946 13950
spec 12148 13545 12149
subst 13937 13938 13815 13951 13952
refl 13907
law 13954
subst 13936 13868 13815 13953 13955
subst 13910 13911 13880 13934 13956
spec 10192 13815 13724
subst 13878 13907 13880 13957 13958
subst 13878 13880 13822 13905 13959
refl 13875
law 13961
subst 13877 13869 13822 13960 13962
+ 1 13872
= 13873 13964
refl 13870
law 13966
subst 13965 13868 13815 13953 13967
subst 13874 13875 13823 13963 13968
* 13817 1
+ 55 10190
= 13970 13971
spec 10193 304 10194
spec 13972 13815 13973
subst 13820 13870 13823 13969 13974
subst 13820 13823 13357 13867 13975
* 193 1
s 13977
* 13814 13978
* 13817 13347
= 13980 13970
= 13347 1
+ 13545 51
+ 13549 51
= 13984 1
+ 51 13342
+ 1 13986
spec 11473 13342 11475
+ 13342 51
+ 1 13989
+ 925 51
+ 5 13991
= 13992 8
= 13412 13749
spec 15 13342 1776
spec 13994 51 13995
refl 13990
law 13997
subst 13993 13989 13986 13996 13998
spec 13585 51 13586
subst 13985 13990 13987 13999 14000
subst 13985 13987 13815 13988 14001
s 13545
= 1 13984
+ 13545 0
s 14005
+ 13549 0
s 14007
= 14008 193
add0 13545
law 14010
refl 14006
law 14012
subst 14009 14005 13545 14011 14013
addS 13545 0
law 14015
subst 13985 14006 14003 14014 14016
refl 13983
law 14018
subst 14004 13983 14003 14017 14019
= 13347 193
= 13346 1
* 304 1
* 10189 5
= 14024 1
+ 55 13342
+ 218 925
= 14027 13749
refl 14026
law 14029
subst 14028 55 1 4089 14030
spec 10192 1 13724
subst 14025 14026 13545 14031 14032
= 13346 64
refl 13977
law 14035
subst 14034 193 304 12609 14036
subst 14022 14023 13545 14033 14037
refl 13978
law 14039
subst 14021 13977 13545 14038 14040
subst 13982 14003 13983 14020 14041
subst 13982 13983 13815 14002 14042
refl 13979
law 14044
subst 13981 13978 13815 14043 14045
* 1 13347
= 13348 14047
s 193
= 6466 1
+ 304 51
+ 10189 51
= 14052 1
+ 51 12590
+ 51 12561
= 14055 304
refl 14054
law 14057
subst 14056 12590 304 12592 14058
spec 12000 51 12586
subst 14053 14054 13814 14059 14060
s 304
= 1 14052
+ 304 0
s 14064
+ 10189 0
s 14066
= 14067 193
add0 304
law 14069
refl 14065
law 14071
subst 14068 14064 304 14070 14072
addS 304 0
law 14074
subst 14053 14065 14062 14073 14075
refl 14051
law 14077
subst 14063 14051 14062 14076 14078
= 6466 193
refl 14049
law 14081
subst 14080 193 304 12609 14082
subst 14050 14062 14051 14079 14083
subst 14050 14051 13814 14061 14084
* 14049 13978
refl 14086
law 14087
subst 14048 14049 13814 14085 14088
subst 13349 13979 13816 14046 14089
subst 13349 13816 13357 13976 14090
subst 13349 13357 13360 13813 14091
subst 13345 193 5 6329 14092
mp 13338 13339 14093
intro 14094
mp 13335 1776 14095
intro 14096
gen 14097
mp 196 13328 14098
intro 14099
dne 14100
intro 14101
gen 14102
mp 933 13326 14103
intro 14104
mp 308 4598 1776
mp 2120 14106 4605
intro 14107
mp 192 6321 14108
intro 14109
gen 14110
mp 924 14105 14111
intro 14112
imp 1263 908
imp 308 14114
all 14115
imp 14116 912
imp 14117 89
imp 14118 89
imp 308 14119
imp 14120 89
imp 14121 89
all 14122
imp 14123 89
imp 920 14124
all 14125
imp 1306 908
imp 308 14127
all 14128
imp 14129 200
imp 14130 89
imp 14131 89
imp 308 14132
imp 14133 89
imp 14134 89
all 14135
imp 14136 89
ind 920
= 59 168
imp 14139 89
all 14140
imp 14141 89
imp 1306 14142
imp 308 14143
all 14144
imp 102 89
imp 14145 14146
imp 14147 89
imp 14148 89
imp 483 14149
imp 14150 89
spec 14135 193 1776
mp 483 1776 12531
spec 2599 0 2602
mp 308 14154 1776
mp 1306 14155 1776
mp 1302 6442 14156
intro 14157
dne 14158
intro 14159
intro 14160
gen 14161
mp 14145 1776 14162
mp 102 14163 9328
intro 14164
mp 14148 14153 14165
intro 14166
mp 14151 14152 14167
intro 14168
mp 14137 14138 14169
imp 6605 908
imp 308 14171
all 14172
imp 14173 2311
imp 14174 89
imp 14175 89
imp 308 14176
imp 14177 89
imp 14178 89
all 14179
imp 14180 89
* 5 168
= 304 14182
imp 14183 89
all 14184
imp 14185 89
* 17 329
= 59 14187
imp 14188 89
all 14189
imp 14190 89
imp 1263 14191
imp 308 14192
all 14193
= 113 14182
imp 14195 89
all 14196
imp 14197 89
imp 14198 89
imp 14194 14199
imp 14200 89
imp 14201 89
imp 14186 14202
imp 14203 89
spec 14179 13791 1776
spec 816 1 1776
spec 815 6 14206
mp 308 14207 1776
mp 1259 14208 6639
mp 14186 1776 14209
= 1 168
imp 14211 89
= 70 112
imp 14213 89
all 14214
imp 14215 89
= 70 148
imp 14217 89
all 14218
imp 14219 89
imp 14216 14220
spec 893 1 1776
spec 892 5 14222
spec 14221 168 14223
imp 562 993
imp 308 14225
spec 14226 1 1776
mp 308 14227 1776
spec 895 17 11837
spec 209 168 11835
mp 1263 14230 1776
mp 14212 14231 1776
mp 628 14229 14232
mp 451 14228 14233
mp 908 14224 14234
mp 14191 1776 14235
intro 14236
= 64 14182
spec 14189 5 1776
= 2683 14187
subst 3363 1 168 1776 3408
* 1 329
= 616 14242
spec 66 168 1776
spec 14243 5 14244
subst 14240 168 1 14241 14245
mp 14238 14239 14246
intro 14247
mp 14191 1776 14248
intro 14249
mp 14212 14237 14250
intro 14251
dne 14252
intro 14253
intro 14254
gen 14255
mp 14194 1776 14256
= 8 14182
imp 14258 89
all 14259
imp 14260 89
spec 6268 1 6269
spec 4319 13791 14262
mp 121 14263 1776
spec 903 1 1776
spec 902 6 14265
mp 1259 14266 6639
mp 14261 14264 14267
mp 14198 14257 14268
intro 14269
mp 14201 14210 14270
intro 14271
mp 14204 14205 14272
intro 14273
intro 14274
mp 121 1776 1776
intro 14276
intro 14277
mp 913 1776 14278
intro 14279
dne 14280
mp 121 14275 14281
intro 14282
mp 911 1776 1776
intro 14284
intro 14285
mp 913 1776 14286
intro 14287
dne 14288
mp 911 14283 14289
intro 14290
mp 914 1776 1776
intro 14292
intro 14293
mp 916 1776 14294
intro 14295
dne 14296
mp 914 14291 14297
intro 14298
mp 916 1776 8659
intro 14300
dne 14301
mp 308 14299 14302
intro 14303
mp 917 14304 1776
mp 14181 1776 14305
intro 14306
gen 14307
mp 919 1776 14308
intro 14309
dne 14310
intro 14311
gen 14312
mp 14126 14170 14313
gen 14314
mp 922 14113 14315
intro 14316
= 2749 69
imp 14318 89
all 14319
imp 14320 89
= 25 2744
imp 14322 89
all 14323
imp 14324 89
= 113 10843
imp 14326 89
all 14327
imp 14328 89
+ 10843 1
= 14330 5
imp 14331 89
all 14332
imp 14333 89
imp 14334 121
imp 14329 14335
spec 4320 2734 4321
spec 14336 59 14337
= 5 2734
imp 2811 121
spec 110 5 1776
spec 14340 2734 14341
= 1 2744
refl 2734
law 14344
subst 14343 2734 5 5213 14345
mp 14339 14342 14346
mp 14325 14338 14347
= 14330 148
imp 14349 89
all 14350
imp 14351 89
imp 308 14352
imp 2771 14353
= 147 4702
imp 14355 89
all 14356
imp 14357 89
imp 108 14358
imp 9547 14359
all 14360
= 1501 112
imp 14362 89
all 14363
imp 14364 89
* 252 17
+ 14366 1
= 14367 148
imp 14368 89
all 14369
imp 14370 89
imp 108 14371
imp 14365 14372
all 14373
all 14374
spec 157 5 1776
spec 14375 5 14376
spec 14361 51 14377
spec 14354 1 14378
mp 2761 14379 8692
mp 308 14380 1776
mp 14321 14348 14381
intro 14382
gen 14383
gen 14384
mp 904 14317 14385
intro 14386
+ 5530 1
= 14388 12561
imp 14389 89
all 14390
imp 14391 89
= 5585 18
imp 14393 89
all 14394
imp 14395 89
imp 14396 4317
all 14397
spec 166 5 1776
spec 14398 1 14399
spec 164 51 14400
= 169 12561
imp 14402 89
all 14403
imp 14404 89
= 14388 168
imp 14406 89
all 14407
imp 14408 89
+ 5535 1
= 14410 329
imp 14411 89
all 14412
imp 14413 89
= 14410 5
imp 14415 89
all 14416
imp 14417 89
imp 2279 14418
imp 14414 14419
+ 5572 1
= 14421 17
imp 14422 89
all 14423
imp 14424 89
= 14421 5
imp 14426 89
all 14427
imp 14428 89
imp 108 14429
imp 14425 14430
all 14431
spec 125 12561 1776
spec 14432 6 14433
spec 14420 12590 14434
= 12561 6
imp 12564 14418
spec 110 12561 1776
spec 14437 6 14438
refl 6
law 14440
subst 14211 6 10189 12579 14441
subst 12564 10189 6 14442 12562
mp 14436 14439 14443
mp 14409 14435 14444
= 7 12561
imp 14446 89
all 14447
imp 14448 89
= 330 168
imp 14450 89
all 14451
imp 14452 89
imp 186 2279
imp 14453 14454
spec 2682 193 2684
spec 14455 12590 14456
mp 173 14457 1776
= 193 12590
imp 12589 186
spec 110 193 1776
spec 14460 12590 14461
subst 12593 12590 304 12592 12607
subst 12589 304 12590 14463 12609
mp 14459 14462 14464
mp 14449 14458 14465
mp 14405 14445 14466
mp 14392 14401 14467
intro 14468
gen 14469
gen 14470
mp 897 14387 14471
intro 14472
= 4627 934
imp 14474 89
all 14475
imp 14476 89
* 112 64
= 14478 69
spec 14475 64 1776
* 127 1307
= 14481 1
* 882 5
* 4702 17
= 14484 2683
refl 14483
law 14486
subst 14485 882 17 1776 14487
= 1 14484
spec 5446 5 5453
subst 14489 14483 14478 14490 14487
subst 14482 14483 69 14488 14491
mp 14479 14480 14492
intro 14493
mp 14477 1776 14494
intro 14495
gen 14496
mp 885 1776 14497
intro 14498
dne 14499
intro 14500
gen 14501
gen 14502
gen 14503
mp 894 14473 14504
intro 14505
= 7 355
imp 14507 89
all 14508
imp 14509 89
imp 503 505
imp 393 505
imp 5891 1784
imp 14513 89
imp 14514 89
all 14515
imp 14516 89
imp 387 14517
imp 495 14518
imp 14519 89
imp 14512 14520
imp 14521 89
imp 14522 89
imp 14511 14523
imp 14524 89
imp 859 14525
imp 204 14526
imp 797 14527
imp 387 14528
imp 495 14529
= 563 691
imp 14531 89
all 14532
imp 14533 89
imp 14534 89
imp 562 14535
imp 14536 89
imp 14537 89
imp 2391 14538
imp 14539 89
imp 14540 89
all 14541
imp 14542 89
imp 499 14543
imp 1500 14544
imp 14545 89
imp 506 14546
imp 14547 89
imp 14548 89
imp 2376 14549
imp 14550 89
imp 1780 14551
imp 451 14552
imp 1394 14553
imp 499 14554
imp 1500 14555
all 14556
imp 499 2490
imp 1948 14558
all 14559
all 14560
spec 592 17 1776
spec 14561 1 14562
spec 14557 5 14563
spec 14530 1 14564
mp 383 14565 1776
imp 797 308
imp 1394 308
all 14568
spec 835 17 1776
spec 2613 17 2614
mp 2611 14571 2616
mp 383 14572 1776
mp 499 14570 14573
spec 14569 5 14574
spec 14567 1 14575
mp 831 14576 1776
mp 308 14566 14577
mp 831 14578 1776
mp 92 14579 2784
+ 219 1
= 14581 355
imp 14582 89
all 14583
imp 14584 89
= 7 219
imp 14586 89
all 14587
imp 14588 89
= 169 7298
imp 14590 89
all 14591
imp 14592 89
+ 7298 1
= 14594 5
imp 14595 89
all 14596
imp 14597 89
imp 14598 186
imp 14593 14599
s 55
spec 11612 14601 11613
spec 14600 2683 14602
= 193 14601
spec 14460 14601 14461
= 1 219
= 219 1
= 219 193
refl 14601
law 14609
subst 14608 55 1 4089 14610
subst 14607 193 12590 12608 14611
subst 14607 12590 304 12592 14612
subst 14606 14601 304 14613 14610
subst 12589 304 14601 14614 12609
mp 14604 14605 14615
mp 14589 14603 14616
= 6243 355
imp 14618 89
all 14619
imp 14620 89
= 14581 148
imp 14622 89
all 14623
imp 14624 89
= 14594 146
imp 14626 89
all 14627
imp 14628 89
imp 6259 14598
imp 14629 14630
+ 7260 1
= 14632 17
imp 14633 89
all 14634
imp 14635 89
= 14632 5
imp 14637 89
all 14638
imp 14639 89
imp 108 14640
imp 14636 14641
all 14642
spec 125 14601 1776
spec 14643 70 14644
spec 14631 2683 14645
= 14594 4702
imp 14647 89
all 14648
imp 14649 89
imp 108 14650
imp 387 14651
imp 495 14652
= 14594 5447
imp 14654 89
all 14655
imp 14656 89
imp 108 14657
imp 387 14658
imp 1500 14659
all 14660
= 14594 148
imp 14662 89
all 14663
imp 14664 89
imp 108 14665
imp 387 14666
imp 383 14667
all 14668
all 14669
spec 852 51 1776
spec 14670 17 14671
spec 14661 1 14672
spec 14653 1 14673
mp 383 14674 1776
mp 308 14675 14577
mp 92 14676 2784
mp 14625 14646 14677
spec 6288 2683 6289
mp 12044 14679 12078
mp 14621 14678 14680
mp 14585 14617 14681
mp 14510 14580 14682
intro 14683
intro 14684
gen 14685
gen 14686
gen 14687
mp 881 14506 14688
intro 14689
+ 12664 1
= 14691 148
imp 14692 89
all 14693
imp 14694 89
= 842 12664
imp 14696 89
all 14697
imp 14698 89
= 1405 8346
imp 14700 89
all 14701
imp 14702 89
+ 8346 1
= 14704 5
imp 14705 89
all 14706
imp 14707 89
= 1405 5
imp 14709 89
all 14710
imp 14711 89
imp 14708 14712
imp 14703 14713
= 5346 17
imp 14715 89
all 14716
imp 14717 89
= 5346 5
imp 14719 89
all 14720
imp 14721 89
imp 108 14722
imp 14718 14723
all 14724
spec 125 11949 1776
spec 14725 4227 14726
spec 14714 70 14727
+ 146 51
+ 14729 1
= 14730 12664
imp 14731 89
all 14732
imp 14733 89
= 842 14729
imp 14735 89
all 14736
imp 14737 89
+ 1403 51
= 1405 14739
imp 14740 89
all 14741
imp 14742 89
+ 14739 1
= 14744 5
imp 14745 89
all 14746
imp 14747 89
imp 14748 14712
imp 14743 14749
+ 148 51
spec 14725 14751 14726
spec 14750 4227 14752
= 11949 14751
= 841 1
imp 14755 14712
spec 110 11949 1776
spec 14756 14751 14757
= 1 14729
= 14729 1
spec 12855 51 12856
= 14729 12590
refl 14751
law 14763
subst 14762 148 355 11371 14764
subst 14760 12173 11968 14761 14765
subst 14759 14751 11968 14766 14764
s 355
+ 2664 51
= 1 14769
= 14769 1
+ 2664 0
s 14772
= 14773 193
add0 355
law 14775
refl 12179
law 14777
subst 14774 12178 355 14776 14778
addS 355 0
law 14780
subst 14771 12179 14768 14779 14781
refl 12173
law 14783
subst 14770 12173 14768 14782 14784
= 841 193
refl 11949
law 14787
subst 14786 148 355 11371 14788
subst 14755 14768 12173 14785 14789
subst 14755 12173 11968 14761 14790
subst 14755 11968 14751 14767 14791
mp 14754 14758 14792
mp 14738 14753 14793
+ 146 17
+ 14795 1
= 14796 12664
imp 14797 89
all 14798
imp 14799 89
= 14730 14795
imp 14801 89
all 14802
imp 14803 89
+ 1403 112
= 14744 14805
imp 14806 89
all 14807
imp 14808 89
+ 14805 1
= 14810 5
imp 14811 89
all 14812
imp 14813 89
imp 14814 14748
imp 14809 14815
+ 5344 51
+ 14817 1
= 14818 17
imp 14819 89
all 14820
imp 14821 89
= 14818 5
imp 14823 89
all 14824
imp 14825 89
imp 108 14826
imp 14822 14827
all 14828
+ 148 5
spec 125 14751 1776
spec 14829 14830 14831
spec 14816 4227 14832
= 147 146
imp 14834 89
all 14835
imp 14836 89
+ 1403 1
= 14838 1403
imp 14839 89
all 14840
imp 14841 89
+ 1403 5
= 14744 14843
imp 14844 89
all 14845
imp 14846 89
imp 308 14847
imp 14842 14848
+ 5344 1
= 14850 5344
imp 14851 89
all 14852
imp 14853 89
+ 5344 17
+ 14855 1
+ 5344 5
= 14856 14857
imp 14858 89
all 14859
imp 14860 89
imp 108 14861
imp 14854 14862
all 14863
* 309 252
+ 14865 1
= 14866 112
imp 14867 89
all 14868
imp 14869 89
+ 14865 17
+ 14871 1
= 14872 135
imp 14873 89
all 14874
imp 14875 89
imp 108 14876
imp 14870 14877
all 14878
all 14879
spec 144 148 1776
spec 14880 148 14881
spec 14864 51 14882
spec 14849 5 14883
spec 92 148 1776
mp 14837 14884 14885
mp 387 14886 1776
mp 14804 14833 14887
= 14830 4227
= 14795 1
imp 14890 14814
spec 110 14830 1776
spec 14891 4227 14892
= 1 12664
subst 14894 4227 12987 13136 13134
+ 355 5
spec 12855 5 12856
= 14795 42
refl 14830
law 14899
subst 14898 148 355 11371 14900
subst 14890 14896 12987 14897 14901
subst 14890 12987 4227 14895 14902
mp 14889 14893 14903
mp 14800 14888 14904
mp 14734 14794 14905
mp 14699 14728 14906
= 14704 4702
imp 14908 89
all 14909
imp 14910 89
imp 121 14911
imp 3767 14912
* 748 17
+ 14914 1
= 14915 5447
imp 14916 89
all 14917
imp 14918 89
imp 108 14919
imp 3818 14920
all 14921
* 2897 17
+ 14923 1
= 14924 148
imp 14925 89
all 14926
imp 14927 89
imp 108 14928
imp 3867 14929
all 14930
all 14931
spec 157 329 1776
spec 14932 17 14933
spec 14922 5 14934
spec 14913 1 14935
mp 840 14936 1776
mp 108 14937 1776
mp 14695 14907 14938
intro 14939
intro 14940
intro 14941
gen 14942
gen 14943
gen 14944
gen 14945
mp 853 14690 14946
intro 14947
imp 783 308
all 14949
imp 833 14950
all 14951
imp 720 308
all 14953
ind 833
imp 354 721
spec 723 5 1776
spec 14956 1 14957
mp 720 14958 1776
subst 3363 1 51 14959 3408
subst 308 51 1 14960 2210
intro 14961
gen 14962
mp 14954 14955 14963
= 5 5436
imp 14965 89
imp 5891 14966
imp 14967 89
imp 14968 89
all 14969
imp 14970 89
imp 5832 14971
imp 5263 89
imp 5070 14973
all 14974
spec 808 17 1776
spec 14975 5 14976
spec 14972 1 14977
mp 783 14978 1776
mp 799 1776 1776
intro 14980
intro 14981
mp 801 1776 14982
intro 14983
dne 14984
subst 5418 5 798 14985 5420
spec 815 112 14206
imp 5891 308
spec 14988 1 1776
mp 797 1776 1776
intro 14990
intro 14991
mp 801 1776 14992
intro 14993
dne 14994
mp 797 14989 14995
mp 308 14987 14996
mp 945 14997 1776
subst 308 798 5 14986 14998
mp 387 1776 14999
intro 15000
gen 15001
mp 804 14979 15002
intro 15003
dne 15004
intro 15005
gen 15006
intro 15007
gen 15008
mp 14952 14964 15009
intro 15010
gen 15011
mp 836 14948 15012
intro 15013
+ 12126 1
= 15015 69
imp 15016 89
all 15017
imp 15018 89
= 304 12126
imp 15020 89
all 15021
imp 15022 89
= 15015 5
imp 15024 89
all 15025
imp 15026 89
imp 15027 308
imp 15023 15028
spec 2600 12126 2601
spec 15029 59 15030
= 51 12126
= 51 1
imp 15033 308
spec 110 51 1776
spec 15034 12126 15035
= 1 12126
refl 12126
law 15038
subst 15037 12126 51 12141 15039
mp 15032 15036 15040
mp 15023 15031 15041
= 15015 148
imp 15043 89
all 15044
imp 15045 89
imp 308 15046
imp 499 15047
= 9562 4702
imp 15049 89
all 15050
imp 15051 89
imp 108 15052
imp 945 15053
all 15054
spec 9577 5 9578
spec 15055 51 15056
spec 15048 1 15057
mp 387 15058 1776
mp 308 15059 1776
mp 15019 15042 15060
intro 15061
intro 15062
gen 15063
gen 15064
mp 817 15014 15065
intro 15066
imp 5897 89
= 112 3710
imp 15069 89
imp 5935 15070
imp 15071 89
imp 15072 89
all 15073
imp 15074 89
s 13197
= 7 15076
imp 15077 89
all 15078
imp 15079 89
* 1 15076
+ 15081 5
= 112 15082
imp 15083 89
all 15084
imp 15085 89
imp 15086 89
imp 15080 15087
imp 15088 89
imp 15089 89
all 15090
imp 7229 89
all 15092
imp 15093 89
all 15094
spec 746 5 1776
spec 15095 1 15096
spec 744 112 15097
= 127 5299
imp 15099 89
imp 6034 15100
imp 15101 89
imp 15102 89
all 15103
imp 15104 89
spec 15103 1 1776
= 127 225
imp 15107 89
all 15108
imp 15109 89
imp 15110 89
imp 223 15111
imp 15112 89
= 395 244
imp 15114 89
all 15115
imp 15116 89
imp 15117 89
imp 242 15118
imp 15119 89
= 395 519
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
imp 518 15125
imp 15126 89
imp 15120 15127
imp 1445 15128
all 15129
all 15130
= 169 1450
imp 15132 89
all 15133
imp 15134 89
+ 1455 17
= 127 15136
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
imp 15135 15141
imp 15142 89
imp 15143 89
imp 15131 15144
imp 15145 89
imp 15146 89
imp 15113 15147
imp 15148 89
imp 15149 89
all 15150
imp 15151 89
spec 5933 17 1776
= 217 7298
imp 15154 89
all 15155
imp 15156 89
+ 7303 51
= 112 15158
imp 15159 89
all 15160
imp 15161 89
imp 15162 89
imp 15157 15163
imp 15164 89
* 256 127
s 15166
= 403 15167
imp 15168 89
all 15169
imp 15170 89
* 1 15167
+ 15172 401
= 252 15173
imp 15174 89
all 15175
imp 15176 89
imp 15177 89
imp 15171 15178
imp 15179 89
imp 1208 15180
imp 510 15181
all 15182
all 15183
imp 15184 15090
imp 15185 89
imp 15186 89
imp 15165 15187
imp 15188 89
spec 15150 5 1776
mp 15165 1776 1776
= 330 3008
imp 15192 89
all 15193
imp 15194 89
* 1264 252
s 15196
= 514 15197
imp 15198 89
all 15199
imp 15200 89
* 1 15197
+ 15202 512
= 395 15203
imp 15204 89
all 15205
imp 15206 89
imp 15207 89
imp 15201 15208
imp 15209 89
imp 8046 15210
imp 15195 15211
* 256 395
s 15213
= 1512 15214
imp 15215 89
all 15216
imp 15217 89
* 1 15214
+ 15219 1510
= 309 15220
imp 15221 89
all 15222
imp 15223 89
imp 15224 89
imp 15218 15225
imp 15226 89
imp 1084 15227
imp 3772 15228
all 15229
spec 15230 5 1776
spec 15212 1 15231
= 2026 2897
imp 15233 89
all 15234
imp 15235 89
imp 8278 2279
imp 8538 15237
spec 2682 395 2684
spec 15238 748 15239
mp 510 15240 1776
spec 102 395 1776
mp 15236 15241 15242
mp 5267 15232 15243
mp 1208 15244 1776
intro 15245
intro 15246
gen 15247
gen 15248
mp 15184 1776 15249
mp 15089 15250 1776
intro 15251
mp 15186 15191 15252
intro 15253
mp 15189 15190 15254
intro 15255
mp 15152 15153 15256
intro 15257
mp 5935 1776 15258
* 5271 17
s 15260
= 693 15261
imp 15262 89
all 15263
imp 15264 89
* 1 15261
+ 15266 691
= 112 15267
imp 15268 89
all 15269
imp 15270 89
imp 15271 89
imp 15265 15272
imp 15273 89
= 563 15261
imp 15275 89
all 15276
imp 15277 89
+ 15266 127
= 112 15279
imp 15280 89
all 15281
imp 15282 89
imp 15283 89
imp 15278 15284
imp 15285 89
* 3736 112
s 15287
= 1557 15288
imp 15289 89
all 15290
imp 15291 89
* 1 15288
+ 15293 252
= 127 15294
imp 15295 89
all 15296
imp 15297 89
imp 15298 89
imp 15292 15299
imp 15300 89
= 7 15288
imp 15302 89
all 15303
imp 15304 89
+ 15293 5
= 127 15306
imp 15307 89
all 15308
imp 15309 89
imp 15310 89
imp 15305 15311
imp 15312 89
imp 15313 6045
imp 15301 15314
* 3779 127
s 15316
= 169 15317
imp 15318 89
all 15319
imp 15320 89
* 1 15317
+ 15322 17
= 252 15323
imp 15324 89
all 15325
imp 15326 89
imp 15327 89
imp 15321 15328
imp 15329 89
= 7 15317
imp 15331 89
all 15332
imp 15333 89
+ 15322 5
= 252 15335
imp 15336 89
all 15337
imp 15338 89
imp 15339 89
imp 15334 15340
imp 15341 89
imp 15342 104
imp 15330 15343
all 15344
imp 8046 104
imp 8034 15346
all 15347
all 15348
= 309 664
imp 15350 89
all 15351
imp 15352 89
imp 15353 89
imp 662 15354
imp 15355 89
= 309 676
imp 15357 89
all 15358
imp 15359 89
imp 15360 89
imp 675 15361
imp 15362 89
imp 15363 104
imp 15356 15364
all 15365
all 15366
all 15367
spec 689 17 1776
spec 15368 5 15369
spec 15349 420 15370
spec 15345 112 15371
spec 15315 3710 15372
mp 15286 15373 1776
= 1557 531
imp 15375 89
all 15376
imp 15377 89
= 1984 748
imp 15379 89
all 15380
imp 15381 89
* 748 112
s 15383
= 7 15384
imp 15385 89
all 15386
imp 15387 89
* 1 15384
+ 15389 5
= 127 15390
imp 15391 89
all 15392
imp 15393 89
imp 15394 89
imp 15388 15395
imp 15396 89
= 312 15288
imp 15398 89
all 15399
imp 15400 89
+ 15293 310
= 127 15402
imp 15403 89
all 15404
imp 15405 89
imp 15406 89
imp 15401 15407
imp 15408 89
imp 15397 15409
imp 15382 15410
imp 5267 15181
all 15412
spec 15413 127 1776
spec 15411 1 15414
spec 92 420 1776
mp 15378 15415 15416
mp 15089 15417 1776
mp 15274 15374 15418
mp 15069 15259 15419
intro 15420
mp 15072 15106 15421
intro 15422
mp 15105 1776 15423
intro 15424
gen 15425
mp 15091 15098 15426
intro 15427
dne 15428
intro 15429
mp 771 1776 1776
intro 15431
intro 15432
mp 773 1776 15433
intro 15434
dne 15435
mp 771 15430 15436
intro 15437
mp 755 1776 1776
intro 15439
intro 15440
mp 773 1776 15441
intro 15442
dne 15443
mp 755 15438 15444
intro 15445
mp 774 1776 1776
intro 15447
intro 15448
mp 776 1776 15449
intro 15450
dne 15451
mp 774 15446 15452
intro 15453
mp 776 1776 7936
intro 15455
dne 15456
mp 232 15454 15457
intro 15458
mp 777 15459 1776
mp 15075 1776 15460
intro 15461
gen 15462
mp 779 1776 15463
intro 15464
dne 15465
mp 15068 1776 15466
intro 15467
gen 15468
mp 782 1776 15469
intro 15470
dne 15471
intro 15472
gen 15473
gen 15474
gen 15475
mp 809 15067 15476
intro 15477
imp 651 89
all 15479
+ 1032 5
= 15481 17
imp 15482 89
all 15483
imp 15484 89
imp 15485 89
imp 675 15486
imp 15487 89
imp 15488 89
all 15489
imp 15490 89
* 193 5
spec 735 15492 1776
spec 15491 17 15493
imp 683 89
all 15495
imp 15496 89
spec 15495 1 1776
= 15481 252
imp 15499 89
all 15500
imp 15501 89
imp 15502 89
imp 675 15503
imp 15504 89
imp 15505 683
* 958 1
+ 15507 5
= 15508 395
imp 15509 89
all 15510
imp 15511 89
imp 15512 89
imp 7098 15513
imp 15514 89
imp 15515 7107
all 15516
= 644 309
imp 15518 89
all 15519
imp 15520 89
imp 15521 89
imp 242 15522
imp 15523 89
= 309 244
imp 15525 89
all 15526
imp 15527 89
imp 15528 89
imp 242 15529
imp 15530 89
imp 15524 15531
all 15532
all 15533
spec 740 112 1776
spec 15534 17 15535
spec 15517 5 15536
spec 15506 1 15537
mp 651 15538 1776
mp 251 15498 15539
intro 15540
mp 15497 1776 15541
intro 15542
gen 15543
mp 15480 15494 15544
intro 15545
dne 15546
gen 15547
gen 15548
gen 15549
mp 747 15478 15550
intro 15551
mp 242 1776 1776
intro 15553
intro 15554
mp 650 1776 15555
intro 15556
dne 15557
mp 242 1776 15558
mp 648 1776 1776
intro 15560
intro 15561
mp 650 1776 15562
intro 15563
dne 15564
spec 666 1 1776
= 252 1
+ 9439 17
= 15568 42
= 1032 663
spec 66 238 1776
spec 15570 1 15571
refl 644
law 15573
subst 15569 643 243 15572 15574
= 1 15568
subst 15576 644 127 1776 15574
subst 15567 644 244 15575 15577
mp 245 15566 15578
intro 15579
mp 668 1776 15580
intro 15581
gen 15582
mp 647 15565 15583
intro 15584
dne 15585
mp 248 15559 15586
intro 15587
intro 15588
gen 15589
gen 15590
gen 15591
gen 15592
mp 741 15552 15593
intro 15594
= 629 168
imp 15596 89
all 15597
imp 15598 89
imp 15599 89
imp 628 15600
imp 15601 89
imp 15602 89
all 15603
imp 15604 89
imp 734 15605
all 15606
= 7 168
imp 15608 89
all 15609
imp 15610 89
+ 13329 5
= 15612 0
imp 15613 89
all 15614
imp 15615 89
imp 15616 89
imp 15611 15617
imp 15618 89
imp 15619 89
all 15620
imp 15621 89
ind 734
+ 58 0
= 15624 0
imp 15625 89
all 15626
imp 15627 89
imp 15628 89
imp 483 15629
imp 15630 89
spec 15620 0 1776
* 193 0
+ 15633 0
= 15634 0
spec 15626 0 1776
* 6 0
+ 15637 0
= 15638 1
mul0 193
law 15640
add0 15633
law 15642
subst 15639 15633 0 15641 15643
mp 15635 15636 15644
intro 15645
mp 15628 14153 15646
intro 15647
mp 15631 15632 15648
intro 15649
mp 15622 15623 15650
+ 600 5
= 15652 329
imp 15653 89
all 15654
imp 15655 89
imp 15656 89
imp 11634 15657
imp 15658 89
imp 15659 89
all 15660
imp 15661 89
mp 728 1776 1776
intro 15663
intro 15664
mp 730 1776 15665
intro 15666
dne 15667
+ 12737 5
= 15669 420
imp 15670 89
all 15671
imp 15672 89
imp 15673 89
imp 11717 15674
imp 15675 89
imp 15676 89
all 15677
imp 15678 89
= 6 329
imp 15680 89
= 7337 420
imp 15682 89
all 15683
imp 15684 89
+ 600 168
= 15686 329
imp 15687 89
all 15688
imp 15689 89
imp 15690 89
imp 15685 15691
imp 15692 89
spec 15677 6 1776
imp 12560 89
= 1265 5
imp 15696 89
all 15697
imp 15698 89
imp 15695 15699
imp 2279 15700
spec 210 6 1776
spec 15701 329 15702
mp 8698 15703 1776
mp 15681 15704 1776
mp 15685 1776 15705
+ 616 6
= 15707 168
spec 15688 1 1776
+ 421 168
= 15710 1
s 629
+ 421 17
s 15713
= 15714 193
refl 15712
law 15716
subst 15715 629 17 1776 15717
addS 616 5
law 15719
subst 15711 15712 168 15718 15720
mp 15708 15709 15721
intro 15722
mp 15690 15706 15723
intro 15724
mp 15693 15694 15725
intro 15726
mp 15679 1776 15727
intro 15728
+ 600 0
= 15730 329
imp 15731 89
all 15732
imp 15733 89
imp 15734 89
imp 9551 15735
imp 15736 89
spec 15677 0 1776
spec 483 112 1776
mp 9551 1776 15739
* 329 193
+ 15741 0
= 15742 168
spec 15732 193 1776
* 420 6
+ 15745 0
= 15746 1
+ 616 329
+ 421 420
= 15749 1
+ 64 1
+ 64 168
= 15751 15752
= 1 420
subst 14211 6 329 1776 14441
refl 329
law 15756
subst 15754 329 6 15755 15757
+ 58 6
refl 15759
law 15760
subst 15753 6 329 15758 15761
subst 15750 15707 168 15721 15762
mulS 329 1
law 15764
add0 15741
law 15766
subst 15747 15741 15748 15765 15767
subst 15747 15748 168 15763 15768
mp 15743 15744 15769
intro 15770
mp 15734 15740 15771
intro 15772
mp 15737 15738 15773
intro 15774
mp 15679 1776 15775
intro 15776
mp 15681 15729 15777
intro 15778
dne 15779
mp 15679 1776 15780
intro 15781
gen 15782
mp 727 15668 15783
intro 15784
dne 15785
intro 15786
mp 628 1776 1776
intro 15788
intro 15789
mp 730 1776 15790
intro 15791
dne 15792
mp 628 15787 15793
mp 15662 1776 15794
intro 15795
gen 15796
mp 733 1776 15797
intro 15798
dne 15799
intro 15800
gen 15801
mp 15607 15651 15802
gen 15803
mp 736 15595 15804
intro 15805
= 5 51
= 17 51
= 563 7298
imp 15809 89
all 15810
imp 15811 89
+ 7303 127
= 112 15813
imp 15814 89
all 15815
imp 15816 89
imp 15817 89
imp 15812 15818
imp 15819 89
= 112 1
imp 7311 15821
imp 15820 15822
= 169 7260
imp 15824 89
all 15825
imp 15826 89
+ 7265 17
= 127 15828
imp 15829 89
all 15830
imp 15831 89
imp 15832 89
imp 15827 15833
imp 15834 89
= 7 7260
imp 15836 89
all 15837
imp 15838 89
+ 7265 5
= 127 15840
imp 15841 89
all 15842
imp 15843 89
imp 15844 89
imp 15839 15845
imp 15846 89
imp 15847 104
imp 15835 15848
all 15849
= 395 664
imp 15851 89
all 15852
imp 15853 89
imp 15854 89
imp 662 15855
imp 15856 89
= 395 676
imp 15858 89
all 15859
imp 15860 89
imp 15861 89
imp 675 15862
imp 15863 89
imp 15864 104
imp 15857 15865
all 15866
all 15867
all 15868
spec 689 5 1776
spec 15869 1 15870
spec 687 0 15871
spec 15850 17 15872
spec 15823 51 15873
mp 342 15874 1776
mp 232 15875 1776
intro 15876
mp 342 1776 1776
intro 15878
intro 15879
mp 710 1776 15880
intro 15881
dne 15882
mp 342 15877 15883
intro 15884
mp 709 1776 1776
intro 15886
intro 15887
mp 710 1776 15888
intro 15889
dne 15890
mp 709 15885 15891
intro 15892
mp 711 1776 1776
intro 15894
intro 15895
mp 713 1776 15896
intro 15897
dne 15898
mp 711 15893 15899
intro 15900
mp 713 1776 7936
intro 15902
dne 15903
mp 232 15901 15904
intro 15905
mp 714 15906 1776
mp 15808 1776 15907
intro 15908
gen 15909
mp 716 1776 15910
intro 15911
dne 15912
mp 15807 1776 15913
intro 15914
gen 15915
mp 719 1776 15916
intro 15917
dne 15918
intro 15919
gen 15920
gen 15921
mp 724 15806 15922
intro 15923
+ 1032 17
= 15925 252
imp 15926 89
all 15927
imp 15928 89
imp 15929 89
imp 662 15930
imp 15931 89
+ 9604 112
= 15933 395
imp 15934 89
all 15935
imp 15936 89
imp 15937 89
imp 9420 15938
imp 15939 89
= 7 8788
imp 15941 89
all 15942
imp 15943 89
+ 9604 5
= 15945 395
imp 15946 89
all 15947
imp 15948 89
imp 15949 89
imp 15944 15950
imp 15951 89
imp 15952 2811
imp 15940 15953
+ 9616 17
= 15955 309
imp 15956 89
all 15957
imp 15958 89
imp 15959 89
imp 8823 15960
imp 15961 89
= 7 8819
imp 15963 89
all 15964
imp 15965 89
+ 9616 5
= 15967 309
imp 15968 89
all 15969
imp 15970 89
imp 15971 89
imp 15966 15972
imp 15973 89
imp 15974 104
imp 15962 15975
all 15976
= 617 400
imp 15978 89
all 15979
imp 15980 89
imp 15981 89
imp 615 15982
imp 15983 89
= 629 400
imp 15985 89
all 15986
imp 15987 89
imp 15988 89
imp 628 15989
imp 15990 89
imp 15991 104
imp 15984 15992
all 15993
all 15994
spec 641 127 1776
spec 15995 237 15996
spec 15977 5 15997
spec 15954 1 15998
+ 8793 5
= 395 16000
imp 16001 89
all 16002
imp 16003 89
imp 16004 89
imp 15944 16005
imp 16006 89
imp 16007 15952
+ 9638 5
= 16009 309
imp 16010 89
all 16011
imp 16012 89
imp 16013 89
imp 1075 16014
imp 16015 89
imp 1084 16016
all 16017
= 400 244
imp 16019 89
all 16020
imp 16021 89
imp 16022 89
imp 242 16023
imp 16024 89
= 644 400
imp 16026 89
all 16027
imp 16028 89
imp 16029 89
imp 242 16030
imp 16031 89
imp 16025 16032
all 16033
all 16034
spec 655 127 1776
spec 16035 112 16036
spec 16018 17 16037
spec 16008 5 16038
mp 671 16039 1776
mp 15932 15999 16040
spec 16008 1 16038
mp 683 16042 1776
mp 15505 16041 16043
intro 16044
intro 16045
gen 16046
gen 16047
gen 16048
gen 16049
gen 16050
mp 690 15924 16051
intro 16052
mp 250 1776 15555
intro 16054
dne 16055
mp 242 1776 16056
spec 15927 1 1776
= 15568 1
subst 16059 244 127 9361 15575
mp 645 16058 16060
intro 16061
mp 15929 1776 16062
intro 16063
gen 16064
mp 247 9351 16065
intro 16066
dne 16067
mp 648 16057 16068
intro 16069
intro 16070
gen 16071
gen 16072
gen 16073
gen 16074
mp 656 16053 16075
intro 16076
imp 602 89
all 16078
= 598 15713
= 9980 5531
= 127 112
imp 16081 16082
= 5510 13
= 252 5
imp 16084 16085
all 16086
spec 46 112 1776
spec 16087 17 16088
spec 16083 421 16089
+ 13197 127
= 16091 1
= 395 1
+ 12737 112
+ 13197 112
= 16094 16095
= 330 531
imp 16097 89
all 16098
imp 16099 89
= 563 748
imp 16101 89
all 16102
imp 16103 89
+ 532 112
= 16105 395
+ 12737 127
= 16107 395
imp 16108 204
imp 16106 16109
imp 16104 16110
= 1557 2897
imp 16112 89
all 16113
imp 16114 89
+ 1449 127
= 16116 309
* 748 1
+ 16118 252
= 16119 309
imp 16120 204
imp 16117 16121
imp 16115 16122
all 16123
= 1984 3008
imp 16125 89
all 16126
imp 16127 89
+ 2898 252
= 16129 400
* 2897 1
+ 16131 17
= 16132 400
imp 16133 204
imp 16130 16134
imp 16128 16135
all 16136
all 16137
= 563 3768
imp 16139 89
all 16140
imp 16141 89
+ 3247 112
= 16143 511
* 3008 1
+ 16145 17
= 16146 511
imp 16147 204
imp 16144 16148
imp 16142 16149
all 16150
all 16151
all 16152
= 598 1509
= 601 1509
imp 16155 204
imp 16154 16156
imp 597 16157
all 16158
all 16159
all 16160
all 16161
spec 610 252 1776
spec 16162 127 16163
spec 16153 17 16164
spec 16138 112 16165
spec 16124 1 16166
spec 16111 5 16167
mp 16100 16168 1776
mp 602 16169 1776
mp 599 16170 1776
mp 108 2815 16171
= 1557 748
imp 16173 89
all 16174
imp 16175 89
= 16091 395
= 16094 395
imp 16178 451
imp 16177 16179
imp 16176 16180
= 1984 2897
imp 16182 89
all 16183
imp 16184 89
+ 1449 252
= 16186 309
+ 16118 127
= 16188 309
imp 16189 204
imp 16187 16190
imp 16185 16191
all 16192
= 2929 3008
imp 16194 89
all 16195
imp 16196 89
+ 2898 395
= 16198 400
imp 16199 16134
imp 16197 16200
all 16201
all 16202
spec 16153 112 16164
spec 16203 17 16204
spec 16193 5 16205
spec 16181 1 16206
mp 597 16207 1776
mp 599 16208 1776
mp 602 16209 1776
mp 204 16172 16210
subst 5418 5 1 16211 5420
subst 3363 1 5 16212 3408
refl 15713
law 16214
subst 16096 5 1 16213 16215
= 1 16105
refl 601
law 16218
subst 16217 601 252 1776 16219
subst 16093 601 15713 16216 16220
subst 16092 252 15713 16221 1776
mp 16080 16090 16222
mp 6044 1776 16223
intro 16224
gen 16225
mp 16079 1776 16226
intro 16227
dne 16228
mp 37 1776 16229
intro 16230
gen 16231
mp 620 1776 16232
intro 16233
dne 16234
intro 16235
mp 633 1776 1776
intro 16237
intro 16238
mp 635 1776 16239
intro 16240
dne 16241
mp 633 16236 16242
intro 16243
mp 635 1776 15790
intro 16245
dne 16246
mp 628 16244 16247
intro 16248
mp 636 16249 1776
intro 16250
mp 621 1776 1776
intro 16252
intro 16253
mp 623 1776 16254
intro 16255
dne 16256
mp 621 16251 16257
intro 16258
mp 615 1776 1776
intro 16260
intro 16261
mp 623 1776 16262
intro 16263
dne 16264
mp 615 16259 16265
intro 16266
mp 624 16267 1776
intro 16268
intro 16269
gen 16270
gen 16271
gen 16272
gen 16273
mp 642 16077 16274
intro 16275
s 16091
+ 16277 1
= 16278 16091
imp 16279 89
all 16280
imp 16281 89
spec 181 598 1776
+ 16105 1
= 16284 16091
imp 16285 89
all 16286
imp 16287 89
= 16278 16105
imp 16289 89
all 16290
imp 16291 89
+ 15383 252
s 16293
+ 16294 1
+ 14914 127
= 16295 16296
imp 16297 89
all 16298
imp 16299 89
+ 16296 1
= 16301 5
imp 16302 89
all 16303
imp 16304 89
= 16295 5
imp 16306 89
all 16307
imp 16308 89
imp 16305 16309
imp 16300 16310
* 2897 127
+ 16312 395
s 16313
+ 16314 1
= 16315 17
imp 16316 89
all 16317
imp 16318 89
= 16315 5
imp 16320 89
all 16321
imp 16322 89
imp 108 16323
imp 16319 16324
all 16325
s 598
spec 125 16327 1776
spec 16326 601 16328
spec 16311 598 16329
+ 13197 531
+ 16331 1
= 16332 16105
imp 16333 89
all 16334
imp 16335 89
= 16278 16331
imp 16337 89
all 16338
imp 16339 89
+ 15383 748
= 16295 16341
imp 16342 89
all 16343
imp 16344 89
+ 16341 1
= 16346 5
imp 16347 89
all 16348
imp 16349 89
imp 16350 16309
imp 16345 16351
spec 16326 15749 16328
spec 16352 601 16353
+ 13197 420
+ 16355 1
= 16356 16331
imp 16357 89
all 16358
imp 16359 89
= 16278 16355
imp 16361 89
all 16362
imp 16363 89
+ 15383 531
= 16295 16365
imp 16366 89
all 16367
imp 16368 89
+ 16365 1
= 16370 5
imp 16371 89
all 16372
imp 16373 89
imp 16374 16309
imp 16369 16375
+ 421 329
spec 16326 16377 16328
spec 16376 15749 16378
= 16327 16377
= 16277 1
imp 16381 16309
spec 110 16327 1776
spec 16382 16377 16383
= 1 16355
addS 421 112
law 16386
refl 16377
law 16388
subst 16385 16377 16327 16387 16389
mp 16380 16384 16390
mp 16364 16379 16391
+ 13197 1
= 16393 13197
imp 16394 89
all 16395
imp 16396 89
+ 15383 1
= 16398 15383
imp 16399 89
all 16400
imp 16401 89
+ 15383 5
= 16370 16403
imp 16404 89
all 16405
imp 16406 89
imp 2291 16407
imp 16402 16408
+ 16312 1
= 16410 16312
imp 16411 89
all 16412
imp 16413 89
+ 16312 17
+ 16415 1
+ 16312 5
= 16416 16417
imp 16418 89
all 16419
imp 16420 89
imp 108 16421
imp 16414 16422
all 16423
+ 7797 1
= 16425 112
imp 16426 89
all 16427
imp 16428 89
+ 7797 17
+ 16430 1
= 16431 135
imp 16432 89
all 16433
imp 16434 89
imp 108 16435
imp 16429 16436
all 16437
all 16438
spec 144 421 1776
spec 16439 421 16440
spec 16424 329 16441
spec 16409 420 16442
spec 92 421 1776
mp 16397 16443 16444
mp 597 16445 1776
mp 16360 16392 16446
mp 16340 16354 16447
+ 532 1
= 16449 16105
imp 16450 89
all 16451
imp 16452 89
= 16332 532
imp 16454 89
all 16455
imp 16456 89
= 16346 14914
imp 16458 89
all 16459
imp 16460 89
= 14915 5
imp 16462 89
all 16463
imp 16464 89
imp 16465 16350
imp 16461 16466
+ 16312 2897
+ 16468 1
= 16469 17
imp 16470 89
all 16471
imp 16472 89
= 16469 5
imp 16474 89
all 16475
imp 16476 89
imp 108 16477
imp 16473 16478
all 16479
spec 125 15749 1776
spec 16480 600 16481
spec 16467 601 16482
* 531 168
+ 16484 1
= 16485 532
imp 16486 89
all 16487
imp 16488 89
= 16332 16484
imp 16490 89
all 16491
imp 16492 89
* 748 329
= 16346 16494
imp 16495 89
all 16496
imp 16497 89
+ 16494 1
= 16499 5
imp 16500 89
all 16501
imp 16502 89
imp 16503 16350
imp 16498 16504
spec 16480 15745 16481
spec 16505 600 16506
= 15749 15745
= 16331 1
imp 16509 16350
spec 110 15749 1776
spec 16510 15745 16511
= 1 16484
mulS 420 5
law 16514
refl 15745
law 16516
subst 16513 15745 15749 16515 16517
mp 16508 16512 16518
mp 16493 16507 16519
= 16499 1449
imp 16521 89
all 16522
imp 16523 89
imp 2279 16524
imp 15382 16525
= 2929 2897
imp 16527 89
all 16528
imp 16529 89
= 14924 2898
imp 16531 89
all 16532
imp 16533 89
imp 108 16534
imp 16530 16535
all 16536
= 3009 112
imp 16538 89
all 16539
imp 16540 89
* 3008 17
+ 16542 1
= 16543 148
imp 16544 89
all 16545
imp 16546 89
imp 108 16547
imp 16541 16548
all 16549
all 16550
spec 157 420 1776
spec 16551 420 16552
spec 16537 6 16553
spec 16526 1 16554
mp 15378 16555 15416
mp 186 16556 1776
mp 16489 16520 16557
mp 16457 16483 16558
= 601 601
spec 16451 17 1776
mp 16560 16561 16219
intro 16562
mp 16453 16559 16563
mp 16336 16448 16564
mp 16292 16330 16565
= 601 598
= 16105 1
imp 16568 16305
spec 110 601 1776
spec 16569 598 16570
= 1 16091
refl 598
law 16573
subst 16572 598 252 1776 16574
subst 16568 252 598 16575 1776
mp 16567 16571 16576
mp 16288 16566 16577
mp 16282 16283 16578
intro 16579
imp 204 89
spec 485 5 3531
mp 16581 16582 1776
mp 186 16580 16583
intro 16584
dne 16585
intro 16586
intro 16587
intro 16588
gen 16589
gen 16590
gen 16591
gen 16592
gen 16593
gen 16594
mp 611 16276 16595
intro 16596
imp 3350 1253
imp 1500 16598
spec 6420 112 6421
spec 16599 51 16600
mp 495 16601 1776
mp 503 16602 1776
mp 6414 6415 16603
intro 16604
dne 16605
intro 16606
mp 504 1776 16607
= 113 0
imp 16609 89
all 16610
imp 16611 89
imp 1117 308
imp 945 16613
spec 2600 17 2601
spec 16614 0 16615
mp 499 16616 1776
imp 15821 1117
spec 110 17 1776
spec 16618 0 16619
mp 505 16620 1776
mp 16612 16617 16621
mp 1302 6442 16622
intro 16623
dne 16624
intro 16625
mp 506 1776 16626
spec 574 1 1776
mp 456 8749 1776
intro 16629
mp 459 7013 16630
intro 16631
mp 462 16628 16632
intro 16633
intro 16634
intro 16635
mp 578 16627 16636
intro 16637
mp 581 16608 16638
intro 16639
intro 16640
intro 16641
intro 16642
intro 16643
intro 16644
gen 16645
gen 16646
gen 16647
gen 16648
mp 593 16597 16649
intro 16650
mp 186 1776 16583
intro 16652
dne 16653
intro 16654
gen 16655
gen 16656
mp 491 16651 16657
intro 16658
imp 3363 89
spec 209 5 11835
imp 912 451
spec 206 5 1776
spec 16662 1 16663
mp 200 16664 1776
mp 204 16661 16665
spec 14340 1 14341
subst 3363 1 5 1776 3408
mp 104 16667 16668
mp 108 1776 16669
intro 16670
mp 16660 16666 16671
intro 16672
gen 16673
gen 16674
mp 487 16659 16675
intro 16676
imp 97 483
spec 175 0 1776
spec 16678 1 16679
mp 97 16680 4308
gen 16681
mp 484 16677 16682
intro 16683
mp 470 1776 1776
intro 16685
intro 16686
mp 472 1776 16687
intro 16688
dne 16689
mp 467 1776 1776
intro 16691
intro 16692
mp 469 16690 16693
intro 16694
dne 16695
mp 383 16696 1776
mp 387 16697 1776
intro 16698
intro 16699
intro 16700
gen 16701
gen 16702
gen 16703
mp 479 16684 16704
intro 16705
imp 709 276
imp 16707 89
imp 16708 89
imp 232 16709
imp 16710 89
imp 16711 89
all 16712
imp 16713 89
imp 16714 89
all 16715
imp 16716 89
= 7 7297
imp 16718 89
all 16719
imp 16720 89
imp 16721 89
imp 308 16722
imp 16723 89
imp 16724 89
imp 16717 16725
imp 16726 89
spec 366 51 1776
spec 287 5 1776
mp 16717 1776 16729
= 1 7297
refl 218
law 16732
subst 16731 218 5 11430 16733
subst 186 5 218 16734 1776
mp 16721 8657 16735
intro 16736
mp 16724 16730 16737
intro 16738
mp 16727 16728 16739
intro 16740
intro 16741
intro 16742
mp 370 6410 16743
intro 16744
mp 373 6409 16745
intro 16746
intro 16747
gen 16748
gen 16749
mp 379 16706 16750
intro 16751
= 51 225
imp 16753 89
all 16754
imp 16755 89
imp 16756 89
imp 223 16757
imp 16758 89
= 51 244
imp 16760 89
all 16761
imp 16762 89
imp 16763 89
imp 242 16764
imp 16765 89
s 452
+ 16767 1
= 16768 258
imp 16769 89
all 16770
imp 16771 89
+ 263 452
= 51 16773
imp 16774 89
all 16775
imp 16776 89
imp 16777 89
imp 16772 16778
imp 16779 89
imp 16766 16780
imp 236 16781
all 16782
all 16783
imp 16759 89
imp 16784 16785
imp 16786 89
imp 16787 89
imp 16759 16788
imp 16789 89
imp 16790 89
all 16791
imp 16792 89
spec 285 51 1776
s 12126
= 217 16795
imp 16796 89
all 16797
imp 16798 89
* 1 16795
+ 16800 51
= 51 16801
imp 16802 89
all 16803
imp 16804 89
imp 16805 89
imp 16799 16806
imp 16807 89
* 168 51
s 16809
= 7 16810
imp 16811 89
all 16812
imp 16813 89
* 1 16810
+ 16815 5
= 51 16816
imp 16817 89
all 16818
imp 16819 89
imp 16820 89
imp 16814 16821
imp 16822 89
+ 14768 1
* 256 51
s 16825
= 16824 16826
imp 16827 89
all 16828
imp 16829 89
* 1 16826
+ 16831 355
= 51 16832
imp 16833 89
all 16834
imp 16835 89
imp 16836 89
imp 16830 16837
imp 16838 89
imp 16823 16839
imp 236 16840
all 16841
all 16842
imp 16808 89
imp 16843 16844
imp 16845 89
imp 16846 89
imp 16808 16847
imp 16848 89
spec 16791 51 1776
+ 216 0
= 16851 16795
spec 16797 0 1776
= 16851 1
+ 51 51
= 1 16795
= 16795 1
= 1 16855
= 16855 1
+ 51 0
s 16860
= 16861 193
add0 51
law 16863
refl 16861
law 16865
subst 16862 16860 51 16864 16866
addS 51 0
law 16868
subst 16859 16861 216 16867 16869
refl 16855
law 16871
subst 16858 16855 216 16870 16872
= 16795 193
refl 16795
law 16875
subst 16874 12126 51 12141 16876
subst 16857 216 16855 16873 16877
subst 16856 16795 16855 16878 16876
+ 16855 0
add0 16855
law 16881
= 16851 12595
refl 16851
law 16884
subst 16883 216 16855 16873 16885
subst 16854 16880 16855 16882 16886
subst 16854 16855 16795 16879 16887
mp 16852 16853 16888
intro 16889
mp 16799 1776 16890
* 0 16795
+ 16892 51
= 51 16893
spec 16803 0 1776
= 1 16893
= 16893 1
+ 0 51
spec 3 51 1776
= 16893 12590
= 16892 1
* 0 16855
spec 49 16855 1776
= 16892 48
refl 16892
law 16905
subst 16904 16795 16855 16878 16906
subst 16901 16902 0 16903 16907
refl 16893
law 16909
subst 16900 16892 0 16908 16910
subst 16897 16898 51 16899 16911
subst 16896 16893 51 16912 16910
mp 16894 16895 16913
intro 16914
mp 16805 16891 16915
intro 16916
mp 16808 1776 16917
mp 16843 1776 8744
mp 16808 16919 16917
intro 16920
mp 16846 16918 16921
intro 16922
mp 16849 16850 16923
intro 16924
mp 16793 16794 16925
intro 16926
gen 16927
mp 288 16752 16928
intro 16929
spec 2682 1 2684
spec 11611 5 16931
spec 7620 1 7621
mp 108 16933 1776
mp 187 16934 1776
mp 186 16932 16935
mp 204 16936 1776
mp 2657 2658 16937
intro 16938
dne 16939
intro 16940
intro 16941
gen 16942
gen 16943
mp 215 16930 16944
intro 16945
spec 838 1 1776
+ 420 5
= 16948 1
= 1 133
refl 135
law 16951
subst 16950 135 17 1776 16952
subst 6048 17 135 16953 6056
= 16948 128
+ 51 5531
+ 112 193
+ 127 6
= 1 16958
= 16958 1
+ 127 10189
= 16961 1
+ 51 5584
= 16963 304
spec 10419 1 10420
refl 5563
law 16966
subst 16964 113 5531 16965 16967
+ 127 304
+ 51 128
= 16969 16970
spec 10431 51 10432
spec 16971 1 16972
subst 16962 5563 16956 16968 16973
= 16958 128
refl 16957
law 16976
subst 16975 193 304 12609 16977
subst 16960 5562 16956 16974 16978
subst 16959 16957 16956 16979 16977
+ 5504 1
+ 5560 5
= 16982 1
+ 5560 1
= 16984 16970
spec 12001 112 12002
spec 16985 1 16986
subst 16983 5563 16956 16968 16987
= 16948 13
refl 330
law 16990
subst 16989 329 5504 11017 16991
subst 16949 16981 16956 16988 16992
subst 16949 16956 16957 16980 16993
subst 16955 193 5 6329 16994
subst 16949 135 17 16954 16995
mp 1662 16947 16996
intro 16997
mp 840 1776 16998
intro 16999
gen 17000
mp 196 6322 17001
intro 17002
dne 17003
mp 1665 1776 17004
intro 17005
= 112 113
subst 17007 0 1 4605 5252
subst 15821 25 5 1776 17008
mp 37 1776 17009
intro 17010
dne 17011
mp 1665 1776 17012
intro 17013
mp 192 17006 17014
intro 17015
dne 17016
mp 1665 1776 17017
intro 17018
gen 17019
mp 107 1776 17020
intro 17021
dne 17022
intro 17023
intro 17024
gen 17025
gen 17026
mp 211 16946 17027
intro 17028
= 8 168
imp 17030 89
all 17031
imp 17032 89
imp 488 17033
all 17034
imp 206 17035
all 17036
imp 97 89
imp 17038 1306
all 17039
ind 206
mp 97 1776 4308
intro 17042
dne 17043
intro 17044
gen 17045
mp 17040 17041 17046
= 25 329
imp 17048 89
all 17049
imp 17050 89
spec 175 1 1776
spec 174 17 17052
imp 2311 562
spec 17054 1 1776
= 563 6
imp 17056 89
all 17057
imp 17058 89
imp 1117 17059
spec 175 17 1776
spec 17060 1 17061
mp 121 17062 1776
subst 1669 193 5 6329 17063
mp 1665 1776 17064
intro 17065
mp 912 17055 17066
mp 451 17053 17067
subst 6605 193 5 6329 17068
mp 17051 1776 17069
intro 17070
gen 17071
mp 196 6322 17072
intro 17073
dne 17074
mp 17033 1776 17075
intro 17076
spec 97 6 1776
subst 1263 0 1 4605 17078
mp 17033 1776 17079
intro 17080
mp 192 17077 17081
intro 17082
dne 17083
intro 17084
gen 17085
intro 17086
gen 17087
mp 17037 17047 17088
mp 207 17029 17089
intro 17090
= 193 0
imp 17092 89
= 6 193
imp 17094 89
all 17095
imp 17096 89
imp 17093 17097
imp 198 17098
all 17099
imp 297 89
= 0 193
imp 17102 89
all 17103
imp 17104 89
imp 17101 17105
ind 198
mp 297 1776 2203
intro 17108
dne 17109
intro 17110
mp 17106 17107 17111
= 193 193
spec 17095 1 1776
refl 193
law 17115
mp 17113 17114 17116
intro 17117
intro 17118
intro 17119
gen 17120
mp 17100 17112 17121
mp 199 17091 17122
intro 17123
mp 186 16932 1776
spec 110 1 1776
spec 109 5 17126
subst 5418 5 1 1776 5420
mp 3363 17127 17128
mp 204 17125 17129
mp 2657 2658 17130
intro 17131
intro 17132
gen 17133
gen 17134
mp 190 17124 17135
intro 17136
nz 1
law 17138
+ 5 193
= 17140 12565
+ 1 6
= 17142 12595
imp 17143 1254
+ 1 168
= 17145 13
= 168 5
imp 17146 17147
all 17148
spec 46 193 1776
spec 17149 0 17150
spec 17144 5 17151
+ 17 6
= 17153 1
= 1 5245
refl 12565
law 17156
subst 17155 12565 5 12569 17157
subst 12545 5 12565 17158 1776
+ 17 10189
= 17160 1
+ 17 304
= 17162 12554
spec 10273 51 10274
spec 17163 1 17164
subst 17161 11472 12542 12552 17165
= 17153 25
refl 17140
law 17168
subst 17167 193 304 12609 17169
subst 17154 11471 12542 17166 17170
subst 17154 12542 7 12584 17171
subst 17154 7 12565 17159 17172
mp 17141 17152 17173
mp 17092 17139 17174
mp 89 1776 17175
intro 17176
gen 17177
mp 179 1776 17178
intro 17179
dne 17180
intro 17181
gen 17182
mp 182 17137 17183
intro 17184
spec 14451 1 1776
+ 329 5
= 17187 193
= 1 135
refl 25
law 17190
subst 17189 25 5 1776 17191
subst 5418 5 25 17192 5420
= 17187 1
+ 51 42
s 25
s 135
= 1 17197
= 17197 1
+ 42 51
+ 5 112
+ 17201 51
= 17202 1
+ 1 5502
spec 11473 17 11475
+ 1 5530
+ 5 5535
= 17207 8
refl 17206
law 17209
subst 17208 5530 5502 5534 17210
+ 17201 1
= 17212 10271
spec 22 17 9976
spec 17213 51 17214
subst 17203 17206 17204 17211 17215
subst 17203 17204 17195 17205 17216
s 42
= 1 17202
+ 42 0
s 17220
+ 17201 0
s 17222
= 17223 193
add0 42
law 17225
refl 17221
law 17227
subst 17224 17220 42 17226 17228
addS 42 0
law 17230
subst 17203 17221 17218 17229 17231
refl 17200
law 17233
subst 17219 17200 17218 17232 17234
= 17197 193
spec 5532 1 5533
refl 17196
law 17238
subst 17236 25 42 17237 17239
subst 17199 17218 17200 17235 17240
subst 17199 17200 17195 17217 17241
subst 17198 17196 17195 17242 17239
+ 5504 5
= 17244 1
+ 51 135
= 17246 304
refl 12554
law 17248
subst 17247 25 42 17237 17249
= 16981 5563
spec 12001 17 12002
spec 17251 1 17252
subst 17245 12554 17195 17250 17253
= 17187 13
refl 169
law 17256
subst 17255 168 5502 5550 17257
subst 17194 12553 17195 17254 17258
subst 17194 17195 17196 17243 17259
subst 17188 25 5 17193 17260
mp 170 17186 17261
intro 17262
mp 14453 1776 17263
intro 17264
gen 17265
mp 107 1776 17266
intro 17267
dne 17268
intro 17269
gen 17270
gen 17271
mp 176 17185 17272
intro 17273
spec 130 1 1776
+ 113 5
= 17276 18
= 5585 113
= 5584 112
imp 17278 17279
= 8198 8
= 8197 5
imp 17281 17282
all 17283
spec 40 113 1776
spec 17284 17 17285
spec 17280 5 17286
+ 5584 17
= 17288 1
+ 1 17201
+ 133 5
= 1 17291
= 17291 1
+ 5497 5
= 17294 1
+ 5 5531
spec 32 112 10289
+ 17 5584
= 17298 25
refl 10271
law 17300
subst 17299 113 5531 16965 17301
+ 5497 1
+ 17 128
= 17303 17304
spec 9934 112 9935
spec 17305 1 17306
subst 17295 10271 17296 17302 17307
subst 17295 17296 17290 17297 17308
= 17291 13
spec 10419 5 10420
refl 159
law 17312
subst 17310 135 17201 17311 17313
subst 17293 17212 17290 17309 17314
subst 17292 159 17290 17315 17313
+ 5531 5
+ 5 127
+ 17318 17
= 17319 1
+ 1 135
+ 5 133
= 17322 8
refl 17321
law 17324
subst 17323 135 17201 17311 17325
+ 17318 1
= 17327 5566
spec 22 112 9976
spec 17328 5 17329
subst 17320 17321 17290 17326 17330
= 17288 42
refl 17276
law 17333
subst 17332 113 5531 16965 17334
subst 17289 17317 17290 17331 17335
subst 17289 17290 159 17316 17336
subst 17289 159 18 1776 17337
mp 17277 17287 17338
mp 114 17275 17339
intro 17340
mp 132 1776 17341
intro 17342
gen 17343
mp 162 1776 17344
intro 17345
dne 17346
intro 17347
gen 17348
gen 17349
gen 17350
mp 167 17274 17351
intro 17352
= 14838 146
imp 17354 89
all 17355
imp 17356 89
= 14850 1403
imp 17358 89
all 17359
imp 17360 89
+ 355 4627
+ 1403 17362
= 17363 146
spec 17359 17362 1776
+ 2664 64
+ 5344 17366
= 17367 798
= 1 9822
refl 1037
law 17370
subst 17369 1037 127 1776 17371
subst 9358 127 1037 17372 9360
* 9822 5
+ 2664 17374
+ 5344 17375
* 9822 1
= 17376 17377
= 1 5584
refl 113
law 17380
subst 17379 113 17 1776 17381
subst 6048 17 113 17382 6056
= 17376 1
+ 355 1219
+ 3710 17385
+ 64 17386
* 1037 113
* 9822 5584
= 1 17389
= 17389 1
+ 5 252
* 17392 5531
+ 17 395
* 17394 17318
= 17395 1
+ 64 355
+ 3710 1219
+ 17397 17398
+ 1307 2664
+ 691 7041
+ 17400 17401
= 17402 1
+ 355 17398
+ 64 17404
+ 2664 17401
+ 1307 17406
= 17407 10681
+ 2664 3686
+ 691 2669
= 17409 17410
spec 13016 3710 13017
spec 17411 1219 17412
refl 17405
law 17414
subst 17408 17404 17386 17413 17415
+ 17400 1
+ 1307 2669
= 17417 17418
spec 10790 355 10791
spec 17419 17398 17420
subst 17403 17405 17387 17416 17421
* 5 5531
* 252 5531
+ 17423 17424
* 17 17318
* 395 17318
+ 17426 17427
= 17428 1
+ 17397 17424
+ 17400 17427
= 17431 17417
= 17427 1
+ 4632 1403
+ 10496 5344
= 17435 1
+ 3710 1403
+ 691 5344
= 17438 3686
spec 10503 112 10504
refl 17437
law 17441
subst 17439 1403 1219 17440 17442
+ 1 5344
= 17435 17444
refl 17434
law 17446
subst 17445 4632 3710 10505 17447
subst 17436 17437 17398 17443 17448
* 395 8
+ 10496 10502
= 17450 17451
* 309 8
* 309 5
+ 17454 13160
= 17453 17455
all 17456
spec 74 252 1776
spec 17457 1 17458
spec 17452 112 17459
subst 17433 17434 17398 17449 17460
refl 17430
law 17462
subst 17432 17424 17398 17461 17463
+ 1 17427
= 17428 17465
= 17426 1
+ 59 355
+ 69 2664
= 17469 12854
refl 17468
law 17471
subst 17470 59 64 12046 17472
spec 10043 1 10044
spec 72 112 17474
subst 17467 17468 17397 17473 17475
refl 17425
law 17477
subst 17466 17423 17397 17476 17478
subst 17429 17430 17399 17464 17479
* 17394 1
+ 70 10502
= 17481 17482
* 135 1
+ 882 59
= 17484 17485
all 17486
spec 80 5 1776
spec 17487 252 17488
spec 17483 5531 17489
subst 17396 17425 17399 17480 17490
subst 17396 17399 17387 17422 17491
* 17392 113
* 17394 5584
= 17494 17481
refl 17493
law 17496
subst 17495 113 5531 16965 17497
* 1 5584
= 17389 17499
spec 10134 5 10135
refl 17388
law 17502
subst 17500 1037 17392 17501 17503
subst 17391 17493 17393 17498 17504
subst 17391 17393 17387 17492 17505
subst 17390 17388 17387 17506 17503
+ 3710 355
+ 64 17508
+ 1219 17509
+ 691 2664
+ 1307 17511
+ 7041 17512
= 17513 1
+ 1219 17508
+ 64 17515
+ 7041 17511
+ 1307 17517
= 17518 10681
= 17517 1
+ 1219 355
+ 3710 17521
+ 7041 2664
+ 691 17523
= 17524 3686
+ 7041 1
+ 1 7041
= 17526 17527
spec 15 1219 1776
spec 17528 355 17529
refl 17522
law 17531
subst 17525 17521 17385 17530 17532
+ 7041 3686
+ 691 17526
= 17534 17535
+ 7068 8
+ 7068 1
+ 5 17538
= 17537 17539
all 17540
spec 34 1219 1776
spec 17541 3710 17542
spec 17536 355 17543
subst 17520 17522 17386 17533 17544
refl 17516
law 17546
subst 17519 17515 17386 17545 17547
+ 7041 10681
+ 1307 17526
= 17549 17550
spec 17541 64 17542
spec 17551 17508 17552
subst 17514 17516 17387 17548 17553
* 1037 1
+ 355 17555
+ 1219 17556
+ 7041 17375
= 17558 17526
= 17375 1
+ 64 3710
+ 355 17561
+ 1307 691
+ 2664 17563
= 17564 1
+ 355 3710
+ 64 17566
+ 2664 691
+ 1307 17568
= 17569 10681
spec 12855 3710 12856
refl 17567
law 17572
subst 17570 17566 17508 17571 17573
+ 2664 10681
= 17575 17418
spec 13016 64 13017
spec 17576 3710 17577
subst 17565 17567 17509 17574 17578
= 17375 2669
= 17374 1
* 17392 1
* 17394 5
= 17583 1
+ 59 4632
+ 69 10496
= 17586 1
+ 64 4632
+ 1307 10496
= 17589 10681
refl 17588
law 17591
subst 17590 4632 3710 10505 17592
= 17586 10509
refl 17585
law 17595
subst 17594 59 64 12046 17596
subst 17587 17588 17561 17593 17597
spec 17483 1 17489
subst 17584 17585 17561 17598 17599
= 17374 64
refl 17555
law 17602
subst 17601 1037 17392 17501 17603
subst 17581 17582 17561 17600 17604
refl 17556
law 17606
subst 17580 17555 17561 17605 17607
subst 17560 17562 17509 17579 17608
refl 17557
law 17610
subst 17559 17556 17509 17609 17611
+ 1 17375
= 17376 17613
+ 1403 17556
refl 17615
law 17616
subst 17614 1403 1219 17440 17617
subst 17384 17557 17510 17612 17618
subst 17384 17510 17387 17554 17619
subst 17384 17387 17388 17507 17620
subst 17378 113 17 17383 17621
subst 17368 1037 127 17373 17622
mp 17364 17365 17623
intro 17624
mp 17361 1776 17625
intro 17626
gen 17627
mp 116 1776 17628
intro 17629
dne 17630
mp 17357 1776 17631
intro 17632
gen 17633
mp 131 1776 17634
intro 17635
dne 17636
intro 17637
intro 17638
gen 17639
gen 17640
gen 17641
gen 17642
mp 158 17353 17643
intro 17644
+ 5494 1
= 17646 133
imp 17647 89
all 17648
imp 17649 89
+ 1406 1
= 17651 5494
imp 17652 89
all 17653
imp 17654 89
+ 5494 8
= 17656 133
spec 17653 8 1776
+ 1406 18
= 17659 5531
+ 9822 1
= 17659 17661
= 17659 1
+ 5 5557
+ 1 17664
+ 1037 113
+ 9822 5584
= 1 17667
= 17667 1
+ 17392 5531
+ 17394 17318
= 17671 1
+ 1 5557
+ 5 17673
spec 32 5557 10289
+ 252 5531
+ 5 17676
+ 395 17318
+ 17 17678
= 17679 25
= 17678 1
+ 1 5494
+ 5 1406
= 17683 8
spec 10134 112 10135
refl 17682
law 17686
subst 17684 5494 5557 17685 17687
+ 309 8
+ 5 2026
= 17689 17690
all 17691
spec 34 252 1776
spec 17692 1 17693
spec 5522 112 17694
subst 17681 17682 17673 17688 17695
refl 17677
law 17697
subst 17680 17676 17673 17696 17698
+ 17394 1
+ 17 1937
= 17700 17701
spec 9934 252 9935
spec 17702 5531 17703
subst 17672 17677 17674 17699 17704
subst 17672 17674 17665 17675 17705
+ 17392 113
+ 17394 5584
= 17708 17700
refl 17707
law 17710
subst 17709 113 5531 16965 17711
+ 1 5584
= 17667 17713
refl 17666
law 17715
subst 17714 1037 17392 17501 17716
subst 17669 17707 17670 17712 17717
subst 17669 17670 17665 17706 17718
subst 17668 17666 17665 17719 17716
+ 5557 13
+ 127 395
+ 17722 9986
= 17723 1
+ 1 17392
+ 112 17725
+ 5 17394
+ 127 17727
= 17728 1
+ 112 17392
+ 1 17730
+ 127 17394
+ 5 17732
= 17733 8
+ 127 25
= 17735 17304
spec 10431 5 10432
spec 17736 252 17737
refl 17731
law 17739
subst 17734 17730 17664 17738 17740
spec 5567 17392 10439
subst 17729 17731 17665 17741 17742
+ 252 13
+ 112 17744
+ 395 9986
+ 127 17746
= 17747 128
= 17746 1
+ 1 1037
+ 5 9822
= 17751 8
refl 17750
law 17753
subst 17752 1037 17392 17501 17754
spec 5522 5 17694
subst 17749 17750 17725 17755 17756
refl 17745
law 17758
subst 17748 17744 17725 17757 17759
+ 17722 1
+ 127 1937
= 17761 17762
+ 1037 1
= 17764 10428
all 17765
spec 23 112 1776
spec 17766 252 17767
spec 17763 13 17768
subst 17724 17745 17726 17760 17769
subst 17724 17726 17665 17743 17770
+ 5557 8
+ 17722 18
= 17773 17761
refl 17772
law 17775
subst 17774 8 13 10231 17776
+ 1 18
= 17659 17778
refl 17656
law 17780
subst 17779 5494 5557 17685 17781
subst 17663 17772 17721 17777 17782
subst 17663 17721 17665 17771 17783
subst 17663 17665 17666 17720 17784
subst 17662 113 17 17383 17785
subst 17660 1037 127 17373 17786
mp 17657 17658 17787
intro 17788
mp 17655 1776 17789
intro 17790
gen 17791
mp 116 1776 17792
intro 17793
dne 17794
mp 17650 1776 17795
intro 17796
gen 17797
mp 131 1776 17798
intro 17799
dne 17800
intro 17801
intro 17802
gen 17803
gen 17804
gen 17805
gen 17806
mp 145 17645 17807
intro 17808
= 5565 17
spec 14363 8 1776
+ 252 18
= 17812 1
= 17812 13
= 1 8197
subst 17815 5584 112 1776 8327
refl 112
law 17817
subst 11795 112 5584 17816 17818
+ 1 17318
+ 8197 5
= 1 17821
= 17821 1
+ 8491 5
= 17824 1
+ 5 9980
spec 32 127 10289
+ 17 1037
= 17828 25
spec 5511 1 5512
refl 5566
law 17831
subst 17829 128 9980 17830 17832
+ 8491 1
+ 17 1501
= 17834 17835
spec 9934 127 9935
spec 17836 1 17837
subst 17825 5566 17826 17833 17838
subst 17825 17826 17820 17827 17839
= 17821 13
spec 5511 5 5512
refl 5585
law 17843
subst 17841 5584 17318 17842 17844
subst 17823 17327 17820 17840 17845
subst 17822 5585 17820 17846 17844
+ 127 13
+ 252 9986
= 17849 1
+ 5 8197
= 17851 8
refl 17713
law 17853
subst 17852 5584 17318 17842 17854
spec 5523 1 5524
spec 10430 5 17856
subst 17850 17713 17820 17855 17857
= 17812 1501
refl 5565
law 17860
subst 17859 8 13 10231 17861
subst 17813 17848 17820 17858 17862
subst 17813 17820 5585 17847 17863
subst 17814 5584 112 17819 17864
subst 17813 113 17 17383 17865
mp 17810 17811 17866
intro 17867
mp 14365 1776 17868
intro 17869
gen 17870
mp 116 1776 17871
intro 17872
dne 17873
mp 4317 1776 17874
intro 17875
gen 17876
mp 116 1776 17877
intro 17878
dne 17879
intro 17880
intro 17881
gen 17882
gen 17883
gen 17884
mp 126 17809 17885
intro 17886
= 12565 1
spec 106 0 1776
= 5245 1
subst 17890 5 1 1776 12569
mp 17888 17889 17891
intro 17892
intro 17893
gen 17894
gen 17895
mp 111 17887 17896
intro 17897
= 12590 193
spec 100 51 1776
= 1 6
subst 17901 193 304 12609 17116
subst 12594 304 193 17902 12592
mp 17899 17900 17903
intro 17904
gen 17905
mp 103 17898 17906
intro 17907
spec 95 1 1776
spec 3 1 1776
mp 3 17909 17910
intro 17911
gen 17912
mp 98 17908 17913
intro 17914
= 12595 1
spec 90 0 1776
mp 17916 17917 12599
intro 17918
gen 17919
mp 93 17915 17920
intro 17921
* 69 193
* 5 193
* 17 17924
= 17923 17925
imp 84 17926
all 17927
* 59 0
* 1 0
* 5 17930
= 17929 17931
ind 84
* 69 0
= 17934 1
* 5 0
= 6294 70
= 1 17936
mul0 1
law 17939
refl 17930
law 17941
subst 17938 17930 0 17940 17942
refl 17936
law 17944
subst 17937 0 17930 17943 17945
= 1 6294
mul0 5
law 17948
subst 17947 17936 0 17949 17945
subst 2120 17936 17931 17946 17950
mul0 59
law 17952
subst 17935 0 17931 17951 17953
mp 17932 17933 17954
* 934 6
= 17956 1
+ 82 69
* 934 5
+ 17959 934
= 17960 1
+ 83 69
+ 13268 934
= 17963 1
+ 59 5
* 17 17965
+ 69 17
* 112 17967
= 17968 882
* 17 6
= 1 17970
mulS 5 1
law 17972
refl 17924
law 17974
subst 17971 17924 17965 17973 17975
refl 17966
law 17977
subst 17969 17965 17924 17976 17978
= 1 17968
+ 69 1
* 112 17981
+ 13268 882
= 17982 17983
spec 10856 59 10857
spec 17984 5 17985
subst 17980 17966 17962 17986 17978
subst 17964 17966 17925 17979 17987
= 17960 12351
refl 17958
law 17990
subst 17989 82 83 1776 17991
subst 17961 17962 17925 17988 17992
mulS 69 1
law 17994
subst 17957 17958 17925 17993 17995
intro 17996
gen 17997
mp 17928 17955 17998
gen 17999
gen 18000
mp 87 17922 18001
intro 18002
+ 112 17
* 18004 5
= 18005 1
* 1 18
* 5 18004
= 18008 1
+ 2683 64
+ 355 1307
= 18011 1
+ 70 64
+ 148 1307
= 18014 6243
spec 66 1 1776
spec 65 5 18016
refl 18013
law 18018
subst 18015 64 59 18017 18019
+ 1 1307
= 18011 18021
spec 65 17 18016
refl 18010
law 18024
subst 18022 2683 70 18023 18025
subst 18012 18013 77 18020 18026
* 5 113
+ 355 59
= 18028 18029
spec 73 17 10079
spec 18030 5 18031
subst 18009 18010 77 18027 18032
* 18004 1
* 1 18004
= 18034 18035
spec 66 18 1776
spec 18036 1 18037
subst 18006 18007 77 18033 18038
gen 18039
gen 18040
gen 18041
mp 81 18003 18042
intro 18043
* 17 17140
* 17 193
+ 69 18046
= 18045 18047
imp 72 18048
all 18049
* 5 12595
+ 59 17936
= 18051 18052
ind 72
* 17 12565
= 18055 1
= 69 1
+ 59 0
+ 69 0
= 18059 17981
refl 18058
law 18061
subst 18060 0 17936 17950 18062
= 1 18059
add0 59
law 18065
subst 18064 18058 59 18066 18062
subst 18057 18058 18052 18063 18067
= 18055 70
refl 18051
law 18070
subst 18069 12595 1 12599 18071
subst 18056 59 18052 18068 18072
mp 18053 18054 18073
* 112 17153
= 18075 1
* 17 9
s 18
* 112 18078
= 18079 1
+ 68 17
* 112 18
+ 18082 112
= 18083 1
+ 71 17
+ 934 148
+ 18086 112
= 18087 1
+ 70 17
+ 69 18089
+ 148 112
+ 934 18091
= 18092 2772
* 112 6
= 1 18094
mulS 17 1
law 18096
refl 18046
law 18098
subst 18095 18046 18089 18097 18099
refl 18090
law 18101
subst 18093 18089 18046 18100 18102
+ 18086 1
+ 934 6243
= 18104 18105
+ 5134 5
+ 18107 1
+ 5134 8
= 18108 18109
all 18110
spec 23 69 1776
spec 18111 70 18112
spec 18106 17 18113
subst 18088 18090 18047 18103 18114
= 18083 5531
refl 18081
law 18117
subst 18116 68 71 1776 18118
subst 18084 18085 18047 18115 18119
mulS 17 8
law 18121
subst 18080 18081 18047 18120 18122
= 18075 882
addS 5 1
law 18125
refl 18045
law 18127
subst 18124 17140 9 18126 18128
subst 18076 18077 18047 18123 18129
intro 18130
gen 18131
mp 18050 18074 18132
gen 18133
gen 18134
mp 75 18044 18135
intro 18136
= 17924 15492
imp 65 18138
all 18139
= 17930 48
ind 65
= 17936 1
* 0 5
= 1 18144
spec 49 1 1776
refl 48
law 18147
subst 18145 48 0 18146 18148
subst 18143 0 48 18149 17940
mp 18141 18142 18150
= 17970 1
= 17967 1
+ 64 5
* 6 17
= 1 18155
spec 62 1 1776
spec 61 5 18157
refl 15492
law 18159
subst 18156 15492 18154 18158 18160
= 17967 42
refl 17965
law 18163
subst 18162 59 64 1776 18164
subst 18153 18154 15492 18161 18165
subst 18152 17965 15492 18166 17973
intro 18167
gen 18168
mp 18140 18151 18169
gen 18170
mp 67 18137 18171
intro 18172
* 6 193
+ 17924 193
= 18174 18175
imp 61 18176
all 18177
+ 17930 0
= 15633 18179
ind 61
= 15637 1
+ 17936 0
= 1 18183
add0 17930
law 18185
refl 18179
law 18187
subst 18184 18179 17930 18186 18188
subst 2120 17930 18179 18189 17943
subst 18182 0 18179 18190 15641
mp 18180 18181 18191
* 168 6
= 18193 1
+ 12819 168
= 18195 1
+ 60 6
+ 69 5
+ 18198 168
= 18199 1
+ 60 5
s 18201
+ 18198 17
s 18203
= 18204 1
+ 17965 1
s 18206
+ 17967 5
s 18208
= 18209 1
+ 17965 193
+ 17967 6
= 18212 17142
refl 18211
law 18214
subst 18213 17965 17924 17976 18215
= 1 18212
addS 17965 1
law 18218
subst 18217 18211 18207 18219 18215
subst 18210 18211 18175 18216 18220
= 18204 193
+ 18198 1
+ 17981 5
= 18223 18224
+ 1020 1
+ 2772 5
= 18226 18227
all 18228
spec 29 59 1776
spec 18229 1 18230
spec 18225 5 18231
refl 18202
law 18233
subst 18222 18201 18206 18232 18234
subst 18205 18207 18175 18221 18235
addS 60 5
law 18237
subst 18200 18202 18175 18236 18238
= 18195 17145
subst 18240 58 60 1776 15761
subst 18196 18197 18175 18239 18241
mulS 6 1
law 18243
subst 18194 15759 18175 18242 18244
intro 18245
gen 18246
mp 18178 18192 18247
gen 18248
mp 63 18173 18249
intro 18250
* 51 193
= 18252 193
imp 56 18253
all 18254
* 51 0
= 18256 0
ind 56
mul0 51
law 18259
mp 18257 18258 18260
* 51 6
= 18262 1
+ 55 51
+ 218 51
= 18265 1
+ 55 0
s 18267
+ 218 0
s 18269
= 18270 1
subst 14608 55 1 1776 14610
= 18270 193
add0 55
law 18274
refl 18268
law 18276
subst 18273 18267 55 18275 18277
subst 18271 14601 193 18272 18278
addS 55 0
law 18280
subst 18266 18268 193 18279 18281
mulS 51 1
law 18283
subst 18263 18264 193 18282 18284
intro 18285
gen 18286
mp 18255 18261 18287
mp 57 18251 18288
intro 18289
+ 17930 1
+ 17936 5
= 18292 1
= 18292 13
refl 18291
law 18295
subst 18294 17930 0 17940 18296
subst 18293 2 1 17910 18297
mulS 1 0
law 18299
subst 2788 18291 1 18298 18300
gen 18301
mp 54 18290 18302
intro 18303
* 0 193
= 18305 0
imp 49 18306
all 18307
* 0 0
= 18309 0
ind 49
mul0 0
law 18312
mp 18310 18311 18313
* 0 6
= 18315 1
+ 48 0
+ 18144 0
= 18318 1
add0 48
law 18320
subst 18319 48 0 1776 18321
mulS 0 1
law 18323
subst 18316 18317 0 18322 18324
intro 18325
gen 18326
mp 18308 18314 18327
mp 50 18304 18328
intro 18329
= 113 25
imp 18331 6044
= 128 8
= 127 5
imp 18333 18334
all 18335
spec 40 17 1776
spec 18336 5 18337
spec 18332 1 18338
= 135 1
= 17201 1
spec 14 5 12591
subst 18341 13 8 18342 1776
subst 18340 42 8 18343 17237
mp 36 18339 18344
intro 18345
gen 18346
gen 18347
gen 18348
mp 47 18330 18349
intro 18350
+ 17 193
= 18352 17140
imp 18353 37
imp 38 18354
all 18355
= 12565 12595
imp 18357 104
ind 38
subst 17890 12595 1 12599 1776
subst 2811 12565 1 18360 17158
intro 18361
mp 18358 18359 18362
= 17196 9
inj 25 8
law 18365
+ 112 6
= 18367 1
subst 18368 17140 9 18126 1776
= 1 18367
addS 17 1
law 18371
refl 18352
law 18373
subst 18370 18352 17196 18372 18374
subst 17199 18352 9 18369 18375
mp 18364 18366 18376
mp 36 1776 18377
intro 18378
intro 18379
gen 18380
mp 18356 18363 18381
gen 18382
gen 18383
mp 41 18351 18384
intro 18385
+ 112 18
= 18387 1
+ 18004 5
= 18389 1
+ 9986 1
+ 17 112
+ 18392 1
= 18393 10708
spec 9934 17 9935
spec 18394 1 18395
= 18389 13
spec 5532 5 5533
refl 19
law 18399
subst 18397 18 9986 18398 18400
subst 18390 18391 31 18396 18401
= 1 18389
+ 18004 1
= 18404 10707
spec 5587 5 5588
spec 18405 1 18406
subst 18403 19 20 18407 18400
subst 18388 19 31 18402 18408
gen 18409
gen 18410
gen 18411
mp 35 18386 18412
intro 18413
+ 17 13
+ 135 17
= 1 18416
spec 5587 1 5588
spec 9933 5 18418
refl 26
law 18420
subst 18417 26 18415 18419 18421
= 18387 113
refl 20
law 18424
subst 18423 8 13 10231 18425
subst 18388 18415 26 18422 18426
subst 18390 20 26 18427 18407
gen 18428
gen 18429
gen 18430
mp 30 18414 18431
intro 18432
+ 18 193
+ 17 17140
= 18434 18435
imp 21 18436
all 18437
+ 8 0
+ 5 12595
= 18439 18440
ind 21
+ 18 0
= 18443 1
= 18 25
= 1 12565
refl 12595
law 18447
subst 18446 12595 1 12599 18448
refl 8
law 18450
subst 18445 1 12595 18449 18451
add0 8
law 18453
subst 18444 8 18440 18452 18454
mp 18441 18442 18455
+ 18004 6
= 18457 1
s 19
s 18389
= 18460 1
s 20
s 18387
= 18463 1
+ 17 9
+ 112 18078
= 18466 113
= 1 17153
subst 18468 17140 9 18126 17169
refl 18465
law 18470
subst 18467 9 17140 18469 18471
= 1 18466
addS 17 8
law 18474
subst 18473 18465 18462 18475 18471
subst 18464 18465 18435 18472 18476
= 18460 193
refl 18459
law 18479
subst 18478 19 20 1776 18480
subst 18461 18462 18435 18477 18481
addS 18 1
law 18483
subst 18458 18459 18435 18482 18484
intro 18485
gen 18486
mp 18438 18456 18487
gen 18488
gen 18489
mp 24 18433 18490
intro 18491
= 17140 12537
imp 14 18493
all 18494
= 12595 2
ind 14
+ 0 5
= 1 18498
refl 2
law 18500
subst 18499 2 1 17910 18501
subst 17888 1 2 18502 12599
mp 18496 18497 18503
= 18078 1
s 13
= 1 12540
spec 11 1 1776
spec 10 5 18508
subst 18507 12537 18506 18509 12611
= 18078 193
refl 9
law 18512
subst 18511 8 13 1776 18513
subst 18505 18506 12537 18510 18514
subst 17154 9 12537 18515 18126
intro 18516
gen 18517
mp 18495 18504 18518
gen 18519
mp 16 18492 18520
intro 18521
+ 6 193
s 17140
= 18523 18524
imp 10 18525
all 18526
+ 193 0
= 18528 12596
ind 10
+ 6 0
= 18531 1
subst 17094 1 12595 18449 17116
add0 193
law 18534
subst 18532 193 12596 18533 18535
mp 18529 18530 18536
+ 168 6
= 18538 1
s 7
s 12543
= 18541 1
s 9
s 18078
= 18544 193
refl 18543
law 18546
subst 18545 9 17140 18469 18547
= 18541 193
refl 18540
law 18550
subst 18549 7 9 1776 18551
subst 18542 18543 18524 18548 18552
addS 6 1
law 18554
subst 18539 18540 18524 18553 18555
intro 18556
gen 18557
mp 18527 18537 18558
gen 18559
mp 12 18522 18560
intro 18561
+ 0 193
= 18563 193
imp 3 18564
all 18565
+ 0 0
= 18567 0
ind 3
add0 0
law 18570
mp 18568 18569 18571
+ 0 6
= 18573 1
s 2
s 18498
= 18576 193
refl 18575
law 18578
subst 18577 2 1 1776 18579
addS 0 1
law 18581
subst 18574 18575 193 18580 18582
intro 18583
gen 18584
mp 18566 18572 18585
mp 4 18562 18586"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 12
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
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
    (link Peanis.Theory.pa target part9.rest 12 result10
    (link Peanis.Theory.pa target part10.rest 1 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n3 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = (Nat.succ 0)))) → ((((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (n0 * n0)) → False)) → False) → False)) → False)) → ((((((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (n0 * n0)) → False)) → False) → False)) → False) → (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n3 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = (Nat.succ 0))))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n1)) ∧ (∃ n4 : Nat, (((Nat.succ n1) + n4) = (n3 * n0)))))))))) → (n2 = (Nat.succ 0)))) → ((∃ n2 : Nat, ((n0 + n2) = n1)) ∧ (∃ n2 : Nat, (((Nat.succ n1) + n2) = (n0 * n0))))) ∧ (((∃ n2 : Nat, ((n0 + n2) = n1)) ∧ (∃ n2 : Nat, (((Nat.succ n1) + n2) = (n0 * n0)))) → (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n1)) ∧ (∃ n4 : Nat, (((Nat.succ n1) + n4) = (n3 * n0)))))))))) → (n2 = (Nat.succ 0)))))))) :=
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
