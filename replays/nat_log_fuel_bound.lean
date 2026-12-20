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
v n1
* 1 11
s 12
= 4 13
imp 14 7
all 15
imp 16 7
* 3 13
+ 18 1
= 5 19
imp 20 7
all 21
imp 22 7
imp 23 7
imp 17 24
imp 25 7
s 5
+ 27 3
v n6
+ 29 1
= 28 30
imp 31 7
all 32
imp 33 7
s 11
+ 35 3
v n3
* 27 37
s 38
= 36 39
imp 40 7
all 41
imp 42 7
v n4
* 3 39
+ 45 11
= 44 46
imp 47 7
all 48
imp 49 7
imp 50 7
imp 43 51
imp 52 7
v n7
* 11 54
s 55
+ 56 3
s 27
* 58 37
s 59
= 57 60
imp 61 7
all 62
imp 63 7
* 3 60
+ 65 55
= 44 66
imp 67 7
all 68
imp 69 7
imp 70 7
imp 64 71
imp 72 7
imp 53 73
imp 34 74
all 75
all 76
s 37
+ 78 3
+ 44 1
s 80
* 81 11
s 82
= 79 83
imp 84 7
all 85
imp 86 7
* 3 83
+ 88 37
= 5 89
imp 90 7
all 91
imp 92 7
imp 93 7
imp 87 94
imp 95 7
imp 96 7
imp 77 97
imp 98 7
imp 99 7
imp 26 100
imp 101 7
imp 102 7
all 103
imp 104 7
imp 105 7
all 106
imp 107 7
s 44
+ 109 3
= 110 11
imp 111 7
all 112
imp 113 7
imp 108 114
all 115
+ 5 3
= 117 37
imp 118 7
all 119
imp 120 7
= 28 29
imp 122 7
all 123
imp 124 7
* 54 54
* 11 126
s 127
+ 128 3
= 129 60
imp 130 7
all 131
imp 132 7
+ 65 127
= 44 134
imp 135 7
all 136
imp 137 7
imp 138 7
imp 133 139
imp 140 7
imp 53 141
imp 125 142
all 143
all 144
* 109 11
s 146
= 79 147
imp 148 7
all 149
imp 150 7
* 3 147
+ 152 37
= 5 153
imp 154 7
all 155
imp 156 7
imp 157 7
imp 151 158
imp 159 7
imp 160 7
imp 145 161
imp 162 7
imp 163 7
imp 26 164
imp 165 7
imp 166 7
all 167
imp 168 7
imp 169 7
all 170
imp 171 7
imp 172 114
all 173
imp 121 174
imp 116 175
imp 10 176
all 177
all 178
all 179"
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
= 70 5
imp 894 89
all 895
imp 896 89
imp 192 108
imp 897 898
all 899
all 900
* 5 569
s 902
+ 903 1
= 904 258
imp 905 89
all 906
imp 907 89
+ 263 902
= 127 909
imp 910 89
all 911
imp 912 89
imp 913 89
imp 908 914
imp 915 89
imp 251 916
imp 236 917
all 918
all 919
= 722 219
imp 921 89
all 922
imp 923 89
+ 224 112
= 17 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 932 89
imp 920 933
imp 934 89
imp 935 89
imp 232 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
= 1 51
imp 944 945
all 946
all 947
= 722 859
imp 949 89
all 950
imp 951 89
+ 864 112
= 17 953
imp 954 89
all 955
imp 956 89
imp 957 89
imp 952 958
imp 959 89
imp 960 89
imp 853 961
imp 962 89
imp 963 89
imp 232 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 969 89
all 970
imp 971 89
= 169 576
imp 973 89
all 974
imp 975 89
* 5 747
s 977
+ 978 1
= 979 258
imp 980 89
all 981
imp 982 89
+ 263 977
= 127 984
imp 985 89
all 986
imp 987 89
imp 988 89
imp 983 989
imp 990 89
imp 251 991
imp 976 992
all 993
all 994
* 620 5
s 996
= 722 997
imp 998 89
all 999
imp 1000 89
* 1 997
+ 1002 112
= 17 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 1001 1008
imp 1009 89
imp 1010 89
imp 995 1011
imp 1012 89
imp 1013 89
imp 232 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
* 1 112
= 5 1023
imp 1024 89
imp 1022 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 972 1030
all 1031
all 1032
all 1033
= 619 997
imp 1035 89
all 1036
imp 1037 89
+ 1002 127
= 17 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1038 1044
imp 1045 89
imp 1046 89
imp 995 1047
imp 1048 89
imp 1049 89
imp 232 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
imp 1022 104
imp 1058 1059
all 1060
all 1061
all 1062
all 1063
* 5 780
s 1065
+ 1066 1
= 1067 258
imp 1068 89
all 1069
imp 1070 89
+ 263 1065
= 127 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1071 1077
imp 1078 89
imp 251 1079
imp 740 1080
all 1081
all 1082
imp 1083 834
imp 1084 89
imp 1085 89
imp 232 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
+ 747 569
= 169 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 1080
all 1100
all 1101
* 252 112
s 1103
+ 1104 1
+ 569 127
s 1106
* 1107 5
s 1108
= 1105 1109
imp 1110 89
all 1111
imp 1112 89
* 1 1109
+ 1114 1103
= 17 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1113 1120
imp 1121 89
imp 1122 89
imp 1102 1123
imp 1124 89
imp 1125 89
imp 232 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
imp 1094 1134
all 1135
all 1136
imp 845 1137
all 1138
all 1139
all 1140
= 169 747
imp 1142 89
all 1143
imp 1144 89
imp 1145 1080
all 1146
all 1147
* 846 5
s 1149
= 619 1150
imp 1151 89
all 1152
imp 1153 89
* 1 1150
+ 1155 127
= 17 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1154 1161
imp 1162 89
imp 1163 89
imp 1148 1164
imp 1165 89
imp 1166 89
imp 232 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 976 1080
all 1176
all 1177
imp 1178 1011
imp 1179 89
imp 1180 89
imp 232 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 1189 897
imp 1175 1190
imp 132 1191
all 1192
all 1193
all 1194
all 1195
all 1196
imp 845 302
all 1198
all 1199
imp 302 1200
all 1201
= 289 252
imp 1203 89
all 1204
imp 1205 89
imp 1189 108
imp 1175 1207
imp 132 1208
imp 1206 1209
all 1210
all 1211
all 1212
all 1213
all 1214
= 169 51
imp 1216 89
all 1217
imp 1218 89
imp 1219 272
all 1220
all 1221
* 216 5
s 1223
= 722 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 112
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1222 1238
imp 1239 89
imp 1240 89
imp 232 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
all 1249
* 747 569
= 169 1251
imp 1252 89
all 1253
imp 1254 89
imp 1255 1080
all 1256
all 1257
* 569 127
s 1259
* 1260 5
s 1261
= 722 1262
imp 1263 89
all 1264
imp 1265 89
* 1 1262
+ 1267 112
= 17 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1266 1273
imp 1274 89
imp 1275 89
imp 1258 1276
imp 1277 89
imp 1278 89
imp 232 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 845 1287
all 1288
all 1289
imp 845 1290
all 1291
all 1292
all 1293
= 169 216
imp 1295 89
all 1296
imp 1297 89
imp 1298 272
all 1299
all 1300
* 112 112
s 1302
+ 1303 1
s 216
* 1305 5
s 1306
= 1304 1307
imp 1308 89
all 1309
imp 1310 89
* 1 1307
+ 1312 1302
= 17 1313
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
imp 1311 1318
imp 1319 89
imp 1320 89
imp 1301 1321
imp 1322 89
imp 1323 89
imp 232 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
all 1332
+ 576 51
= 169 1334
imp 1335 89
all 1336
imp 1337 89
imp 1338 992
all 1339
all 1340
+ 252 51
s 1342
* 1343 5
s 1344
= 722 1345
imp 1346 89
all 1347
imp 1348 89
* 1 1345
+ 1350 112
= 17 1351
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
imp 1349 1356
imp 1357 89
imp 1358 89
imp 1341 1359
imp 1360 89
imp 1361 89
imp 232 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
all 1371
imp 1094 89
all 1373
imp 1374 89
+ 5 51
hyp
spec 892 17 1377
spec 1375 1376 1378
+ 620 1
= 1380 17
imp 1381 89
all 1382
imp 1383 89
= 1380 5
imp 1385 89
all 1386
imp 1387 89
+ 846 1
= 1389 17
imp 1390 89
all 1391
imp 1392 89
= 1389 5
imp 1394 89
all 1395
imp 1396 89
imp 108 1397
imp 1393 1398
s 576
+ 1400 1
= 1401 17
imp 1402 89
all 1403
imp 1404 89
= 1401 5
imp 1406 89
all 1407
imp 1408 89
imp 108 1409
imp 1405 1410
all 1411
spec 125 618 1377
spec 1412 1 1413
spec 1399 5 1414
+ 747 51
= 169 1416
imp 1417 89
all 1418
imp 1419 89
imp 1420 1080
all 1421
all 1422
+ 569 51
s 1424
* 1425 5
s 1426
= 722 1427
imp 1428 89
all 1429
imp 1430 89
* 1 1427
+ 1432 112
= 17 1433
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
imp 1431 1438
imp 1439 89
imp 1440 89
imp 1423 1441
imp 1442 89
imp 1443 89
imp 232 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1452 1397
spec 1453 1 1377
mp 1370 1454 1377
mp 1388 1415 1455
* 216 576
= 169 1457
imp 1458 89
all 1459
imp 1460 89
imp 1461 992
all 1462
all 1463
* 216 252
s 1465
* 1466 5
s 1467
= 619 1468
imp 1469 89
all 1470
imp 1471 89
* 1 1468
+ 1473 127
= 17 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 1472 1479
imp 1480 89
imp 1481 89
imp 1464 1482
imp 1483 89
imp 1484 89
imp 232 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
+ 112 51
+ 1494 1
* 216 112
= 1495 1496
imp 1497 89
all 1498
imp 1499 89
+ 127 51
+ 1501 1
* 216 127
= 1502 1503
imp 1504 89
all 1505
imp 1506 89
= 619 1427
imp 1508 89
all 1509
imp 1510 89
+ 1432 127
= 17 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1511 1517
imp 1518 89
imp 1519 89
imp 1423 1520
imp 1521 89
imp 1522 89
imp 232 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
* 216 747
= 169 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 1080
all 1537
all 1538
* 216 569
s 1540
* 1541 5
s 1542
= 722 1543
imp 1544 89
all 1545
imp 1546 89
* 1 1543
+ 1548 112
= 17 1549
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
imp 1547 1554
imp 1555 89
imp 1556 89
imp 1539 1557
imp 1558 89
imp 1559 89
imp 232 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 108
imp 1531 1569
imp 1507 1570
imp 1206 1571
= 289 569
imp 1573 89
all 1574
imp 1575 89
+ 1342 1
= 1577 1465
imp 1578 89
all 1579
imp 1580 89
+ 780 51
= 169 1582
imp 1583 89
all 1584
imp 1585 89
v n10
* 5 1587
s 1588
+ 1589 1
= 1590 258
imp 1591 89
all 1592
imp 1593 89
+ 263 1588
= 127 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1594 1600
imp 1601 89
imp 251 1602
imp 1586 1603
all 1604
all 1605
s 1334
* 1607 5
s 1608
= 619 1609
imp 1610 89
all 1611
imp 1612 89
* 1 1609
+ 1614 127
= 17 1615
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
imp 1613 1620
imp 1621 89
imp 1622 89
imp 1606 1623
imp 1624 89
imp 1625 89
imp 232 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
* 216 780
= 169 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 1603
all 1640
all 1641
s 1457
* 1643 5
s 1644
= 722 1645
imp 1646 89
all 1647
imp 1648 89
* 1 1645
+ 1650 112
= 17 1651
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
imp 1649 1656
imp 1657 89
imp 1658 89
imp 1642 1659
imp 1660 89
imp 1661 89
imp 232 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1670 108
imp 1634 1671
imp 1581 1672
imp 1576 1673
all 1674
= 289 576
imp 1676 89
all 1677
imp 1678 89
+ 1424 1
= 1680 112
imp 1681 89
all 1682
imp 1683 89
+ 1587 51
= 169 1685
imp 1686 89
all 1687
imp 1688 89
v n11
* 5 1690
s 1691
+ 1692 1
= 1693 258
imp 1694 89
all 1695
imp 1696 89
+ 263 1691
= 127 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 1697 1703
imp 1704 89
imp 251 1705
imp 1689 1706
all 1707
all 1708
s 1416
* 1710 5
s 1711
= 619 1712
imp 1713 89
all 1714
imp 1715 89
* 1 1712
+ 1717 127
= 17 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 1716 1723
imp 1724 89
imp 1725 89
imp 1709 1726
imp 1727 89
imp 1728 89
imp 232 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 976 1706
all 1738
all 1739
imp 1740 1011
imp 1741 89
imp 1742 89
imp 232 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 108
imp 1737 1752
imp 1684 1753
imp 1679 1754
all 1755
all 1756
* 216 17
= 289 747
imp 1759 89
all 1760
imp 1761 89
v n12
* 5 1763
s 1764
+ 1765 1
= 1766 258
imp 1767 89
all 1768
imp 1769 89
+ 263 1764
= 127 1771
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
imp 1770 1776
imp 1777 89
imp 251 1778
imp 1145 1779
all 1780
all 1781
imp 1782 1164
imp 1783 89
imp 1784 89
imp 232 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 976 1779
all 1794
all 1795
imp 1796 1011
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
imp 1807 108
imp 1793 1808
imp 132 1809
imp 1762 1810
all 1811
all 1812
all 1813
+ 17 51
spec 1214 112 1377
spec 1814 1815 1816
spec 1757 1758 1817
spec 1675 1 1818
spec 1572 5 1819
= 217 127
imp 1821 89
all 1822
imp 1823 89
= 289 216
imp 1825 89
all 1826
imp 1827 89
= 217 5
imp 1829 89
all 1830
imp 1831 89
imp 1832 302
imp 1828 1833
imp 108 302
imp 298 1835
all 1836
spec 125 51 1377
spec 1837 216 1838
spec 1834 112 1839
spec 102 51 1377
mp 1828 1840 1841
mp 1824 1842 1377
mp 417 1820 1843
= 1495 1494
imp 1845 89
all 1846
imp 1847 89
= 1502 1501
imp 1849 89
all 1850
imp 1851 89
= 1502 5
imp 1853 89
all 1854
imp 1855 89
imp 1856 1856
imp 1852 1857
= 1577 17
imp 1859 89
all 1860
imp 1861 89
= 1577 5
imp 1863 89
all 1864
imp 1865 89
imp 108 1866
imp 1862 1867
all 1868
spec 125 1815 1377
spec 1869 1815 1870
spec 1858 1758 1871
= 1815 1815
= 1494 1
imp 1874 1856
spec 110 1815 1377
spec 1875 1815 1876
refl 1815
law 1878
mp 1873 1877 1879
mp 1848 1872 1880
+ 112 112
+ 1882 1
= 1883 1496
imp 1884 89
all 1885
imp 1886 89
= 1495 1882
imp 1888 89
all 1889
imp 1890 89
+ 127 127
= 1502 1892
imp 1893 89
all 1894
imp 1895 89
+ 1892 1
= 1897 5
imp 1898 89
all 1899
imp 1900 89
imp 1901 1856
imp 1896 1902
+ 17 17
spec 1869 1904 1870
spec 1903 1758 1905
= 113 112
imp 1907 89
all 1908
imp 1909 89
= 128 127
imp 1911 89
all 1912
imp 1913 89
+ 127 5
= 1502 1915
imp 1916 89
all 1917
imp 1918 89
imp 302 1919
imp 1914 1920
+ 252 1
= 1922 252
imp 1923 89
all 1924
imp 1925 89
+ 252 17
+ 1927 1
= 1928 532
imp 1929 89
all 1930
imp 1931 89
imp 108 1932
imp 1926 1933
all 1934
+ 569 1
= 1936 112
imp 1937 89
all 1938
imp 1939 89
+ 569 17
+ 1941 1
= 1942 135
imp 1943 89
all 1944
imp 1945 89
imp 108 1946
imp 1940 1947
all 1948
all 1949
spec 144 17 1377
spec 1950 17 1951
spec 1935 51 1952
spec 1921 17 1953
spec 92 17 1377
mp 1910 1954 1955
= 0 17
imp 1957 89
= 2 112
imp 1959 89
all 1960
imp 1961 89
= 0 1
imp 1963 89
imp 1964 302
imp 97 1965
spec 210 0 1377
spec 1966 17 1967
spec 97 17 1377
mp 1962 1968 1969
= 17 0
= 1380 252
imp 1972 89
all 1973
imp 1974 89
spec 181 127 1377
= 128 252
imp 1977 89
all 1978
imp 1979 89
= 1380 127
imp 1981 89
all 1982
imp 1983 89
= 1389 252
imp 1985 89
all 1986
imp 1987 89
= 1922 5
imp 1989 89
all 1990
imp 1991 89
imp 1992 1397
imp 1988 1993
spec 1412 112 1413
spec 1994 127 1995
= 1389 1345
imp 1997 89
all 1998
imp 1999 89
+ 1350 569
= 17 2001
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
imp 2000 2006
imp 2007 89
imp 2008 89
imp 1341 2009
imp 2010 89
imp 2011 89
imp 232 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
spec 1453 112 1377
imp 568 1080
all 2022
all 2023
* 356 5
s 2025
= 1401 2026
imp 2027 89
all 2028
imp 2029 89
* 1 2026
+ 2031 576
= 17 2032
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
imp 2030 2037
imp 2038 89
imp 2039 89
imp 2024 2040
imp 2041 89
imp 2042 89
imp 232 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
= 1 1494
+ 1 51
= 2053 51
= 1 112
refl 17
law 2056
subst 2055 17 0 1377 2057
spec 3 51 1377
subst 2054 0 17 2058 2059
subst 2052 1815 51 2060 1879
spec 1249 112 1377
subst 2051 51 1815 2061 2062
mp 2020 2021 2063
mp 1984 1996 2064
mp 1980 2065 1377
mp 1975 1976 2066
intro 2067
refl 0
law 2069
subst 191 0 17 1377 2070
mp 1971 2068 2071
intro 2072
mp 1958 1970 2073
mp 550 1956 2074
mp 1891 1906 2075
= 1904 1758
= 1882 1
imp 2078 1901
spec 110 1904 1377
spec 2079 1758 2080
= 1 1496
= 1496 1
+ 51 51
* 2084 17
* 2084 112
= 2086 1
* 51 17
+ 2088 2088
* 51 112
+ 2090 2090
= 2091 1
+ 17 2088
+ 112 2090
= 2094 113
spec 56 17 1377
refl 2093
law 2097
subst 2095 2088 17 2096 2098
+ 1 2090
= 2091 2100
refl 2089
law 2102
subst 2101 2088 17 2096 2103
subst 2092 2093 1904 2099 2104
* 2084 1
+ 55 55
= 2106 2107
+ 51 5
* 2109 1
+ 55 59
= 2110 2111
all 2112
spec 80 51 1377
spec 2113 51 2114
spec 2108 17 2115
subst 2087 2089 1904 2105 2116
= 1496 1023
= 1 2084
= 2084 1
+ 51 0
s 2121
= 2122 193
add0 51
law 2124
refl 2122
law 2126
subst 2123 2121 51 2125 2127
addS 51 0
law 2129
subst 2120 2122 216 2128 2130
refl 2084
law 2132
subst 2119 2084 216 2131 2133
refl 1758
law 2135
subst 2118 216 2084 2134 2136
subst 2083 2085 1904 2117 2137
subst 2082 1758 1904 2138 2136
mp 2077 2081 2139
mp 1887 2076 2140
mp 1500 1881 2141
mp 1500 1844 2142
mp 1370 2143 1377
* 747 747
* 5 2145
s 2146
+ 2147 1
= 2148 258
imp 2149 89
all 2150
imp 2151 89
+ 263 2146
= 127 2153
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
imp 2152 2158
imp 2159 89
imp 251 2160
imp 976 2161
all 2162
all 2163
imp 2164 1047
imp 2165 89
imp 2166 89
imp 232 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
* 780 780
* 5 2176
s 2177
+ 2178 1
= 2179 258
imp 2180 89
all 2181
imp 2182 89
+ 263 2177
= 127 2184
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
imp 2183 2189
imp 2190 89
imp 251 2191
imp 1145 2192
all 2193
all 2194
= 722 1150
imp 2196 89
all 2197
imp 2198 89
+ 1155 112
= 17 2200
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
imp 2199 2205
imp 2206 89
imp 2207 89
imp 2195 2208
imp 2209 89
imp 2210 89
imp 232 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 1568
* 1587 1587
* 5 2221
s 2222
+ 2223 1
= 2224 258
imp 2225 89
all 2226
imp 2227 89
+ 263 2222
= 127 2229
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
imp 2228 2234
imp 2235 89
imp 251 2236
imp 740 2237
all 2238
all 2239
imp 2240 834
imp 2241 89
imp 2242 89
imp 232 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
= 169 1540
imp 2252 89
all 2253
imp 2254 89
imp 2255 1603
all 2256
all 2257
s 1503
* 2259 5
s 2260
= 722 2261
imp 2262 89
all 2263
imp 2264 89
* 1 2261
+ 2266 112
= 17 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2265 2272
imp 2273 89
imp 2274 89
imp 2258 2275
imp 2276 89
imp 2277 89
imp 232 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2251 2286
all 2287
imp 1298 992
all 2289
all 2290
* 569 569
s 2292
+ 2293 1
= 2294 1307
imp 2295 89
all 2296
imp 2297 89
+ 1312 2292
= 17 2299
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
imp 2298 2304
imp 2305 89
imp 2306 89
imp 2291 2307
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
imp 1298 1080
all 2319
all 2320
= 722 1307
imp 2322 89
all 2323
imp 2324 89
+ 1312 112
= 17 2326
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
imp 2325 2331
imp 2332 89
imp 2333 89
imp 2321 2334
imp 2335 89
imp 2336 89
imp 232 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2255 1706
all 2346
all 2347
imp 2348 2275
imp 2349 89
imp 2350 89
imp 232 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 845 2359
all 2360
all 2361
imp 2345 2362
imp 740 1603
all 2364
all 2365
imp 2366 834
imp 2367 89
imp 2368 89
imp 232 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 1255 1779
all 2378
all 2379
imp 2380 1276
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
imp 845 2391
all 2392
all 2393
imp 2377 2394
all 2395
spec 1293 112 1377
spec 2396 216 2397
spec 2363 1302 2398
spec 1332 112 1377
mp 2318 2399 2400
spec 2288 17 2401
spec 2220 5 2402
mp 2175 2403 1377
mp 1493 2144 2404
mp 204 1456 2405
mp 1384 1377 2406
intro 2407
gen 2408
mp 1372 1379 2409
intro 2410
dne 2411
intro 2412
gen 2413
intro 2414
intro 2415
intro 2416
gen 2417
gen 2418
gen 2419
intro 2420
imp 1219 917
all 2422
all 2423
imp 2424 1238
imp 2425 89
imp 2426 89
imp 232 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 1298 917
all 2436
all 2437
* 112 127
s 2439
+ 2440 1
= 2441 1307
imp 2442 89
all 2443
imp 2444 89
+ 1312 2439
= 17 2446
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
imp 2445 2451
imp 2452 89
imp 2453 89
imp 2438 2454
imp 2455 89
imp 2456 89
imp 232 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2435 2465
spec 887 1 1377
spec 886 51 2467
spec 2466 1 2468
spec 1249 1 1377
mp 1249 2469 2470
gen 2471
mp 1333 2421 2472
intro 2473
* 747 846
= 169 2475
imp 2476 89
all 2477
imp 2478 89
imp 2479 1080
all 2480
all 2481
* 569 618
s 2483
* 2484 5
s 2485
= 722 2486
imp 2487 89
all 2488
imp 2489 89
* 1 2486
+ 2491 112
= 17 2492
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 2490 2497
imp 2498 89
imp 2499 89
imp 2482 2500
imp 2501 89
imp 2502 89
imp 232 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 972 2511
all 2512
imp 1289 2513
all 2514
* 576 0
= 169 2516
imp 2517 89
all 2518
imp 2519 89
imp 2520 992
all 2521
all 2522
* 252 0
s 2524
* 2525 5
s 2526
= 722 2527
imp 2528 89
all 2529
imp 2530 89
* 1 2527
+ 2532 112
= 17 2533
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
imp 2531 2538
imp 2539 89
imp 2540 89
imp 2523 2541
imp 2542 89
imp 2543 89
imp 232 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 944 2552
all 2553
ind 1289
* 747 0
= 169 2556
imp 2557 89
all 2558
imp 2559 89
imp 2560 1080
all 2561
all 2562
* 569 0
s 2564
* 2565 5
s 2566
= 722 2567
imp 2568 89
all 2569
imp 2570 89
* 1 2567
+ 2572 112
= 17 2573
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
imp 2571 2578
imp 2579 89
imp 2580 89
imp 2563 2581
imp 2582 89
imp 2583 89
imp 232 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
= 1 5
imp 236 830
all 2594
all 2595
imp 2596 933
imp 2597 89
imp 2598 89
imp 232 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 945
spec 947 5 1377
spec 2608 1 2609
mp 944 2610 1377
refl 1
law 2612
subst 2593 1 51 2611 2613
= 217 2026
imp 2615 89
all 2616
imp 2617 89
+ 2031 51
= 17 2619
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
imp 2618 2624
imp 2625 89
imp 2626 89
imp 2024 2627
imp 2628 89
imp 2629 89
imp 232 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
* 17 0
* 112 0
= 1 2640
mul0 17
law 2642
refl 2639
law 2644
subst 2641 2639 0 2643 2645
spec 287 112 1377
subst 2638 0 2639 2646 2647
subst 2592 51 1 2614 2648
intro 2649
gen 2650
mp 2554 2555 2651
= 169 1400
imp 2653 89
all 2654
imp 2655 89
imp 2656 992
all 2657
all 2658
s 620
* 2660 5
s 2661
= 722 2662
imp 2663 89
all 2664
imp 2665 89
* 1 2662
+ 2667 112
= 17 2668
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
imp 2666 2673
imp 2674 89
imp 2675 89
imp 2659 2676
imp 2677 89
imp 2678 89
imp 232 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 1148 2208
imp 2688 89
imp 2689 89
imp 232 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
* 1 127
= 5 2699
imp 2700 89
imp 2698 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2687 2706
imp 850 1080
all 2708
all 2709
imp 2710 961
imp 2711 89
imp 2712 89
imp 232 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 976 1603
all 2722
all 2723
imp 2724 1011
imp 2725 89
imp 2726 89
imp 232 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
* 1 252
= 5 2736
imp 2737 89
imp 2735 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2721 2743
all 2744
spec 1033 17 1377
spec 2745 5 2746
spec 2707 1 2747
mp 972 2748 1377
* 780 1400
= 169 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 1603
all 2755
all 2756
* 576 620
s 2758
* 2759 5
s 2760
= 619 2761
imp 2762 89
all 2763
imp 2764 89
* 1 2761
+ 2766 127
= 17 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2765 2772
imp 2773 89
imp 2774 89
imp 2757 2775
imp 2776 89
imp 2777 89
imp 232 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
s 747
* 1587 2787
= 169 2788
imp 2789 89
all 2790
imp 2791 89
imp 2792 1706
all 2793
all 2794
s 2475
* 2796 5
s 2797
= 722 2798
imp 2799 89
all 2800
imp 2801 89
* 1 2798
+ 2803 112
= 17 2804
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
imp 2802 2809
imp 2810 89
imp 2811 89
imp 2795 2812
imp 2813 89
imp 2814 89
imp 232 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
= 1 17
refl 5
law 2825
subst 2824 5 1023 1377 2826
imp 568 1706
all 2828
all 2829
* 127 576
s 2831
+ 2832 1
= 2833 2026
imp 2834 89
all 2835
imp 2836 89
+ 2031 2831
= 17 2838
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
imp 2837 2843
imp 2844 89
imp 2845 89
imp 2830 2846
imp 2847 89
imp 2848 89
imp 232 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
+ 146 127
* 127 168
+ 1103 252
= 2860 1
* 17 127
+ 2862 127
* 252 356
= 1 2864
= 2864 1
+ 51 17
* 127 2867
+ 51 112
* 252 2869
= 2870 1
+ 127 2862
+ 1 252
= 1922 2873
spec 15 127 1377
spec 2874 2862 2875
* 127 51
+ 2877 146
* 252 51
+ 2879 1103
= 2880 1
+ 127 146
+ 252 1103
= 2883 1922
* 252 1
= 2885 2736
spec 66 127 1377
spec 2886 17 2887
refl 2882
law 2889
subst 2884 146 2862 2888 2890
+ 1 1103
= 2880 2892
spec 53 127 1377
refl 2878
law 2895
subst 2893 2877 127 2894 2896
subst 2881 2882 2872 2891 2897
* 252 289
+ 2879 2885
= 2899 2900
* 569 8
* 569 5
* 569 1
+ 2903 2904
= 2902 2905
all 2906
spec 74 127 1377
spec 2907 51 2908
spec 2901 17 2909
subst 2871 2878 2872 2898 2910
subst 2871 2872 2863 2876 2911
= 2864 2885
= 356 1
+ 1 112
= 113 2915
spec 15 17 1377
spec 2916 51 2917
+ 17 0
s 2919
+ 112 0
s 2921
= 2922 193
add0 17
law 2924
refl 2920
law 2926
subst 2923 2919 17 2925 2927
addS 17 0
law 2929
subst 1874 2920 168 2928 2930
subst 2052 1815 168 2931 1879
subst 2914 1815 2867 2918 2932
refl 2859
law 2934
subst 2913 168 2867 2933 2935
subst 2866 2868 2863 2912 2936
subst 2865 2859 2863 2937 2935
= 2860 2873
refl 2858
law 2940
subst 2939 146 2862 2888 2941
subst 2861 2863 2859 2938 2942
= 169 780
imp 2944 89
all 2945
imp 2946 89
imp 2947 1603
all 2948
all 2949
* 1400 5
s 2951
= 1389 2952
imp 2953 89
all 2954
imp 2955 89
* 1 2952
+ 2957 569
= 17 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2956 2963
imp 2964 89
imp 2965 89
imp 2950 2966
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
= 169 1587
imp 2978 89
all 2979
imp 2980 89
imp 2981 1706
all 2982
all 2983
* 2787 5
s 2985
= 722 2986
imp 2987 89
all 2988
imp 2989 89
* 1 2986
+ 2991 112
= 17 2992
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
imp 2990 2997
imp 2998 89
imp 2999 89
imp 2984 3000
imp 3001 89
imp 3002 89
imp 232 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
* 1587 747
+ 3012 1587
= 169 3013
imp 3014 89
all 3015
imp 3016 89
imp 3017 1706
all 3018
all 3019
* 127 112
s 3021
+ 3022 1
+ 1251 747
s 3024
* 3025 5
s 3026
= 3023 3027
imp 3028 89
all 3029
imp 3030 89
* 1 3027
+ 3032 3021
= 17 3033
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
imp 3031 3038
imp 3039 89
imp 3040 89
imp 3020 3041
imp 3042 89
imp 3043 89
imp 232 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3011 3052
imp 740 1779
all 3054
all 3055
imp 3056 834
imp 3057 89
imp 3058 89
imp 232 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
* 1690 780
+ 3068 569
= 169 3069
imp 3070 89
all 3071
imp 3072 89
imp 3073 1779
all 3074
all 3075
* 780 576
+ 3077 127
s 3078
* 3079 5
s 3080
= 1105 3081
imp 3082 89
all 3083
imp 3084 89
* 1 3081
+ 3086 1103
= 17 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
imp 3085 3092
imp 3093 89
imp 3094 89
imp 3076 3095
imp 3096 89
imp 3097 89
imp 232 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3067 3106
all 3107
= 169 3077
imp 3109 89
all 3110
imp 3111 89
imp 3112 1603
all 3113
all 3114
* 576 252
s 3116
* 3117 5
s 3118
= 722 3119
imp 3120 89
all 3121
imp 3122 89
* 1 3119
+ 3124 112
= 17 3125
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
imp 3123 3130
imp 3131 89
imp 3132 89
imp 3115 3133
imp 3134 89
imp 3135 89
imp 232 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
= 169 3012
imp 3145 89
all 3146
imp 3147 89
imp 3148 1706
all 3149
all 3150
s 1251
* 3152 5
s 3153
= 722 3154
imp 3155 89
all 3156
imp 3157 89
* 1 3154
+ 3159 112
= 17 3160
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
imp 3158 3165
imp 3166 89
imp 3167 89
imp 3151 3168
imp 3169 89
imp 3170 89
imp 232 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
v n13
* 5 3180
s 3181
+ 3182 1
= 3183 258
imp 3184 89
all 3185
imp 3186 89
+ 263 3181
= 127 3188
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
imp 3187 3193
imp 3194 89
imp 251 3195
imp 740 3196
all 3197
all 3198
imp 3199 834
imp 3200 89
imp 3201 89
imp 232 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
* 1763 1587
+ 3211 569
= 169 3212
imp 3213 89
all 3214
imp 3215 89
imp 3216 3196
all 3217
all 3218
+ 3012 127
s 3220
* 3221 5
s 3222
= 1105 3223
imp 3224 89
all 3225
imp 3226 89
* 1 3223
+ 3228 1103
= 17 3229
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 3227 3234
imp 3235 89
imp 3236 89
imp 3219 3237
imp 3238 89
imp 3239 89
imp 232 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3210 3248
all 3249
all 3250
imp 3179 3251
v n14
* 5 3253
s 3254
+ 3255 1
= 3256 258
imp 3257 89
all 3258
imp 3259 89
+ 263 3254
= 127 3261
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
imp 3260 3266
imp 3267 89
imp 251 3268
imp 740 3269
all 3270
all 3271
imp 3272 834
imp 3273 89
imp 3274 89
imp 232 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 1099 3269
all 3284
all 3285
imp 3286 1123
imp 3287 89
imp 3288 89
imp 232 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3283 3297
all 3298
all 3299
imp 3067 3300
all 3301
spec 1140 252 1377
spec 3302 146 3303
spec 3252 1 3304
imp 2698 3179
spec 3306 1 1377
mp 1022 3307 1377
mp 3144 3305 3308
spec 3108 127 3309
spec 3053 112 3310
mp 2977 3311 1377
subst 2857 2858 2859 2943 3312
subst 2823 1023 5 2827 3313
intro 3314
mp 1024 1377 1377
intro 3316
intro 3317
mp 1026 1377 3318
intro 3319
dne 3320
mp 1024 3315 3321
intro 3322
mp 1022 1377 1377
intro 3324
intro 3325
mp 1026 1377 3326
intro 3327
dne 3328
mp 1022 3323 3329
intro 3330
mp 1027 3331 1377
mp 2786 1377 3332
intro 3333
gen 3334
mp 1029 2749 3335
intro 3336
dne 3337
intro 3338
gen 3339
intro 3340
gen 3341
mp 2515 2652 3342
intro 3343
gen 3344
gen 3345
gen 3346
mp 1294 2474 3347
intro 3348
spec 56 1 1377
= 2441 1224
imp 3351 89
all 3352
imp 3353 89
+ 1229 2439
= 17 3355
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
imp 3354 3360
imp 3361 89
imp 3362 89
imp 2424 3363
imp 3364 89
imp 3365 89
imp 232 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 944 3374
spec 886 0 2467
spec 3375 51 3376
spec 287 1 1377
mp 287 3377 3378
subst 2435 55 1 3350 3379
gen 3380
mp 1250 3349 3381
intro 3382
= 311 5
imp 3384 89
all 3385
imp 3386 89
imp 192 121
imp 3387 3388
spec 900 5 1377
spec 3389 1 3390
= 1922 127
imp 3392 89
all 3393
imp 3394 89
= 1380 2952
imp 3396 89
all 3397
imp 3398 89
+ 2957 252
= 17 3400
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 3399 3405
imp 3406 89
imp 3407 89
imp 2950 3408
imp 3409 89
imp 3410 89
imp 232 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 1145 1603
all 3420
all 3421
imp 3422 2208
imp 3423 89
imp 3424 89
imp 232 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 3387
imp 3419 3434
imp 3395 3435
= 1936 252
imp 3437 89
all 3438
imp 3439 89
= 619 2986
imp 3441 89
all 3442
imp 3443 89
+ 2991 127
= 17 3445
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 3444 3450
imp 3451 89
imp 3452 89
imp 2984 3453
imp 3454 89
imp 3455 89
imp 232 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 2947 1706
all 3465
all 3466
= 722 2952
imp 3468 89
all 3469
imp 3470 89
+ 2957 112
= 17 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3471 3477
imp 3478 89
imp 3479 89
imp 3467 3480
imp 3481 89
imp 3482 89
imp 232 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 897
imp 3464 3492
imp 3440 3493
all 3494
+ 576 1
= 3496 112
imp 3497 89
all 3498
imp 3499 89
= 169 1690
imp 3501 89
all 3502
imp 3503 89
imp 3504 1779
all 3505
all 3506
s 780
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
imp 1807 897
imp 3535 3536
imp 3500 3537
all 3538
all 3539
imp 1145 3196
all 3541
all 3542
imp 3543 1164
imp 3544 89
imp 3545 89
imp 232 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 976 3196
all 3555
all 3556
imp 3557 1011
imp 3558 89
imp 3559 89
imp 232 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 897
imp 3554 3569
imp 132 3570
all 3571
all 3572
all 3573
spec 1196 127 1377
spec 3574 112 3575
spec 3540 17 3576
spec 3495 5 3577
spec 3436 1 3578
mp 132 3579 1377
mp 1175 3580 1377
mp 1189 3581 1377
mp 897 3391 3582
imp 302 1964
spec 189 0 1377
spec 3584 1 3585
imp 3433 302
imp 740 1706
all 3588
all 3589
imp 3590 834
imp 3591 89
imp 3592 89
imp 232 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 302
all 3602
spec 1201 127 1377
mp 1206 3604 1377
spec 3603 17 3605
spec 3587 1 3606
mp 1189 3607 1377
mp 302 3586 3608
subst 2593 1 0 1377 2613
mp 1963 3609 3610
intro 3611
mp 192 3583 3612
intro 3613
intro 3614
intro 3615
intro 3616
gen 3617
gen 3618
gen 3619
gen 3620
gen 3621
mp 1215 3383 3622
intro 3623
imp 972 302
all 3625
imp 1199 3626
all 3627
imp 944 302
all 3629
ind 1199
spec 92 51 1377
subst 302 51 1 2614 3632
intro 3633
gen 3634
mp 3630 3631 3635
subst 2824 5 1023 3321 2826
spec 309 1 1377
spec 308 112 3638
imp 2698 302
spec 3640 1 1377
mp 1022 3641 3329
mp 302 3639 3642
mp 417 3643 1377
subst 302 1023 5 3637 3644
mp 298 1377 3645
intro 3646
gen 3647
mp 1029 2749 3648
intro 3649
dne 3650
intro 3651
gen 3652
intro 3653
gen 3654
mp 3628 3636 3655
intro 3656
gen 3657
mp 1202 3624 3658
intro 3659
imp 3601 89
all 3661
imp 3067 89
all 3663
imp 3664 89
spec 892 252 1377
spec 3665 1 3666
* 127 1
= 3668 112
imp 3669 89
all 3670
imp 3671 89
= 2885 5
imp 3673 89
all 3674
imp 3675 89
imp 3467 3408
imp 3677 89
imp 3678 89
imp 232 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
* 569 112
s 3688
+ 3689 1
= 3690 2952
imp 3691 89
all 3692
imp 3693 89
+ 2957 3688
= 17 3695
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
imp 3694 3700
imp 3701 89
imp 3702 89
imp 3467 3703
imp 3704 89
imp 3705 89
imp 232 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 2981 1779
all 3715
all 3716
* 576 127
s 3718
+ 3719 1
= 3720 2986
imp 3721 89
all 3722
imp 3723 89
+ 2991 3718
= 17 3725
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
imp 3724 3730
imp 3731 89
imp 3732 89
imp 3717 3733
imp 3734 89
imp 3735 89
imp 232 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3717 3000
imp 3745 89
imp 3746 89
imp 232 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
* 127 5
= 3756 1
imp 3755 3757
imp 3744 3758
imp 3504 3196
all 3760
all 3761
imp 3762 3524
imp 3763 89
imp 3764 89
imp 232 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
= 722 3510
imp 3774 89
all 3775
imp 3776 89
+ 3515 112
= 17 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
imp 3777 3783
imp 3784 89
imp 3785 89
imp 3762 3786
imp 3787 89
imp 3788 89
imp 232 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 104
imp 3773 3798
all 3799
imp 976 3269
all 3801
all 3802
imp 3803 1047
imp 3804 89
imp 3805 89
imp 232 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3803 1011
imp 3815 89
imp 3816 89
imp 232 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 104
imp 3814 3826
all 3827
all 3828
spec 1063 569 1377
spec 3829 127 3830
spec 3800 311 3831
spec 3759 17 3832
imp 568 1779
all 3834
all 3835
= 3720 2026
imp 3837 89
all 3838
imp 3839 89
+ 2031 3718
= 17 3841
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
imp 3840 3846
imp 3847 89
imp 3848 89
imp 3836 3849
imp 3850 89
imp 3851 89
imp 232 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
+ 1690 576
= 169 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 1779
all 3866
all 3867
* 576 112
s 3869
+ 3870 1
+ 780 252
s 3872
* 3873 5
s 3874
= 3871 3875
imp 3876 89
all 3877
imp 3878 89
* 1 3875
+ 3880 3869
= 17 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
imp 3879 3886
imp 3887 89
imp 3888 89
imp 3868 3889
imp 3890 89
imp 3891 89
imp 232 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 1807 3900
+ 1763 569
= 169 3902
imp 3903 89
all 3904
imp 3905 89
imp 3906 3196
all 3907
all 3908
* 747 112
s 3910
+ 3911 1
+ 1587 127
s 3913
* 3914 5
s 3915
= 3912 3916
imp 3917 89
all 3918
imp 3919 89
* 1 3916
+ 3921 3910
= 17 3922
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
imp 3920 3927
imp 3928 89
imp 3929 89
imp 3909 3930
imp 3931 89
imp 3932 89
imp 232 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3210 3941
all 3942
= 1389 2986
imp 3944 89
all 3945
imp 3946 89
+ 2991 569
= 17 3948
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
imp 3947 3953
imp 3954 89
imp 3955 89
imp 2984 3956
imp 3957 89
imp 3958 89
imp 232 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3507 3786
imp 3968 89
imp 3969 89
imp 232 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
+ 3180 569
= 169 3979
imp 3980 89
all 3981
imp 3982 89
imp 3983 3269
all 3984
all 3985
+ 1690 127
s 3987
* 3988 5
s 3989
= 1105 3990
imp 3991 89
all 3992
imp 3993 89
* 1 3990
+ 3995 1103
= 17 3996
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
imp 3994 4001
imp 4002 89
imp 4003 89
imp 3986 4004
imp 4005 89
imp 4006 89
imp 232 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 3283 4015
all 4016
all 4017
imp 3978 4018
v n15
* 5 4020
s 4021
+ 4022 1
= 4023 258
imp 4024 89
all 4025
imp 4026 89
+ 263 4021
= 127 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 4027 4033
imp 4034 89
imp 251 4035
imp 740 4036
all 4037
all 4038
imp 4039 834
imp 4040 89
imp 4041 89
imp 232 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 1099 4036
all 4051
all 4052
imp 4053 1123
imp 4054 89
imp 4055 89
imp 232 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 4050 4064
all 4065
all 4066
imp 3210 4067
all 4068
spec 1140 569 1377
spec 4069 252 4070
spec 4019 112 4071
mp 3967 4072 1377
spec 3943 5 4073
spec 3901 1 4074
mp 3601 4075 1377
subst 3860 532 127 1377 4076
mp 3714 3833 4077
mp 3687 4078 1377
= 311 311
= 3668 3756
imp 4081 89
spec 4082 1 1377
refl 311
law 4084
mp 4080 4083 4085
intro 4086
subst 3676 311 17 4079 4087
mp 3672 1377 4088
intro 4089
gen 4090
mp 3662 3667 4091
intro 4092
dne 4093
mp 315 1377 4094
intro 4095
gen 4096
mp 131 1377 4097
intro 4098
dne 4099
intro 4100
intro 4101
intro 4102
gen 4103
gen 4104
gen 4105
gen 4106
gen 4107
mp 1197 3660 4108
intro 4109
+ 747 846
= 169 4111
imp 4112 89
all 4113
imp 4114 89
imp 4115 1080
all 4116
all 4117
+ 569 618
s 4119
* 4120 5
s 4121
= 1105 4122
imp 4123 89
all 4124
imp 4125 89
* 1 4122
+ 4127 1103
= 17 4128
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
imp 4126 4133
imp 4134 89
imp 4135 89
imp 4118 4136
imp 4137 89
imp 4138 89
imp 232 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 2721 4147
all 4148
imp 1136 4149
all 4150
imp 236 992
all 4152
all 4153
imp 4154 933
imp 4155 89
imp 4156 89
imp 232 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
+ 576 0
= 169 4166
imp 4167 89
all 4168
imp 4169 89
imp 4170 992
all 4171
all 4172
+ 252 0
s 4174
* 4175 5
s 4176
= 3023 4177
imp 4178 89
all 4179
imp 4180 89
* 1 4177
+ 4182 3021
= 17 4183
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
imp 4181 4188
imp 4189 89
imp 4190 89
imp 4173 4191
imp 4192 89
imp 4193 89
imp 232 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
imp 4165 4202
all 4203
ind 1136
+ 747 0
= 169 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 1080
all 4211
all 4212
+ 569 0
s 4214
* 4215 5
s 4216
= 722 4217
imp 4218 89
all 4219
imp 4220 89
* 1 4217
+ 4222 112
= 17 4223
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
imp 4221 4228
imp 4229 89
imp 4230 89
imp 4213 4231
imp 4232 89
imp 4233 89
imp 232 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
= 1 69
= 70 17
imp 236 1080
all 4245
all 4246
imp 4247 933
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
imp 4258 945
spec 947 112 1377
spec 4259 1 4260
mp 4165 4261 1377
subst 2593 1 51 4262 2613
spec 53 5 1377
subst 4244 51 1 4263 4264
refl 59
law 4266
subst 4243 59 5 4265 4267
= 1380 2026
imp 4269 89
all 4270
imp 4271 89
+ 2031 252
= 17 4273
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
imp 4272 4278
imp 4279 89
imp 4280 89
imp 2024 4281
imp 4282 89
imp 4283 89
imp 232 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
= 1 2921
refl 2919
law 4294
subst 4293 2919 17 2925 4295
subst 4292 17 2919 4296 1377
subst 4242 5 59 4268 4297
intro 4298
gen 4299
mp 4204 4205 4300
imp 2656 1603
all 4302
all 4303
imp 4304 2676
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
imp 1145 1706
all 4316
all 4317
imp 4318 2208
imp 4319 89
imp 4320 89
imp 232 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
* 1 569
= 5 4330
imp 4331 89
imp 4329 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 4315 4337
imp 850 1706
all 4339
all 4340
imp 4341 961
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
* 1 576
= 5 4353
imp 4354 89
imp 1807 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 4352 4360
all 4361
spec 1033 127 1377
spec 4362 5 4363
spec 4338 1 4364
mp 2721 4365 1377
+ 780 1400
= 169 4367
imp 4368 89
all 4369
imp 4370 89
imp 4371 1603
all 4372
all 4373
+ 1260 1
+ 576 620
s 4376
* 4377 5
s 4378
= 4375 4379
imp 4380 89
all 4381
imp 4382 89
* 1 4379
+ 4384 1259
= 17 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 4383 4390
imp 4391 89
imp 4392 89
imp 4374 4393
imp 4394 89
imp 4395 89
imp 232 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
+ 1587 2787
= 169 4405
imp 4406 89
all 4407
imp 4408 89
imp 4409 1706
all 4410
all 4411
s 4111
* 4413 5
s 4414
= 722 4415
imp 4416 89
all 4417
imp 4418 89
* 1 4415
+ 4420 112
= 17 4421
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
imp 4419 4426
imp 4427 89
imp 4428 89
imp 4412 4429
imp 4430 89
imp 4431 89
imp 232 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
* 311 252
* 3756 569
= 4442 1
* 112 2736
* 127 902
= 4445 3668
subst 2824 5 2736 1377 2826
refl 4444
law 4448
subst 4446 2736 5 4447 4449
* 1 854
= 1 4445
= 4445 1
* 1023 252
* 5 127
* 4455 1
* 5 3668
= 4456 4457
spec 86 1 1377
spec 85 112 4459
spec 4458 252 4460
= 4442 4330
= 3668 2699
spec 66 112 1377
spec 4463 1 4464
refl 4441
law 4466
subst 4462 311 1023 4465 4467
= 1 4442
* 3756 1
* 127 59
= 4470 4471
* 252 5
* 4473 1
* 252 59
= 4474 4475
all 4476
spec 86 112 1377
spec 4477 1 4478
spec 4472 252 4479
subst 4469 4441 4444 4480 4467
subst 4453 4441 4454 4468 4481
subst 4453 4454 4451 4461 4482
subst 4452 4444 4451 4483 4449
subst 4443 4454 4451 4461 4468
subst 4443 4451 4444 4484 4485
subst 4443 4444 148 4450 4486
* 3718 780
s 4488
+ 4489 1
= 4490 2026
imp 4491 89
all 4492
imp 4493 89
+ 2031 4488
= 17 4495
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
imp 4494 4500
imp 4501 89
imp 4502 89
imp 2830 4503
imp 4504 89
imp 4505 89
imp 232 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
s 133
+ 127 168
+ 252 112
s 4517
= 4518 1
+ 17 127
+ 51 4520
+ 252 356
= 1 4522
= 4522 1
+ 127 2867
+ 252 2869
= 4526 1
+ 51 133
+ 51 4517
= 4529 289
spec 2874 17 2875
refl 4528
law 4532
subst 4530 133 4520 4531 4533
+ 252 289
+ 51 1922
= 4535 4536
+ 569 8
+ 5 1936
= 4538 4539
all 4540
spec 34 127 1377
spec 4541 51 4542
spec 4537 17 4543
subst 4527 4528 4521 4534 4544
= 4522 1922
refl 4516
law 4547
subst 4546 168 2867 2933 4548
subst 4524 4525 4521 4545 4549
subst 4523 4516 4521 4550 4548
+ 4520 51
+ 112 252
+ 4553 51
= 4554 1
+ 51 127
+ 17 4556
+ 112 289
+ 51 113
= 4558 4559
+ 127 8
+ 5 128
= 4561 4562
all 4563
spec 34 17 1377
spec 4564 51 4565
spec 4560 127 4566
+ 17 1501
+ 112 1342
= 4569 113
spec 2874 51 2875
refl 4568
law 4572
subst 4570 1501 4556 4571 4573
+ 4553 1
+ 112 1922
= 4575 4576
+ 1915 1
= 4578 4561
all 4579
spec 23 17 1377
spec 4580 127 4581
spec 4577 51 4582
subst 4555 4568 4557 4574 4583
subst 4555 4557 4521 4567 4584
s 4520
= 1 4554
+ 4520 0
s 4588
+ 4553 0
s 4590
= 4591 193
add0 4520
law 4593
refl 4589
law 4595
subst 4592 4588 4520 4594 4596
addS 4520 0
law 4598
subst 4555 4589 4586 4597 4599
refl 4552
law 4601
subst 4587 4552 4586 4600 4602
= 4518 193
refl 4515
law 4605
subst 4604 133 4520 4531 4606
subst 4519 4586 4552 4603 4607
subst 4519 4552 4521 4585 4608
subst 4519 4521 4516 4551 4609
+ 780 576
= 169 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 1603
all 4616
all 4617
+ 576 252
s 4619
* 4620 5
s 4621
= 3690 4622
imp 4623 89
all 4624
imp 4625 89
* 1 4622
+ 4627 3688
= 17 4628
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 4626 4633
imp 4634 89
imp 4635 89
imp 4618 4636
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
+ 1587 747
= 169 4648
imp 4649 89
all 4650
imp 4651 89
imp 4652 1706
all 4653
all 4654
s 1095
* 4656 5
s 4657
= 722 4658
imp 4659 89
all 4660
imp 4661 89
* 1 4658
+ 4663 112
= 17 4664
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
imp 4662 4669
imp 4670 89
imp 4671 89
imp 4655 4672
imp 4673 89
imp 4674 89
imp 232 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
s 4648
= 169 4684
imp 4685 89
all 4686
imp 4687 89
imp 4688 1706
all 4689
all 4690
* 112 780
s 4692
+ 4693 1
s 4656
* 4695 5
s 4696
= 4694 4697
imp 4698 89
all 4699
imp 4700 89
* 1 4697
+ 4702 4692
= 17 4703
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
imp 4701 4708
imp 4709 89
imp 4710 89
imp 4691 4711
imp 4712 89
imp 4713 89
imp 232 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4683 4722
imp 850 1779
all 4724
all 4725
* 112 1587
s 4727
+ 4728 1
= 4729 859
imp 4730 89
all 4731
imp 4732 89
+ 864 4727
= 17 4734
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
imp 4733 4739
imp 4740 89
imp 4741 89
imp 4726 4742
imp 4743 89
imp 4744 89
imp 232 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 3067 4753
all 4754
spec 887 252 1377
spec 4755 133 4756
spec 4723 311 4757
= 3871 4658
imp 4759 89
all 4760
imp 4761 89
+ 4663 3869
= 17 4763
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
imp 4762 4768
imp 4769 89
imp 4770 89
imp 4655 4771
imp 4772 89
imp 4773 89
imp 232 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4329 4782
spec 4783 1 1377
mp 2735 4784 1377
mp 4647 4758 4785
subst 4514 4515 4516 4610 4786
subst 4440 4441 148 4487 4787
intro 4788
mp 2737 1377 1377
intro 4790
intro 4791
mp 2739 1377 4792
intro 4793
dne 4794
mp 2737 4789 4795
intro 4796
mp 2735 1377 1377
intro 4798
intro 4799
mp 2739 1377 4800
intro 4801
dne 4802
mp 2735 4797 4803
intro 4804
mp 2740 4805 1377
mp 4404 1377 4806
intro 4807
gen 4808
mp 2742 4366 4809
intro 4810
dne 4811
intro 4812
gen 4813
intro 4814
gen 4815
mp 4151 4301 4816
intro 4817
gen 4818
gen 4819
gen 4820
mp 1141 4110 4821
intro 4822
= 619 2662
imp 4824 89
all 4825
imp 4826 89
+ 2667 127
= 17 4828
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 4827 4833
imp 4834 89
imp 4835 89
imp 2659 4836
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
imp 2687 104
imp 4847 4848
all 4849
all 4850
imp 1062 4851
all 4852
= 619 219
imp 4854 89
all 4855
imp 4856 89
+ 224 127
= 17 4858
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
imp 4857 4863
imp 4864 89
imp 4865 89
imp 2596 4866
imp 4867 89
imp 4868 89
imp 232 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 2607 104
imp 4877 4878
all 4879
all 4880
ind 1062
= 17 1
imp 4165 945
spec 947 17 1377
spec 4884 1 4885
mp 2607 4886 1377
subst 2593 1 51 4887 2613
spec 4884 5 4885
mp 4877 4889 1377
subst 4883 51 1 4888 4890
intro 4891
intro 4892
gen 4893
gen 4894
mp 4881 4882 4895
= 17 2699
imp 4897 89
imp 2698 4898
imp 4899 89
imp 4900 89
all 4901
= 169 2787
imp 4903 89
all 4904
imp 4905 89
imp 4906 1080
all 4907
all 4908
s 846
* 4910 5
s 4911
= 722 4912
imp 4913 89
all 4914
imp 4915 89
* 1 4912
+ 4917 112
= 17 4918
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
imp 4916 4923
imp 4924 89
imp 4925 89
imp 4909 4926
imp 4927 89
imp 4928 89
imp 232 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 2950 3480
imp 4938 89
imp 4939 89
imp 232 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 2738
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4937 4953
imp 850 1603
all 4955
all 4956
imp 4957 961
imp 4958 89
imp 4959 89
imp 232 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 1751 4332
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
imp 4968 4973
all 4974
spec 1033 112 1377
spec 4975 17 4976
spec 4954 5 4977
mp 4847 4978 1377
= 17 2736
imp 4980 89
imp 4948 4981
imp 4982 89
imp 4983 89
all 4984
= 619 4912
imp 4986 89
all 4987
imp 4988 89
+ 4917 127
= 17 4990
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
imp 4989 4995
imp 4996 89
imp 4997 89
imp 4909 4998
imp 4999 89
imp 5000 89
imp 232 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
= 169 3508
imp 5010 89
all 5011
imp 5012 89
imp 5013 1603
all 5014
all 5015
s 1400
* 5017 5
s 5018
= 722 5019
imp 5020 89
all 5021
imp 5022 89
* 1 5019
+ 5024 112
= 17 5025
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
imp 5023 5030
imp 5031 89
imp 5032 89
imp 5016 5033
imp 5034 89
imp 5035 89
imp 232 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 3011 4332
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5044 5049
spec 4362 112 4363
spec 5050 5 5051
mp 5009 5052 1377
= 112 17
= 127 1
* 17 569
= 5056 1
mp 4980 1377 1377
intro 5058
intro 5059
mp 4982 1377 5060
intro 5061
dne 5062
subst 2055 17 2736 5063 2057
= 5056 4330
= 619 2952
imp 5066 89
all 5067
imp 5068 89
+ 2957 127
= 17 5070
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
imp 5069 5075
imp 5076 89
imp 5077 89
imp 2950 5078
imp 5079 89
imp 5080 89
imp 232 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
= 1380 2986
imp 5090 89
all 5091
imp 5092 89
+ 2991 252
= 17 5094
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
imp 5093 5099
imp 5100 89
imp 5101 89
imp 2984 5102
imp 5103 89
imp 5104 89
imp 232 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 3011 4883
imp 5113 5114
imp 3978 104
imp 3535 5116
all 5117
spec 5118 5 1377
spec 5115 1 5119
= 112 253
imp 5121 89
imp 5089 5122
mp 5089 1377 1377
intro 5124
intro 5125
mp 5123 1377 5126
intro 5127
dne 5128
mp 5089 5120 5129
mp 4948 1377 1377
intro 5131
intro 5132
mp 4982 1377 5133
intro 5134
dne 5135
mp 4948 5130 5136
refl 253
law 5138
subst 5065 5 1 5137 5139
subst 5057 2736 17 5064 5140
mp 5121 1377 1377
intro 5142
intro 5143
mp 5123 1377 5144
intro 5145
dne 5146
subst 5055 253 17 5141 5147
mp 5054 1377 5148
intro 5149
gen 5150
mp 4985 5053 5151
intro 5152
dne 5153
mp 37 1377 5154
intro 5155
gen 5156
mp 4902 4979 5157
intro 5158
dne 5159
intro 5160
intro 5161
gen 5162
gen 5163
intro 5164
gen 5165
mp 4853 4896 5166
gen 5167
mp 1064 4823 5168
intro 5169
imp 4902 89
= 112 2736
imp 5172 89
imp 4948 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
* 620 17
s 5179
= 7 5180
imp 5181 89
all 5182
imp 5183 89
* 1 5180
+ 5185 5
= 112 5186
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
imp 5184 5191
imp 5192 89
imp 5193 89
all 5194
= 252 244
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
imp 242 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
all 5205
spec 393 5 1377
spec 5206 1 5207
spec 391 112 5208
= 127 4330
imp 5210 89
imp 3011 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
spec 5214 1 1377
= 127 225
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
imp 223 5222
imp 5223 89
= 569 244
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
imp 242 5229
imp 5230 89
= 569 1072
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
imp 1071 5236
imp 5237 89
imp 5231 5238
imp 1145 5239
all 5240
all 5241
= 169 1150
imp 5243 89
all 5244
imp 5245 89
+ 1155 17
= 127 5247
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
imp 5246 5252
imp 5253 89
imp 5254 89
imp 5242 5255
imp 5256 89
imp 5257 89
imp 5224 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
spec 4946 17 1377
s 2088
= 217 5265
imp 5266 89
all 5267
imp 5268 89
* 1 5265
+ 5270 51
= 112 5271
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
imp 5269 5276
imp 5277 89
* 256 127
s 5279
= 979 5280
imp 5281 89
all 5282
imp 5283 89
* 1 5280
+ 5285 977
= 252 5286
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
imp 5284 5291
imp 5292 89
imp 804 5293
imp 976 5294
all 5295
all 5296
imp 5297 5194
imp 5298 89
imp 5299 89
imp 5278 5300
imp 5301 89
spec 5261 5 1377
mp 5278 1377 1377
= 722 2787
imp 5305 89
all 5306
imp 5307 89
= 7 441
imp 5309 89
all 5310
imp 5311 89
* 1 441
+ 5313 5
= 569 5314
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
imp 5312 5319
imp 5320 89
s 356
* 5322 252
s 5323
= 1067 5324
imp 5325 89
all 5326
imp 5327 89
* 1 5324
+ 5329 1065
= 569 5330
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
imp 5328 5335
imp 5336 89
imp 5321 5337
imp 5308 5338
* 256 569
s 5340
= 1590 5341
imp 5342 89
all 5343
imp 5344 89
* 1 5341
+ 5346 1588
= 576 5347
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 5345 5352
imp 5353 89
imp 585 5354
imp 5013 5355
all 5356
spec 5357 5 1377
spec 5339 1 5358
= 3496 1400
imp 5360 89
all 5361
imp 5362 89
= 722 747
imp 5364 89
all 5365
imp 5366 89
+ 747 1
= 5368 5
imp 5369 89
all 5370
imp 5371 89
= 722 5
imp 5373 89
all 5374
imp 5375 89
imp 5372 5376
imp 5367 5377
= 619 17
imp 5379 89
all 5380
imp 5381 89
= 619 5
imp 5383 89
all 5384
imp 5385 89
imp 108 5386
imp 5382 5387
all 5388
spec 125 6 1377
spec 5389 569 5390
spec 5378 846 5391
mp 976 5392 1377
spec 102 569 1377
mp 5363 5393 5394
mp 2656 5359 5395
mp 804 5396 1377
intro 5397
intro 5398
gen 5399
gen 5400
mp 5297 1377 5401
mp 5193 5402 1377
intro 5403
mp 5299 5304 5404
intro 5405
mp 5302 5303 5406
intro 5407
mp 5263 5264 5408
intro 5409
mp 4948 1377 5410
* 2660 17
s 5412
= 904 5413
imp 5414 89
all 5415
imp 5416 89
* 1 5413
+ 5418 902
= 112 5419
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
imp 5417 5424
imp 5425 89
= 619 5413
imp 5427 89
all 5428
imp 5429 89
+ 5418 127
= 112 5431
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
imp 5430 5436
imp 5437 89
* 4910 112
s 5439
= 1380 5440
imp 5441 89
all 5442
imp 5443 89
* 1 5440
+ 5445 252
= 127 5446
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
imp 5444 5451
imp 5452 89
= 7 5440
imp 5454 89
all 5455
imp 5456 89
+ 5445 5
= 127 5458
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
imp 5457 5463
imp 5464 89
imp 5465 5055
imp 5453 5466
* 5017 127
s 5468
= 169 5469
imp 5470 89
all 5471
imp 5472 89
* 1 5469
+ 5474 17
= 252 5475
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 5473 5480
imp 5481 89
= 7 5469
imp 5483 89
all 5484
imp 5485 89
+ 5474 5
= 252 5487
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
imp 5486 5492
imp 5493 89
imp 5494 104
imp 5482 5495
all 5496
= 169 441
imp 5498 89
all 5499
imp 5500 89
+ 5313 17
= 569 5502
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
imp 5501 5507
imp 5508 89
imp 5321 104
imp 5509 5510
all 5511
all 5512
= 576 519
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
imp 517 5518
imp 5519 89
= 576 674
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
imp 673 5525
imp 5526 89
imp 5527 104
imp 5520 5528
all 5529
all 5530
all 5531
spec 687 17 1377
spec 5532 5 5533
spec 5513 618 5534
spec 5497 112 5535
spec 5467 2736 5536
mp 5438 5537 1377
= 1380 620
imp 5539 89
all 5540
imp 5541 89
= 1389 846
imp 5543 89
all 5544
imp 5545 89
* 846 112
s 5547
= 7 5548
imp 5549 89
all 5550
imp 5551 89
* 1 5548
+ 5553 5
= 127 5554
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
imp 5552 5559
imp 5560 89
= 817 5440
imp 5562 89
all 5563
imp 5564 89
+ 5445 815
= 127 5566
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
imp 5565 5571
imp 5572 89
imp 5561 5573
imp 5546 5574
imp 2656 5294
all 5576
spec 5577 127 1377
spec 5575 1 5578
spec 92 618 1377
mp 5542 5579 5580
mp 5193 5581 1377
mp 5426 5538 5582
mp 5172 5411 5583
intro 5584
mp 5175 5217 5585
intro 5586
mp 5216 1377 5587
intro 5588
gen 5589
mp 5195 5209 5590
intro 5591
dne 5592
intro 5593
mp 960 1377 1377
intro 5595
intro 5596
mp 962 1377 5597
intro 5598
dne 5599
mp 960 5594 5600
intro 5601
mp 853 1377 1377
intro 5603
intro 5604
mp 962 1377 5605
intro 5606
dne 5607
mp 853 5602 5608
intro 5609
mp 963 1377 1377
intro 5611
intro 5612
mp 965 1377 5613
intro 5614
dne 5615
mp 963 5610 5616
intro 5617
mp 232 1377 1377
intro 5619
intro 5620
mp 965 1377 5621
intro 5622
dne 5623
mp 232 5618 5624
intro 5625
mp 966 5626 1377
mp 5178 1377 5627
intro 5628
gen 5629
mp 968 1377 5630
intro 5631
dne 5632
mp 5171 1377 5633
intro 5634
gen 5635
mp 971 1377 5636
intro 5637
dne 5638
intro 5639
gen 5640
gen 5641
gen 5642
mp 1034 5170 5643
intro 5644
= 5 51
= 17 51
= 619 5265
imp 5648 89
all 5649
imp 5650 89
+ 5270 127
= 112 5652
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
imp 5651 5657
imp 5658 89
= 7 5265
imp 5660 89
all 5661
imp 5662 89
+ 5270 5
= 112 5664
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 5663 5669
imp 5670 89
= 112 1
imp 5671 5672
imp 5659 5673
s 2090
= 169 5675
imp 5676 89
all 5677
imp 5678 89
* 1 5675
+ 5680 17
= 127 5681
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
imp 5679 5686
imp 5687 89
= 7 5675
imp 5689 89
all 5690
imp 5691 89
+ 5680 5
= 127 5693
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
imp 5692 5698
imp 5699 89
imp 5700 104
imp 5688 5701
all 5702
= 569 519
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
imp 517 5708
imp 5709 89
= 569 674
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
imp 673 5715
imp 5716 89
imp 5717 104
imp 5710 5718
all 5719
all 5720
all 5721
spec 687 5 1377
spec 5722 1 5723
spec 685 0 5724
spec 5703 17 5725
spec 5674 51 5726
mp 932 5727 1377
mp 232 5728 1377
intro 5729
mp 932 1377 1377
intro 5731
intro 5732
mp 934 1377 5733
intro 5734
dne 5735
mp 932 5730 5736
intro 5737
mp 920 1377 1377
intro 5739
intro 5740
mp 934 1377 5741
intro 5742
dne 5743
mp 920 5738 5744
intro 5745
mp 935 1377 1377
intro 5747
intro 5748
mp 937 1377 5749
intro 5750
dne 5751
mp 935 5746 5752
intro 5753
mp 937 1377 5621
intro 5755
dne 5756
mp 232 5754 5757
intro 5758
mp 938 5759 1377
mp 5647 1377 5760
intro 5761
gen 5762
mp 940 1377 5763
intro 5764
dne 5765
mp 5646 1377 5766
intro 5767
gen 5768
mp 943 1377 5769
intro 5770
dne 5771
intro 5772
gen 5773
gen 5774
mp 948 5645 5775
intro 5776
+ 148 1
= 5778 17
imp 5779 89
all 5780
imp 5781 89
= 113 148
imp 5783 89
all 5784
imp 5785 89
= 128 146
imp 5787 89
all 5788
imp 5789 89
= 147 5
imp 5791 89
all 5792
imp 5793 89
imp 5794 692
imp 5790 5795
= 1922 17
imp 5797 89
all 5798
imp 5799 89
imp 108 1992
imp 5800 5801
all 5802
spec 125 17 1377
spec 5803 70 5804
spec 5796 5 5805
= 128 3756
imp 5807 89
all 5808
imp 5809 89
imp 302 5810
spec 332 17 1377
spec 5811 1 5812
spec 1966 1 1967
spec 97 1 1377
mp 97 5814 5815
subst 191 0 1 1377 2070
mp 191 1377 5817
intro 5818
mp 1964 5816 5819
mp 302 5813 5820
mp 5786 5806 5821
= 148 1
imp 5823 5794
spec 110 70 1377
spec 5824 5 5825
mp 894 5826 1377
mp 5782 5822 5827
intro 5828
= 5 0
= 148 311
refl 70
law 5832
subst 5831 1 0 1377 5833
subst 5823 2639 0 2643 5834
= 1 148
subst 5836 70 5 1377 5833
subst 4883 70 0 5835 5837
mp 5830 1377 5838
intro 5839
mp 192 5829 5840
mp 117 1377 5841
intro 5842
gen 5843
mp 896 1377 5844
intro 5845
dne 5846
intro 5847
intro 5848
gen 5849
gen 5850
mp 901 5777 5851
intro 5852
imp 972 89
all 5854
imp 5855 89
imp 891 5856
all 5857
imp 944 89
all 5859
imp 5860 89
ind 891
spec 5859 51 1377
mp 287 5863 3378
intro 5864
mp 5861 5862 5865
imp 2687 89
all 5867
imp 5868 89
* 1 17
spec 5867 5870 1377
* 112 569
s 5872
+ 5873 1
= 5874 2662
imp 5875 89
all 5876
imp 5877 89
+ 2667 5872
= 17 5879
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
imp 5878 5884
imp 5885 89
imp 5886 89
imp 2659 5887
imp 5888 89
imp 5889 89
imp 232 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 1022 5898
* 112 576
s 5900
+ 5901 1
= 5902 859
imp 5903 89
all 5904
imp 5905 89
+ 864 5900
= 17 5907
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
imp 5906 5912
imp 5913 89
imp 5914 89
imp 2710 5915
imp 5916 89
imp 5917 89
imp 232 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 1094 5926
all 5927
spec 887 17 1377
spec 5928 5 5929
spec 5899 1 5930
mp 845 5931 1377
mp 884 5871 5932
intro 5933
mp 5869 1377 5934
intro 5935
gen 5936
mp 890 1377 5937
intro 5938
dne 5939
intro 5940
gen 5941
mp 5858 5866 5942
gen 5943
mp 893 5853 5944
intro 5945
* 127 569
s 5947
+ 5948 1
= 5949 2662
imp 5950 89
all 5951
imp 5952 89
+ 2667 5947
= 17 5954
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
imp 5953 5959
imp 5960 89
imp 5961 89
imp 2659 5962
imp 5963 89
imp 5964 89
imp 232 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
* 252 576
s 5974
+ 5975 1
= 5976 4912
imp 5977 89
all 5978
imp 5979 89
+ 4917 5974
= 17 5981
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
imp 5980 5986
imp 5987 89
imp 5988 89
imp 4909 5989
imp 5990 89
imp 5991 89
imp 232 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
= 7 438
imp 6001 89
all 6002
imp 6003 89
* 1 438
+ 6005 5
= 569 6006
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
imp 6004 6011
imp 6012 89
imp 6013 251
imp 4906 6014
all 6015
all 6016
imp 6017 89
imp 5988 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
all 6024
imp 585 251
imp 5013 6026
all 6027
all 6028
imp 6029 89
imp 5032 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
= 780 749
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
imp 746 6043
imp 6044 89
imp 6045 251
imp 740 6046
all 6047
all 6048
imp 6049 89
imp 736 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
all 6058
all 6059
spec 772 5 1377
spec 6060 1 6061
spec 770 356 6062
spec 6038 2862 6063
* 569 747
s 6065
+ 6066 1
= 6067 5019
imp 6068 89
all 6069
imp 6070 89
+ 5024 6065
= 17 6072
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
imp 6071 6077
imp 6078 89
imp 6079 89
imp 5016 6080
imp 6081 89
imp 6082 89
imp 232 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
s 1587
= 169 6092
imp 6093 89
all 6094
imp 6095 89
imp 6096 1706
all 6097
all 6098
* 576 780
s 6100
+ 6101 1
s 2787
* 6103 5
s 6104
= 6102 6105
imp 6106 89
all 6107
imp 6108 89
* 1 6105
+ 6110 6100
= 17 6111
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
imp 6109 6116
imp 6117 89
imp 6118 89
imp 6099 6119
imp 6120 89
imp 6121 89
imp 232 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
= 112 225
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
imp 223 6135
imp 6136 89
= 252 1595
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
imp 1594 6142
imp 6143 89
imp 5202 6144
imp 5013 6145
all 6146
all 6147
= 112 6072
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
imp 6071 6153
imp 6154 89
imp 6155 89
imp 6148 6156
imp 6157 89
imp 6158 89
imp 6137 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
spec 6128 5 1377
spec 6162 1 1377
= 217 5675
imp 6167 89
all 6168
imp 6169 89
+ 5680 51
= 127 6171
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
imp 6170 6176
imp 6177 89
= 289 846
imp 6179 89
all 6180
imp 6181 89
= 289 1400
imp 6183 89
all 6184
imp 6185 89
* 51 127
s 6187
= 7 6188
imp 6189 89
all 6190
imp 6191 89
* 1 6188
+ 6193 5
= 252 6194
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
imp 6192 6199
imp 6200 89
imp 6201 5671
imp 6186 6202
spec 6016 0 1377
spec 6203 51 6204
spec 293 252 1377
mp 6182 6205 6206
mp 6178 6207 1377
mp 232 1377 6208
= 5 576
imp 6210 89
* 256 252
s 6212
= 1067 6213
imp 6214 89
all 6215
imp 6216 89
* 1 6213
+ 6218 1065
= 569 6219
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
imp 6217 6224
imp 6225 89
+ 256 1
= 6227 2787
imp 6228 89
all 6229
imp 6230 89
+ 5322 1
= 6232 3508
imp 6233 89
all 6234
imp 6235 89
* 5322 569
s 6237
= 7 6238
imp 6239 89
all 6240
imp 6241 89
* 1 6238
+ 6243 5
= 576 6244
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
imp 6242 6249
imp 6250 89
* 5322 127
s 6252
= 7 6253
imp 6254 89
all 6255
imp 6256 89
* 1 6253
+ 6258 5
= 252 6259
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
imp 6257 6264
imp 6265 89
imp 6251 6266
imp 6236 6267
* 1 747
imp 756 6013
imp 6096 6270
all 6271
spec 6272 6 1377
spec 6268 6269 6273
= 6232 6
imp 6275 89
all 6276
imp 6277 89
imp 5376 6278
spec 175 6 1377
spec 6279 576 6280
mp 1145 6281 1377
mp 6231 6274 6282
= 722 780
imp 6284 89
all 6285
imp 6286 89
* 356 569
s 6288
= 7 6289
imp 6290 89
all 6291
imp 6292 89
* 1 6289
+ 6294 5
= 576 6295
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 6293 6300
imp 6301 89
= 1590 6238
imp 6303 89
all 6304
imp 6305 89
+ 6243 1588
= 576 6307
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
imp 6306 6312
imp 6313 89
imp 6302 6314
imp 6287 6315
* 256 576
s 6317
= 1693 6318
imp 6319 89
all 6320
imp 6321 89
* 1 6318
+ 6323 1691
= 747 6324
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
imp 6322 6329
imp 6330 89
imp 756 6331
imp 2981 6332
all 6333
spec 6334 5 1377
spec 6316 1 6335
mp 1145 6336 1377
all 6272
s 1690
= 169 6339
imp 6340 89
all 6341
imp 6342 89
imp 6343 790
all 6344
all 6345
= 722 3508
imp 6347 89
all 6348
imp 6349 89
imp 681 6302
imp 6350 6351
imp 6346 6352
s 1763
= 169 6354
imp 6355 89
all 6356
imp 6357 89
* 168 780
s 6359
= 7 6360
imp 6361 89
all 6362
imp 6363 89
* 1 6360
+ 6365 5
= 1587 6366
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
imp 6364 6371
imp 6372 89
imp 6373 756
imp 6358 6374
all 6375
all 6376
imp 6013 756
imp 6096 6378
imp 6377 6379
all 6380
* 168 1587
s 6382
= 7 6383
imp 6384 89
all 6385
imp 6386 89
* 1 6383
+ 6388 5
= 1690 6389
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
imp 6387 6394
imp 6395 89
imp 6396 789
imp 568 6397
all 6398
all 6399
imp 585 789
imp 797 6401
imp 6400 6402
all 6403
all 6404
* 168 1690
s 6406
= 7 6407
imp 6408 89
all 6409
imp 6410 89
* 1 6407
+ 6412 5
= 1763 6413
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
imp 6411 6418
imp 6419 89
= 1587 578
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
imp 575 6425
imp 6426 89
imp 6420 6427
imp 568 6428
all 6429
all 6430
= 747 700
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
imp 698 6436
imp 6437 89
imp 6438 6373
imp 797 6439
imp 6431 6440
all 6441
all 6442
all 6443
* 168 1763
s 6445
= 7 6446
imp 6447 89
all 6448
imp 6449 89
* 1 6446
+ 6451 5
= 3180 6452
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
imp 6450 6457
imp 6458 89
imp 6459 585
imp 568 6460
all 6461
all 6462
imp 804 6396
imp 797 6464
imp 6463 6465
all 6466
all 6467
all 6468
all 6469
= 3253 782
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
imp 779 6475
imp 6476 89
imp 6477 585
imp 568 6478
all 6479
all 6480
= 1763 578
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
imp 575 6486
imp 6487 89
imp 804 6488
imp 797 6489
imp 6481 6490
all 6491
all 6492
all 6493
all 6494
all 6495
spec 813 252 1377
spec 6496 127 6497
spec 6470 112 6498
spec 6444 17 6499
spec 6405 1400 6500
spec 6381 5 6501
spec 6353 1 6502
mp 6338 6503 1377
mp 4906 6504 1377
mp 251 6505 1377
mp 6013 6337 6506
mp 6226 6283 6507
intro 6508
= 25 747
imp 6510 89
all 6511
imp 6512 89
imp 4883 89
imp 6514 5376
imp 121 6515
spec 210 5 1377
spec 6516 576 6517
= 722 6
imp 6519 89
all 6520
imp 6521 89
imp 6522 121
spec 325 5 1377
spec 6523 576 6524
mp 4906 6525 1377
mp 6513 6518 6526
mp 6211 6527 1377
mp 1145 6509 6528
mp 1079 1377 6529
intro 6530
* 17 1587
s 6532
+ 6533 1
s 6
* 6535 127
s 6536
= 6534 6537
imp 6538 89
all 6539
imp 6540 89
* 1 6537
+ 6542 6532
= 252 6543
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
imp 6541 6548
imp 6549 89
subst 2824 5 576 1377 2826
s 3508
* 6552 127
s 6553
= 1590 6554
imp 6555 89
all 6556
imp 6557 89
* 1 6554
+ 6559 1588
= 252 6560
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
imp 6558 6565
imp 6566 89
* 2787 112
s 6568
= 7 6569
imp 6570 89
all 6571
imp 6572 89
* 1 6569
+ 6574 5
= 127 6575
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 6573 6580
imp 6581 89
= 1401 6569
imp 6583 89
all 6584
imp 6585 89
+ 6574 576
= 127 6587
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
imp 6586 6592
imp 6593 89
+ 2787 1
* 3508 127
s 6596
= 6595 6597
imp 6598 89
all 6599
imp 6600 89
* 1 6597
+ 6602 747
= 252 6603
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
imp 6601 6608
imp 6609 89
= 7 6597
imp 6611 89
all 6612
imp 6613 89
+ 6602 5
= 252 6615
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
imp 6614 6620
imp 6621 89
= 576 1
imp 6622 6623
imp 6610 6624
* 6092 252
s 6626
= 169 6627
imp 6628 89
all 6629
imp 6630 89
* 1 6627
+ 6632 17
= 569 6633
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
imp 6631 6638
imp 6639 89
= 7 6627
imp 6641 89
all 6642
imp 6643 89
+ 6632 5
= 569 6645
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
imp 6644 6650
imp 6651 89
imp 6652 104
imp 6640 6653
all 6654
= 169 6289
imp 6656 89
all 6657
imp 6658 89
+ 6294 17
= 576 6660
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
imp 6659 6665
imp 6666 89
imp 6302 104
imp 6667 6668
all 6669
all 6670
= 747 519
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
imp 517 6676
imp 6677 89
= 747 674
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
imp 673 6683
imp 6684 89
imp 6685 104
imp 6678 6686
all 6687
all 6688
all 6689
spec 687 112 1377
spec 6690 17 6691
spec 6671 576 6692
spec 6655 569 6693
spec 6625 1 6694
* 2787 252
s 6696
= 1401 6697
imp 6698 89
all 6699
imp 6700 89
* 1 6697
+ 6702 576
= 569 6703
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
imp 6701 6708
imp 6709 89
= 6595 2787
imp 6711 89
all 6712
imp 6713 89
+ 3508 1
= 6715 3508
imp 6716 89
all 6717
imp 6718 89
* 3508 569
s 6720
= 7 6721
imp 6722 89
all 6723
imp 6724 89
* 1 6721
+ 6726 5
= 576 6727
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
imp 6725 6732
imp 6733 89
imp 6734 6622
imp 6719 6735
spec 6272 576 1377
spec 6736 569 6737
spec 92 1400 1377
mp 6714 6738 6739
mp 6710 6740 1377
mp 6594 6695 6741
= 169 482
imp 6743 89
all 6744
imp 6745 89
* 1 482
+ 6747 17
= 252 6748
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
imp 6746 6753
imp 6754 89
subst 6755 5 576 1377 1377
mp 6582 6742 6756
subst 6567 569 1 6757 1377
subst 6550 576 5 6551 6758
mp 1079 1377 6759
intro 6760
mp 6211 6531 6761
intro 6762
dne 6763
intro 6764
intro 6765
gen 6766
gen 6767
mp 4909 1377 6768
mp 5988 6769 1377
intro 6770
mp 5991 6209 6771
intro 6772
mp 5994 6166 6773
intro 6774
mp 6164 6165 6775
intro 6776
intro 6777
mp 6017 1377 1377
intro 6779
intro 6780
mp 6019 1377 6781
intro 6782
dne 6783
mp 6017 6778 6784
intro 6785
mp 5988 1377 1377
intro 6787
intro 6788
mp 6019 1377 6789
intro 6790
dne 6791
mp 5988 6786 6792
intro 6793
mp 6020 6794 1377
mp 6130 1377 6795
intro 6796
gen 6797
mp 6022 1377 6798
intro 6799
dne 6800
mp 6091 1377 6801
intro 6802
gen 6803
mp 6025 6064 6804
intro 6805
dne 6806
intro 6807
mp 736 1377 1377
intro 6809
intro 6810
mp 835 1377 6811
intro 6812
dne 6813
mp 736 6808 6814
intro 6815
mp 833 1377 1377
intro 6817
intro 6818
mp 835 1377 6819
intro 6820
dne 6821
mp 833 6816 6822
intro 6823
mp 836 1377 1377
intro 6825
intro 6826
mp 838 1377 6827
intro 6828
dne 6829
mp 836 6824 6830
intro 6831
mp 838 1377 5621
intro 6833
dne 6834
mp 232 6832 6835
intro 6836
mp 839 6837 1377
mp 6000 1377 6838
intro 6839
gen 6840
mp 841 1377 6841
intro 6842
dne 6843
mp 5973 1377 6844
intro 6845
gen 6846
mp 844 1377 6847
intro 6848
dne 6849
intro 6850
gen 6851
gen 6852
gen 6853
mp 888 5946 6854
intro 6855
* 356 576
s 6857
= 7 6858
imp 6859 89
all 6860
imp 6861 89
* 1 6858
+ 6863 5
= 747 6864
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
imp 6862 6869
imp 6870 89
imp 6871 89
all 6872
imp 789 89
all 6874
imp 6875 89
= 1587 244
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
imp 242 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
all 6886
spec 393 569 1377
spec 6887 252 6888
spec 6876 5 6889
= 169 6858
imp 6891 89
all 6892
imp 6893 89
+ 6863 17
= 747 6895
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
imp 6894 6900
imp 6901 89
* 618 747
s 6903
= 7 6904
imp 6905 89
all 6906
imp 6907 89
* 1 6904
+ 6909 5
= 780 6910
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
imp 6908 6915
imp 6916 89
* 618 569
s 6918
= 169 6919
imp 6920 89
all 6921
imp 6922 89
* 1 6919
+ 6924 17
= 576 6925
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 6923 6930
imp 6931 89
= 7 6919
imp 6933 89
all 6934
imp 6935 89
+ 6924 5
= 576 6937
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
imp 6936 6942
imp 6943 89
imp 6944 104
imp 6932 6945
* 620 576
s 6947
= 169 6948
imp 6949 89
all 6950
imp 6951 89
* 1 6948
+ 6953 17
= 747 6954
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 6952 6959
imp 6960 89
= 7 6948
imp 6962 89
all 6963
imp 6964 89
+ 6953 5
= 747 6966
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
imp 6965 6971
imp 6972 89
imp 6973 104
imp 6961 6974
all 6975
* 356 747
s 6977
= 169 6978
imp 6979 89
all 6980
imp 6981 89
* 1 6978
+ 6983 17
= 780 6984
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
imp 6982 6989
imp 6990 89
= 7 6978
imp 6992 89
all 6993
imp 6994 89
+ 6983 5
= 780 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 6995 7001
imp 7002 89
imp 7003 104
imp 6991 7004
all 7005
all 7006
= 1587 519
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
imp 517 7012
imp 7013 89
= 1587 674
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
imp 673 7019
imp 7020 89
imp 7021 104
imp 7014 7022
all 7023
all 7024
all 7025
spec 687 252 1377
spec 7026 127 7027
spec 7007 17 7028
spec 6976 1 7029
spec 6946 5 7030
= 722 127
imp 7032 89
all 7033
imp 7034 89
= 619 252
imp 7036 89
all 7037
imp 7038 89
imp 6917 6944
imp 7039 7040
imp 740 6374
all 7042
spec 7043 17 1377
spec 7041 1 7044
mp 7035 7045 1377
mp 6871 7046 1377
mp 5321 7031 7047
mp 5509 7048 1377
subst 6917 1 5 7049 1377
mp 6902 1377 7050
intro 7051
gen 7052
mp 6873 6890 7053
intro 7054
dne 7055
intro 7056
intro 7057
intro 7058
gen 7059
gen 7060
gen 7061
gen 7062
gen 7063
gen 7064
gen 7065
mp 814 6856 7066
intro 7067
imp 421 341
imp 302 7069
all 7070
= 1928 5
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
imp 7071 7076
imp 7077 89
imp 7078 89
imp 302 7079
imp 7080 89
imp 7081 89
all 7082
+ 569 112
+ 7084 1
= 7085 5
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
imp 344 7090
imp 7091 89
imp 7092 89
imp 302 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
spec 354 113 1377
spec 7098 5 7099
imp 789 251
imp 976 7101
all 7102
all 7103
imp 7104 89
imp 1046 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
imp 756 707
imp 740 7114
all 7115
all 7116
imp 7117 89
all 7118
= 8 252
imp 7120 89
all 7121
imp 7122 89
imp 7123 341
imp 302 7124
all 7125
= 1936 5
imp 7127 89
all 7128
imp 7129 89
imp 789 707
imp 976 7131
all 7132
all 7133
imp 7134 89
all 7135
imp 7136 89
imp 7130 7137
imp 7126 7138
imp 302 7139
= 3496 5
imp 7141 89
all 7142
imp 7143 89
imp 6373 707
imp 568 7145
all 7146
all 7147
imp 7148 89
all 7149
imp 7150 89
imp 7144 7151
imp 344 7152
imp 302 7153
all 7154
= 1690 578
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
imp 575 7160
imp 7161 89
imp 7162 707
imp 568 7163
all 7164
all 7165
imp 7166 89
all 7167
imp 7168 89
imp 5372 7169
imp 344 7170
imp 302 7171
all 7172
all 7173
spec 720 127 1377
spec 7174 112 7175
spec 7155 17 7176
spec 7140 1 7177
mp 302 7178 1377
mp 7071 7179 1377
= 1922 1927
imp 7181 89
all 7182
imp 7183 89
= 1936 7084
imp 7185 89
all 7186
imp 7187 89
imp 7089 7130
imp 7188 7189
= 3496 17
imp 7191 89
all 7192
imp 7193 89
imp 108 7144
imp 7194 7195
all 7196
spec 125 127 1377
spec 7197 1915 7198
spec 7190 1 7199
= 1915 1915
spec 7182 5 1377
refl 1915
law 7203
mp 7201 7202 7204
intro 7205
mp 7184 7200 7206
mp 7075 7207 1377
mp 1992 7180 7208
= 1380 1150
imp 7210 89
all 7211
imp 7212 89
+ 1155 252
= 17 7214
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 7213 7219
imp 7220 89
imp 6373 251
imp 1145 7222
all 7223
all 7224
imp 7225 89
imp 7221 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
* 620 112
s 7235
= 619 7236
imp 7237 89
all 7238
imp 7239 89
* 1 7236
+ 7241 127
= 5 7242
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
imp 7240 7247
imp 7248 89
= 127 6006
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
imp 6004 7254
imp 7255 89
= 112 6006
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
imp 6004 7261
imp 7262 89
imp 7256 7263
imp 976 7264
all 7265
all 7266
imp 7267 89
imp 7249 7268
imp 7269 89
imp 7270 89
all 7271
imp 7123 473
imp 302 7273
all 7274
= 8 569
imp 7276 89
all 7277
imp 7278 89
imp 7279 554
imp 302 7280
all 7281
* 846 127
s 7283
= 169 7284
imp 7285 89
all 7286
imp 7287 89
* 1 7284
+ 7289 17
= 5 7290
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
imp 7288 7295
imp 7296 89
= 252 578
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
imp 575 7302
imp 7303 89
imp 7304 592
imp 1145 7305
all 7306
all 7307
imp 7308 89
imp 7297 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 337 7314
imp 7282 7315
imp 550 7316
imp 337 425
imp 302 7318
all 7319
= 5 5502
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
imp 5501 7325
imp 7326 89
= 569 749
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
imp 746 7332
imp 7333 89
= 112 749
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 746 7339
imp 7340 89
imp 7334 7341
imp 568 7342
all 7343
all 7344
imp 7345 89
imp 7327 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 421 7351
imp 7320 7352
imp 417 7353
all 7354
spec 608 1 1377
spec 607 5 7356
spec 7355 112 7357
spec 7317 17 7358
mp 298 7359 1377
mp 7275 7360 1377
= 7085 17
imp 7362 89
all 7363
imp 7364 89
= 113 7084
imp 7366 89
all 7367
imp 7368 89
+ 576 127
= 128 7370
imp 7371 89
all 7372
imp 7373 89
+ 7370 1
= 7375 5
imp 7376 89
all 7377
imp 7378 89
imp 7379 692
imp 7374 7380
spec 5803 1927 5804
spec 7381 5 7382
+ 17 252
= 7384 1927
spec 7367 252 1377
spec 2916 252 2917
mp 7385 7386 7387
intro 7388
mp 7369 7383 7389
mp 7365 7390 1377
mp 117 7361 7391
imp 6396 251
imp 2947 7393
all 7394
all 7395
imp 7396 89
imp 2965 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
spec 7403 1 1377
imp 789 7263
imp 976 7407
all 7408
all 7409
imp 7410 89
imp 7249 7411
imp 7412 89
spec 7229 17 1377
mp 7249 1377 1377
= 252 6295
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 6293 7420
imp 7421 89
= 127 6295
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
imp 6293 7427
imp 7428 89
imp 7422 7429
imp 5367 7430
= 252 749
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
imp 746 7436
imp 7437 89
imp 7334 7438
imp 2947 7439
all 7440
spec 7441 5 1377
spec 7431 1 7442
mp 976 7443 1377
* 356 780
s 7445
= 7 7446
imp 7447 89
all 7448
imp 7449 89
* 1 7446
+ 7451 5
= 1587 7452
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
imp 7450 7457
imp 7458 89
imp 7459 7422
imp 5367 7460
imp 6396 7334
imp 2947 7462
all 7463
spec 7464 5 1377
spec 7461 1 7465
mp 976 7466 1377
mp 789 7467 1377
mp 7256 7444 7468
intro 7469
intro 7470
gen 7471
gen 7472
mp 7410 7415 7473
intro 7474
mp 7413 7414 7475
intro 7476
mp 7231 7406 7477
intro 7478
intro 7479
mp 7267 1377 1377
intro 7481
intro 7482
mp 7269 1377 7483
intro 7484
dne 7485
mp 7267 7480 7486
intro 7487
intro 7415
intro 7489
mp 7269 1377 7490
intro 7491
dne 7492
mp 7249 7488 7493
intro 7494
mp 7270 7495 1377
mp 7405 1377 7496
intro 7497
gen 7498
mp 7272 7392 7499
intro 7500
dne 7501
mp 7234 1377 7502
intro 7503
gen 7504
mp 7119 7209 7505
intro 7506
dne 7507
intro 7508
mp 7075 1377 1377
intro 7510
intro 7511
mp 7077 1377 7512
intro 7513
dne 7514
mp 7075 7509 7515
intro 7516
mp 7071 1377 1377
intro 7518
intro 7519
mp 7077 1377 7520
intro 7521
dne 7522
mp 7071 7517 7523
intro 7524
mp 7078 1377 1377
intro 7526
intro 7527
mp 7080 1377 7528
intro 7529
dne 7530
mp 7078 7525 7531
intro 7532
mp 302 1377 1377
intro 7534
intro 7535
mp 7080 1377 7536
intro 7537
dne 7538
mp 302 7533 7539
intro 7540
mp 7081 7541 1377
mp 7113 1377 7542
intro 7543
gen 7544
mp 7083 7100 7545
intro 7546
dne 7547
gen 7548
gen 7549
gen 7550
gen 7551
mp 773 7068 7552
intro 7553
= 169 127
imp 7555 89
all 7556
imp 7557 89
imp 756 7263
imp 7558 7559
all 7560
all 7561
imp 7562 89
all 7563
imp 7564 89
imp 337 7565
all 7566
= 25 17
imp 7568 89
all 7569
imp 7570 89
spec 7566 5 1377
spec 92 5 1377
mp 7571 7572 7573
intro 7574
= 169 618
imp 7576 89
all 7577
imp 7578 89
imp 7579 7559
all 7580
all 7581
imp 7582 89
all 7583
imp 7584 89
imp 480 7585
imp 7566 7586
all 7587
= 2 17
imp 7589 89
all 7590
imp 7591 89
imp 236 708
all 7593
all 7594
imp 7595 89
all 7596
imp 7597 89
imp 7592 7598
ind 7566
= 0 244
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 242 7605
imp 7606 89
imp 6013 7607
imp 236 7608
all 7609
all 7610
spec 7596 0 1377
= 169 17
imp 7613 89
all 7614
imp 7615 89
spec 181 5 1377
= 722 0
imp 7618 89
all 7619
imp 7620 89
imp 97 5376
imp 7621 7622
spec 5389 0 5390
spec 7623 5 7624
mp 236 7625 1377
spec 97 5 1377
mp 7592 7626 7627
mp 7616 7617 7628
intro 7629
dne 7630
intro 7631
intro 7632
gen 7633
gen 7634
mp 7611 7612 7635
intro 7636
intro 7637
mp 7599 7600 7638
mp 337 1377 1377
= 169 620
imp 7641 89
all 7642
imp 7643 89
imp 789 592
imp 7644 7645
all 7646
all 7647
imp 7648 89
all 7649
imp 7650 89
imp 6302 89
all 7652
imp 756 89
all 7654
imp 7655 89
= 780 244
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
imp 242 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
all 7666
spec 393 252 1377
spec 7667 127 7668
spec 7656 5 7669
imp 6373 7341
imp 850 7671
all 7672
all 7673
imp 7674 89
all 7675
imp 7676 89
* 618 252
s 7678
= 169 7679
imp 7680 89
all 7681
imp 7682 89
* 1 7679
+ 7684 17
= 5 7685
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
imp 7683 7690
imp 7691 89
imp 7438 7341
imp 740 7693
all 7694
all 7695
imp 7696 89
imp 7692 7697
imp 7698 89
imp 7699 89
all 7700
= 59 569
imp 7702 89
all 7703
imp 7704 89
imp 7123 7705
imp 302 7706
all 7707
* 620 569
s 7709
= 169 7710
imp 7711 89
all 7712
imp 7713 89
* 1 7710
+ 7715 17
= 5 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 7714 7721
imp 7722 89
= 569 782
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
imp 779 7728
imp 7729 89
= 112 782
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
imp 779 7735
imp 7736 89
imp 7730 7737
imp 976 7738
all 7739
all 7740
imp 7741 89
imp 7723 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
imp 7123 7747
imp 7708 7748
imp 1206 7749
= 59 576
imp 7751 89
all 7752
imp 7753 89
imp 337 7754
imp 302 7755
all 7756
= 5 6895
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
imp 6894 7762
imp 7763 89
= 576 6366
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
imp 6364 7769
imp 7770 89
= 112 6366
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
imp 6364 7776
imp 7777 89
imp 7771 7778
imp 568 7779
all 7780
all 7781
imp 7782 89
imp 7764 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 7279 7788
imp 7757 7789
imp 1576 7790
all 7791
= 747 578
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
imp 575 7797
imp 7798 89
imp 7799 592
imp 568 7800
all 7801
all 7802
imp 7803 89
imp 564 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
imp 337 7809
imp 557 7810
imp 550 7811
all 7812
all 7813
spec 608 5 1377
spec 7814 112 7815
spec 7792 17 7816
spec 7750 1 7817
mp 417 7818 1377
= 8 576
imp 7820 89
all 7821
imp 7822 89
imp 7823 7705
imp 302 7824
spec 7825 1 1377
mp 302 7826 1377
= 128 569
imp 7828 89
all 7829
imp 7830 89
= 25 252
imp 7832 89
all 7833
imp 7834 89
imp 1992 108
imp 7835 7836
spec 125 1 1377
spec 124 112 7838
spec 7837 252 7839
mp 421 7840 1377
mp 7831 7841 1377
mp 7279 7827 7842
intro 7843
intro 7844
gen 7845
mp 428 7819 7846
= 3496 127
imp 7848 89
all 7849
imp 7850 89
imp 5372 108
imp 6513 7852
spec 124 569 7838
spec 7853 112 7854
* 618 576
s 7856
= 7 7857
imp 7858 89
all 7859
imp 7860 89
* 1 7857
+ 7862 5
= 747 7863
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
imp 7861 7868
imp 7869 89
= 8 747
imp 7871 89
all 7872
imp 7873 89
imp 7870 7874
= 8 780
imp 7876 89
all 7877
imp 7878 89
imp 789 7879
all 7880
= 8 1587
imp 7882 89
all 7883
imp 7884 89
imp 6883 7885
all 7886
all 7887
spec 613 569 1377
spec 7888 252 7889
spec 7881 17 7890
spec 7875 1 7891
mp 6302 7892 1377
mp 7823 7855 7893
mp 7851 7894 1377
mp 421 7847 7895
imp 6396 7737
imp 2656 7897
all 7898
all 7899
imp 7900 89
all 7901
imp 7902 89
spec 7901 1 1377
= 5 252
imp 7905 89
= 722 576
imp 7907 89
all 7908
imp 7909 89
= 569 6996
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
imp 6995 7915
imp 7916 89
= 127 6996
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
imp 6995 7922
imp 7923 89
imp 7917 7924
imp 7910 7925
= 252 6366
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
imp 6364 7931
imp 7932 89
imp 7771 7933
imp 1145 7934
all 7935
spec 7936 5 1377
spec 7926 1 7937
mp 740 7938 1377
* 356 1587
s 7940
= 7 7941
imp 7942 89
all 7943
imp 7944 89
* 1 7941
+ 7946 5
= 1690 7947
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
imp 7945 7952
imp 7953 89
imp 7954 7917
imp 7910 7955
imp 6420 7771
imp 1145 7957
all 7958
spec 7959 5 1377
spec 7956 1 7960
mp 740 7961 1377
mp 6373 7962 1377
mp 7438 7939 7963
intro 7964
= 25 569
imp 7966 89
all 7967
imp 7968 89
spec 6516 252 6517
spec 6523 252 6524
mp 850 7971 1377
mp 7969 7970 7972
mp 7906 7973 1377
mp 740 7965 7974
mp 7341 1377 7975
intro 7976
* 6 747
s 7978
= 169 7979
imp 7980 89
all 7981
imp 7982 89
* 1 7979
+ 7984 17
= 127 7985
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
imp 7983 7990
imp 7991 89
subst 2824 5 252 1377 2826
* 846 780
s 7994
= 7 7995
imp 7996 89
all 7997
imp 7998 89
* 1 7995
+ 8000 5
= 1587 8001
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
imp 7999 8006
imp 8007 89
* 1400 747
s 8009
= 7 8010
imp 8011 89
all 8012
imp 8013 89
* 1 8010
+ 8015 5
= 127 8016
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 8014 8021
imp 8022 89
= 619 7995
imp 8024 89
all 8025
imp 8026 89
+ 8000 127
= 1587 8028
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
imp 8027 8033
imp 8034 89
* 1400 1587
s 8036
= 1380 8037
imp 8038 89
all 8039
imp 8040 89
* 1 8037
+ 8042 252
= 1690 8043
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
imp 8041 8048
imp 8049 89
= 7 8037
imp 8051 89
all 8052
imp 8053 89
+ 8042 5
= 1690 8055
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
imp 8054 8060
imp 8061 89
imp 8062 5055
imp 8050 8063
* 2787 1690
s 8065
= 169 8066
imp 8067 89
all 8068
imp 8069 89
* 1 8066
+ 8071 17
= 1763 8072
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
imp 8070 8077
imp 8078 89
= 7 8066
imp 8080 89
all 8081
imp 8082 89
+ 8071 5
= 1763 8084
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 8083 8089
imp 8090 89
imp 8091 104
imp 8079 8092
all 8093
* 356 1763
s 8095
= 169 8096
imp 8097 89
all 8098
imp 8099 89
* 1 8096
+ 8101 17
= 3180 8102
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
imp 8100 8107
imp 8108 89
= 7 8096
imp 8110 89
all 8111
imp 8112 89
+ 8101 5
= 3180 8114
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
imp 8113 8119
imp 8120 89
imp 8121 104
imp 8109 8122
all 8123
all 8124
= 3253 519
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
imp 517 8130
imp 8131 89
= 3253 674
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
imp 673 8137
imp 8138 89
imp 8139 104
imp 8132 8140
all 8141
all 8142
all 8143
spec 687 780 1377
spec 8144 747 8145
spec 8125 252 8146
spec 8094 112 8147
spec 8064 1 8148
mp 8035 8149 1377
mp 8008 8150 1377
subst 8023 112 1 8151 1377
intro 8152
* 6 1587
s 8154
= 169 8155
imp 8156 89
all 8157
imp 8158 89
* 1 8155
+ 8160 17
= 1690 8161
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
imp 8159 8166
imp 8167 89
= 1 569
refl 252
law 8170
subst 8169 252 5 7993 8171
subst 8168 5 252 8172 1377
mp 8008 8153 8173
subst 7992 252 5 7993 8174
mp 7341 1377 8175
intro 8176
mp 7906 7977 8177
intro 8178
dne 8179
intro 8180
intro 8181
gen 8182
gen 8183
mp 7674 7904 8184
intro 8185
intro 8186
mp 7696 1377 1377
intro 8188
intro 8189
mp 7698 1377 8190
intro 8191
dne 8192
mp 7696 8187 8193
intro 8194
mp 7692 1377 1377
intro 8196
intro 8197
mp 7698 1377 8198
intro 8199
dne 8200
mp 7692 8195 8201
intro 8202
mp 7699 8203 1377
mp 7903 1377 8204
intro 8205
gen 8206
mp 7701 7896 8207
intro 8208
dne 8209
mp 7677 1377 8210
intro 8211
gen 8212
mp 7653 7670 8213
intro 8214
dne 8215
mp 7651 1377 8216
intro 8217
gen 8218
mp 7564 7640 8219
intro 8220
dne 8221
intro 8222
= 25 168
imp 8224 89
all 8225
imp 8226 89
imp 186 108
imp 8227 8228
spec 124 193 7838
spec 8229 17 8230
spec 102 1 1377
mp 102 8231 8232
mp 480 8233 1377
mp 337 8223 8234
intro 8235
intro 8236
gen 8237
mp 7588 7639 8238
mp 7567 7575 8239
intro 8240
intro 8241
intro 8242
gen 8243
gen 8244
gen 8245
gen 8246
mp 721 7554 8247
intro 8248
+ 527 5
= 8250 252
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
imp 673 8255
imp 8256 89
+ 527 17
= 8258 252
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
imp 517 8263
imp 8264 89
= 722 7679
imp 8266 89
all 8267
imp 8268 89
* 7679 1
+ 8270 112
= 8271 569
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
imp 8269 8276
imp 8277 89
= 7 7679
imp 8279 89
all 8280
imp 8281 89
+ 8270 5
= 8283 569
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
imp 8282 8288
imp 8289 89
imp 8290 4883
imp 8278 8291
* 7710 1
+ 8293 17
= 8294 576
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
imp 7714 8299
imp 8300 89
= 7 7710
imp 8302 89
all 8303
imp 8304 89
+ 8293 5
= 8306 576
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
imp 8305 8311
imp 8312 89
imp 8313 104
imp 8301 8314
all 8315
= 644 747
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
imp 643 8321
imp 8322 89
= 362 747
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
imp 360 8328
imp 8329 89
imp 8330 104
imp 8323 8331
all 8332
all 8333
spec 663 127 1377
spec 8334 237 8335
spec 8316 5 8336
spec 8292 1 8337
+ 7684 5
= 569 8339
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
imp 8282 8344
imp 8345 89
imp 8346 8290
* 571 1
+ 8348 5
= 8349 576
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
imp 575 8354
imp 8355 89
imp 585 8356
all 8357
= 747 244
imp 8359 89
all 8360
imp 8361 89
imp 8362 89
imp 242 8363
imp 8364 89
= 376 747
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
imp 242 8370
imp 8371 89
imp 8365 8372
all 8373
all 8374
spec 668 127 1377
spec 8375 112 8376
spec 8358 17 8377
spec 8347 5 8378
mp 526 8379 1377
mp 8265 8338 8380
spec 8347 1 8378
mp 681 8382 1377
mp 8257 8381 8383
intro 8384
intro 8385
gen 8386
gen 8387
gen 8388
gen 8389
gen 8390
mp 688 8249 8391
intro 8392
mp 242 1377 1377
intro 8394
intro 8395
mp 250 1377 8396
intro 8397
dne 8398
mp 242 1377 8399
mp 248 1377 1377
intro 8401
intro 8402
mp 250 1377 8403
intro 8404
dne 8405
spec 8260 1 1377
* 485 5
+ 8408 17
= 8409 1
= 1 252
refl 127
law 8412
subst 8411 127 244 1377 8413
= 8409 42
= 527 518
spec 66 238 1377
spec 8416 1 8417
refl 376
law 8419
subst 8415 375 243 8418 8420
subst 8410 244 127 8414 8421
mp 377 8407 8422
intro 8423
mp 8262 1377 8424
intro 8425
gen 8426
mp 247 8406 8427
intro 8428
dne 8429
mp 380 8400 8430
intro 8431
intro 8432
gen 8433
gen 8434
gen 8435
gen 8436
mp 669 8393 8437
intro 8438
imp 630 89
all 8440
+ 625 17
= 626 8442
+ 1 127
= 8444 2915
= 127 112
imp 8445 8446
= 2873 13
= 252 5
imp 8448 8449
all 8450
spec 46 112 1377
spec 8451 17 8452
spec 8447 625 8453
+ 5179 127
= 8455 1
= 569 1
* 620 1
+ 8458 112
+ 5179 112
= 8459 8460
imp 337 4883
imp 121 8462
spec 214 5 1377
spec 8463 1 8464
= 722 620
imp 8466 89
all 8467
imp 8468 89
= 619 846
imp 8470 89
all 8471
imp 8472 89
+ 996 112
= 8474 569
+ 8458 127
= 8476 569
imp 8477 204
imp 8475 8478
imp 8473 8479
= 1380 1400
imp 8481 89
all 8482
imp 8483 89
+ 1149 127
= 8485 576
* 846 1
+ 8487 252
= 8488 576
imp 8489 204
imp 8486 8490
imp 8484 8491
all 8492
= 1389 2787
imp 8494 89
all 8495
imp 8496 89
+ 2951 252
= 8498 747
* 1400 1
+ 8500 17
= 8501 747
imp 8502 204
imp 8499 8503
imp 8497 8504
all 8505
all 8506
= 619 3508
imp 8508 89
all 8509
imp 8510 89
+ 2985 112
= 8512 780
* 2787 1
+ 8514 17
= 8515 780
imp 8516 204
imp 8513 8517
imp 8511 8518
all 8519
all 8520
all 8521
= 626 1587
= 629 1587
imp 8524 204
imp 8523 8525
imp 624 8526
all 8527
all 8528
all 8529
all 8530
spec 638 252 1377
spec 8531 127 8532
spec 8522 17 8533
spec 8507 112 8534
spec 8493 1 8535
spec 8480 5 8536
mp 8469 8537 1377
mp 630 8538 1377
mp 627 8539 1377
mp 108 8465 8540
= 1380 846
imp 8542 89
all 8543
imp 8544 89
= 8455 569
= 8459 569
imp 8547 337
imp 8546 8548
imp 8545 8549
= 1389 1400
imp 8551 89
all 8552
imp 8553 89
+ 1149 252
= 8555 576
+ 8487 127
= 8557 576
imp 8558 204
imp 8556 8559
imp 8554 8560
all 8561
= 1401 2787
imp 8563 89
all 8564
imp 8565 89
+ 2951 569
= 8567 747
imp 8568 8503
imp 8566 8569
all 8570
all 8571
spec 8522 112 8533
spec 8572 17 8573
spec 8562 5 8574
spec 8550 1 8575
mp 624 8576 1377
mp 627 8577 1377
mp 630 8578 1377
mp 204 8541 8579
subst 2824 5 1 8580 2826
subst 2593 1 5 8581 2613
refl 8442
law 8583
subst 8461 5 1 8582 8584
= 1 8474
refl 629
law 8587
subst 8586 629 252 1377 8588
subst 8457 629 8442 8585 8589
subst 8456 252 8442 8590 1377
mp 8443 8454 8591
mp 5054 1377 8592
intro 8593
gen 8594
mp 8441 1377 8595
intro 8596
dne 8597
mp 37 1377 8598
intro 8599
gen 8600
mp 647 1377 8601
intro 8602
dne 8603
intro 8604
mp 655 1377 1377
intro 8606
intro 8607
mp 657 1377 8608
intro 8609
dne 8610
mp 655 8605 8611
intro 8612
mp 360 1377 1377
intro 8614
intro 8615
mp 657 1377 8616
intro 8617
dne 8618
mp 360 8613 8619
intro 8620
mp 658 8621 1377
intro 8622
mp 648 1377 1377
intro 8624
intro 8625
mp 650 1377 8626
intro 8627
dne 8628
mp 648 8623 8629
intro 8630
mp 643 1377 1377
intro 8632
intro 8633
mp 650 1377 8634
intro 8635
dne 8636
mp 643 8631 8637
intro 8638
mp 651 8639 1377
intro 8640
intro 8641
gen 8642
gen 8643
gen 8644
gen 8645
mp 664 8439 8646
intro 8647
s 8455
+ 8649 1
= 8650 8455
imp 8651 89
all 8652
imp 8653 89
spec 181 626 1377
+ 8474 1
= 8656 8455
imp 8657 89
all 8658
imp 8659 89
= 8650 8474
imp 8661 89
all 8662
imp 8663 89
+ 5547 252
s 8665
+ 8666 1
* 846 17
+ 8668 127
= 8667 8669
imp 8670 89
all 8671
imp 8672 89
+ 8669 1
= 8674 5
imp 8675 89
all 8676
imp 8677 89
= 8667 5
imp 8679 89
all 8680
imp 8681 89
imp 8678 8682
imp 8673 8683
* 1400 127
+ 8685 569
s 8686
+ 8687 1
= 8688 17
imp 8689 89
all 8690
imp 8691 89
= 8688 5
imp 8693 89
all 8694
imp 8695 89
imp 108 8696
imp 8692 8697
all 8698
s 626
spec 125 8700 1377
spec 8699 629 8701
spec 8684 626 8702
+ 5179 620
+ 8704 1
= 8705 8474
imp 8706 89
all 8707
imp 8708 89
= 8650 8704
imp 8710 89
all 8711
imp 8712 89
+ 5547 846
= 8667 8714
imp 8715 89
all 8716
imp 8717 89
+ 8714 1
= 8719 5
imp 8720 89
all 8721
imp 8722 89
imp 8723 8682
imp 8718 8724
+ 625 618
spec 8699 8726 8701
spec 8725 629 8727
+ 5179 618
+ 8729 1
= 8730 8704
imp 8731 89
all 8732
imp 8733 89
= 8650 8729
imp 8735 89
all 8736
imp 8737 89
+ 5547 620
= 8667 8739
imp 8740 89
all 8741
imp 8742 89
+ 8739 1
= 8744 5
imp 8745 89
all 8746
imp 8747 89
imp 8748 8682
imp 8743 8749
+ 625 356
spec 8699 8751 8701
spec 8750 8726 8752
= 8700 8751
= 8649 1
imp 8755 8682
spec 110 8700 1377
spec 8756 8751 8757
= 1 8729
addS 625 112
law 8760
refl 8751
law 8762
subst 8759 8751 8700 8761 8763
mp 8754 8758 8764
mp 8738 8753 8765
+ 5179 1
= 8767 5179
imp 8768 89
all 8769
imp 8770 89
+ 5547 1
= 8772 5547
imp 8773 89
all 8774
imp 8775 89
+ 5547 5
= 8744 8777
imp 8778 89
all 8779
imp 8780 89
imp 1388 8781
imp 8776 8782
+ 8685 1
= 8784 8685
imp 8785 89
all 8786
imp 8787 89
+ 8685 17
+ 8789 1
+ 8685 5
= 8790 8791
imp 8792 89
all 8793
imp 8794 89
imp 108 8795
imp 8788 8796
all 8797
+ 6696 1
= 8799 112
imp 8800 89
all 8801
imp 8802 89
+ 6696 17
+ 8804 1
= 8805 135
imp 8806 89
all 8807
imp 8808 89
imp 108 8809
imp 8803 8810
all 8811
all 8812
spec 144 625 1377
spec 8813 625 8814
spec 8798 356 8815
spec 8783 618 8816
spec 92 625 1377
mp 8771 8817 8818
mp 624 8819 1377
mp 8734 8766 8820
mp 8713 8728 8821
+ 996 1
= 8823 8474
imp 8824 89
all 8825
imp 8826 89
= 8705 996
imp 8828 89
all 8829
imp 8830 89
= 8719 8668
imp 8832 89
all 8833
imp 8834 89
+ 8668 1
= 8836 5
imp 8837 89
all 8838
imp 8839 89
imp 8840 8723
imp 8835 8841
+ 8685 1400
+ 8843 1
= 8844 17
imp 8845 89
all 8846
imp 8847 89
= 8844 5
imp 8849 89
all 8850
imp 8851 89
imp 108 8852
imp 8848 8853
all 8854
spec 125 8726 1377
spec 8855 628 8856
spec 8842 629 8857
* 620 168
+ 8859 1
= 8860 996
imp 8861 89
all 8862
imp 8863 89
= 8705 8859
imp 8865 89
all 8866
imp 8867 89
* 846 356
= 8719 8869
imp 8870 89
all 8871
imp 8872 89
+ 8869 1
= 8874 5
imp 8875 89
all 8876
imp 8877 89
imp 8878 8723
imp 8873 8879
* 618 6
spec 8855 8881 8856
spec 8880 628 8882
= 8726 8881
= 8704 1
imp 8885 8723
spec 110 8726 1377
spec 8886 8881 8887
= 1 8859
mulS 618 5
law 8890
refl 8881
law 8892
subst 8889 8881 8726 8891 8893
mp 8884 8888 8894
mp 8868 8883 8895
= 8874 1149
imp 8897 89
all 8898
imp 8899 89
imp 5376 8900
imp 5546 8901
= 1401 1400
imp 8903 89
all 8904
imp 8905 89
* 1400 17
+ 8907 1
= 8908 2951
imp 8909 89
all 8910
imp 8911 89
imp 108 8912
imp 8906 8913
all 8914
= 6595 112
imp 8916 89
all 8917
imp 8918 89
* 2787 17
+ 8920 1
= 8921 148
imp 8922 89
all 8923
imp 8924 89
imp 108 8925
imp 8919 8926
all 8927
all 8928
spec 157 618 1377
spec 8929 618 8930
spec 8915 6 8931
spec 8902 1 8932
mp 5542 8933 5580
mp 186 8934 1377
mp 8864 8896 8935
mp 8831 8858 8936
= 629 629
spec 8825 17 1377
mp 8938 8939 8588
intro 8940
mp 8827 8937 8941
mp 8709 8822 8942
mp 8664 8703 8943
= 629 626
= 8474 1
imp 8946 8678
spec 110 629 1377
spec 8947 626 8948
= 1 8455
refl 626
law 8951
subst 8950 626 252 1377 8952
subst 8946 252 626 8953 1377
mp 8945 8949 8954
mp 8660 8944 8955
mp 8654 8655 8956
intro 8957
imp 204 89
spec 616 1 1377
spec 615 5 8960
mp 8959 8961 1377
mp 186 8958 8962
intro 8963
dne 8964
intro 8965
intro 8966
intro 8967
gen 8968
gen 8969
gen 8970
gen 8971
gen 8972
gen 8973
mp 639 8648 8974
intro 8975
imp 2593 89
spec 210 1 1377
spec 209 5 8978
imp 345 337
spec 206 5 1377
spec 8980 1 8981
mp 200 8982 1377
mp 204 8979 8983
imp 4883 121
spec 110 5 1377
spec 8985 1 8986
subst 2593 1 5 1377 2613
mp 104 8987 8988
mp 108 1377 8989
intro 8990
mp 8977 8984 8991
intro 8992
gen 8993
gen 8994
mp 617 8976 8995
intro 8996
+ 5 243
= 8998 127
spec 7833 243 1377
* 5 485
+ 17 9001
= 9002 1
= 25 42
spec 15 5 1377
spec 9004 243 9005
subst 9003 244 127 8414 9006
mp 8999 9000 9007
intro 9008
mp 7835 1377 9009
intro 9010
gen 9011
mp 247 8406 9012
intro 9013
dne 9014
intro 9015
gen 9016
gen 9017
gen 9018
gen 9019
mp 614 8997 9020
intro 9021
= 7 127
imp 9023 89
all 9024
imp 9025 89
* 6 252
s 9027
* 9028 1
* 7679 17
s 9030
= 9029 9031
imp 9032 89
all 9033
imp 9034 89
imp 9026 9035
all 9036
imp 9037 89
all 9038
imp 204 425
imp 302 9040
all 9041
* 6 569
s 9043
* 9044 1
* 6289 17
s 9046
= 9045 9047
imp 9048 89
all 9049
imp 9050 89
imp 480 9051
all 9052
imp 9053 89
all 9054
imp 9055 89
imp 9042 9056
imp 417 9057
spec 499 17 1377
spec 9058 5 9059
mp 550 9060 1377
mp 557 9061 1377
+ 7684 112
= 5 9063
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
imp 8269 9068
imp 9069 89
imp 756 7341
imp 740 9071
all 9072
all 9073
imp 9074 89
imp 9070 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
s 8408
* 484 252
+ 9082 17
* 9081 9083
+ 252 9084
= 9085 519
imp 9086 89
all 9087
imp 9088 89
imp 9089 89
imp 517 9090
imp 9091 89
* 7710 112
s 9093
* 7709 576
+ 9095 127
* 9094 9096
+ 576 9097
= 9098 578
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
imp 575 9103
imp 9104 89
imp 585 9105
imp 568 9106
all 9107
all 9108
imp 9109 89
imp 9092 9110
imp 9111 89
s 375
* 237 127
+ 9114 5
* 9113 9115
+ 127 9116
spec 9078 9117 1377
= 25 484
imp 9119 89
all 9120
imp 9121 89
imp 121 6522
spec 175 5 1377
spec 9123 237 9124
= 128 484
imp 9126 89
all 9127
imp 9128 89
= 25 127
imp 9130 89
all 9131
imp 9132 89
= 113 252
imp 9134 89
all 9135
imp 9136 89
imp 1992 121
imp 9137 9138
= 128 17
imp 9140 89
all 9141
imp 9142 89
imp 108 692
imp 9143 9144
all 9145
spec 125 5 1377
spec 9146 112 9147
spec 9139 237 9148
mp 9133 9149 1377
+ 6187 1
= 9151 484
imp 9152 89
all 9153
imp 9154 89
= 128 6187
imp 9156 89
all 9157
imp 9158 89
* 51 252
= 1922 9160
imp 9161 89
all 9162
imp 9163 89
+ 9160 1
= 9165 5
imp 9166 89
all 9167
imp 9168 89
imp 9169 1992
imp 9164 9170
= 1936 17
imp 9172 89
all 9173
imp 9174 89
imp 108 7130
imp 9175 9176
all 9177
spec 125 112 1377
spec 9178 2090 9179
spec 9171 237 9180
= 112 2090
imp 5055 1992
spec 110 112 1377
spec 9183 2090 9184
= 1 6187
spec 56 112 1377
refl 2090
law 9188
subst 9186 2090 112 9187 9189
mp 9182 9185 9190
mp 9159 9181 9191
= 289 356
imp 9193 89
all 9194
imp 9195 89
= 289 618
imp 9197 89
all 9198
imp 9199 89
= 9165 625
imp 9201 89
all 9202
imp 9203 89
imp 1992 9204
imp 9200 9205
= 289 620
imp 9207 89
all 9208
imp 9209 89
+ 2088 1
= 9211 996
imp 9212 89
all 9213
imp 9214 89
imp 108 9215
imp 9210 9216
all 9217
= 9211 148
imp 9219 89
all 9220
imp 9221 89
imp 108 9222
imp 550 9223
all 9224
all 9225
spec 157 51 1377
spec 9226 168 9227
spec 9218 112 9228
spec 9206 112 9229
spec 293 17 1377
mp 9196 9230 9231
spec 92 112 1377
mp 1914 9232 9233
mp 9155 9192 9234
mp 9129 9150 9235
mp 9122 9125 9236
mp 517 1377 9237
* 1 9115
+ 9239 127
* 9240 238
+ 9241 5
= 9117 9242
spec 9087 9240 1377
s 527
* 9245 9083
+ 252 9246
* 1 9083
+ 9248 252
* 9249 485
+ 9250 17
= 9247 9251
s 8270
* 7678 569
+ 9254 5
* 9253 9255
+ 569 9256
* 1 9255
+ 9258 569
* 9259 7679
+ 9260 5
= 9257 9261
all 9262
s 8293
* 7709 17
+ 9265 5
* 9264 9266
+ 17 9267
* 1 9266
+ 9269 17
* 9270 7710
+ 9271 5
= 9268 9272
all 9273
all 9274
spec 512 237 1377
spec 9275 127 9276
spec 9263 5 9277
spec 9252 1 9278
mp 9243 9244 9279
intro 9280
mp 9089 9238 9281
intro 9282
mp 9092 1377 9283
= 8348 9097
imp 9285 89
all 9286
imp 9287 89
* 6858 1
= 9289 5
imp 9290 89
all 9291
imp 9292 89
+ 747 5
= 9294 6895
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
imp 6894 9299
imp 9300 89
imp 9293 9301
imp 6902 9302
+ 9254 112
* 9031 9304
= 169 6904
imp 9306 89
all 9307
imp 9308 89
+ 6909 17
= 780 9310
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
imp 9309 9315
imp 9316 89
* 6904 1
= 9318 5
imp 9319 89
all 9320
imp 9321 89
+ 780 5
= 9323 9310
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
imp 9309 9328
imp 9329 89
imp 9322 9330
imp 9317 9331
all 9332
= 169 7446
imp 9334 89
all 9335
imp 9336 89
+ 7451 17
= 1587 9338
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
imp 9337 9343
imp 9344 89
* 7446 1
= 9346 5
imp 9347 89
all 9348
imp 9349 89
+ 1587 5
= 9351 9338
imp 9352 89
all 9353
imp 9354 89
imp 9355 89
imp 9337 9356
imp 9357 89
imp 9350 9358
imp 9345 9359
all 9360
all 9361
= 1690 519
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
imp 517 9367
imp 9368 89
+ 1690 5
= 9370 519
imp 9371 89
all 9372
imp 9373 89
imp 9374 89
imp 517 9375
imp 9376 89
imp 531 9377
imp 9369 9378
all 9379
all 9380
all 9381
spec 545 569 1377
spec 9382 252 9383
spec 9362 5 9384
spec 9333 1 9385
spec 9303 9305 9386
mp 585 9387 1377
= 8348 9094
imp 9389 89
all 9390
imp 9391 89
* 846 576
s 9393
* 9394 127
s 9395
= 9289 9396
imp 9397 89
all 9398
imp 9399 89
* 9396 5
= 9289 9401
imp 9402 89
all 9403
imp 9404 89
imp 9400 9405
= 9318 17
imp 9407 89
all 9408
imp 9409 89
= 9318 69
imp 9411 89
all 9412
imp 9413 89
imp 9410 9414
all 9415
spec 322 9028 1377
spec 9416 9031 9417
spec 9406 9304 9418
= 7 569
imp 9420 89
all 9421
imp 9422 89
* 6 576
s 9424
* 9425 1
= 9426 9396
imp 9427 89
all 9428
imp 9429 89
imp 9423 9430
spec 9431 5 1377
mp 568 9432 1377
mp 9392 9419 9433
mp 9288 9388 9434
intro 9435
intro 9436
gen 9437
gen 9438
mp 9109 9284 9439
intro 9440
mp 9112 9118 9441
intro 9442
mp 9080 1377 9443
intro 9444
gen 9445
mp 9039 9062 9446
intro 9447
dne 9448
intro 9449
intro 9450
intro 9451
gen 9452
gen 9453
gen 9454
gen 9455
mp 609 9022 9456
intro 9457
mp 517 1377 1377
intro 9459
intro 9460
mp 525 1377 9461
intro 9462
dne 9463
mp 517 1377 9464
mp 523 1377 1377
intro 9466
intro 9467
mp 525 1377 9468
intro 9469
dne 9470
= 1941 9063
imp 9472 89
all 9473
imp 9474 89
= 8270 17
imp 9476 89
all 9477
+ 576 112
+ 7715 127
= 9479 9480
imp 9481 89
all 9482
imp 9483 89
* 8 7679
+ 9485 112
= 1941 9486
spec 9482 8 1377
* 18 7710
+ 9489 127
= 2915 9490
* 5 7679
+ 9492 112
= 1 576
refl 569
law 9495
subst 9494 569 9493 1377 9496
* 17 7710
+ 9498 127
+ 9499 1
= 9500 9490
* 7710 5
= 1 9502
refl 8270
law 9504
subst 9503 8270 17 1377 9505
subst 2055 17 8270 9506 2057
+ 9499 9502
= 9508 1
* 127 252
* 1 9510
* 5 9510
+ 253 112
+ 9512 9513
+ 5 9514
+ 2736 9515
+ 9511 9516
+ 1 9517
= 1 9490
= 9490 1
+ 9512 253
+ 5 9521
+ 2736 9522
+ 9511 9523
+ 1 9524
+ 9525 112
* 252 569
* 5 9527
* 17 9527
+ 9529 5056
+ 17 9530
+ 902 9531
+ 9528 9532
+ 5 9533
+ 9534 127
= 9535 1
+ 9524 112
+ 1 9537
+ 9533 127
+ 5 9539
= 9540 8
= 9539 1
+ 9523 112
+ 9511 9543
+ 9532 127
+ 9528 9545
+ 9528 1
= 9546 9547
= 9545 1
+ 9522 112
+ 2736 9550
+ 9531 127
+ 902 9552
+ 902 1
= 9553 9554
= 9552 1
+ 9521 112
+ 5 9557
+ 9530 127
+ 17 9559
= 9560 25
+ 9530 1
+ 5056 1
+ 9529 9563
= 9562 9564
* 569 576
* 112 9566
+ 9567 5
+ 9568 1
+ 9567 8
= 9569 9570
all 9571
spec 23 9512 1377
spec 9572 253 9573
spec 9565 112 9574
refl 9558
law 9576
subst 9561 9557 9514 9575 9577
+ 9531 1
+ 17 9562
= 9579 9580
+ 112 8
= 159 9582
all 9583
spec 23 5 1377
spec 9584 9521 9585
spec 9581 112 9586
subst 9556 9558 9515 9578 9587
refl 9551
law 9589
subst 9555 9550 9515 9588 9590
+ 9532 1
+ 902 9579
= 9592 9593
* 17 576
+ 9595 5
+ 9596 1
+ 9595 8
= 9597 9598
all 9599
spec 23 2736 1377
spec 9600 9522 9601
spec 9594 112 9602
subst 9549 9551 9516 9591 9603
refl 9544
law 9605
subst 9548 9543 9516 9604 9606
+ 9533 1
+ 9528 9592
= 9608 9609
* 17 9566
+ 9611 5
+ 9612 1
+ 9611 8
= 9613 9614
all 9615
spec 23 9511 1377
spec 9616 9523 9617
spec 9610 112 9618
subst 9542 9544 9517 9607 9619
refl 9538
law 9621
subst 9541 9537 9517 9620 9622
+ 9534 1
+ 5 9608
= 9624 9625
spec 23 1 1377
spec 22 9524 9627
spec 9626 112 9628
subst 9536 9538 9518 9623 9629
= 9490 8444
= 9489 1
+ 9510 252
+ 51 9633
* 13 9634
+ 5 17
+ 9527 569
+ 51 9637
* 9636 9638
= 9639 1
+ 9511 2736
+ 1 9641
+ 9642 9522
+ 9528 902
+ 5 9644
+ 9645 9531
= 9646 1
+ 9641 9522
+ 1 9648
+ 9644 9531
+ 5 9650
= 9651 8
+ 9644 1
+ 9528 9554
= 9653 9654
spec 9616 2736 9617
spec 9655 9522 9656
refl 9649
law 9658
subst 9652 9648 9524 9657 9659
+ 9645 1
+ 5 9653
= 9661 9662
spec 22 9641 9627
spec 9663 9522 9664
subst 9647 9649 9525 9660 9665
* 1 9634
* 5 9634
+ 9667 9668
* 5 9638
* 17 9638
+ 9670 9671
= 9672 1
+ 9642 9668
+ 9645 9671
= 9675 9661
= 9671 1
* 5 51
* 5 9633
+ 9678 9679
* 17 51
* 17 9637
+ 9681 9682
= 9683 1
+ 5 9679
+ 17 9682
= 9686 25
+ 9527 1
* 17 9688
+ 9529 70
= 9689 9690
* 112 8
+ 148 311
= 9692 9693
all 9694
spec 74 5 1377
spec 9695 9510 9696
spec 9691 252 9697
refl 9685
law 9699
subst 9687 9679 9521 9698 9700
+ 1 9682
= 9683 9702
refl 9680
law 9704
subst 9703 9678 5 4264 9705
subst 9684 9685 9522 9701 9706
* 17 289
+ 9681 70
= 9708 9709
spec 9695 51 9696
spec 9710 9633 9711
subst 9677 9680 9522 9707 9712
refl 9674
law 9714
subst 9676 9668 9522 9713 9715
+ 1 9671
= 9672 9717
= 9670 1
* 1 9633
+ 52 9720
* 5 9637
+ 9678 9722
= 9723 1
+ 1 9720
+ 5 9722
= 9726 8
* 5 9688
+ 9528 59
= 9728 9729
spec 74 1 1377
spec 73 9510 9731
spec 9730 252 9732
refl 9725
law 9734
subst 9727 9720 9641 9733 9735
+ 1 9722
= 9723 9737
spec 53 1 1377
refl 9721
law 9740
subst 9738 52 1 9739 9741
subst 9724 9725 9642 9736 9742
* 5 289
+ 9678 59
= 9744 9745
spec 73 51 9731
spec 9746 9633 9747
subst 9719 9721 9642 9743 9748
refl 9669
law 9750
subst 9718 9667 9642 9749 9751
subst 9673 9674 9643 9716 9752
* 9636 1
+ 59 70
= 9754 9755
spec 80 1 1377
spec 79 5 9757
spec 9756 9634 9758
subst 9640 9669 9643 9753 9759
subst 9640 9643 9525 9666 9760
* 13 7679
* 9636 7710
= 9763 9754
= 7710 1
+ 9633 51
+ 9637 51
= 9767 1
+ 51 252
+ 9510 9769
+ 9527 289
+ 51 9688
= 9771 9772
+ 9566 8
+ 9566 1
+ 5 9775
= 9774 9776
all 9777
spec 34 9510 1377
spec 9778 51 9779
spec 9773 252 9780
+ 9510 1342
+ 9527 1424
= 9783 9688
+ 1 569
= 1936 9785
spec 15 252 1377
spec 9786 51 9787
refl 9782
law 9789
subst 9784 1342 9769 9788 9790
+ 9637 1
+ 9527 1936
= 9792 9793
+ 9566 5
+ 9795 1
= 9796 9774
all 9797
spec 23 9510 1377
spec 9798 252 9799
spec 9794 51 9800
subst 9768 9782 9770 9791 9801
subst 9768 9770 9634 9781 9802
s 9633
= 1 9767
+ 9633 0
s 9806
+ 9637 0
s 9808
= 9809 193
add0 9633
law 9811
refl 9807
law 9813
subst 9810 9806 9633 9812 9814
addS 9633 0
law 9816
subst 9768 9807 9804 9815 9817
refl 9766
law 9819
subst 9805 9766 9804 9818 9820
= 7710 193
= 7709 1
* 4556 252
* 9769 569
= 9825 1
+ 252 9510
spec 9786 9510 9787
+ 9160 9510
* 51 569
+ 9830 9527
+ 1 9527
= 9831 9832
spec 56 252 1377
refl 9829
law 9835
subst 9833 9160 252 9834 9836
* 9769 1
+ 55 2885
= 9838 9839
spec 2113 127 2114
spec 9840 252 9841
subst 9826 9829 9827 9837 9842
subst 9826 9827 9633 9828 9843
= 7709 4330
= 620 1
= 1 1342
= 1342 1
+ 127 0
s 9849
= 4175 193
add0 127
law 9852
refl 9850
law 9854
subst 9851 9849 127 9853 9855
addS 127 0
law 9857
subst 9848 9850 618 9856 9858
refl 1501
law 9860
subst 9847 1501 618 9859 9861
subst 9846 1501 4556 4571 9862
refl 7678
law 9864
subst 9845 618 4556 9863 9865
subst 9823 9824 9633 9844 9866
refl 7679
law 9868
subst 9822 7678 9633 9867 9869
subst 9765 9804 9766 9821 9870
subst 9765 9766 9634 9803 9871
refl 9762
law 9873
subst 9764 7679 9634 9872 9874
= 9489 7715
spec 9004 1 9005
refl 9485
law 9878
subst 9876 8 13 9877 9879
subst 9632 9762 9635 9875 9880
subst 9632 9635 9525 9761 9881
refl 9486
law 9883
subst 9631 9485 9525 9882 9884
subst 9520 9526 9518 9630 9885
subst 9519 9486 9518 9886 9884
+ 9515 9642
+ 5056 127
+ 9529 9889
+ 17 9890
+ 9891 9645
= 9892 1
+ 2736 9514
+ 9511 9894
+ 1 9895
+ 5 9896
+ 902 9890
+ 9528 9898
+ 5 9899
+ 17 9900
= 9901 1
+ 5 9895
+ 1 9903
+ 17 9899
+ 5 9905
= 9906 8
= 9905 1
+ 5 9894
+ 9511 9909
+ 17 9898
+ 9528 9911
= 9912 9547
+ 17 9554
+ 902 25
= 9914 9915
+ 5 113
= 9582 9917
all 9918
spec 34 5 1377
spec 9919 2736 9920
spec 9916 9514 9921
refl 9910
law 9923
subst 9913 9909 9516 9922 9924
+ 17 9547
+ 9528 25
= 9926 9927
spec 9919 9511 9920
spec 9928 9894 9929
subst 9908 9910 9517 9925 9930
refl 9904
law 9932
subst 9907 9903 9517 9931 9933
spec 9919 1 9920
spec 32 9895 9935
subst 9902 9904 9518 9934 9936
+ 9514 9642
+ 5 9938
+ 9890 9645
+ 17 9940
= 9941 25
= 9940 1
+ 2736 9513
+ 9511 9944
+ 1 9945
+ 9512 9946
+ 902 9889
+ 9528 9948
+ 5 9949
+ 9529 9950
= 9951 1
+ 9512 9945
+ 1 9953
+ 9529 9949
+ 5 9955
= 9956 8
= 9955 1
+ 9512 9944
+ 9511 9959
+ 9529 9948
+ 9528 9961
= 9962 9547
+ 9529 9554
+ 9529 1
+ 902 9965
= 9964 9966
+ 9567 1
+ 5 9968
= 9570 9969
all 9970
spec 34 9512 1377
spec 9971 2736 9972
spec 9967 9513 9973
refl 9960
law 9975
subst 9963 9959 9894 9974 9976
+ 9529 9547
+ 9528 9965
= 9978 9979
spec 9971 9511 9972
spec 9980 9944 9981
subst 9958 9960 9895 9977 9982
refl 9954
law 9984
subst 9957 9953 9895 9983 9985
+ 9529 8
+ 5 9965
= 9987 9988
spec 9971 1 9972
spec 9989 9945 9990
subst 9952 9954 9896 9986 9991
+ 9513 9642
+ 9512 9993
+ 9889 9645
+ 9529 9995
= 9996 9965
= 9995 1
+ 2736 112
+ 9511 9999
+ 1 10000
+ 253 10001
+ 902 127
+ 9528 10003
+ 5 10004
+ 5056 10005
= 10006 1
+ 253 10000
+ 1 10008
+ 5056 10004
+ 5 10010
= 10011 8
= 10010 1
+ 253 9999
+ 9511 10014
+ 5056 10003
+ 9528 10016
= 10017 9547
+ 5056 9554
+ 902 9563
= 10019 10020
+ 5900 8
+ 5900 1
+ 5 10023
= 10022 10024
all 10025
spec 34 253 1377
spec 10026 2736 10027
spec 10021 112 10028
refl 10015
law 10030
subst 10018 10014 9944 10029 10031
+ 5056 9547
+ 9528 9563
= 10033 10034
spec 10026 9511 10027
spec 10035 9999 10036
subst 10013 10015 9945 10032 10037
refl 10009
law 10039
subst 10012 10008 9945 10038 10040
+ 5056 8
+ 5 9563
= 10042 10043
spec 10026 1 10027
spec 10044 10000 10045
subst 10007 10009 9946 10041 10046
+ 112 9642
+ 253 10048
+ 127 9645
+ 5056 10050
= 10051 9563
= 10050 1
+ 112 9641
+ 1 10054
+ 127 9644
+ 5 10056
= 10057 8
= 10056 1
+ 112 2736
+ 9511 10060
+ 127 902
+ 9528 10062
= 10063 9547
= 128 8444
spec 15 112 1377
spec 10065 2736 10066
refl 10061
law 10068
subst 10064 10060 9999 10067 10069
+ 127 9547
+ 9528 128
= 10071 10072
+ 252 8
+ 5 1922
= 10074 10075
all 10076
spec 34 112 1377
spec 10077 9511 10078
spec 10073 2736 10079
subst 10059 10061 10000 10070 10080
refl 10055
law 10082
subst 10058 10054 10000 10081 10083
spec 10077 1 10078
spec 4563 9641 10085
subst 10053 10055 10001 10084 10086
refl 10049
law 10088
subst 10052 10048 10001 10087 10089
+ 9889 1
+ 5056 128
= 10091 10092
+ 5900 5
+ 10094 1
= 10095 10022
all 10096
spec 23 253 1377
spec 10097 112 10098
spec 10093 9642 10099
subst 9998 10049 10002 10090 10100
subst 9998 10002 9946 10047 10101
refl 9994
law 10103
subst 9997 9993 9946 10102 10104
+ 9890 1
+ 9529 10091
= 10106 10107
spec 9572 9513 9573
spec 10108 9642 10109
subst 9943 9994 9947 10105 10110
subst 9943 9947 9896 9992 10111
refl 9939
law 10113
subst 9942 9938 9896 10112 10114
+ 9891 1
+ 17 10106
= 10116 10117
spec 9584 9514 9585
spec 10118 9642 10119
subst 9893 9939 9897 10115 10120
subst 9893 9897 9518 9937 10121
+ 9515 8270
+ 9891 9502
= 10124 10116
= 9502 1
* 9634 1
* 9638 5
= 10128 1
* 9633 1
+ 55 10130
* 9637 5
+ 218 10132
= 10133 1
+ 1 10130
+ 5 10132
= 10136 8
= 10132 1
* 9510 1
+ 10139 2885
* 9527 5
+ 10141 2903
= 10142 1
+ 9511 2885
+ 9528 2903
= 10145 9547
= 2904 4330
spec 66 252 1377
spec 10147 1 10148
refl 10144
law 10150
subst 10146 2885 2736 10149 10151
+ 1 2903
= 10142 10153
= 10141 1
* 127 2736
* 252 902
= 10157 1
* 2699 252
* 253 1
* 5 2885
= 10160 10161
spec 85 127 4459
spec 10162 252 10163
* 3668 252
* 4473 569
= 10166 4330
spec 2886 1 2887
refl 10165
law 10169
subst 10167 3668 2699 10168 10170
= 1 10166
* 2903 1
* 569 59
= 10173 10174
all 10175
spec 86 127 1377
spec 10176 1 10177
spec 4476 252 10178
subst 10172 10165 10156 10179 10170
subst 10158 10165 10159 10171 10180
subst 10158 10159 9511 10164 10181
* 127 2885
* 252 2903
= 10184 2885
refl 10183
law 10186
subst 10185 2885 2736 10149 10187
* 9527 1
* 252 2904
= 10189 10190
spec 10176 252 10177
spec 10191 1 10192
subst 10155 10183 10156 10188 10193
subst 10155 10156 9511 10182 10194
refl 10140
law 10196
subst 10154 10139 9511 10195 10197
subst 10143 10144 9641 10152 10198
* 9637 1
+ 10189 2904
= 10200 10201
* 9795 1
* 9566 1
+ 10204 59
= 10203 10205
all 10206
spec 80 9510 1377
spec 10207 252 10208
spec 10202 1 10209
subst 10138 10140 9641 10199 10210
refl 10135
law 10212
subst 10137 10130 9641 10211 10213
+ 1 10132
= 10133 10215
refl 10131
law 10217
subst 10216 55 1 3350 10218
subst 10134 10135 9642 10214 10219
* 9638 1
+ 55 10200
= 10221 10222
spec 2113 9633 2114
spec 10223 1 10224
subst 10129 10131 9642 10220 10225
= 9502 64
subst 10227 7679 9634 9872 9505
subst 10126 10127 9642 10226 10228
refl 10123
law 10230
subst 10125 8270 9642 10229 10231
+ 1 9502
= 9508 10233
= 9499 1
= 9499 8444
= 9498 1
= 9498 70
refl 9492
law 10239
subst 10238 7679 9634 9872 10240
subst 10237 9668 9522 9713 10241
refl 9493
law 10243
subst 10236 9492 9522 10242 10244
subst 10235 9550 9515 9588 10245
+ 9493 8270
refl 10247
law 10248
subst 10234 9493 9515 10246 10249
subst 9509 10123 9888 10232 10250
subst 9509 9888 9518 10122 10251
subst 9509 9518 9486 9887 10252
subst 9501 8270 17 9507 10253
subst 9491 9493 569 9497 10254
mp 9487 9488 10255
intro 10256
mp 9484 1377 10257
intro 10258
gen 10259
mp 9478 1377 10260
intro 10261
dne 10262
mp 9475 1377 10263
intro 10264
gen 10265
mp 522 9471 10266
intro 10267
dne 10268
mp 536 9465 10269
intro 10270
intro 10271
intro 10272
gen 10273
gen 10274
gen 10275
gen 10276
gen 10277
mp 546 9458 10278
intro 10279
+ 3021 17
* 723 10281
+ 112 10282
= 10283 1
* 5 112
* 1 10285
* 17 112
* 1 10287
* 17 1302
* 1 10289
+ 17 10287
+ 5 10291
+ 10290 10292
+ 10288 10293
+ 10286 10294
+ 64 10295
* 5 10281
+ 10297 112
* 10298 618
+ 10299 17
= 1 10300
= 10300 1
+ 10290 10291
+ 10288 10303
+ 10286 10304
+ 64 10305
+ 10306 5
* 5 17
* 5 2862
* 5 2439
* 127 127
* 112 10311
* 5 10312
+ 112 2439
+ 10313 10314
+ 10310 10315
+ 10309 10316
+ 10308 10317
+ 10318 17
= 10319 1
+ 10305 5
+ 64 10321
+ 10317 17
+ 10308 10323
+ 10308 1
= 10324 10325
= 10323 1
+ 10304 5
+ 10286 10328
+ 10316 17
+ 10309 10330
+ 10309 1
= 10331 10332
= 10330 1
+ 10303 5
+ 10288 10335
+ 10315 17
+ 10310 10337
+ 10310 1
= 10338 10339
= 10337 1
+ 10291 5
+ 10290 10342
+ 10314 17
+ 10313 10344
+ 10313 1
= 10345 10346
= 10344 1
+ 5 10287
+ 17 10349
+ 112 25
+ 17 113
= 10351 10352
spec 4564 5 4565
spec 10353 10287 10354
+ 10287 5
+ 17 10356
+ 2439 17
+ 112 10358
= 10359 113
+ 2439 1
+ 1 2439
= 10361 10362
spec 15 10287 1377
spec 10363 5 10364
refl 10357
law 10366
subst 10360 10356 10349 10365 10367
+ 10314 1
+ 112 10361
= 10369 10370
spec 4580 10287 4581
spec 10371 5 10372
subst 10348 10357 10350 10368 10373
subst 10348 10350 10292 10355 10374
refl 10343
law 10376
subst 10347 10342 10292 10375 10377
+ 10315 1
+ 10313 10369
= 10379 10380
* 252 252
* 127 10382
* 17 10383
+ 10384 5
+ 10385 1
+ 10384 8
= 10386 10387
all 10388
spec 23 10290 1377
spec 10389 10291 10390
spec 10381 5 10391
subst 10341 10343 10293 10378 10392
refl 10336
law 10394
subst 10340 10335 10293 10393 10395
+ 10316 1
+ 10310 10379
= 10397 10398
* 17 9510
+ 10400 5
+ 10401 1
+ 10400 8
= 10402 10403
all 10404
spec 23 10288 1377
spec 10405 10303 10406
spec 10399 5 10407
subst 10334 10336 10294 10396 10408
refl 10329
law 10410
subst 10333 10328 10294 10409 10411
+ 10317 1
+ 10309 10397
= 10413 10414
* 17 854
+ 10416 5
+ 10417 1
+ 10416 8
= 10418 10419
all 10420
spec 23 10286 1377
spec 10421 10304 10422
spec 10415 5 10423
subst 10327 10329 10295 10412 10424
refl 10322
law 10426
subst 10326 10321 10295 10425 10427
+ 10318 1
+ 10308 10413
= 10429 10430
+ 10356 1
+ 10287 8
= 10432 10433
all 10434
spec 23 64 1377
spec 10435 10305 10436
spec 10431 5 10437
subst 10320 10322 10296 10428 10438
= 10300 42
= 10299 1
+ 10288 17
+ 64 10442
* 10443 2869
+ 10310 112
+ 10308 10445
* 10446 4556
= 10447 1
+ 64 10286
+ 10449 10304
+ 10308 10309
+ 10451 1
+ 10308 10332
= 10452 10453
spec 10435 10286 10436
spec 10454 10304 10455
* 64 2869
* 10442 2869
+ 10457 10458
* 10308 4556
* 10445 4556
+ 10460 10461
= 10462 1
+ 10449 10458
+ 10451 10461
= 10465 10452
= 10461 1
+ 10288 10290
+ 10468 10291
+ 10310 10313
+ 10470 1
+ 10310 10346
= 10471 10472
spec 10405 10290 10406
spec 10473 10291 10474
* 10288 2869
* 17 2869
+ 10476 10477
* 10310 4556
* 112 4556
+ 10479 10480
= 10481 1
+ 10468 10477
+ 10470 10480
= 10484 10471
= 10480 1
+ 9681 10287
* 112 51
+ 10488 2439
= 10489 10362
spec 53 17 1377
refl 10487
law 10492
subst 10490 9681 17 10491 10493
* 112 289
+ 10488 311
= 10495 10496
* 127 8
+ 3756 3668
= 10498 10499
all 10500
spec 74 17 1377
spec 10501 51 10502
spec 10497 112 10503
subst 10486 10487 10291 10494 10504
refl 10483
law 10506
subst 10485 10477 10291 10505 10507
+ 1 10480
= 10481 10509
= 10479 1
* 10288 51
* 10288 112
+ 10512 10513
* 10310 51
* 10310 127
+ 10515 10516
= 10517 1
+ 10288 10513
+ 10310 10516
= 10520 10339
= 10516 1
* 10287 112
* 1 10523
* 2439 127
* 5 10525
= 10526 59
* 2439 1
* 112 3668
= 10528 10529
all 4472
spec 86 17 1377
spec 10531 112 10532
spec 10530 112 10533
refl 10524
law 10535
subst 10527 10523 10289 10534 10536
* 10310 1
* 5 10528
= 10538 10539
spec 85 10287 4459
spec 10540 112 10541
subst 10522 10524 10290 10537 10542
refl 10519
law 10544
subst 10521 10513 10290 10543 10545
+ 1 10516
= 10517 10547
spec 53 10288 1377
refl 10514
law 10550
subst 10548 10512 10288 10549 10551
subst 10518 10519 10468 10546 10552
* 10310 289
+ 10515 10538
= 10554 10555
* 10400 8
* 10400 5
* 10400 1
+ 10558 10559
= 10557 10560
all 10561
spec 74 10288 1377
spec 10562 51 10563
spec 10556 112 10564
subst 10511 10514 10468 10553 10565
refl 10478
law 10567
subst 10510 10476 10468 10566 10568
subst 10482 10483 10469 10508 10569
* 10445 1
+ 10538 311
= 10571 10572
* 10401 1
+ 10559 59
= 10574 10575
all 10576
spec 80 10288 1377
spec 10577 17 10578
spec 10573 2869 10579
subst 10467 10478 10469 10570 10580
subst 10467 10469 10304 10475 10581
refl 10464
law 10583
subst 10466 10458 10304 10582 10584
+ 1 10461
= 10462 10586
= 10460 1
* 64 51
* 64 112
+ 10589 10590
* 10308 51
* 10308 127
+ 10592 10593
= 10594 1
+ 64 10590
+ 10308 10593
= 10597 10325
* 10308 1
* 5 70
= 10599 10600
spec 85 5 4459
spec 10601 112 10602
refl 10596
law 10604
subst 10598 10590 10286 10603 10605
+ 1 10593
= 10594 10607
spec 53 64 1377
refl 10591
law 10610
subst 10608 10589 64 10609 10611
subst 10595 10596 10449 10606 10612
* 10308 289
+ 10592 10599
= 10614 10615
* 10287 8
* 10287 5
* 10287 1
+ 10618 10619
= 10617 10620
all 10621
spec 74 64 1377
spec 10622 51 10623
spec 10616 112 10624
subst 10588 10591 10449 10613 10625
refl 10459
law 10627
subst 10587 10457 10449 10626 10628
subst 10463 10464 10450 10585 10629
* 10446 1
+ 10599 10571
= 10631 10632
* 10356 1
+ 10619 59
= 10634 10635
all 10636
spec 80 64 1377
spec 10637 10442 10638
spec 10633 2869 10639
subst 10448 10459 10450 10630 10640
subst 10448 10450 10306 10456 10641
* 10443 356
* 10446 618
= 10644 10631
= 618 1
spec 10065 51 10066
= 1 1501
= 1501 1
= 9850 193
add0 112
law 10651
refl 2922
law 10653
subst 10650 2921 112 10652 10654
addS 112 0
law 10656
subst 10649 2922 356 10655 10657
refl 1494
law 10659
subst 10648 1494 356 10658 10660
subst 10646 1494 2869 10647 10661
refl 10643
law 10663
subst 10645 356 2869 10662 10664
* 1 618
= 10299 10666
= 10298 1
+ 64 10288
+ 10669 17
+ 10308 10310
+ 10671 1
+ 10308 10339
= 10672 10673
spec 10435 10288 10436
spec 10674 17 10675
= 10298 2915
= 10297 1
* 1 10349
* 5 25
+ 10308 59
= 10680 10681
spec 73 5 9731
spec 10682 10287 10683
= 10297 59
= 10281 1
= 10281 42
spec 4463 17 4464
refl 502
law 10689
subst 10687 406 10287 10688 10690
subst 10686 10356 10349 10365 10691
refl 505
law 10693
subst 10685 502 10349 10692 10694
subst 10678 10679 10669 10684 10695
refl 506
law 10697
subst 10677 505 10669 10696 10698
subst 10668 10670 10443 10676 10699
refl 507
law 10701
subst 10667 506 10443 10700 10702
subst 10441 10643 10444 10665 10703
subst 10441 10444 10306 10642 10704
refl 508
law 10706
subst 10440 507 10306 10705 10707
subst 10302 10307 10296 10439 10708
subst 10301 508 10296 10709 10707
+ 10290 10349
+ 10288 10711
+ 10286 10712
+ 64 10713
+ 17 10714
+ 17 2439
+ 10313 10716
+ 10310 10717
+ 10309 10718
+ 10308 10719
+ 112 10720
= 10721 1
+ 17 10713
+ 64 10723
+ 112 10719
+ 10308 10725
= 10726 10325
= 10725 1
+ 17 10712
+ 10286 10729
+ 112 10718
+ 10309 10731
= 10732 10332
= 10731 1
+ 17 10711
+ 10288 10735
+ 112 10717
+ 10310 10737
= 10738 10339
= 10737 1
+ 10290 10350
+ 112 10716
+ 10313 10742
= 10743 10346
refl 10741
law 10745
subst 10744 10350 10292 10355 10746
+ 112 10346
+ 10313 113
= 10748 10749
spec 4564 10290 4565
spec 10750 10349 10751
subst 10740 10741 10293 10747 10752
refl 10736
law 10754
subst 10739 10735 10293 10753 10755
+ 112 10339
+ 10310 113
= 10757 10758
spec 4564 10288 4565
spec 10759 10711 10760
subst 10734 10736 10294 10756 10761
refl 10730
law 10763
subst 10733 10729 10294 10762 10764
+ 112 10332
+ 10309 113
= 10766 10767
spec 4564 10286 4565
spec 10768 10712 10769
subst 10728 10730 10295 10765 10770
refl 10724
law 10772
subst 10727 10723 10295 10771 10773
+ 112 10325
+ 10308 113
= 10775 10776
spec 4564 64 4565
spec 10777 10713 10778
subst 10722 10724 10296 10774 10779
= 10283 113
= 10282 1
+ 1 1023
+ 51 10783
* 10784 10349
+ 5 4455
+ 51 10786
* 10787 10716
= 10788 1
+ 10286 10468
+ 64 10790
+ 10349 10791
+ 10309 10470
+ 10308 10793
+ 10716 10794
= 10795 1
+ 10290 10287
+ 10288 10797
+ 10286 10798
+ 64 10799
+ 5 10800
+ 10313 2439
+ 10310 10802
+ 10309 10803
+ 10308 10804
+ 17 10805
= 10806 1
+ 5 10799
+ 64 10808
+ 17 10804
+ 10308 10810
= 10811 10325
= 10810 1
+ 5 10798
+ 10286 10814
+ 17 10803
+ 10309 10816
= 10817 10332
= 10816 1
+ 5 10797
+ 10288 10820
+ 17 10802
+ 10310 10822
= 10823 10339
+ 17 10346
+ 10313 25
= 10825 10826
spec 9919 10290 9920
spec 10827 10287 10828
refl 10821
law 10830
subst 10824 10820 10711 10829 10831
+ 17 10339
+ 10310 25
= 10833 10834
spec 9919 10288 9920
spec 10835 10797 10836
subst 10819 10821 10712 10832 10837
refl 10815
law 10839
subst 10818 10814 10712 10838 10840
+ 17 10332
+ 10309 25
= 10842 10843
spec 9919 10286 9920
spec 10844 10798 10845
subst 10813 10815 10713 10841 10846
refl 10809
law 10848
subst 10812 10808 10713 10847 10849
+ 17 10325
+ 10308 25
= 10851 10852
spec 9919 64 9920
spec 10853 10799 10854
subst 10807 10809 10714 10850 10855
+ 10287 10791
+ 5 10857
+ 2439 10794
+ 17 10859
= 10860 25
= 10859 1
+ 10287 10790
+ 64 10863
+ 2439 10793
+ 10308 10865
= 10866 10325
= 10865 1
+ 10287 10468
+ 10286 10869
+ 2439 10470
+ 10309 10871
= 10872 10332
= 10871 1
+ 10287 10290
+ 10288 10875
+ 2439 10313
+ 10310 10877
= 10878 10339
spec 10363 10290 10364
refl 10876
law 10881
subst 10879 10875 10797 10880 10882
+ 2439 10339
+ 10310 10361
= 10884 10885
+ 9510 8
+ 9510 1
+ 5 10888
= 10887 10889
all 10890
spec 34 10287 1377
spec 10891 10288 10892
spec 10886 10290 10893
subst 10874 10876 10798 10883 10894
refl 10870
law 10896
subst 10873 10869 10798 10895 10897
+ 2439 10332
+ 10309 10361
= 10899 10900
spec 10891 10286 10892
spec 10901 10468 10902
subst 10868 10870 10799 10898 10903
refl 10864
law 10905
subst 10867 10863 10799 10904 10906
+ 2439 10325
+ 10308 10361
= 10908 10909
spec 10891 64 10892
spec 10910 10790 10911
subst 10862 10864 10800 10907 10912
refl 10858
law 10914
subst 10861 10857 10800 10913 10915
+ 10716 1
+ 17 10361
= 10917 10918
spec 9584 10287 9585
spec 10919 10791 10920
subst 10796 10858 10801 10916 10921
subst 10796 10801 10714 10856 10922
* 51 10349
* 10783 10349
+ 10924 10925
* 51 10716
* 10786 10716
+ 10927 10928
= 10929 1
+ 10349 10925
+ 10716 10928
= 10932 10917
= 10928 1
+ 10286 10290
+ 10669 10935
+ 10309 10313
+ 10671 10937
= 10938 1
+ 10288 10935
+ 64 10940
+ 10310 10937
+ 10308 10942
= 10943 10325
+ 10310 10332
+ 10309 10339
= 10945 10946
+ 10400 1
+ 5 10948
= 10403 10949
all 10950
spec 34 10288 1377
spec 10951 10286 10952
spec 10947 10290 10953
refl 10941
law 10955
subst 10944 10940 10790 10954 10956
spec 10674 10935 10675
subst 10939 10941 10791 10957 10958
* 1023 10349
+ 10679 10960
* 5 10716
* 4455 10716
+ 10962 10963
= 10964 1
+ 10669 10960
+ 10671 10963
= 10967 10672
= 10963 1
* 1023 5
* 1023 10287
+ 10970 10971
* 4455 17
* 4455 2439
+ 10973 10974
= 10975 1
+ 10286 10971
+ 10309 10974
= 10978 10332
= 10974 1
* 112 10287
* 1 10981
* 127 2439
* 5 10983
= 10984 59
= 10983 1
* 406 112
* 3021 127
= 10988 2699
refl 10987
law 10990
subst 10989 406 10287 10688 10991
= 1 10988
* 3021 1
* 127 311
= 10994 10995
spec 4477 17 4478
spec 10996 112 10997
subst 10993 10987 10981 10998 10991
subst 10986 10987 10523 10992 10999
subst 10986 10523 10289 10534 11000
refl 10982
law 11002
subst 10985 10981 10289 11001 11003
spec 4458 10287 4460
subst 10980 10982 10290 11004 11005
refl 10977
law 11007
subst 10979 10971 10290 11006 11008
+ 1 10974
= 10975 11010
= 10973 1
* 1 148
* 5 146
= 11014 59
spec 4463 5 4464
refl 11013
law 11017
subst 11015 148 10285 11016 11018
spec 4458 5 4460
subst 11012 11013 10286 11019 11020
refl 10972
law 11022
subst 11011 10970 10286 11021 11023
subst 10976 10977 10935 11009 11024
* 4455 25
+ 10973 4456
= 11026 11027
* 17 252
* 11029 8
* 11029 5
* 11029 1
+ 11031 11032
= 11030 11033
all 11034
spec 74 1023 1377
spec 11035 5 11036
spec 11028 10287 11037
subst 10969 10972 10935 11025 11038
refl 10966
law 11040
subst 10968 10960 10935 11039 11041
+ 1 10963
= 10964 11043
refl 10961
law 11045
subst 11044 10679 10669 10684 11046
subst 10965 10966 10936 11042 11047
* 10786 1
+ 59 4456
= 11049 11050
spec 79 1023 9757
spec 11051 10349 11052
subst 10934 10961 10936 11048 11053
subst 10934 10936 10791 10959 11054
refl 10931
law 11056
subst 10933 10925 10791 11055 11057
+ 1 10928
= 10929 11059
= 10927 1
* 51 10287
+ 218 11062
* 51 2439
+ 2088 11064
= 11065 1
+ 5 11062
+ 17 11064
= 11068 25
spec 56 10287 1377
refl 11067
law 11071
subst 11069 11062 10287 11070 11072
+ 1 11064
= 11065 11074
spec 56 5 1377
refl 11063
law 11077
subst 11075 218 5 11076 11078
subst 11066 11067 10349 11073 11079
* 51 25
+ 2088 55
= 11081 11082
* 51 8
+ 218 55
= 11084 11085
all 11086
spec 74 51 1377
spec 11087 5 11088
spec 11083 10287 11089
subst 11061 11063 10349 11080 11090
refl 10926
law 11092
subst 11060 10924 10349 11091 11093
subst 10930 10931 10792 11058 11094
* 10787 1
+ 55 11049
= 11096 11097
spec 2113 10783 2114
spec 11098 10349 11099
subst 10789 10926 10792 11095 11100
subst 10789 10792 10714 10923 11101
* 10784 502
* 10787 10281
= 11104 11096
refl 11103
law 11106
subst 11105 502 10349 10692 11107
* 1 10281
= 10282 11109
= 723 1
+ 10783 51
+ 10786 51
= 11113 1
+ 51 1023
+ 1 11115
+ 5 289
+ 51 8
= 11117 11118
spec 34 1 1377
spec 33 51 11120
spec 11119 1023 11121
+ 1023 51
+ 1 11123
+ 4455 51
+ 5 11125
= 11126 8
+ 4455 1
+ 1 4455
= 11128 11129
spec 15 1023 1377
spec 11130 51 11131
refl 11124
law 11133
subst 11127 11123 11115 11132 11134
+ 10786 1
+ 5 11128
= 11136 11137
spec 22 1023 9627
spec 11138 51 11139
subst 11114 11124 11116 11135 11140
subst 11114 11116 10784 11122 11141
s 10783
= 1 11113
+ 10783 0
s 11145
+ 10786 0
s 11147
= 11148 193
add0 10783
law 11150
refl 11146
law 11152
subst 11149 11145 10783 11151 11153
addS 10783 0
law 11155
subst 11114 11146 11143 11154 11156
refl 11112
law 11158
subst 11144 11112 11143 11157 11159
= 723 193
= 625 1
* 2869 1
* 4556 5
= 11164 1
+ 55 311
+ 218 3756
= 11167 1
+ 1 311
+ 5 3756
= 11170 8
refl 11169
law 11172
subst 11171 311 1023 4465 11173
+ 1 3756
= 11167 11175
refl 11166
law 11177
subst 11176 55 1 3350 11178
subst 11168 11169 10783 11174 11179
* 4556 1
+ 55 3668
= 11181 11182
spec 2113 112 2114
spec 11183 1 11184
subst 11165 11166 10783 11180 11185
= 625 64
refl 361
law 11188
subst 11187 356 2869 10662 11189
subst 11162 11163 10783 11186 11190
refl 501
law 11192
subst 11161 361 10783 11191 11193
subst 11111 11143 11112 11160 11194
subst 11111 11112 10784 11142 11195
refl 503
law 11197
subst 11110 501 10784 11196 11198
subst 10782 11103 10785 11108 11199
subst 10782 10785 10714 11102 11200
refl 504
law 11202
subst 10781 503 10714 11201 11203
subst 10284 10715 10296 10780 11204
subst 10284 10296 508 10710 11205
gen 11206
gen 11207
gen 11208
gen 11209
mp 513 10280 11210
intro 11211
imp 480 9035
all 11213
imp 11214 89
all 11215
imp 11216 89
imp 204 11217
all 11218
spec 11218 1 1377
spec 92 1 1377
mp 92 11220 11221
intro 11222
imp 360 9035
all 11224
imp 11225 89
all 11226
imp 11227 89
imp 436 11228
imp 11218 11229
all 11230
= 7 0
imp 11232 89
all 11233
imp 11234 89
imp 11235 491
all 11236
imp 11237 89
all 11238
imp 11239 89
imp 97 11240
ind 11218
* 6 112
s 11243
* 11244 1
* 238 0
s 11246
= 11245 11247
imp 11248 89
all 11249
imp 11250 89
imp 11235 11251
all 11252
spec 11238 0 1377
spec 181 1 1377
imp 97 186
imp 236 11256
= 722 17
imp 11258 89
all 11259
imp 11260 89
imp 108 5376
imp 11261 11262
all 11263
spec 125 193 1377
spec 11264 0 11265
spec 11257 1 11266
mp 11235 11267 1377
mp 97 11268 5815
mp 180 11255 11269
intro 11270
dne 11271
intro 11272
gen 11273
mp 11253 11254 11274
intro 11275
intro 11276
mp 11241 11242 11277
spec 8229 5 8230
mp 102 11279 8232
mp 436 11280 1377
mp 204 1377 11281
= 7 618
imp 11283 89
all 11284
imp 11285 89
* 7710 17
s 11287
= 9045 11288
imp 11289 89
all 11290
imp 11291 89
imp 11286 11292
all 11293
imp 11294 89
all 11295
imp 11296 89
* 441 5
= 11298 9253
imp 11299 89
all 11300
imp 11301 89
imp 11302 89
all 11303
* 571 5
= 11305 9264
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
all 11310
imp 11311 89
imp 9026 11312
imp 1914 11313
imp 7708 11314
imp 1206 11315
imp 7279 7754
imp 302 11317
all 11318
* 742 5
s 9289
= 11320 11321
imp 11322 89
all 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
imp 436 11328
imp 7835 11329
imp 11319 11330
imp 1576 11331
all 11332
= 59 747
imp 11334 89
all 11335
imp 11336 89
imp 421 11337
imp 302 11338
all 11339
* 775 5
* 6978 1
s 11342
= 11341 11343
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
all 11348
imp 11349 89
imp 436 11350
imp 432 11351
imp 11340 11352
imp 1679 11353
all 11354
all 11355
spec 457 112 1377
spec 11356 17 11357
spec 11333 17 11358
spec 11316 5 11359
mp 417 11360 1377
mp 428 11361 1377
mp 1910 11362 1955
mp 797 11363 1377
= 7 620
imp 11365 89
all 11366
imp 11367 89
* 9394 17
s 11369
= 9426 11370
imp 11371 89
all 11372
imp 11373 89
imp 11368 11374
all 11375
imp 11376 89
all 11377
imp 11378 89
= 7 846
imp 11380 89
all 11381
imp 11382 89
* 7979 1
* 8010 17
s 11385
= 11384 11386
imp 11387 89
all 11388
imp 11389 89
imp 11383 11390
all 11391
imp 11392 89
all 11393
imp 11394 89
* 127 11370
+ 11396 17
* 9394 11397
s 11398
= 9426 11399
imp 11400 89
all 11401
imp 11402 89
imp 11368 11403
all 11404
* 17 9253
+ 11406 1
spec 11393 11407 1377
* 775 1
= 11409 5
imp 11410 89
all 11411
imp 11412 89
s 9502
* 9094 11414
* 112 11414
+ 11416 5
* 7710 11417
s 11418
= 1 11399
* 9394 1
s 11421
* 127 11422
+ 11423 1
* 9394 11424
s 11425
* 9396 11422
= 11426 11427
* 8010 1
s 11429
* 5 11430
+ 11431 1
* 8010 11432
s 11433
* 8010 5
s 11435
* 11436 11430
= 11434 11437
all 11438
spec 468 7710 1377
spec 11439 112 11440
spec 11428 5 11441
refl 11419
law 11443
subst 11420 11419 11415 11442 11444
= 1 127
imp 11446 89
* 9396 11370
= 9426 11448
imp 11449 89
all 11450
imp 11451 89
* 8010 252
s 11453
= 11409 11454
imp 11455 89
all 11456
imp 11457 89
* 11454 5
= 11409 11459
imp 11460 89
all 11461
imp 11462 89
imp 11458 11463
= 9346 17
imp 11465 89
all 11466
imp 11467 89
= 9346 69
imp 11469 89
all 11470
imp 11471 89
imp 11468 11472
all 11473
* 193 569
s 11475
spec 322 11476 1377
spec 11474 9094 11477
spec 11464 11414 11478
= 7 252
imp 11480 89
all 11481
imp 11482 89
= 11384 11454
imp 11484 89
all 11485
imp 11486 89
imp 9423 11487
spec 11488 1 1377
spec 209 127 8978
spec 325 1 1377
spec 324 127 11491
mp 11368 11492 1377
mp 7123 11490 11493
mp 11447 11494 1377
mp 11483 11489 11495
mp 9430 11479 11496
mp 11452 1377 11497
intro 11498
* 8010 112
s 11500
* 11454 11501
= 11384 11502
imp 11503 89
all 11504
imp 11505 89
subst 2593 1 127 1377 2613
* 846 747
s 11508
* 11509 1
= 11510 5
imp 11511 89
all 11512
imp 11513 89
* 11414 9094
= 1 11448
* 9396 1
* 1 9396
= 11517 11518
spec 66 9094 1377
spec 11519 11414 11520
refl 11415
law 11522
subst 11516 11415 11515 11521 11523
* 6948 1
= 11525 11370
imp 11526 89
all 11527
imp 11528 89
= 11510 11501
imp 11530 89
all 11531
imp 11532 89
* 11501 5
= 11510 11534
imp 11535 89
all 11536
imp 11537 89
imp 11533 11538
* 1400 780
s 11540
* 11541 1
= 11542 17
imp 11543 89
all 11544
imp 11545 89
= 11542 69
imp 11547 89
all 11548
imp 11549 89
imp 11546 11550
all 11551
spec 322 6919 1377
spec 11552 11414 11553
spec 11539 9094 11554
* 6919 17
= 11556 11414
spec 11527 17 1377
mp 11557 11558 1377
intro 11559
mp 11529 11555 11560
subst 11514 11515 11415 11524 11561
subst 11506 127 1 11507 11562
mp 11452 1377 11563
intro 11564
mp 11447 11499 11565
intro 11566
dne 11567
subst 11413 11415 11419 11445 11568
intro 11569
gen 11570
mp 11405 11408 11571
intro 11572
mp 11395 1377 11573
intro 11574
gen 11575
mp 11301 1377 11576
intro 11577
dne 11578
mp 11379 1377 11579
intro 11580
gen 11581
mp 11304 11364 11582
intro 11583
dne 11584
mp 11297 1377 11585
intro 11586
gen 11587
mp 11216 11282 11588
intro 11589
dne 11590
intro 11591
intro 11592
gen 11593
mp 11231 11278 11594
mp 11219 11223 11595
intro 11596
intro 11597
gen 11598
gen 11599
mp 500 11212 11600
intro 11601
s 148
* 17 11603
+ 11604 5
* 112 11605
s 11606
= 11607 1
* 17 17
* 5 11609
* 1 11610
+ 5870 10308
+ 11611 11612
+ 51 11613
s 406
* 11615 11603
= 1 11616
= 11616 1
+ 51 10308
+ 51 5870
* 11619 11620
+ 51 10287
+ 51 10285
* 11622 11623
= 11624 1
+ 11611 10308
+ 11620 11626
* 5 10289
+ 11628 10287
+ 11623 11629
= 11630 1
+ 5870 11626
+ 51 11632
+ 10285 11629
+ 51 11634
= 11635 289
+ 11628 1
+ 10285 11637
+ 10285 1
+ 11628 11639
= 11638 11640
+ 2862 8
+ 2862 1
+ 5 11643
= 11642 11644
all 11645
spec 34 5870 1377
spec 11646 11611 11647
spec 11641 10308 11648
refl 11633
law 11650
subst 11636 11632 11613 11649 11651
+ 11623 1
+ 51 11639
= 11653 11654
+ 2109 1
= 11656 11118
all 11657
spec 23 51 1377
spec 11658 5870 11659
spec 11655 11626 11660
subst 11631 11633 11614 11652 11661
* 51 11620
* 10308 11620
+ 11663 11664
* 51 11623
* 10287 11623
+ 11666 11667
= 11668 1
+ 11620 11664
+ 11623 11667
= 11671 11653
= 11667 1
+ 10308 11611
+ 10287 1
+ 1 10287
= 11675 11676
spec 15 10308 1377
spec 11677 11611 11678
* 10308 5870
+ 10592 11680
* 10287 51
* 10287 10285
+ 11682 11683
= 11684 1
+ 10308 11680
+ 10287 11683
= 11687 11675
= 11683 1
* 1 11609
* 5 11690
* 5 1302
* 17 11692
= 11693 1
* 64 11609
spec 10601 11609 10602
* 59 11609
* 69 1302
* 1 1302
= 11698 11699
= 70 5870
spec 66 5 1377
spec 11701 1 11702
refl 11697
law 11704
subst 11700 59 64 11703 11705
= 1 11698
* 148 1
* 112 59
= 11708 11709
all 11710
spec 86 5 1377
spec 11711 1 11712
spec 84 11609 11713
subst 11707 11697 11691 11714 11705
subst 11694 11697 11695 11706 11715
subst 11694 11695 11611 11696 11716
* 17 5870
* 5 11718
* 112 10285
* 17 11720
= 11721 70
= 11720 1
* 5870 17
* 10285 1
* 5 311
= 11725 11726
spec 85 17 4459
spec 11727 17 11728
* 70 17
* 148 112
= 11731 1023
= 311 1023
spec 66 17 1377
spec 11733 1 11734
refl 11730
law 11736
subst 11732 70 5870 11735 11737
= 1 11731
spec 10531 1 10532
spec 11710 17 11740
subst 11739 11730 11718 11741 11737
subst 11723 11730 11724 11738 11742
subst 11723 11724 11690 11729 11743
refl 11719
law 11745
subst 11722 11718 11690 11744 11746
* 17 311
= 10619 11748
spec 11711 17 11712
spec 11749 5870 11750
subst 11689 11719 11691 11747 11751
subst 11689 11691 11611 11717 11752
refl 11686
law 11754
subst 11688 11680 11611 11753 11755
+ 1 11683
= 11684 11757
spec 53 10308 1377
refl 11681
law 11760
subst 11758 10592 10308 11759 11761
subst 11685 11686 11674 11756 11762
* 10287 289
+ 11682 10619
= 11764 11765
* 2439 8
* 2439 5
+ 11768 10528
= 11767 11769
all 11770
spec 74 10308 1377
spec 11771 51 11772
spec 11766 5870 11773
subst 11673 11681 11674 11763 11774
subst 11673 11674 11626 11679 11775
refl 11670
law 11777
subst 11672 11664 11626 11776 11778
+ 1 11667
= 11668 11780
= 11666 1
* 51 51
* 51 5870
+ 11783 11784
* 51 10285
+ 11783 11786
= 11787 1
+ 51 11784
+ 51 11786
= 11790 289
spec 56 5870 1377
refl 11789
law 11793
subst 11791 11784 5870 11792 11794
+ 1 11786
= 11787 11796
spec 56 51 1377
refl 11785
law 11799
subst 11797 11783 51 11798 11800
subst 11788 11789 11620 11795 11801
* 51 289
+ 11783 55
= 11803 11804
spec 11087 51 11088
spec 11805 5870 11806
subst 11782 11785 11620 11802 11807
refl 11665
law 11809
subst 11781 11663 11620 11808 11810
subst 11669 11670 11627 11779 11811
* 11622 1
+ 55 10619
= 11813 11814
spec 2113 10308 2114
spec 11815 11620 11816
subst 11625 11665 11627 11812 11817
subst 11625 11627 11614 11662 11818
* 11619 459
* 11622 11603
= 11821 11813
= 11603 1
+ 5870 51
+ 1 10285
= 11639 11825
spec 15 5870 1377
spec 11826 51 11827
s 5870
+ 10285 51
= 1 11830
= 11830 1
+ 5870 0
s 11833
+ 10285 0
s 11835
= 11836 193
add0 5870
law 11838
refl 11834
law 11840
subst 11837 11833 5870 11839 11841
addS 5870 0
law 11843
subst 11832 11834 11829 11842 11844
refl 11824
law 11846
subst 11831 11824 11829 11845 11847
= 11603 193
refl 459
law 11850
subst 11849 70 5870 11735 11851
subst 11823 11829 11824 11848 11852
subst 11823 11824 11620 11828 11853
refl 11820
law 11855
subst 11822 459 11620 11854 11856
* 1 11603
= 11616 11858
= 11615 1
+ 10308 51
spec 11677 51 11678
s 10308
+ 10287 51
= 1 11864
= 11864 1
+ 10308 0
s 11867
+ 10287 0
s 11869
= 11870 193
add0 10308
law 11872
refl 11868
law 11874
subst 11871 11867 10308 11873 11875
addS 10308 0
law 11877
subst 11866 11868 11863 11876 11878
refl 11861
law 11880
subst 11865 11861 11863 11879 11881
= 11615 193
spec 11733 5 11734
refl 464
law 11885
subst 11883 69 10308 11884 11886
subst 11860 11863 11861 11882 11887
subst 11860 11861 11619 11862 11888
refl 465
law 11890
subst 11859 464 11619 11889 11891
subst 11618 11820 11621 11857 11892
subst 11618 11621 11614 11819 11893
subst 11617 465 11614 11894 11891
+ 11613 51
+ 10285 10287
+ 11628 11897
+ 11898 51
= 11899 1
+ 51 11612
+ 11611 11901
+ 11628 289
+ 51 11637
= 11903 11904
* 17 10312
+ 11906 8
+ 11906 1
+ 5 11908
= 11907 11909
all 11910
spec 34 11611 1377
spec 11911 51 11912
spec 11905 11612 11913
+ 11612 51
+ 11611 11915
+ 11897 51
+ 11628 11917
= 11918 11637
= 11917 1
+ 5870 11619
+ 10285 289
= 11922 11654
spec 11646 51 11647
spec 11923 10308 11924
+ 5870 11861
+ 10285 11864
= 11927 11639
refl 11926
law 11929
subst 11928 11861 11619 11862 11930
+ 11897 1
+ 10285 11675
= 11932 11933
+ 2862 5
+ 11935 1
= 11936 11642
all 11937
spec 23 5870 1377
spec 11938 10308 11939
spec 11934 51 11940
subst 11920 11926 11921 11931 11941
subst 11920 11921 11901 11925 11942
refl 11916
law 11944
subst 11919 11915 11901 11943 11945
+ 11898 1
+ 11628 11932
= 11947 11948
+ 11906 5
+ 11950 1
= 11951 11907
all 11952
spec 23 11611 1377
spec 11953 11612 11954
spec 11949 51 11955
subst 11900 11916 11902 11946 11956
subst 11900 11902 11614 11914 11957
s 11613
= 1 11899
+ 11613 0
s 11961
+ 11898 0
s 11963
= 11964 193
add0 11613
law 11966
refl 11962
law 11968
subst 11965 11961 11613 11967 11969
addS 11613 0
law 11971
subst 11900 11962 11959 11970 11972
refl 11896
law 11974
subst 11960 11896 11959 11973 11975
= 11607 193
= 11606 1
* 1 10308
+ 11979 5
+ 1 11980
* 17 11981
* 5 10287
+ 11983 17
+ 5 11984
* 112 11985
= 11986 1
* 17 11980
+ 70 11988
* 112 11984
+ 148 11990
= 11991 1
+ 5870 11988
+ 10285 11990
= 11994 11639
= 11990 1
* 17 11979
+ 11997 69
* 112 11983
+ 11999 406
= 12000 1
+ 11611 69
+ 11628 406
= 12003 11637
refl 12002
law 12005
subst 12004 69 10308 11884 12006
+ 1 406
= 12000 12008
= 11999 1
* 17 10308
* 1 12011
* 5 10981
= 12013 59
= 10981 1
* 10308 17
spec 11749 17 11750
* 69 17
= 10987 1023
refl 12018
law 12020
subst 12019 69 10308 11884 12021
= 1 10987
* 406 1
* 112 70
= 12024 12025
spec 10531 5 10532
spec 12026 17 12027
subst 12023 12018 12011 12028 12021
subst 12015 12018 12016 12022 12029
subst 12015 12016 11610 12017 12030
refl 12012
law 12032
subst 12014 12011 11610 12031 12033
* 5870 10308
spec 11727 10308 11728
* 70 10308
* 148 10287
= 12038 10288
refl 12037
law 12040
subst 12039 70 5870 11735 12041
= 1 12038
spec 11710 10308 11740
subst 12043 12037 11997 12044 12041
subst 12010 12037 12035 12042 12045
subst 12010 12035 12012 12036 12046
subst 12010 12012 11611 12034 12047
refl 11998
law 12049
subst 12009 11997 11611 12048 12050
subst 12001 12002 11626 12007 12051
+ 11983 1
* 112 12053
+ 11999 311
= 12054 12055
spec 10501 11979 10502
spec 12056 5 12057
subst 11996 11998 11626 12052 12058
refl 11993
law 12060
subst 11995 11988 11626 12059 12061
+ 1 11990
= 11991 12063
refl 11989
law 12065
subst 12064 70 5870 11735 12066
subst 11992 11993 11632 12062 12067
spec 10501 1 10502
spec 9694 11980 12069
subst 11987 11989 11632 12068 12070
subst 11987 11632 11613 11649 12071
= 11606 311
= 11605 1
+ 11980 1
+ 11984 5
= 12076 1
+ 11979 13
+ 11983 8
+ 5 12053
= 12079 12080
* 17 2439
+ 12082 8
+ 12082 1
+ 5 12084
= 12083 12085
all 12086
spec 34 11979 1377
spec 12087 1 12088
spec 12081 5 12089
+ 11979 8
+ 11983 18
= 12092 12053
refl 12091
law 12094
subst 12093 8 13 9877 12095
+ 11984 1
+ 11983 25
= 12097 12098
+ 12082 5
+ 12100 1
= 12101 12083
all 12102
spec 23 11979 1377
spec 12103 5 12104
spec 12099 1 12105
subst 12077 12091 12078 12096 12106
subst 12077 12078 11981 12090 12107
= 11605 13
= 11604 1
* 5 11620
* 17 11623
= 12112 1
+ 5 11979
spec 9004 11979 9005
* 5 5870
+ 9678 12116
* 17 10285
+ 9681 12118
= 12119 1
+ 5 12116
+ 17 12118
= 12122 25
= 12118 1
* 64 17
spec 10601 17 10602
* 59 17
* 69 112
= 12128 1023
refl 12127
law 12130
subst 12129 59 64 11703 12131
= 1 12128
spec 84 17 11713
subst 12133 12127 12116 12134 12131
subst 12124 12127 12125 12132 12135
subst 12124 12125 11979 12126 12136
refl 12121
law 12138
subst 12123 12116 11979 12137 12139
+ 1 12118
= 12119 12141
refl 12117
law 12143
subst 12142 9678 5 4264 12144
subst 12120 12121 12114 12140 12145
spec 9710 5870 9711
subst 12113 12117 12114 12146 12147
subst 12113 12114 11980 12115 12148
= 11604 70
refl 460
law 12151
subst 12150 459 11620 11854 12152
subst 12110 12111 11980 12149 12153
refl 461
law 12155
subst 12109 460 11980 12154 12156
subst 12074 12075 11981 12108 12157
refl 462
law 12159
subst 12073 461 11981 12158 12160
subst 11978 11982 11613 12072 12161
refl 463
law 12163
subst 11977 462 11613 12162 12164
subst 11608 11959 11896 11976 12165
subst 11608 11896 11614 11958 12166
subst 11608 11614 465 11895 12167
gen 12168
gen 12169
gen 12170
mp 469 11602 12171
intro 12172
* 6289 5
* 6919 1
s 12175
= 12174 12176
imp 12177 89
all 12178
imp 12179 89
imp 12180 89
all 12181
imp 12182 89
= 58 252
imp 12184 89
all 12185
spec 7707 193 1377
spec 293 1 1377
mp 293 12187 12188
= 113 127
imp 12190 89
all 12191
imp 12192 89
imp 692 186
imp 7558 12194
spec 11264 17 11265
spec 12195 112 12196
+ 193 5
= 12198 17
spec 478 5 1377
+ 6 17
= 12201 1
+ 51 13
+ 168 5
= 1 12204
= 12204 1
+ 2867 5
= 12207 1
+ 51 18
= 12209 289
refl 11118
law 12211
subst 12210 8 13 9877 12212
+ 2867 1
+ 51 25
= 12214 12215
spec 11658 5 11659
spec 12216 1 12217
subst 12208 11118 12203 12213 12218
= 12204 13
= 168 1
spec 9004 51 9005
= 1 1815
= 1815 1
+ 5 0
s 12225
= 2920 193
add0 5
law 12228
refl 12226
law 12230
subst 12227 12225 5 12229 12231
addS 5 0
law 12233
subst 12224 12226 6 12232 12234
refl 1376
law 12236
subst 12223 1376 6 12235 12237
subst 12221 1376 2109 12222 12238
refl 7
law 12240
subst 12220 6 2109 12239 12241
subst 12206 11656 12203 12219 12242
subst 12205 7 12203 12243 12241
+ 289 5
spec 11658 1 11659
spec 11657 5 12246
= 12201 42
= 6 1
spec 15 1 1377
spec 14 51 12250
= 1 1376
= 1376 1
+ 1 0
s 12254
= 12226 193
add0 1
law 12257
refl 12255
law 12259
subst 12256 12254 1 12258 12260
addS 1 0
law 12262
subst 12253 12255 193 12261 12263
refl 2053
law 12265
subst 12252 2053 193 12264 12266
subst 12249 2053 289 12251 12267
refl 12198
law 12269
subst 12248 193 289 12268 12270
subst 12202 12245 12203 12247 12271
subst 12202 12203 7 12244 12272
subst 12202 7 17 1377 12273
mp 12199 12200 12274
intro 12275
mp 480 12197 12276
mp 12193 12277 1377
mp 9026 12189 12278
* 7857 5
s 11525
= 12280 12281
imp 12282 89
all 12283
imp 12284 89
imp 12285 89
all 12286
imp 12287 89
* 6289 1
* 6288 6288
* 6288 12290
s 12291
= 12289 12292
imp 12293 89
all 12294
= 289 6288
imp 12296 89
all 12297
imp 12298 89
spec 404 437 1377
= 289 625
imp 12301 89
all 12302
imp 12303 89
imp 302 12304
imp 9200 12305
spec 309 168 1377
spec 12306 252 12307
mp 9196 12308 9231
mp 1576 12309 1377
mp 12299 12300 12310
* 620 747
s 12312
* 12313 5
s 11510
= 12314 12315
imp 12316 89
all 12317
imp 12318 89
imp 12319 89
all 12320
imp 12321 89
* 618 17
* 618 7856
* 12323 12324
+ 12325 5
* 7857 12326
= 12327 12281
imp 12328 89
all 12329
imp 12330 89
* 356 6288
* 2025 12332
+ 12333 1
spec 12320 12334 1377
* 6289 12334
* 6919 12333
s 12337
= 12336 12338
spec 12329 12333 1377
= 12327 1
* 6289 12333
+ 12342 12289
* 7857 12325
+ 12344 12280
= 12345 1
+ 12342 12292
* 7856 7856
* 7856 12348
s 12349
+ 12344 12350
= 12351 1
* 570 12333
s 12353
+ 12342 12354
* 6857 12325
s 12356
+ 12344 12357
= 12358 1
+ 6289 570
* 12360 12333
s 12361
+ 7857 6857
* 12363 12325
s 12364
* 1 12325
s 12366
= 12365 12367
= 1 6948
= 6948 1
+ 356 168
* 12371 569
s 12372
+ 618 356
* 12374 576
s 12375
= 12376 1
+ 6288 570
s 12378
= 1 12363
+ 7857 1
+ 7856 1
s 12382
= 12381 12383
spec 11 6288 1377
spec 12384 570 12385
refl 12360
law 12387
subst 12380 12360 12379 12386 12388
= 12376 193
* 12374 1
+ 628 361
= 12391 12392
+ 620 5
* 12394 1
+ 8458 59
= 12395 12396
all 12397
spec 80 356 1377
spec 12398 168 12399
spec 12393 569 12400
refl 12373
law 12402
subst 12390 12372 12378 12401 12403
subst 12377 12379 12360 12389 12404
s 4353
= 6948 12406
+ 356 17
s 12408
= 1 12374
addS 356 17
law 12411
refl 12371
law 12413
subst 12410 12371 12409 12412 12414
= 620 193
+ 618 112
= 1 12417
refl 12408
law 12419
subst 12418 12408 127 1377 12420
refl 618
law 12422
subst 12416 127 12408 12421 12423
subst 9846 12409 12371 12415 12424
refl 6919
law 12426
subst 12407 618 12371 12425 12427
subst 12370 12373 12360 12405 12428
subst 12369 6919 12360 12429 12427
refl 12362
law 12431
subst 12368 12360 6919 12430 12432
+ 12342 12353
s 12434
+ 12344 12356
s 12436
= 12437 193
= 1 12364
* 12363 1
* 7857 1
* 6857 1
+ 12441 12442
= 12440 12443
+ 12313 5
* 12445 1
* 12313 1
+ 12447 59
= 12446 12448
all 12449
spec 80 6289 1377
spec 12450 570 12451
spec 12444 12333 12452
refl 12361
law 12454
subst 12439 12361 12434 12453 12455
refl 12435
law 12457
subst 12438 12434 12361 12456 12458
addS 12342 12353
law 12460
subst 12359 12435 12362 12459 12461
subst 12359 12362 12338 12433 12462
+ 12344 193
= 12351 12464
= 1 12356
= 12356 1
* 168 2025
* 569 12332
* 12468 12469
* 576 12324
* 1 12471
= 12472 12349
* 356 12323
= 1 12474
= 12474 1
* 168 5
* 356 12477
* 356 17
* 618 12479
= 12480 628
refl 12478
law 12482
subst 12481 12477 569 1377 12483
+ 11983 10285
+ 10308 12485
+ 5 12486
= 1 12480
= 12480 1
+ 5 10308
* 2869 12490
* 4556 10291
= 12492 1
+ 12490 12485
+ 10291 1
+ 17 11675
= 12495 12496
spec 9584 10308 9585
spec 12497 12485 12498
* 51 12490
* 112 12490
+ 12500 12501
* 51 10291
* 127 10291
+ 12503 12504
= 12505 1
+ 12490 12501
+ 10291 12504
= 12508 12495
= 12504 1
+ 10285 11983
+ 1 2862
= 11643 12512
spec 15 10285 1377
spec 12513 11983 12514
* 112 10308
+ 148 12516
* 127 10287
+ 146 12518
= 12519 1
+ 10285 12516
+ 2862 12518
= 12522 11643
= 12518 1
* 5 406
* 17 3021
= 12526 70
refl 12525
law 12528
subst 12527 406 10287 10688 12529
* 10285 17
* 2862 1
* 17 3668
= 12532 12533
spec 11711 112 11712
spec 12534 17 12535
* 148 17
* 146 112
= 12538 1023
refl 12537
law 12540
subst 12539 148 10285 11016 12541
= 1 12538
* 146 1
* 127 70
= 12544 12545
spec 4477 5 4478
spec 12546 17 12547
subst 12543 12537 12516 12548 12541
subst 12524 12537 12531 12542 12549
subst 12524 12531 12525 12536 12550
subst 12524 12525 11983 12530 12551
refl 12521
law 12553
subst 12523 12516 11983 12552 12554
+ 1 12518
= 12519 12556
refl 12517
law 12558
subst 12557 148 10285 11016 12559
subst 12520 12521 12511 12555 12560
* 127 25
+ 146 3668
= 12562 12563
* 252 8
+ 4473 2885
= 12565 12566
all 12567
spec 74 112 1377
spec 12568 5 12569
spec 12564 10308 12570
subst 12510 12517 12511 12561 12571
subst 12510 12511 12485 12515 12572
refl 12507
law 12574
subst 12509 12501 12485 12573 12575
+ 1 12504
= 12505 12577
= 12503 1
* 51 10308
+ 218 12580
+ 2088 11062
= 12582 1
+ 5 12580
+ 17 11062
= 12585 25
spec 56 10308 1377
refl 12584
law 12588
subst 12586 12580 10308 12587 12589
+ 1 11062
= 12582 12591
refl 12581
law 12593
subst 12592 218 5 11076 12594
subst 12583 12584 12490 12590 12595
spec 11083 10308 11089
subst 12579 12581 12490 12596 12597
refl 12502
law 12599
subst 12578 12500 12490 12598 12600
subst 12506 12507 12494 12576 12601
spec 11183 12490 11184
subst 12493 12502 12494 12602 12603
subst 12493 12494 12487 12499 12604
* 2869 12477
* 4556 12479
= 12607 11181
= 12479 1
* 2867 5
* 2869 17
= 12611 1
+ 218 69
+ 2088 406
= 12614 1
+ 5 69
+ 17 406
= 12617 25
refl 12616
law 12619
subst 12618 69 10308 11884 12620
= 12614 12008
refl 12613
law 12623
subst 12622 218 5 11076 12624
subst 12615 12616 12490 12621 12625
= 11163 11166
spec 2113 17 2114
spec 12627 5 12628
subst 12612 12613 12490 12626 12629
= 12479 5870
refl 12477
law 12632
subst 12631 168 2867 2933 12633
subst 12609 12610 12490 12630 12634
refl 12606
law 12636
subst 12608 12477 12490 12635 12637
* 1 12479
= 12480 12639
subst 12640 356 2869 10662 12483
subst 12489 12606 12491 12638 12641
subst 12489 12491 12487 12605 12642
subst 12488 12478 12487 12643 12483
+ 5 10285
* 2867 12645
+ 17 2862
* 2869 12647
= 12648 1
+ 10308 11983
+ 12645 12650
+ 10287 12082
+ 12647 12652
= 12653 1
+ 10285 12650
+ 5 12655
+ 2862 12652
+ 17 12657
= 12658 25
= 12657 1
+ 10308 12511
+ 2862 12082
+ 10287 12662
= 12663 11675
refl 12661
law 12665
subst 12664 12511 12485 12515 12666
+ 2862 11675
+ 10287 11643
= 12668 12669
+ 854 8
+ 854 1
+ 5 12672
= 12671 12673
all 12674
spec 34 10285 1377
spec 12675 10308 12676
spec 12670 11983 12677
subst 12660 12661 12486 12667 12678
refl 12656
law 12680
subst 12659 12655 12486 12679 12681
+ 12647 1
+ 17 11643
= 12683 12684
spec 9584 10285 9585
spec 12685 12650 12686
subst 12654 12656 12487 12682 12687
* 51 12645
* 17 12645
+ 12689 12690
* 51 12647
* 112 12647
+ 12692 12693
= 12694 1
+ 12645 12690
+ 12647 12693
= 12697 12683
= 12693 1
+ 69 12118
* 112 2862
+ 406 12701
= 12702 1
+ 10308 12118
+ 10287 12701
= 12705 11675
= 12701 1
* 10308 112
spec 11749 112 11750
* 406 127
= 12710 2699
refl 12128
law 12712
subst 12711 69 10308 11884 12713
= 1 12710
spec 12026 112 12027
subst 12715 12128 12118 12716 12713
subst 12707 12128 12708 12714 12717
subst 12707 12708 11983 12709 12718
refl 12704
law 12720
subst 12706 12118 11983 12719 12721
+ 1 12701
= 12702 12723
refl 12700
law 12725
subst 12724 69 10308 11884 12726
subst 12703 12704 12650 12722 12727
* 112 25
+ 406 311
= 12729 12730
spec 10501 5 10502
spec 12731 10285 12732
subst 12699 12700 12650 12728 12733
refl 12696
law 12735
subst 12698 12690 12650 12734 12736
+ 1 12693
= 12694 12738
= 12692 1
+ 218 11786
* 51 2862
+ 2088 12742
= 12743 1
+ 5 11786
+ 17 12742
= 12746 25
spec 56 10285 1377
refl 12745
law 12749
subst 12747 11786 10285 12748 12750
+ 1 12742
= 12743 12752
refl 12741
law 12754
subst 12753 218 5 11076 12755
subst 12744 12745 12645 12751 12756
spec 11083 10285 11089
subst 12740 12741 12645 12757 12758
refl 12691
law 12760
subst 12739 12689 12645 12759 12761
subst 12695 12696 12651 12737 12762
spec 12627 12645 12628
subst 12649 12691 12651 12763 12764
subst 12649 12651 12487 12688 12765
* 2867 2025
* 2869 12323
= 12768 11163
= 12323 1
* 2869 5
* 4556 17
= 12772 1
+ 218 148
+ 2088 146
= 12775 1
+ 5 148
+ 17 146
= 12778 25
refl 12777
law 12780
subst 12779 148 10285 11016 12781
+ 1 146
= 12775 12783
refl 12774
law 12785
subst 12784 218 5 11076 12786
subst 12776 12777 12645 12782 12787
spec 11183 5 11184
subst 12773 12774 12645 12788 12789
= 12323 5870
refl 2025
law 12792
subst 12791 356 2869 10662 12793
subst 12770 12771 12645 12790 12794
refl 12767
law 12796
subst 12769 2025 12645 12795 12797
* 1 12323
= 12474 12799
refl 12468
law 12801
subst 12800 168 2867 2933 12802
subst 12476 12767 12646 12798 12803
subst 12476 12646 12487 12766 12804
subst 12476 12487 12478 12644 12805
subst 12476 12478 6288 12484 12806
subst 12475 12468 6288 12807 12802
* 7856 1
= 12809 12349
= 1 12471
= 12471 1
* 569 356
* 12813 6288
* 576 618
* 12815 7856
* 1 7856
= 12816 12817
* 576 1
= 12819 4353
spec 66 569 1377
spec 12820 356 12821
refl 12814
law 12823
subst 12818 12813 6288 12822 12824
= 1 12816
* 12815 1
* 576 628
= 12827 12828
* 747 5
* 12830 1
* 747 59
= 12831 12832
all 12833
spec 86 569 1377
spec 12834 356 12835
spec 12829 6288 12836
subst 12826 12814 12469 12837 12824
subst 12812 12814 12290 12825 12838
refl 12469
law 12840
subst 12811 12469 12290 12839 12841
refl 12291
law 12843
subst 12810 12290 12469 12842 12844
subst 12473 6288 12468 12808 12845
* 12323 1
* 6857 12847
* 12474 12819
= 12848 12849
* 6903 59
* 747 1
* 625 12852
= 12851 12853
all 12854
* 5179 59
* 996 70
= 12856 12857
all 12858
all 12859
spec 412 168 1377
spec 12860 569 12861
spec 12855 2025 12862
spec 12850 12332 12863
subst 12467 12470 12291 12846 12864
refl 12353
law 12866
subst 12466 12353 12291 12865 12867
refl 12347
law 12869
subst 12465 12291 12353 12868 12870
subst 12352 12355 12338 12463 12871
+ 12344 1
= 12345 12873
refl 12343
law 12875
subst 12874 12289 12292 1377 12876
subst 12346 12347 12338 12872 12877
+ 12325 1
* 7857 12879
+ 12344 12441
= 12880 12881
* 12313 8
+ 12314 12447
= 12883 12884
all 12885
spec 74 6289 1377
spec 12886 12333 12887
spec 12882 1 12888
subst 12341 12343 12338 12878 12889
mp 12339 12340 12890
intro 12891
mp 12331 12335 12892
intro 12893
mp 12322 1377 12894
intro 12895
gen 12896
mp 12295 12311 12897
intro 12898
dne 12899
mp 12288 1377 12900
intro 12901
gen 12902
mp 12186 12279 12903
intro 12904
dne 12905
mp 12183 1377 12906
intro 12907
gen 12908
mp 435 1377 12909
intro 12910
dne 12911
intro 12912
intro 12913
intro 12914
intro 12915
gen 12916
gen 12917
gen 12918
gen 12919
mp 458 12173 12920
intro 12921
* 3021 69
= 12923 1
* 112 83
* 112 69
* 127 12926
= 12927 1
* 112 10600
* 146 148
= 1 12930
spec 12546 70 12547
refl 408
law 12933
subst 12931 408 12929 12932 12934
= 12927 3668
= 12926 1
* 17 148
= 1 12938
= 12938 1
= 12938 70
refl 10600
law 12942
subst 12941 70 5870 11735 12943
subst 12940 12116 11979 12137 12944
subst 12939 10600 11979 12945 12943
* 17 64
= 12516 1
* 1 69
= 12525 59
refl 12949
law 12951
subst 12950 69 10308 11884 12952
* 5870 5
spec 11727 5 11728
* 70 5
= 12537 5870
refl 12956
law 12958
subst 12957 70 5870 11735 12959
= 1 12537
spec 11710 5 11740
subst 12961 12956 12947 12962 12959
subst 12948 12956 12954 12960 12963
subst 12948 12954 12949 12955 12964
subst 12948 12949 11979 12953 12965
= 12926 311
refl 83
law 12968
subst 12967 59 64 11703 12969
subst 12937 12947 11979 12966 12970
subst 12937 11979 10600 12946 12971
refl 12925
law 12973
subst 12936 83 10600 12972 12974
subst 12928 12929 408 12935 12975
spec 10996 59 10997
subst 12924 12925 408 12976 12977
gen 12978
gen 12979
gen 12980
gen 12981
mp 413 12922 12982
intro 12983
spec 395 1 1377
mp 302 12985 1377
* 168 1
* 17 11609
s 12988
= 12987 12989
imp 12990 89
all 12991
imp 12992 89
s 59
* 6 12994
= 12995 399
spec 12991 12994 1377
s 64
* 193 12998
* 1 1
* 1 13000
s 13001
= 12999 13002
subst 2824 5 193 1377 2826
* 6 5
s 13005
* 6535 13006
= 13007 1
+ 13000 13001
+ 13000 13009
+ 13000 13010
+ 1 13011
+ 1 13012
+ 1 13013
+ 51 13014
+ 51 13015
* 193 193
* 193 13017
s 13018
* 6 6
* 6 13020
s 13021
= 1 13022
= 13022 1
+ 13015 51
+ 397 398
+ 397 13026
+ 397 13027
+ 5 13028
+ 5 13029
+ 5 13030
+ 51 13031
+ 13032 51
= 13033 1
+ 13014 51
+ 51 13035
+ 13031 51
+ 51 13037
= 13038 289
= 13037 1
+ 51 13013
+ 1 13041
spec 11119 13013 11121
+ 13013 51
+ 1 13044
+ 13030 51
+ 5 13046
= 13047 8
= 13046 1
+ 51 13012
+ 1 13050
spec 11119 13012 11121
+ 13012 51
+ 1 13053
+ 13029 51
+ 5 13055
= 13056 8
= 13055 1
+ 51 13011
+ 1 13059
spec 11119 13011 11121
+ 13011 51
+ 1 13062
+ 13028 51
+ 5 13064
= 13065 8
= 13064 1
+ 51 13010
+ 13000 13068
+ 397 289
+ 397 1
+ 51 13071
= 13070 13072
+ 11609 8
+ 11609 1
+ 5 13075
= 13074 13076
all 13077
spec 34 13000 1377
spec 13078 51 13079
spec 13073 13010 13080
+ 13010 51
+ 13000 13082
+ 13027 51
+ 397 13084
= 13085 13071
= 13084 1
+ 51 13009
+ 13000 13088
spec 13073 13009 13080
+ 13009 51
+ 13000 13091
+ 13026 51
+ 397 13093
= 13094 13071
= 13093 1
+ 51 13001
+ 13000 13097
spec 13073 13001 13080
+ 13001 51
+ 13000 13100
+ 398 51
+ 397 13102
= 13103 13071
+ 398 1
+ 1 398
= 13105 13106
spec 15 13001 1377
spec 13107 51 13108
refl 13101
law 13110
subst 13104 13100 13097 13109 13111
+ 13026 1
+ 397 13105
= 13113 13114
+ 11609 5
+ 13116 1
= 13117 13074
all 13118
spec 23 13000 1377
spec 13119 13001 13120
spec 13115 51 13121
subst 13096 13101 13098 13112 13122
subst 13096 13098 13088 13099 13123
refl 13092
law 13125
subst 13095 13091 13088 13124 13126
+ 13027 1
+ 397 13113
= 13128 13129
spec 13119 13009 13120
spec 13130 51 13131
subst 13087 13092 13089 13127 13132
subst 13087 13089 13068 13090 13133
refl 13083
law 13135
subst 13086 13082 13068 13134 13136
+ 13028 1
+ 397 13128
= 13138 13139
spec 13119 13010 13120
spec 13140 51 13141
subst 13067 13083 13069 13137 13142
subst 13067 13069 13059 13081 13143
refl 13063
law 13145
subst 13066 13062 13059 13144 13146
+ 13029 1
+ 5 13138
= 13148 13149
spec 22 13011 9627
spec 13150 51 13151
subst 13058 13063 13060 13147 13152
subst 13058 13060 13050 13061 13153
refl 13054
law 13155
subst 13057 13053 13050 13154 13156
+ 13030 1
+ 5 13148
= 13158 13159
spec 22 13012 9627
spec 13160 51 13161
subst 13049 13054 13051 13157 13162
subst 13049 13051 13041 13052 13163
refl 13045
law 13165
subst 13048 13044 13041 13164 13166
+ 13031 1
+ 5 13158
= 13168 13169
spec 22 13013 9627
spec 13170 51 13171
subst 13040 13045 13042 13167 13172
subst 13040 13042 13015 13043 13173
refl 13036
law 13175
subst 13039 13035 13015 13174 13176
+ 13032 1
+ 51 13168
= 13178 13179
spec 11658 13014 11659
spec 13180 51 13181
subst 13034 13036 13016 13177 13182
s 13015
= 1 13033
+ 13015 0
s 13186
+ 13032 0
s 13188
= 13189 193
add0 13015
law 13191
refl 13187
law 13193
subst 13190 13186 13015 13192 13194
addS 13015 0
law 13196
subst 13034 13187 13184 13195 13197
refl 13025
law 13199
subst 13185 13025 13184 13198 13200
= 13022 193
= 13021 1
+ 1 13000
+ 1 13204
+ 51 13205
* 289 13206
+ 5 397
+ 5 13208
+ 51 13209
* 2109 13210
= 13211 1
+ 1 13010
+ 13206 13213
+ 5 13027
+ 13210 13215
= 13216 1
+ 13205 13213
+ 51 13218
+ 13209 13215
+ 51 13220
= 13221 289
= 13220 1
+ 13204 13213
+ 1 13224
+ 13208 13215
+ 5 13226
= 13227 8
= 13226 1
+ 13000 13213
+ 1 13230
+ 397 13215
+ 5 13232
= 13233 8
+ 397 8
+ 5 13071
= 13235 13236
spec 13078 1 13079
spec 13237 13010 13238
refl 13231
law 13240
subst 13234 13230 13012 13239 13241
+ 13208 1
= 13243 13236
spec 22 13000 9627
spec 13244 13213 13245
subst 13229 13231 13013 13242 13246
refl 13225
law 13248
subst 13228 13224 13013 13247 13249
+ 13209 1
+ 5 13243
= 13251 13252
spec 22 13204 9627
spec 13253 13213 13254
subst 13223 13225 13014 13250 13255
refl 13219
law 13257
subst 13222 13218 13014 13256 13258
+ 13210 1
+ 51 13251
= 13260 13261
spec 11658 13205 11659
spec 13262 13213 13263
subst 13217 13219 13015 13259 13264
* 51 13206
* 1 13206
+ 13266 13267
* 51 13210
* 5 13210
+ 13269 13270
= 13271 1
+ 13206 13267
+ 13210 13270
= 13274 13260
= 13270 1
* 1 13205
+ 52 13277
* 5 13209
+ 9678 13279
= 13280 1
+ 1 13277
+ 5 13279
= 13283 8
= 13279 1
* 1 13204
+ 13000 13286
* 5 13208
+ 397 13288
= 13289 13071
* 5 8
+ 397 59
= 13291 13292
spec 73 1 9731
spec 13293 13000 13294
refl 13287
law 13296
subst 13290 13286 13009 13295 13297
spec 13293 13204 13294
subst 13285 13287 13010 13298 13299
refl 13282
law 13301
subst 13284 13277 13010 13300 13302
+ 1 13279
= 13280 13304
refl 13278
law 13306
subst 13305 52 1 9739 13307
subst 13281 13282 13213 13303 13308
spec 9746 13205 9747
subst 13276 13278 13213 13309 13310
refl 13273
law 13312
subst 13275 13267 13213 13311 13313
+ 1 13270
= 13271 13315
= 13269 1
* 51 13205
+ 11783 13318
* 51 13209
+ 11783 13320
= 13321 1
+ 51 13318
+ 51 13320
= 13324 289
= 13320 1
* 51 13204
+ 55 13327
* 51 13208
+ 218 13329
= 13330 1
+ 1 13327
+ 5 13329
= 13333 8
= 13329 1
* 51 13000
+ 55 13336
* 51 397
+ 218 13338
= 13339 1
+ 1 13336
+ 5 13338
= 13342 8
spec 56 13000 1377
refl 13341
law 13345
subst 13343 13336 13000 13344 13346
+ 1 13338
= 13339 13348
refl 13337
law 13350
subst 13349 55 1 3350 13351
subst 13340 13341 13204 13347 13352
spec 11087 1 11088
spec 11086 13000 13354
subst 13335 13337 13204 13353 13355
refl 13332
law 13357
subst 13334 13327 13204 13356 13358
+ 1 13329
= 13330 13360
refl 13328
law 13362
subst 13361 55 1 3350 13363
subst 13331 13332 13205 13359 13364
spec 11086 13204 13354
subst 13326 13328 13205 13365 13366
refl 13323
law 13368
subst 13325 13318 13205 13367 13369
+ 1 13320
= 13321 13371
refl 13319
law 13373
subst 13372 11783 51 11798 13374
subst 13322 13323 13206 13370 13375
spec 11805 13205 11806
subst 13317 13319 13206 13376 13377
refl 13268
law 13379
subst 13316 13266 13206 13378 13380
subst 13272 13273 13214 13314 13381
spec 2113 1 2114
spec 2112 13206 13383
subst 13212 13268 13214 13382 13384
subst 13212 13214 13015 13265 13385
* 289 13017
* 2109 13020
= 13388 2110
= 13020 1
* 289 289
* 2109 2109
= 13392 1
+ 289 13204
spec 11657 13204 12246
* 1 289
+ 11803 13396
* 51 2109
* 5 2109
+ 13398 13399
= 13400 1
+ 289 13396
+ 2109 13399
= 13403 11656
= 13399 1
+ 52 13000
+ 9678 397
+ 1 397
= 13407 13408
refl 13406
law 13410
subst 13409 52 1 9739 13411
spec 9746 1 9747
subst 13405 13406 13204 13412 13413
refl 13402
law 13415
subst 13404 13396 13204 13414 13416
+ 1 13399
= 13400 13418
= 13398 1
+ 11783 218
= 13421 1
+ 51 55
+ 51 218
= 13424 289
refl 13423
law 13426
subst 13425 55 1 3350 13427
+ 1 218
= 13421 13429
refl 11804
law 13431
subst 13430 11783 51 11798 13432
subst 13422 13423 289 13428 13433
spec 11805 1 11806
subst 13420 11804 289 13434 13435
refl 13397
law 13437
subst 13419 11803 289 13436 13438
subst 13401 13402 13394 13417 13439
spec 2112 289 13383
subst 13393 13397 13394 13440 13441
subst 13393 13394 13206 13395 13442
* 289 193
* 2109 6
= 13445 2110
refl 13444
law 13447
subst 13446 193 289 12268 13448
* 1 6
= 13020 13450
refl 13017
law 13452
subst 13451 193 289 12268 13453
subst 13390 13444 13391 13449 13454
subst 13390 13391 13206 13443 13455
refl 13387
law 13457
subst 13389 13017 13206 13456 13458
* 1 13020
= 13021 13460
refl 13018
law 13462
subst 13461 193 289 12268 13463
subst 13203 13387 13207 13459 13464
subst 13203 13207 13015 13386 13465
refl 13019
law 13467
subst 13202 13018 13015 13466 13468
subst 13024 13184 13025 13201 13469
subst 13024 13025 13016 13183 13470
subst 13023 13019 13016 13471 13468
+ 51 289
+ 51 13204
* 13473 13474
+ 51 2109
+ 51 13208
* 13476 13477
= 13478 1
+ 1 13213
+ 51 13480
+ 13474 13481
+ 5 13215
+ 51 13483
+ 13477 13484
= 13485 1
+ 13204 13481
+ 51 13487
+ 13208 13484
+ 51 13489
= 13490 289
= 13489 1
+ 13000 13481
+ 1 13493
+ 397 13484
+ 5 13495
= 13496 8
= 13495 1
+ 13000 13480
+ 51 13499
+ 397 13483
+ 51 13501
= 13502 289
= 13501 1
spec 13237 13213 13238
subst 13504 13231 13013 13242 13505
refl 13500
law 13507
subst 13503 13499 13013 13506 13508
spec 13073 13480 13080
subst 13498 13500 13041 13509 13510
refl 13494
law 13512
subst 13497 13493 13041 13511 13513
spec 13244 13481 13245
subst 13492 13494 13042 13514 13515
subst 13492 13042 13015 13043 13516
refl 13488
law 13518
subst 13491 13487 13015 13517 13519
+ 13477 1
+ 51 13243
= 13521 13522
spec 11658 13204 11659
spec 13523 13481 13524
subst 13486 13488 13016 13520 13525
* 51 13474
* 289 13474
+ 13527 13528
* 51 13477
* 2109 13477
+ 13530 13531
= 13532 1
+ 13474 13528
+ 13477 13531
= 13535 13521
= 13531 1
+ 1 13009
+ 13474 13538
+ 5 13026
+ 13477 13540
= 13541 1
+ 13204 13538
+ 51 13543
+ 13208 13540
+ 51 13545
= 13546 289
= 13545 1
+ 13000 13538
+ 1 13549
+ 397 13540
+ 5 13551
= 13552 8
spec 13237 13009 13238
refl 13550
law 13555
subst 13553 13549 13213 13554 13556
spec 13244 13538 13245
subst 13548 13550 13480 13557 13558
refl 13544
law 13560
subst 13547 13543 13480 13559 13561
spec 13523 13538 13524
subst 13542 13544 13481 13562 13563
* 1 13474
+ 13527 13565
* 5 13477
+ 13530 13567
= 13568 1
+ 13474 13565
+ 13477 13567
= 13571 13521
= 13567 1
+ 52 13286
+ 9678 13288
= 13575 1
+ 1 13286
+ 5 13288
= 13578 8
refl 13577
law 13580
subst 13579 13286 13009 13295 13581
+ 1 13288
= 13575 13583
refl 13574
law 13585
subst 13584 52 1 9739 13586
subst 13576 13577 13538 13582 13587
spec 9746 13204 9747
subst 13573 13574 13538 13588 13589
refl 13570
law 13591
subst 13572 13565 13538 13590 13592
+ 1 13567
= 13568 13594
= 13530 1
+ 11783 13327
+ 11783 13329
= 13598 1
+ 51 13327
+ 51 13329
= 13601 289
refl 13600
law 13603
subst 13602 13327 13204 13356 13604
= 13598 13360
refl 13597
law 13607
subst 13606 11783 51 11798 13608
subst 13599 13600 13474 13605 13609
spec 11805 13204 11806
subst 13596 13597 13474 13610 13611
refl 13566
law 13613
subst 13595 13527 13474 13612 13614
subst 13569 13570 13539 13593 13615
spec 2112 13474 13383
subst 13537 13566 13539 13616 13617
subst 13537 13539 13481 13564 13618
refl 13534
law 13620
subst 13536 13528 13481 13619 13621
+ 1 13531
= 13532 13623
refl 13529
law 13625
subst 13624 13527 13474 13612 13626
subst 13533 13534 13482 13622 13627
* 13476 1
+ 55 2110
= 13629 13630
spec 2113 289 2114
spec 13631 13474 13632
subst 13479 13529 13482 13628 13633
subst 13479 13482 13016 13526 13634
* 193 1
s 13636
* 13473 13637
* 13476 13006
= 13639 13629
= 13006 1
+ 13204 51
+ 13208 51
= 13643 1
+ 51 13000
+ 1 13645
spec 11119 13000 11121
+ 13000 51
+ 1 13648
+ 397 51
+ 5 13650
= 13651 8
= 13071 13408
spec 15 13000 1377
spec 13653 51 13654
refl 13649
law 13656
subst 13652 13648 13645 13655 13657
spec 13244 51 13245
subst 13644 13649 13646 13658 13659
subst 13644 13646 13474 13647 13660
s 13204
= 1 13643
+ 13204 0
s 13664
+ 13208 0
s 13666
= 13667 193
add0 13204
law 13669
refl 13665
law 13671
subst 13668 13664 13204 13670 13672
addS 13204 0
law 13674
subst 13644 13665 13662 13673 13675
refl 13642
law 13677
subst 13663 13642 13662 13676 13678
= 13006 193
= 13005 1
* 289 1
* 2109 5
= 13683 1
+ 55 13000
+ 218 397
= 13686 13408
refl 13685
law 13688
subst 13687 55 1 3350 13689
spec 2112 1 13383
subst 13684 13685 13204 13690 13691
= 13005 64
refl 13636
law 13694
subst 13693 193 289 12268 13695
subst 13681 13682 13204 13692 13696
refl 13637
law 13698
subst 13680 13636 13204 13697 13699
subst 13641 13662 13642 13679 13700
subst 13641 13642 13474 13661 13701
refl 13638
law 13703
subst 13640 13637 13474 13702 13704
* 1 13006
= 13007 13706
s 193
= 6535 1
+ 289 51
+ 2109 51
= 13711 1
+ 51 2053
+ 51 1376
= 13714 289
refl 13713
law 13716
subst 13715 2053 289 12251 13717
spec 11657 51 12246
subst 13712 13713 13473 13718 13719
s 289
= 1 13711
+ 289 0
s 13723
+ 2109 0
s 13725
= 13726 193
add0 289
law 13728
refl 13724
law 13730
subst 13727 13723 289 13729 13731
addS 289 0
law 13733
subst 13712 13724 13721 13732 13734
refl 13710
law 13736
subst 13722 13710 13721 13735 13737
= 6535 193
refl 13708
law 13740
subst 13739 193 289 12268 13741
subst 13709 13721 13710 13738 13742
subst 13709 13710 13473 13720 13743
* 13708 13637
refl 13745
law 13746
subst 13707 13708 13473 13744 13747
subst 13008 13638 13475 13705 13748
subst 13008 13475 13016 13635 13749
subst 13008 13016 13019 13472 13750
subst 13003 193 5 13004 13751
mp 12996 12997 13752
intro 13753
mp 12993 1377 13754
intro 13755
gen 13756
mp 196 12986 13757
intro 13758
dne 13759
intro 13760
gen 13761
mp 405 12984 13762
intro 13763
spec 198 1 1377
mp 302 3586 1377
mp 1963 13766 3610
intro 13767
mp 192 13765 13768
intro 13769
gen 13770
mp 396 13764 13771
intro 13772
imp 383 89
all 13774
= 8250 17
imp 13776 89
all 13777
imp 13778 89
imp 13779 89
imp 673 13780
imp 13781 89
imp 13782 89
all 13783
imp 13784 89
* 193 5
spec 373 13786 1377
spec 13785 17 13787
imp 681 89
all 13789
imp 13790 89
spec 13789 1 1377
imp 8257 681
* 438 1
+ 13794 5
= 13795 569
imp 13796 89
all 13797
imp 13798 89
imp 13799 89
imp 6004 13800
imp 13801 89
imp 13802 6013
all 13803
= 376 576
imp 13805 89
all 13806
imp 13807 89
imp 13808 89
imp 242 13809
imp 13810 89
= 576 244
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
imp 242 13816
imp 13817 89
imp 13811 13818
all 13819
all 13820
spec 387 112 1377
spec 13821 17 13822
spec 13804 5 13823
spec 13793 1 13824
mp 383 13825 1377
mp 251 13792 13826
intro 13827
mp 13791 1377 13828
intro 13829
gen 13830
mp 13775 13788 13831
intro 13832
dne 13833
gen 13834
gen 13835
gen 13836
mp 394 13773 13837
intro 13838
mp 382 1377 8396
intro 13840
dne 13841
mp 242 1377 13842
mp 380 1377 1377
intro 13844
intro 13845
mp 382 1377 13846
intro 13847
dne 13848
spec 521 1 1377
= 252 1
= 1 8409
subst 13852 376 127 1377 8420
subst 13851 376 244 8421 13853
mp 245 13850 13854
intro 13855
mp 523 1377 13856
intro 13857
gen 13858
mp 379 13849 13859
intro 13860
dne 13861
mp 248 13843 13862
intro 13863
intro 13864
gen 13865
gen 13866
gen 13867
gen 13868
mp 388 13839 13869
intro 13870
= 362 168
imp 13872 89
all 13873
imp 13874 89
imp 13875 89
imp 360 13876
imp 13877 89
imp 13878 89
all 13879
imp 13880 89
imp 372 13881
all 13882
= 7 168
imp 13884 89
all 13885
imp 13886 89
+ 12987 5
= 13888 0
imp 13889 89
all 13890
imp 13891 89
imp 13892 89
imp 13887 13893
imp 13894 89
imp 13895 89
all 13896
imp 13897 89
ind 372
+ 58 0
= 13900 0
imp 13901 89
all 13902
imp 13903 89
imp 13904 89
imp 293 13905
imp 13906 89
spec 13896 0 1377
mp 293 1377 12188
* 193 0
+ 13910 0
= 13911 0
spec 13902 0 1377
* 6 0
+ 13914 0
= 13915 1
mul0 193
law 13917
add0 13910
law 13919
subst 13916 13910 0 13918 13920
mp 13912 13913 13921
intro 13922
mp 13904 13909 13923
intro 13924
mp 13907 13908 13925
intro 13926
mp 13898 13899 13927
+ 628 5
= 13929 356
imp 13930 89
all 13931
imp 13932 89
imp 13933 89
imp 11286 13934
imp 13935 89
imp 13936 89
all 13937
imp 13938 89
mp 366 1377 1377
intro 13940
intro 13941
mp 368 1377 13942
intro 13943
dne 13944
+ 8458 5
= 13946 618
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
imp 11368 13951
imp 13952 89
imp 13953 89
all 13954
imp 13955 89
= 6 356
imp 13957 89
= 6227 618
imp 13959 89
all 13960
imp 13961 89
+ 628 168
= 13963 356
imp 13964 89
all 13965
imp 13966 89
imp 13967 89
imp 13962 13968
imp 13969 89
spec 13954 6 1377
imp 12221 89
= 6232 5
imp 13973 89
all 13974
imp 13975 89
imp 13972 13976
imp 5376 13977
spec 210 6 1377
spec 13978 356 13979
mp 7579 13980 1377
mp 13958 13981 1377
mp 13962 1377 13982
+ 361 6
= 13984 168
spec 13965 1 1377
+ 625 168
= 13987 1
s 362
s 8442
= 13990 193
refl 13989
law 13992
subst 13991 362 17 1377 13993
addS 361 5
law 13995
subst 13988 13989 168 13994 13996
mp 13985 13986 13997
intro 13998
mp 13967 13983 13999
intro 14000
mp 13970 13971 14001
intro 14002
mp 13956 1377 14003
intro 14004
+ 628 0
= 14006 356
imp 14007 89
all 14008
imp 14009 89
imp 14010 89
imp 9200 14011
imp 14012 89
spec 13954 0 1377
spec 293 112 1377
mp 9200 1377 14015
* 356 193
+ 14017 0
= 14018 168
spec 14008 193 1377
+ 8881 0
= 14021 1
+ 361 356
= 8726 1
+ 64 1
+ 64 168
= 14025 14026
= 1 618
= 1 168
refl 6
law 14030
subst 14029 6 356 1377 14031
refl 356
law 14033
subst 14028 356 6 14032 14034
+ 58 6
refl 14036
law 14037
subst 14027 6 356 14035 14038
subst 14024 13984 168 13997 14039
mulS 356 1
law 14041
add0 14017
law 14043
subst 14022 14017 14023 14042 14044
subst 14022 14023 168 14040 14045
mp 14019 14020 14046
intro 14047
mp 14010 14016 14048
intro 14049
mp 14013 14014 14050
intro 14051
mp 13956 1377 14052
intro 14053
mp 13958 14005 14054
intro 14055
dne 14056
mp 13956 1377 14057
intro 14058
gen 14059
mp 365 13945 14060
intro 14061
dne 14062
intro 14063
mp 368 1377 8616
intro 14065
dne 14066
mp 360 14064 14067
mp 13939 1377 14068
intro 14069
gen 14070
mp 371 1377 14071
intro 14072
dne 14073
intro 14074
gen 14075
mp 13883 13928 14076
gen 14077
mp 374 13871 14078
intro 14079
= 8 356
imp 14081 89
all 14082
imp 14083 89
imp 14084 341
imp 302 14085
all 14086
imp 14087 345
imp 14088 89
imp 14089 89
imp 302 14090
imp 14091 89
imp 14092 89
all 14093
imp 14094 89
imp 353 14095
all 14096
= 8 0
imp 14098 89
all 14099
imp 14100 89
imp 14101 341
imp 302 14102
all 14103
imp 14104 200
imp 14105 89
imp 14106 89
imp 302 14107
imp 14108 89
imp 14109 89
all 14110
imp 14111 89
ind 353
= 59 168
imp 14114 89
all 14115
imp 14116 89
imp 14101 14117
imp 302 14118
all 14119
imp 102 89
imp 14120 14121
imp 14122 89
imp 14123 89
imp 293 14124
imp 14125 89
spec 14110 193 1377
= 289 0
imp 14128 89
all 14129
imp 14130 89
spec 181 0 1377
spec 1837 1 1838
spec 1836 0 14133
mp 302 14134 1377
mp 14101 14135 1377
mp 14131 14132 14136
intro 14137
dne 14138
intro 14139
intro 14140
gen 14141
mp 14120 1377 14142
mp 102 14143 8232
intro 14144
mp 14123 13909 14145
intro 14146
mp 14126 14127 14147
intro 14148
mp 14112 14113 14149
= 8 618
imp 14151 89
all 14152
imp 14153 89
imp 14154 341
imp 302 14155
all 14156
imp 692 89
imp 14157 14158
imp 14159 89
imp 14160 89
imp 302 14161
imp 14162 89
imp 14163 89
all 14164
imp 14165 89
* 5 168
= 289 14167
imp 14168 89
all 14169
imp 14170 89
* 17 356
= 59 14172
imp 14173 89
all 14174
imp 14175 89
imp 14084 14176
imp 302 14177
all 14178
= 113 14167
imp 14180 89
all 14181
imp 14182 89
imp 14183 89
imp 14179 14184
imp 14185 89
imp 14186 89
imp 14171 14187
imp 14188 89
spec 14164 13450 1377
= 289 168
imp 14191 89
all 14192
imp 14193 89
spec 308 6 3638
mp 302 14195 1377
spec 293 5 1377
mp 14194 14196 14197
mp 14171 1377 14198
imp 14029 89
= 70 112
imp 14201 89
all 14202
imp 14203 89
= 70 148
imp 14205 89
all 14206
imp 14207 89
imp 14204 14208
spec 322 1 1377
spec 321 5 14210
spec 14209 168 14211
imp 421 473
imp 302 14213
spec 14214 1 1377
mp 302 14215 1377
spec 324 17 11491
spec 209 168 8978
mp 14084 14218 1377
mp 14200 14219 1377
mp 360 14217 14220
mp 337 14216 14221
mp 341 14212 14222
mp 14176 1377 14223
intro 14224
= 64 14167
spec 14174 5 1377
= 5870 14172
subst 2593 1 168 1377 2613
* 1 356
= 361 14230
spec 66 168 1377
spec 14231 5 14232
subst 14228 168 1 14229 14233
mp 14226 14227 14234
intro 14235
mp 14176 1377 14236
intro 14237
mp 14200 14225 14238
intro 14239
dne 14240
intro 14241
intro 14242
gen 14243
mp 14179 1377 14244
= 8 14167
imp 14246 89
all 14247
imp 14248 89
spec 5803 1 5804
spec 9145 13450 14250
mp 121 14251 1377
spec 332 1 1377
spec 331 6 14253
mp 14194 14254 14197
mp 14249 14252 14255
mp 14183 14245 14256
intro 14257
mp 14186 14199 14258
intro 14259
mp 14189 14190 14260
intro 14261
intro 14262
mp 121 1377 1377
intro 14264
intro 14265
mp 346 1377 14266
intro 14267
dne 14268
mp 121 14263 14269
intro 14270
mp 344 1377 1377
intro 14272
intro 14273
mp 346 1377 14274
intro 14275
dne 14276
mp 344 14271 14277
intro 14278
mp 347 1377 1377
intro 14280
intro 14281
mp 349 1377 14282
intro 14283
dne 14284
mp 347 14279 14285
intro 14286
mp 349 1377 7536
intro 14288
dne 14289
mp 302 14287 14290
intro 14291
mp 350 14292 1377
mp 14166 1377 14293
intro 14294
gen 14295
mp 352 1377 14296
intro 14297
dne 14298
intro 14299
gen 14300
mp 14097 14150 14301
gen 14302
mp 355 14080 14303
intro 14304
+ 9681 1
= 14306 69
imp 14307 89
all 14308
imp 14309 89
= 25 9681
imp 14311 89
all 14312
imp 14313 89
= 113 10488
imp 14315 89
all 14316
imp 14317 89
+ 10488 1
= 14319 5
imp 14320 89
all 14321
imp 14322 89
imp 14323 121
imp 14318 14324
spec 9146 9678 9147
spec 14325 59 14326
= 5 9678
spec 8985 9678 8986
= 1 9681
refl 9678
law 14331
subst 14330 9678 5 4264 14332
mp 14328 14329 14333
mp 14314 14327 14334
= 14319 148
imp 14336 89
all 14337
imp 14338 89
imp 302 14339
imp 1910 14340
= 147 3756
imp 14342 89
all 14343
imp 14344 89
imp 108 14345
imp 1914 14346
all 14347
= 1922 112
imp 14349 89
all 14350
imp 14351 89
* 252 17
+ 14353 1
= 14354 148
imp 14355 89
all 14356
imp 14357 89
imp 108 14358
imp 14352 14359
all 14360
all 14361
spec 157 5 1377
spec 14362 5 14363
spec 14348 51 14364
spec 14341 1 14365
mp 7571 14366 7573
mp 302 14367 1377
mp 14310 14335 14368
intro 14369
gen 14370
gen 14371
mp 333 14305 14372
intro 14373
+ 1815 1
= 14375 1376
imp 14376 89
all 14377
imp 14378 89
= 4578 18
imp 14380 89
all 14381
imp 14382 89
imp 14383 9143
all 14384
spec 166 5 1377
spec 14385 1 14386
spec 164 51 14387
= 169 1376
imp 14389 89
all 14390
imp 14391 89
= 14375 168
imp 14393 89
all 14394
imp 14395 89
= 1495 356
imp 14397 89
all 14398
imp 14399 89
= 1495 5
imp 14401 89
all 14402
imp 14403 89
imp 5376 14404
imp 14400 14405
= 1502 17
imp 14407 89
all 14408
imp 14409 89
imp 108 1856
imp 14410 14411
all 14412
spec 125 1376 1377
spec 14413 6 14414
spec 14406 2053 14415
= 1376 6
imp 12224 14404
spec 110 1376 1377
spec 14418 6 14419
subst 14029 6 2109 12239 14031
subst 12224 2109 6 14421 12222
mp 14417 14420 14422
mp 14396 14416 14423
= 7 1376
imp 14425 89
all 14426
imp 14427 89
= 722 168
imp 14429 89
all 14430
imp 14431 89
imp 186 5376
imp 14432 14433
spec 5389 193 5390
spec 14434 2053 14435
mp 173 14436 1377
= 193 2053
imp 12249 186
spec 110 193 1377
spec 14439 2053 14440
subst 12252 2053 289 12251 12266
subst 12249 289 2053 14442 12268
mp 14438 14441 14443
mp 14428 14437 14444
mp 14392 14424 14445
mp 14379 14388 14446
intro 14447
gen 14448
gen 14449
mp 326 14374 14450
intro 14451
= 3668 406
imp 14453 89
all 14454
imp 14455 89
* 112 64
= 14457 69
spec 14454 64 1377
* 127 10308
= 14460 1
* 311 5
* 3756 17
= 14463 5870
refl 14462
law 14465
subst 14464 311 17 1377 14466
= 1 14463
spec 4472 5 4479
subst 14468 14462 14457 14469 14466
subst 14461 14462 69 14467 14470
mp 14458 14459 14471
intro 14472
mp 14456 1377 14473
intro 14474
gen 14475
mp 314 1377 14476
intro 14477
dne 14478
intro 14479
gen 14480
gen 14481
gen 14482
mp 323 14452 14483
intro 14484
+ 11783 1
= 14486 69
imp 14487 89
all 14488
imp 14489 89
= 289 11783
imp 14491 89
all 14492
imp 14493 89
= 14486 5
imp 14495 89
all 14496
imp 14497 89
imp 14498 302
imp 14494 14499
spec 1837 11783 1838
spec 14500 59 14501
= 51 11783
= 51 1
imp 14504 302
spec 110 51 1377
spec 14505 11783 14506
= 1 11783
refl 11783
law 14509
subst 14508 11783 51 11798 14510
mp 14503 14507 14511
mp 14494 14502 14512
= 14486 148
imp 14514 89
all 14515
imp 14516 89
imp 302 14517
imp 550 14518
= 9211 3756
imp 14520 89
all 14521
imp 14522 89
imp 108 14523
imp 417 14524
all 14525
spec 9226 5 9227
spec 14526 51 14527
spec 14519 1 14528
mp 298 14529 1377
mp 302 14530 1377
mp 14490 14513 14531
intro 14532
intro 14533
gen 14534
gen 14535
mp 310 14485 14536
intro 14537
imp 97 293
spec 175 0 1377
spec 14539 1 14540
mp 97 14541 5815
gen 14542
mp 294 14538 14543
intro 14544
= 51 225
imp 14546 89
all 14547
imp 14548 89
imp 14549 89
imp 223 14550
imp 14551 89
= 51 244
imp 14553 89
all 14554
imp 14555 89
imp 14556 89
imp 242 14557
imp 14558 89
s 4455
+ 14560 1
= 14561 258
imp 14562 89
all 14563
imp 14564 89
+ 263 4455
= 51 14566
imp 14567 89
all 14568
imp 14569 89
imp 14570 89
imp 14565 14571
imp 14572 89
imp 14559 14573
imp 236 14574
all 14575
all 14576
imp 14552 89
imp 14577 14578
imp 14579 89
imp 14580 89
imp 14552 14581
imp 14582 89
imp 14583 89
all 14584
imp 14585 89
spec 285 51 1377
s 11783
= 217 14588
imp 14589 89
all 14590
imp 14591 89
* 1 14588
+ 14593 51
= 51 14594
imp 14595 89
all 14596
imp 14597 89
imp 14598 89
imp 14592 14599
imp 14600 89
* 168 51
s 14602
= 7 14603
imp 14604 89
all 14605
imp 14606 89
* 1 14603
+ 14608 5
= 51 14609
imp 14610 89
all 14611
imp 14612 89
imp 14613 89
imp 14607 14614
imp 14615 89
s 10285
+ 14617 1
* 256 51
s 14619
= 14618 14620
imp 14621 89
all 14622
imp 14623 89
* 1 14620
+ 14625 10285
= 51 14626
imp 14627 89
all 14628
imp 14629 89
imp 14630 89
imp 14624 14631
imp 14632 89
imp 14616 14633
imp 236 14634
all 14635
all 14636
imp 14601 89
imp 14637 14638
imp 14639 89
imp 14640 89
imp 14601 14641
imp 14642 89
spec 14584 51 1377
+ 216 0
= 14645 14588
spec 14590 0 1377
= 14645 1
= 1 14588
= 14588 1
= 14588 193
refl 14588
law 14652
subst 14651 11783 51 11798 14653
subst 14650 216 2084 2134 14654
subst 14649 14588 2084 14655 14653
+ 2084 0
add0 2084
law 14658
= 14645 12254
refl 14645
law 14661
subst 14660 216 2084 2134 14662
subst 14648 14657 2084 14659 14663
subst 14648 2084 14588 14656 14664
mp 14646 14647 14665
intro 14666
mp 14592 1377 14667
* 0 14588
+ 14669 51
= 51 14670
spec 14596 0 1377
= 1 14670
= 14670 1
+ 0 51
= 14670 2053
= 14669 1
* 0 2084
spec 49 2084 1377
= 14669 48
refl 14669
law 14681
subst 14680 14588 2084 14655 14682
subst 14677 14678 0 14679 14683
refl 14670
law 14685
subst 14676 14669 0 14684 14686
subst 14674 14675 51 2059 14687
subst 14673 14670 51 14688 14686
mp 14671 14672 14689
intro 14690
mp 14598 14668 14691
intro 14692
mp 14601 1377 14693
mp 14637 1377 7635
mp 14601 14695 14693
intro 14696
mp 14640 14694 14697
intro 14698
mp 14643 14644 14699
intro 14700
mp 14586 14587 14701
intro 14702
gen 14703
mp 288 14545 14704
intro 14705
spec 5389 1 5390
spec 11263 5 14707
spec 6516 1 6517
mp 108 14709 1377
mp 187 14710 1377
mp 186 14708 14711
mp 204 14712 1377
mp 7616 7617 14713
intro 14714
dne 14715
intro 14716
intro 14717
gen 14718
gen 14719
mp 215 14706 14720
intro 14721
mp 192 13765 1377
= 619 112
imp 14724 89
all 14725
imp 14726 89
spec 14725 1 1377
+ 618 5
= 14729 1
= 1 133
refl 135
law 14732
subst 14731 135 17 1377 14733
subst 2055 17 135 14734 2057
= 14729 128
+ 51 2915
+ 112 193
+ 127 6
= 1 14739
= 14739 1
+ 127 2109
= 14742 1
+ 51 1915
= 14744 289
spec 10065 1 10066
refl 4559
law 14747
subst 14745 113 2915 14746 14748
+ 127 289
+ 51 128
= 14750 14751
spec 10077 51 10078
spec 14752 1 14753
subst 14743 4559 14737 14749 14754
= 14739 128
refl 14738
law 14757
subst 14756 193 289 12268 14758
subst 14741 4558 14737 14755 14759
subst 14740 14738 14737 14760 14758
+ 2869 1
+ 4556 5
= 14763 1
+ 4556 1
= 14765 14751
spec 11658 112 11659
spec 14766 1 14767
subst 14764 4559 14737 14749 14768
= 14729 13
refl 722
law 14771
subst 14770 356 2869 10662 14772
subst 14730 14762 14737 14769 14773
subst 14730 14737 14738 14761 14774
subst 14736 193 5 13004 14775
subst 14730 135 17 14735 14776
mp 11258 14728 14777
intro 14778
mp 14727 1377 14779
intro 14780
gen 14781
mp 196 14723 14782
intro 14783
dne 14784
mp 11261 1377 14785
intro 14786
= 112 113
subst 14788 0 1 3610 4296
subst 5672 25 5 1377 14789
mp 37 1377 14790
intro 14791
dne 14792
mp 11261 1377 14793
intro 14794
mp 192 14787 14795
intro 14796
dne 14797
mp 11261 1377 14798
intro 14799
gen 14800
mp 107 1377 14801
intro 14802
dne 14803
intro 14804
intro 14805
gen 14806
gen 14807
mp 211 14722 14808
intro 14809
imp 186 89
= 8 168
imp 14812 89
all 14813
imp 14814 89
imp 14811 14815
all 14816
imp 206 14817
all 14818
imp 97 89
imp 14820 14101
all 14821
ind 206
mp 97 1377 5815
intro 14824
dne 14825
intro 14826
gen 14827
mp 14822 14823 14828
= 25 356
imp 14830 89
all 14831
imp 14832 89
spec 175 1 1377
spec 174 17 14834
imp 14158 421
spec 14836 1 1377
= 619 6
imp 14838 89
all 14839
imp 14840 89
imp 692 14841
spec 175 17 1377
spec 14842 1 14843
mp 121 14844 1377
subst 5386 193 5 13004 14845
mp 11261 1377 14846
intro 14847
mp 345 14837 14848
mp 337 14835 14849
subst 14154 193 5 13004 14850
mp 14833 1377 14851
intro 14852
gen 14853
mp 196 14723 14854
intro 14855
dne 14856
mp 14815 1377 14857
intro 14858
spec 97 6 1377
subst 14084 0 1 3610 14860
mp 14815 1377 14861
intro 14862
mp 192 14859 14863
intro 14864
dne 14865
intro 14866
gen 14867
intro 14868
gen 14869
mp 14819 14829 14870
mp 207 14810 14871
intro 14872
= 193 0
imp 14874 89
= 6 193
imp 14876 89
all 14877
imp 14878 89
imp 14875 14879
imp 198 14880
all 14881
= 0 0
imp 14883 89
= 0 193
imp 14885 89
all 14886
imp 14887 89
imp 14884 14888
ind 198
mp 14883 1377 2070
intro 14891
dne 14892
intro 14893
mp 14889 14890 14894
= 193 193
spec 14877 1 1377
refl 193
law 14898
mp 14896 14897 14899
intro 14900
intro 14901
intro 14902
gen 14903
mp 14882 14895 14904
mp 199 14873 14905
intro 14906
mp 186 14708 1377
spec 110 1 1377
spec 109 5 14909
subst 2824 5 1 1377 2826
mp 2593 14910 14911
mp 204 14908 14912
mp 7616 7617 14913
intro 14914
intro 14915
gen 14916
gen 14917
mp 190 14907 14918
intro 14919
nz 1
law 14921
+ 5 193
= 14923 12225
+ 1 6
= 14925 12254
= 6 0
imp 14926 14927
+ 1 168
= 14929 13
= 168 5
imp 14930 14931
all 14932
spec 46 193 1377
spec 14933 0 14934
spec 14928 5 14935
+ 17 6
= 14937 1
= 1 2919
refl 12225
law 14940
subst 14939 12225 5 12229 14941
subst 12206 5 12225 14942 1377
+ 17 2109
= 14944 1
+ 17 289
= 14946 12215
spec 9919 51 9920
spec 14947 1 14948
subst 14945 11118 12203 12213 14949
= 14937 25
refl 14923
law 14952
subst 14951 193 289 12268 14953
subst 14938 11117 12203 14950 14954
subst 14938 12203 7 12244 14955
subst 14938 7 12225 14943 14956
mp 14924 14936 14957
mp 14874 14922 14958
mp 89 1377 14959
intro 14960
gen 14961
mp 179 1377 14962
intro 14963
dne 14964
intro 14965
gen 14966
mp 182 14920 14967
intro 14968
spec 14430 1 1377
+ 356 5
= 14971 193
= 1 135
refl 25
law 14974
subst 14973 25 5 1377 14975
subst 2824 5 25 14976 2826
= 14971 1
+ 51 42
s 25
s 135
= 1 14981
= 14981 1
+ 42 51
+ 5 112
+ 14985 51
= 14986 1
+ 1 2867
spec 11119 17 11121
+ 1 1815
+ 5 1494
= 14991 8
refl 14990
law 14993
subst 14992 1815 2867 2918 14994
+ 14985 1
= 14996 9917
spec 22 17 9627
spec 14997 51 14998
subst 14987 14990 14988 14995 14999
subst 14987 14988 14979 14989 15000
s 42
= 1 14986
+ 42 0
s 15004
+ 14985 0
s 15006
= 15007 193
add0 42
law 15009
refl 15005
law 15011
subst 15008 15004 42 15010 15012
addS 42 0
law 15014
subst 14987 15005 15002 15013 15015
refl 14984
law 15017
subst 15003 14984 15002 15016 15018
= 14981 193
spec 2916 1 2917
refl 14980
law 15022
subst 15020 25 42 15021 15023
subst 14983 15002 14984 15019 15024
subst 14983 14984 14979 15001 15025
subst 14982 14980 14979 15026 15023
+ 2869 5
= 15028 1
+ 51 135
= 15030 289
refl 12215
law 15032
subst 15031 25 42 15021 15033
= 14762 4559
spec 11658 17 11659
spec 15035 1 15036
subst 15029 12215 14979 15034 15037
= 14971 13
refl 169
law 15040
subst 15039 168 2867 2933 15041
subst 14978 12214 14979 15038 15042
subst 14978 14979 14980 15027 15043
subst 14972 25 5 14977 15044
mp 170 14970 15045
intro 15046
mp 14432 1377 15047
intro 15048
gen 15049
mp 107 1377 15050
intro 15051
dne 15052
intro 15053
gen 15054
gen 15055
mp 176 14969 15056
intro 15057
spec 130 1 1377
+ 113 5
= 15060 18
= 4578 113
= 1915 112
imp 15062 15063
= 1928 8
= 1927 5
imp 15065 15066
all 15067
spec 40 113 1377
spec 15068 17 15069
spec 15064 5 15070
+ 1915 17
= 15072 1
+ 1 14985
+ 133 5
= 1 15075
= 15075 1
+ 4520 5
= 15078 1
+ 5 2915
spec 32 112 9935
+ 17 1915
= 15082 25
refl 9917
law 15084
subst 15083 113 2915 14746 15085
+ 4520 1
+ 17 128
= 15087 15088
spec 9584 112 9585
spec 15089 1 15090
subst 15079 9917 15080 15086 15091
subst 15079 15080 15074 15081 15092
= 15075 13
spec 10065 5 10066
refl 159
law 15096
subst 15094 135 14985 15095 15097
subst 15077 14996 15074 15093 15098
subst 15076 159 15074 15099 15097
+ 2915 5
+ 5 127
+ 15102 17
= 15103 1
+ 1 135
+ 5 133
= 15106 8
refl 15105
law 15108
subst 15107 135 14985 15095 15109
+ 15102 1
= 15111 4562
spec 22 112 9627
spec 15112 5 15113
subst 15104 15105 15074 15110 15114
= 15072 42
refl 15060
law 15117
subst 15116 113 2915 14746 15118
subst 15073 15101 15074 15115 15119
subst 15073 15074 159 15100 15120
subst 15073 159 18 1377 15121
mp 15061 15071 15122
mp 114 15059 15123
intro 15124
mp 132 1377 15125
intro 15126
gen 15127
mp 162 1377 15128
intro 15129
dne 15130
intro 15131
gen 15132
gen 15133
gen 15134
mp 167 15058 15135
intro 15136
+ 1103 1
= 15138 146
imp 15139 89
all 15140
imp 15141 89
+ 1259 1
= 15143 1103
imp 15144 89
all 15145
imp 15146 89
+ 10285 3668
+ 1103 15148
= 15149 146
spec 15145 15148 1377
+ 2862 64
+ 1259 15152
= 15153 1023
= 1 1941
refl 532
law 15156
subst 15155 532 127 1377 15157
subst 8411 127 532 15158 8413
* 1941 5
+ 2862 15160
+ 1259 15161
* 1941 1
= 15162 15163
= 1 1915
refl 113
law 15166
subst 15165 113 17 1377 15167
subst 2055 17 113 15168 2057
= 15162 1
+ 10285 854
+ 2736 15171
+ 64 15172
* 532 113
* 1941 1915
= 1 15175
= 15175 1
+ 5 252
* 15178 2915
+ 17 569
* 15180 15102
= 15181 1
+ 64 10285
+ 2736 854
+ 15183 15184
+ 10308 2862
+ 902 5947
+ 15186 15187
= 15188 1
+ 10285 15184
+ 64 15190
+ 2862 15187
+ 10308 15192
= 15193 10325
+ 2862 9554
+ 902 11643
= 15195 15196
spec 12675 2736 12676
spec 15197 854 15198
refl 15191
law 15200
subst 15194 15190 15172 15199 15201
+ 15186 1
+ 10308 11643
= 15203 15204
spec 10435 10285 10436
spec 15205 15184 15206
subst 15189 15191 15173 15202 15207
* 5 2915
* 252 2915
+ 15209 15210
* 17 15102
* 569 15102
+ 15212 15213
= 15214 1
+ 15183 15210
+ 15186 15213
= 15217 15203
= 15213 1
+ 2885 1103
+ 2903 1259
= 15221 1
+ 2736 1103
+ 902 1259
= 15224 9554
spec 10147 112 10148
refl 15223
law 15227
subst 15225 1103 854 15226 15228
+ 1 1259
= 15221 15230
refl 15220
law 15232
subst 15231 2885 2736 10149 15233
subst 15222 15223 15184 15229 15234
* 576 8
* 576 5
+ 15237 12819
= 15236 15238
all 15239
spec 74 252 1377
spec 15240 1 15241
spec 2906 112 15242
subst 15219 15220 15184 15235 15243
refl 15216
law 15245
subst 15218 15210 15184 15244 15246
+ 1 15213
= 15214 15248
= 15212 1
+ 59 10285
+ 69 2862
= 15252 12512
refl 15251
law 15254
subst 15253 59 64 11703 15255
spec 9695 1 9696
spec 72 112 15257
subst 15250 15251 15183 15256 15258
refl 15211
law 15260
subst 15249 15209 15183 15259 15261
subst 15215 15216 15185 15247 15262
* 15180 1
+ 70 2904
= 15264 15265
* 135 1
+ 311 59
= 15267 15268
all 15269
spec 80 5 1377
spec 15270 252 15271
spec 15266 2915 15272
subst 15182 15211 15185 15263 15273
subst 15182 15185 15173 15208 15274
* 15178 113
* 15180 1915
= 15277 15264
refl 15276
law 15279
subst 15278 113 2915 14746 15280
* 1 1915
= 15175 15282
spec 9786 5 9787
refl 15174
law 15285
subst 15283 532 15178 15284 15286
subst 15177 15276 15179 15281 15287
subst 15177 15179 15173 15275 15288
subst 15176 15174 15173 15289 15286
+ 2736 10285
+ 64 15291
+ 854 15292
+ 902 2862
+ 10308 15294
+ 5947 15295
= 15296 1
+ 854 15291
+ 64 15298
+ 5947 15294
+ 10308 15300
= 15301 10325
= 15300 1
+ 854 10285
+ 2736 15304
+ 5947 2862
+ 902 15306
= 15307 9554
+ 5947 1
+ 1 5947
= 15309 15310
spec 15 854 1377
spec 15311 10285 15312
refl 15305
law 15314
subst 15308 15304 15171 15313 15315
+ 5947 9554
+ 902 15309
= 15317 15318
+ 5974 8
+ 5974 1
+ 5 15321
= 15320 15322
all 15323
spec 34 854 1377
spec 15324 2736 15325
spec 15319 10285 15326
subst 15303 15305 15172 15316 15327
refl 15299
law 15329
subst 15302 15298 15172 15328 15330
+ 5947 10325
+ 10308 15309
= 15332 15333
spec 15324 64 15325
spec 15334 15291 15335
subst 15297 15299 15173 15331 15336
* 532 1
+ 10285 15338
+ 854 15339
+ 5947 15161
= 15341 15309
= 15161 1
+ 64 2736
+ 10285 15344
+ 10308 902
+ 2862 15346
= 15347 1
+ 10285 2736
+ 64 15349
+ 2862 902
+ 10308 15351
= 15352 10325
spec 12513 2736 12514
refl 15350
law 15355
subst 15353 15349 15291 15354 15356
+ 2862 10325
= 15358 15204
spec 12675 64 12676
spec 15359 2736 15360
subst 15348 15350 15292 15357 15361
= 15161 11643
= 15160 1
* 15178 1
* 15180 5
= 15366 1
+ 59 2885
+ 69 2903
= 15369 1
+ 64 2885
+ 10308 2903
= 15372 10325
refl 15371
law 15374
subst 15373 2885 2736 10149 15375
= 15369 10153
refl 15368
law 15378
subst 15377 59 64 11703 15379
subst 15370 15371 15344 15376 15380
spec 15266 1 15272
subst 15367 15368 15344 15381 15382
= 15160 64
refl 15338
law 15385
subst 15384 532 15178 15284 15386
subst 15364 15365 15344 15383 15387
refl 15339
law 15389
subst 15363 15338 15344 15388 15390
subst 15343 15345 15292 15362 15391
refl 15340
law 15393
subst 15342 15339 15292 15392 15394
+ 1 15161
= 15162 15396
+ 1103 15339
refl 15398
law 15399
subst 15397 1103 854 15226 15400
subst 15170 15340 15293 15395 15401
subst 15170 15293 15173 15337 15402
subst 15170 15173 15174 15290 15403
subst 15164 113 17 15169 15404
subst 15154 532 127 15159 15405
mp 15150 15151 15406
intro 15407
mp 15147 1377 15408
intro 15409
gen 15410
mp 116 1377 15411
intro 15412
dne 15413
mp 15142 1377 15414
intro 15415
gen 15416
mp 131 1377 15417
intro 15418
dne 15419
intro 15420
intro 15421
gen 15422
gen 15423
gen 15424
gen 15425
mp 158 15137 15426
intro 15427
+ 4517 1
= 15429 133
imp 15430 89
all 15431
imp 15432 89
+ 1106 1
= 15434 4517
imp 15435 89
all 15436
imp 15437 89
+ 4517 8
= 15439 133
spec 15436 8 1377
+ 1106 18
= 15442 2915
= 15442 1942
= 15442 1
+ 5 4553
+ 1 15446
+ 532 113
+ 1941 1915
= 1 15449
= 15449 1
+ 15178 2915
+ 15180 15102
= 15453 1
+ 1 4553
+ 5 15455
spec 32 4553 9935
+ 252 2915
+ 5 15458
+ 569 15102
+ 17 15460
= 15461 25
= 15460 1
+ 1 4517
+ 5 1106
= 15465 8
spec 9786 112 9787
refl 15464
law 15468
subst 15466 4517 4553 15467 15469
+ 576 8
+ 5 3496
= 15471 15472
all 15473
spec 34 252 1377
spec 15474 1 15475
spec 4540 112 15476
subst 15463 15464 15455 15470 15477
refl 15459
law 15479
subst 15462 15458 15455 15478 15480
+ 15180 1
+ 17 1936
= 15482 15483
spec 9584 252 9585
spec 15484 2915 15485
subst 15454 15459 15456 15481 15486
subst 15454 15456 15447 15457 15487
+ 15178 113
+ 15180 1915
= 15490 15482
refl 15489
law 15492
subst 15491 113 2915 14746 15493
+ 1 1915
= 15449 15495
refl 15448
law 15497
subst 15496 532 15178 15284 15498
subst 15451 15489 15452 15494 15499
subst 15451 15452 15447 15488 15500
subst 15450 15448 15447 15501 15498
+ 4553 13
+ 127 569
+ 15504 9636
= 15505 1
+ 1 15178
+ 112 15507
+ 5 15180
+ 127 15509
= 15510 1
+ 112 15178
+ 1 15512
+ 127 15180
+ 5 15514
= 15515 8
+ 127 25
= 15517 15088
spec 10077 5 10078
spec 15518 252 15519
refl 15513
law 15521
subst 15516 15512 15446 15520 15522
spec 4563 15178 10085
subst 15511 15513 15447 15523 15524
+ 252 13
+ 112 15526
+ 569 9636
+ 127 15528
= 15529 128
= 15528 1
+ 1 532
+ 5 1941
= 15533 8
refl 15532
law 15535
subst 15534 532 15178 15284 15536
spec 4540 5 15476
subst 15531 15532 15507 15537 15538
refl 15527
law 15540
subst 15530 15526 15507 15539 15541
+ 15504 1
+ 127 1936
= 15543 15544
+ 532 1
= 15546 10074
all 15547
spec 23 112 1377
spec 15548 252 15549
spec 15545 13 15550
subst 15506 15527 15508 15542 15551
subst 15506 15508 15447 15525 15552
+ 4553 8
+ 15504 18
= 15555 15543
refl 15554
law 15557
subst 15556 8 13 9877 15558
+ 1 18
= 15442 15560
refl 15439
law 15562
subst 15561 4517 4553 15467 15563
subst 15445 15554 15503 15559 15564
subst 15445 15503 15447 15553 15565
subst 15445 15447 15448 15502 15566
subst 15444 113 17 15169 15567
subst 15443 532 127 15159 15568
mp 15440 15441 15569
intro 15570
mp 15438 1377 15571
intro 15572
gen 15573
mp 116 1377 15574
intro 15575
dne 15576
mp 15433 1377 15577
intro 15578
gen 15579
mp 131 1377 15580
intro 15581
dne 15582
intro 15583
intro 15584
gen 15585
gen 15586
gen 15587
gen 15588
mp 145 15428 15589
intro 15590
= 4561 17
spec 14350 8 1377
+ 252 18
= 15594 1
= 15594 13
= 1 1927
subst 15597 1915 112 1377 7204
refl 112
law 15599
subst 11446 112 1915 15598 15600
+ 1 15102
+ 1927 5
= 1 15603
= 15603 1
+ 7384 5
= 15606 1
+ 5 8444
spec 32 127 9935
+ 17 532
= 15610 25
spec 2874 1 2875
refl 4562
law 15613
subst 15611 128 8444 15612 15614
+ 7384 1
+ 17 1922
= 15616 15617
spec 9584 127 9585
spec 15618 1 15619
subst 15607 4562 15608 15615 15620
subst 15607 15608 15602 15609 15621
= 15603 13
spec 2874 5 2875
refl 4578
law 15625
subst 15623 1915 15102 15624 15626
subst 15605 15111 15602 15622 15627
subst 15604 4578 15602 15628 15626
+ 127 13
+ 252 9636
= 15631 1
+ 5 1927
= 15633 8
refl 15495
law 15635
subst 15634 1915 15102 15624 15636
spec 4541 1 4542
spec 10076 5 15638
subst 15632 15495 15602 15637 15639
= 15594 1922
refl 4561
law 15642
subst 15641 8 13 9877 15643
subst 15595 15630 15602 15640 15644
subst 15595 15602 4578 15629 15645
subst 15596 1915 112 15601 15646
subst 15595 113 17 15169 15647
mp 15592 15593 15648
intro 15649
mp 14352 1377 15650
intro 15651
gen 15652
mp 116 1377 15653
intro 15654
dne 15655
mp 9143 1377 15656
intro 15657
gen 15658
mp 116 1377 15659
intro 15660
dne 15661
intro 15662
intro 15663
gen 15664
gen 15665
gen 15666
mp 126 15591 15667
intro 15668
= 12225 1
spec 106 0 1377
= 2919 1
subst 15672 5 1 1377 12229
mp 15670 15671 15673
intro 15674
intro 15675
gen 15676
gen 15677
mp 111 15669 15678
intro 15679
= 2053 193
spec 100 51 1377
= 1 6
subst 15683 193 289 12268 14899
subst 12253 289 193 15684 12251
mp 15681 15682 15685
intro 15686
gen 15687
mp 103 15680 15688
intro 15689
spec 95 1 1377
spec 3 1 1377
mp 3 15691 15692
intro 15693
gen 15694
mp 98 15690 15695
intro 15696
= 12254 1
spec 90 0 1377
mp 15698 15699 12258
intro 15700
gen 15701
mp 93 15697 15702
intro 15703
* 69 193
* 5 193
* 17 15706
= 15705 15707
imp 84 15708
all 15709
* 59 0
* 1 0
* 5 15712
= 15711 15713
ind 84
* 69 0
= 15716 1
* 5 0
= 2639 70
= 1 15718
mul0 1
law 15721
refl 15712
law 15723
subst 15720 15712 0 15722 15724
refl 15718
law 15726
subst 15719 0 15712 15725 15727
= 1 2639
mul0 5
law 15730
subst 15729 15718 0 15731 15727
subst 1963 15718 15713 15728 15732
mul0 59
law 15734
subst 15717 0 15713 15733 15735
mp 15714 15715 15736
* 406 6
= 15738 1
+ 82 69
* 406 5
+ 15741 406
= 15742 1
+ 83 69
+ 12926 406
= 15745 1
+ 59 5
* 17 15747
+ 69 17
* 112 15749
= 15750 311
* 17 6
= 1 15752
mulS 5 1
law 15754
refl 15706
law 15756
subst 15753 15706 15747 15755 15757
refl 15748
law 15759
subst 15751 15747 15706 15758 15760
= 1 15750
+ 69 1
* 112 15763
+ 12926 311
= 15764 15765
spec 10501 59 10502
spec 15766 5 15767
subst 15762 15748 15744 15768 15760
subst 15746 15748 15707 15761 15769
= 15742 12008
refl 15740
law 15772
subst 15771 82 83 1377 15773
subst 15743 15744 15707 15770 15774
mulS 69 1
law 15776
subst 15739 15740 15707 15775 15777
intro 15778
gen 15779
mp 15710 15737 15780
gen 15781
gen 15782
mp 87 15704 15783
intro 15784
+ 112 17
* 15786 5
= 15787 1
* 1 18
* 5 15786
= 15790 1
+ 5870 64
+ 10285 10308
= 15793 1
+ 70 64
+ 148 10308
= 15796 5778
spec 66 1 1377
spec 65 5 15798
refl 15795
law 15800
subst 15797 64 59 15799 15801
+ 1 10308
= 15793 15803
spec 65 17 15798
refl 15792
law 15806
subst 15804 5870 70 15805 15807
subst 15794 15795 77 15802 15808
* 5 113
+ 10285 59
= 15810 15811
spec 73 17 9731
spec 15812 5 15813
subst 15791 15792 77 15809 15814
* 15786 1
* 1 15786
= 15816 15817
spec 66 18 1377
spec 15818 1 15819
subst 15788 15789 77 15815 15820
gen 15821
gen 15822
gen 15823
mp 81 15785 15824
intro 15825
* 17 14923
* 17 193
+ 69 15828
= 15827 15829
imp 72 15830
all 15831
* 5 12254
+ 59 15718
= 15833 15834
ind 72
* 17 12225
= 15837 1
= 69 1
+ 59 0
+ 69 0
= 15841 15763
refl 15840
law 15843
subst 15842 0 15718 15732 15844
= 1 15841
add0 59
law 15847
subst 15846 15840 59 15848 15844
subst 15839 15840 15834 15845 15849
= 15837 70
refl 15833
law 15852
subst 15851 12254 1 12258 15853
subst 15838 59 15834 15850 15854
mp 15835 15836 15855
* 112 14937
= 15857 1
* 17 9
s 18
* 112 15860
= 15861 1
+ 68 17
* 112 18
+ 15864 112
= 15865 1
+ 71 17
+ 406 148
+ 15868 112
= 15869 1
+ 70 17
+ 69 15871
+ 148 112
+ 406 15873
+ 406 1
= 15874 15875
* 112 6
= 1 15877
mulS 17 1
law 15879
refl 15828
law 15881
subst 15878 15828 15871 15880 15882
refl 15872
law 15884
subst 15876 15871 15828 15883 15885
+ 15868 1
+ 406 5778
= 15887 15888
+ 3021 5
+ 15890 1
+ 3021 8
= 15891 15892
all 15893
spec 23 69 1377
spec 15894 70 15895
spec 15889 17 15896
subst 15870 15872 15829 15886 15897
= 15865 2915
refl 15863
law 15900
subst 15899 68 71 1377 15901
subst 15866 15867 15829 15898 15902
mulS 17 8
law 15904
subst 15862 15863 15829 15903 15905
= 15857 311
addS 5 1
law 15908
refl 15827
law 15910
subst 15907 14923 9 15909 15911
subst 15858 15859 15829 15906 15912
intro 15913
gen 15914
mp 15832 15856 15915
gen 15916
gen 15917
mp 75 15826 15918
intro 15919
= 15706 13786
imp 65 15921
all 15922
= 15712 48
ind 65
= 15718 1
* 0 5
= 1 15927
spec 49 1 1377
refl 48
law 15930
subst 15928 48 0 15929 15931
subst 15926 0 48 15932 15722
mp 15924 15925 15933
= 15752 1
= 15749 1
+ 64 5
* 6 17
= 1 15938
spec 62 1 1377
spec 61 5 15940
refl 13786
law 15942
subst 15939 13786 15937 15941 15943
= 15749 42
refl 15747
law 15946
subst 15945 59 64 1377 15947
subst 15936 15937 13786 15944 15948
subst 15935 15747 13786 15949 15755
intro 15950
gen 15951
mp 15923 15934 15952
gen 15953
mp 67 15920 15954
intro 15955
* 6 193
+ 15706 193
= 15957 15958
imp 61 15959
all 15960
+ 15712 0
= 13910 15962
ind 61
= 13914 1
+ 15718 0
= 1 15966
add0 15712
law 15968
refl 15962
law 15970
subst 15967 15962 15712 15969 15971
subst 1963 15712 15962 15972 15725
subst 15965 0 15962 15973 13918
mp 15963 15964 15974
* 168 6
= 15976 1
+ 12477 168
= 15978 1
+ 60 6
+ 69 5
+ 15981 168
= 15982 1
+ 60 5
s 15984
+ 15981 17
s 15986
= 15987 1
+ 15747 1
s 15989
+ 15749 5
s 15991
= 15992 1
+ 15747 193
+ 15749 6
= 15995 14925
refl 15994
law 15997
subst 15996 15747 15706 15758 15998
= 1 15995
addS 15747 1
law 16001
subst 16000 15994 15990 16002 15998
subst 15993 15994 15958 15999 16003
= 15987 193
+ 15981 1
+ 15763 5
= 16006 16007
+ 502 1
+ 15875 5
= 16009 16010
all 16011
spec 29 59 1377
spec 16012 1 16013
spec 16008 5 16014
refl 15985
law 16016
subst 16005 15984 15989 16015 16017
subst 15988 15990 15958 16004 16018
addS 60 5
law 16020
subst 15983 15985 15958 16019 16021
= 15978 14929
subst 16023 58 60 1377 14038
subst 15979 15980 15958 16022 16024
mulS 6 1
law 16026
subst 15977 14036 15958 16025 16027
intro 16028
gen 16029
mp 15961 15975 16030
gen 16031
mp 63 15956 16032
intro 16033
* 51 193
= 16035 193
imp 56 16036
all 16037
* 51 0
= 16039 0
ind 56
mul0 51
law 16042
mp 16040 16041 16043
* 51 6
= 16045 1
+ 55 51
+ 218 51
= 16048 1
+ 55 0
s 16050
+ 218 0
s 16052
= 16053 1
s 55
= 219 193
refl 16055
law 16057
subst 16056 55 1 1377 16058
= 16053 193
add0 55
law 16061
refl 16051
law 16063
subst 16060 16050 55 16062 16064
subst 16054 16055 193 16059 16065
addS 55 0
law 16067
subst 16049 16051 193 16066 16068
mulS 51 1
law 16070
subst 16046 16047 193 16069 16071
intro 16072
gen 16073
mp 16038 16044 16074
mp 57 16034 16075
intro 16076
= 9678 1
+ 15712 1
+ 15718 5
= 16080 1
= 16080 13
refl 16079
law 16083
subst 16082 15712 0 15722 16084
subst 16081 2 1 15692 16085
mulS 1 0
law 16087
subst 16078 16079 1 16086 16088
gen 16089
mp 54 16077 16090
intro 16091
* 0 193
= 16093 0
imp 49 16094
all 16095
* 0 0
= 16097 0
ind 49
mul0 0
law 16100
mp 16098 16099 16101
* 0 6
= 16103 1
+ 48 0
+ 15927 0
= 16106 1
add0 48
law 16108
subst 16107 48 0 1377 16109
mulS 0 1
law 16111
subst 16104 16105 0 16110 16112
intro 16113
gen 16114
mp 16096 16102 16115
mp 50 16092 16116
intro 16117
= 113 25
imp 16119 5054
= 128 8
= 127 5
imp 16121 16122
all 16123
spec 40 17 1377
spec 16124 5 16125
spec 16120 1 16126
= 135 1
= 14985 1
spec 14 5 12250
subst 16129 13 8 16130 1377
subst 16128 42 8 16131 15021
mp 36 16127 16132
intro 16133
gen 16134
gen 16135
gen 16136
mp 47 16118 16137
intro 16138
+ 17 193
= 16140 14923
imp 16141 37
imp 38 16142
all 16143
= 12225 12254
imp 16145 104
ind 38
subst 15672 12254 1 12258 1377
subst 4883 12225 1 16148 14942
intro 16149
mp 16146 16147 16150
= 14980 9
inj 25 8
law 16153
+ 112 6
= 16155 1
subst 16156 14923 9 15909 1377
= 1 16155
addS 17 1
law 16159
refl 16140
law 16161
subst 16158 16140 14980 16160 16162
subst 14983 16140 9 16157 16163
mp 16152 16154 16164
mp 36 1377 16165
intro 16166
intro 16167
gen 16168
mp 16144 16151 16169
gen 16170
gen 16171
mp 41 16139 16172
intro 16173
+ 112 18
= 16175 1
+ 15786 5
= 16177 1
+ 9636 1
+ 17 112
+ 16180 1
= 16181 10352
spec 9584 17 9585
spec 16182 1 16183
= 16177 13
spec 2916 5 2917
refl 19
law 16187
subst 16185 18 9636 16186 16188
subst 16178 16179 31 16184 16189
= 1 16177
+ 15786 1
= 16192 10351
spec 4580 5 4581
spec 16193 1 16194
subst 16191 19 20 16195 16188
subst 16176 19 31 16190 16196
gen 16197
gen 16198
gen 16199
mp 35 16174 16200
intro 16201
+ 17 13
+ 135 17
= 1 16204
spec 4580 1 4581
spec 9583 5 16206
refl 26
law 16208
subst 16205 26 16203 16207 16209
= 16175 113
refl 20
law 16212
subst 16211 8 13 9877 16213
subst 16176 16203 26 16210 16214
subst 16178 20 26 16215 16195
gen 16216
gen 16217
gen 16218
mp 30 16202 16219
intro 16220
+ 18 193
+ 17 14923
= 16222 16223
imp 21 16224
all 16225
+ 8 0
+ 5 12254
= 16227 16228
ind 21
+ 18 0
= 16231 1
= 18 25
= 1 12225
refl 12254
law 16235
subst 16234 12254 1 12258 16236
refl 8
law 16238
subst 16233 1 12254 16237 16239
add0 8
law 16241
subst 16232 8 16228 16240 16242
mp 16229 16230 16243
+ 15786 6
= 16245 1
s 19
s 16177
= 16248 1
s 20
s 16175
= 16251 1
+ 17 9
+ 112 15860
= 16254 113
= 1 14937
subst 16256 14923 9 15909 14953
refl 16253
law 16258
subst 16255 9 14923 16257 16259
= 1 16254
addS 17 8
law 16262
subst 16261 16253 16250 16263 16259
subst 16252 16253 16223 16260 16264
= 16248 193
refl 16247
law 16267
subst 16266 19 20 1377 16268
subst 16249 16250 16223 16265 16269
addS 18 1
law 16271
subst 16246 16247 16223 16270 16272
intro 16273
gen 16274
mp 16226 16244 16275
gen 16276
gen 16277
mp 24 16221 16278
intro 16279
= 14923 12198
imp 14 16281
all 16282
= 12254 2
ind 14
+ 0 5
= 1 16286
refl 2
law 16288
subst 16287 2 1 15692 16289
subst 15670 1 2 16290 12258
mp 16284 16285 16291
= 15860 1
s 13
= 1 12201
spec 11 1 1377
spec 10 5 16296
subst 16295 12198 16294 16297 12270
= 15860 193
refl 9
law 16300
subst 16299 8 13 1377 16301
subst 16293 16294 12198 16298 16302
subst 14938 9 12198 16303 15909
intro 16304
gen 16305
mp 16283 16292 16306
gen 16307
mp 16 16280 16308
intro 16309
+ 6 193
s 14923
= 16311 16312
imp 10 16313
all 16314
+ 193 0
= 16316 12255
ind 10
+ 6 0
= 16319 1
subst 14876 1 12254 16237 14899
add0 193
law 16322
subst 16320 193 12255 16321 16323
mp 16317 16318 16324
+ 168 6
= 16326 1
s 7
s 12204
= 16329 1
s 9
s 15860
= 16332 193
refl 16331
law 16334
subst 16333 9 14923 16257 16335
= 16329 193
refl 16328
law 16338
subst 16337 7 9 1377 16339
subst 16330 16331 16312 16336 16340
addS 6 1
law 16342
subst 16327 16328 16312 16341 16343
intro 16344
gen 16345
mp 16315 16325 16346
gen 16347
mp 12 16310 16348
intro 16349
+ 0 193
= 16351 193
imp 3 16352
all 16353
+ 0 0
= 16355 0
ind 3
add0 0
law 16358
mp 16356 16357 16359
+ 0 6
= 16361 1
s 2
s 16286
= 16364 193
refl 16363
law 16366
subst 16365 2 1 1377 16367
addS 0 1
law 16369
subst 16362 16363 193 16368 16370
intro 16371
gen 16372
mp 16354 16360 16373
mp 4 16350 16374"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 6 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n2 + (Nat.succ 0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n3) → False)) → False))) → (((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (n1 * n1))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (n1 * n1)))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n3) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n2 + (Nat.succ 0)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n0) + n4) = n3)))) → ((∃ n3 : Nat, ((n1 + n3) = n0)) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (n1 * n1))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (n1 * n1)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n0) + n4) = n3)))))))))) :=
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
