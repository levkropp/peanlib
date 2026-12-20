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
= 121 22
imp 148 6
all 149
imp 150 6
imp 147 151
all 152
all 153
all 154"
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
= 217 112
imp 894 89
all 895
imp 896 89
= 113 51
imp 898 89
all 899
imp 900 89
imp 901 191
= 5 0
imp 903 191
* 5 747
s 905
+ 906 1
= 907 258
imp 908 89
all 909
imp 910 89
+ 263 905
= 127 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 911 917
imp 918 89
imp 251 919
imp 740 920
all 921
all 922
imp 923 834
imp 924 89
imp 925 89
imp 232 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
* 5 127
= 722 935
imp 936 89
all 937
imp 938 89
imp 939 89
imp 337 940
imp 941 89
imp 942 89
imp 934 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 298 948
imp 897 949
imp 950 89
imp 904 951
imp 952 89
imp 953 89
imp 902 954
imp 955 89
imp 956 948
imp 298 957
imp 897 958
all 959
all 960
all 961
= 70 5
imp 963 89
all 964
imp 965 89
imp 192 108
imp 966 967
all 968
all 969
* 5 569
s 971
+ 972 1
= 973 258
imp 974 89
all 975
imp 976 89
+ 263 971
= 127 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 251 985
imp 236 986
all 987
all 988
= 722 219
imp 990 89
all 991
imp 992 89
+ 224 112
= 17 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 993 999
imp 1000 89
imp 1001 89
imp 989 1002
imp 1003 89
imp 1004 89
imp 232 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
= 1 51
imp 1013 1014
all 1015
all 1016
= 722 859
imp 1018 89
all 1019
imp 1020 89
+ 864 112
= 17 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 1021 1027
imp 1028 89
imp 1029 89
imp 853 1030
imp 1031 89
imp 1032 89
imp 232 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
= 169 576
imp 1042 89
all 1043
imp 1044 89
imp 1045 920
all 1046
all 1047
* 620 5
s 1049
= 722 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 112
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1048 1064
imp 1065 89
imp 1066 89
imp 232 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
* 1 112
= 5 1076
imp 1077 89
imp 1075 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1041 1083
all 1084
all 1085
all 1086
= 619 1050
imp 1088 89
all 1089
imp 1090 89
+ 1055 127
= 17 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 1099 89
imp 1048 1100
imp 1101 89
imp 1102 89
imp 232 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1075 104
imp 1111 1112
all 1113
all 1114
all 1115
all 1116
* 5 780
s 1118
+ 1119 1
= 1120 258
imp 1121 89
all 1122
imp 1123 89
+ 263 1118
= 127 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1124 1130
imp 1131 89
imp 251 1132
imp 740 1133
all 1134
all 1135
imp 1136 834
imp 1137 89
imp 1138 89
imp 232 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
+ 747 569
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 1133
all 1153
all 1154
* 252 112
s 1156
+ 1157 1
+ 569 127
s 1159
* 1160 5
s 1161
= 1158 1162
imp 1163 89
all 1164
imp 1165 89
* 1 1162
+ 1167 1156
= 17 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1166 1173
imp 1174 89
imp 1175 89
imp 1155 1176
imp 1177 89
imp 1178 89
imp 232 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1147 1187
all 1188
all 1189
imp 845 1190
all 1191
all 1192
all 1193
= 169 747
imp 1195 89
all 1196
imp 1197 89
imp 1198 1133
all 1199
all 1200
* 846 5
s 1202
= 619 1203
imp 1204 89
all 1205
imp 1206 89
* 1 1203
+ 1208 127
= 17 1209
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
imp 1207 1214
imp 1215 89
imp 1216 89
imp 1201 1217
imp 1218 89
imp 1219 89
imp 232 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1045 1133
all 1229
all 1230
imp 1231 1064
imp 1232 89
imp 1233 89
imp 232 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 966
imp 1228 1243
imp 132 1244
all 1245
all 1246
all 1247
all 1248
all 1249
imp 845 302
all 1251
all 1252
imp 302 1253
all 1254
= 289 252
imp 1256 89
all 1257
imp 1258 89
imp 1242 108
imp 1228 1260
imp 132 1261
imp 1259 1262
all 1263
all 1264
all 1265
all 1266
all 1267
= 217 252
imp 1269 89
all 1270
imp 1271 89
+ 252 1
= 1273 51
imp 1274 89
all 1275
imp 1276 89
= 17 0
imp 1277 1278
= 112 0
imp 1280 1278
v n10
* 5 1282
s 1283
+ 1284 1
= 1285 258
imp 1286 89
all 1287
imp 1288 89
+ 263 1283
= 127 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 1289 1295
imp 1296 89
imp 251 1297
imp 1198 1298
all 1299
all 1300
= 722 1203
imp 1302 89
all 1303
imp 1304 89
+ 1208 112
= 17 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 1305 1311
imp 1312 89
imp 1313 89
imp 1301 1314
imp 1315 89
imp 1316 89
imp 232 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
= 8 252
imp 1326 89
all 1327
imp 1328 89
+ 620 1
= 1330 971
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
all 1341
imp 1342 89
imp 417 1343
imp 1272 1344
imp 1345 89
imp 1281 1346
imp 1347 89
imp 1348 89
imp 1279 1349
imp 1350 89
imp 1147 421
imp 432 1352
imp 1351 1353
imp 417 1354
imp 1272 1355
all 1356
all 1357
all 1358
all 1359
all 1360
= 8 0
imp 1362 89
all 1363
imp 1364 89
imp 1365 191
all 1366
imp 956 191
imp 901 1368
all 1369
all 1370
all 1371
all 1355
all 1373
all 1374
all 1375
all 1376
= 619 5
imp 1378 89
all 1379
imp 1380 89
= 722 17
imp 1382 89
all 1383
imp 1384 89
imp 1381 1385
imp 1147 1386
imp 1351 1387
imp 417 1388
all 1389
all 1390
all 1391
all 1392
all 1393
= 619 112
imp 1395 89
all 1396
imp 1397 89
s 146
+ 1399 1
= 1400 148
imp 1401 89
all 1402
imp 1403 89
imp 108 1404
imp 298 1405
imp 1398 1406
all 1407
all 1408
all 1409
all 1410
imp 1242 186
imp 1228 1412
imp 1398 1413
imp 1272 1414
all 1415
all 1416
all 1417
all 1418
all 1419
= 217 5
imp 1421 89
all 1422
imp 1423 89
imp 845 186
all 1425
all 1426
imp 1424 1427
all 1428
imp 956 436
imp 298 1430
all 1431
all 1432
all 1433
= 25 51
imp 1435 89
all 1436
imp 1437 89
imp 1438 191
= 0 0
imp 1440 191
= 217 17
imp 1442 89
all 1443
imp 1444 89
= 289 0
imp 1446 89
all 1447
imp 1448 89
* 5 112
= 289 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
imp 1365 1455
imp 1456 89
imp 1457 89
imp 845 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 1449 1463
imp 1445 1464
imp 1465 89
imp 1441 1466
imp 1467 89
imp 1468 89
imp 1439 1469
imp 1470 89
imp 1471 191
all 1472
all 1473
imp 903 89
hyp
= 25 168
imp 1477 89
all 1478
imp 1479 89
imp 186 108
imp 1480 1481
spec 125 1 1476
spec 124 193 1483
spec 1482 5 1484
spec 102 1 1476
mp 102 1485 1486
= 128 51
imp 1488 89
all 1489
imp 1490 89
imp 1491 191
imp 1278 191
= 217 127
imp 1494 89
all 1495
imp 1496 89
= 619 253
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
imp 421 1502
imp 1503 89
imp 1504 89
imp 1147 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 550 1510
imp 1497 1511
imp 1512 89
imp 1493 1513
imp 1514 89
imp 1515 89
imp 1492 1516
imp 1517 89
imp 1518 480
imp 550 1519
imp 1277 191
imp 740 1298
all 1522
all 1523
imp 1524 834
imp 1525 89
imp 1526 89
imp 232 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
= 722 971
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
imp 337 1540
imp 1541 89
imp 1542 89
imp 1535 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 298 1548
imp 1272 1549
imp 1550 89
imp 904 1551
imp 1552 89
imp 1553 89
imp 1521 1554
imp 1555 89
imp 1556 436
imp 298 1557
all 1558
spec 1433 17 1476
spec 1559 5 1560
spec 1520 1 1561
= 0 5
imp 1563 89
= 2 17
imp 1565 89
all 1566
imp 1567 89
= 0 1
imp 1569 89
imp 1570 302
imp 97 1571
spec 210 0 1476
spec 1572 5 1573
spec 97 5 1476
mp 1568 1574 1575
refl 0
law 1577
subst 191 0 5 1476 1578
mp 903 1476 1579
intro 1580
mp 1564 1576 1581
mp 298 1562 1582
mp 956 1583 1476
mp 436 1487 1584
mp 204 1476 1585
intro 1586
= 1 5
spec 110 1 1476
spec 109 5 1589
= 1 17
refl 5
law 1592
subst 1591 5 0 1476 1593
= 289 935
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
imp 1365 1599
imp 1600 89
imp 1601 89
imp 934 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1449 1607
imp 897 1608
imp 1609 89
imp 1441 1610
imp 1611 89
imp 1612 89
imp 902 1613
imp 1614 89
= 289 253
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
imp 1365 1620
imp 1621 89
imp 1622 89
imp 1147 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
imp 1449 1628
imp 1497 1629
imp 1630 89
imp 1441 1631
imp 1632 89
imp 1633 89
imp 1492 1634
imp 1635 89
imp 1636 191
spec 1473 17 1476
spec 1637 1 1638
imp 1491 903
imp 191 903
= 169 253
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 204 1646
imp 1647 89
imp 1648 89
imp 1242 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 302 1654
imp 1497 1655
imp 1656 89
imp 1641 1657
imp 1658 89
imp 1659 89
imp 1640 1660
imp 1661 89
subst 1662 5 0 1476 1476
mp 1615 1639 1663
subst 104 0 5 1594 1664
mp 1588 1590 1665
mp 204 1476 1666
intro 1667
mp 1475 1587 1668
intro 1669
dne 1670
intro 1671
gen 1672
gen 1673
gen 1674
intro 1675
mp 1468 1476 1476
intro 1677
intro 1678
mp 1470 1476 1679
intro 1680
dne 1681
mp 1441 1476 1476
intro 1683
intro 1684
mp 1467 1682 1685
intro 1686
dne 1687
mp 1440 1688 1578
intro 1689
gen 1690
gen 1691
mp 1474 1676 1692
intro 1693
imp 901 89
imp 1075 89
all 1696
imp 1147 89
all 1698
imp 1699 89
spec 892 17 1476
spec 1700 5 1701
= 722 5
imp 1703 89
all 1704
imp 1705 89
imp 1278 903
imp 1242 1505
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 550 1712
imp 1497 1713
imp 1714 89
imp 1707 1715
imp 1716 89
imp 1717 89
imp 1640 1718
imp 1719 89
imp 1201 1314
imp 1721 89
imp 1722 89
imp 232 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
= 722 127
imp 1732 89
all 1733
imp 1734 89
imp 1381 1735
imp 1731 1736
imp 1351 1737
imp 417 1738
+ 569 1
= 1740 51
imp 1741 89
all 1742
imp 1743 89
imp 1744 1280
= 127 0
imp 1746 1280
= 217 569
imp 1748 89
all 1749
imp 1750 89
= 169 780
imp 1752 89
all 1753
imp 1754 89
v n11
* 5 1756
s 1757
+ 1758 1
= 1759 258
imp 1760 89
all 1761
imp 1762 89
+ 263 1757
= 127 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 1763 1769
imp 1770 89
imp 251 1771
imp 1755 1772
all 1773
all 1774
s 576
* 1776 5
s 1777
= 722 1778
imp 1779 89
all 1780
imp 1781 89
* 1 1778
+ 1783 112
= 17 1784
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 1782 1789
imp 1790 89
imp 1791 89
imp 1775 1792
imp 1793 89
imp 1794 89
imp 232 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
= 8 569
imp 1804 89
all 1805
imp 1806 89
+ 846 1
= 1808 815
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
imp 1807 1813
imp 1814 89
imp 1815 89
imp 1803 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1259 1821
imp 1751 1822
imp 1823 89
imp 1747 1824
imp 1825 89
imp 1826 89
imp 1745 1827
imp 1828 89
= 1330 5
imp 1830 89
all 1831
imp 1832 89
= 619 17
imp 1834 89
all 1835
imp 1836 89
imp 1833 1837
imp 1535 1838
imp 1829 1839
imp 1259 1840
all 1841
= 289 569
imp 1843 89
all 1844
imp 1845 89
+ 576 1
= 1847 51
imp 1848 89
all 1849
imp 1850 89
imp 1851 1278
= 252 0
imp 1853 1278
= 217 576
imp 1855 89
all 1856
imp 1857 89
v n12
* 5 1859
s 1860
+ 1861 1
= 1862 258
imp 1863 89
all 1864
imp 1865 89
+ 263 1860
= 127 1867
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 1866 1872
imp 1873 89
imp 251 1874
imp 1198 1875
all 1876
all 1877
imp 1878 1314
imp 1879 89
imp 1880 89
imp 232 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
= 8 576
imp 1890 89
all 1891
imp 1892 89
+ 1776 1
= 1894 905
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
imp 1893 1899
imp 1900 89
imp 1901 89
imp 1889 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1846 1907
imp 1858 1908
imp 1909 89
imp 1854 1910
imp 1911 89
imp 1912 89
imp 1852 1913
imp 1914 89
imp 740 1772
all 1916
all 1917
imp 1918 834
imp 1919 89
imp 1920 89
imp 232 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
= 1808 5
imp 1930 89
all 1931
imp 1932 89
imp 1933 1385
imp 1929 1934
imp 1915 1935
imp 1846 1936
all 1937
all 1938
+ 747 1
= 1940 51
imp 1941 89
all 1942
imp 1943 89
imp 1944 1278
= 217 747
imp 1946 89
all 1947
imp 1948 89
v n13
* 5 1950
s 1951
+ 1952 1
= 1953 258
imp 1954 89
all 1955
imp 1956 89
+ 263 1951
= 127 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1957 1963
imp 1964 89
imp 251 1965
imp 1198 1966
all 1967
all 1968
imp 1969 1314
imp 1970 89
imp 1971 89
imp 232 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
= 1330 1118
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
imp 1329 1985
imp 1986 89
imp 1987 89
imp 1980 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 417 1993
imp 1949 1994
imp 1995 89
imp 1281 1996
imp 1997 89
imp 1998 89
imp 1945 1999
imp 2000 89
imp 740 1875
all 2002
all 2003
imp 2004 834
imp 2005 89
imp 2006 89
imp 232 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 1386
imp 2001 2016
imp 417 2017
all 2018
all 2019
all 2020
spec 1393 112 1476
spec 2021 17 2022
spec 1939 5 2023
spec 1842 17 2024
spec 1739 1 2025
mp 550 2026 1476
mp 1720 2027 1476
mp 1075 2028 1476
imp 1731 1381
imp 1535 186
all 2031
spec 1428 112 1476
imp 1491 89
= 1273 5
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
= 7 252
imp 2040 89
all 2041
imp 2042 89
imp 2039 2043
spec 616 112 1476
spec 2044 51 2045
mp 2034 2046 1476
mp 1497 2033 2047
spec 2032 17 2048
spec 2030 1 2049
mp 1075 2050 1476
mp 1706 2029 2051
mp 797 1476 2052
intro 2053
gen 2054
mp 1697 1702 2055
intro 2056
dne 2057
mp 436 1476 2058
intro 2059
imp 1518 191
imp 1491 2061
imp 1556 191
imp 1277 2063
all 2064
spec 1371 17 1476
spec 2065 5 2066
spec 2062 1 2067
mp 901 2068 1476
mp 956 2069 1476
refl 1
law 2071
subst 1588 1 0 2070 2072
subst 480 0 1 2073 1476
mp 436 1476 2074
intro 2075
mp 1695 2060 2076
intro 2077
dne 2078
intro 2079
intro 2080
gen 2081
gen 2082
gen 2083
mp 1434 1694 2084
intro 2085
+ 256 1
= 2087 5
imp 2088 89
all 2089
imp 2090 89
imp 1041 2091
all 2092
imp 1426 2093
all 2094
imp 1013 302
all 2096
ind 1426
imp 236 830
all 2099
all 2100
imp 2101 1002
imp 2102 89
imp 2103 89
imp 232 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 1014
spec 1016 5 1476
spec 2113 1 2114
mp 1013 2115 1476
subst 1588 1 51 2116 2072
spec 92 51 1476
subst 302 51 1 2117 2118
intro 2119
gen 2120
mp 2097 2098 2121
s 356
+ 2123 1
= 2124 17
imp 2125 89
all 2126
imp 2127 89
= 2124 6
imp 2129 89
all 2130
imp 2131 89
+ 857 1
= 2133 168
imp 2134 89
all 2135
imp 2136 89
= 2133 5
imp 2138 89
all 2139
imp 2140 89
imp 186 2141
imp 2137 2142
s 620
+ 2144 1
= 2145 17
imp 2146 89
all 2147
imp 2148 89
= 2145 5
imp 2150 89
all 2151
imp 2152 89
imp 108 2153
imp 2149 2154
all 2155
spec 125 256 1476
spec 2156 193 2157
spec 2143 5 2158
= 2133 6
imp 2160 89
all 2161
imp 2162 89
imp 1381 2163
spec 175 168 1476
spec 2164 1 2165
spec 2030 1 1476
mp 1075 2167 1476
mp 1706 2166 2168
mp 2132 2159 2169
= 169 1776
imp 2171 89
all 2172
imp 2173 89
imp 2174 920
all 2175
all 2176
* 2144 5
s 2178
= 619 2179
imp 2180 89
all 2181
imp 2182 89
* 1 2179
+ 2184 127
= 17 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2183 2190
imp 2191 89
imp 2192 89
imp 2177 2193
imp 2194 89
imp 2195 89
imp 232 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
= 722 356
imp 2205 89
all 2206
imp 2207 89
= 619 618
imp 2209 89
all 2210
imp 2211 89
s 747
= 169 2213
imp 2214 89
all 2215
imp 2216 89
imp 2217 1133
all 2218
all 2219
s 846
* 2221 5
s 2222
= 722 2223
imp 2224 89
all 2225
imp 2226 89
* 1 2223
+ 2228 112
= 17 2229
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
imp 2227 2234
imp 2235 89
imp 2236 89
imp 2220 2237
imp 2238 89
imp 2239 89
imp 232 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 186
imp 1228 2249
imp 2212 2250
imp 1272 2251
= 1330 620
imp 2253 89
all 2254
imp 2255 89
imp 1755 1298
all 2257
all 2258
= 619 1778
imp 2260 89
all 2261
imp 2262 89
+ 1783 127
= 17 2264
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
imp 2263 2269
imp 2270 89
imp 2271 89
imp 2259 2272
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
s 780
= 169 2284
imp 2285 89
all 2286
imp 2287 89
imp 2288 1298
all 2289
all 2290
s 1776
* 2292 5
s 2293
= 722 2294
imp 2295 89
all 2296
imp 2297 89
* 1 2294
+ 2299 112
= 17 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 2298 2305
imp 2306 89
imp 2307 89
imp 2291 2308
imp 2309 89
imp 2310 89
imp 232 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 2319 186
imp 2283 2320
imp 2256 2321
imp 1751 2322
all 2323
= 1808 112
imp 2325 89
all 2326
imp 2327 89
= 169 1282
imp 2329 89
all 2330
imp 2331 89
imp 2332 1772
all 2333
all 2334
* 2213 5
s 2336
= 619 2337
imp 2338 89
all 2339
imp 2340 89
* 1 2337
+ 2342 127
= 17 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2341 2348
imp 2349 89
imp 2350 89
imp 2335 2351
imp 2352 89
imp 2353 89
imp 232 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 1045 1772
all 2363
all 2364
imp 2365 1064
imp 2366 89
imp 2367 89
imp 232 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 186
imp 2362 2377
imp 2328 2378
imp 1858 2379
all 2380
all 2381
imp 1878 1217
imp 2383 89
imp 2384 89
imp 232 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 1045 1875
all 2394
all 2395
imp 2396 1064
imp 2397 89
imp 2398 89
imp 232 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 186
imp 2393 2408
imp 1398 2409
imp 1949 2410
all 2411
all 2412
all 2413
spec 1419 112 1476
spec 2414 17 2415
spec 2382 168 2416
spec 2324 1 2417
spec 2252 5 2418
mp 1497 2419 1476
spec 92 168 1476
mp 2208 2420 2421
mp 1075 2422 1476
mp 2204 2423 1476
mp 436 2170 2424
mp 2128 1476 2425
intro 2426
gen 2427
mp 1697 1702 2428
intro 2429
dne 2430
intro 2431
gen 2432
intro 2433
gen 2434
mp 2095 2122 2435
intro 2436
gen 2437
mp 1429 2086 2438
intro 2439
* 17 252
+ 2441 1
= 2442 5
imp 2443 89
all 2444
imp 2445 89
= 169 2441
imp 2447 89
all 2448
imp 2449 89
* 112 569
= 722 2451
imp 2452 89
all 2453
imp 2454 89
+ 2451 1
= 2456 5
imp 2457 89
all 2458
imp 2459 89
imp 2460 1706
imp 2455 2461
imp 108 1381
imp 1837 2463
all 2464
spec 125 6 1476
spec 2465 935 2466
spec 2462 1 2467
* 51 17
s 2469
+ 2470 1
= 2471 2441
imp 2472 89
all 2473
imp 2474 89
= 169 2470
imp 2476 89
all 2477
imp 2478 89
* 51 112
s 2480
= 722 2481
imp 2482 89
all 2483
imp 2484 89
+ 2481 1
= 2486 5
imp 2487 89
all 2488
imp 2489 89
imp 2490 1706
imp 2485 2491
spec 2465 219 2466
spec 2492 935 2493
= 6 219
= 168 1
imp 2496 1706
spec 110 6 1476
spec 2497 219 2498
+ 51 5
= 1 2470
= 2470 1
+ 5 51
= 25 42
spec 15 5 1476
spec 2504 51 2505
+ 17 51
= 1 2507
= 2507 1
+ 5 0
s 2510
+ 17 0
s 2512
= 2513 193
add0 5
law 2515
refl 2511
law 2517
subst 2514 2510 5 2516 2518
addS 5 0
law 2520
subst 2509 2511 6 2519 2521
refl 2503
law 2523
subst 2508 2503 6 2522 2524
= 2470 193
spec 56 5 1476
refl 219
law 2528
subst 2526 218 5 2527 2529
subst 2502 6 2503 2525 2530
subst 2502 2503 2500 2506 2531
subst 2501 219 2500 2532 2529
subst 2496 2503 2500 2506 2525
subst 2496 2500 219 2533 2534
mp 2495 2499 2535
mp 2479 2494 2536
* 252 17
+ 2538 1
= 2539 2441
imp 2540 89
all 2541
imp 2542 89
= 2471 2538
imp 2544 89
all 2545
imp 2546 89
* 569 112
= 2486 2548
imp 2549 89
all 2550
imp 2551 89
+ 2548 1
= 2553 5
imp 2554 89
all 2555
imp 2556 89
imp 2557 2490
imp 2552 2558
* 51 127
s 2560
+ 2561 1
= 2562 17
imp 2563 89
all 2564
imp 2565 89
= 2562 5
imp 2567 89
all 2568
imp 2569 89
imp 108 2570
imp 2566 2571
all 2572
* 127 5
spec 125 219 1476
spec 2573 2574 2575
spec 2559 935 2576
= 25 17
imp 2578 89
all 2579
imp 2580 89
* 569 5
= 2486 2582
imp 2583 89
all 2584
imp 2585 89
imp 121 2586
imp 550 2587
imp 1751 2588
* 576 5
= 2471 2590
imp 2591 89
all 2592
imp 2593 89
imp 108 2594
imp 298 2595
imp 1858 2596
all 2597
= 2471 148
imp 2599 89
all 2600
imp 2601 89
imp 108 2602
imp 298 2603
imp 897 2604
all 2605
all 2606
spec 1410 51 1476
spec 2607 127 2608
spec 2598 5 2609
spec 2589 5 2610
mp 1272 2611 1476
imp 2259 1792
imp 2613 89
imp 2614 89
imp 232 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 302
imp 1929 302
all 2625
spec 1254 127 1476
= 289 216
imp 2628 89
all 2629
imp 2630 89
imp 1424 302
imp 2631 2632
imp 108 302
imp 298 2634
all 2635
spec 125 51 1476
spec 2636 216 2637
spec 2633 127 2638
spec 102 51 1476
mp 2631 2639 2640
mp 1272 2641 1476
mp 1259 2627 2642
spec 2626 112 2643
spec 2624 5 2644
mp 1228 2645 1476
mp 298 2612 2646
spec 92 5 1476
mp 2581 2647 2648
mp 2547 2577 2649
= 2574 935
= 2538 1
imp 2652 2557
spec 110 2574 1476
spec 2653 935 2654
* 252 1
* 1 252
= 2656 2657
spec 66 127 1476
spec 2658 5 2659
mp 2651 2655 2660
mp 2543 2650 2661
mp 2475 2537 2662
mp 2450 2468 2663
* 127 576
s 2665
+ 2666 1
= 2667 2223
imp 2668 89
all 2669
imp 2670 89
+ 2228 2665
= 17 2672
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
imp 2671 2677
imp 2678 89
imp 2679 89
imp 2220 2680
imp 2681 89
imp 2682 89
imp 232 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
= 1330 127
imp 2692 89
all 2693
imp 2694 89
* 252 747
s 2696
+ 2697 1
= 2698 2294
imp 2699 89
all 2700
imp 2701 89
+ 2299 2696
= 17 2703
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
imp 2702 2708
imp 2709 89
imp 2710 89
imp 2291 2711
imp 2712 89
imp 2713 89
imp 232 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 1325 2460
imp 2722 2723
imp 2695 2724
imp 1846 2725
= 289 576
imp 2727 89
all 2728
imp 2729 89
= 1808 252
imp 2731 89
all 2732
imp 2733 89
s 1282
= 169 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 1772
all 2740
all 2741
s 2213
* 2743 5
s 2744
= 619 2745
imp 2746 89
all 2747
imp 2748 89
* 1 2745
+ 2750 127
= 17 2751
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
imp 2749 2756
imp 2757 89
imp 2758 89
imp 2742 2759
imp 2760 89
imp 2761 89
imp 232 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 1803 108
imp 2770 2771
imp 2734 2772
imp 2730 2773
all 2774
= 289 747
imp 2776 89
all 2777
imp 2778 89
= 1894 112
imp 2780 89
all 2781
imp 2782 89
s 1756
= 169 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 1875
all 2789
all 2790
s 2284
* 2792 5
s 2793
= 619 2794
imp 2795 89
all 2796
imp 2797 89
* 1 2794
+ 2799 127
= 17 2800
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
imp 2798 2805
imp 2806 89
imp 2807 89
imp 2791 2808
imp 2809 89
imp 2810 89
imp 232 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 2407 108
imp 2819 2820
imp 2783 2821
imp 2779 2822
all 2823
all 2824
= 289 780
imp 2826 89
all 2827
imp 2828 89
imp 1969 1217
imp 2830 89
imp 2831 89
imp 232 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 1045 1966
all 2841
all 2842
imp 2843 1064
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
imp 2854 108
imp 2840 2855
imp 132 2856
imp 2829 2857
all 2858
all 2859
all 2860
spec 1267 127 1476
spec 2861 356 2862
spec 2825 17 2863
spec 2775 935 2864
spec 2726 1 2865
mp 1259 2866 2642
mp 1398 2867 1476
* 112 747
s 2869
+ 2870 1
= 2871 2294
imp 2872 89
all 2873
imp 2874 89
+ 2299 2869
= 17 2876
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
imp 2875 2881
imp 2882 89
imp 2883 89
imp 2291 2884
imp 2885 89
imp 2886 89
imp 232 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2623 2895
imp 850 1772
all 2897
all 2898
* 112 780
s 2900
+ 2901 1
= 2902 859
imp 2903 89
all 2904
imp 2905 89
+ 864 2900
= 17 2907
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
imp 2906 2912
imp 2913 89
imp 2914 89
imp 2899 2915
imp 2916 89
imp 2917 89
imp 232 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 1929 2926
all 2927
spec 887 127 1476
spec 2928 112 2929
spec 2896 5 2930
mp 1228 2931 1476
mp 2691 2868 2932
mp 1242 2933 1476
mp 2446 2664 2934
intro 2935
intro 2936
intro 2937
intro 2938
gen 2939
gen 2940
gen 2941
gen 2942
gen 2943
mp 1420 2440 2944
intro 2945
* 618 17
+ 2947 1
= 2948 148
imp 2949 89
all 2950
imp 2951 89
= 1400 2947
imp 2953 89
all 2954
imp 2955 89
* 620 112
= 1158 2957
imp 2958 89
all 2959
imp 2960 89
+ 2957 1
= 2962 5
imp 2963 89
all 2964
imp 2965 89
= 1158 5
imp 2967 89
all 2968
imp 2969 89
imp 2966 2970
imp 2961 2971
* 569 127
s 2973
+ 2974 1
= 2975 17
imp 2976 89
all 2977
imp 2978 89
= 2975 5
imp 2980 89
all 2981
imp 2982 89
imp 108 2983
imp 2979 2984
all 2985
* 356 5
s 148
spec 125 2988 1476
spec 2986 2987 2989
spec 2972 70 2990
+ 146 51
+ 2992 1
= 2993 2947
imp 2994 89
all 2995
imp 2996 89
= 1400 2992
imp 2998 89
all 2999
imp 3000 89
+ 1156 51
= 1158 3002
imp 3003 89
all 3004
imp 3005 89
+ 3002 1
= 3007 5
imp 3008 89
all 3009
imp 3010 89
imp 3011 2970
imp 3006 3012
+ 148 51
spec 2986 3014 2989
spec 3013 2987 3015
= 2988 3014
= 1399 1
imp 3018 2970
spec 110 2988 1476
spec 3019 3014 3020
+ 51 1450
= 1 2992
= 2992 1
+ 1450 51
* 17 127
+ 3026 1
+ 1 3026
= 3027 3028
spec 15 1450 1476
spec 3029 51 3030
+ 1 51
= 2992 3032
* 127 1
* 1 127
= 3034 3035
spec 66 112 1476
spec 3036 5 3037
refl 3014
law 3039
subst 3033 148 1450 3038 3040
subst 3024 3025 3022 3031 3041
subst 3023 3014 3022 3042 3040
s 1450
+ 3026 51
= 1 3045
= 3045 1
+ 1450 0
s 3048
+ 3026 0
s 3050
= 3051 193
add0 1450
law 3053
refl 3049
law 3055
subst 3052 3048 1450 3054 3056
addS 1450 0
law 3058
subst 3047 3049 3044 3057 3059
refl 3025
law 3061
subst 3046 3025 3044 3060 3062
= 1399 193
refl 2988
law 3065
subst 3064 148 1450 3038 3066
subst 3018 3044 3025 3063 3067
subst 3018 3025 3022 3031 3068
subst 3018 3022 3014 3043 3069
mp 3017 3021 3070
mp 3001 3016 3071
+ 146 17
+ 3073 1
= 3074 2947
imp 3075 89
all 3076
imp 3077 89
= 2993 3073
imp 3079 89
all 3080
imp 3081 89
+ 1156 112
= 3007 3083
imp 3084 89
all 3085
imp 3086 89
+ 3083 1
= 3088 5
imp 3089 89
all 3090
imp 3091 89
imp 3092 3011
imp 3087 3093
+ 2973 51
+ 3095 1
= 3096 17
imp 3097 89
all 3098
imp 3099 89
= 3096 5
imp 3101 89
all 3102
imp 3103 89
imp 108 3104
imp 3100 3105
all 3106
+ 148 5
spec 125 3014 1476
spec 3107 3108 3109
spec 3094 2987 3110
= 147 146
imp 3112 89
all 3113
imp 3114 89
+ 1156 1
= 3116 1156
imp 3117 89
all 3118
imp 3119 89
+ 1156 5
= 3007 3121
imp 3122 89
all 3123
imp 3124 89
imp 302 3125
imp 3120 3126
+ 2973 1
= 3128 2973
imp 3129 89
all 3130
imp 3131 89
+ 2973 17
+ 3133 1
+ 2973 5
= 3134 3135
imp 3136 89
all 3137
imp 3138 89
imp 108 3139
imp 3132 3140
all 3141
* 576 252
+ 3143 1
= 3144 112
imp 3145 89
all 3146
imp 3147 89
+ 3143 17
+ 3149 1
= 3150 135
imp 3151 89
all 3152
imp 3153 89
imp 108 3154
imp 3148 3155
all 3156
all 3157
spec 144 148 1476
spec 3158 148 3159
spec 3142 51 3160
spec 3127 5 3161
spec 92 148 1476
mp 3115 3162 3163
mp 298 3164 1476
mp 3082 3111 3165
= 3108 2987
= 3073 1
imp 3168 3092
spec 110 3108 1476
spec 3169 2987 3170
+ 5 1450
= 1 2947
= 2947 1
+ 51 112
* 3175 5
+ 51 127
* 3177 17
= 3178 1
+ 218 148
+ 2469 146
= 3181 1
+ 5 148
+ 17 146
= 3184 25
refl 3183
law 3186
subst 3185 148 1450 3038 3187
+ 1 146
= 3181 3189
refl 3180
law 3191
subst 3190 218 5 2527 3192
subst 3182 3183 3172 3188 3193
* 3177 1
+ 55 3034
= 3195 3196
* 2500 1
+ 55 59
= 3198 3199
all 3200
spec 80 51 1476
spec 3201 112 3202
spec 3197 5 3203
subst 3179 3180 3172 3194 3204
* 1 17
= 2947 3206
= 618 1
+ 112 51
+ 1 127
= 128 3210
spec 15 112 1476
spec 3211 51 3212
+ 127 51
= 1 3214
= 3214 1
+ 112 0
s 3217
+ 127 0
s 3219
= 3220 193
add0 112
law 3222
refl 3218
law 3224
subst 3221 3217 112 3223 3225
addS 112 0
law 3227
subst 3216 3218 356 3226 3228
refl 3209
law 3230
subst 3215 3209 356 3229 3231
subst 3208 3209 3175 3213 3232
refl 2987
law 3234
subst 3207 356 3175 3233 3235
subst 3174 3176 3172 3205 3236
subst 3173 2987 3172 3237 3235
+ 1450 5
spec 3029 5 3030
= 3073 42
refl 3108
law 3242
subst 3241 148 1450 3038 3243
subst 3168 3239 3172 3240 3244
subst 3168 3172 2987 3238 3245
mp 3167 3171 3246
mp 3078 3166 3247
mp 2997 3072 3248
mp 2956 2991 3249
= 2962 2574
imp 3251 89
all 3252
imp 3253 89
imp 121 3254
imp 2695 3255
* 846 17
+ 3257 1
* 252 5
= 3258 3259
imp 3260 89
all 3261
imp 3262 89
imp 108 3263
imp 2734 3264
all 3265
* 1776 17
+ 3267 1
= 3268 148
imp 3269 89
all 3270
imp 3271 89
imp 108 3272
imp 2783 3273
all 3274
all 3275
spec 157 356 1476
spec 3276 17 3277
spec 3266 5 3278
spec 3256 1 3279
mp 1398 3280 1476
mp 108 3281 1476
mp 2952 3250 3282
intro 3283
intro 3284
intro 3285
gen 3286
gen 3287
gen 3288
gen 3289
mp 1411 2946 3290
intro 3291
imp 432 89
imp 345 480
spec 616 5 1476
spec 3294 17 3295
= 619 127
imp 3297 89
all 3298
imp 3299 89
spec 181 112 1476
= 1330 17
imp 3302 89
all 3303
imp 3304 89
imp 108 1833
imp 3305 3306
= 1808 17
imp 3308 89
all 3309
imp 3310 89
imp 108 1933
imp 3311 3312
all 3313
spec 125 356 1476
spec 3314 1 3315
spec 3307 112 3316
mp 1381 3317 1476
= 113 127
imp 3319 89
all 3320
imp 3321 89
imp 1045 1298
all 3323
all 3324
imp 3325 1064
imp 3326 89
imp 3327 89
imp 232 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 1329
imp 3322 3337
imp 1829 3338
imp 1259 3339
imp 1851 1746
imp 1853 1746
imp 2332 1875
all 3343
all 3344
= 722 2337
imp 3346 89
all 3347
imp 3348 89
+ 2342 112
= 17 3350
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
imp 3349 3355
imp 3356 89
imp 3357 89
imp 3345 3358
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
imp 3369 1902
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 1846 3374
imp 1858 3375
imp 3376 89
imp 3342 3377
imp 3378 89
imp 3379 89
imp 3341 3380
imp 3381 89
= 25 252
imp 3383 89
all 3384
imp 3385 89
imp 1929 1807
imp 3386 3387
imp 3382 3388
imp 1846 3389
all 3390
= 569 0
imp 3392 1278
= 8 747
imp 3394 89
all 3395
imp 3396 89
+ 2213 1
= 3398 1118
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
imp 3397 3403
imp 3404 89
imp 3405 89
imp 1980 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 2730 3411
imp 1949 3412
imp 3413 89
imp 3393 3414
imp 3415 89
imp 3416 89
imp 1945 3417
imp 3418 89
imp 2015 1893
imp 432 3420
imp 3419 3421
imp 2730 3422
all 3423
all 3424
+ 780 1
= 3426 51
imp 3427 89
all 3428
imp 3429 89
imp 3430 1278
= 217 780
imp 3432 89
all 3433
imp 3434 89
v n14
* 5 3436
s 3437
+ 3438 1
= 3439 258
imp 3440 89
all 3441
imp 3442 89
+ 263 3437
= 127 3444
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
imp 3443 3449
imp 3450 89
imp 251 3451
imp 1198 3452
all 3453
all 3454
imp 3455 1314
imp 3456 89
imp 3457 89
imp 232 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
= 1330 1283
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
imp 1329 3471
imp 3472 89
imp 3473 89
imp 3466 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 417 3479
imp 3435 3480
imp 3481 89
imp 1281 3482
imp 3483 89
imp 3484 89
imp 3431 3485
imp 3486 89
imp 740 1966
all 3488
all 3489
imp 3490 834
imp 3491 89
imp 3492 89
imp 232 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 421
imp 432 3502
imp 3487 3503
imp 417 3504
all 3505
all 3506
all 3507
spec 1376 127 1476
spec 3508 112 3509
spec 3425 17 3510
spec 3391 5 3511
spec 3340 1 3512
mp 417 3513 1476
mp 1351 3514 1476
mp 432 3515 1476
mp 1147 3516 1476
mp 421 3318 3517
mp 3300 3301 3518
intro 3519
mp 3293 3296 3520
intro 3521
intro 3522
intro 3523
intro 3524
gen 3525
gen 3526
gen 3527
gen 3528
gen 3529
mp 1394 3292 3530
intro 3531
imp 1277 89
imp 1751 3340
imp 1858 3390
all 3535
imp 1949 3423
all 3537
all 3538
imp 3435 3505
all 3540
all 3541
all 3542
spec 1360 127 1476
spec 3543 112 3544
spec 3539 17 3545
spec 3536 5 3546
spec 3534 1 3547
= 1740 5
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
= 7 569
imp 3554 89
all 3555
imp 3556 89
imp 3553 3557
spec 616 127 1476
spec 3558 51 3559
mp 3533 3560 1476
mp 1272 3548 3561
mp 417 3562 1476
mp 1351 3563 1476
mp 432 3564 1476
mp 1147 3565 1476
mp 421 1476 3566
intro 3567
imp 236 1133
all 3569
all 3570
imp 3571 1002
imp 3572 89
imp 3573 89
imp 232 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 236 1298
all 3583
all 3584
imp 3585 1002
imp 3586 89
imp 3587 89
imp 232 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 1014
spec 1016 127 1476
spec 3597 1 3598
imp 568 1298
all 3600
all 3601
s 2987
= 619 3603
imp 3604 89
all 3605
imp 3606 89
* 1 3603
+ 3608 127
= 17 3609
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
imp 3607 3614
imp 3615 89
imp 3616 89
imp 3602 3617
imp 3618 89
imp 3619 89
imp 232 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
= 25 0
imp 3629 89
all 3630
imp 3631 89
spec 1366 5 1476
imp 1744 191
imp 1746 191
imp 1929 1816
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 1259 3640
imp 1751 3641
imp 3642 89
imp 3635 3643
imp 3644 89
imp 3645 89
imp 3634 3646
imp 3647 89
imp 3648 191
imp 1744 3649
imp 1851 191
= 722 905
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
imp 337 3656
imp 3657 89
imp 3658 89
imp 2015 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 298 3664
imp 1858 3665
imp 3666 89
imp 904 3667
imp 3668 89
imp 3669 89
imp 3651 3670
imp 3671 89
imp 3672 191
imp 1851 3673
all 3674
spec 1371 127 1476
spec 3675 112 3676
spec 3650 17 3677
mp 1277 3678 1476
mp 1351 3679 1476
subst 121 17 0 3680 1476
mp 3632 3633 3681
subst 3628 5 0 3682 1476
mp 3582 3599 3683
subst 1588 1 51 3684 2072
subst 1329 51 1 3685 1476
mp 421 1476 3686
intro 3687
mp 3533 3568 3688
intro 3689
dne 3690
intro 3691
intro 3692
intro 3693
intro 3694
gen 3695
gen 3696
gen 3697
gen 3698
gen 3699
mp 1377 3532 3700
intro 3701
mp 902 1476 1476
intro 3703
intro 3704
mp 955 1476 3705
intro 3706
dne 3707
mp 901 3708 1476
intro 3709
intro 3710
gen 3711
gen 3712
gen 3713
mp 1372 3702 3714
intro 3715
spec 214 1 1476
spec 213 0 3717
mp 1365 3718 1476
spec 97 1 1476
mp 97 3719 3720
intro 3721
gen 3722
mp 1367 3716 3723
intro 3724
imp 3648 3640
imp 1259 3726
imp 1751 3727
imp 3672 3664
imp 298 3729
imp 1858 3730
all 3731
spec 961 127 1476
spec 3732 112 3733
spec 3728 17 3734
mp 1272 3735 1476
mp 417 3736 1476
mp 1351 3737 1476
= 128 17
imp 3739 89
all 3740
imp 3741 89
imp 108 692
imp 3742 3743
all 3744
spec 125 5 1476
spec 3745 1 3746
spec 123 127 3747
imp 3325 1100
imp 3749 89
imp 3750 89
imp 232 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
= 128 252
imp 3760 89
all 3761
imp 3762 89
imp 1198 1772
all 3764
all 3765
= 1330 1203
imp 3767 89
all 3768
imp 3769 89
+ 1208 252
= 17 3771
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
imp 3770 3776
imp 3777 89
imp 3778 89
imp 3766 3779
imp 3780 89
imp 3781 89
imp 232 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 1803 121
imp 3790 3791
imp 3763 3792
imp 2730 3793
= 1273 569
imp 3795 89
all 3796
imp 3797 89
imp 1755 1875
all 3799
all 3800
imp 3801 2272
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
imp 3369 108
imp 3812 3813
imp 3798 3814
imp 2779 3815
all 3816
= 1740 112
imp 3818 89
all 3819
imp 3820 89
imp 2332 1966
all 3822
all 3823
imp 3824 2351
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
imp 3835 2855
imp 3821 3836
imp 2829 3837
all 3838
all 3839
= 289 1282
imp 3841 89
all 3842
imp 3843 89
imp 3455 1217
imp 3845 89
imp 3846 89
imp 232 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 1045 3452
all 3856
all 3857
imp 3858 1064
imp 3859 89
imp 3860 89
imp 232 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3869 108
imp 3855 3870
imp 132 3871
imp 3844 3872
all 3873
all 3874
all 3875
spec 1267 252 1476
spec 3876 17 3877
spec 3840 112 3878
spec 3817 5 3879
spec 3794 1 3880
spec 2633 252 2638
mp 2631 3882 2640
mp 1751 3883 1476
mp 1846 3881 3884
mp 3322 3885 1476
mp 3759 3886 1476
mp 1325 3887 1476
mp 108 3748 3888
mp 1329 3889 1476
intro 3890
mp 1334 1476 1476
intro 3892
intro 3893
mp 1336 1476 3894
intro 3895
dne 3896
mp 1334 3891 3897
intro 3898
mp 1329 1476 1476
intro 3900
intro 3901
mp 1336 1476 3902
intro 3903
dne 3904
mp 1329 3899 3905
intro 3906
mp 1337 1476 1476
intro 3908
intro 3909
mp 1339 1476 3910
intro 3911
dne 3912
mp 1337 3907 3913
intro 3914
mp 1325 1476 1476
intro 3916
intro 3917
mp 1339 1476 3918
intro 3919
dne 3920
mp 1325 3915 3921
intro 3922
mp 1340 3923 1476
mp 3386 1476 3924
intro 3925
gen 3926
mp 1342 3738 3927
intro 3928
dne 3929
intro 3930
intro 3931
intro 3932
intro 3933
intro 3934
gen 3935
gen 3936
gen 3937
gen 3938
gen 3939
mp 1361 3725 3940
intro 3941
= 311 5
imp 3943 89
all 3944
imp 3945 89
imp 192 121
imp 3946 3947
spec 969 5 1476
spec 3948 1 3949
= 1273 127
imp 3951 89
all 3952
imp 3953 89
= 1330 1778
imp 3955 89
all 3956
imp 3957 89
+ 1783 252
= 17 3959
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
imp 3958 3964
imp 3965 89
imp 3966 89
imp 2259 3967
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
imp 1325 3946
imp 3978 3979
imp 3954 3980
= 1740 252
imp 3982 89
all 3983
imp 3984 89
imp 1803 966
imp 2362 3986
imp 3985 3987
all 3988
= 1847 112
imp 3990 89
all 3991
imp 3992 89
= 169 1756
imp 3994 89
all 3995
imp 3996 89
imp 3997 1875
all 3998
all 3999
* 2284 5
s 4001
= 619 4002
imp 4003 89
all 4004
imp 4005 89
* 1 4002
+ 4007 127
= 17 4008
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
imp 4006 4013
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
imp 2407 966
imp 4027 4028
imp 3993 4029
all 4030
all 4031
imp 2854 966
imp 2840 4033
imp 132 4034
all 4035
all 4036
all 4037
spec 1249 127 1476
spec 4038 112 4039
spec 4032 17 4040
spec 3989 5 4041
spec 3981 1 4042
mp 132 4043 1476
mp 1228 4044 1476
mp 1242 4045 1476
mp 966 3950 4046
imp 302 1570
spec 189 0 1476
spec 4048 1 4049
imp 1325 302
mp 1259 2627 1476
spec 2626 17 4052
spec 4051 1 4053
mp 1242 4054 1476
mp 302 4050 4055
subst 1588 1 0 1476 2072
mp 1569 4056 4057
intro 4058
mp 192 4047 4059
intro 4060
intro 4061
intro 4062
intro 4063
gen 4064
gen 4065
gen 4066
gen 4067
gen 4068
mp 1268 3942 4069
intro 4070
imp 1041 302
all 4072
imp 1252 4073
all 4074
ind 1252
mp 2097 4076 2121
= 722 2179
imp 4078 89
all 4079
imp 4080 89
+ 2184 112
= 17 4082
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
imp 4081 4087
imp 4088 89
imp 4089 89
imp 2177 4090
imp 4091 89
imp 4092 89
imp 232 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
= 5 3035
imp 4102 89
imp 1731 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4101 4108
imp 850 1133
all 4110
all 4111
imp 4112 1030
imp 4113 89
imp 4114 89
imp 232 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
= 5 2657
imp 4124 89
imp 3336 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4123 4130
all 4131
spec 1086 17 1476
spec 4132 5 4133
spec 4109 1 4134
mp 1041 4135 1476
mp 1077 1476 1476
intro 4137
intro 4138
mp 1079 1476 4139
intro 4140
dne 4141
subst 1591 5 1076 4142 1593
spec 309 1 1476
spec 308 112 4144
imp 1731 302
spec 4146 1 1476
mp 1075 1476 1476
intro 4148
intro 4149
mp 1079 1476 4150
intro 4151
dne 4152
mp 1075 4147 4153
mp 302 4145 4154
mp 417 4155 1476
subst 302 1076 5 4143 4156
mp 298 1476 4157
intro 4158
gen 4159
mp 1082 4136 4160
intro 4161
dne 4162
intro 4163
gen 4164
intro 4165
gen 4166
mp 4075 4077 4167
intro 4168
gen 4169
mp 1255 4071 4170
intro 4171
imp 1929 89
all 4173
imp 2015 89
all 4175
imp 4176 89
spec 892 252 1476
spec 4177 1 4178
= 3034 112
imp 4180 89
all 4181
imp 4182 89
= 2656 5
imp 4184 89
all 4185
imp 4186 89
imp 1775 3967
imp 4188 89
imp 4189 89
imp 232 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
s 2548
+ 4199 1
= 4200 1778
imp 4201 89
all 4202
imp 4203 89
+ 1783 2548
= 17 4205
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
imp 4204 4210
imp 4211 89
imp 4212 89
imp 1775 4213
imp 4214 89
imp 4215 89
imp 232 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
* 576 127
s 4225
+ 4226 1
= 4227 2337
imp 4228 89
all 4229
imp 4230 89
+ 2342 4225
= 17 4232
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 4231 4237
imp 4238 89
imp 4239 89
imp 3345 4240
imp 4241 89
imp 4242 89
imp 232 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
= 2574 1
imp 3369 4252
imp 4251 4253
imp 3997 1966
all 4255
all 4256
imp 4257 4016
imp 4258 89
imp 4259 89
imp 232 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
= 722 4002
imp 4269 89
all 4270
imp 4271 89
+ 4007 112
= 17 4273
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
imp 4272 4278
imp 4279 89
imp 4280 89
imp 4257 4281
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
imp 4292 104
imp 4268 4293
all 4294
imp 3858 1100
imp 4296 89
imp 4297 89
imp 232 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 3869 104
imp 4306 4307
all 4308
all 4309
spec 1116 569 1476
spec 4310 127 4311
spec 4295 311 4312
spec 4254 17 4313
imp 568 1875
all 4315
all 4316
= 4227 3603
imp 4318 89
all 4319
imp 4320 89
+ 3608 4225
= 17 4322
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
imp 4321 4327
imp 4328 89
imp 4329 89
imp 4317 4330
imp 4331 89
imp 4332 89
imp 232 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
+ 1756 576
= 169 4342
imp 4343 89
all 4344
imp 4345 89
imp 4346 1875
all 4347
all 4348
* 576 112
s 4350
+ 4351 1
+ 780 252
s 4353
* 4354 5
s 4355
= 4352 4356
imp 4357 89
all 4358
imp 4359 89
* 1 4356
+ 4361 4350
= 17 4362
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
imp 4360 4367
imp 4368 89
imp 4369 89
imp 4349 4370
imp 4371 89
imp 4372 89
imp 232 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 2407 4381
+ 1859 569
= 169 4383
imp 4384 89
all 4385
imp 4386 89
imp 4387 1966
all 4388
all 4389
* 747 112
s 4391
+ 4392 1
+ 1282 127
s 4394
* 4395 5
s 4396
= 4393 4397
imp 4398 89
all 4399
imp 4400 89
* 1 4397
+ 4402 4391
= 17 4403
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
imp 4401 4408
imp 4409 89
imp 4410 89
imp 4390 4411
imp 4412 89
imp 4413 89
imp 232 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 3501 4422
all 4423
= 1808 2337
imp 4425 89
all 4426
imp 4427 89
+ 2342 569
= 17 4429
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
imp 4428 4434
imp 4435 89
imp 4436 89
imp 2335 4437
imp 4438 89
imp 4439 89
imp 232 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4000 4281
imp 4449 89
imp 4450 89
imp 232 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 740 3452
all 4460
all 4461
imp 4462 834
imp 4463 89
imp 4464 89
imp 232 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
+ 1950 569
= 169 4474
imp 4475 89
all 4476
imp 4477 89
imp 4478 3452
all 4479
all 4480
+ 1756 127
s 4482
* 4483 5
s 4484
= 1158 4485
imp 4486 89
all 4487
imp 4488 89
* 1 4485
+ 4490 1156
= 17 4491
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
imp 4489 4496
imp 4497 89
imp 4498 89
imp 4481 4499
imp 4500 89
imp 4501 89
imp 232 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4473 4510
all 4511
all 4512
imp 4459 4513
v n15
* 5 4515
s 4516
+ 4517 1
= 4518 258
imp 4519 89
all 4520
imp 4521 89
+ 263 4516
= 127 4523
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
imp 4522 4528
imp 4529 89
imp 251 4530
imp 740 4531
all 4532
all 4533
imp 4534 834
imp 4535 89
imp 4536 89
imp 232 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 1152 4531
all 4546
all 4547
imp 4548 1176
imp 4549 89
imp 4550 89
imp 232 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 4545 4559
all 4560
all 4561
imp 3501 4562
all 4563
spec 1193 569 1476
spec 4564 252 4565
spec 4514 112 4566
mp 4448 4567 1476
spec 4424 5 4568
spec 4382 1 4569
mp 1929 4570 1476
subst 4341 532 127 1476 4571
mp 4224 4314 4572
mp 4198 4573 1476
= 311 311
= 3034 2574
imp 4576 89
spec 4577 1 1476
refl 311
law 4579
mp 4575 4578 4580
intro 4581
subst 4187 311 17 4574 4582
mp 4183 1476 4583
intro 4584
gen 4585
mp 4174 4179 4586
intro 4587
dne 4588
mp 315 1476 4589
intro 4590
gen 4591
mp 131 1476 4592
intro 4593
dne 4594
intro 4595
intro 4596
intro 4597
gen 4598
gen 4599
gen 4600
gen 4601
gen 4602
mp 1250 4172 4603
intro 4604
+ 747 846
= 169 4606
imp 4607 89
all 4608
imp 4609 89
imp 4610 1133
all 4611
all 4612
+ 569 618
s 4614
* 4615 5
s 4616
= 1158 4617
imp 4618 89
all 4619
imp 4620 89
* 1 4617
+ 4622 1156
= 17 4623
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
imp 4621 4628
imp 4629 89
imp 4630 89
imp 4613 4631
imp 4632 89
imp 4633 89
imp 232 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4123 4642
all 4643
imp 1189 4644
all 4645
imp 236 920
all 4647
all 4648
imp 4649 1002
imp 4650 89
imp 4651 89
imp 232 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
+ 576 0
= 169 4661
imp 4662 89
all 4663
imp 4664 89
imp 4665 920
all 4666
all 4667
* 127 112
s 4669
+ 4670 1
+ 252 0
s 4672
* 4673 5
s 4674
= 4671 4675
imp 4676 89
all 4677
imp 4678 89
* 1 4675
+ 4680 4669
= 17 4681
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
imp 4679 4686
imp 4687 89
imp 4688 89
imp 4668 4689
imp 4690 89
imp 4691 89
imp 232 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4660 4700
all 4701
ind 1189
+ 747 0
= 169 4704
imp 4705 89
all 4706
imp 4707 89
imp 4708 1133
all 4709
all 4710
+ 569 0
s 4712
* 4713 5
s 4714
= 722 4715
imp 4716 89
all 4717
imp 4718 89
* 1 4715
+ 4720 112
= 17 4721
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
imp 4719 4726
imp 4727 89
imp 4728 89
imp 4711 4729
imp 4730 89
imp 4731 89
imp 232 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
= 1 69
= 70 17
imp 3582 1014
spec 1016 112 1476
spec 4743 1 4744
mp 4660 4745 1476
subst 1588 1 51 4746 2072
spec 53 5 1476
subst 4742 51 1 4747 4748
refl 59
law 4750
subst 4741 59 5 4749 4751
imp 568 1133
all 4753
all 4754
= 1330 3603
imp 4756 89
all 4757
imp 4758 89
+ 3608 252
= 17 4760
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
imp 4759 4765
imp 4766 89
imp 4767 89
imp 4755 4768
imp 4769 89
imp 4770 89
imp 232 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
= 1 3217
add0 17
law 4781
refl 2512
law 4783
subst 4780 2512 17 4782 4784
subst 4779 17 2512 4785 1476
subst 4740 5 59 4752 4786
intro 4787
gen 4788
mp 4702 4703 4789
imp 2174 1298
all 4791
all 4792
imp 4793 4090
imp 4794 89
imp 4795 89
imp 232 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 3766 1314
imp 4805 89
imp 4806 89
imp 232 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
* 1 569
= 5 4816
imp 4817 89
imp 4815 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4804 4823
imp 2899 1030
imp 4825 89
imp 4826 89
imp 232 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
* 1 576
= 5 4836
imp 4837 89
imp 2407 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4835 4843
all 4844
spec 1086 127 1476
spec 4845 5 4846
spec 4824 1 4847
mp 4123 4848 1476
+ 780 1776
= 169 4850
imp 4851 89
all 4852
imp 4853 89
imp 4854 1298
all 4855
all 4856
+ 576 620
s 4858
* 4859 5
s 4860
= 2975 4861
imp 4862 89
all 4863
imp 4864 89
* 1 4861
+ 4866 2973
= 17 4867
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
imp 4865 4872
imp 4873 89
imp 4874 89
imp 4857 4875
imp 4876 89
imp 4877 89
imp 232 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
+ 1282 2213
= 169 4887
imp 4888 89
all 4889
imp 4890 89
imp 4891 1772
all 4892
all 4893
s 4606
* 4895 5
s 4896
= 722 4897
imp 4898 89
all 4899
imp 4900 89
* 1 4897
+ 4902 112
= 17 4903
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
imp 4901 4908
imp 4909 89
imp 4910 89
imp 4894 4911
imp 4912 89
imp 4913 89
imp 232 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
* 311 252
* 2574 569
= 4924 1
* 112 2657
* 127 971
= 4927 3034
subst 1591 5 2657 1476 1593
refl 4926
law 4930
subst 4928 2657 5 4929 4931
* 1 854
= 1 4927
= 4927 1
* 1076 252
* 935 1
* 5 3034
= 4937 4938
spec 86 1 1476
spec 85 112 4940
spec 4939 252 4941
= 4924 4816
spec 3036 1 3037
refl 4923
law 4945
subst 4943 311 1076 4944 4946
= 1 4924
* 2574 1
* 127 59
= 4949 4950
* 3259 1
* 252 59
= 4952 4953
all 4954
spec 86 112 1476
spec 4955 1 4956
spec 4951 252 4957
subst 4948 4923 4926 4958 4946
subst 4935 4923 4936 4947 4959
subst 4935 4936 4933 4942 4960
subst 4934 4926 4933 4961 4931
subst 4925 4936 4933 4942 4947
subst 4925 4933 4926 4962 4963
subst 4925 4926 148 4932 4964
imp 568 1772
all 4966
all 4967
* 4225 780
s 4969
+ 4970 1
= 4971 3603
imp 4972 89
all 4973
imp 4974 89
+ 3608 4969
= 17 4976
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
imp 4975 4981
imp 4982 89
imp 4983 89
imp 4968 4984
imp 4985 89
imp 4986 89
imp 232 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
s 133
+ 127 168
+ 252 112
s 4998
= 4999 1
+ 17 127
+ 51 5001
+ 252 356
= 1 5003
= 5003 1
+ 51 17
+ 127 5006
+ 252 3175
= 5008 1
+ 51 133
+ 51 4998
= 5011 289
+ 1 252
= 1273 5013
spec 15 127 1476
spec 5014 17 5015
refl 5010
law 5017
subst 5012 133 5001 5016 5018
+ 252 289
+ 51 1273
= 5020 5021
+ 569 8
+ 5 1740
= 5023 5024
all 5025
spec 34 127 1476
spec 5026 51 5027
spec 5022 17 5028
subst 5009 5010 5002 5019 5029
= 5003 1273
= 356 1
+ 1 112
= 113 5033
spec 15 17 1476
spec 5034 51 5035
= 1 3209
= 3209 1
= 3218 193
refl 2513
law 5040
subst 5039 2512 17 4782 5041
addS 17 0
law 5043
subst 5038 2513 168 5042 5044
refl 2507
law 5046
subst 5037 2507 168 5045 5047
subst 5032 2507 5006 5036 5048
refl 4997
law 5050
subst 5031 168 5006 5049 5051
subst 5005 5007 5002 5030 5052
subst 5004 4997 5002 5053 5051
+ 5001 51
+ 112 252
+ 5056 51
= 5057 1
+ 17 3177
+ 112 289
+ 51 113
= 5060 5061
+ 127 8
+ 5 128
= 5063 5064
all 5065
spec 34 17 1476
spec 5066 51 5067
spec 5062 127 5068
+ 17 3214
+ 252 51
+ 112 5071
= 5072 113
spec 5014 51 5015
refl 5070
law 5075
subst 5073 3214 3177 5074 5076
+ 5056 1
+ 112 1273
= 5078 5079
+ 127 5
+ 5081 1
= 5082 5063
all 5083
spec 23 17 1476
spec 5084 127 5085
spec 5080 51 5086
subst 5058 5070 5059 5077 5087
subst 5058 5059 5002 5069 5088
s 5001
= 1 5057
+ 5001 0
s 5092
+ 5056 0
s 5094
= 5095 193
add0 5001
law 5097
refl 5093
law 5099
subst 5096 5092 5001 5098 5100
addS 5001 0
law 5102
subst 5058 5093 5090 5101 5103
refl 5055
law 5105
subst 5091 5055 5090 5104 5106
= 4999 193
refl 4996
law 5109
subst 5108 133 5001 5016 5110
subst 5000 5090 5055 5107 5111
subst 5000 5055 5002 5089 5112
subst 5000 5002 4997 5054 5113
+ 780 576
= 169 5115
imp 5116 89
all 5117
imp 5118 89
imp 5119 1298
all 5120
all 5121
+ 576 252
s 5123
* 5124 5
s 5125
= 4200 5126
imp 5127 89
all 5128
imp 5129 89
* 1 5126
+ 5131 2548
= 17 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5130 5137
imp 5138 89
imp 5139 89
imp 5122 5140
imp 5141 89
imp 5142 89
imp 232 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
+ 1282 747
= 169 5152
imp 5153 89
all 5154
imp 5155 89
imp 5156 1772
all 5157
all 5158
s 1148
* 5160 5
s 5161
= 722 5162
imp 5163 89
all 5164
imp 5165 89
* 1 5162
+ 5167 112
= 17 5168
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
imp 5166 5173
imp 5174 89
imp 5175 89
imp 5159 5176
imp 5177 89
imp 5178 89
imp 232 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
s 5152
= 169 5188
imp 5189 89
all 5190
imp 5191 89
imp 5192 1772
all 5193
all 5194
s 5160
* 5196 5
s 5197
= 2902 5198
imp 5199 89
all 5200
imp 5201 89
* 1 5198
+ 5203 2900
= 17 5204
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
imp 5202 5209
imp 5210 89
imp 5211 89
imp 5195 5212
imp 5213 89
imp 5214 89
imp 232 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5187 5223
imp 850 1875
all 5225
all 5226
* 112 1282
s 5228
+ 5229 1
= 5230 859
imp 5231 89
all 5232
imp 5233 89
+ 864 5228
= 17 5235
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
imp 5234 5240
imp 5241 89
imp 5242 89
imp 5227 5243
imp 5244 89
imp 5245 89
imp 232 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 2015 5254
all 5255
spec 887 252 1476
spec 5256 133 5257
spec 5224 311 5258
= 4352 5162
imp 5260 89
all 5261
imp 5262 89
+ 5167 4350
= 17 5264
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 5263 5269
imp 5270 89
imp 5271 89
imp 5159 5272
imp 5273 89
imp 5274 89
imp 232 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 4815 5283
spec 5284 1 1476
mp 3336 5285 1476
mp 5151 5259 5286
subst 4995 4996 4997 5114 5287
subst 4922 4923 148 4965 5288
intro 5289
mp 4124 1476 1476
intro 5291
intro 5292
mp 4126 1476 5293
intro 5294
dne 5295
mp 4124 5290 5296
intro 5297
mp 3336 1476 1476
intro 5299
intro 5300
mp 4126 1476 5301
intro 5302
dne 5303
mp 3336 5298 5304
intro 5305
mp 4127 5306 1476
mp 4886 1476 5307
intro 5308
gen 5309
mp 4129 4849 5310
intro 5311
dne 5312
intro 5313
gen 5314
intro 5315
gen 5316
mp 4646 4790 5317
intro 5318
gen 5319
gen 5320
gen 5321
mp 1194 4605 5322
intro 5323
imp 4101 104
imp 2204 5325
all 5326
all 5327
imp 1115 5328
all 5329
= 619 219
imp 5331 89
all 5332
imp 5333 89
+ 224 127
= 17 5335
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
imp 5334 5340
imp 5341 89
imp 5342 89
imp 2101 5343
imp 5344 89
imp 5345 89
imp 232 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 2112 104
imp 5354 5355
all 5356
all 5357
ind 1115
= 17 1
imp 4660 1014
spec 1016 17 1476
spec 5361 1 5362
mp 2112 5363 1476
subst 1588 1 51 5364 2072
spec 5361 5 5362
mp 5354 5366 1476
subst 5360 51 1 5365 5367
intro 5368
intro 5369
gen 5370
gen 5371
mp 5358 5359 5372
= 17 3035
imp 5374 89
imp 1731 5375
imp 5376 89
imp 5377 89
all 5378
imp 2623 4125
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 2248 5384
imp 850 1298
all 5386
all 5387
imp 5388 1030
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
imp 2376 4818
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5399 5404
all 5405
spec 1086 112 1476
spec 5406 17 5407
spec 5385 5 5408
mp 2204 5409 1476
= 17 2657
imp 5411 89
imp 2623 5412
imp 5413 89
imp 5414 89
all 5415
= 619 2223
imp 5417 89
all 5418
imp 5419 89
+ 2228 127
= 17 5421
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
imp 5420 5426
imp 5427 89
imp 5428 89
imp 2220 5429
imp 5430 89
imp 5431 89
imp 232 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 2335 3358
imp 5441 89
imp 5442 89
imp 232 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 4818
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 2319 5456
spec 4845 112 4846
spec 5457 5 5458
mp 5440 5459 1476
= 112 17
= 127 1
* 17 569
= 5463 1
= 1 112
mp 5411 1476 1476
intro 5466
intro 5467
mp 5413 1476 5468
intro 5469
dne 5470
refl 17
law 5472
subst 5465 17 2657 5471 5473
= 5463 4816
= 1330 2337
imp 5476 89
all 5477
imp 5478 89
+ 2342 252
= 17 5480
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
imp 5479 5485
imp 5486 89
imp 5487 89
imp 2335 5488
imp 5489 89
imp 5490 89
imp 232 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5451 5360
imp 5499 5500
imp 4459 104
imp 4027 5502
all 5503
spec 5504 5 1476
spec 5501 1 5505
= 112 253
imp 5507 89
imp 2283 5508
mp 2283 1476 1476
intro 5510
intro 5511
mp 5509 1476 5512
intro 5513
dne 5514
mp 2283 5506 5515
mp 2623 1476 1476
intro 5517
intro 5518
mp 5413 1476 5519
intro 5520
dne 5521
mp 2623 5516 5522
refl 253
law 5524
subst 5475 5 1 5523 5525
subst 5464 2657 17 5474 5526
mp 5507 1476 1476
intro 5528
intro 5529
mp 5509 1476 5530
intro 5531
dne 5532
subst 5462 253 17 5527 5533
mp 5461 1476 5534
intro 5535
gen 5536
mp 5416 5460 5537
intro 5538
dne 5539
mp 37 1476 5540
intro 5541
gen 5542
mp 5379 5410 5543
intro 5544
dne 5545
intro 5546
intro 5547
gen 5548
gen 5549
intro 5550
gen 5551
mp 5330 5373 5552
gen 5553
mp 1117 5324 5554
intro 5555
imp 5379 89
= 112 2657
imp 5558 89
imp 2623 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
* 620 17
s 5565
= 7 5566
imp 5567 89
all 5568
imp 5569 89
* 1 5566
+ 5571 5
= 112 5572
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
imp 5570 5577
imp 5578 89
imp 5579 89
all 5580
= 252 244
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 242 5586
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
all 5591
spec 393 5 1476
spec 5592 1 5593
spec 391 112 5594
= 127 4816
imp 5596 89
imp 5451 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
spec 5600 1 1476
= 127 225
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
imp 223 5608
imp 5609 89
= 569 244
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
imp 242 5615
imp 5616 89
= 569 1125
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
imp 1124 5622
imp 5623 89
imp 5617 5624
imp 1198 5625
all 5626
all 5627
= 169 1203
imp 5629 89
all 5630
imp 5631 89
+ 1208 17
= 127 5633
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 5632 5638
imp 5639 89
imp 5640 89
imp 5628 5641
imp 5642 89
imp 5643 89
imp 5610 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
spec 2621 17 1476
= 217 2470
imp 5651 89
all 5652
imp 5653 89
* 1 2470
+ 5655 51
= 112 5656
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
imp 5654 5661
imp 5662 89
* 256 127
s 5664
= 907 5665
imp 5666 89
all 5667
imp 5668 89
* 1 5665
+ 5670 905
= 252 5671
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 5669 5676
imp 5677 89
imp 804 5678
imp 1045 5679
all 5680
all 5681
imp 5682 5580
imp 5683 89
imp 5684 89
imp 5663 5685
imp 5686 89
spec 5647 5 1476
mp 5663 1476 1476
= 722 2213
imp 5690 89
all 5691
imp 5692 89
= 7 441
imp 5694 89
all 5695
imp 5696 89
* 1 441
+ 5698 5
= 569 5699
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
imp 5697 5704
imp 5705 89
* 2123 252
s 5707
= 1120 5708
imp 5709 89
all 5710
imp 5711 89
* 1 5708
+ 5713 1118
= 569 5714
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 5712 5719
imp 5720 89
imp 5706 5721
imp 5693 5722
* 256 569
s 5724
= 1285 5725
imp 5726 89
all 5727
imp 5728 89
* 1 5725
+ 5730 1283
= 576 5731
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
imp 5729 5736
imp 5737 89
imp 585 5738
imp 2288 5739
all 5740
spec 5741 5 1476
spec 5723 1 5742
= 1847 1776
imp 5744 89
all 5745
imp 5746 89
= 722 747
imp 5748 89
all 5749
imp 5750 89
= 1940 5
imp 5752 89
all 5753
imp 5754 89
imp 5755 1706
imp 5751 5756
spec 2465 569 2466
spec 5757 846 5758
mp 1045 5759 1476
spec 102 569 1476
mp 5747 5760 5761
mp 2174 5743 5762
mp 804 5763 1476
intro 5764
intro 5765
gen 5766
gen 5767
mp 5682 1476 5768
mp 5579 5769 1476
intro 5770
mp 5684 5689 5771
intro 5772
mp 5687 5688 5773
intro 5774
mp 5649 5650 5775
intro 5776
mp 2623 1476 5777
* 2144 17
s 5779
= 973 5780
imp 5781 89
all 5782
imp 5783 89
* 1 5780
+ 5785 971
= 112 5786
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
imp 5784 5791
imp 5792 89
= 619 5780
imp 5794 89
all 5795
imp 5796 89
+ 5785 127
= 112 5798
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
imp 5797 5803
imp 5804 89
* 2221 112
s 5806
= 1330 5807
imp 5808 89
all 5809
imp 5810 89
* 1 5807
+ 5812 252
= 127 5813
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
imp 5811 5818
imp 5819 89
= 7 5807
imp 5821 89
all 5822
imp 5823 89
+ 5812 5
= 127 5825
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
imp 5824 5830
imp 5831 89
imp 5832 5462
imp 5820 5833
* 2292 127
s 5835
= 169 5836
imp 5837 89
all 5838
imp 5839 89
* 1 5836
+ 5841 17
= 252 5842
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
imp 5840 5847
imp 5848 89
= 7 5836
imp 5850 89
all 5851
imp 5852 89
+ 5841 5
= 252 5854
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
imp 5853 5859
imp 5860 89
imp 5861 104
imp 5849 5862
all 5863
= 169 441
imp 5865 89
all 5866
imp 5867 89
+ 5698 17
= 569 5869
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
imp 5868 5874
imp 5875 89
imp 5706 104
imp 5876 5877
all 5878
all 5879
= 576 519
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
imp 517 5885
imp 5886 89
= 576 674
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
imp 673 5892
imp 5893 89
imp 5894 104
imp 5887 5895
all 5896
all 5897
all 5898
spec 687 17 1476
spec 5899 5 5900
spec 5880 618 5901
spec 5864 112 5902
spec 5834 2657 5903
mp 5805 5904 1476
= 1808 846
imp 5906 89
all 5907
imp 5908 89
* 846 112
s 5910
= 7 5911
imp 5912 89
all 5913
imp 5914 89
* 1 5911
+ 5916 5
= 127 5917
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
imp 5915 5922
imp 5923 89
= 817 5807
imp 5925 89
all 5926
imp 5927 89
+ 5812 815
= 127 5929
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
imp 5928 5934
imp 5935 89
imp 5924 5936
imp 5909 5937
imp 2174 5679
all 5939
spec 5940 127 1476
spec 5938 1 5941
spec 92 618 1476
mp 2256 5942 5943
mp 5579 5944 1476
mp 5793 5905 5945
mp 5558 5778 5946
intro 5947
mp 5561 5603 5948
intro 5949
mp 5602 1476 5950
intro 5951
gen 5952
mp 5581 5595 5953
intro 5954
dne 5955
intro 5956
mp 1029 1476 1476
intro 5958
intro 5959
mp 1031 1476 5960
intro 5961
dne 5962
mp 1029 5957 5963
intro 5964
mp 853 1476 1476
intro 5966
intro 5967
mp 1031 1476 5968
intro 5969
dne 5970
mp 853 5965 5971
intro 5972
mp 1032 1476 1476
intro 5974
intro 5975
mp 1034 1476 5976
intro 5977
dne 5978
mp 1032 5973 5979
intro 5980
mp 232 1476 1476
intro 5982
intro 5983
mp 1034 1476 5984
intro 5985
dne 5986
mp 232 5981 5987
intro 5988
mp 1035 5989 1476
mp 5564 1476 5990
intro 5991
gen 5992
mp 1037 1476 5993
intro 5994
dne 5995
mp 5557 1476 5996
intro 5997
gen 5998
mp 1040 1476 5999
intro 6000
dne 6001
intro 6002
gen 6003
gen 6004
gen 6005
mp 1087 5556 6006
intro 6007
= 5 51
= 17 51
= 619 2470
imp 6011 89
all 6012
imp 6013 89
+ 5655 127
= 112 6015
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
imp 6014 6020
imp 6021 89
= 7 2470
imp 6023 89
all 6024
imp 6025 89
+ 5655 5
= 112 6027
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
imp 6026 6032
imp 6033 89
= 112 1
imp 6034 6035
imp 6022 6036
= 169 2481
imp 6038 89
all 6039
imp 6040 89
* 1 2481
+ 6042 17
= 127 6043
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 6041 6048
imp 6049 89
= 7 2481
imp 6051 89
all 6052
imp 6053 89
+ 6042 5
= 127 6055
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 6054 6060
imp 6061 89
imp 6062 104
imp 6050 6063
all 6064
= 569 519
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
imp 517 6070
imp 6071 89
= 569 674
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
imp 673 6077
imp 6078 89
imp 6079 104
imp 6072 6080
all 6081
all 6082
all 6083
spec 687 5 1476
spec 6084 1 6085
spec 685 0 6086
spec 6065 17 6087
spec 6037 51 6088
mp 1001 6089 1476
mp 232 6090 1476
intro 6091
mp 1001 1476 1476
intro 6093
intro 6094
mp 1003 1476 6095
intro 6096
dne 6097
mp 1001 6092 6098
intro 6099
mp 989 1476 1476
intro 6101
intro 6102
mp 1003 1476 6103
intro 6104
dne 6105
mp 989 6100 6106
intro 6107
mp 1004 1476 1476
intro 6109
intro 6110
mp 1006 1476 6111
intro 6112
dne 6113
mp 1004 6108 6114
intro 6115
mp 1006 1476 5984
intro 6117
dne 6118
mp 232 6116 6119
intro 6120
mp 1007 6121 1476
mp 6010 1476 6122
intro 6123
gen 6124
mp 1009 1476 6125
intro 6126
dne 6127
mp 6009 1476 6128
intro 6129
gen 6130
mp 1012 1476 6131
intro 6132
dne 6133
intro 6134
gen 6135
gen 6136
mp 1017 6008 6137
intro 6138
+ 148 1
= 6140 17
imp 6141 89
all 6142
imp 6143 89
= 113 148
imp 6145 89
all 6146
imp 6147 89
= 128 146
imp 6149 89
all 6150
imp 6151 89
= 147 5
imp 6153 89
all 6154
imp 6155 89
imp 6156 692
imp 6152 6157
= 1273 17
imp 6159 89
all 6160
imp 6161 89
imp 108 2038
imp 6162 6163
all 6164
spec 125 17 1476
spec 6165 70 6166
spec 6158 5 6167
= 128 2574
imp 6169 89
all 6170
imp 6171 89
imp 302 6172
spec 332 17 1476
spec 6173 1 6174
spec 1572 1 1573
mp 97 6176 3720
subst 191 0 1 1476 1578
mp 191 1476 6178
intro 6179
mp 1570 6177 6180
mp 302 6175 6181
mp 6148 6168 6182
= 148 1
imp 6184 6156
spec 110 70 1476
spec 6185 5 6186
mp 963 6187 1476
mp 6144 6183 6188
intro 6189
* 17 0
mul0 17
law 6192
= 148 311
refl 70
law 6195
subst 6194 1 0 1476 6196
subst 6184 6191 0 6193 6197
= 1 148
subst 6199 70 5 1476 6196
subst 5360 70 0 6198 6200
mp 903 1476 6201
intro 6202
mp 192 6190 6203
mp 117 1476 6204
intro 6205
gen 6206
mp 965 1476 6207
intro 6208
dne 6209
intro 6210
intro 6211
gen 6212
gen 6213
mp 970 6139 6214
intro 6215
mp 953 1476 1476
intro 6217
intro 6218
mp 955 1476 6219
intro 6220
dne 6221
mp 950 1476 1476
intro 6223
intro 6224
mp 952 6222 6225
intro 6226
dne 6227
mp 897 6228 1476
mp 298 6229 1476
intro 6230
intro 6231
intro 6232
gen 6233
gen 6234
gen 6235
mp 962 6216 6236
intro 6237
imp 1041 89
all 6239
imp 6240 89
imp 891 6241
all 6242
imp 1013 89
all 6244
imp 6245 89
ind 891
spec 6244 51 1476
spec 287 1 1476
mp 287 6248 6249
intro 6250
mp 6246 6247 6251
imp 4101 89
all 6253
imp 6254 89
spec 6253 3206 1476
s 2451
+ 6257 1
= 6258 2179
imp 6259 89
all 6260
imp 6261 89
+ 2184 2451
= 17 6263
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
imp 6262 6268
imp 6269 89
imp 6270 89
imp 2177 6271
imp 6272 89
imp 6273 89
imp 232 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 1075 6282
* 112 576
s 6284
+ 6285 1
= 6286 859
imp 6287 89
all 6288
imp 6289 89
+ 864 6284
= 17 6291
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
imp 6290 6296
imp 6297 89
imp 6298 89
imp 4112 6299
imp 6300 89
imp 6301 89
imp 232 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 1147 6310
all 6311
spec 887 17 1476
spec 6312 5 6313
spec 6283 1 6314
mp 845 6315 1476
mp 884 6256 6316
intro 6317
mp 6255 1476 6318
intro 6319
gen 6320
mp 890 1476 6321
intro 6322
dne 6323
intro 6324
gen 6325
mp 6243 6252 6326
gen 6327
mp 893 6238 6328
intro 6329
* 127 569
s 6331
+ 6332 1
= 6333 2179
imp 6334 89
all 6335
imp 6336 89
+ 2184 6331
= 17 6338
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
imp 6337 6343
imp 6344 89
imp 6345 89
imp 2177 6346
imp 6347 89
imp 6348 89
imp 232 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
* 252 576
s 6358
+ 6359 1
= 6360 2223
imp 6361 89
all 6362
imp 6363 89
+ 2228 6358
= 17 6365
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
imp 6364 6370
imp 6371 89
imp 6372 89
imp 2220 6373
imp 6374 89
imp 6375 89
imp 232 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
= 7 438
imp 6385 89
all 6386
imp 6387 89
* 1 438
+ 6389 5
= 569 6390
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
imp 6388 6395
imp 6396 89
imp 6397 251
imp 2217 6398
all 6399
all 6400
imp 6401 89
imp 6372 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
all 6408
imp 585 251
imp 2288 6410
all 6411
all 6412
imp 6413 89
imp 2307 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
= 780 749
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 746 6427
imp 6428 89
imp 6429 251
imp 740 6430
all 6431
all 6432
imp 6433 89
imp 736 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
all 6442
all 6443
spec 772 5 1476
spec 6444 1 6445
spec 770 356 6446
spec 6422 3026 6447
* 569 747
s 6449
+ 6450 1
= 6451 2294
imp 6452 89
all 6453
imp 6454 89
+ 2299 6449
= 17 6456
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
imp 6455 6461
imp 6462 89
imp 6463 89
imp 2291 6464
imp 6465 89
imp 6466 89
imp 232 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
* 576 780
s 6476
+ 6477 1
= 6478 2745
imp 6479 89
all 6480
imp 6481 89
+ 2750 6476
= 17 6483
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
imp 6482 6488
imp 6489 89
imp 6490 89
imp 2742 6491
imp 6492 89
imp 6493 89
imp 232 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
= 112 225
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
imp 223 6507
imp 6508 89
= 252 1290
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
imp 1289 6514
imp 6515 89
imp 5588 6516
imp 2288 6517
all 6518
all 6519
= 112 6456
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
imp 6455 6525
imp 6526 89
imp 6527 89
imp 6520 6528
imp 6529 89
imp 6530 89
imp 6509 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
spec 6500 5 1476
spec 6534 1 1476
= 217 2481
imp 6539 89
all 6540
imp 6541 89
+ 6042 51
= 127 6543
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
imp 6542 6548
imp 6549 89
= 289 846
imp 6551 89
all 6552
imp 6553 89
= 289 1776
imp 6555 89
all 6556
imp 6557 89
= 7 2561
imp 6559 89
all 6560
imp 6561 89
* 1 2561
+ 6563 5
= 252 6564
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
imp 6562 6569
imp 6570 89
imp 6571 6034
imp 6558 6572
spec 6400 0 1476
spec 6573 51 6574
spec 293 252 1476
mp 6554 6575 6576
mp 6550 6577 1476
mp 232 1476 6578
= 5 576
imp 6580 89
* 256 252
s 6582
= 1120 6583
imp 6584 89
all 6585
imp 6586 89
* 1 6583
+ 6588 1118
= 569 6589
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
imp 6587 6594
imp 6595 89
= 2087 2213
imp 6597 89
all 6598
imp 6599 89
= 2124 2284
imp 6601 89
all 6602
imp 6603 89
* 2123 569
s 6605
= 7 6606
imp 6607 89
all 6608
imp 6609 89
* 1 6606
+ 6611 5
= 576 6612
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
imp 6610 6617
imp 6618 89
* 2123 127
s 6620
= 7 6621
imp 6622 89
all 6623
imp 6624 89
* 1 6621
+ 6626 5
= 252 6627
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
imp 6625 6632
imp 6633 89
imp 6619 6634
imp 6604 6635
* 1 747
imp 756 6397
imp 2739 6638
all 6639
spec 6640 6 1476
spec 6636 6637 6641
imp 1706 2132
spec 175 6 1476
spec 6643 576 6644
mp 1198 6645 1476
mp 6600 6642 6646
= 722 780
imp 6648 89
all 6649
imp 6650 89
* 356 569
s 6652
= 7 6653
imp 6654 89
all 6655
imp 6656 89
* 1 6653
+ 6658 5
= 576 6659
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
imp 6657 6664
imp 6665 89
= 1285 6606
imp 6667 89
all 6668
imp 6669 89
+ 6611 1283
= 576 6671
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
imp 6670 6676
imp 6677 89
imp 6666 6678
imp 6651 6679
* 256 576
s 6681
= 1759 6682
imp 6683 89
all 6684
imp 6685 89
* 1 6682
+ 6687 1757
= 747 6688
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 6686 6693
imp 6694 89
imp 756 6695
imp 2332 6696
all 6697
spec 6698 5 1476
spec 6680 1 6699
mp 1198 6700 1476
all 6640
imp 2788 790
all 6703
all 6704
= 722 2284
imp 6706 89
all 6707
imp 6708 89
imp 681 6666
imp 6709 6710
imp 6705 6711
s 1859
= 169 6713
imp 6714 89
all 6715
imp 6716 89
* 168 780
s 6718
= 7 6719
imp 6720 89
all 6721
imp 6722 89
* 1 6719
+ 6724 5
= 1282 6725
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
imp 6723 6730
imp 6731 89
imp 6732 756
imp 6717 6733
all 6734
all 6735
imp 6397 756
imp 2739 6737
imp 6736 6738
all 6739
* 168 1282
s 6741
= 7 6742
imp 6743 89
all 6744
imp 6745 89
* 1 6742
+ 6747 5
= 1756 6748
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
imp 6746 6753
imp 6754 89
imp 6755 789
imp 568 6756
all 6757
all 6758
imp 585 789
imp 797 6760
imp 6759 6761
all 6762
all 6763
* 168 1756
s 6765
= 7 6766
imp 6767 89
all 6768
imp 6769 89
* 1 6766
+ 6771 5
= 1859 6772
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
imp 6770 6777
imp 6778 89
= 1282 578
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
imp 575 6784
imp 6785 89
imp 6779 6786
imp 568 6787
all 6788
all 6789
= 747 700
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
imp 698 6795
imp 6796 89
imp 6797 6732
imp 797 6798
imp 6790 6799
all 6800
all 6801
all 6802
* 168 1859
s 6804
= 7 6805
imp 6806 89
all 6807
imp 6808 89
* 1 6805
+ 6810 5
= 1950 6811
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
imp 6809 6816
imp 6817 89
imp 6818 585
imp 568 6819
all 6820
all 6821
imp 804 6755
imp 797 6823
imp 6822 6824
all 6825
all 6826
all 6827
all 6828
= 3436 782
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
imp 779 6834
imp 6835 89
imp 6836 585
imp 568 6837
all 6838
all 6839
= 1859 578
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
imp 575 6845
imp 6846 89
imp 804 6847
imp 797 6848
imp 6840 6849
all 6850
all 6851
all 6852
all 6853
all 6854
spec 813 252 1476
spec 6855 127 6856
spec 6829 112 6857
spec 6803 17 6858
spec 6764 1776 6859
spec 6740 5 6860
spec 6712 1 6861
mp 6702 6862 1476
mp 2217 6863 1476
mp 251 6864 1476
mp 6397 6701 6865
mp 6596 6647 6866
intro 6867
= 25 747
imp 6869 89
all 6870
imp 6871 89
imp 5360 89
imp 6873 1706
imp 121 6874
spec 210 5 1476
spec 6875 576 6876
= 722 6
imp 6878 89
all 6879
imp 6880 89
imp 6881 121
spec 325 5 1476
spec 6882 576 6883
mp 2217 6884 1476
mp 6872 6877 6885
mp 6581 6886 1476
mp 1198 6868 6887
mp 1132 1476 6888
intro 6889
* 17 1282
s 6891
+ 6892 1
s 6
* 6894 127
s 6895
= 6893 6896
imp 6897 89
all 6898
imp 6899 89
* 1 6896
+ 6901 6891
= 252 6902
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
imp 6900 6907
imp 6908 89
subst 1591 5 576 1476 1593
* 2792 127
s 6911
= 1285 6912
imp 6913 89
all 6914
imp 6915 89
* 1 6912
+ 6917 1283
= 252 6918
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
imp 6916 6923
imp 6924 89
* 2213 112
s 6926
= 7 6927
imp 6928 89
all 6929
imp 6930 89
* 1 6927
+ 6932 5
= 127 6933
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
imp 6931 6938
imp 6939 89
= 1894 6927
imp 6941 89
all 6942
imp 6943 89
+ 6932 576
= 127 6945
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
imp 6944 6950
imp 6951 89
* 2284 127
s 6953
= 3398 6954
imp 6955 89
all 6956
imp 6957 89
* 1 6954
+ 6959 747
= 252 6960
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
imp 6958 6965
imp 6966 89
= 7 6954
imp 6968 89
all 6969
imp 6970 89
+ 6959 5
= 252 6972
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
imp 6971 6977
imp 6978 89
= 576 1
imp 6979 6980
imp 6967 6981
* 2735 252
s 6983
= 169 6984
imp 6985 89
all 6986
imp 6987 89
* 1 6984
+ 6989 17
= 569 6990
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
imp 6988 6995
imp 6996 89
= 7 6984
imp 6998 89
all 6999
imp 7000 89
+ 6989 5
= 569 7002
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
imp 7001 7007
imp 7008 89
imp 7009 104
imp 6997 7010
all 7011
= 169 6653
imp 7013 89
all 7014
imp 7015 89
+ 6658 17
= 576 7017
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
imp 7016 7022
imp 7023 89
imp 6666 104
imp 7024 7025
all 7026
all 7027
= 747 519
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
imp 517 7033
imp 7034 89
= 747 674
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
imp 673 7040
imp 7041 89
imp 7042 104
imp 7035 7043
all 7044
all 7045
all 7046
spec 687 112 1476
spec 7047 17 7048
spec 7028 576 7049
spec 7012 569 7050
spec 6982 1 7051
* 2213 252
s 7053
= 1894 7054
imp 7055 89
all 7056
imp 7057 89
* 1 7054
+ 7059 576
= 569 7060
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
imp 7058 7065
imp 7066 89
= 3398 2213
imp 7068 89
all 7069
imp 7070 89
+ 2284 1
= 7072 2284
imp 7073 89
all 7074
imp 7075 89
* 2284 569
s 7077
= 7 7078
imp 7079 89
all 7080
imp 7081 89
* 1 7078
+ 7083 5
= 576 7084
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
imp 7082 7089
imp 7090 89
imp 7091 6979
imp 7076 7092
spec 6640 576 1476
spec 7093 569 7094
spec 92 1776 1476
mp 7071 7095 7096
mp 7067 7097 1476
mp 6952 7052 7098
= 169 482
imp 7100 89
all 7101
imp 7102 89
* 1 482
+ 7104 17
= 252 7105
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 7103 7110
imp 7111 89
subst 7112 5 576 1476 1476
mp 6940 7099 7113
subst 6925 569 1 7114 1476
subst 6909 576 5 6910 7115
mp 1132 1476 7116
intro 7117
mp 6581 6890 7118
intro 7119
dne 7120
intro 7121
intro 7122
gen 7123
gen 7124
mp 2220 1476 7125
mp 6372 7126 1476
intro 7127
mp 6375 6579 7128
intro 7129
mp 6378 6538 7130
intro 7131
mp 6536 6537 7132
intro 7133
intro 7134
mp 6401 1476 1476
intro 7136
intro 7137
mp 6403 1476 7138
intro 7139
dne 7140
mp 6401 7135 7141
intro 7142
mp 6372 1476 1476
intro 7144
intro 7145
mp 6403 1476 7146
intro 7147
dne 7148
mp 6372 7143 7149
intro 7150
mp 6404 7151 1476
mp 6502 1476 7152
intro 7153
gen 7154
mp 6406 1476 7155
intro 7156
dne 7157
mp 6475 1476 7158
intro 7159
gen 7160
mp 6409 6448 7161
intro 7162
dne 7163
intro 7164
mp 736 1476 1476
intro 7166
intro 7167
mp 835 1476 7168
intro 7169
dne 7170
mp 736 7165 7171
intro 7172
mp 833 1476 1476
intro 7174
intro 7175
mp 835 1476 7176
intro 7177
dne 7178
mp 833 7173 7179
intro 7180
mp 836 1476 1476
intro 7182
intro 7183
mp 838 1476 7184
intro 7185
dne 7186
mp 836 7181 7187
intro 7188
mp 838 1476 5984
intro 7190
dne 7191
mp 232 7189 7192
intro 7193
mp 839 7194 1476
mp 6384 1476 7195
intro 7196
gen 7197
mp 841 1476 7198
intro 7199
dne 7200
mp 6357 1476 7201
intro 7202
gen 7203
mp 844 1476 7204
intro 7205
dne 7206
intro 7207
gen 7208
gen 7209
gen 7210
mp 888 6330 7211
intro 7212
* 356 576
s 7214
= 7 7215
imp 7216 89
all 7217
imp 7218 89
* 1 7215
+ 7220 5
= 747 7221
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
imp 7219 7226
imp 7227 89
imp 7228 89
all 7229
imp 789 89
all 7231
imp 7232 89
= 1282 244
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
imp 242 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
all 7243
spec 393 569 1476
spec 7244 252 7245
spec 7233 5 7246
= 169 7215
imp 7248 89
all 7249
imp 7250 89
+ 7220 17
= 747 7252
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
imp 7251 7257
imp 7258 89
* 618 747
s 7260
= 7 7261
imp 7262 89
all 7263
imp 7264 89
* 1 7261
+ 7266 5
= 780 7267
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
imp 7265 7272
imp 7273 89
* 618 569
s 7275
= 169 7276
imp 7277 89
all 7278
imp 7279 89
* 1 7276
+ 7281 17
= 576 7282
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
imp 7280 7287
imp 7288 89
= 7 7276
imp 7290 89
all 7291
imp 7292 89
+ 7281 5
= 576 7294
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
imp 7293 7299
imp 7300 89
imp 7301 104
imp 7289 7302
* 620 576
s 7304
= 169 7305
imp 7306 89
all 7307
imp 7308 89
* 1 7305
+ 7310 17
= 747 7311
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
imp 7309 7316
imp 7317 89
= 7 7305
imp 7319 89
all 7320
imp 7321 89
+ 7310 5
= 747 7323
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
imp 7322 7328
imp 7329 89
imp 7330 104
imp 7318 7331
all 7332
* 356 747
s 7334
= 169 7335
imp 7336 89
all 7337
imp 7338 89
* 1 7335
+ 7340 17
= 780 7341
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
imp 7339 7346
imp 7347 89
= 7 7335
imp 7349 89
all 7350
imp 7351 89
+ 7340 5
= 780 7353
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
imp 7352 7358
imp 7359 89
imp 7360 104
imp 7348 7361
all 7362
all 7363
= 1282 519
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
imp 517 7369
imp 7370 89
= 1282 674
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
imp 673 7376
imp 7377 89
imp 7378 104
imp 7371 7379
all 7380
all 7381
all 7382
spec 687 252 1476
spec 7383 127 7384
spec 7364 17 7385
spec 7333 1 7386
spec 7303 5 7387
= 619 252
imp 7389 89
all 7390
imp 7391 89
imp 7274 7301
imp 7392 7393
imp 740 6733
all 7395
spec 7396 17 1476
spec 7394 1 7397
mp 1735 7398 1476
mp 7228 7399 1476
mp 5706 7388 7400
mp 5876 7401 1476
subst 7274 1 5 7402 1476
mp 7259 1476 7403
intro 7404
gen 7405
mp 7230 7247 7406
intro 7407
dne 7408
intro 7409
intro 7410
intro 7411
gen 7412
gen 7413
gen 7414
gen 7415
gen 7416
gen 7417
gen 7418
mp 814 7213 7419
intro 7420
imp 421 341
imp 302 7422
all 7423
+ 252 17
+ 7425 1
= 7426 5
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
imp 7424 7431
imp 7432 89
imp 7433 89
imp 302 7434
imp 7435 89
imp 7436 89
all 7437
+ 569 112
+ 7439 1
= 7440 5
imp 7441 89
all 7442
imp 7443 89
imp 7444 89
imp 344 7445
imp 7446 89
imp 7447 89
imp 302 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
spec 354 113 1476
spec 7453 5 7454
imp 789 251
imp 1045 7456
all 7457
all 7458
imp 7459 89
imp 1099 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 756 707
imp 740 7469
all 7470
all 7471
imp 7472 89
all 7473
imp 1329 341
imp 302 7475
all 7476
imp 789 707
imp 1045 7478
all 7479
all 7480
imp 7481 89
all 7482
imp 7483 89
imp 3552 7484
imp 7477 7485
imp 302 7486
= 1847 5
imp 7488 89
all 7489
imp 7490 89
imp 6732 707
imp 568 7492
all 7493
all 7494
imp 7495 89
all 7496
imp 7497 89
imp 7491 7498
imp 344 7499
imp 302 7500
all 7501
= 1756 578
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
imp 575 7507
imp 7508 89
imp 7509 707
imp 568 7510
all 7511
all 7512
imp 7513 89
all 7514
imp 7515 89
imp 5755 7516
imp 344 7517
imp 302 7518
all 7519
all 7520
spec 720 127 1476
spec 7521 112 7522
spec 7502 17 7523
spec 7487 1 7524
mp 302 7525 1476
mp 7424 7526 1476
= 1273 7425
imp 7528 89
all 7529
imp 7530 89
= 1740 7439
imp 7532 89
all 7533
imp 7534 89
imp 7444 3552
imp 7535 7536
= 1847 17
imp 7538 89
all 7539
imp 7540 89
imp 108 7491
imp 7541 7542
all 7543
spec 125 127 1476
spec 7544 5081 7545
spec 7537 1 7546
= 5081 5081
spec 7529 5 1476
refl 5081
law 7550
mp 7548 7549 7551
intro 7552
mp 7531 7547 7553
mp 7430 7554 1476
mp 2038 7527 7555
imp 6732 251
imp 1198 7557
all 7558
all 7559
imp 7560 89
imp 3778 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
all 7567
imp 7568 89
s 2957
= 619 7570
imp 7571 89
all 7572
imp 7573 89
* 1 7570
+ 7575 127
= 5 7576
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
imp 7574 7581
imp 7582 89
= 127 6390
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
imp 6388 7588
imp 7589 89
= 112 6390
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
imp 6388 7595
imp 7596 89
imp 7590 7597
imp 1045 7598
all 7599
all 7600
imp 7601 89
imp 7583 7602
imp 7603 89
imp 7604 89
all 7605
imp 1329 473
imp 302 7607
all 7608
imp 1807 554
imp 302 7610
all 7611
* 846 127
s 7613
= 169 7614
imp 7615 89
all 7616
imp 7617 89
* 1 7614
+ 7619 17
= 5 7620
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
imp 7618 7625
imp 7626 89
= 252 578
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
imp 575 7632
imp 7633 89
imp 7634 592
imp 1198 7635
all 7636
all 7637
imp 7638 89
imp 7627 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 337 7644
imp 7612 7645
imp 550 7646
imp 337 425
imp 302 7648
all 7649
= 5 5869
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
imp 5868 7655
imp 7656 89
= 569 749
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
imp 746 7662
imp 7663 89
= 112 749
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
imp 746 7669
imp 7670 89
imp 7664 7671
imp 568 7672
all 7673
all 7674
imp 7675 89
imp 7657 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 421 7681
imp 7650 7682
imp 417 7683
all 7684
spec 608 1 1476
spec 607 5 7686
spec 7685 112 7687
spec 7647 17 7688
mp 298 7689 1476
mp 7609 7690 1476
= 7440 17
imp 7692 89
all 7693
imp 7694 89
= 113 7439
imp 7696 89
all 7697
imp 7698 89
+ 576 127
= 128 7700
imp 7701 89
all 7702
imp 7703 89
+ 7700 1
= 7705 5
imp 7706 89
all 7707
imp 7708 89
imp 7709 692
imp 7704 7710
spec 6165 7425 6166
spec 7711 5 7712
+ 17 252
= 7714 7425
spec 7697 252 1476
spec 5034 252 5035
mp 7715 7716 7717
intro 7718
mp 7699 7713 7719
mp 7695 7720 1476
mp 117 7691 7721
= 1808 1778
imp 7723 89
all 7724
imp 7725 89
+ 1783 569
= 17 7727
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
imp 7726 7732
imp 7733 89
imp 6755 251
imp 1755 7735
all 7736
all 7737
imp 7738 89
imp 7734 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
spec 7745 1 1476
imp 789 7597
imp 1045 7749
all 7750
all 7751
imp 7752 89
imp 7583 7753
imp 7754 89
spec 7564 17 1476
mp 7583 1476 1476
= 252 6659
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
imp 6657 7762
imp 7763 89
= 127 6659
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
imp 6657 7769
imp 7770 89
imp 7764 7771
imp 5751 7772
= 252 749
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
imp 746 7778
imp 7779 89
imp 7664 7780
imp 1755 7781
all 7782
spec 7783 5 1476
spec 7773 1 7784
mp 1045 7785 1476
* 356 780
s 7787
= 7 7788
imp 7789 89
all 7790
imp 7791 89
* 1 7788
+ 7793 5
= 1282 7794
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
imp 7792 7799
imp 7800 89
imp 7801 7764
imp 5751 7802
imp 6755 7664
imp 1755 7804
all 7805
spec 7806 5 1476
spec 7803 1 7807
mp 1045 7808 1476
mp 789 7809 1476
mp 7590 7786 7810
intro 7811
intro 7812
gen 7813
gen 7814
mp 7752 7757 7815
intro 7816
mp 7755 7756 7817
intro 7818
mp 7566 7748 7819
intro 7820
intro 7821
mp 7601 1476 1476
intro 7823
intro 7824
mp 7603 1476 7825
intro 7826
dne 7827
mp 7601 7822 7828
intro 7829
intro 7757
intro 7831
mp 7603 1476 7832
intro 7833
dne 7834
mp 7583 7830 7835
intro 7836
mp 7604 7837 1476
mp 7747 1476 7838
intro 7839
gen 7840
mp 7606 7722 7841
intro 7842
dne 7843
mp 7569 1476 7844
intro 7845
gen 7846
mp 7474 7556 7847
intro 7848
dne 7849
intro 7850
mp 7430 1476 1476
intro 7852
intro 7853
mp 7432 1476 7854
intro 7855
dne 7856
mp 7430 7851 7857
intro 7858
mp 7424 1476 1476
intro 7860
intro 7861
mp 7432 1476 7862
intro 7863
dne 7864
mp 7424 7859 7865
intro 7866
mp 7433 1476 1476
intro 7868
intro 7869
mp 7435 1476 7870
intro 7871
dne 7872
mp 7433 7867 7873
intro 7874
mp 302 1476 1476
intro 7876
intro 7877
mp 7435 1476 7878
intro 7879
dne 7880
mp 302 7875 7881
intro 7882
mp 7436 7883 1476
mp 7468 1476 7884
intro 7885
gen 7886
mp 7438 7455 7887
intro 7888
dne 7889
gen 7890
gen 7891
gen 7892
gen 7893
mp 773 7421 7894
intro 7895
= 169 127
imp 7897 89
all 7898
imp 7899 89
imp 756 7597
imp 7900 7901
all 7902
all 7903
imp 7904 89
all 7905
imp 7906 89
imp 337 7907
all 7908
spec 7908 5 1476
mp 2581 7910 2648
intro 7911
= 169 618
imp 7913 89
all 7914
imp 7915 89
imp 7916 7901
all 7917
all 7918
imp 7919 89
all 7920
imp 7921 89
imp 480 7922
imp 7908 7923
all 7924
imp 236 708
all 7926
all 7927
imp 7928 89
all 7929
imp 7930 89
imp 1568 7931
ind 7908
= 0 244
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
imp 242 7938
imp 7939 89
imp 6397 7940
imp 236 7941
all 7942
all 7943
spec 7929 0 1476
= 169 17
imp 7946 89
all 7947
imp 7948 89
spec 181 5 1476
= 722 0
imp 7951 89
all 7952
imp 7953 89
imp 97 1706
imp 7954 7955
spec 2465 0 2466
spec 7956 5 7957
mp 236 7958 1476
mp 1568 7959 1575
mp 7949 7950 7960
intro 7961
dne 7962
intro 7963
intro 7964
gen 7965
gen 7966
mp 7944 7945 7967
intro 7968
intro 7969
mp 7932 7933 7970
mp 337 1476 1476
= 169 620
imp 7973 89
all 7974
imp 7975 89
imp 789 592
imp 7976 7977
all 7978
all 7979
imp 7980 89
all 7981
imp 7982 89
imp 6666 89
all 7984
imp 756 89
all 7986
imp 7987 89
= 780 244
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
imp 242 7993
imp 7994 89
imp 7995 89
all 7996
imp 7997 89
all 7998
spec 393 252 1476
spec 7999 127 8000
spec 7988 5 8001
imp 6732 7671
imp 850 8003
all 8004
all 8005
imp 8006 89
all 8007
imp 8008 89
* 618 252
s 8010
= 169 8011
imp 8012 89
all 8013
imp 8014 89
* 1 8011
+ 8016 17
= 5 8017
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
imp 8015 8022
imp 8023 89
imp 7780 7671
imp 740 8025
all 8026
all 8027
imp 8028 89
imp 8024 8029
imp 8030 89
imp 8031 89
all 8032
= 59 569
imp 8034 89
all 8035
imp 8036 89
imp 1329 8037
imp 302 8038
all 8039
* 620 569
s 8041
= 169 8042
imp 8043 89
all 8044
imp 8045 89
* 1 8042
+ 8047 17
= 5 8048
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
imp 8046 8053
imp 8054 89
= 569 782
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
imp 779 8060
imp 8061 89
= 112 782
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
imp 779 8067
imp 8068 89
imp 8062 8069
imp 1045 8070
all 8071
all 8072
imp 8073 89
imp 8055 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
imp 1329 8079
imp 8040 8080
imp 1259 8081
= 59 576
imp 8083 89
all 8084
imp 8085 89
imp 337 8086
imp 302 8087
all 8088
= 5 7252
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
imp 7251 8094
imp 8095 89
= 576 6725
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
imp 6723 8101
imp 8102 89
= 112 6725
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
imp 6723 8108
imp 8109 89
imp 8103 8110
imp 568 8111
all 8112
all 8113
imp 8114 89
imp 8096 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 1807 8120
imp 8089 8121
imp 1846 8122
all 8123
= 747 578
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
imp 575 8129
imp 8130 89
imp 8131 592
imp 568 8132
all 8133
all 8134
imp 8135 89
imp 564 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 337 8141
imp 557 8142
imp 550 8143
all 8144
all 8145
spec 608 5 1476
spec 8146 112 8147
spec 8124 17 8148
spec 8082 1 8149
mp 417 8150 1476
imp 1893 8037
imp 302 8152
spec 8153 1 1476
mp 302 8154 1476
= 128 569
imp 8156 89
all 8157
imp 8158 89
imp 2038 108
imp 3386 8160
spec 124 112 1483
spec 8161 252 8162
mp 421 8163 1476
mp 8159 8164 1476
mp 1807 8155 8165
intro 8166
intro 8167
gen 8168
mp 428 8151 8169
= 1847 127
imp 8171 89
all 8172
imp 8173 89
imp 5755 108
imp 6872 8175
spec 124 569 1483
spec 8176 112 8177
* 618 576
s 8179
= 7 8180
imp 8181 89
all 8182
imp 8183 89
* 1 8180
+ 8185 5
= 747 8186
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
imp 8184 8191
imp 8192 89
imp 8193 3397
= 8 780
imp 8195 89
all 8196
imp 8197 89
imp 789 8198
all 8199
= 8 1282
imp 8201 89
all 8202
imp 8203 89
imp 7240 8204
all 8205
all 8206
spec 613 569 1476
spec 8207 252 8208
spec 8200 17 8209
spec 8194 1 8210
mp 6666 8211 1476
mp 1893 8178 8212
mp 8174 8213 1476
mp 421 8170 8214
imp 6755 8069
imp 2174 8216
all 8217
all 8218
imp 8219 89
all 8220
imp 8221 89
spec 8220 1 1476
= 5 252
imp 8224 89
= 722 576
imp 8226 89
all 8227
imp 8228 89
= 569 7353
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
imp 7352 8234
imp 8235 89
= 127 7353
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
imp 7352 8241
imp 8242 89
imp 8236 8243
imp 8229 8244
= 252 6725
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
imp 6723 8250
imp 8251 89
imp 8103 8252
imp 1198 8253
all 8254
spec 8255 5 1476
spec 8245 1 8256
mp 740 8257 1476
* 356 1282
s 8259
= 7 8260
imp 8261 89
all 8262
imp 8263 89
* 1 8260
+ 8265 5
= 1756 8266
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
imp 8264 8271
imp 8272 89
imp 8273 8236
imp 8229 8274
imp 6779 8103
imp 1198 8276
all 8277
spec 8278 5 1476
spec 8275 1 8279
mp 740 8280 1476
mp 6732 8281 1476
mp 7780 8258 8282
intro 8283
= 25 569
imp 8285 89
all 8286
imp 8287 89
spec 6875 252 6876
spec 6882 252 6883
mp 850 8290 1476
mp 8288 8289 8291
mp 8225 8292 1476
mp 740 8284 8293
mp 7671 1476 8294
intro 8295
* 6 747
s 8297
= 169 8298
imp 8299 89
all 8300
imp 8301 89
* 1 8298
+ 8303 17
= 127 8304
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
imp 8302 8309
imp 8310 89
subst 1591 5 252 1476 1593
* 846 780
s 8313
= 7 8314
imp 8315 89
all 8316
imp 8317 89
* 1 8314
+ 8319 5
= 1282 8320
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 8318 8325
imp 8326 89
* 1776 747
s 8328
= 7 8329
imp 8330 89
all 8331
imp 8332 89
* 1 8329
+ 8334 5
= 127 8335
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 8333 8340
imp 8341 89
= 619 8314
imp 8343 89
all 8344
imp 8345 89
+ 8319 127
= 1282 8347
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
imp 8346 8352
imp 8353 89
* 1776 1282
s 8355
= 1330 8356
imp 8357 89
all 8358
imp 8359 89
* 1 8356
+ 8361 252
= 1756 8362
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
imp 8360 8367
imp 8368 89
= 7 8356
imp 8370 89
all 8371
imp 8372 89
+ 8361 5
= 1756 8374
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
imp 8373 8379
imp 8380 89
imp 8381 5462
imp 8369 8382
* 2213 1756
s 8384
= 169 8385
imp 8386 89
all 8387
imp 8388 89
* 1 8385
+ 8390 17
= 1859 8391
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
imp 8389 8396
imp 8397 89
= 7 8385
imp 8399 89
all 8400
imp 8401 89
+ 8390 5
= 1859 8403
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
imp 8402 8408
imp 8409 89
imp 8410 104
imp 8398 8411
all 8412
* 356 1859
s 8414
= 169 8415
imp 8416 89
all 8417
imp 8418 89
* 1 8415
+ 8420 17
= 1950 8421
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
imp 8419 8426
imp 8427 89
= 7 8415
imp 8429 89
all 8430
imp 8431 89
+ 8420 5
= 1950 8433
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
imp 8432 8438
imp 8439 89
imp 8440 104
imp 8428 8441
all 8442
all 8443
= 3436 519
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
imp 517 8449
imp 8450 89
= 3436 674
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
imp 673 8456
imp 8457 89
imp 8458 104
imp 8451 8459
all 8460
all 8461
all 8462
spec 687 780 1476
spec 8463 747 8464
spec 8444 252 8465
spec 8413 112 8466
spec 8383 1 8467
mp 8354 8468 1476
mp 8327 8469 1476
subst 8342 112 1 8470 1476
intro 8471
* 6 1282
s 8473
= 169 8474
imp 8475 89
all 8476
imp 8477 89
* 1 8474
+ 8479 17
= 1756 8480
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
imp 8478 8485
imp 8486 89
= 1 569
refl 252
law 8489
subst 8488 252 5 8312 8490
subst 8487 5 252 8491 1476
mp 8327 8472 8492
subst 8311 252 5 8312 8493
mp 7671 1476 8494
intro 8495
mp 8225 8296 8496
intro 8497
dne 8498
intro 8499
intro 8500
gen 8501
gen 8502
mp 8006 8223 8503
intro 8504
intro 8505
mp 8028 1476 1476
intro 8507
intro 8508
mp 8030 1476 8509
intro 8510
dne 8511
mp 8028 8506 8512
intro 8513
mp 8024 1476 1476
intro 8515
intro 8516
mp 8030 1476 8517
intro 8518
dne 8519
mp 8024 8514 8520
intro 8521
mp 8031 8522 1476
mp 8222 1476 8523
intro 8524
gen 8525
mp 8033 8215 8526
intro 8527
dne 8528
mp 8009 1476 8529
intro 8530
gen 8531
mp 7985 8002 8532
intro 8533
dne 8534
mp 7983 1476 8535
intro 8536
gen 8537
mp 7906 7972 8538
intro 8539
dne 8540
intro 8541
spec 1482 17 1484
mp 102 8543 1486
mp 480 8544 1476
mp 337 8542 8545
intro 8546
intro 8547
gen 8548
mp 7925 7971 8549
mp 7909 7912 8550
intro 8551
intro 8552
intro 8553
gen 8554
gen 8555
gen 8556
gen 8557
mp 721 7896 8558
intro 8559
+ 527 5
= 8561 252
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
imp 673 8566
imp 8567 89
+ 527 17
= 8569 252
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
imp 517 8574
imp 8575 89
= 722 8011
imp 8577 89
all 8578
imp 8579 89
* 8011 1
+ 8581 112
= 8582 569
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
imp 8580 8587
imp 8588 89
= 7 8011
imp 8590 89
all 8591
imp 8592 89
+ 8581 5
= 8594 569
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
imp 8593 8599
imp 8600 89
imp 8601 5360
imp 8589 8602
* 8042 1
+ 8604 17
= 8605 576
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
imp 8046 8610
imp 8611 89
= 7 8042
imp 8613 89
all 8614
imp 8615 89
+ 8604 5
= 8617 576
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
imp 8616 8622
imp 8623 89
imp 8624 104
imp 8612 8625
all 8626
= 644 747
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
imp 643 8632
imp 8633 89
= 362 747
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
imp 360 8639
imp 8640 89
imp 8641 104
imp 8634 8642
all 8643
all 8644
spec 663 127 1476
spec 8645 237 8646
spec 8627 5 8647
spec 8603 1 8648
+ 8016 5
= 569 8650
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
imp 8593 8655
imp 8656 89
imp 8657 8601
* 571 1
+ 8659 5
= 8660 576
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
imp 575 8665
imp 8666 89
imp 585 8667
all 8668
= 747 244
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
imp 242 8674
imp 8675 89
= 376 747
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
imp 242 8681
imp 8682 89
imp 8676 8683
all 8684
all 8685
spec 668 127 1476
spec 8686 112 8687
spec 8669 17 8688
spec 8658 5 8689
mp 526 8690 1476
mp 8576 8649 8691
spec 8658 1 8689
mp 681 8693 1476
mp 8568 8692 8694
intro 8695
intro 8696
gen 8697
gen 8698
gen 8699
gen 8700
gen 8701
mp 688 8560 8702
intro 8703
mp 242 1476 1476
intro 8705
intro 8706
mp 250 1476 8707
intro 8708
dne 8709
mp 242 1476 8710
mp 248 1476 1476
intro 8712
intro 8713
mp 250 1476 8714
intro 8715
dne 8716
spec 8571 1 1476
* 485 5
+ 8719 17
= 8720 1
= 1 252
refl 127
law 8723
subst 8722 127 244 1476 8724
= 8720 42
= 527 518
spec 66 238 1476
spec 8727 1 8728
refl 376
law 8730
subst 8726 375 243 8729 8731
subst 8721 244 127 8725 8732
mp 377 8718 8733
intro 8734
mp 8573 1476 8735
intro 8736
gen 8737
mp 247 8717 8738
intro 8739
dne 8740
mp 380 8711 8741
intro 8742
intro 8743
gen 8744
gen 8745
gen 8746
gen 8747
mp 669 8704 8748
intro 8749
imp 630 89
all 8751
+ 625 17
= 626 8753
= 3210 5033
= 127 112
imp 8755 8756
= 5013 13
= 252 5
imp 8758 8759
all 8760
spec 46 112 1476
spec 8761 17 8762
spec 8757 625 8763
+ 5565 127
= 8765 1
= 569 1
* 620 1
+ 8768 112
+ 5565 112
= 8769 8770
imp 337 5360
imp 121 8772
spec 214 5 1476
spec 8773 1 8774
= 722 620
imp 8776 89
all 8777
imp 8778 89
= 619 846
imp 8780 89
all 8781
imp 8782 89
+ 1049 112
= 8784 569
+ 8768 127
= 8786 569
imp 8787 204
imp 8785 8788
imp 8783 8789
= 1330 1776
imp 8791 89
all 8792
imp 8793 89
+ 1202 127
= 8795 576
* 846 1
+ 8797 252
= 8798 576
imp 8799 204
imp 8796 8800
imp 8794 8801
all 8802
= 1808 2213
imp 8804 89
all 8805
imp 8806 89
+ 1777 252
= 8808 747
* 1776 1
+ 8810 17
= 8811 747
imp 8812 204
imp 8809 8813
imp 8807 8814
all 8815
all 8816
= 619 2284
imp 8818 89
all 8819
imp 8820 89
+ 2336 112
= 8822 780
* 2213 1
+ 8824 17
= 8825 780
imp 8826 204
imp 8823 8827
imp 8821 8828
all 8829
all 8830
all 8831
= 626 1282
= 629 1282
imp 8834 204
imp 8833 8835
imp 624 8836
all 8837
all 8838
all 8839
all 8840
spec 638 252 1476
spec 8841 127 8842
spec 8832 17 8843
spec 8817 112 8844
spec 8803 1 8845
spec 8790 5 8846
mp 8779 8847 1476
mp 630 8848 1476
mp 627 8849 1476
mp 108 8775 8850
= 1330 846
imp 8852 89
all 8853
imp 8854 89
= 8765 569
= 8769 569
imp 8857 337
imp 8856 8858
imp 8855 8859
= 1808 1776
imp 8861 89
all 8862
imp 8863 89
+ 1202 252
= 8865 576
+ 8797 127
= 8867 576
imp 8868 204
imp 8866 8869
imp 8864 8870
all 8871
= 1894 2213
imp 8873 89
all 8874
imp 8875 89
+ 1777 569
= 8877 747
imp 8878 8813
imp 8876 8879
all 8880
all 8881
spec 8832 112 8843
spec 8882 17 8883
spec 8872 5 8884
spec 8860 1 8885
mp 624 8886 1476
mp 627 8887 1476
mp 630 8888 1476
mp 204 8851 8889
subst 1591 5 1 8890 1593
subst 1588 1 5 8891 2072
refl 8753
law 8893
subst 8771 5 1 8892 8894
= 1 8784
refl 629
law 8897
subst 8896 629 252 1476 8898
subst 8767 629 8753 8895 8899
subst 8766 252 8753 8900 1476
mp 8754 8764 8901
mp 5461 1476 8902
intro 8903
gen 8904
mp 8752 1476 8905
intro 8906
dne 8907
mp 37 1476 8908
intro 8909
gen 8910
mp 647 1476 8911
intro 8912
dne 8913
intro 8914
mp 655 1476 1476
intro 8916
intro 8917
mp 657 1476 8918
intro 8919
dne 8920
mp 655 8915 8921
intro 8922
mp 360 1476 1476
intro 8924
intro 8925
mp 657 1476 8926
intro 8927
dne 8928
mp 360 8923 8929
intro 8930
mp 658 8931 1476
intro 8932
mp 648 1476 1476
intro 8934
intro 8935
mp 650 1476 8936
intro 8937
dne 8938
mp 648 8933 8939
intro 8940
mp 643 1476 1476
intro 8942
intro 8943
mp 650 1476 8944
intro 8945
dne 8946
mp 643 8941 8947
intro 8948
mp 651 8949 1476
intro 8950
intro 8951
gen 8952
gen 8953
gen 8954
gen 8955
mp 664 8750 8956
intro 8957
s 8765
+ 8959 1
= 8960 8765
imp 8961 89
all 8962
imp 8963 89
spec 181 626 1476
+ 8784 1
= 8966 8765
imp 8967 89
all 8968
imp 8969 89
= 8960 8784
imp 8971 89
all 8972
imp 8973 89
+ 5910 252
s 8975
+ 8976 1
+ 3257 127
= 8977 8978
imp 8979 89
all 8980
imp 8981 89
+ 8978 1
= 8983 5
imp 8984 89
all 8985
imp 8986 89
= 8977 5
imp 8988 89
all 8989
imp 8990 89
imp 8987 8991
imp 8982 8992
* 1776 127
+ 8994 569
s 8995
+ 8996 1
= 8997 17
imp 8998 89
all 8999
imp 9000 89
= 8997 5
imp 9002 89
all 9003
imp 9004 89
imp 108 9005
imp 9001 9006
all 9007
s 626
spec 125 9009 1476
spec 9008 629 9010
spec 8993 626 9011
+ 5565 620
+ 9013 1
= 9014 8784
imp 9015 89
all 9016
imp 9017 89
= 8960 9013
imp 9019 89
all 9020
imp 9021 89
+ 5910 846
= 8977 9023
imp 9024 89
all 9025
imp 9026 89
+ 9023 1
= 9028 5
imp 9029 89
all 9030
imp 9031 89
imp 9032 8991
imp 9027 9033
+ 625 618
spec 9008 9035 9010
spec 9034 629 9036
+ 5565 618
+ 9038 1
= 9039 9013
imp 9040 89
all 9041
imp 9042 89
= 8960 9038
imp 9044 89
all 9045
imp 9046 89
+ 5910 620
= 8977 9048
imp 9049 89
all 9050
imp 9051 89
+ 9048 1
= 9053 5
imp 9054 89
all 9055
imp 9056 89
imp 9057 8991
imp 9052 9058
+ 625 356
spec 9008 9060 9010
spec 9059 9035 9061
= 9009 9060
= 8959 1
imp 9064 8991
spec 110 9009 1476
spec 9065 9060 9066
= 1 9038
addS 625 112
law 9069
refl 9060
law 9071
subst 9068 9060 9009 9070 9072
mp 9063 9067 9073
mp 9047 9062 9074
+ 5565 1
= 9076 5565
imp 9077 89
all 9078
imp 9079 89
+ 5910 1
= 9081 5910
imp 9082 89
all 9083
imp 9084 89
+ 5910 5
= 9053 9086
imp 9087 89
all 9088
imp 9089 89
imp 1833 9090
imp 9085 9091
+ 8994 1
= 9093 8994
imp 9094 89
all 9095
imp 9096 89
+ 8994 17
+ 9098 1
+ 8994 5
= 9099 9100
imp 9101 89
all 9102
imp 9103 89
imp 108 9104
imp 9097 9105
all 9106
+ 7053 1
= 9108 112
imp 9109 89
all 9110
imp 9111 89
+ 7053 17
+ 9113 1
= 9114 135
imp 9115 89
all 9116
imp 9117 89
imp 108 9118
imp 9112 9119
all 9120
all 9121
spec 144 625 1476
spec 9122 625 9123
spec 9107 356 9124
spec 9092 618 9125
spec 92 625 1476
mp 9080 9126 9127
mp 624 9128 1476
mp 9043 9075 9129
mp 9022 9037 9130
+ 1049 1
= 9132 8784
imp 9133 89
all 9134
imp 9135 89
= 9014 1049
imp 9137 89
all 9138
imp 9139 89
= 9028 3257
imp 9141 89
all 9142
imp 9143 89
= 3258 5
imp 9145 89
all 9146
imp 9147 89
imp 9148 9032
imp 9144 9149
+ 8994 1776
+ 9151 1
= 9152 17
imp 9153 89
all 9154
imp 9155 89
= 9152 5
imp 9157 89
all 9158
imp 9159 89
imp 108 9160
imp 9156 9161
all 9162
spec 125 9035 1476
spec 9163 628 9164
spec 9150 629 9165
* 620 168
+ 9167 1
= 9168 1049
imp 9169 89
all 9170
imp 9171 89
= 9014 9167
imp 9173 89
all 9174
imp 9175 89
* 846 356
= 9028 9177
imp 9178 89
all 9179
imp 9180 89
+ 9177 1
= 9182 5
imp 9183 89
all 9184
imp 9185 89
imp 9186 9032
imp 9181 9187
* 618 6
spec 9163 9189 9164
spec 9188 628 9190
= 9035 9189
= 9013 1
imp 9193 9032
spec 110 9035 1476
spec 9194 9189 9195
= 1 9167
mulS 618 5
law 9198
refl 9189
law 9200
subst 9197 9189 9035 9199 9201
mp 9192 9196 9202
mp 9176 9191 9203
= 9182 1202
imp 9205 89
all 9206
imp 9207 89
imp 1706 9208
imp 5909 9209
= 1894 1776
imp 9211 89
all 9212
imp 9213 89
= 3268 1777
imp 9215 89
all 9216
imp 9217 89
imp 108 9218
imp 9214 9219
all 9220
= 3398 112
imp 9222 89
all 9223
imp 9224 89
* 2213 17
+ 9226 1
= 9227 148
imp 9228 89
all 9229
imp 9230 89
imp 108 9231
imp 9225 9232
all 9233
all 9234
spec 157 618 1476
spec 9235 618 9236
spec 9221 6 9237
spec 9210 1 9238
mp 2256 9239 5943
mp 186 9240 1476
mp 9172 9204 9241
mp 9140 9166 9242
= 629 629
spec 9134 17 1476
mp 9244 9245 8898
intro 9246
mp 9136 9243 9247
mp 9018 9131 9248
mp 8974 9012 9249
= 629 626
= 8784 1
imp 9252 8987
spec 110 629 1476
spec 9253 626 9254
= 1 8765
refl 626
law 9257
subst 9256 626 252 1476 9258
subst 9252 252 626 9259 1476
mp 9251 9255 9260
mp 8970 9250 9261
mp 8964 8965 9262
intro 9263
imp 204 89
spec 616 1 1476
spec 615 5 9266
mp 9265 9267 1476
mp 186 9264 9268
intro 9269
dne 9270
intro 9271
intro 9272
intro 9273
gen 9274
gen 9275
gen 9276
gen 9277
gen 9278
gen 9279
mp 639 8958 9280
intro 9281
imp 1588 89
spec 210 1 1476
spec 209 5 9284
imp 345 337
spec 206 5 1476
spec 9286 1 9287
mp 200 9288 1476
mp 204 9285 9289
imp 5360 121
spec 110 5 1476
spec 9291 1 9292
subst 1588 1 5 1476 2072
mp 104 9293 9294
mp 108 1476 9295
intro 9296
mp 9283 9290 9297
intro 9298
gen 9299
gen 9300
mp 617 9282 9301
intro 9302
+ 5 243
= 9304 127
spec 3384 243 1476
* 5 485
+ 17 9307
= 9308 1
spec 2504 243 2505
subst 9309 244 127 8725 9310
mp 9305 9306 9311
intro 9312
mp 3386 1476 9313
intro 9314
gen 9315
mp 247 8717 9316
intro 9317
dne 9318
intro 9319
gen 9320
gen 9321
gen 9322
gen 9323
mp 614 9303 9324
intro 9325
= 7 127
imp 9327 89
all 9328
imp 9329 89
* 6 252
s 9331
* 9332 1
* 8011 17
s 9334
= 9333 9335
imp 9336 89
all 9337
imp 9338 89
imp 9330 9339
all 9340
imp 9341 89
all 9342
imp 204 425
imp 302 9344
all 9345
* 6 569
s 9347
* 9348 1
* 6653 17
s 9350
= 9349 9351
imp 9352 89
all 9353
imp 9354 89
imp 480 9355
all 9356
imp 9357 89
all 9358
imp 9359 89
imp 9346 9360
imp 417 9361
spec 499 17 1476
spec 9362 5 9363
mp 550 9364 1476
mp 557 9365 1476
+ 8016 112
= 5 9367
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
imp 8580 9372
imp 9373 89
imp 756 7671
imp 740 9375
all 9376
all 9377
imp 9378 89
imp 9374 9379
imp 9380 89
imp 9381 89
all 9382
imp 9383 89
s 8719
* 484 252
+ 9386 17
* 9385 9387
+ 252 9388
= 9389 519
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
imp 517 9394
imp 9395 89
* 8042 112
s 9397
* 8041 576
+ 9399 127
* 9398 9400
+ 576 9401
= 9402 578
imp 9403 89
all 9404
imp 9405 89
imp 9406 89
imp 575 9407
imp 9408 89
imp 585 9409
imp 568 9410
all 9411
all 9412
imp 9413 89
imp 9396 9414
imp 9415 89
s 375
* 237 127
+ 9418 5
* 9417 9419
+ 127 9420
spec 9382 9421 1476
= 25 484
imp 9423 89
all 9424
imp 9425 89
imp 121 6881
spec 175 5 1476
spec 9427 237 9428
= 128 484
imp 9430 89
all 9431
imp 9432 89
= 25 127
imp 9434 89
all 9435
imp 9436 89
= 113 252
imp 9438 89
all 9439
imp 9440 89
imp 2038 121
imp 9441 9442
spec 3745 112 3746
spec 9443 237 9444
mp 9437 9445 1476
+ 2560 1
= 9447 484
imp 9448 89
all 9449
imp 9450 89
= 128 2560
imp 9452 89
all 9453
imp 9454 89
* 51 252
= 1273 9456
imp 9457 89
all 9458
imp 9459 89
+ 9456 1
= 9461 5
imp 9462 89
all 9463
imp 9464 89
imp 9465 2038
imp 9460 9466
= 1740 17
imp 9468 89
all 9469
imp 9470 89
imp 108 3552
imp 9471 9472
all 9473
spec 125 112 1476
spec 9474 2480 9475
spec 9467 237 9476
= 112 2480
imp 5462 2038
spec 110 112 1476
spec 9479 2480 9480
= 1 2560
spec 56 112 1476
refl 2480
law 9484
subst 9482 2480 112 9483 9485
mp 9478 9481 9486
mp 9455 9477 9487
= 128 127
imp 9489 89
all 9490
imp 9491 89
= 289 356
imp 9493 89
all 9494
imp 9495 89
= 289 618
imp 9497 89
all 9498
imp 9499 89
= 9461 625
imp 9501 89
all 9502
imp 9503 89
imp 2038 9504
imp 9500 9505
= 289 620
imp 9507 89
all 9508
imp 9509 89
+ 2469 1
= 9511 1049
imp 9512 89
all 9513
imp 9514 89
imp 108 9515
imp 9510 9516
all 9517
= 9511 148
imp 9519 89
all 9520
imp 9521 89
imp 108 9522
imp 550 9523
all 9524
all 9525
spec 157 51 1476
spec 9526 168 9527
spec 9518 112 9528
spec 9506 112 9529
spec 293 17 1476
mp 9496 9530 9531
spec 92 112 1476
mp 9492 9532 9533
mp 9451 9488 9534
mp 9433 9446 9535
mp 9426 9429 9536
mp 517 1476 9537
* 1 9419
+ 9539 127
* 9540 238
+ 9541 5
= 9421 9542
spec 9391 9540 1476
s 527
* 9545 9387
+ 252 9546
* 1 9387
+ 9548 252
* 9549 485
+ 9550 17
= 9547 9551
s 8581
* 8010 569
+ 9554 5
* 9553 9555
+ 569 9556
* 1 9555
+ 9558 569
* 9559 8011
+ 9560 5
= 9557 9561
all 9562
s 8604
* 8041 17
+ 9565 5
* 9564 9566
+ 17 9567
* 1 9566
+ 9569 17
* 9570 8042
+ 9571 5
= 9568 9572
all 9573
all 9574
spec 512 237 1476
spec 9575 127 9576
spec 9563 5 9577
spec 9552 1 9578
mp 9543 9544 9579
intro 9580
mp 9393 9538 9581
intro 9582
mp 9396 1476 9583
= 8659 9401
imp 9585 89
all 9586
imp 9587 89
* 7215 1
= 9589 5
imp 9590 89
all 9591
imp 9592 89
+ 747 5
= 9594 7252
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
imp 7251 9599
imp 9600 89
imp 9593 9601
imp 7259 9602
+ 9554 112
* 9335 9604
= 169 7261
imp 9606 89
all 9607
imp 9608 89
+ 7266 17
= 780 9610
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
imp 9609 9615
imp 9616 89
* 7261 1
= 9618 5
imp 9619 89
all 9620
imp 9621 89
+ 780 5
= 9623 9610
imp 9624 89
all 9625
imp 9626 89
imp 9627 89
imp 9609 9628
imp 9629 89
imp 9622 9630
imp 9617 9631
all 9632
= 169 7788
imp 9634 89
all 9635
imp 9636 89
+ 7793 17
= 1282 9638
imp 9639 89
all 9640
imp 9641 89
imp 9642 89
imp 9637 9643
imp 9644 89
* 7788 1
= 9646 5
imp 9647 89
all 9648
imp 9649 89
+ 1282 5
= 9651 9638
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
imp 9637 9656
imp 9657 89
imp 9650 9658
imp 9645 9659
all 9660
all 9661
= 1756 519
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
imp 517 9667
imp 9668 89
+ 1756 5
= 9670 519
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
imp 517 9675
imp 9676 89
imp 531 9677
imp 9669 9678
all 9679
all 9680
all 9681
spec 545 569 1476
spec 9682 252 9683
spec 9662 5 9684
spec 9633 1 9685
spec 9603 9605 9686
mp 585 9687 1476
= 8659 9398
imp 9689 89
all 9690
imp 9691 89
* 846 576
s 9693
* 9694 127
s 9695
= 9589 9696
imp 9697 89
all 9698
imp 9699 89
* 9696 5
= 9589 9701
imp 9702 89
all 9703
imp 9704 89
imp 9700 9705
= 9618 17
imp 9707 89
all 9708
imp 9709 89
= 9618 69
imp 9711 89
all 9712
imp 9713 89
imp 9710 9714
all 9715
spec 322 9332 1476
spec 9716 9335 9717
spec 9706 9604 9718
* 6 576
s 9720
* 9721 1
= 9722 9696
imp 9723 89
all 9724
imp 9725 89
imp 3557 9726
spec 9727 5 1476
mp 568 9728 1476
mp 9692 9719 9729
mp 9588 9688 9730
intro 9731
intro 9732
gen 9733
gen 9734
mp 9413 9584 9735
intro 9736
mp 9416 9422 9737
intro 9738
mp 9384 1476 9739
intro 9740
gen 9741
mp 9343 9366 9742
intro 9743
dne 9744
intro 9745
intro 9746
intro 9747
gen 9748
gen 9749
gen 9750
gen 9751
mp 609 9326 9752
intro 9753
mp 517 1476 1476
intro 9755
intro 9756
mp 525 1476 9757
intro 9758
dne 9759
mp 517 1476 9760
mp 523 1476 1476
intro 9762
intro 9763
mp 525 1476 9764
intro 9765
dne 9766
+ 569 17
= 9768 9367
imp 9769 89
all 9770
imp 9771 89
= 8581 17
imp 9773 89
all 9774
+ 576 112
+ 8047 127
= 9776 9777
imp 9778 89
all 9779
imp 9780 89
* 8 8011
+ 9782 112
= 9768 9783
spec 9779 8 1476
* 18 8042
+ 9786 127
= 5033 9787
* 5 8011
+ 9789 112
= 1 576
refl 569
law 9792
subst 9791 569 9790 1476 9793
* 17 8042
+ 9795 127
+ 9796 1
= 9797 9787
* 8042 5
= 1 9799
refl 8581
law 9801
subst 9800 8581 17 1476 9802
subst 5465 17 8581 9803 5473
+ 9796 9799
= 9805 1
* 127 252
* 1 9807
* 5 9807
+ 253 112
+ 9809 9810
+ 5 9811
+ 2657 9812
+ 9808 9813
+ 1 9814
= 1 9787
= 9787 1
+ 9809 253
+ 5 9818
+ 2657 9819
+ 9808 9820
+ 1 9821
+ 9822 112
* 252 569
* 5 9824
* 17 9824
+ 9826 5463
+ 17 9827
+ 971 9828
+ 9825 9829
+ 5 9830
+ 9831 127
= 9832 1
+ 9821 112
+ 1 9834
+ 9830 127
+ 5 9836
= 9837 8
= 9836 1
+ 9820 112
+ 9808 9840
+ 9829 127
+ 9825 9842
+ 9825 1
= 9843 9844
= 9842 1
+ 9819 112
+ 2657 9847
+ 9828 127
+ 971 9849
+ 971 1
= 9850 9851
= 9849 1
+ 9818 112
+ 5 9854
+ 9827 127
+ 17 9856
= 9857 25
+ 9827 1
+ 5463 1
+ 9826 9860
= 9859 9861
* 569 576
* 112 9863
+ 9864 5
+ 9865 1
+ 9864 8
= 9866 9867
all 9868
spec 23 9809 1476
spec 9869 253 9870
spec 9862 112 9871
refl 9855
law 9873
subst 9858 9854 9811 9872 9874
+ 9828 1
+ 17 9859
= 9876 9877
+ 112 8
= 159 9879
all 9880
spec 23 5 1476
spec 9881 9818 9882
spec 9878 112 9883
subst 9853 9855 9812 9875 9884
refl 9848
law 9886
subst 9852 9847 9812 9885 9887
+ 9829 1
+ 971 9876
= 9889 9890
* 17 576
+ 9892 5
+ 9893 1
+ 9892 8
= 9894 9895
all 9896
spec 23 2657 1476
spec 9897 9819 9898
spec 9891 112 9899
subst 9846 9848 9813 9888 9900
refl 9841
law 9902
subst 9845 9840 9813 9901 9903
+ 9830 1
+ 9825 9889
= 9905 9906
* 17 9863
+ 9908 5
+ 9909 1
+ 9908 8
= 9910 9911
all 9912
spec 23 9808 1476
spec 9913 9820 9914
spec 9907 112 9915
subst 9839 9841 9814 9904 9916
refl 9835
law 9918
subst 9838 9834 9814 9917 9919
+ 9831 1
+ 5 9905
= 9921 9922
spec 23 1 1476
spec 22 9821 9924
spec 9923 112 9925
subst 9833 9835 9815 9920 9926
= 9787 3210
= 9786 1
+ 9807 252
+ 51 9930
* 13 9931
+ 5 17
+ 9824 569
+ 51 9934
* 9933 9935
= 9936 1
+ 9808 2657
+ 1 9938
+ 9939 9819
+ 9825 971
+ 5 9941
+ 9942 9828
= 9943 1
+ 9938 9819
+ 1 9945
+ 9941 9828
+ 5 9947
= 9948 8
+ 9941 1
+ 9825 9851
= 9950 9951
spec 9913 2657 9914
spec 9952 9819 9953
refl 9946
law 9955
subst 9949 9945 9821 9954 9956
+ 9942 1
+ 5 9950
= 9958 9959
spec 22 9938 9924
spec 9960 9819 9961
subst 9944 9946 9822 9957 9962
* 1 9931
* 5 9931
+ 9964 9965
* 5 9935
* 17 9935
+ 9967 9968
= 9969 1
+ 9939 9965
+ 9942 9968
= 9972 9958
= 9968 1
* 5 51
* 5 9930
+ 9975 9976
* 17 51
* 17 9934
+ 9978 9979
= 9980 1
+ 5 9976
+ 17 9979
= 9983 25
+ 9824 1
* 17 9985
+ 9826 70
= 9986 9987
* 112 8
+ 148 311
= 9989 9990
all 9991
spec 74 5 1476
spec 9992 9807 9993
spec 9988 252 9994
refl 9982
law 9996
subst 9984 9976 9818 9995 9997
+ 1 9979
= 9980 9999
refl 9977
law 10001
subst 10000 9975 5 4748 10002
subst 9981 9982 9819 9998 10003
* 17 289
+ 9978 70
= 10005 10006
spec 9992 51 9993
spec 10007 9930 10008
subst 9974 9977 9819 10004 10009
refl 9971
law 10011
subst 9973 9965 9819 10010 10012
+ 1 9968
= 9969 10014
= 9967 1
* 1 9930
+ 52 10017
* 5 9934
+ 9975 10019
= 10020 1
+ 1 10017
+ 5 10019
= 10023 8
* 5 9985
+ 9825 59
= 10025 10026
spec 74 1 1476
spec 73 9807 10028
spec 10027 252 10029
refl 10022
law 10031
subst 10024 10017 9938 10030 10032
+ 1 10019
= 10020 10034
spec 53 1 1476
refl 10018
law 10037
subst 10035 52 1 10036 10038
subst 10021 10022 9939 10033 10039
* 5 289
+ 9975 59
= 10041 10042
spec 73 51 10028
spec 10043 9930 10044
subst 10016 10018 9939 10040 10045
refl 9966
law 10047
subst 10015 9964 9939 10046 10048
subst 9970 9971 9940 10013 10049
* 9933 1
+ 59 70
= 10051 10052
spec 80 1 1476
spec 79 5 10054
spec 10053 9931 10055
subst 9937 9966 9940 10050 10056
subst 9937 9940 9822 9963 10057
* 13 8011
* 9933 8042
= 10060 10051
= 8042 1
+ 9930 51
+ 9934 51
= 10064 1
+ 51 252
+ 9807 10066
+ 9824 289
+ 51 9985
= 10068 10069
+ 9863 8
+ 9863 1
+ 5 10072
= 10071 10073
all 10074
spec 34 9807 1476
spec 10075 51 10076
spec 10070 252 10077
+ 9807 5071
+ 569 51
+ 9824 10080
= 10081 9985
+ 1 569
= 1740 10083
spec 15 252 1476
spec 10084 51 10085
refl 10079
law 10087
subst 10082 5071 10066 10086 10088
+ 9934 1
+ 9824 1740
= 10090 10091
+ 9863 5
+ 10093 1
= 10094 10071
all 10095
spec 23 9807 1476
spec 10096 252 10097
spec 10092 51 10098
subst 10065 10079 10067 10089 10099
subst 10065 10067 9931 10078 10100
s 9930
= 1 10064
+ 9930 0
s 10104
+ 9934 0
s 10106
= 10107 193
add0 9930
law 10109
refl 10105
law 10111
subst 10108 10104 9930 10110 10112
addS 9930 0
law 10114
subst 10065 10105 10102 10113 10115
refl 10063
law 10117
subst 10103 10063 10102 10116 10118
= 8042 193
= 8041 1
* 3177 252
* 10066 569
= 10123 1
+ 252 9807
spec 10084 9807 10085
+ 9456 9807
* 51 569
+ 10128 9824
+ 1 9824
= 10129 10130
spec 56 252 1476
refl 10127
law 10133
subst 10131 9456 252 10132 10134
* 10066 1
+ 55 2656
= 10136 10137
spec 3201 127 3202
spec 10138 252 10139
subst 10124 10127 10125 10135 10140
subst 10124 10125 9930 10126 10141
= 8041 4816
= 620 1
= 1 5071
= 5071 1
= 4673 193
add0 127
law 10148
refl 3220
law 10150
subst 10147 3219 127 10149 10151
addS 127 0
law 10153
subst 10146 3220 618 10152 10154
refl 3214
law 10156
subst 10145 3214 618 10155 10157
subst 10144 3214 3177 5074 10158
refl 8010
law 10160
subst 10143 618 3177 10159 10161
subst 10121 10122 9930 10142 10162
refl 8011
law 10164
subst 10120 8010 9930 10163 10165
subst 10062 10102 10063 10119 10166
subst 10062 10063 9931 10101 10167
refl 10059
law 10169
subst 10061 8011 9931 10168 10170
= 9786 8047
spec 2504 1 2505
refl 9782
law 10174
subst 10172 8 13 10173 10175
subst 9929 10059 9932 10171 10176
subst 9929 9932 9822 10058 10177
refl 9783
law 10179
subst 9928 9782 9822 10178 10180
subst 9817 9823 9815 9927 10181
subst 9816 9783 9815 10182 10180
+ 9812 9939
+ 5463 127
+ 9826 10185
+ 17 10186
+ 10187 9942
= 10188 1
+ 2657 9811
+ 9808 10190
+ 1 10191
+ 5 10192
+ 971 10186
+ 9825 10194
+ 5 10195
+ 17 10196
= 10197 1
+ 5 10191
+ 1 10199
+ 17 10195
+ 5 10201
= 10202 8
= 10201 1
+ 5 10190
+ 9808 10205
+ 17 10194
+ 9825 10207
= 10208 9844
+ 17 9851
+ 971 25
= 10210 10211
+ 5 113
= 9879 10213
all 10214
spec 34 5 1476
spec 10215 2657 10216
spec 10212 9811 10217
refl 10206
law 10219
subst 10209 10205 9813 10218 10220
+ 17 9844
+ 9825 25
= 10222 10223
spec 10215 9808 10216
spec 10224 10190 10225
subst 10204 10206 9814 10221 10226
refl 10200
law 10228
subst 10203 10199 9814 10227 10229
spec 10215 1 10216
spec 32 10191 10231
subst 10198 10200 9815 10230 10232
+ 9811 9939
+ 5 10234
+ 10186 9942
+ 17 10236
= 10237 25
= 10236 1
+ 2657 9810
+ 9808 10240
+ 1 10241
+ 9809 10242
+ 971 10185
+ 9825 10244
+ 5 10245
+ 9826 10246
= 10247 1
+ 9809 10241
+ 1 10249
+ 9826 10245
+ 5 10251
= 10252 8
= 10251 1
+ 9809 10240
+ 9808 10255
+ 9826 10244
+ 9825 10257
= 10258 9844
+ 9826 9851
+ 9826 1
+ 971 10261
= 10260 10262
+ 9864 1
+ 5 10264
= 9867 10265
all 10266
spec 34 9809 1476
spec 10267 2657 10268
spec 10263 9810 10269
refl 10256
law 10271
subst 10259 10255 10190 10270 10272
+ 9826 9844
+ 9825 10261
= 10274 10275
spec 10267 9808 10268
spec 10276 10240 10277
subst 10254 10256 10191 10273 10278
refl 10250
law 10280
subst 10253 10249 10191 10279 10281
+ 9826 8
+ 5 10261
= 10283 10284
spec 10267 1 10268
spec 10285 10241 10286
subst 10248 10250 10192 10282 10287
+ 9810 9939
+ 9809 10289
+ 10185 9942
+ 9826 10291
= 10292 10261
= 10291 1
+ 2657 112
+ 9808 10295
+ 1 10296
+ 253 10297
+ 971 127
+ 9825 10299
+ 5 10300
+ 5463 10301
= 10302 1
+ 253 10296
+ 1 10304
+ 5463 10300
+ 5 10306
= 10307 8
= 10306 1
+ 253 10295
+ 9808 10310
+ 5463 10299
+ 9825 10312
= 10313 9844
+ 5463 9851
+ 971 9860
= 10315 10316
+ 6284 8
+ 6284 1
+ 5 10319
= 10318 10320
all 10321
spec 34 253 1476
spec 10322 2657 10323
spec 10317 112 10324
refl 10311
law 10326
subst 10314 10310 10240 10325 10327
+ 5463 9844
+ 9825 9860
= 10329 10330
spec 10322 9808 10323
spec 10331 10295 10332
subst 10309 10311 10241 10328 10333
refl 10305
law 10335
subst 10308 10304 10241 10334 10336
+ 5463 8
+ 5 9860
= 10338 10339
spec 10322 1 10323
spec 10340 10296 10341
subst 10303 10305 10242 10337 10342
+ 112 9939
+ 253 10344
+ 127 9942
+ 5463 10346
= 10347 9860
= 10346 1
+ 112 9938
+ 1 10350
+ 127 9941
+ 5 10352
= 10353 8
= 10352 1
+ 112 2657
+ 9808 10356
+ 127 971
+ 9825 10358
= 10359 9844
spec 3211 2657 3212
refl 10357
law 10362
subst 10360 10356 10295 10361 10363
+ 127 9844
+ 9825 128
= 10365 10366
+ 252 8
+ 5 1273
= 10368 10369
all 10370
spec 34 112 1476
spec 10371 9808 10372
spec 10367 2657 10373
subst 10355 10357 10296 10364 10374
refl 10351
law 10376
subst 10354 10350 10296 10375 10377
spec 10371 1 10372
spec 5065 9938 10379
subst 10349 10351 10297 10378 10380
refl 10345
law 10382
subst 10348 10344 10297 10381 10383
+ 10185 1
+ 5463 128
= 10385 10386
+ 6284 5
+ 10388 1
= 10389 10318
all 10390
spec 23 253 1476
spec 10391 112 10392
spec 10387 9939 10393
subst 10294 10345 10298 10384 10394
subst 10294 10298 10242 10343 10395
refl 10290
law 10397
subst 10293 10289 10242 10396 10398
+ 10186 1
+ 9826 10385
= 10400 10401
spec 9869 9810 9870
spec 10402 9939 10403
subst 10239 10290 10243 10399 10404
subst 10239 10243 10192 10288 10405
refl 10235
law 10407
subst 10238 10234 10192 10406 10408
+ 10187 1
+ 17 10400
= 10410 10411
spec 9881 9811 9882
spec 10412 9939 10413
subst 10189 10235 10193 10409 10414
subst 10189 10193 9815 10233 10415
+ 9812 8581
+ 10187 9799
= 10418 10410
= 9799 1
* 9931 1
* 9935 5
= 10422 1
* 9930 1
+ 55 10424
* 9934 5
+ 218 10426
= 10427 1
+ 1 10424
+ 5 10426
= 10430 8
= 10426 1
* 9807 1
+ 10433 2656
* 9824 5
+ 10435 2582
= 10436 1
+ 9808 2656
+ 9825 2582
= 10439 9844
* 569 1
= 10441 4816
spec 66 252 1476
spec 10442 1 10443
refl 10438
law 10445
subst 10440 2656 2657 10444 10446
+ 1 2582
= 10436 10448
= 10435 1
* 127 2657
* 252 971
= 10452 1
* 3035 252
* 253 1
* 5 2656
= 10455 10456
spec 85 127 4940
spec 10457 252 10458
* 3034 252
* 3259 569
= 10461 4816
spec 2658 1 2659
refl 10460
law 10464
subst 10462 3034 3035 10463 10465
= 1 10461
* 2582 1
* 569 59
= 10468 10469
all 10470
spec 86 127 1476
spec 10471 1 10472
spec 4954 252 10473
subst 10467 10460 10451 10474 10465
subst 10453 10460 10454 10466 10475
subst 10453 10454 9808 10459 10476
* 127 2656
* 252 2582
= 10479 2656
refl 10478
law 10481
subst 10480 2656 2657 10444 10482
* 9824 1
* 252 10441
= 10484 10485
spec 10471 252 10472
spec 10486 1 10487
subst 10450 10478 10451 10483 10488
subst 10450 10451 9808 10477 10489
refl 10434
law 10491
subst 10449 10433 9808 10490 10492
subst 10437 10438 9938 10447 10493
* 9934 1
+ 10484 10441
= 10495 10496
* 10093 1
* 9863 1
+ 10499 59
= 10498 10500
all 10501
spec 80 9807 1476
spec 10502 252 10503
spec 10497 1 10504
subst 10432 10434 9938 10494 10505
refl 10429
law 10507
subst 10431 10424 9938 10506 10508
+ 1 10426
= 10427 10510
spec 56 1 1476
refl 10425
law 10513
subst 10511 55 1 10512 10514
subst 10428 10429 9939 10509 10515
* 9935 1
+ 55 10495
= 10517 10518
spec 3201 9930 3202
spec 10519 1 10520
subst 10423 10425 9939 10516 10521
= 9799 64
subst 10523 8011 9931 10168 9802
subst 10420 10421 9939 10522 10524
refl 10417
law 10526
subst 10419 8581 9939 10525 10527
+ 1 9799
= 9805 10529
= 9796 1
= 9796 3210
= 9795 1
= 9795 70
refl 9789
law 10535
subst 10534 8011 9931 10168 10536
subst 10533 9965 9819 10010 10537
refl 9790
law 10539
subst 10532 9789 9819 10538 10540
subst 10531 9847 9812 9885 10541
+ 9790 8581
refl 10543
law 10544
subst 10530 9790 9812 10542 10545
subst 9806 10417 10184 10528 10546
subst 9806 10184 9815 10416 10547
subst 9806 9815 9783 10183 10548
subst 9798 8581 17 9804 10549
subst 9788 9790 569 9794 10550
mp 9784 9785 10551
intro 10552
mp 9781 1476 10553
intro 10554
gen 10555
mp 9775 1476 10556
intro 10557
dne 10558
mp 9772 1476 10559
intro 10560
gen 10561
mp 522 9767 10562
intro 10563
dne 10564
mp 536 9761 10565
intro 10566
intro 10567
intro 10568
gen 10569
gen 10570
gen 10571
gen 10572
gen 10573
mp 546 9754 10574
intro 10575
+ 4669 17
* 723 10577
+ 112 10578
= 10579 1
* 1 1450
* 17 112
* 1 10582
* 112 112
* 17 10584
* 1 10585
+ 17 10582
+ 5 10587
+ 10586 10588
+ 10583 10589
+ 10581 10590
+ 64 10591
* 5 10577
+ 10593 112
* 10594 618
+ 10595 17
= 1 10596
= 10596 1
+ 10586 10587
+ 10583 10599
+ 10581 10600
+ 64 10601
+ 10602 5
* 5 17
* 5 3026
* 112 127
* 5 10606
* 127 127
* 112 10608
* 5 10609
+ 112 10606
+ 10610 10611
+ 10607 10612
+ 10605 10613
+ 10604 10614
+ 10615 17
= 10616 1
+ 10601 5
+ 64 10618
+ 10614 17
+ 10604 10620
+ 10604 1
= 10621 10622
= 10620 1
+ 10600 5
+ 10581 10625
+ 10613 17
+ 10605 10627
+ 10605 1
= 10628 10629
= 10627 1
+ 10599 5
+ 10583 10632
+ 10612 17
+ 10607 10634
+ 10607 1
= 10635 10636
= 10634 1
+ 10587 5
+ 10586 10639
+ 10611 17
+ 10610 10641
+ 10610 1
= 10642 10643
= 10641 1
+ 5 10582
+ 17 10646
+ 112 25
+ 17 113
= 10648 10649
spec 5066 5 5067
spec 10650 10582 10651
+ 10582 5
+ 17 10653
+ 10606 17
+ 112 10655
= 10656 113
+ 10606 1
+ 1 10606
= 10658 10659
spec 15 10582 1476
spec 10660 5 10661
refl 10654
law 10663
subst 10657 10653 10646 10662 10664
+ 10611 1
+ 112 10658
= 10666 10667
spec 5084 10582 5085
spec 10668 5 10669
subst 10645 10654 10647 10665 10670
subst 10645 10647 10588 10652 10671
refl 10640
law 10673
subst 10644 10639 10588 10672 10674
+ 10612 1
+ 10610 10666
= 10676 10677
* 252 252
* 127 10679
* 17 10680
+ 10681 5
+ 10682 1
+ 10681 8
= 10683 10684
all 10685
spec 23 10586 1476
spec 10686 10587 10687
spec 10678 5 10688
subst 10638 10640 10589 10675 10689
refl 10633
law 10691
subst 10637 10632 10589 10690 10692
+ 10613 1
+ 10607 10676
= 10694 10695
* 17 9807
+ 10697 5
+ 10698 1
+ 10697 8
= 10699 10700
all 10701
spec 23 10583 1476
spec 10702 10599 10703
spec 10696 5 10704
subst 10631 10633 10590 10693 10705
refl 10626
law 10707
subst 10630 10625 10590 10706 10708
+ 10614 1
+ 10605 10694
= 10710 10711
* 17 854
+ 10713 5
+ 10714 1
+ 10713 8
= 10715 10716
all 10717
spec 23 10581 1476
spec 10718 10600 10719
spec 10712 5 10720
subst 10624 10626 10591 10709 10721
refl 10619
law 10723
subst 10623 10618 10591 10722 10724
+ 10615 1
+ 10604 10710
= 10726 10727
+ 10653 1
+ 10582 8
= 10729 10730
all 10731
spec 23 64 1476
spec 10732 10601 10733
spec 10728 5 10734
subst 10617 10619 10592 10725 10735
= 10596 42
= 10595 1
+ 10583 17
+ 64 10739
* 10740 3175
+ 10607 112
+ 10604 10742
* 10743 3177
= 10744 1
+ 64 10581
+ 10746 10600
+ 10604 10605
+ 10748 1
+ 10604 10629
= 10749 10750
spec 10732 10581 10733
spec 10751 10600 10752
* 64 3175
* 10739 3175
+ 10754 10755
* 10604 3177
* 10742 3177
+ 10757 10758
= 10759 1
+ 10746 10755
+ 10748 10758
= 10762 10749
= 10758 1
+ 10583 10586
+ 10765 10587
+ 10607 10610
+ 10767 1
+ 10607 10643
= 10768 10769
spec 10702 10586 10703
spec 10770 10587 10771
* 10583 3175
* 17 3175
+ 10773 10774
* 10607 3177
* 112 3177
+ 10776 10777
= 10778 1
+ 10765 10774
+ 10767 10777
= 10781 10768
= 10777 1
+ 9978 10582
* 112 51
+ 10785 10606
= 10786 10659
spec 53 17 1476
refl 10784
law 10789
subst 10787 9978 17 10788 10790
* 112 289
+ 10785 311
= 10792 10793
* 127 8
+ 2574 3034
= 10795 10796
all 10797
spec 74 17 1476
spec 10798 51 10799
spec 10794 112 10800
subst 10783 10784 10587 10791 10801
refl 10780
law 10803
subst 10782 10774 10587 10802 10804
+ 1 10777
= 10778 10806
= 10776 1
* 10583 51
* 10583 112
+ 10809 10810
* 10607 51
* 10607 127
+ 10812 10813
= 10814 1
+ 10583 10810
+ 10607 10813
= 10817 10636
= 10813 1
* 10582 112
* 1 10820
* 10606 127
* 5 10822
= 10823 59
* 10606 1
* 112 3034
= 10825 10826
all 4951
spec 86 17 1476
spec 10828 112 10829
spec 10827 112 10830
refl 10821
law 10832
subst 10824 10820 10585 10831 10833
* 10607 1
* 5 10825
= 10835 10836
spec 85 10582 4940
spec 10837 112 10838
subst 10819 10821 10586 10834 10839
refl 10816
law 10841
subst 10818 10810 10586 10840 10842
+ 1 10813
= 10814 10844
spec 53 10583 1476
refl 10811
law 10847
subst 10845 10809 10583 10846 10848
subst 10815 10816 10765 10843 10849
* 10607 289
+ 10812 10835
= 10851 10852
* 10697 8
* 10697 5
* 10697 1
+ 10855 10856
= 10854 10857
all 10858
spec 74 10583 1476
spec 10859 51 10860
spec 10853 112 10861
subst 10808 10811 10765 10850 10862
refl 10775
law 10864
subst 10807 10773 10765 10863 10865
subst 10779 10780 10766 10805 10866
* 10742 1
+ 10835 311
= 10868 10869
* 10698 1
+ 10856 59
= 10871 10872
all 10873
spec 80 10583 1476
spec 10874 17 10875
spec 10870 3175 10876
subst 10764 10775 10766 10867 10877
subst 10764 10766 10600 10772 10878
refl 10761
law 10880
subst 10763 10755 10600 10879 10881
+ 1 10758
= 10759 10883
= 10757 1
* 64 51
* 64 112
+ 10886 10887
* 10604 51
* 10604 127
+ 10889 10890
= 10891 1
+ 64 10887
+ 10604 10890
= 10894 10622
* 10604 1
* 5 70
= 10896 10897
spec 85 5 4940
spec 10898 112 10899
refl 10893
law 10901
subst 10895 10887 10581 10900 10902
+ 1 10890
= 10891 10904
spec 53 64 1476
refl 10888
law 10907
subst 10905 10886 64 10906 10908
subst 10892 10893 10746 10903 10909
* 10604 289
+ 10889 10896
= 10911 10912
* 10582 8
* 10582 5
* 10582 1
+ 10915 10916
= 10914 10917
all 10918
spec 74 64 1476
spec 10919 51 10920
spec 10913 112 10921
subst 10885 10888 10746 10910 10922
refl 10756
law 10924
subst 10884 10754 10746 10923 10925
subst 10760 10761 10747 10882 10926
* 10743 1
+ 10896 10868
= 10928 10929
* 10653 1
+ 10916 59
= 10931 10932
all 10933
spec 80 64 1476
spec 10934 10739 10935
spec 10930 3175 10936
subst 10745 10756 10747 10927 10937
subst 10745 10747 10602 10753 10938
* 10740 356
* 10743 618
= 10941 10928
refl 10940
law 10943
subst 10942 356 3175 3233 10944
* 1 618
= 10595 10946
= 10594 1
+ 64 10583
+ 10949 17
+ 10604 10607
+ 10951 1
+ 10604 10636
= 10952 10953
spec 10732 10583 10733
spec 10954 17 10955
= 10594 5033
= 10593 1
* 1 10646
* 5 25
+ 10604 59
= 10960 10961
spec 73 5 10028
spec 10962 10582 10963
= 10593 59
= 10577 1
= 10577 42
spec 3036 17 3037
refl 502
law 10969
subst 10967 406 10582 10968 10970
subst 10966 10653 10646 10662 10971
refl 505
law 10973
subst 10965 502 10646 10972 10974
subst 10958 10959 10949 10964 10975
refl 506
law 10977
subst 10957 505 10949 10976 10978
subst 10948 10950 10740 10956 10979
refl 507
law 10981
subst 10947 506 10740 10980 10982
subst 10738 10940 10741 10945 10983
subst 10738 10741 10602 10939 10984
refl 508
law 10986
subst 10737 507 10602 10985 10987
subst 10598 10603 10592 10736 10988
subst 10597 508 10592 10989 10987
+ 10586 10646
+ 10583 10991
+ 10581 10992
+ 64 10993
+ 17 10994
+ 17 10606
+ 10610 10996
+ 10607 10997
+ 10605 10998
+ 10604 10999
+ 112 11000
= 11001 1
+ 17 10993
+ 64 11003
+ 112 10999
+ 10604 11005
= 11006 10622
= 11005 1
+ 17 10992
+ 10581 11009
+ 112 10998
+ 10605 11011
= 11012 10629
= 11011 1
+ 17 10991
+ 10583 11015
+ 112 10997
+ 10607 11017
= 11018 10636
= 11017 1
+ 10586 10647
+ 112 10996
+ 10610 11022
= 11023 10643
refl 11021
law 11025
subst 11024 10647 10588 10652 11026
+ 112 10643
+ 10610 113
= 11028 11029
spec 5066 10586 5067
spec 11030 10646 11031
subst 11020 11021 10589 11027 11032
refl 11016
law 11034
subst 11019 11015 10589 11033 11035
+ 112 10636
+ 10607 113
= 11037 11038
spec 5066 10583 5067
spec 11039 10991 11040
subst 11014 11016 10590 11036 11041
refl 11010
law 11043
subst 11013 11009 10590 11042 11044
+ 112 10629
+ 10605 113
= 11046 11047
spec 5066 10581 5067
spec 11048 10992 11049
subst 11008 11010 10591 11045 11050
refl 11004
law 11052
subst 11007 11003 10591 11051 11053
+ 112 10622
+ 10604 113
= 11055 11056
spec 5066 64 5067
spec 11057 10993 11058
subst 11002 11004 10592 11054 11059
= 10579 113
= 10578 1
+ 1 1076
+ 51 11063
* 11064 10646
+ 5 935
+ 51 11066
* 11067 10996
= 11068 1
+ 10581 10765
+ 64 11070
+ 10646 11071
+ 10605 10767
+ 10604 11073
+ 10996 11074
= 11075 1
+ 10586 10582
+ 10583 11077
+ 10581 11078
+ 64 11079
+ 5 11080
+ 10610 10606
+ 10607 11082
+ 10605 11083
+ 10604 11084
+ 17 11085
= 11086 1
+ 5 11079
+ 64 11088
+ 17 11084
+ 10604 11090
= 11091 10622
= 11090 1
+ 5 11078
+ 10581 11094
+ 17 11083
+ 10605 11096
= 11097 10629
= 11096 1
+ 5 11077
+ 10583 11100
+ 17 11082
+ 10607 11102
= 11103 10636
+ 17 10643
+ 10610 25
= 11105 11106
spec 10215 10586 10216
spec 11107 10582 11108
refl 11101
law 11110
subst 11104 11100 10991 11109 11111
+ 17 10636
+ 10607 25
= 11113 11114
spec 10215 10583 10216
spec 11115 11077 11116
subst 11099 11101 10992 11112 11117
refl 11095
law 11119
subst 11098 11094 10992 11118 11120
+ 17 10629
+ 10605 25
= 11122 11123
spec 10215 10581 10216
spec 11124 11078 11125
subst 11093 11095 10993 11121 11126
refl 11089
law 11128
subst 11092 11088 10993 11127 11129
+ 17 10622
+ 10604 25
= 11131 11132
spec 10215 64 10216
spec 11133 11079 11134
subst 11087 11089 10994 11130 11135
+ 10582 11071
+ 5 11137
+ 10606 11074
+ 17 11139
= 11140 25
= 11139 1
+ 10582 11070
+ 64 11143
+ 10606 11073
+ 10604 11145
= 11146 10622
= 11145 1
+ 10582 10765
+ 10581 11149
+ 10606 10767
+ 10605 11151
= 11152 10629
= 11151 1
+ 10582 10586
+ 10583 11155
+ 10606 10610
+ 10607 11157
= 11158 10636
spec 10660 10586 10661
refl 11156
law 11161
subst 11159 11155 11077 11160 11162
+ 10606 10636
+ 10607 10658
= 11164 11165
+ 9807 8
+ 9807 1
+ 5 11168
= 11167 11169
all 11170
spec 34 10582 1476
spec 11171 10583 11172
spec 11166 10586 11173
subst 11154 11156 11078 11163 11174
refl 11150
law 11176
subst 11153 11149 11078 11175 11177
+ 10606 10629
+ 10605 10658
= 11179 11180
spec 11171 10581 11172
spec 11181 10765 11182
subst 11148 11150 11079 11178 11183
refl 11144
law 11185
subst 11147 11143 11079 11184 11186
+ 10606 10622
+ 10604 10658
= 11188 11189
spec 11171 64 11172
spec 11190 11070 11191
subst 11142 11144 11080 11187 11192
refl 11138
law 11194
subst 11141 11137 11080 11193 11195
+ 10996 1
+ 17 10658
= 11197 11198
spec 9881 10582 9882
spec 11199 11071 11200
subst 11076 11138 11081 11196 11201
subst 11076 11081 10994 11136 11202
* 51 10646
* 11063 10646
+ 11204 11205
* 51 10996
* 11066 10996
+ 11207 11208
= 11209 1
+ 10646 11205
+ 10996 11208
= 11212 11197
= 11208 1
+ 10581 10586
+ 10949 11215
+ 10605 10610
+ 10951 11217
= 11218 1
+ 10583 11215
+ 64 11220
+ 10607 11217
+ 10604 11222
= 11223 10622
+ 10607 10629
+ 10605 10636
= 11225 11226
+ 10697 1
+ 5 11228
= 10700 11229
all 11230
spec 34 10583 1476
spec 11231 10581 11232
spec 11227 10586 11233
refl 11221
law 11235
subst 11224 11220 11070 11234 11236
spec 10954 11215 10955
subst 11219 11221 11071 11237 11238
* 1076 10646
+ 10959 11240
* 5 10996
* 935 10996
+ 11242 11243
= 11244 1
+ 10949 11240
+ 10951 11243
= 11247 10952
= 11243 1
* 1076 5
* 1076 10582
+ 11250 11251
* 935 17
* 935 10606
+ 11253 11254
= 11255 1
+ 10581 11251
+ 10605 11254
= 11258 10629
= 11254 1
* 112 10582
* 1 11261
* 127 10606
* 5 11263
= 11264 59
= 11263 1
* 406 112
* 4669 127
= 11268 3035
refl 11267
law 11270
subst 11269 406 10582 10968 11271
= 1 11268
* 4669 1
* 127 311
= 11274 11275
spec 4955 17 4956
spec 11276 112 11277
subst 11273 11267 11261 11278 11271
subst 11266 11267 10820 11272 11279
subst 11266 10820 10585 10831 11280
refl 11262
law 11282
subst 11265 11261 10585 11281 11283
spec 4939 10582 4941
subst 11260 11262 10586 11284 11285
refl 11257
law 11287
subst 11259 11251 10586 11286 11288
+ 1 11254
= 11255 11290
= 11253 1
* 1 148
* 5 146
= 11294 59
refl 11293
law 11296
subst 11295 148 1450 3038 11297
spec 4939 5 4941
subst 11292 11293 10581 11298 11299
refl 11252
law 11301
subst 11291 11250 10581 11300 11302
subst 11256 11257 11215 11289 11303
* 935 25
+ 11253 4937
= 11305 11306
* 2441 8
* 2441 5
* 2441 1
+ 11309 11310
= 11308 11311
all 11312
spec 74 1076 1476
spec 11313 5 11314
spec 11307 10582 11315
subst 11249 11252 11215 11304 11316
refl 11246
law 11318
subst 11248 11240 11215 11317 11319
+ 1 11243
= 11244 11321
refl 11241
law 11323
subst 11322 10959 10949 10964 11324
subst 11245 11246 11216 11320 11325
* 11066 1
+ 59 4937
= 11327 11328
spec 79 1076 10054
spec 11329 10646 11330
subst 11214 11241 11216 11326 11331
subst 11214 11216 11071 11239 11332
refl 11211
law 11334
subst 11213 11205 11071 11333 11335
+ 1 11208
= 11209 11337
= 11207 1
* 51 10582
+ 218 11340
* 51 10606
+ 2469 11342
= 11343 1
+ 5 11340
+ 17 11342
= 11346 25
spec 56 10582 1476
refl 11345
law 11349
subst 11347 11340 10582 11348 11350
+ 1 11342
= 11343 11352
refl 11341
law 11354
subst 11353 218 5 2527 11355
subst 11344 11345 10646 11351 11356
* 51 25
+ 2469 55
= 11358 11359
* 51 8
+ 218 55
= 11361 11362
all 11363
spec 74 51 1476
spec 11364 5 11365
spec 11360 10582 11366
subst 11339 11341 10646 11357 11367
refl 11206
law 11369
subst 11338 11204 10646 11368 11370
subst 11210 11211 11072 11336 11371
* 11067 1
+ 55 11327
= 11373 11374
spec 3201 11063 3202
spec 11375 10646 11376
subst 11069 11206 11072 11372 11377
subst 11069 11072 10994 11203 11378
* 11064 502
* 11067 10577
= 11381 11373
refl 11380
law 11383
subst 11382 502 10646 10972 11384
* 1 10577
= 10578 11386
= 723 1
+ 11063 51
+ 11066 51
= 11390 1
+ 51 1076
+ 1 11392
+ 5 289
+ 51 8
= 11394 11395
spec 34 1 1476
spec 33 51 11397
spec 11396 1076 11398
+ 1076 51
+ 1 11400
+ 935 51
+ 5 11402
= 11403 8
+ 935 1
+ 1 935
= 11405 11406
spec 15 1076 1476
spec 11407 51 11408
refl 11401
law 11410
subst 11404 11400 11392 11409 11411
+ 11066 1
+ 5 11405
= 11413 11414
spec 22 1076 9924
spec 11415 51 11416
subst 11391 11401 11393 11412 11417
subst 11391 11393 11064 11399 11418
s 11063
= 1 11390
+ 11063 0
s 11422
+ 11066 0
s 11424
= 11425 193
add0 11063
law 11427
refl 11423
law 11429
subst 11426 11422 11063 11428 11430
addS 11063 0
law 11432
subst 11391 11423 11420 11431 11433
refl 11389
law 11435
subst 11421 11389 11420 11434 11436
= 723 193
= 625 1
* 3175 1
* 3177 5
= 11441 1
+ 55 311
+ 218 2574
= 11444 1
+ 1 311
+ 5 2574
= 11447 8
refl 11446
law 11449
subst 11448 311 1076 4944 11450
+ 1 2574
= 11444 11452
refl 11443
law 11454
subst 11453 55 1 10512 11455
subst 11445 11446 11063 11451 11456
spec 3197 1 3203
subst 11442 11443 11063 11457 11458
= 625 64
refl 361
law 11461
subst 11460 356 3175 3233 11462
subst 11439 11440 11063 11459 11463
refl 501
law 11465
subst 11438 361 11063 11464 11466
subst 11388 11420 11389 11437 11467
subst 11388 11389 11064 11419 11468
refl 503
law 11470
subst 11387 501 11064 11469 11471
subst 11062 11380 11065 11385 11472
subst 11062 11065 10994 11379 11473
refl 504
law 11475
subst 11061 503 10994 11474 11476
subst 10580 10995 10592 11060 11477
subst 10580 10592 508 10990 11478
gen 11479
gen 11480
gen 11481
gen 11482
mp 513 10576 11483
intro 11484
imp 480 9339
all 11486
imp 11487 89
all 11488
imp 11489 89
imp 204 11490
all 11491
spec 11491 1 1476
spec 92 1 1476
mp 92 11493 11494
intro 11495
imp 360 9339
all 11497
imp 11498 89
all 11499
imp 11500 89
imp 436 11501
imp 11491 11502
all 11503
= 7 0
imp 11505 89
all 11506
imp 11507 89
imp 11508 491
all 11509
imp 11510 89
all 11511
imp 11512 89
imp 97 11513
ind 11491
* 6 112
s 11516
* 11517 1
* 238 0
s 11519
= 11518 11520
imp 11521 89
all 11522
imp 11523 89
imp 11508 11524
all 11525
spec 11511 0 1476
spec 181 1 1476
imp 97 186
imp 236 11529
imp 108 1706
imp 1385 11531
all 11532
spec 125 193 1476
spec 11533 0 11534
spec 11530 1 11535
mp 11508 11536 1476
mp 97 11537 3720
mp 180 11528 11538
intro 11539
dne 11540
intro 11541
gen 11542
mp 11526 11527 11543
intro 11544
intro 11545
mp 11514 11515 11546
mp 436 1487 1476
mp 204 1476 11548
= 7 618
imp 11550 89
all 11551
imp 11552 89
* 8042 17
s 11554
= 9349 11555
imp 11556 89
all 11557
imp 11558 89
imp 11553 11559
all 11560
imp 11561 89
all 11562
imp 11563 89
* 441 5
= 11565 9553
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
all 11570
= 113 112
imp 11572 89
all 11573
imp 11574 89
* 571 5
= 11576 9564
imp 11577 89
all 11578
imp 11579 89
imp 11580 89
all 11581
imp 11582 89
imp 9330 11583
imp 9492 11584
imp 8040 11585
imp 1259 11586
imp 1807 8086
imp 302 11588
all 11589
* 742 5
s 9589
= 11591 11592
imp 11593 89
all 11594
imp 11595 89
imp 11596 89
all 11597
imp 11598 89
imp 436 11599
imp 3386 11600
imp 11590 11601
imp 1846 11602
all 11603
= 59 747
imp 11605 89
all 11606
imp 11607 89
imp 421 11608
imp 302 11609
all 11610
* 775 5
* 7335 1
s 11613
= 11612 11614
imp 11615 89
all 11616
imp 11617 89
imp 11618 89
all 11619
imp 11620 89
imp 436 11621
imp 432 11622
imp 11611 11623
imp 2730 11624
all 11625
all 11626
spec 457 112 1476
spec 11627 17 11628
spec 11604 17 11629
spec 11587 5 11630
mp 417 11631 1476
mp 428 11632 1476
spec 92 17 1476
mp 11575 11633 11634
mp 797 11635 1476
= 7 620
imp 11637 89
all 11638
imp 11639 89
* 9694 17
s 11641
= 9722 11642
imp 11643 89
all 11644
imp 11645 89
imp 11640 11646
all 11647
imp 11648 89
all 11649
imp 11650 89
= 7 846
imp 11652 89
all 11653
imp 11654 89
* 8298 1
* 8329 17
s 11657
= 11656 11658
imp 11659 89
all 11660
imp 11661 89
imp 11655 11662
all 11663
imp 11664 89
all 11665
imp 11666 89
* 127 11642
+ 11668 17
* 9694 11669
s 11670
= 9722 11671
imp 11672 89
all 11673
imp 11674 89
imp 11640 11675
all 11676
* 17 9553
+ 11678 1
spec 11665 11679 1476
* 775 1
= 11681 5
imp 11682 89
all 11683
imp 11684 89
s 9799
* 9398 11686
* 112 11686
+ 11688 5
* 8042 11689
s 11690
= 1 11671
* 9694 1
s 11693
* 127 11694
+ 11695 1
* 9694 11696
s 11697
* 9696 11694
= 11698 11699
* 8329 1
s 11701
* 5 11702
+ 11703 1
* 8329 11704
s 11705
* 8329 5
s 11707
* 11708 11702
= 11706 11709
all 11710
spec 468 8042 1476
spec 11711 112 11712
spec 11700 5 11713
refl 11691
law 11715
subst 11692 11691 11687 11714 11716
= 1 127
imp 11718 89
* 9696 11642
= 9722 11720
imp 11721 89
all 11722
imp 11723 89
* 8329 252
s 11725
= 11681 11726
imp 11727 89
all 11728
imp 11729 89
* 11726 5
= 11681 11731
imp 11732 89
all 11733
imp 11734 89
imp 11730 11735
= 9646 17
imp 11737 89
all 11738
imp 11739 89
= 9646 69
imp 11741 89
all 11742
imp 11743 89
imp 11740 11744
all 11745
* 193 569
s 11747
spec 322 11748 1476
spec 11746 9398 11749
spec 11736 11686 11750
= 11656 11726
imp 11752 89
all 11753
imp 11754 89
imp 3557 11755
spec 11756 1 1476
spec 209 127 9284
spec 325 1 1476
spec 324 127 11759
mp 11640 11760 1476
mp 1329 11758 11761
mp 11719 11762 1476
mp 2043 11757 11763
mp 9726 11751 11764
mp 11724 1476 11765
intro 11766
* 8329 112
s 11768
* 11726 11769
= 11656 11770
imp 11771 89
all 11772
imp 11773 89
subst 1588 1 127 1476 2072
* 846 747
s 11776
* 11777 1
= 11778 5
imp 11779 89
all 11780
imp 11781 89
* 11686 9398
= 1 11720
* 9696 1
* 1 9696
= 11785 11786
spec 66 9398 1476
spec 11787 11686 11788
refl 11687
law 11790
subst 11784 11687 11783 11789 11791
* 7305 1
= 11793 11642
imp 11794 89
all 11795
imp 11796 89
= 11778 11769
imp 11798 89
all 11799
imp 11800 89
* 11769 5
= 11778 11802
imp 11803 89
all 11804
imp 11805 89
imp 11801 11806
* 1776 780
s 11808
* 11809 1
= 11810 17
imp 11811 89
all 11812
imp 11813 89
= 11810 69
imp 11815 89
all 11816
imp 11817 89
imp 11814 11818
all 11819
spec 322 7276 1476
spec 11820 11686 11821
spec 11807 9398 11822
* 7276 17
= 11824 11686
spec 11795 17 1476
mp 11825 11826 1476
intro 11827
mp 11797 11823 11828
subst 11782 11783 11687 11792 11829
subst 11774 127 1 11775 11830
mp 11724 1476 11831
intro 11832
mp 11719 11767 11833
intro 11834
dne 11835
subst 11685 11687 11691 11717 11836
intro 11837
gen 11838
mp 11677 11680 11839
intro 11840
mp 11667 1476 11841
intro 11842
gen 11843
mp 11568 1476 11844
intro 11845
dne 11846
mp 11651 1476 11847
intro 11848
gen 11849
mp 11571 11636 11850
intro 11851
dne 11852
mp 11564 1476 11853
intro 11854
gen 11855
mp 11489 11549 11856
intro 11857
dne 11858
intro 11859
intro 11860
gen 11861
mp 11504 11547 11862
mp 11492 11496 11863
intro 11864
intro 11865
gen 11866
gen 11867
mp 500 11485 11868
intro 11869
* 17 2988
+ 11871 5
* 112 11872
s 11873
= 11874 1
* 17 17
* 5 11876
* 1 11877
+ 3206 10604
+ 11878 11879
+ 51 11880
s 406
* 11882 2988
= 1 11883
= 11883 1
+ 51 10604
+ 51 3206
* 11886 11887
+ 51 10582
* 11889 3022
= 11890 1
+ 11878 10604
+ 11887 11892
* 5 10585
+ 11894 10582
+ 3022 11895
= 11896 1
+ 3206 11892
+ 51 11898
+ 1450 11895
+ 51 11900
= 11901 289
+ 11894 1
+ 1450 11903
+ 1450 1
+ 11894 11905
= 11904 11906
+ 3026 8
+ 5 3027
= 11908 11909
all 11910
spec 34 3206 1476
spec 11911 11878 11912
spec 11907 10604 11913
refl 11899
law 11915
subst 11902 11898 11880 11914 11916
+ 3022 1
+ 51 11905
= 11918 11919
+ 2500 1
= 11921 11395
all 11922
spec 23 51 1476
spec 11923 3206 11924
spec 11920 11892 11925
subst 11897 11899 11881 11917 11926
* 51 11887
* 10604 11887
+ 11928 11929
* 51 3022
* 10582 3022
+ 11931 11932
= 11933 1
+ 11887 11929
+ 3022 11932
= 11936 11918
= 11932 1
+ 10604 11878
+ 10582 1
+ 1 10582
= 11940 11941
spec 15 10604 1476
spec 11942 11878 11943
* 10604 3206
+ 10889 11945
* 10582 51
* 10582 1450
+ 11947 11948
= 11949 1
+ 10604 11945
+ 10582 11948
= 11952 11940
= 11948 1
* 1 11876
* 5 11955
* 5 10584
* 17 11957
= 11958 1
* 64 11876
spec 10898 11876 10899
* 59 11876
* 69 10584
* 1 10584
= 11963 11964
= 70 3206
spec 66 5 1476
spec 11966 1 11967
refl 11962
law 11969
subst 11965 59 64 11968 11970
= 1 11963
* 148 1
* 112 59
= 11973 11974
all 11975
spec 86 5 1476
spec 11976 1 11977
spec 84 11876 11978
subst 11972 11962 11956 11979 11970
subst 11959 11962 11960 11971 11980
subst 11959 11960 11878 11961 11981
* 17 3206
* 5 11983
* 112 1450
* 17 11985
= 11986 70
= 11985 1
* 3206 17
* 1450 1
* 5 311
= 11990 11991
spec 85 17 4940
spec 11992 17 11993
* 70 17
* 148 112
= 11996 1076
= 311 1076
spec 66 17 1476
spec 11998 1 11999
refl 11995
law 12001
subst 11997 70 3206 12000 12002
= 1 11996
spec 10828 1 10829
spec 11975 17 12005
subst 12004 11995 11983 12006 12002
subst 11988 11995 11989 12003 12007
subst 11988 11989 11955 11994 12008
refl 11984
law 12010
subst 11987 11983 11955 12009 12011
* 17 311
= 10916 12013
spec 11976 17 11977
spec 12014 3206 12015
subst 11954 11984 11956 12012 12016
subst 11954 11956 11878 11982 12017
refl 11951
law 12019
subst 11953 11945 11878 12018 12020
+ 1 11948
= 11949 12022
spec 53 10604 1476
refl 11946
law 12025
subst 12023 10889 10604 12024 12026
subst 11950 11951 11939 12021 12027
* 10582 289
+ 11947 10916
= 12029 12030
* 10606 8
* 10606 5
+ 12033 10825
= 12032 12034
all 12035
spec 74 10604 1476
spec 12036 51 12037
spec 12031 3206 12038
subst 11938 11946 11939 12028 12039
subst 11938 11939 11892 11944 12040
refl 11935
law 12042
subst 11937 11929 11892 12041 12043
+ 1 11932
= 11933 12045
= 11931 1
* 51 51
* 51 3206
+ 12048 12049
* 51 1450
+ 12048 12051
= 12052 1
+ 51 12049
+ 51 12051
= 12055 289
spec 56 3206 1476
refl 12054
law 12058
subst 12056 12049 3206 12057 12059
+ 1 12051
= 12052 12061
spec 56 51 1476
refl 12050
law 12064
subst 12062 12048 51 12063 12065
subst 12053 12054 11887 12060 12066
* 51 289
+ 12048 55
= 12068 12069
spec 11364 51 11365
spec 12070 3206 12071
subst 12047 12050 11887 12067 12072
refl 11930
law 12074
subst 12046 11928 11887 12073 12075
subst 11934 11935 11893 12044 12076
* 11889 1
+ 55 10916
= 12078 12079
spec 3201 10604 3202
spec 12080 11887 12081
subst 11891 11930 11893 12077 12082
subst 11891 11893 11881 11927 12083
* 11886 459
* 11889 2988
= 12086 12078
= 2988 1
+ 3206 51
+ 1 1450
= 11905 12090
spec 15 3206 1476
spec 12091 51 12092
s 3206
= 1 3025
= 3025 1
+ 3206 0
s 12097
= 3049 193
add0 3206
law 12100
refl 12098
law 12102
subst 12099 12097 3206 12101 12103
addS 3206 0
law 12105
subst 12096 12098 12094 12104 12106
refl 12089
law 12108
subst 12095 12089 12094 12107 12109
= 2988 193
refl 459
law 12112
subst 12111 70 3206 12000 12113
subst 12088 12094 12089 12110 12114
subst 12088 12089 11887 12093 12115
refl 12085
law 12117
subst 12087 459 11887 12116 12118
* 1 2988
= 11883 12120
= 11882 1
+ 10604 51
spec 11942 51 11943
s 10604
+ 10582 51
= 1 12126
= 12126 1
+ 10604 0
s 12129
+ 10582 0
s 12131
= 12132 193
add0 10604
law 12134
refl 12130
law 12136
subst 12133 12129 10604 12135 12137
addS 10604 0
law 12139
subst 12128 12130 12125 12138 12140
refl 12123
law 12142
subst 12127 12123 12125 12141 12143
= 11882 193
spec 11998 5 11999
refl 464
law 12147
subst 12145 69 10604 12146 12148
subst 12122 12125 12123 12144 12149
subst 12122 12123 11886 12124 12150
refl 465
law 12152
subst 12121 464 11886 12151 12153
subst 11885 12085 11888 12119 12154
subst 11885 11888 11881 12084 12155
subst 11884 465 11881 12156 12153
+ 11880 51
+ 1450 10582
+ 11894 12159
+ 12160 51
= 12161 1
+ 51 11879
+ 11878 12163
+ 11894 289
+ 51 11903
= 12165 12166
* 17 10609
+ 12168 8
+ 12168 1
+ 5 12170
= 12169 12171
all 12172
spec 34 11878 1476
spec 12173 51 12174
spec 12167 11879 12175
+ 11879 51
+ 11878 12177
+ 12159 51
+ 11894 12179
= 12180 11903
= 12179 1
+ 3206 11886
+ 1450 289
= 12184 11919
spec 11911 51 11912
spec 12185 10604 12186
+ 3206 12123
+ 1450 12126
= 12189 11905
refl 12188
law 12191
subst 12190 12123 11886 12124 12192
+ 12159 1
+ 1450 11940
= 12194 12195
+ 3026 5
+ 12197 1
= 12198 11908
all 12199
spec 23 3206 1476
spec 12200 10604 12201
spec 12196 51 12202
subst 12182 12188 12183 12193 12203
subst 12182 12183 12163 12187 12204
refl 12178
law 12206
subst 12181 12177 12163 12205 12207
+ 12160 1
+ 11894 12194
= 12209 12210
+ 12168 5
+ 12212 1
= 12213 12169
all 12214
spec 23 11878 1476
spec 12215 11879 12216
spec 12211 51 12217
subst 12162 12178 12164 12208 12218
subst 12162 12164 11881 12176 12219
s 11880
= 1 12161
+ 11880 0
s 12223
+ 12160 0
s 12225
= 12226 193
add0 11880
law 12228
refl 12224
law 12230
subst 12227 12223 11880 12229 12231
addS 11880 0
law 12233
subst 12162 12224 12221 12232 12234
refl 12158
law 12236
subst 12222 12158 12221 12235 12237
= 11874 193
= 11873 1
* 1 10604
+ 12241 5
+ 1 12242
* 17 12243
* 5 10582
+ 12245 17
+ 5 12246
* 112 12247
= 12248 1
* 17 12242
+ 70 12250
* 112 12246
+ 148 12252
= 12253 1
+ 3206 12250
+ 1450 12252
= 12256 11905
= 12252 1
* 17 12241
+ 12259 69
* 112 12245
+ 12261 406
= 12262 1
+ 11878 69
+ 11894 406
= 12265 11903
refl 12264
law 12267
subst 12266 69 10604 12146 12268
+ 1 406
= 12262 12270
= 12261 1
* 17 10604
* 1 12273
* 5 11261
= 12275 59
= 11261 1
* 10604 17
spec 12014 17 12015
* 69 17
= 11267 1076
refl 12280
law 12282
subst 12281 69 10604 12146 12283
= 1 11267
* 406 1
* 112 70
= 12286 12287
spec 10828 5 10829
spec 12288 17 12289
subst 12285 12280 12273 12290 12283
subst 12277 12280 12278 12284 12291
subst 12277 12278 11877 12279 12292
refl 12274
law 12294
subst 12276 12273 11877 12293 12295
* 3206 10604
spec 11992 10604 11993
* 70 10604
* 148 10582
= 12300 10583
refl 12299
law 12302
subst 12301 70 3206 12000 12303
= 1 12300
spec 11975 10604 12005
subst 12305 12299 12259 12306 12303
subst 12272 12299 12297 12304 12307
subst 12272 12297 12274 12298 12308
subst 12272 12274 11878 12296 12309
refl 12260
law 12311
subst 12271 12259 11878 12310 12312
subst 12263 12264 11892 12269 12313
+ 12245 1
* 112 12315
+ 12261 311
= 12316 12317
spec 10798 12241 10799
spec 12318 5 12319
subst 12258 12260 11892 12314 12320
refl 12255
law 12322
subst 12257 12250 11892 12321 12323
+ 1 12252
= 12253 12325
refl 12251
law 12327
subst 12326 70 3206 12000 12328
subst 12254 12255 11898 12324 12329
spec 10798 1 10799
spec 9991 12242 12331
subst 12249 12251 11898 12330 12332
subst 12249 11898 11880 11914 12333
= 11873 311
= 11872 1
+ 12242 1
+ 12246 5
= 12338 1
+ 12241 13
+ 12245 8
+ 5 12315
= 12341 12342
* 17 10606
+ 12344 8
+ 12344 1
+ 5 12346
= 12345 12347
all 12348
spec 34 12241 1476
spec 12349 1 12350
spec 12343 5 12351
+ 12241 8
+ 12245 18
= 12354 12315
refl 12353
law 12356
subst 12355 8 13 10173 12357
+ 12246 1
+ 12245 25
= 12359 12360
+ 12344 5
+ 12362 1
= 12363 12345
all 12364
spec 23 12241 1476
spec 12365 5 12366
spec 12361 1 12367
subst 12339 12353 12340 12358 12368
subst 12339 12340 12243 12352 12369
= 11872 13
= 11871 1
* 5 11887
* 17 3022
= 12374 1
+ 5 12241
spec 2504 12241 2505
* 5 3206
+ 9975 12378
* 17 1450
+ 9978 12380
= 12381 1
+ 5 12378
+ 17 12380
= 12384 25
= 12380 1
* 64 17
spec 10898 17 10899
* 59 17
* 69 112
= 12390 1076
refl 12389
law 12392
subst 12391 59 64 11968 12393
= 1 12390
spec 84 17 11978
subst 12395 12389 12378 12396 12393
subst 12386 12389 12387 12394 12397
subst 12386 12387 12241 12388 12398
refl 12383
law 12400
subst 12385 12378 12241 12399 12401
+ 1 12380
= 12381 12403
refl 12379
law 12405
subst 12404 9975 5 4748 12406
subst 12382 12383 12376 12402 12407
spec 10007 3206 10008
subst 12375 12379 12376 12408 12409
subst 12375 12376 12242 12377 12410
= 11871 70
refl 460
law 12413
subst 12412 459 11887 12116 12414
subst 12372 12373 12242 12411 12415
refl 461
law 12417
subst 12371 460 12242 12416 12418
subst 12336 12337 12243 12370 12419
refl 462
law 12421
subst 12335 461 12243 12420 12422
subst 12240 12244 11880 12334 12423
refl 463
law 12425
subst 12239 462 11880 12424 12426
subst 11875 12221 12158 12238 12427
subst 11875 12158 11881 12220 12428
subst 11875 11881 465 12157 12429
gen 12430
gen 12431
gen 12432
mp 469 11870 12433
intro 12434
* 6653 5
* 7276 1
s 12437
= 12436 12438
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
all 12443
imp 12444 89
= 58 252
imp 12446 89
all 12447
spec 8039 193 1476
spec 293 1 1476
mp 293 12449 12450
imp 692 186
imp 7900 12452
spec 11533 17 11534
spec 12453 112 12454
+ 193 5
= 12456 17
spec 478 5 1476
+ 6 17
= 12459 1
+ 51 13
+ 168 5
= 1 12462
= 12462 1
+ 5006 5
= 12465 1
+ 51 18
= 12467 289
refl 11395
law 12469
subst 12468 8 13 10173 12470
+ 5006 1
+ 51 25
= 12472 12473
spec 11923 5 11924
spec 12474 1 12475
subst 12466 11395 12461 12471 12476
= 12462 13
refl 7
law 12479
subst 12478 6 2500 2534 12480
subst 12464 11921 12461 12477 12481
subst 12463 7 12461 12482 12480
+ 289 5
spec 11923 1 11924
spec 11922 5 12485
= 12459 42
= 6 1
spec 15 1 1476
spec 14 51 12489
= 1 2503
= 2503 1
+ 1 0
s 12493
= 2511 193
add0 1
law 12496
refl 12494
law 12498
subst 12495 12493 1 12497 12499
addS 1 0
law 12501
subst 12492 12494 193 12500 12502
refl 3032
law 12504
subst 12491 3032 193 12503 12505
subst 12488 3032 289 12490 12506
refl 12456
law 12508
subst 12487 193 289 12507 12509
subst 12460 12484 12461 12486 12510
subst 12460 12461 7 12483 12511
subst 12460 7 17 1476 12512
mp 12457 12458 12513
intro 12514
mp 480 12455 12515
mp 3322 12516 1476
mp 9330 12451 12517
* 8180 5
s 11793
= 12519 12520
imp 12521 89
all 12522
imp 12523 89
imp 12524 89
all 12525
imp 12526 89
* 6653 1
* 6652 6652
* 6652 12529
s 12530
= 12528 12531
imp 12532 89
all 12533
= 289 6652
imp 12535 89
all 12536
imp 12537 89
spec 404 437 1476
= 289 625
imp 12540 89
all 12541
imp 12542 89
imp 302 12543
imp 9500 12544
spec 309 168 1476
spec 12545 252 12546
mp 9496 12547 9531
mp 1846 12548 1476
mp 12538 12539 12549
* 620 747
s 12551
* 12552 5
s 11778
= 12553 12554
imp 12555 89
all 12556
imp 12557 89
imp 12558 89
all 12559
imp 12560 89
* 618 8179
* 2947 12562
+ 12563 5
* 8180 12564
= 12565 12520
imp 12566 89
all 12567
imp 12568 89
* 356 6652
* 2987 12570
+ 12571 1
spec 12559 12572 1476
* 6653 12572
* 7276 12571
s 12575
= 12574 12576
spec 12567 12571 1476
= 12565 1
* 6653 12571
+ 12580 12528
* 8180 12563
+ 12582 12519
= 12583 1
+ 12580 12531
* 8179 8179
* 8179 12586
s 12587
+ 12582 12588
= 12589 1
* 570 12571
s 12591
+ 12580 12592
* 7214 12563
s 12594
+ 12582 12595
= 12596 1
+ 6653 570
* 12598 12571
s 12599
+ 8180 7214
* 12601 12563
s 12602
* 1 12563
s 12604
= 12603 12605
= 1 7305
= 7305 1
+ 356 168
* 12609 569
s 12610
+ 618 356
* 12612 576
s 12613
= 12614 1
+ 6652 570
s 12616
= 1 12601
+ 8180 1
+ 8179 1
s 12620
= 12619 12621
spec 11 6652 1476
spec 12622 570 12623
refl 12598
law 12625
subst 12618 12598 12617 12624 12626
= 12614 193
* 12612 1
+ 628 361
= 12629 12630
+ 620 5
* 12632 1
+ 8768 59
= 12633 12634
all 12635
spec 80 356 1476
spec 12636 168 12637
spec 12631 569 12638
refl 12611
law 12640
subst 12628 12610 12616 12639 12641
subst 12615 12617 12598 12627 12642
s 4836
= 7305 12644
+ 356 17
s 12646
= 1 12612
addS 356 17
law 12649
refl 12609
law 12651
subst 12648 12609 12647 12650 12652
= 620 193
+ 618 112
= 1 12655
refl 12646
law 12657
subst 12656 12646 127 1476 12658
refl 618
law 12660
subst 12654 127 12646 12659 12661
subst 10144 12647 12609 12653 12662
refl 7276
law 12664
subst 12645 618 12609 12663 12665
subst 12608 12611 12598 12643 12666
subst 12607 7276 12598 12667 12665
refl 12600
law 12669
subst 12606 12598 7276 12668 12670
+ 12580 12591
s 12672
+ 12582 12594
s 12674
= 12675 193
= 1 12602
* 12601 1
* 8180 1
* 7214 1
+ 12679 12680
= 12678 12681
+ 12552 5
* 12683 1
* 12552 1
+ 12685 59
= 12684 12686
all 12687
spec 80 6653 1476
spec 12688 570 12689
spec 12682 12571 12690
refl 12599
law 12692
subst 12677 12599 12672 12691 12693
refl 12673
law 12695
subst 12676 12672 12599 12694 12696
addS 12580 12591
law 12698
subst 12597 12673 12600 12697 12699
subst 12597 12600 12576 12671 12700
+ 12582 193
= 12589 12702
= 1 12594
= 12594 1
* 168 2987
* 569 12570
* 12706 12707
* 576 12562
* 1 12709
= 12710 12587
* 356 2947
= 1 12712
= 12712 1
* 168 5
* 356 12715
* 356 17
* 618 12717
= 12718 628
refl 12716
law 12720
subst 12719 12715 569 1476 12721
+ 12245 1450
+ 10604 12723
+ 5 12724
= 1 12718
= 12718 1
+ 5 10604
* 3175 12728
* 3177 10587
= 12730 1
+ 12728 12723
+ 10587 1
+ 17 11940
= 12733 12734
spec 9881 10604 9882
spec 12735 12723 12736
* 51 12728
* 112 12728
+ 12738 12739
* 51 10587
* 127 10587
+ 12741 12742
= 12743 1
+ 12728 12739
+ 10587 12742
= 12746 12733
= 12742 1
+ 1450 12245
spec 3029 12245 3030
* 112 10604
+ 148 12751
* 127 10582
+ 146 12753
= 12754 1
+ 1450 12751
+ 3026 12753
= 12757 3027
= 12753 1
* 5 406
* 17 4669
= 12761 70
refl 12760
law 12763
subst 12762 406 10582 10968 12764
* 1450 17
* 3026 1
* 17 3034
= 12767 12768
spec 11976 112 11977
spec 12769 17 12770
* 148 17
* 146 112
= 12773 1076
refl 12772
law 12775
subst 12774 148 1450 3038 12776
= 1 12773
* 146 1
* 127 70
= 12779 12780
spec 4955 5 4956
spec 12781 17 12782
subst 12778 12772 12751 12783 12776
subst 12759 12772 12766 12777 12784
subst 12759 12766 12760 12771 12785
subst 12759 12760 12245 12765 12786
refl 12756
law 12788
subst 12758 12751 12245 12787 12789
+ 1 12753
= 12754 12791
refl 12752
law 12793
subst 12792 148 1450 3038 12794
subst 12755 12756 12749 12790 12795
* 127 25
+ 146 3034
= 12797 12798
* 252 8
+ 3259 2656
= 12800 12801
all 12802
spec 74 112 1476
spec 12803 5 12804
spec 12799 10604 12805
subst 12748 12752 12749 12796 12806
subst 12748 12749 12723 12750 12807
refl 12745
law 12809
subst 12747 12739 12723 12808 12810
+ 1 12742
= 12743 12812
= 12741 1
* 51 10604
+ 218 12815
+ 2469 11340
= 12817 1
+ 5 12815
+ 17 11340
= 12820 25
spec 56 10604 1476
refl 12819
law 12823
subst 12821 12815 10604 12822 12824
+ 1 11340
= 12817 12826
refl 12816
law 12828
subst 12827 218 5 2527 12829
subst 12818 12819 12728 12825 12830
spec 11360 10604 11366
subst 12814 12816 12728 12831 12832
refl 12740
law 12834
subst 12813 12738 12728 12833 12835
subst 12744 12745 12732 12811 12836
spec 3197 12728 3203
subst 12731 12740 12732 12837 12838
subst 12731 12732 12725 12737 12839
* 3175 12715
* 3177 12717
= 12842 3195
= 12717 1
* 5006 5
* 3175 17
= 12846 1
+ 218 69
+ 2469 406
= 12849 1
+ 5 69
+ 17 406
= 12852 25
refl 12851
law 12854
subst 12853 69 10604 12146 12855
= 12849 12270
refl 12848
law 12858
subst 12857 218 5 2527 12859
subst 12850 12851 12728 12856 12860
= 11440 11443
spec 3201 17 3202
spec 12862 5 12863
subst 12847 12848 12728 12861 12864
= 12717 3206
refl 12715
law 12867
subst 12866 168 5006 5049 12868
subst 12844 12845 12728 12865 12869
refl 12841
law 12871
subst 12843 12715 12728 12870 12872
* 1 12717
= 12718 12874
subst 12875 356 3175 3233 12721
subst 12727 12841 12729 12873 12876
subst 12727 12729 12725 12840 12877
subst 12726 12716 12725 12878 12721
* 5006 3172
+ 17 3026
* 3175 12881
= 12882 1
+ 10604 12245
+ 3172 12884
+ 10582 12344
+ 12881 12886
= 12887 1
+ 1450 12884
+ 5 12889
+ 3026 12886
+ 17 12891
= 12892 25
= 12891 1
+ 10604 12749
+ 3026 12344
+ 10582 12896
= 12897 11940
refl 12895
law 12899
subst 12898 12749 12723 12750 12900
+ 3026 11940
+ 10582 3027
= 12902 12903
+ 854 8
+ 854 1
+ 5 12906
= 12905 12907
all 12908
spec 34 1450 1476
spec 12909 10604 12910
spec 12904 12245 12911
subst 12894 12895 12724 12901 12912
refl 12890
law 12914
subst 12893 12889 12724 12913 12915
+ 12881 1
+ 17 3027
= 12917 12918
spec 9881 1450 9882
spec 12919 12884 12920
subst 12888 12890 12725 12916 12921
* 51 3172
* 17 3172
+ 12923 12924
* 51 12881
* 112 12881
+ 12926 12927
= 12928 1
+ 3172 12924
+ 12881 12927
= 12931 12917
= 12927 1
+ 69 12380
* 112 3026
+ 406 12935
= 12936 1
+ 10604 12380
+ 10582 12935
= 12939 11940
= 12935 1
* 10604 112
spec 12014 112 12015
* 406 127
= 12944 3035
refl 12390
law 12946
subst 12945 69 10604 12146 12947
= 1 12944
spec 12288 112 12289
subst 12949 12390 12380 12950 12947
subst 12941 12390 12942 12948 12951
subst 12941 12942 12245 12943 12952
refl 12938
law 12954
subst 12940 12380 12245 12953 12955
+ 1 12935
= 12936 12957
refl 12934
law 12959
subst 12958 69 10604 12146 12960
subst 12937 12938 12884 12956 12961
* 112 25
+ 406 311
= 12963 12964
spec 10798 5 10799
spec 12965 1450 12966
subst 12933 12934 12884 12962 12967
refl 12930
law 12969
subst 12932 12924 12884 12968 12970
+ 1 12927
= 12928 12972
= 12926 1
+ 218 12051
* 51 3026
+ 2469 12976
= 12977 1
+ 5 12051
+ 17 12976
= 12980 25
spec 56 1450 1476
refl 12979
law 12983
subst 12981 12051 1450 12982 12984
+ 1 12976
= 12977 12986
refl 12975
law 12988
subst 12987 218 5 2527 12989
subst 12978 12979 3172 12985 12990
spec 11360 1450 11366
subst 12974 12975 3172 12991 12992
refl 12925
law 12994
subst 12973 12923 3172 12993 12995
subst 12929 12930 12885 12971 12996
spec 12862 3172 12863
subst 12883 12925 12885 12997 12998
subst 12883 12885 12725 12922 12999
* 5006 2987
* 3175 2947
= 13002 11440
refl 13001
law 13004
subst 13003 2987 3172 3237 13005
* 1 2947
= 12712 13007
refl 12706
law 13009
subst 13008 168 5006 5049 13010
subst 12714 13001 12880 13006 13011
subst 12714 12880 12725 13000 13012
subst 12714 12725 12716 12879 13013
subst 12714 12716 6652 12722 13014
subst 12713 12706 6652 13015 13010
* 8179 1
= 13017 12587
= 1 12709
= 12709 1
* 569 356
* 13021 6652
* 576 618
* 13023 8179
* 1 8179
= 13024 13025
* 576 1
= 13027 4836
spec 66 569 1476
spec 13028 356 13029
refl 13022
law 13031
subst 13026 13021 6652 13030 13032
= 1 13024
* 13023 1
* 576 628
= 13035 13036
* 747 5
* 13038 1
* 747 59
= 13039 13040
all 13041
spec 86 569 1476
spec 13042 356 13043
spec 13037 6652 13044
subst 13034 13022 12707 13045 13032
subst 13020 13022 12529 13033 13046
refl 12707
law 13048
subst 13019 12707 12529 13047 13049
refl 12530
law 13051
subst 13018 12529 12707 13050 13052
subst 12711 6652 12706 13016 13053
* 2947 1
* 7214 13055
* 12712 13027
= 13056 13057
* 7260 59
* 747 1
* 625 13060
= 13059 13061
all 13062
* 5565 59
* 1049 70
= 13064 13065
all 13066
all 13067
spec 412 168 1476
spec 13068 569 13069
spec 13063 2987 13070
spec 13058 12570 13071
subst 12705 12708 12530 13054 13072
refl 12591
law 13074
subst 12704 12591 12530 13073 13075
refl 12585
law 13077
subst 12703 12530 12591 13076 13078
subst 12590 12593 12576 12701 13079
+ 12582 1
= 12583 13081
refl 12581
law 13083
subst 13082 12528 12531 1476 13084
subst 12584 12585 12576 13080 13085
+ 12563 1
* 8180 13087
+ 12582 12679
= 13088 13089
* 12552 8
+ 12553 12685
= 13091 13092
all 13093
spec 74 6653 1476
spec 13094 12571 13095
spec 13090 1 13096
subst 12579 12581 12576 13086 13097
mp 12577 12578 13098
intro 13099
mp 12569 12573 13100
intro 13101
mp 12561 1476 13102
intro 13103
gen 13104
mp 12534 12550 13105
intro 13106
dne 13107
mp 12527 1476 13108
intro 13109
gen 13110
mp 12448 12518 13111
intro 13112
dne 13113
mp 12445 1476 13114
intro 13115
gen 13116
mp 435 1476 13117
intro 13118
dne 13119
intro 13120
intro 13121
intro 13122
intro 13123
gen 13124
gen 13125
gen 13126
gen 13127
mp 458 12435 13128
intro 13129
* 4669 69
= 13131 1
* 112 83
* 112 69
* 127 13134
= 13135 1
* 112 10897
* 146 148
= 1 13138
spec 12781 70 12782
refl 408
law 13141
subst 13139 408 13137 13140 13142
= 13135 3034
= 13134 1
* 17 148
= 1 13146
= 13146 1
= 13146 70
refl 10897
law 13150
subst 13149 70 3206 12000 13151
subst 13148 12378 12241 12399 13152
subst 13147 10897 12241 13153 13151
* 17 64
= 12751 1
* 1 69
= 12760 59
refl 13157
law 13159
subst 13158 69 10604 12146 13160
* 3206 5
spec 11992 5 11993
* 70 5
= 12772 3206
refl 13164
law 13166
subst 13165 70 3206 12000 13167
= 1 12772
spec 11975 5 12005
subst 13169 13164 13155 13170 13167
subst 13156 13164 13162 13168 13171
subst 13156 13162 13157 13163 13172
subst 13156 13157 12241 13161 13173
= 13134 311
refl 83
law 13176
subst 13175 59 64 11968 13177
subst 13145 13155 12241 13174 13178
subst 13145 12241 10897 13154 13179
refl 13133
law 13181
subst 13144 83 10897 13180 13182
subst 13136 13137 408 13143 13183
spec 11276 59 11277
subst 13132 13133 408 13184 13185
gen 13186
gen 13187
gen 13188
gen 13189
mp 413 13130 13190
intro 13191
spec 395 1 1476
mp 302 13193 1476
* 168 1
* 17 11876
s 13196
= 13195 13197
imp 13198 89
all 13199
imp 13200 89
s 59
* 6 13202
= 13203 399
spec 13199 13202 1476
s 64
* 193 13206
* 1 1
* 1 13208
s 13209
= 13207 13210
subst 1591 5 193 1476 1593
* 6 5
s 13213
* 6894 13214
= 13215 1
+ 13208 13209
+ 13208 13217
+ 13208 13218
+ 1 13219
+ 1 13220
+ 1 13221
+ 51 13222
+ 51 13223
* 193 193
* 193 13225
s 13226
* 6 6
* 6 13228
s 13229
= 1 13230
= 13230 1
+ 13223 51
+ 397 398
+ 397 13234
+ 397 13235
+ 5 13236
+ 5 13237
+ 5 13238
+ 51 13239
+ 13240 51
= 13241 1
+ 13222 51
+ 51 13243
+ 13239 51
+ 51 13245
= 13246 289
= 13245 1
+ 51 13221
+ 1 13249
spec 11396 13221 11398
+ 13221 51
+ 1 13252
+ 13238 51
+ 5 13254
= 13255 8
= 13254 1
+ 51 13220
+ 1 13258
spec 11396 13220 11398
+ 13220 51
+ 1 13261
+ 13237 51
+ 5 13263
= 13264 8
= 13263 1
+ 51 13219
+ 1 13267
spec 11396 13219 11398
+ 13219 51
+ 1 13270
+ 13236 51
+ 5 13272
= 13273 8
= 13272 1
+ 51 13218
+ 13208 13276
+ 397 289
+ 397 1
+ 51 13279
= 13278 13280
+ 11876 8
+ 11876 1
+ 5 13283
= 13282 13284
all 13285
spec 34 13208 1476
spec 13286 51 13287
spec 13281 13218 13288
+ 13218 51
+ 13208 13290
+ 13235 51
+ 397 13292
= 13293 13279
= 13292 1
+ 51 13217
+ 13208 13296
spec 13281 13217 13288
+ 13217 51
+ 13208 13299
+ 13234 51
+ 397 13301
= 13302 13279
= 13301 1
+ 51 13209
+ 13208 13305
spec 13281 13209 13288
+ 13209 51
+ 13208 13308
+ 398 51
+ 397 13310
= 13311 13279
+ 398 1
+ 1 398
= 13313 13314
spec 15 13209 1476
spec 13315 51 13316
refl 13309
law 13318
subst 13312 13308 13305 13317 13319
+ 13234 1
+ 397 13313
= 13321 13322
+ 11876 5
+ 13324 1
= 13325 13282
all 13326
spec 23 13208 1476
spec 13327 13209 13328
spec 13323 51 13329
subst 13304 13309 13306 13320 13330
subst 13304 13306 13296 13307 13331
refl 13300
law 13333
subst 13303 13299 13296 13332 13334
+ 13235 1
+ 397 13321
= 13336 13337
spec 13327 13217 13328
spec 13338 51 13339
subst 13295 13300 13297 13335 13340
subst 13295 13297 13276 13298 13341
refl 13291
law 13343
subst 13294 13290 13276 13342 13344
+ 13236 1
+ 397 13336
= 13346 13347
spec 13327 13218 13328
spec 13348 51 13349
subst 13275 13291 13277 13345 13350
subst 13275 13277 13267 13289 13351
refl 13271
law 13353
subst 13274 13270 13267 13352 13354
+ 13237 1
+ 5 13346
= 13356 13357
spec 22 13219 9924
spec 13358 51 13359
subst 13266 13271 13268 13355 13360
subst 13266 13268 13258 13269 13361
refl 13262
law 13363
subst 13265 13261 13258 13362 13364
+ 13238 1
+ 5 13356
= 13366 13367
spec 22 13220 9924
spec 13368 51 13369
subst 13257 13262 13259 13365 13370
subst 13257 13259 13249 13260 13371
refl 13253
law 13373
subst 13256 13252 13249 13372 13374
+ 13239 1
+ 5 13366
= 13376 13377
spec 22 13221 9924
spec 13378 51 13379
subst 13248 13253 13250 13375 13380
subst 13248 13250 13223 13251 13381
refl 13244
law 13383
subst 13247 13243 13223 13382 13384
+ 13240 1
+ 51 13376
= 13386 13387
spec 11923 13222 11924
spec 13388 51 13389
subst 13242 13244 13224 13385 13390
s 13223
= 1 13241
+ 13223 0
s 13394
+ 13240 0
s 13396
= 13397 193
add0 13223
law 13399
refl 13395
law 13401
subst 13398 13394 13223 13400 13402
addS 13223 0
law 13404
subst 13242 13395 13392 13403 13405
refl 13233
law 13407
subst 13393 13233 13392 13406 13408
= 13230 193
= 13229 1
+ 1 13208
+ 1 13412
+ 51 13413
* 289 13414
+ 5 397
+ 5 13416
+ 51 13417
* 2500 13418
= 13419 1
+ 1 13218
+ 13414 13421
+ 5 13235
+ 13418 13423
= 13424 1
+ 13413 13421
+ 51 13426
+ 13417 13423
+ 51 13428
= 13429 289
= 13428 1
+ 13412 13421
+ 1 13432
+ 13416 13423
+ 5 13434
= 13435 8
= 13434 1
+ 13208 13421
+ 1 13438
+ 397 13423
+ 5 13440
= 13441 8
+ 397 8
+ 5 13279
= 13443 13444
spec 13286 1 13287
spec 13445 13218 13446
refl 13439
law 13448
subst 13442 13438 13220 13447 13449
+ 13416 1
= 13451 13444
spec 22 13208 9924
spec 13452 13421 13453
subst 13437 13439 13221 13450 13454
refl 13433
law 13456
subst 13436 13432 13221 13455 13457
+ 13417 1
+ 5 13451
= 13459 13460
spec 22 13412 9924
spec 13461 13421 13462
subst 13431 13433 13222 13458 13463
refl 13427
law 13465
subst 13430 13426 13222 13464 13466
+ 13418 1
+ 51 13459
= 13468 13469
spec 11923 13413 11924
spec 13470 13421 13471
subst 13425 13427 13223 13467 13472
* 51 13414
* 1 13414
+ 13474 13475
* 51 13418
* 5 13418
+ 13477 13478
= 13479 1
+ 13414 13475
+ 13418 13478
= 13482 13468
= 13478 1
* 1 13413
+ 52 13485
* 5 13417
+ 9975 13487
= 13488 1
+ 1 13485
+ 5 13487
= 13491 8
= 13487 1
* 1 13412
+ 13208 13494
* 5 13416
+ 397 13496
= 13497 13279
* 5 8
+ 397 59
= 13499 13500
spec 73 1 10028
spec 13501 13208 13502
refl 13495
law 13504
subst 13498 13494 13217 13503 13505
spec 13501 13412 13502
subst 13493 13495 13218 13506 13507
refl 13490
law 13509
subst 13492 13485 13218 13508 13510
+ 1 13487
= 13488 13512
refl 13486
law 13514
subst 13513 52 1 10036 13515
subst 13489 13490 13421 13511 13516
spec 10043 13413 10044
subst 13484 13486 13421 13517 13518
refl 13481
law 13520
subst 13483 13475 13421 13519 13521
+ 1 13478
= 13479 13523
= 13477 1
* 51 13413
+ 12048 13526
* 51 13417
+ 12048 13528
= 13529 1
+ 51 13526
+ 51 13528
= 13532 289
= 13528 1
* 51 13412
+ 55 13535
* 51 13416
+ 218 13537
= 13538 1
+ 1 13535
+ 5 13537
= 13541 8
= 13537 1
* 51 13208
+ 55 13544
* 51 397
+ 218 13546
= 13547 1
+ 1 13544
+ 5 13546
= 13550 8
spec 56 13208 1476
refl 13549
law 13553
subst 13551 13544 13208 13552 13554
+ 1 13546
= 13547 13556
refl 13545
law 13558
subst 13557 55 1 10512 13559
subst 13548 13549 13412 13555 13560
spec 11364 1 11365
spec 11363 13208 13562
subst 13543 13545 13412 13561 13563
refl 13540
law 13565
subst 13542 13535 13412 13564 13566
+ 1 13537
= 13538 13568
refl 13536
law 13570
subst 13569 55 1 10512 13571
subst 13539 13540 13413 13567 13572
spec 11363 13412 13562
subst 13534 13536 13413 13573 13574
refl 13531
law 13576
subst 13533 13526 13413 13575 13577
+ 1 13528
= 13529 13579
refl 13527
law 13581
subst 13580 12048 51 12063 13582
subst 13530 13531 13414 13578 13583
spec 12070 13413 12071
subst 13525 13527 13414 13584 13585
refl 13476
law 13587
subst 13524 13474 13414 13586 13588
subst 13480 13481 13422 13522 13589
spec 3201 1 3202
spec 3200 13414 13591
subst 13420 13476 13422 13590 13592
subst 13420 13422 13223 13473 13593
* 289 13225
* 2500 13228
= 13596 3198
= 13228 1
* 289 289
* 2500 2500
= 13600 1
+ 289 13412
spec 11922 13412 12485
* 1 289
+ 12068 13604
* 51 2500
* 5 2500
+ 13606 13607
= 13608 1
+ 289 13604
+ 2500 13607
= 13611 11921
= 13607 1
+ 52 13208
+ 9975 397
+ 1 397
= 13615 13616
refl 13614
law 13618
subst 13617 52 1 10036 13619
spec 10043 1 10044
subst 13613 13614 13412 13620 13621
refl 13610
law 13623
subst 13612 13604 13412 13622 13624
+ 1 13607
= 13608 13626
= 13606 1
+ 12048 218
= 13629 1
+ 51 55
+ 51 218
= 13632 289
refl 13631
law 13634
subst 13633 55 1 10512 13635
+ 1 218
= 13629 13637
refl 12069
law 13639
subst 13638 12048 51 12063 13640
subst 13630 13631 289 13636 13641
spec 12070 1 12071
subst 13628 12069 289 13642 13643
refl 13605
law 13645
subst 13627 12068 289 13644 13646
subst 13609 13610 13602 13625 13647
spec 3200 289 13591
subst 13601 13605 13602 13648 13649
subst 13601 13602 13414 13603 13650
* 289 193
* 2500 6
= 13653 3198
refl 13652
law 13655
subst 13654 193 289 12507 13656
* 1 6
= 13228 13658
refl 13225
law 13660
subst 13659 193 289 12507 13661
subst 13598 13652 13599 13657 13662
subst 13598 13599 13414 13651 13663
refl 13595
law 13665
subst 13597 13225 13414 13664 13666
* 1 13228
= 13229 13668
refl 13226
law 13670
subst 13669 193 289 12507 13671
subst 13411 13595 13415 13667 13672
subst 13411 13415 13223 13594 13673
refl 13227
law 13675
subst 13410 13226 13223 13674 13676
subst 13232 13392 13233 13409 13677
subst 13232 13233 13224 13391 13678
subst 13231 13227 13224 13679 13676
+ 51 289
+ 51 13412
* 13681 13682
+ 51 2500
+ 51 13416
* 13684 13685
= 13686 1
+ 1 13421
+ 51 13688
+ 13682 13689
+ 5 13423
+ 51 13691
+ 13685 13692
= 13693 1
+ 13412 13689
+ 51 13695
+ 13416 13692
+ 51 13697
= 13698 289
= 13697 1
+ 13208 13689
+ 1 13701
+ 397 13692
+ 5 13703
= 13704 8
= 13703 1
+ 13208 13688
+ 51 13707
+ 397 13691
+ 51 13709
= 13710 289
= 13709 1
spec 13445 13421 13446
subst 13712 13439 13221 13450 13713
refl 13708
law 13715
subst 13711 13707 13221 13714 13716
spec 13281 13688 13288
subst 13706 13708 13249 13717 13718
refl 13702
law 13720
subst 13705 13701 13249 13719 13721
spec 13452 13689 13453
subst 13700 13702 13250 13722 13723
subst 13700 13250 13223 13251 13724
refl 13696
law 13726
subst 13699 13695 13223 13725 13727
+ 13685 1
+ 51 13451
= 13729 13730
spec 11923 13412 11924
spec 13731 13689 13732
subst 13694 13696 13224 13728 13733
* 51 13682
* 289 13682
+ 13735 13736
* 51 13685
* 2500 13685
+ 13738 13739
= 13740 1
+ 13682 13736
+ 13685 13739
= 13743 13729
= 13739 1
+ 1 13217
+ 13682 13746
+ 5 13234
+ 13685 13748
= 13749 1
+ 13412 13746
+ 51 13751
+ 13416 13748
+ 51 13753
= 13754 289
= 13753 1
+ 13208 13746
+ 1 13757
+ 397 13748
+ 5 13759
= 13760 8
spec 13445 13217 13446
refl 13758
law 13763
subst 13761 13757 13421 13762 13764
spec 13452 13746 13453
subst 13756 13758 13688 13765 13766
refl 13752
law 13768
subst 13755 13751 13688 13767 13769
spec 13731 13746 13732
subst 13750 13752 13689 13770 13771
* 1 13682
+ 13735 13773
* 5 13685
+ 13738 13775
= 13776 1
+ 13682 13773
+ 13685 13775
= 13779 13729
= 13775 1
+ 52 13494
+ 9975 13496
= 13783 1
+ 1 13494
+ 5 13496
= 13786 8
refl 13785
law 13788
subst 13787 13494 13217 13503 13789
+ 1 13496
= 13783 13791
refl 13782
law 13793
subst 13792 52 1 10036 13794
subst 13784 13785 13746 13790 13795
spec 10043 13412 10044
subst 13781 13782 13746 13796 13797
refl 13778
law 13799
subst 13780 13773 13746 13798 13800
+ 1 13775
= 13776 13802
= 13738 1
+ 12048 13535
+ 12048 13537
= 13806 1
+ 51 13535
+ 51 13537
= 13809 289
refl 13808
law 13811
subst 13810 13535 13412 13564 13812
= 13806 13568
refl 13805
law 13815
subst 13814 12048 51 12063 13816
subst 13807 13808 13682 13813 13817
spec 12070 13412 12071
subst 13804 13805 13682 13818 13819
refl 13774
law 13821
subst 13803 13735 13682 13820 13822
subst 13777 13778 13747 13801 13823
spec 3200 13682 13591
subst 13745 13774 13747 13824 13825
subst 13745 13747 13689 13772 13826
refl 13742
law 13828
subst 13744 13736 13689 13827 13829
+ 1 13739
= 13740 13831
refl 13737
law 13833
subst 13832 13735 13682 13820 13834
subst 13741 13742 13690 13830 13835
* 13684 1
+ 55 3198
= 13837 13838
spec 3201 289 3202
spec 13839 13682 13840
subst 13687 13737 13690 13836 13841
subst 13687 13690 13224 13734 13842
* 193 1
s 13844
* 13681 13845
* 13684 13214
= 13847 13837
= 13214 1
+ 13412 51
+ 13416 51
= 13851 1
+ 51 13208
+ 1 13853
spec 11396 13208 11398
+ 13208 51
+ 1 13856
+ 397 51
+ 5 13858
= 13859 8
= 13279 13616
spec 15 13208 1476
spec 13861 51 13862
refl 13857
law 13864
subst 13860 13856 13853 13863 13865
spec 13452 51 13453
subst 13852 13857 13854 13866 13867
subst 13852 13854 13682 13855 13868
s 13412
= 1 13851
+ 13412 0
s 13872
+ 13416 0
s 13874
= 13875 193
add0 13412
law 13877
refl 13873
law 13879
subst 13876 13872 13412 13878 13880
addS 13412 0
law 13882
subst 13852 13873 13870 13881 13883
refl 13850
law 13885
subst 13871 13850 13870 13884 13886
= 13214 193
= 13213 1
* 289 1
* 2500 5
= 13891 1
+ 55 13208
+ 218 397
= 13894 13616
refl 13893
law 13896
subst 13895 55 1 10512 13897
spec 3200 1 13591
subst 13892 13893 13412 13898 13899
= 13213 64
refl 13844
law 13902
subst 13901 193 289 12507 13903
subst 13889 13890 13412 13900 13904
refl 13845
law 13906
subst 13888 13844 13412 13905 13907
subst 13849 13870 13850 13887 13908
subst 13849 13850 13682 13869 13909
refl 13846
law 13911
subst 13848 13845 13682 13910 13912
* 1 13214
= 13215 13914
s 193
= 6894 1
+ 289 51
+ 2500 51
= 13919 1
+ 51 3032
+ 51 2503
= 13922 289
refl 13921
law 13924
subst 13923 3032 289 12490 13925
spec 11922 51 12485
subst 13920 13921 13681 13926 13927
s 289
= 1 13919
+ 289 0
s 13931
+ 2500 0
s 13933
= 13934 193
add0 289
law 13936
refl 13932
law 13938
subst 13935 13931 289 13937 13939
addS 289 0
law 13941
subst 13920 13932 13929 13940 13942
refl 13918
law 13944
subst 13930 13918 13929 13943 13945
= 6894 193
refl 13916
law 13948
subst 13947 193 289 12507 13949
subst 13917 13929 13918 13946 13950
subst 13917 13918 13681 13928 13951
* 13916 13845
refl 13953
law 13954
subst 13915 13916 13681 13952 13955
subst 13216 13846 13683 13913 13956
subst 13216 13683 13224 13843 13957
subst 13216 13224 13227 13680 13958
subst 13211 193 5 13212 13959
mp 13204 13205 13960
intro 13961
mp 13201 1476 13962
intro 13963
gen 13964
mp 196 13194 13965
intro 13966
dne 13967
intro 13968
gen 13969
mp 405 13192 13970
intro 13971
spec 198 1 1476
mp 302 4050 1476
mp 1569 13974 4057
intro 13975
mp 192 13973 13976
intro 13977
gen 13978
mp 396 13972 13979
intro 13980
imp 383 89
all 13982
= 8561 17
imp 13984 89
all 13985
imp 13986 89
imp 13987 89
imp 673 13988
imp 13989 89
imp 13990 89
all 13991
imp 13992 89
* 193 5
spec 373 13994 1476
spec 13993 17 13995
imp 681 89
all 13997
imp 13998 89
spec 13997 1 1476
imp 8568 681
* 438 1
+ 14002 5
= 14003 569
imp 14004 89
all 14005
imp 14006 89
imp 14007 89
imp 6388 14008
imp 14009 89
imp 14010 6397
all 14011
= 376 576
imp 14013 89
all 14014
imp 14015 89
imp 14016 89
imp 242 14017
imp 14018 89
= 576 244
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
imp 242 14024
imp 14025 89
imp 14019 14026
all 14027
all 14028
spec 387 112 1476
spec 14029 17 14030
spec 14012 5 14031
spec 14001 1 14032
mp 383 14033 1476
mp 251 14000 14034
intro 14035
mp 13999 1476 14036
intro 14037
gen 14038
mp 13983 13996 14039
intro 14040
dne 14041
gen 14042
gen 14043
gen 14044
mp 394 13981 14045
intro 14046
mp 382 1476 8707
intro 14048
dne 14049
mp 242 1476 14050
mp 380 1476 1476
intro 14052
intro 14053
mp 382 1476 14054
intro 14055
dne 14056
spec 521 1 1476
= 252 1
= 1 8720
subst 14060 376 127 1476 8731
subst 14059 376 244 8732 14061
mp 245 14058 14062
intro 14063
mp 523 1476 14064
intro 14065
gen 14066
mp 379 14057 14067
intro 14068
dne 14069
mp 248 14051 14070
intro 14071
intro 14072
gen 14073
gen 14074
gen 14075
gen 14076
mp 388 14047 14077
intro 14078
= 362 168
imp 14080 89
all 14081
imp 14082 89
imp 14083 89
imp 360 14084
imp 14085 89
imp 14086 89
all 14087
imp 14088 89
imp 372 14089
all 14090
= 7 168
imp 14092 89
all 14093
imp 14094 89
+ 13195 5
= 14096 0
imp 14097 89
all 14098
imp 14099 89
imp 14100 89
imp 14095 14101
imp 14102 89
imp 14103 89
all 14104
imp 14105 89
ind 372
+ 58 0
= 14108 0
imp 14109 89
all 14110
imp 14111 89
imp 14112 89
imp 293 14113
imp 14114 89
spec 14104 0 1476
mp 293 1476 12450
* 193 0
+ 14118 0
= 14119 0
spec 14110 0 1476
* 6 0
+ 14122 0
= 14123 1
mul0 193
law 14125
add0 14118
law 14127
subst 14124 14118 0 14126 14128
mp 14120 14121 14129
intro 14130
mp 14112 14117 14131
intro 14132
mp 14115 14116 14133
intro 14134
mp 14106 14107 14135
+ 628 5
= 14137 356
imp 14138 89
all 14139
imp 14140 89
imp 14141 89
imp 11553 14142
imp 14143 89
imp 14144 89
all 14145
imp 14146 89
mp 366 1476 1476
intro 14148
intro 14149
mp 368 1476 14150
intro 14151
dne 14152
+ 8768 5
= 14154 618
imp 14155 89
all 14156
imp 14157 89
imp 14158 89
imp 11640 14159
imp 14160 89
imp 14161 89
all 14162
imp 14163 89
= 6 356
imp 14165 89
= 2087 618
imp 14167 89
all 14168
imp 14169 89
+ 628 168
= 14171 356
imp 14172 89
all 14173
imp 14174 89
imp 14175 89
imp 14170 14176
imp 14177 89
spec 14162 6 1476
imp 2496 89
= 2124 5
imp 14181 89
all 14182
imp 14183 89
imp 14180 14184
imp 1706 14185
spec 210 6 1476
spec 14186 356 14187
mp 7916 14188 1476
mp 14166 14189 1476
mp 14170 1476 14190
+ 361 6
= 14192 168
spec 14173 1 1476
+ 625 168
= 14195 1
s 362
s 8753
= 14198 193
refl 14197
law 14200
subst 14199 362 17 1476 14201
addS 361 5
law 14203
subst 14196 14197 168 14202 14204
mp 14193 14194 14205
intro 14206
mp 14175 14191 14207
intro 14208
mp 14178 14179 14209
intro 14210
mp 14164 1476 14211
intro 14212
+ 628 0
= 14214 356
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
imp 9500 14219
imp 14220 89
spec 14162 0 1476
spec 293 112 1476
mp 9500 1476 14223
* 356 193
+ 14225 0
= 14226 168
spec 14216 193 1476
+ 9189 0
= 14229 1
+ 361 356
= 9035 1
+ 64 1
+ 64 168
= 14233 14234
= 1 618
= 1 168
refl 6
law 14238
subst 14237 6 356 1476 14239
refl 356
law 14241
subst 14236 356 6 14240 14242
+ 58 6
refl 14244
law 14245
subst 14235 6 356 14243 14246
subst 14232 14192 168 14205 14247
mulS 356 1
law 14249
add0 14225
law 14251
subst 14230 14225 14231 14250 14252
subst 14230 14231 168 14248 14253
mp 14227 14228 14254
intro 14255
mp 14218 14224 14256
intro 14257
mp 14221 14222 14258
intro 14259
mp 14164 1476 14260
intro 14261
mp 14166 14213 14262
intro 14263
dne 14264
mp 14164 1476 14265
intro 14266
gen 14267
mp 365 14153 14268
intro 14269
dne 14270
intro 14271
mp 368 1476 8926
intro 14273
dne 14274
mp 360 14272 14275
mp 14147 1476 14276
intro 14277
gen 14278
mp 371 1476 14279
intro 14280
dne 14281
intro 14282
gen 14283
mp 14091 14136 14284
gen 14285
mp 374 14079 14286
intro 14287
= 8 356
imp 14289 89
all 14290
imp 14291 89
imp 14292 341
imp 302 14293
all 14294
imp 14295 345
imp 14296 89
imp 14297 89
imp 302 14298
imp 14299 89
imp 14300 89
all 14301
imp 14302 89
imp 353 14303
all 14304
imp 1365 341
imp 302 14306
all 14307
imp 14308 200
imp 14309 89
imp 14310 89
imp 302 14311
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
ind 353
= 59 168
imp 14318 89
all 14319
imp 14320 89
imp 1365 14321
imp 302 14322
all 14323
imp 102 89
imp 14324 14325
imp 14326 89
imp 14327 89
imp 293 14328
imp 14329 89
spec 14314 193 1476
spec 181 0 1476
spec 2636 1 2637
spec 2635 0 14333
mp 302 14334 1476
mp 1365 14335 1476
mp 1449 14332 14336
intro 14337
dne 14338
intro 14339
intro 14340
gen 14341
mp 14324 1476 14342
mp 102 14343 1486
intro 14344
mp 14327 14117 14345
intro 14346
mp 14330 14331 14347
intro 14348
mp 14316 14317 14349
= 8 618
imp 14351 89
all 14352
imp 14353 89
imp 14354 341
imp 302 14355
all 14356
imp 692 89
imp 14357 14358
imp 14359 89
imp 14360 89
imp 302 14361
imp 14362 89
imp 14363 89
all 14364
imp 14365 89
* 5 168
= 289 14367
imp 14368 89
all 14369
imp 14370 89
* 17 356
= 59 14372
imp 14373 89
all 14374
imp 14375 89
imp 14292 14376
imp 302 14377
all 14378
= 113 14367
imp 14380 89
all 14381
imp 14382 89
imp 14383 89
imp 14379 14384
imp 14385 89
imp 14386 89
imp 14371 14387
imp 14388 89
spec 14364 13658 1476
= 289 168
imp 14391 89
all 14392
imp 14393 89
spec 308 6 4144
mp 302 14395 1476
spec 293 5 1476
mp 14394 14396 14397
mp 14371 1476 14398
imp 14237 89
= 70 112
imp 14401 89
all 14402
imp 14403 89
= 70 148
imp 14405 89
all 14406
imp 14407 89
imp 14404 14408
spec 322 1 1476
spec 321 5 14410
spec 14409 168 14411
imp 421 473
imp 302 14413
spec 14414 1 1476
mp 302 14415 1476
spec 324 17 11759
spec 209 168 9284
mp 14292 14418 1476
mp 14400 14419 1476
mp 360 14417 14420
mp 337 14416 14421
mp 341 14412 14422
mp 14376 1476 14423
intro 14424
= 64 14367
spec 14374 5 1476
= 3206 14372
subst 1588 1 168 1476 2072
* 1 356
= 361 14430
spec 66 168 1476
spec 14431 5 14432
subst 14428 168 1 14429 14433
mp 14426 14427 14434
intro 14435
mp 14376 1476 14436
intro 14437
mp 14400 14425 14438
intro 14439
dne 14440
intro 14441
intro 14442
gen 14443
mp 14379 1476 14444
= 8 14367
imp 14446 89
all 14447
imp 14448 89
spec 6165 1 6166
spec 3744 13658 14450
mp 121 14451 1476
spec 332 1 1476
spec 331 6 14453
mp 14394 14454 14397
mp 14449 14452 14455
mp 14383 14445 14456
intro 14457
mp 14386 14399 14458
intro 14459
mp 14389 14390 14460
intro 14461
intro 14462
mp 121 1476 1476
intro 14464
intro 14465
mp 346 1476 14466
intro 14467
dne 14468
mp 121 14463 14469
intro 14470
mp 344 1476 1476
intro 14472
intro 14473
mp 346 1476 14474
intro 14475
dne 14476
mp 344 14471 14477
intro 14478
mp 347 1476 1476
intro 14480
intro 14481
mp 349 1476 14482
intro 14483
dne 14484
mp 347 14479 14485
intro 14486
mp 349 1476 7878
intro 14488
dne 14489
mp 302 14487 14490
intro 14491
mp 350 14492 1476
mp 14366 1476 14493
intro 14494
gen 14495
mp 352 1476 14496
intro 14497
dne 14498
intro 14499
gen 14500
mp 14305 14350 14501
gen 14502
mp 355 14288 14503
intro 14504
+ 9978 1
= 14506 69
imp 14507 89
all 14508
imp 14509 89
= 25 9978
imp 14511 89
all 14512
imp 14513 89
= 113 10785
imp 14515 89
all 14516
imp 14517 89
+ 10785 1
= 14519 5
imp 14520 89
all 14521
imp 14522 89
imp 14523 121
imp 14518 14524
spec 3745 9975 3746
spec 14525 59 14526
= 5 9975
spec 9291 9975 9292
= 1 9978
refl 9975
law 14531
subst 14530 9975 5 4748 14532
mp 14528 14529 14533
mp 14514 14527 14534
= 14519 148
imp 14536 89
all 14537
imp 14538 89
imp 302 14539
imp 11575 14540
= 147 2574
imp 14542 89
all 14543
imp 14544 89
imp 108 14545
imp 9492 14546
all 14547
= 1273 112
imp 14549 89
all 14550
imp 14551 89
= 2539 148
imp 14553 89
all 14554
imp 14555 89
imp 108 14556
imp 14552 14557
all 14558
all 14559
spec 157 5 1476
spec 14560 5 14561
spec 14548 51 14562
spec 14541 1 14563
mp 2581 14564 2648
mp 302 14565 1476
mp 14510 14535 14566
intro 14567
gen 14568
gen 14569
mp 333 14505 14570
intro 14571
+ 2507 1
= 14573 2503
imp 14574 89
all 14575
imp 14576 89
= 5082 18
imp 14578 89
all 14579
imp 14580 89
imp 14581 3742
all 14582
spec 166 5 1476
spec 14583 1 14584
spec 164 51 14585
= 169 2503
imp 14587 89
all 14588
imp 14589 89
= 14573 168
imp 14591 89
all 14592
imp 14593 89
+ 3209 1
= 14595 356
imp 14596 89
all 14597
imp 14598 89
= 14595 5
imp 14600 89
all 14601
imp 14602 89
imp 1706 14603
imp 14599 14604
+ 3214 1
= 14606 17
imp 14607 89
all 14608
imp 14609 89
= 14606 5
imp 14611 89
all 14612
imp 14613 89
imp 108 14614
imp 14610 14615
all 14616
spec 125 2503 1476
spec 14617 6 14618
spec 14605 3032 14619
= 2503 6
imp 2509 14603
spec 110 2503 1476
spec 14622 6 14623
subst 14237 6 2500 2534 14239
subst 2509 2500 6 14625 2506
mp 14621 14624 14626
mp 14594 14620 14627
= 7 2503
imp 14629 89
all 14630
imp 14631 89
= 722 168
imp 14633 89
all 14634
imp 14635 89
imp 186 1706
imp 14636 14637
spec 2465 193 2466
spec 14638 3032 14639
mp 173 14640 1476
= 193 3032
imp 12488 186
spec 110 193 1476
spec 14643 3032 14644
subst 12491 3032 289 12490 12505
subst 12488 289 3032 14646 12507
mp 14642 14645 14647
mp 14632 14641 14648
mp 14590 14628 14649
mp 14577 14586 14650
intro 14651
gen 14652
gen 14653
mp 326 14572 14654
intro 14655
= 3034 406
imp 14657 89
all 14658
imp 14659 89
* 112 64
= 14661 69
spec 14658 64 1476
* 127 10604
= 14664 1
* 311 5
* 2574 17
= 14667 3206
refl 14666
law 14669
subst 14668 311 17 1476 14670
= 1 14667
spec 4951 5 4957
subst 14672 14666 14661 14673 14670
subst 14665 14666 69 14671 14674
mp 14662 14663 14675
intro 14676
mp 14660 1476 14677
intro 14678
gen 14679
mp 314 1476 14680
intro 14681
dne 14682
intro 14683
gen 14684
gen 14685
gen 14686
mp 323 14656 14687
intro 14688
+ 12048 1
= 14690 69
imp 14691 89
all 14692
imp 14693 89
= 289 12048
imp 14695 89
all 14696
imp 14697 89
= 14690 5
imp 14699 89
all 14700
imp 14701 89
imp 14702 302
imp 14698 14703
spec 2636 12048 2637
spec 14704 59 14705
= 51 12048
= 51 1
imp 14708 302
spec 110 51 1476
spec 14709 12048 14710
= 1 12048
refl 12048
law 14713
subst 14712 12048 51 12063 14714
mp 14707 14711 14715
mp 14698 14706 14716
= 14690 148
imp 14718 89
all 14719
imp 14720 89
imp 302 14721
imp 550 14722
= 9511 2574
imp 14724 89
all 14725
imp 14726 89
imp 108 14727
imp 417 14728
all 14729
spec 9526 5 9527
spec 14730 51 14731
spec 14723 1 14732
mp 298 14733 1476
mp 302 14734 1476
mp 14694 14717 14735
intro 14736
intro 14737
gen 14738
gen 14739
mp 310 14689 14740
intro 14741
imp 97 293
spec 175 0 1476
spec 14743 1 14744
mp 97 14745 3720
gen 14746
mp 294 14742 14747
intro 14748
= 51 225
imp 14750 89
all 14751
imp 14752 89
imp 14753 89
imp 223 14754
imp 14755 89
= 51 244
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
imp 242 14761
imp 14762 89
s 935
+ 14764 1
= 14765 258
imp 14766 89
all 14767
imp 14768 89
+ 263 935
= 51 14770
imp 14771 89
all 14772
imp 14773 89
imp 14774 89
imp 14769 14775
imp 14776 89
imp 14763 14777
imp 236 14778
all 14779
all 14780
imp 14756 89
imp 14781 14782
imp 14783 89
imp 14784 89
imp 14756 14785
imp 14786 89
imp 14787 89
all 14788
imp 14789 89
spec 285 51 1476
s 12048
= 217 14792
imp 14793 89
all 14794
imp 14795 89
* 1 14792
+ 14797 51
= 51 14798
imp 14799 89
all 14800
imp 14801 89
imp 14802 89
imp 14796 14803
imp 14804 89
* 168 51
s 14806
= 7 14807
imp 14808 89
all 14809
imp 14810 89
* 1 14807
+ 14812 5
= 51 14813
imp 14814 89
all 14815
imp 14816 89
imp 14817 89
imp 14811 14818
imp 14819 89
+ 3044 1
* 256 51
s 14822
= 14821 14823
imp 14824 89
all 14825
imp 14826 89
* 1 14823
+ 14828 1450
= 51 14829
imp 14830 89
all 14831
imp 14832 89
imp 14833 89
imp 14827 14834
imp 14835 89
imp 14820 14836
imp 236 14837
all 14838
all 14839
imp 14805 89
imp 14840 14841
imp 14842 89
imp 14843 89
imp 14805 14844
imp 14845 89
spec 14788 51 1476
+ 216 0
= 14848 14792
spec 14794 0 1476
= 14848 1
+ 51 51
= 1 14792
= 14792 1
= 1 14852
= 14852 1
+ 51 0
s 14857
= 14858 193
add0 51
law 14860
refl 14858
law 14862
subst 14859 14857 51 14861 14863
addS 51 0
law 14865
subst 14856 14858 216 14864 14866
refl 14852
law 14868
subst 14855 14852 216 14867 14869
= 14792 193
refl 14792
law 14872
subst 14871 12048 51 12063 14873
subst 14854 216 14852 14870 14874
subst 14853 14792 14852 14875 14873
+ 14852 0
add0 14852
law 14878
= 14848 12493
refl 14848
law 14881
subst 14880 216 14852 14870 14882
subst 14851 14877 14852 14879 14883
subst 14851 14852 14792 14876 14884
mp 14849 14850 14885
intro 14886
mp 14796 1476 14887
* 0 14792
+ 14889 51
= 51 14890
spec 14800 0 1476
= 1 14890
= 14890 1
+ 0 51
spec 3 51 1476
= 14890 3032
= 14889 1
* 0 14852
spec 49 14852 1476
= 14889 48
refl 14889
law 14902
subst 14901 14792 14852 14875 14903
subst 14898 14899 0 14900 14904
refl 14890
law 14906
subst 14897 14889 0 14905 14907
subst 14894 14895 51 14896 14908
subst 14893 14890 51 14909 14907
mp 14891 14892 14910
intro 14911
mp 14802 14888 14912
intro 14913
mp 14805 1476 14914
mp 14840 1476 7967
mp 14805 14916 14914
intro 14917
mp 14843 14915 14918
intro 14919
mp 14846 14847 14920
intro 14921
mp 14790 14791 14922
intro 14923
gen 14924
mp 288 14749 14925
intro 14926
spec 2465 1 2466
spec 11532 5 14928
spec 6875 1 6876
mp 108 14930 1476
mp 187 14931 1476
mp 186 14929 14932
mp 204 14933 1476
mp 7949 7950 14934
intro 14935
dne 14936
intro 14937
intro 14938
gen 14939
gen 14940
mp 215 14927 14941
intro 14942
mp 192 13973 1476
spec 1396 1 1476
+ 618 5
= 14946 1
= 1 133
refl 135
law 14949
subst 14948 135 17 1476 14950
subst 5465 17 135 14951 5473
= 14946 128
+ 51 5033
+ 112 193
+ 127 6
= 1 14956
= 14956 1
+ 127 2500
= 14959 1
+ 51 5081
= 14961 289
spec 3211 1 3212
refl 5061
law 14964
subst 14962 113 5033 14963 14965
+ 127 289
+ 51 128
= 14967 14968
spec 10371 51 10372
spec 14969 1 14970
subst 14960 5061 14954 14966 14971
= 14956 128
refl 14955
law 14974
subst 14973 193 289 12507 14975
subst 14958 5060 14954 14972 14976
subst 14957 14955 14954 14977 14975
+ 3175 1
+ 3177 5
= 14980 1
+ 3177 1
= 14982 14968
spec 11923 112 11924
spec 14983 1 14984
subst 14981 5061 14954 14966 14985
= 14946 13
refl 722
law 14988
subst 14987 356 3175 3233 14989
subst 14947 14979 14954 14986 14990
subst 14947 14954 14955 14978 14991
subst 14953 193 5 13212 14992
subst 14947 135 17 14952 14993
mp 1382 14945 14994
intro 14995
mp 1398 1476 14996
intro 14997
gen 14998
mp 196 14944 14999
intro 15000
dne 15001
mp 1385 1476 15002
intro 15003
= 112 113
subst 15005 0 1 4057 4785
subst 6035 25 5 1476 15006
mp 37 1476 15007
intro 15008
dne 15009
mp 1385 1476 15010
intro 15011
mp 192 15004 15012
intro 15013
dne 15014
mp 1385 1476 15015
intro 15016
gen 15017
mp 107 1476 15018
intro 15019
dne 15020
intro 15021
intro 15022
gen 15023
gen 15024
mp 211 14943 15025
intro 15026
imp 186 89
= 8 168
imp 15029 89
all 15030
imp 15031 89
imp 15028 15032
all 15033
imp 206 15034
all 15035
imp 97 89
imp 15037 1365
all 15038
ind 206
mp 97 1476 3720
intro 15041
dne 15042
intro 15043
gen 15044
mp 15039 15040 15045
= 25 356
imp 15047 89
all 15048
imp 15049 89
spec 175 1 1476
spec 174 17 15051
imp 14358 421
spec 15053 1 1476
= 619 6
imp 15055 89
all 15056
imp 15057 89
imp 692 15058
spec 175 17 1476
spec 15059 1 15060
mp 121 15061 1476
subst 1381 193 5 13212 15062
mp 1385 1476 15063
intro 15064
mp 345 15054 15065
mp 337 15052 15066
subst 14354 193 5 13212 15067
mp 15050 1476 15068
intro 15069
gen 15070
mp 196 14944 15071
intro 15072
dne 15073
mp 15032 1476 15074
intro 15075
spec 97 6 1476
subst 14292 0 1 4057 15077
mp 15032 1476 15078
intro 15079
mp 192 15076 15080
intro 15081
dne 15082
intro 15083
gen 15084
intro 15085
gen 15086
mp 15036 15046 15087
mp 207 15027 15088
intro 15089
= 193 0
imp 15091 89
= 6 193
imp 15093 89
all 15094
imp 15095 89
imp 15092 15096
imp 198 15097
all 15098
imp 1440 89
= 0 193
imp 15101 89
all 15102
imp 15103 89
imp 15100 15104
ind 198
mp 1440 1476 1578
intro 15107
dne 15108
intro 15109
mp 15105 15106 15110
= 193 193
spec 15094 1 1476
refl 193
law 15114
mp 15112 15113 15115
intro 15116
intro 15117
intro 15118
gen 15119
mp 15099 15111 15120
mp 199 15090 15121
intro 15122
mp 186 14929 1476
subst 1591 5 1 1476 1593
mp 1588 1590 15125
mp 204 15124 15126
mp 7949 7950 15127
intro 15128
intro 15129
gen 15130
gen 15131
mp 190 15123 15132
intro 15133
nz 1
law 15135
+ 5 193
= 15137 2510
+ 1 6
= 15139 12493
= 6 0
imp 15140 15141
+ 1 168
= 15143 13
= 168 5
imp 15144 15145
all 15146
spec 46 193 1476
spec 15147 0 15148
spec 15142 5 15149
+ 17 6
= 15151 1
= 1 2512
refl 2510
law 15154
subst 15153 2510 5 2516 15155
subst 12464 5 2510 15156 1476
+ 17 2500
= 15158 1
+ 17 289
= 15160 12473
spec 10215 51 10216
spec 15161 1 15162
subst 15159 11395 12461 12471 15163
= 15151 25
refl 15137
law 15166
subst 15165 193 289 12507 15167
subst 15152 11394 12461 15164 15168
subst 15152 12461 7 12483 15169
subst 15152 7 2510 15157 15170
mp 15138 15150 15171
mp 15091 15136 15172
mp 89 1476 15173
intro 15174
gen 15175
mp 179 1476 15176
intro 15177
dne 15178
intro 15179
gen 15180
mp 182 15134 15181
intro 15182
spec 14634 1 1476
+ 356 5
= 15185 193
= 1 135
refl 25
law 15188
subst 15187 25 5 1476 15189
subst 1591 5 25 15190 1593
= 15185 1
+ 51 42
s 25
s 135
= 1 15195
= 15195 1
+ 42 51
+ 5 112
+ 15199 51
= 15200 1
+ 1 5006
spec 11396 17 11398
+ 1 2507
+ 5 3209
= 15205 8
refl 15204
law 15207
subst 15206 2507 5006 5036 15208
+ 15199 1
= 15210 10213
spec 22 17 9924
spec 15211 51 15212
subst 15201 15204 15202 15209 15213
subst 15201 15202 15193 15203 15214
s 42
= 1 15200
+ 42 0
s 15218
+ 15199 0
s 15220
= 15221 193
add0 42
law 15223
refl 15219
law 15225
subst 15222 15218 42 15224 15226
addS 42 0
law 15228
subst 15201 15219 15216 15227 15229
refl 15198
law 15231
subst 15217 15198 15216 15230 15232
= 15195 193
spec 5034 1 5035
refl 15194
law 15236
subst 15234 25 42 15235 15237
subst 15197 15216 15198 15233 15238
subst 15197 15198 15193 15215 15239
subst 15196 15194 15193 15240 15237
+ 3175 5
= 15242 1
+ 51 135
= 15244 289
refl 12473
law 15246
subst 15245 25 42 15235 15247
= 14979 5061
spec 11923 17 11924
spec 15249 1 15250
subst 15243 12473 15193 15248 15251
= 15185 13
refl 169
law 15254
subst 15253 168 5006 5049 15255
subst 15192 12472 15193 15252 15256
subst 15192 15193 15194 15241 15257
subst 15186 25 5 15191 15258
mp 170 15184 15259
intro 15260
mp 14636 1476 15261
intro 15262
gen 15263
mp 107 1476 15264
intro 15265
dne 15266
intro 15267
gen 15268
gen 15269
mp 176 15183 15270
intro 15271
spec 130 1 1476
+ 113 5
= 15274 18
= 5082 113
= 5081 112
imp 15276 15277
= 7426 8
= 7425 5
imp 15279 15280
all 15281
spec 40 113 1476
spec 15282 17 15283
spec 15278 5 15284
+ 5081 17
= 15286 1
+ 1 15199
+ 133 5
= 1 15289
= 15289 1
+ 5001 5
= 15292 1
+ 5 5033
spec 32 112 10231
+ 17 5081
= 15296 25
refl 10213
law 15298
subst 15297 113 5033 14963 15299
+ 5001 1
+ 17 128
= 15301 15302
spec 9881 112 9882
spec 15303 1 15304
subst 15293 10213 15294 15300 15305
subst 15293 15294 15288 15295 15306
= 15289 13
spec 3211 5 3212
refl 159
law 15310
subst 15308 135 15199 15309 15311
subst 15291 15210 15288 15307 15312
subst 15290 159 15288 15313 15311
+ 5033 5
+ 5 127
+ 15316 17
= 15317 1
+ 1 135
+ 5 133
= 15320 8
refl 15319
law 15322
subst 15321 135 15199 15309 15323
+ 15316 1
= 15325 5064
spec 22 112 9924
spec 15326 5 15327
subst 15318 15319 15288 15324 15328
= 15286 42
refl 15274
law 15331
subst 15330 113 5033 14963 15332
subst 15287 15315 15288 15329 15333
subst 15287 15288 159 15314 15334
subst 15287 159 18 1476 15335
mp 15275 15285 15336
mp 114 15273 15337
intro 15338
mp 132 1476 15339
intro 15340
gen 15341
mp 162 1476 15342
intro 15343
dne 15344
intro 15345
gen 15346
gen 15347
gen 15348
mp 167 15272 15349
intro 15350
= 3116 146
imp 15352 89
all 15353
imp 15354 89
= 3128 1156
imp 15356 89
all 15357
imp 15358 89
+ 1450 3034
+ 1156 15360
= 15361 146
spec 15357 15360 1476
+ 3026 64
+ 2973 15364
= 15365 1076
= 1 9768
refl 532
law 15368
subst 15367 532 127 1476 15369
subst 8722 127 532 15370 8724
* 9768 5
+ 3026 15372
+ 2973 15373
* 9768 1
= 15374 15375
= 1 5081
refl 113
law 15378
subst 15377 113 17 1476 15379
subst 5465 17 113 15380 5473
= 15374 1
+ 1450 854
+ 2657 15383
+ 64 15384
* 532 113
* 9768 5081
= 1 15387
= 15387 1
+ 5 252
* 15390 5033
+ 17 569
* 15392 15316
= 15393 1
+ 64 1450
+ 2657 854
+ 15395 15396
+ 10604 3026
+ 971 6331
+ 15398 15399
= 15400 1
+ 1450 15396
+ 64 15402
+ 3026 15399
+ 10604 15404
= 15405 10622
+ 3026 9851
+ 971 3027
= 15407 15408
spec 12909 2657 12910
spec 15409 854 15410
refl 15403
law 15412
subst 15406 15402 15384 15411 15413
+ 15398 1
+ 10604 3027
= 15415 15416
spec 10732 1450 10733
spec 15417 15396 15418
subst 15401 15403 15385 15414 15419
* 5 5033
* 252 5033
+ 15421 15422
* 17 15316
* 569 15316
+ 15424 15425
= 15426 1
+ 15395 15422
+ 15398 15425
= 15429 15415
= 15425 1
+ 2656 1156
+ 2582 2973
= 15433 1
+ 2657 1156
+ 971 2973
= 15436 9851
spec 10442 112 10443
refl 15435
law 15439
subst 15437 1156 854 15438 15440
+ 1 2973
= 15433 15442
refl 15432
law 15444
subst 15443 2656 2657 10444 15445
subst 15434 15435 15396 15441 15446
* 569 8
+ 2582 10441
= 15448 15449
* 576 8
+ 2590 13027
= 15451 15452
all 15453
spec 74 252 1476
spec 15454 1 15455
spec 15450 112 15456
subst 15431 15432 15396 15447 15457
refl 15428
law 15459
subst 15430 15422 15396 15458 15460
+ 1 15425
= 15426 15462
= 15424 1
+ 59 1450
+ 69 3026
= 15466 3028
refl 15465
law 15468
subst 15467 59 64 11968 15469
spec 9992 1 9993
spec 72 112 15471
subst 15464 15465 15395 15470 15472
refl 15423
law 15474
subst 15463 15421 15395 15473 15475
subst 15427 15428 15397 15461 15476
* 15392 1
+ 70 10441
= 15478 15479
* 135 1
+ 311 59
= 15481 15482
all 15483
spec 80 5 1476
spec 15484 252 15485
spec 15480 5033 15486
subst 15394 15423 15397 15477 15487
subst 15394 15397 15385 15420 15488
* 15390 113
* 15392 5081
= 15491 15478
refl 15490
law 15493
subst 15492 113 5033 14963 15494
* 1 5081
= 15387 15496
spec 10084 5 10085
refl 15386
law 15499
subst 15497 532 15390 15498 15500
subst 15389 15490 15391 15495 15501
subst 15389 15391 15385 15489 15502
subst 15388 15386 15385 15503 15500
+ 2657 1450
+ 64 15505
+ 854 15506
+ 971 3026
+ 10604 15508
+ 6331 15509
= 15510 1
+ 854 15505
+ 64 15512
+ 6331 15508
+ 10604 15514
= 15515 10622
= 15514 1
+ 854 1450
+ 2657 15518
+ 6331 3026
+ 971 15520
= 15521 9851
+ 6331 1
+ 1 6331
= 15523 15524
spec 15 854 1476
spec 15525 1450 15526
refl 15519
law 15528
subst 15522 15518 15383 15527 15529
+ 6331 9851
+ 971 15523
= 15531 15532
+ 6358 8
+ 6358 1
+ 5 15535
= 15534 15536
all 15537
spec 34 854 1476
spec 15538 2657 15539
spec 15533 1450 15540
subst 15517 15519 15384 15530 15541
refl 15513
law 15543
subst 15516 15512 15384 15542 15544
+ 6331 10622
+ 10604 15523
= 15546 15547
spec 15538 64 15539
spec 15548 15505 15549
subst 15511 15513 15385 15545 15550
* 532 1
+ 1450 15552
+ 854 15553
+ 6331 15373
= 15555 15523
= 15373 1
+ 64 2657
+ 1450 15558
+ 10604 971
+ 3026 15560
= 15561 1
+ 1450 2657
+ 64 15563
+ 3026 971
+ 10604 15565
= 15566 10622
spec 3029 2657 3030
refl 15564
law 15569
subst 15567 15563 15505 15568 15570
+ 3026 10622
= 15572 15416
spec 12909 64 12910
spec 15573 2657 15574
subst 15562 15564 15506 15571 15575
= 15373 3027
= 15372 1
* 15390 1
* 15392 5
= 15580 1
+ 59 2656
+ 69 2582
= 15583 1
+ 64 2656
+ 10604 2582
= 15586 10622
refl 15585
law 15588
subst 15587 2656 2657 10444 15589
= 15583 10448
refl 15582
law 15592
subst 15591 59 64 11968 15593
subst 15584 15585 15558 15590 15594
spec 15480 1 15486
subst 15581 15582 15558 15595 15596
= 15372 64
refl 15552
law 15599
subst 15598 532 15390 15498 15600
subst 15578 15579 15558 15597 15601
refl 15553
law 15603
subst 15577 15552 15558 15602 15604
subst 15557 15559 15506 15576 15605
refl 15554
law 15607
subst 15556 15553 15506 15606 15608
+ 1 15373
= 15374 15610
+ 1156 15553
refl 15612
law 15613
subst 15611 1156 854 15438 15614
subst 15382 15554 15507 15609 15615
subst 15382 15507 15385 15551 15616
subst 15382 15385 15386 15504 15617
subst 15376 113 17 15381 15618
subst 15366 532 127 15371 15619
mp 15362 15363 15620
intro 15621
mp 15359 1476 15622
intro 15623
gen 15624
mp 116 1476 15625
intro 15626
dne 15627
mp 15355 1476 15628
intro 15629
gen 15630
mp 131 1476 15631
intro 15632
dne 15633
intro 15634
intro 15635
gen 15636
gen 15637
gen 15638
gen 15639
mp 158 15351 15640
intro 15641
+ 4998 1
= 15643 133
imp 15644 89
all 15645
imp 15646 89
+ 1159 1
= 15648 4998
imp 15649 89
all 15650
imp 15651 89
+ 4998 8
= 15653 133
spec 15650 8 1476
+ 1159 18
= 15656 5033
+ 9768 1
= 15656 15658
= 15656 1
+ 5 5056
+ 1 15661
+ 532 113
+ 9768 5081
= 1 15664
= 15664 1
+ 15390 5033
+ 15392 15316
= 15668 1
+ 1 5056
+ 5 15670
spec 32 5056 10231
+ 252 5033
+ 5 15673
+ 569 15316
+ 17 15675
= 15676 25
= 15675 1
+ 1 4998
+ 5 1159
= 15680 8
spec 10084 112 10085
refl 15679
law 15683
subst 15681 4998 5056 15682 15684
+ 576 8
+ 5 1847
= 15686 15687
all 15688
spec 34 252 1476
spec 15689 1 15690
spec 5025 112 15691
subst 15678 15679 15670 15685 15692
refl 15674
law 15694
subst 15677 15673 15670 15693 15695
+ 15392 1
+ 17 1740
= 15697 15698
spec 9881 252 9882
spec 15699 5033 15700
subst 15669 15674 15671 15696 15701
subst 15669 15671 15662 15672 15702
+ 15390 113
+ 15392 5081
= 15705 15697
refl 15704
law 15707
subst 15706 113 5033 14963 15708
+ 1 5081
= 15664 15710
refl 15663
law 15712
subst 15711 532 15390 15498 15713
subst 15666 15704 15667 15709 15714
subst 15666 15667 15662 15703 15715
subst 15665 15663 15662 15716 15713
+ 5056 13
+ 127 569
+ 15719 9933
= 15720 1
+ 1 15390
+ 112 15722
+ 5 15392
+ 127 15724
= 15725 1
+ 112 15390
+ 1 15727
+ 127 15392
+ 5 15729
= 15730 8
+ 127 25
= 15732 15302
spec 10371 5 10372
spec 15733 252 15734
refl 15728
law 15736
subst 15731 15727 15661 15735 15737
spec 5065 15390 10379
subst 15726 15728 15662 15738 15739
+ 252 13
+ 112 15741
+ 569 9933
+ 127 15743
= 15744 128
= 15743 1
+ 1 532
+ 5 9768
= 15748 8
refl 15747
law 15750
subst 15749 532 15390 15498 15751
spec 5025 5 15691
subst 15746 15747 15722 15752 15753
refl 15742
law 15755
subst 15745 15741 15722 15754 15756
+ 15719 1
+ 127 1740
= 15758 15759
+ 532 1
= 15761 10368
all 15762
spec 23 112 1476
spec 15763 252 15764
spec 15760 13 15765
subst 15721 15742 15723 15757 15766
subst 15721 15723 15662 15740 15767
+ 5056 8
+ 15719 18
= 15770 15758
refl 15769
law 15772
subst 15771 8 13 10173 15773
+ 1 18
= 15656 15775
refl 15653
law 15777
subst 15776 4998 5056 15682 15778
subst 15660 15769 15718 15774 15779
subst 15660 15718 15662 15768 15780
subst 15660 15662 15663 15717 15781
subst 15659 113 17 15381 15782
subst 15657 532 127 15371 15783
mp 15654 15655 15784
intro 15785
mp 15652 1476 15786
intro 15787
gen 15788
mp 116 1476 15789
intro 15790
dne 15791
mp 15647 1476 15792
intro 15793
gen 15794
mp 131 1476 15795
intro 15796
dne 15797
intro 15798
intro 15799
gen 15800
gen 15801
gen 15802
gen 15803
mp 145 15642 15804
intro 15805
= 5063 17
spec 14550 8 1476
+ 252 18
= 15809 1
= 15809 13
= 1 7425
subst 15812 5081 112 1476 7551
refl 112
law 15814
subst 11718 112 5081 15813 15815
+ 1 15316
+ 7425 5
= 1 15818
= 15818 1
+ 7714 5
= 15821 1
+ 5 3210
spec 32 127 10231
+ 17 532
= 15825 25
spec 5014 1 5015
refl 5064
law 15828
subst 15826 128 3210 15827 15829
+ 7714 1
+ 17 1273
= 15831 15832
spec 9881 127 9882
spec 15833 1 15834
subst 15822 5064 15823 15830 15835
subst 15822 15823 15817 15824 15836
= 15818 13
spec 5014 5 5015
refl 5082
law 15840
subst 15838 5081 15316 15839 15841
subst 15820 15325 15817 15837 15842
subst 15819 5082 15817 15843 15841
+ 127 13
+ 252 9933
= 15846 1
+ 5 7425
= 15848 8
refl 15710
law 15850
subst 15849 5081 15316 15839 15851
spec 5026 1 5027
spec 10370 5 15853
subst 15847 15710 15817 15852 15854
= 15809 1273
refl 5063
law 15857
subst 15856 8 13 10173 15858
subst 15810 15845 15817 15855 15859
subst 15810 15817 5082 15844 15860
subst 15811 5081 112 15816 15861
subst 15810 113 17 15381 15862
mp 15807 15808 15863
intro 15864
mp 14552 1476 15865
intro 15866
gen 15867
mp 116 1476 15868
intro 15869
dne 15870
mp 3742 1476 15871
intro 15872
gen 15873
mp 116 1476 15874
intro 15875
dne 15876
intro 15877
intro 15878
gen 15879
gen 15880
gen 15881
mp 126 15806 15882
intro 15883
= 2510 1
spec 106 0 1476
= 2512 1
subst 15887 5 1 1476 2516
mp 15885 15886 15888
intro 15889
intro 15890
gen 15891
gen 15892
mp 111 15884 15893
intro 15894
= 3032 193
spec 100 51 1476
= 1 6
subst 15898 193 289 12507 15115
subst 12492 289 193 15899 12490
mp 15896 15897 15900
intro 15901
gen 15902
mp 103 15895 15903
intro 15904
spec 95 1 1476
spec 3 1 1476
mp 3 15906 15907
intro 15908
gen 15909
mp 98 15905 15910
intro 15911
= 12493 1
spec 90 0 1476
mp 15913 15914 12497
intro 15915
gen 15916
mp 93 15912 15917
intro 15918
* 69 193
* 5 193
* 17 15921
= 15920 15922
imp 84 15923
all 15924
* 59 0
* 1 0
* 5 15927
= 15926 15928
ind 84
* 69 0
= 15931 1
* 5 0
= 6191 70
= 1 15933
mul0 1
law 15936
refl 15927
law 15938
subst 15935 15927 0 15937 15939
refl 15933
law 15941
subst 15934 0 15927 15940 15942
= 1 6191
mul0 5
law 15945
subst 15944 15933 0 15946 15942
subst 1569 15933 15928 15943 15947
mul0 59
law 15949
subst 15932 0 15928 15948 15950
mp 15929 15930 15951
* 406 6
= 15953 1
+ 82 69
* 406 5
+ 15956 406
= 15957 1
+ 83 69
+ 13134 406
= 15960 1
+ 59 5
* 17 15962
+ 69 17
* 112 15964
= 15965 311
* 17 6
= 1 15967
mulS 5 1
law 15969
refl 15921
law 15971
subst 15968 15921 15962 15970 15972
refl 15963
law 15974
subst 15966 15962 15921 15973 15975
= 1 15965
+ 69 1
* 112 15978
+ 13134 311
= 15979 15980
spec 10798 59 10799
spec 15981 5 15982
subst 15977 15963 15959 15983 15975
subst 15961 15963 15922 15976 15984
= 15957 12270
refl 15955
law 15987
subst 15986 82 83 1476 15988
subst 15958 15959 15922 15985 15989
mulS 69 1
law 15991
subst 15954 15955 15922 15990 15992
intro 15993
gen 15994
mp 15925 15952 15995
gen 15996
gen 15997
mp 87 15919 15998
intro 15999
+ 112 17
* 16001 5
= 16002 1
* 1 18
* 5 16001
= 16005 1
+ 3206 64
+ 1450 10604
= 16008 1
+ 70 64
+ 148 10604
= 16011 6140
spec 66 1 1476
spec 65 5 16013
refl 16010
law 16015
subst 16012 64 59 16014 16016
+ 1 10604
= 16008 16018
spec 65 17 16013
refl 16007
law 16021
subst 16019 3206 70 16020 16022
subst 16009 16010 77 16017 16023
* 5 113
+ 1450 59
= 16025 16026
spec 73 17 10028
spec 16027 5 16028
subst 16006 16007 77 16024 16029
* 16001 1
* 1 16001
= 16031 16032
spec 66 18 1476
spec 16033 1 16034
subst 16003 16004 77 16030 16035
gen 16036
gen 16037
gen 16038
mp 81 16000 16039
intro 16040
* 17 15137
* 17 193
+ 69 16043
= 16042 16044
imp 72 16045
all 16046
* 5 12493
+ 59 15933
= 16048 16049
ind 72
* 17 2510
= 16052 1
= 69 1
+ 59 0
+ 69 0
= 16056 15978
refl 16055
law 16058
subst 16057 0 15933 15947 16059
= 1 16056
add0 59
law 16062
subst 16061 16055 59 16063 16059
subst 16054 16055 16049 16060 16064
= 16052 70
refl 16048
law 16067
subst 16066 12493 1 12497 16068
subst 16053 59 16049 16065 16069
mp 16050 16051 16070
* 112 15151
= 16072 1
* 17 9
s 18
* 112 16075
= 16076 1
+ 68 17
* 112 18
+ 16079 112
= 16080 1
+ 71 17
+ 406 148
+ 16083 112
= 16084 1
+ 70 17
+ 69 16086
+ 148 112
+ 406 16088
+ 406 1
= 16089 16090
* 112 6
= 1 16092
mulS 17 1
law 16094
refl 16043
law 16096
subst 16093 16043 16086 16095 16097
refl 16087
law 16099
subst 16091 16086 16043 16098 16100
+ 16083 1
+ 406 6140
= 16102 16103
+ 4669 5
+ 16105 1
+ 4669 8
= 16106 16107
all 16108
spec 23 69 1476
spec 16109 70 16110
spec 16104 17 16111
subst 16085 16087 16044 16101 16112
= 16080 5033
refl 16078
law 16115
subst 16114 68 71 1476 16116
subst 16081 16082 16044 16113 16117
mulS 17 8
law 16119
subst 16077 16078 16044 16118 16120
= 16072 311
addS 5 1
law 16123
refl 16042
law 16125
subst 16122 15137 9 16124 16126
subst 16073 16074 16044 16121 16127
intro 16128
gen 16129
mp 16047 16071 16130
gen 16131
gen 16132
mp 75 16041 16133
intro 16134
= 15921 13994
imp 65 16136
all 16137
= 15927 48
ind 65
= 15933 1
* 0 5
= 1 16142
spec 49 1 1476
refl 48
law 16145
subst 16143 48 0 16144 16146
subst 16141 0 48 16147 15937
mp 16139 16140 16148
= 15967 1
= 15964 1
+ 64 5
* 6 17
= 1 16153
spec 62 1 1476
spec 61 5 16155
refl 13994
law 16157
subst 16154 13994 16152 16156 16158
= 15964 42
refl 15962
law 16161
subst 16160 59 64 1476 16162
subst 16151 16152 13994 16159 16163
subst 16150 15962 13994 16164 15970
intro 16165
gen 16166
mp 16138 16149 16167
gen 16168
mp 67 16135 16169
intro 16170
* 6 193
+ 15921 193
= 16172 16173
imp 61 16174
all 16175
+ 15927 0
= 14118 16177
ind 61
= 14122 1
+ 15933 0
= 1 16181
add0 15927
law 16183
refl 16177
law 16185
subst 16182 16177 15927 16184 16186
subst 1569 15927 16177 16187 15940
subst 16180 0 16177 16188 14126
mp 16178 16179 16189
* 168 6
= 16191 1
+ 12715 168
= 16193 1
+ 60 6
+ 69 5
+ 16196 168
= 16197 1
+ 60 5
s 16199
+ 16196 17
s 16201
= 16202 1
+ 15962 1
s 16204
+ 15964 5
s 16206
= 16207 1
+ 15962 193
+ 15964 6
= 16210 15139
refl 16209
law 16212
subst 16211 15962 15921 15973 16213
= 1 16210
addS 15962 1
law 16216
subst 16215 16209 16205 16217 16213
subst 16208 16209 16173 16214 16218
= 16202 193
+ 16196 1
+ 15978 5
= 16221 16222
+ 502 1
+ 16090 5
= 16224 16225
all 16226
spec 29 59 1476
spec 16227 1 16228
spec 16223 5 16229
refl 16200
law 16231
subst 16220 16199 16204 16230 16232
subst 16203 16205 16173 16219 16233
addS 60 5
law 16235
subst 16198 16200 16173 16234 16236
= 16193 15143
subst 16238 58 60 1476 14246
subst 16194 16195 16173 16237 16239
mulS 6 1
law 16241
subst 16192 14244 16173 16240 16242
intro 16243
gen 16244
mp 16176 16190 16245
gen 16246
mp 63 16171 16247
intro 16248
* 51 193
= 16250 193
imp 56 16251
all 16252
* 51 0
= 16254 0
ind 56
mul0 51
law 16257
mp 16255 16256 16258
* 51 6
= 16260 1
+ 55 51
+ 218 51
= 16263 1
+ 55 0
s 16265
+ 218 0
s 16267
= 16268 1
s 55
= 219 193
refl 16270
law 16272
subst 16271 55 1 1476 16273
= 16268 193
add0 55
law 16276
refl 16266
law 16278
subst 16275 16265 55 16277 16279
subst 16269 16270 193 16274 16280
addS 55 0
law 16282
subst 16264 16266 193 16281 16283
mulS 51 1
law 16285
subst 16261 16262 193 16284 16286
intro 16287
gen 16288
mp 16253 16259 16289
mp 57 16249 16290
intro 16291
= 9975 1
+ 15927 1
+ 15933 5
= 16295 1
= 16295 13
refl 16294
law 16298
subst 16297 15927 0 15937 16299
subst 16296 2 1 15907 16300
mulS 1 0
law 16302
subst 16293 16294 1 16301 16303
gen 16304
mp 54 16292 16305
intro 16306
* 0 193
= 16308 0
imp 49 16309
all 16310
* 0 0
= 16312 0
ind 49
mul0 0
law 16315
mp 16313 16314 16316
* 0 6
= 16318 1
+ 48 0
+ 16142 0
= 16321 1
add0 48
law 16323
subst 16322 48 0 1476 16324
mulS 0 1
law 16326
subst 16319 16320 0 16325 16327
intro 16328
gen 16329
mp 16311 16317 16330
mp 50 16307 16331
intro 16332
= 113 25
imp 16334 5461
= 128 8
= 127 5
imp 16336 16337
all 16338
spec 40 17 1476
spec 16339 5 16340
spec 16335 1 16341
= 135 1
= 15199 1
spec 14 5 12489
subst 16344 13 8 16345 1476
subst 16343 42 8 16346 15235
mp 36 16342 16347
intro 16348
gen 16349
gen 16350
gen 16351
mp 47 16333 16352
intro 16353
+ 17 193
= 16355 15137
imp 16356 37
imp 38 16357
all 16358
= 2510 12493
imp 16360 104
ind 38
subst 15887 12493 1 12497 1476
subst 5360 2510 1 16363 15156
intro 16364
mp 16361 16362 16365
= 15194 9
inj 25 8
law 16368
+ 112 6
= 16370 1
subst 16371 15137 9 16124 1476
= 1 16370
addS 17 1
law 16374
refl 16355
law 16376
subst 16373 16355 15194 16375 16377
subst 15197 16355 9 16372 16378
mp 16367 16369 16379
mp 36 1476 16380
intro 16381
intro 16382
gen 16383
mp 16359 16366 16384
gen 16385
gen 16386
mp 41 16354 16387
intro 16388
+ 112 18
= 16390 1
+ 16001 5
= 16392 1
+ 9933 1
+ 17 112
+ 16395 1
= 16396 10649
spec 9881 17 9882
spec 16397 1 16398
= 16392 13
spec 5034 5 5035
refl 19
law 16402
subst 16400 18 9933 16401 16403
subst 16393 16394 31 16399 16404
= 1 16392
+ 16001 1
= 16407 10648
spec 5084 5 5085
spec 16408 1 16409
subst 16406 19 20 16410 16403
subst 16391 19 31 16405 16411
gen 16412
gen 16413
gen 16414
mp 35 16389 16415
intro 16416
+ 17 13
+ 135 17
= 1 16419
spec 5084 1 5085
spec 9880 5 16421
refl 26
law 16423
subst 16420 26 16418 16422 16424
= 16390 113
refl 20
law 16427
subst 16426 8 13 10173 16428
subst 16391 16418 26 16425 16429
subst 16393 20 26 16430 16410
gen 16431
gen 16432
gen 16433
mp 30 16417 16434
intro 16435
+ 18 193
+ 17 15137
= 16437 16438
imp 21 16439
all 16440
+ 8 0
+ 5 12493
= 16442 16443
ind 21
+ 18 0
= 16446 1
= 18 25
= 1 2510
refl 12493
law 16450
subst 16449 12493 1 12497 16451
refl 8
law 16453
subst 16448 1 12493 16452 16454
add0 8
law 16456
subst 16447 8 16443 16455 16457
mp 16444 16445 16458
+ 16001 6
= 16460 1
s 19
s 16392
= 16463 1
s 20
s 16390
= 16466 1
+ 17 9
+ 112 16075
= 16469 113
= 1 15151
subst 16471 15137 9 16124 15167
refl 16468
law 16473
subst 16470 9 15137 16472 16474
= 1 16469
addS 17 8
law 16477
subst 16476 16468 16465 16478 16474
subst 16467 16468 16438 16475 16479
= 16463 193
refl 16462
law 16482
subst 16481 19 20 1476 16483
subst 16464 16465 16438 16480 16484
addS 18 1
law 16486
subst 16461 16462 16438 16485 16487
intro 16488
gen 16489
mp 16441 16459 16490
gen 16491
gen 16492
mp 24 16436 16493
intro 16494
= 15137 12456
imp 14 16496
all 16497
= 12493 2
ind 14
+ 0 5
= 1 16501
refl 2
law 16503
subst 16502 2 1 15907 16504
subst 15885 1 2 16505 12497
mp 16499 16500 16506
= 16075 1
s 13
= 1 12459
spec 11 1 1476
spec 10 5 16511
subst 16510 12456 16509 16512 12509
= 16075 193
refl 9
law 16515
subst 16514 8 13 1476 16516
subst 16508 16509 12456 16513 16517
subst 15152 9 12456 16518 16124
intro 16519
gen 16520
mp 16498 16507 16521
gen 16522
mp 16 16495 16523
intro 16524
+ 6 193
s 15137
= 16526 16527
imp 10 16528
all 16529
+ 193 0
= 16531 12494
ind 10
+ 6 0
= 16534 1
subst 15093 1 12493 16452 15115
add0 193
law 16537
subst 16535 193 12494 16536 16538
mp 16532 16533 16539
+ 168 6
= 16541 1
s 7
s 12462
= 16544 1
s 9
s 16075
= 16547 193
refl 16546
law 16549
subst 16548 9 15137 16472 16550
= 16544 193
refl 16543
law 16553
subst 16552 7 9 1476 16554
subst 16545 16546 16527 16551 16555
addS 6 1
law 16557
subst 16542 16543 16527 16556 16558
intro 16559
gen 16560
mp 16530 16540 16561
gen 16562
mp 12 16525 16563
intro 16564
+ 0 193
= 16566 193
imp 3 16567
all 16568
+ 0 0
= 16570 0
ind 3
add0 0
law 16573
mp 16571 16572 16574
+ 0 6
= 16576 1
s 2
s 16501
= 16579 193
refl 16578
law 16581
subst 16580 2 1 1476 16582
addS 0 1
law 16584
subst 16577 16578 193 16583 16585
intro 16586
gen 16587
mp 16569 16575 16588
mp 4 16565 16589"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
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
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 10 result9
    (link Peanis.Theory.pa target part9.rest 4 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n3 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n1)) ∧ (∃ n4 : Nat, (((Nat.succ n1) + n4) = (n3 * n0)))))))))) → (∃ n3 : Nat, ((n2 + n3) = n1)))))) :=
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
