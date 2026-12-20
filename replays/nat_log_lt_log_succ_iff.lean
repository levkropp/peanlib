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
= 3 0
imp 11 7
v n4
+ 13 3
= 14 1
imp 15 7
all 16
imp 17 7
v n1
= 19 0
imp 18 20
= 5 0
imp 22 20
= 4 13
imp 24 7
all 25
imp 26 7
+ 1 3
v n3
= 28 29
imp 30 7
all 31
imp 32 7
* 1 19
s 34
= 4 35
imp 36 7
all 37
imp 38 7
* 3 35
+ 40 1
= 5 41
imp 42 7
all 43
imp 44 7
imp 45 7
imp 39 46
imp 47 7
s 5
+ 49 3
v n7
= 50 51
imp 52 7
all 53
imp 54 7
s 19
+ 56 3
* 49 29
s 58
= 57 59
imp 60 7
all 61
imp 62 7
* 3 59
+ 64 19
= 13 65
imp 66 7
all 67
imp 68 7
imp 69 7
imp 63 70
imp 71 7
v n9
* 19 73
s 74
+ 75 3
s 49
* 77 29
s 78
= 76 79
imp 80 7
all 81
imp 82 7
* 3 79
+ 84 74
= 13 85
imp 86 7
all 87
imp 88 7
imp 89 7
imp 83 90
imp 91 7
imp 72 92
imp 55 93
all 94
all 95
s 29
+ 97 3
v n5
s 99
* 100 19
s 101
= 98 102
imp 103 7
all 104
imp 105 7
* 3 102
+ 107 29
= 5 108
imp 109 7
all 110
imp 111 7
imp 112 7
imp 106 113
imp 114 7
imp 115 7
imp 96 116
imp 117 7
imp 118 7
imp 48 119
imp 120 7
imp 121 7
all 122
imp 123 7
imp 124 7
all 125
imp 126 7
+ 19 3
= 128 13
imp 129 7
all 130
imp 131 7
s 13
+ 133 3
* 19 99
= 134 135
imp 136 7
all 137
imp 138 7
imp 139 7
imp 132 140
imp 141 7
imp 142 7
imp 127 143
imp 144 7
imp 145 7
all 146
imp 147 7
imp 33 148
imp 27 149
imp 150 7
imp 23 151
imp 152 7
imp 153 7
imp 21 154
imp 155 7
imp 18 11
+ 5 1
= 158 0
imp 159 11
+ 29 1
= 28 161
imp 162 7
all 163
imp 164 7
v n6
= 50 166
imp 167 7
all 168
imp 169 7
imp 170 93
all 171
all 172
* 133 19
s 174
= 98 175
imp 176 7
all 177
imp 178 7
* 3 175
+ 180 29
= 5 181
imp 182 7
all 183
imp 184 7
imp 185 7
imp 179 186
imp 187 7
imp 188 7
imp 173 189
imp 190 7
imp 191 7
imp 48 192
imp 193 7
imp 194 7
all 195
imp 196 7
imp 197 7
all 198
imp 199 7
+ 13 1
= 128 201
imp 202 7
all 203
imp 204 7
s 201
+ 206 3
= 207 135
imp 208 7
all 209
imp 210 7
imp 211 7
imp 205 212
imp 213 7
imp 214 7
imp 200 215
imp 216 7
imp 217 7
all 218
imp 219 7
imp 165 220
imp 27 221
imp 222 7
imp 160 223
imp 224 7
imp 225 7
imp 157 226
imp 227 7
= 50 19
imp 229 7
all 230
imp 231 7
imp 228 232
imp 156 233
all 234
all 235
imp 159 20
imp 127 215
imp 238 7
imp 239 7
all 240
imp 241 7
imp 165 242
imp 27 243
imp 244 7
imp 237 245
imp 246 7
imp 247 7
imp 21 248
imp 249 7
v n8
* 19 251
s 252
+ 253 3
= 254 79
imp 255 7
all 256
imp 257 7
+ 84 252
= 13 259
imp 260 7
all 261
imp 262 7
imp 263 7
imp 258 264
imp 265 7
imp 72 266
imp 170 267
all 268
all 269
imp 270 189
imp 271 7
imp 272 7
imp 48 273
imp 274 7
imp 275 7
all 276
imp 277 7
imp 278 7
all 279
imp 280 7
= 3 158
imp 281 282
imp 250 283
all 284
all 285
imp 236 286
imp 286 236
imp 288 7
imp 287 289
imp 290 7
imp 12 291
imp 10 292
all 293
all 294"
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
= 330 17
imp 1601 89
all 1602
imp 1603 89
= 563 5
imp 1605 89
all 1606
imp 1607 89
imp 1394 1608
imp 1604 1609
imp 1578 1610
imp 945 1611
imp 1500 1612
all 1613
all 1614
all 1615
all 1616
all 1617
imp 562 956
imp 1394 1619
imp 1578 1620
imp 1500 1621
all 1622
all 1623
all 1624
all 1625
all 1626
imp 1500 1611
all 1628
all 1629
all 1630
all 1631
all 1632
imp 1608 1604
imp 1394 1634
imp 1578 1635
imp 945 1636
all 1637
all 1638
all 1639
all 1640
all 1641
+ 17 51
= 1643 0
imp 1644 393
+ 112 51
= 304 1646
imp 1647 89
all 1648
imp 1649 89
+ 127 51
= 8 1651
imp 1652 89
all 1653
imp 1654 89
s 1651
+ 1656 1
= 1657 253
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1655 1662
imp 1663 89
imp 1664 89
imp 558 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1650 1670
imp 495 1671
imp 1672 89
imp 1645 1673
imp 1674 89
imp 1675 89
imp 504 1676
imp 1677 89
= 1 1643
imp 447 1679
imp 1678 1680
all 1681
all 1682
imp 503 191
imp 1644 191
imp 1394 1665
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1650 1690
imp 495 1691
imp 1692 89
imp 1685 1693
imp 1694 89
imp 1695 89
imp 1684 1696
imp 1697 89
imp 1698 186
imp 584 1699
all 1700
all 1701
imp 1683 1702
imp 1702 1683
hyp
imp 1505 191
imp 1507 191
imp 399 1525
all 1708
all 1709
imp 1710 436
imp 1711 89
imp 1712 89
imp 232 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 1565
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 945 1726
imp 1500 1727
imp 1728 89
imp 1707 1729
imp 1730 89
imp 1731 89
imp 1706 1732
imp 1733 89
imp 1734 89
all 1735
+ 395 1
= 1737 51
imp 1738 89
all 1739
imp 1740 89
imp 1741 191
= 217 395
imp 1743 89
all 1744
imp 1745 89
v n11
* 5 1747
s 1748
+ 1749 1
= 1750 258
imp 1751 89
all 1752
imp 1753 89
+ 263 1748
= 127 1755
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
imp 1754 1760
imp 1761 89
imp 251 1762
imp 399 1763
all 1764
all 1765
imp 1766 436
imp 1767 89
imp 1768 89
imp 232 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
= 330 310
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 451 1782
imp 1783 89
imp 1784 89
imp 1777 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 387 1790
imp 1746 1791
imp 1792 89
imp 394 1793
imp 1794 89
imp 1795 89
imp 1742 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
spec 1336 112 1705
spec 1801 17 1802
= 5 1646
+ 1651 1
= 1805 17
imp 1806 89
all 1807
imp 1808 89
= 25 1651
imp 1810 89
all 1811
imp 1812 89
= 17 1
imp 451 1814
imp 121 1815
spec 214 5 1705
spec 1816 1646 1817
imp 530 1363
imp 1819 89
imp 1820 89
imp 232 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
= 113 112
imp 1830 89
all 1831
imp 1832 89
= 1646 0
imp 1834 505
= 304 1651
imp 1836 89
all 1837
imp 1838 89
+ 252 51
= 8 1840
imp 1841 89
all 1842
imp 1843 89
s 1840
+ 1845 1
= 1846 691
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
imp 1844 1851
imp 1852 89
imp 1853 89
imp 1552 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1839 1859
imp 1500 1860
imp 1861 89
imp 1835 1862
imp 1863 89
imp 1864 89
imp 1506 1865
imp 1866 89
= 304 1840
imp 1868 89
all 1869
imp 1870 89
imp 1741 1507
= 1651 0
imp 1873 1507
= 169 511
imp 1875 89
all 1876
imp 1877 89
imp 1878 1763
all 1879
all 1880
s 309
* 1882 5
s 1883
= 330 1884
imp 1885 89
all 1886
imp 1887 89
* 1 1884
+ 1889 112
= 17 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 1888 1895
imp 1896 89
imp 1897 89
imp 1881 1898
imp 1899 89
imp 1900 89
imp 232 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
+ 395 51
= 8 1910
imp 1911 89
all 1912
imp 1913 89
s 1910
+ 1915 1
= 1916 310
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
imp 1914 1921
imp 1922 89
imp 1923 89
imp 1909 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1871 1929
imp 1746 1930
imp 1931 89
imp 1874 1932
imp 1933 89
imp 1934 89
imp 1872 1935
imp 1936 89
= 128 127
imp 1938 89
all 1939
imp 1940 89
imp 1552 1844
imp 1941 1942
imp 1937 1943
imp 1871 1944
= 304 1910
imp 1946 89
all 1947
imp 1948 89
+ 309 1
= 1950 51
imp 1951 89
all 1952
imp 1953 89
= 127 0
imp 1954 1955
= 1840 0
imp 1957 1955
= 217 309
imp 1959 89
all 1960
imp 1961 89
= 169 1509
imp 1963 89
all 1964
imp 1965 89
v n12
* 5 1967
s 1968
+ 1969 1
= 1970 258
imp 1971 89
all 1972
imp 1973 89
+ 263 1968
= 127 1975
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
imp 1974 1980
imp 1981 89
imp 251 1982
imp 1966 1983
all 1984
all 1985
s 400
* 1987 5
s 1988
= 330 1989
imp 1990 89
all 1991
imp 1992 89
* 1 1989
+ 1994 112
= 17 1995
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
imp 1993 2000
imp 2001 89
imp 2002 89
imp 1986 2003
imp 2004 89
imp 2005 89
imp 232 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
+ 309 51
= 8 2015
imp 2016 89
all 2017
imp 2018 89
s 2015
+ 2020 1
= 2021 401
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2019 2026
imp 2027 89
imp 2028 89
imp 2014 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 1949 2034
imp 1962 2035
imp 2036 89
imp 1958 2037
imp 2038 89
imp 2039 89
imp 1956 2040
imp 2041 89
= 25 252
imp 2043 89
all 2044
imp 2045 89
imp 1777 1914
imp 2046 2047
imp 2042 2048
imp 1949 2049
all 2050
= 304 2015
imp 2052 89
all 2053
imp 2054 89
+ 400 1
= 2056 51
imp 2057 89
all 2058
imp 2059 89
imp 2060 505
= 1910 0
imp 2062 505
= 217 400
imp 2064 89
all 2065
imp 2066 89
v n13
* 5 2068
s 2069
+ 2070 1
= 2071 258
imp 2072 89
all 2073
imp 2074 89
+ 263 2069
= 127 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 2075 2081
imp 2082 89
imp 251 2083
imp 1445 2084
all 2085
all 2086
imp 2087 1541
imp 2088 89
imp 2089 89
imp 232 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
+ 400 51
= 8 2099
imp 2100 89
all 2101
imp 2102 89
s 2099
+ 2104 1
= 2105 512
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 2103 2110
imp 2111 89
imp 2112 89
imp 2098 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2055 2118
imp 2067 2119
imp 2120 89
imp 2063 2121
imp 2122 89
imp 2123 89
imp 2061 2124
imp 2125 89
imp 399 1983
all 2127
all 2128
imp 2129 436
imp 2130 89
imp 2131 89
imp 232 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 2019
imp 956 2141
imp 2126 2142
imp 2055 2143
all 2144
all 2145
+ 511 1
= 2147 51
imp 2148 89
all 2149
imp 2150 89
imp 2151 505
= 217 511
imp 2153 89
all 2154
imp 2155 89
v n14
* 5 2157
s 2158
+ 2159 1
= 2160 258
imp 2161 89
all 2162
imp 2163 89
+ 263 2158
= 127 2165
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
imp 2164 2170
imp 2171 89
imp 251 2172
imp 1445 2173
all 2174
all 2175
imp 2176 1541
imp 2177 89
imp 2178 89
imp 232 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
= 1557 1510
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 1556 2192
imp 2193 89
imp 2194 89
imp 2187 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 945 2200
imp 2156 2201
imp 2202 89
imp 1508 2203
imp 2204 89
imp 2205 89
imp 2152 2206
imp 2207 89
imp 399 2084
all 2209
all 2210
imp 2211 436
imp 2212 89
imp 2213 89
imp 232 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 562
imp 956 2223
imp 2208 2224
imp 945 2225
all 2226
all 2227
all 2228
spec 1599 127 1705
spec 2229 1646 2230
spec 2146 17 2231
spec 2051 17 2232
spec 1945 5 2233
= 420 1
+ 51 112
= 1 1651
+ 1 127
= 128 2238
spec 15 112 1705
spec 2239 51 2240
refl 1646
law 2242
subst 2237 1646 2236 2241 2243
= 1651 1
+ 112 0
s 2246
+ 127 0
s 2248
= 2249 193
add0 112
law 2251
refl 2247
law 2253
subst 2250 2246 112 2252 2254
addS 112 0
law 2256
subst 2245 2247 329 2255 2257
subst 2237 1646 329 2258 2243
subst 2235 1646 2236 2241 2259
subst 2235 2236 1646 2244 2260
spec 483 112 1705
subst 308 329 1646 2261 2262
mp 1839 2234 2263
mp 1867 2264 1705
spec 92 17 1705
mp 1833 2265 2266
mp 1829 2267 1705
mp 1813 1818 2268
imp 1741 393
imp 1955 393
imp 510 1763
all 2272
all 2273
imp 2274 547
imp 2275 89
imp 2276 89
imp 232 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
= 8 395
imp 2286 89
all 2287
imp 2288 89
+ 748 1
= 2290 310
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
imp 2289 2295
imp 2296 89
imp 2297 89
imp 2285 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 1487 2303
imp 1746 2304
imp 2305 89
imp 2271 2306
imp 2307 89
imp 2308 89
imp 2270 2309
imp 2310 89
= 169 127
imp 2312 89
all 2313
imp 2314 89
= 1557 5
imp 2316 89
all 2317
imp 2318 89
imp 1552 2319
imp 2315 2320
imp 2311 2321
imp 1746 2322
imp 1954 505
= 252 0
imp 2325 505
= 304 395
imp 2327 89
all 2328
imp 2329 89
imp 1445 1983
all 2331
all 2332
imp 2333 1541
imp 2334 89
imp 2335 89
imp 232 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
= 8 309
imp 2345 89
all 2346
imp 2347 89
+ 1882 1
= 2349 401
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
imp 2348 2354
imp 2355 89
imp 2356 89
imp 2344 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2330 2362
imp 1962 2363
imp 2364 89
imp 2326 2365
imp 2366 89
imp 2367 89
imp 2324 2368
imp 2369 89
= 2290 5
imp 2371 89
all 2372
imp 2373 89
imp 1777 2374
imp 1604 2375
imp 2370 2376
imp 1962 2377
all 2378
= 395 0
imp 2380 505
= 304 309
imp 2382 89
all 2383
imp 2384 89
= 8 400
imp 2386 89
all 2387
imp 2388 89
+ 1987 1
= 2390 512
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 2389 2395
imp 2396 89
imp 2397 89
imp 2098 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2385 2403
imp 2067 2404
imp 2405 89
imp 2381 2406
imp 2407 89
imp 2408 89
imp 2061 2409
imp 2410 89
= 2349 5
imp 2412 89
all 2413
imp 2414 89
imp 2140 2415
imp 1604 2416
imp 2411 2417
imp 2067 2418
all 2419
all 2420
imp 2222 1608
imp 1604 2422
imp 2208 2423
imp 2156 2424
all 2425
all 2426
all 2427
spec 1632 127 1705
spec 2428 112 2429
spec 2421 1 2430
spec 2379 17 2431
spec 2323 5 2432
mp 1500 2433 1705
mp 1734 2434 1705
imp 1873 191
imp 1777 1924
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 1871 2441
imp 1746 2442
imp 2443 89
imp 2436 2444
imp 2445 89
imp 2446 89
imp 1742 2447
imp 2448 89
imp 2449 186
imp 2311 2450
imp 1954 393
imp 2325 393
imp 510 1983
all 2454
all 2455
imp 2456 547
imp 2457 89
imp 2458 89
imp 232 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2467 2357
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2330 2472
imp 1962 2473
imp 2474 89
imp 2453 2475
imp 2476 89
imp 2477 89
imp 2452 2478
imp 2479 89
imp 1954 191
imp 1957 191
imp 2140 2029
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 1949 2487
imp 1962 2488
imp 2489 89
imp 2482 2490
imp 2491 89
imp 2492 89
imp 2481 2493
imp 2494 89
imp 2495 186
imp 2480 2496
all 2497
spec 2498 1 1705
spec 2451 17 2499
mp 1734 2500 1705
mp 1867 2501 1705
mp 1000 2435 2502
mp 1829 2503 1705
subst 451 329 1646 2261 2504
mp 1809 2269 2505
mp 1804 1705 2506
intro 2507
gen 2508
mp 1736 1803 2509
intro 2510
dne 2511
intro 2512
intro 2513
gen 2514
gen 2515
intro 2516
mp 1704 1705 2517
imp 1394 89
all 2519
imp 1721 89
all 2521
imp 2522 89
spec 1349 112 1705
spec 2523 1 2524
imp 1955 1507
imp 1909 2298
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 1487 2531
imp 1746 2532
imp 2533 89
imp 2526 2534
imp 2535 89
imp 2536 89
imp 1872 2537
imp 2538 89
imp 510 1525
all 2540
all 2541
imp 2542 547
imp 2543 89
imp 2544 89
imp 232 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2319 840
imp 2553 2554
imp 2539 2555
imp 1487 2556
imp 2325 1955
imp 2014 2357
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2330 2563
imp 1962 2564
imp 2565 89
imp 2558 2566
imp 2567 89
imp 2568 89
imp 1956 2569
imp 2570 89
= 1557 17
imp 2572 89
all 2573
imp 2574 89
imp 2374 2575
imp 1777 2576
imp 2571 2577
imp 2330 2578
all 2579
imp 2415 1604
imp 2140 2581
imp 2411 2582
imp 2385 2583
all 2584
all 2585
imp 2222 1634
imp 2208 2587
imp 945 2588
all 2589
all 2590
all 2591
spec 1641 127 1705
spec 2592 112 2593
spec 2586 17 2594
spec 2580 5 2595
spec 2557 1 2596
= 0 112
imp 2598 89
= 2 127
imp 2600 89
all 2601
imp 2602 89
= 0 1
imp 2604 89
imp 2605 308
imp 97 2606
spec 210 0 1705
spec 2607 112 2608
spec 97 112 1705
mp 2603 2609 2610
refl 0
law 2612
subst 191 0 112 1705 2613
mp 1507 1705 2614
intro 2615
mp 2599 2611 2616
mp 945 2597 2617
mp 1578 2618 1705
mp 1394 2619 1705
= 329 1
imp 2235 2319
spec 110 329 1705
spec 2622 1 2623
= 1 5
imp 1505 393
imp 1834 393
imp 2553 1854
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 1839 2632
imp 1500 2633
imp 2634 89
imp 2627 2635
imp 2636 89
imp 2637 89
imp 2626 2638
imp 2639 89
imp 1741 505
imp 1873 505
imp 1445 1763
all 2643
all 2644
imp 2645 1541
imp 2646 89
imp 2647 89
imp 232 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 1924
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 1871 2661
imp 1746 2662
imp 2663 89
imp 2642 2664
imp 2665 89
imp 2666 89
imp 2641 2667
imp 2668 89
imp 2553 2237
imp 2669 2670
imp 1957 393
imp 2467 2029
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 1949 2677
imp 1962 2678
imp 2679 89
imp 2672 2680
imp 2681 89
imp 2682 89
imp 2452 2683
imp 2684 89
= 1 1840
imp 1777 2686
imp 2685 2687
all 2688
spec 2689 5 1705
spec 2671 1 2690
mp 2640 2691 1705
mp 1394 2692 1705
refl 1
law 2694
subst 2625 1 1646 2693 2695
subst 2235 1646 1 2696 2261
mp 2621 2624 2697
mp 1608 2620 2698
mp 1604 1705 2699
intro 2700
gen 2701
mp 2520 2525 2702
intro 2703
dne 2704
intro 2705
intro 2706
gen 2707
gen 2708
intro 2709
mp 1703 2518 2710
intro 2711
intro 2712
intro 2713
gen 2714
gen 2715
intro 2716
imp 956 89
imp 912 1000
spec 486 5 1705
spec 2719 17 2720
= 563 127
imp 2722 89
all 2723
imp 2724 89
spec 181 112 1705
imp 108 2319
imp 2575 2727
= 2290 17
imp 2729 89
all 2730
imp 2731 89
imp 108 2374
imp 2732 2733
all 2734
spec 125 329 1705
spec 2735 1 2736
spec 2728 112 2737
mp 1608 2738 1705
= 113 127
imp 2740 89
all 2741
imp 2742 89
imp 2553 1556
imp 2743 2744
imp 2539 2745
imp 1487 2746
imp 1777 2289
imp 2046 2748
imp 2571 2749
imp 2330 2750
all 2751
imp 2140 2348
imp 956 2753
imp 2411 2754
imp 2385 2755
all 2756
all 2757
spec 2229 112 2230
spec 2758 17 2759
spec 2752 5 2760
spec 2747 1 2761
mp 945 2762 1705
mp 1578 2763 1705
mp 956 2764 1705
mp 1394 2765 1705
mp 562 2739 2766
mp 2725 2726 2767
intro 2768
mp 2718 2721 2769
intro 2770
intro 2771
intro 2772
intro 2773
gen 2774
gen 2775
gen 2776
gen 2777
gen 2778
mp 1642 2717 2779
intro 2780
imp 562 89
spec 486 1 1705
spec 485 112 2783
= 330 112
imp 2785 89
all 2786
imp 2787 89
spec 181 17 1705
imp 121 1608
imp 840 2790
all 2728
spec 125 168 1705
spec 2792 5 2793
spec 2791 17 2794
mp 1604 2795 1705
imp 1556 2743
imp 2553 2797
imp 2539 2798
imp 1746 2799
imp 2289 2046
imp 1777 2801
imp 2571 2802
imp 1962 2803
all 2804
imp 2348 956
imp 2140 2806
imp 2411 2807
imp 2067 2808
all 2809
all 2810
imp 2222 1619
imp 2208 2812
imp 2156 2813
all 2814
all 2815
all 2816
spec 1626 127 1705
spec 2817 112 2818
spec 2811 17 2819
spec 2805 5 2820
spec 2800 1 2821
mp 1500 2822 1705
mp 1578 2823 1705
mp 1394 2824 1705
mp 562 2825 1705
mp 956 2796 2826
mp 2788 2789 2827
intro 2828
mp 2782 2784 2829
intro 2830
intro 2831
intro 2832
intro 2833
gen 2834
gen 2835
gen 2836
gen 2837
gen 2838
mp 1633 2781 2839
intro 2840
imp 1604 89
imp 1608 89
imp 2843 562
spec 490 17 1705
spec 2844 5 2845
imp 2553 2319
imp 840 2847
imp 2539 2848
imp 1487 2849
imp 1746 2850
imp 2575 2375
imp 2571 2852
imp 2330 2853
imp 1962 2854
all 2855
imp 2385 2418
imp 2067 2857
all 2858
all 2859
imp 945 2424
imp 2156 2861
all 2862
all 2863
all 2864
spec 1617 127 1705
spec 2865 112 2866
spec 2860 17 2867
spec 2856 5 2868
spec 2851 1 2869
mp 1500 2870 1705
imp 108 308
imp 387 2872
all 2873
spec 125 51 1705
spec 2874 1 2875
spec 2873 112 2876
imp 2553 308
imp 1777 308
all 2879
spec 835 127 1705
= 304 216
imp 2882 89
all 2883
imp 2884 89
imp 1253 308
imp 2885 2886
spec 2874 216 2875
spec 2887 127 2888
spec 102 51 1705
mp 2885 2889 2890
mp 1500 2891 1705
mp 1487 2881 2892
spec 2880 5 2893
spec 2878 1 2894
mp 1394 2895 1705
mp 308 2877 2896
mp 562 2897 1705
mp 945 2871 2898
mp 1578 2899 1705
mp 1604 2900 1705
mp 1394 2901 1705
mp 1608 2738 2902
mp 562 2903 1705
mp 2725 2726 2904
intro 2905
mp 2842 2846 2906
intro 2907
intro 2908
intro 2909
intro 2910
gen 2911
gen 2912
gen 2913
gen 2914
gen 2915
mp 1627 2841 2916
intro 2917
imp 1955 191
imp 1777 2298
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 1487 2924
imp 1746 2925
imp 2926 89
imp 2919 2927
imp 2928 89
imp 2929 89
imp 1742 2930
imp 2931 89
imp 2932 2924
imp 1487 2933
imp 1746 2934
= 330 401
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 451 2940
imp 2941 89
imp 2942 89
imp 2140 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 387 2948
imp 1962 2949
imp 2950 89
imp 394 2951
imp 2952 89
imp 2953 89
imp 2481 2954
imp 2955 89
imp 2956 2948
imp 387 2957
imp 1962 2958
all 2959
spec 478 127 1705
spec 2960 112 2961
spec 2935 17 2962
mp 1500 2963 1705
mp 945 2964 1705
mp 1578 2965 1705
+ 691 1
= 2967 17
imp 2968 89
all 2969
imp 2970 89
* 17 309
= 2290 2972
imp 2973 89
all 2974
imp 2975 89
+ 2972 1
= 2977 5
imp 2978 89
all 2979
imp 2980 89
imp 2981 2374
imp 2976 2982
= 2349 17
imp 2984 89
all 2985
imp 2986 89
imp 108 2415
imp 2987 2988
all 2989
* 1 252
spec 125 420 1705
spec 2990 2991 2992
spec 2983 5 2993
mp 1561 2994 1705
imp 2542 1363
imp 2996 89
imp 2997 89
imp 232 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
= 169 1987
imp 3007 89
all 3008
imp 3009 89
imp 3010 1525
all 3011
all 3012
* 112 400
s 3014
+ 3015 1
s 748
* 3017 5
s 3018
= 3016 3019
imp 3020 89
all 3021
imp 3022 89
* 1 3019
+ 3024 3014
= 17 3025
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 3023 3030
imp 3031 89
imp 3032 89
imp 3013 3033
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
= 1557 127
imp 3045 89
all 3046
imp 3047 89
s 511
= 169 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 1763
all 3054
all 3055
* 127 511
s 3057
+ 3058 1
s 1882
* 3060 5
s 3061
= 3059 3062
imp 3063 89
all 3064
imp 3065 89
* 1 3062
+ 3067 3057
= 17 3068
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
imp 3066 3073
imp 3074 89
imp 3075 89
imp 3056 3076
imp 3077 89
imp 3078 89
imp 232 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 2656 2981
imp 3087 3088
imp 3048 3089
imp 2385 3090
= 304 400
imp 3092 89
all 3093
imp 3094 89
= 2290 252
imp 3096 89
all 3097
imp 3098 89
s 1509
= 169 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 1983
all 3105
all 3106
s 1987
* 3108 5
s 3109
= 563 3110
imp 3111 89
all 3112
imp 3113 89
* 1 3110
+ 3115 127
= 17 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
imp 3114 3121
imp 3122 89
imp 3123 89
imp 3107 3124
imp 3125 89
imp 3126 89
imp 232 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 1878 1983
all 3136
all 3137
imp 3138 1898
imp 3139 89
imp 3140 89
imp 232 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 108
imp 3135 3150
imp 3099 3151
imp 3095 3152
all 3153
= 304 511
imp 3155 89
all 3156
imp 3157 89
= 2349 112
imp 3159 89
all 3160
imp 3161 89
s 1747
= 169 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 2084
all 3168
all 3169
s 3049
* 3171 5
s 3172
= 563 3173
imp 3174 89
all 3175
imp 3176 89
* 1 3173
+ 3178 127
= 17 3179
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
imp 3177 3184
imp 3185 89
imp 3186 89
imp 3170 3187
imp 3188 89
imp 3189 89
imp 232 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 510 2084
all 3199
all 3200
imp 3201 547
imp 3202 89
imp 3203 89
imp 232 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 108
imp 3198 3213
imp 3162 3214
imp 3158 3215
all 3216
all 3217
= 304 1509
imp 3219 89
all 3220
imp 3221 89
imp 2176 1464
imp 3223 89
imp 3224 89
imp 232 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 510 2173
all 3234
all 3235
imp 3236 547
imp 3237 89
imp 3238 89
imp 232 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 108
imp 3233 3248
imp 132 3249
imp 3222 3250
all 3251
all 3252
all 3253
spec 1495 252 1705
spec 3254 329 3255
spec 3218 17 3256
spec 3154 2991 3257
spec 3091 5 3258
spec 2887 252 2888
mp 2885 3260 2890
mp 1746 3261 1705
mp 2330 3259 3262
mp 840 3263 1705
* 112 511
s 3265
+ 3266 1
= 3267 3062
imp 3268 89
all 3269
imp 3270 89
+ 3067 3265
= 17 3272
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
imp 3271 3277
imp 3278 89
imp 3279 89
imp 3056 3280
imp 3281 89
imp 3282 89
imp 232 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 1909 3291
imp 752 1983
all 3293
all 3294
* 112 1509
s 3296
+ 3297 1
= 3298 758
imp 3299 89
all 3300
imp 3301 89
+ 763 3296
= 17 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
imp 3302 3308
imp 3309 89
imp 3310 89
imp 3295 3311
imp 3312 89
imp 3313 89
imp 232 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 2140 3322
all 3323
spec 1248 252 1705
spec 3324 112 3325
spec 3292 1 3326
mp 1552 3327 1705
mp 3044 3264 3328
mp 3006 3329 1705
mp 2971 2995 3330
intro 3331
mp 1561 1705 1705
intro 3333
intro 3334
mp 1563 1705 3335
intro 3336
dne 3337
mp 1561 3332 3338
intro 3339
mp 1556 1705 1705
intro 3341
intro 3342
mp 1563 1705 3343
intro 3344
dne 3345
mp 1556 3340 3346
intro 3347
mp 1564 1705 1705
intro 3349
intro 3350
mp 1566 1705 3351
intro 3352
dne 3353
mp 1564 3348 3354
intro 3355
mp 1552 1705 1705
intro 3357
intro 3358
mp 1566 1705 3359
intro 3360
dne 3361
mp 1552 3356 3362
intro 3363
mp 1567 3364 1705
mp 2575 1705 3365
intro 3366
gen 3367
mp 1569 2966 3368
intro 3369
dne 3370
intro 3371
intro 3372
intro 3373
intro 3374
intro 3375
gen 3376
gen 3377
gen 3378
gen 3379
gen 3380
mp 1618 2918 3381
intro 3382
imp 1505 89
imp 1746 2747
imp 1962 2751
all 3386
imp 2067 2756
all 3388
all 3389
imp 2156 2226
all 3391
all 3392
all 3393
spec 1587 127 1705
spec 3394 112 3395
spec 3390 17 3396
spec 3387 5 3397
spec 3385 1 3398
= 1737 5
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
= 7 395
imp 3405 89
all 3406
imp 3407 89
imp 3404 3408
spec 486 127 1705
spec 3409 51 3410
mp 3384 3411 1705
mp 1500 3399 3412
mp 945 3413 1705
mp 1578 3414 1705
mp 956 3415 1705
mp 1394 3416 1705
mp 562 1705 3417
intro 3418
imp 236 527
all 3420
all 3421
imp 3422 343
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
imp 236 1525
all 3434
all 3435
imp 3436 343
imp 3437 89
imp 3438 89
imp 232 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 721
spec 723 127 1705
spec 3448 1 3449
imp 1069 1525
all 3451
all 3452
* 329 5
s 3454
= 563 3455
imp 3456 89
all 3457
imp 3458 89
* 1 3455
+ 3460 127
= 17 3461
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
imp 3459 3466
imp 3467 89
imp 3468 89
imp 3453 3469
imp 3470 89
imp 3471 89
imp 232 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
= 25 0
imp 3481 89
all 3482
imp 3483 89
spec 1589 5 1705
imp 2932 191
imp 1741 3486
imp 2956 191
imp 1954 3488
all 3489
spec 1594 127 1705
spec 3490 112 3491
spec 3487 17 3492
mp 1505 3493 1705
mp 1578 3494 1705
subst 121 17 0 3495 1705
mp 3484 3485 3496
subst 3480 5 0 3497 1705
mp 3433 3450 3498
subst 2625 1 51 3499 2695
subst 1556 51 1 3500 1705
mp 562 1705 3501
intro 3502
mp 3384 3419 3503
intro 3504
dne 3505
intro 3506
intro 3507
intro 3508
intro 3509
gen 3510
gen 3511
gen 3512
gen 3513
gen 3514
mp 1600 3383 3515
intro 3516
mp 392 1705 1705
intro 3518
intro 3519
mp 472 1705 3520
intro 3521
dne 3522
mp 391 3523 1705
intro 3524
intro 3525
gen 3526
gen 3527
gen 3528
mp 1595 3517 3529
intro 3530
spec 214 1 1705
spec 213 0 3532
mp 1306 3533 1705
spec 97 1 1705
mp 97 3534 3535
intro 3536
gen 3537
mp 1590 3531 3538
intro 3539
= 128 17
imp 3541 89
all 3542
imp 3543 89
imp 108 1117
imp 3544 3545
all 3546
spec 125 5 1705
spec 3547 1 3548
spec 123 127 3549
= 128 252
imp 3551 89
all 3552
imp 3553 89
= 1557 1450
imp 3555 89
all 3556
imp 3557 89
+ 1455 252
= 17 3559
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
imp 3558 3564
imp 3565 89
imp 3566 89
imp 2645 3567
imp 3568 89
imp 3569 89
imp 232 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 1909 121
imp 3578 3579
imp 3554 3580
imp 2385 3581
= 1501 395
imp 3583 89
all 3584
imp 3585 89
= 563 1884
imp 3587 89
all 3588
imp 3589 89
+ 1889 127
= 17 3591
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
imp 3590 3596
imp 3597 89
imp 3598 89
imp 3138 3599
imp 3600 89
imp 3601 89
imp 232 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 2014 108
imp 3610 3611
imp 3586 3612
imp 3095 3613
all 3614
= 1737 112
imp 3616 89
all 3617
imp 3618 89
imp 1966 2084
all 3620
all 3621
= 563 1989
imp 3623 89
all 3624
imp 3625 89
+ 1994 127
= 17 3627
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
imp 3626 3632
imp 3633 89
imp 3634 89
imp 3622 3635
imp 3636 89
imp 3637 89
imp 232 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 3213
imp 3619 3647
imp 3158 3648
all 3649
all 3650
spec 3254 17 3255
spec 3651 112 3652
spec 3615 5 3653
spec 3582 1 3654
mp 2330 3655 3262
mp 2743 3656 1705
mp 3006 3657 1705
mp 1552 3658 1705
mp 108 3550 3659
mp 1556 3660 1705
intro 3661
mp 1561 3662 3338
intro 3663
mp 1556 3664 3346
intro 3665
mp 1564 3666 3354
intro 3667
mp 1552 3668 3362
intro 3669
mp 1567 3670 1705
mp 2046 1705 3671
intro 3672
gen 3673
mp 1569 2966 3674
intro 3675
dne 3676
intro 3677
intro 3678
intro 3679
intro 3680
intro 3681
gen 3682
gen 3683
gen 3684
gen 3685
gen 3686
mp 1588 3540 3687
intro 3688
= 882 5
imp 3690 89
all 3691
imp 3692 89
imp 192 121
imp 3693 3694
spec 1344 5 1705
spec 3695 1 3696
= 1501 127
imp 3698 89
all 3699
imp 3700 89
imp 1878 1525
all 3702
all 3703
= 1557 1884
imp 3705 89
all 3706
imp 3707 89
+ 1889 252
= 17 3709
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
imp 3708 3714
imp 3715 89
imp 3716 89
imp 3704 3717
imp 3718 89
imp 3719 89
imp 232 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 1552 3693
imp 3728 3729
imp 3701 3730
= 1737 252
imp 3732 89
all 3733
imp 3734 89
imp 1966 1763
all 3736
all 3737
imp 3738 3635
imp 3739 89
imp 3740 89
imp 232 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 1909 1341
imp 3749 3750
imp 3735 3751
all 3752
= 1950 112
imp 3754 89
all 3755
imp 3756 89
= 169 1747
imp 3758 89
all 3759
imp 3760 89
imp 3761 1983
all 3762
all 3763
* 3049 5
s 3765
= 563 3766
imp 3767 89
all 3768
imp 3769 89
* 1 3766
+ 3771 127
= 17 3772
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
imp 3770 3777
imp 3778 89
imp 3779 89
imp 3764 3780
imp 3781 89
imp 3782 89
imp 232 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 2467 1341
imp 3791 3792
imp 3757 3793
all 3794
all 3795
imp 2087 1464
imp 3797 89
imp 3798 89
imp 232 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3212 1341
imp 3807 3808
imp 132 3809
all 3810
all 3811
all 3812
spec 1482 127 1705
spec 3813 112 3814
spec 3796 17 3815
spec 3753 5 3816
spec 3731 1 3817
mp 132 3818 1705
mp 1475 3819 1705
mp 558 3820 1705
mp 1341 3697 3821
imp 308 2605
spec 189 0 1705
spec 3823 1 3824
imp 1552 308
mp 1487 2881 1705
spec 2880 17 3827
spec 3826 1 3828
mp 558 3829 1705
mp 308 3825 3830
subst 2625 1 0 1705 2695
mp 2604 3831 3832
intro 3833
mp 192 3822 3834
intro 3835
intro 3836
intro 3837
intro 3838
gen 3839
gen 3840
gen 3841
gen 3842
gen 3843
mp 1496 3689 3844
intro 3845
imp 1777 89
all 3847
imp 2140 89
all 3849
imp 3850 89
spec 1349 252 1705
spec 3851 1 3852
* 127 1
= 3854 112
imp 3855 89
all 3856
imp 3857 89
* 252 1
= 3859 5
imp 3860 89
all 3861
imp 3862 89
imp 1881 3717
imp 3864 89
imp 3865 89
imp 232 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
* 395 112
s 3875
+ 3876 1
= 3877 1884
imp 3878 89
all 3879
imp 3880 89
+ 1889 3875
= 17 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 3881 3887
imp 3888 89
imp 3889 89
imp 1881 3890
imp 3891 89
imp 3892 89
imp 232 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
* 309 127
s 3902
+ 3903 1
= 3904 1989
imp 3905 89
all 3906
imp 3907 89
+ 1994 3902
= 17 3909
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
imp 3908 3914
imp 3915 89
imp 3916 89
imp 1986 3917
imp 3918 89
imp 3919 89
imp 232 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
* 127 5
= 3929 1
imp 2014 3930
imp 3928 3931
imp 3761 2084
all 3933
all 3934
imp 3935 3780
imp 3936 89
imp 3937 89
imp 232 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
= 330 3766
imp 3947 89
all 3948
imp 3949 89
+ 3771 112
= 17 3951
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 3950 3956
imp 3957 89
imp 3958 89
imp 3935 3959
imp 3960 89
imp 3961 89
imp 232 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 104
imp 3946 3971
all 3972
imp 3236 1363
imp 3974 89
imp 3975 89
imp 232 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3247 104
imp 3984 3985
all 3986
all 3987
spec 1379 395 1705
spec 3988 127 3989
spec 3973 882 3990
spec 3932 17 3991
imp 1069 1983
all 3993
all 3994
= 3904 3455
imp 3996 89
all 3997
imp 3998 89
+ 3460 3902
= 17 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
imp 3999 4005
imp 4006 89
imp 4007 89
imp 3995 4008
imp 4009 89
imp 4010 89
imp 232 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
+ 1747 309
= 169 4020
imp 4021 89
all 4022
imp 4023 89
imp 4024 1983
all 4025
all 4026
* 309 112
s 4028
+ 4029 1
+ 511 252
s 4031
* 4032 5
s 4033
= 4030 4034
imp 4035 89
all 4036
imp 4037 89
* 1 4034
+ 4039 4028
= 17 4040
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
imp 4038 4045
imp 4046 89
imp 4047 89
imp 4027 4048
imp 4049 89
imp 4050 89
imp 232 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 2467 4059
+ 1967 395
= 169 4061
imp 4062 89
all 4063
imp 4064 89
imp 4065 2084
all 4066
all 4067
* 400 112
s 4069
+ 4070 1
+ 1509 127
s 4072
* 4073 5
s 4074
= 4071 4075
imp 4076 89
all 4077
imp 4078 89
* 1 4075
+ 4080 4069
= 17 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4079 4086
imp 4087 89
imp 4088 89
imp 4068 4089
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
imp 2222 4100
all 4101
= 2290 1989
imp 4103 89
all 4104
imp 4105 89
+ 1994 395
= 17 4107
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
imp 4106 4112
imp 4113 89
imp 4114 89
imp 3738 4115
imp 4116 89
imp 4117 89
imp 232 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 3764 3959
imp 4127 89
imp 4128 89
imp 232 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 399 2173
all 4138
all 4139
imp 4140 436
imp 4141 89
imp 4142 89
imp 232 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
+ 2068 395
= 169 4152
imp 4153 89
all 4154
imp 4155 89
imp 4156 2173
all 4157
all 4158
+ 1747 127
s 4160
* 4161 5
s 4162
= 1405 4163
imp 4164 89
all 4165
imp 4166 89
* 1 4163
+ 4168 1403
= 17 4169
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
imp 4167 4174
imp 4175 89
imp 4176 89
imp 4159 4177
imp 4178 89
imp 4179 89
imp 232 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4151 4188
all 4189
all 4190
imp 4137 4191
v n15
* 5 4193
s 4194
+ 4195 1
= 4196 258
imp 4197 89
all 4198
imp 4199 89
+ 263 4194
= 127 4201
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
imp 4200 4206
imp 4207 89
imp 251 4208
imp 399 4209
all 4210
all 4211
imp 4212 436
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
imp 1399 4209
all 4224
all 4225
imp 4226 1423
imp 4227 89
imp 4228 89
imp 232 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4223 4237
all 4238
all 4239
imp 2222 4240
all 4241
spec 1440 395 1705
spec 4242 252 4243
spec 4192 112 4244
mp 4126 4245 1705
spec 4102 5 4246
spec 4060 1 4247
mp 1777 4248 1705
subst 4019 1037 127 1705 4249
mp 3901 3992 4250
mp 3874 4251 1705
= 882 882
= 3854 3929
imp 4254 89
spec 4255 1 1705
refl 882
law 4257
mp 4253 4256 4258
intro 4259
subst 3863 882 17 4252 4260
mp 3858 1705 4261
intro 4262
gen 4263
mp 3848 3853 4264
intro 4265
dne 4266
mp 886 1705 4267
intro 4268
gen 4269
mp 131 1705 4270
intro 4271
dne 4272
intro 4273
intro 4274
intro 4275
gen 4276
gen 4277
gen 4278
gen 4279
gen 4280
mp 1483 3846 4281
intro 4282
imp 752 527
all 4284
all 4285
imp 4286 772
imp 4287 89
imp 4288 89
imp 232 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
+ 400 748
= 169 4298
imp 4299 89
all 4300
imp 4301 89
imp 4302 527
all 4303
all 4304
+ 395 420
s 4306
* 4307 5
s 4308
= 1405 4309
imp 4310 89
all 4311
imp 4312 89
* 1 4309
+ 4314 1403
= 17 4315
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
imp 4313 4320
imp 4321 89
imp 4322 89
imp 4305 4323
imp 4324 89
imp 4325 89
imp 232 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4297 4334
all 4335
imp 1436 4336
all 4337
imp 236 416
all 4339
all 4340
imp 4341 343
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
+ 309 0
= 169 4353
imp 4354 89
all 4355
imp 4356 89
imp 4357 416
all 4358
all 4359
* 127 112
s 4361
+ 4362 1
+ 252 0
s 4364
* 4365 5
s 4366
= 4363 4367
imp 4368 89
all 4369
imp 4370 89
* 1 4367
+ 4372 4361
= 17 4373
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
imp 4371 4378
imp 4379 89
imp 4380 89
imp 4360 4381
imp 4382 89
imp 4383 89
imp 232 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4352 4392
all 4393
ind 1436
+ 400 0
= 169 4396
imp 4397 89
all 4398
imp 4399 89
imp 4400 527
all 4401
all 4402
+ 395 0
s 4404
* 4405 5
s 4406
= 330 4407
imp 4408 89
all 4409
imp 4410 89
* 1 4407
+ 4412 112
= 17 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4411 4418
imp 4419 89
imp 4420 89
imp 4403 4421
imp 4422 89
imp 4423 89
imp 232 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
= 1 69
= 70 17
imp 3433 721
spec 723 112 1705
spec 4435 1 4436
mp 4352 4437 1705
subst 2625 1 51 4438 2695
spec 53 5 1705
subst 4434 51 1 4439 4440
refl 59
law 4442
subst 4433 59 5 4441 4443
imp 1069 527
all 4445
all 4446
= 1557 3455
imp 4448 89
all 4449
imp 4450 89
+ 3460 252
= 17 4452
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 4451 4457
imp 4458 89
imp 4459 89
imp 4447 4460
imp 4461 89
imp 4462 89
imp 232 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
+ 17 0
= 1 2246
add0 17
law 4474
refl 4472
law 4476
subst 4473 4472 17 4475 4477
subst 4471 17 4472 4478 1705
subst 4432 5 59 4444 4479
intro 4480
gen 4481
mp 4394 4395 4482
= 5 2991
imp 4484 89
imp 2553 4485
imp 4486 89
imp 4487 89
all 4488
= 169 1882
imp 4490 89
all 4491
imp 4492 89
imp 4493 1525
all 4494
all 4495
s 531
* 4497 5
s 4498
= 330 4499
imp 4500 89
all 4501
imp 4502 89
* 1 4499
+ 4504 112
= 17 4505
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
imp 4503 4510
imp 4511 89
imp 4512 89
imp 4496 4513
imp 4514 89
imp 4515 89
imp 232 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
* 1 395
= 5 4525
imp 4526 89
imp 2656 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 4524 4532
imp 752 1763
all 4534
all 4535
imp 4536 772
imp 4537 89
imp 4538 89
imp 232 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
* 1 309
= 5 4548
imp 4549 89
imp 2467 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 4547 4555
all 4556
spec 808 127 1705
spec 4557 5 4558
spec 4533 1 4559
mp 4297 4560 1705
+ 511 1882
= 169 4562
imp 4563 89
all 4564
imp 4565 89
imp 4566 1525
all 4567
all 4568
* 395 127
s 4570
+ 4571 1
+ 309 531
s 4573
* 4574 5
s 4575
= 4572 4576
imp 4577 89
all 4578
imp 4579 89
* 1 4576
+ 4581 4570
= 17 4582
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
imp 4580 4587
imp 4588 89
imp 4589 89
imp 4569 4590
imp 4591 89
imp 4592 89
imp 232 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
+ 1509 1987
= 169 4602
imp 4603 89
all 4604
imp 4605 89
imp 4606 1763
all 4607
all 4608
s 4298
* 4610 5
s 4611
= 330 4612
imp 4613 89
all 4614
imp 4615 89
* 1 4612
+ 4617 112
= 17 4618
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
imp 4616 4623
imp 4624 89
imp 4625 89
imp 4609 4626
imp 4627 89
imp 4628 89
imp 232 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
* 882 252
* 3929 395
= 4639 1
* 112 2991
* 127 691
= 4642 3854
= 1 17
refl 5
law 4645
subst 4644 5 2991 1705 4646
refl 4641
law 4648
subst 4643 2991 5 4647 4649
* 1 1219
= 1 4642
= 4642 1
* 798 252
* 452 1
* 5 3854
= 4655 4656
spec 86 1 1705
spec 85 112 4658
spec 4657 252 4659
= 4639 4525
* 1 127
= 3854 4662
spec 66 112 1705
spec 4663 1 4664
refl 4638
law 4666
subst 4661 882 798 4665 4667
= 1 4639
* 3929 1
* 127 59
= 4670 4671
* 252 5
* 4673 1
* 252 59
= 4674 4675
all 4676
spec 86 112 1705
spec 4677 1 4678
spec 4672 252 4679
subst 4669 4638 4641 4680 4667
subst 4653 4638 4654 4668 4681
subst 4653 4654 4651 4660 4682
subst 4652 4641 4651 4683 4649
subst 4640 4654 4651 4660 4668
subst 4640 4651 4641 4684 4685
subst 4640 4641 148 4650 4686
imp 1069 1763
all 4688
all 4689
* 3902 511
s 4691
+ 4692 1
= 4693 3455
imp 4694 89
all 4695
imp 4696 89
+ 3460 4691
= 17 4698
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
imp 4697 4703
imp 4704 89
imp 4705 89
imp 4690 4706
imp 4707 89
imp 4708 89
imp 232 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
s 133
+ 127 168
+ 252 112
s 4720
= 4721 1
+ 17 127
+ 51 4723
+ 252 329
= 1 4725
= 4725 1
+ 51 17
+ 127 4728
+ 252 2236
= 4730 1
+ 51 133
+ 51 4720
= 4733 304
+ 1 252
= 1501 4735
spec 15 127 1705
spec 4736 17 4737
refl 4732
law 4739
subst 4734 133 4723 4738 4740
+ 252 304
+ 51 1501
= 4742 4743
+ 395 8
+ 5 1737
= 4745 4746
all 4747
spec 34 127 1705
spec 4748 51 4749
spec 4744 17 4750
subst 4731 4732 4724 4741 4751
= 4725 1501
+ 1 112
= 113 4754
spec 15 17 1705
spec 4755 51 4756
= 1 1646
= 1646 1
s 4472
= 2247 193
refl 4760
law 4762
subst 4761 4472 17 4475 4763
addS 17 0
law 4765
subst 4759 4760 168 4764 4766
refl 1643
law 4768
subst 4758 1643 168 4767 4769
subst 2621 1643 4728 4757 4770
refl 4719
law 4772
subst 4753 168 4728 4771 4773
subst 4727 4729 4724 4752 4774
subst 4726 4719 4724 4775 4773
+ 4723 51
+ 112 252
+ 4778 51
= 4779 1
+ 51 127
+ 17 4781
+ 112 304
+ 51 113
= 4783 4784
+ 127 8
+ 5 128
= 4786 4787
all 4788
spec 34 17 1705
spec 4789 51 4790
spec 4785 127 4791
+ 17 1651
+ 112 1840
= 4794 113
spec 4736 51 4737
refl 4793
law 4797
subst 4795 1651 4781 4796 4798
+ 4778 1
+ 112 1501
= 4800 4801
+ 127 5
+ 4803 1
= 4804 4786
all 4805
spec 23 17 1705
spec 4806 127 4807
spec 4802 51 4808
subst 4780 4793 4782 4799 4809
subst 4780 4782 4724 4792 4810
s 4723
= 1 4779
+ 4723 0
s 4814
+ 4778 0
s 4816
= 4817 193
add0 4723
law 4819
refl 4815
law 4821
subst 4818 4814 4723 4820 4822
addS 4723 0
law 4824
subst 4780 4815 4812 4823 4825
refl 4777
law 4827
subst 4813 4777 4812 4826 4828
= 4721 193
refl 4718
law 4831
subst 4830 133 4723 4738 4832
subst 4722 4812 4777 4829 4833
subst 4722 4777 4724 4811 4834
subst 4722 4724 4719 4776 4835
+ 511 309
= 169 4837
imp 4838 89
all 4839
imp 4840 89
imp 4841 1525
all 4842
all 4843
+ 309 252
s 4845
* 4846 5
s 4847
= 3877 4848
imp 4849 89
all 4850
imp 4851 89
* 1 4848
+ 4853 3875
= 17 4854
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
imp 4852 4859
imp 4860 89
imp 4861 89
imp 4844 4862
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
+ 1509 400
= 169 4874
imp 4875 89
all 4876
imp 4877 89
imp 4878 1763
all 4879
all 4880
s 1395
* 4882 5
s 4883
= 330 4884
imp 4885 89
all 4886
imp 4887 89
* 1 4884
+ 4889 112
= 17 4890
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
imp 4888 4895
imp 4896 89
imp 4897 89
imp 4881 4898
imp 4899 89
imp 4900 89
imp 232 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
s 4874
= 169 4910
imp 4911 89
all 4912
imp 4913 89
imp 4914 1763
all 4915
all 4916
s 4882
* 4918 5
s 4919
= 3267 4920
imp 4921 89
all 4922
imp 4923 89
* 1 4920
+ 4925 3265
= 17 4926
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 4924 4931
imp 4932 89
imp 4933 89
imp 4917 4934
imp 4935 89
imp 4936 89
imp 232 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4909 4945
spec 3324 133 3325
spec 4946 882 4947
= 4030 4884
imp 4949 89
all 4950
imp 4951 89
+ 4889 4028
= 17 4953
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
imp 4952 4958
imp 4959 89
imp 4960 89
imp 4881 4961
imp 4962 89
imp 4963 89
imp 232 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 2656 4972
spec 4973 1 1705
mp 2553 4974 1705
mp 4873 4948 4975
subst 4717 4718 4719 4836 4976
subst 4637 4638 148 4687 4977
intro 4978
mp 4484 1705 1705
intro 4980
intro 4981
mp 4486 1705 4982
intro 4983
dne 4984
mp 4484 4979 4985
intro 4986
mp 2553 1705 1705
intro 4988
intro 4989
mp 4486 1705 4990
intro 4991
dne 4992
mp 2553 4987 4993
intro 4994
mp 4487 4995 1705
mp 4601 1705 4996
intro 4997
gen 4998
mp 4489 4561 4999
intro 5000
dne 5001
intro 5002
gen 5003
intro 5004
gen 5005
mp 4338 4483 5006
intro 5007
gen 5008
gen 5009
gen 5010
mp 1441 4283 5011
intro 5012
imp 4493 416
all 5014
all 5015
= 563 4499
imp 5017 89
all 5018
imp 5019 89
+ 4504 127
= 17 5021
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
imp 5020 5026
imp 5027 89
imp 5028 89
imp 5016 5029
imp 5030 89
imp 5031 89
imp 232 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5016 4513
imp 5041 89
imp 5042 89
imp 232 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5051 104
imp 5040 5052
all 5053
all 5054
imp 1378 5055
all 5056
= 563 219
imp 5058 89
all 5059
imp 5060 89
+ 224 127
= 17 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 5061 5067
imp 5068 89
imp 5069 89
imp 328 5070
imp 5071 89
imp 5072 89
imp 232 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 354 104
imp 5081 5082
all 5083
all 5084
ind 1378
imp 4352 721
spec 723 17 1705
spec 5087 1 5088
mp 354 5089 1705
subst 2625 1 51 5090 2695
spec 5087 5 5088
mp 5081 5092 1705
subst 1814 51 1 5091 5093
intro 5094
intro 5095
gen 5096
gen 5097
mp 5085 5086 5098
imp 1448 1541
imp 5100 89
imp 5101 89
imp 232 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
= 17 4662
imp 5111 89
imp 5110 5112
imp 5113 89
imp 5114 89
all 5115
imp 3010 527
all 5117
all 5118
= 330 3019
imp 5120 89
all 5121
imp 5122 89
+ 3024 112
= 17 5124
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
imp 5123 5129
imp 5130 89
imp 5131 89
imp 5119 5132
imp 5133 89
imp 5134 89
imp 232 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 3704 1898
imp 5144 89
imp 5145 89
imp 232 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 4485
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 5143 5159
imp 752 1525
all 5161
all 5162
imp 5163 772
imp 5164 89
imp 5165 89
imp 232 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 2285 4527
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5174 5179
all 5180
spec 808 112 1705
spec 5181 17 5182
spec 5160 5 5183
mp 5040 5184 1705
= 17 2991
imp 5186 89
imp 5154 5187
imp 5188 89
imp 5189 89
all 5190
= 563 3019
imp 5192 89
all 5193
imp 5194 89
+ 3024 127
= 17 5196
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 5195 5201
imp 5202 89
imp 5203 89
imp 5119 5204
imp 5205 89
imp 5206 89
imp 232 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 3053 1525
all 5216
all 5217
= 330 3062
imp 5219 89
all 5220
imp 5221 89
+ 3067 112
= 17 5223
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
imp 5222 5228
imp 5229 89
imp 5230 89
imp 5218 5231
imp 5232 89
imp 5233 89
imp 232 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 3738 2003
imp 5243 89
imp 5244 89
imp 232 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5253 4527
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5242 5258
spec 4557 112 4558
spec 5259 5 5260
mp 5215 5261 1705
= 112 17
= 127 1
* 17 395
= 5265 1
= 1 112
mp 5186 1705 1705
intro 5268
intro 5269
mp 5188 1705 5270
intro 5271
dne 5272
refl 17
law 5274
subst 5267 17 2991 5273 5275
= 5265 4525
imp 3704 3599
imp 5278 89
imp 5279 89
imp 232 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
= 1557 1989
imp 5289 89
all 5290
imp 5291 89
+ 1994 252
= 17 5293
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
imp 5292 5298
imp 5299 89
imp 5300 89
imp 3738 5301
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
imp 5253 1814
imp 5312 5313
imp 4137 104
imp 3791 5315
all 5316
spec 5317 5 1705
spec 5314 1 5318
= 112 253
imp 5320 89
imp 5288 5321
mp 5288 1705 1705
intro 5323
intro 5324
mp 5322 1705 5325
intro 5326
dne 5327
mp 5288 5319 5328
mp 5154 1705 1705
intro 5330
intro 5331
mp 5188 1705 5332
intro 5333
dne 5334
mp 5154 5329 5335
refl 253
law 5337
subst 5277 5 1 5336 5338
subst 5266 2991 17 5276 5339
mp 5320 1705 1705
intro 5341
intro 5342
mp 5322 1705 5343
intro 5344
dne 5345
subst 5264 253 17 5340 5346
mp 5263 1705 5347
intro 5348
gen 5349
mp 5191 5262 5350
intro 5351
dne 5352
mp 37 1705 5353
intro 5354
gen 5355
mp 5116 5185 5356
intro 5357
dne 5358
intro 5359
intro 5360
gen 5361
gen 5362
intro 5363
gen 5364
mp 5057 5099 5365
gen 5366
mp 1380 5013 5367
intro 5368
imp 783 89
all 5370
imp 5371 89
imp 1348 5372
all 5373
imp 720 89
all 5375
imp 5376 89
ind 1348
spec 5375 51 1705
spec 287 1 1705
mp 287 5379 5380
intro 5381
mp 5377 5378 5382
imp 5051 89
all 5384
imp 5385 89
* 1 17
spec 5384 5387 1705
* 112 395
s 5389
+ 5390 1
= 5391 4499
imp 5392 89
all 5393
imp 5394 89
+ 4504 5389
= 17 5396
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 5395 5401
imp 5402 89
imp 5403 89
imp 5016 5404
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
imp 797 5415
* 112 309
s 5417
+ 5418 1
= 5419 758
imp 5420 89
all 5421
imp 5422 89
+ 763 5417
= 17 5424
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
imp 5423 5429
imp 5430 89
imp 5431 89
imp 4286 5432
imp 5433 89
imp 5434 89
imp 232 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 1394 5443
all 5444
spec 1248 17 1705
spec 5445 5 5446
spec 5416 1 5447
mp 831 5448 1705
mp 1245 5388 5449
intro 5450
mp 5386 1705 5451
intro 5452
gen 5453
mp 1347 1705 5454
intro 5455
dne 5456
intro 5457
gen 5458
mp 5374 5383 5459
gen 5460
mp 1350 5369 5461
intro 5462
+ 148 1
= 5464 17
imp 5465 89
all 5466
imp 5467 89
= 113 148
imp 5469 89
all 5470
imp 5471 89
= 128 146
imp 5473 89
all 5474
imp 5475 89
= 147 5
imp 5477 89
all 5478
imp 5479 89
imp 5480 1117
imp 5476 5481
= 1501 17
imp 5483 89
all 5484
imp 5485 89
= 1501 5
imp 5487 89
all 5488
imp 5489 89
imp 108 5490
imp 5486 5491
all 5492
spec 125 17 1705
spec 5493 70 5494
spec 5482 5 5495
= 128 3929
imp 5497 89
all 5498
imp 5499 89
imp 308 5500
spec 903 17 1705
spec 5501 1 5502
spec 2607 1 2608
mp 97 5504 3535
subst 191 0 1 1705 2613
mp 191 1705 5506
intro 5507
mp 2605 5505 5508
mp 308 5503 5509
mp 5472 5496 5510
= 148 1
imp 5512 5480
spec 110 70 1705
spec 5513 5 5514
mp 1338 5515 1705
mp 5468 5511 5516
intro 5517
* 17 0
mul0 17
law 5520
= 148 882
refl 70
law 5523
subst 5522 1 0 1705 5524
subst 5512 5519 0 5521 5525
= 1 148
subst 5527 70 5 1705 5524
subst 1814 70 0 5526 5528
mp 393 1705 5529
intro 5530
mp 192 5518 5531
mp 117 1705 5532
intro 5533
gen 5534
mp 1340 1705 5535
intro 5536
dne 5537
intro 5538
intro 5539
gen 5540
gen 5541
mp 1345 5463 5542
intro 5543
imp 296 89
spec 198 1 1705
mp 192 5546 1705
imp 505 191
imp 1394 571
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 499 5553
imp 495 5554
imp 5555 89
imp 5548 5556
imp 5557 89
imp 5558 89
imp 1684 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
= 330 691
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 451 5569
imp 5570 89
imp 5571 89
imp 1721 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 387 5577
imp 1500 5578
imp 5579 89
imp 394 5580
imp 5581 89
imp 5582 89
imp 1706 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
subst 4644 5 193 1705 4646
= 1265 691
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
imp 1263 5594
imp 5595 89
imp 5596 89
imp 1721 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 1259 5602
imp 1500 5603
imp 5604 89
imp 1255 5605
imp 5606 89
imp 5607 89
imp 1706 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
spec 1291 17 1705
imp 391 89
imp 1117 89
= 7 127
imp 5617 89
all 5618
imp 5619 89
imp 5616 5620
spec 486 17 1705
spec 5621 51 5622
mp 5615 5623 1705
mp 383 5614 5624
spec 5613 1 5625
subst 5588 193 5 5589 5626
mp 5564 1705 5627
intro 5628
gen 5629
mp 196 5547 5630
intro 5631
dne 5632
mp 1335 1705 5633
intro 5634
spec 1333 0 1705
imp 391 297
imp 4352 863
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 308 5642
imp 383 5643
imp 5644 89
imp 299 5645
imp 5646 89
imp 5647 89
imp 5637 5648
imp 5649 89
spec 1328 5 1705
subst 5650 0 1 3832 5651
mp 376 5636 5652
intro 5653
mp 1335 1705 5654
intro 5655
mp 192 5635 5656
intro 5657
dne 5658
mp 1335 1705 5659
intro 5660
imp 391 5650
spec 1331 5 1705
spec 5662 1 5663
mp 296 5664 1705
mp 376 5636 5665
intro 5666
mp 1335 1705 5667
intro 5668
mp 5545 5661 5669
intro 5670
dne 5671
gen 5672
gen 5673
mp 1337 5544 5674
intro 5675
intro 2613
mp 298 1705 5677
mp 299 1705 5677
= 217 51
imp 5680 89
all 5681
imp 5682 89
spec 181 51 1705
imp 121 1253
imp 383 5685
imp 108 1253
imp 303 5687
all 5688
spec 125 216 1705
spec 5689 5 5690
spec 5686 51 5691
mp 303 5692 1705
mp 296 5693 1705
mp 5683 5684 5694
intro 5695
dne 5696
intro 5697
intro 5698
mp 370 5679 5699
intro 5700
mp 373 5678 5701
intro 5702
intro 5703
gen 5704
gen 5705
mp 1332 5676 5706
intro 5707
mp 1297 1705 5677
mp 1298 1705 5677
spec 181 0 1705
= 2 0
imp 5712 89
all 5713
imp 5714 89
imp 97 308
imp 1302 5716
spec 2874 0 2875
spec 5717 0 5718
mp 1302 5719 1705
spec 92 0 1705
mp 5715 5720 5721
mp 1302 5711 5722
intro 5723
dne 5724
intro 5725
intro 5726
mp 1322 5710 5727
intro 5728
mp 1325 5709 5729
intro 5730
gen 5731
mp 1329 5708 5732
intro 5733
s 6
= 5735 0
imp 5736 191
= 304 256
imp 5738 89
all 5739
imp 5740 89
= 8 1264
imp 5742 89
all 5743
imp 5744 89
s 1264
+ 5746 1
= 5747 452
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5745 5752
imp 5753 89
imp 5754 89
imp 447 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5741 5760
imp 383 5761
imp 5762 89
imp 5737 5763
imp 5764 89
imp 5765 89
imp 392 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 1289 5771
all 5772
imp 296 191
= 51 0
imp 5775 191
= 304 51
imp 5777 89
all 5778
imp 5779 89
= 217 355
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
imp 1296 5785
imp 5786 89
imp 5787 89
imp 831 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5780 5793
imp 303 5794
imp 5795 89
imp 5776 5796
imp 5797 89
imp 5798 89
imp 5774 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
ind 1289
imp 5775 297
= 217 1307
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
imp 1296 5811
imp 5812 89
imp 5813 89
imp 720 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5780 5819
imp 1253 5820
imp 5821 89
imp 5806 5822
imp 5823 89
imp 5824 89
imp 1297 5825
imp 5826 89
spec 5802 0 1705
spec 378 1 1705
spec 377 51 5829
mp 1253 5830 1705
mp 5827 5828 5831
intro 5832
mp 5804 5805 5833
= 256 0
imp 5835 191
= 304 1264
imp 5837 89
all 5838
imp 5839 89
= 8 756
imp 5841 89
all 5842
imp 5843 89
s 756
+ 5845 1
= 5846 253
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
imp 5844 5851
imp 5852 89
imp 5853 89
imp 1394 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 5840 5859
imp 495 5860
imp 5861 89
imp 5836 5862
imp 5863 89
imp 5864 89
imp 1684 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
= 304 329
imp 5871 89
all 5872
imp 5873 89
= 168 0
imp 5875 191
= 8 420
imp 5877 89
all 5878
imp 5879 89
+ 756 1
= 5881 253
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 5880 5886
imp 5887 89
imp 5888 89
imp 1394 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5874 5894
imp 495 5895
imp 5896 89
imp 5876 5897
imp 5898 89
imp 5899 89
imp 1684 5900
imp 5901 89
imp 5902 5894
imp 5874 5903
imp 495 5904
imp 5585 5577
imp 387 5906
imp 1500 5907
all 5908
spec 478 17 1705
spec 5909 6 5910
spec 5905 1 5911
mp 383 5912 1705
spec 483 5 1705
mp 1259 5913 5914
mp 1286 5915 1705
= 1264 0
imp 5917 191
= 304 756
imp 5919 89
all 5920
imp 5921 89
= 8 4497
imp 5923 89
all 5924
imp 5925 89
s 4497
+ 5927 1
= 5928 691
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
imp 5926 5933
imp 5934 89
imp 5935 89
imp 1721 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5922 5941
imp 1500 5942
imp 5943 89
imp 5918 5944
imp 5945 89
imp 5946 89
imp 1706 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 503 1254
imp 5835 1254
imp 4493 527
all 5955
all 5956
imp 5957 4513
imp 5958 89
imp 5959 89
imp 232 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5968 5854
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 5840 5973
imp 495 5974
imp 5975 89
imp 5954 5976
imp 5977 89
imp 5978 89
imp 5953 5979
imp 5980 89
spec 5950 6 1705
imp 1505 5875
imp 191 5875
imp 3013 5132
imp 5985 89
imp 5986 89
imp 232 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
= 169 691
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
imp 204 6000
imp 6001 89
imp 6002 89
imp 5995 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 308 6008
imp 1500 6009
imp 6010 89
imp 5984 6011
imp 6012 89
imp 6013 89
imp 5983 6014
imp 6015 89
+ 452 1
= 6017 1264
imp 6018 89
all 6019
imp 6020 89
* 17 252
+ 6022 1
= 6023 5
imp 6024 89
all 6025
imp 6026 89
= 8 6022
imp 6028 89
all 6029
imp 6030 89
= 452 1
imp 6031 6032
imp 6027 6033
spec 214 798 1705
spec 6034 256 6035
= 5846 5
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
imp 6041 5844
spec 490 256 1705
spec 6042 798 6043
mp 5752 6044 1705
mp 6021 6036 6045
mp 1269 6046 1705
imp 752 416
all 6048
all 6049
= 5391 758
imp 6051 89
all 6052
imp 6053 89
+ 763 5389
= 17 6055
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 6054 6060
imp 6061 89
imp 6062 89
imp 6050 6063
imp 6064 89
imp 6065 89
imp 232 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 5968 6016
imp 1500 6075
= 169 310
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 204 6081
imp 6082 89
imp 6083 89
imp 2285 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 308 6089
imp 1746 6090
imp 6091 89
imp 855 6092
imp 6093 89
imp 6094 89
imp 2270 6095
imp 6096 89
imp 1721 6097
imp 1746 6098
all 6099
spec 880 112 1705
spec 6100 6 6101
spec 6076 798 6102
mp 495 6103 1705
= 5419 4499
imp 6105 89
all 6106
imp 6107 89
+ 4504 5417
= 17 6109
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
imp 6108 6114
imp 6115 89
imp 6116 89
imp 5957 6117
imp 6118 89
imp 6119 89
imp 232 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 558 6128
= 3016 758
imp 6130 89
all 6131
imp 6132 89
+ 763 3014
= 17 6134
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
imp 6133 6139
imp 6140 89
imp 6141 89
imp 5163 6142
imp 6143 89
imp 6144 89
imp 232 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 1721 6153
all 6154
spec 1248 112 1705
spec 6155 5 6156
spec 6129 1 6157
mp 447 6158 1705
mp 6074 6104 6159
subst 6016 798 256 6047 6160
mp 5981 5982 6161
intro 6162
mp 5952 1705 6163
intro 6164
imp 5835 393
imp 558 5854
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 5840 6171
imp 495 6172
imp 6173 89
imp 6166 6174
imp 6175 89
imp 6176 89
imp 504 6177
imp 6178 89
spec 5950 5 1705
imp 5917 505
imp 1552 5936
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 5922 6186
imp 1500 6187
imp 6188 89
imp 6181 6189
imp 6190 89
imp 6191 89
imp 1506 6192
imp 6193 89
imp 5850 6194
imp 5844 6195
imp 558 6196
imp 5922 6197
imp 1500 6198
= 304 4497
imp 6200 89
all 6201
imp 6202 89
= 756 0
imp 6204 393
= 8 3017
imp 6206 89
all 6207
imp 6208 89
s 3017
+ 6210 1
= 6211 310
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
imp 6209 6216
imp 6217 89
imp 6218 89
imp 2285 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6203 6224
imp 1746 6225
imp 6226 89
imp 6205 6227
imp 6228 89
imp 6229 89
imp 2270 6230
imp 6231 89
imp 5932 6232
imp 5926 6233
imp 1721 6234
imp 6203 6235
imp 1746 6236
all 6237
= 563 401
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
imp 562 6243
imp 6244 89
imp 6245 89
imp 2467 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 499 6251
imp 1962 6252
imp 6253 89
imp 506 6254
imp 6255 89
imp 6256 89
imp 2452 6257
imp 6258 89
imp 1781 6259
imp 451 6260
imp 1777 6261
imp 499 6262
imp 1962 6263
all 6264
all 6265
spec 592 112 1705
spec 6266 256 6267
spec 6238 5 6268
spec 6199 1 6269
mp 495 6270 1705
spec 483 168 1705
mp 5840 6271 6272
mp 447 6273 1705
= 330 1264
imp 6275 89
all 6276
imp 6277 89
= 25 420
imp 6279 89
all 6280
imp 6281 89
imp 1608 108
imp 6282 6283
spec 125 1 1705
spec 124 168 6285
spec 6284 256 6286
mp 1263 6287 1705
spec 102 168 1705
mp 6278 6288 6289
mp 5745 6274 6290
mp 5751 6291 1705
mp 6179 6180 6292
intro 6293
mp 5952 1705 6294
intro 6295
mp 5752 6165 6296
intro 6297
dne 6298
intro 6299
mp 1269 1705 1705
intro 6301
intro 6302
mp 1271 1705 6303
intro 6304
dne 6305
mp 1269 6300 6306
intro 6307
mp 1263 1705 1705
intro 6309
intro 6310
mp 1271 1705 6311
intro 6312
dne 6313
mp 1263 6308 6314
intro 6315
mp 1272 1705 1705
intro 6317
intro 6318
mp 1274 1705 6319
intro 6320
dne 6321
mp 1272 6316 6322
intro 6323
mp 447 1705 1705
intro 6325
intro 6326
mp 1274 1705 6327
intro 6328
dne 6329
mp 447 6324 6330
intro 6331
mp 1275 6332 1705
mp 5952 1705 6333
intro 6334
gen 6335
mp 1277 5916 6336
intro 6337
dne 6338
mp 5870 1705 6339
intro 6340
gen 6341
mp 1288 1705 6342
intro 6343
dne 6344
intro 6345
gen 6346
mp 5773 5834 6347
intro 6348
gen 6349
mp 1292 5734 6350
intro 6351
* 127 395
s 6353
+ 6354 1
= 6355 4499
imp 6356 89
all 6357
imp 6358 89
+ 4504 6353
= 17 6360
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
imp 6359 6365
imp 6366 89
imp 6367 89
imp 5016 6368
imp 6369 89
imp 6370 89
imp 232 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
* 252 309
s 6380
+ 6381 1
= 6382 3019
imp 6383 89
all 6384
imp 6385 89
+ 3024 6380
= 17 6387
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
imp 6386 6392
imp 6393 89
imp 6394 89
imp 5119 6395
imp 6396 89
imp 6397 89
imp 232 6398
imp 6399 89
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
= 7 958
imp 6407 89
all 6408
imp 6409 89
* 1 958
+ 6411 5
= 395 6412
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
imp 6410 6417
imp 6418 89
imp 6419 251
imp 3010 6420
all 6421
all 6422
imp 6423 89
imp 6394 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 1084 251
imp 3053 6432
all 6433
all 6434
imp 6435 89
imp 5230 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
* 17 127
= 511 1154
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
imp 1152 6450
imp 6451 89
imp 6452 251
imp 399 6453
all 6454
all 6455
imp 6456 89
imp 435 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
all 6465
all 6466
spec 1177 5 1705
spec 6467 1 6468
spec 1175 329 6469
spec 6444 6445 6470
* 395 400
s 6472
+ 6473 1
= 6474 3062
imp 6475 89
all 6476
imp 6477 89
+ 3067 6472
= 17 6479
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
imp 6478 6484
imp 6485 89
imp 6486 89
imp 5218 6487
imp 6488 89
imp 6489 89
imp 232 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 3104 1763
all 6499
all 6500
* 309 511
s 6502
+ 6503 1
= 6504 3110
imp 6505 89
all 6506
imp 6507 89
+ 3115 6502
= 17 6509
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
imp 6508 6514
imp 6515 89
imp 6516 89
imp 6501 6517
imp 6518 89
imp 6519 89
imp 232 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
= 112 225
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
imp 223 6533
imp 6534 89
= 252 244
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
imp 242 6540
imp 6541 89
= 252 1517
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
imp 1516 6547
imp 6548 89
imp 6542 6549
imp 3053 6550
all 6551
all 6552
= 112 6479
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
imp 6478 6558
imp 6559 89
imp 6560 89
imp 6553 6561
imp 6562 89
imp 6563 89
imp 6535 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
spec 6526 5 1705
spec 6567 1 1705
* 51 112
s 6572
= 217 6573
imp 6574 89
all 6575
imp 6576 89
* 1 6573
+ 6578 51
= 127 6579
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 6577 6584
imp 6585 89
= 304 748
imp 6587 89
all 6588
imp 6589 89
= 304 1882
imp 6591 89
all 6592
imp 6593 89
* 51 127
s 6595
= 7 6596
imp 6597 89
all 6598
imp 6599 89
* 1 6596
+ 6601 5
= 252 6602
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
imp 6600 6607
imp 6608 89
* 51 17
s 6610
= 7 6611
imp 6612 89
all 6613
imp 6614 89
* 1 6611
+ 6616 5
= 112 6617
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
imp 6615 6622
imp 6623 89
imp 6609 6624
imp 6594 6625
spec 6422 0 1705
spec 6626 51 6627
spec 483 252 1705
mp 6590 6628 6629
mp 6586 6630 1705
mp 232 1705 6631
= 5 309
imp 6633 89
* 256 252
s 6635
= 514 6636
imp 6637 89
all 6638
imp 6639 89
* 1 6636
+ 6641 512
= 395 6642
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
imp 6640 6647
imp 6648 89
+ 256 1
= 6650 1987
imp 6651 89
all 6652
imp 6653 89
= 1265 3049
imp 6655 89
all 6656
imp 6657 89
* 1264 395
s 6659
= 7 6660
imp 6661 89
all 6662
imp 6663 89
* 1 6660
+ 6665 5
= 309 6666
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
imp 6664 6671
imp 6672 89
* 1264 127
s 6674
= 7 6675
imp 6676 89
all 6677
imp 6678 89
* 1 6675
+ 6680 5
= 252 6681
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
imp 6679 6686
imp 6687 89
imp 6673 6688
imp 6658 6689
* 1 400
imp 1161 6419
imp 3104 6692
all 6693
spec 6694 6 1705
spec 6690 6691 6695
= 330 5
imp 6697 89
all 6698
imp 6699 89
= 1265 6
imp 6701 89
all 6702
imp 6703 89
imp 6700 6704
spec 175 6 1705
spec 6705 309 6706
mp 1445 6707 1705
mp 6654 6696 6708
= 330 511
imp 6710 89
all 6711
imp 6712 89
* 329 395
s 6714
= 7 6715
imp 6716 89
all 6717
imp 6718 89
* 1 6715
+ 6720 5
= 309 6721
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
imp 6719 6726
imp 6727 89
= 1512 6660
imp 6729 89
all 6730
imp 6731 89
+ 6665 1510
= 309 6733
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
imp 6732 6738
imp 6739 89
imp 6728 6740
imp 6713 6741
* 256 309
s 6743
= 1750 6744
imp 6745 89
all 6746
imp 6747 89
* 1 6744
+ 6749 1748
= 400 6750
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 6748 6755
imp 6756 89
imp 1161 6757
imp 1966 6758
all 6759
spec 6760 5 1705
spec 6742 1 6761
mp 1445 6762 1705
all 6694
imp 3167 1194
all 6765
all 6766
= 330 3049
imp 6768 89
all 6769
imp 6770 89
imp 683 6728
imp 6771 6772
imp 6767 6773
s 1967
= 169 6775
imp 6776 89
all 6777
imp 6778 89
* 168 511
s 6780
= 7 6781
imp 6782 89
all 6783
imp 6784 89
* 1 6781
+ 6786 5
= 1509 6787
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
imp 6785 6792
imp 6793 89
imp 6794 1161
imp 6779 6795
all 6796
all 6797
imp 6419 1161
imp 3104 6799
imp 6798 6800
all 6801
* 168 1509
s 6803
= 7 6804
imp 6805 89
all 6806
imp 6807 89
* 1 6804
+ 6809 5
= 1747 6810
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
imp 6808 6815
imp 6816 89
imp 6817 1193
imp 1069 6818
all 6819
all 6820
imp 1084 1193
imp 1201 6822
imp 6821 6823
all 6824
all 6825
* 168 1747
s 6827
= 7 6828
imp 6829 89
all 6830
imp 6831 89
* 1 6828
+ 6833 5
= 1967 6834
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
imp 6832 6839
imp 6840 89
= 1509 1077
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
imp 1075 6846
imp 6847 89
imp 6841 6848
imp 1069 6849
all 6850
all 6851
= 400 1125
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
imp 1123 6857
imp 6858 89
imp 6859 6794
imp 1201 6860
imp 6852 6861
all 6862
all 6863
all 6864
* 168 1967
s 6866
= 7 6867
imp 6868 89
all 6869
imp 6870 89
* 1 6867
+ 6872 5
= 2068 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 6871 6878
imp 6879 89
imp 6880 1084
imp 1069 6881
all 6882
all 6883
imp 1208 6817
imp 1201 6885
imp 6884 6886
all 6887
all 6888
all 6889
all 6890
= 2157 1186
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
imp 1184 6896
imp 6897 89
imp 6898 1084
imp 1069 6899
all 6900
all 6901
= 1967 1077
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
imp 1075 6907
imp 6908 89
imp 1208 6909
imp 1201 6910
imp 6902 6911
all 6912
all 6913
all 6914
all 6915
all 6916
spec 1217 252 1705
spec 6917 127 6918
spec 6891 112 6919
spec 6865 17 6920
spec 6826 1882 6921
spec 6802 5 6922
spec 6774 1 6923
mp 6764 6924 1705
mp 3010 6925 1705
mp 251 6926 1705
mp 6419 6763 6927
mp 6649 6709 6928
intro 6929
= 25 400
imp 6931 89
all 6932
imp 6933 89
imp 1814 89
imp 6935 6700
imp 121 6936
spec 210 5 1705
spec 6937 309 6938
= 330 6
imp 6940 89
all 6941
imp 6942 89
imp 6943 121
spec 896 5 1705
spec 6944 309 6945
mp 3010 6946 1705
mp 6934 6939 6947
mp 6634 6948 1705
mp 1445 6930 6949
mp 526 1705 6950
intro 6951
* 17 1509
s 6953
+ 6954 1
* 5735 127
s 6956
= 6955 6957
imp 6958 89
all 6959
imp 6960 89
* 1 6957
+ 6962 6953
= 252 6963
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
imp 6961 6968
imp 6969 89
subst 4644 5 309 1705 4646
* 3171 127
s 6972
= 1512 6973
imp 6974 89
all 6975
imp 6976 89
* 1 6973
+ 6978 1510
= 252 6979
imp 6980 89
all 6981
imp 6982 89
imp 6983 89
imp 6977 6984
imp 6985 89
* 1987 112
s 6987
= 7 6988
imp 6989 89
all 6990
imp 6991 89
* 1 6988
+ 6993 5
= 127 6994
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
imp 6992 6999
imp 7000 89
= 2349 6988
imp 7002 89
all 7003
imp 7004 89
+ 6993 309
= 127 7006
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
imp 7005 7011
imp 7012 89
* 3049 127
s 7014
= 2390 7015
imp 7016 89
all 7017
imp 7018 89
* 1 7015
+ 7020 400
= 252 7021
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
imp 7019 7026
imp 7027 89
= 7 7015
imp 7029 89
all 7030
imp 7031 89
+ 7020 5
= 252 7033
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
imp 7032 7038
imp 7039 89
= 309 1
imp 7040 7041
imp 7028 7042
* 3100 252
s 7044
= 169 7045
imp 7046 89
all 7047
imp 7048 89
* 1 7045
+ 7050 17
= 395 7051
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
imp 7049 7056
imp 7057 89
= 7 7045
imp 7059 89
all 7060
imp 7061 89
+ 7050 5
= 395 7063
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
imp 7062 7068
imp 7069 89
imp 7070 104
imp 7058 7071
all 7072
= 169 6715
imp 7074 89
all 7075
imp 7076 89
+ 6720 17
= 309 7078
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
imp 7077 7083
imp 7084 89
imp 6728 104
imp 7085 7086
all 7087
all 7088
= 400 664
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
imp 662 7094
imp 7095 89
= 400 676
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
imp 675 7101
imp 7102 89
imp 7103 104
imp 7096 7104
all 7105
all 7106
all 7107
spec 689 112 1705
spec 7108 17 7109
spec 7089 309 7110
spec 7073 395 7111
spec 7043 1 7112
* 1987 252
s 7114
= 2349 7115
imp 7116 89
all 7117
imp 7118 89
* 1 7115
+ 7120 309
= 395 7121
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
imp 7119 7126
imp 7127 89
= 2390 1987
imp 7129 89
all 7130
imp 7131 89
+ 3049 1
= 7133 3049
imp 7134 89
all 7135
imp 7136 89
* 3049 395
s 7138
= 7 7139
imp 7140 89
all 7141
imp 7142 89
* 1 7139
+ 7144 5
= 309 7145
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
imp 7143 7150
imp 7151 89
imp 7152 7040
imp 7137 7153
spec 6694 309 1705
spec 7154 395 7155
spec 92 1882 1705
mp 7132 7156 7157
mp 7128 7158 1705
mp 7013 7113 7159
= 169 1002
imp 7161 89
all 7162
imp 7163 89
* 1 1002
+ 7165 17
= 252 7166
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 7164 7171
imp 7172 89
subst 7173 5 309 1705 1705
mp 7001 7160 7174
subst 6986 395 1 7175 1705
subst 6970 309 5 6971 7176
mp 526 1705 7177
intro 7178
mp 6634 6952 7179
intro 7180
dne 7181
intro 7182
intro 7183
gen 7184
gen 7185
mp 5119 1705 7186
mp 6394 7187 1705
intro 7188
mp 6397 6632 7189
intro 7190
mp 6400 6571 7191
intro 7192
mp 6569 6570 7193
intro 7194
intro 7195
mp 6423 1705 1705
intro 7197
intro 7198
mp 6425 1705 7199
intro 7200
dne 7201
mp 6423 7196 7202
intro 7203
mp 6394 1705 1705
intro 7205
intro 7206
mp 6425 1705 7207
intro 7208
dne 7209
mp 6394 7204 7210
intro 7211
mp 6426 7212 1705
mp 6528 1705 7213
intro 7214
gen 7215
mp 6428 1705 7216
intro 7217
dne 7218
mp 6498 1705 7219
intro 7220
gen 7221
mp 6431 6471 7222
intro 7223
dne 7224
intro 7225
mp 435 1705 1705
intro 7227
intro 7228
mp 821 1705 7229
intro 7230
dne 7231
mp 435 7226 7232
intro 7233
mp 820 1705 1705
intro 7235
intro 7236
mp 821 1705 7237
intro 7238
dne 7239
mp 820 7234 7240
intro 7241
mp 822 1705 1705
intro 7243
intro 7244
mp 824 1705 7245
intro 7246
dne 7247
mp 822 7242 7248
intro 7249
mp 232 1705 1705
intro 7251
intro 7252
mp 824 1705 7253
intro 7254
dne 7255
mp 232 7250 7256
intro 7257
mp 825 7258 1705
mp 6406 1705 7259
intro 7260
gen 7261
mp 827 1705 7262
intro 7263
dne 7264
mp 6379 1705 7265
intro 7266
gen 7267
mp 830 1705 7268
intro 7269
dne 7270
intro 7271
gen 7272
gen 7273
gen 7274
mp 1249 6352 7275
intro 7276
* 329 309
s 7278
= 7 7279
imp 7280 89
all 7281
imp 7282 89
* 1 7279
+ 7284 5
= 400 7285
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
imp 7283 7290
imp 7291 89
imp 7292 89
all 7293
imp 1193 89
all 7295
imp 7296 89
= 1509 244
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
imp 242 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
all 7307
spec 746 395 1705
spec 7308 252 7309
spec 7297 5 7310
= 169 7279
imp 7312 89
all 7313
imp 7314 89
+ 7284 17
= 400 7316
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
imp 7315 7321
imp 7322 89
* 420 400
s 7324
= 7 7325
imp 7326 89
all 7327
imp 7328 89
* 1 7325
+ 7330 5
= 511 7331
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
imp 7329 7336
imp 7337 89
= 169 961
imp 7339 89
all 7340
imp 7341 89
* 1 961
+ 7343 17
= 395 7344
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
imp 7342 7349
imp 7350 89
= 7 961
imp 7352 89
all 7353
imp 7354 89
+ 7343 5
= 395 7356
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
imp 7355 7361
imp 7362 89
* 420 395
s 7364
= 169 7365
imp 7366 89
all 7367
imp 7368 89
* 1 7365
+ 7370 17
= 309 7371
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
imp 7369 7376
imp 7377 89
= 7 7365
imp 7379 89
all 7380
imp 7381 89
+ 7370 5
= 309 7383
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
imp 7382 7388
imp 7389 89
imp 7390 104
imp 7378 7391
* 531 309
s 7393
= 169 7394
imp 7395 89
all 7396
imp 7397 89
* 1 7394
+ 7399 17
= 400 7400
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
imp 7398 7405
imp 7406 89
= 7 7394
imp 7408 89
all 7409
imp 7410 89
+ 7399 5
= 400 7412
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
imp 7411 7417
imp 7418 89
imp 7419 104
imp 7407 7420
all 7421
* 329 400
s 7423
= 169 7424
imp 7425 89
all 7426
imp 7427 89
* 1 7424
+ 7429 17
= 511 7430
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
imp 7428 7435
imp 7436 89
= 7 7424
imp 7438 89
all 7439
imp 7440 89
+ 7429 5
= 511 7442
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
imp 7441 7447
imp 7448 89
imp 7449 104
imp 7437 7450
all 7451
all 7452
= 1509 664
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
imp 662 7458
imp 7459 89
= 1509 676
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
imp 675 7465
imp 7466 89
imp 7467 104
imp 7460 7468
all 7469
all 7470
all 7471
spec 689 252 1705
spec 7472 127 7473
spec 7453 17 7474
spec 7422 1 7475
spec 7392 5 7476
= 330 127
imp 7478 89
all 7479
imp 7480 89
= 563 252
imp 7482 89
all 7483
imp 7484 89
imp 7338 7390
imp 7485 7486
imp 399 6795
all 7488
spec 7489 17 1705
spec 7487 1 7490
mp 7481 7491 1705
mp 7292 7492 1705
mp 7363 7477 7493
mp 7351 7494 1705
subst 7338 1 5 7495 1705
mp 7323 1705 7496
intro 7497
gen 7498
mp 7294 7311 7499
intro 7500
dne 7501
intro 7502
intro 7503
intro 7504
gen 7505
gen 7506
gen 7507
gen 7508
gen 7509
gen 7510
gen 7511
mp 1218 7277 7512
intro 7513
imp 562 908
imp 308 7515
all 7516
+ 252 17
+ 7518 1
= 7519 5
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
imp 7517 7524
imp 7525 89
imp 7526 89
imp 308 7527
imp 7528 89
imp 7529 89
all 7530
+ 395 112
+ 7532 1
= 7533 5
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
imp 911 7538
imp 7539 89
imp 7540 89
imp 308 7541
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
spec 921 113 1705
spec 7546 5 7547
imp 1193 251
imp 510 7549
all 7550
all 7551
imp 7552 89
imp 1362 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
imp 1161 1132
imp 399 7562
all 7563
all 7564
imp 7565 89
all 7566
imp 1556 908
imp 308 7568
all 7569
imp 1193 1132
imp 510 7571
all 7572
all 7573
imp 7574 89
all 7575
imp 7576 89
imp 3403 7577
imp 7570 7578
imp 308 7579
= 1950 5
imp 7581 89
all 7582
imp 7583 89
imp 6794 1132
imp 1069 7585
all 7586
all 7587
imp 7588 89
all 7589
imp 7590 89
imp 7584 7591
imp 911 7592
imp 308 7593
all 7594
= 2056 5
imp 7596 89
all 7597
imp 7598 89
= 1747 1077
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
imp 1075 7604
imp 7605 89
imp 7606 1132
imp 1069 7607
all 7608
all 7609
imp 7610 89
all 7611
imp 7612 89
imp 7599 7613
imp 911 7614
imp 308 7615
all 7616
all 7617
spec 1145 127 1705
spec 7618 112 7619
spec 7595 17 7620
spec 7580 1 7621
mp 308 7622 1705
mp 7517 7623 1705
= 1501 7518
imp 7625 89
all 7626
imp 7627 89
= 1737 7532
imp 7629 89
all 7630
imp 7631 89
imp 7537 3403
imp 7632 7633
= 1950 17
imp 7635 89
all 7636
imp 7637 89
imp 108 7584
imp 7638 7639
all 7640
spec 125 127 1705
spec 7641 4803 7642
spec 7634 1 7643
= 4803 4803
spec 7626 5 1705
refl 4803
law 7647
mp 7645 7646 7648
intro 7649
mp 7628 7644 7650
mp 7523 7651 1705
mp 5490 7624 7652
imp 6794 251
imp 1445 7654
all 7655
all 7656
imp 7657 89
imp 3566 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
* 531 112
s 7667
= 563 7668
imp 7669 89
all 7670
imp 7671 89
* 1 7668
+ 7673 127
= 5 7674
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 7672 7679
imp 7680 89
= 127 6412
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
imp 6410 7686
imp 7687 89
= 112 6412
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
imp 6410 7693
imp 7694 89
imp 7688 7695
imp 510 7696
all 7697
all 7698
imp 7699 89
imp 7681 7700
imp 7701 89
imp 7702 89
all 7703
imp 1556 993
imp 308 7705
all 7706
imp 2289 1055
imp 308 7708
all 7709
* 748 127
s 7711
= 169 7712
imp 7713 89
all 7714
imp 7715 89
* 1 7712
+ 7717 17
= 5 7718
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
imp 7716 7723
imp 7724 89
= 252 1077
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
imp 1075 7730
imp 7731 89
imp 7732 1091
imp 1445 7733
all 7734
all 7735
imp 7736 89
imp 7725 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 451 7742
imp 7710 7743
imp 499 7744
imp 451 949
imp 308 7746
all 7747
= 5 7344
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
imp 7342 7753
imp 7754 89
= 395 1154
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
imp 1152 7760
imp 7761 89
= 112 1154
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
imp 1152 7767
imp 7768 89
imp 7762 7769
imp 1069 7770
all 7771
all 7772
imp 7773 89
imp 7755 7774
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
imp 562 7779
imp 7748 7780
imp 945 7781
all 7782
spec 1107 1 1705
spec 1106 5 7784
spec 7783 112 7785
spec 7745 17 7786
mp 387 7787 1705
mp 7707 7788 1705
= 7533 17
imp 7790 89
all 7791
imp 7792 89
= 113 7532
imp 7794 89
all 7795
imp 7796 89
+ 309 127
= 128 7798
imp 7799 89
all 7800
imp 7801 89
+ 7798 1
= 7803 5
imp 7804 89
all 7805
imp 7806 89
imp 7807 1117
imp 7802 7808
spec 5493 7518 5494
spec 7809 5 7810
+ 17 252
= 7812 7518
spec 7795 252 1705
spec 4755 252 4756
mp 7813 7814 7815
intro 7816
mp 7797 7811 7817
mp 7793 7818 1705
mp 117 7789 7819
= 2290 1884
imp 7821 89
all 7822
imp 7823 89
+ 1889 395
= 17 7825
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
imp 7824 7830
imp 7831 89
imp 6817 251
imp 1878 7833
all 7834
all 7835
imp 7836 89
imp 7832 7837
imp 7838 89
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
spec 7843 1 1705
imp 1193 7695
imp 510 7847
all 7848
all 7849
imp 7850 89
imp 7681 7851
imp 7852 89
spec 7661 17 1705
mp 7681 1705 1705
= 330 400
imp 7856 89
all 7857
imp 7858 89
= 252 6721
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
imp 6719 7864
imp 7865 89
= 127 6721
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 6719 7871
imp 7872 89
imp 7866 7873
imp 7859 7874
= 252 1154
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
imp 1152 7880
imp 7881 89
imp 7762 7882
imp 1878 7883
all 7884
spec 7885 5 1705
spec 7875 1 7886
mp 510 7887 1705
* 329 511
s 7889
= 7 7890
imp 7891 89
all 7892
imp 7893 89
* 1 7890
+ 7895 5
= 1509 7896
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
imp 7894 7901
imp 7902 89
imp 7903 7866
imp 7859 7904
imp 6817 7762
imp 1878 7906
all 7907
spec 7908 5 1705
spec 7905 1 7909
mp 510 7910 1705
mp 1193 7911 1705
mp 7688 7888 7912
intro 7913
intro 7914
gen 7915
gen 7916
mp 7850 7855 7917
intro 7918
mp 7853 7854 7919
intro 7920
mp 7663 7846 7921
intro 7922
intro 7923
mp 7699 1705 1705
intro 7925
intro 7926
mp 7701 1705 7927
intro 7928
dne 7929
mp 7699 7924 7930
intro 7931
intro 7855
intro 7933
mp 7701 1705 7934
intro 7935
dne 7936
mp 7681 7932 7937
intro 7938
mp 7702 7939 1705
mp 7845 1705 7940
intro 7941
gen 7942
mp 7704 7820 7943
intro 7944
dne 7945
mp 7666 1705 7946
intro 7947
gen 7948
mp 7567 7653 7949
intro 7950
dne 7951
intro 7952
mp 7523 1705 1705
intro 7954
intro 7955
mp 7525 1705 7956
intro 7957
dne 7958
mp 7523 7953 7959
intro 7960
mp 7517 1705 1705
intro 7962
intro 7963
mp 7525 1705 7964
intro 7965
dne 7966
mp 7517 7961 7967
intro 7968
mp 7526 1705 1705
intro 7970
intro 7971
mp 7528 1705 7972
intro 7973
dne 7974
mp 7526 7969 7975
intro 7976
mp 308 1705 1705
intro 7978
intro 7979
mp 7528 1705 7980
intro 7981
dne 7982
mp 308 7977 7983
intro 7984
mp 7529 7985 1705
mp 7561 1705 7986
intro 7987
gen 7988
mp 7531 7548 7989
intro 7990
dne 7991
gen 7992
gen 7993
gen 7994
gen 7995
mp 1178 7514 7996
intro 7997
imp 1161 7695
imp 2315 7999
all 8000
all 8001
imp 8002 89
all 8003
imp 8004 89
imp 451 8005
all 8006
= 25 17
imp 8008 89
all 8009
imp 8010 89
spec 8006 5 1705
spec 92 5 1705
mp 8011 8012 8013
intro 8014
= 169 420
imp 8016 89
all 8017
imp 8018 89
imp 8019 7999
all 8020
all 8021
imp 8022 89
all 8023
imp 8024 89
imp 1000 8025
imp 8006 8026
all 8027
= 2 17
imp 8029 89
all 8030
imp 8031 89
imp 236 1133
all 8033
all 8034
imp 8035 89
all 8036
imp 8037 89
imp 8032 8038
ind 8006
= 0 244
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
imp 242 8045
imp 8046 89
imp 6419 8047
imp 236 8048
all 8049
all 8050
spec 8036 0 1705
= 169 17
imp 8053 89
all 8054
imp 8055 89
spec 181 5 1705
= 330 0
imp 8058 89
all 8059
imp 8060 89
imp 97 6700
imp 8061 8062
= 563 17
imp 8064 89
all 8065
imp 8066 89
imp 108 1608
imp 8067 8068
all 8069
spec 125 6 1705
spec 8070 0 8071
spec 8063 5 8072
mp 236 8073 1705
spec 97 5 1705
mp 8032 8074 8075
mp 8056 8057 8076
intro 8077
dne 8078
intro 8079
intro 8080
gen 8081
gen 8082
mp 8051 8052 8083
intro 8084
intro 8085
mp 8039 8040 8086
mp 451 1705 1705
= 169 531
imp 8089 89
all 8090
imp 8091 89
imp 1193 1091
imp 8092 8093
all 8094
all 8095
imp 8096 89
all 8097
imp 8098 89
imp 6728 89
all 8100
imp 1161 89
all 8102
imp 8103 89
= 511 244
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
imp 242 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
all 8114
spec 746 252 1705
spec 8115 127 8116
spec 8104 5 8117
imp 6794 7769
imp 752 8119
all 8120
all 8121
imp 8122 89
all 8123
imp 8124 89
* 420 252
s 8126
= 169 8127
imp 8128 89
all 8129
imp 8130 89
* 1 8127
+ 8132 17
= 5 8133
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
imp 8131 8138
imp 8139 89
imp 7882 7769
imp 399 8141
all 8142
all 8143
imp 8144 89
imp 8140 8145
imp 8146 89
imp 8147 89
all 8148
= 59 395
imp 8150 89
all 8151
imp 8152 89
imp 1556 8153
imp 308 8154
all 8155
* 531 395
s 8157
= 169 8158
imp 8159 89
all 8160
imp 8161 89
* 1 8158
+ 8163 17
= 5 8164
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
imp 8162 8169
imp 8170 89
= 395 1186
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
imp 1184 8176
imp 8177 89
= 112 1186
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
imp 1184 8183
imp 8184 89
imp 8178 8185
imp 510 8186
all 8187
all 8188
imp 8189 89
imp 8171 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
imp 1556 8195
imp 8156 8196
imp 1487 8197
= 59 309
imp 8199 89
all 8200
imp 8201 89
imp 451 8202
imp 308 8203
all 8204
= 5 7316
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 7315 8210
imp 8211 89
= 309 6787
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
imp 6785 8217
imp 8218 89
= 112 6787
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
imp 6785 8224
imp 8225 89
imp 8219 8226
imp 1069 8227
all 8228
all 8229
imp 8230 89
imp 8212 8231
imp 8232 89
imp 8233 89
all 8234
imp 8235 89
imp 2289 8236
imp 8205 8237
imp 2330 8238
all 8239
= 400 1077
imp 8241 89
all 8242
imp 8243 89
imp 8244 89
imp 1075 8245
imp 8246 89
imp 8247 1091
imp 1069 8248
all 8249
all 8250
imp 8251 89
imp 1065 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 451 8257
imp 1058 8258
imp 499 8259
all 8260
all 8261
spec 1107 5 1705
spec 8262 112 8263
spec 8240 17 8264
spec 8198 1 8265
mp 945 8266 1705
imp 2348 8153
imp 308 8268
spec 8269 1 1705
mp 308 8270 1705
= 128 395
imp 8272 89
all 8273
imp 8274 89
imp 5490 108
imp 2046 8276
spec 124 112 6285
spec 8277 252 8278
mp 562 8279 1705
mp 8275 8280 1705
mp 2289 8271 8281
intro 8282
intro 8283
gen 8284
mp 952 8267 8285
= 1950 127
imp 8287 89
all 8288
imp 8289 89
imp 7599 108
imp 6934 8291
spec 124 395 6285
spec 8292 112 8293
* 420 309
s 8295
= 7 8296
imp 8297 89
all 8298
imp 8299 89
* 1 8296
+ 8301 5
= 400 8302
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
imp 8300 8307
imp 8308 89
imp 8309 2389
= 8 511
imp 8311 89
all 8312
imp 8313 89
imp 1193 8314
all 8315
= 8 1509
imp 8317 89
all 8318
imp 8319 89
imp 7304 8320
all 8321
all 8322
spec 1112 395 1705
spec 8323 252 8324
spec 8316 17 8325
spec 8310 1 8326
mp 6728 8327 1705
mp 2348 8294 8328
mp 8290 8329 1705
mp 562 8286 8330
imp 6817 8185
imp 4493 8332
all 8333
all 8334
imp 8335 89
all 8336
imp 8337 89
spec 8336 1 1705
= 5 252
imp 8340 89
= 330 309
imp 8342 89
all 8343
imp 8344 89
= 395 7442
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
imp 7441 8350
imp 8351 89
= 127 7442
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 7441 8357
imp 8358 89
imp 8352 8359
imp 8345 8360
= 252 6787
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
imp 6785 8366
imp 8367 89
imp 8219 8368
imp 1445 8369
all 8370
spec 8371 5 1705
spec 8361 1 8372
mp 399 8373 1705
* 329 1509
s 8375
= 7 8376
imp 8377 89
all 8378
imp 8379 89
* 1 8376
+ 8381 5
= 1747 8382
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 8380 8387
imp 8388 89
imp 8389 8352
imp 8345 8390
imp 6841 8219
imp 1445 8392
all 8393
spec 8394 5 1705
spec 8391 1 8395
mp 399 8396 1705
mp 6794 8397 1705
mp 7882 8374 8398
intro 8399
= 25 395
imp 8401 89
all 8402
imp 8403 89
spec 6937 252 6938
spec 6944 252 6945
mp 752 8406 1705
mp 8404 8405 8407
mp 8341 8408 1705
mp 399 8400 8409
mp 7769 1705 8410
intro 8411
* 6 400
s 8413
= 169 8414
imp 8415 89
all 8416
imp 8417 89
* 1 8414
+ 8419 17
= 127 8420
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
imp 8418 8425
imp 8426 89
subst 4644 5 252 1705 4646
* 748 511
s 8429
= 7 8430
imp 8431 89
all 8432
imp 8433 89
* 1 8430
+ 8435 5
= 1509 8436
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
imp 8434 8441
imp 8442 89
* 1882 400
s 8444
= 7 8445
imp 8446 89
all 8447
imp 8448 89
* 1 8445
+ 8450 5
= 127 8451
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
imp 8449 8456
imp 8457 89
= 563 8430
imp 8459 89
all 8460
imp 8461 89
+ 8435 127
= 1509 8463
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
imp 8462 8468
imp 8469 89
* 1882 1509
s 8471
= 1557 8472
imp 8473 89
all 8474
imp 8475 89
* 1 8472
+ 8477 252
= 1747 8478
imp 8479 89
all 8480
imp 8481 89
imp 8482 89
imp 8476 8483
imp 8484 89
= 7 8472
imp 8486 89
all 8487
imp 8488 89
+ 8477 5
= 1747 8490
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
imp 8489 8495
imp 8496 89
imp 8497 5264
imp 8485 8498
* 1987 1747
s 8500
= 169 8501
imp 8502 89
all 8503
imp 8504 89
* 1 8501
+ 8506 17
= 1967 8507
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
imp 8505 8512
imp 8513 89
= 7 8501
imp 8515 89
all 8516
imp 8517 89
+ 8506 5
= 1967 8519
imp 8520 89
all 8521
imp 8522 89
imp 8523 89
imp 8518 8524
imp 8525 89
imp 8526 104
imp 8514 8527
all 8528
* 329 1967
s 8530
= 169 8531
imp 8532 89
all 8533
imp 8534 89
* 1 8531
+ 8536 17
= 2068 8537
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
imp 8535 8542
imp 8543 89
= 7 8531
imp 8545 89
all 8546
imp 8547 89
+ 8536 5
= 2068 8549
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
imp 8548 8554
imp 8555 89
imp 8556 104
imp 8544 8557
all 8558
all 8559
= 2157 664
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
imp 662 8565
imp 8566 89
= 2157 676
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
imp 675 8572
imp 8573 89
imp 8574 104
imp 8567 8575
all 8576
all 8577
all 8578
spec 689 511 1705
spec 8579 400 8580
spec 8560 252 8581
spec 8529 112 8582
spec 8499 1 8583
mp 8470 8584 1705
mp 8443 8585 1705
subst 8458 112 1 8586 1705
intro 8587
* 6 1509
s 8589
= 169 8590
imp 8591 89
all 8592
imp 8593 89
* 1 8590
+ 8595 17
= 1747 8596
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
imp 8594 8601
imp 8602 89
= 1 395
refl 252
law 8605
subst 8604 252 5 8428 8606
subst 8603 5 252 8607 1705
mp 8443 8588 8608
subst 8427 252 5 8428 8609
mp 7769 1705 8610
intro 8611
mp 8341 8412 8612
intro 8613
dne 8614
intro 8615
intro 8616
gen 8617
gen 8618
mp 8122 8339 8619
intro 8620
intro 8621
mp 8144 1705 1705
intro 8623
intro 8624
mp 8146 1705 8625
intro 8626
dne 8627
mp 8144 8622 8628
intro 8629
mp 8140 1705 1705
intro 8631
intro 8632
mp 8146 1705 8633
intro 8634
dne 8635
mp 8140 8630 8636
intro 8637
mp 8147 8638 1705
mp 8338 1705 8639
intro 8640
gen 8641
mp 8149 8331 8642
intro 8643
dne 8644
mp 8125 1705 8645
intro 8646
gen 8647
mp 8101 8118 8648
intro 8649
dne 8650
mp 8099 1705 8651
intro 8652
gen 8653
mp 8004 8088 8654
intro 8655
dne 8656
intro 8657
= 25 168
imp 8659 89
all 8660
imp 8661 89
imp 186 108
imp 8662 8663
spec 124 193 6285
spec 8664 17 8665
spec 102 1 1705
mp 102 8666 8667
mp 1000 8668 1705
mp 451 8658 8669
intro 8670
intro 8671
gen 8672
mp 8028 8087 8673
mp 8007 8015 8674
intro 8675
intro 8676
intro 8677
gen 8678
gen 8679
gen 8680
gen 8681
mp 1146 7998 8682
intro 8683
mp 248 1705 1705
intro 8685
intro 8686
mp 250 1705 8687
intro 8688
dne 8689
+ 5 243
= 8691 127
spec 2044 243 1705
* 5 658
+ 17 8694
= 8695 1
= 1 252
refl 127
law 8698
subst 8697 127 244 1705 8699
= 25 42
spec 15 5 1705
spec 8701 243 8702
subst 8696 244 127 8700 8703
mp 8692 8693 8704
intro 8705
mp 2046 1705 8706
intro 8707
gen 8708
mp 247 8690 8709
intro 8710
dne 8711
intro 8712
gen 8713
gen 8714
gen 8715
gen 8716
mp 1113 8684 8717
intro 8718
* 6 252
s 8720
* 8721 1
* 8127 17
s 8723
= 8722 8724
imp 8725 89
all 8726
imp 8727 89
imp 5620 8728
all 8729
imp 8730 89
all 8731
imp 204 949
imp 308 8733
all 8734
* 6 395
s 8736
* 8737 1
* 6715 17
s 8739
= 8738 8740
imp 8741 89
all 8742
imp 8743 89
imp 1000 8744
all 8745
imp 8746 89
all 8747
imp 8748 89
imp 8735 8749
imp 945 8750
spec 1017 17 1705
spec 8751 5 8752
mp 499 8753 1705
mp 1058 8754 1705
= 330 8127
imp 8756 89
all 8757
imp 8758 89
+ 8132 112
= 5 8760
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
imp 8759 8765
imp 8766 89
imp 1161 7769
imp 399 8768
all 8769
all 8770
imp 8771 89
imp 8767 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
* 658 5
s 8778
* 657 252
+ 8780 17
* 8779 8781
+ 252 8782
= 8783 664
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
imp 662 8788
imp 8789 89
* 8158 112
s 8791
* 8157 309
+ 8793 127
* 8792 8794
+ 309 8795
= 8796 1077
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
imp 1075 8801
imp 8802 89
imp 1084 8803
imp 1069 8804
all 8805
all 8806
imp 8807 89
imp 8790 8808
imp 8809 89
s 643
* 237 127
+ 8812 5
* 8811 8813
+ 127 8814
spec 8775 8815 1705
= 25 657
imp 8817 89
all 8818
imp 8819 89
imp 121 6943
spec 175 5 1705
spec 8821 237 8822
= 128 657
imp 8824 89
all 8825
imp 8826 89
= 25 127
imp 8828 89
all 8829
imp 8830 89
= 113 252
imp 8832 89
all 8833
imp 8834 89
imp 5490 121
imp 8835 8836
spec 3547 112 3548
spec 8837 237 8838
mp 8831 8839 1705
+ 6595 1
= 8841 657
imp 8842 89
all 8843
imp 8844 89
= 128 6595
imp 8846 89
all 8847
imp 8848 89
* 51 252
= 1501 8850
imp 8851 89
all 8852
imp 8853 89
+ 8850 1
= 8855 5
imp 8856 89
all 8857
imp 8858 89
imp 8859 5490
imp 8854 8860
= 1737 17
imp 8862 89
all 8863
imp 8864 89
imp 108 3403
imp 8865 8866
all 8867
spec 125 112 1705
spec 8868 6572 8869
spec 8861 237 8870
= 112 6572
imp 5264 5490
spec 110 112 1705
spec 8873 6572 8874
= 1 6595
spec 56 112 1705
refl 6572
law 8878
subst 8876 6572 112 8877 8879
mp 8872 8875 8880
mp 8849 8871 8881
= 304 420
imp 8883 89
all 8884
imp 8885 89
= 8855 421
imp 8887 89
all 8888
imp 8889 89
imp 5490 8890
imp 8886 8891
= 304 531
imp 8893 89
all 8894
imp 8895 89
+ 6610 1
= 8897 532
imp 8898 89
all 8899
imp 8900 89
imp 108 8901
imp 8896 8902
all 8903
= 8897 148
imp 8905 89
all 8906
imp 8907 89
imp 108 8908
imp 499 8909
all 8910
all 8911
spec 157 51 1705
spec 8912 168 8913
spec 8904 112 8914
spec 8892 112 8915
spec 483 17 1705
mp 5874 8916 8917
spec 92 112 1705
mp 1941 8918 8919
mp 8845 8882 8920
mp 8827 8840 8921
mp 8820 8823 8922
mp 662 1705 8923
* 1 8813
+ 8925 127
* 8926 238
+ 8927 5
= 8815 8928
spec 8785 8926 1705
s 1032
* 8931 8781
+ 252 8932
* 1 8781
+ 8934 252
* 8935 658
+ 8936 17
= 8933 8937
* 8127 1
s 8939
* 8126 395
+ 8941 5
* 8940 8942
+ 395 8943
* 1 8942
+ 8945 395
* 8946 8127
+ 8947 5
= 8944 8948
all 8949
* 8158 1
s 8951
* 8157 17
+ 8953 5
* 8952 8954
+ 17 8955
* 1 8954
+ 8957 17
* 8958 8158
+ 8959 5
= 8956 8960
all 8961
all 8962
spec 1030 237 1705
spec 8963 127 8964
spec 8950 5 8965
spec 8938 1 8966
mp 8929 8930 8967
intro 8968
mp 8787 8924 8969
intro 8970
mp 8790 1705 8971
* 1071 1
= 8973 8795
imp 8974 89
all 8975
imp 8976 89
* 7279 1
= 8978 5
imp 8979 89
all 8980
imp 8981 89
+ 400 5
= 8983 7316
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
imp 7315 8988
imp 8989 89
imp 8982 8990
imp 7323 8991
+ 8941 112
* 8724 8993
= 169 7325
imp 8995 89
all 8996
imp 8997 89
+ 7330 17
= 511 8999
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
imp 8998 9004
imp 9005 89
* 7325 1
= 9007 5
imp 9008 89
all 9009
imp 9010 89
+ 511 5
= 9012 8999
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
imp 8998 9017
imp 9018 89
imp 9011 9019
imp 9006 9020
all 9021
= 169 7890
imp 9023 89
all 9024
imp 9025 89
+ 7895 17
= 1509 9027
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
imp 9026 9032
imp 9033 89
* 7890 1
= 9035 5
imp 9036 89
all 9037
imp 9038 89
+ 1509 5
= 9040 9027
imp 9041 89
all 9042
imp 9043 89
imp 9044 89
imp 9026 9045
imp 9046 89
imp 9039 9047
imp 9034 9048
all 9049
all 9050
= 1747 664
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
imp 662 9056
imp 9057 89
+ 1747 5
= 9059 664
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
imp 662 9064
imp 9065 89
imp 1036 9066
imp 9058 9067
all 9068
all 9069
all 9070
spec 1050 395 1705
spec 9071 252 9072
spec 9051 5 9073
spec 9022 1 9074
spec 8992 8994 9075
mp 1084 9076 1705
= 8973 8792
imp 9078 89
all 9079
imp 9080 89
* 748 309
s 9082
* 9083 127
s 9084
= 8978 9085
imp 9086 89
all 9087
imp 9088 89
* 9085 5
= 8978 9090
imp 9091 89
all 9092
imp 9093 89
imp 9089 9094
= 9007 17
imp 9096 89
all 9097
imp 9098 89
= 9007 69
imp 9100 89
all 9101
imp 9102 89
imp 9099 9103
all 9104
spec 893 8721 1705
spec 9105 8724 9106
spec 9095 8993 9107
* 6 309
s 9109
* 9110 1
= 9111 9085
imp 9112 89
all 9113
imp 9114 89
imp 3408 9115
spec 9116 5 1705
mp 1069 9117 1705
mp 9081 9108 9118
mp 8977 9077 9119
intro 9120
intro 9121
gen 9122
gen 9123
mp 8807 8972 9124
intro 9125
mp 8810 8816 9126
intro 9127
mp 8777 1705 9128
intro 9129
gen 9130
mp 8732 8755 9131
intro 9132
dne 9133
intro 9134
intro 9135
intro 9136
gen 9137
gen 9138
gen 9139
gen 9140
mp 1108 8719 9141
intro 9142
mp 662 1705 1705
intro 9144
intro 9145
mp 670 1705 9146
intro 9147
dne 9148
mp 662 1705 9149
mp 668 1705 1705
intro 9151
intro 9152
mp 670 1705 9153
intro 9154
dne 9155
+ 395 17
= 9157 8760
imp 9158 89
all 9159
imp 9160 89
= 8939 17
imp 9162 89
all 9163
+ 309 112
+ 8163 127
= 9165 9166
imp 9167 89
all 9168
imp 9169 89
* 8 8127
+ 9171 112
= 9157 9172
spec 9168 8 1705
* 18 8158
+ 9175 127
= 4754 9176
* 5 8127
+ 9178 112
= 1 309
refl 395
law 9181
subst 9180 395 9179 1705 9182
* 17 8158
+ 9184 127
+ 9185 1
= 9186 9176
* 8158 5
= 1 9188
refl 8939
law 9190
subst 9189 8939 17 1705 9191
subst 5267 17 8939 9192 5275
+ 9185 9188
= 9194 1
* 127 252
* 1 9196
* 5 9196
+ 253 112
+ 9198 9199
+ 5 9200
+ 2991 9201
+ 9197 9202
+ 1 9203
= 1 9176
= 9176 1
+ 9198 253
+ 5 9207
+ 2991 9208
+ 9197 9209
+ 1 9210
+ 9211 112
* 252 395
* 5 9213
* 17 9213
+ 9215 5265
+ 17 9216
+ 691 9217
+ 9214 9218
+ 5 9219
+ 9220 127
= 9221 1
+ 9210 112
+ 1 9223
+ 9219 127
+ 5 9225
= 9226 8
= 9225 1
+ 9209 112
+ 9197 9229
+ 9218 127
+ 9214 9231
+ 9214 1
= 9232 9233
= 9231 1
+ 9208 112
+ 2991 9236
+ 9217 127
+ 691 9238
= 9239 2967
= 9238 1
+ 9207 112
+ 5 9242
+ 9216 127
+ 17 9244
= 9245 25
+ 9216 1
+ 5265 1
+ 9215 9248
= 9247 9249
* 395 309
* 112 9251
+ 9252 5
+ 9253 1
+ 9252 8
= 9254 9255
all 9256
spec 23 9198 1705
spec 9257 253 9258
spec 9250 112 9259
refl 9243
law 9261
subst 9246 9242 9200 9260 9262
+ 9217 1
+ 17 9247
= 9264 9265
+ 112 8
= 159 9267
all 9268
spec 23 5 1705
spec 9269 9207 9270
spec 9266 112 9271
subst 9241 9243 9201 9263 9272
refl 9237
law 9274
subst 9240 9236 9201 9273 9275
+ 9218 1
+ 691 9264
= 9277 9278
+ 2972 5
+ 9280 1
+ 2972 8
= 9281 9282
all 9283
spec 23 2991 1705
spec 9284 9208 9285
spec 9279 112 9286
subst 9235 9237 9202 9276 9287
refl 9230
law 9289
subst 9234 9229 9202 9288 9290
+ 9219 1
+ 9214 9277
= 9292 9293
* 17 9251
+ 9295 5
+ 9296 1
+ 9295 8
= 9297 9298
all 9299
spec 23 9197 1705
spec 9300 9209 9301
spec 9294 112 9302
subst 9228 9230 9203 9291 9303
refl 9224
law 9305
subst 9227 9223 9203 9304 9306
+ 9220 1
+ 5 9292
= 9308 9309
spec 23 1 1705
spec 22 9210 9311
spec 9310 112 9312
subst 9222 9224 9204 9307 9313
= 9176 2238
= 9175 1
+ 9196 252
+ 51 9317
* 13 9318
+ 5 17
+ 9213 395
+ 51 9321
* 9320 9322
= 9323 1
+ 9197 2991
+ 1 9325
+ 9326 9208
+ 9214 691
+ 5 9328
+ 9329 9217
= 9330 1
+ 9325 9208
+ 1 9332
+ 9328 9217
+ 5 9334
= 9335 8
+ 9328 1
+ 9214 2967
= 9337 9338
spec 9300 2991 9301
spec 9339 9208 9340
refl 9333
law 9342
subst 9336 9332 9210 9341 9343
+ 9329 1
+ 5 9337
= 9345 9346
spec 22 9325 9311
spec 9347 9208 9348
subst 9331 9333 9211 9344 9349
* 1 9318
* 5 9318
+ 9351 9352
* 5 9322
* 17 9322
+ 9354 9355
= 9356 1
+ 9326 9352
+ 9329 9355
= 9359 9345
= 9355 1
* 5 51
* 5 9317
+ 9362 9363
* 17 51
* 17 9321
+ 9365 9366
= 9367 1
+ 5 9363
+ 17 9366
= 9370 25
+ 9213 1
* 17 9372
+ 9215 70
= 9373 9374
* 112 8
+ 148 882
= 9376 9377
all 9378
spec 74 5 1705
spec 9379 9196 9380
spec 9375 252 9381
refl 9369
law 9383
subst 9371 9363 9207 9382 9384
+ 1 9366
= 9367 9386
refl 9364
law 9388
subst 9387 9362 5 4440 9389
subst 9368 9369 9208 9385 9390
* 17 304
+ 9365 70
= 9392 9393
spec 9379 51 9380
spec 9394 9317 9395
subst 9361 9364 9208 9391 9396
refl 9358
law 9398
subst 9360 9352 9208 9397 9399
+ 1 9355
= 9356 9401
= 9354 1
* 1 9317
+ 52 9404
* 5 9321
+ 9362 9406
= 9407 1
+ 1 9404
+ 5 9406
= 9410 8
* 5 9372
+ 9214 59
= 9412 9413
spec 74 1 1705
spec 73 9196 9415
spec 9414 252 9416
refl 9409
law 9418
subst 9411 9404 9325 9417 9419
+ 1 9406
= 9407 9421
spec 53 1 1705
refl 9405
law 9424
subst 9422 52 1 9423 9425
subst 9408 9409 9326 9420 9426
* 5 304
+ 9362 59
= 9428 9429
spec 73 51 9415
spec 9430 9317 9431
subst 9403 9405 9326 9427 9432
refl 9353
law 9434
subst 9402 9351 9326 9433 9435
subst 9357 9358 9327 9400 9436
* 9320 1
+ 59 70
= 9438 9439
spec 80 1 1705
spec 79 5 9441
spec 9440 9318 9442
subst 9324 9353 9327 9437 9443
subst 9324 9327 9211 9350 9444
* 13 8127
* 9320 8158
= 9447 9438
= 8158 1
+ 9317 51
+ 9321 51
= 9451 1
+ 51 252
+ 9196 9453
+ 9213 304
+ 51 9372
= 9455 9456
+ 9251 8
+ 9251 1
+ 5 9459
= 9458 9460
all 9461
spec 34 9196 1705
spec 9462 51 9463
spec 9457 252 9464
+ 9196 1840
+ 9213 1910
= 9467 9372
+ 1 395
= 1737 9469
spec 15 252 1705
spec 9470 51 9471
refl 9466
law 9473
subst 9468 1840 9453 9472 9474
+ 9321 1
+ 9213 1737
= 9476 9477
+ 9251 5
+ 9479 1
= 9480 9458
all 9481
spec 23 9196 1705
spec 9482 252 9483
spec 9478 51 9484
subst 9452 9466 9454 9475 9485
subst 9452 9454 9318 9465 9486
s 9317
= 1 9451
+ 9317 0
s 9490
+ 9321 0
s 9492
= 9493 193
add0 9317
law 9495
refl 9491
law 9497
subst 9494 9490 9317 9496 9498
addS 9317 0
law 9500
subst 9452 9491 9488 9499 9501
refl 9450
law 9503
subst 9489 9450 9488 9502 9504
= 8158 193
= 8157 1
* 4781 252
* 9453 395
= 9509 1
+ 252 9196
spec 9470 9196 9471
+ 8850 9196
* 51 395
+ 9514 9213
+ 1 9213
= 9515 9516
spec 56 252 1705
refl 9513
law 9519
subst 9517 8850 252 9518 9520
* 9453 1
+ 55 3859
= 9522 9523
+ 51 5
* 9525 1
+ 55 59
= 9526 9527
all 9528
spec 80 51 1705
spec 9529 127 9530
spec 9524 252 9531
subst 9510 9513 9511 9521 9532
subst 9510 9511 9317 9512 9533
= 8157 4525
= 531 1
= 1840 1
= 4365 193
add0 127
law 9539
refl 2249
law 9541
subst 9538 2248 127 9540 9542
addS 127 0
law 9544
subst 9537 2249 420 9543 9545
refl 1651
law 9547
subst 2686 1651 420 9546 9548
subst 9536 1651 4781 4796 9549
refl 8126
law 9551
subst 9535 420 4781 9550 9552
subst 9507 9508 9317 9534 9553
refl 8127
law 9555
subst 9506 8126 9317 9554 9556
subst 9449 9488 9450 9505 9557
subst 9449 9450 9318 9487 9558
refl 9446
law 9560
subst 9448 8127 9318 9559 9561
= 9175 8163
spec 8701 1 8702
refl 9171
law 9565
subst 9563 8 13 9564 9566
subst 9316 9446 9319 9562 9567
subst 9316 9319 9211 9445 9568
refl 9172
law 9570
subst 9315 9171 9211 9569 9571
subst 9206 9212 9204 9314 9572
subst 9205 9172 9204 9573 9571
+ 9201 9326
+ 5265 127
+ 9215 9576
+ 17 9577
+ 9578 9329
= 9579 1
+ 2991 9200
+ 9197 9581
+ 1 9582
+ 5 9583
+ 691 9577
+ 9214 9585
+ 5 9586
+ 17 9587
= 9588 1
+ 5 9582
+ 1 9590
+ 17 9586
+ 5 9592
= 9593 8
= 9592 1
+ 5 9581
+ 9197 9596
+ 17 9585
+ 9214 9598
= 9599 9233
+ 17 2967
+ 691 25
= 9601 9602
+ 5 113
= 9267 9604
all 9605
spec 34 5 1705
spec 9606 2991 9607
spec 9603 9200 9608
refl 9597
law 9610
subst 9600 9596 9202 9609 9611
+ 17 9233
+ 9214 25
= 9613 9614
spec 9606 9197 9607
spec 9615 9581 9616
subst 9595 9597 9203 9612 9617
refl 9591
law 9619
subst 9594 9590 9203 9618 9620
spec 9606 1 9607
spec 32 9582 9622
subst 9589 9591 9204 9621 9623
+ 9200 9326
+ 5 9625
+ 9577 9329
+ 17 9627
= 9628 25
= 9627 1
+ 2991 9199
+ 9197 9631
+ 1 9632
+ 9198 9633
+ 691 9576
+ 9214 9635
+ 5 9636
+ 9215 9637
= 9638 1
+ 9198 9632
+ 1 9640
+ 9215 9636
+ 5 9642
= 9643 8
= 9642 1
+ 9198 9631
+ 9197 9646
+ 9215 9635
+ 9214 9648
= 9649 9233
+ 9215 2967
+ 9215 1
+ 691 9652
= 9651 9653
+ 9252 1
+ 5 9655
= 9255 9656
all 9657
spec 34 9198 1705
spec 9658 2991 9659
spec 9654 9199 9660
refl 9647
law 9662
subst 9650 9646 9581 9661 9663
+ 9215 9233
+ 9214 9652
= 9665 9666
spec 9658 9197 9659
spec 9667 9631 9668
subst 9645 9647 9582 9664 9669
refl 9641
law 9671
subst 9644 9640 9582 9670 9672
+ 9215 8
+ 5 9652
= 9674 9675
spec 9658 1 9659
spec 9676 9632 9677
subst 9639 9641 9583 9673 9678
+ 9199 9326
+ 9198 9680
+ 9576 9329
+ 9215 9682
= 9683 9652
= 9682 1
+ 2991 112
+ 9197 9686
+ 1 9687
+ 253 9688
+ 691 127
+ 9214 9690
+ 5 9691
+ 5265 9692
= 9693 1
+ 253 9687
+ 1 9695
+ 5265 9691
+ 5 9697
= 9698 8
= 9697 1
+ 253 9686
+ 9197 9701
+ 5265 9690
+ 9214 9703
= 9704 9233
+ 5265 2967
+ 691 9248
= 9706 9707
+ 5417 8
+ 5417 1
+ 5 9710
= 9709 9711
all 9712
spec 34 253 1705
spec 9713 2991 9714
spec 9708 112 9715
refl 9702
law 9717
subst 9705 9701 9631 9716 9718
+ 5265 9233
+ 9214 9248
= 9720 9721
spec 9713 9197 9714
spec 9722 9686 9723
subst 9700 9702 9632 9719 9724
refl 9696
law 9726
subst 9699 9695 9632 9725 9727
+ 5265 8
+ 5 9248
= 9729 9730
spec 9713 1 9714
spec 9731 9687 9732
subst 9694 9696 9633 9728 9733
+ 112 9326
+ 253 9735
+ 127 9329
+ 5265 9737
= 9738 9248
= 9737 1
+ 112 9325
+ 1 9741
+ 127 9328
+ 5 9743
= 9744 8
= 9743 1
+ 112 2991
+ 9197 9747
+ 127 691
+ 9214 9749
= 9750 9233
spec 2239 2991 2240
refl 9748
law 9753
subst 9751 9747 9686 9752 9754
+ 127 9233
+ 9214 128
= 9756 9757
+ 252 8
+ 5 1501
= 9759 9760
all 9761
spec 34 112 1705
spec 9762 9197 9763
spec 9758 2991 9764
subst 9746 9748 9687 9755 9765
refl 9742
law 9767
subst 9745 9741 9687 9766 9768
spec 9762 1 9763
spec 4788 9325 9770
subst 9740 9742 9688 9769 9771
refl 9736
law 9773
subst 9739 9735 9688 9772 9774
+ 9576 1
+ 5265 128
= 9776 9777
+ 5417 5
+ 9779 1
= 9780 9709
all 9781
spec 23 253 1705
spec 9782 112 9783
spec 9778 9326 9784
subst 9685 9736 9689 9775 9785
subst 9685 9689 9633 9734 9786
refl 9681
law 9788
subst 9684 9680 9633 9787 9789
+ 9577 1
+ 9215 9776
= 9791 9792
spec 9257 9199 9258
spec 9793 9326 9794
subst 9630 9681 9634 9790 9795
subst 9630 9634 9583 9679 9796
refl 9626
law 9798
subst 9629 9625 9583 9797 9799
+ 9578 1
+ 17 9791
= 9801 9802
spec 9269 9200 9270
spec 9803 9326 9804
subst 9580 9626 9584 9800 9805
subst 9580 9584 9204 9624 9806
+ 9201 8939
+ 9578 9188
= 9809 9801
= 9188 1
* 9318 1
* 9322 5
= 9813 1
* 9317 1
+ 55 9815
* 9321 5
+ 218 9817
= 9818 1
+ 1 9815
+ 5 9817
= 9821 8
= 9817 1
* 9196 1
+ 9824 3859
* 9213 5
* 395 5
+ 9826 9827
= 9828 1
+ 9197 3859
+ 9214 9827
= 9831 9233
* 395 1
= 9833 4525
spec 66 252 1705
spec 9834 1 9835
refl 9830
law 9837
subst 9832 3859 2991 9836 9838
+ 1 9827
= 9828 9840
= 9826 1
* 127 2991
* 252 691
= 9844 1
* 4662 252
* 253 1
* 5 3859
= 9847 9848
spec 85 127 4658
spec 9849 252 9850
* 3854 252
* 4673 395
= 9853 4525
= 3859 2991
spec 66 127 1705
spec 9855 1 9856
refl 9852
law 9858
subst 9854 3854 4662 9857 9859
= 1 9853
* 9827 1
* 395 59
= 9862 9863
all 9864
spec 86 127 1705
spec 9865 1 9866
spec 4676 252 9867
subst 9861 9852 9843 9868 9859
subst 9845 9852 9846 9860 9869
subst 9845 9846 9197 9851 9870
* 127 3859
* 252 9827
= 9873 3859
refl 9872
law 9875
subst 9874 3859 2991 9836 9876
* 9213 1
* 252 9833
= 9878 9879
spec 9865 252 9866
spec 9880 1 9881
subst 9842 9872 9843 9877 9882
subst 9842 9843 9197 9871 9883
refl 9825
law 9885
subst 9841 9824 9197 9884 9886
subst 9829 9830 9325 9839 9887
* 9321 1
+ 9878 9833
= 9889 9890
* 9479 1
* 9251 1
+ 9893 59
= 9892 9894
all 9895
spec 80 9196 1705
spec 9896 252 9897
spec 9891 1 9898
subst 9823 9825 9325 9888 9899
refl 9820
law 9901
subst 9822 9815 9325 9900 9902
+ 1 9817
= 9818 9904
spec 56 1 1705
refl 9816
law 9907
subst 9905 55 1 9906 9908
subst 9819 9820 9326 9903 9909
* 9322 1
+ 55 9889
= 9911 9912
spec 9529 9317 9530
spec 9913 1 9914
subst 9814 9816 9326 9910 9915
= 9188 64
subst 9917 8127 9318 9559 9191
subst 9811 9812 9326 9916 9918
refl 9808
law 9920
subst 9810 8939 9326 9919 9921
+ 1 9188
= 9194 9923
= 9185 1
= 9185 2238
= 9184 1
= 9184 70
refl 9178
law 9929
subst 9928 8127 9318 9559 9930
subst 9927 9352 9208 9397 9931
refl 9179
law 9933
subst 9926 9178 9208 9932 9934
subst 9925 9236 9201 9273 9935
+ 9179 8939
refl 9937
law 9938
subst 9924 9179 9201 9936 9939
subst 9195 9808 9575 9922 9940
subst 9195 9575 9204 9807 9941
subst 9195 9204 9172 9574 9942
subst 9187 8939 17 9193 9943
subst 9177 9179 395 9183 9944
mp 9173 9174 9945
intro 9946
mp 9170 1705 9947
intro 9948
gen 9949
mp 9164 1705 9950
intro 9951
dne 9952
mp 9161 1705 9953
intro 9954
gen 9955
mp 667 9156 9956
intro 9957
dne 9958
mp 1041 9150 9959
intro 9960
intro 9961
intro 9962
gen 9963
gen 9964
gen 9965
gen 9966
gen 9967
mp 1051 9143 9968
intro 9969
+ 4361 17
* 422 9971
+ 112 9972
= 9973 1
* 1 355
* 17 112
* 1 9976
* 112 112
* 17 9978
* 1 9979
+ 17 9976
+ 5 9981
+ 9980 9982
+ 9977 9983
+ 9975 9984
+ 64 9985
* 5 9971
+ 9987 112
* 9988 420
+ 9989 17
= 1 9990
= 9990 1
+ 9980 9981
+ 9977 9993
+ 9975 9994
+ 64 9995
+ 9996 5
* 5 6445
* 112 127
* 5 9999
* 127 127
* 112 10001
* 5 10002
+ 112 9999
+ 10003 10004
+ 10000 10005
+ 9998 10006
+ 1307 10007
+ 10008 17
= 10009 1
+ 9995 5
+ 64 10011
+ 10007 17
+ 1307 10013
+ 1307 1
= 10014 10015
= 10013 1
+ 9994 5
+ 9975 10018
+ 10006 17
+ 9998 10020
+ 9998 1
= 10021 10022
= 10020 1
+ 9993 5
+ 9977 10025
+ 10005 17
+ 10000 10027
+ 10000 1
= 10028 10029
= 10027 1
+ 9981 5
+ 9980 10032
+ 10004 17
+ 10003 10034
+ 10003 1
= 10035 10036
= 10034 1
+ 5 9976
+ 17 10039
+ 112 25
+ 17 113
= 10041 10042
spec 4789 5 4790
spec 10043 9976 10044
+ 9976 5
+ 17 10046
+ 9999 17
+ 112 10048
= 10049 113
+ 9999 1
+ 1 9999
= 10051 10052
spec 15 9976 1705
spec 10053 5 10054
refl 10047
law 10056
subst 10050 10046 10039 10055 10057
+ 10004 1
+ 112 10051
= 10059 10060
spec 4806 9976 4807
spec 10061 5 10062
subst 10038 10047 10040 10058 10063
subst 10038 10040 9982 10045 10064
refl 10033
law 10066
subst 10037 10032 9982 10065 10067
+ 10005 1
+ 10003 10059
= 10069 10070
* 252 252
* 127 10072
* 17 10073
+ 10074 5
+ 10075 1
+ 10074 8
= 10076 10077
all 10078
spec 23 9980 1705
spec 10079 9981 10080
spec 10071 5 10081
subst 10031 10033 9983 10068 10082
refl 10026
law 10084
subst 10030 10025 9983 10083 10085
+ 10006 1
+ 10000 10069
= 10087 10088
* 17 9196
+ 10090 5
+ 10091 1
+ 10090 8
= 10092 10093
all 10094
spec 23 9977 1705
spec 10095 9993 10096
spec 10089 5 10097
subst 10024 10026 9984 10086 10098
refl 10019
law 10100
subst 10023 10018 9984 10099 10101
+ 10007 1
+ 9998 10087
= 10103 10104
* 17 1219
+ 10106 5
+ 10107 1
+ 10106 8
= 10108 10109
all 10110
spec 23 9975 1705
spec 10111 9994 10112
spec 10105 5 10113
subst 10017 10019 9985 10102 10114
refl 10012
law 10116
subst 10016 10011 9985 10115 10117
+ 10008 1
+ 1307 10103
= 10119 10120
+ 10046 1
+ 9976 8
= 10122 10123
all 10124
spec 23 64 1705
spec 10125 9995 10126
spec 10121 5 10127
subst 10010 10012 9986 10118 10128
= 9990 42
= 9989 1
+ 9977 17
+ 64 10132
* 10133 2236
+ 10000 112
+ 1307 10135
* 10136 4781
= 10137 1
+ 64 9975
+ 10139 9994
+ 1307 9998
+ 10141 1
+ 1307 10022
= 10142 10143
spec 10125 9975 10126
spec 10144 9994 10145
* 64 2236
* 10132 2236
+ 10147 10148
* 1307 4781
* 10135 4781
+ 10150 10151
= 10152 1
+ 10139 10148
+ 10141 10151
= 10155 10142
= 10151 1
+ 9977 9980
+ 10158 9981
+ 10000 10003
+ 10160 1
+ 10000 10036
= 10161 10162
spec 10095 9980 10096
spec 10163 9981 10164
* 9977 2236
* 17 2236
+ 10166 10167
* 10000 4781
* 112 4781
+ 10169 10170
= 10171 1
+ 10158 10167
+ 10160 10170
= 10174 10161
= 10170 1
+ 9365 9976
* 112 51
+ 10178 9999
= 10179 10052
spec 53 17 1705
refl 10177
law 10182
subst 10180 9365 17 10181 10183
* 112 304
+ 10178 882
= 10185 10186
* 127 8
+ 3929 3854
= 10188 10189
all 10190
spec 74 17 1705
spec 10191 51 10192
spec 10187 112 10193
subst 10176 10177 9981 10184 10194
refl 10173
law 10196
subst 10175 10167 9981 10195 10197
+ 1 10170
= 10171 10199
= 10169 1
* 9977 51
* 9977 112
+ 10202 10203
* 10000 51
* 10000 127
+ 10205 10206
= 10207 1
+ 9977 10203
+ 10000 10206
= 10210 10029
= 10206 1
* 9976 112
* 1 10213
* 9999 127
* 5 10215
= 10216 59
* 9999 1
* 112 3854
= 10218 10219
all 4672
spec 86 17 1705
spec 10221 112 10222
spec 10220 112 10223
refl 10214
law 10225
subst 10217 10213 9979 10224 10226
* 10000 1
* 5 10218
= 10228 10229
spec 85 9976 4658
spec 10230 112 10231
subst 10212 10214 9980 10227 10232
refl 10209
law 10234
subst 10211 10203 9980 10233 10235
+ 1 10206
= 10207 10237
spec 53 9977 1705
refl 10204
law 10240
subst 10238 10202 9977 10239 10241
subst 10208 10209 10158 10236 10242
* 10000 304
+ 10205 10228
= 10244 10245
* 10090 8
* 10090 5
* 10090 1
+ 10248 10249
= 10247 10250
all 10251
spec 74 9977 1705
spec 10252 51 10253
spec 10246 112 10254
subst 10201 10204 10158 10243 10255
refl 10168
law 10257
subst 10200 10166 10158 10256 10258
subst 10172 10173 10159 10198 10259
* 10135 1
+ 10228 882
= 10261 10262
* 10091 1
+ 10249 59
= 10264 10265
all 10266
spec 80 9977 1705
spec 10267 17 10268
spec 10263 2236 10269
subst 10157 10168 10159 10260 10270
subst 10157 10159 9994 10165 10271
refl 10154
law 10273
subst 10156 10148 9994 10272 10274
+ 1 10151
= 10152 10276
= 10150 1
* 64 51
* 64 112
+ 10279 10280
* 1307 51
* 1307 127
+ 10282 10283
= 10284 1
+ 64 10280
+ 1307 10283
= 10287 10015
* 1307 1
* 5 70
= 10289 10290
spec 85 5 4658
spec 10291 112 10292
refl 10286
law 10294
subst 10288 10280 9975 10293 10295
+ 1 10283
= 10284 10297
spec 53 64 1705
refl 10281
law 10300
subst 10298 10279 64 10299 10301
subst 10285 10286 10139 10296 10302
* 1307 304
+ 10282 10289
= 10304 10305
* 9976 8
* 9976 5
* 9976 1
+ 10308 10309
= 10307 10310
all 10311
spec 74 64 1705
spec 10312 51 10313
spec 10306 112 10314
subst 10278 10281 10139 10303 10315
refl 10149
law 10317
subst 10277 10147 10139 10316 10318
subst 10153 10154 10140 10275 10319
* 10136 1
+ 10289 10261
= 10321 10322
* 10046 1
+ 10309 59
= 10324 10325
all 10326
spec 80 64 1705
spec 10327 10132 10328
spec 10323 2236 10329
subst 10138 10149 10140 10320 10330
subst 10138 10140 9996 10146 10331
* 10133 329
* 10136 420
= 10334 10321
refl 10333
law 10336
subst 10335 329 2236 2260 10337
* 1 420
= 9989 10339
= 9988 1
+ 64 9977
+ 10342 17
+ 1307 10000
+ 10344 1
+ 1307 10029
= 10345 10346
spec 10125 9977 10126
spec 10347 17 10348
= 9988 4754
= 9987 1
* 1 10039
* 5 25
+ 1307 59
= 10353 10354
spec 73 5 9415
spec 10355 9976 10356
= 9987 59
= 9971 1
= 9971 42
spec 4663 17 4664
refl 1020
law 10362
subst 10360 934 9976 10361 10363
subst 10359 10046 10039 10055 10364
refl 1023
law 10366
subst 10358 1020 10039 10365 10367
subst 10351 10352 10342 10357 10368
refl 1024
law 10370
subst 10350 1023 10342 10369 10371
subst 10341 10343 10133 10349 10372
refl 1025
law 10374
subst 10340 1024 10133 10373 10375
subst 10131 10333 10134 10338 10376
subst 10131 10134 9996 10332 10377
refl 1026
law 10379
subst 10130 1025 9996 10378 10380
subst 9992 9997 9986 10129 10381
subst 9991 1026 9986 10382 10380
+ 9980 10039
+ 9977 10384
+ 9975 10385
+ 64 10386
+ 17 10387
+ 17 9999
+ 10003 10389
+ 10000 10390
+ 9998 10391
+ 1307 10392
+ 112 10393
= 10394 1
+ 17 10386
+ 64 10396
+ 112 10392
+ 1307 10398
= 10399 10015
= 10398 1
+ 17 10385
+ 9975 10402
+ 112 10391
+ 9998 10404
= 10405 10022
= 10404 1
+ 17 10384
+ 9977 10408
+ 112 10390
+ 10000 10410
= 10411 10029
= 10410 1
+ 9980 10040
+ 112 10389
+ 10003 10415
= 10416 10036
refl 10414
law 10418
subst 10417 10040 9982 10045 10419
+ 112 10036
+ 10003 113
= 10421 10422
spec 4789 9980 4790
spec 10423 10039 10424
subst 10413 10414 9983 10420 10425
refl 10409
law 10427
subst 10412 10408 9983 10426 10428
+ 112 10029
+ 10000 113
= 10430 10431
spec 4789 9977 4790
spec 10432 10384 10433
subst 10407 10409 9984 10429 10434
refl 10403
law 10436
subst 10406 10402 9984 10435 10437
+ 112 10022
+ 9998 113
= 10439 10440
spec 4789 9975 4790
spec 10441 10385 10442
subst 10401 10403 9985 10438 10443
refl 10397
law 10445
subst 10400 10396 9985 10444 10446
+ 112 10015
+ 1307 113
= 10448 10449
spec 4789 64 4790
spec 10450 10386 10451
subst 10395 10397 9986 10447 10452
= 9973 113
= 9972 1
+ 1 798
+ 51 10456
* 10457 10039
+ 5 452
+ 51 10459
* 10460 10389
= 10461 1
+ 9975 10158
+ 64 10463
+ 10039 10464
+ 9998 10160
+ 1307 10466
+ 10389 10467
= 10468 1
+ 9980 9976
+ 9977 10470
+ 9975 10471
+ 64 10472
+ 5 10473
+ 10003 9999
+ 10000 10475
+ 9998 10476
+ 1307 10477
+ 17 10478
= 10479 1
+ 5 10472
+ 64 10481
+ 17 10477
+ 1307 10483
= 10484 10015
= 10483 1
+ 5 10471
+ 9975 10487
+ 17 10476
+ 9998 10489
= 10490 10022
= 10489 1
+ 5 10470
+ 9977 10493
+ 17 10475
+ 10000 10495
= 10496 10029
+ 17 10036
+ 10003 25
= 10498 10499
spec 9606 9980 9607
spec 10500 9976 10501
refl 10494
law 10503
subst 10497 10493 10384 10502 10504
+ 17 10029
+ 10000 25
= 10506 10507
spec 9606 9977 9607
spec 10508 10470 10509
subst 10492 10494 10385 10505 10510
refl 10488
law 10512
subst 10491 10487 10385 10511 10513
+ 17 10022
+ 9998 25
= 10515 10516
spec 9606 9975 9607
spec 10517 10471 10518
subst 10486 10488 10386 10514 10519
refl 10482
law 10521
subst 10485 10481 10386 10520 10522
+ 17 10015
+ 1307 25
= 10524 10525
spec 9606 64 9607
spec 10526 10472 10527
subst 10480 10482 10387 10523 10528
+ 9976 10464
+ 5 10530
+ 9999 10467
+ 17 10532
= 10533 25
= 10532 1
+ 9976 10463
+ 64 10536
+ 9999 10466
+ 1307 10538
= 10539 10015
= 10538 1
+ 9976 10158
+ 9975 10542
+ 9999 10160
+ 9998 10544
= 10545 10022
= 10544 1
+ 9976 9980
+ 9977 10548
+ 9999 10003
+ 10000 10550
= 10551 10029
spec 10053 9980 10054
refl 10549
law 10554
subst 10552 10548 10470 10553 10555
+ 9999 10029
+ 10000 10051
= 10557 10558
+ 9196 8
+ 9196 1
+ 5 10561
= 10560 10562
all 10563
spec 34 9976 1705
spec 10564 9977 10565
spec 10559 9980 10566
subst 10547 10549 10471 10556 10567
refl 10543
law 10569
subst 10546 10542 10471 10568 10570
+ 9999 10022
+ 9998 10051
= 10572 10573
spec 10564 9975 10565
spec 10574 10158 10575
subst 10541 10543 10472 10571 10576
refl 10537
law 10578
subst 10540 10536 10472 10577 10579
+ 9999 10015
+ 1307 10051
= 10581 10582
spec 10564 64 10565
spec 10583 10463 10584
subst 10535 10537 10473 10580 10585
refl 10531
law 10587
subst 10534 10530 10473 10586 10588
+ 10389 1
+ 17 10051
= 10590 10591
spec 9269 9976 9270
spec 10592 10464 10593
subst 10469 10531 10474 10589 10594
subst 10469 10474 10387 10529 10595
* 51 10039
* 10456 10039
+ 10597 10598
* 51 10389
* 10459 10389
+ 10600 10601
= 10602 1
+ 10039 10598
+ 10389 10601
= 10605 10590
= 10601 1
+ 9975 9980
+ 10342 10608
+ 9998 10003
+ 10344 10610
= 10611 1
+ 9977 10608
+ 64 10613
+ 10000 10610
+ 1307 10615
= 10616 10015
+ 10000 10022
+ 9998 10029
= 10618 10619
+ 10090 1
+ 5 10621
= 10093 10622
all 10623
spec 34 9977 1705
spec 10624 9975 10625
spec 10620 9980 10626
refl 10614
law 10628
subst 10617 10613 10463 10627 10629
spec 10347 10608 10348
subst 10612 10614 10464 10630 10631
* 798 10039
+ 10352 10633
* 5 10389
* 452 10389
+ 10635 10636
= 10637 1
+ 10342 10633
+ 10344 10636
= 10640 10345
= 10636 1
* 798 5
* 798 9976
+ 10643 10644
* 452 17
* 452 9999
+ 10646 10647
= 10648 1
+ 9975 10644
+ 9998 10647
= 10651 10022
= 10647 1
* 112 9976
* 1 10654
* 127 9999
* 5 10656
= 10657 59
= 10656 1
* 934 112
* 4361 127
= 10661 4662
refl 10660
law 10663
subst 10662 934 9976 10361 10664
= 1 10661
* 4361 1
* 127 882
= 10667 10668
spec 4677 17 4678
spec 10669 112 10670
subst 10666 10660 10654 10671 10664
subst 10659 10660 10213 10665 10672
subst 10659 10213 9979 10224 10673
refl 10655
law 10675
subst 10658 10654 9979 10674 10676
spec 4657 9976 4659
subst 10653 10655 9980 10677 10678
refl 10650
law 10680
subst 10652 10644 9980 10679 10681
+ 1 10647
= 10648 10683
= 10646 1
* 1 148
* 5 146
= 10687 59
spec 4663 5 4664
refl 10686
law 10690
subst 10688 148 355 10689 10691
spec 4657 5 4659
subst 10685 10686 9975 10692 10693
refl 10645
law 10695
subst 10684 10643 9975 10694 10696
subst 10649 10650 10608 10682 10697
* 452 25
+ 10646 4655
= 10699 10700
* 6022 8
* 6022 5
* 6022 1
+ 10703 10704
= 10702 10705
all 10706
spec 74 798 1705
spec 10707 5 10708
spec 10701 9976 10709
subst 10642 10645 10608 10698 10710
refl 10639
law 10712
subst 10641 10633 10608 10711 10713
+ 1 10636
= 10637 10715
refl 10634
law 10717
subst 10716 10352 10342 10357 10718
subst 10638 10639 10609 10714 10719
* 10459 1
+ 59 4655
= 10721 10722
spec 79 798 9441
spec 10723 10039 10724
subst 10607 10634 10609 10720 10725
subst 10607 10609 10464 10632 10726
refl 10604
law 10728
subst 10606 10598 10464 10727 10729
+ 1 10601
= 10602 10731
= 10600 1
* 51 9976
+ 218 10734
* 51 9999
+ 6610 10736
= 10737 1
+ 5 10734
+ 17 10736
= 10740 25
spec 56 9976 1705
refl 10739
law 10743
subst 10741 10734 9976 10742 10744
+ 1 10736
= 10737 10746
spec 56 5 1705
refl 10735
law 10749
subst 10747 218 5 10748 10750
subst 10738 10739 10039 10745 10751
* 51 25
+ 6610 55
= 10753 10754
* 51 8
+ 218 55
= 10756 10757
all 10758
spec 74 51 1705
spec 10759 5 10760
spec 10755 9976 10761
subst 10733 10735 10039 10752 10762
refl 10599
law 10764
subst 10732 10597 10039 10763 10765
subst 10603 10604 10465 10730 10766
* 10460 1
+ 55 10721
= 10768 10769
spec 9529 10456 9530
spec 10770 10039 10771
subst 10462 10599 10465 10767 10772
subst 10462 10465 10387 10596 10773
* 10457 1020
* 10460 9971
= 10776 10768
refl 10775
law 10778
subst 10777 1020 10039 10365 10779
* 1 9971
= 9972 10781
= 422 1
+ 10456 51
+ 10459 51
= 10785 1
+ 51 798
+ 1 10787
+ 5 304
+ 51 8
= 10789 10790
spec 34 1 1705
spec 33 51 10792
spec 10791 798 10793
+ 798 51
+ 1 10795
+ 452 51
+ 5 10797
= 10798 8
+ 1 452
= 6017 10800
spec 15 798 1705
spec 10801 51 10802
refl 10796
law 10804
subst 10799 10795 10787 10803 10805
+ 10459 1
+ 5 6017
= 10807 10808
spec 22 798 9311
spec 10809 51 10810
subst 10786 10796 10788 10806 10811
subst 10786 10788 10457 10794 10812
s 10456
= 1 10785
+ 10456 0
s 10816
+ 10459 0
s 10818
= 10819 193
add0 10456
law 10821
refl 10817
law 10823
subst 10820 10816 10456 10822 10824
addS 10456 0
law 10826
subst 10786 10817 10814 10825 10827
refl 10784
law 10829
subst 10815 10784 10814 10828 10830
= 422 193
= 421 1
* 2236 1
* 4781 5
= 10835 1
+ 55 882
+ 218 3929
= 10838 1
+ 1 882
+ 5 3929
= 10841 8
refl 10840
law 10843
subst 10842 882 798 4665 10844
+ 1 3929
= 10838 10846
refl 10837
law 10848
subst 10847 55 1 9906 10849
subst 10839 10840 10456 10845 10850
* 4781 1
+ 55 3854
= 10852 10853
spec 9529 112 9530
spec 10854 1 10855
subst 10836 10837 10456 10851 10856
= 421 64
refl 616
law 10859
subst 10858 329 2236 2260 10860
subst 10833 10834 10456 10857 10861
refl 1019
law 10863
subst 10832 616 10456 10862 10864
subst 10783 10814 10784 10831 10865
subst 10783 10784 10457 10813 10866
refl 1021
law 10868
subst 10782 1019 10457 10867 10869
subst 10455 10775 10458 10780 10870
subst 10455 10458 10387 10774 10871
refl 1022
law 10873
subst 10454 1021 10387 10872 10874
subst 9974 10388 9986 10453 10875
subst 9974 9986 1026 10383 10876
gen 10877
gen 10878
gen 10879
gen 10880
mp 1031 9970 10881
intro 10882
imp 1000 8728
all 10884
imp 10885 89
all 10886
imp 10887 89
imp 204 10888
all 10889
spec 10889 1 1705
spec 92 1 1705
mp 92 10891 10892
intro 10893
imp 628 8728
all 10895
imp 10896 89
all 10897
imp 10898 89
imp 292 10899
imp 10889 10900
all 10901
= 7 0
imp 10903 89
all 10904
imp 10905 89
imp 10906 1009
all 10907
imp 10908 89
all 10909
imp 10910 89
imp 97 10911
ind 10889
* 6 112
s 10914
* 10915 1
* 238 0
s 10917
= 10916 10918
imp 10919 89
all 10920
imp 10921 89
imp 10906 10922
all 10923
spec 10909 0 1705
spec 181 1 1705
imp 97 186
imp 236 10927
imp 108 6700
imp 1604 10929
all 10930
spec 125 193 1705
spec 10931 0 10932
spec 10928 1 10933
mp 10906 10934 1705
mp 97 10935 3535
mp 180 10926 10936
intro 10937
dne 10938
intro 10939
gen 10940
mp 10924 10925 10941
intro 10942
intro 10943
mp 10912 10913 10944
spec 8664 5 8665
mp 102 10946 8667
mp 292 10947 1705
mp 204 1705 10948
= 7 420
imp 10950 89
all 10951
imp 10952 89
* 8158 17
s 10954
= 8738 10955
imp 10956 89
all 10957
imp 10958 89
imp 10953 10959
all 10960
imp 10961 89
all 10962
imp 10963 89
* 961 5
= 10965 8940
imp 10966 89
all 10967
imp 10968 89
imp 10969 89
all 10970
* 1071 5
= 10972 8952
imp 10973 89
all 10974
imp 10975 89
imp 10976 89
all 10977
imp 10978 89
imp 5620 10979
imp 1941 10980
imp 8156 10981
imp 1487 10982
imp 2289 8202
imp 308 10984
all 10985
* 1148 5
s 8978
= 10987 10988
imp 10989 89
all 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
imp 292 10995
imp 2046 10996
imp 10986 10997
imp 2330 10998
all 10999
= 59 400
imp 11001 89
all 11002
imp 11003 89
imp 562 11004
imp 308 11005
all 11006
* 1180 5
* 7424 1
s 11009
= 11008 11010
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
all 11015
imp 11016 89
imp 292 11017
imp 956 11018
imp 11007 11019
imp 2385 11020
all 11021
all 11022
spec 977 112 1705
spec 11023 17 11024
spec 11000 17 11025
spec 10983 5 11026
mp 945 11027 1705
mp 952 11028 1705
mp 1833 11029 2266
mp 1201 11030 1705
= 7 531
imp 11032 89
all 11033
imp 11034 89
* 9083 17
s 11036
= 9111 11037
imp 11038 89
all 11039
imp 11040 89
imp 11035 11041
all 11042
imp 11043 89
all 11044
imp 11045 89
= 7 748
imp 11047 89
all 11048
imp 11049 89
* 8414 1
* 8445 17
s 11052
= 11051 11053
imp 11054 89
all 11055
imp 11056 89
imp 11050 11057
all 11058
imp 11059 89
all 11060
imp 11061 89
* 127 11037
+ 11063 17
* 9083 11064
s 11065
= 9111 11066
imp 11067 89
all 11068
imp 11069 89
imp 11035 11070
all 11071
* 17 8940
+ 11073 1
spec 11060 11074 1705
* 1180 1
= 11076 5
imp 11077 89
all 11078
imp 11079 89
s 9188
* 8792 11081
* 112 11081
+ 11083 5
* 8158 11084
s 11085
= 1 11066
* 9083 1
s 11088
* 127 11089
+ 11090 1
* 9083 11091
s 11092
* 9085 11089
= 11093 11094
* 8445 1
s 11096
* 5 11097
+ 11098 1
* 8445 11099
s 11100
* 8445 5
s 11102
* 11103 11097
= 11101 11104
all 11105
spec 988 8158 1705
spec 11106 112 11107
spec 11095 5 11108
refl 11086
law 11110
subst 11087 11086 11082 11109 11111
= 1 127
imp 11113 89
* 9085 11037
= 9111 11115
imp 11116 89
all 11117
imp 11118 89
* 8445 252
s 11120
= 11076 11121
imp 11122 89
all 11123
imp 11124 89
* 11121 5
= 11076 11126
imp 11127 89
all 11128
imp 11129 89
imp 11125 11130
= 9035 17
imp 11132 89
all 11133
imp 11134 89
= 9035 69
imp 11136 89
all 11137
imp 11138 89
imp 11135 11139
all 11140
* 193 395
s 11142
spec 893 11143 1705
spec 11141 8792 11144
spec 11131 11081 11145
= 7 252
imp 11147 89
all 11148
imp 11149 89
= 11051 11121
imp 11151 89
all 11152
imp 11153 89
imp 3408 11154
spec 11155 1 1705
spec 210 1 1705
spec 209 127 11157
spec 896 1 1705
spec 895 127 11159
mp 11035 11160 1705
mp 1556 11158 11161
mp 11114 11162 1705
mp 11150 11156 11163
mp 9115 11146 11164
mp 11119 1705 11165
intro 11166
* 8445 112
s 11168
* 11121 11169
= 11051 11170
imp 11171 89
all 11172
imp 11173 89
subst 2625 1 127 1705 2695
* 748 400
s 11176
* 11177 1
= 11178 5
imp 11179 89
all 11180
imp 11181 89
* 11081 8792
= 1 11115
* 9085 1
* 1 9085
= 11185 11186
spec 66 8792 1705
spec 11187 11081 11188
refl 11082
law 11190
subst 11184 11082 11183 11189 11191
* 7394 1
= 11193 11037
imp 11194 89
all 11195
imp 11196 89
= 11178 11169
imp 11198 89
all 11199
imp 11200 89
* 11169 5
= 11178 11202
imp 11203 89
all 11204
imp 11205 89
imp 11201 11206
* 1882 511
s 11208
* 11209 1
= 11210 17
imp 11211 89
all 11212
imp 11213 89
= 11210 69
imp 11215 89
all 11216
imp 11217 89
imp 11214 11218
all 11219
spec 893 7365 1705
spec 11220 11081 11221
spec 11207 8792 11222
* 7365 17
= 11224 11081
spec 11195 17 1705
mp 11225 11226 1705
intro 11227
mp 11197 11223 11228
subst 11182 11183 11082 11192 11229
subst 11174 127 1 11175 11230
mp 11119 1705 11231
intro 11232
mp 11114 11167 11233
intro 11234
dne 11235
subst 11080 11082 11086 11112 11236
intro 11237
gen 11238
mp 11072 11075 11239
intro 11240
mp 11062 1705 11241
intro 11242
gen 11243
mp 10968 1705 11244
intro 11245
dne 11246
mp 11046 1705 11247
intro 11248
gen 11249
mp 10971 11031 11250
intro 11251
dne 11252
mp 10964 1705 11253
intro 11254
gen 11255
mp 10887 10949 11256
intro 11257
dne 11258
intro 11259
intro 11260
gen 11261
mp 10902 10945 11262
mp 10890 10894 11263
intro 11264
intro 11265
gen 11266
gen 11267
mp 1018 10883 11268
intro 11269
s 148
* 17 11271
+ 11272 5
* 112 11273
s 11274
= 11275 1
* 17 17
* 5 11277
* 1 11278
+ 5387 1307
+ 11279 11280
+ 51 11281
s 934
* 11283 11271
= 1 11284
= 11284 1
+ 51 1307
+ 51 5387
* 11287 11288
+ 51 9976
+ 51 355
* 11290 11291
= 11292 1
+ 11279 1307
+ 11288 11294
* 5 9979
+ 11296 9976
+ 11291 11297
= 11298 1
+ 5387 11294
+ 51 11300
+ 355 11297
+ 51 11302
= 11303 304
+ 11296 1
+ 355 11305
+ 355 1
+ 11296 11307
= 11306 11308
+ 6445 8
+ 6445 1
+ 5 11311
= 11310 11312
all 11313
spec 34 5387 1705
spec 11314 11279 11315
spec 11309 1307 11316
refl 11301
law 11318
subst 11304 11300 11281 11317 11319
+ 11291 1
+ 51 11307
= 11321 11322
+ 9525 1
= 11324 10790
all 11325
spec 23 51 1705
spec 11326 5387 11327
spec 11323 11294 11328
subst 11299 11301 11282 11320 11329
* 51 11288
* 1307 11288
+ 11331 11332
* 51 11291
* 9976 11291
+ 11334 11335
= 11336 1
+ 11288 11332
+ 11291 11335
= 11339 11321
= 11335 1
+ 1307 11279
+ 9976 1
+ 1 9976
= 11343 11344
spec 15 1307 1705
spec 11345 11279 11346
* 1307 5387
+ 10282 11348
* 9976 51
* 9976 355
+ 11350 11351
= 11352 1
+ 1307 11348
+ 9976 11351
= 11355 11343
= 11351 1
* 1 11277
* 5 11358
* 5 9978
* 17 11360
= 11361 1
* 64 11277
spec 10291 11277 10292
* 59 11277
* 69 9978
* 1 9978
= 11366 11367
= 70 5387
spec 66 5 1705
spec 11369 1 11370
refl 11365
law 11372
subst 11368 59 64 11371 11373
= 1 11366
* 148 1
* 112 59
= 11376 11377
all 11378
spec 86 5 1705
spec 11379 1 11380
spec 84 11277 11381
subst 11375 11365 11359 11382 11373
subst 11362 11365 11363 11374 11383
subst 11362 11363 11279 11364 11384
* 17 5387
* 5 11386
* 112 355
* 17 11388
= 11389 70
= 11388 1
* 5387 17
* 355 1
* 5 882
= 11393 11394
spec 85 17 4658
spec 11395 17 11396
* 70 17
* 148 112
= 11399 798
= 882 798
spec 66 17 1705
spec 11401 1 11402
refl 11398
law 11404
subst 11400 70 5387 11403 11405
= 1 11399
spec 10221 1 10222
spec 11378 17 11408
subst 11407 11398 11386 11409 11405
subst 11391 11398 11392 11406 11410
subst 11391 11392 11358 11397 11411
refl 11387
law 11413
subst 11390 11386 11358 11412 11414
* 17 882
= 10309 11416
spec 11379 17 11380
spec 11417 5387 11418
subst 11357 11387 11359 11415 11419
subst 11357 11359 11279 11385 11420
refl 11354
law 11422
subst 11356 11348 11279 11421 11423
+ 1 11351
= 11352 11425
spec 53 1307 1705
refl 11349
law 11428
subst 11426 10282 1307 11427 11429
subst 11353 11354 11342 11424 11430
* 9976 304
+ 11350 10309
= 11432 11433
* 9999 8
* 9999 5
+ 11436 10218
= 11435 11437
all 11438
spec 74 1307 1705
spec 11439 51 11440
spec 11434 5387 11441
subst 11341 11349 11342 11431 11442
subst 11341 11342 11294 11347 11443
refl 11338
law 11445
subst 11340 11332 11294 11444 11446
+ 1 11335
= 11336 11448
= 11334 1
* 51 51
* 51 5387
+ 11451 11452
* 51 355
+ 11451 11454
= 11455 1
+ 51 11452
+ 51 11454
= 11458 304
spec 56 5387 1705
refl 11457
law 11461
subst 11459 11452 5387 11460 11462
+ 1 11454
= 11455 11464
spec 56 51 1705
refl 11453
law 11467
subst 11465 11451 51 11466 11468
subst 11456 11457 11288 11463 11469
* 51 304
+ 11451 55
= 11471 11472
spec 10759 51 10760
spec 11473 5387 11474
subst 11450 11453 11288 11470 11475
refl 11333
law 11477
subst 11449 11331 11288 11476 11478
subst 11337 11338 11295 11447 11479
* 11290 1
+ 55 10309
= 11481 11482
spec 9529 1307 9530
spec 11483 11288 11484
subst 11293 11333 11295 11480 11485
subst 11293 11295 11282 11330 11486
* 11287 979
* 11290 11271
= 11489 11481
= 11271 1
+ 5387 51
+ 1 355
= 11307 11493
spec 15 5387 1705
spec 11494 51 11495
s 5387
+ 355 51
= 1 11498
= 11498 1
+ 5387 0
s 11501
+ 355 0
s 11503
= 11504 193
add0 5387
law 11506
refl 11502
law 11508
subst 11505 11501 5387 11507 11509
addS 5387 0
law 11511
subst 11500 11502 11497 11510 11512
refl 11492
law 11514
subst 11499 11492 11497 11513 11515
= 11271 193
refl 979
law 11518
subst 11517 70 5387 11403 11519
subst 11491 11497 11492 11516 11520
subst 11491 11492 11288 11496 11521
refl 11488
law 11523
subst 11490 979 11288 11522 11524
* 1 11271
= 11284 11526
= 11283 1
+ 1307 51
spec 11345 51 11346
s 1307
+ 9976 51
= 1 11532
= 11532 1
+ 1307 0
s 11535
+ 9976 0
s 11537
= 11538 193
add0 1307
law 11540
refl 11536
law 11542
subst 11539 11535 1307 11541 11543
addS 1307 0
law 11545
subst 11534 11536 11531 11544 11546
refl 11529
law 11548
subst 11533 11529 11531 11547 11549
= 11283 193
spec 11401 5 11402
refl 984
law 11553
subst 11551 69 1307 11552 11554
subst 11528 11531 11529 11550 11555
subst 11528 11529 11287 11530 11556
refl 985
law 11558
subst 11527 984 11287 11557 11559
subst 11286 11488 11289 11525 11560
subst 11286 11289 11282 11487 11561
subst 11285 985 11282 11562 11559
+ 11281 51
+ 355 9976
+ 11296 11565
+ 11566 51
= 11567 1
+ 51 11280
+ 11279 11569
+ 11296 304
+ 51 11305
= 11571 11572
* 17 10002
+ 11574 8
+ 11574 1
+ 5 11576
= 11575 11577
all 11578
spec 34 11279 1705
spec 11579 51 11580
spec 11573 11280 11581
+ 11280 51
+ 11279 11583
+ 11565 51
+ 11296 11585
= 11586 11305
= 11585 1
+ 5387 11287
+ 355 304
= 11590 11322
spec 11314 51 11315
spec 11591 1307 11592
+ 5387 11529
+ 355 11532
= 11595 11307
refl 11594
law 11597
subst 11596 11529 11287 11530 11598
+ 11565 1
+ 355 11343
= 11600 11601
+ 6445 5
+ 11603 1
= 11604 11310
all 11605
spec 23 5387 1705
spec 11606 1307 11607
spec 11602 51 11608
subst 11588 11594 11589 11599 11609
subst 11588 11589 11569 11593 11610
refl 11584
law 11612
subst 11587 11583 11569 11611 11613
+ 11566 1
+ 11296 11600
= 11615 11616
+ 11574 5
+ 11618 1
= 11619 11575
all 11620
spec 23 11279 1705
spec 11621 11280 11622
spec 11617 51 11623
subst 11568 11584 11570 11614 11624
subst 11568 11570 11282 11582 11625
s 11281
= 1 11567
+ 11281 0
s 11629
+ 11566 0
s 11631
= 11632 193
add0 11281
law 11634
refl 11630
law 11636
subst 11633 11629 11281 11635 11637
addS 11281 0
law 11639
subst 11568 11630 11627 11638 11640
refl 11564
law 11642
subst 11628 11564 11627 11641 11643
= 11275 193
= 11274 1
* 1 1307
+ 11647 5
+ 1 11648
* 17 11649
* 5 9976
+ 11651 17
+ 5 11652
* 112 11653
= 11654 1
* 17 11648
+ 70 11656
* 112 11652
+ 148 11658
= 11659 1
+ 5387 11656
+ 355 11658
= 11662 11307
= 11658 1
* 17 11647
+ 11665 69
* 112 11651
+ 11667 934
= 11668 1
+ 11279 69
+ 11296 934
= 11671 11305
refl 11670
law 11673
subst 11672 69 1307 11552 11674
+ 1 934
= 11668 11676
= 11667 1
* 17 1307
* 1 11679
* 5 10654
= 11681 59
= 10654 1
* 1307 17
spec 11417 17 11418
* 69 17
= 10660 798
refl 11686
law 11688
subst 11687 69 1307 11552 11689
= 1 10660
* 934 1
* 112 70
= 11692 11693
spec 10221 5 10222
spec 11694 17 11695
subst 11691 11686 11679 11696 11689
subst 11683 11686 11684 11690 11697
subst 11683 11684 11278 11685 11698
refl 11680
law 11700
subst 11682 11679 11278 11699 11701
* 5387 1307
spec 11395 1307 11396
* 70 1307
* 148 9976
= 11706 9977
refl 11705
law 11708
subst 11707 70 5387 11403 11709
= 1 11706
spec 11378 1307 11408
subst 11711 11705 11665 11712 11709
subst 11678 11705 11703 11710 11713
subst 11678 11703 11680 11704 11714
subst 11678 11680 11279 11702 11715
refl 11666
law 11717
subst 11677 11665 11279 11716 11718
subst 11669 11670 11294 11675 11719
+ 11651 1
* 112 11721
+ 11667 882
= 11722 11723
spec 10191 11647 10192
spec 11724 5 11725
subst 11664 11666 11294 11720 11726
refl 11661
law 11728
subst 11663 11656 11294 11727 11729
+ 1 11658
= 11659 11731
refl 11657
law 11733
subst 11732 70 5387 11403 11734
subst 11660 11661 11300 11730 11735
spec 10191 1 10192
spec 9378 11648 11737
subst 11655 11657 11300 11736 11738
subst 11655 11300 11281 11317 11739
= 11274 882
= 11273 1
+ 11648 1
+ 11652 5
= 11744 1
+ 11647 13
+ 11651 8
+ 5 11721
= 11747 11748
* 17 9999
+ 11750 8
+ 11750 1
+ 5 11752
= 11751 11753
all 11754
spec 34 11647 1705
spec 11755 1 11756
spec 11749 5 11757
+ 11647 8
+ 11651 18
= 11760 11721
refl 11759
law 11762
subst 11761 8 13 9564 11763
+ 11652 1
+ 11651 25
= 11765 11766
+ 11750 5
+ 11768 1
= 11769 11751
all 11770
spec 23 11647 1705
spec 11771 5 11772
spec 11767 1 11773
subst 11745 11759 11746 11764 11774
subst 11745 11746 11649 11758 11775
= 11273 13
= 11272 1
* 5 11288
* 17 11291
= 11780 1
+ 5 11647
spec 8701 11647 8702
* 5 5387
+ 9362 11784
* 17 355
+ 9365 11786
= 11787 1
+ 5 11784
+ 17 11786
= 11790 25
= 11786 1
* 64 17
spec 10291 17 10292
* 59 17
* 69 112
= 11796 798
refl 11795
law 11798
subst 11797 59 64 11371 11799
= 1 11796
spec 84 17 11381
subst 11801 11795 11784 11802 11799
subst 11792 11795 11793 11800 11803
subst 11792 11793 11647 11794 11804
refl 11789
law 11806
subst 11791 11784 11647 11805 11807
+ 1 11786
= 11787 11809
refl 11785
law 11811
subst 11810 9362 5 4440 11812
subst 11788 11789 11782 11808 11813
spec 9394 5387 9395
subst 11781 11785 11782 11814 11815
subst 11781 11782 11648 11783 11816
= 11272 70
refl 980
law 11819
subst 11818 979 11288 11522 11820
subst 11778 11779 11648 11817 11821
refl 981
law 11823
subst 11777 980 11648 11822 11824
subst 11742 11743 11649 11776 11825
refl 982
law 11827
subst 11741 981 11649 11826 11828
subst 11646 11650 11281 11740 11829
refl 983
law 11831
subst 11645 982 11281 11830 11832
subst 11276 11627 11564 11644 11833
subst 11276 11564 11282 11626 11834
subst 11276 11282 985 11563 11835
gen 11836
gen 11837
gen 11838
mp 989 11270 11839
intro 11840
* 6715 5
* 7365 1
s 11843
= 11842 11844
imp 11845 89
all 11846
imp 11847 89
imp 11848 89
all 11849
imp 11850 89
= 58 252
imp 11852 89
all 11853
spec 8155 193 1705
spec 483 1 1705
mp 483 11855 11856
imp 1117 186
imp 2315 11858
spec 10931 17 10932
spec 11859 112 11860
+ 193 5
= 11862 17
spec 998 5 1705
+ 6 17
= 11865 1
+ 51 13
+ 168 5
= 1 11868
= 11868 1
+ 4728 5
= 11871 1
+ 51 18
= 11873 304
refl 10790
law 11875
subst 11874 8 13 9564 11876
+ 4728 1
+ 51 25
= 11878 11879
spec 11326 5 11327
spec 11880 1 11881
subst 11872 10790 11867 11877 11882
= 11868 13
= 168 1
+ 5 51
spec 8701 51 8702
= 1643 1
+ 5 0
s 11889
= 4760 193
add0 5
law 11892
refl 11890
law 11894
subst 11891 11889 5 11893 11895
addS 5 0
law 11897
subst 11888 11890 6 11896 11898
refl 11886
law 11900
subst 1679 11886 6 11899 11901
subst 11885 11886 9525 11887 11902
refl 7
law 11904
subst 11884 6 9525 11903 11905
subst 11870 11324 11867 11883 11906
subst 11869 7 11867 11907 11905
+ 304 5
spec 11326 1 11327
spec 11325 5 11910
= 11865 42
= 6 1
+ 1 51
spec 15 1 1705
spec 14 51 11915
= 1 11886
= 11886 1
+ 1 0
s 11919
= 11890 193
add0 1
law 11922
refl 11920
law 11924
subst 11921 11919 1 11923 11925
addS 1 0
law 11927
subst 11918 11920 193 11926 11928
refl 11914
law 11930
subst 11917 11914 193 11929 11931
subst 11913 11914 304 11916 11932
refl 11862
law 11934
subst 11912 193 304 11933 11935
subst 11866 11909 11867 11911 11936
subst 11866 11867 7 11908 11937
subst 11866 7 17 1705 11938
mp 11863 11864 11939
intro 11940
mp 1000 11861 11941
mp 2743 11942 1705
mp 5620 11857 11943
* 8296 5
s 11193
= 11945 11946
imp 11947 89
all 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
* 6715 1
* 6714 6714
* 6714 11955
s 11956
= 11954 11957
imp 11958 89
all 11959
= 304 6714
imp 11961 89
all 11962
imp 11963 89
spec 932 957 1705
= 304 421
imp 11966 89
all 11967
imp 11968 89
imp 308 11969
imp 8886 11970
spec 816 168 1705
spec 11971 252 11972
mp 5874 11973 8917
mp 2330 11974 1705
mp 11964 11965 11975
* 531 400
s 11977
* 11978 5
s 11178
= 11979 11980
imp 11981 89
all 11982
imp 11983 89
imp 11984 89
all 11985
imp 11986 89
* 420 17
* 420 8295
* 11988 11989
+ 11990 5
* 8296 11991
= 11992 11946
imp 11993 89
all 11994
imp 11995 89
* 329 6714
* 3454 11997
+ 11998 1
spec 11985 11999 1705
* 6715 11999
* 7365 11998
s 12002
= 12001 12003
spec 11994 11998 1705
= 11992 1
* 6715 11998
+ 12007 11954
* 8296 11990
+ 12009 11945
= 12010 1
+ 12007 11957
* 8295 8295
* 8295 12013
s 12014
+ 12009 12015
= 12016 1
* 1070 11998
s 12018
+ 12007 12019
* 7278 11990
s 12021
+ 12009 12022
= 12023 1
+ 6715 1070
* 12025 11998
s 12026
+ 8296 7278
* 12028 11990
s 12029
* 1 11990
s 12031
= 12030 12032
= 1 7394
= 7394 1
+ 329 168
* 12036 395
s 12037
+ 420 329
* 12039 309
s 12040
= 12041 1
+ 6714 1070
s 12043
= 1 12028
+ 8296 1
+ 8295 1
s 12047
= 12046 12048
spec 11 6714 1705
spec 12049 1070 12050
refl 12025
law 12052
subst 12045 12025 12044 12051 12053
= 12041 193
* 12039 1
+ 600 616
= 12056 12057
+ 531 5
* 12059 1
* 531 1
+ 12061 59
= 12060 12062
all 12063
spec 80 329 1705
spec 12064 168 12065
spec 12058 395 12066
refl 12038
law 12068
subst 12055 12037 12043 12067 12069
subst 12042 12044 12025 12054 12070
s 4548
= 7394 12072
+ 329 17
s 12074
= 1 12039
addS 329 17
law 12077
refl 12036
law 12079
subst 12076 12036 12075 12078 12080
= 531 193
+ 420 112
= 1 12083
refl 12074
law 12085
subst 12084 12074 127 1705 12086
refl 420
law 12088
subst 12082 127 12074 12087 12089
subst 9536 12075 12036 12081 12090
refl 7365
law 12092
subst 12073 420 12036 12091 12093
subst 12035 12038 12025 12071 12094
subst 12034 7365 12025 12095 12093
refl 12027
law 12097
subst 12033 12025 7365 12096 12098
+ 12007 12018
s 12100
+ 12009 12021
s 12102
= 12103 193
= 1 12029
* 12028 1
* 8296 1
* 7278 1
+ 12107 12108
= 12106 12109
+ 11978 5
* 12111 1
* 11978 1
+ 12113 59
= 12112 12114
all 12115
spec 80 6715 1705
spec 12116 1070 12117
spec 12110 11998 12118
refl 12026
law 12120
subst 12105 12026 12100 12119 12121
refl 12101
law 12123
subst 12104 12100 12026 12122 12124
addS 12007 12018
law 12126
subst 12024 12101 12027 12125 12127
subst 12024 12027 12003 12099 12128
+ 12009 193
= 12016 12130
= 1 12021
= 12021 1
* 168 3454
* 395 11997
* 12134 12135
* 309 11989
* 1 12137
= 12138 12014
* 329 11988
= 1 12140
= 12140 1
* 168 5
* 329 12143
* 329 17
* 420 12145
= 12146 600
refl 12144
law 12148
subst 12147 12143 395 1705 12149
+ 11651 355
+ 1307 12151
+ 5 12152
= 1 12146
= 12146 1
+ 5 1307
* 2236 12156
* 4781 9981
= 12158 1
+ 12156 12151
+ 9981 1
+ 17 11343
= 12161 12162
spec 9269 1307 9270
spec 12163 12151 12164
* 51 12156
* 112 12156
+ 12166 12167
* 51 9981
* 127 9981
+ 12169 12170
= 12171 1
+ 12156 12167
+ 9981 12170
= 12174 12161
= 12170 1
+ 355 11651
+ 1 6445
= 11311 12178
spec 15 355 1705
spec 12179 11651 12180
* 112 1307
+ 148 12182
* 127 9976
+ 146 12184
= 12185 1
+ 355 12182
+ 6445 12184
= 12188 11311
= 12184 1
* 5 934
* 17 4361
= 12192 70
refl 12191
law 12194
subst 12193 934 9976 10361 12195
* 355 17
* 6445 1
* 17 3854
= 12198 12199
spec 11379 112 11380
spec 12200 17 12201
* 148 17
* 146 112
= 12204 798
refl 12203
law 12206
subst 12205 148 355 10689 12207
= 1 12204
* 146 1
* 127 70
= 12210 12211
spec 4677 5 4678
spec 12212 17 12213
subst 12209 12203 12182 12214 12207
subst 12190 12203 12197 12208 12215
subst 12190 12197 12191 12202 12216
subst 12190 12191 11651 12196 12217
refl 12187
law 12219
subst 12189 12182 11651 12218 12220
+ 1 12184
= 12185 12222
refl 12183
law 12224
subst 12223 148 355 10689 12225
subst 12186 12187 12177 12221 12226
* 127 25
+ 146 3854
= 12228 12229
* 252 8
+ 4673 3859
= 12231 12232
all 12233
spec 74 112 1705
spec 12234 5 12235
spec 12230 1307 12236
subst 12176 12183 12177 12227 12237
subst 12176 12177 12151 12181 12238
refl 12173
law 12240
subst 12175 12167 12151 12239 12241
+ 1 12170
= 12171 12243
= 12169 1
* 51 1307
+ 218 12246
+ 6610 10734
= 12248 1
+ 5 12246
+ 17 10734
= 12251 25
spec 56 1307 1705
refl 12250
law 12254
subst 12252 12246 1307 12253 12255
+ 1 10734
= 12248 12257
refl 12247
law 12259
subst 12258 218 5 10748 12260
subst 12249 12250 12156 12256 12261
spec 10755 1307 10761
subst 12245 12247 12156 12262 12263
refl 12168
law 12265
subst 12244 12166 12156 12264 12266
subst 12172 12173 12160 12242 12267
spec 10854 12156 10855
subst 12159 12168 12160 12268 12269
subst 12159 12160 12153 12165 12270
* 2236 12143
* 4781 12145
= 12273 10852
= 12145 1
* 4728 5
* 2236 17
= 12277 1
+ 218 69
+ 6610 934
= 12280 1
+ 5 69
+ 17 934
= 12283 25
refl 12282
law 12285
subst 12284 69 1307 11552 12286
= 12280 11676
refl 12279
law 12289
subst 12288 218 5 10748 12290
subst 12281 12282 12156 12287 12291
= 10834 10837
spec 9529 17 9530
spec 12293 5 12294
subst 12278 12279 12156 12292 12295
= 12145 5387
refl 12143
law 12298
subst 12297 168 4728 4771 12299
subst 12275 12276 12156 12296 12300
refl 12272
law 12302
subst 12274 12143 12156 12301 12303
* 1 12145
= 12146 12305
subst 12306 329 2236 2260 12149
subst 12155 12272 12157 12304 12307
subst 12155 12157 12153 12271 12308
subst 12154 12144 12153 12309 12149
+ 5 355
* 4728 12311
+ 17 6445
* 2236 12313
= 12314 1
+ 1307 11651
+ 12311 12316
+ 9976 11750
+ 12313 12318
= 12319 1
+ 355 12316
+ 5 12321
+ 6445 12318
+ 17 12323
= 12324 25
= 12323 1
+ 1307 12177
+ 6445 11750
+ 9976 12328
= 12329 11343
refl 12327
law 12331
subst 12330 12177 12151 12181 12332
+ 6445 11343
+ 9976 11311
= 12334 12335
+ 1219 8
+ 1219 1
+ 5 12338
= 12337 12339
all 12340
spec 34 355 1705
spec 12341 1307 12342
spec 12336 11651 12343
subst 12326 12327 12152 12333 12344
refl 12322
law 12346
subst 12325 12321 12152 12345 12347
+ 12313 1
+ 17 11311
= 12349 12350
spec 9269 355 9270
spec 12351 12316 12352
subst 12320 12322 12153 12348 12353
* 51 12311
* 17 12311
+ 12355 12356
* 51 12313
* 112 12313
+ 12358 12359
= 12360 1
+ 12311 12356
+ 12313 12359
= 12363 12349
= 12359 1
+ 69 11786
* 112 6445
+ 934 12367
= 12368 1
+ 1307 11786
+ 9976 12367
= 12371 11343
= 12367 1
* 1307 112
spec 11417 112 11418
* 934 127
= 12376 4662
refl 11796
law 12378
subst 12377 69 1307 11552 12379
= 1 12376
spec 11694 112 11695
subst 12381 11796 11786 12382 12379
subst 12373 11796 12374 12380 12383
subst 12373 12374 11651 12375 12384
refl 12370
law 12386
subst 12372 11786 11651 12385 12387
+ 1 12367
= 12368 12389
refl 12366
law 12391
subst 12390 69 1307 11552 12392
subst 12369 12370 12316 12388 12393
* 112 25
+ 934 882
= 12395 12396
spec 10191 5 10192
spec 12397 355 12398
subst 12365 12366 12316 12394 12399
refl 12362
law 12401
subst 12364 12356 12316 12400 12402
+ 1 12359
= 12360 12404
= 12358 1
+ 218 11454
* 51 6445
+ 6610 12408
= 12409 1
+ 5 11454
+ 17 12408
= 12412 25
spec 56 355 1705
refl 12411
law 12415
subst 12413 11454 355 12414 12416
+ 1 12408
= 12409 12418
refl 12407
law 12420
subst 12419 218 5 10748 12421
subst 12410 12411 12311 12417 12422
spec 10755 355 10761
subst 12406 12407 12311 12423 12424
refl 12357
law 12426
subst 12405 12355 12311 12425 12427
subst 12361 12362 12317 12403 12428
spec 12293 12311 12294
subst 12315 12357 12317 12429 12430
subst 12315 12317 12153 12354 12431
* 4728 3454
* 2236 11988
= 12434 10834
= 11988 1
* 2236 5
* 4781 17
= 12438 1
+ 218 148
+ 6610 146
= 12441 1
+ 5 148
+ 17 146
= 12444 25
refl 12443
law 12446
subst 12445 148 355 10689 12447
+ 1 146
= 12441 12449
refl 12440
law 12451
subst 12450 218 5 10748 12452
subst 12442 12443 12311 12448 12453
spec 10854 5 10855
subst 12439 12440 12311 12454 12455
= 11988 5387
refl 3454
law 12458
subst 12457 329 2236 2260 12459
subst 12436 12437 12311 12456 12460
refl 12433
law 12462
subst 12435 3454 12311 12461 12463
* 1 11988
= 12140 12465
refl 12134
law 12467
subst 12466 168 4728 4771 12468
subst 12142 12433 12312 12464 12469
subst 12142 12312 12153 12432 12470
subst 12142 12153 12144 12310 12471
subst 12142 12144 6714 12150 12472
subst 12141 12134 6714 12473 12468
* 8295 1
= 12475 12014
= 1 12137
= 12137 1
* 395 329
* 12479 6714
* 309 420
* 12481 8295
* 1 8295
= 12482 12483
* 309 1
= 12485 4548
spec 66 395 1705
spec 12486 329 12487
refl 12480
law 12489
subst 12484 12479 6714 12488 12490
= 1 12482
* 12481 1
* 309 600
= 12493 12494
* 400 5
* 12496 1
* 400 59
= 12497 12498
all 12499
spec 86 395 1705
spec 12500 329 12501
spec 12495 6714 12502
subst 12492 12480 12135 12503 12490
subst 12478 12480 11955 12491 12504
refl 12135
law 12506
subst 12477 12135 11955 12505 12507
refl 11956
law 12509
subst 12476 11955 12135 12508 12510
subst 12139 6714 12134 12474 12511
* 11988 1
* 7278 12513
* 12140 12485
= 12514 12515
* 7324 59
* 400 1
* 421 12518
= 12517 12519
all 12520
* 531 17
* 12522 59
* 532 70
= 12523 12524
all 12525
all 12526
spec 940 168 1705
spec 12527 395 12528
spec 12521 3454 12529
spec 12516 11997 12530
subst 12133 12136 11956 12512 12531
refl 12018
law 12533
subst 12132 12018 11956 12532 12534
refl 12012
law 12536
subst 12131 11956 12018 12535 12537
subst 12017 12020 12003 12129 12538
+ 12009 1
= 12010 12540
refl 12008
law 12542
subst 12541 11954 11957 1705 12543
subst 12011 12012 12003 12539 12544
+ 11990 1
* 8296 12546
+ 12009 12107
= 12547 12548
* 11978 8
+ 11979 12113
= 12550 12551
all 12552
spec 74 6715 1705
spec 12553 11998 12554
spec 12549 1 12555
subst 12006 12008 12003 12545 12556
mp 12004 12005 12557
intro 12558
mp 11996 12000 12559
intro 12560
mp 11987 1705 12561
intro 12562
gen 12563
mp 11960 11976 12564
intro 12565
dne 12566
mp 11953 1705 12567
intro 12568
gen 12569
mp 11854 11944 12570
intro 12571
dne 12572
mp 11851 1705 12573
intro 12574
gen 12575
mp 291 1705 12576
intro 12577
dne 12578
intro 12579
intro 12580
intro 12581
intro 12582
gen 12583
gen 12584
gen 12585
gen 12586
mp 978 11841 12587
intro 12588
* 4361 69
= 12590 1
* 112 83
* 112 69
* 127 12593
= 12594 1
* 112 10290
* 146 148
= 1 12597
spec 12212 70 12213
refl 936
law 12600
subst 12598 936 12596 12599 12601
= 12594 3854
= 12593 1
* 17 148
= 1 12605
= 12605 1
= 12605 70
refl 10290
law 12609
subst 12608 70 5387 11403 12610
subst 12607 11784 11647 11805 12611
subst 12606 10290 11647 12612 12610
* 17 64
= 12182 1
* 1 69
= 12191 59
refl 12616
law 12618
subst 12617 69 1307 11552 12619
* 5387 5
spec 11395 5 11396
* 70 5
= 12203 5387
refl 12623
law 12625
subst 12624 70 5387 11403 12626
= 1 12203
spec 11378 5 11408
subst 12628 12623 12614 12629 12626
subst 12615 12623 12621 12627 12630
subst 12615 12621 12616 12622 12631
subst 12615 12616 11647 12620 12632
= 12593 882
refl 83
law 12635
subst 12634 59 64 11371 12636
subst 12604 12614 11647 12633 12637
subst 12604 11647 10290 12613 12638
refl 12592
law 12640
subst 12603 83 10290 12639 12641
subst 12595 12596 936 12602 12642
spec 10669 59 10670
subst 12591 12592 936 12643 12644
gen 12645
gen 12646
gen 12647
gen 12648
mp 941 12589 12649
intro 12650
spec 923 1 1705
mp 308 12652 1705
* 168 1
* 17 11277
s 12655
= 12654 12656
imp 12657 89
all 12658
imp 12659 89
s 59
* 6 12661
= 12662 927
spec 12658 12661 1705
s 64
* 193 12665
* 1 1
* 1 12667
s 12668
= 12666 12669
* 6 5
s 12671
* 5735 12672
= 12673 1
+ 12667 12668
+ 12667 12675
+ 12667 12676
+ 1 12677
+ 1 12678
+ 1 12679
+ 51 12680
+ 51 12681
* 193 193
* 193 12683
s 12684
* 6 6
* 6 12686
s 12687
= 1 12688
= 12688 1
+ 12681 51
+ 925 926
+ 925 12692
+ 925 12693
+ 5 12694
+ 5 12695
+ 5 12696
+ 51 12697
+ 12698 51
= 12699 1
+ 12680 51
+ 51 12701
+ 12697 51
+ 51 12703
= 12704 304
= 12703 1
+ 51 12679
+ 1 12707
spec 10791 12679 10793
+ 12679 51
+ 1 12710
+ 12696 51
+ 5 12712
= 12713 8
= 12712 1
+ 51 12678
+ 1 12716
spec 10791 12678 10793
+ 12678 51
+ 1 12719
+ 12695 51
+ 5 12721
= 12722 8
= 12721 1
+ 51 12677
+ 1 12725
spec 10791 12677 10793
+ 12677 51
+ 1 12728
+ 12694 51
+ 5 12730
= 12731 8
= 12730 1
+ 51 12676
+ 12667 12734
+ 925 304
+ 925 1
+ 51 12737
= 12736 12738
+ 11277 8
+ 11277 1
+ 5 12741
= 12740 12742
all 12743
spec 34 12667 1705
spec 12744 51 12745
spec 12739 12676 12746
+ 12676 51
+ 12667 12748
+ 12693 51
+ 925 12750
= 12751 12737
= 12750 1
+ 51 12675
+ 12667 12754
spec 12739 12675 12746
+ 12675 51
+ 12667 12757
+ 12692 51
+ 925 12759
= 12760 12737
= 12759 1
+ 51 12668
+ 12667 12763
spec 12739 12668 12746
+ 12668 51
+ 12667 12766
+ 926 51
+ 925 12768
= 12769 12737
+ 926 1
+ 1 926
= 12771 12772
spec 15 12668 1705
spec 12773 51 12774
refl 12767
law 12776
subst 12770 12766 12763 12775 12777
+ 12692 1
+ 925 12771
= 12779 12780
+ 11277 5
+ 12782 1
= 12783 12740
all 12784
spec 23 12667 1705
spec 12785 12668 12786
spec 12781 51 12787
subst 12762 12767 12764 12778 12788
subst 12762 12764 12754 12765 12789
refl 12758
law 12791
subst 12761 12757 12754 12790 12792
+ 12693 1
+ 925 12779
= 12794 12795
spec 12785 12675 12786
spec 12796 51 12797
subst 12753 12758 12755 12793 12798
subst 12753 12755 12734 12756 12799
refl 12749
law 12801
subst 12752 12748 12734 12800 12802
+ 12694 1
+ 925 12794
= 12804 12805
spec 12785 12676 12786
spec 12806 51 12807
subst 12733 12749 12735 12803 12808
subst 12733 12735 12725 12747 12809
refl 12729
law 12811
subst 12732 12728 12725 12810 12812
+ 12695 1
+ 5 12804
= 12814 12815
spec 22 12677 9311
spec 12816 51 12817
subst 12724 12729 12726 12813 12818
subst 12724 12726 12716 12727 12819
refl 12720
law 12821
subst 12723 12719 12716 12820 12822
+ 12696 1
+ 5 12814
= 12824 12825
spec 22 12678 9311
spec 12826 51 12827
subst 12715 12720 12717 12823 12828
subst 12715 12717 12707 12718 12829
refl 12711
law 12831
subst 12714 12710 12707 12830 12832
+ 12697 1
+ 5 12824
= 12834 12835
spec 22 12679 9311
spec 12836 51 12837
subst 12706 12711 12708 12833 12838
subst 12706 12708 12681 12709 12839
refl 12702
law 12841
subst 12705 12701 12681 12840 12842
+ 12698 1
+ 51 12834
= 12844 12845
spec 11326 12680 11327
spec 12846 51 12847
subst 12700 12702 12682 12843 12848
s 12681
= 1 12699
+ 12681 0
s 12852
+ 12698 0
s 12854
= 12855 193
add0 12681
law 12857
refl 12853
law 12859
subst 12856 12852 12681 12858 12860
addS 12681 0
law 12862
subst 12700 12853 12850 12861 12863
refl 12691
law 12865
subst 12851 12691 12850 12864 12866
= 12688 193
= 12687 1
+ 1 12667
+ 1 12870
+ 51 12871
* 304 12872
+ 5 925
+ 5 12874
+ 51 12875
* 9525 12876
= 12877 1
+ 1 12676
+ 12872 12879
+ 5 12693
+ 12876 12881
= 12882 1
+ 12871 12879
+ 51 12884
+ 12875 12881
+ 51 12886
= 12887 304
= 12886 1
+ 12870 12879
+ 1 12890
+ 12874 12881
+ 5 12892
= 12893 8
= 12892 1
+ 12667 12879
+ 1 12896
+ 925 12881
+ 5 12898
= 12899 8
+ 925 8
+ 5 12737
= 12901 12902
spec 12744 1 12745
spec 12903 12676 12904
refl 12897
law 12906
subst 12900 12896 12678 12905 12907
+ 12874 1
= 12909 12902
spec 22 12667 9311
spec 12910 12879 12911
subst 12895 12897 12679 12908 12912
refl 12891
law 12914
subst 12894 12890 12679 12913 12915
+ 12875 1
+ 5 12909
= 12917 12918
spec 22 12870 9311
spec 12919 12879 12920
subst 12889 12891 12680 12916 12921
refl 12885
law 12923
subst 12888 12884 12680 12922 12924
+ 12876 1
+ 51 12917
= 12926 12927
spec 11326 12871 11327
spec 12928 12879 12929
subst 12883 12885 12681 12925 12930
* 51 12872
* 1 12872
+ 12932 12933
* 51 12876
* 5 12876
+ 12935 12936
= 12937 1
+ 12872 12933
+ 12876 12936
= 12940 12926
= 12936 1
* 1 12871
+ 52 12943
* 5 12875
+ 9362 12945
= 12946 1
+ 1 12943
+ 5 12945
= 12949 8
= 12945 1
* 1 12870
+ 12667 12952
* 5 12874
+ 925 12954
= 12955 12737
* 5 8
+ 925 59
= 12957 12958
spec 73 1 9415
spec 12959 12667 12960
refl 12953
law 12962
subst 12956 12952 12675 12961 12963
spec 12959 12870 12960
subst 12951 12953 12676 12964 12965
refl 12948
law 12967
subst 12950 12943 12676 12966 12968
+ 1 12945
= 12946 12970
refl 12944
law 12972
subst 12971 52 1 9423 12973
subst 12947 12948 12879 12969 12974
spec 9430 12871 9431
subst 12942 12944 12879 12975 12976
refl 12939
law 12978
subst 12941 12933 12879 12977 12979
+ 1 12936
= 12937 12981
= 12935 1
* 51 12871
+ 11451 12984
* 51 12875
+ 11451 12986
= 12987 1
+ 51 12984
+ 51 12986
= 12990 304
= 12986 1
* 51 12870
+ 55 12993
* 51 12874
+ 218 12995
= 12996 1
+ 1 12993
+ 5 12995
= 12999 8
= 12995 1
* 51 12667
+ 55 13002
* 51 925
+ 218 13004
= 13005 1
+ 1 13002
+ 5 13004
= 13008 8
spec 56 12667 1705
refl 13007
law 13011
subst 13009 13002 12667 13010 13012
+ 1 13004
= 13005 13014
refl 13003
law 13016
subst 13015 55 1 9906 13017
subst 13006 13007 12870 13013 13018
spec 10759 1 10760
spec 10758 12667 13020
subst 13001 13003 12870 13019 13021
refl 12998
law 13023
subst 13000 12993 12870 13022 13024
+ 1 12995
= 12996 13026
refl 12994
law 13028
subst 13027 55 1 9906 13029
subst 12997 12998 12871 13025 13030
spec 10758 12870 13020
subst 12992 12994 12871 13031 13032
refl 12989
law 13034
subst 12991 12984 12871 13033 13035
+ 1 12986
= 12987 13037
refl 12985
law 13039
subst 13038 11451 51 11466 13040
subst 12988 12989 12872 13036 13041
spec 11473 12871 11474
subst 12983 12985 12872 13042 13043
refl 12934
law 13045
subst 12982 12932 12872 13044 13046
subst 12938 12939 12880 12980 13047
spec 9529 1 9530
spec 9528 12872 13049
subst 12878 12934 12880 13048 13050
subst 12878 12880 12681 12931 13051
* 304 12683
* 9525 12686
= 13054 9526
= 12686 1
* 304 304
* 9525 9525
= 13058 1
+ 304 12870
spec 11325 12870 11910
* 1 304
+ 11471 13062
* 51 9525
* 5 9525
+ 13064 13065
= 13066 1
+ 304 13062
+ 9525 13065
= 13069 11324
= 13065 1
+ 52 12667
+ 9362 925
+ 1 925
= 13073 13074
refl 13072
law 13076
subst 13075 52 1 9423 13077
spec 9430 1 9431
subst 13071 13072 12870 13078 13079
refl 13068
law 13081
subst 13070 13062 12870 13080 13082
+ 1 13065
= 13066 13084
= 13064 1
+ 11451 218
= 13087 1
+ 51 55
+ 51 218
= 13090 304
refl 13089
law 13092
subst 13091 55 1 9906 13093
+ 1 218
= 13087 13095
refl 11472
law 13097
subst 13096 11451 51 11466 13098
subst 13088 13089 304 13094 13099
spec 11473 1 11474
subst 13086 11472 304 13100 13101
refl 13063
law 13103
subst 13085 11471 304 13102 13104
subst 13067 13068 13060 13083 13105
spec 9528 304 13049
subst 13059 13063 13060 13106 13107
subst 13059 13060 12872 13061 13108
* 304 193
* 9525 6
= 13111 9526
refl 13110
law 13113
subst 13112 193 304 11933 13114
* 1 6
= 12686 13116
refl 12683
law 13118
subst 13117 193 304 11933 13119
subst 13056 13110 13057 13115 13120
subst 13056 13057 12872 13109 13121
refl 13053
law 13123
subst 13055 12683 12872 13122 13124
* 1 12686
= 12687 13126
refl 12684
law 13128
subst 13127 193 304 11933 13129
subst 12869 13053 12873 13125 13130
subst 12869 12873 12681 13052 13131
refl 12685
law 13133
subst 12868 12684 12681 13132 13134
subst 12690 12850 12691 12867 13135
subst 12690 12691 12682 12849 13136
subst 12689 12685 12682 13137 13134
+ 51 304
+ 51 12870
* 13139 13140
+ 51 9525
+ 51 12874
* 13142 13143
= 13144 1
+ 1 12879
+ 51 13146
+ 13140 13147
+ 5 12881
+ 51 13149
+ 13143 13150
= 13151 1
+ 12870 13147
+ 51 13153
+ 12874 13150
+ 51 13155
= 13156 304
= 13155 1
+ 12667 13147
+ 1 13159
+ 925 13150
+ 5 13161
= 13162 8
= 13161 1
+ 12667 13146
+ 51 13165
+ 925 13149
+ 51 13167
= 13168 304
= 13167 1
spec 12903 12879 12904
subst 13170 12897 12679 12908 13171
refl 13166
law 13173
subst 13169 13165 12679 13172 13174
spec 12739 13146 12746
subst 13164 13166 12707 13175 13176
refl 13160
law 13178
subst 13163 13159 12707 13177 13179
spec 12910 13147 12911
subst 13158 13160 12708 13180 13181
subst 13158 12708 12681 12709 13182
refl 13154
law 13184
subst 13157 13153 12681 13183 13185
+ 13143 1
+ 51 12909
= 13187 13188
spec 11326 12870 11327
spec 13189 13147 13190
subst 13152 13154 12682 13186 13191
* 51 13140
* 304 13140
+ 13193 13194
* 51 13143
* 9525 13143
+ 13196 13197
= 13198 1
+ 13140 13194
+ 13143 13197
= 13201 13187
= 13197 1
+ 1 12675
+ 13140 13204
+ 5 12692
+ 13143 13206
= 13207 1
+ 12870 13204
+ 51 13209
+ 12874 13206
+ 51 13211
= 13212 304
= 13211 1
+ 12667 13204
+ 1 13215
+ 925 13206
+ 5 13217
= 13218 8
spec 12903 12675 12904
refl 13216
law 13221
subst 13219 13215 12879 13220 13222
spec 12910 13204 12911
subst 13214 13216 13146 13223 13224
refl 13210
law 13226
subst 13213 13209 13146 13225 13227
spec 13189 13204 13190
subst 13208 13210 13147 13228 13229
* 1 13140
+ 13193 13231
* 5 13143
+ 13196 13233
= 13234 1
+ 13140 13231
+ 13143 13233
= 13237 13187
= 13233 1
+ 52 12952
+ 9362 12954
= 13241 1
+ 1 12952
+ 5 12954
= 13244 8
refl 13243
law 13246
subst 13245 12952 12675 12961 13247
+ 1 12954
= 13241 13249
refl 13240
law 13251
subst 13250 52 1 9423 13252
subst 13242 13243 13204 13248 13253
spec 9430 12870 9431
subst 13239 13240 13204 13254 13255
refl 13236
law 13257
subst 13238 13231 13204 13256 13258
+ 1 13233
= 13234 13260
= 13196 1
+ 11451 12993
+ 11451 12995
= 13264 1
+ 51 12993
+ 51 12995
= 13267 304
refl 13266
law 13269
subst 13268 12993 12870 13022 13270
= 13264 13026
refl 13263
law 13273
subst 13272 11451 51 11466 13274
subst 13265 13266 13140 13271 13275
spec 11473 12870 11474
subst 13262 13263 13140 13276 13277
refl 13232
law 13279
subst 13261 13193 13140 13278 13280
subst 13235 13236 13205 13259 13281
spec 9528 13140 13049
subst 13203 13232 13205 13282 13283
subst 13203 13205 13147 13230 13284
refl 13200
law 13286
subst 13202 13194 13147 13285 13287
+ 1 13197
= 13198 13289
refl 13195
law 13291
subst 13290 13193 13140 13278 13292
subst 13199 13200 13148 13288 13293
* 13142 1
+ 55 9526
= 13295 13296
spec 9529 304 9530
spec 13297 13140 13298
subst 13145 13195 13148 13294 13299
subst 13145 13148 12682 13192 13300
* 193 1
s 13302
* 13139 13303
* 13142 12672
= 13305 13295
= 12672 1
+ 12870 51
+ 12874 51
= 13309 1
+ 51 12667
+ 1 13311
spec 10791 12667 10793
+ 12667 51
+ 1 13314
+ 925 51
+ 5 13316
= 13317 8
= 12737 13074
spec 15 12667 1705
spec 13319 51 13320
refl 13315
law 13322
subst 13318 13314 13311 13321 13323
spec 12910 51 12911
subst 13310 13315 13312 13324 13325
subst 13310 13312 13140 13313 13326
s 12870
= 1 13309
+ 12870 0
s 13330
+ 12874 0
s 13332
= 13333 193
add0 12870
law 13335
refl 13331
law 13337
subst 13334 13330 12870 13336 13338
addS 12870 0
law 13340
subst 13310 13331 13328 13339 13341
refl 13308
law 13343
subst 13329 13308 13328 13342 13344
= 12672 193
= 12671 1
* 304 1
* 9525 5
= 13349 1
+ 55 12667
+ 218 925
= 13352 13074
refl 13351
law 13354
subst 13353 55 1 9906 13355
spec 9528 1 13049
subst 13350 13351 12870 13356 13357
= 12671 64
refl 13302
law 13360
subst 13359 193 304 11933 13361
subst 13347 13348 12870 13358 13362
refl 13303
law 13364
subst 13346 13302 12870 13363 13365
subst 13307 13328 13308 13345 13366
subst 13307 13308 13140 13327 13367
refl 13304
law 13369
subst 13306 13303 13140 13368 13370
* 1 12672
= 12673 13372
s 193
= 5735 1
+ 304 51
+ 9525 51
= 13377 1
+ 51 11914
+ 51 11886
= 13380 304
refl 13379
law 13382
subst 13381 11914 304 11916 13383
spec 11325 51 11910
subst 13378 13379 13139 13384 13385
s 304
= 1 13377
+ 304 0
s 13389
+ 9525 0
s 13391
= 13392 193
add0 304
law 13394
refl 13390
law 13396
subst 13393 13389 304 13395 13397
addS 304 0
law 13399
subst 13378 13390 13387 13398 13400
refl 13376
law 13402
subst 13388 13376 13387 13401 13403
= 5735 193
refl 13374
law 13406
subst 13405 193 304 11933 13407
subst 13375 13387 13376 13404 13408
subst 13375 13376 13139 13386 13409
* 13374 13303
refl 13411
law 13412
subst 13373 13374 13139 13410 13413
subst 12674 13304 13141 13371 13414
subst 12674 13141 12682 13301 13415
subst 12674 12682 12685 13138 13416
subst 12670 193 5 5589 13417
mp 12663 12664 13418
intro 13419
mp 12660 1705 13420
intro 13421
gen 13422
mp 196 12653 13423
intro 13424
dne 13425
intro 13426
gen 13427
mp 933 12651 13428
intro 13429
mp 308 3825 1705
mp 2604 13431 3832
intro 13432
mp 192 5546 13433
intro 13434
gen 13435
mp 924 13430 13436
intro 13437
imp 1263 908
imp 308 13439
all 13440
imp 13441 912
imp 13442 89
imp 13443 89
imp 308 13444
imp 13445 89
imp 13446 89
all 13447
imp 13448 89
imp 920 13449
all 13450
imp 1306 908
imp 308 13452
all 13453
imp 13454 200
imp 13455 89
imp 13456 89
imp 308 13457
imp 13458 89
imp 13459 89
all 13460
imp 13461 89
ind 920
= 59 168
imp 13464 89
all 13465
imp 13466 89
imp 1306 13467
imp 308 13468
all 13469
imp 102 89
imp 13470 13471
imp 13472 89
imp 13473 89
imp 483 13474
imp 13475 89
spec 13460 193 1705
mp 483 1705 11856
spec 2873 0 2876
mp 308 13479 1705
mp 1306 13480 1705
mp 1302 5711 13481
intro 13482
dne 13483
intro 13484
intro 13485
gen 13486
mp 13470 1705 13487
mp 102 13488 8667
intro 13489
mp 13473 13478 13490
intro 13491
mp 13476 13477 13492
intro 13493
mp 13462 13463 13494
imp 5880 908
imp 308 13496
all 13497
imp 13498 5616
imp 13499 89
imp 13500 89
imp 308 13501
imp 13502 89
imp 13503 89
all 13504
imp 13505 89
* 5 168
= 304 13507
imp 13508 89
all 13509
imp 13510 89
* 17 329
= 59 13512
imp 13513 89
all 13514
imp 13515 89
imp 1263 13516
imp 308 13517
all 13518
= 113 13507
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
imp 13519 13524
imp 13525 89
imp 13526 89
imp 13511 13527
imp 13528 89
spec 13504 13116 1705
spec 816 1 1705
spec 815 6 13531
mp 308 13532 1705
mp 1259 13533 5914
mp 13511 1705 13534
= 1 168
imp 13536 89
= 70 112
imp 13538 89
all 13539
imp 13540 89
= 70 148
imp 13542 89
all 13543
imp 13544 89
imp 13541 13545
spec 893 1 1705
spec 892 5 13547
spec 13546 168 13548
imp 562 993
imp 308 13550
spec 13551 1 1705
mp 308 13552 1705
spec 895 17 11159
spec 209 168 11157
mp 1263 13555 1705
mp 13537 13556 1705
mp 628 13554 13557
mp 451 13553 13558
mp 908 13549 13559
mp 13516 1705 13560
intro 13561
= 64 13507
spec 13514 5 1705
= 5387 13512
subst 2625 1 168 1705 2695
* 1 329
= 616 13567
spec 66 168 1705
spec 13568 5 13569
subst 13565 168 1 13566 13570
mp 13563 13564 13571
intro 13572
mp 13516 1705 13573
intro 13574
mp 13537 13562 13575
intro 13576
dne 13577
intro 13578
intro 13579
gen 13580
mp 13519 1705 13581
= 8 13507
imp 13583 89
all 13584
imp 13585 89
spec 5493 1 5494
spec 3546 13116 13587
mp 121 13588 1705
spec 903 1 1705
spec 902 6 13590
mp 1259 13591 5914
mp 13586 13589 13592
mp 13523 13582 13593
intro 13594
mp 13526 13535 13595
intro 13596
mp 13529 13530 13597
intro 13598
intro 13599
mp 121 1705 1705
intro 13601
intro 13602
mp 913 1705 13603
intro 13604
dne 13605
mp 121 13600 13606
intro 13607
mp 911 1705 1705
intro 13609
intro 13610
mp 913 1705 13611
intro 13612
dne 13613
mp 911 13608 13614
intro 13615
mp 914 1705 1705
intro 13617
intro 13618
mp 916 1705 13619
intro 13620
dne 13621
mp 914 13616 13622
intro 13623
mp 916 1705 7980
intro 13625
dne 13626
mp 308 13624 13627
intro 13628
mp 917 13629 1705
mp 13506 1705 13630
intro 13631
gen 13632
mp 919 1705 13633
intro 13634
dne 13635
intro 13636
gen 13637
mp 13451 13495 13638
gen 13639
mp 922 13438 13640
intro 13641
+ 9365 1
= 13643 69
imp 13644 89
all 13645
imp 13646 89
= 25 9365
imp 13648 89
all 13649
imp 13650 89
= 113 10178
imp 13652 89
all 13653
imp 13654 89
+ 10178 1
= 13656 5
imp 13657 89
all 13658
imp 13659 89
imp 13660 121
imp 13655 13661
spec 3547 9362 3548
spec 13662 59 13663
= 5 9362
imp 1814 121
spec 110 5 1705
spec 13666 9362 13667
= 1 9365
refl 9362
law 13670
subst 13669 9362 5 4440 13671
mp 13665 13668 13672
mp 13651 13664 13673
= 13656 148
imp 13675 89
all 13676
imp 13677 89
imp 308 13678
imp 1833 13679
= 147 3929
imp 13681 89
all 13682
imp 13683 89
imp 108 13684
imp 1941 13685
all 13686
= 1501 112
imp 13688 89
all 13689
imp 13690 89
* 252 17
+ 13692 1
= 13693 148
imp 13694 89
all 13695
imp 13696 89
imp 108 13697
imp 13691 13698
all 13699
all 13700
spec 157 5 1705
spec 13701 5 13702
spec 13687 51 13703
spec 13680 1 13704
mp 8011 13705 8013
mp 308 13706 1705
mp 13647 13674 13707
intro 13708
gen 13709
gen 13710
mp 904 13642 13711
intro 13712
+ 1643 1
= 13714 11886
imp 13715 89
all 13716
imp 13717 89
= 4804 18
imp 13719 89
all 13720
imp 13721 89
imp 13722 3544
all 13723
spec 166 5 1705
spec 13724 1 13725
spec 164 51 13726
= 169 11886
imp 13728 89
all 13729
imp 13730 89
= 13714 168
imp 13732 89
all 13733
imp 13734 89
+ 1646 1
= 13736 329
imp 13737 89
all 13738
imp 13739 89
= 13736 5
imp 13741 89
all 13742
imp 13743 89
imp 6700 13744
imp 13740 13745
= 1805 5
imp 13747 89
all 13748
imp 13749 89
imp 108 13750
imp 1809 13751
all 13752
spec 125 11886 1705
spec 13753 6 13754
spec 13746 11914 13755
= 11886 6
imp 11888 13744
spec 110 11886 1705
spec 13758 6 13759
refl 6
law 13761
subst 13536 6 9525 11903 13762
subst 11888 9525 6 13763 11887
mp 13757 13760 13764
mp 13735 13756 13765
= 7 11886
imp 13767 89
all 13768
imp 13769 89
= 330 168
imp 13771 89
all 13772
imp 13773 89
imp 186 6700
imp 13774 13775
spec 8070 193 8071
spec 13776 11914 13777
mp 173 13778 1705
= 193 11914
imp 11913 186
spec 110 193 1705
spec 13781 11914 13782
subst 11917 11914 304 11916 11931
subst 11913 304 11914 13784 11933
mp 13780 13783 13785
mp 13770 13779 13786
mp 13731 13766 13787
mp 13718 13727 13788
intro 13789
gen 13790
gen 13791
mp 897 13713 13792
intro 13793
= 3854 934
imp 13795 89
all 13796
imp 13797 89
* 112 64
= 13799 69
spec 13796 64 1705
* 127 1307
= 13802 1
* 882 5
* 3929 17
= 13805 5387
refl 13804
law 13807
subst 13806 882 17 1705 13808
= 1 13805
spec 4672 5 4679
subst 13810 13804 13799 13811 13808
subst 13803 13804 69 13809 13812
mp 13800 13801 13813
intro 13814
mp 13798 1705 13815
intro 13816
gen 13817
mp 885 1705 13818
intro 13819
dne 13820
intro 13821
gen 13822
gen 13823
gen 13824
mp 894 13794 13825
intro 13826
= 7 355
imp 13828 89
all 13829
imp 13830 89
imp 503 505
imp 393 505
= 330 253
imp 13834 89
all 13835
imp 13836 89
imp 13837 89
imp 451 13838
imp 13839 89
imp 13840 89
imp 5110 13841
imp 13842 89
imp 13843 89
all 13844
imp 13845 89
imp 387 13846
imp 495 13847
imp 13848 89
imp 13833 13849
imp 13850 89
imp 13851 89
imp 13832 13852
imp 13853 89
imp 859 13854
imp 204 13855
imp 797 13856
imp 387 13857
imp 495 13858
= 563 691
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
imp 562 13864
imp 13865 89
imp 13866 89
imp 2553 13867
imp 13868 89
imp 13869 89
all 13870
imp 13871 89
imp 499 13872
imp 1500 13873
imp 13874 89
imp 506 13875
imp 13876 89
imp 13877 89
imp 2626 13878
imp 13879 89
imp 13837 13880
imp 451 13881
imp 1394 13882
imp 499 13883
imp 1500 13884
all 13885
= 563 310
imp 13887 89
all 13888
imp 13889 89
imp 13890 89
imp 562 13891
imp 13892 89
imp 13893 89
imp 2285 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
imp 499 13899
imp 1746 13900
imp 13901 89
imp 506 13902
imp 13903 89
imp 13904 89
imp 2270 13905
imp 13906 89
imp 5568 13907
imp 451 13908
imp 1721 13909
imp 499 13910
imp 1746 13911
all 13912
all 13913
spec 592 17 1705
spec 13914 1 13915
spec 13886 5 13916
spec 13859 1 13917
mp 383 13918 1705
imp 797 308
imp 1394 308
all 13921
spec 835 17 1705
spec 2887 17 2888
mp 2885 13924 2890
mp 383 13925 1705
mp 499 13923 13926
spec 13922 5 13927
spec 13920 1 13928
mp 831 13929 1705
mp 308 13919 13930
mp 831 13931 1705
mp 92 13932 10892
+ 219 1
= 13934 355
imp 13935 89
all 13936
imp 13937 89
= 7 219
imp 13939 89
all 13940
imp 13941 89
= 169 6611
imp 13943 89
all 13944
imp 13945 89
+ 6611 1
= 13947 5
imp 13948 89
all 13949
imp 13950 89
imp 13951 186
imp 13946 13952
s 55
spec 10931 13954 10932
spec 13953 5387 13955
= 193 13954
spec 13781 13954 13782
= 1 219
= 219 1
= 219 193
refl 13954
law 13962
subst 13961 55 1 9906 13963
subst 13960 193 11914 11932 13964
subst 13960 11914 304 11916 13965
subst 13959 13954 304 13966 13963
subst 11913 304 13954 13967 11933
mp 13957 13958 13968
mp 13942 13956 13969
= 5464 355
imp 13971 89
all 13972
imp 13973 89
= 13934 148
imp 13975 89
all 13976
imp 13977 89
= 13947 146
imp 13979 89
all 13980
imp 13981 89
imp 5480 13951
imp 13982 13983
+ 6573 1
= 13985 17
imp 13986 89
all 13987
imp 13988 89
= 13985 5
imp 13990 89
all 13991
imp 13992 89
imp 108 13993
imp 13989 13994
all 13995
spec 125 13954 1705
spec 13996 70 13997
spec 13984 5387 13998
= 13947 3929
imp 14000 89
all 14001
imp 14002 89
imp 108 14003
imp 387 14004
imp 495 14005
= 13947 4673
imp 14007 89
all 14008
imp 14009 89
imp 108 14010
imp 387 14011
imp 1500 14012
all 14013
= 13947 148
imp 14015 89
all 14016
imp 14017 89
imp 108 14018
imp 387 14019
imp 383 14020
all 14021
all 14022
spec 852 51 1705
spec 14023 17 14024
spec 14014 1 14025
spec 14006 1 14026
mp 383 14027 1705
mp 308 14028 13930
mp 92 14029 10892
mp 13978 13999 14030
spec 5513 5387 5514
mp 11369 14032 11403
mp 13974 14031 14033
mp 13938 13970 14034
mp 13831 13933 14035
intro 14036
intro 14037
gen 14038
gen 14039
gen 14040
mp 881 13827 14041
intro 14042
+ 11988 1
= 14044 148
imp 14045 89
all 14046
imp 14047 89
= 842 11988
imp 14049 89
all 14050
imp 14051 89
= 1405 7667
imp 14053 89
all 14054
imp 14055 89
+ 7667 1
= 14057 5
imp 14058 89
all 14059
imp 14060 89
= 1405 5
imp 14062 89
all 14063
imp 14064 89
imp 14061 14065
imp 14056 14066
= 4572 17
imp 14068 89
all 14069
imp 14070 89
= 4572 5
imp 14072 89
all 14073
imp 14074 89
imp 108 14075
imp 14071 14076
all 14077
spec 125 11271 1705
spec 14078 3454 14079
spec 14067 70 14080
+ 146 51
+ 14082 1
= 14083 11988
imp 14084 89
all 14085
imp 14086 89
= 842 14082
imp 14088 89
all 14089
imp 14090 89
+ 1403 51
= 1405 14092
imp 14093 89
all 14094
imp 14095 89
+ 14092 1
= 14097 5
imp 14098 89
all 14099
imp 14100 89
imp 14101 14065
imp 14096 14102
+ 148 51
spec 14078 14104 14079
spec 14103 3454 14105
= 11271 14104
= 841 1
imp 14108 14065
spec 110 11271 1705
spec 14109 14104 14110
= 1 14082
= 14082 1
spec 12179 51 12180
= 14082 11914
refl 14104
law 14116
subst 14115 148 355 10689 14117
subst 14113 11498 11291 14114 14118
subst 14112 14104 11291 14119 14117
s 355
+ 6445 51
= 1 14122
= 14122 1
+ 6445 0
s 14125
= 14126 193
add0 355
law 14128
refl 11504
law 14130
subst 14127 11503 355 14129 14131
addS 355 0
law 14133
subst 14124 11504 14121 14132 14134
refl 11498
law 14136
subst 14123 11498 14121 14135 14137
= 841 193
refl 11271
law 14140
subst 14139 148 355 10689 14141
subst 14108 14121 11498 14138 14142
subst 14108 11498 11291 14114 14143
subst 14108 11291 14104 14120 14144
mp 14107 14111 14145
mp 14091 14106 14146
+ 146 17
+ 14148 1
= 14149 11988
imp 14150 89
all 14151
imp 14152 89
= 14083 14148
imp 14154 89
all 14155
imp 14156 89
+ 1403 112
= 14097 14158
imp 14159 89
all 14160
imp 14161 89
+ 14158 1
= 14163 5
imp 14164 89
all 14165
imp 14166 89
imp 14167 14101
imp 14162 14168
+ 4570 51
+ 14170 1
= 14171 17
imp 14172 89
all 14173
imp 14174 89
= 14171 5
imp 14176 89
all 14177
imp 14178 89
imp 108 14179
imp 14175 14180
all 14181
+ 148 5
spec 125 14104 1705
spec 14182 14183 14184
spec 14169 3454 14185
= 147 146
imp 14187 89
all 14188
imp 14189 89
+ 1403 1
= 14191 1403
imp 14192 89
all 14193
imp 14194 89
+ 1403 5
= 14097 14196
imp 14197 89
all 14198
imp 14199 89
imp 308 14200
imp 14195 14201
+ 4570 1
= 14203 4570
imp 14204 89
all 14205
imp 14206 89
+ 4570 17
+ 14208 1
+ 4570 5
= 14209 14210
imp 14211 89
all 14212
imp 14213 89
imp 108 14214
imp 14207 14215
all 14216
* 309 252
+ 14218 1
= 14219 112
imp 14220 89
all 14221
imp 14222 89
+ 14218 17
+ 14224 1
= 14225 135
imp 14226 89
all 14227
imp 14228 89
imp 108 14229
imp 14223 14230
all 14231
all 14232
spec 144 148 1705
spec 14233 148 14234
spec 14217 51 14235
spec 14202 5 14236
spec 92 148 1705
mp 14190 14237 14238
mp 387 14239 1705
mp 14157 14186 14240
= 14183 3454
= 14148 1
imp 14243 14167
spec 110 14183 1705
spec 14244 3454 14245
= 1 11988
subst 14247 3454 12311 12461 12459
+ 355 5
spec 12179 5 12180
= 14148 42
refl 14183
law 14252
subst 14251 148 355 10689 14253
subst 14243 14249 12311 14250 14254
subst 14243 12311 3454 14248 14255
mp 14242 14246 14256
mp 14153 14241 14257
mp 14087 14147 14258
mp 14052 14081 14259
= 14057 3929
imp 14261 89
all 14262
imp 14263 89
imp 121 14264
imp 3048 14265
* 748 17
+ 14267 1
= 14268 4673
imp 14269 89
all 14270
imp 14271 89
imp 108 14272
imp 3099 14273
all 14274
* 1882 17
+ 14276 1
= 14277 148
imp 14278 89
all 14279
imp 14280 89
imp 108 14281
imp 3162 14282
all 14283
all 14284
spec 157 329 1705
spec 14285 17 14286
spec 14275 5 14287
spec 14266 1 14288
mp 840 14289 1705
mp 108 14290 1705
mp 14048 14260 14291
intro 14292
intro 14293
intro 14294
gen 14295
gen 14296
gen 14297
gen 14298
mp 853 14043 14299
intro 14300
imp 783 308
all 14302
imp 833 14303
all 14304
imp 720 308
all 14306
ind 833
imp 354 721
spec 723 5 1705
spec 14309 1 14310
mp 720 14311 1705
subst 2625 1 51 14312 2695
spec 92 51 1705
subst 308 51 1 14313 14314
intro 14315
gen 14316
mp 14307 14308 14317
= 5 4662
imp 14319 89
imp 5110 14320
imp 14321 89
imp 14322 89
all 14323
imp 14324 89
imp 5051 14325
imp 4489 89
imp 4297 14327
all 14328
spec 808 17 1705
spec 14329 5 14330
spec 14326 1 14331
mp 783 14332 1705
mp 799 1705 1705
intro 14334
intro 14335
mp 801 1705 14336
intro 14337
dne 14338
subst 4644 5 798 14339 4646
spec 815 112 13531
imp 5110 308
spec 14342 1 1705
mp 797 1705 1705
intro 14344
intro 14345
mp 801 1705 14346
intro 14347
dne 14348
mp 797 14343 14349
mp 308 14341 14350
mp 945 14351 1705
subst 308 798 5 14340 14352
mp 387 1705 14353
intro 14354
gen 14355
mp 804 14333 14356
intro 14357
dne 14358
intro 14359
gen 14360
intro 14361
gen 14362
mp 14305 14318 14363
intro 14364
gen 14365
mp 836 14301 14366
intro 14367
+ 11451 1
= 14369 69
imp 14370 89
all 14371
imp 14372 89
= 304 11451
imp 14374 89
all 14375
imp 14376 89
= 14369 5
imp 14378 89
all 14379
imp 14380 89
imp 14381 308
imp 14377 14382
spec 2874 11451 2875
spec 14383 59 14384
= 51 11451
= 51 1
imp 14387 308
spec 110 51 1705
spec 14388 11451 14389
= 1 11451
refl 11451
law 14392
subst 14391 11451 51 11466 14393
mp 14386 14390 14394
mp 14377 14385 14395
= 14369 148
imp 14397 89
all 14398
imp 14399 89
imp 308 14400
imp 499 14401
= 8897 3929
imp 14403 89
all 14404
imp 14405 89
imp 108 14406
imp 945 14407
all 14408
spec 8912 5 8913
spec 14409 51 14410
spec 14402 1 14411
mp 387 14412 1705
mp 308 14413 1705
mp 14373 14396 14414
intro 14415
intro 14416
gen 14417
gen 14418
mp 817 14368 14419
intro 14420
imp 5116 89
= 112 2991
imp 14423 89
imp 5154 14424
imp 14425 89
imp 14426 89
all 14427
imp 14428 89
s 12522
= 7 14430
imp 14431 89
all 14432
imp 14433 89
* 1 14430
+ 14435 5
= 112 14436
imp 14437 89
all 14438
imp 14439 89
imp 14440 89
imp 14434 14441
imp 14442 89
imp 14443 89
all 14444
imp 6542 89
all 14446
imp 14447 89
all 14448
spec 746 5 1705
spec 14449 1 14450
spec 744 112 14451
= 127 4525
imp 14453 89
imp 5253 14454
imp 14455 89
imp 14456 89
all 14457
imp 14458 89
spec 14457 1 1705
= 127 225
imp 14461 89
all 14462
imp 14463 89
imp 14464 89
imp 223 14465
imp 14466 89
= 395 244
imp 14468 89
all 14469
imp 14470 89
imp 14471 89
imp 242 14472
imp 14473 89
= 395 519
imp 14475 89
all 14476
imp 14477 89
imp 14478 89
imp 518 14479
imp 14480 89
imp 14474 14481
imp 1445 14482
all 14483
all 14484
= 169 1450
imp 14486 89
all 14487
imp 14488 89
+ 1455 17
= 127 14490
imp 14491 89
all 14492
imp 14493 89
imp 14494 89
imp 14489 14495
imp 14496 89
imp 14497 89
imp 14485 14498
imp 14499 89
imp 14500 89
imp 14467 14501
imp 14502 89
imp 14503 89
all 14504
imp 14505 89
spec 5152 17 1705
= 217 6611
imp 14508 89
all 14509
imp 14510 89
+ 6616 51
= 112 14512
imp 14513 89
all 14514
imp 14515 89
imp 14516 89
imp 14511 14517
imp 14518 89
* 256 127
s 14520
= 403 14521
imp 14522 89
all 14523
imp 14524 89
* 1 14521
+ 14526 401
= 252 14527
imp 14528 89
all 14529
imp 14530 89
imp 14531 89
imp 14525 14532
imp 14533 89
imp 1208 14534
imp 510 14535
all 14536
all 14537
imp 14538 14444
imp 14539 89
imp 14540 89
imp 14519 14541
imp 14542 89
spec 14504 5 1705
mp 14519 1705 1705
= 330 1987
imp 14546 89
all 14547
imp 14548 89
* 1264 252
s 14550
= 514 14551
imp 14552 89
all 14553
imp 14554 89
* 1 14551
+ 14556 512
= 395 14557
imp 14558 89
all 14559
imp 14560 89
imp 14561 89
imp 14555 14562
imp 14563 89
imp 7363 14564
imp 14549 14565
* 256 395
s 14567
= 1512 14568
imp 14569 89
all 14570
imp 14571 89
* 1 14568
+ 14573 1510
= 309 14574
imp 14575 89
all 14576
imp 14577 89
imp 14578 89
imp 14572 14579
imp 14580 89
imp 1084 14581
imp 3053 14582
all 14583
spec 14584 5 1705
spec 14566 1 14585
= 1950 1882
imp 14587 89
all 14588
imp 14589 89
imp 7599 6700
imp 7859 14591
spec 8070 395 8071
spec 14592 748 14593
mp 510 14594 1705
spec 102 395 1705
mp 14590 14595 14596
mp 4493 14586 14597
mp 1208 14598 1705
intro 14599
intro 14600
gen 14601
gen 14602
mp 14538 1705 14603
mp 14443 14604 1705
intro 14605
mp 14540 14545 14606
intro 14607
mp 14543 14544 14608
intro 14609
mp 14506 14507 14610
intro 14611
mp 5154 1705 14612
* 4497 17
s 14614
= 693 14615
imp 14616 89
all 14617
imp 14618 89
* 1 14615
+ 14620 691
= 112 14621
imp 14622 89
all 14623
imp 14624 89
imp 14625 89
imp 14619 14626
imp 14627 89
= 563 14615
imp 14629 89
all 14630
imp 14631 89
+ 14620 127
= 112 14633
imp 14634 89
all 14635
imp 14636 89
imp 14637 89
imp 14632 14638
imp 14639 89
* 3017 112
s 14641
= 1557 14642
imp 14643 89
all 14644
imp 14645 89
* 1 14642
+ 14647 252
= 127 14648
imp 14649 89
all 14650
imp 14651 89
imp 14652 89
imp 14646 14653
imp 14654 89
= 7 14642
imp 14656 89
all 14657
imp 14658 89
+ 14647 5
= 127 14660
imp 14661 89
all 14662
imp 14663 89
imp 14664 89
imp 14659 14665
imp 14666 89
imp 14667 5264
imp 14655 14668
* 3060 127
s 14670
= 169 14671
imp 14672 89
all 14673
imp 14674 89
* 1 14671
+ 14676 17
= 252 14677
imp 14678 89
all 14679
imp 14680 89
imp 14681 89
imp 14675 14682
imp 14683 89
= 7 14671
imp 14685 89
all 14686
imp 14687 89
+ 14676 5
= 252 14689
imp 14690 89
all 14691
imp 14692 89
imp 14693 89
imp 14688 14694
imp 14695 89
imp 14696 104
imp 14684 14697
all 14698
imp 7363 104
imp 7351 14700
all 14701
all 14702
= 309 664
imp 14704 89
all 14705
imp 14706 89
imp 14707 89
imp 662 14708
imp 14709 89
= 309 676
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
imp 675 14715
imp 14716 89
imp 14717 104
imp 14710 14718
all 14719
all 14720
all 14721
spec 689 17 1705
spec 14722 5 14723
spec 14703 420 14724
spec 14699 112 14725
spec 14669 2991 14726
mp 14640 14727 1705
= 1557 531
imp 14729 89
all 14730
imp 14731 89
= 2290 748
imp 14733 89
all 14734
imp 14735 89
* 748 112
s 14737
= 7 14738
imp 14739 89
all 14740
imp 14741 89
* 1 14738
+ 14743 5
= 127 14744
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
imp 14742 14749
imp 14750 89
= 312 14642
imp 14752 89
all 14753
imp 14754 89
+ 14647 310
= 127 14756
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
imp 14755 14761
imp 14762 89
imp 14751 14763
imp 14736 14764
imp 4493 14535
all 14766
spec 14767 127 1705
spec 14765 1 14768
spec 92 420 1705
mp 14732 14769 14770
mp 14443 14771 1705
mp 14628 14728 14772
mp 14423 14613 14773
intro 14774
mp 14426 14460 14775
intro 14776
mp 14459 1705 14777
intro 14778
gen 14779
mp 14445 14452 14780
intro 14781
dne 14782
intro 14783
mp 771 1705 1705
intro 14785
intro 14786
mp 773 1705 14787
intro 14788
dne 14789
mp 771 14784 14790
intro 14791
mp 755 1705 1705
intro 14793
intro 14794
mp 773 1705 14795
intro 14796
dne 14797
mp 755 14792 14798
intro 14799
mp 774 1705 1705
intro 14801
intro 14802
mp 776 1705 14803
intro 14804
dne 14805
mp 774 14800 14806
intro 14807
mp 776 1705 7253
intro 14809
dne 14810
mp 232 14808 14811
intro 14812
mp 777 14813 1705
mp 14429 1705 14814
intro 14815
gen 14816
mp 779 1705 14817
intro 14818
dne 14819
mp 14422 1705 14820
intro 14821
gen 14822
mp 782 1705 14823
intro 14824
dne 14825
intro 14826
gen 14827
gen 14828
gen 14829
mp 809 14421 14830
intro 14831
imp 651 89
all 14833
+ 1032 5
= 14835 17
imp 14836 89
all 14837
imp 14838 89
imp 14839 89
imp 675 14840
imp 14841 89
imp 14842 89
all 14843
imp 14844 89
* 193 5
spec 735 14846 1705
spec 14845 17 14847
imp 683 89
all 14849
imp 14850 89
spec 14849 1 1705
= 14835 252
imp 14853 89
all 14854
imp 14855 89
imp 14856 89
imp 675 14857
imp 14858 89
imp 14859 683
* 958 1
+ 14861 5
= 14862 395
imp 14863 89
all 14864
imp 14865 89
imp 14866 89
imp 6410 14867
imp 14868 89
imp 14869 6419
all 14870
= 644 309
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
imp 242 14876
imp 14877 89
= 309 244
imp 14879 89
all 14880
imp 14881 89
imp 14882 89
imp 242 14883
imp 14884 89
imp 14878 14885
all 14886
all 14887
spec 740 112 1705
spec 14888 17 14889
spec 14871 5 14890
spec 14860 1 14891
mp 651 14892 1705
mp 251 14852 14893
intro 14894
mp 14851 1705 14895
intro 14896
gen 14897
mp 14834 14848 14898
intro 14899
dne 14900
gen 14901
gen 14902
gen 14903
mp 747 14832 14904
intro 14905
mp 242 1705 1705
intro 14907
intro 14908
mp 650 1705 14909
intro 14910
dne 14911
mp 242 1705 14912
mp 648 1705 1705
intro 14914
intro 14915
mp 650 1705 14916
intro 14917
dne 14918
spec 666 1 1705
= 252 1
+ 8778 17
= 14922 42
= 1032 663
spec 66 238 1705
spec 14924 1 14925
refl 644
law 14927
subst 14923 643 243 14926 14928
= 1 14922
subst 14930 644 127 1705 14928
subst 14921 644 244 14929 14931
mp 245 14920 14932
intro 14933
mp 668 1705 14934
intro 14935
gen 14936
mp 647 14919 14937
intro 14938
dne 14939
mp 248 14913 14940
intro 14941
intro 14942
gen 14943
gen 14944
gen 14945
gen 14946
mp 741 14906 14947
intro 14948
= 629 168
imp 14950 89
all 14951
imp 14952 89
imp 14953 89
imp 628 14954
imp 14955 89
imp 14956 89
all 14957
imp 14958 89
imp 734 14959
all 14960
= 7 168
imp 14962 89
all 14963
imp 14964 89
+ 12654 5
= 14966 0
imp 14967 89
all 14968
imp 14969 89
imp 14970 89
imp 14965 14971
imp 14972 89
imp 14973 89
all 14974
imp 14975 89
ind 734
+ 58 0
= 14978 0
imp 14979 89
all 14980
imp 14981 89
imp 14982 89
imp 483 14983
imp 14984 89
spec 14974 0 1705
* 193 0
+ 14987 0
= 14988 0
spec 14980 0 1705
* 6 0
+ 14991 0
= 14992 1
mul0 193
law 14994
add0 14987
law 14996
subst 14993 14987 0 14995 14997
mp 14989 14990 14998
intro 14999
mp 14982 13478 15000
intro 15001
mp 14985 14986 15002
intro 15003
mp 14976 14977 15004
+ 600 5
= 15006 329
imp 15007 89
all 15008
imp 15009 89
imp 15010 89
imp 10953 15011
imp 15012 89
imp 15013 89
all 15014
imp 15015 89
mp 728 1705 1705
intro 15017
intro 15018
mp 730 1705 15019
intro 15020
dne 15021
+ 12061 5
= 15023 420
imp 15024 89
all 15025
imp 15026 89
imp 15027 89
imp 11035 15028
imp 15029 89
imp 15030 89
all 15031
imp 15032 89
= 6 329
imp 15034 89
= 6650 420
imp 15036 89
all 15037
imp 15038 89
+ 600 168
= 15040 329
imp 15041 89
all 15042
imp 15043 89
imp 15044 89
imp 15039 15045
imp 15046 89
spec 15031 6 1705
imp 11885 89
= 1265 5
imp 15050 89
all 15051
imp 15052 89
imp 15049 15053
imp 6700 15054
spec 210 6 1705
spec 15055 329 15056
mp 8019 15057 1705
mp 15035 15058 1705
mp 15039 1705 15059
+ 616 6
= 15061 168
spec 15042 1 1705
+ 421 168
= 15064 1
s 629
+ 421 17
s 15067
= 15068 193
refl 15066
law 15070
subst 15069 629 17 1705 15071
addS 616 5
law 15073
subst 15065 15066 168 15072 15074
mp 15062 15063 15075
intro 15076
mp 15044 15060 15077
intro 15078
mp 15047 15048 15079
intro 15080
mp 15033 1705 15081
intro 15082
+ 600 0
= 15084 329
imp 15085 89
all 15086
imp 15087 89
imp 15088 89
imp 8886 15089
imp 15090 89
spec 15031 0 1705
mp 8886 1705 2262
* 329 193
+ 15094 0
= 15095 168
spec 15086 193 1705
* 420 6
+ 15098 0
= 15099 1
+ 616 329
+ 421 420
= 15102 1
+ 64 1
+ 64 168
= 15104 15105
= 1 420
subst 13536 6 329 1705 13762
refl 329
law 15109
subst 15107 329 6 15108 15110
+ 58 6
refl 15112
law 15113
subst 15106 6 329 15111 15114
subst 15103 15061 168 15075 15115
mulS 329 1
law 15117
add0 15094
law 15119
subst 15100 15094 15101 15118 15120
subst 15100 15101 168 15116 15121
mp 15096 15097 15122
intro 15123
mp 15088 15093 15124
intro 15125
mp 15091 15092 15126
intro 15127
mp 15033 1705 15128
intro 15129
mp 15035 15083 15130
intro 15131
dne 15132
mp 15033 1705 15133
intro 15134
gen 15135
mp 727 15022 15136
intro 15137
dne 15138
intro 15139
mp 628 1705 1705
intro 15141
intro 15142
mp 730 1705 15143
intro 15144
dne 15145
mp 628 15140 15146
mp 15016 1705 15147
intro 15148
gen 15149
mp 733 1705 15150
intro 15151
dne 15152
intro 15153
gen 15154
mp 14961 15005 15155
gen 15156
mp 736 14949 15157
intro 15158
= 5 51
= 17 51
= 563 6611
imp 15162 89
all 15163
imp 15164 89
+ 6616 127
= 112 15166
imp 15167 89
all 15168
imp 15169 89
imp 15170 89
imp 15165 15171
imp 15172 89
= 112 1
imp 6624 15174
imp 15173 15175
= 169 6573
imp 15177 89
all 15178
imp 15179 89
+ 6578 17
= 127 15181
imp 15182 89
all 15183
imp 15184 89
imp 15185 89
imp 15180 15186
imp 15187 89
= 7 6573
imp 15189 89
all 15190
imp 15191 89
+ 6578 5
= 127 15193
imp 15194 89
all 15195
imp 15196 89
imp 15197 89
imp 15192 15198
imp 15199 89
imp 15200 104
imp 15188 15201
all 15202
= 395 664
imp 15204 89
all 15205
imp 15206 89
imp 15207 89
imp 662 15208
imp 15209 89
= 395 676
imp 15211 89
all 15212
imp 15213 89
imp 15214 89
imp 675 15215
imp 15216 89
imp 15217 104
imp 15210 15218
all 15219
all 15220
all 15221
spec 689 5 1705
spec 15222 1 15223
spec 687 0 15224
spec 15203 17 15225
spec 15176 51 15226
mp 342 15227 1705
mp 232 15228 1705
intro 15229
mp 342 1705 1705
intro 15231
intro 15232
mp 710 1705 15233
intro 15234
dne 15235
mp 342 15230 15236
intro 15237
mp 709 1705 1705
intro 15239
intro 15240
mp 710 1705 15241
intro 15242
dne 15243
mp 709 15238 15244
intro 15245
mp 711 1705 1705
intro 15247
intro 15248
mp 713 1705 15249
intro 15250
dne 15251
mp 711 15246 15252
intro 15253
mp 713 1705 7253
intro 15255
dne 15256
mp 232 15254 15257
intro 15258
mp 714 15259 1705
mp 15161 1705 15260
intro 15261
gen 15262
mp 716 1705 15263
intro 15264
dne 15265
mp 15160 1705 15266
intro 15267
gen 15268
mp 719 1705 15269
intro 15270
dne 15271
intro 15272
gen 15273
gen 15274
mp 724 15159 15275
intro 15276
+ 1032 17
= 15278 252
imp 15279 89
all 15280
imp 15281 89
imp 15282 89
imp 662 15283
imp 15284 89
+ 8939 112
= 15286 395
imp 15287 89
all 15288
imp 15289 89
imp 15290 89
imp 8759 15291
imp 15292 89
= 7 8127
imp 15294 89
all 15295
imp 15296 89
+ 8939 5
= 15298 395
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
imp 15297 15303
imp 15304 89
imp 15305 1814
imp 15293 15306
+ 8951 17
= 15308 309
imp 15309 89
all 15310
imp 15311 89
imp 15312 89
imp 8162 15313
imp 15314 89
= 7 8158
imp 15316 89
all 15317
imp 15318 89
+ 8951 5
= 15320 309
imp 15321 89
all 15322
imp 15323 89
imp 15324 89
imp 15319 15325
imp 15326 89
imp 15327 104
imp 15315 15328
all 15329
= 617 400
imp 15331 89
all 15332
imp 15333 89
imp 15334 89
imp 615 15335
imp 15336 89
= 629 400
imp 15338 89
all 15339
imp 15340 89
imp 15341 89
imp 628 15342
imp 15343 89
imp 15344 104
imp 15337 15345
all 15346
all 15347
spec 641 127 1705
spec 15348 237 15349
spec 15330 5 15350
spec 15307 1 15351
+ 8132 5
= 395 15353
imp 15354 89
all 15355
imp 15356 89
imp 15357 89
imp 15297 15358
imp 15359 89
imp 15360 15305
+ 8973 5
= 15362 309
imp 15363 89
all 15364
imp 15365 89
imp 15366 89
imp 1075 15367
imp 15368 89
imp 1084 15369
all 15370
= 400 244
imp 15372 89
all 15373
imp 15374 89
imp 15375 89
imp 242 15376
imp 15377 89
= 644 400
imp 15379 89
all 15380
imp 15381 89
imp 15382 89
imp 242 15383
imp 15384 89
imp 15378 15385
all 15386
all 15387
spec 655 127 1705
spec 15388 112 15389
spec 15371 17 15390
spec 15361 5 15391
mp 671 15392 1705
mp 15285 15352 15393
spec 15361 1 15391
mp 683 15395 1705
mp 14859 15394 15396
intro 15397
intro 15398
gen 15399
gen 15400
gen 15401
gen 15402
gen 15403
mp 690 15277 15404
intro 15405
mp 250 1705 14909
intro 15407
dne 15408
mp 242 1705 15409
spec 15280 1 1705
= 14922 1
subst 15412 244 127 8700 14929
mp 645 15411 15413
intro 15414
mp 15282 1705 15415
intro 15416
gen 15417
mp 247 8690 15418
intro 15419
dne 15420
mp 648 15410 15421
intro 15422
intro 15423
gen 15424
gen 15425
gen 15426
gen 15427
mp 656 15406 15428
intro 15429
imp 602 89
all 15431
= 598 15067
= 2238 4754
= 127 112
imp 15434 15435
= 4735 13
= 252 5
imp 15437 15438
all 15439
spec 46 112 1705
spec 15440 17 15441
spec 15436 421 15442
+ 12522 127
= 15444 1
= 395 1
+ 12061 112
+ 12522 112
= 15447 15448
spec 1816 1 1817
= 330 531
imp 15451 89
all 15452
imp 15453 89
= 563 748
imp 15455 89
all 15456
imp 15457 89
+ 532 112
= 15459 395
+ 12061 127
= 15461 395
imp 15462 204
imp 15460 15463
imp 15458 15464
= 1557 1882
imp 15466 89
all 15467
imp 15468 89
+ 1449 127
= 15470 309
* 748 1
+ 15472 252
= 15473 309
imp 15474 204
imp 15471 15475
imp 15469 15476
all 15477
= 2290 1987
imp 15479 89
all 15480
imp 15481 89
+ 1883 252
= 15483 400
* 1882 1
+ 15485 17
= 15486 400
imp 15487 204
imp 15484 15488
imp 15482 15489
all 15490
all 15491
= 563 3049
imp 15493 89
all 15494
imp 15495 89
+ 1988 112
= 15497 511
* 1987 1
+ 15499 17
= 15500 511
imp 15501 204
imp 15498 15502
imp 15496 15503
all 15504
all 15505
all 15506
= 598 1509
= 601 1509
imp 15509 204
imp 15508 15510
imp 597 15511
all 15512
all 15513
all 15514
all 15515
spec 610 252 1705
spec 15516 127 15517
spec 15507 17 15518
spec 15492 112 15519
spec 15478 1 15520
spec 15465 5 15521
mp 15454 15522 1705
mp 602 15523 1705
mp 599 15524 1705
mp 108 15450 15525
= 1557 748
imp 15527 89
all 15528
imp 15529 89
= 15444 395
= 15447 395
imp 15532 451
imp 15531 15533
imp 15530 15534
= 2290 1882
imp 15536 89
all 15537
imp 15538 89
+ 1449 252
= 15540 309
+ 15472 127
= 15542 309
imp 15543 204
imp 15541 15544
imp 15539 15545
all 15546
= 2349 1987
imp 15548 89
all 15549
imp 15550 89
+ 1883 395
= 15552 400
imp 15553 15488
imp 15551 15554
all 15555
all 15556
spec 15507 112 15518
spec 15557 17 15558
spec 15547 5 15559
spec 15535 1 15560
mp 597 15561 1705
mp 599 15562 1705
mp 602 15563 1705
mp 204 15526 15564
subst 4644 5 1 15565 4646
subst 2625 1 5 15566 2695
refl 15067
law 15568
subst 15449 5 1 15567 15569
= 1 15459
refl 601
law 15572
subst 15571 601 252 1705 15573
subst 15446 601 15067 15570 15574
subst 15445 252 15067 15575 1705
mp 15433 15443 15576
mp 5263 1705 15577
intro 15578
gen 15579
mp 15432 1705 15580
intro 15581
dne 15582
mp 37 1705 15583
intro 15584
gen 15585
mp 620 1705 15586
intro 15587
dne 15588
intro 15589
mp 633 1705 1705
intro 15591
intro 15592
mp 635 1705 15593
intro 15594
dne 15595
mp 633 15590 15596
intro 15597
mp 635 1705 15143
intro 15599
dne 15600
mp 628 15598 15601
intro 15602
mp 636 15603 1705
intro 15604
mp 621 1705 1705
intro 15606
intro 15607
mp 623 1705 15608
intro 15609
dne 15610
mp 621 15605 15611
intro 15612
mp 615 1705 1705
intro 15614
intro 15615
mp 623 1705 15616
intro 15617
dne 15618
mp 615 15613 15619
intro 15620
mp 624 15621 1705
intro 15622
intro 15623
gen 15624
gen 15625
gen 15626
gen 15627
mp 642 15430 15628
intro 15629
s 15444
+ 15631 1
= 15632 15444
imp 15633 89
all 15634
imp 15635 89
spec 181 598 1705
+ 15459 1
= 15638 15444
imp 15639 89
all 15640
imp 15641 89
= 15632 15459
imp 15643 89
all 15644
imp 15645 89
+ 14737 252
s 15647
+ 15648 1
+ 14267 127
= 15649 15650
imp 15651 89
all 15652
imp 15653 89
+ 15650 1
= 15655 5
imp 15656 89
all 15657
imp 15658 89
= 15649 5
imp 15660 89
all 15661
imp 15662 89
imp 15659 15663
imp 15654 15664
* 1882 127
+ 15666 395
s 15667
+ 15668 1
= 15669 17
imp 15670 89
all 15671
imp 15672 89
= 15669 5
imp 15674 89
all 15675
imp 15676 89
imp 108 15677
imp 15673 15678
all 15679
s 598
spec 125 15681 1705
spec 15680 601 15682
spec 15665 598 15683
+ 12522 531
+ 15685 1
= 15686 15459
imp 15687 89
all 15688
imp 15689 89
= 15632 15685
imp 15691 89
all 15692
imp 15693 89
+ 14737 748
= 15649 15695
imp 15696 89
all 15697
imp 15698 89
+ 15695 1
= 15700 5
imp 15701 89
all 15702
imp 15703 89
imp 15704 15663
imp 15699 15705
spec 15680 15102 15682
spec 15706 601 15707
+ 12522 420
+ 15709 1
= 15710 15685
imp 15711 89
all 15712
imp 15713 89
= 15632 15709
imp 15715 89
all 15716
imp 15717 89
+ 14737 531
= 15649 15719
imp 15720 89
all 15721
imp 15722 89
+ 15719 1
= 15724 5
imp 15725 89
all 15726
imp 15727 89
imp 15728 15663
imp 15723 15729
+ 421 329
spec 15680 15731 15682
spec 15730 15102 15732
= 15681 15731
= 15631 1
imp 15735 15663
spec 110 15681 1705
spec 15736 15731 15737
= 1 15709
addS 421 112
law 15740
refl 15731
law 15742
subst 15739 15731 15681 15741 15743
mp 15734 15738 15744
mp 15718 15733 15745
+ 12522 1
= 15747 12522
imp 15748 89
all 15749
imp 15750 89
+ 14737 1
= 15752 14737
imp 15753 89
all 15754
imp 15755 89
+ 14737 5
= 15724 15757
imp 15758 89
all 15759
imp 15760 89
imp 2319 15761
imp 15756 15762
+ 15666 1
= 15764 15666
imp 15765 89
all 15766
imp 15767 89
+ 15666 17
+ 15769 1
+ 15666 5
= 15770 15771
imp 15772 89
all 15773
imp 15774 89
imp 108 15775
imp 15768 15776
all 15777
+ 7114 1
= 15779 112
imp 15780 89
all 15781
imp 15782 89
+ 7114 17
+ 15784 1
= 15785 135
imp 15786 89
all 15787
imp 15788 89
imp 108 15789
imp 15783 15790
all 15791
all 15792
spec 144 421 1705
spec 15793 421 15794
spec 15778 329 15795
spec 15763 420 15796
spec 92 421 1705
mp 15751 15797 15798
mp 597 15799 1705
mp 15714 15746 15800
mp 15694 15708 15801
+ 532 1
= 15803 15459
imp 15804 89
all 15805
imp 15806 89
= 15686 532
imp 15808 89
all 15809
imp 15810 89
= 15700 14267
imp 15812 89
all 15813
imp 15814 89
= 14268 5
imp 15816 89
all 15817
imp 15818 89
imp 15819 15704
imp 15815 15820
+ 15666 1882
+ 15822 1
= 15823 17
imp 15824 89
all 15825
imp 15826 89
= 15823 5
imp 15828 89
all 15829
imp 15830 89
imp 108 15831
imp 15827 15832
all 15833
spec 125 15102 1705
spec 15834 600 15835
spec 15821 601 15836
* 531 168
+ 15838 1
= 15839 532
imp 15840 89
all 15841
imp 15842 89
= 15686 15838
imp 15844 89
all 15845
imp 15846 89
* 748 329
= 15700 15848
imp 15849 89
all 15850
imp 15851 89
+ 15848 1
= 15853 5
imp 15854 89
all 15855
imp 15856 89
imp 15857 15704
imp 15852 15858
spec 15834 15098 15835
spec 15859 600 15860
= 15102 15098
= 15685 1
imp 15863 15704
spec 110 15102 1705
spec 15864 15098 15865
= 1 15838
mulS 420 5
law 15868
refl 15098
law 15870
subst 15867 15098 15102 15869 15871
mp 15862 15866 15872
mp 15847 15861 15873
= 15853 1449
imp 15875 89
all 15876
imp 15877 89
imp 6700 15878
imp 14736 15879
= 2349 1882
imp 15881 89
all 15882
imp 15883 89
= 14277 1883
imp 15885 89
all 15886
imp 15887 89
imp 108 15888
imp 15884 15889
all 15890
= 2390 112
imp 15892 89
all 15893
imp 15894 89
* 1987 17
+ 15896 1
= 15897 148
imp 15898 89
all 15899
imp 15900 89
imp 108 15901
imp 15895 15902
all 15903
all 15904
spec 157 420 1705
spec 15905 420 15906
spec 15891 6 15907
spec 15880 1 15908
mp 14732 15909 14770
mp 186 15910 1705
mp 15843 15874 15911
mp 15811 15837 15912
= 601 601
spec 15805 17 1705
mp 15914 15915 15573
intro 15916
mp 15807 15913 15917
mp 15690 15802 15918
mp 15646 15684 15919
= 601 598
= 15459 1
imp 15922 15659
spec 110 601 1705
spec 15923 598 15924
= 1 15444
refl 598
law 15927
subst 15926 598 252 1705 15928
subst 15922 252 598 15929 1705
mp 15921 15925 15930
mp 15642 15920 15931
mp 15636 15637 15932
intro 15933
imp 204 89
spec 485 5 2783
mp 15935 15936 1705
mp 186 15934 15937
intro 15938
dne 15939
intro 15940
intro 15941
intro 15942
gen 15943
gen 15944
gen 15945
gen 15946
gen 15947
gen 15948
mp 611 15630 15949
intro 15950
imp 5490 1253
imp 1500 15952
spec 5689 112 5690
spec 15953 51 15954
mp 495 15955 1705
mp 503 15956 1705
mp 5683 5684 15957
intro 15958
dne 15959
intro 15960
mp 504 1705 15961
= 113 0
imp 15963 89
all 15964
imp 15965 89
imp 1117 308
imp 945 15967
spec 2874 17 2875
spec 15968 0 15969
mp 499 15970 1705
imp 15174 1117
spec 110 17 1705
spec 15972 0 15973
mp 505 15974 1705
mp 15966 15971 15975
mp 1302 5711 15976
intro 15977
dne 15978
intro 15979
mp 506 1705 15980
spec 574 1 1705
mp 456 8088 1705
intro 15983
mp 459 6325 15984
intro 15985
mp 462 15982 15986
intro 15987
intro 15988
intro 15989
mp 578 15981 15990
intro 15991
mp 581 15962 15992
intro 15993
intro 15994
intro 15995
intro 15996
intro 15997
intro 15998
gen 15999
gen 16000
gen 16001
gen 16002
mp 593 15951 16003
intro 16004
mp 186 1705 15937
intro 16006
dne 16007
intro 16008
gen 16009
gen 16010
mp 491 16005 16011
intro 16012
imp 2625 89
spec 209 5 11157
imp 912 451
spec 206 5 1705
spec 16016 1 16017
mp 200 16018 1705
mp 204 16015 16019
spec 13666 1 13667
subst 2625 1 5 1705 2695
mp 104 16021 16022
mp 108 1705 16023
intro 16024
mp 16014 16020 16025
intro 16026
gen 16027
gen 16028
mp 487 16013 16029
intro 16030
imp 97 483
spec 175 0 1705
spec 16032 1 16033
mp 97 16034 3535
gen 16035
mp 484 16031 16036
intro 16037
mp 470 1705 1705
intro 16039
intro 16040
mp 472 1705 16041
intro 16042
dne 16043
mp 467 1705 1705
intro 16045
intro 16046
mp 469 16044 16047
intro 16048
dne 16049
mp 383 16050 1705
mp 387 16051 1705
intro 16052
intro 16053
intro 16054
gen 16055
gen 16056
gen 16057
mp 479 16038 16058
intro 16059
imp 709 276
imp 16061 89
imp 16062 89
imp 232 16063
imp 16064 89
imp 16065 89
all 16066
imp 16067 89
imp 16068 89
all 16069
imp 16070 89
= 7 6610
imp 16072 89
all 16073
imp 16074 89
imp 16075 89
imp 308 16076
imp 16077 89
imp 16078 89
imp 16071 16079
imp 16080 89
spec 366 51 1705
spec 287 5 1705
mp 16071 1705 16083
= 1 6610
refl 218
law 16086
subst 16085 218 5 10748 16087
subst 186 5 218 16088 1705
mp 16075 7978 16089
intro 16090
mp 16078 16084 16091
intro 16092
mp 16081 16082 16093
intro 16094
intro 16095
intro 16096
mp 370 5679 16097
intro 16098
mp 373 5678 16099
intro 16100
intro 16101
gen 16102
gen 16103
mp 379 16060 16104
intro 16105
= 51 225
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
imp 223 16111
imp 16112 89
= 51 244
imp 16114 89
all 16115
imp 16116 89
imp 16117 89
imp 242 16118
imp 16119 89
s 452
+ 16121 1
= 16122 258
imp 16123 89
all 16124
imp 16125 89
+ 263 452
= 51 16127
imp 16128 89
all 16129
imp 16130 89
imp 16131 89
imp 16126 16132
imp 16133 89
imp 16120 16134
imp 236 16135
all 16136
all 16137
imp 16113 89
imp 16138 16139
imp 16140 89
imp 16141 89
imp 16113 16142
imp 16143 89
imp 16144 89
all 16145
imp 16146 89
spec 285 51 1705
s 11451
= 217 16149
imp 16150 89
all 16151
imp 16152 89
* 1 16149
+ 16154 51
= 51 16155
imp 16156 89
all 16157
imp 16158 89
imp 16159 89
imp 16153 16160
imp 16161 89
* 168 51
s 16163
= 7 16164
imp 16165 89
all 16166
imp 16167 89
* 1 16164
+ 16169 5
= 51 16170
imp 16171 89
all 16172
imp 16173 89
imp 16174 89
imp 16168 16175
imp 16176 89
+ 14121 1
* 256 51
s 16179
= 16178 16180
imp 16181 89
all 16182
imp 16183 89
* 1 16180
+ 16185 355
= 51 16186
imp 16187 89
all 16188
imp 16189 89
imp 16190 89
imp 16184 16191
imp 16192 89
imp 16177 16193
imp 236 16194
all 16195
all 16196
imp 16162 89
imp 16197 16198
imp 16199 89
imp 16200 89
imp 16162 16201
imp 16202 89
spec 16145 51 1705
+ 216 0
= 16205 16149
spec 16151 0 1705
= 16205 1
+ 51 51
= 1 16149
= 16149 1
= 1 16209
= 16209 1
+ 51 0
s 16214
= 16215 193
add0 51
law 16217
refl 16215
law 16219
subst 16216 16214 51 16218 16220
addS 51 0
law 16222
subst 16213 16215 216 16221 16223
refl 16209
law 16225
subst 16212 16209 216 16224 16226
= 16149 193
refl 16149
law 16229
subst 16228 11451 51 11466 16230
subst 16211 216 16209 16227 16231
subst 16210 16149 16209 16232 16230
+ 16209 0
add0 16209
law 16235
= 16205 11919
refl 16205
law 16238
subst 16237 216 16209 16227 16239
subst 16208 16234 16209 16236 16240
subst 16208 16209 16149 16233 16241
mp 16206 16207 16242
intro 16243
mp 16153 1705 16244
* 0 16149
+ 16246 51
= 51 16247
spec 16157 0 1705
= 1 16247
= 16247 1
+ 0 51
spec 3 51 1705
= 16247 11914
= 16246 1
* 0 16209
spec 49 16209 1705
= 16246 48
refl 16246
law 16259
subst 16258 16149 16209 16232 16260
subst 16255 16256 0 16257 16261
refl 16247
law 16263
subst 16254 16246 0 16262 16264
subst 16251 16252 51 16253 16265
subst 16250 16247 51 16266 16264
mp 16248 16249 16267
intro 16268
mp 16159 16245 16269
intro 16270
mp 16162 1705 16271
mp 16197 1705 8083
mp 16162 16273 16271
intro 16274
mp 16200 16272 16275
intro 16276
mp 16203 16204 16277
intro 16278
mp 16147 16148 16279
intro 16280
gen 16281
mp 288 16106 16282
intro 16283
spec 8070 1 8071
spec 10930 5 16285
spec 6937 1 6938
mp 108 16287 1705
mp 187 16288 1705
mp 186 16286 16289
mp 204 16290 1705
mp 8056 8057 16291
intro 16292
dne 16293
intro 16294
intro 16295
gen 16296
gen 16297
mp 215 16284 16298
intro 16299
spec 838 1 1705
+ 420 5
= 16302 1
= 1 133
refl 135
law 16305
subst 16304 135 17 1705 16306
subst 5267 17 135 16307 5275
= 16302 128
+ 51 4754
+ 112 193
+ 127 6
= 1 16312
= 16312 1
+ 127 9525
= 16315 1
+ 51 4803
= 16317 304
spec 2239 1 2240
refl 4784
law 16320
subst 16318 113 4754 16319 16321
+ 127 304
+ 51 128
= 16323 16324
spec 9762 51 9763
spec 16325 1 16326
subst 16316 4784 16310 16322 16327
= 16312 128
refl 16311
law 16330
subst 16329 193 304 11933 16331
subst 16314 4783 16310 16328 16332
subst 16313 16311 16310 16333 16331
+ 2236 1
+ 4781 5
= 16336 1
+ 4781 1
= 16338 16324
spec 11326 112 11327
spec 16339 1 16340
subst 16337 4784 16310 16322 16341
= 16302 13
refl 330
law 16344
subst 16343 329 2236 2260 16345
subst 16303 16335 16310 16342 16346
subst 16303 16310 16311 16334 16347
subst 16309 193 5 5589 16348
subst 16303 135 17 16308 16349
mp 1601 16301 16350
intro 16351
mp 840 1705 16352
intro 16353
gen 16354
mp 196 5547 16355
intro 16356
dne 16357
mp 1604 1705 16358
intro 16359
= 112 113
subst 16361 0 1 3832 4478
subst 15174 25 5 1705 16362
mp 37 1705 16363
intro 16364
dne 16365
mp 1604 1705 16366
intro 16367
mp 192 16360 16368
intro 16369
dne 16370
mp 1604 1705 16371
intro 16372
gen 16373
mp 107 1705 16374
intro 16375
dne 16376
intro 16377
intro 16378
gen 16379
gen 16380
mp 211 16300 16381
intro 16382
= 8 168
imp 16384 89
all 16385
imp 16386 89
imp 488 16387
all 16388
imp 206 16389
all 16390
imp 97 89
imp 16392 1306
all 16393
ind 206
mp 97 1705 3535
intro 16396
dne 16397
intro 16398
gen 16399
mp 16394 16395 16400
= 25 329
imp 16402 89
all 16403
imp 16404 89
spec 175 1 1705
spec 174 17 16406
imp 5616 562
spec 16408 1 1705
= 563 6
imp 16410 89
all 16411
imp 16412 89
imp 1117 16413
spec 175 17 1705
spec 16414 1 16415
mp 121 16416 1705
subst 1608 193 5 5589 16417
mp 1604 1705 16418
intro 16419
mp 912 16409 16420
mp 451 16407 16421
subst 5880 193 5 5589 16422
mp 16405 1705 16423
intro 16424
gen 16425
mp 196 5547 16426
intro 16427
dne 16428
mp 16387 1705 16429
intro 16430
spec 97 6 1705
subst 1263 0 1 3832 16432
mp 16387 1705 16433
intro 16434
mp 192 16431 16435
intro 16436
dne 16437
intro 16438
gen 16439
intro 16440
gen 16441
mp 16391 16401 16442
mp 207 16383 16443
intro 16444
= 193 0
imp 16446 89
= 6 193
imp 16448 89
all 16449
imp 16450 89
imp 16447 16451
imp 198 16452
all 16453
imp 297 89
= 0 193
imp 16456 89
all 16457
imp 16458 89
imp 16455 16459
ind 198
mp 297 1705 2613
intro 16462
dne 16463
intro 16464
mp 16460 16461 16465
= 193 193
spec 16449 1 1705
refl 193
law 16469
mp 16467 16468 16470
intro 16471
intro 16472
intro 16473
gen 16474
mp 16454 16466 16475
mp 199 16445 16476
intro 16477
mp 186 16286 1705
spec 110 1 1705
spec 109 5 16480
subst 4644 5 1 1705 4646
mp 2625 16481 16482
mp 204 16479 16483
mp 8056 8057 16484
intro 16485
intro 16486
gen 16487
gen 16488
mp 190 16478 16489
intro 16490
nz 1
law 16492
+ 5 193
= 16494 11889
+ 1 6
= 16496 11919
imp 16497 1254
+ 1 168
= 16499 13
= 168 5
imp 16500 16501
all 16502
spec 46 193 1705
spec 16503 0 16504
spec 16498 5 16505
+ 17 6
= 16507 1
= 1 4472
refl 11889
law 16510
subst 16509 11889 5 11893 16511
subst 11870 5 11889 16512 1705
+ 17 9525
= 16514 1
+ 17 304
= 16516 11879
spec 9606 51 9607
spec 16517 1 16518
subst 16515 10790 11867 11877 16519
= 16507 25
refl 16494
law 16522
subst 16521 193 304 11933 16523
subst 16508 10789 11867 16520 16524
subst 16508 11867 7 11908 16525
subst 16508 7 11889 16513 16526
mp 16495 16506 16527
mp 16446 16493 16528
mp 89 1705 16529
intro 16530
gen 16531
mp 179 1705 16532
intro 16533
dne 16534
intro 16535
gen 16536
mp 182 16491 16537
intro 16538
spec 13772 1 1705
+ 329 5
= 16541 193
= 1 135
refl 25
law 16544
subst 16543 25 5 1705 16545
subst 4644 5 25 16546 4646
= 16541 1
+ 51 42
s 25
s 135
= 1 16551
= 16551 1
+ 42 51
+ 5 112
+ 16555 51
= 16556 1
+ 1 4728
spec 10791 17 10793
+ 1 1643
+ 5 1646
= 16561 8
refl 16560
law 16563
subst 16562 1643 4728 4757 16564
+ 16555 1
= 16566 9604
spec 22 17 9311
spec 16567 51 16568
subst 16557 16560 16558 16565 16569
subst 16557 16558 16549 16559 16570
s 42
= 1 16556
+ 42 0
s 16574
+ 16555 0
s 16576
= 16577 193
add0 42
law 16579
refl 16575
law 16581
subst 16578 16574 42 16580 16582
addS 42 0
law 16584
subst 16557 16575 16572 16583 16585
refl 16554
law 16587
subst 16573 16554 16572 16586 16588
= 16551 193
spec 4755 1 4756
refl 16550
law 16592
subst 16590 25 42 16591 16593
subst 16553 16572 16554 16589 16594
subst 16553 16554 16549 16571 16595
subst 16552 16550 16549 16596 16593
+ 2236 5
= 16598 1
+ 51 135
= 16600 304
refl 11879
law 16602
subst 16601 25 42 16591 16603
= 16335 4784
spec 11326 17 11327
spec 16605 1 16606
subst 16599 11879 16549 16604 16607
= 16541 13
refl 169
law 16610
subst 16609 168 4728 4771 16611
subst 16548 11878 16549 16608 16612
subst 16548 16549 16550 16597 16613
subst 16542 25 5 16547 16614
mp 170 16540 16615
intro 16616
mp 13774 1705 16617
intro 16618
gen 16619
mp 107 1705 16620
intro 16621
dne 16622
intro 16623
gen 16624
gen 16625
mp 176 16539 16626
intro 16627
spec 130 1 1705
+ 113 5
= 16630 18
= 4804 113
= 4803 112
imp 16632 16633
= 7519 8
= 7518 5
imp 16635 16636
all 16637
spec 40 113 1705
spec 16638 17 16639
spec 16634 5 16640
+ 4803 17
= 16642 1
+ 1 16555
+ 133 5
= 1 16645
= 16645 1
+ 4723 5
= 16648 1
+ 5 4754
spec 32 112 9622
+ 17 4803
= 16652 25
refl 9604
law 16654
subst 16653 113 4754 16319 16655
+ 4723 1
+ 17 128
= 16657 16658
spec 9269 112 9270
spec 16659 1 16660
subst 16649 9604 16650 16656 16661
subst 16649 16650 16644 16651 16662
= 16645 13
spec 2239 5 2240
refl 159
law 16666
subst 16664 135 16555 16665 16667
subst 16647 16566 16644 16663 16668
subst 16646 159 16644 16669 16667
+ 4754 5
+ 5 127
+ 16672 17
= 16673 1
+ 1 135
+ 5 133
= 16676 8
refl 16675
law 16678
subst 16677 135 16555 16665 16679
+ 16672 1
= 16681 4787
spec 22 112 9311
spec 16682 5 16683
subst 16674 16675 16644 16680 16684
= 16642 42
refl 16630
law 16687
subst 16686 113 4754 16319 16688
subst 16643 16671 16644 16685 16689
subst 16643 16644 159 16670 16690
subst 16643 159 18 1705 16691
mp 16631 16641 16692
mp 114 16629 16693
intro 16694
mp 132 1705 16695
intro 16696
gen 16697
mp 162 1705 16698
intro 16699
dne 16700
intro 16701
gen 16702
gen 16703
gen 16704
mp 167 16628 16705
intro 16706
= 14191 146
imp 16708 89
all 16709
imp 16710 89
= 14203 1403
imp 16712 89
all 16713
imp 16714 89
+ 355 3854
+ 1403 16716
= 16717 146
spec 16713 16716 1705
+ 6445 64
+ 4570 16720
= 16721 798
= 1 9157
refl 1037
law 16724
subst 16723 1037 127 1705 16725
subst 8697 127 1037 16726 8699
* 9157 5
+ 6445 16728
+ 4570 16729
* 9157 1
= 16730 16731
= 1 4803
refl 113
law 16734
subst 16733 113 17 1705 16735
subst 5267 17 113 16736 5275
= 16730 1
+ 355 1219
+ 2991 16739
+ 64 16740
* 1037 113
* 9157 4803
= 1 16743
= 16743 1
+ 5 252
* 16746 4754
+ 17 395
* 16748 16672
= 16749 1
+ 64 355
+ 2991 1219
+ 16751 16752
+ 1307 6445
+ 691 6353
+ 16754 16755
= 16756 1
+ 355 16752
+ 64 16758
+ 6445 16755
+ 1307 16760
= 16761 10015
+ 6445 2967
+ 691 11311
= 16763 16764
spec 12341 2991 12342
spec 16765 1219 16766
refl 16759
law 16768
subst 16762 16758 16740 16767 16769
+ 16754 1
+ 1307 11311
= 16771 16772
spec 10125 355 10126
spec 16773 16752 16774
subst 16757 16759 16741 16770 16775
* 5 4754
* 252 4754
+ 16777 16778
* 17 16672
* 395 16672
+ 16780 16781
= 16782 1
+ 16751 16778
+ 16754 16781
= 16785 16771
= 16781 1
+ 3859 1403
+ 9827 4570
= 16789 1
+ 2991 1403
+ 691 4570
= 16792 2967
spec 9834 112 9835
refl 16791
law 16795
subst 16793 1403 1219 16794 16796
+ 1 4570
= 16789 16798
refl 16788
law 16800
subst 16799 3859 2991 9836 16801
subst 16790 16791 16752 16797 16802
* 395 8
+ 9827 9833
= 16804 16805
* 309 8
* 309 5
+ 16808 12485
= 16807 16809
all 16810
spec 74 252 1705
spec 16811 1 16812
spec 16806 112 16813
subst 16787 16788 16752 16803 16814
refl 16784
law 16816
subst 16786 16778 16752 16815 16817
+ 1 16781
= 16782 16819
= 16780 1
+ 59 355
+ 69 6445
= 16823 12178
refl 16822
law 16825
subst 16824 59 64 11371 16826
spec 9379 1 9380
spec 72 112 16828
subst 16821 16822 16751 16827 16829
refl 16779
law 16831
subst 16820 16777 16751 16830 16832
subst 16783 16784 16753 16818 16833
* 16748 1
+ 70 9833
= 16835 16836
* 135 1
+ 882 59
= 16838 16839
all 16840
spec 80 5 1705
spec 16841 252 16842
spec 16837 4754 16843
subst 16750 16779 16753 16834 16844
subst 16750 16753 16741 16776 16845
* 16746 113
* 16748 4803
= 16848 16835
refl 16847
law 16850
subst 16849 113 4754 16319 16851
* 1 4803
= 16743 16853
spec 9470 5 9471
refl 16742
law 16856
subst 16854 1037 16746 16855 16857
subst 16745 16847 16747 16852 16858
subst 16745 16747 16741 16846 16859
subst 16744 16742 16741 16860 16857
+ 2991 355
+ 64 16862
+ 1219 16863
+ 691 6445
+ 1307 16865
+ 6353 16866
= 16867 1
+ 1219 16862
+ 64 16869
+ 6353 16865
+ 1307 16871
= 16872 10015
= 16871 1
+ 1219 355
+ 2991 16875
+ 6353 6445
+ 691 16877
= 16878 2967
+ 6353 1
+ 1 6353
= 16880 16881
spec 15 1219 1705
spec 16882 355 16883
refl 16876
law 16885
subst 16879 16875 16739 16884 16886
+ 6353 2967
+ 691 16880
= 16888 16889
+ 6380 8
+ 6380 1
+ 5 16892
= 16891 16893
all 16894
spec 34 1219 1705
spec 16895 2991 16896
spec 16890 355 16897
subst 16874 16876 16740 16887 16898
refl 16870
law 16900
subst 16873 16869 16740 16899 16901
+ 6353 10015
+ 1307 16880
= 16903 16904
spec 16895 64 16896
spec 16905 16862 16906
subst 16868 16870 16741 16902 16907
* 1037 1
+ 355 16909
+ 1219 16910
+ 6353 16729
= 16912 16880
= 16729 1
+ 64 2991
+ 355 16915
+ 1307 691
+ 6445 16917
= 16918 1
+ 355 2991
+ 64 16920
+ 6445 691
+ 1307 16922
= 16923 10015
spec 12179 2991 12180
refl 16921
law 16926
subst 16924 16920 16862 16925 16927
+ 6445 10015
= 16929 16772
spec 12341 64 12342
spec 16930 2991 16931
subst 16919 16921 16863 16928 16932
= 16729 11311
= 16728 1
* 16746 1
* 16748 5
= 16937 1
+ 59 3859
+ 69 9827
= 16940 1
+ 64 3859
+ 1307 9827
= 16943 10015
refl 16942
law 16945
subst 16944 3859 2991 9836 16946
= 16940 9840
refl 16939
law 16949
subst 16948 59 64 11371 16950
subst 16941 16942 16915 16947 16951
spec 16837 1 16843
subst 16938 16939 16915 16952 16953
= 16728 64
refl 16909
law 16956
subst 16955 1037 16746 16855 16957
subst 16935 16936 16915 16954 16958
refl 16910
law 16960
subst 16934 16909 16915 16959 16961
subst 16914 16916 16863 16933 16962
refl 16911
law 16964
subst 16913 16910 16863 16963 16965
+ 1 16729
= 16730 16967
+ 1403 16910
refl 16969
law 16970
subst 16968 1403 1219 16794 16971
subst 16738 16911 16864 16966 16972
subst 16738 16864 16741 16908 16973
subst 16738 16741 16742 16861 16974
subst 16732 113 17 16737 16975
subst 16722 1037 127 16727 16976
mp 16718 16719 16977
intro 16978
mp 16715 1705 16979
intro 16980
gen 16981
mp 116 1705 16982
intro 16983
dne 16984
mp 16711 1705 16985
intro 16986
gen 16987
mp 131 1705 16988
intro 16989
dne 16990
intro 16991
intro 16992
gen 16993
gen 16994
gen 16995
gen 16996
mp 158 16707 16997
intro 16998
+ 4720 1
= 17000 133
imp 17001 89
all 17002
imp 17003 89
+ 1406 1
= 17005 4720
imp 17006 89
all 17007
imp 17008 89
+ 4720 8
= 17010 133
spec 17007 8 1705
+ 1406 18
= 17013 4754
+ 9157 1
= 17013 17015
= 17013 1
+ 5 4778
+ 1 17018
+ 1037 113
+ 9157 4803
= 1 17021
= 17021 1
+ 16746 4754
+ 16748 16672
= 17025 1
+ 1 4778
+ 5 17027
spec 32 4778 9622
+ 252 4754
+ 5 17030
+ 395 16672
+ 17 17032
= 17033 25
= 17032 1
+ 1 4720
+ 5 1406
= 17037 8
spec 9470 112 9471
refl 17036
law 17040
subst 17038 4720 4778 17039 17041
+ 309 8
+ 5 1950
= 17043 17044
all 17045
spec 34 252 1705
spec 17046 1 17047
spec 4747 112 17048
subst 17035 17036 17027 17042 17049
refl 17031
law 17051
subst 17034 17030 17027 17050 17052
+ 16748 1
+ 17 1737
= 17054 17055
spec 9269 252 9270
spec 17056 4754 17057
subst 17026 17031 17028 17053 17058
subst 17026 17028 17019 17029 17059
+ 16746 113
+ 16748 4803
= 17062 17054
refl 17061
law 17064
subst 17063 113 4754 16319 17065
+ 1 4803
= 17021 17067
refl 17020
law 17069
subst 17068 1037 16746 16855 17070
subst 17023 17061 17024 17066 17071
subst 17023 17024 17019 17060 17072
subst 17022 17020 17019 17073 17070
+ 4778 13
+ 127 395
+ 17076 9320
= 17077 1
+ 1 16746
+ 112 17079
+ 5 16748
+ 127 17081
= 17082 1
+ 112 16746
+ 1 17084
+ 127 16748
+ 5 17086
= 17087 8
+ 127 25
= 17089 16658
spec 9762 5 9763
spec 17090 252 17091
refl 17085
law 17093
subst 17088 17084 17018 17092 17094
spec 4788 16746 9770
subst 17083 17085 17019 17095 17096
+ 252 13
+ 112 17098
+ 395 9320
+ 127 17100
= 17101 128
= 17100 1
+ 1 1037
+ 5 9157
= 17105 8
refl 17104
law 17107
subst 17106 1037 16746 16855 17108
spec 4747 5 17048
subst 17103 17104 17079 17109 17110
refl 17099
law 17112
subst 17102 17098 17079 17111 17113
+ 17076 1
+ 127 1737
= 17115 17116
+ 1037 1
= 17118 9759
all 17119
spec 23 112 1705
spec 17120 252 17121
spec 17117 13 17122
subst 17078 17099 17080 17114 17123
subst 17078 17080 17019 17097 17124
+ 4778 8
+ 17076 18
= 17127 17115
refl 17126
law 17129
subst 17128 8 13 9564 17130
+ 1 18
= 17013 17132
refl 17010
law 17134
subst 17133 4720 4778 17039 17135
subst 17017 17126 17075 17131 17136
subst 17017 17075 17019 17125 17137
subst 17017 17019 17020 17074 17138
subst 17016 113 17 16737 17139
subst 17014 1037 127 16727 17140
mp 17011 17012 17141
intro 17142
mp 17009 1705 17143
intro 17144
gen 17145
mp 116 1705 17146
intro 17147
dne 17148
mp 17004 1705 17149
intro 17150
gen 17151
mp 131 1705 17152
intro 17153
dne 17154
intro 17155
intro 17156
gen 17157
gen 17158
gen 17159
gen 17160
mp 145 16999 17161
intro 17162
= 4786 17
spec 13689 8 1705
+ 252 18
= 17166 1
= 17166 13
= 1 7518
subst 17169 4803 112 1705 7648
refl 112
law 17171
subst 11113 112 4803 17170 17172
+ 1 16672
+ 7518 5
= 1 17175
= 17175 1
+ 7812 5
= 17178 1
+ 5 2238
spec 32 127 9622
+ 17 1037
= 17182 25
spec 4736 1 4737
refl 4787
law 17185
subst 17183 128 2238 17184 17186
+ 7812 1
+ 17 1501
= 17188 17189
spec 9269 127 9270
spec 17190 1 17191
subst 17179 4787 17180 17187 17192
subst 17179 17180 17174 17181 17193
= 17175 13
spec 4736 5 4737
refl 4804
law 17197
subst 17195 4803 16672 17196 17198
subst 17177 16681 17174 17194 17199
subst 17176 4804 17174 17200 17198
+ 127 13
+ 252 9320
= 17203 1
+ 5 7518
= 17205 8
refl 17067
law 17207
subst 17206 4803 16672 17196 17208
spec 4748 1 4749
spec 9761 5 17210
subst 17204 17067 17174 17209 17211
= 17166 1501
refl 4786
law 17214
subst 17213 8 13 9564 17215
subst 17167 17202 17174 17212 17216
subst 17167 17174 4804 17201 17217
subst 17168 4803 112 17173 17218
subst 17167 113 17 16737 17219
mp 17164 17165 17220
intro 17221
mp 13691 1705 17222
intro 17223
gen 17224
mp 116 1705 17225
intro 17226
dne 17227
mp 3544 1705 17228
intro 17229
gen 17230
mp 116 1705 17231
intro 17232
dne 17233
intro 17234
intro 17235
gen 17236
gen 17237
gen 17238
mp 126 17163 17239
intro 17240
= 11889 1
spec 106 0 1705
= 4472 1
subst 17244 5 1 1705 11893
mp 17242 17243 17245
intro 17246
intro 17247
gen 17248
gen 17249
mp 111 17241 17250
intro 17251
= 11914 193
spec 100 51 1705
= 1 6
subst 17255 193 304 11933 16470
subst 11918 304 193 17256 11916
mp 17253 17254 17257
intro 17258
gen 17259
mp 103 17252 17260
intro 17261
spec 95 1 1705
spec 3 1 1705
mp 3 17263 17264
intro 17265
gen 17266
mp 98 17262 17267
intro 17268
= 11919 1
spec 90 0 1705
mp 17270 17271 11923
intro 17272
gen 17273
mp 93 17269 17274
intro 17275
* 69 193
* 5 193
* 17 17278
= 17277 17279
imp 84 17280
all 17281
* 59 0
* 1 0
* 5 17284
= 17283 17285
ind 84
* 69 0
= 17288 1
* 5 0
= 5519 70
= 1 17290
mul0 1
law 17293
refl 17284
law 17295
subst 17292 17284 0 17294 17296
refl 17290
law 17298
subst 17291 0 17284 17297 17299
= 1 5519
mul0 5
law 17302
subst 17301 17290 0 17303 17299
subst 2604 17290 17285 17300 17304
mul0 59
law 17306
subst 17289 0 17285 17305 17307
mp 17286 17287 17308
* 934 6
= 17310 1
+ 82 69
* 934 5
+ 17313 934
= 17314 1
+ 83 69
+ 12593 934
= 17317 1
+ 59 5
* 17 17319
+ 69 17
* 112 17321
= 17322 882
* 17 6
= 1 17324
mulS 5 1
law 17326
refl 17278
law 17328
subst 17325 17278 17319 17327 17329
refl 17320
law 17331
subst 17323 17319 17278 17330 17332
= 1 17322
+ 69 1
* 112 17335
+ 12593 882
= 17336 17337
spec 10191 59 10192
spec 17338 5 17339
subst 17334 17320 17316 17340 17332
subst 17318 17320 17279 17333 17341
= 17314 11676
refl 17312
law 17344
subst 17343 82 83 1705 17345
subst 17315 17316 17279 17342 17346
mulS 69 1
law 17348
subst 17311 17312 17279 17347 17349
intro 17350
gen 17351
mp 17282 17309 17352
gen 17353
gen 17354
mp 87 17276 17355
intro 17356
+ 112 17
* 17358 5
= 17359 1
* 1 18
* 5 17358
= 17362 1
+ 5387 64
+ 355 1307
= 17365 1
+ 70 64
+ 148 1307
= 17368 5464
spec 66 1 1705
spec 65 5 17370
refl 17367
law 17372
subst 17369 64 59 17371 17373
+ 1 1307
= 17365 17375
spec 65 17 17370
refl 17364
law 17378
subst 17376 5387 70 17377 17379
subst 17366 17367 77 17374 17380
* 5 113
+ 355 59
= 17382 17383
spec 73 17 9415
spec 17384 5 17385
subst 17363 17364 77 17381 17386
* 17358 1
* 1 17358
= 17388 17389
spec 66 18 1705
spec 17390 1 17391
subst 17360 17361 77 17387 17392
gen 17393
gen 17394
gen 17395
mp 81 17357 17396
intro 17397
* 17 16494
* 17 193
+ 69 17400
= 17399 17401
imp 72 17402
all 17403
* 5 11919
+ 59 17290
= 17405 17406
ind 72
* 17 11889
= 17409 1
= 69 1
+ 59 0
+ 69 0
= 17413 17335
refl 17412
law 17415
subst 17414 0 17290 17304 17416
= 1 17413
add0 59
law 17419
subst 17418 17412 59 17420 17416
subst 17411 17412 17406 17417 17421
= 17409 70
refl 17405
law 17424
subst 17423 11919 1 11923 17425
subst 17410 59 17406 17422 17426
mp 17407 17408 17427
* 112 16507
= 17429 1
* 17 9
s 18
* 112 17432
= 17433 1
+ 68 17
* 112 18
+ 17436 112
= 17437 1
+ 71 17
+ 934 148
+ 17440 112
= 17441 1
+ 70 17
+ 69 17443
+ 148 112
+ 934 17445
+ 934 1
= 17446 17447
* 112 6
= 1 17449
mulS 17 1
law 17451
refl 17400
law 17453
subst 17450 17400 17443 17452 17454
refl 17444
law 17456
subst 17448 17443 17400 17455 17457
+ 17440 1
+ 934 5464
= 17459 17460
+ 4361 5
+ 17462 1
+ 4361 8
= 17463 17464
all 17465
spec 23 69 1705
spec 17466 70 17467
spec 17461 17 17468
subst 17442 17444 17401 17458 17469
= 17437 4754
refl 17435
law 17472
subst 17471 68 71 1705 17473
subst 17438 17439 17401 17470 17474
mulS 17 8
law 17476
subst 17434 17435 17401 17475 17477
= 17429 882
addS 5 1
law 17480
refl 17399
law 17482
subst 17479 16494 9 17481 17483
subst 17430 17431 17401 17478 17484
intro 17485
gen 17486
mp 17404 17428 17487
gen 17488
gen 17489
mp 75 17398 17490
intro 17491
= 17278 14846
imp 65 17493
all 17494
= 17284 48
ind 65
= 17290 1
* 0 5
= 1 17499
spec 49 1 1705
refl 48
law 17502
subst 17500 48 0 17501 17503
subst 17498 0 48 17504 17294
mp 17496 17497 17505
= 17324 1
= 17321 1
+ 64 5
* 6 17
= 1 17510
spec 62 1 1705
spec 61 5 17512
refl 14846
law 17514
subst 17511 14846 17509 17513 17515
= 17321 42
refl 17319
law 17518
subst 17517 59 64 1705 17519
subst 17508 17509 14846 17516 17520
subst 17507 17319 14846 17521 17327
intro 17522
gen 17523
mp 17495 17506 17524
gen 17525
mp 67 17492 17526
intro 17527
* 6 193
+ 17278 193
= 17529 17530
imp 61 17531
all 17532
+ 17284 0
= 14987 17534
ind 61
= 14991 1
+ 17290 0
= 1 17538
add0 17284
law 17540
refl 17534
law 17542
subst 17539 17534 17284 17541 17543
subst 2604 17284 17534 17544 17297
subst 17537 0 17534 17545 14995
mp 17535 17536 17546
* 168 6
= 17548 1
+ 12143 168
= 17550 1
+ 60 6
+ 69 5
+ 17553 168
= 17554 1
+ 60 5
s 17556
+ 17553 17
s 17558
= 17559 1
+ 17319 1
s 17561
+ 17321 5
s 17563
= 17564 1
+ 17319 193
+ 17321 6
= 17567 16496
refl 17566
law 17569
subst 17568 17319 17278 17330 17570
= 1 17567
addS 17319 1
law 17573
subst 17572 17566 17562 17574 17570
subst 17565 17566 17530 17571 17575
= 17559 193
+ 17553 1
+ 17335 5
= 17578 17579
+ 1020 1
+ 17447 5
= 17581 17582
all 17583
spec 29 59 1705
spec 17584 1 17585
spec 17580 5 17586
refl 17557
law 17588
subst 17577 17556 17561 17587 17589
subst 17560 17562 17530 17576 17590
addS 60 5
law 17592
subst 17555 17557 17530 17591 17593
= 17550 16499
subst 17595 58 60 1705 15114
subst 17551 17552 17530 17594 17596
mulS 6 1
law 17598
subst 17549 15112 17530 17597 17599
intro 17600
gen 17601
mp 17533 17547 17602
gen 17603
mp 63 17528 17604
intro 17605
* 51 193
= 17607 193
imp 56 17608
all 17609
* 51 0
= 17611 0
ind 56
mul0 51
law 17614
mp 17612 17613 17615
* 51 6
= 17617 1
+ 55 51
+ 218 51
= 17620 1
+ 55 0
s 17622
+ 218 0
s 17624
= 17625 1
subst 13961 55 1 1705 13963
= 17625 193
add0 55
law 17629
refl 17623
law 17631
subst 17628 17622 55 17630 17632
subst 17626 13954 193 17627 17633
addS 55 0
law 17635
subst 17621 17623 193 17634 17636
mulS 51 1
law 17638
subst 17618 17619 193 17637 17639
intro 17640
gen 17641
mp 17610 17616 17642
mp 57 17606 17643
intro 17644
= 9362 1
+ 17284 1
+ 17290 5
= 17648 1
= 17648 13
refl 17647
law 17651
subst 17650 17284 0 17294 17652
subst 17649 2 1 17264 17653
mulS 1 0
law 17655
subst 17646 17647 1 17654 17656
gen 17657
mp 54 17645 17658
intro 17659
* 0 193
= 17661 0
imp 49 17662
all 17663
* 0 0
= 17665 0
ind 49
mul0 0
law 17668
mp 17666 17667 17669
* 0 6
= 17671 1
+ 48 0
+ 17499 0
= 17674 1
add0 48
law 17676
subst 17675 48 0 1705 17677
mulS 0 1
law 17679
subst 17672 17673 0 17678 17680
intro 17681
gen 17682
mp 17664 17670 17683
mp 50 17660 17684
intro 17685
= 113 25
imp 17687 5263
= 128 8
= 127 5
imp 17689 17690
all 17691
spec 40 17 1705
spec 17692 5 17693
spec 17688 1 17694
= 135 1
= 16555 1
spec 14 5 11915
subst 17697 13 8 17698 1705
subst 17696 42 8 17699 16591
mp 36 17695 17700
intro 17701
gen 17702
gen 17703
gen 17704
mp 47 17686 17705
intro 17706
+ 17 193
= 17708 16494
imp 17709 37
imp 38 17710
all 17711
= 11889 11919
imp 17713 104
ind 38
subst 17244 11919 1 11923 1705
subst 1814 11889 1 17716 16512
intro 17717
mp 17714 17715 17718
= 16550 9
inj 25 8
law 17721
+ 112 6
= 17723 1
subst 17724 16494 9 17481 1705
= 1 17723
addS 17 1
law 17727
refl 17708
law 17729
subst 17726 17708 16550 17728 17730
subst 16553 17708 9 17725 17731
mp 17720 17722 17732
mp 36 1705 17733
intro 17734
intro 17735
gen 17736
mp 17712 17719 17737
gen 17738
gen 17739
mp 41 17707 17740
intro 17741
+ 112 18
= 17743 1
+ 17358 5
= 17745 1
+ 9320 1
+ 17 112
+ 17748 1
= 17749 10042
spec 9269 17 9270
spec 17750 1 17751
= 17745 13
spec 4755 5 4756
refl 19
law 17755
subst 17753 18 9320 17754 17756
subst 17746 17747 31 17752 17757
= 1 17745
+ 17358 1
= 17760 10041
spec 4806 5 4807
spec 17761 1 17762
subst 17759 19 20 17763 17756
subst 17744 19 31 17758 17764
gen 17765
gen 17766
gen 17767
mp 35 17742 17768
intro 17769
+ 17 13
+ 135 17
= 1 17772
spec 4806 1 4807
spec 9268 5 17774
refl 26
law 17776
subst 17773 26 17771 17775 17777
= 17743 113
refl 20
law 17780
subst 17779 8 13 9564 17781
subst 17744 17771 26 17778 17782
subst 17746 20 26 17783 17763
gen 17784
gen 17785
gen 17786
mp 30 17770 17787
intro 17788
+ 18 193
+ 17 16494
= 17790 17791
imp 21 17792
all 17793
+ 8 0
+ 5 11919
= 17795 17796
ind 21
+ 18 0
= 17799 1
= 18 25
= 1 11889
refl 11919
law 17803
subst 17802 11919 1 11923 17804
refl 8
law 17806
subst 17801 1 11919 17805 17807
add0 8
law 17809
subst 17800 8 17796 17808 17810
mp 17797 17798 17811
+ 17358 6
= 17813 1
s 19
s 17745
= 17816 1
s 20
s 17743
= 17819 1
+ 17 9
+ 112 17432
= 17822 113
= 1 16507
subst 17824 16494 9 17481 16523
refl 17821
law 17826
subst 17823 9 16494 17825 17827
= 1 17822
addS 17 8
law 17830
subst 17829 17821 17818 17831 17827
subst 17820 17821 17791 17828 17832
= 17816 193
refl 17815
law 17835
subst 17834 19 20 1705 17836
subst 17817 17818 17791 17833 17837
addS 18 1
law 17839
subst 17814 17815 17791 17838 17840
intro 17841
gen 17842
mp 17794 17812 17843
gen 17844
gen 17845
mp 24 17789 17846
intro 17847
= 16494 11862
imp 14 17849
all 17850
= 11919 2
ind 14
+ 0 5
= 1 17854
refl 2
law 17856
subst 17855 2 1 17264 17857
subst 17242 1 2 17858 11923
mp 17852 17853 17859
= 17432 1
s 13
= 1 11865
spec 11 1 1705
spec 10 5 17864
subst 17863 11862 17862 17865 11935
= 17432 193
refl 9
law 17868
subst 17867 8 13 1705 17869
subst 17861 17862 11862 17866 17870
subst 16508 9 11862 17871 17481
intro 17872
gen 17873
mp 17851 17860 17874
gen 17875
mp 16 17848 17876
intro 17877
+ 6 193
s 16494
= 17879 17880
imp 10 17881
all 17882
+ 193 0
= 17884 11920
ind 10
+ 6 0
= 17887 1
subst 16448 1 11919 17805 16470
add0 193
law 17890
subst 17888 193 11920 17889 17891
mp 17885 17886 17892
+ 168 6
= 17894 1
s 7
s 11868
= 17897 1
s 9
s 17432
= 17900 193
refl 17899
law 17902
subst 17901 9 16494 17825 17903
= 17897 193
refl 17896
law 17906
subst 17905 7 9 1705 17907
subst 17898 17899 17880 17904 17908
addS 6 1
law 17910
subst 17895 17896 17880 17909 17911
intro 17912
gen 17913
mp 17883 17893 17914
gen 17915
mp 12 17878 17916
intro 17917
+ 0 193
= 17919 193
imp 3 17920
all 17921
+ 0 0
= 17923 0
ind 3
add0 0
law 17926
mp 17924 17925 17927
+ 0 6
= 17929 1
s 2
s 17854
= 17932 193
refl 17931
law 17934
subst 17933 2 1 1705 17935
addS 0 1
law 17937
subst 17930 17931 193 17936 17938
intro 17939
gen 17940
mp 17922 17928 17941
mp 4 17918 17942"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part9.rest 8 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((n1 = 0) → False) → ((((∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((n1 + (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n1 + (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = (n1 + (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (n1 + (Nat.succ 0))) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False))))) → (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((n1 + (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n1 + (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = (n1 + (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (n1 + (Nat.succ 0))) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (n1 + (Nat.succ 0)))))))) → (((∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((n1 + (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n1 + (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = (n1 + (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (n1 + (Nat.succ 0))) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (n1 + (Nat.succ 0))))))) → (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((n1 + (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n1 + (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = (n1 + (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (n1 + (Nat.succ 0))) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False)))))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (((n1 = 0) → False) → (((∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∃ n5 : Nat, (((Nat.succ n1) + n5) = (n4 * n0)))))))))) → ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ ((((n1 + (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n1 + (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = (n1 + (Nat.succ 0)))) ∧ (∃ n5 : Nat, (((Nat.succ (n1 + (Nat.succ 0))) + n5) = (n4 * n0)))))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))))) → (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ ((((n1 + (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n1 + (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = (n1 + (Nat.succ 0)))) ∧ (∃ n5 : Nat, (((Nat.succ (n1 + (Nat.succ 0))) + n5) = (n4 * n0)))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (n3 = (n1 + (Nat.succ 0)))))))) ∧ ((∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ ((((n1 + (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n1 + (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = (n1 + (Nat.succ 0)))) ∧ (∃ n5 : Nat, (((Nat.succ (n1 + (Nat.succ 0))) + n5) = (n4 * n0)))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (n3 = (n1 + (Nat.succ 0))))))) → (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∃ n5 : Nat, (((Nat.succ n1) + n5) = (n4 * n0)))))))))) → ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ ((((n1 + (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n1 + (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = (n1 + (Nat.succ 0)))) ∧ (∃ n5 : Nat, (((Nat.succ (n1 + (Nat.succ 0))) + n5) = (n4 * n0)))))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))))))))))) :=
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
