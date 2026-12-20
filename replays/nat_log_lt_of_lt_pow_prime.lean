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
s 1
s 5
v n0
+ 6 7
* 5 0
s 9
= 8 10
imp 11 3
all 12
imp 13 3
v n2
* 7 10
+ 16 5
= 15 17
imp 18 3
all 19
imp 20 3
imp 21 3
imp 14 22
imp 23 3
s 15
+ 25 7
v n7
= 26 27
imp 28 3
all 29
imp 30 3
s 0
+ 32 7
v n3
* 25 34
s 35
= 33 36
imp 37 3
all 38
imp 39 3
v n4
* 7 36
+ 42 0
= 41 43
imp 44 3
all 45
imp 46 3
imp 47 3
imp 40 48
imp 49 3
v n8
* 0 51
s 52
+ 53 7
s 25
* 55 34
s 56
= 54 57
imp 58 3
all 59
imp 60 3
* 7 57
+ 62 52
= 41 63
imp 64 3
all 65
imp 66 3
imp 67 3
imp 61 68
imp 69 3
imp 50 70
imp 31 71
all 72
all 73
s 34
+ 75 7
v n5
s 77
* 78 0
s 79
= 76 80
imp 81 3
all 82
imp 83 3
* 7 80
+ 85 34
= 15 86
imp 87 3
all 88
imp 89 3
imp 90 3
imp 84 91
imp 92 3
imp 93 3
imp 74 94
imp 95 3
imp 96 3
imp 24 97
imp 98 3
imp 99 3
all 100
imp 101 3
imp 102 3
all 103
imp 104 3
= 26 0
imp 106 3
all 107
imp 108 3
imp 105 109
all 110
+ 41 7
= 112 5
imp 113 3
all 114
imp 115 3
= 7 1
imp 116 117
imp 2 117
= 8 41
imp 120 3
all 121
imp 122 3
+ 5 7
= 124 15
imp 125 3
all 126
imp 127 3
v n6
= 26 129
imp 130 3
all 131
imp 132 3
v n9
* 0 134
s 135
+ 136 7
= 137 57
imp 138 3
all 139
imp 140 3
+ 62 135
= 41 142
imp 143 3
all 144
imp 145 3
imp 146 3
imp 141 147
imp 148 3
imp 50 149
imp 133 150
all 151
all 152
s 41
* 154 0
s 155
= 76 156
imp 157 3
all 158
imp 159 3
* 7 156
+ 161 34
= 15 162
imp 163 3
all 164
imp 165 3
imp 166 3
imp 160 167
imp 168 3
imp 169 3
imp 153 170
imp 171 3
imp 172 3
imp 24 173
imp 174 3
imp 175 3
all 176
imp 177 3
imp 178 3
all 179
imp 180 3
+ 0 7
= 182 34
imp 183 3
all 184
imp 185 3
* 0 77
= 76 187
imp 188 3
all 189
imp 190 3
imp 191 3
imp 186 192
imp 193 3
imp 194 3
imp 181 195
imp 196 3
imp 197 3
all 198
imp 199 3
imp 128 200
imp 123 201
imp 202 3
imp 119 203
imp 204 3
imp 205 3
imp 118 206
imp 207 3
= 33 34
imp 209 3
all 210
imp 211 3
imp 208 212
all 213
imp 111 214
imp 4 215
all 216
all 217
all 218"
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
= 25 51
imp 1395 89
all 1396
imp 1397 89
imp 1398 191
= 0 0
imp 1400 191
= 217 17
imp 1402 89
all 1403
imp 1404 89
= 289 0
imp 1406 89
all 1407
imp 1408 89
* 5 112
= 289 1410
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
imp 1365 1415
imp 1416 89
imp 1417 89
imp 845 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1409 1423
imp 1405 1424
imp 1425 89
imp 1401 1426
imp 1427 89
imp 1428 89
imp 1399 1429
imp 1430 89
imp 1431 191
all 1432
all 1433
= 128 51
imp 1435 89
all 1436
imp 1437 89
imp 1438 191
= 217 127
imp 1440 89
all 1441
imp 1442 89
= 722 253
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
imp 337 1448
imp 1449 89
imp 1450 89
imp 1147 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 298 1456
imp 1443 1457
imp 1458 89
imp 904 1459
imp 1460 89
imp 1461 89
imp 1439 1462
imp 1463 89
imp 1464 480
all 1465
hyp
imp 1201 1314
imp 1468 89
imp 1469 89
imp 232 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 740 1298
all 1481
all 1482
imp 1483 834
imp 1484 89
imp 1485 89
imp 232 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
spec 892 112 1467
spec 1497 17 1498
= 169 127
imp 1500 89
all 1501
imp 1502 89
= 722 5
imp 1504 89
all 1505
imp 1506 89
imp 1277 903
imp 1278 903
imp 1045 1298
all 1510
all 1511
imp 1512 1064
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
= 619 971
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
imp 421 1528
imp 1529 89
imp 1530 89
imp 1523 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 550 1536
imp 1272 1537
imp 1538 89
imp 1509 1539
imp 1540 89
imp 1541 89
imp 1508 1542
imp 1543 89
+ 569 1
= 1545 51
imp 1546 89
all 1547
imp 1548 89
imp 1549 1278
= 217 569
imp 1551 89
all 1552
imp 1553 89
v n11
* 5 1555
s 1556
+ 1557 1
= 1558 258
imp 1559 89
all 1560
imp 1561 89
+ 263 1556
= 127 1563
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
imp 1562 1568
imp 1569 89
imp 251 1570
imp 1198 1571
all 1572
all 1573
imp 1574 1314
imp 1575 89
imp 1576 89
imp 232 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
= 1330 815
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
imp 1329 1590
imp 1591 89
imp 1592 89
imp 1585 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 417 1598
imp 1554 1599
imp 1600 89
imp 1281 1601
imp 1602 89
imp 1603 89
imp 1550 1604
imp 1605 89
= 169 780
imp 1607 89
all 1608
imp 1609 89
imp 1610 1298
all 1611
all 1612
s 576
* 1614 5
s 1615
= 722 1616
imp 1617 89
all 1618
imp 1619 89
* 1 1616
+ 1621 112
= 17 1622
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1620 1627
imp 1628 89
imp 1629 89
imp 1613 1630
imp 1631 89
imp 1632 89
imp 232 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
= 722 252
imp 1642 89
all 1643
imp 1644 89
imp 1381 1645
imp 1641 1646
imp 1606 1647
imp 417 1648
+ 576 1
= 1650 51
imp 1651 89
all 1652
imp 1653 89
imp 1654 1280
= 127 0
imp 1656 1280
= 217 576
imp 1658 89
all 1659
imp 1660 89
v n12
* 5 1662
s 1663
+ 1664 1
= 1665 258
imp 1666 89
all 1667
imp 1668 89
+ 263 1663
= 127 1670
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
imp 1669 1675
imp 1676 89
imp 251 1677
imp 1610 1678
all 1679
all 1680
imp 1681 1630
imp 1682 89
imp 1683 89
imp 232 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
= 8 569
imp 1693 89
all 1694
imp 1695 89
+ 846 1
= 1697 905
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
imp 1696 1702
imp 1703 89
imp 1704 89
imp 1692 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1259 1710
imp 1661 1711
imp 1712 89
imp 1657 1713
imp 1714 89
imp 1715 89
imp 1655 1716
imp 1717 89
imp 740 1571
all 1719
all 1720
imp 1721 834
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
= 1330 5
imp 1733 89
all 1734
imp 1735 89
= 619 17
imp 1737 89
all 1738
imp 1739 89
imp 1736 1740
imp 1732 1741
imp 1718 1742
imp 1259 1743
all 1744
= 289 569
imp 1746 89
all 1747
imp 1748 89
+ 747 1
= 1750 51
imp 1751 89
all 1752
imp 1753 89
imp 1754 1278
= 252 0
imp 1756 1278
= 217 747
imp 1758 89
all 1759
imp 1760 89
v n13
* 5 1762
s 1763
+ 1764 1
= 1765 258
imp 1766 89
all 1767
imp 1768 89
+ 263 1763
= 127 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1769 1775
imp 1776 89
imp 251 1777
imp 1198 1778
all 1779
all 1780
imp 1781 1314
imp 1782 89
imp 1783 89
imp 232 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
= 8 576
imp 1793 89
all 1794
imp 1795 89
+ 1614 1
= 1797 1118
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1796 1802
imp 1803 89
imp 1804 89
imp 1792 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1749 1810
imp 1761 1811
imp 1812 89
imp 1757 1813
imp 1814 89
imp 1815 89
imp 1755 1816
imp 1817 89
imp 740 1678
all 1819
all 1820
imp 1821 834
imp 1822 89
imp 1823 89
imp 232 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
= 1697 5
imp 1833 89
all 1834
imp 1835 89
imp 1836 1385
imp 1832 1837
imp 1818 1838
imp 1749 1839
all 1840
all 1841
+ 780 1
= 1843 51
imp 1844 89
all 1845
imp 1846 89
imp 1847 1278
= 217 780
imp 1849 89
all 1850
imp 1851 89
v n14
* 5 1853
s 1854
+ 1855 1
= 1856 258
imp 1857 89
all 1858
imp 1859 89
+ 263 1854
= 127 1861
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
imp 1860 1866
imp 1867 89
imp 251 1868
imp 1198 1869
all 1870
all 1871
imp 1872 1314
imp 1873 89
imp 1874 89
imp 232 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
= 1330 1283
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 1329 1888
imp 1889 89
imp 1890 89
imp 1883 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 417 1896
imp 1852 1897
imp 1898 89
imp 1281 1899
imp 1900 89
imp 1901 89
imp 1848 1902
imp 1903 89
imp 740 1778
all 1905
all 1906
imp 1907 834
imp 1908 89
imp 1909 89
imp 232 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1918 1386
imp 1904 1919
imp 417 1920
all 1921
all 1922
all 1923
spec 1393 127 1467
spec 1924 17 1925
spec 1842 5 1926
spec 1745 112 1927
spec 1649 1 1928
= 0 17
imp 1930 89
= 2 112
imp 1932 89
all 1933
imp 1934 89
= 0 1
imp 1936 89
imp 1937 302
imp 97 1938
spec 210 0 1467
spec 1939 17 1940
spec 97 17 1467
mp 1935 1941 1942
refl 0
law 1944
subst 191 0 17 1467 1945
mp 1278 1467 1946
intro 1947
mp 1931 1943 1948
mp 550 1929 1949
mp 1544 1950 1467
mp 1478 1951 1467
imp 1641 1381
spec 1953 1 1467
mp 1478 1954 1467
mp 1507 1952 1955
mp 1503 1467 1956
intro 1957
gen 1958
mp 1480 1499 1959
intro 1960
dne 1961
intro 1962
gen 1963
mp 1466 1467 1964
intro 1965
= 7 127
imp 1967 89
all 1968
imp 1969 89
= 1 5
= 289 253
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
imp 1365 1976
imp 1977 89
imp 1978 89
imp 1147 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1409 1984
imp 1443 1985
imp 1986 89
imp 1401 1987
imp 1988 89
imp 1989 89
imp 1439 1990
imp 1991 89
imp 1277 191
= 289 971
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1365 1998
imp 1999 89
imp 2000 89
imp 1494 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 1409 2006
imp 1272 2007
imp 2008 89
imp 1401 2009
imp 2010 89
imp 2011 89
imp 1993 2012
imp 2013 89
imp 2014 191
spec 1433 112 1467
spec 2015 1 2016
imp 191 903
= 169 971
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
imp 204 2023
imp 2024 89
imp 2025 89
imp 1523 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 302 2031
imp 1272 2032
imp 2033 89
imp 2018 2034
imp 2035 89
imp 2036 89
imp 1508 2037
imp 2038 89
subst 2039 5 0 1467 1467
mp 1992 2017 2040
refl 1
law 2042
subst 1971 1 0 2041 2043
subst 1970 0 1 2044 1949
intro 2045
gen 2046
mp 1466 1467 2047
intro 2048
mp 192 1966 2049
intro 2050
dne 2051
intro 2052
intro 2053
gen 2054
gen 2055
gen 2056
intro 2057
mp 1428 1467 1467
intro 2059
intro 2060
mp 1430 1467 2061
intro 2062
dne 2063
mp 1401 1467 1467
intro 2065
intro 2066
mp 1427 2064 2067
intro 2068
dne 2069
mp 1400 2070 1945
intro 2071
gen 2072
gen 2073
mp 1434 2058 2074
intro 2075
imp 432 89
imp 345 480
spec 616 5 1467
spec 2078 17 2079
= 619 127
imp 2081 89
all 2082
imp 2083 89
spec 181 112 1467
= 1330 17
imp 2086 89
all 2087
imp 2088 89
imp 108 1736
imp 2089 2090
= 1697 17
imp 2092 89
all 2093
imp 2094 89
imp 108 1836
imp 2095 2096
all 2097
spec 125 356 1467
spec 2098 1 2099
spec 2091 112 2100
mp 1381 2101 1467
imp 1549 1280
imp 1610 1571
all 2104
all 2105
imp 2106 1630
imp 2107 89
imp 2108 89
imp 232 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
= 1697 815
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 1696 2122
imp 2123 89
imp 2124 89
imp 2117 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 1259 2130
imp 1554 2131
imp 2132 89
imp 1657 2133
imp 2134 89
imp 2135 89
imp 2103 2136
imp 2137 89
= 113 127
imp 2139 89
all 2140
imp 2141 89
imp 1523 1329
imp 2142 2143
imp 2138 2144
imp 1259 2145
imp 1654 1656
imp 1756 1656
= 169 1282
imp 2149 89
all 2150
imp 2151 89
imp 2152 1678
all 2153
all 2154
s 747
* 2156 5
s 2157
= 722 2158
imp 2159 89
all 2160
imp 2161 89
* 1 2158
+ 2163 112
= 17 2164
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
imp 2162 2169
imp 2170 89
imp 2171 89
imp 2155 2172
imp 2173 89
imp 2174 89
imp 232 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
= 1797 905
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
imp 1796 2188
imp 2189 89
imp 2190 89
imp 2183 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 1749 2196
imp 1661 2197
imp 2198 89
imp 2148 2199
imp 2200 89
imp 2201 89
imp 2147 2202
imp 2203 89
= 25 252
imp 2205 89
all 2206
imp 2207 89
imp 1732 1696
imp 2208 2209
imp 2204 2210
imp 1749 2211
all 2212
= 289 576
imp 2214 89
all 2215
imp 2216 89
= 569 0
imp 2218 1278
= 8 747
imp 2220 89
all 2221
imp 2222 89
+ 2156 1
= 2224 1118
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
imp 2223 2229
imp 2230 89
imp 2231 89
imp 1792 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2217 2237
imp 1761 2238
imp 2239 89
imp 2219 2240
imp 2241 89
imp 2242 89
imp 1755 2243
imp 2244 89
imp 1832 1796
imp 432 2246
imp 2245 2247
imp 2217 2248
all 2249
all 2250
imp 1918 421
imp 432 2252
imp 1904 2253
imp 417 2254
all 2255
all 2256
all 2257
spec 1376 127 1467
spec 2258 112 2259
spec 2251 17 2260
spec 2213 5 2261
spec 2146 1 2262
mp 417 2263 1467
mp 1351 2264 1467
mp 432 2265 1467
mp 1147 2266 1467
mp 421 2102 2267
mp 2084 2085 2268
intro 2269
mp 2077 2080 2270
intro 2271
intro 2272
intro 2273
intro 2274
gen 2275
gen 2276
gen 2277
gen 2278
gen 2279
mp 1394 2076 2280
intro 2281
imp 1277 89
imp 1554 2146
imp 1661 2212
all 2285
imp 1761 2249
all 2287
all 2288
imp 1852 2255
all 2290
all 2291
all 2292
spec 1360 127 1467
spec 2293 112 2294
spec 2289 17 2295
spec 2286 5 2296
spec 2284 1 2297
= 1545 5
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
= 7 569
imp 2304 89
all 2305
imp 2306 89
imp 2303 2307
spec 616 127 1467
spec 2308 51 2309
mp 2283 2310 1467
mp 1272 2298 2311
mp 417 2312 1467
mp 1351 2313 1467
mp 432 2314 1467
mp 1147 2315 1467
mp 421 1467 2316
intro 2317
imp 236 1133
all 2319
all 2320
imp 2321 1002
imp 2322 89
imp 2323 89
imp 232 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 236 1298
all 2333
all 2334
imp 2335 1002
imp 2336 89
imp 2337 89
imp 232 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 1014
spec 1016 127 1467
spec 2347 1 2348
imp 568 1298
all 2350
all 2351
* 356 5
s 2353
= 619 2354
imp 2355 89
all 2356
imp 2357 89
* 1 2354
+ 2359 127
= 17 2360
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 2358 2365
imp 2366 89
imp 2367 89
imp 2352 2368
imp 2369 89
imp 2370 89
imp 232 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
= 25 0
imp 2380 89
all 2381
imp 2382 89
spec 1366 5 1467
imp 1549 191
imp 1656 191
imp 1732 2125
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 1259 2391
imp 1554 2392
imp 2393 89
imp 2386 2394
imp 2395 89
imp 2396 89
imp 2385 2397
imp 2398 89
imp 2399 191
imp 1549 2400
imp 1654 191
= 722 905
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
imp 337 2407
imp 2408 89
imp 2409 89
imp 1832 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 298 2415
imp 1661 2416
imp 2417 89
imp 904 2418
imp 2419 89
imp 2420 89
imp 2402 2421
imp 2422 89
imp 2423 191
imp 1654 2424
all 2425
spec 1371 127 1467
spec 2426 112 2427
spec 2401 17 2428
mp 1277 2429 1467
mp 1351 2430 1467
subst 121 17 0 2431 1467
mp 2383 2384 2432
subst 2379 5 0 2433 1467
mp 2332 2349 2434
subst 1971 1 51 2435 2043
subst 1329 51 1 2436 1467
mp 421 1467 2437
intro 2438
mp 2283 2318 2439
intro 2440
dne 2441
intro 2442
intro 2443
intro 2444
intro 2445
gen 2446
gen 2447
gen 2448
gen 2449
gen 2450
mp 1377 2282 2451
intro 2452
mp 902 1467 1467
intro 2454
intro 2455
mp 955 1467 2456
intro 2457
dne 2458
mp 901 2459 1467
intro 2460
intro 2461
gen 2462
gen 2463
gen 2464
mp 1372 2453 2465
intro 2466
spec 214 1 1467
spec 213 0 2468
mp 1365 2469 1467
spec 97 1 1467
mp 97 2470 2471
intro 2472
gen 2473
mp 1367 2467 2474
intro 2475
imp 2399 2391
imp 1259 2477
imp 1554 2478
imp 2423 2415
imp 298 2480
imp 1661 2481
all 2482
spec 961 127 1467
spec 2483 112 2484
spec 2479 17 2485
mp 1272 2486 1467
mp 417 2487 1467
mp 1351 2488 1467
= 128 17
imp 2490 89
all 2491
imp 2492 89
imp 108 692
imp 2493 2494
all 2495
spec 125 5 1467
spec 2496 1 2497
spec 123 127 2498
imp 1512 1100
imp 2500 89
imp 2501 89
imp 232 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
= 128 252
imp 2511 89
all 2512
imp 2513 89
= 1330 1203
imp 2515 89
all 2516
imp 2517 89
+ 1208 252
= 17 2519
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
imp 2518 2524
imp 2525 89
imp 2526 89
imp 1574 2527
imp 2528 89
imp 2529 89
imp 232 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2117 121
imp 2538 2539
imp 2514 2540
imp 2217 2541
= 289 747
imp 2543 89
all 2544
imp 2545 89
= 1273 569
imp 2547 89
all 2548
imp 2549 89
= 619 1616
imp 2551 89
all 2552
imp 2553 89
+ 1621 127
= 17 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 2554 2560
imp 2561 89
imp 2562 89
imp 1681 2563
imp 2564 89
imp 2565 89
imp 232 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2183 108
imp 2574 2575
imp 2550 2576
imp 2546 2577
all 2578
= 289 780
imp 2580 89
all 2581
imp 2582 89
= 1545 112
imp 2584 89
all 2585
imp 2586 89
imp 2152 1778
all 2588
all 2589
= 619 2158
imp 2591 89
all 2592
imp 2593 89
+ 2163 127
= 17 2595
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
imp 2594 2600
imp 2601 89
imp 2602 89
imp 2590 2603
imp 2604 89
imp 2605 89
imp 232 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 1045 1778
all 2615
all 2616
imp 2617 1064
imp 2618 89
imp 2619 89
imp 232 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2628 108
imp 2614 2629
imp 2587 2630
imp 2583 2631
all 2632
all 2633
= 289 1282
imp 2635 89
all 2636
imp 2637 89
imp 1872 1217
imp 2639 89
imp 2640 89
imp 232 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 1045 1869
all 2650
all 2651
imp 2652 1064
imp 2653 89
imp 2654 89
imp 232 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2663 108
imp 2649 2664
imp 132 2665
imp 2638 2666
all 2667
all 2668
all 2669
spec 1267 252 1467
spec 2670 17 2671
spec 2634 112 2672
spec 2579 5 2673
spec 2542 1 2674
= 289 216
imp 2676 89
all 2677
imp 2678 89
= 217 5
imp 2680 89
all 2681
imp 2682 89
imp 2683 302
imp 2679 2684
imp 108 302
imp 298 2686
all 2687
spec 125 51 1467
spec 2688 216 2689
spec 2685 252 2690
spec 102 51 1467
mp 2679 2691 2692
mp 1554 2693 1467
mp 1749 2675 2694
mp 2142 2695 1467
mp 2510 2696 1467
mp 1325 2697 1467
mp 108 2499 2698
mp 1329 2699 1467
intro 2700
mp 1334 1467 1467
intro 2702
intro 2703
mp 1336 1467 2704
intro 2705
dne 2706
mp 1334 2701 2707
intro 2708
mp 1329 1467 1467
intro 2710
intro 2711
mp 1336 1467 2712
intro 2713
dne 2714
mp 1329 2709 2715
intro 2716
mp 1337 1467 1467
intro 2718
intro 2719
mp 1339 1467 2720
intro 2721
dne 2722
mp 1337 2717 2723
intro 2724
mp 1325 1467 1467
intro 2726
intro 2727
mp 1339 1467 2728
intro 2729
dne 2730
mp 1325 2725 2731
intro 2732
mp 1340 2733 1467
mp 2208 1467 2734
intro 2735
gen 2736
mp 1342 2489 2737
intro 2738
dne 2739
intro 2740
intro 2741
intro 2742
intro 2743
intro 2744
gen 2745
gen 2746
gen 2747
gen 2748
gen 2749
mp 1361 2476 2750
intro 2751
= 311 5
imp 2753 89
all 2754
imp 2755 89
imp 192 121
imp 2756 2757
spec 969 5 1467
spec 2758 1 2759
= 1273 127
imp 2761 89
all 2762
imp 2763 89
= 1330 1616
imp 2765 89
all 2766
imp 2767 89
+ 1621 252
= 17 2769
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
imp 2768 2774
imp 2775 89
imp 2776 89
imp 1613 2777
imp 2778 89
imp 2779 89
imp 232 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 1325 2756
imp 2788 2789
imp 2764 2790
= 1545 252
imp 2792 89
all 2793
imp 2794 89
imp 2152 1571
all 2796
all 2797
imp 2798 2603
imp 2799 89
imp 2800 89
imp 232 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2117 966
imp 2809 2810
imp 2795 2811
all 2812
= 1650 112
imp 2814 89
all 2815
imp 2816 89
= 169 1555
imp 2818 89
all 2819
imp 2820 89
imp 2821 1678
all 2822
all 2823
s 780
* 2825 5
s 2826
= 619 2827
imp 2828 89
all 2829
imp 2830 89
* 1 2827
+ 2832 127
= 17 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2831 2838
imp 2839 89
imp 2840 89
imp 2824 2841
imp 2842 89
imp 2843 89
imp 232 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 1045 1678
all 2853
all 2854
imp 2855 1064
imp 2856 89
imp 2857 89
imp 232 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 966
imp 2852 2867
imp 2817 2868
all 2869
all 2870
imp 1781 1217
imp 2872 89
imp 2873 89
imp 232 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2628 966
imp 2882 2883
imp 132 2884
all 2885
all 2886
all 2887
spec 1249 127 1467
spec 2888 112 2889
spec 2871 17 2890
spec 2813 5 2891
spec 2791 1 2892
mp 132 2893 1467
mp 1228 2894 1467
mp 1242 2895 1467
mp 966 2760 2896
imp 302 1937
spec 189 0 1467
spec 2898 1 2899
imp 1325 302
imp 1732 302
all 2902
spec 1254 127 1467
mp 1259 2904 1467
spec 2903 17 2905
spec 2901 1 2906
mp 1242 2907 1467
mp 302 2900 2908
subst 1971 1 0 1467 2043
mp 1936 2909 2910
intro 2911
mp 192 2897 2912
intro 2913
intro 2914
intro 2915
intro 2916
gen 2917
gen 2918
gen 2919
gen 2920
gen 2921
mp 1268 2752 2922
intro 2923
imp 1041 302
all 2925
imp 1252 2926
all 2927
imp 1013 302
all 2929
ind 1252
imp 236 830
all 2932
all 2933
imp 2934 1002
imp 2935 89
imp 2936 89
imp 232 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 1014
spec 1016 5 1467
spec 2946 1 2947
mp 1013 2948 1467
subst 1971 1 51 2949 2043
spec 92 51 1467
subst 302 51 1 2950 2951
intro 2952
gen 2953
mp 2930 2931 2954
= 169 1614
imp 2956 89
all 2957
imp 2958 89
imp 2959 920
all 2960
all 2961
s 620
* 2963 5
s 2964
= 722 2965
imp 2966 89
all 2967
imp 2968 89
* 1 2965
+ 2970 112
= 17 2971
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
imp 2969 2976
imp 2977 89
imp 2978 89
imp 2962 2979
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
= 5 2991
imp 2992 89
imp 1478 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2990 2998
imp 850 1133
all 3000
all 3001
imp 3002 1030
imp 3003 89
imp 3004 89
imp 232 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
* 1 252
= 5 3014
imp 3015 89
imp 1523 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3013 3021
all 3022
spec 1086 17 1467
spec 3023 5 3024
spec 2999 1 3025
mp 1041 3026 1467
= 1 17
mp 1077 1467 1467
intro 3029
intro 3030
mp 1079 1467 3031
intro 3032
dne 3033
refl 5
law 3035
subst 3028 5 1076 3034 3036
spec 309 1 1467
spec 308 112 3038
imp 1478 302
spec 3040 1 1467
mp 1075 1467 1467
intro 3042
intro 3043
mp 1079 1467 3044
intro 3045
dne 3046
mp 1075 3041 3047
mp 302 3039 3048
mp 417 3049 1467
subst 302 1076 5 3037 3050
mp 298 1467 3051
intro 3052
gen 3053
mp 1082 3027 3054
intro 3055
dne 3056
intro 3057
gen 3058
intro 3059
gen 3060
mp 2928 2955 3061
intro 3062
gen 3063
mp 1255 2924 3064
intro 3065
imp 1732 89
all 3067
imp 1832 89
all 3069
imp 3070 89
spec 892 252 1467
spec 3071 1 3072
* 127 1
= 3074 112
imp 3075 89
all 3076
imp 3077 89
* 252 1
= 3079 5
imp 3080 89
all 3081
imp 3082 89
imp 2106 2777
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
* 569 112
s 3095
+ 3096 1
= 3097 1616
imp 3098 89
all 3099
imp 3100 89
+ 1621 3095
= 17 3102
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
imp 3101 3107
imp 3108 89
imp 3109 89
imp 2106 3110
imp 3111 89
imp 3112 89
imp 232 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
* 576 127
s 3122
+ 3123 1
= 3124 2158
imp 3125 89
all 3126
imp 3127 89
+ 2163 3122
= 17 3129
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
imp 3128 3134
imp 3135 89
imp 3136 89
imp 2155 3137
imp 3138 89
imp 3139 89
imp 232 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
* 127 5
= 3149 1
imp 2183 3150
imp 3148 3151
imp 2821 1778
all 3153
all 3154
imp 3155 2841
imp 3156 89
imp 3157 89
imp 232 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
= 722 2827
imp 3167 89
all 3168
imp 3169 89
+ 2832 112
= 17 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
imp 3170 3176
imp 3177 89
imp 3178 89
imp 3155 3179
imp 3180 89
imp 3181 89
imp 232 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 104
imp 3166 3191
all 3192
imp 2652 1100
imp 3194 89
imp 3195 89
imp 232 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 2663 104
imp 3204 3205
all 3206
all 3207
spec 1116 569 1467
spec 3208 127 3209
spec 3193 311 3210
spec 3152 17 3211
imp 568 1678
all 3213
all 3214
= 3124 2354
imp 3216 89
all 3217
imp 3218 89
+ 2359 3122
= 17 3220
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
imp 3219 3225
imp 3226 89
imp 3227 89
imp 3215 3228
imp 3229 89
imp 3230 89
imp 232 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
+ 1555 576
= 169 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 1678
all 3245
all 3246
* 576 112
s 3248
+ 3249 1
+ 780 252
s 3251
* 3252 5
s 3253
= 3250 3254
imp 3255 89
all 3256
imp 3257 89
* 1 3254
+ 3259 3248
= 17 3260
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
imp 3258 3265
imp 3266 89
imp 3267 89
imp 3247 3268
imp 3269 89
imp 3270 89
imp 232 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 2866 3279
+ 1662 569
= 169 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 1778
all 3286
all 3287
* 747 112
s 3289
+ 3290 1
+ 1282 127
s 3292
* 3293 5
s 3294
= 3291 3295
imp 3296 89
all 3297
imp 3298 89
* 1 3295
+ 3300 3289
= 17 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 3299 3306
imp 3307 89
imp 3308 89
imp 3288 3309
imp 3310 89
imp 3311 89
imp 232 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 1918 3320
all 3321
= 1697 2158
imp 3323 89
all 3324
imp 3325 89
+ 2163 569
= 17 3327
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
imp 3326 3332
imp 3333 89
imp 3334 89
imp 2798 3335
imp 3336 89
imp 3337 89
imp 232 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 2824 3179
imp 3347 89
imp 3348 89
imp 232 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 740 1869
all 3358
all 3359
imp 3360 834
imp 3361 89
imp 3362 89
imp 232 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
+ 1762 569
= 169 3372
imp 3373 89
all 3374
imp 3375 89
imp 3376 1869
all 3377
all 3378
+ 1555 127
s 3380
* 3381 5
s 3382
= 1158 3383
imp 3384 89
all 3385
imp 3386 89
* 1 3383
+ 3388 1156
= 17 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
imp 3387 3394
imp 3395 89
imp 3396 89
imp 3379 3397
imp 3398 89
imp 3399 89
imp 232 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3371 3408
all 3409
all 3410
imp 3357 3411
v n15
* 5 3413
s 3414
+ 3415 1
= 3416 258
imp 3417 89
all 3418
imp 3419 89
+ 263 3414
= 127 3421
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
imp 3420 3426
imp 3427 89
imp 251 3428
imp 740 3429
all 3430
all 3431
imp 3432 834
imp 3433 89
imp 3434 89
imp 232 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 1152 3429
all 3444
all 3445
imp 3446 1176
imp 3447 89
imp 3448 89
imp 232 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3443 3457
all 3458
all 3459
imp 1918 3460
all 3461
spec 1193 569 1467
spec 3462 252 3463
spec 3412 112 3464
mp 3346 3465 1467
spec 3322 5 3466
spec 3280 1 3467
mp 1732 3468 1467
subst 3239 532 127 1467 3469
mp 3121 3212 3470
mp 3094 3471 1467
= 311 311
= 3074 3149
imp 3474 89
spec 3475 1 1467
refl 311
law 3477
mp 3473 3476 3478
intro 3479
subst 3083 311 17 3472 3480
mp 3078 1467 3481
intro 3482
gen 3483
mp 3068 3073 3484
intro 3485
dne 3486
mp 315 1467 3487
intro 3488
gen 3489
mp 131 1467 3490
intro 3491
dne 3492
intro 3493
intro 3494
intro 3495
gen 3496
gen 3497
gen 3498
gen 3499
gen 3500
mp 1250 3066 3501
intro 3502
+ 747 846
= 169 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 1133
all 3509
all 3510
+ 569 618
s 3512
* 3513 5
s 3514
= 1158 3515
imp 3516 89
all 3517
imp 3518 89
* 1 3515
+ 3520 1156
= 17 3521
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
imp 3519 3526
imp 3527 89
imp 3528 89
imp 3511 3529
imp 3530 89
imp 3531 89
imp 232 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3013 3540
all 3541
imp 1189 3542
all 3543
imp 236 920
all 3545
all 3546
imp 3547 1002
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
+ 576 0
= 169 3559
imp 3560 89
all 3561
imp 3562 89
imp 3563 920
all 3564
all 3565
* 127 112
s 3567
+ 3568 1
+ 252 0
s 3570
* 3571 5
s 3572
= 3569 3573
imp 3574 89
all 3575
imp 3576 89
* 1 3573
+ 3578 3567
= 17 3579
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 3577 3584
imp 3585 89
imp 3586 89
imp 3566 3587
imp 3588 89
imp 3589 89
imp 232 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3558 3598
all 3599
ind 1189
+ 747 0
= 169 3602
imp 3603 89
all 3604
imp 3605 89
imp 3606 1133
all 3607
all 3608
+ 569 0
s 3610
* 3611 5
s 3612
= 722 3613
imp 3614 89
all 3615
imp 3616 89
* 1 3613
+ 3618 112
= 17 3619
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
imp 3617 3624
imp 3625 89
imp 3626 89
imp 3609 3627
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
= 1 69
= 70 17
imp 2332 1014
spec 1016 112 1467
spec 3641 1 3642
mp 3558 3643 1467
subst 1971 1 51 3644 2043
spec 53 5 1467
subst 3640 51 1 3645 3646
refl 59
law 3648
subst 3639 59 5 3647 3649
imp 568 1133
all 3651
all 3652
= 1330 2354
imp 3654 89
all 3655
imp 3656 89
+ 2359 252
= 17 3658
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
imp 3657 3663
imp 3664 89
imp 3665 89
imp 3653 3666
imp 3667 89
imp 3668 89
imp 232 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
+ 17 0
+ 112 0
= 1 3679
add0 17
law 3681
refl 3678
law 3683
subst 3680 3678 17 3682 3684
subst 3677 17 3678 3685 1467
subst 3638 5 59 3650 3686
intro 3687
gen 3688
mp 3600 3601 3689
imp 2959 1298
all 3691
all 3692
imp 3693 2979
imp 3694 89
imp 3695 89
imp 232 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
* 1 569
= 5 3705
imp 3706 89
imp 1585 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3704 3712
imp 850 1571
all 3714
all 3715
imp 3716 1030
imp 3717 89
imp 3718 89
imp 232 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
* 1 576
= 5 3728
imp 3729 89
imp 2866 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3727 3735
all 3736
spec 1086 127 1467
spec 3737 5 3738
spec 3713 1 3739
mp 3013 3740 1467
+ 780 1614
= 169 3742
imp 3743 89
all 3744
imp 3745 89
imp 3746 1298
all 3747
all 3748
* 569 127
s 3750
+ 3751 1
+ 576 620
s 3753
* 3754 5
s 3755
= 3752 3756
imp 3757 89
all 3758
imp 3759 89
* 1 3756
+ 3761 3750
= 17 3762
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
imp 3760 3767
imp 3768 89
imp 3769 89
imp 3749 3770
imp 3771 89
imp 3772 89
imp 232 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
+ 1282 2156
= 169 3782
imp 3783 89
all 3784
imp 3785 89
imp 3786 1571
all 3787
all 3788
s 3504
* 3790 5
s 3791
= 722 3792
imp 3793 89
all 3794
imp 3795 89
* 1 3792
+ 3797 112
= 17 3798
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
imp 3796 3803
imp 3804 89
imp 3805 89
imp 3789 3806
imp 3807 89
imp 3808 89
imp 232 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
* 311 252
* 3149 569
= 3819 1
* 112 3014
* 127 971
= 3822 3074
subst 3028 5 3014 1467 3036
refl 3821
law 3825
subst 3823 3014 5 3824 3826
* 1 854
= 1 3822
= 3822 1
* 1076 252
* 935 1
* 5 3074
= 3832 3833
spec 86 1 1467
spec 85 112 3835
spec 3834 252 3836
= 3819 3705
= 3074 2991
spec 66 112 1467
spec 3839 1 3840
refl 3818
law 3842
subst 3838 311 1076 3841 3843
= 1 3819
* 3149 1
* 127 59
= 3846 3847
* 252 5
* 3849 1
* 252 59
= 3850 3851
all 3852
spec 86 112 1467
spec 3853 1 3854
spec 3848 252 3855
subst 3845 3818 3821 3856 3843
subst 3830 3818 3831 3844 3857
subst 3830 3831 3828 3837 3858
subst 3829 3821 3828 3859 3826
subst 3820 3831 3828 3837 3844
subst 3820 3828 3821 3860 3861
subst 3820 3821 148 3827 3862
imp 568 1571
all 3864
all 3865
* 3122 780
s 3867
+ 3868 1
= 3869 2354
imp 3870 89
all 3871
imp 3872 89
+ 2359 3867
= 17 3874
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
imp 3873 3879
imp 3880 89
imp 3881 89
imp 3866 3882
imp 3883 89
imp 3884 89
imp 232 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
s 133
+ 127 168
+ 252 112
s 3896
= 3897 1
+ 17 127
+ 51 3899
+ 252 356
= 1 3901
= 3901 1
+ 51 17
+ 127 3904
+ 51 112
+ 252 3906
= 3907 1
+ 51 133
+ 51 3896
= 3910 289
+ 1 252
= 1273 3912
spec 15 127 1467
spec 3913 17 3914
refl 3909
law 3916
subst 3911 133 3899 3915 3917
+ 252 289
+ 51 1273
= 3919 3920
+ 569 8
+ 5 1545
= 3922 3923
all 3924
spec 34 127 1467
spec 3925 51 3926
spec 3921 17 3927
subst 3908 3909 3900 3918 3928
= 3901 1273
= 356 1
+ 17 51
+ 1 112
= 113 3933
spec 15 17 1467
spec 3934 51 3935
+ 112 51
= 1 3937
= 3937 1
s 3678
s 3679
= 3941 193
refl 3940
law 3943
subst 3942 3678 17 3682 3944
addS 17 0
law 3946
subst 3939 3940 168 3945 3947
refl 3932
law 3949
subst 3938 3932 168 3948 3950
subst 3931 3932 3904 3936 3951
refl 3895
law 3953
subst 3930 168 3904 3952 3954
subst 3903 3905 3900 3929 3955
subst 3902 3895 3900 3956 3954
+ 3899 51
+ 112 252
+ 3959 51
= 3960 1
+ 51 127
+ 17 3962
+ 112 289
+ 51 113
= 3964 3965
+ 127 8
+ 5 128
= 3967 3968
all 3969
spec 34 17 1467
spec 3970 51 3971
spec 3966 127 3972
+ 127 51
+ 17 3974
+ 252 51
+ 112 3976
= 3977 113
spec 3913 51 3914
refl 3975
law 3980
subst 3978 3974 3962 3979 3981
+ 3959 1
+ 112 1273
= 3983 3984
+ 127 5
+ 3986 1
= 3987 3967
all 3988
spec 23 17 1467
spec 3989 127 3990
spec 3985 51 3991
subst 3961 3975 3963 3982 3992
subst 3961 3963 3900 3973 3993
s 3899
= 1 3960
+ 3899 0
s 3997
+ 3959 0
s 3999
= 4000 193
add0 3899
law 4002
refl 3998
law 4004
subst 4001 3997 3899 4003 4005
addS 3899 0
law 4007
subst 3961 3998 3995 4006 4008
refl 3958
law 4010
subst 3996 3958 3995 4009 4011
= 3897 193
refl 3894
law 4014
subst 4013 133 3899 3915 4015
subst 3898 3995 3958 4012 4016
subst 3898 3958 3900 3994 4017
subst 3898 3900 3895 3957 4018
+ 780 576
= 169 4020
imp 4021 89
all 4022
imp 4023 89
imp 4024 1298
all 4025
all 4026
+ 576 252
s 4028
* 4029 5
s 4030
= 3097 4031
imp 4032 89
all 4033
imp 4034 89
* 1 4031
+ 4036 3095
= 17 4037
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
imp 4035 4042
imp 4043 89
imp 4044 89
imp 4027 4045
imp 4046 89
imp 4047 89
imp 232 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
+ 1282 747
= 169 4057
imp 4058 89
all 4059
imp 4060 89
imp 4061 1571
all 4062
all 4063
s 1148
* 4065 5
s 4066
= 722 4067
imp 4068 89
all 4069
imp 4070 89
* 1 4067
+ 4072 112
= 17 4073
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 4071 4078
imp 4079 89
imp 4080 89
imp 4064 4081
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
s 4057
= 169 4093
imp 4094 89
all 4095
imp 4096 89
imp 4097 1571
all 4098
all 4099
* 112 780
s 4101
+ 4102 1
s 4065
* 4104 5
s 4105
= 4103 4106
imp 4107 89
all 4108
imp 4109 89
* 1 4106
+ 4111 4101
= 17 4112
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 4110 4117
imp 4118 89
imp 4119 89
imp 4100 4120
imp 4121 89
imp 4122 89
imp 232 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4092 4131
imp 850 1678
all 4133
all 4134
* 112 1282
s 4136
+ 4137 1
= 4138 859
imp 4139 89
all 4140
imp 4141 89
+ 864 4136
= 17 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4142 4148
imp 4149 89
imp 4150 89
imp 4135 4151
imp 4152 89
imp 4153 89
imp 232 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 1832 4162
all 4163
spec 887 252 1467
spec 4164 133 4165
spec 4132 311 4166
= 3250 4067
imp 4168 89
all 4169
imp 4170 89
+ 4072 3248
= 17 4172
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
imp 4171 4177
imp 4178 89
imp 4179 89
imp 4064 4180
imp 4181 89
imp 4182 89
imp 232 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 1585 4191
spec 4192 1 1467
mp 1523 4193 1467
mp 4056 4167 4194
subst 3893 3894 3895 4019 4195
subst 3817 3818 148 3863 4196
intro 4197
mp 3015 1467 1467
intro 4199
intro 4200
mp 3017 1467 4201
intro 4202
dne 4203
mp 3015 4198 4204
intro 4205
mp 1523 1467 1467
intro 4207
intro 4208
mp 3017 1467 4209
intro 4210
dne 4211
mp 1523 4206 4212
intro 4213
mp 3018 4214 1467
mp 3781 1467 4215
intro 4216
gen 4217
mp 3020 3741 4218
intro 4219
dne 4220
intro 4221
gen 4222
intro 4223
gen 4224
mp 3544 3690 4225
intro 4226
gen 4227
gen 4228
gen 4229
mp 1194 3503 4230
intro 4231
= 619 2965
imp 4233 89
all 4234
imp 4235 89
+ 2970 127
= 17 4237
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
imp 4236 4242
imp 4243 89
imp 4244 89
imp 2962 4245
imp 4246 89
imp 4247 89
imp 232 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 2990 104
imp 4256 4257
all 4258
all 4259
imp 1115 4260
all 4261
= 619 219
imp 4263 89
all 4264
imp 4265 89
+ 224 127
= 17 4267
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
imp 4266 4272
imp 4273 89
imp 4274 89
imp 2934 4275
imp 4276 89
imp 4277 89
imp 232 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 2945 104
imp 4286 4287
all 4288
all 4289
ind 1115
= 17 1
imp 3558 1014
spec 1016 17 1467
spec 4293 1 4294
mp 2945 4295 1467
subst 1971 1 51 4296 2043
spec 4293 5 4294
mp 4286 4298 1467
subst 4292 51 1 4297 4299
intro 4300
intro 4301
gen 4302
gen 4303
mp 4290 4291 4304
= 17 2991
imp 4306 89
imp 1478 4307
imp 4308 89
imp 4309 89
all 4310
= 169 2156
imp 4312 89
all 4313
imp 4314 89
imp 4315 1133
all 4316
all 4317
s 846
* 4319 5
s 4320
= 722 4321
imp 4322 89
all 4323
imp 4324 89
* 1 4321
+ 4326 112
= 17 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 4325 4332
imp 4333 89
imp 4334 89
imp 4318 4335
imp 4336 89
imp 4337 89
imp 232 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 1641 3016
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4346 4351
imp 850 1298
all 4353
all 4354
imp 4355 1030
imp 4356 89
imp 4357 89
imp 232 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 1045 1571
all 4367
all 4368
imp 4369 1064
imp 4370 89
imp 4371 89
imp 232 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4380 3707
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4366 4385
all 4386
spec 1086 112 1467
spec 4387 17 4388
spec 4352 5 4389
mp 4256 4390 1467
= 17 3014
imp 4392 89
imp 1641 4393
imp 4394 89
imp 4395 89
all 4396
= 619 4321
imp 4398 89
all 4399
imp 4400 89
+ 4326 127
= 17 4402
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
imp 4401 4407
imp 4408 89
imp 4409 89
imp 4318 4410
imp 4411 89
imp 4412 89
imp 232 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
= 169 2825
imp 4422 89
all 4423
imp 4424 89
imp 4425 1298
all 4426
all 4427
s 1614
* 4429 5
s 4430
= 722 4431
imp 4432 89
all 4433
imp 4434 89
* 1 4431
+ 4436 112
= 17 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 4435 4442
imp 4443 89
imp 4444 89
imp 4428 4445
imp 4446 89
imp 4447 89
imp 232 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 2798 2172
imp 4457 89
imp 4458 89
imp 232 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4467 3707
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4456 4472
spec 3737 112 3738
spec 4473 5 4474
mp 4421 4475 1467
= 112 17
= 127 1
* 17 569
= 4479 1
= 1 112
mp 4392 1467 1467
intro 4482
intro 4483
mp 4394 1467 4484
intro 4485
dne 4486
refl 17
law 4488
subst 4481 17 3014 4487 4489
= 4479 3705
imp 1613 2563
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
= 1330 2158
imp 4503 89
all 4504
imp 4505 89
+ 2163 252
= 17 4507
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
imp 4506 4512
imp 4513 89
imp 4514 89
imp 2798 4515
imp 4516 89
imp 4517 89
imp 232 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 4467 4292
imp 4526 4527
imp 3357 104
imp 2852 4529
all 4530
spec 4531 5 1467
spec 4528 1 4532
= 112 253
imp 4534 89
imp 4502 4535
mp 4502 1467 1467
intro 4537
intro 4538
mp 4536 1467 4539
intro 4540
dne 4541
mp 4502 4533 4542
mp 1641 1467 1467
intro 4544
intro 4545
mp 4394 1467 4546
intro 4547
dne 4548
mp 1641 4543 4549
refl 253
law 4551
subst 4491 5 1 4550 4552
subst 4480 3014 17 4490 4553
mp 4534 1467 1467
intro 4555
intro 4556
mp 4536 1467 4557
intro 4558
dne 4559
subst 4478 253 17 4554 4560
mp 4477 1467 4561
intro 4562
gen 4563
mp 4397 4476 4564
intro 4565
dne 4566
mp 37 1467 4567
intro 4568
gen 4569
mp 4311 4391 4570
intro 4571
dne 4572
intro 4573
intro 4574
gen 4575
gen 4576
intro 4577
gen 4578
mp 4262 4305 4579
gen 4580
mp 1117 4232 4581
intro 4582
imp 4311 89
= 112 3014
imp 4585 89
imp 1641 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
* 620 17
s 4592
= 7 4593
imp 4594 89
all 4595
imp 4596 89
* 1 4593
+ 4598 5
= 112 4599
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
imp 4597 4604
imp 4605 89
imp 4606 89
all 4607
= 252 244
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
imp 242 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
all 4618
spec 393 5 1467
spec 4619 1 4620
spec 391 112 4621
= 127 3705
imp 4623 89
imp 4467 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
spec 4627 1 1467
= 127 225
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
imp 223 4635
imp 4636 89
= 569 244
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 242 4642
imp 4643 89
= 569 1125
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 1124 4649
imp 4650 89
imp 4644 4651
imp 1198 4652
all 4653
all 4654
= 169 1203
imp 4656 89
all 4657
imp 4658 89
+ 1208 17
= 127 4660
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
imp 4659 4665
imp 4666 89
imp 4667 89
imp 4655 4668
imp 4669 89
imp 4670 89
imp 4637 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
spec 1639 17 1467
* 51 17
s 4678
= 217 4679
imp 4680 89
all 4681
imp 4682 89
* 1 4679
+ 4684 51
= 112 4685
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
imp 4683 4690
imp 4691 89
* 256 127
s 4693
= 907 4694
imp 4695 89
all 4696
imp 4697 89
* 1 4694
+ 4699 905
= 252 4700
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 4698 4705
imp 4706 89
imp 804 4707
imp 1045 4708
all 4709
all 4710
imp 4711 4607
imp 4712 89
imp 4713 89
imp 4692 4714
imp 4715 89
spec 4674 5 1467
mp 4692 1467 1467
= 722 2156
imp 4719 89
all 4720
imp 4721 89
= 7 441
imp 4723 89
all 4724
imp 4725 89
* 1 441
+ 4727 5
= 569 4728
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 4726 4733
imp 4734 89
s 356
* 4736 252
s 4737
= 1120 4738
imp 4739 89
all 4740
imp 4741 89
* 1 4738
+ 4743 1118
= 569 4744
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 4742 4749
imp 4750 89
imp 4735 4751
imp 4722 4752
* 256 569
s 4754
= 1285 4755
imp 4756 89
all 4757
imp 4758 89
* 1 4755
+ 4760 1283
= 576 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 4759 4766
imp 4767 89
imp 585 4768
imp 4425 4769
all 4770
spec 4771 5 1467
spec 4753 1 4772
= 1650 1614
imp 4774 89
all 4775
imp 4776 89
= 722 747
imp 4778 89
all 4779
imp 4780 89
= 1750 5
imp 4782 89
all 4783
imp 4784 89
imp 4785 1507
imp 4781 4786
imp 108 1381
imp 1740 4788
all 4789
spec 125 6 1467
spec 4790 569 4791
spec 4787 846 4792
mp 1045 4793 1467
spec 102 569 1467
mp 4777 4794 4795
mp 2959 4773 4796
mp 804 4797 1467
intro 4798
intro 4799
gen 4800
gen 4801
mp 4711 1467 4802
mp 4606 4803 1467
intro 4804
mp 4713 4718 4805
intro 4806
mp 4716 4717 4807
intro 4808
mp 4676 4677 4809
intro 4810
mp 1641 1467 4811
* 2963 17
s 4813
= 973 4814
imp 4815 89
all 4816
imp 4817 89
* 1 4814
+ 4819 971
= 112 4820
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 4818 4825
imp 4826 89
= 619 4814
imp 4828 89
all 4829
imp 4830 89
+ 4819 127
= 112 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4831 4837
imp 4838 89
* 4319 112
s 4840
= 1330 4841
imp 4842 89
all 4843
imp 4844 89
* 1 4841
+ 4846 252
= 127 4847
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
imp 4845 4852
imp 4853 89
= 7 4841
imp 4855 89
all 4856
imp 4857 89
+ 4846 5
= 127 4859
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
imp 4858 4864
imp 4865 89
imp 4866 4478
imp 4854 4867
* 4429 127
s 4869
= 169 4870
imp 4871 89
all 4872
imp 4873 89
* 1 4870
+ 4875 17
= 252 4876
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
imp 4874 4881
imp 4882 89
= 7 4870
imp 4884 89
all 4885
imp 4886 89
+ 4875 5
= 252 4888
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 4887 4893
imp 4894 89
imp 4895 104
imp 4883 4896
all 4897
= 169 441
imp 4899 89
all 4900
imp 4901 89
+ 4727 17
= 569 4903
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
imp 4902 4908
imp 4909 89
imp 4735 104
imp 4910 4911
all 4912
all 4913
= 576 519
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
imp 517 4919
imp 4920 89
= 576 674
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
imp 673 4926
imp 4927 89
imp 4928 104
imp 4921 4929
all 4930
all 4931
all 4932
spec 687 17 1467
spec 4933 5 4934
spec 4914 618 4935
spec 4898 112 4936
spec 4868 3014 4937
mp 4839 4938 1467
= 1330 620
imp 4940 89
all 4941
imp 4942 89
= 1697 846
imp 4944 89
all 4945
imp 4946 89
* 846 112
s 4948
= 7 4949
imp 4950 89
all 4951
imp 4952 89
* 1 4949
+ 4954 5
= 127 4955
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
imp 4953 4960
imp 4961 89
= 817 4841
imp 4963 89
all 4964
imp 4965 89
+ 4846 815
= 127 4967
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
imp 4966 4972
imp 4973 89
imp 4962 4974
imp 4947 4975
imp 2959 4708
all 4977
spec 4978 127 1467
spec 4976 1 4979
spec 92 618 1467
mp 4943 4980 4981
mp 4606 4982 1467
mp 4827 4939 4983
mp 4585 4812 4984
intro 4985
mp 4588 4630 4986
intro 4987
mp 4629 1467 4988
intro 4989
gen 4990
mp 4608 4622 4991
intro 4992
dne 4993
intro 4994
mp 1029 1467 1467
intro 4996
intro 4997
mp 1031 1467 4998
intro 4999
dne 5000
mp 1029 4995 5001
intro 5002
mp 853 1467 1467
intro 5004
intro 5005
mp 1031 1467 5006
intro 5007
dne 5008
mp 853 5003 5009
intro 5010
mp 1032 1467 1467
intro 5012
intro 5013
mp 1034 1467 5014
intro 5015
dne 5016
mp 1032 5011 5017
intro 5018
mp 232 1467 1467
intro 5020
intro 5021
mp 1034 1467 5022
intro 5023
dne 5024
mp 232 5019 5025
intro 5026
mp 1035 5027 1467
mp 4591 1467 5028
intro 5029
gen 5030
mp 1037 1467 5031
intro 5032
dne 5033
mp 4584 1467 5034
intro 5035
gen 5036
mp 1040 1467 5037
intro 5038
dne 5039
intro 5040
gen 5041
gen 5042
gen 5043
mp 1087 4583 5044
intro 5045
= 5 51
= 17 51
= 619 4679
imp 5049 89
all 5050
imp 5051 89
+ 4684 127
= 112 5053
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
imp 5052 5058
imp 5059 89
= 7 4679
imp 5061 89
all 5062
imp 5063 89
+ 4684 5
= 112 5065
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
imp 5064 5070
imp 5071 89
= 112 1
imp 5072 5073
imp 5060 5074
* 51 112
s 5076
= 169 5077
imp 5078 89
all 5079
imp 5080 89
* 1 5077
+ 5082 17
= 127 5083
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 5081 5088
imp 5089 89
= 7 5077
imp 5091 89
all 5092
imp 5093 89
+ 5082 5
= 127 5095
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
imp 5094 5100
imp 5101 89
imp 5102 104
imp 5090 5103
all 5104
= 569 519
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
imp 517 5110
imp 5111 89
= 569 674
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 673 5117
imp 5118 89
imp 5119 104
imp 5112 5120
all 5121
all 5122
all 5123
spec 687 5 1467
spec 5124 1 5125
spec 685 0 5126
spec 5105 17 5127
spec 5075 51 5128
mp 1001 5129 1467
mp 232 5130 1467
intro 5131
mp 1001 1467 1467
intro 5133
intro 5134
mp 1003 1467 5135
intro 5136
dne 5137
mp 1001 5132 5138
intro 5139
mp 989 1467 1467
intro 5141
intro 5142
mp 1003 1467 5143
intro 5144
dne 5145
mp 989 5140 5146
intro 5147
mp 1004 1467 1467
intro 5149
intro 5150
mp 1006 1467 5151
intro 5152
dne 5153
mp 1004 5148 5154
intro 5155
mp 1006 1467 5022
intro 5157
dne 5158
mp 232 5156 5159
intro 5160
mp 1007 5161 1467
mp 5048 1467 5162
intro 5163
gen 5164
mp 1009 1467 5165
intro 5166
dne 5167
mp 5047 1467 5168
intro 5169
gen 5170
mp 1012 1467 5171
intro 5172
dne 5173
intro 5174
gen 5175
gen 5176
mp 1017 5046 5177
intro 5178
+ 148 1
= 5180 17
imp 5181 89
all 5182
imp 5183 89
= 113 148
imp 5185 89
all 5186
imp 5187 89
= 128 146
imp 5189 89
all 5190
imp 5191 89
= 147 5
imp 5193 89
all 5194
imp 5195 89
imp 5196 692
imp 5192 5197
= 1273 17
imp 5199 89
all 5200
imp 5201 89
= 1273 5
imp 5203 89
all 5204
imp 5205 89
imp 108 5206
imp 5202 5207
all 5208
spec 125 17 1467
spec 5209 70 5210
spec 5198 5 5211
= 128 3149
imp 5213 89
all 5214
imp 5215 89
imp 302 5216
spec 332 17 1467
spec 5217 1 5218
spec 1939 1 1940
mp 97 5220 2471
subst 191 0 1 1467 1945
mp 191 1467 5222
intro 5223
mp 1937 5221 5224
mp 302 5219 5225
mp 5188 5212 5226
= 148 1
imp 5228 5196
spec 110 70 1467
spec 5229 5 5230
mp 963 5231 1467
mp 5184 5227 5232
intro 5233
* 17 0
mul0 17
law 5236
= 148 311
refl 70
law 5239
subst 5238 1 0 1467 5240
subst 5228 5235 0 5237 5241
= 1 148
subst 5243 70 5 1467 5240
subst 4292 70 0 5242 5244
mp 903 1467 5245
intro 5246
mp 192 5234 5247
mp 117 1467 5248
intro 5249
gen 5250
mp 965 1467 5251
intro 5252
dne 5253
intro 5254
intro 5255
gen 5256
gen 5257
mp 970 5179 5258
intro 5259
mp 953 1467 1467
intro 5261
intro 5262
mp 955 1467 5263
intro 5264
dne 5265
mp 950 1467 1467
intro 5267
intro 5268
mp 952 5266 5269
intro 5270
dne 5271
mp 897 5272 1467
mp 298 5273 1467
intro 5274
intro 5275
intro 5276
gen 5277
gen 5278
gen 5279
mp 962 5260 5280
intro 5281
imp 1041 89
all 5283
imp 5284 89
imp 891 5285
all 5286
imp 1013 89
all 5288
imp 5289 89
ind 891
spec 5288 51 1467
spec 287 1 1467
mp 287 5292 5293
intro 5294
mp 5290 5291 5295
imp 2990 89
all 5297
imp 5298 89
* 1 17
spec 5297 5300 1467
* 112 569
s 5302
+ 5303 1
= 5304 2965
imp 5305 89
all 5306
imp 5307 89
+ 2970 5302
= 17 5309
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
imp 5308 5314
imp 5315 89
imp 5316 89
imp 2962 5317
imp 5318 89
imp 5319 89
imp 232 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 1075 5328
* 112 576
s 5330
+ 5331 1
= 5332 859
imp 5333 89
all 5334
imp 5335 89
+ 864 5330
= 17 5337
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
imp 5336 5342
imp 5343 89
imp 5344 89
imp 3002 5345
imp 5346 89
imp 5347 89
imp 232 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 1147 5356
all 5357
spec 887 17 1467
spec 5358 5 5359
spec 5329 1 5360
mp 845 5361 1467
mp 884 5301 5362
intro 5363
mp 5299 1467 5364
intro 5365
gen 5366
mp 890 1467 5367
intro 5368
dne 5369
intro 5370
gen 5371
mp 5287 5296 5372
gen 5373
mp 893 5282 5374
intro 5375
* 127 569
s 5377
+ 5378 1
= 5379 2965
imp 5380 89
all 5381
imp 5382 89
+ 2970 5377
= 17 5384
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
imp 5383 5389
imp 5390 89
imp 5391 89
imp 2962 5392
imp 5393 89
imp 5394 89
imp 232 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
* 252 576
s 5404
+ 5405 1
= 5406 4321
imp 5407 89
all 5408
imp 5409 89
+ 4326 5404
= 17 5411
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
imp 5410 5416
imp 5417 89
imp 5418 89
imp 4318 5419
imp 5420 89
imp 5421 89
imp 232 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
= 7 438
imp 5431 89
all 5432
imp 5433 89
* 1 438
+ 5435 5
= 569 5436
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
imp 5434 5441
imp 5442 89
imp 5443 251
imp 4315 5444
all 5445
all 5446
imp 5447 89
imp 5418 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
all 5454
imp 585 251
imp 4425 5456
all 5457
all 5458
imp 5459 89
imp 4444 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
* 17 127
= 780 749
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
imp 746 5474
imp 5475 89
imp 5476 251
imp 740 5477
all 5478
all 5479
imp 5480 89
imp 736 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
all 5489
all 5490
spec 772 5 1467
spec 5491 1 5492
spec 770 356 5493
spec 5468 5469 5494
* 569 747
s 5496
+ 5497 1
= 5498 4431
imp 5499 89
all 5500
imp 5501 89
+ 4436 5496
= 17 5503
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
imp 5502 5508
imp 5509 89
imp 5510 89
imp 4428 5511
imp 5512 89
imp 5513 89
imp 232 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
s 1282
= 169 5523
imp 5524 89
all 5525
imp 5526 89
imp 5527 1571
all 5528
all 5529
* 576 780
s 5531
+ 5532 1
s 2156
* 5534 5
s 5535
= 5533 5536
imp 5537 89
all 5538
imp 5539 89
* 1 5536
+ 5541 5531
= 17 5542
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 5540 5547
imp 5548 89
imp 5549 89
imp 5530 5550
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
= 112 225
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
imp 223 5566
imp 5567 89
= 252 1290
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 1289 5573
imp 5574 89
imp 4615 5575
imp 4425 5576
all 5577
all 5578
= 112 5503
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
imp 5502 5584
imp 5585 89
imp 5586 89
imp 5579 5587
imp 5588 89
imp 5589 89
imp 5568 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
spec 5559 5 1467
spec 5593 1 1467
= 217 5077
imp 5598 89
all 5599
imp 5600 89
+ 5082 51
= 127 5602
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
imp 5601 5607
imp 5608 89
= 289 846
imp 5610 89
all 5611
imp 5612 89
= 289 1614
imp 5614 89
all 5615
imp 5616 89
* 51 127
s 5618
= 7 5619
imp 5620 89
all 5621
imp 5622 89
* 1 5619
+ 5624 5
= 252 5625
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
imp 5623 5630
imp 5631 89
imp 5632 5072
imp 5617 5633
spec 5446 0 1467
spec 5634 51 5635
spec 293 252 1467
mp 5613 5636 5637
mp 5609 5638 1467
mp 232 1467 5639
= 5 576
imp 5641 89
* 256 252
s 5643
= 1120 5644
imp 5645 89
all 5646
imp 5647 89
* 1 5644
+ 5649 1118
= 569 5650
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
imp 5648 5655
imp 5656 89
+ 256 1
= 5658 2156
imp 5659 89
all 5660
imp 5661 89
+ 4736 1
= 5663 2825
imp 5664 89
all 5665
imp 5666 89
* 4736 569
s 5668
= 7 5669
imp 5670 89
all 5671
imp 5672 89
* 1 5669
+ 5674 5
= 576 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 5673 5680
imp 5681 89
* 4736 127
s 5683
= 7 5684
imp 5685 89
all 5686
imp 5687 89
* 1 5684
+ 5689 5
= 252 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5688 5695
imp 5696 89
imp 5682 5697
imp 5667 5698
* 1 747
imp 756 5443
imp 5527 5701
all 5702
spec 5703 6 1467
spec 5699 5700 5704
= 5663 6
imp 5706 89
all 5707
imp 5708 89
imp 1507 5709
spec 175 6 1467
spec 5710 576 5711
mp 1198 5712 1467
mp 5662 5705 5713
= 722 780
imp 5715 89
all 5716
imp 5717 89
* 356 569
s 5719
= 7 5720
imp 5721 89
all 5722
imp 5723 89
* 1 5720
+ 5725 5
= 576 5726
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 5724 5731
imp 5732 89
= 1285 5669
imp 5734 89
all 5735
imp 5736 89
+ 5674 1283
= 576 5738
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
imp 5737 5743
imp 5744 89
imp 5733 5745
imp 5718 5746
* 256 576
s 5748
= 1558 5749
imp 5750 89
all 5751
imp 5752 89
* 1 5749
+ 5754 1556
= 747 5755
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 5753 5760
imp 5761 89
imp 756 5762
imp 2152 5763
all 5764
spec 5765 5 1467
spec 5747 1 5766
mp 1198 5767 1467
all 5703
s 1555
= 169 5770
imp 5771 89
all 5772
imp 5773 89
imp 5774 790
all 5775
all 5776
= 722 2825
imp 5778 89
all 5779
imp 5780 89
imp 681 5733
imp 5781 5782
imp 5777 5783
s 1662
= 169 5785
imp 5786 89
all 5787
imp 5788 89
* 168 780
s 5790
= 7 5791
imp 5792 89
all 5793
imp 5794 89
* 1 5791
+ 5796 5
= 1282 5797
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
imp 5795 5802
imp 5803 89
imp 5804 756
imp 5789 5805
all 5806
all 5807
imp 5443 756
imp 5527 5809
imp 5808 5810
all 5811
* 168 1282
s 5813
= 7 5814
imp 5815 89
all 5816
imp 5817 89
* 1 5814
+ 5819 5
= 1555 5820
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
imp 5818 5825
imp 5826 89
imp 5827 789
imp 568 5828
all 5829
all 5830
imp 585 789
imp 797 5832
imp 5831 5833
all 5834
all 5835
* 168 1555
s 5837
= 7 5838
imp 5839 89
all 5840
imp 5841 89
* 1 5838
+ 5843 5
= 1662 5844
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
imp 5842 5849
imp 5850 89
= 1282 578
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
imp 575 5856
imp 5857 89
imp 5851 5858
imp 568 5859
all 5860
all 5861
= 747 700
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
imp 698 5867
imp 5868 89
imp 5869 5804
imp 797 5870
imp 5862 5871
all 5872
all 5873
all 5874
* 168 1662
s 5876
= 7 5877
imp 5878 89
all 5879
imp 5880 89
* 1 5877
+ 5882 5
= 1762 5883
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 5881 5888
imp 5889 89
imp 5890 585
imp 568 5891
all 5892
all 5893
imp 804 5827
imp 797 5895
imp 5894 5896
all 5897
all 5898
all 5899
all 5900
= 1853 782
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
imp 779 5906
imp 5907 89
imp 5908 585
imp 568 5909
all 5910
all 5911
= 1662 578
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
imp 575 5917
imp 5918 89
imp 804 5919
imp 797 5920
imp 5912 5921
all 5922
all 5923
all 5924
all 5925
all 5926
spec 813 252 1467
spec 5927 127 5928
spec 5901 112 5929
spec 5875 17 5930
spec 5836 1614 5931
spec 5812 5 5932
spec 5784 1 5933
mp 5769 5934 1467
mp 4315 5935 1467
mp 251 5936 1467
mp 5443 5768 5937
mp 5657 5714 5938
intro 5939
= 25 747
imp 5941 89
all 5942
imp 5943 89
imp 4292 89
imp 5945 1507
imp 121 5946
spec 210 5 1467
spec 5947 576 5948
= 722 6
imp 5950 89
all 5951
imp 5952 89
imp 5953 121
spec 325 5 1467
spec 5954 576 5955
mp 4315 5956 1467
mp 5944 5949 5957
mp 5642 5958 1467
mp 1198 5940 5959
mp 1132 1467 5960
intro 5961
* 17 1282
s 5963
+ 5964 1
s 6
* 5966 127
s 5967
= 5965 5968
imp 5969 89
all 5970
imp 5971 89
* 1 5968
+ 5973 5963
= 252 5974
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
imp 5972 5979
imp 5980 89
subst 3028 5 576 1467 3036
s 2825
* 5983 127
s 5984
= 1285 5985
imp 5986 89
all 5987
imp 5988 89
* 1 5985
+ 5990 1283
= 252 5991
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
imp 5989 5996
imp 5997 89
* 2156 112
s 5999
= 7 6000
imp 6001 89
all 6002
imp 6003 89
* 1 6000
+ 6005 5
= 127 6006
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
imp 6004 6011
imp 6012 89
= 1797 6000
imp 6014 89
all 6015
imp 6016 89
+ 6005 576
= 127 6018
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
imp 6017 6023
imp 6024 89
* 2825 127
s 6026
= 2224 6027
imp 6028 89
all 6029
imp 6030 89
* 1 6027
+ 6032 747
= 252 6033
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
imp 6031 6038
imp 6039 89
= 7 6027
imp 6041 89
all 6042
imp 6043 89
+ 6032 5
= 252 6045
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
imp 6044 6050
imp 6051 89
= 576 1
imp 6052 6053
imp 6040 6054
* 5523 252
s 6056
= 169 6057
imp 6058 89
all 6059
imp 6060 89
* 1 6057
+ 6062 17
= 569 6063
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
imp 6061 6068
imp 6069 89
= 7 6057
imp 6071 89
all 6072
imp 6073 89
+ 6062 5
= 569 6075
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
imp 6074 6080
imp 6081 89
imp 6082 104
imp 6070 6083
all 6084
= 169 5720
imp 6086 89
all 6087
imp 6088 89
+ 5725 17
= 576 6090
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
imp 6089 6095
imp 6096 89
imp 5733 104
imp 6097 6098
all 6099
all 6100
= 747 519
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
imp 517 6106
imp 6107 89
= 747 674
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
imp 673 6113
imp 6114 89
imp 6115 104
imp 6108 6116
all 6117
all 6118
all 6119
spec 687 112 1467
spec 6120 17 6121
spec 6101 576 6122
spec 6085 569 6123
spec 6055 1 6124
* 2156 252
s 6126
= 1797 6127
imp 6128 89
all 6129
imp 6130 89
* 1 6127
+ 6132 576
= 569 6133
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 6131 6138
imp 6139 89
= 2224 2156
imp 6141 89
all 6142
imp 6143 89
+ 2825 1
= 6145 2825
imp 6146 89
all 6147
imp 6148 89
* 2825 569
s 6150
= 7 6151
imp 6152 89
all 6153
imp 6154 89
* 1 6151
+ 6156 5
= 576 6157
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
imp 6155 6162
imp 6163 89
imp 6164 6052
imp 6149 6165
spec 5703 576 1467
spec 6166 569 6167
spec 92 1614 1467
mp 6144 6168 6169
mp 6140 6170 1467
mp 6025 6125 6171
= 169 482
imp 6173 89
all 6174
imp 6175 89
* 1 482
+ 6177 17
= 252 6178
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
imp 6176 6183
imp 6184 89
subst 6185 5 576 1467 1467
mp 6013 6172 6186
subst 5998 569 1 6187 1467
subst 5981 576 5 5982 6188
mp 1132 1467 6189
intro 6190
mp 5642 5962 6191
intro 6192
dne 6193
intro 6194
intro 6195
gen 6196
gen 6197
mp 4318 1467 6198
mp 5418 6199 1467
intro 6200
mp 5421 5640 6201
intro 6202
mp 5424 5597 6203
intro 6204
mp 5595 5596 6205
intro 6206
intro 6207
mp 5447 1467 1467
intro 6209
intro 6210
mp 5449 1467 6211
intro 6212
dne 6213
mp 5447 6208 6214
intro 6215
mp 5418 1467 1467
intro 6217
intro 6218
mp 5449 1467 6219
intro 6220
dne 6221
mp 5418 6216 6222
intro 6223
mp 5450 6224 1467
mp 5561 1467 6225
intro 6226
gen 6227
mp 5452 1467 6228
intro 6229
dne 6230
mp 5522 1467 6231
intro 6232
gen 6233
mp 5455 5495 6234
intro 6235
dne 6236
intro 6237
mp 736 1467 1467
intro 6239
intro 6240
mp 835 1467 6241
intro 6242
dne 6243
mp 736 6238 6244
intro 6245
mp 833 1467 1467
intro 6247
intro 6248
mp 835 1467 6249
intro 6250
dne 6251
mp 833 6246 6252
intro 6253
mp 836 1467 1467
intro 6255
intro 6256
mp 838 1467 6257
intro 6258
dne 6259
mp 836 6254 6260
intro 6261
mp 838 1467 5022
intro 6263
dne 6264
mp 232 6262 6265
intro 6266
mp 839 6267 1467
mp 5430 1467 6268
intro 6269
gen 6270
mp 841 1467 6271
intro 6272
dne 6273
mp 5403 1467 6274
intro 6275
gen 6276
mp 844 1467 6277
intro 6278
dne 6279
intro 6280
gen 6281
gen 6282
gen 6283
mp 888 5376 6284
intro 6285
* 356 576
s 6287
= 7 6288
imp 6289 89
all 6290
imp 6291 89
* 1 6288
+ 6293 5
= 747 6294
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
imp 6292 6299
imp 6300 89
imp 6301 89
all 6302
imp 789 89
all 6304
imp 6305 89
= 1282 244
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
imp 242 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
all 6316
spec 393 569 1467
spec 6317 252 6318
spec 6306 5 6319
= 169 6288
imp 6321 89
all 6322
imp 6323 89
+ 6293 17
= 747 6325
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
imp 6324 6330
imp 6331 89
* 618 747
s 6333
= 7 6334
imp 6335 89
all 6336
imp 6337 89
* 1 6334
+ 6339 5
= 780 6340
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 6338 6345
imp 6346 89
* 618 569
s 6348
= 169 6349
imp 6350 89
all 6351
imp 6352 89
* 1 6349
+ 6354 17
= 576 6355
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
imp 6353 6360
imp 6361 89
= 7 6349
imp 6363 89
all 6364
imp 6365 89
+ 6354 5
= 576 6367
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
imp 6366 6372
imp 6373 89
imp 6374 104
imp 6362 6375
* 620 576
s 6377
= 169 6378
imp 6379 89
all 6380
imp 6381 89
* 1 6378
+ 6383 17
= 747 6384
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
imp 6382 6389
imp 6390 89
= 7 6378
imp 6392 89
all 6393
imp 6394 89
+ 6383 5
= 747 6396
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
imp 6395 6401
imp 6402 89
imp 6403 104
imp 6391 6404
all 6405
* 356 747
s 6407
= 169 6408
imp 6409 89
all 6410
imp 6411 89
* 1 6408
+ 6413 17
= 780 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6412 6419
imp 6420 89
= 7 6408
imp 6422 89
all 6423
imp 6424 89
+ 6413 5
= 780 6426
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
imp 6425 6431
imp 6432 89
imp 6433 104
imp 6421 6434
all 6435
all 6436
= 1282 519
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 517 6442
imp 6443 89
= 1282 674
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
imp 673 6449
imp 6450 89
imp 6451 104
imp 6444 6452
all 6453
all 6454
all 6455
spec 687 252 1467
spec 6456 127 6457
spec 6437 17 6458
spec 6406 1 6459
spec 6376 5 6460
= 722 127
imp 6462 89
all 6463
imp 6464 89
= 619 252
imp 6466 89
all 6467
imp 6468 89
imp 6347 6374
imp 6469 6470
imp 740 5805
all 6472
spec 6473 17 1467
spec 6471 1 6474
mp 6465 6475 1467
mp 6301 6476 1467
mp 4735 6461 6477
mp 4910 6478 1467
subst 6347 1 5 6479 1467
mp 6332 1467 6480
intro 6481
gen 6482
mp 6303 6320 6483
intro 6484
dne 6485
intro 6486
intro 6487
intro 6488
gen 6489
gen 6490
gen 6491
gen 6492
gen 6493
gen 6494
gen 6495
mp 814 6286 6496
intro 6497
imp 421 341
imp 302 6499
all 6500
+ 252 17
+ 6502 1
= 6503 5
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
imp 6501 6508
imp 6509 89
imp 6510 89
imp 302 6511
imp 6512 89
imp 6513 89
all 6514
+ 569 112
+ 6516 1
= 6517 5
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
imp 344 6522
imp 6523 89
imp 6524 89
imp 302 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
spec 354 113 1467
spec 6530 5 6531
imp 789 251
imp 1045 6533
all 6534
all 6535
imp 6536 89
imp 1099 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 756 707
imp 740 6546
all 6547
all 6548
imp 6549 89
all 6550
imp 1329 341
imp 302 6552
all 6553
imp 789 707
imp 1045 6555
all 6556
all 6557
imp 6558 89
all 6559
imp 6560 89
imp 2302 6561
imp 6554 6562
imp 302 6563
= 1650 5
imp 6565 89
all 6566
imp 6567 89
imp 5804 707
imp 568 6569
all 6570
all 6571
imp 6572 89
all 6573
imp 6574 89
imp 6568 6575
imp 344 6576
imp 302 6577
all 6578
= 1555 578
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 575 6584
imp 6585 89
imp 6586 707
imp 568 6587
all 6588
all 6589
imp 6590 89
all 6591
imp 6592 89
imp 4785 6593
imp 344 6594
imp 302 6595
all 6596
all 6597
spec 720 127 1467
spec 6598 112 6599
spec 6579 17 6600
spec 6564 1 6601
mp 302 6602 1467
mp 6501 6603 1467
= 1273 6502
imp 6605 89
all 6606
imp 6607 89
= 1545 6516
imp 6609 89
all 6610
imp 6611 89
imp 6521 2302
imp 6612 6613
= 1650 17
imp 6615 89
all 6616
imp 6617 89
imp 108 6568
imp 6618 6619
all 6620
spec 125 127 1467
spec 6621 3986 6622
spec 6614 1 6623
= 3986 3986
spec 6606 5 1467
refl 3986
law 6627
mp 6625 6626 6628
intro 6629
mp 6608 6624 6630
mp 6507 6631 1467
mp 5206 6604 6632
imp 5804 251
imp 1198 6634
all 6635
all 6636
imp 6637 89
imp 2526 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
* 620 112
s 6647
= 619 6648
imp 6649 89
all 6650
imp 6651 89
* 1 6648
+ 6653 127
= 5 6654
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
imp 6652 6659
imp 6660 89
= 127 5436
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
imp 5434 6666
imp 6667 89
= 112 5436
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
imp 5434 6673
imp 6674 89
imp 6668 6675
imp 1045 6676
all 6677
all 6678
imp 6679 89
imp 6661 6680
imp 6681 89
imp 6682 89
all 6683
imp 1329 473
imp 302 6685
all 6686
imp 1696 554
imp 302 6688
all 6689
* 846 127
s 6691
= 169 6692
imp 6693 89
all 6694
imp 6695 89
* 1 6692
+ 6697 17
= 5 6698
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
imp 6696 6703
imp 6704 89
= 252 578
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
imp 575 6710
imp 6711 89
imp 6712 592
imp 1198 6713
all 6714
all 6715
imp 6716 89
imp 6705 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 337 6722
imp 6690 6723
imp 550 6724
imp 337 425
imp 302 6726
all 6727
= 5 4903
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
imp 4902 6733
imp 6734 89
= 569 749
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
imp 746 6740
imp 6741 89
= 112 749
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
imp 746 6747
imp 6748 89
imp 6742 6749
imp 568 6750
all 6751
all 6752
imp 6753 89
imp 6735 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
imp 421 6759
imp 6728 6760
imp 417 6761
all 6762
spec 608 1 1467
spec 607 5 6764
spec 6763 112 6765
spec 6725 17 6766
mp 298 6767 1467
mp 6687 6768 1467
= 6517 17
imp 6770 89
all 6771
imp 6772 89
= 113 6516
imp 6774 89
all 6775
imp 6776 89
+ 576 127
= 128 6778
imp 6779 89
all 6780
imp 6781 89
+ 6778 1
= 6783 5
imp 6784 89
all 6785
imp 6786 89
imp 6787 692
imp 6782 6788
spec 5209 6502 5210
spec 6789 5 6790
+ 17 252
= 6792 6502
spec 6775 252 1467
spec 3934 252 3935
mp 6793 6794 6795
intro 6796
mp 6777 6791 6797
mp 6773 6798 1467
mp 117 6769 6799
= 1697 1616
imp 6801 89
all 6802
imp 6803 89
+ 1621 569
= 17 6805
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
imp 6804 6810
imp 6811 89
imp 5827 251
imp 1610 6813
all 6814
all 6815
imp 6816 89
imp 6812 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
spec 6823 1 1467
imp 789 6675
imp 1045 6827
all 6828
all 6829
imp 6830 89
imp 6661 6831
imp 6832 89
spec 6641 17 1467
mp 6661 1467 1467
= 252 5726
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
imp 5724 6840
imp 6841 89
= 127 5726
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
imp 5724 6847
imp 6848 89
imp 6842 6849
imp 4781 6850
= 252 749
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
imp 746 6856
imp 6857 89
imp 6742 6858
imp 1610 6859
all 6860
spec 6861 5 1467
spec 6851 1 6862
mp 1045 6863 1467
* 356 780
s 6865
= 7 6866
imp 6867 89
all 6868
imp 6869 89
* 1 6866
+ 6871 5
= 1282 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
imp 6870 6877
imp 6878 89
imp 6879 6842
imp 4781 6880
imp 5827 6742
imp 1610 6882
all 6883
spec 6884 5 1467
spec 6881 1 6885
mp 1045 6886 1467
mp 789 6887 1467
mp 6668 6864 6888
intro 6889
intro 6890
gen 6891
gen 6892
mp 6830 6835 6893
intro 6894
mp 6833 6834 6895
intro 6896
mp 6643 6826 6897
intro 6898
intro 6899
mp 6679 1467 1467
intro 6901
intro 6902
mp 6681 1467 6903
intro 6904
dne 6905
mp 6679 6900 6906
intro 6907
intro 6835
intro 6909
mp 6681 1467 6910
intro 6911
dne 6912
mp 6661 6908 6913
intro 6914
mp 6682 6915 1467
mp 6825 1467 6916
intro 6917
gen 6918
mp 6684 6800 6919
intro 6920
dne 6921
mp 6646 1467 6922
intro 6923
gen 6924
mp 6551 6633 6925
intro 6926
dne 6927
intro 6928
mp 6507 1467 1467
intro 6930
intro 6931
mp 6509 1467 6932
intro 6933
dne 6934
mp 6507 6929 6935
intro 6936
mp 6501 1467 1467
intro 6938
intro 6939
mp 6509 1467 6940
intro 6941
dne 6942
mp 6501 6937 6943
intro 6944
mp 6510 1467 1467
intro 6946
intro 6947
mp 6512 1467 6948
intro 6949
dne 6950
mp 6510 6945 6951
intro 6952
mp 302 1467 1467
intro 6954
intro 6955
mp 6512 1467 6956
intro 6957
dne 6958
mp 302 6953 6959
intro 6960
mp 6513 6961 1467
mp 6545 1467 6962
intro 6963
gen 6964
mp 6515 6532 6965
intro 6966
dne 6967
gen 6968
gen 6969
gen 6970
gen 6971
mp 773 6498 6972
intro 6973
imp 756 6675
imp 1503 6975
all 6976
all 6977
imp 6978 89
all 6979
imp 6980 89
imp 337 6981
all 6982
= 25 17
imp 6984 89
all 6985
imp 6986 89
spec 6982 5 1467
spec 92 5 1467
mp 6987 6988 6989
intro 6990
= 169 618
imp 6992 89
all 6993
imp 6994 89
imp 6995 6975
all 6996
all 6997
imp 6998 89
all 6999
imp 7000 89
imp 480 7001
imp 6982 7002
all 7003
= 2 17
imp 7005 89
all 7006
imp 7007 89
imp 236 708
all 7009
all 7010
imp 7011 89
all 7012
imp 7013 89
imp 7008 7014
ind 6982
= 0 244
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
imp 242 7021
imp 7022 89
imp 5443 7023
imp 236 7024
all 7025
all 7026
spec 7012 0 1467
= 169 17
imp 7029 89
all 7030
imp 7031 89
spec 181 5 1467
= 722 0
imp 7034 89
all 7035
imp 7036 89
imp 97 1507
imp 7037 7038
spec 4790 0 4791
spec 7039 5 7040
mp 236 7041 1467
spec 97 5 1467
mp 7008 7042 7043
mp 7032 7033 7044
intro 7045
dne 7046
intro 7047
intro 7048
gen 7049
gen 7050
mp 7027 7028 7051
intro 7052
intro 7053
mp 7015 7016 7054
mp 337 1467 1467
= 169 620
imp 7057 89
all 7058
imp 7059 89
imp 789 592
imp 7060 7061
all 7062
all 7063
imp 7064 89
all 7065
imp 7066 89
imp 5733 89
all 7068
imp 756 89
all 7070
imp 7071 89
= 780 244
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
imp 242 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
all 7082
spec 393 252 1467
spec 7083 127 7084
spec 7072 5 7085
imp 5804 6749
imp 850 7087
all 7088
all 7089
imp 7090 89
all 7091
imp 7092 89
* 618 252
s 7094
= 169 7095
imp 7096 89
all 7097
imp 7098 89
* 1 7095
+ 7100 17
= 5 7101
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
imp 7099 7106
imp 7107 89
imp 6858 6749
imp 740 7109
all 7110
all 7111
imp 7112 89
imp 7108 7113
imp 7114 89
imp 7115 89
all 7116
= 59 569
imp 7118 89
all 7119
imp 7120 89
imp 1329 7121
imp 302 7122
all 7123
* 620 569
s 7125
= 169 7126
imp 7127 89
all 7128
imp 7129 89
* 1 7126
+ 7131 17
= 5 7132
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 7130 7137
imp 7138 89
= 569 782
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 779 7144
imp 7145 89
= 112 782
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
imp 779 7151
imp 7152 89
imp 7146 7153
imp 1045 7154
all 7155
all 7156
imp 7157 89
imp 7139 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 1329 7163
imp 7124 7164
imp 1259 7165
= 59 576
imp 7167 89
all 7168
imp 7169 89
imp 337 7170
imp 302 7171
all 7172
= 5 6325
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
imp 6324 7178
imp 7179 89
= 576 5797
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
imp 5795 7185
imp 7186 89
= 112 5797
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
imp 5795 7192
imp 7193 89
imp 7187 7194
imp 568 7195
all 7196
all 7197
imp 7198 89
imp 7180 7199
imp 7200 89
imp 7201 89
all 7202
imp 7203 89
imp 1696 7204
imp 7173 7205
imp 1749 7206
all 7207
= 747 578
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
imp 575 7213
imp 7214 89
imp 7215 592
imp 568 7216
all 7217
all 7218
imp 7219 89
imp 564 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 337 7225
imp 557 7226
imp 550 7227
all 7228
all 7229
spec 608 5 1467
spec 7230 112 7231
spec 7208 17 7232
spec 7166 1 7233
mp 417 7234 1467
imp 1796 7121
imp 302 7236
spec 7237 1 1467
mp 302 7238 1467
= 128 569
imp 7240 89
all 7241
imp 7242 89
imp 5206 108
imp 2208 7244
spec 125 1 1467
spec 124 112 7246
spec 7245 252 7247
mp 421 7248 1467
mp 7243 7249 1467
mp 1696 7239 7250
intro 7251
intro 7252
gen 7253
mp 428 7235 7254
= 1650 127
imp 7256 89
all 7257
imp 7258 89
imp 4785 108
imp 5944 7260
spec 124 569 7246
spec 7261 112 7262
* 618 576
s 7264
= 7 7265
imp 7266 89
all 7267
imp 7268 89
* 1 7265
+ 7270 5
= 747 7271
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
imp 7269 7276
imp 7277 89
imp 7278 2223
= 8 780
imp 7280 89
all 7281
imp 7282 89
imp 789 7283
all 7284
= 8 1282
imp 7286 89
all 7287
imp 7288 89
imp 6313 7289
all 7290
all 7291
spec 613 569 1467
spec 7292 252 7293
spec 7285 17 7294
spec 7279 1 7295
mp 5733 7296 1467
mp 1796 7263 7297
mp 7259 7298 1467
mp 421 7255 7299
imp 5827 7153
imp 2959 7301
all 7302
all 7303
imp 7304 89
all 7305
imp 7306 89
spec 7305 1 1467
= 5 252
imp 7309 89
= 722 576
imp 7311 89
all 7312
imp 7313 89
= 569 6426
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 6425 7319
imp 7320 89
= 127 6426
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
imp 6425 7326
imp 7327 89
imp 7321 7328
imp 7314 7329
= 252 5797
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
imp 5795 7335
imp 7336 89
imp 7187 7337
imp 1198 7338
all 7339
spec 7340 5 1467
spec 7330 1 7341
mp 740 7342 1467
* 356 1282
s 7344
= 7 7345
imp 7346 89
all 7347
imp 7348 89
* 1 7345
+ 7350 5
= 1555 7351
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
imp 7349 7356
imp 7357 89
imp 7358 7321
imp 7314 7359
imp 5851 7187
imp 1198 7361
all 7362
spec 7363 5 1467
spec 7360 1 7364
mp 740 7365 1467
mp 5804 7366 1467
mp 6858 7343 7367
intro 7368
= 25 569
imp 7370 89
all 7371
imp 7372 89
spec 5947 252 5948
spec 5954 252 5955
mp 850 7375 1467
mp 7373 7374 7376
mp 7310 7377 1467
mp 740 7369 7378
mp 6749 1467 7379
intro 7380
* 6 747
s 7382
= 169 7383
imp 7384 89
all 7385
imp 7386 89
* 1 7383
+ 7388 17
= 127 7389
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
imp 7387 7394
imp 7395 89
subst 3028 5 252 1467 3036
* 846 780
s 7398
= 7 7399
imp 7400 89
all 7401
imp 7402 89
* 1 7399
+ 7404 5
= 1282 7405
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
imp 7403 7410
imp 7411 89
* 1614 747
s 7413
= 7 7414
imp 7415 89
all 7416
imp 7417 89
* 1 7414
+ 7419 5
= 127 7420
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
imp 7418 7425
imp 7426 89
= 619 7399
imp 7428 89
all 7429
imp 7430 89
+ 7404 127
= 1282 7432
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
imp 7431 7437
imp 7438 89
* 1614 1282
s 7440
= 1330 7441
imp 7442 89
all 7443
imp 7444 89
* 1 7441
+ 7446 252
= 1555 7447
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
imp 7445 7452
imp 7453 89
= 7 7441
imp 7455 89
all 7456
imp 7457 89
+ 7446 5
= 1555 7459
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
imp 7458 7464
imp 7465 89
imp 7466 4478
imp 7454 7467
* 2156 1555
s 7469
= 169 7470
imp 7471 89
all 7472
imp 7473 89
* 1 7470
+ 7475 17
= 1662 7476
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
imp 7474 7481
imp 7482 89
= 7 7470
imp 7484 89
all 7485
imp 7486 89
+ 7475 5
= 1662 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 7487 7493
imp 7494 89
imp 7495 104
imp 7483 7496
all 7497
* 356 1662
s 7499
= 169 7500
imp 7501 89
all 7502
imp 7503 89
* 1 7500
+ 7505 17
= 1762 7506
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
imp 7504 7511
imp 7512 89
= 7 7500
imp 7514 89
all 7515
imp 7516 89
+ 7505 5
= 1762 7518
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 7517 7523
imp 7524 89
imp 7525 104
imp 7513 7526
all 7527
all 7528
= 1853 519
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
imp 517 7534
imp 7535 89
= 1853 674
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
imp 673 7541
imp 7542 89
imp 7543 104
imp 7536 7544
all 7545
all 7546
all 7547
spec 687 780 1467
spec 7548 747 7549
spec 7529 252 7550
spec 7498 112 7551
spec 7468 1 7552
mp 7439 7553 1467
mp 7412 7554 1467
subst 7427 112 1 7555 1467
intro 7556
* 6 1282
s 7558
= 169 7559
imp 7560 89
all 7561
imp 7562 89
* 1 7559
+ 7564 17
= 1555 7565
imp 7566 89
all 7567
imp 7568 89
imp 7569 89
imp 7563 7570
imp 7571 89
= 1 569
refl 252
law 7574
subst 7573 252 5 7397 7575
subst 7572 5 252 7576 1467
mp 7412 7557 7577
subst 7396 252 5 7397 7578
mp 6749 1467 7579
intro 7580
mp 7310 7381 7581
intro 7582
dne 7583
intro 7584
intro 7585
gen 7586
gen 7587
mp 7090 7308 7588
intro 7589
intro 7590
mp 7112 1467 1467
intro 7592
intro 7593
mp 7114 1467 7594
intro 7595
dne 7596
mp 7112 7591 7597
intro 7598
mp 7108 1467 1467
intro 7600
intro 7601
mp 7114 1467 7602
intro 7603
dne 7604
mp 7108 7599 7605
intro 7606
mp 7115 7607 1467
mp 7307 1467 7608
intro 7609
gen 7610
mp 7117 7300 7611
intro 7612
dne 7613
mp 7093 1467 7614
intro 7615
gen 7616
mp 7069 7086 7617
intro 7618
dne 7619
mp 7067 1467 7620
intro 7621
gen 7622
mp 6980 7056 7623
intro 7624
dne 7625
intro 7626
= 25 168
imp 7628 89
all 7629
imp 7630 89
imp 186 108
imp 7631 7632
spec 124 193 7246
spec 7633 17 7634
spec 102 1 1467
mp 102 7635 7636
mp 480 7637 1467
mp 337 7627 7638
intro 7639
intro 7640
gen 7641
mp 7004 7055 7642
mp 6983 6991 7643
intro 7644
intro 7645
intro 7646
gen 7647
gen 7648
gen 7649
gen 7650
mp 721 6974 7651
intro 7652
+ 527 5
= 7654 252
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
imp 673 7659
imp 7660 89
+ 527 17
= 7662 252
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
imp 517 7667
imp 7668 89
= 722 7095
imp 7670 89
all 7671
imp 7672 89
* 7095 1
+ 7674 112
= 7675 569
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
imp 7673 7680
imp 7681 89
= 7 7095
imp 7683 89
all 7684
imp 7685 89
+ 7674 5
= 7687 569
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
imp 7686 7692
imp 7693 89
imp 7694 4292
imp 7682 7695
* 7126 1
+ 7697 17
= 7698 576
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
imp 7130 7703
imp 7704 89
= 7 7126
imp 7706 89
all 7707
imp 7708 89
+ 7697 5
= 7710 576
imp 7711 89
all 7712
imp 7713 89
imp 7714 89
imp 7709 7715
imp 7716 89
imp 7717 104
imp 7705 7718
all 7719
= 644 747
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
imp 643 7725
imp 7726 89
= 362 747
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
imp 360 7732
imp 7733 89
imp 7734 104
imp 7727 7735
all 7736
all 7737
spec 663 127 1467
spec 7738 237 7739
spec 7720 5 7740
spec 7696 1 7741
+ 7100 5
= 569 7743
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
imp 7686 7748
imp 7749 89
imp 7750 7694
* 571 1
+ 7752 5
= 7753 576
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
imp 575 7758
imp 7759 89
imp 585 7760
all 7761
= 747 244
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
imp 242 7767
imp 7768 89
= 376 747
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
imp 242 7774
imp 7775 89
imp 7769 7776
all 7777
all 7778
spec 668 127 1467
spec 7779 112 7780
spec 7762 17 7781
spec 7751 5 7782
mp 526 7783 1467
mp 7669 7742 7784
spec 7751 1 7782
mp 681 7786 1467
mp 7661 7785 7787
intro 7788
intro 7789
gen 7790
gen 7791
gen 7792
gen 7793
gen 7794
mp 688 7653 7795
intro 7796
mp 242 1467 1467
intro 7798
intro 7799
mp 250 1467 7800
intro 7801
dne 7802
mp 242 1467 7803
mp 248 1467 1467
intro 7805
intro 7806
mp 250 1467 7807
intro 7808
dne 7809
spec 7664 1 1467
* 485 5
+ 7812 17
= 7813 1
= 1 252
refl 127
law 7816
subst 7815 127 244 1467 7817
= 7813 42
= 527 518
spec 66 238 1467
spec 7820 1 7821
refl 376
law 7823
subst 7819 375 243 7822 7824
subst 7814 244 127 7818 7825
mp 377 7811 7826
intro 7827
mp 7666 1467 7828
intro 7829
gen 7830
mp 247 7810 7831
intro 7832
dne 7833
mp 380 7804 7834
intro 7835
intro 7836
gen 7837
gen 7838
gen 7839
gen 7840
mp 669 7797 7841
intro 7842
imp 630 89
all 7844
+ 625 17
= 626 7846
+ 1 127
= 7848 3933
= 127 112
imp 7849 7850
= 3912 13
= 252 5
imp 7852 7853
all 7854
spec 46 112 1467
spec 7855 17 7856
spec 7851 625 7857
+ 4592 127
= 7859 1
= 569 1
* 620 1
+ 7862 112
+ 4592 112
= 7863 7864
imp 337 4292
imp 121 7866
spec 214 5 1467
spec 7867 1 7868
= 722 620
imp 7870 89
all 7871
imp 7872 89
= 619 846
imp 7874 89
all 7875
imp 7876 89
+ 1049 112
= 7878 569
+ 7862 127
= 7880 569
imp 7881 204
imp 7879 7882
imp 7877 7883
= 1330 1614
imp 7885 89
all 7886
imp 7887 89
+ 1202 127
= 7889 576
* 846 1
+ 7891 252
= 7892 576
imp 7893 204
imp 7890 7894
imp 7888 7895
all 7896
= 1697 2156
imp 7898 89
all 7899
imp 7900 89
+ 1615 252
= 7902 747
* 1614 1
+ 7904 17
= 7905 747
imp 7906 204
imp 7903 7907
imp 7901 7908
all 7909
all 7910
= 619 2825
imp 7912 89
all 7913
imp 7914 89
+ 2157 112
= 7916 780
* 2156 1
+ 7918 17
= 7919 780
imp 7920 204
imp 7917 7921
imp 7915 7922
all 7923
all 7924
all 7925
= 626 1282
= 629 1282
imp 7928 204
imp 7927 7929
imp 624 7930
all 7931
all 7932
all 7933
all 7934
spec 638 252 1467
spec 7935 127 7936
spec 7926 17 7937
spec 7911 112 7938
spec 7897 1 7939
spec 7884 5 7940
mp 7873 7941 1467
mp 630 7942 1467
mp 627 7943 1467
mp 108 7869 7944
= 1330 846
imp 7946 89
all 7947
imp 7948 89
= 7859 569
= 7863 569
imp 7951 337
imp 7950 7952
imp 7949 7953
= 1697 1614
imp 7955 89
all 7956
imp 7957 89
+ 1202 252
= 7959 576
+ 7891 127
= 7961 576
imp 7962 204
imp 7960 7963
imp 7958 7964
all 7965
= 1797 2156
imp 7967 89
all 7968
imp 7969 89
+ 1615 569
= 7971 747
imp 7972 7907
imp 7970 7973
all 7974
all 7975
spec 7926 112 7937
spec 7976 17 7977
spec 7966 5 7978
spec 7954 1 7979
mp 624 7980 1467
mp 627 7981 1467
mp 630 7982 1467
mp 204 7945 7983
subst 3028 5 1 7984 3036
subst 1971 1 5 7985 2043
refl 7846
law 7987
subst 7865 5 1 7986 7988
= 1 7878
refl 629
law 7991
subst 7990 629 252 1467 7992
subst 7861 629 7846 7989 7993
subst 7860 252 7846 7994 1467
mp 7847 7858 7995
mp 4477 1467 7996
intro 7997
gen 7998
mp 7845 1467 7999
intro 8000
dne 8001
mp 37 1467 8002
intro 8003
gen 8004
mp 647 1467 8005
intro 8006
dne 8007
intro 8008
mp 655 1467 1467
intro 8010
intro 8011
mp 657 1467 8012
intro 8013
dne 8014
mp 655 8009 8015
intro 8016
mp 360 1467 1467
intro 8018
intro 8019
mp 657 1467 8020
intro 8021
dne 8022
mp 360 8017 8023
intro 8024
mp 658 8025 1467
intro 8026
mp 648 1467 1467
intro 8028
intro 8029
mp 650 1467 8030
intro 8031
dne 8032
mp 648 8027 8033
intro 8034
mp 643 1467 1467
intro 8036
intro 8037
mp 650 1467 8038
intro 8039
dne 8040
mp 643 8035 8041
intro 8042
mp 651 8043 1467
intro 8044
intro 8045
gen 8046
gen 8047
gen 8048
gen 8049
mp 664 7843 8050
intro 8051
s 7859
+ 8053 1
= 8054 7859
imp 8055 89
all 8056
imp 8057 89
spec 181 626 1467
+ 7878 1
= 8060 7859
imp 8061 89
all 8062
imp 8063 89
= 8054 7878
imp 8065 89
all 8066
imp 8067 89
+ 4948 252
s 8069
+ 8070 1
* 846 17
+ 8072 127
= 8071 8073
imp 8074 89
all 8075
imp 8076 89
+ 8073 1
= 8078 5
imp 8079 89
all 8080
imp 8081 89
= 8071 5
imp 8083 89
all 8084
imp 8085 89
imp 8082 8086
imp 8077 8087
* 1614 127
+ 8089 569
s 8090
+ 8091 1
= 8092 17
imp 8093 89
all 8094
imp 8095 89
= 8092 5
imp 8097 89
all 8098
imp 8099 89
imp 108 8100
imp 8096 8101
all 8102
s 626
spec 125 8104 1467
spec 8103 629 8105
spec 8088 626 8106
+ 4592 620
+ 8108 1
= 8109 7878
imp 8110 89
all 8111
imp 8112 89
= 8054 8108
imp 8114 89
all 8115
imp 8116 89
+ 4948 846
= 8071 8118
imp 8119 89
all 8120
imp 8121 89
+ 8118 1
= 8123 5
imp 8124 89
all 8125
imp 8126 89
imp 8127 8086
imp 8122 8128
+ 625 618
spec 8103 8130 8105
spec 8129 629 8131
+ 4592 618
+ 8133 1
= 8134 8108
imp 8135 89
all 8136
imp 8137 89
= 8054 8133
imp 8139 89
all 8140
imp 8141 89
+ 4948 620
= 8071 8143
imp 8144 89
all 8145
imp 8146 89
+ 8143 1
= 8148 5
imp 8149 89
all 8150
imp 8151 89
imp 8152 8086
imp 8147 8153
+ 625 356
spec 8103 8155 8105
spec 8154 8130 8156
= 8104 8155
= 8053 1
imp 8159 8086
spec 110 8104 1467
spec 8160 8155 8161
= 1 8133
addS 625 112
law 8164
refl 8155
law 8166
subst 8163 8155 8104 8165 8167
mp 8158 8162 8168
mp 8142 8157 8169
+ 4592 1
= 8171 4592
imp 8172 89
all 8173
imp 8174 89
+ 4948 1
= 8176 4948
imp 8177 89
all 8178
imp 8179 89
+ 4948 5
= 8148 8181
imp 8182 89
all 8183
imp 8184 89
imp 1736 8185
imp 8180 8186
+ 8089 1
= 8188 8089
imp 8189 89
all 8190
imp 8191 89
+ 8089 17
+ 8193 1
+ 8089 5
= 8194 8195
imp 8196 89
all 8197
imp 8198 89
imp 108 8199
imp 8192 8200
all 8201
+ 6126 1
= 8203 112
imp 8204 89
all 8205
imp 8206 89
+ 6126 17
+ 8208 1
= 8209 135
imp 8210 89
all 8211
imp 8212 89
imp 108 8213
imp 8207 8214
all 8215
all 8216
spec 144 625 1467
spec 8217 625 8218
spec 8202 356 8219
spec 8187 618 8220
spec 92 625 1467
mp 8175 8221 8222
mp 624 8223 1467
mp 8138 8170 8224
mp 8117 8132 8225
+ 1049 1
= 8227 7878
imp 8228 89
all 8229
imp 8230 89
= 8109 1049
imp 8232 89
all 8233
imp 8234 89
= 8123 8072
imp 8236 89
all 8237
imp 8238 89
+ 8072 1
= 8240 5
imp 8241 89
all 8242
imp 8243 89
imp 8244 8127
imp 8239 8245
+ 8089 1614
+ 8247 1
= 8248 17
imp 8249 89
all 8250
imp 8251 89
= 8248 5
imp 8253 89
all 8254
imp 8255 89
imp 108 8256
imp 8252 8257
all 8258
spec 125 8130 1467
spec 8259 628 8260
spec 8246 629 8261
* 620 168
+ 8263 1
= 8264 1049
imp 8265 89
all 8266
imp 8267 89
= 8109 8263
imp 8269 89
all 8270
imp 8271 89
* 846 356
= 8123 8273
imp 8274 89
all 8275
imp 8276 89
+ 8273 1
= 8278 5
imp 8279 89
all 8280
imp 8281 89
imp 8282 8127
imp 8277 8283
* 618 6
spec 8259 8285 8260
spec 8284 628 8286
= 8130 8285
= 8108 1
imp 8289 8127
spec 110 8130 1467
spec 8290 8285 8291
= 1 8263
mulS 618 5
law 8294
refl 8285
law 8296
subst 8293 8285 8130 8295 8297
mp 8288 8292 8298
mp 8272 8287 8299
= 8278 1202
imp 8301 89
all 8302
imp 8303 89
imp 1507 8304
imp 4947 8305
= 1797 1614
imp 8307 89
all 8308
imp 8309 89
* 1614 17
+ 8311 1
= 8312 1615
imp 8313 89
all 8314
imp 8315 89
imp 108 8316
imp 8310 8317
all 8318
= 2224 112
imp 8320 89
all 8321
imp 8322 89
* 2156 17
+ 8324 1
= 8325 148
imp 8326 89
all 8327
imp 8328 89
imp 108 8329
imp 8323 8330
all 8331
all 8332
spec 157 618 1467
spec 8333 618 8334
spec 8319 6 8335
spec 8306 1 8336
mp 4943 8337 4981
mp 186 8338 1467
mp 8268 8300 8339
mp 8235 8262 8340
= 629 629
spec 8229 17 1467
mp 8342 8343 7992
intro 8344
mp 8231 8341 8345
mp 8113 8226 8346
mp 8068 8107 8347
= 629 626
= 7878 1
imp 8350 8082
spec 110 629 1467
spec 8351 626 8352
= 1 7859
refl 626
law 8355
subst 8354 626 252 1467 8356
subst 8350 252 626 8357 1467
mp 8349 8353 8358
mp 8064 8348 8359
mp 8058 8059 8360
intro 8361
imp 204 89
spec 616 1 1467
spec 615 5 8364
mp 8363 8365 1467
mp 186 8362 8366
intro 8367
dne 8368
intro 8369
intro 8370
intro 8371
gen 8372
gen 8373
gen 8374
gen 8375
gen 8376
gen 8377
mp 639 8052 8378
intro 8379
imp 1971 89
spec 210 1 1467
spec 209 5 8382
imp 345 337
spec 206 5 1467
spec 8384 1 8385
mp 200 8386 1467
mp 204 8383 8387
imp 4292 121
spec 110 5 1467
spec 8389 1 8390
subst 1971 1 5 1467 2043
mp 104 8391 8392
mp 108 1467 8393
intro 8394
mp 8381 8388 8395
intro 8396
gen 8397
gen 8398
mp 617 8380 8399
intro 8400
+ 5 243
= 8402 127
spec 2206 243 1467
* 5 485
+ 17 8405
= 8406 1
= 25 42
spec 15 5 1467
spec 8408 243 8409
subst 8407 244 127 7818 8410
mp 8403 8404 8411
intro 8412
mp 2208 1467 8413
intro 8414
gen 8415
mp 247 7810 8416
intro 8417
dne 8418
intro 8419
gen 8420
gen 8421
gen 8422
gen 8423
mp 614 8401 8424
intro 8425
* 6 252
s 8427
* 8428 1
* 7095 17
s 8430
= 8429 8431
imp 8432 89
all 8433
imp 8434 89
imp 1970 8435
all 8436
imp 8437 89
all 8438
imp 204 425
imp 302 8440
all 8441
* 6 569
s 8443
* 8444 1
* 5720 17
s 8446
= 8445 8447
imp 8448 89
all 8449
imp 8450 89
imp 480 8451
all 8452
imp 8453 89
all 8454
imp 8455 89
imp 8442 8456
imp 417 8457
spec 499 17 1467
spec 8458 5 8459
mp 550 8460 1467
mp 557 8461 1467
+ 7100 112
= 5 8463
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
imp 7673 8468
imp 8469 89
imp 756 6749
imp 740 8471
all 8472
all 8473
imp 8474 89
imp 8470 8475
imp 8476 89
imp 8477 89
all 8478
imp 8479 89
s 7812
* 484 252
+ 8482 17
* 8481 8483
+ 252 8484
= 8485 519
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
imp 517 8490
imp 8491 89
* 7126 112
s 8493
* 7125 576
+ 8495 127
* 8494 8496
+ 576 8497
= 8498 578
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
imp 575 8503
imp 8504 89
imp 585 8505
imp 568 8506
all 8507
all 8508
imp 8509 89
imp 8492 8510
imp 8511 89
s 375
* 237 127
+ 8514 5
* 8513 8515
+ 127 8516
spec 8478 8517 1467
= 25 484
imp 8519 89
all 8520
imp 8521 89
imp 121 5953
spec 175 5 1467
spec 8523 237 8524
= 128 484
imp 8526 89
all 8527
imp 8528 89
= 25 127
imp 8530 89
all 8531
imp 8532 89
= 113 252
imp 8534 89
all 8535
imp 8536 89
imp 5206 121
imp 8537 8538
spec 2496 112 2497
spec 8539 237 8540
mp 8533 8541 1467
+ 5618 1
= 8543 484
imp 8544 89
all 8545
imp 8546 89
= 128 5618
imp 8548 89
all 8549
imp 8550 89
* 51 252
= 1273 8552
imp 8553 89
all 8554
imp 8555 89
+ 8552 1
= 8557 5
imp 8558 89
all 8559
imp 8560 89
imp 8561 5206
imp 8556 8562
= 1545 17
imp 8564 89
all 8565
imp 8566 89
imp 108 2302
imp 8567 8568
all 8569
spec 125 112 1467
spec 8570 5076 8571
spec 8563 237 8572
= 112 5076
imp 4478 5206
spec 110 112 1467
spec 8575 5076 8576
= 1 5618
spec 56 112 1467
refl 5076
law 8580
subst 8578 5076 112 8579 8581
mp 8574 8577 8582
mp 8551 8573 8583
= 128 127
imp 8585 89
all 8586
imp 8587 89
= 289 356
imp 8589 89
all 8590
imp 8591 89
= 289 618
imp 8593 89
all 8594
imp 8595 89
= 8557 625
imp 8597 89
all 8598
imp 8599 89
imp 5206 8600
imp 8596 8601
= 289 620
imp 8603 89
all 8604
imp 8605 89
+ 4678 1
= 8607 1049
imp 8608 89
all 8609
imp 8610 89
imp 108 8611
imp 8606 8612
all 8613
= 8607 148
imp 8615 89
all 8616
imp 8617 89
imp 108 8618
imp 550 8619
all 8620
all 8621
spec 157 51 1467
spec 8622 168 8623
spec 8614 112 8624
spec 8602 112 8625
spec 293 17 1467
mp 8592 8626 8627
spec 92 112 1467
mp 8588 8628 8629
mp 8547 8584 8630
mp 8529 8542 8631
mp 8522 8525 8632
mp 517 1467 8633
* 1 8515
+ 8635 127
* 8636 238
+ 8637 5
= 8517 8638
spec 8487 8636 1467
s 527
* 8641 8483
+ 252 8642
* 1 8483
+ 8644 252
* 8645 485
+ 8646 17
= 8643 8647
s 7674
* 7094 569
+ 8650 5
* 8649 8651
+ 569 8652
* 1 8651
+ 8654 569
* 8655 7095
+ 8656 5
= 8653 8657
all 8658
s 7697
* 7125 17
+ 8661 5
* 8660 8662
+ 17 8663
* 1 8662
+ 8665 17
* 8666 7126
+ 8667 5
= 8664 8668
all 8669
all 8670
spec 512 237 1467
spec 8671 127 8672
spec 8659 5 8673
spec 8648 1 8674
mp 8639 8640 8675
intro 8676
mp 8489 8634 8677
intro 8678
mp 8492 1467 8679
= 7752 8497
imp 8681 89
all 8682
imp 8683 89
* 6288 1
= 8685 5
imp 8686 89
all 8687
imp 8688 89
+ 747 5
= 8690 6325
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
imp 6324 8695
imp 8696 89
imp 8689 8697
imp 6332 8698
+ 8650 112
* 8431 8700
= 169 6334
imp 8702 89
all 8703
imp 8704 89
+ 6339 17
= 780 8706
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
imp 8705 8711
imp 8712 89
* 6334 1
= 8714 5
imp 8715 89
all 8716
imp 8717 89
+ 780 5
= 8719 8706
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
imp 8705 8724
imp 8725 89
imp 8718 8726
imp 8713 8727
all 8728
= 169 6866
imp 8730 89
all 8731
imp 8732 89
+ 6871 17
= 1282 8734
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
imp 8733 8739
imp 8740 89
* 6866 1
= 8742 5
imp 8743 89
all 8744
imp 8745 89
+ 1282 5
= 8747 8734
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
imp 8733 8752
imp 8753 89
imp 8746 8754
imp 8741 8755
all 8756
all 8757
= 1555 519
imp 8759 89
all 8760
imp 8761 89
imp 8762 89
imp 517 8763
imp 8764 89
+ 1555 5
= 8766 519
imp 8767 89
all 8768
imp 8769 89
imp 8770 89
imp 517 8771
imp 8772 89
imp 531 8773
imp 8765 8774
all 8775
all 8776
all 8777
spec 545 569 1467
spec 8778 252 8779
spec 8758 5 8780
spec 8729 1 8781
spec 8699 8701 8782
mp 585 8783 1467
= 7752 8494
imp 8785 89
all 8786
imp 8787 89
* 846 576
s 8789
* 8790 127
s 8791
= 8685 8792
imp 8793 89
all 8794
imp 8795 89
* 8792 5
= 8685 8797
imp 8798 89
all 8799
imp 8800 89
imp 8796 8801
= 8714 17
imp 8803 89
all 8804
imp 8805 89
= 8714 69
imp 8807 89
all 8808
imp 8809 89
imp 8806 8810
all 8811
spec 322 8428 1467
spec 8812 8431 8813
spec 8802 8700 8814
* 6 576
s 8816
* 8817 1
= 8818 8792
imp 8819 89
all 8820
imp 8821 89
imp 2307 8822
spec 8823 5 1467
mp 568 8824 1467
mp 8788 8815 8825
mp 8684 8784 8826
intro 8827
intro 8828
gen 8829
gen 8830
mp 8509 8680 8831
intro 8832
mp 8512 8518 8833
intro 8834
mp 8480 1467 8835
intro 8836
gen 8837
mp 8439 8462 8838
intro 8839
dne 8840
intro 8841
intro 8842
intro 8843
gen 8844
gen 8845
gen 8846
gen 8847
mp 609 8426 8848
intro 8849
mp 517 1467 1467
intro 8851
intro 8852
mp 525 1467 8853
intro 8854
dne 8855
mp 517 1467 8856
mp 523 1467 1467
intro 8858
intro 8859
mp 525 1467 8860
intro 8861
dne 8862
+ 569 17
= 8864 8463
imp 8865 89
all 8866
imp 8867 89
= 7674 17
imp 8869 89
all 8870
+ 576 112
+ 7131 127
= 8872 8873
imp 8874 89
all 8875
imp 8876 89
* 8 7095
+ 8878 112
= 8864 8879
spec 8875 8 1467
* 18 7126
+ 8882 127
= 3933 8883
* 5 7095
+ 8885 112
= 1 576
refl 569
law 8888
subst 8887 569 8886 1467 8889
* 17 7126
+ 8891 127
+ 8892 1
= 8893 8883
* 7126 5
= 1 8895
refl 7674
law 8897
subst 8896 7674 17 1467 8898
subst 4481 17 7674 8899 4489
+ 8892 8895
= 8901 1
* 127 252
* 1 8903
* 5 8903
+ 253 112
+ 8905 8906
+ 5 8907
+ 3014 8908
+ 8904 8909
+ 1 8910
= 1 8883
= 8883 1
+ 8905 253
+ 5 8914
+ 3014 8915
+ 8904 8916
+ 1 8917
+ 8918 112
* 252 569
* 5 8920
* 17 8920
+ 8922 4479
+ 17 8923
+ 971 8924
+ 8921 8925
+ 5 8926
+ 8927 127
= 8928 1
+ 8917 112
+ 1 8930
+ 8926 127
+ 5 8932
= 8933 8
= 8932 1
+ 8916 112
+ 8904 8936
+ 8925 127
+ 8921 8938
+ 8921 1
= 8939 8940
= 8938 1
+ 8915 112
+ 3014 8943
+ 8924 127
+ 971 8945
+ 971 1
= 8946 8947
= 8945 1
+ 8914 112
+ 5 8950
+ 8923 127
+ 17 8952
= 8953 25
+ 8923 1
+ 4479 1
+ 8922 8956
= 8955 8957
* 569 576
* 112 8959
+ 8960 5
+ 8961 1
+ 8960 8
= 8962 8963
all 8964
spec 23 8905 1467
spec 8965 253 8966
spec 8958 112 8967
refl 8951
law 8969
subst 8954 8950 8907 8968 8970
+ 8924 1
+ 17 8955
= 8972 8973
+ 112 8
= 159 8975
all 8976
spec 23 5 1467
spec 8977 8914 8978
spec 8974 112 8979
subst 8949 8951 8908 8971 8980
refl 8944
law 8982
subst 8948 8943 8908 8981 8983
+ 8925 1
+ 971 8972
= 8985 8986
* 17 576
+ 8988 5
+ 8989 1
+ 8988 8
= 8990 8991
all 8992
spec 23 3014 1467
spec 8993 8915 8994
spec 8987 112 8995
subst 8942 8944 8909 8984 8996
refl 8937
law 8998
subst 8941 8936 8909 8997 8999
+ 8926 1
+ 8921 8985
= 9001 9002
* 17 8959
+ 9004 5
+ 9005 1
+ 9004 8
= 9006 9007
all 9008
spec 23 8904 1467
spec 9009 8916 9010
spec 9003 112 9011
subst 8935 8937 8910 9000 9012
refl 8931
law 9014
subst 8934 8930 8910 9013 9015
+ 8927 1
+ 5 9001
= 9017 9018
spec 23 1 1467
spec 22 8917 9020
spec 9019 112 9021
subst 8929 8931 8911 9016 9022
= 8883 7848
= 8882 1
+ 8903 252
+ 51 9026
* 13 9027
+ 5 17
+ 8920 569
+ 51 9030
* 9029 9031
= 9032 1
+ 8904 3014
+ 1 9034
+ 9035 8915
+ 8921 971
+ 5 9037
+ 9038 8924
= 9039 1
+ 9034 8915
+ 1 9041
+ 9037 8924
+ 5 9043
= 9044 8
+ 9037 1
+ 8921 8947
= 9046 9047
spec 9009 3014 9010
spec 9048 8915 9049
refl 9042
law 9051
subst 9045 9041 8917 9050 9052
+ 9038 1
+ 5 9046
= 9054 9055
spec 22 9034 9020
spec 9056 8915 9057
subst 9040 9042 8918 9053 9058
* 1 9027
* 5 9027
+ 9060 9061
* 5 9031
* 17 9031
+ 9063 9064
= 9065 1
+ 9035 9061
+ 9038 9064
= 9068 9054
= 9064 1
* 5 51
* 5 9026
+ 9071 9072
* 17 51
* 17 9030
+ 9074 9075
= 9076 1
+ 5 9072
+ 17 9075
= 9079 25
+ 8920 1
* 17 9081
+ 8922 70
= 9082 9083
* 112 8
+ 148 311
= 9085 9086
all 9087
spec 74 5 1467
spec 9088 8903 9089
spec 9084 252 9090
refl 9078
law 9092
subst 9080 9072 8914 9091 9093
+ 1 9075
= 9076 9095
refl 9073
law 9097
subst 9096 9071 5 3646 9098
subst 9077 9078 8915 9094 9099
* 17 289
+ 9074 70
= 9101 9102
spec 9088 51 9089
spec 9103 9026 9104
subst 9070 9073 8915 9100 9105
refl 9067
law 9107
subst 9069 9061 8915 9106 9108
+ 1 9064
= 9065 9110
= 9063 1
* 1 9026
+ 52 9113
* 5 9030
+ 9071 9115
= 9116 1
+ 1 9113
+ 5 9115
= 9119 8
* 5 9081
+ 8921 59
= 9121 9122
spec 74 1 1467
spec 73 8903 9124
spec 9123 252 9125
refl 9118
law 9127
subst 9120 9113 9034 9126 9128
+ 1 9115
= 9116 9130
spec 53 1 1467
refl 9114
law 9133
subst 9131 52 1 9132 9134
subst 9117 9118 9035 9129 9135
* 5 289
+ 9071 59
= 9137 9138
spec 73 51 9124
spec 9139 9026 9140
subst 9112 9114 9035 9136 9141
refl 9062
law 9143
subst 9111 9060 9035 9142 9144
subst 9066 9067 9036 9109 9145
* 9029 1
+ 59 70
= 9147 9148
spec 80 1 1467
spec 79 5 9150
spec 9149 9027 9151
subst 9033 9062 9036 9146 9152
subst 9033 9036 8918 9059 9153
* 13 7095
* 9029 7126
= 9156 9147
= 7126 1
+ 9026 51
+ 9030 51
= 9160 1
+ 51 252
+ 8903 9162
+ 8920 289
+ 51 9081
= 9164 9165
+ 8959 8
+ 8959 1
+ 5 9168
= 9167 9169
all 9170
spec 34 8903 1467
spec 9171 51 9172
spec 9166 252 9173
+ 8903 3976
+ 569 51
+ 8920 9176
= 9177 9081
+ 1 569
= 1545 9179
spec 15 252 1467
spec 9180 51 9181
refl 9175
law 9183
subst 9178 3976 9162 9182 9184
+ 9030 1
+ 8920 1545
= 9186 9187
+ 8959 5
+ 9189 1
= 9190 9167
all 9191
spec 23 8903 1467
spec 9192 252 9193
spec 9188 51 9194
subst 9161 9175 9163 9185 9195
subst 9161 9163 9027 9174 9196
s 9026
= 1 9160
+ 9026 0
s 9200
+ 9030 0
s 9202
= 9203 193
add0 9026
law 9205
refl 9201
law 9207
subst 9204 9200 9026 9206 9208
addS 9026 0
law 9210
subst 9161 9201 9198 9209 9211
refl 9159
law 9213
subst 9199 9159 9198 9212 9214
= 7126 193
= 7125 1
* 3962 252
* 9162 569
= 9219 1
+ 252 8903
spec 9180 8903 9181
+ 8552 8903
* 51 569
+ 9224 8920
+ 1 8920
= 9225 9226
spec 56 252 1467
refl 9223
law 9229
subst 9227 8552 252 9228 9230
* 9162 1
+ 55 3079
= 9232 9233
+ 51 5
* 9235 1
+ 55 59
= 9236 9237
all 9238
spec 80 51 1467
spec 9239 127 9240
spec 9234 252 9241
subst 9220 9223 9221 9231 9242
subst 9220 9221 9026 9222 9243
= 7125 3705
= 620 1
= 1 3976
= 3976 1
+ 127 0
s 9249
= 3571 193
add0 127
law 9252
refl 9250
law 9254
subst 9251 9249 127 9253 9255
addS 127 0
law 9257
subst 9248 9250 618 9256 9258
refl 3974
law 9260
subst 9247 3974 618 9259 9261
subst 9246 3974 3962 3979 9262
refl 7094
law 9264
subst 9245 618 3962 9263 9265
subst 9217 9218 9026 9244 9266
refl 7095
law 9268
subst 9216 7094 9026 9267 9269
subst 9158 9198 9159 9215 9270
subst 9158 9159 9027 9197 9271
refl 9155
law 9273
subst 9157 7095 9027 9272 9274
= 8882 7131
spec 8408 1 8409
refl 8878
law 9278
subst 9276 8 13 9277 9279
subst 9025 9155 9028 9275 9280
subst 9025 9028 8918 9154 9281
refl 8879
law 9283
subst 9024 8878 8918 9282 9284
subst 8913 8919 8911 9023 9285
subst 8912 8879 8911 9286 9284
+ 8908 9035
+ 4479 127
+ 8922 9289
+ 17 9290
+ 9291 9038
= 9292 1
+ 3014 8907
+ 8904 9294
+ 1 9295
+ 5 9296
+ 971 9290
+ 8921 9298
+ 5 9299
+ 17 9300
= 9301 1
+ 5 9295
+ 1 9303
+ 17 9299
+ 5 9305
= 9306 8
= 9305 1
+ 5 9294
+ 8904 9309
+ 17 9298
+ 8921 9311
= 9312 8940
+ 17 8947
+ 971 25
= 9314 9315
+ 5 113
= 8975 9317
all 9318
spec 34 5 1467
spec 9319 3014 9320
spec 9316 8907 9321
refl 9310
law 9323
subst 9313 9309 8909 9322 9324
+ 17 8940
+ 8921 25
= 9326 9327
spec 9319 8904 9320
spec 9328 9294 9329
subst 9308 9310 8910 9325 9330
refl 9304
law 9332
subst 9307 9303 8910 9331 9333
spec 9319 1 9320
spec 32 9295 9335
subst 9302 9304 8911 9334 9336
+ 8907 9035
+ 5 9338
+ 9290 9038
+ 17 9340
= 9341 25
= 9340 1
+ 3014 8906
+ 8904 9344
+ 1 9345
+ 8905 9346
+ 971 9289
+ 8921 9348
+ 5 9349
+ 8922 9350
= 9351 1
+ 8905 9345
+ 1 9353
+ 8922 9349
+ 5 9355
= 9356 8
= 9355 1
+ 8905 9344
+ 8904 9359
+ 8922 9348
+ 8921 9361
= 9362 8940
+ 8922 8947
+ 8922 1
+ 971 9365
= 9364 9366
+ 8960 1
+ 5 9368
= 8963 9369
all 9370
spec 34 8905 1467
spec 9371 3014 9372
spec 9367 8906 9373
refl 9360
law 9375
subst 9363 9359 9294 9374 9376
+ 8922 8940
+ 8921 9365
= 9378 9379
spec 9371 8904 9372
spec 9380 9344 9381
subst 9358 9360 9295 9377 9382
refl 9354
law 9384
subst 9357 9353 9295 9383 9385
+ 8922 8
+ 5 9365
= 9387 9388
spec 9371 1 9372
spec 9389 9345 9390
subst 9352 9354 9296 9386 9391
+ 8906 9035
+ 8905 9393
+ 9289 9038
+ 8922 9395
= 9396 9365
= 9395 1
+ 3014 112
+ 8904 9399
+ 1 9400
+ 253 9401
+ 971 127
+ 8921 9403
+ 5 9404
+ 4479 9405
= 9406 1
+ 253 9400
+ 1 9408
+ 4479 9404
+ 5 9410
= 9411 8
= 9410 1
+ 253 9399
+ 8904 9414
+ 4479 9403
+ 8921 9416
= 9417 8940
+ 4479 8947
+ 971 8956
= 9419 9420
+ 5330 8
+ 5330 1
+ 5 9423
= 9422 9424
all 9425
spec 34 253 1467
spec 9426 3014 9427
spec 9421 112 9428
refl 9415
law 9430
subst 9418 9414 9344 9429 9431
+ 4479 8940
+ 8921 8956
= 9433 9434
spec 9426 8904 9427
spec 9435 9399 9436
subst 9413 9415 9345 9432 9437
refl 9409
law 9439
subst 9412 9408 9345 9438 9440
+ 4479 8
+ 5 8956
= 9442 9443
spec 9426 1 9427
spec 9444 9400 9445
subst 9407 9409 9346 9441 9446
+ 112 9035
+ 253 9448
+ 127 9038
+ 4479 9450
= 9451 8956
= 9450 1
+ 112 9034
+ 1 9454
+ 127 9037
+ 5 9456
= 9457 8
= 9456 1
+ 112 3014
+ 8904 9460
+ 127 971
+ 8921 9462
= 9463 8940
= 128 7848
spec 15 112 1467
spec 9465 3014 9466
refl 9461
law 9468
subst 9464 9460 9399 9467 9469
+ 127 8940
+ 8921 128
= 9471 9472
+ 252 8
+ 5 1273
= 9474 9475
all 9476
spec 34 112 1467
spec 9477 8904 9478
spec 9473 3014 9479
subst 9459 9461 9400 9470 9480
refl 9455
law 9482
subst 9458 9454 9400 9481 9483
spec 9477 1 9478
spec 3969 9034 9485
subst 9453 9455 9401 9484 9486
refl 9449
law 9488
subst 9452 9448 9401 9487 9489
+ 9289 1
+ 4479 128
= 9491 9492
+ 5330 5
+ 9494 1
= 9495 9422
all 9496
spec 23 253 1467
spec 9497 112 9498
spec 9493 9035 9499
subst 9398 9449 9402 9490 9500
subst 9398 9402 9346 9447 9501
refl 9394
law 9503
subst 9397 9393 9346 9502 9504
+ 9290 1
+ 8922 9491
= 9506 9507
spec 8965 8906 8966
spec 9508 9035 9509
subst 9343 9394 9347 9505 9510
subst 9343 9347 9296 9392 9511
refl 9339
law 9513
subst 9342 9338 9296 9512 9514
+ 9291 1
+ 17 9506
= 9516 9517
spec 8977 8907 8978
spec 9518 9035 9519
subst 9293 9339 9297 9515 9520
subst 9293 9297 8911 9337 9521
+ 8908 7674
+ 9291 8895
= 9524 9516
= 8895 1
* 9027 1
* 9031 5
= 9528 1
* 9026 1
+ 55 9530
* 9030 5
+ 218 9532
= 9533 1
+ 1 9530
+ 5 9532
= 9536 8
= 9532 1
* 8903 1
+ 9539 3079
* 8920 5
* 569 5
+ 9541 9542
= 9543 1
+ 8904 3079
+ 8921 9542
= 9546 8940
* 569 1
= 9548 3705
spec 66 252 1467
spec 9549 1 9550
refl 9545
law 9552
subst 9547 3079 3014 9551 9553
+ 1 9542
= 9543 9555
= 9541 1
* 127 3014
* 252 971
= 9559 1
* 2991 252
* 253 1
* 5 3079
= 9562 9563
spec 85 127 3835
spec 9564 252 9565
* 3074 252
* 3849 569
= 9568 3705
= 3079 3014
spec 66 127 1467
spec 9570 1 9571
refl 9567
law 9573
subst 9569 3074 2991 9572 9574
= 1 9568
* 9542 1
* 569 59
= 9577 9578
all 9579
spec 86 127 1467
spec 9580 1 9581
spec 3852 252 9582
subst 9576 9567 9558 9583 9574
subst 9560 9567 9561 9575 9584
subst 9560 9561 8904 9566 9585
* 127 3079
* 252 9542
= 9588 3079
refl 9587
law 9590
subst 9589 3079 3014 9551 9591
* 8920 1
* 252 9548
= 9593 9594
spec 9580 252 9581
spec 9595 1 9596
subst 9557 9587 9558 9592 9597
subst 9557 9558 8904 9586 9598
refl 9540
law 9600
subst 9556 9539 8904 9599 9601
subst 9544 9545 9034 9554 9602
* 9030 1
+ 9593 9548
= 9604 9605
* 9189 1
* 8959 1
+ 9608 59
= 9607 9609
all 9610
spec 80 8903 1467
spec 9611 252 9612
spec 9606 1 9613
subst 9538 9540 9034 9603 9614
refl 9535
law 9616
subst 9537 9530 9034 9615 9617
+ 1 9532
= 9533 9619
spec 56 1 1467
refl 9531
law 9622
subst 9620 55 1 9621 9623
subst 9534 9535 9035 9618 9624
* 9031 1
+ 55 9604
= 9626 9627
spec 9239 9026 9240
spec 9628 1 9629
subst 9529 9531 9035 9625 9630
= 8895 64
subst 9632 7095 9027 9272 8898
subst 9526 9527 9035 9631 9633
refl 9523
law 9635
subst 9525 7674 9035 9634 9636
+ 1 8895
= 8901 9638
= 8892 1
= 8892 7848
= 8891 1
= 8891 70
refl 8885
law 9644
subst 9643 7095 9027 9272 9645
subst 9642 9061 8915 9106 9646
refl 8886
law 9648
subst 9641 8885 8915 9647 9649
subst 9640 8943 8908 8981 9650
+ 8886 7674
refl 9652
law 9653
subst 9639 8886 8908 9651 9654
subst 8902 9523 9288 9637 9655
subst 8902 9288 8911 9522 9656
subst 8902 8911 8879 9287 9657
subst 8894 7674 17 8900 9658
subst 8884 8886 569 8890 9659
mp 8880 8881 9660
intro 9661
mp 8877 1467 9662
intro 9663
gen 9664
mp 8871 1467 9665
intro 9666
dne 9667
mp 8868 1467 9668
intro 9669
gen 9670
mp 522 8863 9671
intro 9672
dne 9673
mp 536 8857 9674
intro 9675
intro 9676
intro 9677
gen 9678
gen 9679
gen 9680
gen 9681
gen 9682
mp 546 8850 9683
intro 9684
+ 3567 17
* 723 9686
+ 112 9687
= 9688 1
* 1 1410
* 17 112
* 1 9691
* 112 112
* 17 9693
* 1 9694
+ 17 9691
+ 5 9696
+ 9695 9697
+ 9692 9698
+ 9690 9699
+ 64 9700
* 5 9686
+ 9702 112
* 9703 618
+ 9704 17
= 1 9705
= 9705 1
+ 9695 9696
+ 9692 9708
+ 9690 9709
+ 64 9710
+ 9711 5
* 5 17
* 5 5469
* 112 127
* 5 9715
* 127 127
* 112 9717
* 5 9718
+ 112 9715
+ 9719 9720
+ 9716 9721
+ 9714 9722
+ 9713 9723
+ 9724 17
= 9725 1
+ 9710 5
+ 64 9727
+ 9723 17
+ 9713 9729
+ 9713 1
= 9730 9731
= 9729 1
+ 9709 5
+ 9690 9734
+ 9722 17
+ 9714 9736
+ 9714 1
= 9737 9738
= 9736 1
+ 9708 5
+ 9692 9741
+ 9721 17
+ 9716 9743
+ 9716 1
= 9744 9745
= 9743 1
+ 9696 5
+ 9695 9748
+ 9720 17
+ 9719 9750
+ 9719 1
= 9751 9752
= 9750 1
+ 5 9691
+ 17 9755
+ 112 25
+ 17 113
= 9757 9758
spec 3970 5 3971
spec 9759 9691 9760
+ 9691 5
+ 17 9762
+ 9715 17
+ 112 9764
= 9765 113
+ 9715 1
+ 1 9715
= 9767 9768
spec 15 9691 1467
spec 9769 5 9770
refl 9763
law 9772
subst 9766 9762 9755 9771 9773
+ 9720 1
+ 112 9767
= 9775 9776
spec 3989 9691 3990
spec 9777 5 9778
subst 9754 9763 9756 9774 9779
subst 9754 9756 9697 9761 9780
refl 9749
law 9782
subst 9753 9748 9697 9781 9783
+ 9721 1
+ 9719 9775
= 9785 9786
* 252 252
* 127 9788
* 17 9789
+ 9790 5
+ 9791 1
+ 9790 8
= 9792 9793
all 9794
spec 23 9695 1467
spec 9795 9696 9796
spec 9787 5 9797
subst 9747 9749 9698 9784 9798
refl 9742
law 9800
subst 9746 9741 9698 9799 9801
+ 9722 1
+ 9716 9785
= 9803 9804
* 17 8903
+ 9806 5
+ 9807 1
+ 9806 8
= 9808 9809
all 9810
spec 23 9692 1467
spec 9811 9708 9812
spec 9805 5 9813
subst 9740 9742 9699 9802 9814
refl 9735
law 9816
subst 9739 9734 9699 9815 9817
+ 9723 1
+ 9714 9803
= 9819 9820
* 17 854
+ 9822 5
+ 9823 1
+ 9822 8
= 9824 9825
all 9826
spec 23 9690 1467
spec 9827 9709 9828
spec 9821 5 9829
subst 9733 9735 9700 9818 9830
refl 9728
law 9832
subst 9732 9727 9700 9831 9833
+ 9724 1
+ 9713 9819
= 9835 9836
+ 9762 1
+ 9691 8
= 9838 9839
all 9840
spec 23 64 1467
spec 9841 9710 9842
spec 9837 5 9843
subst 9726 9728 9701 9834 9844
= 9705 42
= 9704 1
+ 9692 17
+ 64 9848
* 9849 3906
+ 9716 112
+ 9713 9851
* 9852 3962
= 9853 1
+ 64 9690
+ 9855 9709
+ 9713 9714
+ 9857 1
+ 9713 9738
= 9858 9859
spec 9841 9690 9842
spec 9860 9709 9861
* 64 3906
* 9848 3906
+ 9863 9864
* 9713 3962
* 9851 3962
+ 9866 9867
= 9868 1
+ 9855 9864
+ 9857 9867
= 9871 9858
= 9867 1
+ 9692 9695
+ 9874 9696
+ 9716 9719
+ 9876 1
+ 9716 9752
= 9877 9878
spec 9811 9695 9812
spec 9879 9696 9880
* 9692 3906
* 17 3906
+ 9882 9883
* 9716 3962
* 112 3962
+ 9885 9886
= 9887 1
+ 9874 9883
+ 9876 9886
= 9890 9877
= 9886 1
+ 9074 9691
* 112 51
+ 9894 9715
= 9895 9768
spec 53 17 1467
refl 9893
law 9898
subst 9896 9074 17 9897 9899
* 112 289
+ 9894 311
= 9901 9902
* 127 8
+ 3149 3074
= 9904 9905
all 9906
spec 74 17 1467
spec 9907 51 9908
spec 9903 112 9909
subst 9892 9893 9696 9900 9910
refl 9889
law 9912
subst 9891 9883 9696 9911 9913
+ 1 9886
= 9887 9915
= 9885 1
* 9692 51
* 9692 112
+ 9918 9919
* 9716 51
* 9716 127
+ 9921 9922
= 9923 1
+ 9692 9919
+ 9716 9922
= 9926 9745
= 9922 1
* 9691 112
* 1 9929
* 9715 127
* 5 9931
= 9932 59
* 9715 1
* 112 3074
= 9934 9935
all 3848
spec 86 17 1467
spec 9937 112 9938
spec 9936 112 9939
refl 9930
law 9941
subst 9933 9929 9694 9940 9942
* 9716 1
* 5 9934
= 9944 9945
spec 85 9691 3835
spec 9946 112 9947
subst 9928 9930 9695 9943 9948
refl 9925
law 9950
subst 9927 9919 9695 9949 9951
+ 1 9922
= 9923 9953
spec 53 9692 1467
refl 9920
law 9956
subst 9954 9918 9692 9955 9957
subst 9924 9925 9874 9952 9958
* 9716 289
+ 9921 9944
= 9960 9961
* 9806 8
* 9806 5
* 9806 1
+ 9964 9965
= 9963 9966
all 9967
spec 74 9692 1467
spec 9968 51 9969
spec 9962 112 9970
subst 9917 9920 9874 9959 9971
refl 9884
law 9973
subst 9916 9882 9874 9972 9974
subst 9888 9889 9875 9914 9975
* 9851 1
+ 9944 311
= 9977 9978
* 9807 1
+ 9965 59
= 9980 9981
all 9982
spec 80 9692 1467
spec 9983 17 9984
spec 9979 3906 9985
subst 9873 9884 9875 9976 9986
subst 9873 9875 9709 9881 9987
refl 9870
law 9989
subst 9872 9864 9709 9988 9990
+ 1 9867
= 9868 9992
= 9866 1
* 64 51
* 64 112
+ 9995 9996
* 9713 51
* 9713 127
+ 9998 9999
= 10000 1
+ 64 9996
+ 9713 9999
= 10003 9731
* 9713 1
* 5 70
= 10005 10006
spec 85 5 3835
spec 10007 112 10008
refl 10002
law 10010
subst 10004 9996 9690 10009 10011
+ 1 9999
= 10000 10013
spec 53 64 1467
refl 9997
law 10016
subst 10014 9995 64 10015 10017
subst 10001 10002 9855 10012 10018
* 9713 289
+ 9998 10005
= 10020 10021
* 9691 8
* 9691 5
* 9691 1
+ 10024 10025
= 10023 10026
all 10027
spec 74 64 1467
spec 10028 51 10029
spec 10022 112 10030
subst 9994 9997 9855 10019 10031
refl 9865
law 10033
subst 9993 9863 9855 10032 10034
subst 9869 9870 9856 9991 10035
* 9852 1
+ 10005 9977
= 10037 10038
* 9762 1
+ 10025 59
= 10040 10041
all 10042
spec 80 64 1467
spec 10043 9848 10044
spec 10039 3906 10045
subst 9854 9865 9856 10036 10046
subst 9854 9856 9711 9862 10047
* 9849 356
* 9852 618
= 10050 10037
= 618 1
spec 9465 51 9466
= 1 3974
= 3974 1
= 9250 193
add0 112
law 10057
refl 3941
law 10059
subst 10056 3679 112 10058 10060
addS 112 0
law 10062
subst 10055 3941 356 10061 10063
refl 3937
law 10065
subst 10054 3937 356 10064 10066
subst 10052 3937 3906 10053 10067
refl 10049
law 10069
subst 10051 356 3906 10068 10070
* 1 618
= 9704 10072
= 9703 1
+ 64 9692
+ 10075 17
+ 9713 9716
+ 10077 1
+ 9713 9745
= 10078 10079
spec 9841 9692 9842
spec 10080 17 10081
= 9703 3933
= 9702 1
* 1 9755
* 5 25
+ 9713 59
= 10086 10087
spec 73 5 9124
spec 10088 9691 10089
= 9702 59
= 9686 1
= 9686 42
spec 3839 17 3840
refl 502
law 10095
subst 10093 406 9691 10094 10096
subst 10092 9762 9755 9771 10097
refl 505
law 10099
subst 10091 502 9755 10098 10100
subst 10084 10085 10075 10090 10101
refl 506
law 10103
subst 10083 505 10075 10102 10104
subst 10074 10076 9849 10082 10105
refl 507
law 10107
subst 10073 506 9849 10106 10108
subst 9847 10049 9850 10071 10109
subst 9847 9850 9711 10048 10110
refl 508
law 10112
subst 9846 507 9711 10111 10113
subst 9707 9712 9701 9845 10114
subst 9706 508 9701 10115 10113
+ 9695 9755
+ 9692 10117
+ 9690 10118
+ 64 10119
+ 17 10120
+ 17 9715
+ 9719 10122
+ 9716 10123
+ 9714 10124
+ 9713 10125
+ 112 10126
= 10127 1
+ 17 10119
+ 64 10129
+ 112 10125
+ 9713 10131
= 10132 9731
= 10131 1
+ 17 10118
+ 9690 10135
+ 112 10124
+ 9714 10137
= 10138 9738
= 10137 1
+ 17 10117
+ 9692 10141
+ 112 10123
+ 9716 10143
= 10144 9745
= 10143 1
+ 9695 9756
+ 112 10122
+ 9719 10148
= 10149 9752
refl 10147
law 10151
subst 10150 9756 9697 9761 10152
+ 112 9752
+ 9719 113
= 10154 10155
spec 3970 9695 3971
spec 10156 9755 10157
subst 10146 10147 9698 10153 10158
refl 10142
law 10160
subst 10145 10141 9698 10159 10161
+ 112 9745
+ 9716 113
= 10163 10164
spec 3970 9692 3971
spec 10165 10117 10166
subst 10140 10142 9699 10162 10167
refl 10136
law 10169
subst 10139 10135 9699 10168 10170
+ 112 9738
+ 9714 113
= 10172 10173
spec 3970 9690 3971
spec 10174 10118 10175
subst 10134 10136 9700 10171 10176
refl 10130
law 10178
subst 10133 10129 9700 10177 10179
+ 112 9731
+ 9713 113
= 10181 10182
spec 3970 64 3971
spec 10183 10119 10184
subst 10128 10130 9701 10180 10185
= 9688 113
= 9687 1
+ 1 1076
+ 51 10189
* 10190 9755
+ 5 935
+ 51 10192
* 10193 10122
= 10194 1
+ 9690 9874
+ 64 10196
+ 9755 10197
+ 9714 9876
+ 9713 10199
+ 10122 10200
= 10201 1
+ 9695 9691
+ 9692 10203
+ 9690 10204
+ 64 10205
+ 5 10206
+ 9719 9715
+ 9716 10208
+ 9714 10209
+ 9713 10210
+ 17 10211
= 10212 1
+ 5 10205
+ 64 10214
+ 17 10210
+ 9713 10216
= 10217 9731
= 10216 1
+ 5 10204
+ 9690 10220
+ 17 10209
+ 9714 10222
= 10223 9738
= 10222 1
+ 5 10203
+ 9692 10226
+ 17 10208
+ 9716 10228
= 10229 9745
+ 17 9752
+ 9719 25
= 10231 10232
spec 9319 9695 9320
spec 10233 9691 10234
refl 10227
law 10236
subst 10230 10226 10117 10235 10237
+ 17 9745
+ 9716 25
= 10239 10240
spec 9319 9692 9320
spec 10241 10203 10242
subst 10225 10227 10118 10238 10243
refl 10221
law 10245
subst 10224 10220 10118 10244 10246
+ 17 9738
+ 9714 25
= 10248 10249
spec 9319 9690 9320
spec 10250 10204 10251
subst 10219 10221 10119 10247 10252
refl 10215
law 10254
subst 10218 10214 10119 10253 10255
+ 17 9731
+ 9713 25
= 10257 10258
spec 9319 64 9320
spec 10259 10205 10260
subst 10213 10215 10120 10256 10261
+ 9691 10197
+ 5 10263
+ 9715 10200
+ 17 10265
= 10266 25
= 10265 1
+ 9691 10196
+ 64 10269
+ 9715 10199
+ 9713 10271
= 10272 9731
= 10271 1
+ 9691 9874
+ 9690 10275
+ 9715 9876
+ 9714 10277
= 10278 9738
= 10277 1
+ 9691 9695
+ 9692 10281
+ 9715 9719
+ 9716 10283
= 10284 9745
spec 9769 9695 9770
refl 10282
law 10287
subst 10285 10281 10203 10286 10288
+ 9715 9745
+ 9716 9767
= 10290 10291
+ 8903 8
+ 8903 1
+ 5 10294
= 10293 10295
all 10296
spec 34 9691 1467
spec 10297 9692 10298
spec 10292 9695 10299
subst 10280 10282 10204 10289 10300
refl 10276
law 10302
subst 10279 10275 10204 10301 10303
+ 9715 9738
+ 9714 9767
= 10305 10306
spec 10297 9690 10298
spec 10307 9874 10308
subst 10274 10276 10205 10304 10309
refl 10270
law 10311
subst 10273 10269 10205 10310 10312
+ 9715 9731
+ 9713 9767
= 10314 10315
spec 10297 64 10298
spec 10316 10196 10317
subst 10268 10270 10206 10313 10318
refl 10264
law 10320
subst 10267 10263 10206 10319 10321
+ 10122 1
+ 17 9767
= 10323 10324
spec 8977 9691 8978
spec 10325 10197 10326
subst 10202 10264 10207 10322 10327
subst 10202 10207 10120 10262 10328
* 51 9755
* 10189 9755
+ 10330 10331
* 51 10122
* 10192 10122
+ 10333 10334
= 10335 1
+ 9755 10331
+ 10122 10334
= 10338 10323
= 10334 1
+ 9690 9695
+ 10075 10341
+ 9714 9719
+ 10077 10343
= 10344 1
+ 9692 10341
+ 64 10346
+ 9716 10343
+ 9713 10348
= 10349 9731
+ 9716 9738
+ 9714 9745
= 10351 10352
+ 9806 1
+ 5 10354
= 9809 10355
all 10356
spec 34 9692 1467
spec 10357 9690 10358
spec 10353 9695 10359
refl 10347
law 10361
subst 10350 10346 10196 10360 10362
spec 10080 10341 10081
subst 10345 10347 10197 10363 10364
* 1076 9755
+ 10085 10366
* 5 10122
* 935 10122
+ 10368 10369
= 10370 1
+ 10075 10366
+ 10077 10369
= 10373 10078
= 10369 1
* 1076 5
* 1076 9691
+ 10376 10377
* 935 17
* 935 9715
+ 10379 10380
= 10381 1
+ 9690 10377
+ 9714 10380
= 10384 9738
= 10380 1
* 112 9691
* 1 10387
* 127 9715
* 5 10389
= 10390 59
= 10389 1
* 406 112
* 3567 127
= 10394 2991
refl 10393
law 10396
subst 10395 406 9691 10094 10397
= 1 10394
* 3567 1
* 127 311
= 10400 10401
spec 3853 17 3854
spec 10402 112 10403
subst 10399 10393 10387 10404 10397
subst 10392 10393 9929 10398 10405
subst 10392 9929 9694 9940 10406
refl 10388
law 10408
subst 10391 10387 9694 10407 10409
spec 3834 9691 3836
subst 10386 10388 9695 10410 10411
refl 10383
law 10413
subst 10385 10377 9695 10412 10414
+ 1 10380
= 10381 10416
= 10379 1
* 1 148
* 5 146
= 10420 59
spec 3839 5 3840
refl 10419
law 10423
subst 10421 148 1410 10422 10424
spec 3834 5 3836
subst 10418 10419 9690 10425 10426
refl 10378
law 10428
subst 10417 10376 9690 10427 10429
subst 10382 10383 10341 10415 10430
* 935 25
+ 10379 3832
= 10432 10433
* 17 252
* 10435 8
* 10435 5
* 10435 1
+ 10437 10438
= 10436 10439
all 10440
spec 74 1076 1467
spec 10441 5 10442
spec 10434 9691 10443
subst 10375 10378 10341 10431 10444
refl 10372
law 10446
subst 10374 10366 10341 10445 10447
+ 1 10369
= 10370 10449
refl 10367
law 10451
subst 10450 10085 10075 10090 10452
subst 10371 10372 10342 10448 10453
* 10192 1
+ 59 3832
= 10455 10456
spec 79 1076 9150
spec 10457 9755 10458
subst 10340 10367 10342 10454 10459
subst 10340 10342 10197 10365 10460
refl 10337
law 10462
subst 10339 10331 10197 10461 10463
+ 1 10334
= 10335 10465
= 10333 1
* 51 9691
+ 218 10468
* 51 9715
+ 4678 10470
= 10471 1
+ 5 10468
+ 17 10470
= 10474 25
spec 56 9691 1467
refl 10473
law 10477
subst 10475 10468 9691 10476 10478
+ 1 10470
= 10471 10480
spec 56 5 1467
refl 10469
law 10483
subst 10481 218 5 10482 10484
subst 10472 10473 9755 10479 10485
* 51 25
+ 4678 55
= 10487 10488
* 51 8
+ 218 55
= 10490 10491
all 10492
spec 74 51 1467
spec 10493 5 10494
spec 10489 9691 10495
subst 10467 10469 9755 10486 10496
refl 10332
law 10498
subst 10466 10330 9755 10497 10499
subst 10336 10337 10198 10464 10500
* 10193 1
+ 55 10455
= 10502 10503
spec 9239 10189 9240
spec 10504 9755 10505
subst 10195 10332 10198 10501 10506
subst 10195 10198 10120 10329 10507
* 10190 502
* 10193 9686
= 10510 10502
refl 10509
law 10512
subst 10511 502 9755 10098 10513
* 1 9686
= 9687 10515
= 723 1
+ 10189 51
+ 10192 51
= 10519 1
+ 51 1076
+ 1 10521
+ 5 289
+ 51 8
= 10523 10524
spec 34 1 1467
spec 33 51 10526
spec 10525 1076 10527
+ 1076 51
+ 1 10529
+ 935 51
+ 5 10531
= 10532 8
+ 935 1
+ 1 935
= 10534 10535
spec 15 1076 1467
spec 10536 51 10537
refl 10530
law 10539
subst 10533 10529 10521 10538 10540
+ 10192 1
+ 5 10534
= 10542 10543
spec 22 1076 9020
spec 10544 51 10545
subst 10520 10530 10522 10541 10546
subst 10520 10522 10190 10528 10547
s 10189
= 1 10519
+ 10189 0
s 10551
+ 10192 0
s 10553
= 10554 193
add0 10189
law 10556
refl 10552
law 10558
subst 10555 10551 10189 10557 10559
addS 10189 0
law 10561
subst 10520 10552 10549 10560 10562
refl 10518
law 10564
subst 10550 10518 10549 10563 10565
= 723 193
= 625 1
* 3906 1
* 3962 5
= 10570 1
+ 55 311
+ 218 3149
= 10573 1
+ 1 311
+ 5 3149
= 10576 8
refl 10575
law 10578
subst 10577 311 1076 3841 10579
+ 1 3149
= 10573 10581
refl 10572
law 10583
subst 10582 55 1 9621 10584
subst 10574 10575 10189 10580 10585
* 3962 1
+ 55 3074
= 10587 10588
spec 9239 112 9240
spec 10589 1 10590
subst 10571 10572 10189 10586 10591
= 625 64
refl 361
law 10594
subst 10593 356 3906 10068 10595
subst 10568 10569 10189 10592 10596
refl 501
law 10598
subst 10567 361 10189 10597 10599
subst 10517 10549 10518 10566 10600
subst 10517 10518 10190 10548 10601
refl 503
law 10603
subst 10516 501 10190 10602 10604
subst 10188 10509 10191 10514 10605
subst 10188 10191 10120 10508 10606
refl 504
law 10608
subst 10187 503 10120 10607 10609
subst 9689 10121 9701 10186 10610
subst 9689 9701 508 10116 10611
gen 10612
gen 10613
gen 10614
gen 10615
mp 513 9685 10616
intro 10617
imp 480 8435
all 10619
imp 10620 89
all 10621
imp 10622 89
imp 204 10623
all 10624
spec 10624 1 1467
spec 92 1 1467
mp 92 10626 10627
intro 10628
imp 360 8435
all 10630
imp 10631 89
all 10632
imp 10633 89
imp 436 10634
imp 10624 10635
all 10636
= 7 0
imp 10638 89
all 10639
imp 10640 89
imp 10641 491
all 10642
imp 10643 89
all 10644
imp 10645 89
imp 97 10646
ind 10624
* 6 112
s 10649
* 10650 1
* 238 0
s 10652
= 10651 10653
imp 10654 89
all 10655
imp 10656 89
imp 10641 10657
all 10658
spec 10644 0 1467
spec 181 1 1467
imp 97 186
imp 236 10662
imp 108 1507
imp 1385 10664
all 10665
spec 125 193 1467
spec 10666 0 10667
spec 10663 1 10668
mp 10641 10669 1467
mp 97 10670 2471
mp 180 10661 10671
intro 10672
dne 10673
intro 10674
gen 10675
mp 10659 10660 10676
intro 10677
intro 10678
mp 10647 10648 10679
spec 7633 5 7634
mp 102 10681 7636
mp 436 10682 1467
mp 204 1467 10683
= 7 618
imp 10685 89
all 10686
imp 10687 89
* 7126 17
s 10689
= 8445 10690
imp 10691 89
all 10692
imp 10693 89
imp 10688 10694
all 10695
imp 10696 89
all 10697
imp 10698 89
* 441 5
= 10700 8649
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
all 10705
= 113 112
imp 10707 89
all 10708
imp 10709 89
* 571 5
= 10711 8660
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 1970 10718
imp 8588 10719
imp 7124 10720
imp 1259 10721
imp 1696 7170
imp 302 10723
all 10724
* 742 5
s 8685
= 10726 10727
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
all 10732
imp 10733 89
imp 436 10734
imp 2208 10735
imp 10725 10736
imp 1749 10737
all 10738
= 59 747
imp 10740 89
all 10741
imp 10742 89
imp 421 10743
imp 302 10744
all 10745
* 775 5
* 6408 1
s 10748
= 10747 10749
imp 10750 89
all 10751
imp 10752 89
imp 10753 89
all 10754
imp 10755 89
imp 436 10756
imp 432 10757
imp 10746 10758
imp 2217 10759
all 10760
all 10761
spec 457 112 1467
spec 10762 17 10763
spec 10739 17 10764
spec 10722 5 10765
mp 417 10766 1467
mp 428 10767 1467
spec 92 17 1467
mp 10710 10768 10769
mp 797 10770 1467
= 7 620
imp 10772 89
all 10773
imp 10774 89
* 8790 17
s 10776
= 8818 10777
imp 10778 89
all 10779
imp 10780 89
imp 10775 10781
all 10782
imp 10783 89
all 10784
imp 10785 89
= 7 846
imp 10787 89
all 10788
imp 10789 89
* 7383 1
* 7414 17
s 10792
= 10791 10793
imp 10794 89
all 10795
imp 10796 89
imp 10790 10797
all 10798
imp 10799 89
all 10800
imp 10801 89
* 127 10777
+ 10803 17
* 8790 10804
s 10805
= 8818 10806
imp 10807 89
all 10808
imp 10809 89
imp 10775 10810
all 10811
* 17 8649
+ 10813 1
spec 10800 10814 1467
* 775 1
= 10816 5
imp 10817 89
all 10818
imp 10819 89
s 8895
* 8494 10821
* 112 10821
+ 10823 5
* 7126 10824
s 10825
= 1 10806
* 8790 1
s 10828
* 127 10829
+ 10830 1
* 8790 10831
s 10832
* 8792 10829
= 10833 10834
* 7414 1
s 10836
* 5 10837
+ 10838 1
* 7414 10839
s 10840
* 7414 5
s 10842
* 10843 10837
= 10841 10844
all 10845
spec 468 7126 1467
spec 10846 112 10847
spec 10835 5 10848
refl 10826
law 10850
subst 10827 10826 10822 10849 10851
= 1 127
imp 10853 89
* 8792 10777
= 8818 10855
imp 10856 89
all 10857
imp 10858 89
* 7414 252
s 10860
= 10816 10861
imp 10862 89
all 10863
imp 10864 89
* 10861 5
= 10816 10866
imp 10867 89
all 10868
imp 10869 89
imp 10865 10870
= 8742 17
imp 10872 89
all 10873
imp 10874 89
= 8742 69
imp 10876 89
all 10877
imp 10878 89
imp 10875 10879
all 10880
* 193 569
s 10882
spec 322 10883 1467
spec 10881 8494 10884
spec 10871 10821 10885
= 7 252
imp 10887 89
all 10888
imp 10889 89
= 10791 10861
imp 10891 89
all 10892
imp 10893 89
imp 2307 10894
spec 10895 1 1467
spec 209 127 8382
spec 325 1 1467
spec 324 127 10898
mp 10775 10899 1467
mp 1329 10897 10900
mp 10854 10901 1467
mp 10890 10896 10902
mp 8822 10886 10903
mp 10859 1467 10904
intro 10905
* 7414 112
s 10907
* 10861 10908
= 10791 10909
imp 10910 89
all 10911
imp 10912 89
subst 1971 1 127 1467 2043
* 846 747
s 10915
* 10916 1
= 10917 5
imp 10918 89
all 10919
imp 10920 89
* 10821 8494
= 1 10855
* 8792 1
* 1 8792
= 10924 10925
spec 66 8494 1467
spec 10926 10821 10927
refl 10822
law 10929
subst 10923 10822 10922 10928 10930
* 6378 1
= 10932 10777
imp 10933 89
all 10934
imp 10935 89
= 10917 10908
imp 10937 89
all 10938
imp 10939 89
* 10908 5
= 10917 10941
imp 10942 89
all 10943
imp 10944 89
imp 10940 10945
* 1614 780
s 10947
* 10948 1
= 10949 17
imp 10950 89
all 10951
imp 10952 89
= 10949 69
imp 10954 89
all 10955
imp 10956 89
imp 10953 10957
all 10958
spec 322 6349 1467
spec 10959 10821 10960
spec 10946 8494 10961
* 6349 17
= 10963 10821
spec 10934 17 1467
mp 10964 10965 1467
intro 10966
mp 10936 10962 10967
subst 10921 10922 10822 10931 10968
subst 10913 127 1 10914 10969
mp 10859 1467 10970
intro 10971
mp 10854 10906 10972
intro 10973
dne 10974
subst 10820 10822 10826 10852 10975
intro 10976
gen 10977
mp 10812 10815 10978
intro 10979
mp 10802 1467 10980
intro 10981
gen 10982
mp 10703 1467 10983
intro 10984
dne 10985
mp 10786 1467 10986
intro 10987
gen 10988
mp 10706 10771 10989
intro 10990
dne 10991
mp 10699 1467 10992
intro 10993
gen 10994
mp 10622 10684 10995
intro 10996
dne 10997
intro 10998
intro 10999
gen 11000
mp 10637 10680 11001
mp 10625 10629 11002
intro 11003
intro 11004
gen 11005
gen 11006
mp 500 10618 11007
intro 11008
s 148
* 17 11010
+ 11011 5
* 112 11012
s 11013
= 11014 1
* 17 17
* 5 11016
* 1 11017
+ 5300 9713
+ 11018 11019
+ 51 11020
s 406
* 11022 11010
= 1 11023
= 11023 1
+ 51 9713
+ 51 5300
* 11026 11027
+ 51 9691
+ 51 1410
* 11029 11030
= 11031 1
+ 11018 9713
+ 11027 11033
* 5 9694
+ 11035 9691
+ 11030 11036
= 11037 1
+ 5300 11033
+ 51 11039
+ 1410 11036
+ 51 11041
= 11042 289
+ 11035 1
+ 1410 11044
+ 1410 1
+ 11035 11046
= 11045 11047
+ 5469 8
+ 5469 1
+ 5 11050
= 11049 11051
all 11052
spec 34 5300 1467
spec 11053 11018 11054
spec 11048 9713 11055
refl 11040
law 11057
subst 11043 11039 11020 11056 11058
+ 11030 1
+ 51 11046
= 11060 11061
+ 9235 1
= 11063 10524
all 11064
spec 23 51 1467
spec 11065 5300 11066
spec 11062 11033 11067
subst 11038 11040 11021 11059 11068
* 51 11027
* 9713 11027
+ 11070 11071
* 51 11030
* 9691 11030
+ 11073 11074
= 11075 1
+ 11027 11071
+ 11030 11074
= 11078 11060
= 11074 1
+ 9713 11018
+ 9691 1
+ 1 9691
= 11082 11083
spec 15 9713 1467
spec 11084 11018 11085
* 9713 5300
+ 9998 11087
* 9691 51
* 9691 1410
+ 11089 11090
= 11091 1
+ 9713 11087
+ 9691 11090
= 11094 11082
= 11090 1
* 1 11016
* 5 11097
* 5 9693
* 17 11099
= 11100 1
* 64 11016
spec 10007 11016 10008
* 59 11016
* 69 9693
* 1 9693
= 11105 11106
= 70 5300
spec 66 5 1467
spec 11108 1 11109
refl 11104
law 11111
subst 11107 59 64 11110 11112
= 1 11105
* 148 1
* 112 59
= 11115 11116
all 11117
spec 86 5 1467
spec 11118 1 11119
spec 84 11016 11120
subst 11114 11104 11098 11121 11112
subst 11101 11104 11102 11113 11122
subst 11101 11102 11018 11103 11123
* 17 5300
* 5 11125
* 112 1410
* 17 11127
= 11128 70
= 11127 1
* 5300 17
* 1410 1
* 5 311
= 11132 11133
spec 85 17 3835
spec 11134 17 11135
* 70 17
* 148 112
= 11138 1076
= 311 1076
spec 66 17 1467
spec 11140 1 11141
refl 11137
law 11143
subst 11139 70 5300 11142 11144
= 1 11138
spec 9937 1 9938
spec 11117 17 11147
subst 11146 11137 11125 11148 11144
subst 11130 11137 11131 11145 11149
subst 11130 11131 11097 11136 11150
refl 11126
law 11152
subst 11129 11125 11097 11151 11153
* 17 311
= 10025 11155
spec 11118 17 11119
spec 11156 5300 11157
subst 11096 11126 11098 11154 11158
subst 11096 11098 11018 11124 11159
refl 11093
law 11161
subst 11095 11087 11018 11160 11162
+ 1 11090
= 11091 11164
spec 53 9713 1467
refl 11088
law 11167
subst 11165 9998 9713 11166 11168
subst 11092 11093 11081 11163 11169
* 9691 289
+ 11089 10025
= 11171 11172
* 9715 8
* 9715 5
+ 11175 9934
= 11174 11176
all 11177
spec 74 9713 1467
spec 11178 51 11179
spec 11173 5300 11180
subst 11080 11088 11081 11170 11181
subst 11080 11081 11033 11086 11182
refl 11077
law 11184
subst 11079 11071 11033 11183 11185
+ 1 11074
= 11075 11187
= 11073 1
* 51 51
* 51 5300
+ 11190 11191
* 51 1410
+ 11190 11193
= 11194 1
+ 51 11191
+ 51 11193
= 11197 289
spec 56 5300 1467
refl 11196
law 11200
subst 11198 11191 5300 11199 11201
+ 1 11193
= 11194 11203
spec 56 51 1467
refl 11192
law 11206
subst 11204 11190 51 11205 11207
subst 11195 11196 11027 11202 11208
* 51 289
+ 11190 55
= 11210 11211
spec 10493 51 10494
spec 11212 5300 11213
subst 11189 11192 11027 11209 11214
refl 11072
law 11216
subst 11188 11070 11027 11215 11217
subst 11076 11077 11034 11186 11218
* 11029 1
+ 55 10025
= 11220 11221
spec 9239 9713 9240
spec 11222 11027 11223
subst 11032 11072 11034 11219 11224
subst 11032 11034 11021 11069 11225
* 11026 459
* 11029 11010
= 11228 11220
= 11010 1
+ 5300 51
+ 1 1410
= 11046 11232
spec 15 5300 1467
spec 11233 51 11234
s 5300
+ 1410 51
= 1 11237
= 11237 1
+ 5300 0
s 11240
+ 1410 0
s 11242
= 11243 193
add0 5300
law 11245
refl 11241
law 11247
subst 11244 11240 5300 11246 11248
addS 5300 0
law 11250
subst 11239 11241 11236 11249 11251
refl 11231
law 11253
subst 11238 11231 11236 11252 11254
= 11010 193
refl 459
law 11257
subst 11256 70 5300 11142 11258
subst 11230 11236 11231 11255 11259
subst 11230 11231 11027 11235 11260
refl 11227
law 11262
subst 11229 459 11027 11261 11263
* 1 11010
= 11023 11265
= 11022 1
+ 9713 51
spec 11084 51 11085
s 9713
+ 9691 51
= 1 11271
= 11271 1
+ 9713 0
s 11274
+ 9691 0
s 11276
= 11277 193
add0 9713
law 11279
refl 11275
law 11281
subst 11278 11274 9713 11280 11282
addS 9713 0
law 11284
subst 11273 11275 11270 11283 11285
refl 11268
law 11287
subst 11272 11268 11270 11286 11288
= 11022 193
spec 11140 5 11141
refl 464
law 11292
subst 11290 69 9713 11291 11293
subst 11267 11270 11268 11289 11294
subst 11267 11268 11026 11269 11295
refl 465
law 11297
subst 11266 464 11026 11296 11298
subst 11025 11227 11028 11264 11299
subst 11025 11028 11021 11226 11300
subst 11024 465 11021 11301 11298
+ 11020 51
+ 1410 9691
+ 11035 11304
+ 11305 51
= 11306 1
+ 51 11019
+ 11018 11308
+ 11035 289
+ 51 11044
= 11310 11311
* 17 9718
+ 11313 8
+ 11313 1
+ 5 11315
= 11314 11316
all 11317
spec 34 11018 1467
spec 11318 51 11319
spec 11312 11019 11320
+ 11019 51
+ 11018 11322
+ 11304 51
+ 11035 11324
= 11325 11044
= 11324 1
+ 5300 11026
+ 1410 289
= 11329 11061
spec 11053 51 11054
spec 11330 9713 11331
+ 5300 11268
+ 1410 11271
= 11334 11046
refl 11333
law 11336
subst 11335 11268 11026 11269 11337
+ 11304 1
+ 1410 11082
= 11339 11340
+ 5469 5
+ 11342 1
= 11343 11049
all 11344
spec 23 5300 1467
spec 11345 9713 11346
spec 11341 51 11347
subst 11327 11333 11328 11338 11348
subst 11327 11328 11308 11332 11349
refl 11323
law 11351
subst 11326 11322 11308 11350 11352
+ 11305 1
+ 11035 11339
= 11354 11355
+ 11313 5
+ 11357 1
= 11358 11314
all 11359
spec 23 11018 1467
spec 11360 11019 11361
spec 11356 51 11362
subst 11307 11323 11309 11353 11363
subst 11307 11309 11021 11321 11364
s 11020
= 1 11306
+ 11020 0
s 11368
+ 11305 0
s 11370
= 11371 193
add0 11020
law 11373
refl 11369
law 11375
subst 11372 11368 11020 11374 11376
addS 11020 0
law 11378
subst 11307 11369 11366 11377 11379
refl 11303
law 11381
subst 11367 11303 11366 11380 11382
= 11014 193
= 11013 1
* 1 9713
+ 11386 5
+ 1 11387
* 17 11388
* 5 9691
+ 11390 17
+ 5 11391
* 112 11392
= 11393 1
* 17 11387
+ 70 11395
* 112 11391
+ 148 11397
= 11398 1
+ 5300 11395
+ 1410 11397
= 11401 11046
= 11397 1
* 17 11386
+ 11404 69
* 112 11390
+ 11406 406
= 11407 1
+ 11018 69
+ 11035 406
= 11410 11044
refl 11409
law 11412
subst 11411 69 9713 11291 11413
+ 1 406
= 11407 11415
= 11406 1
* 17 9713
* 1 11418
* 5 10387
= 11420 59
= 10387 1
* 9713 17
spec 11156 17 11157
* 69 17
= 10393 1076
refl 11425
law 11427
subst 11426 69 9713 11291 11428
= 1 10393
* 406 1
* 112 70
= 11431 11432
spec 9937 5 9938
spec 11433 17 11434
subst 11430 11425 11418 11435 11428
subst 11422 11425 11423 11429 11436
subst 11422 11423 11017 11424 11437
refl 11419
law 11439
subst 11421 11418 11017 11438 11440
* 5300 9713
spec 11134 9713 11135
* 70 9713
* 148 9691
= 11445 9692
refl 11444
law 11447
subst 11446 70 5300 11142 11448
= 1 11445
spec 11117 9713 11147
subst 11450 11444 11404 11451 11448
subst 11417 11444 11442 11449 11452
subst 11417 11442 11419 11443 11453
subst 11417 11419 11018 11441 11454
refl 11405
law 11456
subst 11416 11404 11018 11455 11457
subst 11408 11409 11033 11414 11458
+ 11390 1
* 112 11460
+ 11406 311
= 11461 11462
spec 9907 11386 9908
spec 11463 5 11464
subst 11403 11405 11033 11459 11465
refl 11400
law 11467
subst 11402 11395 11033 11466 11468
+ 1 11397
= 11398 11470
refl 11396
law 11472
subst 11471 70 5300 11142 11473
subst 11399 11400 11039 11469 11474
spec 9907 1 9908
spec 9087 11387 11476
subst 11394 11396 11039 11475 11477
subst 11394 11039 11020 11056 11478
= 11013 311
= 11012 1
+ 11387 1
+ 11391 5
= 11483 1
+ 11386 13
+ 11390 8
+ 5 11460
= 11486 11487
* 17 9715
+ 11489 8
+ 11489 1
+ 5 11491
= 11490 11492
all 11493
spec 34 11386 1467
spec 11494 1 11495
spec 11488 5 11496
+ 11386 8
+ 11390 18
= 11499 11460
refl 11498
law 11501
subst 11500 8 13 9277 11502
+ 11391 1
+ 11390 25
= 11504 11505
+ 11489 5
+ 11507 1
= 11508 11490
all 11509
spec 23 11386 1467
spec 11510 5 11511
spec 11506 1 11512
subst 11484 11498 11485 11503 11513
subst 11484 11485 11388 11497 11514
= 11012 13
= 11011 1
* 5 11027
* 17 11030
= 11519 1
+ 5 11386
spec 8408 11386 8409
* 5 5300
+ 9071 11523
* 17 1410
+ 9074 11525
= 11526 1
+ 5 11523
+ 17 11525
= 11529 25
= 11525 1
* 64 17
spec 10007 17 10008
* 59 17
* 69 112
= 11535 1076
refl 11534
law 11537
subst 11536 59 64 11110 11538
= 1 11535
spec 84 17 11120
subst 11540 11534 11523 11541 11538
subst 11531 11534 11532 11539 11542
subst 11531 11532 11386 11533 11543
refl 11528
law 11545
subst 11530 11523 11386 11544 11546
+ 1 11525
= 11526 11548
refl 11524
law 11550
subst 11549 9071 5 3646 11551
subst 11527 11528 11521 11547 11552
spec 9103 5300 9104
subst 11520 11524 11521 11553 11554
subst 11520 11521 11387 11522 11555
= 11011 70
refl 460
law 11558
subst 11557 459 11027 11261 11559
subst 11517 11518 11387 11556 11560
refl 461
law 11562
subst 11516 460 11387 11561 11563
subst 11481 11482 11388 11515 11564
refl 462
law 11566
subst 11480 461 11388 11565 11567
subst 11385 11389 11020 11479 11568
refl 463
law 11570
subst 11384 462 11020 11569 11571
subst 11015 11366 11303 11383 11572
subst 11015 11303 11021 11365 11573
subst 11015 11021 465 11302 11574
gen 11575
gen 11576
gen 11577
mp 469 11009 11578
intro 11579
* 5720 5
* 6349 1
s 11582
= 11581 11583
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
= 58 252
imp 11591 89
all 11592
spec 7123 193 1467
spec 293 1 1467
mp 293 11594 11595
imp 692 186
imp 1503 11597
spec 10666 17 10667
spec 11598 112 11599
+ 193 5
= 11601 17
spec 478 5 1467
+ 6 17
= 11604 1
+ 51 13
+ 168 5
= 1 11607
= 11607 1
+ 3904 5
= 11610 1
+ 51 18
= 11612 289
refl 10524
law 11614
subst 11613 8 13 9277 11615
+ 3904 1
+ 51 25
= 11617 11618
spec 11065 5 11066
spec 11619 1 11620
subst 11611 10524 11606 11616 11621
= 11607 13
= 168 1
+ 5 51
spec 8408 51 8409
= 1 3932
= 3932 1
+ 5 0
s 11629
= 3940 193
add0 5
law 11632
refl 11630
law 11634
subst 11631 11629 5 11633 11635
addS 5 0
law 11637
subst 11628 11630 6 11636 11638
refl 11625
law 11640
subst 11627 11625 6 11639 11641
subst 11624 11625 9235 11626 11642
refl 7
law 11644
subst 11623 6 9235 11643 11645
subst 11609 11063 11606 11622 11646
subst 11608 7 11606 11647 11645
+ 289 5
spec 11065 1 11066
spec 11064 5 11650
= 11604 42
= 6 1
+ 1 51
spec 15 1 1467
spec 14 51 11655
= 1 11625
= 11625 1
+ 1 0
s 11659
= 11630 193
add0 1
law 11662
refl 11660
law 11664
subst 11661 11659 1 11663 11665
addS 1 0
law 11667
subst 11658 11660 193 11666 11668
refl 11654
law 11670
subst 11657 11654 193 11669 11671
subst 11653 11654 289 11656 11672
refl 11601
law 11674
subst 11652 193 289 11673 11675
subst 11605 11649 11606 11651 11676
subst 11605 11606 7 11648 11677
subst 11605 7 17 1467 11678
mp 11602 11603 11679
intro 11680
mp 480 11600 11681
mp 2142 11682 1467
mp 1970 11596 11683
* 7265 5
s 10932
= 11685 11686
imp 11687 89
all 11688
imp 11689 89
imp 11690 89
all 11691
imp 11692 89
* 5720 1
* 5719 5719
* 5719 11695
s 11696
= 11694 11697
imp 11698 89
all 11699
= 289 5719
imp 11701 89
all 11702
imp 11703 89
spec 404 437 1467
= 289 625
imp 11706 89
all 11707
imp 11708 89
imp 302 11709
imp 8596 11710
spec 309 168 1467
spec 11711 252 11712
mp 8592 11713 8627
mp 1749 11714 1467
mp 11704 11705 11715
* 620 747
s 11717
* 11718 5
s 10917
= 11719 11720
imp 11721 89
all 11722
imp 11723 89
imp 11724 89
all 11725
imp 11726 89
* 618 17
* 618 7264
* 11728 11729
+ 11730 5
* 7265 11731
= 11732 11686
imp 11733 89
all 11734
imp 11735 89
* 356 5719
* 2353 11737
+ 11738 1
spec 11725 11739 1467
* 5720 11739
* 6349 11738
s 11742
= 11741 11743
spec 11734 11738 1467
= 11732 1
* 5720 11738
+ 11747 11694
* 7265 11730
+ 11749 11685
= 11750 1
+ 11747 11697
* 7264 7264
* 7264 11753
s 11754
+ 11749 11755
= 11756 1
* 570 11738
s 11758
+ 11747 11759
* 6287 11730
s 11761
+ 11749 11762
= 11763 1
+ 5720 570
* 11765 11738
s 11766
+ 7265 6287
* 11768 11730
s 11769
* 1 11730
s 11771
= 11770 11772
= 1 6378
= 6378 1
+ 356 168
* 11776 569
s 11777
+ 618 356
* 11779 576
s 11780
= 11781 1
+ 5719 570
s 11783
= 1 11768
+ 7265 1
+ 7264 1
s 11787
= 11786 11788
spec 11 5719 1467
spec 11789 570 11790
refl 11765
law 11792
subst 11785 11765 11784 11791 11793
= 11781 193
* 11779 1
+ 628 361
= 11796 11797
+ 620 5
* 11799 1
+ 7862 59
= 11800 11801
all 11802
spec 80 356 1467
spec 11803 168 11804
spec 11798 569 11805
refl 11778
law 11807
subst 11795 11777 11783 11806 11808
subst 11782 11784 11765 11794 11809
s 3728
= 6378 11811
+ 356 17
s 11813
= 1 11779
addS 356 17
law 11816
refl 11776
law 11818
subst 11815 11776 11814 11817 11819
= 620 193
+ 618 112
= 1 11822
refl 11813
law 11824
subst 11823 11813 127 1467 11825
refl 618
law 11827
subst 11821 127 11813 11826 11828
subst 9246 11814 11776 11820 11829
refl 6349
law 11831
subst 11812 618 11776 11830 11832
subst 11775 11778 11765 11810 11833
subst 11774 6349 11765 11834 11832
refl 11767
law 11836
subst 11773 11765 6349 11835 11837
+ 11747 11758
s 11839
+ 11749 11761
s 11841
= 11842 193
= 1 11769
* 11768 1
* 7265 1
* 6287 1
+ 11846 11847
= 11845 11848
+ 11718 5
* 11850 1
* 11718 1
+ 11852 59
= 11851 11853
all 11854
spec 80 5720 1467
spec 11855 570 11856
spec 11849 11738 11857
refl 11766
law 11859
subst 11844 11766 11839 11858 11860
refl 11840
law 11862
subst 11843 11839 11766 11861 11863
addS 11747 11758
law 11865
subst 11764 11840 11767 11864 11866
subst 11764 11767 11743 11838 11867
+ 11749 193
= 11756 11869
= 1 11761
= 11761 1
* 168 2353
* 569 11737
* 11873 11874
* 576 11729
* 1 11876
= 11877 11754
* 356 11728
= 1 11879
= 11879 1
* 168 5
* 356 11882
* 356 17
* 618 11884
= 11885 628
refl 11883
law 11887
subst 11886 11882 569 1467 11888
+ 11390 1410
+ 9713 11890
+ 5 11891
= 1 11885
= 11885 1
+ 5 9713
* 3906 11895
* 3962 9696
= 11897 1
+ 11895 11890
+ 9696 1
+ 17 11082
= 11900 11901
spec 8977 9713 8978
spec 11902 11890 11903
* 51 11895
* 112 11895
+ 11905 11906
* 51 9696
* 127 9696
+ 11908 11909
= 11910 1
+ 11895 11906
+ 9696 11909
= 11913 11900
= 11909 1
+ 1410 11390
+ 1 5469
= 11050 11917
spec 15 1410 1467
spec 11918 11390 11919
* 112 9713
+ 148 11921
* 127 9691
+ 146 11923
= 11924 1
+ 1410 11921
+ 5469 11923
= 11927 11050
= 11923 1
* 5 406
* 17 3567
= 11931 70
refl 11930
law 11933
subst 11932 406 9691 10094 11934
* 1410 17
* 5469 1
* 17 3074
= 11937 11938
spec 11118 112 11119
spec 11939 17 11940
* 148 17
* 146 112
= 11943 1076
refl 11942
law 11945
subst 11944 148 1410 10422 11946
= 1 11943
* 146 1
* 127 70
= 11949 11950
spec 3853 5 3854
spec 11951 17 11952
subst 11948 11942 11921 11953 11946
subst 11929 11942 11936 11947 11954
subst 11929 11936 11930 11941 11955
subst 11929 11930 11390 11935 11956
refl 11926
law 11958
subst 11928 11921 11390 11957 11959
+ 1 11923
= 11924 11961
refl 11922
law 11963
subst 11962 148 1410 10422 11964
subst 11925 11926 11916 11960 11965
* 127 25
+ 146 3074
= 11967 11968
* 252 8
+ 3849 3079
= 11970 11971
all 11972
spec 74 112 1467
spec 11973 5 11974
spec 11969 9713 11975
subst 11915 11922 11916 11966 11976
subst 11915 11916 11890 11920 11977
refl 11912
law 11979
subst 11914 11906 11890 11978 11980
+ 1 11909
= 11910 11982
= 11908 1
* 51 9713
+ 218 11985
+ 4678 10468
= 11987 1
+ 5 11985
+ 17 10468
= 11990 25
spec 56 9713 1467
refl 11989
law 11993
subst 11991 11985 9713 11992 11994
+ 1 10468
= 11987 11996
refl 11986
law 11998
subst 11997 218 5 10482 11999
subst 11988 11989 11895 11995 12000
spec 10489 9713 10495
subst 11984 11986 11895 12001 12002
refl 11907
law 12004
subst 11983 11905 11895 12003 12005
subst 11911 11912 11899 11981 12006
spec 10589 11895 10590
subst 11898 11907 11899 12007 12008
subst 11898 11899 11892 11904 12009
* 3906 11882
* 3962 11884
= 12012 10587
= 11884 1
* 3904 5
* 3906 17
= 12016 1
+ 218 69
+ 4678 406
= 12019 1
+ 5 69
+ 17 406
= 12022 25
refl 12021
law 12024
subst 12023 69 9713 11291 12025
= 12019 11415
refl 12018
law 12028
subst 12027 218 5 10482 12029
subst 12020 12021 11895 12026 12030
= 10569 10572
spec 9239 17 9240
spec 12032 5 12033
subst 12017 12018 11895 12031 12034
= 11884 5300
refl 11882
law 12037
subst 12036 168 3904 3952 12038
subst 12014 12015 11895 12035 12039
refl 12011
law 12041
subst 12013 11882 11895 12040 12042
* 1 11884
= 11885 12044
subst 12045 356 3906 10068 11888
subst 11894 12011 11896 12043 12046
subst 11894 11896 11892 12010 12047
subst 11893 11883 11892 12048 11888
+ 5 1410
* 3904 12050
+ 17 5469
* 3906 12052
= 12053 1
+ 9713 11390
+ 12050 12055
+ 9691 11489
+ 12052 12057
= 12058 1
+ 1410 12055
+ 5 12060
+ 5469 12057
+ 17 12062
= 12063 25
= 12062 1
+ 9713 11916
+ 5469 11489
+ 9691 12067
= 12068 11082
refl 12066
law 12070
subst 12069 11916 11890 11920 12071
+ 5469 11082
+ 9691 11050
= 12073 12074
+ 854 8
+ 854 1
+ 5 12077
= 12076 12078
all 12079
spec 34 1410 1467
spec 12080 9713 12081
spec 12075 11390 12082
subst 12065 12066 11891 12072 12083
refl 12061
law 12085
subst 12064 12060 11891 12084 12086
+ 12052 1
+ 17 11050
= 12088 12089
spec 8977 1410 8978
spec 12090 12055 12091
subst 12059 12061 11892 12087 12092
* 51 12050
* 17 12050
+ 12094 12095
* 51 12052
* 112 12052
+ 12097 12098
= 12099 1
+ 12050 12095
+ 12052 12098
= 12102 12088
= 12098 1
+ 69 11525
* 112 5469
+ 406 12106
= 12107 1
+ 9713 11525
+ 9691 12106
= 12110 11082
= 12106 1
* 9713 112
spec 11156 112 11157
* 406 127
= 12115 2991
refl 11535
law 12117
subst 12116 69 9713 11291 12118
= 1 12115
spec 11433 112 11434
subst 12120 11535 11525 12121 12118
subst 12112 11535 12113 12119 12122
subst 12112 12113 11390 12114 12123
refl 12109
law 12125
subst 12111 11525 11390 12124 12126
+ 1 12106
= 12107 12128
refl 12105
law 12130
subst 12129 69 9713 11291 12131
subst 12108 12109 12055 12127 12132
* 112 25
+ 406 311
= 12134 12135
spec 9907 5 9908
spec 12136 1410 12137
subst 12104 12105 12055 12133 12138
refl 12101
law 12140
subst 12103 12095 12055 12139 12141
+ 1 12098
= 12099 12143
= 12097 1
+ 218 11193
* 51 5469
+ 4678 12147
= 12148 1
+ 5 11193
+ 17 12147
= 12151 25
spec 56 1410 1467
refl 12150
law 12154
subst 12152 11193 1410 12153 12155
+ 1 12147
= 12148 12157
refl 12146
law 12159
subst 12158 218 5 10482 12160
subst 12149 12150 12050 12156 12161
spec 10489 1410 10495
subst 12145 12146 12050 12162 12163
refl 12096
law 12165
subst 12144 12094 12050 12164 12166
subst 12100 12101 12056 12142 12167
spec 12032 12050 12033
subst 12054 12096 12056 12168 12169
subst 12054 12056 11892 12093 12170
* 3904 2353
* 3906 11728
= 12173 10569
= 11728 1
* 3906 5
* 3962 17
= 12177 1
+ 218 148
+ 4678 146
= 12180 1
+ 5 148
+ 17 146
= 12183 25
refl 12182
law 12185
subst 12184 148 1410 10422 12186
+ 1 146
= 12180 12188
refl 12179
law 12190
subst 12189 218 5 10482 12191
subst 12181 12182 12050 12187 12192
spec 10589 5 10590
subst 12178 12179 12050 12193 12194
= 11728 5300
refl 2353
law 12197
subst 12196 356 3906 10068 12198
subst 12175 12176 12050 12195 12199
refl 12172
law 12201
subst 12174 2353 12050 12200 12202
* 1 11728
= 11879 12204
refl 11873
law 12206
subst 12205 168 3904 3952 12207
subst 11881 12172 12051 12203 12208
subst 11881 12051 11892 12171 12209
subst 11881 11892 11883 12049 12210
subst 11881 11883 5719 11889 12211
subst 11880 11873 5719 12212 12207
* 7264 1
= 12214 11754
= 1 11876
= 11876 1
* 569 356
* 12218 5719
* 576 618
* 12220 7264
* 1 7264
= 12221 12222
* 576 1
= 12224 3728
spec 66 569 1467
spec 12225 356 12226
refl 12219
law 12228
subst 12223 12218 5719 12227 12229
= 1 12221
* 12220 1
* 576 628
= 12232 12233
* 747 5
* 12235 1
* 747 59
= 12236 12237
all 12238
spec 86 569 1467
spec 12239 356 12240
spec 12234 5719 12241
subst 12231 12219 11874 12242 12229
subst 12217 12219 11695 12230 12243
refl 11874
law 12245
subst 12216 11874 11695 12244 12246
refl 11696
law 12248
subst 12215 11695 11874 12247 12249
subst 11878 5719 11873 12213 12250
* 11728 1
* 6287 12252
* 11879 12224
= 12253 12254
* 6333 59
* 747 1
* 625 12257
= 12256 12258
all 12259
* 4592 59
* 1049 70
= 12261 12262
all 12263
all 12264
spec 412 168 1467
spec 12265 569 12266
spec 12260 2353 12267
spec 12255 11737 12268
subst 11872 11875 11696 12251 12269
refl 11758
law 12271
subst 11871 11758 11696 12270 12272
refl 11752
law 12274
subst 11870 11696 11758 12273 12275
subst 11757 11760 11743 11868 12276
+ 11749 1
= 11750 12278
refl 11748
law 12280
subst 12279 11694 11697 1467 12281
subst 11751 11752 11743 12277 12282
+ 11730 1
* 7265 12284
+ 11749 11846
= 12285 12286
* 11718 8
+ 11719 11852
= 12288 12289
all 12290
spec 74 5720 1467
spec 12291 11738 12292
spec 12287 1 12293
subst 11746 11748 11743 12283 12294
mp 11744 11745 12295
intro 12296
mp 11736 11740 12297
intro 12298
mp 11727 1467 12299
intro 12300
gen 12301
mp 11700 11716 12302
intro 12303
dne 12304
mp 11693 1467 12305
intro 12306
gen 12307
mp 11593 11684 12308
intro 12309
dne 12310
mp 11590 1467 12311
intro 12312
gen 12313
mp 435 1467 12314
intro 12315
dne 12316
intro 12317
intro 12318
intro 12319
intro 12320
gen 12321
gen 12322
gen 12323
gen 12324
mp 458 11580 12325
intro 12326
* 3567 69
= 12328 1
* 112 83
* 112 69
* 127 12331
= 12332 1
* 112 10006
* 146 148
= 1 12335
spec 11951 70 11952
refl 408
law 12338
subst 12336 408 12334 12337 12339
= 12332 3074
= 12331 1
* 17 148
= 1 12343
= 12343 1
= 12343 70
refl 10006
law 12347
subst 12346 70 5300 11142 12348
subst 12345 11523 11386 11544 12349
subst 12344 10006 11386 12350 12348
* 17 64
= 11921 1
* 1 69
= 11930 59
refl 12354
law 12356
subst 12355 69 9713 11291 12357
* 5300 5
spec 11134 5 11135
* 70 5
= 11942 5300
refl 12361
law 12363
subst 12362 70 5300 11142 12364
= 1 11942
spec 11117 5 11147
subst 12366 12361 12352 12367 12364
subst 12353 12361 12359 12365 12368
subst 12353 12359 12354 12360 12369
subst 12353 12354 11386 12358 12370
= 12331 311
refl 83
law 12373
subst 12372 59 64 11110 12374
subst 12342 12352 11386 12371 12375
subst 12342 11386 10006 12351 12376
refl 12330
law 12378
subst 12341 83 10006 12377 12379
subst 12333 12334 408 12340 12380
spec 10402 59 10403
subst 12329 12330 408 12381 12382
gen 12383
gen 12384
gen 12385
gen 12386
mp 413 12327 12387
intro 12388
spec 395 1 1467
mp 302 12390 1467
* 168 1
* 17 11016
s 12393
= 12392 12394
imp 12395 89
all 12396
imp 12397 89
s 59
* 6 12399
= 12400 399
spec 12396 12399 1467
s 64
* 193 12403
* 1 1
* 1 12405
s 12406
= 12404 12407
subst 3028 5 193 1467 3036
* 6 5
s 12410
* 5966 12411
= 12412 1
+ 12405 12406
+ 12405 12414
+ 12405 12415
+ 1 12416
+ 1 12417
+ 1 12418
+ 51 12419
+ 51 12420
* 193 193
* 193 12422
s 12423
* 6 6
* 6 12425
s 12426
= 1 12427
= 12427 1
+ 12420 51
+ 397 398
+ 397 12431
+ 397 12432
+ 5 12433
+ 5 12434
+ 5 12435
+ 51 12436
+ 12437 51
= 12438 1
+ 12419 51
+ 51 12440
+ 12436 51
+ 51 12442
= 12443 289
= 12442 1
+ 51 12418
+ 1 12446
spec 10525 12418 10527
+ 12418 51
+ 1 12449
+ 12435 51
+ 5 12451
= 12452 8
= 12451 1
+ 51 12417
+ 1 12455
spec 10525 12417 10527
+ 12417 51
+ 1 12458
+ 12434 51
+ 5 12460
= 12461 8
= 12460 1
+ 51 12416
+ 1 12464
spec 10525 12416 10527
+ 12416 51
+ 1 12467
+ 12433 51
+ 5 12469
= 12470 8
= 12469 1
+ 51 12415
+ 12405 12473
+ 397 289
+ 397 1
+ 51 12476
= 12475 12477
+ 11016 8
+ 11016 1
+ 5 12480
= 12479 12481
all 12482
spec 34 12405 1467
spec 12483 51 12484
spec 12478 12415 12485
+ 12415 51
+ 12405 12487
+ 12432 51
+ 397 12489
= 12490 12476
= 12489 1
+ 51 12414
+ 12405 12493
spec 12478 12414 12485
+ 12414 51
+ 12405 12496
+ 12431 51
+ 397 12498
= 12499 12476
= 12498 1
+ 51 12406
+ 12405 12502
spec 12478 12406 12485
+ 12406 51
+ 12405 12505
+ 398 51
+ 397 12507
= 12508 12476
+ 398 1
+ 1 398
= 12510 12511
spec 15 12406 1467
spec 12512 51 12513
refl 12506
law 12515
subst 12509 12505 12502 12514 12516
+ 12431 1
+ 397 12510
= 12518 12519
+ 11016 5
+ 12521 1
= 12522 12479
all 12523
spec 23 12405 1467
spec 12524 12406 12525
spec 12520 51 12526
subst 12501 12506 12503 12517 12527
subst 12501 12503 12493 12504 12528
refl 12497
law 12530
subst 12500 12496 12493 12529 12531
+ 12432 1
+ 397 12518
= 12533 12534
spec 12524 12414 12525
spec 12535 51 12536
subst 12492 12497 12494 12532 12537
subst 12492 12494 12473 12495 12538
refl 12488
law 12540
subst 12491 12487 12473 12539 12541
+ 12433 1
+ 397 12533
= 12543 12544
spec 12524 12415 12525
spec 12545 51 12546
subst 12472 12488 12474 12542 12547
subst 12472 12474 12464 12486 12548
refl 12468
law 12550
subst 12471 12467 12464 12549 12551
+ 12434 1
+ 5 12543
= 12553 12554
spec 22 12416 9020
spec 12555 51 12556
subst 12463 12468 12465 12552 12557
subst 12463 12465 12455 12466 12558
refl 12459
law 12560
subst 12462 12458 12455 12559 12561
+ 12435 1
+ 5 12553
= 12563 12564
spec 22 12417 9020
spec 12565 51 12566
subst 12454 12459 12456 12562 12567
subst 12454 12456 12446 12457 12568
refl 12450
law 12570
subst 12453 12449 12446 12569 12571
+ 12436 1
+ 5 12563
= 12573 12574
spec 22 12418 9020
spec 12575 51 12576
subst 12445 12450 12447 12572 12577
subst 12445 12447 12420 12448 12578
refl 12441
law 12580
subst 12444 12440 12420 12579 12581
+ 12437 1
+ 51 12573
= 12583 12584
spec 11065 12419 11066
spec 12585 51 12586
subst 12439 12441 12421 12582 12587
s 12420
= 1 12438
+ 12420 0
s 12591
+ 12437 0
s 12593
= 12594 193
add0 12420
law 12596
refl 12592
law 12598
subst 12595 12591 12420 12597 12599
addS 12420 0
law 12601
subst 12439 12592 12589 12600 12602
refl 12430
law 12604
subst 12590 12430 12589 12603 12605
= 12427 193
= 12426 1
+ 1 12405
+ 1 12609
+ 51 12610
* 289 12611
+ 5 397
+ 5 12613
+ 51 12614
* 9235 12615
= 12616 1
+ 1 12415
+ 12611 12618
+ 5 12432
+ 12615 12620
= 12621 1
+ 12610 12618
+ 51 12623
+ 12614 12620
+ 51 12625
= 12626 289
= 12625 1
+ 12609 12618
+ 1 12629
+ 12613 12620
+ 5 12631
= 12632 8
= 12631 1
+ 12405 12618
+ 1 12635
+ 397 12620
+ 5 12637
= 12638 8
+ 397 8
+ 5 12476
= 12640 12641
spec 12483 1 12484
spec 12642 12415 12643
refl 12636
law 12645
subst 12639 12635 12417 12644 12646
+ 12613 1
= 12648 12641
spec 22 12405 9020
spec 12649 12618 12650
subst 12634 12636 12418 12647 12651
refl 12630
law 12653
subst 12633 12629 12418 12652 12654
+ 12614 1
+ 5 12648
= 12656 12657
spec 22 12609 9020
spec 12658 12618 12659
subst 12628 12630 12419 12655 12660
refl 12624
law 12662
subst 12627 12623 12419 12661 12663
+ 12615 1
+ 51 12656
= 12665 12666
spec 11065 12610 11066
spec 12667 12618 12668
subst 12622 12624 12420 12664 12669
* 51 12611
* 1 12611
+ 12671 12672
* 51 12615
* 5 12615
+ 12674 12675
= 12676 1
+ 12611 12672
+ 12615 12675
= 12679 12665
= 12675 1
* 1 12610
+ 52 12682
* 5 12614
+ 9071 12684
= 12685 1
+ 1 12682
+ 5 12684
= 12688 8
= 12684 1
* 1 12609
+ 12405 12691
* 5 12613
+ 397 12693
= 12694 12476
* 5 8
+ 397 59
= 12696 12697
spec 73 1 9124
spec 12698 12405 12699
refl 12692
law 12701
subst 12695 12691 12414 12700 12702
spec 12698 12609 12699
subst 12690 12692 12415 12703 12704
refl 12687
law 12706
subst 12689 12682 12415 12705 12707
+ 1 12684
= 12685 12709
refl 12683
law 12711
subst 12710 52 1 9132 12712
subst 12686 12687 12618 12708 12713
spec 9139 12610 9140
subst 12681 12683 12618 12714 12715
refl 12678
law 12717
subst 12680 12672 12618 12716 12718
+ 1 12675
= 12676 12720
= 12674 1
* 51 12610
+ 11190 12723
* 51 12614
+ 11190 12725
= 12726 1
+ 51 12723
+ 51 12725
= 12729 289
= 12725 1
* 51 12609
+ 55 12732
* 51 12613
+ 218 12734
= 12735 1
+ 1 12732
+ 5 12734
= 12738 8
= 12734 1
* 51 12405
+ 55 12741
* 51 397
+ 218 12743
= 12744 1
+ 1 12741
+ 5 12743
= 12747 8
spec 56 12405 1467
refl 12746
law 12750
subst 12748 12741 12405 12749 12751
+ 1 12743
= 12744 12753
refl 12742
law 12755
subst 12754 55 1 9621 12756
subst 12745 12746 12609 12752 12757
spec 10493 1 10494
spec 10492 12405 12759
subst 12740 12742 12609 12758 12760
refl 12737
law 12762
subst 12739 12732 12609 12761 12763
+ 1 12734
= 12735 12765
refl 12733
law 12767
subst 12766 55 1 9621 12768
subst 12736 12737 12610 12764 12769
spec 10492 12609 12759
subst 12731 12733 12610 12770 12771
refl 12728
law 12773
subst 12730 12723 12610 12772 12774
+ 1 12725
= 12726 12776
refl 12724
law 12778
subst 12777 11190 51 11205 12779
subst 12727 12728 12611 12775 12780
spec 11212 12610 11213
subst 12722 12724 12611 12781 12782
refl 12673
law 12784
subst 12721 12671 12611 12783 12785
subst 12677 12678 12619 12719 12786
spec 9239 1 9240
spec 9238 12611 12788
subst 12617 12673 12619 12787 12789
subst 12617 12619 12420 12670 12790
* 289 12422
* 9235 12425
= 12793 9236
= 12425 1
* 289 289
* 9235 9235
= 12797 1
+ 289 12609
spec 11064 12609 11650
* 1 289
+ 11210 12801
* 51 9235
* 5 9235
+ 12803 12804
= 12805 1
+ 289 12801
+ 9235 12804
= 12808 11063
= 12804 1
+ 52 12405
+ 9071 397
+ 1 397
= 12812 12813
refl 12811
law 12815
subst 12814 52 1 9132 12816
spec 9139 1 9140
subst 12810 12811 12609 12817 12818
refl 12807
law 12820
subst 12809 12801 12609 12819 12821
+ 1 12804
= 12805 12823
= 12803 1
+ 11190 218
= 12826 1
+ 51 55
+ 51 218
= 12829 289
refl 12828
law 12831
subst 12830 55 1 9621 12832
+ 1 218
= 12826 12834
refl 11211
law 12836
subst 12835 11190 51 11205 12837
subst 12827 12828 289 12833 12838
spec 11212 1 11213
subst 12825 11211 289 12839 12840
refl 12802
law 12842
subst 12824 11210 289 12841 12843
subst 12806 12807 12799 12822 12844
spec 9238 289 12788
subst 12798 12802 12799 12845 12846
subst 12798 12799 12611 12800 12847
* 289 193
* 9235 6
= 12850 9236
refl 12849
law 12852
subst 12851 193 289 11673 12853
* 1 6
= 12425 12855
refl 12422
law 12857
subst 12856 193 289 11673 12858
subst 12795 12849 12796 12854 12859
subst 12795 12796 12611 12848 12860
refl 12792
law 12862
subst 12794 12422 12611 12861 12863
* 1 12425
= 12426 12865
refl 12423
law 12867
subst 12866 193 289 11673 12868
subst 12608 12792 12612 12864 12869
subst 12608 12612 12420 12791 12870
refl 12424
law 12872
subst 12607 12423 12420 12871 12873
subst 12429 12589 12430 12606 12874
subst 12429 12430 12421 12588 12875
subst 12428 12424 12421 12876 12873
+ 51 289
+ 51 12609
* 12878 12879
+ 51 9235
+ 51 12613
* 12881 12882
= 12883 1
+ 1 12618
+ 51 12885
+ 12879 12886
+ 5 12620
+ 51 12888
+ 12882 12889
= 12890 1
+ 12609 12886
+ 51 12892
+ 12613 12889
+ 51 12894
= 12895 289
= 12894 1
+ 12405 12886
+ 1 12898
+ 397 12889
+ 5 12900
= 12901 8
= 12900 1
+ 12405 12885
+ 51 12904
+ 397 12888
+ 51 12906
= 12907 289
= 12906 1
spec 12642 12618 12643
subst 12909 12636 12418 12647 12910
refl 12905
law 12912
subst 12908 12904 12418 12911 12913
spec 12478 12885 12485
subst 12903 12905 12446 12914 12915
refl 12899
law 12917
subst 12902 12898 12446 12916 12918
spec 12649 12886 12650
subst 12897 12899 12447 12919 12920
subst 12897 12447 12420 12448 12921
refl 12893
law 12923
subst 12896 12892 12420 12922 12924
+ 12882 1
+ 51 12648
= 12926 12927
spec 11065 12609 11066
spec 12928 12886 12929
subst 12891 12893 12421 12925 12930
* 51 12879
* 289 12879
+ 12932 12933
* 51 12882
* 9235 12882
+ 12935 12936
= 12937 1
+ 12879 12933
+ 12882 12936
= 12940 12926
= 12936 1
+ 1 12414
+ 12879 12943
+ 5 12431
+ 12882 12945
= 12946 1
+ 12609 12943
+ 51 12948
+ 12613 12945
+ 51 12950
= 12951 289
= 12950 1
+ 12405 12943
+ 1 12954
+ 397 12945
+ 5 12956
= 12957 8
spec 12642 12414 12643
refl 12955
law 12960
subst 12958 12954 12618 12959 12961
spec 12649 12943 12650
subst 12953 12955 12885 12962 12963
refl 12949
law 12965
subst 12952 12948 12885 12964 12966
spec 12928 12943 12929
subst 12947 12949 12886 12967 12968
* 1 12879
+ 12932 12970
* 5 12882
+ 12935 12972
= 12973 1
+ 12879 12970
+ 12882 12972
= 12976 12926
= 12972 1
+ 52 12691
+ 9071 12693
= 12980 1
+ 1 12691
+ 5 12693
= 12983 8
refl 12982
law 12985
subst 12984 12691 12414 12700 12986
+ 1 12693
= 12980 12988
refl 12979
law 12990
subst 12989 52 1 9132 12991
subst 12981 12982 12943 12987 12992
spec 9139 12609 9140
subst 12978 12979 12943 12993 12994
refl 12975
law 12996
subst 12977 12970 12943 12995 12997
+ 1 12972
= 12973 12999
= 12935 1
+ 11190 12732
+ 11190 12734
= 13003 1
+ 51 12732
+ 51 12734
= 13006 289
refl 13005
law 13008
subst 13007 12732 12609 12761 13009
= 13003 12765
refl 13002
law 13012
subst 13011 11190 51 11205 13013
subst 13004 13005 12879 13010 13014
spec 11212 12609 11213
subst 13001 13002 12879 13015 13016
refl 12971
law 13018
subst 13000 12932 12879 13017 13019
subst 12974 12975 12944 12998 13020
spec 9238 12879 12788
subst 12942 12971 12944 13021 13022
subst 12942 12944 12886 12969 13023
refl 12939
law 13025
subst 12941 12933 12886 13024 13026
+ 1 12936
= 12937 13028
refl 12934
law 13030
subst 13029 12932 12879 13017 13031
subst 12938 12939 12887 13027 13032
* 12881 1
+ 55 9236
= 13034 13035
spec 9239 289 9240
spec 13036 12879 13037
subst 12884 12934 12887 13033 13038
subst 12884 12887 12421 12931 13039
* 193 1
s 13041
* 12878 13042
* 12881 12411
= 13044 13034
= 12411 1
+ 12609 51
+ 12613 51
= 13048 1
+ 51 12405
+ 1 13050
spec 10525 12405 10527
+ 12405 51
+ 1 13053
+ 397 51
+ 5 13055
= 13056 8
= 12476 12813
spec 15 12405 1467
spec 13058 51 13059
refl 13054
law 13061
subst 13057 13053 13050 13060 13062
spec 12649 51 12650
subst 13049 13054 13051 13063 13064
subst 13049 13051 12879 13052 13065
s 12609
= 1 13048
+ 12609 0
s 13069
+ 12613 0
s 13071
= 13072 193
add0 12609
law 13074
refl 13070
law 13076
subst 13073 13069 12609 13075 13077
addS 12609 0
law 13079
subst 13049 13070 13067 13078 13080
refl 13047
law 13082
subst 13068 13047 13067 13081 13083
= 12411 193
= 12410 1
* 289 1
* 9235 5
= 13088 1
+ 55 12405
+ 218 397
= 13091 12813
refl 13090
law 13093
subst 13092 55 1 9621 13094
spec 9238 1 12788
subst 13089 13090 12609 13095 13096
= 12410 64
refl 13041
law 13099
subst 13098 193 289 11673 13100
subst 13086 13087 12609 13097 13101
refl 13042
law 13103
subst 13085 13041 12609 13102 13104
subst 13046 13067 13047 13084 13105
subst 13046 13047 12879 13066 13106
refl 13043
law 13108
subst 13045 13042 12879 13107 13109
* 1 12411
= 12412 13111
s 193
= 5966 1
+ 289 51
+ 9235 51
= 13116 1
+ 51 11654
+ 51 11625
= 13119 289
refl 13118
law 13121
subst 13120 11654 289 11656 13122
spec 11064 51 11650
subst 13117 13118 12878 13123 13124
s 289
= 1 13116
+ 289 0
s 13128
+ 9235 0
s 13130
= 13131 193
add0 289
law 13133
refl 13129
law 13135
subst 13132 13128 289 13134 13136
addS 289 0
law 13138
subst 13117 13129 13126 13137 13139
refl 13115
law 13141
subst 13127 13115 13126 13140 13142
= 5966 193
refl 13113
law 13145
subst 13144 193 289 11673 13146
subst 13114 13126 13115 13143 13147
subst 13114 13115 12878 13125 13148
* 13113 13042
refl 13150
law 13151
subst 13112 13113 12878 13149 13152
subst 12413 13043 12880 13110 13153
subst 12413 12880 12421 13040 13154
subst 12413 12421 12424 12877 13155
subst 12408 193 5 12409 13156
mp 12401 12402 13157
intro 13158
mp 12398 1467 13159
intro 13160
gen 13161
mp 196 12391 13162
intro 13163
dne 13164
intro 13165
gen 13166
mp 405 12389 13167
intro 13168
spec 198 1 1467
mp 302 2900 1467
mp 1936 13171 2910
intro 13172
mp 192 13170 13173
intro 13174
gen 13175
mp 396 13169 13176
intro 13177
imp 383 89
all 13179
= 7654 17
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
imp 673 13185
imp 13186 89
imp 13187 89
all 13188
imp 13189 89
* 193 5
spec 373 13191 1467
spec 13190 17 13192
imp 681 89
all 13194
imp 13195 89
spec 13194 1 1467
imp 7661 681
* 438 1
+ 13199 5
= 13200 569
imp 13201 89
all 13202
imp 13203 89
imp 13204 89
imp 5434 13205
imp 13206 89
imp 13207 5443
all 13208
= 376 576
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
imp 242 13214
imp 13215 89
= 576 244
imp 13217 89
all 13218
imp 13219 89
imp 13220 89
imp 242 13221
imp 13222 89
imp 13216 13223
all 13224
all 13225
spec 387 112 1467
spec 13226 17 13227
spec 13209 5 13228
spec 13198 1 13229
mp 383 13230 1467
mp 251 13197 13231
intro 13232
mp 13196 1467 13233
intro 13234
gen 13235
mp 13180 13193 13236
intro 13237
dne 13238
gen 13239
gen 13240
gen 13241
mp 394 13178 13242
intro 13243
mp 382 1467 7800
intro 13245
dne 13246
mp 242 1467 13247
mp 380 1467 1467
intro 13249
intro 13250
mp 382 1467 13251
intro 13252
dne 13253
spec 521 1 1467
= 252 1
= 1 7813
subst 13257 376 127 1467 7824
subst 13256 376 244 7825 13258
mp 245 13255 13259
intro 13260
mp 523 1467 13261
intro 13262
gen 13263
mp 379 13254 13264
intro 13265
dne 13266
mp 248 13248 13267
intro 13268
intro 13269
gen 13270
gen 13271
gen 13272
gen 13273
mp 388 13244 13274
intro 13275
= 362 168
imp 13277 89
all 13278
imp 13279 89
imp 13280 89
imp 360 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
imp 372 13286
all 13287
= 7 168
imp 13289 89
all 13290
imp 13291 89
+ 12392 5
= 13293 0
imp 13294 89
all 13295
imp 13296 89
imp 13297 89
imp 13292 13298
imp 13299 89
imp 13300 89
all 13301
imp 13302 89
ind 372
+ 58 0
= 13305 0
imp 13306 89
all 13307
imp 13308 89
imp 13309 89
imp 293 13310
imp 13311 89
spec 13301 0 1467
mp 293 1467 11595
* 193 0
+ 13315 0
= 13316 0
spec 13307 0 1467
* 6 0
+ 13319 0
= 13320 1
mul0 193
law 13322
add0 13315
law 13324
subst 13321 13315 0 13323 13325
mp 13317 13318 13326
intro 13327
mp 13309 13314 13328
intro 13329
mp 13312 13313 13330
intro 13331
mp 13303 13304 13332
+ 628 5
= 13334 356
imp 13335 89
all 13336
imp 13337 89
imp 13338 89
imp 10688 13339
imp 13340 89
imp 13341 89
all 13342
imp 13343 89
mp 366 1467 1467
intro 13345
intro 13346
mp 368 1467 13347
intro 13348
dne 13349
+ 7862 5
= 13351 618
imp 13352 89
all 13353
imp 13354 89
imp 13355 89
imp 10775 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
= 6 356
imp 13362 89
= 5658 618
imp 13364 89
all 13365
imp 13366 89
+ 628 168
= 13368 356
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
imp 13367 13373
imp 13374 89
spec 13359 6 1467
imp 11624 89
= 5663 5
imp 13378 89
all 13379
imp 13380 89
imp 13377 13381
imp 1507 13382
spec 210 6 1467
spec 13383 356 13384
mp 6995 13385 1467
mp 13363 13386 1467
mp 13367 1467 13387
+ 361 6
= 13389 168
spec 13370 1 1467
+ 625 168
= 13392 1
s 362
s 7846
= 13395 193
refl 13394
law 13397
subst 13396 362 17 1467 13398
addS 361 5
law 13400
subst 13393 13394 168 13399 13401
mp 13390 13391 13402
intro 13403
mp 13372 13388 13404
intro 13405
mp 13375 13376 13406
intro 13407
mp 13361 1467 13408
intro 13409
+ 628 0
= 13411 356
imp 13412 89
all 13413
imp 13414 89
imp 13415 89
imp 8596 13416
imp 13417 89
spec 13359 0 1467
spec 293 112 1467
mp 8596 1467 13420
* 356 193
+ 13422 0
= 13423 168
spec 13413 193 1467
+ 8285 0
= 13426 1
+ 361 356
= 8130 1
+ 64 1
+ 64 168
= 13430 13431
= 1 618
= 1 168
refl 6
law 13435
subst 13434 6 356 1467 13436
refl 356
law 13438
subst 13433 356 6 13437 13439
+ 58 6
refl 13441
law 13442
subst 13432 6 356 13440 13443
subst 13429 13389 168 13402 13444
mulS 356 1
law 13446
add0 13422
law 13448
subst 13427 13422 13428 13447 13449
subst 13427 13428 168 13445 13450
mp 13424 13425 13451
intro 13452
mp 13415 13421 13453
intro 13454
mp 13418 13419 13455
intro 13456
mp 13361 1467 13457
intro 13458
mp 13363 13410 13459
intro 13460
dne 13461
mp 13361 1467 13462
intro 13463
gen 13464
mp 365 13350 13465
intro 13466
dne 13467
intro 13468
mp 368 1467 8020
intro 13470
dne 13471
mp 360 13469 13472
mp 13344 1467 13473
intro 13474
gen 13475
mp 371 1467 13476
intro 13477
dne 13478
intro 13479
gen 13480
mp 13288 13333 13481
gen 13482
mp 374 13276 13483
intro 13484
= 8 356
imp 13486 89
all 13487
imp 13488 89
imp 13489 341
imp 302 13490
all 13491
imp 13492 345
imp 13493 89
imp 13494 89
imp 302 13495
imp 13496 89
imp 13497 89
all 13498
imp 13499 89
imp 353 13500
all 13501
imp 1365 341
imp 302 13503
all 13504
imp 13505 200
imp 13506 89
imp 13507 89
imp 302 13508
imp 13509 89
imp 13510 89
all 13511
imp 13512 89
ind 353
= 59 168
imp 13515 89
all 13516
imp 13517 89
imp 1365 13518
imp 302 13519
all 13520
imp 102 89
imp 13521 13522
imp 13523 89
imp 13524 89
imp 293 13525
imp 13526 89
spec 13511 193 1467
spec 181 0 1467
spec 2688 1 2689
spec 2687 0 13530
mp 302 13531 1467
mp 1365 13532 1467
mp 1409 13529 13533
intro 13534
dne 13535
intro 13536
intro 13537
gen 13538
mp 13521 1467 13539
mp 102 13540 7636
intro 13541
mp 13524 13314 13542
intro 13543
mp 13527 13528 13544
intro 13545
mp 13513 13514 13546
= 8 618
imp 13548 89
all 13549
imp 13550 89
imp 13551 341
imp 302 13552
all 13553
imp 692 89
imp 13554 13555
imp 13556 89
imp 13557 89
imp 302 13558
imp 13559 89
imp 13560 89
all 13561
imp 13562 89
* 5 168
= 289 13564
imp 13565 89
all 13566
imp 13567 89
* 17 356
= 59 13569
imp 13570 89
all 13571
imp 13572 89
imp 13489 13573
imp 302 13574
all 13575
= 113 13564
imp 13577 89
all 13578
imp 13579 89
imp 13580 89
imp 13576 13581
imp 13582 89
imp 13583 89
imp 13568 13584
imp 13585 89
spec 13561 12855 1467
= 289 168
imp 13588 89
all 13589
imp 13590 89
spec 308 6 3038
mp 302 13592 1467
spec 293 5 1467
mp 13591 13593 13594
mp 13568 1467 13595
imp 13434 89
= 70 112
imp 13598 89
all 13599
imp 13600 89
= 70 148
imp 13602 89
all 13603
imp 13604 89
imp 13601 13605
spec 322 1 1467
spec 321 5 13607
spec 13606 168 13608
imp 421 473
imp 302 13610
spec 13611 1 1467
mp 302 13612 1467
spec 324 17 10898
spec 209 168 8382
mp 13489 13615 1467
mp 13597 13616 1467
mp 360 13614 13617
mp 337 13613 13618
mp 341 13609 13619
mp 13573 1467 13620
intro 13621
= 64 13564
spec 13571 5 1467
= 5300 13569
subst 1971 1 168 1467 2043
* 1 356
= 361 13627
spec 66 168 1467
spec 13628 5 13629
subst 13625 168 1 13626 13630
mp 13623 13624 13631
intro 13632
mp 13573 1467 13633
intro 13634
mp 13597 13622 13635
intro 13636
dne 13637
intro 13638
intro 13639
gen 13640
mp 13576 1467 13641
= 8 13564
imp 13643 89
all 13644
imp 13645 89
spec 5209 1 5210
spec 2495 12855 13647
mp 121 13648 1467
spec 332 1 1467
spec 331 6 13650
mp 13591 13651 13594
mp 13646 13649 13652
mp 13580 13642 13653
intro 13654
mp 13583 13596 13655
intro 13656
mp 13586 13587 13657
intro 13658
intro 13659
mp 121 1467 1467
intro 13661
intro 13662
mp 346 1467 13663
intro 13664
dne 13665
mp 121 13660 13666
intro 13667
mp 344 1467 1467
intro 13669
intro 13670
mp 346 1467 13671
intro 13672
dne 13673
mp 344 13668 13674
intro 13675
mp 347 1467 1467
intro 13677
intro 13678
mp 349 1467 13679
intro 13680
dne 13681
mp 347 13676 13682
intro 13683
mp 349 1467 6956
intro 13685
dne 13686
mp 302 13684 13687
intro 13688
mp 350 13689 1467
mp 13563 1467 13690
intro 13691
gen 13692
mp 352 1467 13693
intro 13694
dne 13695
intro 13696
gen 13697
mp 13502 13547 13698
gen 13699
mp 355 13485 13700
intro 13701
+ 9074 1
= 13703 69
imp 13704 89
all 13705
imp 13706 89
= 25 9074
imp 13708 89
all 13709
imp 13710 89
= 113 9894
imp 13712 89
all 13713
imp 13714 89
+ 9894 1
= 13716 5
imp 13717 89
all 13718
imp 13719 89
imp 13720 121
imp 13715 13721
spec 2496 9071 2497
spec 13722 59 13723
= 5 9071
spec 8389 9071 8390
= 1 9074
refl 9071
law 13728
subst 13727 9071 5 3646 13729
mp 13725 13726 13730
mp 13711 13724 13731
= 13716 148
imp 13733 89
all 13734
imp 13735 89
imp 302 13736
imp 10710 13737
= 147 3149
imp 13739 89
all 13740
imp 13741 89
imp 108 13742
imp 8588 13743
all 13744
= 1273 112
imp 13746 89
all 13747
imp 13748 89
* 252 17
+ 13750 1
= 13751 148
imp 13752 89
all 13753
imp 13754 89
imp 108 13755
imp 13749 13756
all 13757
all 13758
spec 157 5 1467
spec 13759 5 13760
spec 13745 51 13761
spec 13738 1 13762
mp 6987 13763 6989
mp 302 13764 1467
mp 13707 13732 13765
intro 13766
gen 13767
gen 13768
mp 333 13702 13769
intro 13770
+ 3932 1
= 13772 11625
imp 13773 89
all 13774
imp 13775 89
= 3987 18
imp 13777 89
all 13778
imp 13779 89
imp 13780 2493
all 13781
spec 166 5 1467
spec 13782 1 13783
spec 164 51 13784
= 169 11625
imp 13786 89
all 13787
imp 13788 89
= 13772 168
imp 13790 89
all 13791
imp 13792 89
+ 3937 1
= 13794 356
imp 13795 89
all 13796
imp 13797 89
= 13794 5
imp 13799 89
all 13800
imp 13801 89
imp 1507 13802
imp 13798 13803
+ 3974 1
= 13805 17
imp 13806 89
all 13807
imp 13808 89
= 13805 5
imp 13810 89
all 13811
imp 13812 89
imp 108 13813
imp 13809 13814
all 13815
spec 125 11625 1467
spec 13816 6 13817
spec 13804 11654 13818
= 11625 6
imp 11628 13802
spec 110 11625 1467
spec 13821 6 13822
subst 13434 6 9235 11643 13436
subst 11628 9235 6 13824 11626
mp 13820 13823 13825
mp 13793 13819 13826
= 7 11625
imp 13828 89
all 13829
imp 13830 89
= 722 168
imp 13832 89
all 13833
imp 13834 89
imp 186 1507
imp 13835 13836
spec 4790 193 4791
spec 13837 11654 13838
mp 173 13839 1467
= 193 11654
imp 11653 186
spec 110 193 1467
spec 13842 11654 13843
subst 11657 11654 289 11656 11671
subst 11653 289 11654 13845 11673
mp 13841 13844 13846
mp 13831 13840 13847
mp 13789 13827 13848
mp 13776 13785 13849
intro 13850
gen 13851
gen 13852
mp 326 13771 13853
intro 13854
= 3074 406
imp 13856 89
all 13857
imp 13858 89
* 112 64
= 13860 69
spec 13857 64 1467
* 127 9713
= 13863 1
* 311 5
* 3149 17
= 13866 5300
refl 13865
law 13868
subst 13867 311 17 1467 13869
= 1 13866
spec 3848 5 3855
subst 13871 13865 13860 13872 13869
subst 13864 13865 69 13870 13873
mp 13861 13862 13874
intro 13875
mp 13859 1467 13876
intro 13877
gen 13878
mp 314 1467 13879
intro 13880
dne 13881
intro 13882
gen 13883
gen 13884
gen 13885
mp 323 13855 13886
intro 13887
+ 11190 1
= 13889 69
imp 13890 89
all 13891
imp 13892 89
= 289 11190
imp 13894 89
all 13895
imp 13896 89
= 13889 5
imp 13898 89
all 13899
imp 13900 89
imp 13901 302
imp 13897 13902
spec 2688 11190 2689
spec 13903 59 13904
= 51 11190
= 51 1
imp 13907 302
spec 110 51 1467
spec 13908 11190 13909
= 1 11190
refl 11190
law 13912
subst 13911 11190 51 11205 13913
mp 13906 13910 13914
mp 13897 13905 13915
= 13889 148
imp 13917 89
all 13918
imp 13919 89
imp 302 13920
imp 550 13921
= 8607 3149
imp 13923 89
all 13924
imp 13925 89
imp 108 13926
imp 417 13927
all 13928
spec 8622 5 8623
spec 13929 51 13930
spec 13922 1 13931
mp 298 13932 1467
mp 302 13933 1467
mp 13893 13916 13934
intro 13935
intro 13936
gen 13937
gen 13938
mp 310 13888 13939
intro 13940
imp 97 293
spec 175 0 1467
spec 13942 1 13943
mp 97 13944 2471
gen 13945
mp 294 13941 13946
intro 13947
= 51 225
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
imp 223 13953
imp 13954 89
= 51 244
imp 13956 89
all 13957
imp 13958 89
imp 13959 89
imp 242 13960
imp 13961 89
s 935
+ 13963 1
= 13964 258
imp 13965 89
all 13966
imp 13967 89
+ 263 935
= 51 13969
imp 13970 89
all 13971
imp 13972 89
imp 13973 89
imp 13968 13974
imp 13975 89
imp 13962 13976
imp 236 13977
all 13978
all 13979
imp 13955 89
imp 13980 13981
imp 13982 89
imp 13983 89
imp 13955 13984
imp 13985 89
imp 13986 89
all 13987
imp 13988 89
spec 285 51 1467
s 11190
= 217 13991
imp 13992 89
all 13993
imp 13994 89
* 1 13991
+ 13996 51
= 51 13997
imp 13998 89
all 13999
imp 14000 89
imp 14001 89
imp 13995 14002
imp 14003 89
* 168 51
s 14005
= 7 14006
imp 14007 89
all 14008
imp 14009 89
* 1 14006
+ 14011 5
= 51 14012
imp 14013 89
all 14014
imp 14015 89
imp 14016 89
imp 14010 14017
imp 14018 89
s 1410
+ 14020 1
* 256 51
s 14022
= 14021 14023
imp 14024 89
all 14025
imp 14026 89
* 1 14023
+ 14028 1410
= 51 14029
imp 14030 89
all 14031
imp 14032 89
imp 14033 89
imp 14027 14034
imp 14035 89
imp 14019 14036
imp 236 14037
all 14038
all 14039
imp 14004 89
imp 14040 14041
imp 14042 89
imp 14043 89
imp 14004 14044
imp 14045 89
spec 13987 51 1467
+ 216 0
= 14048 13991
spec 13993 0 1467
= 14048 1
+ 51 51
= 1 13991
= 13991 1
= 1 14052
= 14052 1
+ 51 0
s 14057
= 14058 193
add0 51
law 14060
refl 14058
law 14062
subst 14059 14057 51 14061 14063
addS 51 0
law 14065
subst 14056 14058 216 14064 14066
refl 14052
law 14068
subst 14055 14052 216 14067 14069
= 13991 193
refl 13991
law 14072
subst 14071 11190 51 11205 14073
subst 14054 216 14052 14070 14074
subst 14053 13991 14052 14075 14073
+ 14052 0
add0 14052
law 14078
= 14048 11659
refl 14048
law 14081
subst 14080 216 14052 14070 14082
subst 14051 14077 14052 14079 14083
subst 14051 14052 13991 14076 14084
mp 14049 14050 14085
intro 14086
mp 13995 1467 14087
* 0 13991
+ 14089 51
= 51 14090
spec 13999 0 1467
= 1 14090
= 14090 1
+ 0 51
spec 3 51 1467
= 14090 11654
= 14089 1
* 0 14052
spec 49 14052 1467
= 14089 48
refl 14089
law 14102
subst 14101 13991 14052 14075 14103
subst 14098 14099 0 14100 14104
refl 14090
law 14106
subst 14097 14089 0 14105 14107
subst 14094 14095 51 14096 14108
subst 14093 14090 51 14109 14107
mp 14091 14092 14110
intro 14111
mp 14001 14088 14112
intro 14113
mp 14004 1467 14114
mp 14040 1467 7051
mp 14004 14116 14114
intro 14117
mp 14043 14115 14118
intro 14119
mp 14046 14047 14120
intro 14121
mp 13989 13990 14122
intro 14123
gen 14124
mp 288 13948 14125
intro 14126
spec 4790 1 4791
spec 10665 5 14128
spec 5947 1 5948
mp 108 14130 1467
mp 187 14131 1467
mp 186 14129 14132
mp 204 14133 1467
mp 7032 7033 14134
intro 14135
dne 14136
intro 14137
intro 14138
gen 14139
gen 14140
mp 215 14127 14141
intro 14142
mp 192 13170 1467
= 619 112
imp 14145 89
all 14146
imp 14147 89
spec 14146 1 1467
+ 618 5
= 14150 1
= 1 133
refl 135
law 14153
subst 14152 135 17 1467 14154
subst 4481 17 135 14155 4489
= 14150 128
+ 51 3933
+ 112 193
+ 127 6
= 1 14160
= 14160 1
+ 127 9235
= 14163 1
+ 51 3986
= 14165 289
spec 9465 1 9466
refl 3965
law 14168
subst 14166 113 3933 14167 14169
+ 127 289
+ 51 128
= 14171 14172
spec 9477 51 9478
spec 14173 1 14174
subst 14164 3965 14158 14170 14175
= 14160 128
refl 14159
law 14178
subst 14177 193 289 11673 14179
subst 14162 3964 14158 14176 14180
subst 14161 14159 14158 14181 14179
+ 3906 1
+ 3962 5
= 14184 1
+ 3962 1
= 14186 14172
spec 11065 112 11066
spec 14187 1 14188
subst 14185 3965 14158 14170 14189
= 14150 13
refl 722
law 14192
subst 14191 356 3906 10068 14193
subst 14151 14183 14158 14190 14194
subst 14151 14158 14159 14182 14195
subst 14157 193 5 12409 14196
subst 14151 135 17 14156 14197
mp 1382 14149 14198
intro 14199
mp 14148 1467 14200
intro 14201
gen 14202
mp 196 14144 14203
intro 14204
dne 14205
mp 1385 1467 14206
intro 14207
= 112 113
subst 14209 0 1 2910 3685
subst 5073 25 5 1467 14210
mp 37 1467 14211
intro 14212
dne 14213
mp 1385 1467 14214
intro 14215
mp 192 14208 14216
intro 14217
dne 14218
mp 1385 1467 14219
intro 14220
gen 14221
mp 107 1467 14222
intro 14223
dne 14224
intro 14225
intro 14226
gen 14227
gen 14228
mp 211 14143 14229
intro 14230
imp 186 89
= 8 168
imp 14233 89
all 14234
imp 14235 89
imp 14232 14236
all 14237
imp 206 14238
all 14239
imp 97 89
imp 14241 1365
all 14242
ind 206
mp 97 1467 2471
intro 14245
dne 14246
intro 14247
gen 14248
mp 14243 14244 14249
= 25 356
imp 14251 89
all 14252
imp 14253 89
spec 175 1 1467
spec 174 17 14255
imp 13555 421
spec 14257 1 1467
= 619 6
imp 14259 89
all 14260
imp 14261 89
imp 692 14262
spec 175 17 1467
spec 14263 1 14264
mp 121 14265 1467
subst 1381 193 5 12409 14266
mp 1385 1467 14267
intro 14268
mp 345 14258 14269
mp 337 14256 14270
subst 13551 193 5 12409 14271
mp 14254 1467 14272
intro 14273
gen 14274
mp 196 14144 14275
intro 14276
dne 14277
mp 14236 1467 14278
intro 14279
spec 97 6 1467
subst 13489 0 1 2910 14281
mp 14236 1467 14282
intro 14283
mp 192 14280 14284
intro 14285
dne 14286
intro 14287
gen 14288
intro 14289
gen 14290
mp 14240 14250 14291
mp 207 14231 14292
intro 14293
= 193 0
imp 14295 89
= 6 193
imp 14297 89
all 14298
imp 14299 89
imp 14296 14300
imp 198 14301
all 14302
imp 1400 89
= 0 193
imp 14305 89
all 14306
imp 14307 89
imp 14304 14308
ind 198
mp 1400 1467 1945
intro 14311
dne 14312
intro 14313
mp 14309 14310 14314
= 193 193
spec 14298 1 1467
refl 193
law 14318
mp 14316 14317 14319
intro 14320
intro 14321
intro 14322
gen 14323
mp 14303 14315 14324
mp 199 14294 14325
intro 14326
mp 186 14129 1467
spec 110 1 1467
spec 109 5 14329
subst 3028 5 1 1467 3036
mp 1971 14330 14331
mp 204 14328 14332
mp 7032 7033 14333
intro 14334
intro 14335
gen 14336
gen 14337
mp 190 14327 14338
intro 14339
nz 1
law 14341
+ 5 193
= 14343 11629
+ 1 6
= 14345 11659
= 6 0
imp 14346 14347
+ 1 168
= 14349 13
= 168 5
imp 14350 14351
all 14352
spec 46 193 1467
spec 14353 0 14354
spec 14348 5 14355
+ 17 6
= 14357 1
= 1 3678
refl 11629
law 14360
subst 14359 11629 5 11633 14361
subst 11609 5 11629 14362 1467
+ 17 9235
= 14364 1
+ 17 289
= 14366 11618
spec 9319 51 9320
spec 14367 1 14368
subst 14365 10524 11606 11616 14369
= 14357 25
refl 14343
law 14372
subst 14371 193 289 11673 14373
subst 14358 10523 11606 14370 14374
subst 14358 11606 7 11648 14375
subst 14358 7 11629 14363 14376
mp 14344 14356 14377
mp 14295 14342 14378
mp 89 1467 14379
intro 14380
gen 14381
mp 179 1467 14382
intro 14383
dne 14384
intro 14385
gen 14386
mp 182 14340 14387
intro 14388
spec 13833 1 1467
+ 356 5
= 14391 193
= 1 135
refl 25
law 14394
subst 14393 25 5 1467 14395
subst 3028 5 25 14396 3036
= 14391 1
+ 51 42
s 25
s 135
= 1 14401
= 14401 1
+ 42 51
+ 5 112
+ 14405 51
= 14406 1
+ 1 3904
spec 10525 17 10527
+ 1 3932
+ 5 3937
= 14411 8
refl 14410
law 14413
subst 14412 3932 3904 3936 14414
+ 14405 1
= 14416 9317
spec 22 17 9020
spec 14417 51 14418
subst 14407 14410 14408 14415 14419
subst 14407 14408 14399 14409 14420
s 42
= 1 14406
+ 42 0
s 14424
+ 14405 0
s 14426
= 14427 193
add0 42
law 14429
refl 14425
law 14431
subst 14428 14424 42 14430 14432
addS 42 0
law 14434
subst 14407 14425 14422 14433 14435
refl 14404
law 14437
subst 14423 14404 14422 14436 14438
= 14401 193
spec 3934 1 3935
refl 14400
law 14442
subst 14440 25 42 14441 14443
subst 14403 14422 14404 14439 14444
subst 14403 14404 14399 14421 14445
subst 14402 14400 14399 14446 14443
+ 3906 5
= 14448 1
+ 51 135
= 14450 289
refl 11618
law 14452
subst 14451 25 42 14441 14453
= 14183 3965
spec 11065 17 11066
spec 14455 1 14456
subst 14449 11618 14399 14454 14457
= 14391 13
refl 169
law 14460
subst 14459 168 3904 3952 14461
subst 14398 11617 14399 14458 14462
subst 14398 14399 14400 14447 14463
subst 14392 25 5 14397 14464
mp 170 14390 14465
intro 14466
mp 13835 1467 14467
intro 14468
gen 14469
mp 107 1467 14470
intro 14471
dne 14472
intro 14473
gen 14474
gen 14475
mp 176 14389 14476
intro 14477
spec 130 1 1467
+ 113 5
= 14480 18
= 3987 113
= 3986 112
imp 14482 14483
= 6503 8
= 6502 5
imp 14485 14486
all 14487
spec 40 113 1467
spec 14488 17 14489
spec 14484 5 14490
+ 3986 17
= 14492 1
+ 1 14405
+ 133 5
= 1 14495
= 14495 1
+ 3899 5
= 14498 1
+ 5 3933
spec 32 112 9335
+ 17 3986
= 14502 25
refl 9317
law 14504
subst 14503 113 3933 14167 14505
+ 3899 1
+ 17 128
= 14507 14508
spec 8977 112 8978
spec 14509 1 14510
subst 14499 9317 14500 14506 14511
subst 14499 14500 14494 14501 14512
= 14495 13
spec 9465 5 9466
refl 159
law 14516
subst 14514 135 14405 14515 14517
subst 14497 14416 14494 14513 14518
subst 14496 159 14494 14519 14517
+ 3933 5
+ 5 127
+ 14522 17
= 14523 1
+ 1 135
+ 5 133
= 14526 8
refl 14525
law 14528
subst 14527 135 14405 14515 14529
+ 14522 1
= 14531 3968
spec 22 112 9020
spec 14532 5 14533
subst 14524 14525 14494 14530 14534
= 14492 42
refl 14480
law 14537
subst 14536 113 3933 14167 14538
subst 14493 14521 14494 14535 14539
subst 14493 14494 159 14520 14540
subst 14493 159 18 1467 14541
mp 14481 14491 14542
mp 114 14479 14543
intro 14544
mp 132 1467 14545
intro 14546
gen 14547
mp 162 1467 14548
intro 14549
dne 14550
intro 14551
gen 14552
gen 14553
gen 14554
mp 167 14478 14555
intro 14556
+ 1156 1
= 14558 146
imp 14559 89
all 14560
imp 14561 89
+ 3750 1
= 14563 1156
imp 14564 89
all 14565
imp 14566 89
+ 1410 3074
+ 1156 14568
= 14569 146
spec 14565 14568 1467
+ 5469 64
+ 3750 14572
= 14573 1076
= 1 8864
refl 532
law 14576
subst 14575 532 127 1467 14577
subst 7815 127 532 14578 7817
* 8864 5
+ 5469 14580
+ 3750 14581
* 8864 1
= 14582 14583
= 1 3986
refl 113
law 14586
subst 14585 113 17 1467 14587
subst 4481 17 113 14588 4489
= 14582 1
+ 1410 854
+ 3014 14591
+ 64 14592
* 532 113
* 8864 3986
= 1 14595
= 14595 1
+ 5 252
* 14598 3933
+ 17 569
* 14600 14522
= 14601 1
+ 64 1410
+ 3014 854
+ 14603 14604
+ 9713 5469
+ 971 5377
+ 14606 14607
= 14608 1
+ 1410 14604
+ 64 14610
+ 5469 14607
+ 9713 14612
= 14613 9731
+ 5469 8947
+ 971 11050
= 14615 14616
spec 12080 3014 12081
spec 14617 854 14618
refl 14611
law 14620
subst 14614 14610 14592 14619 14621
+ 14606 1
+ 9713 11050
= 14623 14624
spec 9841 1410 9842
spec 14625 14604 14626
subst 14609 14611 14593 14622 14627
* 5 3933
* 252 3933
+ 14629 14630
* 17 14522
* 569 14522
+ 14632 14633
= 14634 1
+ 14603 14630
+ 14606 14633
= 14637 14623
= 14633 1
+ 3079 1156
+ 9542 3750
= 14641 1
+ 3014 1156
+ 971 3750
= 14644 8947
spec 9549 112 9550
refl 14643
law 14647
subst 14645 1156 854 14646 14648
+ 1 3750
= 14641 14650
refl 14640
law 14652
subst 14651 3079 3014 9551 14653
subst 14642 14643 14604 14649 14654
* 569 8
+ 9542 9548
= 14656 14657
* 576 8
* 576 5
+ 14660 12224
= 14659 14661
all 14662
spec 74 252 1467
spec 14663 1 14664
spec 14658 112 14665
subst 14639 14640 14604 14655 14666
refl 14636
law 14668
subst 14638 14630 14604 14667 14669
+ 1 14633
= 14634 14671
= 14632 1
+ 59 1410
+ 69 5469
= 14675 11917
refl 14674
law 14677
subst 14676 59 64 11110 14678
spec 9088 1 9089
spec 72 112 14680
subst 14673 14674 14603 14679 14681
refl 14631
law 14683
subst 14672 14629 14603 14682 14684
subst 14635 14636 14605 14670 14685
* 14600 1
+ 70 9548
= 14687 14688
* 135 1
+ 311 59
= 14690 14691
all 14692
spec 80 5 1467
spec 14693 252 14694
spec 14689 3933 14695
subst 14602 14631 14605 14686 14696
subst 14602 14605 14593 14628 14697
* 14598 113
* 14600 3986
= 14700 14687
refl 14699
law 14702
subst 14701 113 3933 14167 14703
* 1 3986
= 14595 14705
spec 9180 5 9181
refl 14594
law 14708
subst 14706 532 14598 14707 14709
subst 14597 14699 14599 14704 14710
subst 14597 14599 14593 14698 14711
subst 14596 14594 14593 14712 14709
+ 3014 1410
+ 64 14714
+ 854 14715
+ 971 5469
+ 9713 14717
+ 5377 14718
= 14719 1
+ 854 14714
+ 64 14721
+ 5377 14717
+ 9713 14723
= 14724 9731
= 14723 1
+ 854 1410
+ 3014 14727
+ 5377 5469
+ 971 14729
= 14730 8947
+ 5377 1
+ 1 5377
= 14732 14733
spec 15 854 1467
spec 14734 1410 14735
refl 14728
law 14737
subst 14731 14727 14591 14736 14738
+ 5377 8947
+ 971 14732
= 14740 14741
+ 5404 8
+ 5404 1
+ 5 14744
= 14743 14745
all 14746
spec 34 854 1467
spec 14747 3014 14748
spec 14742 1410 14749
subst 14726 14728 14592 14739 14750
refl 14722
law 14752
subst 14725 14721 14592 14751 14753
+ 5377 9731
+ 9713 14732
= 14755 14756
spec 14747 64 14748
spec 14757 14714 14758
subst 14720 14722 14593 14754 14759
* 532 1
+ 1410 14761
+ 854 14762
+ 5377 14581
= 14764 14732
= 14581 1
+ 64 3014
+ 1410 14767
+ 9713 971
+ 5469 14769
= 14770 1
+ 1410 3014
+ 64 14772
+ 5469 971
+ 9713 14774
= 14775 9731
spec 11918 3014 11919
refl 14773
law 14778
subst 14776 14772 14714 14777 14779
+ 5469 9731
= 14781 14624
spec 12080 64 12081
spec 14782 3014 14783
subst 14771 14773 14715 14780 14784
= 14581 11050
= 14580 1
* 14598 1
* 14600 5
= 14789 1
+ 59 3079
+ 69 9542
= 14792 1
+ 64 3079
+ 9713 9542
= 14795 9731
refl 14794
law 14797
subst 14796 3079 3014 9551 14798
= 14792 9555
refl 14791
law 14801
subst 14800 59 64 11110 14802
subst 14793 14794 14767 14799 14803
spec 14689 1 14695
subst 14790 14791 14767 14804 14805
= 14580 64
refl 14761
law 14808
subst 14807 532 14598 14707 14809
subst 14787 14788 14767 14806 14810
refl 14762
law 14812
subst 14786 14761 14767 14811 14813
subst 14766 14768 14715 14785 14814
refl 14763
law 14816
subst 14765 14762 14715 14815 14817
+ 1 14581
= 14582 14819
+ 1156 14762
refl 14821
law 14822
subst 14820 1156 854 14646 14823
subst 14590 14763 14716 14818 14824
subst 14590 14716 14593 14760 14825
subst 14590 14593 14594 14713 14826
subst 14584 113 17 14589 14827
subst 14574 532 127 14579 14828
mp 14570 14571 14829
intro 14830
mp 14567 1467 14831
intro 14832
gen 14833
mp 116 1467 14834
intro 14835
dne 14836
mp 14562 1467 14837
intro 14838
gen 14839
mp 131 1467 14840
intro 14841
dne 14842
intro 14843
intro 14844
gen 14845
gen 14846
gen 14847
gen 14848
mp 158 14557 14849
intro 14850
+ 3896 1
= 14852 133
imp 14853 89
all 14854
imp 14855 89
+ 1159 1
= 14857 3896
imp 14858 89
all 14859
imp 14860 89
+ 3896 8
= 14862 133
spec 14859 8 1467
+ 1159 18
= 14865 3933
+ 8864 1
= 14865 14867
= 14865 1
+ 5 3959
+ 1 14870
+ 532 113
+ 8864 3986
= 1 14873
= 14873 1
+ 14598 3933
+ 14600 14522
= 14877 1
+ 1 3959
+ 5 14879
spec 32 3959 9335
+ 252 3933
+ 5 14882
+ 569 14522
+ 17 14884
= 14885 25
= 14884 1
+ 1 3896
+ 5 1159
= 14889 8
spec 9180 112 9181
refl 14888
law 14892
subst 14890 3896 3959 14891 14893
+ 576 8
+ 5 1650
= 14895 14896
all 14897
spec 34 252 1467
spec 14898 1 14899
spec 3924 112 14900
subst 14887 14888 14879 14894 14901
refl 14883
law 14903
subst 14886 14882 14879 14902 14904
+ 14600 1
+ 17 1545
= 14906 14907
spec 8977 252 8978
spec 14908 3933 14909
subst 14878 14883 14880 14905 14910
subst 14878 14880 14871 14881 14911
+ 14598 113
+ 14600 3986
= 14914 14906
refl 14913
law 14916
subst 14915 113 3933 14167 14917
+ 1 3986
= 14873 14919
refl 14872
law 14921
subst 14920 532 14598 14707 14922
subst 14875 14913 14876 14918 14923
subst 14875 14876 14871 14912 14924
subst 14874 14872 14871 14925 14922
+ 3959 13
+ 127 569
+ 14928 9029
= 14929 1
+ 1 14598
+ 112 14931
+ 5 14600
+ 127 14933
= 14934 1
+ 112 14598
+ 1 14936
+ 127 14600
+ 5 14938
= 14939 8
+ 127 25
= 14941 14508
spec 9477 5 9478
spec 14942 252 14943
refl 14937
law 14945
subst 14940 14936 14870 14944 14946
spec 3969 14598 9485
subst 14935 14937 14871 14947 14948
+ 252 13
+ 112 14950
+ 569 9029
+ 127 14952
= 14953 128
= 14952 1
+ 1 532
+ 5 8864
= 14957 8
refl 14956
law 14959
subst 14958 532 14598 14707 14960
spec 3924 5 14900
subst 14955 14956 14931 14961 14962
refl 14951
law 14964
subst 14954 14950 14931 14963 14965
+ 14928 1
+ 127 1545
= 14967 14968
+ 532 1
= 14970 9474
all 14971
spec 23 112 1467
spec 14972 252 14973
spec 14969 13 14974
subst 14930 14951 14932 14966 14975
subst 14930 14932 14871 14949 14976
+ 3959 8
+ 14928 18
= 14979 14967
refl 14978
law 14981
subst 14980 8 13 9277 14982
+ 1 18
= 14865 14984
refl 14862
law 14986
subst 14985 3896 3959 14891 14987
subst 14869 14978 14927 14983 14988
subst 14869 14927 14871 14977 14989
subst 14869 14871 14872 14926 14990
subst 14868 113 17 14589 14991
subst 14866 532 127 14579 14992
mp 14863 14864 14993
intro 14994
mp 14861 1467 14995
intro 14996
gen 14997
mp 116 1467 14998
intro 14999
dne 15000
mp 14856 1467 15001
intro 15002
gen 15003
mp 131 1467 15004
intro 15005
dne 15006
intro 15007
intro 15008
gen 15009
gen 15010
gen 15011
gen 15012
mp 145 14851 15013
intro 15014
= 3967 17
spec 13747 8 1467
+ 252 18
= 15018 1
= 15018 13
= 1 6502
subst 15021 3986 112 1467 6628
refl 112
law 15023
subst 10853 112 3986 15022 15024
+ 1 14522
+ 6502 5
= 1 15027
= 15027 1
+ 6792 5
= 15030 1
+ 5 7848
spec 32 127 9335
+ 17 532
= 15034 25
spec 3913 1 3914
refl 3968
law 15037
subst 15035 128 7848 15036 15038
+ 6792 1
+ 17 1273
= 15040 15041
spec 8977 127 8978
spec 15042 1 15043
subst 15031 3968 15032 15039 15044
subst 15031 15032 15026 15033 15045
= 15027 13
spec 3913 5 3914
refl 3987
law 15049
subst 15047 3986 14522 15048 15050
subst 15029 14531 15026 15046 15051
subst 15028 3987 15026 15052 15050
+ 127 13
+ 252 9029
= 15055 1
+ 5 6502
= 15057 8
refl 14919
law 15059
subst 15058 3986 14522 15048 15060
spec 3925 1 3926
spec 9476 5 15062
subst 15056 14919 15026 15061 15063
= 15018 1273
refl 3967
law 15066
subst 15065 8 13 9277 15067
subst 15019 15054 15026 15064 15068
subst 15019 15026 3987 15053 15069
subst 15020 3986 112 15025 15070
subst 15019 113 17 14589 15071
mp 15016 15017 15072
intro 15073
mp 13749 1467 15074
intro 15075
gen 15076
mp 116 1467 15077
intro 15078
dne 15079
mp 2493 1467 15080
intro 15081
gen 15082
mp 116 1467 15083
intro 15084
dne 15085
intro 15086
intro 15087
gen 15088
gen 15089
gen 15090
mp 126 15015 15091
intro 15092
= 11629 1
spec 106 0 1467
= 3678 1
subst 15096 5 1 1467 11633
mp 15094 15095 15097
intro 15098
intro 15099
gen 15100
gen 15101
mp 111 15093 15102
intro 15103
= 11654 193
spec 100 51 1467
= 1 6
subst 15107 193 289 11673 14319
subst 11658 289 193 15108 11656
mp 15105 15106 15109
intro 15110
gen 15111
mp 103 15104 15112
intro 15113
spec 95 1 1467
spec 3 1 1467
mp 3 15115 15116
intro 15117
gen 15118
mp 98 15114 15119
intro 15120
= 11659 1
spec 90 0 1467
mp 15122 15123 11663
intro 15124
gen 15125
mp 93 15121 15126
intro 15127
* 69 193
* 5 193
* 17 15130
= 15129 15131
imp 84 15132
all 15133
* 59 0
* 1 0
* 5 15136
= 15135 15137
ind 84
* 69 0
= 15140 1
* 5 0
= 5235 70
= 1 15142
mul0 1
law 15145
refl 15136
law 15147
subst 15144 15136 0 15146 15148
refl 15142
law 15150
subst 15143 0 15136 15149 15151
= 1 5235
mul0 5
law 15154
subst 15153 15142 0 15155 15151
subst 1936 15142 15137 15152 15156
mul0 59
law 15158
subst 15141 0 15137 15157 15159
mp 15138 15139 15160
* 406 6
= 15162 1
+ 82 69
* 406 5
+ 15165 406
= 15166 1
+ 83 69
+ 12331 406
= 15169 1
+ 59 5
* 17 15171
+ 69 17
* 112 15173
= 15174 311
* 17 6
= 1 15176
mulS 5 1
law 15178
refl 15130
law 15180
subst 15177 15130 15171 15179 15181
refl 15172
law 15183
subst 15175 15171 15130 15182 15184
= 1 15174
+ 69 1
* 112 15187
+ 12331 311
= 15188 15189
spec 9907 59 9908
spec 15190 5 15191
subst 15186 15172 15168 15192 15184
subst 15170 15172 15131 15185 15193
= 15166 11415
refl 15164
law 15196
subst 15195 82 83 1467 15197
subst 15167 15168 15131 15194 15198
mulS 69 1
law 15200
subst 15163 15164 15131 15199 15201
intro 15202
gen 15203
mp 15134 15161 15204
gen 15205
gen 15206
mp 87 15128 15207
intro 15208
+ 112 17
* 15210 5
= 15211 1
* 1 18
* 5 15210
= 15214 1
+ 5300 64
+ 1410 9713
= 15217 1
+ 70 64
+ 148 9713
= 15220 5180
spec 66 1 1467
spec 65 5 15222
refl 15219
law 15224
subst 15221 64 59 15223 15225
+ 1 9713
= 15217 15227
spec 65 17 15222
refl 15216
law 15230
subst 15228 5300 70 15229 15231
subst 15218 15219 77 15226 15232
* 5 113
+ 1410 59
= 15234 15235
spec 73 17 9124
spec 15236 5 15237
subst 15215 15216 77 15233 15238
* 15210 1
* 1 15210
= 15240 15241
spec 66 18 1467
spec 15242 1 15243
subst 15212 15213 77 15239 15244
gen 15245
gen 15246
gen 15247
mp 81 15209 15248
intro 15249
* 17 14343
* 17 193
+ 69 15252
= 15251 15253
imp 72 15254
all 15255
* 5 11659
+ 59 15142
= 15257 15258
ind 72
* 17 11629
= 15261 1
= 69 1
+ 59 0
+ 69 0
= 15265 15187
refl 15264
law 15267
subst 15266 0 15142 15156 15268
= 1 15265
add0 59
law 15271
subst 15270 15264 59 15272 15268
subst 15263 15264 15258 15269 15273
= 15261 70
refl 15257
law 15276
subst 15275 11659 1 11663 15277
subst 15262 59 15258 15274 15278
mp 15259 15260 15279
* 112 14357
= 15281 1
* 17 9
s 18
* 112 15284
= 15285 1
+ 68 17
* 112 18
+ 15288 112
= 15289 1
+ 71 17
+ 406 148
+ 15292 112
= 15293 1
+ 70 17
+ 69 15295
+ 148 112
+ 406 15297
+ 406 1
= 15298 15299
* 112 6
= 1 15301
mulS 17 1
law 15303
refl 15252
law 15305
subst 15302 15252 15295 15304 15306
refl 15296
law 15308
subst 15300 15295 15252 15307 15309
+ 15292 1
+ 406 5180
= 15311 15312
+ 3567 5
+ 15314 1
+ 3567 8
= 15315 15316
all 15317
spec 23 69 1467
spec 15318 70 15319
spec 15313 17 15320
subst 15294 15296 15253 15310 15321
= 15289 3933
refl 15287
law 15324
subst 15323 68 71 1467 15325
subst 15290 15291 15253 15322 15326
mulS 17 8
law 15328
subst 15286 15287 15253 15327 15329
= 15281 311
addS 5 1
law 15332
refl 15251
law 15334
subst 15331 14343 9 15333 15335
subst 15282 15283 15253 15330 15336
intro 15337
gen 15338
mp 15256 15280 15339
gen 15340
gen 15341
mp 75 15250 15342
intro 15343
= 15130 13191
imp 65 15345
all 15346
= 15136 48
ind 65
= 15142 1
* 0 5
= 1 15351
spec 49 1 1467
refl 48
law 15354
subst 15352 48 0 15353 15355
subst 15350 0 48 15356 15146
mp 15348 15349 15357
= 15176 1
= 15173 1
+ 64 5
* 6 17
= 1 15362
spec 62 1 1467
spec 61 5 15364
refl 13191
law 15366
subst 15363 13191 15361 15365 15367
= 15173 42
refl 15171
law 15370
subst 15369 59 64 1467 15371
subst 15360 15361 13191 15368 15372
subst 15359 15171 13191 15373 15179
intro 15374
gen 15375
mp 15347 15358 15376
gen 15377
mp 67 15344 15378
intro 15379
* 6 193
+ 15130 193
= 15381 15382
imp 61 15383
all 15384
+ 15136 0
= 13315 15386
ind 61
= 13319 1
+ 15142 0
= 1 15390
add0 15136
law 15392
refl 15386
law 15394
subst 15391 15386 15136 15393 15395
subst 1936 15136 15386 15396 15149
subst 15389 0 15386 15397 13323
mp 15387 15388 15398
* 168 6
= 15400 1
+ 11882 168
= 15402 1
+ 60 6
+ 69 5
+ 15405 168
= 15406 1
+ 60 5
s 15408
+ 15405 17
s 15410
= 15411 1
+ 15171 1
s 15413
+ 15173 5
s 15415
= 15416 1
+ 15171 193
+ 15173 6
= 15419 14345
refl 15418
law 15421
subst 15420 15171 15130 15182 15422
= 1 15419
addS 15171 1
law 15425
subst 15424 15418 15414 15426 15422
subst 15417 15418 15382 15423 15427
= 15411 193
+ 15405 1
+ 15187 5
= 15430 15431
+ 502 1
+ 15299 5
= 15433 15434
all 15435
spec 29 59 1467
spec 15436 1 15437
spec 15432 5 15438
refl 15409
law 15440
subst 15429 15408 15413 15439 15441
subst 15412 15414 15382 15428 15442
addS 60 5
law 15444
subst 15407 15409 15382 15443 15445
= 15402 14349
subst 15447 58 60 1467 13443
subst 15403 15404 15382 15446 15448
mulS 6 1
law 15450
subst 15401 13441 15382 15449 15451
intro 15452
gen 15453
mp 15385 15399 15454
gen 15455
mp 63 15380 15456
intro 15457
* 51 193
= 15459 193
imp 56 15460
all 15461
* 51 0
= 15463 0
ind 56
mul0 51
law 15466
mp 15464 15465 15467
* 51 6
= 15469 1
+ 55 51
+ 218 51
= 15472 1
+ 55 0
s 15474
+ 218 0
s 15476
= 15477 1
s 55
= 219 193
refl 15479
law 15481
subst 15480 55 1 1467 15482
= 15477 193
add0 55
law 15485
refl 15475
law 15487
subst 15484 15474 55 15486 15488
subst 15478 15479 193 15483 15489
addS 55 0
law 15491
subst 15473 15475 193 15490 15492
mulS 51 1
law 15494
subst 15470 15471 193 15493 15495
intro 15496
gen 15497
mp 15462 15468 15498
mp 57 15458 15499
intro 15500
= 9071 1
+ 15136 1
+ 15142 5
= 15504 1
= 15504 13
refl 15503
law 15507
subst 15506 15136 0 15146 15508
subst 15505 2 1 15116 15509
mulS 1 0
law 15511
subst 15502 15503 1 15510 15512
gen 15513
mp 54 15501 15514
intro 15515
* 0 193
= 15517 0
imp 49 15518
all 15519
* 0 0
= 15521 0
ind 49
mul0 0
law 15524
mp 15522 15523 15525
* 0 6
= 15527 1
+ 48 0
+ 15351 0
= 15530 1
add0 48
law 15532
subst 15531 48 0 1467 15533
mulS 0 1
law 15535
subst 15528 15529 0 15534 15536
intro 15537
gen 15538
mp 15520 15526 15539
mp 50 15516 15540
intro 15541
= 113 25
imp 15543 4477
= 128 8
= 127 5
imp 15545 15546
all 15547
spec 40 17 1467
spec 15548 5 15549
spec 15544 1 15550
= 135 1
= 14405 1
spec 14 5 11655
subst 15553 13 8 15554 1467
subst 15552 42 8 15555 14441
mp 36 15551 15556
intro 15557
gen 15558
gen 15559
gen 15560
mp 47 15542 15561
intro 15562
+ 17 193
= 15564 14343
imp 15565 37
imp 38 15566
all 15567
= 11629 11659
imp 15569 104
ind 38
subst 15096 11659 1 11663 1467
subst 4292 11629 1 15572 14362
intro 15573
mp 15570 15571 15574
= 14400 9
inj 25 8
law 15577
+ 112 6
= 15579 1
subst 15580 14343 9 15333 1467
= 1 15579
addS 17 1
law 15583
refl 15564
law 15585
subst 15582 15564 14400 15584 15586
subst 14403 15564 9 15581 15587
mp 15576 15578 15588
mp 36 1467 15589
intro 15590
intro 15591
gen 15592
mp 15568 15575 15593
gen 15594
gen 15595
mp 41 15563 15596
intro 15597
+ 112 18
= 15599 1
+ 15210 5
= 15601 1
+ 9029 1
+ 17 112
+ 15604 1
= 15605 9758
spec 8977 17 8978
spec 15606 1 15607
= 15601 13
spec 3934 5 3935
refl 19
law 15611
subst 15609 18 9029 15610 15612
subst 15602 15603 31 15608 15613
= 1 15601
+ 15210 1
= 15616 9757
spec 3989 5 3990
spec 15617 1 15618
subst 15615 19 20 15619 15612
subst 15600 19 31 15614 15620
gen 15621
gen 15622
gen 15623
mp 35 15598 15624
intro 15625
+ 17 13
+ 135 17
= 1 15628
spec 3989 1 3990
spec 8976 5 15630
refl 26
law 15632
subst 15629 26 15627 15631 15633
= 15599 113
refl 20
law 15636
subst 15635 8 13 9277 15637
subst 15600 15627 26 15634 15638
subst 15602 20 26 15639 15619
gen 15640
gen 15641
gen 15642
mp 30 15626 15643
intro 15644
+ 18 193
+ 17 14343
= 15646 15647
imp 21 15648
all 15649
+ 8 0
+ 5 11659
= 15651 15652
ind 21
+ 18 0
= 15655 1
= 18 25
= 1 11629
refl 11659
law 15659
subst 15658 11659 1 11663 15660
refl 8
law 15662
subst 15657 1 11659 15661 15663
add0 8
law 15665
subst 15656 8 15652 15664 15666
mp 15653 15654 15667
+ 15210 6
= 15669 1
s 19
s 15601
= 15672 1
s 20
s 15599
= 15675 1
+ 17 9
+ 112 15284
= 15678 113
= 1 14357
subst 15680 14343 9 15333 14373
refl 15677
law 15682
subst 15679 9 14343 15681 15683
= 1 15678
addS 17 8
law 15686
subst 15685 15677 15674 15687 15683
subst 15676 15677 15647 15684 15688
= 15672 193
refl 15671
law 15691
subst 15690 19 20 1467 15692
subst 15673 15674 15647 15689 15693
addS 18 1
law 15695
subst 15670 15671 15647 15694 15696
intro 15697
gen 15698
mp 15650 15668 15699
gen 15700
gen 15701
mp 24 15645 15702
intro 15703
= 14343 11601
imp 14 15705
all 15706
= 11659 2
ind 14
+ 0 5
= 1 15710
refl 2
law 15712
subst 15711 2 1 15116 15713
subst 15094 1 2 15714 11663
mp 15708 15709 15715
= 15284 1
s 13
= 1 11604
spec 11 1 1467
spec 10 5 15720
subst 15719 11601 15718 15721 11675
= 15284 193
refl 9
law 15724
subst 15723 8 13 1467 15725
subst 15717 15718 11601 15722 15726
subst 14358 9 11601 15727 15333
intro 15728
gen 15729
mp 15707 15716 15730
gen 15731
mp 16 15704 15732
intro 15733
+ 6 193
s 14343
= 15735 15736
imp 10 15737
all 15738
+ 193 0
= 15740 11660
ind 10
+ 6 0
= 15743 1
subst 14297 1 11659 15661 14319
add0 193
law 15746
subst 15744 193 11660 15745 15747
mp 15741 15742 15748
+ 168 6
= 15750 1
s 7
s 11607
= 15753 1
s 9
s 15284
= 15756 193
refl 15755
law 15758
subst 15757 9 14343 15681 15759
= 15753 193
refl 15752
law 15762
subst 15761 7 9 1467 15763
subst 15754 15755 15736 15760 15764
addS 6 1
law 15766
subst 15751 15752 15736 15765 15767
intro 15768
gen 15769
mp 15739 15749 15770
gen 15771
mp 12 15734 15772
intro 15773
+ 0 193
= 15775 193
imp 3 15776
all 15777
+ 0 0
= 15779 0
ind 3
add0 0
law 15782
mp 15780 15781 15783
+ 0 6
= 15785 1
s 2
s 15710
= 15788 193
refl 15787
law 15790
subst 15789 2 1 1467 15791
addS 0 1
law 15793
subst 15786 15787 193 15792 15794
intro 15795
gen 15796
mp 15778 15784 15797
mp 4 15774 15798"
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
    (link Peanis.Theory.pa target part8.rest 10 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 = 0) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False))) → (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 = 0) → False) → ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))) → (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n2)) ∧ (∃ n5 : Nat, (((Nat.succ n2) + n5) = (n4 * n0)))))))))) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n1))))))))) :=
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
