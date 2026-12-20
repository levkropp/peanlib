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
  peanis_table% "v n2
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n5
+ 9 1
z
s 11
= 10 12
imp 13 5
all 14
imp 15 5
= 3 11
imp 16 17
v n3
= 19 11
imp 20 17
s 12
+ 22 1
= 23 9
imp 24 5
all 25
imp 26 5
+ 12 1
v n4
= 28 29
imp 30 5
all 31
imp 32 5
* 12 3
s 34
= 23 35
imp 36 5
all 37
imp 38 5
* 1 35
+ 40 12
= 0 41
imp 42 5
all 43
imp 44 5
imp 45 5
imp 39 46
imp 47 5
s 0
+ 49 1
v n7
= 50 51
imp 52 5
all 53
imp 54 5
s 3
+ 56 1
* 49 19
s 58
= 57 59
imp 60 5
all 61
imp 62 5
* 1 59
+ 64 3
= 29 65
imp 66 5
all 67
imp 68 5
imp 69 5
imp 63 70
imp 71 5
v n10
* 3 73
s 74
+ 75 1
s 49
* 77 19
s 78
= 76 79
imp 80 5
all 81
imp 82 5
* 1 79
+ 84 74
= 29 85
imp 86 5
all 87
imp 88 5
imp 89 5
imp 83 90
imp 91 5
imp 72 92
imp 55 93
all 94
all 95
s 19
+ 97 1
s 9
* 99 3
s 100
= 98 101
imp 102 5
all 103
imp 104 5
* 1 101
+ 106 19
= 0 107
imp 108 5
all 109
imp 110 5
imp 111 5
imp 105 112
imp 113 5
imp 114 5
imp 96 115
imp 116 5
imp 117 5
imp 48 118
imp 119 5
imp 120 5
all 121
imp 122 5
imp 123 5
all 124
imp 125 5
+ 3 1
= 127 9
imp 128 5
all 129
imp 130 5
+ 99 1
v n6
* 3 133
= 132 134
imp 135 5
all 136
imp 137 5
imp 138 5
imp 131 139
imp 140 5
imp 141 5
imp 126 142
imp 143 5
imp 144 5
all 145
imp 146 5
imp 33 147
imp 27 148
imp 149 5
imp 21 150
imp 151 5
imp 152 5
imp 18 153
imp 154 5
= 1 11
imp 16 156
= 0 11
imp 158 156
= 28 19
imp 160 5
all 161
imp 162 5
= 50 133
imp 164 5
all 165
imp 166 5
imp 167 93
all 168
all 169
s 29
* 171 3
s 172
= 98 173
imp 174 5
all 175
imp 176 5
* 1 173
+ 178 19
= 0 179
imp 180 5
all 181
imp 182 5
imp 183 5
imp 177 184
imp 185 5
imp 186 5
imp 170 187
imp 188 5
imp 189 5
imp 48 190
imp 191 5
imp 192 5
all 193
imp 194 5
imp 195 5
all 196
imp 197 5
= 127 29
imp 199 5
all 200
imp 201 5
+ 171 1
= 203 134
imp 204 5
all 205
imp 206 5
imp 207 5
imp 202 208
imp 209 5
imp 210 5
imp 198 211
imp 212 5
imp 213 5
all 214
imp 215 5
imp 163 216
imp 27 217
imp 218 5
imp 159 219
imp 220 5
imp 221 5
imp 157 222
imp 223 5
imp 224 8
imp 155 225
all 226
all 227
imp 8 228
all 229
all 230
all 231"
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
imp 1151 421
imp 432 1383
imp 1355 1384
imp 417 1385
imp 1276 1386
all 1387
all 1388
all 1389
all 1390
all 1391
= 8 0
imp 1393 89
all 1394
imp 1395 89
imp 1396 191
all 1397
imp 960 191
imp 905 1399
all 1400
all 1401
all 1402
all 1386
all 1404
all 1405
all 1406
all 1407
= 25 51
imp 1409 89
all 1410
imp 1411 89
imp 1412 191
= 0 0
imp 1414 191
= 217 17
imp 1416 89
all 1417
imp 1418 89
= 289 0
imp 1420 89
all 1421
imp 1422 89
* 5 112
= 289 1424
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
imp 1396 1429
imp 1430 89
imp 1431 89
imp 845 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1423 1437
imp 1419 1438
imp 1439 89
imp 1415 1440
imp 1441 89
imp 1442 89
imp 1413 1443
imp 1444 89
imp 1445 191
all 1446
all 1447
imp 1281 907
imp 1284 907
imp 1049 1302
all 1451
all 1452
imp 1453 1068
imp 1454 89
imp 1455 89
imp 232 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 1342
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
imp 417 1469
imp 1276 1470
imp 1471 89
imp 1450 1472
imp 1473 89
imp 1474 89
imp 1449 1475
imp 1476 89
imp 1281 191
imp 1282 191
imp 740 1302
all 1480
all 1481
imp 1482 834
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
= 619 975
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 421 1498
imp 1499 89
imp 1500 89
imp 1493 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 550 1506
imp 1276 1507
imp 1508 89
imp 1479 1509
imp 1510 89
imp 1511 89
imp 1478 1512
imp 1513 89
imp 1514 108
imp 1477 1515
imp 132 1516
all 1517
all 1518
all 1519
all 1520
all 1521
= 1277 127
imp 1523 89
all 1524
imp 1525 89
+ 569 1
= 1527 51
imp 1528 89
all 1529
imp 1530 89
imp 1531 1282
= 127 0
imp 1533 1282
= 217 569
imp 1535 89
all 1536
imp 1537 89
v n11
* 5 1539
s 1540
+ 1541 1
= 1542 258
imp 1543 89
all 1544
imp 1545 89
+ 263 1540
= 127 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
imp 1546 1552
imp 1553 89
imp 251 1554
imp 1202 1555
all 1556
all 1557
imp 1558 1318
imp 1559 89
imp 1560 89
imp 232 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
= 8 569
imp 1570 89
all 1571
imp 1572 89
+ 846 1
= 1574 815
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
imp 1573 1579
imp 1580 89
imp 1581 89
imp 1569 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1263 1587
imp 1538 1588
imp 1589 89
imp 1534 1590
imp 1591 89
imp 1592 89
imp 1532 1593
imp 1594 89
imp 1531 191
imp 1284 191
imp 740 1555
all 1598
all 1599
imp 1600 834
imp 1601 89
imp 1602 89
imp 232 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
= 1334 815
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1333 1616
imp 1617 89
imp 1618 89
imp 1611 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 417 1624
imp 1538 1625
imp 1626 89
imp 1597 1627
imp 1628 89
imp 1629 89
imp 1596 1630
imp 1631 89
imp 1632 121
imp 1595 1633
imp 1526 1634
= 1527 252
imp 1636 89
all 1637
imp 1638 89
+ 576 1
= 1640 51
imp 1641 89
all 1642
imp 1643 89
imp 1644 907
= 252 0
imp 1646 907
= 217 576
imp 1648 89
all 1649
imp 1650 89
= 289 569
imp 1652 89
all 1653
imp 1654 89
v n12
* 5 1656
s 1657
+ 1658 1
= 1659 258
imp 1660 89
all 1661
imp 1662 89
+ 263 1657
= 127 1664
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
imp 1663 1669
imp 1670 89
imp 251 1671
imp 1049 1672
all 1673
all 1674
imp 1675 1068
imp 1676 89
imp 1677 89
imp 232 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
= 8 576
imp 1687 89
all 1688
imp 1689 89
s 576
+ 1691 1
= 1692 909
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
imp 1690 1697
imp 1698 89
imp 1699 89
imp 1686 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1655 1705
imp 1651 1706
imp 1707 89
imp 1647 1708
imp 1709 89
imp 1710 89
imp 1645 1711
imp 1712 89
imp 1644 191
imp 1533 191
imp 740 1672
all 1716
all 1717
imp 1718 834
imp 1719 89
imp 1720 89
imp 232 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
= 1574 909
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 1573 1734
imp 1735 89
imp 1736 89
imp 1729 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1263 1742
imp 1651 1743
imp 1744 89
imp 1715 1745
imp 1746 89
imp 1747 89
imp 1714 1748
imp 1749 89
imp 1750 108
imp 1713 1751
imp 1639 1752
all 1753
= 1640 112
imp 1755 89
all 1756
imp 1757 89
+ 747 1
= 1759 51
imp 1760 89
all 1761
imp 1762 89
imp 1763 907
= 569 0
imp 1765 907
= 217 747
imp 1767 89
all 1768
imp 1769 89
= 289 576
imp 1771 89
all 1772
imp 1773 89
v n13
* 5 1775
s 1776
+ 1777 1
= 1778 258
imp 1779 89
all 1780
imp 1781 89
+ 263 1776
= 127 1783
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 1782 1788
imp 1789 89
imp 251 1790
imp 1049 1791
all 1792
all 1793
imp 1794 1068
imp 1795 89
imp 1796 89
imp 232 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
= 8 747
imp 1806 89
all 1807
imp 1808 89
s 747
+ 1810 1
= 1811 1122
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1809 1816
imp 1817 89
imp 1818 89
imp 1805 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1774 1824
imp 1770 1825
imp 1826 89
imp 1766 1827
imp 1828 89
imp 1829 89
imp 1764 1830
imp 1831 89
imp 1763 191
imp 740 1791
all 1834
all 1835
imp 1836 834
imp 1837 89
imp 1838 89
imp 232 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
= 619 1122
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 421 1852
imp 1853 89
imp 1854 89
imp 1847 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 550 1860
imp 1770 1861
imp 1862 89
imp 1479 1863
imp 1864 89
imp 1865 89
imp 1833 1866
imp 1867 89
imp 1868 108
imp 1832 1869
imp 1758 1870
all 1871
all 1872
+ 780 1
= 1874 51
imp 1875 89
all 1876
imp 1877 89
imp 1878 907
= 217 780
imp 1880 89
all 1881
imp 1882 89
v n14
* 5 1884
s 1885
+ 1886 1
= 1887 258
imp 1888 89
all 1889
imp 1890 89
+ 263 1885
= 127 1892
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
imp 1891 1897
imp 1898 89
imp 251 1899
imp 1049 1900
all 1901
all 1902
imp 1903 1068
imp 1904 89
imp 1905 89
imp 232 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
= 1334 1287
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
imp 1333 1919
imp 1920 89
imp 1921 89
imp 1914 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 417 1927
imp 1883 1928
imp 1929 89
imp 1450 1930
imp 1931 89
imp 1932 89
imp 1879 1933
imp 1934 89
imp 1878 191
imp 740 1900
all 1937
all 1938
imp 1939 834
imp 1940 89
imp 1941 89
imp 232 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
= 619 1287
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 421 1955
imp 1956 89
imp 1957 89
imp 1950 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 550 1963
imp 1883 1964
imp 1965 89
imp 1479 1966
imp 1967 89
imp 1968 89
imp 1936 1969
imp 1970 89
imp 1971 108
imp 1935 1972
imp 132 1973
all 1974
all 1975
all 1976
hyp
spec 1521 127 1978
spec 1977 112 1979
spec 1873 17 1980
spec 1754 5 1981
spec 1635 1 1982
mp 132 1983 1978
mp 1477 1984 1978
mp 1514 1985 1978
intro 1986
intro 1987
gen 1988
gen 1989
intro 1990
gen 1991
gen 1992
gen 1993
intro 1994
imp 1284 89
imp 1281 89
imp 1464 89
all 1998
imp 1611 89
all 2000
imp 2001 89
spec 892 127 1978
spec 2002 5 2003
imp 1531 907
imp 1049 1555
all 2006
all 2007
imp 2008 1068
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
imp 2019 1619
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 417 2024
imp 1538 2025
imp 2026 89
imp 1450 2027
imp 2028 89
imp 2029 89
imp 2005 2030
imp 2031 89
imp 1644 1282
imp 1202 1672
all 2034
all 2035
imp 2036 1318
imp 2037 89
imp 2038 89
imp 232 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 1737
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 1263 2052
imp 1651 2053
imp 2054 89
imp 1534 2055
imp 2056 89
imp 2057 89
imp 2033 2058
imp 2059 89
imp 1333 132
imp 1569 2061
imp 2060 2062
imp 1651 2063
imp 1763 1284
imp 1646 1284
= 169 780
imp 2067 89
all 2068
imp 2069 89
imp 2070 1791
all 2071
all 2072
* 1691 5
s 2074
= 722 2075
imp 2076 89
all 2077
imp 2078 89
* 1 2075
+ 2080 112
= 17 2081
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 2079 2086
imp 2087 89
imp 2088 89
imp 2073 2089
imp 2090 89
imp 2091 89
imp 232 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
= 1692 1122
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 1690 2105
imp 2106 89
imp 2107 89
imp 2100 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 1655 2113
imp 1770 2114
imp 2115 89
imp 2066 2116
imp 2117 89
imp 2118 89
imp 2065 2119
imp 2120 89
= 25 127
imp 2122 89
all 2123
imp 2124 89
imp 1573 2125
imp 1729 2126
imp 2121 2127
imp 1770 2128
all 2129
imp 1878 1282
imp 1765 1282
imp 1202 1900
all 2133
all 2134
imp 2135 1318
imp 2136 89
imp 2137 89
imp 232 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
= 1811 1287
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 1809 2151
imp 2152 89
imp 2153 89
imp 2146 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 1774 2159
imp 1883 2160
imp 2161 89
imp 2132 2162
imp 2163 89
imp 2164 89
imp 2131 2165
imp 2166 89
imp 1690 432
imp 1847 2168
imp 2167 2169
imp 1883 2170
all 2171
all 2172
= 217 1286
imp 2174 89
all 2175
imp 2176 89
+ 1286 1
= 2178 51
imp 2179 89
all 2180
imp 2181 89
imp 2182 1282
v n15
* 5 2184
s 2185
+ 2186 1
= 2187 258
imp 2188 89
all 2189
imp 2190 89
+ 263 2185
= 127 2192
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
imp 2191 2197
imp 2198 89
imp 251 2199
imp 1202 2200
all 2201
all 2202
imp 2203 1318
imp 2204 89
imp 2205 89
imp 232 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
= 1334 1540
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
imp 1333 2219
imp 2220 89
imp 2221 89
imp 2214 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 417 2227
imp 2177 2228
imp 2229 89
imp 1285 2230
imp 2231 89
imp 2232 89
imp 2183 2233
imp 2234 89
imp 1950 1374
imp 2235 2236
imp 2177 2237
all 2238
all 2239
all 2240
spec 1381 252 1978
spec 2241 112 2242
spec 2173 5 2243
spec 2130 17 2244
spec 2064 1 2245
imp 1531 89
= 1640 5
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
= 7 576
imp 2253 89
all 2254
imp 2255 89
imp 2252 2256
spec 616 252 1978
spec 2257 51 2258
mp 2247 2259 1978
mp 1538 2246 2260
mp 2032 2261 1978
mp 1464 2262 1978
= 25 569
imp 2264 89
all 2265
imp 2266 89
= 1527 5
imp 2268 89
all 2269
imp 2270 89
imp 2271 108
imp 2267 2272
spec 125 1 1978
spec 124 127 2274
spec 2273 112 2275
= 113 112
imp 2277 89
all 2278
imp 2279 89
imp 1644 1284
imp 2070 1672
all 2282
all 2283
imp 2284 2089
imp 2285 89
imp 2286 89
imp 232 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 1700
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 1655 2300
imp 1651 2301
imp 2302 89
imp 2066 2303
imp 2304 89
imp 2305 89
imp 2281 2306
imp 2307 89
= 128 127
imp 2309 89
all 2310
imp 2311 89
imp 1569 1573
imp 2312 2313
imp 2308 2314
imp 1655 2315
imp 1763 1533
imp 1765 1533
= 169 1286
imp 2319 89
all 2320
imp 2321 89
imp 2322 1791
all 2323
all 2324
* 1810 5
s 2326
= 722 2327
imp 2328 89
all 2329
imp 2330 89
* 1 2327
+ 2332 112
= 17 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
imp 2331 2338
imp 2339 89
imp 2340 89
imp 2325 2341
imp 2342 89
imp 2343 89
imp 232 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2352 1819
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 1774 2357
imp 1770 2358
imp 2359 89
imp 2318 2360
imp 2361 89
imp 2362 89
imp 2317 2363
imp 2364 89
= 25 252
imp 2366 89
all 2367
imp 2368 89
imp 1729 1690
imp 2369 2370
imp 2365 2371
imp 1774 2372
all 2373
= 289 747
imp 2375 89
all 2376
imp 2377 89
= 576 0
imp 2379 1282
= 8 780
imp 2381 89
all 2382
imp 2383 89
s 780
+ 2385 1
= 2386 1287
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
imp 2384 2391
imp 2392 89
imp 2393 89
imp 2146 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2378 2399
imp 1883 2400
imp 2401 89
imp 2380 2402
imp 2403 89
imp 2404 89
imp 2131 2405
imp 2406 89
imp 1847 1809
imp 432 2408
imp 2407 2409
imp 2378 2410
all 2411
all 2412
imp 1950 421
imp 432 2414
imp 2235 2415
imp 417 2416
all 2417
all 2418
all 2419
spec 1407 252 1978
spec 2420 127 2421
spec 2413 17 2422
spec 2374 17 2423
spec 2316 1 2424
= 0 127
imp 2426 89
= 2 252
imp 2428 89
all 2429
imp 2430 89
= 0 1
imp 2432 89
imp 2433 302
imp 97 2434
spec 210 0 1978
spec 2435 127 2436
spec 97 127 1978
mp 2431 2437 2438
refl 0
law 2440
subst 191 0 127 1978 2441
mp 1533 1978 2442
intro 2443
mp 2427 2439 2444
mp 1263 2425 2445
mp 1595 2446 1978
spec 92 17 1978
mp 2280 2447 2448
mp 1464 2449 1978
mp 1333 2276 2450
mp 1526 2451 1978
mp 421 2263 2452
mp 117 1978 2453
intro 2454
gen 2455
mp 1999 2004 2456
intro 2457
dne 2458
mp 108 1978 2459
intro 2460
= 1 17
imp 1611 1582
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 1263 2467
imp 1538 2468
imp 2469 89
imp 1715 2470
imp 2471 89
imp 2472 89
imp 1596 2473
imp 2474 89
imp 2475 191
imp 1531 2476
= 722 909
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 337 2482
imp 2483 89
imp 2484 89
imp 1729 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 298 2490
imp 1651 2491
imp 2492 89
imp 908 2493
imp 2494 89
imp 2495 89
imp 1714 2496
imp 2497 89
imp 2498 191
imp 1644 2499
all 2500
spec 1402 127 1978
spec 2501 112 2502
spec 2477 5 2503
mp 1281 2504 1978
mp 1477 2505 1978
refl 5
law 2507
subst 2462 5 0 2506 2508
spec 97 1 1978
subst 204 0 5 2509 2510
mp 108 1978 2511
intro 2512
mp 1997 2461 2513
intro 2514
dne 2515
mp 108 1978 2516
intro 2517
imp 1414 907
= 289 975
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
imp 1396 2524
imp 2525 89
imp 2526 89
imp 1464 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 1423 2532
imp 1276 2533
imp 2534 89
imp 2519 2535
imp 2536 89
imp 2537 89
imp 1449 2538
imp 2539 89
= 289 815
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
imp 1396 2545
imp 2546 89
imp 2547 89
imp 1611 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 1423 2553
imp 1538 2554
imp 2555 89
imp 1415 2556
imp 2557 89
imp 2558 89
imp 1596 2559
imp 2560 89
imp 2561 191
spec 1447 127 1978
spec 2562 5 2563
imp 191 1282
= 169 815
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
imp 204 2570
imp 2571 89
imp 2572 89
imp 1569 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 302 2578
imp 1538 2579
imp 2580 89
imp 2565 2581
imp 2582 89
imp 2583 89
imp 1532 2584
imp 2585 89
subst 2586 112 0 1978 1978
mp 2540 2564 2587
subst 2462 5 0 2588 2508
subst 204 0 5 2589 2510
mp 108 1978 2590
intro 2591
mp 1996 2518 2592
intro 2593
dne 2594
intro 2595
intro 2596
intro 2597
gen 2598
gen 2599
gen 2600
gen 2601
gen 2602
mp 1522 1995 2603
intro 2604
mp 1442 1978 1978
intro 2606
intro 2607
mp 1444 1978 2608
intro 2609
dne 2610
mp 1415 1978 1978
intro 2612
intro 2613
mp 1441 2611 2614
intro 2615
dne 2616
mp 1414 2617 2441
intro 2618
gen 2619
gen 2620
mp 1448 2605 2621
intro 2622
imp 1531 1284
imp 1533 1284
imp 2070 1555
all 2626
all 2627
imp 2628 2089
imp 2629 89
imp 2630 89
imp 232 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 1582
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 1263 2644
imp 1538 2645
imp 2646 89
imp 2625 2647
imp 2648 89
imp 2649 89
imp 2624 2650
imp 2651 89
= 113 127
imp 2653 89
all 2654
imp 2655 89
imp 1464 1333
imp 2656 2657
imp 2652 2658
imp 1263 2659
imp 1538 2660
imp 1644 1533
imp 1646 1533
imp 2322 1672
all 2664
all 2665
imp 2666 2341
imp 2667 89
imp 2668 89
imp 232 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 1700
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 1655 2682
imp 1651 2683
imp 2684 89
imp 2663 2685
imp 2686 89
imp 2687 89
imp 2662 2688
imp 2689 89
imp 1611 1573
imp 2369 2691
imp 2690 2692
imp 1655 2693
imp 1651 2694
all 2695
imp 1763 1282
imp 1202 1791
all 2698
all 2699
imp 2700 1318
imp 2701 89
imp 2702 89
imp 232 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 1819
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 1774 2716
imp 1770 2717
imp 2718 89
imp 2132 2719
imp 2720 89
imp 2721 89
imp 2697 2722
imp 2723 89
imp 432 2370
imp 2724 2725
imp 1774 2726
imp 1770 2727
all 2728
all 2729
imp 2146 1922
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 417 2735
imp 1883 2736
imp 2737 89
imp 1285 2738
imp 2739 89
imp 2740 89
imp 2131 2741
imp 2742 89
imp 1847 421
imp 432 2744
imp 2743 2745
imp 417 2746
imp 1883 2747
all 2748
all 2749
all 2750
spec 1391 127 1978
spec 2751 112 2752
spec 2730 17 2753
spec 2696 5 2754
spec 2661 1 2755
imp 2271 89
= 7 569
imp 2758 89
all 2759
imp 2760 89
imp 2757 2761
spec 616 127 1978
spec 2762 51 2763
mp 1997 2764 1978
mp 1276 2756 2765
mp 417 2766 1978
mp 1355 2767 1978
mp 432 2768 1978
mp 1151 2769 1978
mp 421 1978 2770
intro 2771
= 1 5
imp 236 1137
all 2774
all 2775
imp 2776 1006
imp 2777 89
imp 2778 89
imp 232 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 236 1302
all 2788
all 2789
imp 2790 1006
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
imp 2801 1018
spec 1020 127 1978
spec 2802 1 2803
imp 568 1302
all 2805
all 2806
* 356 5
s 2808
= 619 2809
imp 2810 89
all 2811
imp 2812 89
* 1 2809
+ 2814 127
= 17 2815
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 2813 2820
imp 2821 89
imp 2822 89
imp 2807 2823
imp 2824 89
imp 2825 89
imp 232 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
= 25 0
imp 2835 89
all 2836
imp 2837 89
spec 1397 5 1978
spec 2477 17 2503
mp 1281 2840 1978
mp 1355 2841 1978
subst 121 17 0 2842 1978
mp 2838 2839 2843
subst 2834 5 0 2844 1978
mp 2787 2804 2845
refl 1
law 2847
subst 2773 1 51 2846 2848
subst 1333 51 1 2849 1978
mp 421 1978 2850
intro 2851
mp 1997 2772 2852
intro 2853
dne 2854
intro 2855
intro 2856
intro 2857
intro 2858
gen 2859
gen 2860
gen 2861
gen 2862
gen 2863
mp 1408 2623 2864
intro 2865
mp 906 1978 1978
intro 2867
intro 2868
mp 959 1978 2869
intro 2870
dne 2871
mp 905 2872 1978
intro 2873
intro 2874
gen 2875
gen 2876
gen 2877
mp 1403 2866 2878
intro 2879
spec 214 1 1978
spec 213 0 2881
mp 1396 2882 1978
mp 97 2883 2510
intro 2884
gen 2885
mp 1398 2880 2886
intro 2887
imp 2475 2467
imp 1263 2889
imp 1538 2890
imp 2498 2490
imp 298 2892
imp 1651 2893
all 2894
spec 965 127 1978
spec 2895 112 2896
spec 2891 17 2897
mp 1276 2898 1978
mp 417 2899 1978
mp 1355 2900 1978
= 128 17
imp 2902 89
all 2903
imp 2904 89
imp 108 692
imp 2905 2906
all 2907
spec 125 5 1978
spec 2908 1 2909
spec 123 127 2910
imp 1453 1104
imp 2912 89
imp 2913 89
imp 232 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
= 128 252
imp 2923 89
all 2924
imp 2925 89
= 1334 1207
imp 2927 89
all 2928
imp 2929 89
+ 1212 252
= 17 2931
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
imp 2930 2936
imp 2937 89
imp 2938 89
imp 1558 2939
imp 2940 89
imp 2941 89
imp 232 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2639 121
imp 2950 2951
imp 2926 2952
imp 1774 2953
= 1277 569
imp 2955 89
all 2956
imp 2957 89
= 619 2075
imp 2959 89
all 2960
imp 2961 89
+ 2080 127
= 17 2963
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
imp 2962 2968
imp 2969 89
imp 2970 89
imp 2284 2971
imp 2972 89
imp 2973 89
imp 232 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2677 108
imp 2982 2983
imp 2958 2984
imp 2378 2985
all 2986
= 289 780
imp 2988 89
all 2989
imp 2990 89
= 1527 112
imp 2992 89
all 2993
imp 2994 89
= 619 2327
imp 2996 89
all 2997
imp 2998 89
+ 2332 127
= 17 3000
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
imp 2999 3005
imp 3006 89
imp 3007 89
imp 2325 3008
imp 3009 89
imp 3010 89
imp 232 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 1805 108
imp 3019 3020
imp 2995 3021
imp 2991 3022
all 3023
all 3024
= 289 1286
imp 3026 89
all 3027
imp 3028 89
imp 2135 1221
imp 3030 89
imp 3031 89
imp 232 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 1914 108
imp 3040 3041
imp 132 3042
imp 3029 3043
all 3044
all 3045
all 3046
spec 1271 252 1978
spec 3047 17 3048
spec 3025 112 3049
spec 2987 5 3050
spec 2954 1 3051
= 289 216
imp 3053 89
all 3054
imp 3055 89
= 217 5
imp 3057 89
all 3058
imp 3059 89
imp 3060 302
imp 3056 3061
imp 108 302
imp 298 3063
all 3064
spec 125 51 1978
spec 3065 216 3066
spec 3062 252 3067
spec 102 51 1978
mp 3056 3068 3069
mp 1538 3070 1978
mp 1655 3052 3071
mp 2656 3072 1978
mp 2922 3073 1978
mp 1329 3074 1978
mp 108 2911 3075
mp 1333 3076 1978
intro 3077
mp 1338 1978 1978
intro 3079
intro 3080
mp 1340 1978 3081
intro 3082
dne 3083
mp 1338 3078 3084
intro 3085
mp 1333 1978 1978
intro 3087
intro 3088
mp 1340 1978 3089
intro 3090
dne 3091
mp 1333 3086 3092
intro 3093
mp 1341 1978 1978
intro 3095
intro 3096
mp 1343 1978 3097
intro 3098
dne 3099
mp 1341 3094 3100
intro 3101
mp 1329 1978 1978
intro 3103
intro 3104
mp 1343 1978 3105
intro 3106
dne 3107
mp 1329 3102 3108
intro 3109
mp 1344 3110 1978
mp 2369 1978 3111
intro 3112
gen 3113
mp 1346 2901 3114
intro 3115
dne 3116
intro 3117
intro 3118
intro 3119
intro 3120
intro 3121
gen 3122
gen 3123
gen 3124
gen 3125
gen 3126
mp 1392 2888 3127
intro 3128
imp 1359 89
imp 1363 89
imp 3131 421
spec 896 17 1978
spec 3132 5 3133
= 619 127
imp 3135 89
all 3136
imp 3137 89
spec 181 112 1978
= 1334 17
imp 3140 89
all 3141
imp 3142 89
= 1334 5
imp 3144 89
all 3145
imp 3146 89
imp 108 3147
imp 3143 3148
= 1574 17
imp 3150 89
all 3151
imp 3152 89
= 1574 5
imp 3154 89
all 3155
imp 3156 89
imp 108 3157
imp 3153 3158
all 3159
spec 125 356 1978
spec 3160 1 3161
spec 3149 112 3162
= 619 112
imp 3164 89
all 3165
imp 3166 89
imp 1464 3147
imp 3167 3168
imp 2652 3169
imp 1263 3170
imp 1538 3171
imp 1611 3157
imp 3143 3173
imp 2690 3174
imp 1655 3175
imp 1651 3176
all 3177
= 1692 5
imp 3179 89
all 3180
imp 3181 89
imp 1729 3182
imp 1359 3183
imp 2724 3184
imp 1774 3185
imp 1770 3186
all 3187
all 3188
imp 1847 1363
imp 1359 3190
imp 2743 3191
imp 417 3192
imp 1883 3193
all 3194
all 3195
all 3196
spec 1372 127 1978
spec 3197 112 3198
spec 3189 17 3199
spec 3178 5 3200
spec 3172 1 3201
mp 1276 3202 1978
spec 3065 1 3066
spec 3064 112 3204
imp 1464 302
imp 1611 302
all 3207
spec 1258 127 1978
spec 3062 127 3067
mp 3056 3210 3069
mp 1276 3211 1978
mp 1263 3209 3212
spec 3208 5 3213
spec 3206 1 3214
mp 1151 3215 1978
mp 302 3205 3216
mp 421 3217 1978
mp 417 3203 3218
mp 1355 3219 1978
mp 1359 3220 1978
mp 1151 3221 1978
mp 1363 3163 3222
mp 421 3223 1978
mp 3138 3139 3224
intro 3225
mp 3130 3134 3226
intro 3227
intro 3228
intro 3229
intro 3230
gen 3231
gen 3232
gen 3233
gen 3234
gen 3235
mp 1382 3129 3236
intro 3237
+ 975 1
= 3239 17
imp 3240 89
all 3241
imp 3242 89
* 17 576
= 1574 3244
imp 3245 89
all 3246
imp 3247 89
+ 3244 1
= 3249 5
imp 3250 89
all 3251
imp 3252 89
imp 3253 3157
imp 3248 3254
= 1692 17
imp 3256 89
all 3257
imp 3258 89
imp 108 3182
imp 3259 3260
all 3261
* 1 252
spec 125 618 1978
spec 3262 3263 3264
spec 3255 5 3265
mp 1338 3266 1978
= 169 1810
imp 3268 89
all 3269
imp 3270 89
imp 3271 1302
all 3272
all 3273
* 112 747
s 3275
+ 3276 1
s 846
* 3278 5
s 3279
= 3277 3280
imp 3281 89
all 3282
imp 3283 89
* 1 3280
+ 3285 3275
= 17 3286
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
imp 3284 3291
imp 3292 89
imp 3293 89
imp 3274 3294
imp 3295 89
imp 3296 89
imp 232 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
= 1334 127
imp 3306 89
all 3307
imp 3308 89
= 169 2385
imp 3310 89
all 3311
imp 3312 89
imp 3313 1555
all 3314
all 3315
* 127 780
s 3317
+ 3318 1
s 1691
* 3320 5
s 3321
= 3319 3322
imp 3323 89
all 3324
imp 3325 89
* 1 3322
+ 3327 3317
= 17 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 3326 3333
imp 3334 89
imp 3335 89
imp 3316 3336
imp 3337 89
imp 3338 89
imp 232 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 1569 3253
imp 3347 3348
imp 3309 3349
imp 1774 3350
= 1574 252
imp 3352 89
all 3353
imp 3354 89
s 1286
= 169 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 1672
all 3361
all 3362
s 1810
* 3364 5
s 3365
= 619 3366
imp 3367 89
all 3368
imp 3369 89
* 1 3366
+ 3371 127
= 17 3372
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
imp 3370 3377
imp 3378 89
imp 3379 89
imp 3363 3380
imp 3381 89
imp 3382 89
imp 232 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 2295 108
imp 3391 3392
imp 3355 3393
imp 2378 3394
all 3395
= 1692 112
imp 3397 89
all 3398
imp 3399 89
s 1539
= 169 3401
imp 3402 89
all 3403
imp 3404 89
imp 3405 1791
all 3406
all 3407
s 2385
* 3409 5
s 3410
= 619 3411
imp 3412 89
all 3413
imp 3414 89
* 1 3411
+ 3416 127
= 17 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
imp 3415 3422
imp 3423 89
imp 3424 89
imp 3408 3425
imp 3426 89
imp 3427 89
imp 232 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 3020
imp 3400 3437
imp 2991 3438
all 3439
all 3440
spec 3047 356 3048
spec 3441 17 3442
spec 3396 3263 3443
spec 3351 5 3444
mp 1655 3445 3071
mp 3167 3446 1978
* 112 780
s 3448
+ 3449 1
= 3450 3322
imp 3451 89
all 3452
imp 3453 89
+ 3327 3448
= 17 3455
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 3454 3460
imp 3461 89
imp 3462 89
imp 3316 3463
imp 3464 89
imp 3465 89
imp 232 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 2639 3474
imp 850 1672
all 3476
all 3477
* 112 1286
s 3479
+ 3480 1
= 3481 859
imp 3482 89
all 3483
imp 3484 89
+ 864 3479
= 17 3486
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
imp 3485 3491
imp 3492 89
imp 3493 89
imp 3478 3494
imp 3495 89
imp 3496 89
imp 232 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 1729 3505
all 3506
spec 887 252 1978
spec 3507 112 3508
spec 3475 1 3509
mp 1329 3510 1978
mp 3305 3447 3511
mp 2922 3512 1978
mp 3243 3267 3513
intro 3514
mp 1338 3515 3084
intro 3516
mp 1333 3517 3092
intro 3518
mp 1341 3519 3100
intro 3520
mp 1329 3521 3108
intro 3522
mp 1344 3523 1978
mp 3143 1978 3524
intro 3525
gen 3526
mp 1346 2901 3527
intro 3528
dne 3529
intro 3530
intro 3531
intro 3532
intro 3533
intro 3534
gen 3535
gen 3536
gen 3537
gen 3538
gen 3539
mp 1373 3238 3540
intro 3541
= 311 5
imp 3543 89
all 3544
imp 3545 89
imp 192 121
imp 3546 3547
spec 973 5 1978
spec 3548 1 3549
imp 2070 1302
all 3551
all 3552
= 1334 2075
imp 3554 89
all 3555
imp 3556 89
+ 2080 252
= 17 3558
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
imp 3557 3563
imp 3564 89
imp 3565 89
imp 3553 3566
imp 3567 89
imp 3568 89
imp 232 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 1329 3546
imp 3577 3578
imp 1526 3579
imp 2322 1555
all 3581
all 3582
imp 3583 3008
imp 3584 89
imp 3585 89
imp 232 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 2639 970
imp 3594 3595
imp 1639 3596
all 3597
= 169 1539
imp 3599 89
all 3600
imp 3601 89
imp 3602 1672
all 3603
all 3604
* 2385 5
s 3606
= 619 3607
imp 3608 89
all 3609
imp 3610 89
* 1 3607
+ 3612 127
= 17 3613
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 3611 3618
imp 3619 89
imp 3620 89
imp 3605 3621
imp 3622 89
imp 3623 89
imp 232 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 1686 970
imp 3632 3633
imp 1758 3634
all 3635
all 3636
imp 2700 1221
imp 3638 89
imp 3639 89
imp 232 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 1805 970
imp 3648 3649
imp 132 3650
all 3651
all 3652
all 3653
spec 1253 127 1978
spec 3654 112 3655
spec 3637 17 3656
spec 3598 5 3657
spec 3580 1 3658
mp 132 3659 1978
mp 1232 3660 1978
mp 1246 3661 1978
mp 970 3550 3662
imp 302 2433
spec 189 0 1978
spec 3664 1 3665
imp 1329 302
mp 1263 3209 1978
spec 3208 17 3668
spec 3667 1 3669
mp 1246 3670 1978
mp 302 3666 3671
subst 2773 1 0 1978 2848
mp 2432 3672 3673
intro 3674
mp 192 3663 3675
intro 3676
intro 3677
intro 3678
intro 3679
gen 3680
gen 3681
gen 3682
gen 3683
gen 3684
mp 1272 3542 3685
intro 3686
imp 1045 302
all 3688
imp 1256 3689
all 3690
imp 1017 302
all 3692
ind 1256
imp 236 830
all 3695
all 3696
imp 3697 1006
imp 3698 89
imp 3699 89
imp 232 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 1018
spec 1020 5 1978
spec 3709 1 3710
mp 1017 3711 1978
subst 2773 1 51 3712 2848
spec 92 51 1978
subst 302 51 1 3713 3714
intro 3715
gen 3716
mp 3693 3694 3717
= 169 1691
imp 3719 89
all 3720
imp 3721 89
imp 3722 924
all 3723
all 3724
s 620
* 3726 5
s 3727
= 722 3728
imp 3729 89
all 3730
imp 3731 89
* 1 3728
+ 3733 112
= 17 3734
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 3732 3739
imp 3740 89
imp 3741 89
imp 3725 3742
imp 3743 89
imp 3744 89
imp 232 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 1205 1318
imp 3754 89
imp 3755 89
imp 232 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
* 1 127
= 5 3765
imp 3766 89
imp 3764 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3753 3772
imp 850 1137
all 3774
all 3775
imp 3776 1034
imp 3777 89
imp 3778 89
imp 232 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
= 5 3263
imp 3788 89
imp 1464 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3787 3794
all 3795
spec 1090 17 1978
spec 3796 5 3797
spec 3773 1 3798
mp 1045 3799 1978
mp 1081 1978 1978
intro 3801
intro 3802
mp 1083 1978 3803
intro 3804
dne 3805
subst 2462 5 1080 3806 2508
spec 309 1 1978
spec 308 112 3808
imp 3764 302
spec 3810 1 1978
mp 1079 1978 1978
intro 3812
intro 3813
mp 1083 1978 3814
intro 3815
dne 3816
mp 1079 3811 3817
mp 302 3809 3818
mp 417 3819 1978
subst 302 1080 5 3807 3820
mp 298 1978 3821
intro 3822
gen 3823
mp 1086 3800 3824
intro 3825
dne 3826
intro 3827
gen 3828
intro 3829
gen 3830
mp 3691 3718 3831
intro 3832
gen 3833
mp 1259 3687 3834
intro 3835
imp 1729 89
all 3837
imp 3838 89
spec 892 252 1978
spec 3839 1 3840
* 127 1
= 3842 112
imp 3843 89
all 3844
imp 3845 89
* 252 1
= 3847 5
imp 3848 89
all 3849
imp 3850 89
imp 2628 3566
imp 3852 89
imp 3853 89
imp 232 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
* 569 112
s 3863
+ 3864 1
= 3865 2075
imp 3866 89
all 3867
imp 3868 89
+ 2080 3863
= 17 3870
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
imp 3869 3875
imp 3876 89
imp 3877 89
imp 2628 3878
imp 3879 89
imp 3880 89
imp 232 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
* 576 127
s 3890
+ 3891 1
= 3892 2327
imp 3893 89
all 3894
imp 3895 89
+ 2332 3890
= 17 3897
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
imp 3896 3902
imp 3903 89
imp 3904 89
imp 2666 3905
imp 3906 89
imp 3907 89
imp 232 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
* 127 5
= 3917 1
imp 2677 3918
imp 3916 3919
imp 3602 1791
all 3921
all 3922
imp 3923 3621
imp 3924 89
imp 3925 89
imp 232 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
= 722 3607
imp 3935 89
all 3936
imp 3937 89
+ 3612 112
= 17 3939
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3938 3944
imp 3945 89
imp 3946 89
imp 3923 3947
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
imp 3958 104
imp 3934 3959
all 3960
imp 1903 1104
imp 3962 89
imp 3963 89
imp 232 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 1914 104
imp 3972 3973
all 3974
all 3975
spec 1120 569 1978
spec 3976 127 3977
spec 3961 311 3978
spec 3920 17 3979
imp 568 1672
all 3981
all 3982
= 3892 2809
imp 3984 89
all 3985
imp 3986 89
+ 2814 3890
= 17 3988
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 3987 3993
imp 3994 89
imp 3995 89
imp 3983 3996
imp 3997 89
imp 3998 89
imp 232 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
+ 1539 576
= 169 4008
imp 4009 89
all 4010
imp 4011 89
imp 4012 1672
all 4013
all 4014
* 576 112
s 4016
+ 4017 1
+ 780 252
s 4019
* 4020 5
s 4021
= 4018 4022
imp 4023 89
all 4024
imp 4025 89
* 1 4022
+ 4027 4016
= 17 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 4026 4033
imp 4034 89
imp 4035 89
imp 4015 4036
imp 4037 89
imp 4038 89
imp 232 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 1686 4047
+ 1656 569
= 169 4049
imp 4050 89
all 4051
imp 4052 89
imp 4053 1791
all 4054
all 4055
* 747 112
s 4057
+ 4058 1
+ 1286 127
s 4060
* 4061 5
s 4062
= 4059 4063
imp 4064 89
all 4065
imp 4066 89
* 1 4063
+ 4068 4057
= 17 4069
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 4067 4074
imp 4075 89
imp 4076 89
imp 4056 4077
imp 4078 89
imp 4079 89
imp 232 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 1847 4088
all 4089
= 1574 2327
imp 4091 89
all 4092
imp 4093 89
+ 2332 569
= 17 4095
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 4094 4100
imp 4101 89
imp 4102 89
imp 3583 4103
imp 4104 89
imp 4105 89
imp 232 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 3605 3947
imp 4115 89
imp 4116 89
imp 232 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
+ 1775 569
= 169 4126
imp 4127 89
all 4128
imp 4129 89
imp 4130 1900
all 4131
all 4132
+ 1539 127
s 4134
* 4135 5
s 4136
= 1162 4137
imp 4138 89
all 4139
imp 4140 89
* 1 4137
+ 4142 1160
= 17 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4141 4148
imp 4149 89
imp 4150 89
imp 4133 4151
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
imp 1950 4162
all 4163
all 4164
imp 4125 4165
imp 740 2200
all 4167
all 4168
imp 4169 834
imp 4170 89
imp 4171 89
imp 232 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 1156 2200
all 4181
all 4182
imp 4183 1180
imp 4184 89
imp 4185 89
imp 232 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4180 4194
all 4195
all 4196
imp 1847 4197
all 4198
spec 1197 569 1978
spec 4199 252 4200
spec 4166 112 4201
mp 4114 4202 1978
spec 4090 5 4203
spec 4048 1 4204
mp 1611 4205 1978
subst 4007 532 127 1978 4206
mp 3889 3980 4207
mp 3862 4208 1978
= 311 311
= 3842 3917
imp 4211 89
spec 4212 1 1978
refl 311
law 4214
mp 4210 4213 4215
intro 4216
subst 3851 311 17 4209 4217
mp 3846 1978 4218
intro 4219
gen 4220
mp 2001 3841 4221
intro 4222
dne 4223
mp 315 1978 4224
intro 4225
gen 4226
mp 131 1978 4227
intro 4228
dne 4229
intro 4230
intro 4231
intro 4232
gen 4233
gen 4234
gen 4235
gen 4236
gen 4237
mp 1254 3836 4238
intro 4239
+ 747 846
= 169 4241
imp 4242 89
all 4243
imp 4244 89
imp 4245 1137
all 4246
all 4247
+ 569 618
s 4249
* 4250 5
s 4251
= 1162 4252
imp 4253 89
all 4254
imp 4255 89
* 1 4252
+ 4257 1160
= 17 4258
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
imp 4256 4263
imp 4264 89
imp 4265 89
imp 4248 4266
imp 4267 89
imp 4268 89
imp 232 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 3787 4277
all 4278
imp 1193 4279
all 4280
imp 236 924
all 4282
all 4283
imp 4284 1006
imp 4285 89
imp 4286 89
imp 232 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
+ 576 0
= 169 4296
imp 4297 89
all 4298
imp 4299 89
imp 4300 924
all 4301
all 4302
* 127 112
s 4304
+ 4305 1
+ 252 0
s 4307
* 4308 5
s 4309
= 4306 4310
imp 4311 89
all 4312
imp 4313 89
* 1 4310
+ 4315 4304
= 17 4316
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
imp 4314 4321
imp 4322 89
imp 4323 89
imp 4303 4324
imp 4325 89
imp 4326 89
imp 232 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4295 4335
all 4336
ind 1193
+ 747 0
= 169 4339
imp 4340 89
all 4341
imp 4342 89
imp 4343 1137
all 4344
all 4345
+ 569 0
s 4347
* 4348 5
s 4349
= 722 4350
imp 4351 89
all 4352
imp 4353 89
* 1 4350
+ 4355 112
= 17 4356
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
imp 4354 4361
imp 4362 89
imp 4363 89
imp 4346 4364
imp 4365 89
imp 4366 89
imp 232 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
= 1 69
= 70 17
imp 2787 1018
spec 1020 112 1978
spec 4378 1 4379
mp 4295 4380 1978
subst 2773 1 51 4381 2848
spec 53 5 1978
subst 4377 51 1 4382 4383
refl 59
law 4385
subst 4376 59 5 4384 4386
imp 568 1137
all 4388
all 4389
= 1334 2809
imp 4391 89
all 4392
imp 4393 89
+ 2814 252
= 17 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4394 4400
imp 4401 89
imp 4402 89
imp 4390 4403
imp 4404 89
imp 4405 89
imp 232 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
+ 17 0
+ 112 0
= 1 4416
add0 17
law 4418
refl 4415
law 4420
subst 4417 4415 17 4419 4421
subst 4414 17 4415 4422 1978
subst 4375 5 59 4387 4423
intro 4424
gen 4425
mp 4337 4338 4426
imp 3722 1302
all 4428
all 4429
imp 4430 3742
imp 4431 89
imp 4432 89
imp 232 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
* 1 569
= 5 4442
imp 4443 89
imp 1569 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4441 4449
imp 850 1555
all 4451
all 4452
imp 4453 1034
imp 4454 89
imp 4455 89
imp 232 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
* 1 576
= 5 4465
imp 4466 89
imp 1686 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4464 4472
all 4473
spec 1090 127 1978
spec 4474 5 4475
spec 4450 1 4476
mp 3787 4477 1978
+ 780 1691
= 169 4479
imp 4480 89
all 4481
imp 4482 89
imp 4483 1302
all 4484
all 4485
* 569 127
s 4487
+ 4488 1
+ 576 620
s 4490
* 4491 5
s 4492
= 4489 4493
imp 4494 89
all 4495
imp 4496 89
* 1 4493
+ 4498 4487
= 17 4499
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
imp 4497 4504
imp 4505 89
imp 4506 89
imp 4486 4507
imp 4508 89
imp 4509 89
imp 232 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
+ 1286 1810
= 169 4519
imp 4520 89
all 4521
imp 4522 89
imp 4523 1555
all 4524
all 4525
s 4241
* 4527 5
s 4528
= 722 4529
imp 4530 89
all 4531
imp 4532 89
* 1 4529
+ 4534 112
= 17 4535
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
imp 4533 4540
imp 4541 89
imp 4542 89
imp 4526 4543
imp 4544 89
imp 4545 89
imp 232 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
* 311 252
* 3917 569
= 4556 1
* 112 3263
* 127 975
= 4559 3842
subst 2462 5 3263 1978 2508
refl 4558
law 4562
subst 4560 3263 5 4561 4563
* 1 854
= 1 4559
= 4559 1
* 1080 252
* 939 1
* 5 3842
= 4569 4570
spec 86 1 1978
spec 85 112 4572
spec 4571 252 4573
= 4556 4442
= 3842 3765
spec 66 112 1978
spec 4576 1 4577
refl 4555
law 4579
subst 4575 311 1080 4578 4580
= 1 4556
* 3917 1
* 127 59
= 4583 4584
* 252 5
* 4586 1
* 252 59
= 4587 4588
all 4589
spec 86 112 1978
spec 4590 1 4591
spec 4585 252 4592
subst 4582 4555 4558 4593 4580
subst 4567 4555 4568 4581 4594
subst 4567 4568 4565 4574 4595
subst 4566 4558 4565 4596 4563
subst 4557 4568 4565 4574 4581
subst 4557 4565 4558 4597 4598
subst 4557 4558 148 4564 4599
imp 568 1555
all 4601
all 4602
* 3890 780
s 4604
+ 4605 1
= 4606 2809
imp 4607 89
all 4608
imp 4609 89
+ 2814 4604
= 17 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4610 4616
imp 4617 89
imp 4618 89
imp 4603 4619
imp 4620 89
imp 4621 89
imp 232 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
s 133
+ 127 168
+ 252 112
s 4633
= 4634 1
+ 17 127
+ 51 4636
+ 252 356
= 1 4638
= 4638 1
+ 51 17
+ 127 4641
+ 51 112
+ 252 4643
= 4644 1
+ 51 133
+ 51 4633
= 4647 289
+ 1 252
= 1277 4649
spec 15 127 1978
spec 4650 17 4651
refl 4646
law 4653
subst 4648 133 4636 4652 4654
+ 252 289
+ 51 1277
= 4656 4657
+ 569 8
+ 5 1527
= 4659 4660
all 4661
spec 34 127 1978
spec 4662 51 4663
spec 4658 17 4664
subst 4645 4646 4637 4655 4665
= 4638 1277
= 356 1
+ 17 51
+ 1 112
= 113 4670
spec 15 17 1978
spec 4671 51 4672
+ 112 51
= 1 4674
= 4674 1
s 4415
s 4416
= 4678 193
refl 4677
law 4680
subst 4679 4415 17 4419 4681
addS 17 0
law 4683
subst 4676 4677 168 4682 4684
refl 4669
law 4686
subst 4675 4669 168 4685 4687
subst 4668 4669 4641 4673 4688
refl 4632
law 4690
subst 4667 168 4641 4689 4691
subst 4640 4642 4637 4666 4692
subst 4639 4632 4637 4693 4691
+ 4636 51
+ 112 252
+ 4696 51
= 4697 1
+ 51 127
+ 17 4699
+ 112 289
+ 51 113
= 4701 4702
+ 127 8
+ 5 128
= 4704 4705
all 4706
spec 34 17 1978
spec 4707 51 4708
spec 4703 127 4709
+ 127 51
+ 17 4711
+ 252 51
+ 112 4713
= 4714 113
spec 4650 51 4651
refl 4712
law 4717
subst 4715 4711 4699 4716 4718
+ 4696 1
+ 112 1277
= 4720 4721
+ 127 5
+ 4723 1
= 4724 4704
all 4725
spec 23 17 1978
spec 4726 127 4727
spec 4722 51 4728
subst 4698 4712 4700 4719 4729
subst 4698 4700 4637 4710 4730
s 4636
= 1 4697
+ 4636 0
s 4734
+ 4696 0
s 4736
= 4737 193
add0 4636
law 4739
refl 4735
law 4741
subst 4738 4734 4636 4740 4742
addS 4636 0
law 4744
subst 4698 4735 4732 4743 4745
refl 4695
law 4747
subst 4733 4695 4732 4746 4748
= 4634 193
refl 4631
law 4751
subst 4750 133 4636 4652 4752
subst 4635 4732 4695 4749 4753
subst 4635 4695 4637 4731 4754
subst 4635 4637 4632 4694 4755
+ 780 576
= 169 4757
imp 4758 89
all 4759
imp 4760 89
imp 4761 1302
all 4762
all 4763
+ 576 252
s 4765
* 4766 5
s 4767
= 3865 4768
imp 4769 89
all 4770
imp 4771 89
* 1 4768
+ 4773 3863
= 17 4774
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
imp 4772 4779
imp 4780 89
imp 4781 89
imp 4764 4782
imp 4783 89
imp 4784 89
imp 232 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
+ 1286 747
= 169 4794
imp 4795 89
all 4796
imp 4797 89
imp 4798 1555
all 4799
all 4800
s 1152
* 4802 5
s 4803
= 722 4804
imp 4805 89
all 4806
imp 4807 89
* 1 4804
+ 4809 112
= 17 4810
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
imp 4808 4815
imp 4816 89
imp 4817 89
imp 4801 4818
imp 4819 89
imp 4820 89
imp 232 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
s 4794
= 169 4830
imp 4831 89
all 4832
imp 4833 89
imp 4834 1555
all 4835
all 4836
s 4802
* 4838 5
s 4839
= 3450 4840
imp 4841 89
all 4842
imp 4843 89
* 1 4840
+ 4845 3448
= 17 4846
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
imp 4844 4851
imp 4852 89
imp 4853 89
imp 4837 4854
imp 4855 89
imp 4856 89
imp 232 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4829 4865
spec 3507 133 3508
spec 4866 311 4867
= 4018 4804
imp 4869 89
all 4870
imp 4871 89
+ 4809 4016
= 17 4873
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 4872 4878
imp 4879 89
imp 4880 89
imp 4801 4881
imp 4882 89
imp 4883 89
imp 232 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 1569 4892
spec 4893 1 1978
mp 1464 4894 1978
mp 4793 4868 4895
subst 4630 4631 4632 4756 4896
subst 4554 4555 148 4600 4897
intro 4898
mp 3788 1978 1978
intro 4900
intro 4901
mp 3790 1978 4902
intro 4903
dne 4904
mp 3788 4899 4905
intro 4906
mp 1464 1978 1978
intro 4908
intro 4909
mp 3790 1978 4910
intro 4911
dne 4912
mp 1464 4907 4913
intro 4914
mp 3791 4915 1978
mp 4518 1978 4916
intro 4917
gen 4918
mp 3793 4478 4919
intro 4920
dne 4921
intro 4922
gen 4923
intro 4924
gen 4925
mp 4281 4427 4926
intro 4927
gen 4928
gen 4929
gen 4930
mp 1198 4240 4931
intro 4932
= 619 3728
imp 4934 89
all 4935
imp 4936 89
+ 3733 127
= 17 4938
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
imp 4937 4943
imp 4944 89
imp 4945 89
imp 3725 4946
imp 4947 89
imp 4948 89
imp 232 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 3753 104
imp 4957 4958
all 4959
all 4960
imp 1119 4961
all 4962
= 619 219
imp 4964 89
all 4965
imp 4966 89
+ 224 127
= 17 4968
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
imp 4967 4973
imp 4974 89
imp 4975 89
imp 3697 4976
imp 4977 89
imp 4978 89
imp 232 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 3708 104
imp 4987 4988
all 4989
all 4990
ind 1119
= 17 1
imp 4295 1018
spec 1020 17 1978
spec 4994 1 4995
mp 3708 4996 1978
subst 2773 1 51 4997 2848
spec 4994 5 4995
mp 4987 4999 1978
subst 4993 51 1 4998 5000
intro 5001
intro 5002
gen 5003
gen 5004
mp 4991 4992 5005
= 17 3765
imp 5007 89
imp 3764 5008
imp 5009 89
imp 5010 89
all 5011
imp 3271 1137
all 5013
all 5014
= 722 3280
imp 5016 89
all 5017
imp 5018 89
+ 3285 112
= 17 5020
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
imp 5019 5025
imp 5026 89
imp 5027 89
imp 5015 5028
imp 5029 89
imp 5030 89
imp 232 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 3553 2089
imp 5040 89
imp 5041 89
imp 232 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
imp 5050 3789
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5039 5055
imp 850 1302
all 5057
all 5058
imp 5059 1034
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
imp 2019 4444
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5070 5075
all 5076
spec 1090 112 1978
spec 5077 17 5078
spec 5056 5 5079
mp 4957 5080 1978
= 17 3263
imp 5082 89
imp 5050 5083
imp 5084 89
imp 5085 89
all 5086
= 619 3280
imp 5088 89
all 5089
imp 5090 89
+ 3285 127
= 17 5092
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
imp 5091 5097
imp 5098 89
imp 5099 89
imp 5015 5100
imp 5101 89
imp 5102 89
imp 232 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 3313 1302
all 5112
all 5113
= 722 3322
imp 5115 89
all 5116
imp 5117 89
+ 3327 112
= 17 5119
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 5118 5124
imp 5125 89
imp 5126 89
imp 5114 5127
imp 5128 89
imp 5129 89
imp 232 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 3583 2341
imp 5139 89
imp 5140 89
imp 232 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 4444
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5138 5154
spec 4474 112 4475
spec 5155 5 5156
mp 5111 5157 1978
= 112 17
= 127 1
* 17 569
= 5161 1
= 1 112
mp 5082 1978 1978
intro 5164
intro 5165
mp 5084 1978 5166
intro 5167
dne 5168
refl 17
law 5170
subst 5163 17 3263 5169 5171
= 5161 4442
imp 3553 2971
imp 5174 89
imp 5175 89
imp 232 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
= 1334 2327
imp 5185 89
all 5186
imp 5187 89
+ 2332 252
= 17 5189
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 5188 5194
imp 5195 89
imp 5196 89
imp 3583 5197
imp 5198 89
imp 5199 89
imp 232 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 5149 4993
imp 5208 5209
imp 4125 104
imp 3632 5211
all 5212
spec 5213 5 1978
spec 5210 1 5214
= 112 253
imp 5216 89
imp 5184 5217
mp 5184 1978 1978
intro 5219
intro 5220
mp 5218 1978 5221
intro 5222
dne 5223
mp 5184 5215 5224
mp 5050 1978 1978
intro 5226
intro 5227
mp 5084 1978 5228
intro 5229
dne 5230
mp 5050 5225 5231
refl 253
law 5233
subst 5173 5 1 5232 5234
subst 5162 3263 17 5172 5235
mp 5216 1978 1978
intro 5237
intro 5238
mp 5218 1978 5239
intro 5240
dne 5241
subst 5160 253 17 5236 5242
mp 5159 1978 5243
intro 5244
gen 5245
mp 5087 5158 5246
intro 5247
dne 5248
mp 37 1978 5249
intro 5250
gen 5251
mp 5012 5081 5252
intro 5253
dne 5254
intro 5255
intro 5256
gen 5257
gen 5258
intro 5259
gen 5260
mp 4963 5006 5261
gen 5262
mp 1121 4933 5263
intro 5264
imp 5012 89
= 112 3263
imp 5267 89
imp 5050 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
* 620 17
s 5274
= 7 5275
imp 5276 89
all 5277
imp 5278 89
* 1 5275
+ 5280 5
= 112 5281
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
imp 5279 5286
imp 5287 89
imp 5288 89
all 5289
= 252 244
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
imp 242 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
all 5300
spec 393 5 1978
spec 5301 1 5302
spec 391 112 5303
= 127 4442
imp 5305 89
imp 5149 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
spec 5309 1 1978
= 127 225
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 223 5317
imp 5318 89
= 569 244
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
imp 242 5324
imp 5325 89
= 569 1129
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 1128 5331
imp 5332 89
imp 5326 5333
imp 1202 5334
all 5335
all 5336
= 169 1207
imp 5338 89
all 5339
imp 5340 89
+ 1212 17
= 127 5342
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 5341 5347
imp 5348 89
imp 5349 89
imp 5337 5350
imp 5351 89
imp 5352 89
imp 5319 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
spec 5048 17 1978
* 51 17
s 5360
= 217 5361
imp 5362 89
all 5363
imp 5364 89
* 1 5361
+ 5366 51
= 112 5367
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 5365 5372
imp 5373 89
* 256 127
s 5375
= 911 5376
imp 5377 89
all 5378
imp 5379 89
* 1 5376
+ 5381 909
= 252 5382
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
imp 5380 5387
imp 5388 89
imp 804 5389
imp 1049 5390
all 5391
all 5392
imp 5393 5289
imp 5394 89
imp 5395 89
imp 5374 5396
imp 5397 89
spec 5356 5 1978
mp 5374 1978 1978
= 722 1810
imp 5401 89
all 5402
imp 5403 89
= 7 441
imp 5405 89
all 5406
imp 5407 89
* 1 441
+ 5409 5
= 569 5410
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
imp 5408 5415
imp 5416 89
s 356
* 5418 252
s 5419
= 1124 5420
imp 5421 89
all 5422
imp 5423 89
* 1 5420
+ 5425 1122
= 569 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
imp 5424 5431
imp 5432 89
imp 5417 5433
imp 5404 5434
* 256 569
s 5436
= 1289 5437
imp 5438 89
all 5439
imp 5440 89
* 1 5437
+ 5442 1287
= 576 5443
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
imp 5441 5448
imp 5449 89
imp 585 5450
imp 3313 5451
all 5452
spec 5453 5 1978
spec 5435 1 5454
= 1640 1691
imp 5456 89
all 5457
imp 5458 89
= 722 747
imp 5460 89
all 5461
imp 5462 89
= 1759 5
imp 5464 89
all 5465
imp 5466 89
= 722 5
imp 5468 89
all 5469
imp 5470 89
imp 5467 5471
imp 5463 5472
= 619 17
imp 5474 89
all 5475
imp 5476 89
imp 108 1363
imp 5477 5478
all 5479
spec 125 6 1978
spec 5480 569 5481
spec 5473 846 5482
mp 1049 5483 1978
spec 102 569 1978
mp 5459 5484 5485
mp 3722 5455 5486
mp 804 5487 1978
intro 5488
intro 5489
gen 5490
gen 5491
mp 5393 1978 5492
mp 5288 5493 1978
intro 5494
mp 5395 5400 5495
intro 5496
mp 5398 5399 5497
intro 5498
mp 5358 5359 5499
intro 5500
mp 5050 1978 5501
* 3726 17
s 5503
= 977 5504
imp 5505 89
all 5506
imp 5507 89
* 1 5504
+ 5509 975
= 112 5510
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
imp 5508 5515
imp 5516 89
= 619 5504
imp 5518 89
all 5519
imp 5520 89
+ 5509 127
= 112 5522
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
imp 5521 5527
imp 5528 89
* 3278 112
s 5530
= 1334 5531
imp 5532 89
all 5533
imp 5534 89
* 1 5531
+ 5536 252
= 127 5537
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 5535 5542
imp 5543 89
= 7 5531
imp 5545 89
all 5546
imp 5547 89
+ 5536 5
= 127 5549
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 5548 5554
imp 5555 89
imp 5556 5160
imp 5544 5557
* 3320 127
s 5559
= 169 5560
imp 5561 89
all 5562
imp 5563 89
* 1 5560
+ 5565 17
= 252 5566
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
imp 5564 5571
imp 5572 89
= 7 5560
imp 5574 89
all 5575
imp 5576 89
+ 5565 5
= 252 5578
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
imp 5577 5583
imp 5584 89
imp 5585 104
imp 5573 5586
all 5587
= 169 441
imp 5589 89
all 5590
imp 5591 89
+ 5409 17
= 569 5593
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
imp 5592 5598
imp 5599 89
imp 5417 104
imp 5600 5601
all 5602
all 5603
= 576 519
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 517 5609
imp 5610 89
= 576 674
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
imp 673 5616
imp 5617 89
imp 5618 104
imp 5611 5619
all 5620
all 5621
all 5622
spec 687 17 1978
spec 5623 5 5624
spec 5604 618 5625
spec 5588 112 5626
spec 5558 3263 5627
mp 5529 5628 1978
= 1334 620
imp 5630 89
all 5631
imp 5632 89
= 1574 846
imp 5634 89
all 5635
imp 5636 89
* 846 112
s 5638
= 7 5639
imp 5640 89
all 5641
imp 5642 89
* 1 5639
+ 5644 5
= 127 5645
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
imp 5643 5650
imp 5651 89
= 817 5531
imp 5653 89
all 5654
imp 5655 89
+ 5536 815
= 127 5657
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
imp 5656 5662
imp 5663 89
imp 5652 5664
imp 5637 5665
imp 3722 5390
all 5667
spec 5668 127 1978
spec 5666 1 5669
spec 92 618 1978
mp 5633 5670 5671
mp 5288 5672 1978
mp 5517 5629 5673
mp 5267 5502 5674
intro 5675
mp 5270 5312 5676
intro 5677
mp 5311 1978 5678
intro 5679
gen 5680
mp 5290 5304 5681
intro 5682
dne 5683
intro 5684
mp 1033 1978 1978
intro 5686
intro 5687
mp 1035 1978 5688
intro 5689
dne 5690
mp 1033 5685 5691
intro 5692
mp 853 1978 1978
intro 5694
intro 5695
mp 1035 1978 5696
intro 5697
dne 5698
mp 853 5693 5699
intro 5700
mp 1036 1978 1978
intro 5702
intro 5703
mp 1038 1978 5704
intro 5705
dne 5706
mp 1036 5701 5707
intro 5708
mp 232 1978 1978
intro 5710
intro 5711
mp 1038 1978 5712
intro 5713
dne 5714
mp 232 5709 5715
intro 5716
mp 1039 5717 1978
mp 5273 1978 5718
intro 5719
gen 5720
mp 1041 1978 5721
intro 5722
dne 5723
mp 5266 1978 5724
intro 5725
gen 5726
mp 1044 1978 5727
intro 5728
dne 5729
intro 5730
gen 5731
gen 5732
gen 5733
mp 1091 5265 5734
intro 5735
= 5 51
= 17 51
= 619 5361
imp 5739 89
all 5740
imp 5741 89
+ 5366 127
= 112 5743
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
imp 5742 5748
imp 5749 89
= 7 5361
imp 5751 89
all 5752
imp 5753 89
+ 5366 5
= 112 5755
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 5754 5760
imp 5761 89
= 112 1
imp 5762 5763
imp 5750 5764
* 51 112
s 5766
= 169 5767
imp 5768 89
all 5769
imp 5770 89
* 1 5767
+ 5772 17
= 127 5773
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
imp 5771 5778
imp 5779 89
= 7 5767
imp 5781 89
all 5782
imp 5783 89
+ 5772 5
= 127 5785
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
imp 5784 5790
imp 5791 89
imp 5792 104
imp 5780 5793
all 5794
= 569 519
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
imp 517 5800
imp 5801 89
= 569 674
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
imp 673 5807
imp 5808 89
imp 5809 104
imp 5802 5810
all 5811
all 5812
all 5813
spec 687 5 1978
spec 5814 1 5815
spec 685 0 5816
spec 5795 17 5817
spec 5765 51 5818
mp 1005 5819 1978
mp 232 5820 1978
intro 5821
mp 1005 1978 1978
intro 5823
intro 5824
mp 1007 1978 5825
intro 5826
dne 5827
mp 1005 5822 5828
intro 5829
mp 993 1978 1978
intro 5831
intro 5832
mp 1007 1978 5833
intro 5834
dne 5835
mp 993 5830 5836
intro 5837
mp 1008 1978 1978
intro 5839
intro 5840
mp 1010 1978 5841
intro 5842
dne 5843
mp 1008 5838 5844
intro 5845
mp 1010 1978 5712
intro 5847
dne 5848
mp 232 5846 5849
intro 5850
mp 1011 5851 1978
mp 5738 1978 5852
intro 5853
gen 5854
mp 1013 1978 5855
intro 5856
dne 5857
mp 5737 1978 5858
intro 5859
gen 5860
mp 1016 1978 5861
intro 5862
dne 5863
intro 5864
gen 5865
gen 5866
mp 1021 5736 5867
intro 5868
+ 148 1
= 5870 17
imp 5871 89
all 5872
imp 5873 89
= 113 148
imp 5875 89
all 5876
imp 5877 89
= 128 146
imp 5879 89
all 5880
imp 5881 89
= 147 5
imp 5883 89
all 5884
imp 5885 89
imp 5886 692
imp 5882 5887
= 1277 17
imp 5889 89
all 5890
imp 5891 89
= 1277 5
imp 5893 89
all 5894
imp 5895 89
imp 108 5896
imp 5892 5897
all 5898
spec 125 17 1978
spec 5899 70 5900
spec 5888 5 5901
= 128 3917
imp 5903 89
all 5904
imp 5905 89
imp 302 5906
spec 332 17 1978
spec 5907 1 5908
spec 2435 1 2436
mp 97 5910 2510
subst 191 0 1 1978 2441
mp 191 1978 5912
intro 5913
mp 2433 5911 5914
mp 302 5909 5915
mp 5878 5902 5916
= 148 1
imp 5918 5886
spec 110 70 1978
spec 5919 5 5920
mp 967 5921 1978
mp 5874 5917 5922
intro 5923
* 17 0
mul0 17
law 5926
= 148 311
refl 70
law 5929
subst 5928 1 0 1978 5930
subst 5918 5925 0 5927 5931
= 1 148
subst 5933 70 5 1978 5930
subst 4993 70 0 5932 5934
mp 907 1978 5935
intro 5936
mp 192 5924 5937
mp 117 1978 5938
intro 5939
gen 5940
mp 969 1978 5941
intro 5942
dne 5943
intro 5944
intro 5945
gen 5946
gen 5947
mp 974 5869 5948
intro 5949
mp 957 1978 1978
intro 5951
intro 5952
mp 959 1978 5953
intro 5954
dne 5955
mp 954 1978 1978
intro 5957
intro 5958
mp 956 5956 5959
intro 5960
dne 5961
mp 901 5962 1978
mp 298 5963 1978
intro 5964
intro 5965
intro 5966
gen 5967
gen 5968
gen 5969
mp 966 5950 5970
intro 5971
imp 204 89
spec 616 1 1978
spec 615 5 5974
mp 5973 5975 1978
mp 186 1978 5976
intro 5977
dne 5978
intro 5979
gen 5980
gen 5981
mp 897 5972 5982
intro 5983
imp 1045 89
all 5985
imp 5986 89
imp 891 5987
all 5988
imp 1017 89
all 5990
imp 5991 89
ind 891
spec 5990 51 1978
spec 287 1 1978
mp 287 5994 5995
intro 5996
mp 5992 5993 5997
imp 3753 89
all 5999
imp 6000 89
* 1 17
spec 5999 6002 1978
* 112 569
s 6004
+ 6005 1
= 6006 3728
imp 6007 89
all 6008
imp 6009 89
+ 3733 6004
= 17 6011
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
imp 6010 6016
imp 6017 89
imp 6018 89
imp 3725 6019
imp 6020 89
imp 6021 89
imp 232 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 1079 6030
* 112 576
s 6032
+ 6033 1
= 6034 859
imp 6035 89
all 6036
imp 6037 89
+ 864 6032
= 17 6039
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
imp 6038 6044
imp 6045 89
imp 6046 89
imp 3776 6047
imp 6048 89
imp 6049 89
imp 232 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 1151 6058
all 6059
spec 887 17 1978
spec 6060 5 6061
spec 6031 1 6062
mp 845 6063 1978
mp 884 6003 6064
intro 6065
mp 6001 1978 6066
intro 6067
gen 6068
mp 890 1978 6069
intro 6070
dne 6071
intro 6072
gen 6073
mp 5989 5998 6074
gen 6075
mp 893 5984 6076
intro 6077
* 127 569
s 6079
+ 6080 1
= 6081 3728
imp 6082 89
all 6083
imp 6084 89
+ 3733 6079
= 17 6086
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
imp 6085 6091
imp 6092 89
imp 6093 89
imp 3725 6094
imp 6095 89
imp 6096 89
imp 232 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
* 252 576
s 6106
+ 6107 1
= 6108 3280
imp 6109 89
all 6110
imp 6111 89
+ 3285 6106
= 17 6113
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 6112 6118
imp 6119 89
imp 6120 89
imp 5015 6121
imp 6122 89
imp 6123 89
imp 232 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
= 7 438
imp 6133 89
all 6134
imp 6135 89
* 1 438
+ 6137 5
= 569 6138
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
imp 6136 6143
imp 6144 89
imp 6145 251
imp 3271 6146
all 6147
all 6148
imp 6149 89
imp 6120 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
all 6156
imp 585 251
imp 3313 6158
all 6159
all 6160
imp 6161 89
imp 5126 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
* 17 127
= 780 749
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
imp 746 6176
imp 6177 89
imp 6178 251
imp 740 6179
all 6180
all 6181
imp 6182 89
imp 736 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
all 6191
all 6192
spec 772 5 1978
spec 6193 1 6194
spec 770 356 6195
spec 6170 6171 6196
* 569 747
s 6198
+ 6199 1
= 6200 3322
imp 6201 89
all 6202
imp 6203 89
+ 3327 6198
= 17 6205
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
imp 6204 6210
imp 6211 89
imp 6212 89
imp 5114 6213
imp 6214 89
imp 6215 89
imp 232 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 3360 1555
all 6225
all 6226
* 576 780
s 6228
+ 6229 1
= 6230 3366
imp 6231 89
all 6232
imp 6233 89
+ 3371 6228
= 17 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 6234 6240
imp 6241 89
imp 6242 89
imp 6227 6243
imp 6244 89
imp 6245 89
imp 232 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
= 112 225
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
imp 223 6259
imp 6260 89
= 252 1294
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
imp 1293 6266
imp 6267 89
imp 5297 6268
imp 3313 6269
all 6270
all 6271
= 112 6205
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
imp 6204 6277
imp 6278 89
imp 6279 89
imp 6272 6280
imp 6281 89
imp 6282 89
imp 6261 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
spec 6252 5 1978
spec 6286 1 1978
= 217 5767
imp 6291 89
all 6292
imp 6293 89
+ 5772 51
= 127 6295
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 6294 6300
imp 6301 89
= 289 846
imp 6303 89
all 6304
imp 6305 89
= 289 1691
imp 6307 89
all 6308
imp 6309 89
* 51 127
s 6311
= 7 6312
imp 6313 89
all 6314
imp 6315 89
* 1 6312
+ 6317 5
= 252 6318
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
imp 6316 6323
imp 6324 89
imp 6325 5762
imp 6310 6326
spec 6148 0 1978
spec 6327 51 6328
spec 293 252 1978
mp 6306 6329 6330
mp 6302 6331 1978
mp 232 1978 6332
= 5 576
imp 6334 89
* 256 252
s 6336
= 1124 6337
imp 6338 89
all 6339
imp 6340 89
* 1 6337
+ 6342 1122
= 569 6343
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
imp 6341 6348
imp 6349 89
+ 256 1
= 6351 1810
imp 6352 89
all 6353
imp 6354 89
+ 5418 1
= 6356 2385
imp 6357 89
all 6358
imp 6359 89
* 5418 569
s 6361
= 7 6362
imp 6363 89
all 6364
imp 6365 89
* 1 6362
+ 6367 5
= 576 6368
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
imp 6366 6373
imp 6374 89
* 5418 127
s 6376
= 7 6377
imp 6378 89
all 6379
imp 6380 89
* 1 6377
+ 6382 5
= 252 6383
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
imp 6381 6388
imp 6389 89
imp 6375 6390
imp 6360 6391
* 1 747
imp 756 6145
imp 3360 6394
all 6395
spec 6396 6 1978
spec 6392 6393 6397
= 6356 6
imp 6399 89
all 6400
imp 6401 89
imp 5471 6402
spec 175 6 1978
spec 6403 576 6404
mp 1202 6405 1978
mp 6355 6398 6406
= 722 780
imp 6408 89
all 6409
imp 6410 89
* 356 569
s 6412
= 7 6413
imp 6414 89
all 6415
imp 6416 89
* 1 6413
+ 6418 5
= 576 6419
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
imp 6417 6424
imp 6425 89
= 1289 6362
imp 6427 89
all 6428
imp 6429 89
+ 6367 1287
= 576 6431
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
imp 6430 6436
imp 6437 89
imp 6426 6438
imp 6411 6439
* 256 576
s 6441
= 1542 6442
imp 6443 89
all 6444
imp 6445 89
* 1 6442
+ 6447 1540
= 747 6448
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
imp 6446 6453
imp 6454 89
imp 756 6455
imp 2322 6456
all 6457
spec 6458 5 1978
spec 6440 1 6459
mp 1202 6460 1978
all 6396
imp 3405 790
all 6463
all 6464
= 722 2385
imp 6466 89
all 6467
imp 6468 89
imp 681 6426
imp 6469 6470
imp 6465 6471
s 1656
= 169 6473
imp 6474 89
all 6475
imp 6476 89
* 168 780
s 6478
= 7 6479
imp 6480 89
all 6481
imp 6482 89
* 1 6479
+ 6484 5
= 1286 6485
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 6483 6490
imp 6491 89
imp 6492 756
imp 6477 6493
all 6494
all 6495
imp 6145 756
imp 3360 6497
imp 6496 6498
all 6499
* 168 1286
s 6501
= 7 6502
imp 6503 89
all 6504
imp 6505 89
* 1 6502
+ 6507 5
= 1539 6508
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
imp 6506 6513
imp 6514 89
imp 6515 789
imp 568 6516
all 6517
all 6518
imp 585 789
imp 797 6520
imp 6519 6521
all 6522
all 6523
* 168 1539
s 6525
= 7 6526
imp 6527 89
all 6528
imp 6529 89
* 1 6526
+ 6531 5
= 1656 6532
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
imp 6530 6537
imp 6538 89
= 1286 578
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
imp 575 6544
imp 6545 89
imp 6539 6546
imp 568 6547
all 6548
all 6549
= 747 700
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
imp 698 6555
imp 6556 89
imp 6557 6492
imp 797 6558
imp 6550 6559
all 6560
all 6561
all 6562
* 168 1656
s 6564
= 7 6565
imp 6566 89
all 6567
imp 6568 89
* 1 6565
+ 6570 5
= 1775 6571
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 6569 6576
imp 6577 89
imp 6578 585
imp 568 6579
all 6580
all 6581
imp 804 6515
imp 797 6583
imp 6582 6584
all 6585
all 6586
all 6587
all 6588
= 1884 782
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
imp 779 6594
imp 6595 89
imp 6596 585
imp 568 6597
all 6598
all 6599
= 1656 578
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
imp 575 6605
imp 6606 89
imp 804 6607
imp 797 6608
imp 6600 6609
all 6610
all 6611
all 6612
all 6613
all 6614
spec 813 252 1978
spec 6615 127 6616
spec 6589 112 6617
spec 6563 17 6618
spec 6524 1691 6619
spec 6500 5 6620
spec 6472 1 6621
mp 6462 6622 1978
mp 3271 6623 1978
mp 251 6624 1978
mp 6145 6461 6625
mp 6350 6407 6626
intro 6627
= 25 747
imp 6629 89
all 6630
imp 6631 89
imp 4993 89
imp 6633 5471
imp 121 6634
spec 210 5 1978
spec 6635 576 6636
= 722 6
imp 6638 89
all 6639
imp 6640 89
imp 6641 121
spec 325 5 1978
spec 6642 576 6643
mp 3271 6644 1978
mp 6632 6637 6645
mp 6335 6646 1978
mp 1202 6628 6647
mp 1136 1978 6648
intro 6649
* 17 1286
s 6651
+ 6652 1
s 6
* 6654 127
s 6655
= 6653 6656
imp 6657 89
all 6658
imp 6659 89
* 1 6656
+ 6661 6651
= 252 6662
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
imp 6660 6667
imp 6668 89
subst 2462 5 576 1978 2508
* 3409 127
s 6671
= 1289 6672
imp 6673 89
all 6674
imp 6675 89
* 1 6672
+ 6677 1287
= 252 6678
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
imp 6676 6683
imp 6684 89
* 1810 112
s 6686
= 7 6687
imp 6688 89
all 6689
imp 6690 89
* 1 6687
+ 6692 5
= 127 6693
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
imp 6691 6698
imp 6699 89
= 1692 6687
imp 6701 89
all 6702
imp 6703 89
+ 6692 576
= 127 6705
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
imp 6704 6710
imp 6711 89
* 2385 127
s 6713
= 1811 6714
imp 6715 89
all 6716
imp 6717 89
* 1 6714
+ 6719 747
= 252 6720
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
imp 6718 6725
imp 6726 89
= 7 6714
imp 6728 89
all 6729
imp 6730 89
+ 6719 5
= 252 6732
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
imp 6731 6737
imp 6738 89
= 576 1
imp 6739 6740
imp 6727 6741
* 3356 252
s 6743
= 169 6744
imp 6745 89
all 6746
imp 6747 89
* 1 6744
+ 6749 17
= 569 6750
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 6748 6755
imp 6756 89
= 7 6744
imp 6758 89
all 6759
imp 6760 89
+ 6749 5
= 569 6762
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
imp 6761 6767
imp 6768 89
imp 6769 104
imp 6757 6770
all 6771
= 169 6413
imp 6773 89
all 6774
imp 6775 89
+ 6418 17
= 576 6777
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
imp 6776 6782
imp 6783 89
imp 6426 104
imp 6784 6785
all 6786
all 6787
= 747 519
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
imp 517 6793
imp 6794 89
= 747 674
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
imp 673 6800
imp 6801 89
imp 6802 104
imp 6795 6803
all 6804
all 6805
all 6806
spec 687 112 1978
spec 6807 17 6808
spec 6788 576 6809
spec 6772 569 6810
spec 6742 1 6811
* 1810 252
s 6813
= 1692 6814
imp 6815 89
all 6816
imp 6817 89
* 1 6814
+ 6819 576
= 569 6820
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
imp 6818 6825
imp 6826 89
= 1811 1810
imp 6828 89
all 6829
imp 6830 89
= 2386 2385
imp 6832 89
all 6833
imp 6834 89
* 2385 569
s 6836
= 7 6837
imp 6838 89
all 6839
imp 6840 89
* 1 6837
+ 6842 5
= 576 6843
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
imp 6841 6848
imp 6849 89
imp 6850 6739
imp 6835 6851
spec 6396 576 1978
spec 6852 569 6853
spec 92 1691 1978
mp 6831 6854 6855
mp 6827 6856 1978
mp 6712 6812 6857
= 169 482
imp 6859 89
all 6860
imp 6861 89
* 1 482
+ 6863 17
= 252 6864
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
imp 6862 6869
imp 6870 89
subst 6871 5 576 1978 1978
mp 6700 6858 6872
subst 6685 569 1 6873 1978
subst 6669 576 5 6670 6874
mp 1136 1978 6875
intro 6876
mp 6335 6650 6877
intro 6878
dne 6879
intro 6880
intro 6881
gen 6882
gen 6883
mp 5015 1978 6884
mp 6120 6885 1978
intro 6886
mp 6123 6333 6887
intro 6888
mp 6126 6290 6889
intro 6890
mp 6288 6289 6891
intro 6892
intro 6893
mp 6149 1978 1978
intro 6895
intro 6896
mp 6151 1978 6897
intro 6898
dne 6899
mp 6149 6894 6900
intro 6901
mp 6120 1978 1978
intro 6903
intro 6904
mp 6151 1978 6905
intro 6906
dne 6907
mp 6120 6902 6908
intro 6909
mp 6152 6910 1978
mp 6254 1978 6911
intro 6912
gen 6913
mp 6154 1978 6914
intro 6915
dne 6916
mp 6224 1978 6917
intro 6918
gen 6919
mp 6157 6197 6920
intro 6921
dne 6922
intro 6923
mp 736 1978 1978
intro 6925
intro 6926
mp 835 1978 6927
intro 6928
dne 6929
mp 736 6924 6930
intro 6931
mp 833 1978 1978
intro 6933
intro 6934
mp 835 1978 6935
intro 6936
dne 6937
mp 833 6932 6938
intro 6939
mp 836 1978 1978
intro 6941
intro 6942
mp 838 1978 6943
intro 6944
dne 6945
mp 836 6940 6946
intro 6947
mp 838 1978 5712
intro 6949
dne 6950
mp 232 6948 6951
intro 6952
mp 839 6953 1978
mp 6132 1978 6954
intro 6955
gen 6956
mp 841 1978 6957
intro 6958
dne 6959
mp 6105 1978 6960
intro 6961
gen 6962
mp 844 1978 6963
intro 6964
dne 6965
intro 6966
gen 6967
gen 6968
gen 6969
mp 888 6078 6970
intro 6971
* 356 576
s 6973
= 7 6974
imp 6975 89
all 6976
imp 6977 89
* 1 6974
+ 6979 5
= 747 6980
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
imp 6978 6985
imp 6986 89
imp 6987 89
all 6988
imp 789 89
all 6990
imp 6991 89
= 1286 244
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 242 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
all 7002
spec 393 569 1978
spec 7003 252 7004
spec 6992 5 7005
= 169 6974
imp 7007 89
all 7008
imp 7009 89
+ 6979 17
= 747 7011
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
imp 7010 7016
imp 7017 89
* 618 747
s 7019
= 7 7020
imp 7021 89
all 7022
imp 7023 89
* 1 7020
+ 7025 5
= 780 7026
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
imp 7024 7031
imp 7032 89
* 618 569
s 7034
= 169 7035
imp 7036 89
all 7037
imp 7038 89
* 1 7035
+ 7040 17
= 576 7041
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
imp 7039 7046
imp 7047 89
= 7 7035
imp 7049 89
all 7050
imp 7051 89
+ 7040 5
= 576 7053
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
imp 7052 7058
imp 7059 89
imp 7060 104
imp 7048 7061
* 620 576
s 7063
= 169 7064
imp 7065 89
all 7066
imp 7067 89
* 1 7064
+ 7069 17
= 747 7070
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
imp 7068 7075
imp 7076 89
= 7 7064
imp 7078 89
all 7079
imp 7080 89
+ 7069 5
= 747 7082
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
imp 7081 7087
imp 7088 89
imp 7089 104
imp 7077 7090
all 7091
* 356 747
s 7093
= 169 7094
imp 7095 89
all 7096
imp 7097 89
* 1 7094
+ 7099 17
= 780 7100
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 7098 7105
imp 7106 89
= 7 7094
imp 7108 89
all 7109
imp 7110 89
+ 7099 5
= 780 7112
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
imp 7111 7117
imp 7118 89
imp 7119 104
imp 7107 7120
all 7121
all 7122
= 1286 519
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
imp 517 7128
imp 7129 89
= 1286 674
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 673 7135
imp 7136 89
imp 7137 104
imp 7130 7138
all 7139
all 7140
all 7141
spec 687 252 1978
spec 7142 127 7143
spec 7123 17 7144
spec 7092 1 7145
spec 7062 5 7146
= 722 127
imp 7148 89
all 7149
imp 7150 89
= 619 252
imp 7152 89
all 7153
imp 7154 89
imp 7033 7060
imp 7155 7156
imp 740 6493
all 7158
spec 7159 17 1978
spec 7157 1 7160
mp 7151 7161 1978
mp 6987 7162 1978
mp 5417 7147 7163
mp 5600 7164 1978
subst 7033 1 5 7165 1978
mp 7018 1978 7166
intro 7167
gen 7168
mp 6989 7006 7169
intro 7170
dne 7171
intro 7172
intro 7173
intro 7174
gen 7175
gen 7176
gen 7177
gen 7178
gen 7179
gen 7180
gen 7181
mp 814 6972 7182
intro 7183
imp 421 341
imp 302 7185
all 7186
+ 252 17
+ 7188 1
= 7189 5
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 7187 7194
imp 7195 89
imp 7196 89
imp 302 7197
imp 7198 89
imp 7199 89
all 7200
+ 569 112
+ 7202 1
= 7203 5
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 344 7208
imp 7209 89
imp 7210 89
imp 302 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
spec 354 113 1978
spec 7216 5 7217
imp 789 251
imp 1049 7219
all 7220
all 7221
imp 7222 89
imp 1103 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 756 707
imp 740 7232
all 7233
all 7234
imp 7235 89
all 7236
imp 1333 341
imp 302 7238
all 7239
imp 789 707
imp 1049 7241
all 7242
all 7243
imp 7244 89
all 7245
imp 7246 89
imp 2271 7247
imp 7240 7248
imp 302 7249
imp 6492 707
imp 568 7251
all 7252
all 7253
imp 7254 89
all 7255
imp 7256 89
imp 2251 7257
imp 344 7258
imp 302 7259
all 7260
= 1539 578
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
imp 575 7266
imp 7267 89
imp 7268 707
imp 568 7269
all 7270
all 7271
imp 7272 89
all 7273
imp 7274 89
imp 5467 7275
imp 344 7276
imp 302 7277
all 7278
all 7279
spec 720 127 1978
spec 7280 112 7281
spec 7261 17 7282
spec 7250 1 7283
mp 302 7284 1978
mp 7187 7285 1978
= 1277 7188
imp 7287 89
all 7288
imp 7289 89
= 1527 7202
imp 7291 89
all 7292
imp 7293 89
imp 7207 2271
imp 7294 7295
= 1640 17
imp 7297 89
all 7298
imp 7299 89
imp 108 2251
imp 7300 7301
all 7302
spec 125 127 1978
spec 7303 4723 7304
spec 7296 1 7305
= 4723 4723
spec 7288 5 1978
refl 4723
law 7309
mp 7307 7308 7310
intro 7311
mp 7290 7306 7312
mp 7193 7313 1978
mp 5896 7286 7314
imp 6492 251
imp 1202 7316
all 7317
all 7318
imp 7319 89
imp 2938 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
* 620 112
s 7329
= 619 7330
imp 7331 89
all 7332
imp 7333 89
* 1 7330
+ 7335 127
= 5 7336
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
imp 7334 7341
imp 7342 89
= 127 6138
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
imp 6136 7348
imp 7349 89
= 112 6138
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
imp 6136 7355
imp 7356 89
imp 7350 7357
imp 1049 7358
all 7359
all 7360
imp 7361 89
imp 7343 7362
imp 7363 89
imp 7364 89
all 7365
imp 1333 473
imp 302 7367
all 7368
imp 1573 554
imp 302 7370
all 7371
* 846 127
s 7373
= 169 7374
imp 7375 89
all 7376
imp 7377 89
* 1 7374
+ 7379 17
= 5 7380
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
imp 7378 7385
imp 7386 89
= 252 578
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
imp 575 7392
imp 7393 89
imp 7394 592
imp 1202 7395
all 7396
all 7397
imp 7398 89
imp 7387 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
imp 337 7404
imp 7372 7405
imp 550 7406
imp 337 425
imp 302 7408
all 7409
= 5 5593
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
imp 5592 7415
imp 7416 89
= 569 749
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
imp 746 7422
imp 7423 89
= 112 749
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
imp 746 7429
imp 7430 89
imp 7424 7431
imp 568 7432
all 7433
all 7434
imp 7435 89
imp 7417 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
imp 421 7441
imp 7410 7442
imp 417 7443
all 7444
spec 608 1 1978
spec 607 5 7446
spec 7445 112 7447
spec 7407 17 7448
mp 298 7449 1978
mp 7369 7450 1978
= 7203 17
imp 7452 89
all 7453
imp 7454 89
= 113 7202
imp 7456 89
all 7457
imp 7458 89
+ 576 127
= 128 7460
imp 7461 89
all 7462
imp 7463 89
+ 7460 1
= 7465 5
imp 7466 89
all 7467
imp 7468 89
imp 7469 692
imp 7464 7470
spec 5899 7188 5900
spec 7471 5 7472
+ 17 252
= 7474 7188
spec 7457 252 1978
spec 4671 252 4672
mp 7475 7476 7477
intro 7478
mp 7459 7473 7479
mp 7455 7480 1978
mp 117 7451 7481
= 1574 2075
imp 7483 89
all 7484
imp 7485 89
+ 2080 569
= 17 7487
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
imp 7486 7492
imp 7493 89
imp 6515 251
imp 2070 7495
all 7496
all 7497
imp 7498 89
imp 7494 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
spec 7505 1 1978
imp 789 7357
imp 1049 7509
all 7510
all 7511
imp 7512 89
imp 7343 7513
imp 7514 89
spec 7323 17 1978
mp 7343 1978 1978
= 252 6419
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
imp 6417 7522
imp 7523 89
= 127 6419
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 6417 7529
imp 7530 89
imp 7524 7531
imp 5463 7532
= 252 749
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
imp 746 7538
imp 7539 89
imp 7424 7540
imp 2070 7541
all 7542
spec 7543 5 1978
spec 7533 1 7544
mp 1049 7545 1978
* 356 780
s 7547
= 7 7548
imp 7549 89
all 7550
imp 7551 89
* 1 7548
+ 7553 5
= 1286 7554
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
imp 7552 7559
imp 7560 89
imp 7561 7524
imp 5463 7562
imp 6515 7424
imp 2070 7564
all 7565
spec 7566 5 1978
spec 7563 1 7567
mp 1049 7568 1978
mp 789 7569 1978
mp 7350 7546 7570
intro 7571
intro 7572
gen 7573
gen 7574
mp 7512 7517 7575
intro 7576
mp 7515 7516 7577
intro 7578
mp 7325 7508 7579
intro 7580
intro 7581
mp 7361 1978 1978
intro 7583
intro 7584
mp 7363 1978 7585
intro 7586
dne 7587
mp 7361 7582 7588
intro 7589
intro 7517
intro 7591
mp 7363 1978 7592
intro 7593
dne 7594
mp 7343 7590 7595
intro 7596
mp 7364 7597 1978
mp 7507 1978 7598
intro 7599
gen 7600
mp 7366 7482 7601
intro 7602
dne 7603
mp 7328 1978 7604
intro 7605
gen 7606
mp 7237 7315 7607
intro 7608
dne 7609
intro 7610
mp 7193 1978 1978
intro 7612
intro 7613
mp 7195 1978 7614
intro 7615
dne 7616
mp 7193 7611 7617
intro 7618
mp 7187 1978 1978
intro 7620
intro 7621
mp 7195 1978 7622
intro 7623
dne 7624
mp 7187 7619 7625
intro 7626
mp 7196 1978 1978
intro 7628
intro 7629
mp 7198 1978 7630
intro 7631
dne 7632
mp 7196 7627 7633
intro 7634
mp 302 1978 1978
intro 7636
intro 7637
mp 7198 1978 7638
intro 7639
dne 7640
mp 302 7635 7641
intro 7642
mp 7199 7643 1978
mp 7231 1978 7644
intro 7645
gen 7646
mp 7201 7218 7647
intro 7648
dne 7649
gen 7650
gen 7651
gen 7652
gen 7653
mp 773 7184 7654
intro 7655
= 169 127
imp 7657 89
all 7658
imp 7659 89
imp 756 7357
imp 7660 7661
all 7662
all 7663
imp 7664 89
all 7665
imp 7666 89
imp 337 7667
all 7668
= 25 17
imp 7670 89
all 7671
imp 7672 89
spec 7668 5 1978
spec 92 5 1978
mp 7673 7674 7675
intro 7676
= 169 618
imp 7678 89
all 7679
imp 7680 89
imp 7681 7661
all 7682
all 7683
imp 7684 89
all 7685
imp 7686 89
imp 480 7687
imp 7668 7688
all 7689
= 2 17
imp 7691 89
all 7692
imp 7693 89
imp 236 708
all 7695
all 7696
imp 7697 89
all 7698
imp 7699 89
imp 7694 7700
ind 7668
= 0 244
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
imp 242 7707
imp 7708 89
imp 6145 7709
imp 236 7710
all 7711
all 7712
spec 7698 0 1978
= 169 17
imp 7715 89
all 7716
imp 7717 89
spec 181 5 1978
= 722 0
imp 7720 89
all 7721
imp 7722 89
imp 97 5471
imp 7723 7724
spec 5480 0 5481
spec 7725 5 7726
mp 236 7727 1978
spec 97 5 1978
mp 7694 7728 7729
mp 7718 7719 7730
intro 7731
dne 7732
intro 7733
intro 7734
gen 7735
gen 7736
mp 7713 7714 7737
intro 7738
intro 7739
mp 7701 7702 7740
mp 337 1978 1978
= 169 620
imp 7743 89
all 7744
imp 7745 89
imp 789 592
imp 7746 7747
all 7748
all 7749
imp 7750 89
all 7751
imp 7752 89
imp 6426 89
all 7754
imp 756 89
all 7756
imp 7757 89
= 780 244
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
imp 242 7763
imp 7764 89
imp 7765 89
all 7766
imp 7767 89
all 7768
spec 393 252 1978
spec 7769 127 7770
spec 7758 5 7771
imp 6492 7431
imp 850 7773
all 7774
all 7775
imp 7776 89
all 7777
imp 7778 89
* 618 252
s 7780
= 169 7781
imp 7782 89
all 7783
imp 7784 89
* 1 7781
+ 7786 17
= 5 7787
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
imp 7785 7792
imp 7793 89
imp 7540 7431
imp 740 7795
all 7796
all 7797
imp 7798 89
imp 7794 7799
imp 7800 89
imp 7801 89
all 7802
= 59 569
imp 7804 89
all 7805
imp 7806 89
imp 1333 7807
imp 302 7808
all 7809
* 620 569
s 7811
= 169 7812
imp 7813 89
all 7814
imp 7815 89
* 1 7812
+ 7817 17
= 5 7818
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
imp 7816 7823
imp 7824 89
= 569 782
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
imp 779 7830
imp 7831 89
= 112 782
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
imp 779 7837
imp 7838 89
imp 7832 7839
imp 1049 7840
all 7841
all 7842
imp 7843 89
imp 7825 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
imp 1333 7849
imp 7810 7850
imp 1263 7851
= 59 576
imp 7853 89
all 7854
imp 7855 89
imp 337 7856
imp 302 7857
all 7858
= 5 7011
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
imp 7010 7864
imp 7865 89
= 576 6485
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 6483 7871
imp 7872 89
= 112 6485
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
imp 6483 7878
imp 7879 89
imp 7873 7880
imp 568 7881
all 7882
all 7883
imp 7884 89
imp 7866 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 1573 7890
imp 7859 7891
imp 1655 7892
all 7893
= 747 578
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
imp 575 7899
imp 7900 89
imp 7901 592
imp 568 7902
all 7903
all 7904
imp 7905 89
imp 564 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
imp 337 7911
imp 557 7912
imp 550 7913
all 7914
all 7915
spec 608 5 1978
spec 7916 112 7917
spec 7894 17 7918
spec 7852 1 7919
mp 417 7920 1978
imp 1690 7807
imp 302 7922
spec 7923 1 1978
mp 302 7924 1978
= 128 569
imp 7926 89
all 7927
imp 7928 89
imp 5896 108
imp 2369 7930
spec 124 112 2274
spec 7931 252 7932
mp 421 7933 1978
mp 7929 7934 1978
mp 1573 7925 7935
intro 7936
intro 7937
gen 7938
mp 428 7921 7939
= 1640 127
imp 7941 89
all 7942
imp 7943 89
imp 5467 108
imp 6632 7945
spec 124 569 2274
spec 7946 112 7947
* 618 576
s 7949
= 7 7950
imp 7951 89
all 7952
imp 7953 89
* 1 7950
+ 7955 5
= 747 7956
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
imp 7954 7961
imp 7962 89
imp 7963 1809
imp 789 2384
all 7965
= 8 1286
imp 7967 89
all 7968
imp 7969 89
imp 6999 7970
all 7971
all 7972
spec 613 569 1978
spec 7973 252 7974
spec 7966 17 7975
spec 7964 1 7976
mp 6426 7977 1978
mp 1690 7948 7978
mp 7944 7979 1978
mp 421 7940 7980
imp 6515 7839
imp 3722 7982
all 7983
all 7984
imp 7985 89
all 7986
imp 7987 89
spec 7986 1 1978
= 5 252
imp 7990 89
= 722 576
imp 7992 89
all 7993
imp 7994 89
= 569 7112
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
imp 7111 8000
imp 8001 89
= 127 7112
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 7111 8007
imp 8008 89
imp 8002 8009
imp 7995 8010
= 252 6485
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
imp 6483 8016
imp 8017 89
imp 7873 8018
imp 1202 8019
all 8020
spec 8021 5 1978
spec 8011 1 8022
mp 740 8023 1978
* 356 1286
s 8025
= 7 8026
imp 8027 89
all 8028
imp 8029 89
* 1 8026
+ 8031 5
= 1539 8032
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
imp 8030 8037
imp 8038 89
imp 8039 8002
imp 7995 8040
imp 6539 7873
imp 1202 8042
all 8043
spec 8044 5 1978
spec 8041 1 8045
mp 740 8046 1978
mp 6492 8047 1978
mp 7540 8024 8048
intro 8049
spec 6635 252 6636
spec 6642 252 6643
mp 850 8052 1978
mp 2267 8051 8053
mp 7991 8054 1978
mp 740 8050 8055
mp 7431 1978 8056
intro 8057
* 6 747
s 8059
= 169 8060
imp 8061 89
all 8062
imp 8063 89
* 1 8060
+ 8065 17
= 127 8066
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
imp 8064 8071
imp 8072 89
subst 2462 5 252 1978 2508
* 846 780
s 8075
= 7 8076
imp 8077 89
all 8078
imp 8079 89
* 1 8076
+ 8081 5
= 1286 8082
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
imp 8080 8087
imp 8088 89
* 1691 747
s 8090
= 7 8091
imp 8092 89
all 8093
imp 8094 89
* 1 8091
+ 8096 5
= 127 8097
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
imp 8095 8102
imp 8103 89
= 619 8076
imp 8105 89
all 8106
imp 8107 89
+ 8081 127
= 1286 8109
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
imp 8108 8114
imp 8115 89
* 1691 1286
s 8117
= 1334 8118
imp 8119 89
all 8120
imp 8121 89
* 1 8118
+ 8123 252
= 1539 8124
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
imp 8122 8129
imp 8130 89
= 7 8118
imp 8132 89
all 8133
imp 8134 89
+ 8123 5
= 1539 8136
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
imp 8135 8141
imp 8142 89
imp 8143 5160
imp 8131 8144
* 1810 1539
s 8146
= 169 8147
imp 8148 89
all 8149
imp 8150 89
* 1 8147
+ 8152 17
= 1656 8153
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
imp 8151 8158
imp 8159 89
= 7 8147
imp 8161 89
all 8162
imp 8163 89
+ 8152 5
= 1656 8165
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
imp 8164 8170
imp 8171 89
imp 8172 104
imp 8160 8173
all 8174
* 356 1656
s 8176
= 169 8177
imp 8178 89
all 8179
imp 8180 89
* 1 8177
+ 8182 17
= 1775 8183
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
imp 8181 8188
imp 8189 89
= 7 8177
imp 8191 89
all 8192
imp 8193 89
+ 8182 5
= 1775 8195
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
imp 8194 8200
imp 8201 89
imp 8202 104
imp 8190 8203
all 8204
all 8205
= 1884 519
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
imp 517 8211
imp 8212 89
= 1884 674
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
imp 673 8218
imp 8219 89
imp 8220 104
imp 8213 8221
all 8222
all 8223
all 8224
spec 687 780 1978
spec 8225 747 8226
spec 8206 252 8227
spec 8175 112 8228
spec 8145 1 8229
mp 8116 8230 1978
mp 8089 8231 1978
subst 8104 112 1 8232 1978
intro 8233
* 6 1286
s 8235
= 169 8236
imp 8237 89
all 8238
imp 8239 89
* 1 8236
+ 8241 17
= 1539 8242
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 8240 8247
imp 8248 89
= 1 569
refl 252
law 8251
subst 8250 252 5 8074 8252
subst 8249 5 252 8253 1978
mp 8089 8234 8254
subst 8073 252 5 8074 8255
mp 7431 1978 8256
intro 8257
mp 7991 8058 8258
intro 8259
dne 8260
intro 8261
intro 8262
gen 8263
gen 8264
mp 7776 7989 8265
intro 8266
intro 8267
mp 7798 1978 1978
intro 8269
intro 8270
mp 7800 1978 8271
intro 8272
dne 8273
mp 7798 8268 8274
intro 8275
mp 7794 1978 1978
intro 8277
intro 8278
mp 7800 1978 8279
intro 8280
dne 8281
mp 7794 8276 8282
intro 8283
mp 7801 8284 1978
mp 7988 1978 8285
intro 8286
gen 8287
mp 7803 7981 8288
intro 8289
dne 8290
mp 7779 1978 8291
intro 8292
gen 8293
mp 7755 7772 8294
intro 8295
dne 8296
mp 7753 1978 8297
intro 8298
gen 8299
mp 7666 7742 8300
intro 8301
dne 8302
intro 8303
= 25 168
imp 8305 89
all 8306
imp 8307 89
imp 186 108
imp 8308 8309
spec 124 193 2274
spec 8310 17 8311
spec 102 1 1978
mp 102 8312 8313
mp 480 8314 1978
mp 337 8304 8315
intro 8316
intro 8317
gen 8318
mp 7690 7741 8319
mp 7669 7677 8320
intro 8321
intro 8322
intro 8323
gen 8324
gen 8325
gen 8326
gen 8327
mp 721 7656 8328
intro 8329
+ 527 5
= 8331 252
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 673 8336
imp 8337 89
+ 527 17
= 8339 252
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
imp 517 8344
imp 8345 89
= 722 7781
imp 8347 89
all 8348
imp 8349 89
* 7781 1
+ 8351 112
= 8352 569
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 8350 8357
imp 8358 89
= 7 7781
imp 8360 89
all 8361
imp 8362 89
+ 8351 5
= 8364 569
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
imp 8363 8369
imp 8370 89
imp 8371 4993
imp 8359 8372
* 7812 1
+ 8374 17
= 8375 576
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
imp 7816 8380
imp 8381 89
= 7 7812
imp 8383 89
all 8384
imp 8385 89
+ 8374 5
= 8387 576
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
imp 8386 8392
imp 8393 89
imp 8394 104
imp 8382 8395
all 8396
= 644 747
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
imp 643 8402
imp 8403 89
= 362 747
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
imp 360 8409
imp 8410 89
imp 8411 104
imp 8404 8412
all 8413
all 8414
spec 663 127 1978
spec 8415 237 8416
spec 8397 5 8417
spec 8373 1 8418
+ 7786 5
= 569 8420
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
imp 8363 8425
imp 8426 89
imp 8427 8371
* 571 1
+ 8429 5
= 8430 576
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
imp 575 8435
imp 8436 89
imp 585 8437
all 8438
= 747 244
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
imp 242 8444
imp 8445 89
= 376 747
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
imp 242 8451
imp 8452 89
imp 8446 8453
all 8454
all 8455
spec 668 127 1978
spec 8456 112 8457
spec 8439 17 8458
spec 8428 5 8459
mp 526 8460 1978
mp 8346 8419 8461
spec 8428 1 8459
mp 681 8463 1978
mp 8338 8462 8464
intro 8465
intro 8466
gen 8467
gen 8468
gen 8469
gen 8470
gen 8471
mp 688 8330 8472
intro 8473
mp 242 1978 1978
intro 8475
intro 8476
mp 250 1978 8477
intro 8478
dne 8479
mp 242 1978 8480
mp 248 1978 1978
intro 8482
intro 8483
mp 250 1978 8484
intro 8485
dne 8486
spec 8341 1 1978
* 485 5
+ 8489 17
= 8490 1
= 1 252
refl 127
law 8493
subst 8492 127 244 1978 8494
= 8490 42
= 527 518
spec 66 238 1978
spec 8497 1 8498
refl 376
law 8500
subst 8496 375 243 8499 8501
subst 8491 244 127 8495 8502
mp 377 8488 8503
intro 8504
mp 8343 1978 8505
intro 8506
gen 8507
mp 247 8487 8508
intro 8509
dne 8510
mp 380 8481 8511
intro 8512
intro 8513
gen 8514
gen 8515
gen 8516
gen 8517
mp 669 8474 8518
intro 8519
imp 630 89
all 8521
+ 625 17
= 626 8523
+ 1 127
= 8525 4670
= 127 112
imp 8526 8527
= 4649 13
= 252 5
imp 8529 8530
all 8531
spec 46 112 1978
spec 8532 17 8533
spec 8528 625 8534
+ 5274 127
= 8536 1
= 569 1
* 620 1
+ 8539 112
+ 5274 112
= 8540 8541
imp 337 4993
imp 121 8543
spec 214 5 1978
spec 8544 1 8545
= 722 620
imp 8547 89
all 8548
imp 8549 89
= 619 846
imp 8551 89
all 8552
imp 8553 89
+ 1053 112
= 8555 569
+ 8539 127
= 8557 569
imp 8558 204
imp 8556 8559
imp 8554 8560
= 1334 1691
imp 8562 89
all 8563
imp 8564 89
+ 1206 127
= 8566 576
* 846 1
+ 8568 252
= 8569 576
imp 8570 204
imp 8567 8571
imp 8565 8572
all 8573
= 1574 1810
imp 8575 89
all 8576
imp 8577 89
+ 2074 252
= 8579 747
* 1691 1
+ 8581 17
= 8582 747
imp 8583 204
imp 8580 8584
imp 8578 8585
all 8586
all 8587
= 619 2385
imp 8589 89
all 8590
imp 8591 89
+ 2326 112
= 8593 780
* 1810 1
+ 8595 17
= 8596 780
imp 8597 204
imp 8594 8598
imp 8592 8599
all 8600
all 8601
all 8602
= 626 1286
= 629 1286
imp 8605 204
imp 8604 8606
imp 624 8607
all 8608
all 8609
all 8610
all 8611
spec 638 252 1978
spec 8612 127 8613
spec 8603 17 8614
spec 8588 112 8615
spec 8574 1 8616
spec 8561 5 8617
mp 8550 8618 1978
mp 630 8619 1978
mp 627 8620 1978
mp 108 8546 8621
= 1334 846
imp 8623 89
all 8624
imp 8625 89
= 8536 569
= 8540 569
imp 8628 337
imp 8627 8629
imp 8626 8630
= 1574 1691
imp 8632 89
all 8633
imp 8634 89
+ 1206 252
= 8636 576
+ 8568 127
= 8638 576
imp 8639 204
imp 8637 8640
imp 8635 8641
all 8642
= 1692 1810
imp 8644 89
all 8645
imp 8646 89
+ 2074 569
= 8648 747
imp 8649 8584
imp 8647 8650
all 8651
all 8652
spec 8603 112 8614
spec 8653 17 8654
spec 8643 5 8655
spec 8631 1 8656
mp 624 8657 1978
mp 627 8658 1978
mp 630 8659 1978
mp 204 8622 8660
subst 2462 5 1 8661 2508
subst 2773 1 5 8662 2848
refl 8523
law 8664
subst 8542 5 1 8663 8665
= 1 8555
refl 629
law 8668
subst 8667 629 252 1978 8669
subst 8538 629 8523 8666 8670
subst 8537 252 8523 8671 1978
mp 8524 8535 8672
mp 5159 1978 8673
intro 8674
gen 8675
mp 8522 1978 8676
intro 8677
dne 8678
mp 37 1978 8679
intro 8680
gen 8681
mp 647 1978 8682
intro 8683
dne 8684
intro 8685
mp 655 1978 1978
intro 8687
intro 8688
mp 657 1978 8689
intro 8690
dne 8691
mp 655 8686 8692
intro 8693
mp 360 1978 1978
intro 8695
intro 8696
mp 657 1978 8697
intro 8698
dne 8699
mp 360 8694 8700
intro 8701
mp 658 8702 1978
intro 8703
mp 648 1978 1978
intro 8705
intro 8706
mp 650 1978 8707
intro 8708
dne 8709
mp 648 8704 8710
intro 8711
mp 643 1978 1978
intro 8713
intro 8714
mp 650 1978 8715
intro 8716
dne 8717
mp 643 8712 8718
intro 8719
mp 651 8720 1978
intro 8721
intro 8722
gen 8723
gen 8724
gen 8725
gen 8726
mp 664 8520 8727
intro 8728
s 8536
+ 8730 1
= 8731 8536
imp 8732 89
all 8733
imp 8734 89
spec 181 626 1978
+ 8555 1
= 8737 8536
imp 8738 89
all 8739
imp 8740 89
= 8731 8555
imp 8742 89
all 8743
imp 8744 89
+ 5638 252
s 8746
+ 8747 1
* 846 17
+ 8749 127
= 8748 8750
imp 8751 89
all 8752
imp 8753 89
+ 8750 1
= 8755 5
imp 8756 89
all 8757
imp 8758 89
= 8748 5
imp 8760 89
all 8761
imp 8762 89
imp 8759 8763
imp 8754 8764
* 1691 127
+ 8766 569
s 8767
+ 8768 1
= 8769 17
imp 8770 89
all 8771
imp 8772 89
= 8769 5
imp 8774 89
all 8775
imp 8776 89
imp 108 8777
imp 8773 8778
all 8779
s 626
spec 125 8781 1978
spec 8780 629 8782
spec 8765 626 8783
+ 5274 620
+ 8785 1
= 8786 8555
imp 8787 89
all 8788
imp 8789 89
= 8731 8785
imp 8791 89
all 8792
imp 8793 89
+ 5638 846
= 8748 8795
imp 8796 89
all 8797
imp 8798 89
+ 8795 1
= 8800 5
imp 8801 89
all 8802
imp 8803 89
imp 8804 8763
imp 8799 8805
+ 625 618
spec 8780 8807 8782
spec 8806 629 8808
+ 5274 618
+ 8810 1
= 8811 8785
imp 8812 89
all 8813
imp 8814 89
= 8731 8810
imp 8816 89
all 8817
imp 8818 89
+ 5638 620
= 8748 8820
imp 8821 89
all 8822
imp 8823 89
+ 8820 1
= 8825 5
imp 8826 89
all 8827
imp 8828 89
imp 8829 8763
imp 8824 8830
+ 625 356
spec 8780 8832 8782
spec 8831 8807 8833
= 8781 8832
= 8730 1
imp 8836 8763
spec 110 8781 1978
spec 8837 8832 8838
= 1 8810
addS 625 112
law 8841
refl 8832
law 8843
subst 8840 8832 8781 8842 8844
mp 8835 8839 8845
mp 8819 8834 8846
+ 5274 1
= 8848 5274
imp 8849 89
all 8850
imp 8851 89
+ 5638 1
= 8853 5638
imp 8854 89
all 8855
imp 8856 89
+ 5638 5
= 8825 8858
imp 8859 89
all 8860
imp 8861 89
imp 3147 8862
imp 8857 8863
+ 8766 1
= 8865 8766
imp 8866 89
all 8867
imp 8868 89
+ 8766 17
+ 8870 1
+ 8766 5
= 8871 8872
imp 8873 89
all 8874
imp 8875 89
imp 108 8876
imp 8869 8877
all 8878
+ 6813 1
= 8880 112
imp 8881 89
all 8882
imp 8883 89
+ 6813 17
+ 8885 1
= 8886 135
imp 8887 89
all 8888
imp 8889 89
imp 108 8890
imp 8884 8891
all 8892
all 8893
spec 144 625 1978
spec 8894 625 8895
spec 8879 356 8896
spec 8864 618 8897
spec 92 625 1978
mp 8852 8898 8899
mp 624 8900 1978
mp 8815 8847 8901
mp 8794 8809 8902
+ 1053 1
= 8904 8555
imp 8905 89
all 8906
imp 8907 89
= 8786 1053
imp 8909 89
all 8910
imp 8911 89
= 8800 8749
imp 8913 89
all 8914
imp 8915 89
+ 8749 1
= 8917 5
imp 8918 89
all 8919
imp 8920 89
imp 8921 8804
imp 8916 8922
+ 8766 1691
+ 8924 1
= 8925 17
imp 8926 89
all 8927
imp 8928 89
= 8925 5
imp 8930 89
all 8931
imp 8932 89
imp 108 8933
imp 8929 8934
all 8935
spec 125 8807 1978
spec 8936 628 8937
spec 8923 629 8938
* 620 168
+ 8940 1
= 8941 1053
imp 8942 89
all 8943
imp 8944 89
= 8786 8940
imp 8946 89
all 8947
imp 8948 89
* 846 356
= 8800 8950
imp 8951 89
all 8952
imp 8953 89
+ 8950 1
= 8955 5
imp 8956 89
all 8957
imp 8958 89
imp 8959 8804
imp 8954 8960
* 618 6
spec 8936 8962 8937
spec 8961 628 8963
= 8807 8962
= 8785 1
imp 8966 8804
spec 110 8807 1978
spec 8967 8962 8968
= 1 8940
mulS 618 5
law 8971
refl 8962
law 8973
subst 8970 8962 8807 8972 8974
mp 8965 8969 8975
mp 8949 8964 8976
= 8955 1206
imp 8978 89
all 8979
imp 8980 89
imp 5471 8981
imp 5637 8982
= 1692 1691
imp 8984 89
all 8985
imp 8986 89
* 1691 17
+ 8988 1
= 8989 2074
imp 8990 89
all 8991
imp 8992 89
imp 108 8993
imp 8987 8994
all 8995
= 1811 112
imp 8997 89
all 8998
imp 8999 89
* 1810 17
+ 9001 1
= 9002 148
imp 9003 89
all 9004
imp 9005 89
imp 108 9006
imp 9000 9007
all 9008
all 9009
spec 157 618 1978
spec 9010 618 9011
spec 8996 6 9012
spec 8983 1 9013
mp 5633 9014 5671
mp 186 9015 1978
mp 8945 8977 9016
mp 8912 8939 9017
= 629 629
spec 8906 17 1978
mp 9019 9020 8669
intro 9021
mp 8908 9018 9022
mp 8790 8903 9023
mp 8745 8784 9024
= 629 626
= 8555 1
imp 9027 8759
spec 110 629 1978
spec 9028 626 9029
= 1 8536
refl 626
law 9032
subst 9031 626 252 1978 9033
subst 9027 252 626 9034 1978
mp 9026 9030 9035
mp 8741 9025 9036
mp 8735 8736 9037
intro 9038
mp 186 9039 5976
intro 9040
dne 9041
intro 9042
intro 9043
intro 9044
gen 9045
gen 9046
gen 9047
gen 9048
gen 9049
gen 9050
mp 639 8729 9051
intro 9052
imp 2773 89
spec 210 1 1978
spec 209 5 9055
imp 345 337
spec 206 5 1978
spec 9057 1 9058
mp 200 9059 1978
mp 204 9056 9060
imp 4993 121
spec 110 5 1978
spec 9062 1 9063
subst 2773 1 5 1978 2848
mp 104 9064 9065
mp 108 1978 9066
intro 9067
mp 9054 9061 9068
intro 9069
gen 9070
gen 9071
mp 617 9053 9072
intro 9073
+ 5 243
= 9075 127
spec 2367 243 1978
* 5 485
+ 17 9078
= 9079 1
= 25 42
spec 15 5 1978
spec 9081 243 9082
subst 9080 244 127 8495 9083
mp 9076 9077 9084
intro 9085
mp 2369 1978 9086
intro 9087
gen 9088
mp 247 8487 9089
intro 9090
dne 9091
intro 9092
gen 9093
gen 9094
gen 9095
gen 9096
mp 614 9074 9097
intro 9098
= 7 127
imp 9100 89
all 9101
imp 9102 89
* 6 252
s 9104
* 9105 1
* 7781 17
s 9107
= 9106 9108
imp 9109 89
all 9110
imp 9111 89
imp 9103 9112
all 9113
imp 9114 89
all 9115
imp 204 425
imp 302 9117
all 9118
* 6 569
s 9120
* 9121 1
* 6413 17
s 9123
= 9122 9124
imp 9125 89
all 9126
imp 9127 89
imp 480 9128
all 9129
imp 9130 89
all 9131
imp 9132 89
imp 9119 9133
imp 417 9134
spec 499 17 1978
spec 9135 5 9136
mp 550 9137 1978
mp 557 9138 1978
+ 7786 112
= 5 9140
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
imp 8350 9145
imp 9146 89
imp 756 7431
imp 740 9148
all 9149
all 9150
imp 9151 89
imp 9147 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
s 8489
* 484 252
+ 9159 17
* 9158 9160
+ 252 9161
= 9162 519
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
imp 517 9167
imp 9168 89
* 7812 112
s 9170
* 7811 576
+ 9172 127
* 9171 9173
+ 576 9174
= 9175 578
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
imp 575 9180
imp 9181 89
imp 585 9182
imp 568 9183
all 9184
all 9185
imp 9186 89
imp 9169 9187
imp 9188 89
s 375
* 237 127
+ 9191 5
* 9190 9192
+ 127 9193
spec 9155 9194 1978
= 25 484
imp 9196 89
all 9197
imp 9198 89
imp 121 6641
spec 175 5 1978
spec 9200 237 9201
= 128 484
imp 9203 89
all 9204
imp 9205 89
= 113 252
imp 9207 89
all 9208
imp 9209 89
imp 5896 121
imp 9210 9211
spec 2908 112 2909
spec 9212 237 9213
mp 2125 9214 1978
+ 6311 1
= 9216 484
imp 9217 89
all 9218
imp 9219 89
= 128 6311
imp 9221 89
all 9222
imp 9223 89
* 51 252
= 1277 9225
imp 9226 89
all 9227
imp 9228 89
+ 9225 1
= 9230 5
imp 9231 89
all 9232
imp 9233 89
imp 9234 5896
imp 9229 9235
= 1527 17
imp 9237 89
all 9238
imp 9239 89
imp 108 2271
imp 9240 9241
all 9242
spec 125 112 1978
spec 9243 5766 9244
spec 9236 237 9245
= 112 5766
imp 5160 5896
spec 110 112 1978
spec 9248 5766 9249
= 1 6311
spec 56 112 1978
refl 5766
law 9253
subst 9251 5766 112 9252 9254
mp 9247 9250 9255
mp 9224 9246 9256
= 289 356
imp 9258 89
all 9259
imp 9260 89
= 289 618
imp 9262 89
all 9263
imp 9264 89
= 9230 625
imp 9266 89
all 9267
imp 9268 89
imp 5896 9269
imp 9265 9270
= 289 620
imp 9272 89
all 9273
imp 9274 89
+ 5360 1
= 9276 1053
imp 9277 89
all 9278
imp 9279 89
imp 108 9280
imp 9275 9281
all 9282
= 9276 148
imp 9284 89
all 9285
imp 9286 89
imp 108 9287
imp 550 9288
all 9289
all 9290
spec 157 51 1978
spec 9291 168 9292
spec 9283 112 9293
spec 9271 112 9294
spec 293 17 1978
mp 9261 9295 9296
spec 92 112 1978
mp 2312 9297 9298
mp 9220 9257 9299
mp 9206 9215 9300
mp 9199 9202 9301
mp 517 1978 9302
* 1 9192
+ 9304 127
* 9305 238
+ 9306 5
= 9194 9307
spec 9164 9305 1978
s 527
* 9310 9160
+ 252 9311
* 1 9160
+ 9313 252
* 9314 485
+ 9315 17
= 9312 9316
s 8351
* 7780 569
+ 9319 5
* 9318 9320
+ 569 9321
* 1 9320
+ 9323 569
* 9324 7781
+ 9325 5
= 9322 9326
all 9327
s 8374
* 7811 17
+ 9330 5
* 9329 9331
+ 17 9332
* 1 9331
+ 9334 17
* 9335 7812
+ 9336 5
= 9333 9337
all 9338
all 9339
spec 512 237 1978
spec 9340 127 9341
spec 9328 5 9342
spec 9317 1 9343
mp 9308 9309 9344
intro 9345
mp 9166 9303 9346
intro 9347
mp 9169 1978 9348
= 8429 9174
imp 9350 89
all 9351
imp 9352 89
* 6974 1
= 9354 5
imp 9355 89
all 9356
imp 9357 89
+ 747 5
= 9359 7011
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
imp 7010 9364
imp 9365 89
imp 9358 9366
imp 7018 9367
+ 9319 112
* 9108 9369
= 169 7020
imp 9371 89
all 9372
imp 9373 89
+ 7025 17
= 780 9375
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
imp 9374 9380
imp 9381 89
* 7020 1
= 9383 5
imp 9384 89
all 9385
imp 9386 89
+ 780 5
= 9388 9375
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
imp 9374 9393
imp 9394 89
imp 9387 9395
imp 9382 9396
all 9397
= 169 7548
imp 9399 89
all 9400
imp 9401 89
+ 7553 17
= 1286 9403
imp 9404 89
all 9405
imp 9406 89
imp 9407 89
imp 9402 9408
imp 9409 89
* 7548 1
= 9411 5
imp 9412 89
all 9413
imp 9414 89
+ 1286 5
= 9416 9403
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
imp 9402 9421
imp 9422 89
imp 9415 9423
imp 9410 9424
all 9425
all 9426
= 1539 519
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
imp 517 9432
imp 9433 89
+ 1539 5
= 9435 519
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
imp 517 9440
imp 9441 89
imp 531 9442
imp 9434 9443
all 9444
all 9445
all 9446
spec 545 569 1978
spec 9447 252 9448
spec 9427 5 9449
spec 9398 1 9450
spec 9368 9370 9451
mp 585 9452 1978
= 8429 9171
imp 9454 89
all 9455
imp 9456 89
* 846 576
s 9458
* 9459 127
s 9460
= 9354 9461
imp 9462 89
all 9463
imp 9464 89
* 9461 5
= 9354 9466
imp 9467 89
all 9468
imp 9469 89
imp 9465 9470
= 9383 17
imp 9472 89
all 9473
imp 9474 89
= 9383 69
imp 9476 89
all 9477
imp 9478 89
imp 9475 9479
all 9480
spec 322 9105 1978
spec 9481 9108 9482
spec 9471 9369 9483
* 6 576
s 9485
* 9486 1
= 9487 9461
imp 9488 89
all 9489
imp 9490 89
imp 2761 9491
spec 9492 5 1978
mp 568 9493 1978
mp 9457 9484 9494
mp 9353 9453 9495
intro 9496
intro 9497
gen 9498
gen 9499
mp 9186 9349 9500
intro 9501
mp 9189 9195 9502
intro 9503
mp 9157 1978 9504
intro 9505
gen 9506
mp 9116 9139 9507
intro 9508
dne 9509
intro 9510
intro 9511
intro 9512
gen 9513
gen 9514
gen 9515
gen 9516
mp 609 9099 9517
intro 9518
mp 517 1978 1978
intro 9520
intro 9521
mp 525 1978 9522
intro 9523
dne 9524
mp 517 1978 9525
mp 523 1978 1978
intro 9527
intro 9528
mp 525 1978 9529
intro 9530
dne 9531
+ 569 17
= 9533 9140
imp 9534 89
all 9535
imp 9536 89
= 8351 17
imp 9538 89
all 9539
+ 576 112
+ 7817 127
= 9541 9542
imp 9543 89
all 9544
imp 9545 89
* 8 7781
+ 9547 112
= 9533 9548
spec 9544 8 1978
* 18 7812
+ 9551 127
= 4670 9552
* 5 7781
+ 9554 112
= 1 576
refl 569
law 9557
subst 9556 569 9555 1978 9558
* 17 7812
+ 9560 127
+ 9561 1
= 9562 9552
* 7812 5
= 1 9564
refl 8351
law 9566
subst 9565 8351 17 1978 9567
subst 5163 17 8351 9568 5171
+ 9561 9564
= 9570 1
* 127 252
* 1 9572
* 5 9572
+ 253 112
+ 9574 9575
+ 5 9576
+ 3263 9577
+ 9573 9578
+ 1 9579
= 1 9552
= 9552 1
+ 9574 253
+ 5 9583
+ 3263 9584
+ 9573 9585
+ 1 9586
+ 9587 112
* 252 569
* 5 9589
* 17 9589
+ 9591 5161
+ 17 9592
+ 975 9593
+ 9590 9594
+ 5 9595
+ 9596 127
= 9597 1
+ 9586 112
+ 1 9599
+ 9595 127
+ 5 9601
= 9602 8
= 9601 1
+ 9585 112
+ 9573 9605
+ 9594 127
+ 9590 9607
+ 9590 1
= 9608 9609
= 9607 1
+ 9584 112
+ 3263 9612
+ 9593 127
+ 975 9614
= 9615 3239
= 9614 1
+ 9583 112
+ 5 9618
+ 9592 127
+ 17 9620
= 9621 25
+ 9592 1
+ 5161 1
+ 9591 9624
= 9623 9625
* 569 576
* 112 9627
+ 9628 5
+ 9629 1
+ 9628 8
= 9630 9631
all 9632
spec 23 9574 1978
spec 9633 253 9634
spec 9626 112 9635
refl 9619
law 9637
subst 9622 9618 9576 9636 9638
+ 9593 1
+ 17 9623
= 9640 9641
+ 112 8
= 159 9643
all 9644
spec 23 5 1978
spec 9645 9583 9646
spec 9642 112 9647
subst 9617 9619 9577 9639 9648
refl 9613
law 9650
subst 9616 9612 9577 9649 9651
+ 9594 1
+ 975 9640
= 9653 9654
+ 3244 5
+ 9656 1
+ 3244 8
= 9657 9658
all 9659
spec 23 3263 1978
spec 9660 9584 9661
spec 9655 112 9662
subst 9611 9613 9578 9652 9663
refl 9606
law 9665
subst 9610 9605 9578 9664 9666
+ 9595 1
+ 9590 9653
= 9668 9669
* 17 9627
+ 9671 5
+ 9672 1
+ 9671 8
= 9673 9674
all 9675
spec 23 9573 1978
spec 9676 9585 9677
spec 9670 112 9678
subst 9604 9606 9579 9667 9679
refl 9600
law 9681
subst 9603 9599 9579 9680 9682
+ 9596 1
+ 5 9668
= 9684 9685
spec 23 1 1978
spec 22 9586 9687
spec 9686 112 9688
subst 9598 9600 9580 9683 9689
= 9552 8525
= 9551 1
+ 9572 252
+ 51 9693
* 13 9694
+ 5 17
+ 9589 569
+ 51 9697
* 9696 9698
= 9699 1
+ 9573 3263
+ 1 9701
+ 9702 9584
+ 9590 975
+ 5 9704
+ 9705 9593
= 9706 1
+ 9701 9584
+ 1 9708
+ 9704 9593
+ 5 9710
= 9711 8
+ 9704 1
+ 9590 3239
= 9713 9714
spec 9676 3263 9677
spec 9715 9584 9716
refl 9709
law 9718
subst 9712 9708 9586 9717 9719
+ 9705 1
+ 5 9713
= 9721 9722
spec 22 9701 9687
spec 9723 9584 9724
subst 9707 9709 9587 9720 9725
* 1 9694
* 5 9694
+ 9727 9728
* 5 9698
* 17 9698
+ 9730 9731
= 9732 1
+ 9702 9728
+ 9705 9731
= 9735 9721
= 9731 1
* 5 51
* 5 9693
+ 9738 9739
* 17 51
* 17 9697
+ 9741 9742
= 9743 1
+ 5 9739
+ 17 9742
= 9746 25
+ 9589 1
* 17 9748
+ 9591 70
= 9749 9750
* 112 8
+ 148 311
= 9752 9753
all 9754
spec 74 5 1978
spec 9755 9572 9756
spec 9751 252 9757
refl 9745
law 9759
subst 9747 9739 9583 9758 9760
+ 1 9742
= 9743 9762
refl 9740
law 9764
subst 9763 9738 5 4383 9765
subst 9744 9745 9584 9761 9766
* 17 289
+ 9741 70
= 9768 9769
spec 9755 51 9756
spec 9770 9693 9771
subst 9737 9740 9584 9767 9772
refl 9734
law 9774
subst 9736 9728 9584 9773 9775
+ 1 9731
= 9732 9777
= 9730 1
* 1 9693
+ 52 9780
* 5 9697
+ 9738 9782
= 9783 1
+ 1 9780
+ 5 9782
= 9786 8
* 5 9748
+ 9590 59
= 9788 9789
spec 74 1 1978
spec 73 9572 9791
spec 9790 252 9792
refl 9785
law 9794
subst 9787 9780 9701 9793 9795
+ 1 9782
= 9783 9797
spec 53 1 1978
refl 9781
law 9800
subst 9798 52 1 9799 9801
subst 9784 9785 9702 9796 9802
* 5 289
+ 9738 59
= 9804 9805
spec 73 51 9791
spec 9806 9693 9807
subst 9779 9781 9702 9803 9808
refl 9729
law 9810
subst 9778 9727 9702 9809 9811
subst 9733 9734 9703 9776 9812
* 9696 1
+ 59 70
= 9814 9815
spec 80 1 1978
spec 79 5 9817
spec 9816 9694 9818
subst 9700 9729 9703 9813 9819
subst 9700 9703 9587 9726 9820
* 13 7781
* 9696 7812
= 9823 9814
= 7812 1
+ 9693 51
+ 9697 51
= 9827 1
+ 51 252
+ 9572 9829
+ 9589 289
+ 51 9748
= 9831 9832
+ 9627 8
+ 9627 1
+ 5 9835
= 9834 9836
all 9837
spec 34 9572 1978
spec 9838 51 9839
spec 9833 252 9840
+ 9572 4713
+ 569 51
+ 9589 9843
= 9844 9748
+ 1 569
= 1527 9846
spec 15 252 1978
spec 9847 51 9848
refl 9842
law 9850
subst 9845 4713 9829 9849 9851
+ 9697 1
+ 9589 1527
= 9853 9854
+ 9627 5
+ 9856 1
= 9857 9834
all 9858
spec 23 9572 1978
spec 9859 252 9860
spec 9855 51 9861
subst 9828 9842 9830 9852 9862
subst 9828 9830 9694 9841 9863
s 9693
= 1 9827
+ 9693 0
s 9867
+ 9697 0
s 9869
= 9870 193
add0 9693
law 9872
refl 9868
law 9874
subst 9871 9867 9693 9873 9875
addS 9693 0
law 9877
subst 9828 9868 9865 9876 9878
refl 9826
law 9880
subst 9866 9826 9865 9879 9881
= 7812 193
= 7811 1
* 4699 252
* 9829 569
= 9886 1
+ 252 9572
spec 9847 9572 9848
+ 9225 9572
* 51 569
+ 9891 9589
+ 1 9589
= 9892 9893
spec 56 252 1978
refl 9890
law 9896
subst 9894 9225 252 9895 9897
* 9829 1
+ 55 3847
= 9899 9900
+ 51 5
* 9902 1
+ 55 59
= 9903 9904
all 9905
spec 80 51 1978
spec 9906 127 9907
spec 9901 252 9908
subst 9887 9890 9888 9898 9909
subst 9887 9888 9693 9889 9910
= 7811 4442
= 620 1
= 1 4713
= 4713 1
+ 127 0
s 9916
= 4308 193
add0 127
law 9919
refl 9917
law 9921
subst 9918 9916 127 9920 9922
addS 127 0
law 9924
subst 9915 9917 618 9923 9925
refl 4711
law 9927
subst 9914 4711 618 9926 9928
subst 9913 4711 4699 4716 9929
refl 7780
law 9931
subst 9912 618 4699 9930 9932
subst 9884 9885 9693 9911 9933
refl 7781
law 9935
subst 9883 7780 9693 9934 9936
subst 9825 9865 9826 9882 9937
subst 9825 9826 9694 9864 9938
refl 9822
law 9940
subst 9824 7781 9694 9939 9941
= 9551 7817
spec 9081 1 9082
refl 9547
law 9945
subst 9943 8 13 9944 9946
subst 9692 9822 9695 9942 9947
subst 9692 9695 9587 9821 9948
refl 9548
law 9950
subst 9691 9547 9587 9949 9951
subst 9582 9588 9580 9690 9952
subst 9581 9548 9580 9953 9951
+ 9577 9702
+ 5161 127
+ 9591 9956
+ 17 9957
+ 9958 9705
= 9959 1
+ 3263 9576
+ 9573 9961
+ 1 9962
+ 5 9963
+ 975 9957
+ 9590 9965
+ 5 9966
+ 17 9967
= 9968 1
+ 5 9962
+ 1 9970
+ 17 9966
+ 5 9972
= 9973 8
= 9972 1
+ 5 9961
+ 9573 9976
+ 17 9965
+ 9590 9978
= 9979 9609
+ 17 3239
+ 975 25
= 9981 9982
+ 5 113
= 9643 9984
all 9985
spec 34 5 1978
spec 9986 3263 9987
spec 9983 9576 9988
refl 9977
law 9990
subst 9980 9976 9578 9989 9991
+ 17 9609
+ 9590 25
= 9993 9994
spec 9986 9573 9987
spec 9995 9961 9996
subst 9975 9977 9579 9992 9997
refl 9971
law 9999
subst 9974 9970 9579 9998 10000
spec 9986 1 9987
spec 32 9962 10002
subst 9969 9971 9580 10001 10003
+ 9576 9702
+ 5 10005
+ 9957 9705
+ 17 10007
= 10008 25
= 10007 1
+ 3263 9575
+ 9573 10011
+ 1 10012
+ 9574 10013
+ 975 9956
+ 9590 10015
+ 5 10016
+ 9591 10017
= 10018 1
+ 9574 10012
+ 1 10020
+ 9591 10016
+ 5 10022
= 10023 8
= 10022 1
+ 9574 10011
+ 9573 10026
+ 9591 10015
+ 9590 10028
= 10029 9609
+ 9591 3239
+ 9591 1
+ 975 10032
= 10031 10033
+ 9628 1
+ 5 10035
= 9631 10036
all 10037
spec 34 9574 1978
spec 10038 3263 10039
spec 10034 9575 10040
refl 10027
law 10042
subst 10030 10026 9961 10041 10043
+ 9591 9609
+ 9590 10032
= 10045 10046
spec 10038 9573 10039
spec 10047 10011 10048
subst 10025 10027 9962 10044 10049
refl 10021
law 10051
subst 10024 10020 9962 10050 10052
+ 9591 8
+ 5 10032
= 10054 10055
spec 10038 1 10039
spec 10056 10012 10057
subst 10019 10021 9963 10053 10058
+ 9575 9702
+ 9574 10060
+ 9956 9705
+ 9591 10062
= 10063 10032
= 10062 1
+ 3263 112
+ 9573 10066
+ 1 10067
+ 253 10068
+ 975 127
+ 9590 10070
+ 5 10071
+ 5161 10072
= 10073 1
+ 253 10067
+ 1 10075
+ 5161 10071
+ 5 10077
= 10078 8
= 10077 1
+ 253 10066
+ 9573 10081
+ 5161 10070
+ 9590 10083
= 10084 9609
+ 5161 3239
+ 975 9624
= 10086 10087
+ 6032 8
+ 6032 1
+ 5 10090
= 10089 10091
all 10092
spec 34 253 1978
spec 10093 3263 10094
spec 10088 112 10095
refl 10082
law 10097
subst 10085 10081 10011 10096 10098
+ 5161 9609
+ 9590 9624
= 10100 10101
spec 10093 9573 10094
spec 10102 10066 10103
subst 10080 10082 10012 10099 10104
refl 10076
law 10106
subst 10079 10075 10012 10105 10107
+ 5161 8
+ 5 9624
= 10109 10110
spec 10093 1 10094
spec 10111 10067 10112
subst 10074 10076 10013 10108 10113
+ 112 9702
+ 253 10115
+ 127 9705
+ 5161 10117
= 10118 9624
= 10117 1
+ 112 9701
+ 1 10121
+ 127 9704
+ 5 10123
= 10124 8
= 10123 1
+ 112 3263
+ 9573 10127
+ 127 975
+ 9590 10129
= 10130 9609
= 128 8525
spec 15 112 1978
spec 10132 3263 10133
refl 10128
law 10135
subst 10131 10127 10066 10134 10136
+ 127 9609
+ 9590 128
= 10138 10139
+ 252 8
+ 5 1277
= 10141 10142
all 10143
spec 34 112 1978
spec 10144 9573 10145
spec 10140 3263 10146
subst 10126 10128 10067 10137 10147
refl 10122
law 10149
subst 10125 10121 10067 10148 10150
spec 10144 1 10145
spec 4706 9701 10152
subst 10120 10122 10068 10151 10153
refl 10116
law 10155
subst 10119 10115 10068 10154 10156
+ 9956 1
+ 5161 128
= 10158 10159
+ 6032 5
+ 10161 1
= 10162 10089
all 10163
spec 23 253 1978
spec 10164 112 10165
spec 10160 9702 10166
subst 10065 10116 10069 10157 10167
subst 10065 10069 10013 10114 10168
refl 10061
law 10170
subst 10064 10060 10013 10169 10171
+ 9957 1
+ 9591 10158
= 10173 10174
spec 9633 9575 9634
spec 10175 9702 10176
subst 10010 10061 10014 10172 10177
subst 10010 10014 9963 10059 10178
refl 10006
law 10180
subst 10009 10005 9963 10179 10181
+ 9958 1
+ 17 10173
= 10183 10184
spec 9645 9576 9646
spec 10185 9702 10186
subst 9960 10006 9964 10182 10187
subst 9960 9964 9580 10004 10188
+ 9577 8351
+ 9958 9564
= 10191 10183
= 9564 1
* 9694 1
* 9698 5
= 10195 1
* 9693 1
+ 55 10197
* 9697 5
+ 218 10199
= 10200 1
+ 1 10197
+ 5 10199
= 10203 8
= 10199 1
* 9572 1
+ 10206 3847
* 9589 5
* 569 5
+ 10208 10209
= 10210 1
+ 9573 3847
+ 9590 10209
= 10213 9609
* 569 1
= 10215 4442
spec 66 252 1978
spec 10216 1 10217
refl 10212
law 10219
subst 10214 3847 3263 10218 10220
+ 1 10209
= 10210 10222
= 10208 1
* 127 3263
* 252 975
= 10226 1
* 3765 252
* 253 1
* 5 3847
= 10229 10230
spec 85 127 4572
spec 10231 252 10232
* 3842 252
* 4586 569
= 10235 4442
= 3847 3263
spec 66 127 1978
spec 10237 1 10238
refl 10234
law 10240
subst 10236 3842 3765 10239 10241
= 1 10235
* 10209 1
* 569 59
= 10244 10245
all 10246
spec 86 127 1978
spec 10247 1 10248
spec 4589 252 10249
subst 10243 10234 10225 10250 10241
subst 10227 10234 10228 10242 10251
subst 10227 10228 9573 10233 10252
* 127 3847
* 252 10209
= 10255 3847
refl 10254
law 10257
subst 10256 3847 3263 10218 10258
* 9589 1
* 252 10215
= 10260 10261
spec 10247 252 10248
spec 10262 1 10263
subst 10224 10254 10225 10259 10264
subst 10224 10225 9573 10253 10265
refl 10207
law 10267
subst 10223 10206 9573 10266 10268
subst 10211 10212 9701 10221 10269
* 9697 1
+ 10260 10215
= 10271 10272
* 9856 1
* 9627 1
+ 10275 59
= 10274 10276
all 10277
spec 80 9572 1978
spec 10278 252 10279
spec 10273 1 10280
subst 10205 10207 9701 10270 10281
refl 10202
law 10283
subst 10204 10197 9701 10282 10284
+ 1 10199
= 10200 10286
spec 56 1 1978
refl 10198
law 10289
subst 10287 55 1 10288 10290
subst 10201 10202 9702 10285 10291
* 9698 1
+ 55 10271
= 10293 10294
spec 9906 9693 9907
spec 10295 1 10296
subst 10196 10198 9702 10292 10297
= 9564 64
subst 10299 7781 9694 9939 9567
subst 10193 10194 9702 10298 10300
refl 10190
law 10302
subst 10192 8351 9702 10301 10303
+ 1 9564
= 9570 10305
= 9561 1
= 9561 8525
= 9560 1
= 9560 70
refl 9554
law 10311
subst 10310 7781 9694 9939 10312
subst 10309 9728 9584 9773 10313
refl 9555
law 10315
subst 10308 9554 9584 10314 10316
subst 10307 9612 9577 9649 10317
+ 9555 8351
refl 10319
law 10320
subst 10306 9555 9577 10318 10321
subst 9571 10190 9955 10304 10322
subst 9571 9955 9580 10189 10323
subst 9571 9580 9548 9954 10324
subst 9563 8351 17 9569 10325
subst 9553 9555 569 9559 10326
mp 9549 9550 10327
intro 10328
mp 9546 1978 10329
intro 10330
gen 10331
mp 9540 1978 10332
intro 10333
dne 10334
mp 9537 1978 10335
intro 10336
gen 10337
mp 522 9532 10338
intro 10339
dne 10340
mp 536 9526 10341
intro 10342
intro 10343
intro 10344
gen 10345
gen 10346
gen 10347
gen 10348
gen 10349
mp 546 9519 10350
intro 10351
+ 4304 17
* 723 10353
+ 112 10354
= 10355 1
* 1 1424
* 17 112
* 1 10358
* 112 112
* 17 10360
* 1 10361
+ 17 10358
+ 5 10363
+ 10362 10364
+ 10359 10365
+ 10357 10366
+ 64 10367
* 5 10353
+ 10369 112
* 10370 618
+ 10371 17
= 1 10372
= 10372 1
+ 10362 10363
+ 10359 10375
+ 10357 10376
+ 64 10377
+ 10378 5
* 5 17
* 5 6171
* 112 127
* 5 10382
* 127 127
* 112 10384
* 5 10385
+ 112 10382
+ 10386 10387
+ 10383 10388
+ 10381 10389
+ 10380 10390
+ 10391 17
= 10392 1
+ 10377 5
+ 64 10394
+ 10390 17
+ 10380 10396
+ 10380 1
= 10397 10398
= 10396 1
+ 10376 5
+ 10357 10401
+ 10389 17
+ 10381 10403
+ 10381 1
= 10404 10405
= 10403 1
+ 10375 5
+ 10359 10408
+ 10388 17
+ 10383 10410
+ 10383 1
= 10411 10412
= 10410 1
+ 10363 5
+ 10362 10415
+ 10387 17
+ 10386 10417
+ 10386 1
= 10418 10419
= 10417 1
+ 5 10358
+ 17 10422
+ 112 25
+ 17 113
= 10424 10425
spec 4707 5 4708
spec 10426 10358 10427
+ 10358 5
+ 17 10429
+ 10382 17
+ 112 10431
= 10432 113
+ 10382 1
+ 1 10382
= 10434 10435
spec 15 10358 1978
spec 10436 5 10437
refl 10430
law 10439
subst 10433 10429 10422 10438 10440
+ 10387 1
+ 112 10434
= 10442 10443
spec 4726 10358 4727
spec 10444 5 10445
subst 10421 10430 10423 10441 10446
subst 10421 10423 10364 10428 10447
refl 10416
law 10449
subst 10420 10415 10364 10448 10450
+ 10388 1
+ 10386 10442
= 10452 10453
* 252 252
* 127 10455
* 17 10456
+ 10457 5
+ 10458 1
+ 10457 8
= 10459 10460
all 10461
spec 23 10362 1978
spec 10462 10363 10463
spec 10454 5 10464
subst 10414 10416 10365 10451 10465
refl 10409
law 10467
subst 10413 10408 10365 10466 10468
+ 10389 1
+ 10383 10452
= 10470 10471
* 17 9572
+ 10473 5
+ 10474 1
+ 10473 8
= 10475 10476
all 10477
spec 23 10359 1978
spec 10478 10375 10479
spec 10472 5 10480
subst 10407 10409 10366 10469 10481
refl 10402
law 10483
subst 10406 10401 10366 10482 10484
+ 10390 1
+ 10381 10470
= 10486 10487
* 17 854
+ 10489 5
+ 10490 1
+ 10489 8
= 10491 10492
all 10493
spec 23 10357 1978
spec 10494 10376 10495
spec 10488 5 10496
subst 10400 10402 10367 10485 10497
refl 10395
law 10499
subst 10399 10394 10367 10498 10500
+ 10391 1
+ 10380 10486
= 10502 10503
+ 10429 1
+ 10358 8
= 10505 10506
all 10507
spec 23 64 1978
spec 10508 10377 10509
spec 10504 5 10510
subst 10393 10395 10368 10501 10511
= 10372 42
= 10371 1
+ 10359 17
+ 64 10515
* 10516 4643
+ 10383 112
+ 10380 10518
* 10519 4699
= 10520 1
+ 64 10357
+ 10522 10376
+ 10380 10381
+ 10524 1
+ 10380 10405
= 10525 10526
spec 10508 10357 10509
spec 10527 10376 10528
* 64 4643
* 10515 4643
+ 10530 10531
* 10380 4699
* 10518 4699
+ 10533 10534
= 10535 1
+ 10522 10531
+ 10524 10534
= 10538 10525
= 10534 1
+ 10359 10362
+ 10541 10363
+ 10383 10386
+ 10543 1
+ 10383 10419
= 10544 10545
spec 10478 10362 10479
spec 10546 10363 10547
* 10359 4643
* 17 4643
+ 10549 10550
* 10383 4699
* 112 4699
+ 10552 10553
= 10554 1
+ 10541 10550
+ 10543 10553
= 10557 10544
= 10553 1
+ 9741 10358
* 112 51
+ 10561 10382
= 10562 10435
spec 53 17 1978
refl 10560
law 10565
subst 10563 9741 17 10564 10566
* 112 289
+ 10561 311
= 10568 10569
* 127 8
+ 3917 3842
= 10571 10572
all 10573
spec 74 17 1978
spec 10574 51 10575
spec 10570 112 10576
subst 10559 10560 10363 10567 10577
refl 10556
law 10579
subst 10558 10550 10363 10578 10580
+ 1 10553
= 10554 10582
= 10552 1
* 10359 51
* 10359 112
+ 10585 10586
* 10383 51
* 10383 127
+ 10588 10589
= 10590 1
+ 10359 10586
+ 10383 10589
= 10593 10412
= 10589 1
* 10358 112
* 1 10596
* 10382 127
* 5 10598
= 10599 59
* 10382 1
* 112 3842
= 10601 10602
all 4585
spec 86 17 1978
spec 10604 112 10605
spec 10603 112 10606
refl 10597
law 10608
subst 10600 10596 10361 10607 10609
* 10383 1
* 5 10601
= 10611 10612
spec 85 10358 4572
spec 10613 112 10614
subst 10595 10597 10362 10610 10615
refl 10592
law 10617
subst 10594 10586 10362 10616 10618
+ 1 10589
= 10590 10620
spec 53 10359 1978
refl 10587
law 10623
subst 10621 10585 10359 10622 10624
subst 10591 10592 10541 10619 10625
* 10383 289
+ 10588 10611
= 10627 10628
* 10473 8
* 10473 5
* 10473 1
+ 10631 10632
= 10630 10633
all 10634
spec 74 10359 1978
spec 10635 51 10636
spec 10629 112 10637
subst 10584 10587 10541 10626 10638
refl 10551
law 10640
subst 10583 10549 10541 10639 10641
subst 10555 10556 10542 10581 10642
* 10518 1
+ 10611 311
= 10644 10645
* 10474 1
+ 10632 59
= 10647 10648
all 10649
spec 80 10359 1978
spec 10650 17 10651
spec 10646 4643 10652
subst 10540 10551 10542 10643 10653
subst 10540 10542 10376 10548 10654
refl 10537
law 10656
subst 10539 10531 10376 10655 10657
+ 1 10534
= 10535 10659
= 10533 1
* 64 51
* 64 112
+ 10662 10663
* 10380 51
* 10380 127
+ 10665 10666
= 10667 1
+ 64 10663
+ 10380 10666
= 10670 10398
* 10380 1
* 5 70
= 10672 10673
spec 85 5 4572
spec 10674 112 10675
refl 10669
law 10677
subst 10671 10663 10357 10676 10678
+ 1 10666
= 10667 10680
spec 53 64 1978
refl 10664
law 10683
subst 10681 10662 64 10682 10684
subst 10668 10669 10522 10679 10685
* 10380 289
+ 10665 10672
= 10687 10688
* 10358 8
* 10358 5
* 10358 1
+ 10691 10692
= 10690 10693
all 10694
spec 74 64 1978
spec 10695 51 10696
spec 10689 112 10697
subst 10661 10664 10522 10686 10698
refl 10532
law 10700
subst 10660 10530 10522 10699 10701
subst 10536 10537 10523 10658 10702
* 10519 1
+ 10672 10644
= 10704 10705
* 10429 1
+ 10692 59
= 10707 10708
all 10709
spec 80 64 1978
spec 10710 10515 10711
spec 10706 4643 10712
subst 10521 10532 10523 10703 10713
subst 10521 10523 10378 10529 10714
* 10516 356
* 10519 618
= 10717 10704
= 618 1
spec 10132 51 10133
= 1 4711
= 4711 1
= 9917 193
add0 112
law 10724
refl 4678
law 10726
subst 10723 4416 112 10725 10727
addS 112 0
law 10729
subst 10722 4678 356 10728 10730
refl 4674
law 10732
subst 10721 4674 356 10731 10733
subst 10719 4674 4643 10720 10734
refl 10716
law 10736
subst 10718 356 4643 10735 10737
* 1 618
= 10371 10739
= 10370 1
+ 64 10359
+ 10742 17
+ 10380 10383
+ 10744 1
+ 10380 10412
= 10745 10746
spec 10508 10359 10509
spec 10747 17 10748
= 10370 4670
= 10369 1
* 1 10422
* 5 25
+ 10380 59
= 10753 10754
spec 73 5 9791
spec 10755 10358 10756
= 10369 59
= 10353 1
= 10353 42
spec 4576 17 4577
refl 502
law 10762
subst 10760 406 10358 10761 10763
subst 10759 10429 10422 10438 10764
refl 505
law 10766
subst 10758 502 10422 10765 10767
subst 10751 10752 10742 10757 10768
refl 506
law 10770
subst 10750 505 10742 10769 10771
subst 10741 10743 10516 10749 10772
refl 507
law 10774
subst 10740 506 10516 10773 10775
subst 10514 10716 10517 10738 10776
subst 10514 10517 10378 10715 10777
refl 508
law 10779
subst 10513 507 10378 10778 10780
subst 10374 10379 10368 10512 10781
subst 10373 508 10368 10782 10780
+ 10362 10422
+ 10359 10784
+ 10357 10785
+ 64 10786
+ 17 10787
+ 17 10382
+ 10386 10789
+ 10383 10790
+ 10381 10791
+ 10380 10792
+ 112 10793
= 10794 1
+ 17 10786
+ 64 10796
+ 112 10792
+ 10380 10798
= 10799 10398
= 10798 1
+ 17 10785
+ 10357 10802
+ 112 10791
+ 10381 10804
= 10805 10405
= 10804 1
+ 17 10784
+ 10359 10808
+ 112 10790
+ 10383 10810
= 10811 10412
= 10810 1
+ 10362 10423
+ 112 10789
+ 10386 10815
= 10816 10419
refl 10814
law 10818
subst 10817 10423 10364 10428 10819
+ 112 10419
+ 10386 113
= 10821 10822
spec 4707 10362 4708
spec 10823 10422 10824
subst 10813 10814 10365 10820 10825
refl 10809
law 10827
subst 10812 10808 10365 10826 10828
+ 112 10412
+ 10383 113
= 10830 10831
spec 4707 10359 4708
spec 10832 10784 10833
subst 10807 10809 10366 10829 10834
refl 10803
law 10836
subst 10806 10802 10366 10835 10837
+ 112 10405
+ 10381 113
= 10839 10840
spec 4707 10357 4708
spec 10841 10785 10842
subst 10801 10803 10367 10838 10843
refl 10797
law 10845
subst 10800 10796 10367 10844 10846
+ 112 10398
+ 10380 113
= 10848 10849
spec 4707 64 4708
spec 10850 10786 10851
subst 10795 10797 10368 10847 10852
= 10355 113
= 10354 1
+ 1 1080
+ 51 10856
* 10857 10422
+ 5 939
+ 51 10859
* 10860 10789
= 10861 1
+ 10357 10541
+ 64 10863
+ 10422 10864
+ 10381 10543
+ 10380 10866
+ 10789 10867
= 10868 1
+ 10362 10358
+ 10359 10870
+ 10357 10871
+ 64 10872
+ 5 10873
+ 10386 10382
+ 10383 10875
+ 10381 10876
+ 10380 10877
+ 17 10878
= 10879 1
+ 5 10872
+ 64 10881
+ 17 10877
+ 10380 10883
= 10884 10398
= 10883 1
+ 5 10871
+ 10357 10887
+ 17 10876
+ 10381 10889
= 10890 10405
= 10889 1
+ 5 10870
+ 10359 10893
+ 17 10875
+ 10383 10895
= 10896 10412
+ 17 10419
+ 10386 25
= 10898 10899
spec 9986 10362 9987
spec 10900 10358 10901
refl 10894
law 10903
subst 10897 10893 10784 10902 10904
+ 17 10412
+ 10383 25
= 10906 10907
spec 9986 10359 9987
spec 10908 10870 10909
subst 10892 10894 10785 10905 10910
refl 10888
law 10912
subst 10891 10887 10785 10911 10913
+ 17 10405
+ 10381 25
= 10915 10916
spec 9986 10357 9987
spec 10917 10871 10918
subst 10886 10888 10786 10914 10919
refl 10882
law 10921
subst 10885 10881 10786 10920 10922
+ 17 10398
+ 10380 25
= 10924 10925
spec 9986 64 9987
spec 10926 10872 10927
subst 10880 10882 10787 10923 10928
+ 10358 10864
+ 5 10930
+ 10382 10867
+ 17 10932
= 10933 25
= 10932 1
+ 10358 10863
+ 64 10936
+ 10382 10866
+ 10380 10938
= 10939 10398
= 10938 1
+ 10358 10541
+ 10357 10942
+ 10382 10543
+ 10381 10944
= 10945 10405
= 10944 1
+ 10358 10362
+ 10359 10948
+ 10382 10386
+ 10383 10950
= 10951 10412
spec 10436 10362 10437
refl 10949
law 10954
subst 10952 10948 10870 10953 10955
+ 10382 10412
+ 10383 10434
= 10957 10958
+ 9572 8
+ 9572 1
+ 5 10961
= 10960 10962
all 10963
spec 34 10358 1978
spec 10964 10359 10965
spec 10959 10362 10966
subst 10947 10949 10871 10956 10967
refl 10943
law 10969
subst 10946 10942 10871 10968 10970
+ 10382 10405
+ 10381 10434
= 10972 10973
spec 10964 10357 10965
spec 10974 10541 10975
subst 10941 10943 10872 10971 10976
refl 10937
law 10978
subst 10940 10936 10872 10977 10979
+ 10382 10398
+ 10380 10434
= 10981 10982
spec 10964 64 10965
spec 10983 10863 10984
subst 10935 10937 10873 10980 10985
refl 10931
law 10987
subst 10934 10930 10873 10986 10988
+ 10789 1
+ 17 10434
= 10990 10991
spec 9645 10358 9646
spec 10992 10864 10993
subst 10869 10931 10874 10989 10994
subst 10869 10874 10787 10929 10995
* 51 10422
* 10856 10422
+ 10997 10998
* 51 10789
* 10859 10789
+ 11000 11001
= 11002 1
+ 10422 10998
+ 10789 11001
= 11005 10990
= 11001 1
+ 10357 10362
+ 10742 11008
+ 10381 10386
+ 10744 11010
= 11011 1
+ 10359 11008
+ 64 11013
+ 10383 11010
+ 10380 11015
= 11016 10398
+ 10383 10405
+ 10381 10412
= 11018 11019
+ 10473 1
+ 5 11021
= 10476 11022
all 11023
spec 34 10359 1978
spec 11024 10357 11025
spec 11020 10362 11026
refl 11014
law 11028
subst 11017 11013 10863 11027 11029
spec 10747 11008 10748
subst 11012 11014 10864 11030 11031
* 1080 10422
+ 10752 11033
* 5 10789
* 939 10789
+ 11035 11036
= 11037 1
+ 10742 11033
+ 10744 11036
= 11040 10745
= 11036 1
* 1080 5
* 1080 10358
+ 11043 11044
* 939 17
* 939 10382
+ 11046 11047
= 11048 1
+ 10357 11044
+ 10381 11047
= 11051 10405
= 11047 1
* 112 10358
* 1 11054
* 127 10382
* 5 11056
= 11057 59
= 11056 1
* 406 112
* 4304 127
= 11061 3765
refl 11060
law 11063
subst 11062 406 10358 10761 11064
= 1 11061
* 4304 1
* 127 311
= 11067 11068
spec 4590 17 4591
spec 11069 112 11070
subst 11066 11060 11054 11071 11064
subst 11059 11060 10596 11065 11072
subst 11059 10596 10361 10607 11073
refl 11055
law 11075
subst 11058 11054 10361 11074 11076
spec 4571 10358 4573
subst 11053 11055 10362 11077 11078
refl 11050
law 11080
subst 11052 11044 10362 11079 11081
+ 1 11047
= 11048 11083
= 11046 1
* 1 148
* 5 146
= 11087 59
spec 4576 5 4577
refl 11086
law 11090
subst 11088 148 1424 11089 11091
spec 4571 5 4573
subst 11085 11086 10357 11092 11093
refl 11045
law 11095
subst 11084 11043 10357 11094 11096
subst 11049 11050 11008 11082 11097
* 939 25
+ 11046 4569
= 11099 11100
* 17 252
* 11102 8
* 11102 5
* 11102 1
+ 11104 11105
= 11103 11106
all 11107
spec 74 1080 1978
spec 11108 5 11109
spec 11101 10358 11110
subst 11042 11045 11008 11098 11111
refl 11039
law 11113
subst 11041 11033 11008 11112 11114
+ 1 11036
= 11037 11116
refl 11034
law 11118
subst 11117 10752 10742 10757 11119
subst 11038 11039 11009 11115 11120
* 10859 1
+ 59 4569
= 11122 11123
spec 79 1080 9817
spec 11124 10422 11125
subst 11007 11034 11009 11121 11126
subst 11007 11009 10864 11032 11127
refl 11004
law 11129
subst 11006 10998 10864 11128 11130
+ 1 11001
= 11002 11132
= 11000 1
* 51 10358
+ 218 11135
* 51 10382
+ 5360 11137
= 11138 1
+ 5 11135
+ 17 11137
= 11141 25
spec 56 10358 1978
refl 11140
law 11144
subst 11142 11135 10358 11143 11145
+ 1 11137
= 11138 11147
spec 56 5 1978
refl 11136
law 11150
subst 11148 218 5 11149 11151
subst 11139 11140 10422 11146 11152
* 51 25
+ 5360 55
= 11154 11155
* 51 8
+ 218 55
= 11157 11158
all 11159
spec 74 51 1978
spec 11160 5 11161
spec 11156 10358 11162
subst 11134 11136 10422 11153 11163
refl 10999
law 11165
subst 11133 10997 10422 11164 11166
subst 11003 11004 10865 11131 11167
* 10860 1
+ 55 11122
= 11169 11170
spec 9906 10856 9907
spec 11171 10422 11172
subst 10862 10999 10865 11168 11173
subst 10862 10865 10787 10996 11174
* 10857 502
* 10860 10353
= 11177 11169
refl 11176
law 11179
subst 11178 502 10422 10765 11180
* 1 10353
= 10354 11182
= 723 1
+ 10856 51
+ 10859 51
= 11186 1
+ 51 1080
+ 1 11188
+ 5 289
+ 51 8
= 11190 11191
spec 34 1 1978
spec 33 51 11193
spec 11192 1080 11194
+ 1080 51
+ 1 11196
+ 939 51
+ 5 11198
= 11199 8
+ 939 1
+ 1 939
= 11201 11202
spec 15 1080 1978
spec 11203 51 11204
refl 11197
law 11206
subst 11200 11196 11188 11205 11207
+ 10859 1
+ 5 11201
= 11209 11210
spec 22 1080 9687
spec 11211 51 11212
subst 11187 11197 11189 11208 11213
subst 11187 11189 10857 11195 11214
s 10856
= 1 11186
+ 10856 0
s 11218
+ 10859 0
s 11220
= 11221 193
add0 10856
law 11223
refl 11219
law 11225
subst 11222 11218 10856 11224 11226
addS 10856 0
law 11228
subst 11187 11219 11216 11227 11229
refl 11185
law 11231
subst 11217 11185 11216 11230 11232
= 723 193
= 625 1
* 4643 1
* 4699 5
= 11237 1
+ 55 311
+ 218 3917
= 11240 1
+ 1 311
+ 5 3917
= 11243 8
refl 11242
law 11245
subst 11244 311 1080 4578 11246
+ 1 3917
= 11240 11248
refl 11239
law 11250
subst 11249 55 1 10288 11251
subst 11241 11242 10856 11247 11252
* 4699 1
+ 55 3842
= 11254 11255
spec 9906 112 9907
spec 11256 1 11257
subst 11238 11239 10856 11253 11258
= 625 64
refl 361
law 11261
subst 11260 356 4643 10735 11262
subst 11235 11236 10856 11259 11263
refl 501
law 11265
subst 11234 361 10856 11264 11266
subst 11184 11216 11185 11233 11267
subst 11184 11185 10857 11215 11268
refl 503
law 11270
subst 11183 501 10857 11269 11271
subst 10855 11176 10858 11181 11272
subst 10855 10858 10787 11175 11273
refl 504
law 11275
subst 10854 503 10787 11274 11276
subst 10356 10788 10368 10853 11277
subst 10356 10368 508 10783 11278
gen 11279
gen 11280
gen 11281
gen 11282
mp 513 10352 11283
intro 11284
imp 480 9112
all 11286
imp 11287 89
all 11288
imp 11289 89
imp 204 11290
all 11291
spec 11291 1 1978
spec 92 1 1978
mp 92 11293 11294
intro 11295
imp 360 9112
all 11297
imp 11298 89
all 11299
imp 11300 89
imp 436 11301
imp 11291 11302
all 11303
= 7 0
imp 11305 89
all 11306
imp 11307 89
imp 11308 491
all 11309
imp 11310 89
all 11311
imp 11312 89
imp 97 11313
ind 11291
* 6 112
s 11316
* 11317 1
* 238 0
s 11319
= 11318 11320
imp 11321 89
all 11322
imp 11323 89
imp 11308 11324
all 11325
spec 11311 0 1978
spec 181 1 1978
imp 97 186
imp 236 11329
imp 108 5471
imp 1359 11331
all 11332
spec 125 193 1978
spec 11333 0 11334
spec 11330 1 11335
mp 11308 11336 1978
mp 97 11337 2510
mp 180 11328 11338
intro 11339
dne 11340
intro 11341
gen 11342
mp 11326 11327 11343
intro 11344
intro 11345
mp 11314 11315 11346
spec 8310 5 8311
mp 102 11348 8313
mp 436 11349 1978
mp 204 1978 11350
= 7 618
imp 11352 89
all 11353
imp 11354 89
* 7812 17
s 11356
= 9122 11357
imp 11358 89
all 11359
imp 11360 89
imp 11355 11361
all 11362
imp 11363 89
all 11364
imp 11365 89
* 441 5
= 11367 9318
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
all 11372
* 571 5
= 11374 9329
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 9103 11381
imp 2312 11382
imp 7810 11383
imp 1263 11384
imp 1573 7856
imp 302 11386
all 11387
* 742 5
s 9354
= 11389 11390
imp 11391 89
all 11392
imp 11393 89
imp 11394 89
all 11395
imp 11396 89
imp 436 11397
imp 2369 11398
imp 11388 11399
imp 1655 11400
all 11401
= 59 747
imp 11403 89
all 11404
imp 11405 89
imp 421 11406
imp 302 11407
all 11408
* 775 5
* 7094 1
s 11411
= 11410 11412
imp 11413 89
all 11414
imp 11415 89
imp 11416 89
all 11417
imp 11418 89
imp 436 11419
imp 432 11420
imp 11409 11421
imp 1774 11422
all 11423
all 11424
spec 457 112 1978
spec 11425 17 11426
spec 11402 17 11427
spec 11385 5 11428
mp 417 11429 1978
mp 428 11430 1978
mp 2280 11431 2448
mp 797 11432 1978
= 7 620
imp 11434 89
all 11435
imp 11436 89
* 9459 17
s 11438
= 9487 11439
imp 11440 89
all 11441
imp 11442 89
imp 11437 11443
all 11444
imp 11445 89
all 11446
imp 11447 89
= 7 846
imp 11449 89
all 11450
imp 11451 89
* 8060 1
* 8091 17
s 11454
= 11453 11455
imp 11456 89
all 11457
imp 11458 89
imp 11452 11459
all 11460
imp 11461 89
all 11462
imp 11463 89
* 127 11439
+ 11465 17
* 9459 11466
s 11467
= 9487 11468
imp 11469 89
all 11470
imp 11471 89
imp 11437 11472
all 11473
* 17 9318
+ 11475 1
spec 11462 11476 1978
* 775 1
= 11478 5
imp 11479 89
all 11480
imp 11481 89
s 9564
* 9171 11483
* 112 11483
+ 11485 5
* 7812 11486
s 11487
= 1 11468
* 9459 1
s 11490
* 127 11491
+ 11492 1
* 9459 11493
s 11494
* 9461 11491
= 11495 11496
* 8091 1
s 11498
* 5 11499
+ 11500 1
* 8091 11501
s 11502
* 8091 5
s 11504
* 11505 11499
= 11503 11506
all 11507
spec 468 7812 1978
spec 11508 112 11509
spec 11497 5 11510
refl 11488
law 11512
subst 11489 11488 11484 11511 11513
= 1 127
imp 11515 89
* 9461 11439
= 9487 11517
imp 11518 89
all 11519
imp 11520 89
* 8091 252
s 11522
= 11478 11523
imp 11524 89
all 11525
imp 11526 89
* 11523 5
= 11478 11528
imp 11529 89
all 11530
imp 11531 89
imp 11527 11532
= 9411 17
imp 11534 89
all 11535
imp 11536 89
= 9411 69
imp 11538 89
all 11539
imp 11540 89
imp 11537 11541
all 11542
* 193 569
s 11544
spec 322 11545 1978
spec 11543 9171 11546
spec 11533 11483 11547
= 7 252
imp 11549 89
all 11550
imp 11551 89
= 11453 11523
imp 11553 89
all 11554
imp 11555 89
imp 2761 11556
spec 11557 1 1978
spec 209 127 9055
spec 325 1 1978
spec 324 127 11560
mp 11437 11561 1978
mp 1333 11559 11562
mp 11516 11563 1978
mp 11552 11558 11564
mp 9491 11548 11565
mp 11521 1978 11566
intro 11567
* 8091 112
s 11569
* 11523 11570
= 11453 11571
imp 11572 89
all 11573
imp 11574 89
subst 2773 1 127 1978 2848
* 846 747
s 11577
* 11578 1
= 11579 5
imp 11580 89
all 11581
imp 11582 89
* 11483 9171
= 1 11517
* 9461 1
* 1 9461
= 11586 11587
spec 66 9171 1978
spec 11588 11483 11589
refl 11484
law 11591
subst 11585 11484 11584 11590 11592
* 7064 1
= 11594 11439
imp 11595 89
all 11596
imp 11597 89
= 11579 11570
imp 11599 89
all 11600
imp 11601 89
* 11570 5
= 11579 11603
imp 11604 89
all 11605
imp 11606 89
imp 11602 11607
* 1691 780
s 11609
* 11610 1
= 11611 17
imp 11612 89
all 11613
imp 11614 89
= 11611 69
imp 11616 89
all 11617
imp 11618 89
imp 11615 11619
all 11620
spec 322 7035 1978
spec 11621 11483 11622
spec 11608 9171 11623
* 7035 17
= 11625 11483
spec 11596 17 1978
mp 11626 11627 1978
intro 11628
mp 11598 11624 11629
subst 11583 11584 11484 11593 11630
subst 11575 127 1 11576 11631
mp 11521 1978 11632
intro 11633
mp 11516 11568 11634
intro 11635
dne 11636
subst 11482 11484 11488 11514 11637
intro 11638
gen 11639
mp 11474 11477 11640
intro 11641
mp 11464 1978 11642
intro 11643
gen 11644
mp 11370 1978 11645
intro 11646
dne 11647
mp 11448 1978 11648
intro 11649
gen 11650
mp 11373 11433 11651
intro 11652
dne 11653
mp 11366 1978 11654
intro 11655
gen 11656
mp 11289 11351 11657
intro 11658
dne 11659
intro 11660
intro 11661
gen 11662
mp 11304 11347 11663
mp 11292 11296 11664
intro 11665
intro 11666
gen 11667
gen 11668
mp 500 11285 11669
intro 11670
s 148
* 17 11672
+ 11673 5
* 112 11674
s 11675
= 11676 1
* 17 17
* 5 11678
* 1 11679
+ 6002 10380
+ 11680 11681
+ 51 11682
s 406
* 11684 11672
= 1 11685
= 11685 1
+ 51 10380
+ 51 6002
* 11688 11689
+ 51 10358
+ 51 1424
* 11691 11692
= 11693 1
+ 11680 10380
+ 11689 11695
* 5 10361
+ 11697 10358
+ 11692 11698
= 11699 1
+ 6002 11695
+ 51 11701
+ 1424 11698
+ 51 11703
= 11704 289
+ 11697 1
+ 1424 11706
+ 1424 1
+ 11697 11708
= 11707 11709
+ 6171 8
+ 6171 1
+ 5 11712
= 11711 11713
all 11714
spec 34 6002 1978
spec 11715 11680 11716
spec 11710 10380 11717
refl 11702
law 11719
subst 11705 11701 11682 11718 11720
+ 11692 1
+ 51 11708
= 11722 11723
+ 9902 1
= 11725 11191
all 11726
spec 23 51 1978
spec 11727 6002 11728
spec 11724 11695 11729
subst 11700 11702 11683 11721 11730
* 51 11689
* 10380 11689
+ 11732 11733
* 51 11692
* 10358 11692
+ 11735 11736
= 11737 1
+ 11689 11733
+ 11692 11736
= 11740 11722
= 11736 1
+ 10380 11680
+ 10358 1
+ 1 10358
= 11744 11745
spec 15 10380 1978
spec 11746 11680 11747
* 10380 6002
+ 10665 11749
* 10358 51
* 10358 1424
+ 11751 11752
= 11753 1
+ 10380 11749
+ 10358 11752
= 11756 11744
= 11752 1
* 1 11678
* 5 11759
* 5 10360
* 17 11761
= 11762 1
* 64 11678
spec 10674 11678 10675
* 59 11678
* 69 10360
* 1 10360
= 11767 11768
= 70 6002
spec 66 5 1978
spec 11770 1 11771
refl 11766
law 11773
subst 11769 59 64 11772 11774
= 1 11767
* 148 1
* 112 59
= 11777 11778
all 11779
spec 86 5 1978
spec 11780 1 11781
spec 84 11678 11782
subst 11776 11766 11760 11783 11774
subst 11763 11766 11764 11775 11784
subst 11763 11764 11680 11765 11785
* 17 6002
* 5 11787
* 112 1424
* 17 11789
= 11790 70
= 11789 1
* 6002 17
* 1424 1
* 5 311
= 11794 11795
spec 85 17 4572
spec 11796 17 11797
* 70 17
* 148 112
= 11800 1080
= 311 1080
spec 66 17 1978
spec 11802 1 11803
refl 11799
law 11805
subst 11801 70 6002 11804 11806
= 1 11800
spec 10604 1 10605
spec 11779 17 11809
subst 11808 11799 11787 11810 11806
subst 11792 11799 11793 11807 11811
subst 11792 11793 11759 11798 11812
refl 11788
law 11814
subst 11791 11787 11759 11813 11815
* 17 311
= 10692 11817
spec 11780 17 11781
spec 11818 6002 11819
subst 11758 11788 11760 11816 11820
subst 11758 11760 11680 11786 11821
refl 11755
law 11823
subst 11757 11749 11680 11822 11824
+ 1 11752
= 11753 11826
spec 53 10380 1978
refl 11750
law 11829
subst 11827 10665 10380 11828 11830
subst 11754 11755 11743 11825 11831
* 10358 289
+ 11751 10692
= 11833 11834
* 10382 8
* 10382 5
+ 11837 10601
= 11836 11838
all 11839
spec 74 10380 1978
spec 11840 51 11841
spec 11835 6002 11842
subst 11742 11750 11743 11832 11843
subst 11742 11743 11695 11748 11844
refl 11739
law 11846
subst 11741 11733 11695 11845 11847
+ 1 11736
= 11737 11849
= 11735 1
* 51 51
* 51 6002
+ 11852 11853
* 51 1424
+ 11852 11855
= 11856 1
+ 51 11853
+ 51 11855
= 11859 289
spec 56 6002 1978
refl 11858
law 11862
subst 11860 11853 6002 11861 11863
+ 1 11855
= 11856 11865
spec 56 51 1978
refl 11854
law 11868
subst 11866 11852 51 11867 11869
subst 11857 11858 11689 11864 11870
* 51 289
+ 11852 55
= 11872 11873
spec 11160 51 11161
spec 11874 6002 11875
subst 11851 11854 11689 11871 11876
refl 11734
law 11878
subst 11850 11732 11689 11877 11879
subst 11738 11739 11696 11848 11880
* 11691 1
+ 55 10692
= 11882 11883
spec 9906 10380 9907
spec 11884 11689 11885
subst 11694 11734 11696 11881 11886
subst 11694 11696 11683 11731 11887
* 11688 459
* 11691 11672
= 11890 11882
= 11672 1
+ 6002 51
+ 1 1424
= 11708 11894
spec 15 6002 1978
spec 11895 51 11896
s 6002
+ 1424 51
= 1 11899
= 11899 1
+ 6002 0
s 11902
+ 1424 0
s 11904
= 11905 193
add0 6002
law 11907
refl 11903
law 11909
subst 11906 11902 6002 11908 11910
addS 6002 0
law 11912
subst 11901 11903 11898 11911 11913
refl 11893
law 11915
subst 11900 11893 11898 11914 11916
= 11672 193
refl 459
law 11919
subst 11918 70 6002 11804 11920
subst 11892 11898 11893 11917 11921
subst 11892 11893 11689 11897 11922
refl 11889
law 11924
subst 11891 459 11689 11923 11925
* 1 11672
= 11685 11927
= 11684 1
+ 10380 51
spec 11746 51 11747
s 10380
+ 10358 51
= 1 11933
= 11933 1
+ 10380 0
s 11936
+ 10358 0
s 11938
= 11939 193
add0 10380
law 11941
refl 11937
law 11943
subst 11940 11936 10380 11942 11944
addS 10380 0
law 11946
subst 11935 11937 11932 11945 11947
refl 11930
law 11949
subst 11934 11930 11932 11948 11950
= 11684 193
spec 11802 5 11803
refl 464
law 11954
subst 11952 69 10380 11953 11955
subst 11929 11932 11930 11951 11956
subst 11929 11930 11688 11931 11957
refl 465
law 11959
subst 11928 464 11688 11958 11960
subst 11687 11889 11690 11926 11961
subst 11687 11690 11683 11888 11962
subst 11686 465 11683 11963 11960
+ 11682 51
+ 1424 10358
+ 11697 11966
+ 11967 51
= 11968 1
+ 51 11681
+ 11680 11970
+ 11697 289
+ 51 11706
= 11972 11973
* 17 10385
+ 11975 8
+ 11975 1
+ 5 11977
= 11976 11978
all 11979
spec 34 11680 1978
spec 11980 51 11981
spec 11974 11681 11982
+ 11681 51
+ 11680 11984
+ 11966 51
+ 11697 11986
= 11987 11706
= 11986 1
+ 6002 11688
+ 1424 289
= 11991 11723
spec 11715 51 11716
spec 11992 10380 11993
+ 6002 11930
+ 1424 11933
= 11996 11708
refl 11995
law 11998
subst 11997 11930 11688 11931 11999
+ 11966 1
+ 1424 11744
= 12001 12002
+ 6171 5
+ 12004 1
= 12005 11711
all 12006
spec 23 6002 1978
spec 12007 10380 12008
spec 12003 51 12009
subst 11989 11995 11990 12000 12010
subst 11989 11990 11970 11994 12011
refl 11985
law 12013
subst 11988 11984 11970 12012 12014
+ 11967 1
+ 11697 12001
= 12016 12017
+ 11975 5
+ 12019 1
= 12020 11976
all 12021
spec 23 11680 1978
spec 12022 11681 12023
spec 12018 51 12024
subst 11969 11985 11971 12015 12025
subst 11969 11971 11683 11983 12026
s 11682
= 1 11968
+ 11682 0
s 12030
+ 11967 0
s 12032
= 12033 193
add0 11682
law 12035
refl 12031
law 12037
subst 12034 12030 11682 12036 12038
addS 11682 0
law 12040
subst 11969 12031 12028 12039 12041
refl 11965
law 12043
subst 12029 11965 12028 12042 12044
= 11676 193
= 11675 1
* 1 10380
+ 12048 5
+ 1 12049
* 17 12050
* 5 10358
+ 12052 17
+ 5 12053
* 112 12054
= 12055 1
* 17 12049
+ 70 12057
* 112 12053
+ 148 12059
= 12060 1
+ 6002 12057
+ 1424 12059
= 12063 11708
= 12059 1
* 17 12048
+ 12066 69
* 112 12052
+ 12068 406
= 12069 1
+ 11680 69
+ 11697 406
= 12072 11706
refl 12071
law 12074
subst 12073 69 10380 11953 12075
+ 1 406
= 12069 12077
= 12068 1
* 17 10380
* 1 12080
* 5 11054
= 12082 59
= 11054 1
* 10380 17
spec 11818 17 11819
* 69 17
= 11060 1080
refl 12087
law 12089
subst 12088 69 10380 11953 12090
= 1 11060
* 406 1
* 112 70
= 12093 12094
spec 10604 5 10605
spec 12095 17 12096
subst 12092 12087 12080 12097 12090
subst 12084 12087 12085 12091 12098
subst 12084 12085 11679 12086 12099
refl 12081
law 12101
subst 12083 12080 11679 12100 12102
* 6002 10380
spec 11796 10380 11797
* 70 10380
* 148 10358
= 12107 10359
refl 12106
law 12109
subst 12108 70 6002 11804 12110
= 1 12107
spec 11779 10380 11809
subst 12112 12106 12066 12113 12110
subst 12079 12106 12104 12111 12114
subst 12079 12104 12081 12105 12115
subst 12079 12081 11680 12103 12116
refl 12067
law 12118
subst 12078 12066 11680 12117 12119
subst 12070 12071 11695 12076 12120
+ 12052 1
* 112 12122
+ 12068 311
= 12123 12124
spec 10574 12048 10575
spec 12125 5 12126
subst 12065 12067 11695 12121 12127
refl 12062
law 12129
subst 12064 12057 11695 12128 12130
+ 1 12059
= 12060 12132
refl 12058
law 12134
subst 12133 70 6002 11804 12135
subst 12061 12062 11701 12131 12136
spec 10574 1 10575
spec 9754 12049 12138
subst 12056 12058 11701 12137 12139
subst 12056 11701 11682 11718 12140
= 11675 311
= 11674 1
+ 12049 1
+ 12053 5
= 12145 1
+ 12048 13
+ 12052 8
+ 5 12122
= 12148 12149
* 17 10382
+ 12151 8
+ 12151 1
+ 5 12153
= 12152 12154
all 12155
spec 34 12048 1978
spec 12156 1 12157
spec 12150 5 12158
+ 12048 8
+ 12052 18
= 12161 12122
refl 12160
law 12163
subst 12162 8 13 9944 12164
+ 12053 1
+ 12052 25
= 12166 12167
+ 12151 5
+ 12169 1
= 12170 12152
all 12171
spec 23 12048 1978
spec 12172 5 12173
spec 12168 1 12174
subst 12146 12160 12147 12165 12175
subst 12146 12147 12050 12159 12176
= 11674 13
= 11673 1
* 5 11689
* 17 11692
= 12181 1
+ 5 12048
spec 9081 12048 9082
* 5 6002
+ 9738 12185
* 17 1424
+ 9741 12187
= 12188 1
+ 5 12185
+ 17 12187
= 12191 25
= 12187 1
* 64 17
spec 10674 17 10675
* 59 17
* 69 112
= 12197 1080
refl 12196
law 12199
subst 12198 59 64 11772 12200
= 1 12197
spec 84 17 11782
subst 12202 12196 12185 12203 12200
subst 12193 12196 12194 12201 12204
subst 12193 12194 12048 12195 12205
refl 12190
law 12207
subst 12192 12185 12048 12206 12208
+ 1 12187
= 12188 12210
refl 12186
law 12212
subst 12211 9738 5 4383 12213
subst 12189 12190 12183 12209 12214
spec 9770 6002 9771
subst 12182 12186 12183 12215 12216
subst 12182 12183 12049 12184 12217
= 11673 70
refl 460
law 12220
subst 12219 459 11689 11923 12221
subst 12179 12180 12049 12218 12222
refl 461
law 12224
subst 12178 460 12049 12223 12225
subst 12143 12144 12050 12177 12226
refl 462
law 12228
subst 12142 461 12050 12227 12229
subst 12047 12051 11682 12141 12230
refl 463
law 12232
subst 12046 462 11682 12231 12233
subst 11677 12028 11965 12045 12234
subst 11677 11965 11683 12027 12235
subst 11677 11683 465 11964 12236
gen 12237
gen 12238
gen 12239
mp 469 11671 12240
intro 12241
* 6413 5
* 7035 1
s 12244
= 12243 12245
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
all 12250
imp 12251 89
= 58 252
imp 12253 89
all 12254
spec 7809 193 1978
spec 293 1 1978
mp 293 12256 12257
imp 692 186
imp 7660 12259
spec 11333 17 11334
spec 12260 112 12261
+ 193 5
= 12263 17
spec 478 5 1978
+ 6 17
= 12266 1
+ 51 13
+ 168 5
= 1 12269
= 12269 1
+ 4641 5
= 12272 1
+ 51 18
= 12274 289
refl 11191
law 12276
subst 12275 8 13 9944 12277
+ 4641 1
+ 51 25
= 12279 12280
spec 11727 5 11728
spec 12281 1 12282
subst 12273 11191 12268 12278 12283
= 12269 13
= 168 1
+ 5 51
spec 9081 51 9082
= 1 4669
= 4669 1
+ 5 0
s 12291
= 4677 193
add0 5
law 12294
refl 12292
law 12296
subst 12293 12291 5 12295 12297
addS 5 0
law 12299
subst 12290 12292 6 12298 12300
refl 12287
law 12302
subst 12289 12287 6 12301 12303
subst 12286 12287 9902 12288 12304
refl 7
law 12306
subst 12285 6 9902 12305 12307
subst 12271 11725 12268 12284 12308
subst 12270 7 12268 12309 12307
+ 289 5
spec 11727 1 11728
spec 11726 5 12312
= 12266 42
= 6 1
+ 1 51
spec 15 1 1978
spec 14 51 12317
= 1 12287
= 12287 1
+ 1 0
s 12321
= 12292 193
add0 1
law 12324
refl 12322
law 12326
subst 12323 12321 1 12325 12327
addS 1 0
law 12329
subst 12320 12322 193 12328 12330
refl 12316
law 12332
subst 12319 12316 193 12331 12333
subst 12315 12316 289 12318 12334
refl 12263
law 12336
subst 12314 193 289 12335 12337
subst 12267 12311 12268 12313 12338
subst 12267 12268 7 12310 12339
subst 12267 7 17 1978 12340
mp 12264 12265 12341
intro 12342
mp 480 12262 12343
mp 2656 12344 1978
mp 9103 12258 12345
* 7950 5
s 11594
= 12347 12348
imp 12349 89
all 12350
imp 12351 89
imp 12352 89
all 12353
imp 12354 89
* 6413 1
* 6412 6412
* 6412 12357
s 12358
= 12356 12359
imp 12360 89
all 12361
= 289 6412
imp 12363 89
all 12364
imp 12365 89
spec 404 437 1978
= 289 625
imp 12368 89
all 12369
imp 12370 89
imp 302 12371
imp 9265 12372
spec 309 168 1978
spec 12373 252 12374
mp 9261 12375 9296
mp 1655 12376 1978
mp 12366 12367 12377
* 620 747
s 12379
* 12380 5
s 11579
= 12381 12382
imp 12383 89
all 12384
imp 12385 89
imp 12386 89
all 12387
imp 12388 89
* 618 17
* 618 7949
* 12390 12391
+ 12392 5
* 7950 12393
= 12394 12348
imp 12395 89
all 12396
imp 12397 89
* 356 6412
* 2808 12399
+ 12400 1
spec 12387 12401 1978
* 6413 12401
* 7035 12400
s 12404
= 12403 12405
spec 12396 12400 1978
= 12394 1
* 6413 12400
+ 12409 12356
* 7950 12392
+ 12411 12347
= 12412 1
+ 12409 12359
* 7949 7949
* 7949 12415
s 12416
+ 12411 12417
= 12418 1
* 570 12400
s 12420
+ 12409 12421
* 6973 12392
s 12423
+ 12411 12424
= 12425 1
+ 6413 570
* 12427 12400
s 12428
+ 7950 6973
* 12430 12392
s 12431
* 1 12392
s 12433
= 12432 12434
= 1 7064
= 7064 1
+ 356 168
* 12438 569
s 12439
+ 618 356
* 12441 576
s 12442
= 12443 1
+ 6412 570
s 12445
= 1 12430
+ 7950 1
+ 7949 1
s 12449
= 12448 12450
spec 11 6412 1978
spec 12451 570 12452
refl 12427
law 12454
subst 12447 12427 12446 12453 12455
= 12443 193
* 12441 1
+ 628 361
= 12458 12459
+ 620 5
* 12461 1
+ 8539 59
= 12462 12463
all 12464
spec 80 356 1978
spec 12465 168 12466
spec 12460 569 12467
refl 12440
law 12469
subst 12457 12439 12445 12468 12470
subst 12444 12446 12427 12456 12471
s 4465
= 7064 12473
+ 356 17
s 12475
= 1 12441
addS 356 17
law 12478
refl 12438
law 12480
subst 12477 12438 12476 12479 12481
= 620 193
+ 618 112
= 1 12484
refl 12475
law 12486
subst 12485 12475 127 1978 12487
refl 618
law 12489
subst 12483 127 12475 12488 12490
subst 9913 12476 12438 12482 12491
refl 7035
law 12493
subst 12474 618 12438 12492 12494
subst 12437 12440 12427 12472 12495
subst 12436 7035 12427 12496 12494
refl 12429
law 12498
subst 12435 12427 7035 12497 12499
+ 12409 12420
s 12501
+ 12411 12423
s 12503
= 12504 193
= 1 12431
* 12430 1
* 7950 1
* 6973 1
+ 12508 12509
= 12507 12510
+ 12380 5
* 12512 1
* 12380 1
+ 12514 59
= 12513 12515
all 12516
spec 80 6413 1978
spec 12517 570 12518
spec 12511 12400 12519
refl 12428
law 12521
subst 12506 12428 12501 12520 12522
refl 12502
law 12524
subst 12505 12501 12428 12523 12525
addS 12409 12420
law 12527
subst 12426 12502 12429 12526 12528
subst 12426 12429 12405 12500 12529
+ 12411 193
= 12418 12531
= 1 12423
= 12423 1
* 168 2808
* 569 12399
* 12535 12536
* 576 12391
* 1 12538
= 12539 12416
* 356 12390
= 1 12541
= 12541 1
* 168 5
* 356 12544
* 356 17
* 618 12546
= 12547 628
refl 12545
law 12549
subst 12548 12544 569 1978 12550
+ 12052 1424
+ 10380 12552
+ 5 12553
= 1 12547
= 12547 1
+ 5 10380
* 4643 12557
* 4699 10363
= 12559 1
+ 12557 12552
+ 10363 1
+ 17 11744
= 12562 12563
spec 9645 10380 9646
spec 12564 12552 12565
* 51 12557
* 112 12557
+ 12567 12568
* 51 10363
* 127 10363
+ 12570 12571
= 12572 1
+ 12557 12568
+ 10363 12571
= 12575 12562
= 12571 1
+ 1424 12052
+ 1 6171
= 11712 12579
spec 15 1424 1978
spec 12580 12052 12581
* 112 10380
+ 148 12583
* 127 10358
+ 146 12585
= 12586 1
+ 1424 12583
+ 6171 12585
= 12589 11712
= 12585 1
* 5 406
* 17 4304
= 12593 70
refl 12592
law 12595
subst 12594 406 10358 10761 12596
* 1424 17
* 6171 1
* 17 3842
= 12599 12600
spec 11780 112 11781
spec 12601 17 12602
* 148 17
* 146 112
= 12605 1080
refl 12604
law 12607
subst 12606 148 1424 11089 12608
= 1 12605
* 146 1
* 127 70
= 12611 12612
spec 4590 5 4591
spec 12613 17 12614
subst 12610 12604 12583 12615 12608
subst 12591 12604 12598 12609 12616
subst 12591 12598 12592 12603 12617
subst 12591 12592 12052 12597 12618
refl 12588
law 12620
subst 12590 12583 12052 12619 12621
+ 1 12585
= 12586 12623
refl 12584
law 12625
subst 12624 148 1424 11089 12626
subst 12587 12588 12578 12622 12627
* 127 25
+ 146 3842
= 12629 12630
* 252 8
+ 4586 3847
= 12632 12633
all 12634
spec 74 112 1978
spec 12635 5 12636
spec 12631 10380 12637
subst 12577 12584 12578 12628 12638
subst 12577 12578 12552 12582 12639
refl 12574
law 12641
subst 12576 12568 12552 12640 12642
+ 1 12571
= 12572 12644
= 12570 1
* 51 10380
+ 218 12647
+ 5360 11135
= 12649 1
+ 5 12647
+ 17 11135
= 12652 25
spec 56 10380 1978
refl 12651
law 12655
subst 12653 12647 10380 12654 12656
+ 1 11135
= 12649 12658
refl 12648
law 12660
subst 12659 218 5 11149 12661
subst 12650 12651 12557 12657 12662
spec 11156 10380 11162
subst 12646 12648 12557 12663 12664
refl 12569
law 12666
subst 12645 12567 12557 12665 12667
subst 12573 12574 12561 12643 12668
spec 11256 12557 11257
subst 12560 12569 12561 12669 12670
subst 12560 12561 12554 12566 12671
* 4643 12544
* 4699 12546
= 12674 11254
= 12546 1
* 4641 5
* 4643 17
= 12678 1
+ 218 69
+ 5360 406
= 12681 1
+ 5 69
+ 17 406
= 12684 25
refl 12683
law 12686
subst 12685 69 10380 11953 12687
= 12681 12077
refl 12680
law 12690
subst 12689 218 5 11149 12691
subst 12682 12683 12557 12688 12692
= 11236 11239
spec 9906 17 9907
spec 12694 5 12695
subst 12679 12680 12557 12693 12696
= 12546 6002
refl 12544
law 12699
subst 12698 168 4641 4689 12700
subst 12676 12677 12557 12697 12701
refl 12673
law 12703
subst 12675 12544 12557 12702 12704
* 1 12546
= 12547 12706
subst 12707 356 4643 10735 12550
subst 12556 12673 12558 12705 12708
subst 12556 12558 12554 12672 12709
subst 12555 12545 12554 12710 12550
+ 5 1424
* 4641 12712
+ 17 6171
* 4643 12714
= 12715 1
+ 10380 12052
+ 12712 12717
+ 10358 12151
+ 12714 12719
= 12720 1
+ 1424 12717
+ 5 12722
+ 6171 12719
+ 17 12724
= 12725 25
= 12724 1
+ 10380 12578
+ 6171 12151
+ 10358 12729
= 12730 11744
refl 12728
law 12732
subst 12731 12578 12552 12582 12733
+ 6171 11744
+ 10358 11712
= 12735 12736
+ 854 8
+ 854 1
+ 5 12739
= 12738 12740
all 12741
spec 34 1424 1978
spec 12742 10380 12743
spec 12737 12052 12744
subst 12727 12728 12553 12734 12745
refl 12723
law 12747
subst 12726 12722 12553 12746 12748
+ 12714 1
+ 17 11712
= 12750 12751
spec 9645 1424 9646
spec 12752 12717 12753
subst 12721 12723 12554 12749 12754
* 51 12712
* 17 12712
+ 12756 12757
* 51 12714
* 112 12714
+ 12759 12760
= 12761 1
+ 12712 12757
+ 12714 12760
= 12764 12750
= 12760 1
+ 69 12187
* 112 6171
+ 406 12768
= 12769 1
+ 10380 12187
+ 10358 12768
= 12772 11744
= 12768 1
* 10380 112
spec 11818 112 11819
* 406 127
= 12777 3765
refl 12197
law 12779
subst 12778 69 10380 11953 12780
= 1 12777
spec 12095 112 12096
subst 12782 12197 12187 12783 12780
subst 12774 12197 12775 12781 12784
subst 12774 12775 12052 12776 12785
refl 12771
law 12787
subst 12773 12187 12052 12786 12788
+ 1 12768
= 12769 12790
refl 12767
law 12792
subst 12791 69 10380 11953 12793
subst 12770 12771 12717 12789 12794
* 112 25
+ 406 311
= 12796 12797
spec 10574 5 10575
spec 12798 1424 12799
subst 12766 12767 12717 12795 12800
refl 12763
law 12802
subst 12765 12757 12717 12801 12803
+ 1 12760
= 12761 12805
= 12759 1
+ 218 11855
* 51 6171
+ 5360 12809
= 12810 1
+ 5 11855
+ 17 12809
= 12813 25
spec 56 1424 1978
refl 12812
law 12816
subst 12814 11855 1424 12815 12817
+ 1 12809
= 12810 12819
refl 12808
law 12821
subst 12820 218 5 11149 12822
subst 12811 12812 12712 12818 12823
spec 11156 1424 11162
subst 12807 12808 12712 12824 12825
refl 12758
law 12827
subst 12806 12756 12712 12826 12828
subst 12762 12763 12718 12804 12829
spec 12694 12712 12695
subst 12716 12758 12718 12830 12831
subst 12716 12718 12554 12755 12832
* 4641 2808
* 4643 12390
= 12835 11236
= 12390 1
* 4643 5
* 4699 17
= 12839 1
+ 218 148
+ 5360 146
= 12842 1
+ 5 148
+ 17 146
= 12845 25
refl 12844
law 12847
subst 12846 148 1424 11089 12848
+ 1 146
= 12842 12850
refl 12841
law 12852
subst 12851 218 5 11149 12853
subst 12843 12844 12712 12849 12854
spec 11256 5 11257
subst 12840 12841 12712 12855 12856
= 12390 6002
refl 2808
law 12859
subst 12858 356 4643 10735 12860
subst 12837 12838 12712 12857 12861
refl 12834
law 12863
subst 12836 2808 12712 12862 12864
* 1 12390
= 12541 12866
refl 12535
law 12868
subst 12867 168 4641 4689 12869
subst 12543 12834 12713 12865 12870
subst 12543 12713 12554 12833 12871
subst 12543 12554 12545 12711 12872
subst 12543 12545 6412 12551 12873
subst 12542 12535 6412 12874 12869
* 7949 1
= 12876 12416
= 1 12538
= 12538 1
* 569 356
* 12880 6412
* 576 618
* 12882 7949
* 1 7949
= 12883 12884
* 576 1
= 12886 4465
spec 66 569 1978
spec 12887 356 12888
refl 12881
law 12890
subst 12885 12880 6412 12889 12891
= 1 12883
* 12882 1
* 576 628
= 12894 12895
* 747 5
* 12897 1
* 747 59
= 12898 12899
all 12900
spec 86 569 1978
spec 12901 356 12902
spec 12896 6412 12903
subst 12893 12881 12536 12904 12891
subst 12879 12881 12357 12892 12905
refl 12536
law 12907
subst 12878 12536 12357 12906 12908
refl 12358
law 12910
subst 12877 12357 12536 12909 12911
subst 12540 6412 12535 12875 12912
* 12390 1
* 6973 12914
* 12541 12886
= 12915 12916
* 7019 59
* 747 1
* 625 12919
= 12918 12920
all 12921
* 5274 59
* 1053 70
= 12923 12924
all 12925
all 12926
spec 412 168 1978
spec 12927 569 12928
spec 12922 2808 12929
spec 12917 12399 12930
subst 12534 12537 12358 12913 12931
refl 12420
law 12933
subst 12533 12420 12358 12932 12934
refl 12414
law 12936
subst 12532 12358 12420 12935 12937
subst 12419 12422 12405 12530 12938
+ 12411 1
= 12412 12940
refl 12410
law 12942
subst 12941 12356 12359 1978 12943
subst 12413 12414 12405 12939 12944
+ 12392 1
* 7950 12946
+ 12411 12508
= 12947 12948
* 12380 8
+ 12381 12514
= 12950 12951
all 12952
spec 74 6413 1978
spec 12953 12400 12954
spec 12949 1 12955
subst 12408 12410 12405 12945 12956
mp 12406 12407 12957
intro 12958
mp 12398 12402 12959
intro 12960
mp 12389 1978 12961
intro 12962
gen 12963
mp 12362 12378 12964
intro 12965
dne 12966
mp 12355 1978 12967
intro 12968
gen 12969
mp 12255 12346 12970
intro 12971
dne 12972
mp 12252 1978 12973
intro 12974
gen 12975
mp 435 1978 12976
intro 12977
dne 12978
intro 12979
intro 12980
intro 12981
intro 12982
gen 12983
gen 12984
gen 12985
gen 12986
mp 458 12242 12987
intro 12988
* 4304 69
= 12990 1
* 112 83
* 112 69
* 127 12993
= 12994 1
* 112 10673
* 146 148
= 1 12997
spec 12613 70 12614
refl 408
law 13000
subst 12998 408 12996 12999 13001
= 12994 3842
= 12993 1
* 17 148
= 1 13005
= 13005 1
= 13005 70
refl 10673
law 13009
subst 13008 70 6002 11804 13010
subst 13007 12185 12048 12206 13011
subst 13006 10673 12048 13012 13010
* 17 64
= 12583 1
* 1 69
= 12592 59
refl 13016
law 13018
subst 13017 69 10380 11953 13019
* 6002 5
spec 11796 5 11797
* 70 5
= 12604 6002
refl 13023
law 13025
subst 13024 70 6002 11804 13026
= 1 12604
spec 11779 5 11809
subst 13028 13023 13014 13029 13026
subst 13015 13023 13021 13027 13030
subst 13015 13021 13016 13022 13031
subst 13015 13016 12048 13020 13032
= 12993 311
refl 83
law 13035
subst 13034 59 64 11772 13036
subst 13004 13014 12048 13033 13037
subst 13004 12048 10673 13013 13038
refl 12992
law 13040
subst 13003 83 10673 13039 13041
subst 12995 12996 408 13002 13042
spec 11069 59 11070
subst 12991 12992 408 13043 13044
gen 13045
gen 13046
gen 13047
gen 13048
mp 413 12989 13049
intro 13050
spec 395 1 1978
mp 302 13052 1978
* 168 1
* 17 11678
s 13055
= 13054 13056
imp 13057 89
all 13058
imp 13059 89
s 59
* 6 13061
= 13062 399
spec 13058 13061 1978
s 64
* 193 13065
* 1 1
* 1 13067
s 13068
= 13066 13069
subst 2462 5 193 1978 2508
* 6 5
s 13072
* 6654 13073
= 13074 1
+ 13067 13068
+ 13067 13076
+ 13067 13077
+ 1 13078
+ 1 13079
+ 1 13080
+ 51 13081
+ 51 13082
* 193 193
* 193 13084
s 13085
* 6 6
* 6 13087
s 13088
= 1 13089
= 13089 1
+ 13082 51
+ 397 398
+ 397 13093
+ 397 13094
+ 5 13095
+ 5 13096
+ 5 13097
+ 51 13098
+ 13099 51
= 13100 1
+ 13081 51
+ 51 13102
+ 13098 51
+ 51 13104
= 13105 289
= 13104 1
+ 51 13080
+ 1 13108
spec 11192 13080 11194
+ 13080 51
+ 1 13111
+ 13097 51
+ 5 13113
= 13114 8
= 13113 1
+ 51 13079
+ 1 13117
spec 11192 13079 11194
+ 13079 51
+ 1 13120
+ 13096 51
+ 5 13122
= 13123 8
= 13122 1
+ 51 13078
+ 1 13126
spec 11192 13078 11194
+ 13078 51
+ 1 13129
+ 13095 51
+ 5 13131
= 13132 8
= 13131 1
+ 51 13077
+ 13067 13135
+ 397 289
+ 397 1
+ 51 13138
= 13137 13139
+ 11678 8
+ 11678 1
+ 5 13142
= 13141 13143
all 13144
spec 34 13067 1978
spec 13145 51 13146
spec 13140 13077 13147
+ 13077 51
+ 13067 13149
+ 13094 51
+ 397 13151
= 13152 13138
= 13151 1
+ 51 13076
+ 13067 13155
spec 13140 13076 13147
+ 13076 51
+ 13067 13158
+ 13093 51
+ 397 13160
= 13161 13138
= 13160 1
+ 51 13068
+ 13067 13164
spec 13140 13068 13147
+ 13068 51
+ 13067 13167
+ 398 51
+ 397 13169
= 13170 13138
+ 398 1
+ 1 398
= 13172 13173
spec 15 13068 1978
spec 13174 51 13175
refl 13168
law 13177
subst 13171 13167 13164 13176 13178
+ 13093 1
+ 397 13172
= 13180 13181
+ 11678 5
+ 13183 1
= 13184 13141
all 13185
spec 23 13067 1978
spec 13186 13068 13187
spec 13182 51 13188
subst 13163 13168 13165 13179 13189
subst 13163 13165 13155 13166 13190
refl 13159
law 13192
subst 13162 13158 13155 13191 13193
+ 13094 1
+ 397 13180
= 13195 13196
spec 13186 13076 13187
spec 13197 51 13198
subst 13154 13159 13156 13194 13199
subst 13154 13156 13135 13157 13200
refl 13150
law 13202
subst 13153 13149 13135 13201 13203
+ 13095 1
+ 397 13195
= 13205 13206
spec 13186 13077 13187
spec 13207 51 13208
subst 13134 13150 13136 13204 13209
subst 13134 13136 13126 13148 13210
refl 13130
law 13212
subst 13133 13129 13126 13211 13213
+ 13096 1
+ 5 13205
= 13215 13216
spec 22 13078 9687
spec 13217 51 13218
subst 13125 13130 13127 13214 13219
subst 13125 13127 13117 13128 13220
refl 13121
law 13222
subst 13124 13120 13117 13221 13223
+ 13097 1
+ 5 13215
= 13225 13226
spec 22 13079 9687
spec 13227 51 13228
subst 13116 13121 13118 13224 13229
subst 13116 13118 13108 13119 13230
refl 13112
law 13232
subst 13115 13111 13108 13231 13233
+ 13098 1
+ 5 13225
= 13235 13236
spec 22 13080 9687
spec 13237 51 13238
subst 13107 13112 13109 13234 13239
subst 13107 13109 13082 13110 13240
refl 13103
law 13242
subst 13106 13102 13082 13241 13243
+ 13099 1
+ 51 13235
= 13245 13246
spec 11727 13081 11728
spec 13247 51 13248
subst 13101 13103 13083 13244 13249
s 13082
= 1 13100
+ 13082 0
s 13253
+ 13099 0
s 13255
= 13256 193
add0 13082
law 13258
refl 13254
law 13260
subst 13257 13253 13082 13259 13261
addS 13082 0
law 13263
subst 13101 13254 13251 13262 13264
refl 13092
law 13266
subst 13252 13092 13251 13265 13267
= 13089 193
= 13088 1
+ 1 13067
+ 1 13271
+ 51 13272
* 289 13273
+ 5 397
+ 5 13275
+ 51 13276
* 9902 13277
= 13278 1
+ 1 13077
+ 13273 13280
+ 5 13094
+ 13277 13282
= 13283 1
+ 13272 13280
+ 51 13285
+ 13276 13282
+ 51 13287
= 13288 289
= 13287 1
+ 13271 13280
+ 1 13291
+ 13275 13282
+ 5 13293
= 13294 8
= 13293 1
+ 13067 13280
+ 1 13297
+ 397 13282
+ 5 13299
= 13300 8
+ 397 8
+ 5 13138
= 13302 13303
spec 13145 1 13146
spec 13304 13077 13305
refl 13298
law 13307
subst 13301 13297 13079 13306 13308
+ 13275 1
= 13310 13303
spec 22 13067 9687
spec 13311 13280 13312
subst 13296 13298 13080 13309 13313
refl 13292
law 13315
subst 13295 13291 13080 13314 13316
+ 13276 1
+ 5 13310
= 13318 13319
spec 22 13271 9687
spec 13320 13280 13321
subst 13290 13292 13081 13317 13322
refl 13286
law 13324
subst 13289 13285 13081 13323 13325
+ 13277 1
+ 51 13318
= 13327 13328
spec 11727 13272 11728
spec 13329 13280 13330
subst 13284 13286 13082 13326 13331
* 51 13273
* 1 13273
+ 13333 13334
* 51 13277
* 5 13277
+ 13336 13337
= 13338 1
+ 13273 13334
+ 13277 13337
= 13341 13327
= 13337 1
* 1 13272
+ 52 13344
* 5 13276
+ 9738 13346
= 13347 1
+ 1 13344
+ 5 13346
= 13350 8
= 13346 1
* 1 13271
+ 13067 13353
* 5 13275
+ 397 13355
= 13356 13138
* 5 8
+ 397 59
= 13358 13359
spec 73 1 9791
spec 13360 13067 13361
refl 13354
law 13363
subst 13357 13353 13076 13362 13364
spec 13360 13271 13361
subst 13352 13354 13077 13365 13366
refl 13349
law 13368
subst 13351 13344 13077 13367 13369
+ 1 13346
= 13347 13371
refl 13345
law 13373
subst 13372 52 1 9799 13374
subst 13348 13349 13280 13370 13375
spec 9806 13272 9807
subst 13343 13345 13280 13376 13377
refl 13340
law 13379
subst 13342 13334 13280 13378 13380
+ 1 13337
= 13338 13382
= 13336 1
* 51 13272
+ 11852 13385
* 51 13276
+ 11852 13387
= 13388 1
+ 51 13385
+ 51 13387
= 13391 289
= 13387 1
* 51 13271
+ 55 13394
* 51 13275
+ 218 13396
= 13397 1
+ 1 13394
+ 5 13396
= 13400 8
= 13396 1
* 51 13067
+ 55 13403
* 51 397
+ 218 13405
= 13406 1
+ 1 13403
+ 5 13405
= 13409 8
spec 56 13067 1978
refl 13408
law 13412
subst 13410 13403 13067 13411 13413
+ 1 13405
= 13406 13415
refl 13404
law 13417
subst 13416 55 1 10288 13418
subst 13407 13408 13271 13414 13419
spec 11160 1 11161
spec 11159 13067 13421
subst 13402 13404 13271 13420 13422
refl 13399
law 13424
subst 13401 13394 13271 13423 13425
+ 1 13396
= 13397 13427
refl 13395
law 13429
subst 13428 55 1 10288 13430
subst 13398 13399 13272 13426 13431
spec 11159 13271 13421
subst 13393 13395 13272 13432 13433
refl 13390
law 13435
subst 13392 13385 13272 13434 13436
+ 1 13387
= 13388 13438
refl 13386
law 13440
subst 13439 11852 51 11867 13441
subst 13389 13390 13273 13437 13442
spec 11874 13272 11875
subst 13384 13386 13273 13443 13444
refl 13335
law 13446
subst 13383 13333 13273 13445 13447
subst 13339 13340 13281 13381 13448
spec 9906 1 9907
spec 9905 13273 13450
subst 13279 13335 13281 13449 13451
subst 13279 13281 13082 13332 13452
* 289 13084
* 9902 13087
= 13455 9903
= 13087 1
* 289 289
* 9902 9902
= 13459 1
+ 289 13271
spec 11726 13271 12312
* 1 289
+ 11872 13463
* 51 9902
* 5 9902
+ 13465 13466
= 13467 1
+ 289 13463
+ 9902 13466
= 13470 11725
= 13466 1
+ 52 13067
+ 9738 397
+ 1 397
= 13474 13475
refl 13473
law 13477
subst 13476 52 1 9799 13478
spec 9806 1 9807
subst 13472 13473 13271 13479 13480
refl 13469
law 13482
subst 13471 13463 13271 13481 13483
+ 1 13466
= 13467 13485
= 13465 1
+ 11852 218
= 13488 1
+ 51 55
+ 51 218
= 13491 289
refl 13490
law 13493
subst 13492 55 1 10288 13494
+ 1 218
= 13488 13496
refl 11873
law 13498
subst 13497 11852 51 11867 13499
subst 13489 13490 289 13495 13500
spec 11874 1 11875
subst 13487 11873 289 13501 13502
refl 13464
law 13504
subst 13486 11872 289 13503 13505
subst 13468 13469 13461 13484 13506
spec 9905 289 13450
subst 13460 13464 13461 13507 13508
subst 13460 13461 13273 13462 13509
* 289 193
* 9902 6
= 13512 9903
refl 13511
law 13514
subst 13513 193 289 12335 13515
* 1 6
= 13087 13517
refl 13084
law 13519
subst 13518 193 289 12335 13520
subst 13457 13511 13458 13516 13521
subst 13457 13458 13273 13510 13522
refl 13454
law 13524
subst 13456 13084 13273 13523 13525
* 1 13087
= 13088 13527
refl 13085
law 13529
subst 13528 193 289 12335 13530
subst 13270 13454 13274 13526 13531
subst 13270 13274 13082 13453 13532
refl 13086
law 13534
subst 13269 13085 13082 13533 13535
subst 13091 13251 13092 13268 13536
subst 13091 13092 13083 13250 13537
subst 13090 13086 13083 13538 13535
+ 51 289
+ 51 13271
* 13540 13541
+ 51 9902
+ 51 13275
* 13543 13544
= 13545 1
+ 1 13280
+ 51 13547
+ 13541 13548
+ 5 13282
+ 51 13550
+ 13544 13551
= 13552 1
+ 13271 13548
+ 51 13554
+ 13275 13551
+ 51 13556
= 13557 289
= 13556 1
+ 13067 13548
+ 1 13560
+ 397 13551
+ 5 13562
= 13563 8
= 13562 1
+ 13067 13547
+ 51 13566
+ 397 13550
+ 51 13568
= 13569 289
= 13568 1
spec 13304 13280 13305
subst 13571 13298 13080 13309 13572
refl 13567
law 13574
subst 13570 13566 13080 13573 13575
spec 13140 13547 13147
subst 13565 13567 13108 13576 13577
refl 13561
law 13579
subst 13564 13560 13108 13578 13580
spec 13311 13548 13312
subst 13559 13561 13109 13581 13582
subst 13559 13109 13082 13110 13583
refl 13555
law 13585
subst 13558 13554 13082 13584 13586
+ 13544 1
+ 51 13310
= 13588 13589
spec 11727 13271 11728
spec 13590 13548 13591
subst 13553 13555 13083 13587 13592
* 51 13541
* 289 13541
+ 13594 13595
* 51 13544
* 9902 13544
+ 13597 13598
= 13599 1
+ 13541 13595
+ 13544 13598
= 13602 13588
= 13598 1
+ 1 13076
+ 13541 13605
+ 5 13093
+ 13544 13607
= 13608 1
+ 13271 13605
+ 51 13610
+ 13275 13607
+ 51 13612
= 13613 289
= 13612 1
+ 13067 13605
+ 1 13616
+ 397 13607
+ 5 13618
= 13619 8
spec 13304 13076 13305
refl 13617
law 13622
subst 13620 13616 13280 13621 13623
spec 13311 13605 13312
subst 13615 13617 13547 13624 13625
refl 13611
law 13627
subst 13614 13610 13547 13626 13628
spec 13590 13605 13591
subst 13609 13611 13548 13629 13630
* 1 13541
+ 13594 13632
* 5 13544
+ 13597 13634
= 13635 1
+ 13541 13632
+ 13544 13634
= 13638 13588
= 13634 1
+ 52 13353
+ 9738 13355
= 13642 1
+ 1 13353
+ 5 13355
= 13645 8
refl 13644
law 13647
subst 13646 13353 13076 13362 13648
+ 1 13355
= 13642 13650
refl 13641
law 13652
subst 13651 52 1 9799 13653
subst 13643 13644 13605 13649 13654
spec 9806 13271 9807
subst 13640 13641 13605 13655 13656
refl 13637
law 13658
subst 13639 13632 13605 13657 13659
+ 1 13634
= 13635 13661
= 13597 1
+ 11852 13394
+ 11852 13396
= 13665 1
+ 51 13394
+ 51 13396
= 13668 289
refl 13667
law 13670
subst 13669 13394 13271 13423 13671
= 13665 13427
refl 13664
law 13674
subst 13673 11852 51 11867 13675
subst 13666 13667 13541 13672 13676
spec 11874 13271 11875
subst 13663 13664 13541 13677 13678
refl 13633
law 13680
subst 13662 13594 13541 13679 13681
subst 13636 13637 13606 13660 13682
spec 9905 13541 13450
subst 13604 13633 13606 13683 13684
subst 13604 13606 13548 13631 13685
refl 13601
law 13687
subst 13603 13595 13548 13686 13688
+ 1 13598
= 13599 13690
refl 13596
law 13692
subst 13691 13594 13541 13679 13693
subst 13600 13601 13549 13689 13694
* 13543 1
+ 55 9903
= 13696 13697
spec 9906 289 9907
spec 13698 13541 13699
subst 13546 13596 13549 13695 13700
subst 13546 13549 13083 13593 13701
* 193 1
s 13703
* 13540 13704
* 13543 13073
= 13706 13696
= 13073 1
+ 13271 51
+ 13275 51
= 13710 1
+ 51 13067
+ 1 13712
spec 11192 13067 11194
+ 13067 51
+ 1 13715
+ 397 51
+ 5 13717
= 13718 8
= 13138 13475
spec 15 13067 1978
spec 13720 51 13721
refl 13716
law 13723
subst 13719 13715 13712 13722 13724
spec 13311 51 13312
subst 13711 13716 13713 13725 13726
subst 13711 13713 13541 13714 13727
s 13271
= 1 13710
+ 13271 0
s 13731
+ 13275 0
s 13733
= 13734 193
add0 13271
law 13736
refl 13732
law 13738
subst 13735 13731 13271 13737 13739
addS 13271 0
law 13741
subst 13711 13732 13729 13740 13742
refl 13709
law 13744
subst 13730 13709 13729 13743 13745
= 13073 193
= 13072 1
* 289 1
* 9902 5
= 13750 1
+ 55 13067
+ 218 397
= 13753 13475
refl 13752
law 13755
subst 13754 55 1 10288 13756
spec 9905 1 13450
subst 13751 13752 13271 13757 13758
= 13072 64
refl 13703
law 13761
subst 13760 193 289 12335 13762
subst 13748 13749 13271 13759 13763
refl 13704
law 13765
subst 13747 13703 13271 13764 13766
subst 13708 13729 13709 13746 13767
subst 13708 13709 13541 13728 13768
refl 13705
law 13770
subst 13707 13704 13541 13769 13771
* 1 13073
= 13074 13773
s 193
= 6654 1
+ 289 51
+ 9902 51
= 13778 1
+ 51 12316
+ 51 12287
= 13781 289
refl 13780
law 13783
subst 13782 12316 289 12318 13784
spec 11726 51 12312
subst 13779 13780 13540 13785 13786
s 289
= 1 13778
+ 289 0
s 13790
+ 9902 0
s 13792
= 13793 193
add0 289
law 13795
refl 13791
law 13797
subst 13794 13790 289 13796 13798
addS 289 0
law 13800
subst 13779 13791 13788 13799 13801
refl 13777
law 13803
subst 13789 13777 13788 13802 13804
= 6654 193
refl 13775
law 13807
subst 13806 193 289 12335 13808
subst 13776 13788 13777 13805 13809
subst 13776 13777 13540 13787 13810
* 13775 13704
refl 13812
law 13813
subst 13774 13775 13540 13811 13814
subst 13075 13705 13542 13772 13815
subst 13075 13542 13083 13702 13816
subst 13075 13083 13086 13539 13817
subst 13070 193 5 13071 13818
mp 13063 13064 13819
intro 13820
mp 13060 1978 13821
intro 13822
gen 13823
mp 196 13053 13824
intro 13825
dne 13826
intro 13827
gen 13828
mp 405 13051 13829
intro 13830
spec 198 1 1978
mp 302 3666 1978
mp 2432 13833 3673
intro 13834
mp 192 13832 13835
intro 13836
gen 13837
mp 396 13831 13838
intro 13839
imp 383 89
all 13841
= 8331 17
imp 13843 89
all 13844
imp 13845 89
imp 13846 89
imp 673 13847
imp 13848 89
imp 13849 89
all 13850
imp 13851 89
* 193 5
spec 373 13853 1978
spec 13852 17 13854
imp 681 89
all 13856
imp 13857 89
spec 13856 1 1978
imp 8338 681
* 438 1
+ 13861 5
= 13862 569
imp 13863 89
all 13864
imp 13865 89
imp 13866 89
imp 6136 13867
imp 13868 89
imp 13869 6145
all 13870
= 376 576
imp 13872 89
all 13873
imp 13874 89
imp 13875 89
imp 242 13876
imp 13877 89
= 576 244
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
imp 242 13883
imp 13884 89
imp 13878 13885
all 13886
all 13887
spec 387 112 1978
spec 13888 17 13889
spec 13871 5 13890
spec 13860 1 13891
mp 383 13892 1978
mp 251 13859 13893
intro 13894
mp 13858 1978 13895
intro 13896
gen 13897
mp 13842 13855 13898
intro 13899
dne 13900
gen 13901
gen 13902
gen 13903
mp 394 13840 13904
intro 13905
mp 382 1978 8477
intro 13907
dne 13908
mp 242 1978 13909
mp 380 1978 1978
intro 13911
intro 13912
mp 382 1978 13913
intro 13914
dne 13915
spec 521 1 1978
= 252 1
= 1 8490
subst 13919 376 127 1978 8501
subst 13918 376 244 8502 13920
mp 245 13917 13921
intro 13922
mp 523 1978 13923
intro 13924
gen 13925
mp 379 13916 13926
intro 13927
dne 13928
mp 248 13910 13929
intro 13930
intro 13931
gen 13932
gen 13933
gen 13934
gen 13935
mp 388 13906 13936
intro 13937
= 362 168
imp 13939 89
all 13940
imp 13941 89
imp 13942 89
imp 360 13943
imp 13944 89
imp 13945 89
all 13946
imp 13947 89
imp 372 13948
all 13949
= 7 168
imp 13951 89
all 13952
imp 13953 89
+ 13054 5
= 13955 0
imp 13956 89
all 13957
imp 13958 89
imp 13959 89
imp 13954 13960
imp 13961 89
imp 13962 89
all 13963
imp 13964 89
ind 372
+ 58 0
= 13967 0
imp 13968 89
all 13969
imp 13970 89
imp 13971 89
imp 293 13972
imp 13973 89
spec 13963 0 1978
mp 293 1978 12257
* 193 0
+ 13977 0
= 13978 0
spec 13969 0 1978
* 6 0
+ 13981 0
= 13982 1
mul0 193
law 13984
add0 13977
law 13986
subst 13983 13977 0 13985 13987
mp 13979 13980 13988
intro 13989
mp 13971 13976 13990
intro 13991
mp 13974 13975 13992
intro 13993
mp 13965 13966 13994
+ 628 5
= 13996 356
imp 13997 89
all 13998
imp 13999 89
imp 14000 89
imp 11355 14001
imp 14002 89
imp 14003 89
all 14004
imp 14005 89
mp 366 1978 1978
intro 14007
intro 14008
mp 368 1978 14009
intro 14010
dne 14011
+ 8539 5
= 14013 618
imp 14014 89
all 14015
imp 14016 89
imp 14017 89
imp 11437 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
= 6 356
imp 14024 89
= 6351 618
imp 14026 89
all 14027
imp 14028 89
+ 628 168
= 14030 356
imp 14031 89
all 14032
imp 14033 89
imp 14034 89
imp 14029 14035
imp 14036 89
spec 14021 6 1978
imp 12286 89
= 6356 5
imp 14040 89
all 14041
imp 14042 89
imp 14039 14043
imp 5471 14044
spec 210 6 1978
spec 14045 356 14046
mp 7681 14047 1978
mp 14025 14048 1978
mp 14029 1978 14049
+ 361 6
= 14051 168
spec 14032 1 1978
+ 625 168
= 14054 1
s 362
s 8523
= 14057 193
refl 14056
law 14059
subst 14058 362 17 1978 14060
addS 361 5
law 14062
subst 14055 14056 168 14061 14063
mp 14052 14053 14064
intro 14065
mp 14034 14050 14066
intro 14067
mp 14037 14038 14068
intro 14069
mp 14023 1978 14070
intro 14071
+ 628 0
= 14073 356
imp 14074 89
all 14075
imp 14076 89
imp 14077 89
imp 9265 14078
imp 14079 89
spec 14021 0 1978
spec 293 112 1978
mp 9265 1978 14082
* 356 193
+ 14084 0
= 14085 168
spec 14075 193 1978
+ 8962 0
= 14088 1
+ 361 356
= 8807 1
+ 64 1
+ 64 168
= 14092 14093
= 1 618
= 1 168
refl 6
law 14097
subst 14096 6 356 1978 14098
refl 356
law 14100
subst 14095 356 6 14099 14101
+ 58 6
refl 14103
law 14104
subst 14094 6 356 14102 14105
subst 14091 14051 168 14064 14106
mulS 356 1
law 14108
add0 14084
law 14110
subst 14089 14084 14090 14109 14111
subst 14089 14090 168 14107 14112
mp 14086 14087 14113
intro 14114
mp 14077 14083 14115
intro 14116
mp 14080 14081 14117
intro 14118
mp 14023 1978 14119
intro 14120
mp 14025 14072 14121
intro 14122
dne 14123
mp 14023 1978 14124
intro 14125
gen 14126
mp 365 14012 14127
intro 14128
dne 14129
intro 14130
mp 368 1978 8697
intro 14132
dne 14133
mp 360 14131 14134
mp 14006 1978 14135
intro 14136
gen 14137
mp 371 1978 14138
intro 14139
dne 14140
intro 14141
gen 14142
mp 13950 13995 14143
gen 14144
mp 374 13938 14145
intro 14146
= 8 356
imp 14148 89
all 14149
imp 14150 89
imp 14151 341
imp 302 14152
all 14153
imp 14154 345
imp 14155 89
imp 14156 89
imp 302 14157
imp 14158 89
imp 14159 89
all 14160
imp 14161 89
imp 353 14162
all 14163
imp 1396 341
imp 302 14165
all 14166
imp 14167 200
imp 14168 89
imp 14169 89
imp 302 14170
imp 14171 89
imp 14172 89
all 14173
imp 14174 89
ind 353
= 59 168
imp 14177 89
all 14178
imp 14179 89
imp 1396 14180
imp 302 14181
all 14182
imp 102 89
imp 14183 14184
imp 14185 89
imp 14186 89
imp 293 14187
imp 14188 89
spec 14173 193 1978
spec 181 0 1978
spec 3064 0 3204
mp 302 14192 1978
mp 1396 14193 1978
mp 1423 14191 14194
intro 14195
dne 14196
intro 14197
intro 14198
gen 14199
mp 14183 1978 14200
mp 102 14201 8313
intro 14202
mp 14186 13976 14203
intro 14204
mp 14189 14190 14205
intro 14206
mp 14175 14176 14207
= 8 618
imp 14209 89
all 14210
imp 14211 89
imp 14212 341
imp 302 14213
all 14214
imp 692 89
imp 14215 14216
imp 14217 89
imp 14218 89
imp 302 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
* 5 168
= 289 14225
imp 14226 89
all 14227
imp 14228 89
* 17 356
= 59 14230
imp 14231 89
all 14232
imp 14233 89
imp 14151 14234
imp 302 14235
all 14236
= 113 14225
imp 14238 89
all 14239
imp 14240 89
imp 14241 89
imp 14237 14242
imp 14243 89
imp 14244 89
imp 14229 14245
imp 14246 89
spec 14222 13517 1978
= 289 168
imp 14249 89
all 14250
imp 14251 89
spec 308 6 3808
mp 302 14253 1978
spec 293 5 1978
mp 14252 14254 14255
mp 14229 1978 14256
imp 14096 89
= 70 112
imp 14259 89
all 14260
imp 14261 89
= 70 148
imp 14263 89
all 14264
imp 14265 89
imp 14262 14266
spec 322 1 1978
spec 321 5 14268
spec 14267 168 14269
imp 421 473
imp 302 14271
spec 14272 1 1978
mp 302 14273 1978
spec 324 17 11560
spec 209 168 9055
mp 14151 14276 1978
mp 14258 14277 1978
mp 360 14275 14278
mp 337 14274 14279
mp 341 14270 14280
mp 14234 1978 14281
intro 14282
= 64 14225
spec 14232 5 1978
= 6002 14230
subst 2773 1 168 1978 2848
* 1 356
= 361 14288
spec 66 168 1978
spec 14289 5 14290
subst 14286 168 1 14287 14291
mp 14284 14285 14292
intro 14293
mp 14234 1978 14294
intro 14295
mp 14258 14283 14296
intro 14297
dne 14298
intro 14299
intro 14300
gen 14301
mp 14237 1978 14302
= 8 14225
imp 14304 89
all 14305
imp 14306 89
spec 5899 1 5900
spec 2907 13517 14308
mp 121 14309 1978
spec 332 1 1978
spec 331 6 14311
mp 14252 14312 14255
mp 14307 14310 14313
mp 14241 14303 14314
intro 14315
mp 14244 14257 14316
intro 14317
mp 14247 14248 14318
intro 14319
intro 14320
mp 121 1978 1978
intro 14322
intro 14323
mp 346 1978 14324
intro 14325
dne 14326
mp 121 14321 14327
intro 14328
mp 344 1978 1978
intro 14330
intro 14331
mp 346 1978 14332
intro 14333
dne 14334
mp 344 14329 14335
intro 14336
mp 347 1978 1978
intro 14338
intro 14339
mp 349 1978 14340
intro 14341
dne 14342
mp 347 14337 14343
intro 14344
mp 349 1978 7638
intro 14346
dne 14347
mp 302 14345 14348
intro 14349
mp 350 14350 1978
mp 14224 1978 14351
intro 14352
gen 14353
mp 352 1978 14354
intro 14355
dne 14356
intro 14357
gen 14358
mp 14164 14208 14359
gen 14360
mp 355 14147 14361
intro 14362
+ 9741 1
= 14364 69
imp 14365 89
all 14366
imp 14367 89
= 25 9741
imp 14369 89
all 14370
imp 14371 89
= 113 10561
imp 14373 89
all 14374
imp 14375 89
+ 10561 1
= 14377 5
imp 14378 89
all 14379
imp 14380 89
imp 14381 121
imp 14376 14382
spec 2908 9738 2909
spec 14383 59 14384
= 5 9738
spec 9062 9738 9063
= 1 9741
refl 9738
law 14389
subst 14388 9738 5 4383 14390
mp 14386 14387 14391
mp 14372 14385 14392
= 14377 148
imp 14394 89
all 14395
imp 14396 89
imp 302 14397
imp 2280 14398
= 147 3917
imp 14400 89
all 14401
imp 14402 89
imp 108 14403
imp 2312 14404
all 14405
= 1277 112
imp 14407 89
all 14408
imp 14409 89
* 252 17
+ 14411 1
= 14412 148
imp 14413 89
all 14414
imp 14415 89
imp 108 14416
imp 14410 14417
all 14418
all 14419
spec 157 5 1978
spec 14420 5 14421
spec 14406 51 14422
spec 14399 1 14423
mp 7673 14424 7675
mp 302 14425 1978
mp 14368 14393 14426
intro 14427
gen 14428
gen 14429
mp 333 14363 14430
intro 14431
+ 4669 1
= 14433 12287
imp 14434 89
all 14435
imp 14436 89
= 4724 18
imp 14438 89
all 14439
imp 14440 89
imp 14441 2905
all 14442
spec 166 5 1978
spec 14443 1 14444
spec 164 51 14445
= 169 12287
imp 14447 89
all 14448
imp 14449 89
= 14433 168
imp 14451 89
all 14452
imp 14453 89
+ 4674 1
= 14455 356
imp 14456 89
all 14457
imp 14458 89
= 14455 5
imp 14460 89
all 14461
imp 14462 89
imp 5471 14463
imp 14459 14464
+ 4711 1
= 14466 17
imp 14467 89
all 14468
imp 14469 89
= 14466 5
imp 14471 89
all 14472
imp 14473 89
imp 108 14474
imp 14470 14475
all 14476
spec 125 12287 1978
spec 14477 6 14478
spec 14465 12316 14479
= 12287 6
imp 12290 14463
spec 110 12287 1978
spec 14482 6 14483
subst 14096 6 9902 12305 14098
subst 12290 9902 6 14485 12288
mp 14481 14484 14486
mp 14454 14480 14487
= 7 12287
imp 14489 89
all 14490
imp 14491 89
= 722 168
imp 14493 89
all 14494
imp 14495 89
imp 186 5471
imp 14496 14497
spec 5480 193 5481
spec 14498 12316 14499
mp 173 14500 1978
= 193 12316
imp 12315 186
spec 110 193 1978
spec 14503 12316 14504
subst 12319 12316 289 12318 12333
subst 12315 289 12316 14506 12335
mp 14502 14505 14507
mp 14492 14501 14508
mp 14450 14488 14509
mp 14437 14446 14510
intro 14511
gen 14512
gen 14513
mp 326 14432 14514
intro 14515
= 3842 406
imp 14517 89
all 14518
imp 14519 89
* 112 64
= 14521 69
spec 14518 64 1978
* 127 10380
= 14524 1
* 311 5
* 3917 17
= 14527 6002
refl 14526
law 14529
subst 14528 311 17 1978 14530
= 1 14527
spec 4585 5 4592
subst 14532 14526 14521 14533 14530
subst 14525 14526 69 14531 14534
mp 14522 14523 14535
intro 14536
mp 14520 1978 14537
intro 14538
gen 14539
mp 314 1978 14540
intro 14541
dne 14542
intro 14543
gen 14544
gen 14545
gen 14546
mp 323 14516 14547
intro 14548
+ 11852 1
= 14550 69
imp 14551 89
all 14552
imp 14553 89
= 289 11852
imp 14555 89
all 14556
imp 14557 89
= 14550 5
imp 14559 89
all 14560
imp 14561 89
imp 14562 302
imp 14558 14563
spec 3065 11852 3066
spec 14564 59 14565
= 51 11852
= 51 1
imp 14568 302
spec 110 51 1978
spec 14569 11852 14570
= 1 11852
refl 11852
law 14573
subst 14572 11852 51 11867 14574
mp 14567 14571 14575
mp 14558 14566 14576
= 14550 148
imp 14578 89
all 14579
imp 14580 89
imp 302 14581
imp 550 14582
= 9276 3917
imp 14584 89
all 14585
imp 14586 89
imp 108 14587
imp 417 14588
all 14589
spec 9291 5 9292
spec 14590 51 14591
spec 14583 1 14592
mp 298 14593 1978
mp 302 14594 1978
mp 14554 14577 14595
intro 14596
intro 14597
gen 14598
gen 14599
mp 310 14549 14600
intro 14601
imp 97 293
spec 175 0 1978
spec 14603 1 14604
mp 97 14605 2510
gen 14606
mp 294 14602 14607
intro 14608
= 51 225
imp 14610 89
all 14611
imp 14612 89
imp 14613 89
imp 223 14614
imp 14615 89
= 51 244
imp 14617 89
all 14618
imp 14619 89
imp 14620 89
imp 242 14621
imp 14622 89
s 939
+ 14624 1
= 14625 258
imp 14626 89
all 14627
imp 14628 89
+ 263 939
= 51 14630
imp 14631 89
all 14632
imp 14633 89
imp 14634 89
imp 14629 14635
imp 14636 89
imp 14623 14637
imp 236 14638
all 14639
all 14640
imp 14616 89
imp 14641 14642
imp 14643 89
imp 14644 89
imp 14616 14645
imp 14646 89
imp 14647 89
all 14648
imp 14649 89
spec 285 51 1978
s 11852
= 217 14652
imp 14653 89
all 14654
imp 14655 89
* 1 14652
+ 14657 51
= 51 14658
imp 14659 89
all 14660
imp 14661 89
imp 14662 89
imp 14656 14663
imp 14664 89
* 168 51
s 14666
= 7 14667
imp 14668 89
all 14669
imp 14670 89
* 1 14667
+ 14672 5
= 51 14673
imp 14674 89
all 14675
imp 14676 89
imp 14677 89
imp 14671 14678
imp 14679 89
s 1424
+ 14681 1
* 256 51
s 14683
= 14682 14684
imp 14685 89
all 14686
imp 14687 89
* 1 14684
+ 14689 1424
= 51 14690
imp 14691 89
all 14692
imp 14693 89
imp 14694 89
imp 14688 14695
imp 14696 89
imp 14680 14697
imp 236 14698
all 14699
all 14700
imp 14665 89
imp 14701 14702
imp 14703 89
imp 14704 89
imp 14665 14705
imp 14706 89
spec 14648 51 1978
+ 216 0
= 14709 14652
spec 14654 0 1978
= 14709 1
+ 51 51
= 1 14652
= 14652 1
= 1 14713
= 14713 1
+ 51 0
s 14718
= 14719 193
add0 51
law 14721
refl 14719
law 14723
subst 14720 14718 51 14722 14724
addS 51 0
law 14726
subst 14717 14719 216 14725 14727
refl 14713
law 14729
subst 14716 14713 216 14728 14730
= 14652 193
refl 14652
law 14733
subst 14732 11852 51 11867 14734
subst 14715 216 14713 14731 14735
subst 14714 14652 14713 14736 14734
+ 14713 0
add0 14713
law 14739
= 14709 12321
refl 14709
law 14742
subst 14741 216 14713 14731 14743
subst 14712 14738 14713 14740 14744
subst 14712 14713 14652 14737 14745
mp 14710 14711 14746
intro 14747
mp 14656 1978 14748
* 0 14652
+ 14750 51
= 51 14751
spec 14660 0 1978
= 1 14751
= 14751 1
+ 0 51
spec 3 51 1978
= 14751 12316
= 14750 1
* 0 14713
spec 49 14713 1978
= 14750 48
refl 14750
law 14763
subst 14762 14652 14713 14736 14764
subst 14759 14760 0 14761 14765
refl 14751
law 14767
subst 14758 14750 0 14766 14768
subst 14755 14756 51 14757 14769
subst 14754 14751 51 14770 14768
mp 14752 14753 14771
intro 14772
mp 14662 14749 14773
intro 14774
mp 14665 1978 14775
mp 14701 1978 7737
mp 14665 14777 14775
intro 14778
mp 14704 14776 14779
intro 14780
mp 14707 14708 14781
intro 14782
mp 14650 14651 14783
intro 14784
gen 14785
mp 288 14609 14786
intro 14787
spec 5480 1 5481
spec 11332 5 14789
spec 6635 1 6636
mp 108 14791 1978
mp 187 14792 1978
mp 186 14790 14793
mp 204 14794 1978
mp 7718 7719 14795
intro 14796
dne 14797
intro 14798
intro 14799
gen 14800
gen 14801
mp 215 14788 14802
intro 14803
mp 192 13832 1978
spec 3165 1 1978
+ 618 5
= 14807 1
= 1 133
refl 135
law 14810
subst 14809 135 17 1978 14811
subst 5163 17 135 14812 5171
= 14807 128
+ 51 4670
+ 112 193
+ 127 6
= 1 14817
= 14817 1
+ 127 9902
= 14820 1
+ 51 4723
= 14822 289
spec 10132 1 10133
refl 4702
law 14825
subst 14823 113 4670 14824 14826
+ 127 289
+ 51 128
= 14828 14829
spec 10144 51 10145
spec 14830 1 14831
subst 14821 4702 14815 14827 14832
= 14817 128
refl 14816
law 14835
subst 14834 193 289 12335 14836
subst 14819 4701 14815 14833 14837
subst 14818 14816 14815 14838 14836
+ 4643 1
+ 4699 5
= 14841 1
+ 4699 1
= 14843 14829
spec 11727 112 11728
spec 14844 1 14845
subst 14842 4702 14815 14827 14846
= 14807 13
refl 722
law 14849
subst 14848 356 4643 10735 14850
subst 14808 14840 14815 14847 14851
subst 14808 14815 14816 14839 14852
subst 14814 193 5 13071 14853
subst 14808 135 17 14813 14854
mp 1356 14806 14855
intro 14856
mp 3167 1978 14857
intro 14858
gen 14859
mp 196 14805 14860
intro 14861
dne 14862
mp 1359 1978 14863
intro 14864
= 112 113
subst 14866 0 1 3673 4422
subst 5763 25 5 1978 14867
mp 37 1978 14868
intro 14869
dne 14870
mp 1359 1978 14871
intro 14872
mp 192 14865 14873
intro 14874
dne 14875
mp 1359 1978 14876
intro 14877
gen 14878
mp 107 1978 14879
intro 14880
dne 14881
intro 14882
intro 14883
gen 14884
gen 14885
mp 211 14804 14886
intro 14887
= 8 168
imp 14889 89
all 14890
imp 14891 89
imp 894 14892
all 14893
imp 206 14894
all 14895
imp 97 89
imp 14897 1396
all 14898
ind 206
mp 97 1978 2510
intro 14901
dne 14902
intro 14903
gen 14904
mp 14899 14900 14905
= 25 356
imp 14907 89
all 14908
imp 14909 89
spec 175 1 1978
spec 174 17 14911
imp 14216 421
spec 14913 1 1978
= 619 6
imp 14915 89
all 14916
imp 14917 89
imp 692 14918
spec 175 17 1978
spec 14919 1 14920
mp 121 14921 1978
subst 1363 193 5 13071 14922
mp 1359 1978 14923
intro 14924
mp 345 14914 14925
mp 337 14912 14926
subst 14212 193 5 13071 14927
mp 14910 1978 14928
intro 14929
gen 14930
mp 196 14805 14931
intro 14932
dne 14933
mp 14892 1978 14934
intro 14935
spec 97 6 1978
subst 14151 0 1 3673 14937
mp 14892 1978 14938
intro 14939
mp 192 14936 14940
intro 14941
dne 14942
intro 14943
gen 14944
intro 14945
gen 14946
mp 14896 14906 14947
mp 207 14888 14948
intro 14949
= 193 0
imp 14951 89
= 6 193
imp 14953 89
all 14954
imp 14955 89
imp 14952 14956
imp 198 14957
all 14958
imp 1414 89
= 0 193
imp 14961 89
all 14962
imp 14963 89
imp 14960 14964
ind 198
mp 1414 1978 2441
intro 14967
dne 14968
intro 14969
mp 14965 14966 14970
= 193 193
spec 14954 1 1978
refl 193
law 14974
mp 14972 14973 14975
intro 14976
intro 14977
intro 14978
gen 14979
mp 14959 14971 14980
mp 199 14950 14981
intro 14982
mp 186 14790 1978
spec 110 1 1978
spec 109 5 14985
subst 2462 5 1 1978 2508
mp 2773 14986 14987
mp 204 14984 14988
mp 7718 7719 14989
intro 14990
intro 14991
gen 14992
gen 14993
mp 190 14983 14994
intro 14995
nz 1
law 14997
+ 5 193
= 14999 12291
+ 1 6
= 15001 12321
= 6 0
imp 15002 15003
+ 1 168
= 15005 13
= 168 5
imp 15006 15007
all 15008
spec 46 193 1978
spec 15009 0 15010
spec 15004 5 15011
+ 17 6
= 15013 1
= 1 4415
refl 12291
law 15016
subst 15015 12291 5 12295 15017
subst 12271 5 12291 15018 1978
+ 17 9902
= 15020 1
+ 17 289
= 15022 12280
spec 9986 51 9987
spec 15023 1 15024
subst 15021 11191 12268 12278 15025
= 15013 25
refl 14999
law 15028
subst 15027 193 289 12335 15029
subst 15014 11190 12268 15026 15030
subst 15014 12268 7 12310 15031
subst 15014 7 12291 15019 15032
mp 15000 15012 15033
mp 14951 14998 15034
mp 89 1978 15035
intro 15036
gen 15037
mp 179 1978 15038
intro 15039
dne 15040
intro 15041
gen 15042
mp 182 14996 15043
intro 15044
spec 14494 1 1978
+ 356 5
= 15047 193
= 1 135
refl 25
law 15050
subst 15049 25 5 1978 15051
subst 2462 5 25 15052 2508
= 15047 1
+ 51 42
s 25
s 135
= 1 15057
= 15057 1
+ 42 51
+ 5 112
+ 15061 51
= 15062 1
+ 1 4641
spec 11192 17 11194
+ 1 4669
+ 5 4674
= 15067 8
refl 15066
law 15069
subst 15068 4669 4641 4673 15070
+ 15061 1
= 15072 9984
spec 22 17 9687
spec 15073 51 15074
subst 15063 15066 15064 15071 15075
subst 15063 15064 15055 15065 15076
s 42
= 1 15062
+ 42 0
s 15080
+ 15061 0
s 15082
= 15083 193
add0 42
law 15085
refl 15081
law 15087
subst 15084 15080 42 15086 15088
addS 42 0
law 15090
subst 15063 15081 15078 15089 15091
refl 15060
law 15093
subst 15079 15060 15078 15092 15094
= 15057 193
spec 4671 1 4672
refl 15056
law 15098
subst 15096 25 42 15097 15099
subst 15059 15078 15060 15095 15100
subst 15059 15060 15055 15077 15101
subst 15058 15056 15055 15102 15099
+ 4643 5
= 15104 1
+ 51 135
= 15106 289
refl 12280
law 15108
subst 15107 25 42 15097 15109
= 14840 4702
spec 11727 17 11728
spec 15111 1 15112
subst 15105 12280 15055 15110 15113
= 15047 13
refl 169
law 15116
subst 15115 168 4641 4689 15117
subst 15054 12279 15055 15114 15118
subst 15054 15055 15056 15103 15119
subst 15048 25 5 15053 15120
mp 170 15046 15121
intro 15122
mp 14496 1978 15123
intro 15124
gen 15125
mp 107 1978 15126
intro 15127
dne 15128
intro 15129
gen 15130
gen 15131
mp 176 15045 15132
intro 15133
spec 130 1 1978
+ 113 5
= 15136 18
= 4724 113
= 4723 112
imp 15138 15139
= 7189 8
= 7188 5
imp 15141 15142
all 15143
spec 40 113 1978
spec 15144 17 15145
spec 15140 5 15146
+ 4723 17
= 15148 1
+ 1 15061
+ 133 5
= 1 15151
= 15151 1
+ 4636 5
= 15154 1
+ 5 4670
spec 32 112 10002
+ 17 4723
= 15158 25
refl 9984
law 15160
subst 15159 113 4670 14824 15161
+ 4636 1
+ 17 128
= 15163 15164
spec 9645 112 9646
spec 15165 1 15166
subst 15155 9984 15156 15162 15167
subst 15155 15156 15150 15157 15168
= 15151 13
spec 10132 5 10133
refl 159
law 15172
subst 15170 135 15061 15171 15173
subst 15153 15072 15150 15169 15174
subst 15152 159 15150 15175 15173
+ 4670 5
+ 5 127
+ 15178 17
= 15179 1
+ 1 135
+ 5 133
= 15182 8
refl 15181
law 15184
subst 15183 135 15061 15171 15185
+ 15178 1
= 15187 4705
spec 22 112 9687
spec 15188 5 15189
subst 15180 15181 15150 15186 15190
= 15148 42
refl 15136
law 15193
subst 15192 113 4670 14824 15194
subst 15149 15177 15150 15191 15195
subst 15149 15150 159 15176 15196
subst 15149 159 18 1978 15197
mp 15137 15147 15198
mp 114 15135 15199
intro 15200
mp 132 1978 15201
intro 15202
gen 15203
mp 162 1978 15204
intro 15205
dne 15206
intro 15207
gen 15208
gen 15209
gen 15210
mp 167 15134 15211
intro 15212
+ 1160 1
= 15214 146
imp 15215 89
all 15216
imp 15217 89
+ 4487 1
= 15219 1160
imp 15220 89
all 15221
imp 15222 89
+ 1424 3842
+ 1160 15224
= 15225 146
spec 15221 15224 1978
+ 6171 64
+ 4487 15228
= 15229 1080
= 1 9533
refl 532
law 15232
subst 15231 532 127 1978 15233
subst 8492 127 532 15234 8494
* 9533 5
+ 6171 15236
+ 4487 15237
* 9533 1
= 15238 15239
= 1 4723
refl 113
law 15242
subst 15241 113 17 1978 15243
subst 5163 17 113 15244 5171
= 15238 1
+ 1424 854
+ 3263 15247
+ 64 15248
* 532 113
* 9533 4723
= 1 15251
= 15251 1
+ 5 252
* 15254 4670
+ 17 569
* 15256 15178
= 15257 1
+ 64 1424
+ 3263 854
+ 15259 15260
+ 10380 6171
+ 975 6079
+ 15262 15263
= 15264 1
+ 1424 15260
+ 64 15266
+ 6171 15263
+ 10380 15268
= 15269 10398
+ 6171 3239
+ 975 11712
= 15271 15272
spec 12742 3263 12743
spec 15273 854 15274
refl 15267
law 15276
subst 15270 15266 15248 15275 15277
+ 15262 1
+ 10380 11712
= 15279 15280
spec 10508 1424 10509
spec 15281 15260 15282
subst 15265 15267 15249 15278 15283
* 5 4670
* 252 4670
+ 15285 15286
* 17 15178
* 569 15178
+ 15288 15289
= 15290 1
+ 15259 15286
+ 15262 15289
= 15293 15279
= 15289 1
+ 3847 1160
+ 10209 4487
= 15297 1
+ 3263 1160
+ 975 4487
= 15300 3239
spec 10216 112 10217
refl 15299
law 15303
subst 15301 1160 854 15302 15304
+ 1 4487
= 15297 15306
refl 15296
law 15308
subst 15307 3847 3263 10218 15309
subst 15298 15299 15260 15305 15310
* 569 8
+ 10209 10215
= 15312 15313
* 576 8
* 576 5
+ 15316 12886
= 15315 15317
all 15318
spec 74 252 1978
spec 15319 1 15320
spec 15314 112 15321
subst 15295 15296 15260 15311 15322
refl 15292
law 15324
subst 15294 15286 15260 15323 15325
+ 1 15289
= 15290 15327
= 15288 1
+ 59 1424
+ 69 6171
= 15331 12579
refl 15330
law 15333
subst 15332 59 64 11772 15334
spec 9755 1 9756
spec 72 112 15336
subst 15329 15330 15259 15335 15337
refl 15287
law 15339
subst 15328 15285 15259 15338 15340
subst 15291 15292 15261 15326 15341
* 15256 1
+ 70 10215
= 15343 15344
* 135 1
+ 311 59
= 15346 15347
all 15348
spec 80 5 1978
spec 15349 252 15350
spec 15345 4670 15351
subst 15258 15287 15261 15342 15352
subst 15258 15261 15249 15284 15353
* 15254 113
* 15256 4723
= 15356 15343
refl 15355
law 15358
subst 15357 113 4670 14824 15359
* 1 4723
= 15251 15361
spec 9847 5 9848
refl 15250
law 15364
subst 15362 532 15254 15363 15365
subst 15253 15355 15255 15360 15366
subst 15253 15255 15249 15354 15367
subst 15252 15250 15249 15368 15365
+ 3263 1424
+ 64 15370
+ 854 15371
+ 975 6171
+ 10380 15373
+ 6079 15374
= 15375 1
+ 854 15370
+ 64 15377
+ 6079 15373
+ 10380 15379
= 15380 10398
= 15379 1
+ 854 1424
+ 3263 15383
+ 6079 6171
+ 975 15385
= 15386 3239
+ 6079 1
+ 1 6079
= 15388 15389
spec 15 854 1978
spec 15390 1424 15391
refl 15384
law 15393
subst 15387 15383 15247 15392 15394
+ 6079 3239
+ 975 15388
= 15396 15397
+ 6106 8
+ 6106 1
+ 5 15400
= 15399 15401
all 15402
spec 34 854 1978
spec 15403 3263 15404
spec 15398 1424 15405
subst 15382 15384 15248 15395 15406
refl 15378
law 15408
subst 15381 15377 15248 15407 15409
+ 6079 10398
+ 10380 15388
= 15411 15412
spec 15403 64 15404
spec 15413 15370 15414
subst 15376 15378 15249 15410 15415
* 532 1
+ 1424 15417
+ 854 15418
+ 6079 15237
= 15420 15388
= 15237 1
+ 64 3263
+ 1424 15423
+ 10380 975
+ 6171 15425
= 15426 1
+ 1424 3263
+ 64 15428
+ 6171 975
+ 10380 15430
= 15431 10398
spec 12580 3263 12581
refl 15429
law 15434
subst 15432 15428 15370 15433 15435
+ 6171 10398
= 15437 15280
spec 12742 64 12743
spec 15438 3263 15439
subst 15427 15429 15371 15436 15440
= 15237 11712
= 15236 1
* 15254 1
* 15256 5
= 15445 1
+ 59 3847
+ 69 10209
= 15448 1
+ 64 3847
+ 10380 10209
= 15451 10398
refl 15450
law 15453
subst 15452 3847 3263 10218 15454
= 15448 10222
refl 15447
law 15457
subst 15456 59 64 11772 15458
subst 15449 15450 15423 15455 15459
spec 15345 1 15351
subst 15446 15447 15423 15460 15461
= 15236 64
refl 15417
law 15464
subst 15463 532 15254 15363 15465
subst 15443 15444 15423 15462 15466
refl 15418
law 15468
subst 15442 15417 15423 15467 15469
subst 15422 15424 15371 15441 15470
refl 15419
law 15472
subst 15421 15418 15371 15471 15473
+ 1 15237
= 15238 15475
+ 1160 15418
refl 15477
law 15478
subst 15476 1160 854 15302 15479
subst 15246 15419 15372 15474 15480
subst 15246 15372 15249 15416 15481
subst 15246 15249 15250 15369 15482
subst 15240 113 17 15245 15483
subst 15230 532 127 15235 15484
mp 15226 15227 15485
intro 15486
mp 15223 1978 15487
intro 15488
gen 15489
mp 116 1978 15490
intro 15491
dne 15492
mp 15218 1978 15493
intro 15494
gen 15495
mp 131 1978 15496
intro 15497
dne 15498
intro 15499
intro 15500
gen 15501
gen 15502
gen 15503
gen 15504
mp 158 15213 15505
intro 15506
+ 4633 1
= 15508 133
imp 15509 89
all 15510
imp 15511 89
+ 1163 1
= 15513 4633
imp 15514 89
all 15515
imp 15516 89
+ 4633 8
= 15518 133
spec 15515 8 1978
+ 1163 18
= 15521 4670
+ 9533 1
= 15521 15523
= 15521 1
+ 5 4696
+ 1 15526
+ 532 113
+ 9533 4723
= 1 15529
= 15529 1
+ 15254 4670
+ 15256 15178
= 15533 1
+ 1 4696
+ 5 15535
spec 32 4696 10002
+ 252 4670
+ 5 15538
+ 569 15178
+ 17 15540
= 15541 25
= 15540 1
+ 1 4633
+ 5 1163
= 15545 8
spec 9847 112 9848
refl 15544
law 15548
subst 15546 4633 4696 15547 15549
+ 576 8
+ 5 1640
= 15551 15552
all 15553
spec 34 252 1978
spec 15554 1 15555
spec 4661 112 15556
subst 15543 15544 15535 15550 15557
refl 15539
law 15559
subst 15542 15538 15535 15558 15560
+ 15256 1
+ 17 1527
= 15562 15563
spec 9645 252 9646
spec 15564 4670 15565
subst 15534 15539 15536 15561 15566
subst 15534 15536 15527 15537 15567
+ 15254 113
+ 15256 4723
= 15570 15562
refl 15569
law 15572
subst 15571 113 4670 14824 15573
+ 1 4723
= 15529 15575
refl 15528
law 15577
subst 15576 532 15254 15363 15578
subst 15531 15569 15532 15574 15579
subst 15531 15532 15527 15568 15580
subst 15530 15528 15527 15581 15578
+ 4696 13
+ 127 569
+ 15584 9696
= 15585 1
+ 1 15254
+ 112 15587
+ 5 15256
+ 127 15589
= 15590 1
+ 112 15254
+ 1 15592
+ 127 15256
+ 5 15594
= 15595 8
+ 127 25
= 15597 15164
spec 10144 5 10145
spec 15598 252 15599
refl 15593
law 15601
subst 15596 15592 15526 15600 15602
spec 4706 15254 10152
subst 15591 15593 15527 15603 15604
+ 252 13
+ 112 15606
+ 569 9696
+ 127 15608
= 15609 128
= 15608 1
+ 1 532
+ 5 9533
= 15613 8
refl 15612
law 15615
subst 15614 532 15254 15363 15616
spec 4661 5 15556
subst 15611 15612 15587 15617 15618
refl 15607
law 15620
subst 15610 15606 15587 15619 15621
+ 15584 1
+ 127 1527
= 15623 15624
+ 532 1
= 15626 10141
all 15627
spec 23 112 1978
spec 15628 252 15629
spec 15625 13 15630
subst 15586 15607 15588 15622 15631
subst 15586 15588 15527 15605 15632
+ 4696 8
+ 15584 18
= 15635 15623
refl 15634
law 15637
subst 15636 8 13 9944 15638
+ 1 18
= 15521 15640
refl 15518
law 15642
subst 15641 4633 4696 15547 15643
subst 15525 15634 15583 15639 15644
subst 15525 15583 15527 15633 15645
subst 15525 15527 15528 15582 15646
subst 15524 113 17 15245 15647
subst 15522 532 127 15235 15648
mp 15519 15520 15649
intro 15650
mp 15517 1978 15651
intro 15652
gen 15653
mp 116 1978 15654
intro 15655
dne 15656
mp 15512 1978 15657
intro 15658
gen 15659
mp 131 1978 15660
intro 15661
dne 15662
intro 15663
intro 15664
gen 15665
gen 15666
gen 15667
gen 15668
mp 145 15507 15669
intro 15670
= 4704 17
spec 14408 8 1978
+ 252 18
= 15674 1
= 15674 13
= 1 7188
subst 15677 4723 112 1978 7310
refl 112
law 15679
subst 11515 112 4723 15678 15680
+ 1 15178
+ 7188 5
= 1 15683
= 15683 1
+ 7474 5
= 15686 1
+ 5 8525
spec 32 127 10002
+ 17 532
= 15690 25
spec 4650 1 4651
refl 4705
law 15693
subst 15691 128 8525 15692 15694
+ 7474 1
+ 17 1277
= 15696 15697
spec 9645 127 9646
spec 15698 1 15699
subst 15687 4705 15688 15695 15700
subst 15687 15688 15682 15689 15701
= 15683 13
spec 4650 5 4651
refl 4724
law 15705
subst 15703 4723 15178 15704 15706
subst 15685 15187 15682 15702 15707
subst 15684 4724 15682 15708 15706
+ 127 13
+ 252 9696
= 15711 1
+ 5 7188
= 15713 8
refl 15575
law 15715
subst 15714 4723 15178 15704 15716
spec 4662 1 4663
spec 10143 5 15718
subst 15712 15575 15682 15717 15719
= 15674 1277
refl 4704
law 15722
subst 15721 8 13 9944 15723
subst 15675 15710 15682 15720 15724
subst 15675 15682 4724 15709 15725
subst 15676 4723 112 15681 15726
subst 15675 113 17 15245 15727
mp 15672 15673 15728
intro 15729
mp 14410 1978 15730
intro 15731
gen 15732
mp 116 1978 15733
intro 15734
dne 15735
mp 2905 1978 15736
intro 15737
gen 15738
mp 116 1978 15739
intro 15740
dne 15741
intro 15742
intro 15743
gen 15744
gen 15745
gen 15746
mp 126 15671 15747
intro 15748
= 12291 1
spec 106 0 1978
= 4415 1
subst 15752 5 1 1978 12295
mp 15750 15751 15753
intro 15754
intro 15755
gen 15756
gen 15757
mp 111 15749 15758
intro 15759
= 12316 193
spec 100 51 1978
= 1 6
subst 15763 193 289 12335 14975
subst 12320 289 193 15764 12318
mp 15761 15762 15765
intro 15766
gen 15767
mp 103 15760 15768
intro 15769
spec 95 1 1978
spec 3 1 1978
mp 3 15771 15772
intro 15773
gen 15774
mp 98 15770 15775
intro 15776
= 12321 1
spec 90 0 1978
mp 15778 15779 12325
intro 15780
gen 15781
mp 93 15777 15782
intro 15783
* 69 193
* 5 193
* 17 15786
= 15785 15787
imp 84 15788
all 15789
* 59 0
* 1 0
* 5 15792
= 15791 15793
ind 84
* 69 0
= 15796 1
* 5 0
= 5925 70
= 1 15798
mul0 1
law 15801
refl 15792
law 15803
subst 15800 15792 0 15802 15804
refl 15798
law 15806
subst 15799 0 15792 15805 15807
= 1 5925
mul0 5
law 15810
subst 15809 15798 0 15811 15807
subst 2432 15798 15793 15808 15812
mul0 59
law 15814
subst 15797 0 15793 15813 15815
mp 15794 15795 15816
* 406 6
= 15818 1
+ 82 69
* 406 5
+ 15821 406
= 15822 1
+ 83 69
+ 12993 406
= 15825 1
+ 59 5
* 17 15827
+ 69 17
* 112 15829
= 15830 311
* 17 6
= 1 15832
mulS 5 1
law 15834
refl 15786
law 15836
subst 15833 15786 15827 15835 15837
refl 15828
law 15839
subst 15831 15827 15786 15838 15840
= 1 15830
+ 69 1
* 112 15843
+ 12993 311
= 15844 15845
spec 10574 59 10575
spec 15846 5 15847
subst 15842 15828 15824 15848 15840
subst 15826 15828 15787 15841 15849
= 15822 12077
refl 15820
law 15852
subst 15851 82 83 1978 15853
subst 15823 15824 15787 15850 15854
mulS 69 1
law 15856
subst 15819 15820 15787 15855 15857
intro 15858
gen 15859
mp 15790 15817 15860
gen 15861
gen 15862
mp 87 15784 15863
intro 15864
+ 112 17
* 15866 5
= 15867 1
* 1 18
* 5 15866
= 15870 1
+ 6002 64
+ 1424 10380
= 15873 1
+ 70 64
+ 148 10380
= 15876 5870
spec 66 1 1978
spec 65 5 15878
refl 15875
law 15880
subst 15877 64 59 15879 15881
+ 1 10380
= 15873 15883
spec 65 17 15878
refl 15872
law 15886
subst 15884 6002 70 15885 15887
subst 15874 15875 77 15882 15888
* 5 113
+ 1424 59
= 15890 15891
spec 73 17 9791
spec 15892 5 15893
subst 15871 15872 77 15889 15894
* 15866 1
* 1 15866
= 15896 15897
spec 66 18 1978
spec 15898 1 15899
subst 15868 15869 77 15895 15900
gen 15901
gen 15902
gen 15903
mp 81 15865 15904
intro 15905
* 17 14999
* 17 193
+ 69 15908
= 15907 15909
imp 72 15910
all 15911
* 5 12321
+ 59 15798
= 15913 15914
ind 72
* 17 12291
= 15917 1
= 69 1
+ 59 0
+ 69 0
= 15921 15843
refl 15920
law 15923
subst 15922 0 15798 15812 15924
= 1 15921
add0 59
law 15927
subst 15926 15920 59 15928 15924
subst 15919 15920 15914 15925 15929
= 15917 70
refl 15913
law 15932
subst 15931 12321 1 12325 15933
subst 15918 59 15914 15930 15934
mp 15915 15916 15935
* 112 15013
= 15937 1
* 17 9
s 18
* 112 15940
= 15941 1
+ 68 17
* 112 18
+ 15944 112
= 15945 1
+ 71 17
+ 406 148
+ 15948 112
= 15949 1
+ 70 17
+ 69 15951
+ 148 112
+ 406 15953
+ 406 1
= 15954 15955
* 112 6
= 1 15957
mulS 17 1
law 15959
refl 15908
law 15961
subst 15958 15908 15951 15960 15962
refl 15952
law 15964
subst 15956 15951 15908 15963 15965
+ 15948 1
+ 406 5870
= 15967 15968
+ 4304 5
+ 15970 1
+ 4304 8
= 15971 15972
all 15973
spec 23 69 1978
spec 15974 70 15975
spec 15969 17 15976
subst 15950 15952 15909 15966 15977
= 15945 4670
refl 15943
law 15980
subst 15979 68 71 1978 15981
subst 15946 15947 15909 15978 15982
mulS 17 8
law 15984
subst 15942 15943 15909 15983 15985
= 15937 311
addS 5 1
law 15988
refl 15907
law 15990
subst 15987 14999 9 15989 15991
subst 15938 15939 15909 15986 15992
intro 15993
gen 15994
mp 15912 15936 15995
gen 15996
gen 15997
mp 75 15906 15998
intro 15999
= 15786 13853
imp 65 16001
all 16002
= 15792 48
ind 65
= 15798 1
* 0 5
= 1 16007
spec 49 1 1978
refl 48
law 16010
subst 16008 48 0 16009 16011
subst 16006 0 48 16012 15802
mp 16004 16005 16013
= 15832 1
= 15829 1
+ 64 5
* 6 17
= 1 16018
spec 62 1 1978
spec 61 5 16020
refl 13853
law 16022
subst 16019 13853 16017 16021 16023
= 15829 42
refl 15827
law 16026
subst 16025 59 64 1978 16027
subst 16016 16017 13853 16024 16028
subst 16015 15827 13853 16029 15835
intro 16030
gen 16031
mp 16003 16014 16032
gen 16033
mp 67 16000 16034
intro 16035
* 6 193
+ 15786 193
= 16037 16038
imp 61 16039
all 16040
+ 15792 0
= 13977 16042
ind 61
= 13981 1
+ 15798 0
= 1 16046
add0 15792
law 16048
refl 16042
law 16050
subst 16047 16042 15792 16049 16051
subst 2432 15792 16042 16052 15805
subst 16045 0 16042 16053 13985
mp 16043 16044 16054
* 168 6
= 16056 1
+ 12544 168
= 16058 1
+ 60 6
+ 69 5
+ 16061 168
= 16062 1
+ 60 5
s 16064
+ 16061 17
s 16066
= 16067 1
+ 15827 1
s 16069
+ 15829 5
s 16071
= 16072 1
+ 15827 193
+ 15829 6
= 16075 15001
refl 16074
law 16077
subst 16076 15827 15786 15838 16078
= 1 16075
addS 15827 1
law 16081
subst 16080 16074 16070 16082 16078
subst 16073 16074 16038 16079 16083
= 16067 193
+ 16061 1
+ 15843 5
= 16086 16087
+ 502 1
+ 15955 5
= 16089 16090
all 16091
spec 29 59 1978
spec 16092 1 16093
spec 16088 5 16094
refl 16065
law 16096
subst 16085 16064 16069 16095 16097
subst 16068 16070 16038 16084 16098
addS 60 5
law 16100
subst 16063 16065 16038 16099 16101
= 16058 15005
subst 16103 58 60 1978 14105
subst 16059 16060 16038 16102 16104
mulS 6 1
law 16106
subst 16057 14103 16038 16105 16107
intro 16108
gen 16109
mp 16041 16055 16110
gen 16111
mp 63 16036 16112
intro 16113
* 51 193
= 16115 193
imp 56 16116
all 16117
* 51 0
= 16119 0
ind 56
mul0 51
law 16122
mp 16120 16121 16123
* 51 6
= 16125 1
+ 55 51
+ 218 51
= 16128 1
+ 55 0
s 16130
+ 218 0
s 16132
= 16133 1
s 55
= 219 193
refl 16135
law 16137
subst 16136 55 1 1978 16138
= 16133 193
add0 55
law 16141
refl 16131
law 16143
subst 16140 16130 55 16142 16144
subst 16134 16135 193 16139 16145
addS 55 0
law 16147
subst 16129 16131 193 16146 16148
mulS 51 1
law 16150
subst 16126 16127 193 16149 16151
intro 16152
gen 16153
mp 16118 16124 16154
mp 57 16114 16155
intro 16156
= 9738 1
+ 15792 1
+ 15798 5
= 16160 1
= 16160 13
refl 16159
law 16163
subst 16162 15792 0 15802 16164
subst 16161 2 1 15772 16165
mulS 1 0
law 16167
subst 16158 16159 1 16166 16168
gen 16169
mp 54 16157 16170
intro 16171
* 0 193
= 16173 0
imp 49 16174
all 16175
* 0 0
= 16177 0
ind 49
mul0 0
law 16180
mp 16178 16179 16181
* 0 6
= 16183 1
+ 48 0
+ 16007 0
= 16186 1
add0 48
law 16188
subst 16187 48 0 1978 16189
mulS 0 1
law 16191
subst 16184 16185 0 16190 16192
intro 16193
gen 16194
mp 16176 16182 16195
mp 50 16172 16196
intro 16197
= 113 25
imp 16199 5159
= 128 8
= 127 5
imp 16201 16202
all 16203
spec 40 17 1978
spec 16204 5 16205
spec 16200 1 16206
= 135 1
= 15061 1
spec 14 5 12317
subst 16209 13 8 16210 1978
subst 16208 42 8 16211 15097
mp 36 16207 16212
intro 16213
gen 16214
gen 16215
gen 16216
mp 47 16198 16217
intro 16218
+ 17 193
= 16220 14999
imp 16221 37
imp 38 16222
all 16223
= 12291 12321
imp 16225 104
ind 38
subst 15752 12321 1 12325 1978
subst 4993 12291 1 16228 15018
intro 16229
mp 16226 16227 16230
= 15056 9
inj 25 8
law 16233
+ 112 6
= 16235 1
subst 16236 14999 9 15989 1978
= 1 16235
addS 17 1
law 16239
refl 16220
law 16241
subst 16238 16220 15056 16240 16242
subst 15059 16220 9 16237 16243
mp 16232 16234 16244
mp 36 1978 16245
intro 16246
intro 16247
gen 16248
mp 16224 16231 16249
gen 16250
gen 16251
mp 41 16219 16252
intro 16253
+ 112 18
= 16255 1
+ 15866 5
= 16257 1
+ 9696 1
+ 17 112
+ 16260 1
= 16261 10425
spec 9645 17 9646
spec 16262 1 16263
= 16257 13
spec 4671 5 4672
refl 19
law 16267
subst 16265 18 9696 16266 16268
subst 16258 16259 31 16264 16269
= 1 16257
+ 15866 1
= 16272 10424
spec 4726 5 4727
spec 16273 1 16274
subst 16271 19 20 16275 16268
subst 16256 19 31 16270 16276
gen 16277
gen 16278
gen 16279
mp 35 16254 16280
intro 16281
+ 17 13
+ 135 17
= 1 16284
spec 4726 1 4727
spec 9644 5 16286
refl 26
law 16288
subst 16285 26 16283 16287 16289
= 16255 113
refl 20
law 16292
subst 16291 8 13 9944 16293
subst 16256 16283 26 16290 16294
subst 16258 20 26 16295 16275
gen 16296
gen 16297
gen 16298
mp 30 16282 16299
intro 16300
+ 18 193
+ 17 14999
= 16302 16303
imp 21 16304
all 16305
+ 8 0
+ 5 12321
= 16307 16308
ind 21
+ 18 0
= 16311 1
= 18 25
= 1 12291
refl 12321
law 16315
subst 16314 12321 1 12325 16316
refl 8
law 16318
subst 16313 1 12321 16317 16319
add0 8
law 16321
subst 16312 8 16308 16320 16322
mp 16309 16310 16323
+ 15866 6
= 16325 1
s 19
s 16257
= 16328 1
s 20
s 16255
= 16331 1
+ 17 9
+ 112 15940
= 16334 113
= 1 15013
subst 16336 14999 9 15989 15029
refl 16333
law 16338
subst 16335 9 14999 16337 16339
= 1 16334
addS 17 8
law 16342
subst 16341 16333 16330 16343 16339
subst 16332 16333 16303 16340 16344
= 16328 193
refl 16327
law 16347
subst 16346 19 20 1978 16348
subst 16329 16330 16303 16345 16349
addS 18 1
law 16351
subst 16326 16327 16303 16350 16352
intro 16353
gen 16354
mp 16306 16324 16355
gen 16356
gen 16357
mp 24 16301 16358
intro 16359
= 14999 12263
imp 14 16361
all 16362
= 12321 2
ind 14
+ 0 5
= 1 16366
refl 2
law 16368
subst 16367 2 1 15772 16369
subst 15750 1 2 16370 12325
mp 16364 16365 16371
= 15940 1
s 13
= 1 12266
spec 11 1 1978
spec 10 5 16376
subst 16375 12263 16374 16377 12337
= 15940 193
refl 9
law 16380
subst 16379 8 13 1978 16381
subst 16373 16374 12263 16378 16382
subst 15014 9 12263 16383 15989
intro 16384
gen 16385
mp 16363 16372 16386
gen 16387
mp 16 16360 16388
intro 16389
+ 6 193
s 14999
= 16391 16392
imp 10 16393
all 16394
+ 193 0
= 16396 12322
ind 10
+ 6 0
= 16399 1
subst 14953 1 12321 16317 14975
add0 193
law 16402
subst 16400 193 12322 16401 16403
mp 16397 16398 16404
+ 168 6
= 16406 1
s 7
s 12269
= 16409 1
s 9
s 15940
= 16412 193
refl 16411
law 16414
subst 16413 9 14999 16337 16415
= 16409 193
refl 16408
law 16418
subst 16417 7 9 1978 16419
subst 16410 16411 16392 16416 16420
addS 6 1
law 16422
subst 16407 16408 16392 16421 16423
intro 16424
gen 16425
mp 16395 16405 16426
gen 16427
mp 12 16390 16428
intro 16429
+ 0 193
= 16431 193
imp 3 16432
all 16433
+ 0 0
= 16435 0
ind 3
add0 0
law 16438
mp 16436 16437 16439
+ 0 6
= 16441 1
s 2
s 16366
= 16444 193
refl 16443
law 16446
subst 16445 2 1 1978 16447
addS 0 1
law 16449
subst 16442 16443 193 16448 16450
intro 16451
gen 16452
mp 16434 16440 16453
mp 4 16430 16454"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 11
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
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
    (link Peanis.Theory.pa target part8.rest 11 result9
    (link Peanis.Theory.pa target part9.rest 1 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n2 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = n2)) → (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n1)) ∧ (∃ n6 : Nat, (((Nat.succ n1) + n6) = (n5 * n0)))))))))) → ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n2 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n2)) ∧ (∃ n6 : Nat, (((Nat.succ n2) + n6) = (n5 * n0)))))))))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))) :=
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
