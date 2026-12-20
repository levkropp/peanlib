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
v n1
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
= 5 0
imp 22 23
v n3
= 25 0
imp 26 23
= 4 17
imp 28 7
all 29
imp 30 7
+ 1 3
v n4
= 32 33
imp 34 7
all 35
imp 36 7
* 1 12
s 38
= 4 39
imp 40 7
all 41
imp 42 7
* 3 39
+ 44 1
= 5 45
imp 46 7
all 47
imp 48 7
imp 49 7
imp 43 50
imp 51 7
s 5
+ 53 3
v n8
= 54 55
imp 56 7
all 57
imp 58 7
s 12
+ 60 3
* 53 25
s 62
= 61 63
imp 64 7
all 65
imp 66 7
* 3 63
+ 68 12
= 33 69
imp 70 7
all 71
imp 72 7
imp 73 7
imp 67 74
imp 75 7
v n10
* 12 77
s 78
+ 79 3
s 53
* 81 25
s 82
= 80 83
imp 84 7
all 85
imp 86 7
* 3 83
+ 88 78
= 33 89
imp 90 7
all 91
imp 92 7
imp 93 7
imp 87 94
imp 95 7
imp 76 96
imp 59 97
all 98
all 99
s 25
+ 101 3
v n6
s 103
* 104 12
s 105
= 102 106
imp 107 7
all 108
imp 109 7
* 3 106
+ 111 25
= 5 112
imp 113 7
all 114
imp 115 7
imp 116 7
imp 110 117
imp 118 7
imp 119 7
imp 100 120
imp 121 7
imp 122 7
imp 52 123
imp 124 7
imp 125 7
all 126
imp 127 7
imp 128 7
all 129
imp 130 7
+ 12 3
= 132 17
imp 133 7
all 134
imp 135 7
s 17
+ 137 3
* 12 103
= 138 139
imp 140 7
all 141
imp 142 7
imp 143 7
imp 136 144
imp 145 7
imp 146 7
imp 131 147
imp 148 7
imp 149 7
all 150
imp 151 7
imp 37 152
imp 31 153
imp 154 7
imp 27 155
imp 156 7
imp 157 7
imp 24 158
imp 159 7
= 33 0
= 12 0
imp 161 162
= 32 17
imp 164 7
all 165
imp 166 7
= 61 103
imp 168 7
all 169
imp 170 7
* 17 5
+ 172 3
= 173 33
imp 174 7
imp 171 175
imp 176 7
imp 177 7
all 178
imp 179 7
imp 167 180
imp 181 7
imp 163 182
imp 183 7
= 3 0
imp 22 185
imp 162 185
= 32 5
imp 188 7
all 189
imp 190 7
= 54 103
imp 192 7
all 193
imp 194 7
imp 195 97
all 196
all 197
s 33
* 199 12
s 200
= 102 201
imp 202 7
all 203
imp 204 7
* 3 201
+ 206 25
= 5 207
imp 208 7
all 209
imp 210 7
imp 211 7
imp 205 212
imp 213 7
imp 214 7
imp 198 215
imp 216 7
imp 217 7
imp 52 218
imp 219 7
imp 220 7
all 221
imp 222 7
imp 223 7
all 224
imp 225 7
= 132 25
imp 227 7
all 228
imp 229 7
= 102 139
imp 231 7
all 232
imp 233 7
imp 234 7
imp 230 235
imp 236 7
imp 237 7
imp 226 238
imp 239 7
imp 240 7
all 241
imp 242 7
imp 191 243
imp 31 244
imp 245 7
imp 187 246
imp 247 7
imp 248 7
imp 186 249
imp 250 7
+ 3 1
= 5 252
imp 251 253
imp 184 254
imp 160 255
all 256
all 257
all 258
imp 16 259
imp 10 260
all 261
all 262"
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
= 25 112
imp 216 89
all 217
imp 218 89
imp 219 201
imp 117 191
imp 221 89
imp 220 222
imp 223 89
imp 224 89
all 225
imp 226 89
all 227
all 228
= 7 17
imp 230 89
all 231
imp 232 89
imp 200 233
all 234
all 235
s 51
+ 237 1
= 238 112
imp 239 89
all 240
imp 241 89
+ 51 1
= 243 17
imp 244 89
all 245
imp 246 89
= 113 51
imp 248 89
all 249
imp 250 89
imp 251 191
= 5 0
imp 253 191
* 51 5
s 255
= 238 256
imp 257 89
all 258
imp 259 89
* 1 256
+ 261 51
= 17 262
imp 263 89
all 264
imp 265 89
imp 266 89
imp 260 267
imp 268 89
v n6
= 169 270
imp 271 89
all 272
imp 273 89
* 168 112
s 275
= 7 276
imp 277 89
all 278
imp 279 89
* 1 276
+ 281 5
= 127 282
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
v n8
* 5 290
s 291
+ 292 1
s 168
* 294 112
s 295
= 293 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 291
= 127 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
imp 289 309
imp 274 310
all 311
all 312
s 112
+ 314 1
s 127
* 316 5
s 317
= 315 318
imp 319 89
all 320
imp 321 89
* 1 318
+ 323 112
= 17 324
imp 325 89
all 326
imp 327 89
imp 328 89
imp 322 329
imp 330 89
imp 331 89
imp 313 332
imp 333 89
imp 334 89
imp 269 335
imp 336 89
imp 337 89
all 338
imp 339 89
imp 340 89
all 341
imp 342 89
= 8 112
imp 344 89
all 345
imp 346 89
* 5 127
= 315 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 347 353
imp 354 89
imp 355 89
imp 343 356
imp 357 89
imp 358 89
all 359
imp 360 89
imp 247 361
imp 242 362
imp 363 89
imp 254 364
imp 365 89
imp 366 89
imp 252 367
imp 368 89
imp 369 361
imp 247 370
imp 242 371
all 372
all 373
all 374
= 243 5
imp 376 89
all 377
imp 378 89
= 25 69
imp 380 89
all 381
imp 382 89
imp 379 383
all 384
all 385
= 70 5
imp 387 89
all 388
imp 389 89
imp 192 108
imp 390 391
all 392
all 393
= 169 0
imp 395 89
all 396
imp 397 89
v n5
* 5 399
s 400
+ 401 1
= 402 296
imp 403 89
all 404
imp 405 89
+ 301 400
= 127 407
imp 408 89
all 409
imp 410 89
imp 411 89
imp 406 412
imp 413 89
imp 289 414
imp 398 415
all 416
all 417
imp 269 89
imp 418 419
imp 420 89
imp 421 89
imp 269 422
imp 423 89
imp 424 89
all 425
imp 426 89
imp 427 89
all 428
imp 429 89
all 430
= 243 6
imp 432 89
all 433
imp 434 89
all 435
= 243 69
imp 437 89
all 438
imp 439 89
imp 379 440
imp 247 441
all 442
all 443
* 112 1
= 445 17
imp 446 89
all 447
imp 448 89
= 445 69
imp 450 89
all 451
imp 452 89
imp 449 453
all 454
all 455
all 456
imp 173 108
all 458
all 459
= 59 17
imp 461 89
all 462
imp 463 89
imp 347 464
imp 379 465
all 466
imp 121 89
imp 467 468
imp 469 89
imp 470 89
imp 379 471
imp 472 89
imp 473 89
all 474
imp 475 89
all 476
all 477
= 7 314
imp 479 89
all 480
imp 481 89
* 314 1
+ 483 5
= 484 17
imp 485 89
all 486
imp 487 89
imp 488 89
imp 482 489
imp 490 89
imp 491 89
all 492
imp 493 89
all 494
all 495
* 276 1
+ 497 5
= 498 127
imp 499 89
all 500
imp 501 89
imp 502 89
imp 280 503
imp 504 89
imp 505 289
all 506
all 507
all 508
all 509
imp 289 89
all 511
imp 512 89
all 513
all 514
all 515
imp 379 197
all 517
* 5 5
* 5 519
s 520
= 58 521
imp 522 89
all 523
imp 524 89
imp 379 525
all 526
* 112 17
* 528 59
* 148 70
= 529 530
all 531
all 532
all 533
all 534
= 243 127
imp 536 89
all 537
imp 538 89
= 8 127
imp 540 89
all 541
imp 542 89
= 59 399
imp 544 89
all 545
imp 546 89
imp 543 547
imp 379 548
all 549
* 168 399
s 551
* 552 5
* 314 399
s 554
* 555 1
s 556
= 553 557
imp 558 89
all 559
imp 560 89
imp 561 89
all 562
imp 563 89
imp 233 564
imp 219 565
imp 550 566
imp 539 567
all 568
all 569
all 570
all 571
s 70
* 5 573
+ 574 1
* 17 575
s 576
s 69
* 578 573
= 577 579
all 580
all 581
all 582
= 59 112
imp 584 89
all 585
imp 586 89
imp 204 587
imp 379 588
all 589
= 7 112
imp 591 89
all 592
imp 593 89
* 6 127
s 595
* 596 1
* 314 127
s 598
* 599 17
s 600
= 597 601
imp 602 89
all 603
imp 604 89
imp 594 605
all 606
imp 607 89
all 608
imp 609 89
imp 590 610
imp 247 611
all 612
all 613
s 483
+ 528 5
* 615 616
+ 17 617
* 1 616
+ 619 17
* 620 314
+ 621 5
= 618 622
all 623
all 624
all 625
all 626
= 169 599
imp 628 89
all 629
imp 630 89
* 1 599
+ 632 17
= 399 633
imp 634 89
all 635
imp 636 89
imp 637 89
imp 631 638
imp 639 89
* 599 1
= 641 5
imp 642 89
all 643
imp 644 89
+ 399 5
= 646 633
imp 647 89
all 648
imp 649 89
imp 650 89
imp 631 651
imp 652 89
imp 645 653
imp 640 654
all 655
all 656
all 657
all 658
all 659
= 243 112
imp 661 89
all 662
imp 663 89
= 59 127
imp 665 89
all 666
imp 667 89
imp 347 668
imp 379 669
all 670
= 5 633
imp 672 89
all 673
imp 674 89
imp 675 89
imp 631 676
imp 677 89
= 169 399
imp 679 89
all 680
imp 681 89
* 168 270
s 683
= 7 684
imp 685 89
all 686
imp 687 89
v n7
* 1 684
+ 690 5
= 689 691
imp 692 89
all 693
imp 694 89
imp 695 89
imp 688 696
imp 697 89
= 112 691
imp 699 89
all 700
imp 701 89
imp 702 89
imp 688 703
imp 704 89
imp 698 705
imp 682 706
all 707
all 708
imp 709 89
imp 678 710
imp 711 89
imp 712 89
all 713
imp 714 89
imp 347 715
imp 671 716
imp 664 717
all 718
all 719
all 720
all 721
imp 289 543
all 723
all 724
all 725
all 726
+ 316 1
s 399
= 728 729
imp 730 89
all 731
imp 732 89
+ 317 112
= 734 399
* 316 1
+ 736 17
= 737 399
imp 738 204
imp 735 739
imp 733 740
all 741
all 742
all 743
all 744
all 745
all 746
= 169 314
imp 748 89
all 749
imp 750 89
+ 483 17
= 752 127
imp 753 89
all 754
imp 755 89
imp 756 89
imp 751 757
imp 758 89
= 484 127
imp 760 89
all 761
imp 762 89
imp 763 89
imp 482 764
imp 765 89
imp 766 104
imp 759 767
all 768
all 769
all 770
all 771
imp 289 505
all 773
all 774
all 775
all 776
= 7 599
imp 778 89
all 779
imp 780 89
+ 632 5
= 399 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 781 787
imp 788 89
imp 789 104
imp 640 790
all 791
all 792
all 793
all 794
all 795
= 128 5
imp 797 89
all 798
imp 799 89
* 168 127
s 801
= 7 802
imp 803 89
all 804
imp 805 89
* 1 802
+ 807 5
= 112 808
imp 809 89
all 810
imp 811 89
imp 812 89
imp 806 813
imp 814 89
imp 698 815
imp 682 816
all 817
all 818
imp 819 89
all 820
imp 821 89
imp 800 822
imp 467 823
imp 379 824
all 825
all 826
all 827
all 828
* 168 689
s 830
= 7 831
imp 832 89
all 833
imp 834 89
* 1 831
+ 836 5
= 290 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 835 842
imp 843 89
imp 844 289
imp 274 845
all 846
all 847
imp 848 89
imp 331 849
imp 850 89
imp 851 89
all 852
imp 853 89
imp 854 89
all 855
imp 856 89
all 857
all 858
all 859
all 860
* 168 290
s 862
= 7 863
imp 864 89
all 865
imp 866 89
v n9
* 1 863
+ 869 5
= 868 870
imp 871 89
all 872
imp 873 89
imp 874 89
imp 867 875
imp 876 89
imp 877 698
imp 682 878
all 879
all 880
= 169 112
imp 882 89
all 883
imp 884 89
= 399 808
imp 886 89
all 887
imp 888 89
imp 889 89
imp 806 890
imp 891 89
imp 892 698
imp 885 893
imp 881 894
all 895
all 896
all 897
all 898
all 899
all 900
all 901
* 5 689
s 903
+ 904 1
= 905 296
imp 906 89
all 907
imp 908 89
+ 301 903
= 127 910
imp 911 89
all 912
imp 913 89
imp 914 89
imp 909 915
imp 916 89
imp 289 917
imp 274 918
all 919
all 920
imp 921 332
imp 922 89
imp 923 89
imp 269 924
imp 925 89
imp 926 89
all 927
imp 928 89
imp 929 89
all 930
imp 931 89
s 270
= 169 933
imp 934 89
all 935
imp 936 89
imp 937 918
all 938
all 939
* 112 399
s 941
+ 942 1
s 316
* 944 5
s 945
= 943 946
imp 947 89
all 948
imp 949 89
* 1 946
+ 951 941
= 17 952
imp 953 89
all 954
imp 955 89
imp 956 89
imp 950 957
imp 958 89
imp 959 89
imp 940 960
imp 961 89
imp 962 89
imp 269 963
imp 964 89
imp 965 89
all 966
imp 967 89
imp 968 89
all 969
imp 970 89
imp 932 971
all 972
all 973
all 974
imp 932 89
all 976
imp 977 89
all 978
all 979
* 5 270
s 981
+ 982 1
= 983 296
imp 984 89
all 985
imp 986 89
+ 301 981
= 127 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 987 993
imp 994 89
imp 289 995
imp 398 996
all 997
all 998
= 315 256
imp 1000 89
all 1001
imp 1002 89
+ 261 112
= 17 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1003 1009
imp 1010 89
imp 1011 89
imp 999 1012
imp 1013 89
imp 1014 89
imp 269 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
= 1 51
imp 1023 1024
all 1025
all 1026
= 315 946
imp 1028 89
all 1029
imp 1030 89
+ 951 112
= 17 1032
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
imp 1031 1037
imp 1038 89
imp 1039 89
imp 940 1040
imp 1041 89
imp 1042 89
imp 269 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
= 169 689
imp 1052 89
all 1053
imp 1054 89
imp 1055 310
all 1056
all 1057
* 729 5
s 1059
= 315 1060
imp 1061 89
all 1062
imp 1063 89
* 1 1060
+ 1065 112
= 17 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1064 1071
imp 1072 89
imp 1073 89
imp 1058 1074
imp 1075 89
imp 1076 89
imp 269 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
* 1 112
= 5 1086
imp 1087 89
imp 1085 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1051 1093
all 1094
all 1095
all 1096
= 728 1060
imp 1098 89
all 1099
imp 1100 89
+ 1065 127
= 17 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1101 1107
imp 1108 89
imp 1109 89
imp 1058 1110
imp 1111 89
imp 1112 89
imp 269 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1085 104
imp 1121 1122
all 1123
all 1124
all 1125
all 1126
* 5 868
s 1128
+ 1129 1
= 1130 296
imp 1131 89
all 1132
imp 1133 89
+ 301 1128
= 127 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1134 1140
imp 1141 89
imp 289 1142
imp 274 1143
all 1144
all 1145
imp 1146 332
imp 1147 89
imp 1148 89
imp 269 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
+ 290 270
= 169 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 1143
all 1163
all 1164
* 399 112
s 1166
+ 1167 1
+ 270 127
s 1169
* 1170 5
s 1171
= 1168 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 1166
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1185 89
imp 1165 1186
imp 1187 89
imp 1188 89
imp 269 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1157 1197
all 1198
all 1199
imp 932 1200
all 1201
all 1202
all 1203
= 169 290
imp 1205 89
all 1206
imp 1207 89
imp 1208 1143
all 1209
all 1210
* 933 5
s 1212
= 728 1213
imp 1214 89
all 1215
imp 1216 89
* 1 1213
+ 1218 127
= 17 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1217 1224
imp 1225 89
imp 1226 89
imp 1211 1227
imp 1228 89
imp 1229 89
imp 269 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1055 1143
all 1239
all 1240
imp 1241 1074
imp 1242 89
imp 1243 89
imp 269 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 1252 390
imp 1238 1253
imp 132 1254
all 1255
all 1256
all 1257
all 1258
all 1259
imp 932 379
all 1261
all 1262
imp 379 1263
all 1264
= 243 399
imp 1266 89
all 1267
imp 1268 89
imp 1252 108
imp 1238 1270
imp 132 1271
imp 1269 1272
all 1273
all 1274
all 1275
all 1276
all 1277
= 238 399
imp 1279 89
all 1280
imp 1281 89
+ 399 1
= 1283 51
imp 1284 89
all 1285
imp 1286 89
= 17 0
imp 1287 1288
= 112 0
imp 1290 1288
v n10
* 5 1292
s 1293
+ 1294 1
= 1295 296
imp 1296 89
all 1297
imp 1298 89
+ 301 1293
= 127 1300
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
imp 1299 1305
imp 1306 89
imp 289 1307
imp 1208 1308
all 1309
all 1310
= 315 1213
imp 1312 89
all 1313
imp 1314 89
+ 1218 112
= 17 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
imp 1315 1321
imp 1322 89
imp 1323 89
imp 1311 1324
imp 1325 89
imp 1326 89
imp 269 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
= 8 399
imp 1336 89
all 1337
imp 1338 89
+ 729 1
= 1340 981
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
imp 1339 1345
imp 1346 89
imp 1347 89
imp 1335 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 539 1353
imp 1282 1354
imp 1355 89
imp 1291 1356
imp 1357 89
imp 1358 89
imp 1289 1359
imp 1360 89
= 315 17
imp 1362 89
all 1363
imp 1364 89
= 728 5
imp 1366 89
all 1367
imp 1368 89
imp 1157 1369
imp 1365 1370
imp 1361 1371
imp 539 1372
imp 1282 1373
all 1374
all 1375
all 1376
all 1377
all 1378
= 169 51
imp 1380 89
all 1381
imp 1382 89
imp 1383 415
all 1384
all 1385
* 237 5
s 1387
= 315 1388
imp 1389 89
all 1390
imp 1391 89
* 1 1388
+ 1393 112
= 17 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1392 1399
imp 1400 89
imp 1401 89
imp 1386 1402
imp 1403 89
imp 1404 89
imp 269 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
all 1413
imp 369 379
imp 117 1415
imp 242 1416
all 1417
all 1418
all 1419
= 113 127
imp 1421 89
all 1422
imp 1423 89
= 18 112
imp 1424 1425
imp 132 253
imp 1427 89
imp 1426 1428
imp 1429 89
= 159 127
imp 1431 89
all 1432
imp 1433 89
imp 1434 204
imp 1430 1435
all 1436
all 1437
all 1438
all 1439
imp 186 89
imp 1441 204
all 1442
all 1443
imp 543 219
imp 1157 1445
imp 1361 1446
imp 1282 1447
all 1448
all 1449
all 1450
all 1451
all 1452
+ 69 1
= 1454 112
imp 1455 89
imp 594 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 379 1464
all 1465
all 1466
= 1 112
imp 1288 1468
+ 445 5
= 1470 127
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
imp 594 1475
imp 1476 89
imp 664 1477
imp 1478 89
imp 1469 1479
imp 1480 89
imp 1458 1481
all 1482
all 1483
all 1484
all 1485
= 1 17
imp 253 1487
+ 70 5
= 1489 112
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 233 1494
imp 1495 89
imp 247 1496
imp 1497 89
imp 1488 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
all 1503
all 1504
= 315 399
imp 1506 89
all 1507
imp 1508 89
* 127 112
+ 1510 17
= 1511 399
imp 1512 89
imp 1509 1513
imp 1514 89
= 7 399
imp 1516 89
all 1517
imp 1518 89
* 127 5
+ 1520 1
= 1521 399
imp 1522 89
imp 1519 1523
imp 1524 89
= 112 5
= 17 1
imp 1527 89
imp 1526 1528
imp 1529 89
imp 1525 1530
imp 1515 1531
all 1532
all 1533
all 1534
all 1535
all 1536
all 1537
imp 1288 253
= 7 127
imp 1540 89
all 1541
imp 1542 89
+ 528 1
= 1544 127
imp 1545 89
imp 1543 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 664 1551
imp 1552 89
imp 1539 1553
imp 1554 89
imp 1481 1458
imp 1555 1556
imp 664 1557
all 1558
all 1559
all 1560
all 1561
imp 1481 1455
imp 1555 1563
all 1564
all 1565
all 1566
all 1567
imp 247 1461
imp 1569 89
imp 254 1570
imp 1571 89
all 1456
imp 1573 89
imp 1572 1574
all 1575
all 1576
all 1577
= 728 112
imp 1579 89
all 1580
imp 1581 89
s 133
+ 1583 1
= 1584 135
imp 1585 89
all 1586
imp 1587 89
imp 108 1588
imp 1582 1589
all 1590
all 1591
all 1592
all 1593
* 17 6
= 315 1595
imp 1596 89
all 1597
imp 1598 89
imp 1572 1599
imp 247 1600
all 1601
all 1602
all 1603
+ 148 1
= 1605 127
imp 1606 89
all 1607
imp 1608 89
imp 204 1609
imp 1609 204
imp 1611 89
imp 1610 1612
imp 1613 89
imp 1555 1614
imp 664 1615
all 1616
all 1617
all 1618
all 1619
imp 1157 543
imp 219 1621
imp 1361 1622
imp 539 1623
imp 1282 1624
all 1625
all 1626
all 1627
all 1628
all 1629
= 8 0
imp 1631 89
all 1632
imp 1633 89
imp 1634 191
all 1635
imp 369 191
imp 251 1637
all 1638
all 1639
all 1640
all 1624
all 1642
all 1643
all 1644
all 1645
= 25 51
imp 1647 89
all 1648
imp 1649 89
imp 1650 191
= 0 0
imp 1652 191
= 238 17
imp 1654 89
all 1655
imp 1656 89
= 243 0
imp 1658 89
all 1659
imp 1660 89
* 5 112
= 243 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
imp 1634 1667
imp 1668 89
imp 1669 89
imp 932 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1661 1675
imp 1657 1676
imp 1677 89
imp 1653 1678
imp 1679 89
imp 1680 89
imp 1651 1681
imp 1682 89
imp 1683 191
all 1684
all 1685
imp 1288 191
imp 1543 1607
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 664 1692
imp 1693 89
imp 1687 1694
imp 1695 89
imp 1696 104
imp 1555 1697
all 1698
all 1699
all 1700
all 1701
= 1454 0
imp 1703 89
imp 594 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 247 1709
imp 1710 89
imp 254 1711
imp 1712 89
imp 1713 191
all 1714
all 1715
= 169 1292
imp 1717 89
all 1718
imp 1719 89
v n12
* 5 1721
s 1722
+ 1723 1
= 1724 296
imp 1725 89
all 1726
imp 1727 89
+ 301 1722
= 127 1729
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 1728 1734
imp 1735 89
imp 289 1736
imp 1720 1737
all 1738
all 1739
s 689
+ 1741 1
s 290
* 1743 5
s 1744
= 1742 1745
imp 1746 89
all 1747
imp 1748 89
* 1 1745
+ 1750 689
= 17 1751
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
imp 1749 1756
imp 1757 89
imp 1758 89
imp 1740 1759
imp 1760 89
imp 1761 89
imp 269 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
= 127 0
imp 1771 1290
= 7 270
imp 1773 89
all 1774
imp 1775 89
* 399 127
+ 1777 1
= 1778 689
imp 1779 89
imp 1776 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1269 1785
imp 1786 89
imp 1772 1787
imp 1788 89
+ 290 1
= 1790 51
imp 1791 89
all 1792
imp 1793 89
imp 1794 1288
= 238 290
imp 1796 89
all 1797
imp 1798 89
v n13
* 5 1800
s 1801
+ 1802 1
= 1803 296
imp 1804 89
all 1805
imp 1806 89
+ 301 1801
= 127 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
imp 1807 1813
imp 1814 89
imp 289 1815
imp 1208 1816
all 1817
all 1818
imp 1819 1324
imp 1820 89
imp 1821 89
imp 269 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
= 1340 1128
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 1339 1835
imp 1836 89
imp 1837 89
imp 1830 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 539 1843
imp 1799 1844
imp 1845 89
imp 1291 1846
imp 1847 89
imp 1848 89
imp 1795 1849
imp 1850 89
imp 1794 253
= 270 0
imp 1853 253
= 243 689
imp 1855 89
all 1856
imp 1857 89
imp 1055 1816
all 1859
all 1860
imp 1861 1074
imp 1862 89
imp 1863 89
imp 269 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
= 8 290
imp 1873 89
all 1874
imp 1875 89
+ 1743 1
= 1877 1128
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1876 1882
imp 1883 89
imp 1884 89
imp 1872 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 1858 1890
imp 1799 1891
imp 1892 89
imp 1854 1893
imp 1894 89
imp 1895 89
imp 1852 1896
imp 1897 89
+ 270 1
= 1899 17
imp 1900 89
all 1901
imp 1902 89
= 1283 5
imp 1903 1904
= 25 270
imp 1906 89
all 1907
imp 1908 89
imp 1909 191
imp 1910 89
imp 1905 1911
imp 1912 89
imp 1913 1527
imp 1898 1914
imp 1851 1915
imp 1789 1916
imp 1770 1917
all 1918
all 1919
all 1920
all 1921
all 1922
all 1923
all 1924
all 1925
= 399 0
imp 1927 1290
= 243 270
imp 1929 89
all 1930
imp 1931 89
= 7 689
imp 1933 89
all 1934
imp 1935 89
* 270 127
+ 1937 1
= 1938 399
imp 1939 89
imp 1936 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1932 1945
imp 1946 89
imp 1928 1947
imp 1948 89
= 1899 51
imp 1950 89
all 1951
imp 1952 89
imp 1953 1288
= 238 270
imp 1955 89
all 1956
imp 1957 89
v n11
* 5 1959
s 1960
+ 1961 1
= 1962 296
imp 1963 89
all 1964
imp 1965 89
+ 301 1960
= 127 1967
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
imp 1966 1972
imp 1973 89
imp 289 1974
imp 1208 1975
all 1976
all 1977
imp 1978 1324
imp 1979 89
imp 1980 89
imp 269 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
= 1340 903
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1339 1994
imp 1995 89
imp 1996 89
imp 1989 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 539 2002
imp 1958 2003
imp 2004 89
imp 1291 2005
imp 2006 89
imp 2007 89
imp 1954 2008
imp 2009 89
imp 1953 253
imp 1771 253
imp 1055 1975
all 2013
all 2014
imp 2015 1074
imp 2016 89
imp 2017 89
imp 269 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
= 8 270
imp 2027 89
all 2028
imp 2029 89
+ 933 1
= 2031 903
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2030 2036
imp 2037 89
imp 2038 89
imp 2026 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 1269 2044
imp 1958 2045
imp 2046 89
imp 2012 2047
imp 2048 89
imp 2049 89
imp 2011 2050
imp 2051 89
imp 247 376
imp 1651 89
imp 2053 2054
imp 2055 89
imp 2056 1527
imp 2052 2057
imp 2010 2058
imp 1949 2059
all 2060
all 2061
all 2062
all 2063
all 2064
all 2065
= 1283 127
imp 2067 89
all 2068
imp 2069 89
imp 1771 1288
+ 1166 1
= 2072 127
imp 2073 89
imp 1776 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 1269 2079
imp 2080 89
imp 2071 2081
imp 2082 89
imp 1287 253
imp 1290 253
imp 1055 1308
all 2086
all 2087
imp 2088 1074
imp 2089 89
imp 2090 89
imp 269 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2099 1348
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 539 2104
imp 1282 2105
imp 2106 89
imp 2085 2107
imp 2108 89
imp 2109 89
imp 2084 2110
imp 2111 89
imp 1287 191
imp 274 1308
all 2114
all 2115
imp 2116 332
imp 2117 89
imp 2118 89
imp 269 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
= 728 981
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 543 2132
imp 2133 89
imp 2134 89
imp 2127 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 664 2140
imp 1282 2141
imp 2142 89
imp 1687 2143
imp 2144 89
imp 2145 89
imp 2113 2146
imp 2147 89
+ 1 51
= 5 2149
imp 2148 2150
imp 2112 2151
imp 2083 2152
imp 2070 2153
imp 1282 2154
all 2155
all 2156
all 2157
all 2158
all 2159
= 315 981
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
imp 347 2165
imp 2166 89
imp 2167 89
imp 2127 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 247 2173
imp 1282 2174
imp 2175 89
imp 254 2176
imp 2177 89
imp 2178 89
imp 2113 2179
imp 2180 89
* 399 17
+ 2182 1
= 2183 127
imp 2184 89
imp 1776 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 1269 2190
imp 2191 89
imp 2012 2192
imp 2193 89
= 1899 399
imp 2195 89
all 2196
imp 2197 89
imp 1927 1288
* 270 112
+ 2200 1
= 2201 399
imp 2202 89
imp 1936 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 1932 2208
imp 2209 89
imp 2199 2210
imp 2211 89
imp 1953 1290
= 169 868
imp 2214 89
all 2215
imp 2216 89
imp 2217 1975
all 2218
all 2219
* 1741 5
s 2221
= 315 2222
imp 2223 89
all 2224
imp 2225 89
* 1 2222
+ 2227 112
= 17 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
imp 2226 2233
imp 2234 89
imp 2235 89
imp 2220 2236
imp 2237 89
imp 2238 89
imp 269 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 2039
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 1269 2252
imp 1958 2253
imp 2254 89
imp 1772 2255
imp 2256 89
imp 2257 89
imp 2213 2258
imp 2259 89
imp 1953 191
imp 274 1975
all 2262
all 2263
imp 2264 332
imp 2265 89
imp 2266 89
imp 269 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
= 728 903
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 543 2280
imp 2281 89
imp 2282 89
imp 2275 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 664 2288
imp 1958 2289
imp 2290 89
imp 1687 2291
imp 2292 89
imp 2293 89
imp 2261 2294
imp 2295 89
= 112 2149
imp 2296 2297
imp 2260 2298
imp 2212 2299
imp 2198 2300
imp 1958 2301
= 238 689
imp 2303 89
all 2304
imp 2305 89
+ 689 1
= 2307 270
imp 2308 89
all 2309
imp 2310 89
imp 1853 1290
= 7 290
imp 2313 89
all 2314
imp 2315 89
* 689 127
+ 2317 1
= 2318 270
imp 2319 89
imp 2316 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 1858 2325
imp 2326 89
imp 2312 2327
imp 2328 89
= 2307 51
imp 2330 89
all 2331
imp 2332 89
imp 2333 253
imp 1927 253
imp 1055 1737
all 2336
all 2337
imp 2338 1074
imp 2339 89
imp 2340 89
imp 269 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
= 8 689
imp 2350 89
all 2351
imp 2352 89
= 1742 291
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
imp 2353 2358
imp 2359 89
imp 2360 89
imp 2349 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 1932 2366
imp 2306 2367
imp 2368 89
imp 2335 2369
imp 2370 89
imp 2371 89
imp 2334 2372
imp 2373 89
imp 2333 191
imp 1290 191
imp 274 1737
all 2377
all 2378
imp 2379 332
imp 2380 89
imp 2381 89
imp 269 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
= 1340 291
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 1339 2395
imp 2396 89
imp 2397 89
imp 2390 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 539 2403
imp 2306 2404
imp 2405 89
imp 2376 2406
imp 2407 89
imp 2408 89
imp 2375 2409
imp 2410 89
imp 2411 2150
imp 2374 2412
imp 2329 2413
imp 2311 2414
imp 2306 2415
all 2416
= 1790 689
imp 2418 89
all 2419
imp 2420 89
= 689 0
imp 2422 1288
= 243 290
imp 2424 89
all 2425
imp 2426 89
= 7 868
imp 2428 89
all 2429
imp 2430 89
* 290 112
+ 2432 1
= 2433 689
imp 2434 89
imp 2431 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2427 2440
imp 2441 89
imp 2423 2442
imp 2443 89
imp 1794 191
imp 274 1816
all 2446
all 2447
imp 2448 332
imp 2449 89
imp 2450 89
imp 269 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
= 728 1128
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
imp 543 2464
imp 2465 89
imp 2466 89
imp 2459 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 664 2472
imp 1799 2473
imp 2474 89
imp 1687 2475
imp 2476 89
imp 2477 89
imp 2445 2478
imp 2479 89
imp 2480 2150
imp 1898 2481
imp 2444 2482
imp 2421 2483
imp 1799 2484
all 2485
all 2486
= 238 868
imp 2488 89
all 2489
imp 2490 89
+ 868 1
= 2492 127
imp 2493 89
all 2494
imp 2495 89
= 290 0
imp 2497 1288
= 243 868
imp 2499 89
all 2500
imp 2501 89
= 7 1292
imp 2503 89
all 2504
imp 2505 89
* 868 112
+ 2507 1
= 2508 127
imp 2509 89
imp 2506 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2502 2515
imp 2516 89
imp 2498 2517
imp 2518 89
= 2492 51
imp 2520 89
all 2521
imp 2522 89
imp 2523 253
v n14
* 5 2525
s 2526
+ 2527 1
= 2528 296
imp 2529 89
all 2530
imp 2531 89
+ 301 2526
= 127 2533
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
imp 2532 2538
imp 2539 89
imp 289 2540
imp 1055 2541
all 2542
all 2543
imp 2544 1074
imp 2545 89
imp 2546 89
imp 269 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
= 1340 1293
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 1339 2560
imp 2561 89
imp 2562 89
imp 2555 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 539 2568
imp 2491 2569
imp 2570 89
imp 2085 2571
imp 2572 89
imp 2573 89
imp 2524 2574
imp 2575 89
imp 2523 191
imp 274 2541
all 2578
all 2579
imp 2580 332
imp 2581 89
imp 2582 89
imp 269 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
= 728 1293
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 543 2596
imp 2597 89
imp 2598 89
imp 2591 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 664 2604
imp 2491 2605
imp 2606 89
imp 1687 2607
imp 2608 89
imp 2609 89
imp 2577 2610
imp 2611 89
imp 2612 2150
imp 2576 2613
imp 2519 2614
imp 2496 2615
imp 2491 2616
all 2617
all 2618
all 2619
hyp
spec 2159 127 2621
spec 2620 112 2622
spec 2487 5 2623
spec 2417 17 2624
spec 2302 1 2625
mp 1282 2626 2621
mp 2070 2627 2621
mp 2194 2628 2621
mp 1361 2629 2621
mp 2181 2630 2621
intro 2631
intro 2632
intro 2633
gen 2634
gen 2635
gen 2636
intro 2637
intro 2638
gen 2639
gen 2640
intro 2641
imp 664 244
imp 252 89
imp 2643 2644
imp 2645 89
imp 2646 89
all 2647
= 25 127
imp 2649 89
all 2650
imp 2651 89
imp 2652 344
= 128 17
imp 2654 89
all 2655
imp 2656 89
imp 2657 191
imp 2658 89
imp 2653 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
spec 228 5 2621
spec 2664 51 2665
+ 5 51
= 17 2667
= 112 1
+ 51 5
= 2670 1
+ 17 51
= 1 2672
= 25 42
spec 15 5 2621
spec 2674 51 2675
refl 2667
law 2677
subst 2673 2667 2670 2676 2678
= 2670 243
imp 1989 2039
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 1269 2685
imp 1958 2686
imp 2687 89
imp 2071 2688
imp 2689 89
imp 2690 89
imp 1954 2691
imp 2692 89
imp 2026 1997
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 539 2698
imp 1958 2699
imp 2700 89
imp 2085 2701
imp 2702 89
imp 2703 89
imp 2011 2704
imp 2705 89
imp 1853 1771
* 689 399
+ 2708 1
= 2709 270
imp 2710 89
imp 2316 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 1858 2716
imp 2717 89
imp 2707 2718
imp 2719 89
imp 2333 1288
imp 1208 1737
all 2722
all 2723
imp 2724 1324
imp 2725 89
imp 2726 89
imp 269 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
= 2031 291
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2030 2740
imp 2741 89
imp 2742 89
imp 2735 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 1269 2748
imp 2306 2749
imp 2750 89
imp 2071 2751
imp 2752 89
imp 2753 89
imp 2721 2754
imp 2755 89
imp 2333 1290
imp 2217 1737
all 2758
all 2759
imp 2760 2236
imp 2761 89
imp 2762 89
imp 269 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2771 2361
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 1932 2776
imp 2306 2777
imp 2778 89
imp 1928 2779
imp 2780 89
imp 2781 89
imp 2757 2782
imp 2783 89
imp 539 661
= 128 51
imp 2786 89
all 2787
imp 2788 89
imp 2789 191
imp 2790 89
imp 2785 2791
imp 2792 89
imp 2793 1527
imp 2784 2794
imp 2756 2795
imp 2720 2796
imp 2422 1927
* 290 270
+ 2799 1
= 2800 689
imp 2801 89
imp 2431 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2427 2807
imp 2808 89
imp 2798 2809
imp 2810 89
imp 1794 1290
imp 2217 1816
all 2813
all 2814
imp 2815 2236
imp 2816 89
imp 2817 89
imp 269 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
= 1742 1128
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
imp 2353 2831
imp 2832 89
imp 2833 89
imp 2826 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 1932 2839
imp 1799 2840
imp 2841 89
imp 1928 2842
imp 2843 89
imp 2844 89
imp 2812 2845
imp 2846 89
imp 2056 2669
imp 1898 2848
imp 2847 2849
imp 2811 2850
all 2851
imp 2497 1853
* 868 689
+ 2854 1
= 2855 290
imp 2856 89
imp 2506 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2502 2862
imp 2863 89
imp 2853 2864
imp 2865 89
imp 2523 1288
imp 1853 1288
imp 1208 2541
all 2869
all 2870
imp 2871 1324
imp 2872 89
imp 2873 89
imp 269 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
= 1877 1293
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 1876 2887
imp 2888 89
imp 2889 89
imp 2882 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 1858 2895
imp 2491 2896
imp 2897 89
imp 2868 2898
imp 2899 89
imp 2900 89
imp 2867 2901
imp 2902 89
imp 2422 253
= 8 868
imp 2905 89
all 2906
imp 2907 89
s 868
+ 2909 1
= 2910 1293
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 2908 2915
imp 2916 89
imp 2917 89
imp 2555 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2427 2923
imp 2491 2924
imp 2925 89
imp 2904 2926
imp 2927 89
imp 2928 89
imp 2524 2929
imp 2930 89
imp 2931 2057
imp 2903 2932
imp 2866 2933
all 2934
all 2935
= 868 0
imp 2937 1290
= 243 1292
imp 2939 89
all 2940
imp 2941 89
= 7 1959
imp 2943 89
all 2944
imp 2945 89
* 1292 127
+ 2947 1
= 2948 868
imp 2949 89
imp 2946 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2942 2955
imp 2956 89
imp 2938 2957
imp 2958 89
+ 1292 1
= 2960 51
imp 2961 89
all 2962
imp 2963 89
imp 2964 1288
= 238 1292
imp 2966 89
all 2967
imp 2968 89
v n15
* 5 2970
s 2971
+ 2972 1
= 2973 296
imp 2974 89
all 2975
imp 2976 89
+ 301 2971
= 127 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 2977 2983
imp 2984 89
imp 289 2985
imp 1208 2986
all 2987
all 2988
imp 2989 1324
imp 2990 89
imp 2991 89
imp 269 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
= 1340 1960
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
imp 1339 3005
imp 3006 89
imp 3007 89
imp 3000 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 539 3013
imp 2969 3014
imp 3015 89
imp 1291 3016
imp 3017 89
imp 3018 89
imp 2965 3019
imp 3020 89
imp 2964 253
imp 2497 253
imp 1055 2986
all 3024
all 3025
imp 3026 1074
imp 3027 89
imp 3028 89
imp 269 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
= 8 1292
imp 3038 89
all 3039
imp 3040 89
s 1292
+ 3042 1
= 3043 1960
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3041 3048
imp 3049 89
imp 3050 89
imp 3037 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 2502 3056
imp 2969 3057
imp 3058 89
imp 3023 3059
imp 3060 89
imp 3061 89
imp 3022 3062
imp 3063 89
imp 3064 2057
imp 3021 3065
imp 2959 3066
all 3067
all 3068
all 3069
= 1292 0
imp 3071 1290
= 243 1959
imp 3073 89
all 3074
imp 3075 89
= 7 1721
imp 3077 89
all 3078
imp 3079 89
* 1959 127
+ 3081 1
= 3082 399
imp 3083 89
imp 3080 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3076 3089
imp 3090 89
imp 3072 3091
imp 3092 89
+ 1959 1
= 3094 51
imp 3095 89
all 3096
imp 3097 89
imp 3098 1288
= 238 1959
imp 3100 89
all 3101
imp 3102 89
v n16
* 5 3104
s 3105
+ 3106 1
= 3107 296
imp 3108 89
all 3109
imp 3110 89
+ 301 3105
= 127 3112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 3111 3117
imp 3118 89
imp 289 3119
imp 1208 3120
all 3121
all 3122
imp 3123 1324
imp 3124 89
imp 3125 89
imp 269 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
= 1340 1722
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 1339 3139
imp 3140 89
imp 3141 89
imp 3134 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 539 3147
imp 3103 3148
imp 3149 89
imp 1291 3150
imp 3151 89
imp 3152 89
imp 3099 3153
imp 3154 89
imp 3098 253
imp 1055 3120
all 3157
all 3158
imp 3159 1074
imp 3160 89
imp 3161 89
imp 269 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
= 2031 1722
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
imp 2030 3175
imp 3176 89
imp 3177 89
imp 3170 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 1269 3183
imp 3103 3184
imp 3185 89
imp 2012 3186
imp 3187 89
imp 3188 89
imp 3156 3189
imp 3190 89
imp 3191 2057
imp 3155 3192
imp 3093 3193
all 3194
all 3195
all 3196
all 3197
spec 2065 399 2621
spec 3198 127 3199
spec 3070 112 3200
spec 2936 5 3201
spec 2852 17 3202
spec 2797 1 3203
mp 1949 3204 2621
mp 2706 3205 2621
mp 2693 3206 2621
mp 2646 3207 2621
refl 5
law 3209
subst 1487 5 1 3208 3210
refl 243
law 3212
subst 2680 1 5 3211 3213
subst 2671 2670 2667 2679 3214
= 1 2670
mp 2643 2621 2621
intro 3217
intro 3218
mp 2645 2621 3219
intro 3220
dne 3221
imp 1927 191
imp 2390 2361
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 1932 3228
imp 2306 3229
imp 3230 89
imp 3223 3231
imp 3232 89
imp 3233 89
imp 2375 3234
imp 3235 89
imp 3236 379
imp 2311 3237
imp 2306 3238
= 1790 17
imp 3240 89
all 3241
imp 3242 89
= 315 1128
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 347 3248
imp 3249 89
imp 3250 89
imp 2459 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 247 3256
imp 1799 3257
imp 3258 89
imp 254 3259
imp 3260 89
imp 3261 89
imp 2445 3262
imp 3263 89
imp 3264 379
imp 3243 3265
imp 1799 3266
all 3267
spec 1419 399 2621
spec 3268 127 3269
spec 3239 17 3270
mp 1958 3271 2621
mp 2198 3272 2621
mp 2693 3273 2621
mp 664 3222 3274
subst 3216 243 17 3275 3213
subst 2669 243 2667 3215 3276
mp 2668 2621 3277
intro 3278
gen 3279
mp 2648 2666 3280
intro 3281
dne 3282
intro 3283
intro 3284
intro 3285
intro 3286
intro 3287
gen 3288
gen 3289
gen 3290
gen 3291
gen 3292
mp 2160 2642 3293
intro 3294
imp 1383 1308
all 3296
all 3297
= 1877 1388
imp 3299 89
all 3300
imp 3301 89
+ 1393 290
= 17 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
imp 3302 3308
imp 3309 89
imp 3310 89
imp 3298 3311
imp 3312 89
imp 3313 89
imp 269 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 1383 1975
all 3323
all 3324
= 2910 1388
imp 3326 89
all 3327
imp 3328 89
+ 1393 868
= 17 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
imp 3329 3335
imp 3336 89
imp 3337 89
imp 3325 3338
imp 3339 89
imp 3340 89
imp 269 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 2771 2743
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 1269 3354
imp 2306 3355
imp 3356 89
imp 1772 3357
imp 3358 89
imp 3359 89
imp 2757 3360
imp 3361 89
imp 2735 2361
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 1932 3367
imp 2306 3368
imp 3369 89
imp 2199 3370
imp 3371 89
imp 3372 89
imp 2721 3373
imp 3374 89
imp 2646 2669
imp 3375 3376
imp 3362 3377
imp 2720 3378
imp 3349 3379
imp 1383 1737
all 3381
all 3382
= 3043 1388
imp 3384 89
all 3385
imp 3386 89
+ 1393 1292
= 17 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 3387 3393
imp 3394 89
imp 3395 89
imp 3383 3396
imp 3397 89
imp 3398 89
imp 269 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 1794 1771
imp 1927 1771
imp 1720 1816
all 3410
all 3411
= 315 1745
imp 3413 89
all 3414
imp 3415 89
+ 1750 112
= 17 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
imp 3416 3422
imp 3423 89
imp 3424 89
imp 3412 3425
imp 3426 89
imp 3427 89
imp 269 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 2834
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 1932 3441
imp 1799 3442
imp 3443 89
imp 3409 3444
imp 3445 89
imp 3446 89
imp 3408 3447
imp 3448 89
= 127 1
imp 2056 3450
imp 1898 3451
imp 3449 3452
imp 2811 3453
imp 3407 3454
all 3455
imp 1383 1816
all 3457
all 3458
s 1959
+ 3460 1
= 3461 1388
imp 3462 89
all 3463
imp 3464 89
+ 1393 1959
= 17 3466
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
imp 3465 3471
imp 3472 89
imp 3473 89
imp 3459 3474
imp 3475 89
imp 3476 89
imp 269 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3485 2934
all 3486
all 3487
imp 1383 2541
all 3489
all 3490
s 1721
+ 3492 1
= 3493 1388
imp 3494 89
all 3495
imp 3496 89
+ 1393 1721
= 17 3498
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
imp 3497 3503
imp 3504 89
imp 3505 89
imp 3491 3506
imp 3507 89
imp 3508 89
imp 269 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 3067
all 3518
all 3519
all 3520
imp 1383 2986
all 3522
all 3523
= 1742 1388
imp 3525 89
all 3526
imp 3527 89
+ 1393 689
= 17 3529
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 3528 3534
imp 3535 89
imp 3536 89
imp 3524 3537
imp 3538 89
imp 3539 89
imp 269 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
= 1778 1292
imp 3549 89
imp 1776 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 1269 3555
imp 3556 89
imp 1772 3557
imp 3558 89
imp 2937 253
= 8 1959
imp 3561 89
all 3562
imp 3563 89
= 3461 1722
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
imp 3564 3569
imp 3570 89
imp 3571 89
imp 3170 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 2942 3577
imp 3103 3578
imp 3579 89
imp 3560 3580
imp 3581 89
imp 3582 89
imp 3156 3583
imp 3584 89
imp 3585 2057
imp 3155 3586
imp 3559 3587
imp 3548 3588
all 3589
all 3590
all 3591
all 3592
imp 1720 3120
all 3594
all 3595
imp 3596 1759
imp 3597 89
imp 3598 89
imp 269 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
= 1778 1959
imp 3608 89
imp 1776 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 1269 3614
imp 3615 89
imp 1772 3616
imp 3617 89
+ 1721 1
= 3619 51
imp 3620 89
all 3621
imp 3622 89
imp 3623 1288
= 238 1721
imp 3625 89
all 3626
imp 3627 89
v n17
* 5 3629
s 3630
+ 3631 1
= 3632 296
imp 3633 89
all 3634
imp 3635 89
+ 301 3630
= 127 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 3636 3642
imp 3643 89
imp 289 3644
imp 1208 3645
all 3646
all 3647
imp 3648 1324
imp 3649 89
imp 3650 89
imp 269 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
= 1340 1801
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 1339 3664
imp 3665 89
imp 3666 89
imp 3659 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 539 3672
imp 3628 3673
imp 3674 89
imp 1291 3675
imp 3676 89
imp 3677 89
imp 3624 3678
imp 3679 89
imp 3623 253
imp 3071 253
imp 1055 3645
all 3683
all 3684
imp 3685 1074
imp 3686 89
imp 3687 89
imp 269 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
= 8 1721
imp 3697 89
all 3698
imp 3699 89
= 3493 1801
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
imp 3700 3705
imp 3706 89
imp 3707 89
imp 3696 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3076 3713
imp 3628 3714
imp 3715 89
imp 3682 3716
imp 3717 89
imp 3718 89
imp 3681 3719
imp 3720 89
imp 3721 1914
imp 3680 3722
imp 3618 3723
imp 3607 3724
all 3725
all 3726
all 3727
all 3728
all 3729
imp 1720 3645
all 3731
all 3732
imp 3733 1759
imp 3734 89
imp 3735 89
imp 269 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
+ 1800 1
= 3745 51
imp 3746 89
all 3747
imp 3748 89
imp 3749 1288
= 238 1800
imp 3751 89
all 3752
imp 3753 89
v n18
* 5 3755
s 3756
+ 3757 1
= 3758 296
imp 3759 89
all 3760
imp 3761 89
+ 301 3756
= 127 3763
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 3762 3768
imp 3769 89
imp 289 3770
imp 1208 3771
all 3772
all 3773
imp 3774 1324
imp 3775 89
imp 3776 89
imp 269 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
= 1340 2526
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 1339 3790
imp 3791 89
imp 3792 89
imp 3785 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 539 3798
imp 3754 3799
imp 3800 89
imp 1291 3801
imp 3802 89
imp 3803 89
imp 3750 3804
imp 3805 89
imp 3749 253
imp 1055 3771
all 3808
all 3809
imp 3810 1074
imp 3811 89
imp 3812 89
imp 269 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
= 1877 2526
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
imp 1876 3826
imp 3827 89
imp 3828 89
imp 3821 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 1858 3834
imp 3754 3835
imp 3836 89
imp 1854 3837
imp 3838 89
imp 3839 89
imp 3807 3840
imp 3841 89
imp 3842 1914
imp 3806 3843
imp 1789 3844
imp 3744 3845
all 3846
all 3847
all 3848
all 3849
all 3850
all 3851
spec 1925 399 2621
spec 3852 127 3853
spec 3730 51 3854
spec 3593 399 3855
spec 3521 112 3856
spec 3488 17 3857
spec 3456 5 3858
spec 3380 1 3859
spec 1413 399 2621
mp 3322 3860 3861
mp 1949 3862 2621
mp 2010 3863 2621
mp 2052 3864 2621
mp 2056 3865 2621
intro 3866
intro 3867
intro 3868
intro 3869
gen 3870
gen 3871
gen 3872
gen 3873
gen 3874
gen 3875
mp 2066 3295 3876
intro 3877
imp 1794 89
imp 1853 89
imp 543 2669
imp 800 3881
spec 214 17 2621
spec 3882 1 3883
imp 1288 89
imp 1830 89
all 3886
imp 2591 89
all 3888
imp 3889 89
spec 979 689 2621
spec 3890 17 3891
+ 689 127
+ 3893 1
= 3894 112
imp 3895 89
all 3896
imp 3897 89
= 2307 112
imp 3899 89
all 3900
imp 3901 89
+ 270 5
= 3903 17
imp 3902 3904
= 113 689
imp 3906 89
all 3907
imp 3908 89
imp 3909 253
imp 3910 89
imp 3905 3911
imp 3912 89
= 1790 127
imp 3914 89
all 3915
imp 3916 89
+ 689 17
= 3918 112
imp 3917 3919
= 128 290
imp 3921 89
all 3922
imp 3923 89
imp 3924 1288
imp 3925 89
imp 3920 3926
imp 3927 89
+ 290 5
+ 3929 1
= 3930 127
imp 3931 89
all 3932
imp 3933 89
imp 3934 347
imp 3928 3935
= 2492 399
imp 3937 89
all 3938
imp 3939 89
= 3929 127
imp 3940 3941
= 1283 868
imp 3943 89
all 3944
imp 3945 89
imp 3946 253
imp 3947 89
imp 3942 3948
imp 3949 89
+ 868 5
+ 3951 1
= 3952 399
imp 3953 89
all 3954
imp 3955 89
imp 3956 204
imp 3950 3957
all 3958
= 113 270
imp 3960 89
all 3961
imp 3962 89
= 18 399
imp 3963 3964
= 1899 112
imp 3966 89
all 3967
imp 3968 89
imp 3969 253
imp 3970 89
imp 3965 3971
imp 3972 89
= 159 270
imp 3974 89
all 3975
imp 3976 89
imp 3977 204
imp 3973 3978
all 3979
all 3980
spec 1439 17 2621
spec 3981 270 3982
spec 3959 5 3983
spec 3936 112 3984
mp 3913 3985 2621
* 270 5
+ 3987 1
= 3988 290
imp 3989 89
all 3990
imp 3991 89
+ 1959 290
= 169 3993
imp 3994 89
all 3995
imp 3996 89
imp 3997 1816
all 3998
all 3999
s 2432
+ 4001 1
+ 868 270
s 4003
* 4004 5
s 4005
= 4002 4006
imp 4007 89
all 4008
imp 4009 89
* 1 4006
+ 4011 2432
= 17 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 4010 4017
imp 4018 89
imp 4019 89
imp 4000 4020
imp 4021 89
imp 4022 89
imp 269 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 2882 2918
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 2427 4036
imp 2491 4037
imp 4038 89
imp 2423 4039
imp 4040 89
imp 4041 89
imp 2867 4042
imp 4043 89
imp 2964 1290
imp 2497 1290
imp 2217 2986
all 4047
all 4048
imp 4049 2236
imp 4050 89
imp 4051 89
imp 269 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 3051
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 2502 4065
imp 2969 4066
imp 4067 89
imp 4046 4068
imp 4069 89
imp 4070 89
imp 4045 4071
imp 4072 89
+ 1721 868
= 169 4074
imp 4075 89
all 4076
imp 4077 89
imp 4078 2541
all 4079
all 4080
+ 1292 689
s 4082
* 4083 5
s 4084
= 315 4085
imp 4086 89
all 4087
imp 4088 89
* 1 4085
+ 4090 112
= 17 4091
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
imp 4089 4096
imp 4097 89
imp 4098 89
imp 4081 4099
imp 4100 89
imp 4101 89
imp 269 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
+ 290 399
+ 4111 1
= 4112 127
imp 4113 89
all 4114
imp 4115 89
imp 2908 4116
imp 4110 4117
imp 4073 4118
imp 2969 4119
* 399 1
imp 3098 1771
imp 2937 1771
imp 3596 3425
imp 4124 89
imp 4125 89
imp 269 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 3572
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 2942 4139
imp 3103 4140
imp 4141 89
imp 4123 4142
imp 4143 89
imp 4144 89
imp 4122 4145
imp 4146 89
imp 274 2986
all 4148
all 4149
imp 4150 332
imp 4151 89
imp 4152 89
imp 269 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
= 25 399
imp 4162 89
all 4163
imp 4164 89
imp 3041 4165
imp 4161 4166
imp 4147 4167
imp 3103 4168
all 4169
+ 270 112
imp 3071 1288
imp 3659 3708
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 3076 4177
imp 3628 4178
imp 4179 89
imp 4172 4180
imp 4181 89
imp 4182 89
imp 3624 4183
imp 4184 89
imp 274 3120
all 4186
all 4187
imp 4188 332
imp 4189 89
imp 4190 89
imp 269 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 3564 219
imp 4199 4200
imp 4185 4201
imp 3628 4202
all 4203
all 4204
imp 274 3645
all 4206
all 4207
imp 4208 332
imp 4209 89
imp 4210 89
imp 269 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 1445
imp 3806 4220
imp 3754 4221
all 4222
all 4223
all 4224
spec 1452 290 2621
spec 4225 689 4226
spec 4205 17 4227
spec 4170 4171 4228
spec 4120 4121 4229
mp 2491 4230 2621
mp 4044 4231 2621
imp 2217 2541
all 4233
all 4234
imp 4235 2236
imp 4236 89
imp 4237 89
imp 269 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
s 2507
+ 4247 1
= 4248 4085
imp 4249 89
all 4250
imp 4251 89
+ 4090 2507
= 17 4253
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
imp 4252 4258
imp 4259 89
imp 4260 89
imp 4081 4261
imp 4262 89
imp 4263 89
imp 269 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4246 4272
+ 1800 270
= 169 4274
imp 4275 89
all 4276
imp 4277 89
imp 4278 2986
all 4279
all 4280
* 1292 112
s 4282
+ 4283 1
+ 1959 127
s 4285
* 4286 5
s 4287
= 4284 4288
imp 4289 89
all 4290
imp 4291 89
* 1 4288
+ 4293 4282
= 17 4294
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 4292 4299
imp 4300 89
imp 4301 89
imp 4281 4302
imp 4303 89
imp 4304 89
imp 269 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4161 4313
all 4314
= 169 1959
imp 4316 89
all 4317
imp 4318 89
imp 4319 1816
all 4320
all 4321
* 2909 5
s 4323
= 1877 4324
imp 4325 89
all 4326
imp 4327 89
* 1 4324
+ 4329 290
= 17 4330
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
imp 4328 4335
imp 4336 89
imp 4337 89
imp 4322 4338
imp 4339 89
imp 4340 89
imp 269 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
= 169 1721
imp 4350 89
all 4351
imp 4352 89
imp 4353 2541
all 4354
all 4355
* 3042 5
s 4357
= 315 4358
imp 4359 89
all 4360
imp 4361 89
* 1 4358
+ 4363 112
= 17 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
imp 4362 4369
imp 4370 89
imp 4371 89
imp 4356 4372
imp 4373 89
imp 4374 89
imp 269 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
+ 2525 270
= 169 4384
imp 4385 89
all 4386
imp 4387 89
imp 4388 3120
all 4389
all 4390
+ 1721 127
s 4392
* 4393 5
s 4394
= 1168 4395
imp 4396 89
all 4397
imp 4398 89
* 1 4395
+ 4400 1166
= 17 4401
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
imp 4399 4406
imp 4407 89
imp 4408 89
imp 4391 4409
imp 4410 89
imp 4411 89
imp 269 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4199 4420
all 4421
all 4422
imp 4383 4423
imp 1162 3645
all 4425
all 4426
imp 4427 1186
imp 4428 89
imp 4429 89
imp 269 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4219 4438
all 4439
all 4440
imp 4161 4441
all 4442
spec 1203 290 2621
spec 4443 270 4444
spec 4424 399 4445
mp 4349 4446 2621
spec 4315 112 4447
spec 4273 1 4448
mp 1830 4449 2621
mp 4031 4232 4450
imp 1339 3992
imp 3992 1339
imp 4453 89
imp 4452 4454
* 270 399
+ 4456 1
= 4457 290
imp 4458 89
imp 1936 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 1932 4464
imp 4465 89
imp 3409 4466
imp 4467 89
imp 1853 1927
* 689 270
+ 4470 1
= 4471 868
imp 4472 89
imp 2316 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 1858 4478
imp 4479 89
imp 4469 4480
imp 4481 89
* 689 5
+ 4483 1
= 4484 868
imp 4485 89
all 4486
imp 4487 89
imp 2030 4488
imp 4488 2030
imp 4490 89
imp 4489 4491
imp 4492 89
imp 4482 4493
imp 1858 4494
* 290 17
+ 4496 1
= 4497 1292
imp 4498 89
imp 2431 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 2427 4504
imp 4505 89
imp 2904 4506
imp 4507 89
* 290 5
+ 4509 1
= 4510 1292
imp 4511 89
all 4512
imp 4513 89
imp 204 4514
imp 4514 204
imp 4516 89
imp 4515 4517
imp 4518 89
imp 4508 4519
imp 2427 4520
all 4521
= 1544 1959
imp 4523 89
imp 1543 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 664 4529
imp 4530 89
imp 1539 4531
imp 4532 89
= 1605 1959
imp 4534 89
all 4535
imp 4536 89
imp 204 4537
imp 4537 204
imp 4539 89
imp 4538 4540
imp 4541 89
imp 4533 4542
imp 664 4543
all 4544
all 4545
spec 1619 689 2621
spec 4546 399 4547
spec 4522 127 4548
spec 4495 1 4549
imp 4383 379
imp 4161 379
all 4552
spec 1264 290 2621
= 243 237
imp 4555 89
all 4556
imp 4557 89
= 238 5
imp 4559 89
all 4560
imp 4561 89
imp 4562 379
imp 4558 4563
imp 108 379
imp 247 4565
all 4566
spec 125 51 2621
spec 4567 237 4568
spec 4564 290 4569
spec 102 51 2621
mp 4558 4570 4571
mp 2491 4572 2621
mp 2502 4554 4573
spec 4553 270 4574
spec 4551 399 4575
mp 4349 4576 2621
mp 1932 4550 4577
mp 4468 4578 2621
mp 4452 2621 2621
intro 4580
intro 4581
mp 4455 4579 4582
intro 4583
dne 4584
= 128 127
imp 4586 89
all 4587
imp 4588 89
imp 2523 1290
= 2031 1293
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
imp 2030 4595
imp 4596 89
imp 4597 89
imp 4246 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 1269 4603
imp 2491 4604
imp 4605 89
imp 1772 4606
imp 4607 89
imp 4608 89
imp 4590 4609
imp 4610 89
imp 2964 1771
imp 1720 2986
all 4613
all 4614
imp 4615 3425
imp 4616 89
imp 4617 89
imp 269 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
= 1742 1960
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
imp 2353 4631
imp 4632 89
imp 4633 89
imp 4626 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 1932 4639
imp 2969 4640
imp 4641 89
imp 3409 4642
imp 4643 89
imp 4644 89
imp 4612 4645
imp 4646 89
= 1283 399
imp 4648 89
all 4649
imp 4650 89
imp 4246 2030
imp 4651 4652
imp 4647 4653
imp 1932 4654
imp 3098 1927
imp 4319 3120
all 4657
all 4658
= 315 4324
imp 4660 89
all 4661
imp 4662 89
+ 4329 112
= 17 4664
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
imp 4663 4669
imp 4670 89
imp 4671 89
imp 4659 4672
imp 4673 89
imp 4674 89
imp 269 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
= 1877 1722
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
imp 1876 4688
imp 4689 89
imp 4690 89
imp 4683 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 1858 4696
imp 3103 4697
imp 4698 89
imp 4469 4699
imp 4700 89
imp 4701 89
imp 4656 4702
imp 4703 89
imp 4161 2353
imp 1909 4705
imp 4704 4706
imp 1858 4707
all 4708
= 2910 1801
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
imp 2908 4714
imp 4715 89
imp 4716 89
imp 3659 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 2427 4722
imp 3628 4723
imp 4724 89
imp 2423 4725
imp 4726 89
imp 4727 89
imp 3624 4728
imp 4729 89
imp 4199 1876
imp 219 4731
imp 4730 4732
imp 2427 4733
all 4734
all 4735
imp 4219 543
imp 219 4737
imp 3806 4738
imp 539 4739
all 4740
all 4741
all 4742
spec 1645 290 2621
spec 4743 127 4744
spec 4736 112 4745
spec 4709 112 4746
spec 4655 1 4747
= 0 127
imp 4749 89
= 2 399
imp 4751 89
all 4752
imp 4753 89
= 0 1
imp 4755 89
imp 4756 379
imp 97 4757
spec 210 0 2621
spec 4758 127 4759
spec 97 127 2621
mp 4754 4760 4761
imp 1652 1290
= 243 1293
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
imp 1634 4768
imp 4769 89
imp 4770 89
imp 4246 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 1661 4776
imp 2491 4777
imp 4778 89
imp 4763 4779
imp 4780 89
imp 4781 89
imp 4590 4782
imp 4783 89
imp 2964 191
= 243 1960
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 1634 4790
imp 4791 89
imp 4792 89
imp 4161 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 1661 4798
imp 2969 4799
imp 4800 89
imp 1653 4801
imp 4802 89
imp 4803 89
imp 4785 4804
imp 4805 89
imp 4806 191
spec 1685 290 2621
spec 4807 112 4808
imp 191 1771
= 169 1960
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
imp 204 4815
imp 4816 89
imp 4817 89
imp 4626 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 379 4823
imp 2969 4824
imp 4825 89
imp 4810 4826
imp 4827 89
imp 4828 89
imp 4612 4829
imp 4830 89
subst 4831 127 0 2621 2621
mp 4784 4809 4832
mp 1290 2621 4833
intro 4834
refl 0
law 4836
subst 191 0 127 2621 4837
mp 1771 4835 4838
intro 4839
mp 4750 4762 4840
mp 1269 4748 4841
mp 4611 4842 2621
spec 92 112 2621
mp 4589 4843 4844
mp 1830 4845 2621
mp 1339 4585 4846
mp 3992 4451 4847
mp 3898 3986 4848
mp 2657 2621 4849
intro 4850
gen 4851
mp 3887 3892 4852
intro 4853
dne 4854
mp 121 2621 4855
intro 4856
refl 17
law 4858
subst 1468 17 0 2621 4859
spec 97 1 2621
subst 204 0 17 4860 4861
mp 121 2621 4862
intro 4863
mp 3885 4857 4864
intro 4865
dne 4866
mp 121 3884 4867
imp 2459 89
all 4869
spec 3890 1 3891
= 113 399
imp 4872 89
all 4873
imp 4874 89
imp 2030 4875
imp 2555 4876
imp 4647 4877
imp 2969 4878
imp 2353 1909
imp 4161 4880
imp 4704 4881
imp 3103 4882
all 4883
imp 1876 219
imp 4199 4885
imp 4730 4886
imp 3628 4887
all 4888
all 4889
spec 4225 127 4226
spec 4890 112 4891
spec 4884 5 4892
spec 4879 1 4893
mp 2491 4894 2621
mp 4611 4895 2621
mp 2459 4896 2621
mp 4453 2621 2621
intro 4898
intro 4899
mp 4455 4579 4900
intro 4901
dne 4902
= 4002 1060
imp 4904 89
all 4905
imp 4906 89
+ 1065 2432
= 17 4908
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
imp 4907 4913
imp 4914 89
imp 4915 89
imp 1861 4916
imp 4917 89
imp 4918 89
imp 269 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
= 113 112
imp 4928 89
all 4929
imp 4930 89
imp 2882 2908
imp 4589 4932
imp 4073 4933
imp 2502 4934
imp 4161 3041
imp 4165 4936
imp 4147 4937
imp 2942 4938
all 4939
imp 4199 3564
imp 219 4941
imp 4185 4942
imp 3076 4943
all 4944
all 4945
spec 4743 689 4744
spec 4946 17 4947
spec 4940 17 4948
spec 4935 4121 4949
= 0 689
imp 4951 89
= 2 290
imp 4953 89
all 4954
imp 4955 89
spec 4758 689 4759
spec 97 689 2621
mp 4956 4957 4958
subst 191 0 689 2621 4837
mp 2422 2621 4960
intro 4961
mp 4952 4959 4962
mp 2427 4950 4963
mp 4044 4964 2621
spec 92 17 2621
mp 4931 4965 4966
imp 682 2541
all 4968
all 4969
* 868 127
s 4971
+ 4972 1
* 314 5
s 4974
= 4973 4975
imp 4976 89
all 4977
imp 4978 89
* 1 4975
+ 4980 4971
= 17 4981
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
imp 4979 4986
imp 4987 89
imp 4988 89
imp 4970 4989
imp 4990 89
imp 4991 89
imp 269 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
mp 3905 2621 2621
intro 5001
intro 5002
mp 3912 2621 5003
intro 5004
dne 5005
imp 3909 89
imp 800 89
imp 5008 543
spec 206 17 2621
spec 5009 270 5010
mp 3910 2621 2621
intro 5012
intro 5013
mp 3912 2621 5014
intro 5015
dne 5016
mp 3909 5017 2621
mp 253 2621 5018
intro 5019
mp 5007 5011 5020
mp 3902 5006 5021
+ 1721 689
= 169 5023
imp 5024 89
all 5025
imp 5026 89
imp 5027 2541
all 5028
all 5029
+ 1292 399
s 5031
* 5032 5
s 5033
= 4248 5034
imp 5035 89
all 5036
imp 5037 89
* 1 5034
+ 5039 2507
= 17 5040
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
imp 5038 5045
imp 5046 89
imp 5047 89
imp 5030 5048
imp 5049 89
imp 5050 89
imp 269 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 2555 5059
spec 4315 5 4447
spec 5060 1 5061
mp 2459 5062 2621
subst 5000 3903 17 5022 5063
mp 4927 4967 5064
mp 3992 4903 5065
mp 1339 4897 5066
mp 2652 2621 5067
intro 5068
gen 5069
mp 4870 4871 5070
intro 5071
dne 5072
mp 347 2621 5073
intro 5074
= 1 5
refl 1
law 5077
subst 5076 1 0 2621 5078
spec 97 17 2621
subst 543 0 1 5079 5080
mp 347 2621 5081
intro 5082
mp 192 5075 5083
intro 5084
dne 5085
mp 347 4868 5086
intro 5087
= 2492 5
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
imp 5093 2431
spec 235 689 2621
spec 5094 51 5095
mp 3879 5096 2621
mp 1799 5088 5097
mp 1527 2621 5098
intro 5099
mp 1910 2621 2621
intro 5101
intro 5102
mp 1912 2621 5103
intro 5104
dne 5105
imp 1652 253
= 243 1128
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
imp 1634 5112
imp 5113 89
imp 5114 89
imp 1872 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 1661 5120
imp 1799 5121
imp 5122 89
imp 5107 5123
imp 5124 89
imp 5125 89
imp 1852 5126
imp 5127 89
imp 2591 4771
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 1661 5133
imp 2491 5134
imp 5135 89
imp 1653 5136
imp 5137 89
imp 5138 89
imp 2577 5139
imp 5140 89
imp 5141 191
spec 1685 689 2621
spec 5142 5 5143
imp 191 1288
= 169 1293
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
imp 204 5150
imp 5151 89
imp 5152 89
imp 2882 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 379 5158
imp 2491 5159
imp 5160 89
imp 5145 5161
imp 5162 89
imp 5163 89
imp 2867 5164
imp 5165 89
subst 5166 270 0 2621 2621
mp 5128 5144 5167
subst 1487 5 0 5168 3210
spec 97 399 2621
subst 2353 0 5 5169 5170
mp 1909 5106 5171
subst 5076 1 0 5172 5078
imp 1652 1288
imp 1830 5115
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 1661 5179
imp 1799 5180
imp 5181 89
imp 5174 5182
imp 5183 89
imp 5184 89
imp 1795 5185
imp 5186 89
spec 5142 17 5143
imp 191 1290
imp 4246 5153
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 379 5194
imp 2491 5195
imp 5196 89
imp 5189 5197
imp 5198 89
imp 5199 89
imp 4590 5200
imp 5201 89
= 1778 0
imp 5203 89
imp 1776 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 1269 5209
imp 5210 89
imp 1772 5211
imp 5212 89
= 3988 0
imp 5214 89
imp 1936 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 1932 5220
imp 5221 89
imp 3223 5222
imp 5223 89
imp 5224 191
spec 1715 127 2621
spec 5225 112 5226
= 4457 5
imp 5228 89
imp 1936 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 1932 5234
imp 5235 89
imp 3409 5236
imp 5237 89
subst 5238 270 0 2621 2621
mp 5213 5227 5239
subst 5202 112 0 5240 2621
mp 5187 5188 5241
subst 2669 0 1 5173 5242
mp 1527 2621 5243
intro 5244
mp 3880 5100 5245
intro 5246
dne 5247
mp 1527 2621 5248
intro 5249
imp 2422 191
imp 2591 2918
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 2427 5256
imp 2491 5257
imp 5258 89
imp 5251 5259
imp 5260 89
imp 5261 89
imp 2577 5262
imp 5263 89
imp 5264 191
imp 2523 5265
= 315 1960
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
imp 347 5271
imp 5272 89
imp 5273 89
imp 4161 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 247 5279
imp 2969 5280
imp 5281 89
imp 254 5282
imp 5283 89
imp 5284 89
imp 4785 5285
imp 5286 89
imp 5287 191
imp 2964 5288
all 5289
spec 1640 689 2621
spec 5290 270 5291
spec 5266 5 5292
mp 1794 5293 2621
mp 1898 5294 2621
subst 1487 5 0 5295 3210
subst 2353 0 5 5296 5170
mp 1909 5106 5297
subst 5076 1 0 5298 5078
imp 1771 191
imp 2591 4598
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 1269 5305
imp 2491 5306
imp 5307 89
imp 5300 5308
imp 5309 89
imp 5310 89
imp 2577 5311
imp 5312 89
imp 5313 191
imp 2523 5314
spec 5290 112 5291
spec 5315 17 5316
mp 1794 5317 2621
mp 1851 5318 2621
subst 2669 0 1 5299 5319
mp 1527 2621 5320
intro 5321
mp 3879 5250 5322
intro 5323
dne 5324
intro 5325
intro 5326
intro 5327
intro 5328
intro 5329
gen 5330
gen 5331
gen 5332
gen 5333
gen 5334
gen 5335
gen 5336
gen 5337
mp 1926 3878 5338
intro 5339
imp 253 1652
* 17 0
+ 5342 1
= 5343 0
imp 5344 89
imp 594 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 247 5350
imp 5351 89
imp 5341 5352
imp 5353 89
= 1544 0
imp 5355 89
imp 1543 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 664 5361
imp 5362 89
imp 1539 5363
imp 5364 89
= 1605 0
imp 5366 89
imp 1543 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 664 5372
imp 5373 89
imp 1687 5374
imp 5375 89
imp 5376 104
imp 5365 5377
= 147 0
imp 5379 89
imp 1519 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 539 5385
imp 5386 89
imp 2085 5387
imp 5388 89
= 1521 0
imp 5390 89
imp 1519 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 539 5396
imp 5397 89
imp 2376 5398
imp 5399 89
imp 5400 104
imp 5389 5401
all 5402
all 5378
all 5404
spec 1701 0 2621
spec 5405 5 5406
spec 5403 1 5407
spec 5378 0 5408
mp 1713 5409 2621
intro 4837
mp 5341 2621 5411
* 5 0
+ 5413 0
= 5414 0
imp 5415 89
imp 247 5416
imp 5417 89
spec 5348 0 2621
mp 247 2621 2621
+ 5342 0
= 5421 1
+ 0 0
add0 0
law 5424
+ 1 0
= 5421 5426
mul0 5
law 5428
refl 5414
law 5430
subst 5427 5413 0 5429 5431
subst 5422 5423 0 5425 5432
mp 5415 5420 5433
intro 5434
mp 5418 5419 5435
intro 5436
intro 5437
mp 5351 5412 5438
intro 5439
mp 5354 5410 5440
intro 5441
gen 5442
gen 5443
mp 1716 5340 5444
intro 5445
mp 1552 2621 2621
intro 5447
intro 5448
mp 1554 2621 5449
intro 5450
dne 5451
= 0 17
imp 5453 89
= 2 112
imp 5455 89
all 5456
imp 5457 89
spec 4758 17 4759
mp 5458 5459 5080
subst 191 0 17 2621 4837
mp 1288 2621 5461
intro 5462
mp 5454 5460 5463
mp 664 5452 5464
= 147 399
imp 5466 89
imp 1519 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 539 5472
imp 5473 89
imp 2085 5474
mp 5473 2621 2621
intro 5476
intro 5477
mp 5475 2621 5478
intro 5479
dne 5480
= 0 112
imp 5482 89
= 2 127
imp 5484 89
all 5485
imp 5486 89
spec 4758 112 4759
spec 97 112 2621
mp 5487 5488 5489
subst 191 0 112 2621 4837
mp 1290 2621 5491
intro 5492
mp 5483 5490 5493
mp 539 5481 5494
= 112 17
imp 5496 187
+ 1510 5
= 5498 399
imp 5499 89
imp 682 5500
imp 5501 89
= 315 270
imp 5503 89
all 5504
imp 5505 89
+ 1777 17
= 5507 270
imp 5508 89
imp 5506 5509
imp 5510 89
= 2072 270
imp 5512 89
imp 1776 5513
imp 5514 89
= 127 112
imp 5516 1528
imp 5517 89
imp 5515 5518
imp 5511 5519
= 728 689
imp 5521 89
all 5522
imp 5523 89
+ 4456 112
= 5525 689
imp 5526 89
imp 5524 5527
imp 5528 89
= 3988 689
imp 5530 89
imp 1936 5531
imp 5532 89
= 399 5
imp 2669 89
imp 5534 5535
imp 5536 89
imp 5533 5537
imp 5529 5538
all 5539
= 315 290
imp 5541 89
all 5542
imp 5543 89
+ 4470 17
= 5545 290
imp 5546 89
imp 5544 5547
imp 5548 89
= 4484 290
imp 5550 89
imp 2316 5551
imp 5552 89
= 270 5
imp 5554 1528
imp 5555 89
imp 5553 5556
imp 5549 5557
all 5558
all 5559
= 315 868
imp 5561 89
all 5562
imp 5563 89
+ 2432 17
= 5565 868
imp 5566 89
imp 5564 5567
imp 5568 89
= 4510 868
imp 5570 89
imp 2431 5571
imp 5572 89
imp 5573 1530
imp 5569 5574
all 5575
all 5576
all 5577
= 1511 1292
imp 5579 89
imp 1509 5580
imp 5581 89
= 1521 1292
imp 5583 89
imp 1519 5584
imp 5585 89
imp 5586 1530
imp 5582 5587
all 5588
all 5589
all 5590
all 5591
spec 1537 399 2621
spec 5592 127 5593
spec 5578 112 5594
spec 5560 5 5595
spec 5540 17 5596
spec 5520 1 5597
mp 5502 5598 2621
mp 5469 5599 2621
mp 5496 2621 2621
intro 5601
intro 5602
mp 5497 5600 5603
intro 5604
dne 5605
intro 5606
mp 5466 2621 2621
intro 5608
intro 5609
mp 5468 2621 5610
intro 5611
dne 5612
mp 5466 5607 5613
intro 5614
mp 1519 2621 2621
intro 5616
intro 5617
mp 5468 2621 5618
intro 5619
dne 5620
mp 1519 5615 5621
intro 5622
mp 5469 5623 2621
mp 5496 2621 5624
intro 5625
gen 5626
mp 5471 5495 5627
intro 5628
dne 5629
intro 5630
mp 1545 2621 2621
intro 5632
intro 5633
mp 1547 2621 5634
intro 5635
dne 5636
mp 1545 5631 5637
intro 5638
mp 1543 2621 2621
intro 5640
intro 5641
mp 1547 2621 5642
intro 5643
dne 5644
mp 1543 5639 5645
intro 5646
mp 1548 5647 2621
mp 37 2621 5648
intro 5649
gen 5650
mp 1550 5465 5651
intro 5652
dne 5653
mp 104 2621 5654
intro 5655
mp 1687 2621 2621
intro 5657
intro 5658
mp 1695 2621 5659
intro 5660
dne 5661
mp 1288 5662 2621
subst 5076 1 0 5663 5078
mp 1539 2621 2621
intro 5665
intro 5666
mp 1554 2621 5667
intro 5668
dne 5669
mp 1288 5670 2621
subst 1527 0 1 5664 5671
mp 104 2621 5672
intro 5673
mp 3885 5656 5674
intro 5675
dne 5676
intro 5677
intro 5678
gen 5679
gen 5680
gen 5681
gen 5682
mp 1702 5446 5683
intro 5684
mp 1680 2621 2621
intro 5686
intro 5687
mp 1682 2621 5688
intro 5689
dne 5690
mp 1653 2621 2621
intro 5692
intro 5693
mp 1679 5691 5694
intro 5695
dne 5696
mp 1652 5697 4837
intro 5698
gen 5699
gen 5700
mp 1686 5685 5701
intro 5702
imp 1287 89
imp 2099 1339
imp 1424 5705
imp 2260 5706
imp 1269 5707
imp 1958 5708
imp 2333 1771
imp 1740 3425
imp 5711 89
imp 5712 89
imp 269 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5721 2361
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 1932 5726
imp 2306 5727
imp 5728 89
imp 3409 5729
imp 5730 89
imp 5731 89
imp 5710 5732
imp 5733 89
imp 2275 2030
imp 4165 5735
imp 5734 5736
imp 1932 5737
imp 2306 5738
all 5739
imp 1830 1885
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 1858 5745
imp 1799 5746
imp 5747 89
imp 2868 5748
imp 5749 89
imp 5750 89
imp 1795 5751
imp 5752 89
imp 2390 2353
imp 219 5754
imp 5753 5755
imp 1858 5756
imp 1799 5757
all 5758
all 5759
imp 2882 2563
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
imp 539 5765
imp 2491 5766
imp 5767 89
imp 1291 5768
imp 5769 89
imp 5770 89
imp 2867 5771
imp 5772 89
imp 2459 543
imp 219 5774
imp 5773 5775
imp 539 5776
imp 2491 5777
all 5778
all 5779
all 5780
spec 1629 127 2621
spec 5781 112 5782
spec 5760 17 5783
spec 5740 5 5784
spec 5709 1 5785
= 1899 5
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
imp 5791 1776
spec 235 127 2621
spec 5792 51 5793
mp 5704 5794 2621
mp 1282 5786 5795
mp 539 5796 2621
mp 1361 5797 2621
mp 219 5798 2621
mp 1157 5799 2621
mp 543 2621 5800
intro 5801
imp 398 1143
all 5803
all 5804
imp 5805 1012
imp 5806 89
imp 5807 89
imp 269 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 398 1308
all 5817
all 5818
imp 5819 1012
imp 5820 89
imp 5821 89
imp 269 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5830 1024
spec 1026 127 2621
spec 5831 1 5832
imp 682 1308
all 5834
all 5835
= 728 4975
imp 5837 89
all 5838
imp 5839 89
+ 4980 127
= 17 5841
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
imp 5840 5846
imp 5847 89
imp 5848 89
imp 5836 5849
imp 5850 89
imp 5851 89
imp 269 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
= 25 0
imp 5861 89
all 5862
imp 5863 89
spec 1635 5 2621
imp 2275 2039
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 1269 5870
imp 1958 5871
imp 5872 89
imp 5300 5873
imp 5874 89
imp 5875 89
imp 2261 5876
imp 5877 89
imp 5878 191
imp 1953 5879
= 315 291
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
imp 347 5885
imp 5886 89
imp 5887 89
imp 2390 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 247 5893
imp 2306 5894
imp 5895 89
imp 254 5896
imp 5897 89
imp 5898 89
imp 2375 5899
imp 5900 89
imp 5901 191
imp 2333 5902
all 5903
spec 1640 127 2621
spec 5904 112 5905
spec 5880 17 5906
mp 1287 5907 2621
mp 1361 5908 2621
subst 121 17 0 5909 2621
mp 5864 5865 5910
subst 5860 5 0 5911 2621
mp 5816 5833 5912
subst 5076 1 51 5913 5078
subst 1339 51 1 5914 2621
mp 543 2621 5915
intro 5916
mp 5704 5802 5917
intro 5918
dne 5919
intro 5920
intro 5921
intro 5922
intro 5923
gen 5924
gen 5925
gen 5926
gen 5927
gen 5928
mp 1646 5703 5929
intro 5930
mp 252 2621 2621
intro 5932
intro 5933
mp 368 2621 5934
intro 5935
dne 5936
mp 251 5937 2621
intro 5938
intro 5939
gen 5940
gen 5941
gen 5942
mp 1641 5931 5943
intro 5944
spec 214 1 2621
spec 213 0 5946
mp 1634 5947 2621
mp 97 5948 4861
intro 5949
gen 5950
mp 1636 5945 5951
intro 5952
imp 5878 5870
imp 1269 5954
imp 1958 5955
imp 5901 5893
imp 247 5957
imp 2306 5958
all 5959
spec 374 127 2621
spec 5960 112 5961
spec 5956 17 5962
mp 1282 5963 2621
mp 539 5964 2621
mp 1361 5965 2621
imp 108 800
imp 2657 5967
all 5968
spec 125 5 2621
spec 5969 1 5970
spec 123 127 5971
imp 2088 1110
imp 5973 89
imp 5974 89
imp 269 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
= 128 399
imp 5984 89
all 5985
imp 5986 89
= 1340 1213
imp 5988 89
all 5989
imp 5990 89
+ 1218 399
= 17 5992
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
imp 5991 5997
imp 5998 89
imp 5999 89
imp 1978 6000
imp 6001 89
imp 6002 89
imp 269 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 2247 121
imp 6011 6012
imp 5987 6013
imp 1858 6014
= 1283 270
imp 6016 89
all 6017
imp 6018 89
= 728 2222
imp 6020 89
all 6021
imp 6022 89
+ 2227 127
= 17 6024
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
imp 6023 6029
imp 6030 89
imp 6031 89
imp 2760 6032
imp 6033 89
imp 6034 89
imp 269 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 5721 108
imp 6043 6044
imp 6019 6045
imp 2427 6046
all 6047
= 728 1745
imp 6049 89
all 6050
imp 6051 89
+ 1750 127
= 17 6053
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
imp 6052 6058
imp 6059 89
imp 6060 89
imp 3412 6061
imp 6062 89
imp 6063 89
imp 269 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 1872 108
imp 6072 6073
imp 3969 6074
imp 2502 6075
all 6076
all 6077
imp 2871 1227
imp 6079 89
imp 6080 89
imp 269 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 2555 108
imp 6089 6090
imp 132 6091
imp 2942 6092
all 6093
all 6094
all 6095
spec 1277 399 2621
spec 6096 17 6097
spec 6078 112 6098
spec 6048 5 6099
spec 6015 1 6100
spec 4564 399 4569
mp 4558 6102 4571
mp 1958 6103 2621
mp 1932 6101 6104
mp 1424 6105 2621
mp 5983 6106 2621
mp 1335 6107 2621
mp 108 5972 6108
mp 1339 6109 2621
intro 6110
mp 1344 2621 2621
intro 6112
intro 6113
mp 1346 2621 6114
intro 6115
dne 6116
mp 1344 6111 6117
intro 6118
mp 1339 2621 2621
intro 6120
intro 6121
mp 1346 2621 6122
intro 6123
dne 6124
mp 1339 6119 6125
intro 6126
mp 1347 2621 2621
intro 6128
intro 6129
mp 1349 2621 6130
intro 6131
dne 6132
mp 1347 6127 6133
intro 6134
mp 1335 2621 2621
intro 6136
intro 6137
mp 1349 2621 6138
intro 6139
dne 6140
mp 1335 6135 6141
intro 6142
mp 1350 6143 2621
mp 4165 2621 6144
intro 6145
gen 6146
mp 1352 5966 6147
intro 6148
dne 6149
intro 6150
intro 6151
intro 6152
intro 6153
intro 6154
gen 6155
gen 6156
gen 6157
gen 6158
gen 6159
mp 1630 5953 6160
intro 6161
all 1546
imp 6163 89
= 1605 528
imp 6165 89
all 6166
imp 6167 89
= 147 1510
imp 6169 89
all 6170
imp 6171 89
+ 1510 1
= 6173 5
imp 6174 89
all 6175
imp 6176 89
= 147 5
imp 6178 89
all 6179
imp 6180 89
imp 6177 6181
imp 6172 6182
= 2072 17
imp 6184 89
all 6185
imp 6186 89
= 2072 5
imp 6188 89
all 6189
imp 6190 89
imp 108 6191
imp 6187 6192
all 6193
spec 125 70 2621
spec 6194 69 6195
spec 6183 112 6196
= 147 1520
imp 6198 89
all 6199
imp 6200 89
imp 108 6201
imp 4589 6202
* 399 5
= 2183 6204
imp 6205 89
all 6206
imp 6207 89
imp 108 6208
imp 4651 6209
all 6210
* 270 17
+ 6212 1
= 6213 148
imp 6214 89
all 6215
imp 6216 89
imp 108 6217
imp 3969 6218
all 6219
all 6220
spec 157 17 2621
spec 6221 17 6222
spec 6211 1 6223
spec 6203 5 6224
mp 4931 6225 4966
mp 204 6226 2621
mp 6168 6197 6227
imp 1525 89
all 6229
imp 6230 89
imp 539 6231
imp 6232 89
imp 2376 6233
imp 6234 89
all 1523
imp 6236 89
imp 6235 6237
= 1454 270
imp 6239 89
imp 594 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 247 6245
imp 6246 89
imp 254 6247
imp 6248 89
all 6240
imp 6250 89
imp 6249 6251
all 6252
spec 1577 112 2621
spec 6253 17 6254
spec 6238 5 6255
mp 1555 6256 2621
mp 6164 6228 6257
intro 6258
mp 1610 2621 6259
= 728 127
imp 6261 89
all 6262
imp 6263 89
spec 181 112 2621
= 728 148
imp 6266 89
all 6267
imp 6268 89
= 1340 146
imp 6270 89
all 6271
imp 6272 89
= 1340 5
imp 6274 89
all 6275
imp 6276 89
imp 6181 6277
imp 6273 6278
= 2031 17
imp 6280 89
all 6281
imp 6282 89
= 2031 5
imp 6284 89
all 6285
imp 6286 89
imp 108 6287
imp 6283 6288
all 6289
spec 125 314 2621
spec 6290 70 6291
spec 6279 112 6292
* 112 168
+ 6294 1
= 6295 148
imp 6296 89
all 6297
imp 6298 89
= 728 6294
imp 6300 89
all 6301
imp 6302 89
* 127 314
= 1340 6304
imp 6305 89
all 6306
imp 6307 89
+ 6304 1
= 6309 5
imp 6310 89
all 6311
imp 6312 89
imp 6313 6277
imp 6308 6314
spec 6290 1595 6291
spec 6315 70 6316
* 127 6
= 1340 6318
imp 6319 89
all 6320
imp 6321 89
imp 6235 6322
imp 539 6323
= 2031 1595
imp 6325 89
all 6326
imp 6327 89
imp 6249 6328
imp 247 6329
all 6330
spec 1603 112 2621
spec 6331 17 6332
spec 6324 5 6333
mp 664 6334 2621
mp 1555 6335 2621
mp 6303 6317 6336
= 315 5
imp 6338 89
all 6339
imp 6340 89
= 6309 1520
imp 6342 89
all 6343
imp 6344 89
imp 6341 6345
imp 4589 6346
spec 6211 6 6223
spec 6347 1 6348
mp 4931 6349 4966
imp 204 89
spec 235 1 2621
spec 234 5 6352
mp 6351 6353 2621
mp 186 6350 6354
mp 6299 6337 6355
mp 6269 6293 6356
mp 1609 6357 2621
mp 6264 6265 6358
intro 6359
dne 6360
intro 6361
mp 1611 6260 6362
intro 6363
intro 6364
intro 6365
gen 6366
gen 6367
gen 6368
gen 6369
mp 1620 6162 6370
intro 6371
mp 1569 2621 2621
intro 6373
intro 6374
mp 1571 2621 6375
intro 6376
dne 6377
mp 247 6378 2621
+ 5 528
s 6380
+ 6381 1
= 6382 6294
imp 6383 89
all 6384
imp 6385 89
= 728 6381
imp 6387 89
all 6388
imp 6389 89
+ 17 1510
s 6391
= 1340 6392
imp 6393 89
all 6394
imp 6395 89
+ 6392 1
= 6397 5
imp 6398 89
all 6399
imp 6400 89
imp 6401 6277
imp 6396 6402
+ 1 69
s 6404
spec 6290 6405 6291
spec 6403 1595 6406
= 314 6405
= 316 1
imp 6409 6277
spec 110 314 2621
spec 6410 6405 6411
= 316 193
= 616 1
* 5 17
+ 1 6415
= 1 6380
= 6380 8
= 445 1086
spec 66 17 2621
spec 6419 5 6420
refl 6404
law 6422
subst 6418 69 6415 6421 6423
subst 6417 6404 6416 6424 6423
+ 6415 1
* 17 112
+ 6427 1
+ 1 6427
= 6428 6429
spec 15 6415 2621
spec 6430 1 6431
= 616 13
refl 1454
law 6434
subst 6433 69 6415 6421 6435
subst 6414 6426 6416 6432 6436
subst 6414 6416 6404 6425 6437
= 1 616
subst 6439 1454 112 2621 6435
subst 3450 1454 6404 6438 6440
refl 314
law 6442
subst 6413 112 6404 6441 6443
mp 6408 6412 6444
mp 6390 6407 6445
+ 112 528
+ 6447 1
= 6448 6294
imp 6449 89
all 6450
imp 6451 89
= 6382 6447
imp 6453 89
all 6454
imp 6455 89
+ 127 1510
= 6397 6457
imp 6458 89
all 6459
imp 6460 89
+ 6457 1
= 6462 5
imp 6463 89
all 6464
imp 6465 89
imp 6466 6401
imp 6461 6467
+ 112 1777
s 6469
+ 6470 1
= 6471 17
imp 6472 89
all 6473
imp 6474 89
= 6471 5
imp 6476 89
all 6477
imp 6478 89
imp 108 6479
imp 6475 6480
all 6481
+ 17 69
spec 125 6405 2621
spec 6482 6483 6484
spec 6468 1595 6485
= 1544 528
imp 6487 89
all 6488
imp 6489 89
= 169 127
imp 6491 89
all 6492
imp 6493 89
+ 127 5
= 6397 6495
imp 6496 89
all 6497
imp 6498 89
imp 6177 6499
imp 6494 6500
+ 112 17
s 6502
+ 6503 1
= 6504 646
imp 6505 89
all 6506
imp 6507 89
imp 108 6508
imp 1509 6509
all 6510
spec 1593 1 2621
spec 1592 17 6512
spec 6511 69 6513
spec 6501 69 6514
mp 594 6515 2621
spec 92 69 2621
mp 6490 6516 6517
mp 6456 6486 6518
= 6483 1595
= 6447 1
imp 6521 6466
spec 110 6483 2621
spec 6522 1595 6523
+ 6415 17
= 1 6294
= 6294 1
* 17 2670
+ 51 17
* 112 6529
= 6530 1
+ 17 6415
+ 1 112
= 113 6533
spec 15 17 2621
spec 6534 6415 6535
* 17 51
+ 6537 69
* 112 51
+ 6539 528
= 6540 1
= 6447 113
refl 6483
law 6543
subst 6542 69 6415 6421 6544
+ 1 528
= 6540 6546
spec 53 17 2621
refl 6538
law 6549
subst 6547 6537 17 6548 6550
subst 6541 6483 6532 6545 6551
* 112 243
+ 6539 445
= 6553 6554
* 127 8
* 127 1
+ 1520 6557
= 6556 6558
all 6559
spec 74 17 2621
spec 6560 51 6561
spec 6555 5 6562
subst 6531 6538 6532 6552 6563
subst 6531 6532 6525 6536 6564
= 6294 445
= 168 1
= 2672 1
+ 5 0
s 6569
+ 17 0
s 6571
= 6572 193
add0 5
law 6574
refl 6570
law 6576
subst 6573 6569 5 6575 6577
addS 5 0
law 6579
subst 6568 6570 6 6578 6580
subst 2673 2667 6 6581 2678
subst 6567 2667 2670 2676 6582
refl 1595
law 6584
subst 6566 6 2670 6583 6585
subst 6527 6528 6525 6565 6586
subst 6526 1595 6525 6587 6585
subst 6521 6532 6525 6536 6545
subst 6521 6525 1595 6588 6589
mp 6520 6524 6590
mp 6452 6519 6591
mp 6386 6446 6592
intro 6593
mp 1455 2621 2621
intro 6595
intro 6596
mp 1457 2621 6597
intro 6598
dne 6599
mp 1455 6594 6600
intro 6601
mp 594 2621 2621
intro 6603
intro 6604
mp 1457 2621 6605
intro 6606
dne 6607
mp 594 6602 6608
intro 6609
mp 1458 6610 2621
mp 6303 2621 6611
intro 6612
gen 6613
mp 1460 6379 6614
intro 6615
dne 6616
intro 6617
intro 6618
gen 6619
gen 6620
gen 6621
mp 1604 6372 6622
intro 6623
+ 316 17
+ 6625 1
= 6626 135
imp 6627 89
all 6628
imp 6629 89
= 1584 6625
imp 6631 89
all 6632
imp 6633 89
+ 399 112
s 6635
+ 6636 1
+ 729 112
= 6637 6638
imp 6639 89
all 6640
imp 6641 89
+ 6638 1
= 6643 5
imp 6644 89
all 6645
imp 6646 89
= 6637 5
imp 6648 89
all 6649
imp 6650 89
imp 6647 6651
imp 6642 6652
+ 1170 1
= 6654 17
imp 6655 89
all 6656
imp 6657 89
= 6654 5
imp 6659 89
all 6660
imp 6661 89
imp 108 6662
imp 6658 6663
all 6664
+ 314 5
s 135
spec 125 6667 2621
spec 6665 6666 6668
spec 6653 25 6669
= 6667 6666
= 1583 1
imp 6672 6651
spec 110 6667 2621
spec 6673 6666 6674
= 1 6625
s 128
= 728 6677
spec 11 112 2621
spec 6678 5 6679
refl 6666
law 6681
subst 6676 6666 6667 6680 6682
mp 6671 6675 6683
mp 6634 6670 6684
= 1340 127
imp 6686 89
all 6687
imp 6688 89
= 6643 6495
imp 6690 89
all 6691
imp 6692 89
imp 121 6693
imp 6689 6694
= 2031 399
imp 6696 89
all 6697
imp 6698 89
+ 933 17
+ 6700 1
= 6701 646
imp 6702 89
all 6703
imp 6704 89
imp 108 6705
imp 6699 6706
all 6707
= 1742 112
imp 6709 89
all 6710
imp 6711 89
+ 1741 17
+ 6713 1
= 6714 135
imp 6715 89
all 6716
imp 6717 89
imp 108 6718
imp 6712 6719
all 6720
all 6721
spec 144 314 2621
spec 6722 17 6723
spec 6708 5 6724
spec 6695 1 6725
mp 1582 6726 2621
mp 108 6727 2621
mp 6630 6685 6728
intro 6729
intro 6730
gen 6731
gen 6732
gen 6733
gen 6734
mp 1594 6624 6735
intro 6736
imp 1481 89
all 6738
= 1 127
imp 253 6740
= 1489 399
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
imp 233 6746
imp 6747 89
imp 247 6748
imp 6749 89
imp 6741 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
spec 1504 17 2621
spec 6755 5 6756
spec 1546 1 2621
= 6173 399
imp 6759 89
imp 1519 6760
imp 6761 89
imp 6762 89
all 6763
imp 6764 89
imp 539 6765
imp 6766 89
imp 1291 6767
imp 6768 89
imp 1290 6740
+ 6557 5
= 6771 399
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
imp 1543 6776
imp 6777 89
imp 539 6778
imp 6779 89
imp 6770 6780
imp 6781 89
imp 6782 1545
imp 6769 6783
= 2183 270
imp 6785 89
imp 1776 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 1269 6791
imp 6792 89
imp 2012 6793
imp 6794 89
= 1 399
imp 1771 6796
+ 4121 5
= 6798 270
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
imp 1519 6803
imp 6804 89
imp 1269 6805
imp 6806 89
imp 6797 6807
imp 6808 89
imp 6809 1522
imp 6795 6810
all 6811
= 1544 689
imp 6813 89
imp 1543 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
imp 664 6819
imp 6820 89
imp 1539 6821
imp 6822 89
= 1 270
imp 1288 6824
= 1470 689
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
imp 594 6830
imp 6831 89
imp 664 6832
imp 6833 89
imp 6825 6834
imp 6835 89
imp 6836 6239
imp 6823 6837
all 6838
all 6839
spec 1567 112 2621
spec 6840 17 6841
spec 6812 5 6842
spec 6784 1 6843
mp 1555 6844 2621
mp 1481 6845 2621
mp 1455 6758 6846
intro 6847
mp 6164 2621 6848
intro 6849
gen 6850
mp 6739 6757 6851
intro 6852
dne 6853
intro 6854
gen 6855
gen 6856
gen 6857
mp 1578 6737 6858
intro 6859
imp 6782 1548
imp 6769 6861
imp 539 6862
imp 6809 1525
imp 6795 6864
imp 1269 6865
all 6866
imp 6836 6242
imp 6823 6868
imp 664 6869
all 6870
all 6871
spec 1561 112 2621
spec 6872 17 6873
spec 6867 5 6874
spec 6863 1 6875
mp 664 6876 5464
mp 1555 6877 2621
mp 1481 6878 2621
mp 1457 6879 6597
intro 6880
dne 6881
mp 1455 2621 6882
intro 6883
mp 1469 2621 2621
intro 6885
intro 6886
mp 1480 2621 6887
intro 6888
dne 6889
mp 1288 6890 2621
spec 3 1 2621
= 528 1
* 0 5
spec 49 5 2621
* 1 17
= 528 6896
refl 69
law 6898
subst 6897 17 0 2621 6899
subst 6893 6894 0 6895 6900
subst 6433 69 0 6901 6435
subst 6414 2 1 6892 6902
subst 6414 1 112 6891 6903
mp 1455 2621 6904
intro 6905
mp 3885 6884 6906
intro 6907
dne 6908
intro 6909
intro 6910
gen 6911
gen 6912
gen 6913
gen 6914
mp 1568 6860 6915
intro 6916
mp 664 5452 2621
= 616 127
imp 6919 89
imp 6494 6920
imp 6921 89
+ 6557 17
= 6923 399
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
imp 6494 6928
imp 6929 89
imp 1509 6925
imp 6931 89
= 1778 270
imp 6933 89
imp 1776 6934
imp 6935 89
= 5 17
imp 6937 89
imp 2669 6938
+ 6204 1
= 6940 270
imp 6941 89
imp 1776 6942
imp 6943 89
= 127 5
imp 6945 1528
imp 6946 89
imp 6944 6947
imp 5511 6948
spec 5540 1 5596
spec 6949 17 6950
mp 5502 6951 2621
mp 6932 6952 2621
mp 6937 2621 2621
intro 6954
intro 6955
mp 6939 6953 6956
intro 6957
dne 6958
subst 6936 5 17 6959 2621
intro 6960
mp 1509 2621 2621
mp 6924 6962 2621
intro 6963
mp 6932 6961 6964
mp 1515 2621 6965
intro 6966
gen 6967
mp 6926 2621 6968
intro 6969
dne 6970
intro 6971
mp 6927 2621 2621
intro 6973
intro 6974
mp 6929 2621 6975
intro 6976
dne 6977
mp 6927 6972 6978
intro 6979
mp 6494 2621 2621
intro 6981
intro 6982
mp 6929 2621 6983
intro 6984
dne 6985
mp 6494 6980 6986
intro 6987
= 5 127
imp 1290 6989
imp 539 6930
imp 6991 89
imp 6990 6992
mp 6991 2621 2621
intro 6994
intro 6995
mp 6993 2621 6996
intro 6997
dne 6998
mp 539 6999 2621
mp 6930 6988 7000
intro 7001
mp 1545 7002 5637
intro 7003
mp 1543 7004 5645
intro 7005
mp 1548 7006 2621
mp 6922 2621 7007
intro 7008
gen 7009
mp 1550 6918 7010
intro 7011
dne 7012
intro 7013
intro 7014
intro 7015
gen 7016
gen 7017
gen 7018
gen 7019
mp 1562 6917 7020
intro 7021
= 399 193
imp 7023 89
all 7024
spec 517 127 2621
= 243 314
imp 7027 89
all 7028
imp 7029 89
= 243 316
imp 7031 89
all 7032
imp 7033 89
imp 1369 379
imp 7034 7035
spec 4567 168 4568
spec 7036 127 7037
imp 97 435
spec 175 0 2621
spec 7039 17 7040
mp 5458 7041 5080
mp 7030 7038 7042
intro 6962
intro 7044
mp 1514 2621 7045
intro 7046
dne 7047
mp 1509 7043 7048
mp 1269 7026 7049
= 127 17
imp 1526 89
imp 7051 7052
imp 7053 89
= 728 6
imp 7055 89
all 7056
imp 7057 89
* 193 127
+ 7059 112
= 7060 270
imp 7061 89
imp 7058 7062
imp 7063 89
* 193 17
+ 7065 5
= 7066 270
imp 7067 89
imp 173 7068
imp 7069 89
= 1283 112
imp 7071 89
all 7072
imp 7073 89
= 399 1
imp 2030 7075
imp 5790 7076
spec 214 127 2621
spec 7077 17 7078
= 315 168
imp 7080 89
all 7081
imp 7082 89
* 6 112
+ 7084 17
= 7085 689
+ 58 127
= 7087 689
imp 7088 543
imp 7086 7089
imp 7083 7090
= 728 314
imp 7092 89
all 7093
imp 7094 89
* 168 5
+ 7096 112
= 7097 290
* 168 1
+ 7099 399
= 7100 290
imp 7101 204
imp 7098 7102
imp 7095 7103
all 7104
= 1340 316
imp 7106 89
all 7107
imp 7108 89
+ 4974 127
= 7110 868
= 752 868
imp 7112 204
imp 7111 7113
imp 7109 7114
all 7115
all 7116
= 734 1292
= 737 1292
imp 7119 204
imp 7118 7120
imp 733 7121
all 7122
all 7123
all 7124
= 734 1959
= 737 1959
imp 7127 204
imp 7126 7128
imp 733 7129
all 7130
all 7131
all 7132
all 7133
spec 746 270 2621
spec 7134 1 7135
spec 7125 5 7136
spec 7117 112 7137
spec 7105 17 7138
spec 7091 127 7139
mp 173 7140 2621
mp 7067 7141 2621
mp 7061 7142 2621
mp 7074 7079 7143
= 1340 168
imp 7145 89
all 7146
imp 7147 89
* 6 399
+ 7149 127
= 7150 689
+ 58 17
= 7152 689
imp 7153 2030
imp 7151 7154
imp 7148 7155
= 2031 314
imp 7157 89
all 7158
imp 7159 89
+ 7096 399
= 7161 290
+ 7099 112
= 7163 290
imp 7164 204
imp 7162 7165
imp 7160 7166
all 7167
= 1742 316
imp 7169 89
all 7170
imp 7171 89
+ 4974 270
= 7173 868
imp 7174 7113
imp 7172 7175
all 7176
all 7177
spec 7125 112 7136
spec 7178 5 7179
spec 7168 127 7180
spec 7156 17 7181
mp 7058 7182 2621
mp 7061 7183 2621
mp 7067 7184 2621
mp 4875 7144 7185
mp 7051 2621 7186
+ 7059 5
= 7060 7188
+ 1 127
= 7190 42
imp 7191 7051
+ 1 399
= 7193 13
imp 7194 5534
all 7195
spec 46 112 2621
spec 7196 5 7197
spec 7192 7059 7198
= 7150 1
= 689 1
= 7085 7152
refl 127
law 7203
subst 6796 127 17 7186 7204
refl 7066
law 7206
subst 7202 17 127 7205 7207
= 1 7085
subst 7209 7066 270 2621 7207
subst 7201 7066 7188 7208 7210
subst 7200 270 7188 7211 2621
mp 7189 7199 7212
mp 1526 7187 7213
intro 7214
intro 7215
mp 7067 2621 2621
intro 7217
intro 7218
mp 7069 2621 7219
intro 7220
dne 7221
mp 7067 7216 7222
intro 7223
mp 173 2621 2621
intro 7225
intro 7226
mp 7069 2621 7227
intro 7228
dne 7229
mp 173 7224 7230
intro 7231
+ 1086 17
= 7233 689
imp 7234 89
imp 6341 7235
imp 7236 89
subst 7237 399 193 2621 2621
mp 7070 7232 7238
intro 7239
mp 7061 2621 2621
intro 7241
intro 7242
mp 7063 2621 7243
intro 7244
dne 7245
mp 7061 7240 7246
intro 7247
mp 7058 2621 2621
intro 7249
intro 7250
mp 7063 2621 7251
intro 7252
dne 7253
mp 7058 7248 7254
intro 7255
* 1 399
+ 7257 127
= 7258 689
imp 7259 89
imp 6277 7260
imp 7261 89
subst 7262 399 193 2621 2621
mp 7064 7256 7263
mp 7054 2621 7264
intro 7265
gen 7266
mp 7025 7050 7267
intro 7268
dne 7269
intro 7270
intro 7271
gen 7272
gen 7273
gen 7274
gen 7275
gen 7276
gen 7277
mp 1538 7022 7278
intro 7279
= 1454 127
imp 7281 89
imp 594 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
imp 379 7290
spec 1466 5 2621
spec 7291 1 7292
spec 4758 1 4759
mp 97 7294 4861
subst 191 0 1 2621 4837
mp 191 2621 7296
intro 7297
mp 4756 7295 7298
mp 379 7293 7299
imp 6739 89
imp 6782 89
all 7302
imp 7303 89
spec 7302 1 2621
imp 1548 6782
imp 1525 6809
all 7307
imp 6242 6836
all 7309
all 7310
spec 1485 112 2621
spec 7311 17 7312
spec 7308 5 7313
spec 7306 1 7314
mp 1458 7315 2621
mp 1481 7305 7316
intro 7317
mp 7304 2621 7318
intro 7319
gen 7320
mp 1460 2621 7321
intro 7322
dne 7323
mp 7301 2621 7324
intro 7325
gen 7326
mp 1463 7300 7327
intro 7328
dne 7329
mp 1503 2621 7330
intro 7331
= 5 5
imp 191 7333
+ 59 17
= 7335 17
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
imp 186 7340
imp 7341 89
imp 379 7342
imp 7343 89
imp 7334 7344
imp 7345 89
spec 1501 5 2621
intro 3210
mp 7334 2621 7348
imp 379 4756
spec 189 0 2621
spec 7350 1 7351
mp 379 7352 2621
mp 4755 7353 5079
intro 7354
dne 7355
intro 7356
mp 7343 7349 7357
intro 7358
mp 7346 7347 7359
intro 7360
mp 1503 2621 7361
intro 7362
mp 192 7332 7363
intro 7364
dne 7365
gen 7366
gen 7367
mp 1505 7280 7368
intro 7369
spec 7350 17 7351
= 243 168
imp 7372 89
all 7373
imp 7374 89
imp 186 379
imp 7375 7376
spec 4567 193 4568
spec 7377 17 7378
spec 7039 1 7040
mp 97 7380 4861
mp 435 7379 7381
mp 594 7382 6608
mp 664 7371 7383
mp 5453 7384 4860
intro 7385
dne 7386
intro 7387
mp 1469 2621 7388
mp 594 2621 6608
spec 1472 5 2621
mp 1455 7391 6600
intro 7392
mp 1474 7390 7393
intro 7394
intro 7395
mp 1478 7389 7396
intro 7397
intro 7398
gen 7399
gen 7400
gen 7401
gen 7402
mp 1486 7370 7403
intro 7404
spec 517 1 2621
mp 379 7406 2621
imp 1692 89
all 7408
imp 7409 89
= 1454 399
imp 7411 89
imp 594 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
subst 1487 5 193 2621 3210
= 7 168
imp 7422 89
all 7423
imp 7424 89
+ 7099 5
= 7426 127
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
imp 7425 7431
imp 7432 89
imp 7433 89
all 7434
spec 495 1 2621
spec 494 17 7436
= 7 316
imp 7438 89
all 7439
imp 7440 89
+ 4974 1
= 7442 399
imp 7443 89
imp 7441 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
= 7 729
imp 7453 89
all 7454
imp 7455 89
+ 317 1
= 7457 270
imp 7458 89
imp 7456 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
spec 7465 1 2621
imp 751 7428
imp 7469 89
spec 7447 5 2621
mp 751 2621 2621
mp 7427 7472 2621
intro 7473
mp 7470 7471 7474
intro 7475
mp 7449 7468 7476
intro 7477
mp 7467 2621 7478
intro 7479
gen 7480
mp 7429 2621 7481
intro 7482
dne 7483
intro 7484
mp 7430 2621 2621
intro 7486
intro 7487
mp 7432 2621 7488
intro 7489
dne 7490
mp 7430 7485 7491
intro 7492
mp 7425 2621 2621
intro 7494
intro 7495
mp 7432 2621 7496
intro 7497
dne 7498
mp 7425 7493 7499
intro 7500
mp 7433 7501 2621
mp 7452 2621 7502
intro 7503
gen 7504
mp 7435 7437 7505
intro 7506
dne 7507
subst 7420 193 5 7421 7508
mp 7410 2621 7509
intro 7510
gen 7511
mp 196 7407 7512
intro 7513
dne 7514
intro 7515
gen 7516
gen 7517
mp 1467 7405 7518
intro 7519
imp 1365 89
imp 1369 89
imp 7522 543
spec 1443 17 2621
spec 7523 5 7524
= 1340 17
imp 7526 89
all 7527
imp 7528 89
imp 108 6277
imp 7529 7530
spec 6290 1 6291
spec 7531 112 7532
imp 2099 6277
imp 1582 7534
imp 2260 7535
imp 1269 7536
imp 1958 7537
imp 2275 6287
imp 7529 7539
imp 5734 7540
imp 1932 7541
imp 2306 7542
all 7543
= 1742 5
imp 7545 89
all 7546
imp 7547 89
imp 2390 7548
imp 1365 7549
imp 5753 7550
imp 1858 7551
imp 1799 7552
all 7553
all 7554
imp 2459 1369
imp 1365 7556
imp 5773 7557
imp 539 7558
imp 2491 7559
all 7560
all 7561
all 7562
spec 1378 127 2621
spec 7563 112 7564
spec 7555 17 7565
spec 7544 5 7566
spec 7538 1 7567
mp 1282 7568 2621
spec 4567 1 4568
spec 4566 112 7570
imp 2099 379
imp 2275 379
all 7573
spec 1264 127 2621
spec 4564 127 4569
mp 4558 7576 4571
mp 1282 7577 2621
mp 1269 7575 7578
spec 7574 5 7579
spec 7572 1 7580
mp 1157 7581 2621
mp 379 7571 7582
mp 543 7583 2621
mp 539 7569 7584
mp 1361 7585 2621
mp 1365 7586 2621
mp 1157 7587 2621
mp 1369 7533 7588
mp 543 7589 2621
mp 6264 6265 7590
intro 7591
mp 7521 7525 7592
intro 7593
intro 7594
intro 7595
intro 7596
gen 7597
gen 7598
gen 7599
gen 7600
gen 7601
mp 1453 7520 7602
intro 7603
mp 186 2621 6354
intro 7605
dne 7606
intro 7607
gen 7608
gen 7609
mp 1444 7604 7610
intro 7611
+ 5 112
+ 7613 1
+ 17 112
= 7614 7615
imp 7616 89
all 7617
imp 7618 89
= 19 135
imp 7620 89
all 7621
imp 7622 89
imp 7623 219
spec 166 1 2621
spec 165 5 7625
spec 7624 17 7626
= 159 7615
imp 7628 89
all 7629
imp 7630 89
= 7614 135
imp 7632 89
all 7633
imp 7634 89
+ 17 127
+ 7636 1
= 7637 133
imp 7638 89
all 7639
imp 7640 89
= 134 5
imp 7642 89
all 7643
imp 7644 89
= 7637 5
imp 7646 89
all 7647
imp 7648 89
imp 7645 7649
imp 7641 7650
+ 5 17
+ 112 399
+ 7653 1
= 7654 17
imp 7655 89
all 7656
imp 7657 89
= 7654 5
imp 7659 89
all 7660
imp 7661 89
imp 108 7662
imp 7658 7663
all 7664
spec 125 42 2621
spec 7665 25 7666
spec 7651 7652 7667
= 42 25
= 7613 1
imp 7670 7649
spec 110 42 2621
spec 7671 25 7672
= 1 135
spec 6534 1 6535
refl 25
law 7676
subst 7674 25 42 7675 7677
mp 7669 7673 7678
mp 7635 7668 7679
= 128 7615
imp 7681 89
all 7682
imp 7683 89
= 134 399
imp 7685 89
all 7686
imp 7687 89
imp 1904 89
all 7689
imp 7690 89
imp 7691 7645
imp 7688 7692
+ 6635 1
= 7694 17
imp 7695 89
all 7696
imp 7697 89
= 7694 5
imp 7699 89
all 7700
imp 7701 89
imp 108 7702
imp 7698 7703
all 7704
spec 125 25 2621
spec 7705 112 7706
spec 7693 7652 7707
mp 1434 7708 2621
= 112 7652
imp 3450 7691
spec 110 112 2621
spec 7711 7652 7712
spec 6534 5 6535
= 1 6502
mp 1426 2621 2621
intro 7716
intro 7717
mp 1429 2621 7718
intro 7719
dne 7720
= 113 135
imp 7722 89
all 7723
imp 7724 89
= 128 133
imp 7726 89
all 7727
imp 7728 89
imp 7645 800
imp 7729 7730
= 1283 17
imp 7732 89
all 7733
imp 7734 89
imp 108 7691
imp 7735 7736
all 7737
spec 125 17 2621
spec 7738 25 7739
spec 7731 112 7740
= 25 25
spec 7723 1 2621
mp 7742 7743 7677
intro 7744
mp 7725 7741 7745
mp 1434 7746 2621
mp 1424 7721 7747
refl 18
law 7749
subst 7715 18 112 7748 7750
subst 3450 18 7652 7714 7751
mp 7710 7713 7752
mp 7684 7709 7753
mp 7631 7680 7754
mp 7619 7627 7755
intro 7756
intro 7757
gen 7758
gen 7759
gen 7760
gen 7761
mp 1440 7612 7762
intro 7763
imp 1634 89
spec 234 0 6352
= 169 17
imp 7767 89
all 7768
imp 7769 89
spec 181 5 2621
= 315 127
imp 7772 89
all 7773
imp 7774 89
imp 800 6341
imp 7775 7776
= 728 17
imp 7778 89
all 7779
imp 7780 89
imp 108 1369
imp 7781 7782
all 7783
spec 125 6 2621
spec 7784 17 7785
spec 7777 5 7786
imp 1383 918
all 7788
all 7789
= 1340 1388
imp 7791 89
all 7792
imp 7793 89
+ 1393 399
= 17 7795
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
imp 7794 7800
imp 7801 89
imp 7802 89
imp 7790 7803
imp 7804 89
imp 7805 89
imp 269 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
= 7 51
imp 7815 89
all 7816
imp 7817 89
= 238 127
imp 7819 89
all 7820
imp 7821 89
imp 2789 253
= 728 400
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
imp 543 7828
imp 7829 89
imp 7830 89
imp 1252 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
imp 664 7836
imp 7822 7837
imp 7838 89
imp 1539 7839
imp 7840 89
imp 7841 89
imp 7823 7842
imp 7843 89
imp 1383 310
all 7845
all 7846
imp 7847 1402
imp 7848 89
imp 7849 89
imp 269 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 7858 6341
imp 1383 7859
imp 7844 7860
imp 664 7861
imp 7822 7862
imp 2127 6277
imp 1365 7864
imp 2693 7865
imp 1269 7866
imp 1958 7867
all 7868
all 7869
imp 2735 2398
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
imp 539 7875
imp 2306 7876
imp 7877 89
imp 1291 7878
imp 7879 89
imp 7880 89
imp 2721 7881
imp 7882 89
imp 2275 1369
imp 1365 7884
imp 7883 7885
imp 539 7886
imp 2306 7887
all 7888
all 7889
all 7890
spec 1378 17 2621
spec 7891 5 7892
spec 7870 1 7893
spec 1375 51 7894
spec 7863 17 7895
mp 242 7896 2621
imp 800 379
imp 539 7898
spec 4567 17 4568
spec 7899 5 7900
spec 4564 17 4569
mp 4558 7902 4571
mp 242 7903 2621
mp 664 7901 7904
mp 117 7905 2621
mp 247 7897 7906
mp 369 7907 2621
spec 175 1 2621
spec 174 0 7909
mp 1634 7910 2621
mp 7818 7908 7911
spec 1413 17 2621
mp 7814 7912 7913
mp 885 7787 7914
mp 117 7915 2621
mp 7770 7771 7916
intro 7917
mp 7765 7766 7918
intro 7919
intro 7920
intro 7921
gen 7922
gen 7923
gen 7924
mp 1420 7764 7925
intro 7926
imp 1383 996
all 7928
all 7929
imp 7930 1402
imp 7931 89
imp 7932 89
imp 269 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
spec 56 1 2621
* 112 127
s 7943
+ 7944 1
= 7945 1388
imp 7946 89
all 7947
imp 7948 89
+ 1393 7943
= 17 7950
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
imp 7949 7955
imp 7956 89
imp 7957 89
imp 7930 7958
imp 7959 89
imp 7960 89
imp 269 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
all 7967
imp 7968 89
imp 1023 7969
spec 974 1 2621
spec 973 0 7971
spec 7970 51 7972
spec 430 1 2621
mp 430 7973 7974
subst 7941 55 1 7942 7975
gen 7976
mp 1414 7927 7977
intro 7978
+ 981 1
= 7980 17
imp 7981 89
all 7982
imp 7983 89
* 17 689
= 2031 7985
imp 7986 89
all 7987
imp 7988 89
+ 7985 1
= 7990 5
imp 7991 89
all 7992
imp 7993 89
imp 7994 6287
imp 7989 7995
= 1742 17
imp 7997 89
all 7998
imp 7999 89
imp 108 7548
imp 8000 8001
all 8002
spec 125 316 2621
spec 8003 7257 8004
spec 7996 5 8005
mp 1344 8006 2621
= 169 1743
imp 8008 89
all 8009
imp 8010 89
imp 8011 1308
all 8012
all 8013
* 112 290
s 8015
+ 8016 1
s 933
* 8018 5
s 8019
= 8017 8020
imp 8021 89
all 8022
imp 8023 89
* 1 8020
+ 8025 8015
= 17 8026
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
imp 8024 8031
imp 8032 89
imp 8033 89
imp 8014 8034
imp 8035 89
imp 8036 89
imp 269 8037
imp 8038 89
imp 8039 89
all 8040
imp 8041 89
imp 8042 89
all 8043
imp 8044 89
= 169 2909
imp 8046 89
all 8047
imp 8048 89
imp 8049 1975
all 8050
all 8051
* 127 868
s 8053
+ 8054 1
s 1741
* 8056 5
s 8057
= 8055 8058
imp 8059 89
all 8060
imp 8061 89
* 1 8058
+ 8063 8053
= 17 8064
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
imp 8062 8069
imp 8070 89
imp 8071 89
imp 8052 8072
imp 8073 89
imp 8074 89
imp 269 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
imp 1989 7994
imp 8083 8084
imp 6689 8085
imp 1858 8086
= 169 3042
imp 8088 89
all 8089
imp 8090 89
imp 8091 1737
all 8092
all 8093
s 1743
* 8095 5
s 8096
= 728 8097
imp 8098 89
all 8099
imp 8100 89
* 1 8097
+ 8102 127
= 17 8103
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
imp 8101 8108
imp 8109 89
imp 8110 89
imp 8094 8111
imp 8112 89
imp 8113 89
imp 269 8114
imp 8115 89
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
all 8120
imp 8121 89
imp 2771 108
imp 8122 8123
imp 6699 8124
imp 2427 8125
all 8126
= 169 3460
imp 8128 89
all 8129
imp 8130 89
imp 8131 1816
all 8132
all 8133
s 2909
* 8135 5
s 8136
= 728 8137
imp 8138 89
all 8139
imp 8140 89
* 1 8137
+ 8142 127
= 17 8143
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
imp 8141 8148
imp 8149 89
imp 8150 89
imp 8134 8151
imp 8152 89
imp 8153 89
imp 269 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
imp 8162 6073
imp 6712 8163
imp 2502 8164
all 8165
all 8166
spec 6096 314 6097
spec 8167 17 8168
spec 8127 7257 8169
spec 8087 5 8170
mp 1932 8171 6104
mp 1582 8172 2621
* 112 868
s 8174
+ 8175 1
= 8176 8058
imp 8177 89
all 8178
imp 8179 89
+ 8063 8174
= 17 8181
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
imp 8180 8186
imp 8187 89
imp 8188 89
imp 8052 8189
imp 8190 89
imp 8191 89
imp 269 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 2247 8200
imp 937 1737
all 8202
all 8203
* 112 1292
s 8205
+ 8206 1
= 8207 946
imp 8208 89
all 8209
imp 8210 89
+ 951 8205
= 17 8212
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
imp 8211 8217
imp 8218 89
imp 8219 89
imp 8204 8220
imp 8221 89
imp 8222 89
imp 269 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
imp 2390 8231
all 8232
spec 974 399 2621
spec 8233 112 8234
spec 8201 1 8235
mp 1335 8236 2621
mp 8045 8173 8237
mp 5983 8238 2621
mp 7984 8007 8239
intro 8240
mp 1344 8241 6117
intro 8242
mp 1339 8243 6125
intro 8244
mp 1347 8245 6133
intro 8246
mp 1335 8247 6141
intro 8248
mp 1350 8249 2621
mp 7529 2621 8250
intro 8251
gen 8252
mp 1352 5966 8253
intro 8254
dne 8255
intro 8256
intro 8257
intro 8258
intro 8259
intro 8260
gen 8261
gen 8262
gen 8263
gen 8264
gen 8265
mp 1379 7979 8266
intro 8267
= 445 5
imp 8269 89
all 8270
imp 8271 89
imp 192 121
imp 8272 8273
spec 393 5 2621
spec 8274 1 8275
imp 2217 1308
all 8277
all 8278
= 1340 2222
imp 8280 89
all 8281
imp 8282 89
+ 2227 399
= 17 8284
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
imp 8283 8289
imp 8290 89
imp 8291 89
imp 8279 8292
imp 8293 89
imp 8294 89
imp 269 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
all 8301
imp 8302 89
imp 1335 8272
imp 8303 8304
imp 2070 8305
imp 1720 1975
all 8307
all 8308
imp 8309 6061
imp 8310 89
imp 8311 89
imp 269 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 2247 390
imp 8320 8321
imp 2198 8322
all 8323
imp 4319 1737
all 8325
all 8326
= 728 4324
imp 8328 89
all 8329
imp 8330 89
+ 4329 127
= 17 8332
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
imp 8331 8337
imp 8338 89
imp 8339 89
imp 8327 8340
imp 8341 89
imp 8342 89
imp 269 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 8348 89
all 8349
imp 8350 89
imp 2349 390
imp 8351 8352
imp 3902 8353
all 8354
all 8355
imp 1819 1227
imp 8357 89
imp 8358 89
imp 269 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
imp 1872 390
imp 8367 8368
imp 132 8369
all 8370
all 8371
all 8372
spec 1259 127 2621
spec 8373 112 8374
spec 8356 17 8375
spec 8324 5 8376
spec 8306 1 8377
mp 132 8378 2621
mp 1238 8379 2621
mp 1252 8380 2621
mp 390 8276 8381
imp 1335 379
mp 1269 7575 2621
spec 7574 17 8384
spec 8383 1 8385
mp 1252 8386 2621
mp 379 7352 8387
mp 4755 8388 5079
intro 8389
mp 192 8382 8390
intro 8391
intro 8392
intro 8393
intro 8394
gen 8395
gen 8396
gen 8397
gen 8398
gen 8399
mp 1278 8268 8400
intro 8401
imp 1051 379
all 8403
imp 1262 8404
all 8405
imp 1023 379
all 8407
ind 1262
imp 398 918
all 8410
all 8411
imp 8412 1012
imp 8413 89
imp 8414 89
imp 269 8415
imp 8416 89
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
all 8421
imp 8422 89
imp 8423 1024
spec 1026 5 2621
spec 8424 1 8425
mp 1023 8426 2621
subst 5076 1 51 8427 5078
spec 92 51 2621
subst 379 51 1 8428 8429
intro 8430
gen 8431
mp 8408 8409 8432
= 169 1741
imp 8434 89
all 8435
imp 8436 89
imp 8437 310
all 8438
all 8439
s 729
* 8441 5
s 8442
= 315 8443
imp 8444 89
all 8445
imp 8446 89
* 1 8443
+ 8448 112
= 17 8449
imp 8450 89
all 8451
imp 8452 89
imp 8453 89
imp 8447 8454
imp 8455 89
imp 8456 89
imp 8440 8457
imp 8458 89
imp 8459 89
imp 269 8460
imp 8461 89
imp 8462 89
all 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
imp 1211 1324
imp 8469 89
imp 8470 89
imp 269 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
all 8477
imp 8478 89
* 1 127
= 5 8480
imp 8481 89
imp 8479 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
imp 8468 8487
imp 937 1143
all 8489
all 8490
imp 8491 1040
imp 8492 89
imp 8493 89
imp 269 8494
imp 8495 89
imp 8496 89
all 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
= 5 7257
imp 8503 89
imp 2099 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
imp 8502 8509
all 8510
spec 1096 17 2621
spec 8511 5 8512
spec 8488 1 8513
mp 1051 8514 2621
mp 1087 2621 2621
intro 8516
intro 8517
mp 1089 2621 8518
intro 8519
dne 8520
subst 1487 5 1086 8521 3210
spec 443 1 2621
spec 442 112 8523
imp 8479 379
spec 8525 1 2621
mp 1085 2621 2621
intro 8527
intro 8528
mp 1089 2621 8529
intro 8530
dne 8531
mp 1085 8526 8532
mp 379 8524 8533
mp 539 8534 2621
subst 379 1086 5 8522 8535
mp 247 2621 8536
intro 8537
gen 8538
mp 1092 8515 8539
intro 8540
dne 8541
intro 8542
gen 8543
intro 8544
gen 8545
mp 8406 8433 8546
intro 8547
gen 8548
mp 1265 8402 8549
intro 8550
imp 2275 89
all 8552
imp 2390 89
all 8554
imp 8555 89
spec 979 399 2621
spec 8556 1 8557
= 6557 112
imp 8559 89
all 8560
imp 8561 89
= 4121 5
imp 8563 89
all 8564
imp 8565 89
imp 2220 8292
imp 8567 89
imp 8568 89
imp 269 8569
imp 8570 89
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
s 2200
+ 8578 1
= 8579 2222
imp 8580 89
all 8581
imp 8582 89
+ 2227 2200
= 17 8584
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
imp 8583 8589
imp 8590 89
imp 8591 89
imp 2220 8592
imp 8593 89
imp 8594 89
imp 269 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
s 2317
+ 8604 1
= 8605 1745
imp 8606 89
all 8607
imp 8608 89
+ 1750 2317
= 17 8610
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
imp 8609 8615
imp 8616 89
imp 8617 89
imp 1740 8618
imp 8619 89
imp 8620 89
imp 269 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
all 8627
imp 8628 89
= 1520 1
imp 5721 8630
imp 8629 8631
imp 4322 8340
imp 8633 89
imp 8634 89
imp 269 8635
imp 8636 89
imp 8637 89
all 8638
imp 8639 89
imp 8640 89
all 8641
imp 8642 89
imp 4322 4672
imp 8644 89
imp 8645 89
imp 269 8646
imp 8647 89
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
imp 8654 104
imp 8643 8655
all 8656
imp 2544 1110
imp 8658 89
imp 8659 89
imp 269 8660
imp 8661 89
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 2555 104
imp 8668 8669
all 8670
all 8671
spec 1126 270 2621
spec 8672 127 8673
spec 8657 445 8674
spec 8632 17 8675
imp 682 1737
all 8677
all 8678
= 8605 4975
imp 8680 89
all 8681
imp 8682 89
+ 4980 2317
= 17 8684
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
imp 8683 8689
imp 8690 89
imp 8691 89
imp 8679 8692
imp 8693 89
imp 8694 89
imp 269 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
+ 1959 689
= 169 8704
imp 8705 89
all 8706
imp 8707 89
imp 8708 1737
all 8709
all 8710
* 689 112
s 8712
+ 8713 1
+ 868 399
s 8715
* 8716 5
s 8717
= 8714 8718
imp 8719 89
all 8720
imp 8721 89
* 1 8718
+ 8723 8712
= 17 8724
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
imp 8722 8729
imp 8730 89
imp 8731 89
imp 8711 8732
imp 8733 89
imp 8734 89
imp 269 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
imp 2349 8743
+ 1721 270
= 169 8745
imp 8746 89
all 8747
imp 8748 89
imp 8749 1816
all 8750
all 8751
+ 1292 127
s 8753
* 8754 5
s 8755
= 4002 8756
imp 8757 89
all 8758
imp 8759 89
* 1 8756
+ 8761 2432
= 17 8762
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
imp 8760 8767
imp 8768 89
imp 8769 89
imp 8752 8770
imp 8771 89
imp 8772 89
imp 269 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
all 8779
imp 8780 89
imp 2459 8781
all 8782
= 2031 1745
imp 8784 89
all 8785
imp 8786 89
+ 1750 270
= 17 8788
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
imp 8787 8793
imp 8794 89
imp 8795 89
imp 8309 8796
imp 8797 89
imp 8798 89
imp 269 8799
imp 8800 89
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
all 8805
imp 8806 89
imp 8327 4672
imp 8808 89
imp 8809 89
imp 269 8810
imp 8811 89
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
imp 4278 2541
all 8819
all 8820
= 1168 4288
imp 8822 89
all 8823
imp 8824 89
+ 4293 1166
= 17 8826
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
imp 8825 8831
imp 8832 89
imp 8833 89
imp 8821 8834
imp 8835 89
imp 8836 89
imp 269 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
all 8843
imp 8844 89
imp 2591 8845
all 8846
all 8847
imp 8818 8848
imp 1162 2986
all 8850
all 8851
imp 8852 1186
imp 8853 89
imp 8854 89
imp 269 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
all 8861
imp 8862 89
imp 4161 8863
all 8864
all 8865
imp 2459 8866
all 8867
spec 1203 270 2621
spec 8868 399 8869
spec 8849 112 8870
mp 8807 8871 2621
spec 8783 5 8872
spec 8744 1 8873
mp 2275 8874 2621
subst 8703 646 127 2621 8875
mp 8603 8676 8876
mp 8577 8877 2621
= 445 445
= 6557 1520
imp 8880 89
spec 8881 1 2621
refl 445
law 8883
mp 8879 8882 8884
intro 8885
subst 8566 445 17 8878 8886
mp 8562 2621 8887
intro 8888
gen 8889
mp 8553 8558 8890
intro 8891
dne 8892
mp 449 2621 8893
intro 8894
gen 8895
mp 131 2621 8896
intro 8897
dne 8898
intro 8899
intro 8900
intro 8901
gen 8902
gen 8903
gen 8904
gen 8905
gen 8906
mp 1260 8551 8907
intro 8908
+ 290 933
= 169 8910
imp 8911 89
all 8912
imp 8913 89
imp 8914 1143
all 8915
all 8916
+ 270 316
s 8918
* 8919 5
s 8920
= 1168 8921
imp 8922 89
all 8923
imp 8924 89
* 1 8921
+ 8926 1166
= 17 8927
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
imp 8925 8932
imp 8933 89
imp 8934 89
imp 8917 8935
imp 8936 89
imp 8937 89
imp 269 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
all 8944
imp 8945 89
imp 8502 8946
all 8947
imp 1199 8948
all 8949
imp 398 310
all 8951
all 8952
imp 8953 1012
imp 8954 89
imp 8955 89
imp 269 8956
imp 8957 89
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
all 8962
imp 8963 89
+ 689 0
= 169 8965
imp 8966 89
all 8967
imp 8968 89
imp 8969 310
all 8970
all 8971
s 1510
+ 8973 1
+ 399 0
s 8975
* 8976 5
s 8977
= 8974 8978
imp 8979 89
all 8980
imp 8981 89
* 1 8978
+ 8983 1510
= 17 8984
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
imp 8982 8989
imp 8990 89
imp 8991 89
imp 8972 8992
imp 8993 89
imp 8994 89
imp 269 8995
imp 8996 89
imp 8997 89
all 8998
imp 8999 89
imp 9000 89
all 9001
imp 9002 89
imp 8964 9003
all 9004
ind 1199
+ 290 0
= 169 9007
imp 9008 89
all 9009
imp 9010 89
imp 9011 1143
all 9012
all 9013
+ 270 0
s 9015
* 9016 5
s 9017
= 315 9018
imp 9019 89
all 9020
imp 9021 89
* 1 9018
+ 9023 112
= 17 9024
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
imp 9022 9029
imp 9030 89
imp 9031 89
imp 9014 9032
imp 9033 89
imp 9034 89
imp 269 9035
imp 9036 89
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
all 9041
imp 9042 89
= 1 69
= 70 17
imp 5816 1024
spec 1026 112 2621
spec 9046 1 9047
mp 8964 9048 2621
subst 5076 1 51 9049 5078
spec 53 5 2621
subst 9045 51 1 9050 9051
refl 59
law 9053
subst 9044 59 5 9052 9054
imp 682 1143
all 9056
all 9057
= 1340 4975
imp 9059 89
all 9060
imp 9061 89
+ 4980 399
= 17 9063
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
imp 9062 9068
imp 9069 89
imp 9070 89
imp 9058 9071
imp 9072 89
imp 9073 89
imp 269 9074
imp 9075 89
imp 9076 89
all 9077
imp 9078 89
imp 9079 89
all 9080
imp 9081 89
+ 112 0
= 1 9083
add0 17
law 9085
refl 6571
law 9087
subst 9084 6571 17 9086 9088
subst 9082 17 6571 9089 2621
subst 9043 5 59 9055 9090
intro 9091
gen 9092
mp 9005 9006 9093
imp 8437 1308
all 9095
all 9096
imp 9097 8457
imp 9098 89
imp 9099 89
imp 269 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
all 9106
imp 9107 89
* 1 270
= 5 9109
imp 9110 89
imp 1989 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
imp 9108 9116
imp 937 1975
all 9118
all 9119
imp 9120 1040
imp 9121 89
imp 9122 89
imp 269 9123
imp 9124 89
imp 9125 89
all 9126
imp 9127 89
imp 9128 89
all 9129
imp 9130 89
* 1 689
= 5 9132
imp 9133 89
imp 2349 9134
imp 9135 89
imp 9136 89
all 9137
imp 9138 89
imp 9131 9139
all 9140
spec 1096 127 2621
spec 9141 5 9142
spec 9117 1 9143
mp 8502 9144 2621
+ 868 1741
= 169 9146
imp 9147 89
all 9148
imp 9149 89
imp 9150 1308
all 9151
all 9152
s 1937
+ 9154 1
+ 689 729
s 9156
* 9157 5
s 9158
= 9155 9159
imp 9160 89
all 9161
imp 9162 89
* 1 9159
+ 9164 1937
= 17 9165
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
imp 9163 9170
imp 9171 89
imp 9172 89
imp 9153 9173
imp 9174 89
imp 9175 89
imp 269 9176
imp 9177 89
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
+ 1292 1743
= 169 9185
imp 9186 89
all 9187
imp 9188 89
imp 9189 1975
all 9190
all 9191
s 8910
* 9193 5
s 9194
= 315 9195
imp 9196 89
all 9197
imp 9198 89
* 1 9195
+ 9200 112
= 17 9201
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
imp 9199 9206
imp 9207 89
imp 9208 89
imp 9192 9209
imp 9210 89
imp 9211 89
imp 269 9212
imp 9213 89
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
* 445 399
* 1520 270
= 9222 1
* 112 7257
* 127 981
= 9225 6557
subst 1487 5 7257 2621 3210
refl 9224
law 9228
subst 9226 7257 5 9227 9229
* 1 941
= 1 9225
= 9225 1
* 1086 399
* 348 1
* 5 6557
= 9235 9236
spec 86 1 2621
spec 85 112 9238
spec 9237 399 9239
= 9222 9109
= 6557 8480
spec 66 112 2621
spec 9242 1 9243
refl 9221
law 9245
subst 9241 445 1086 9244 9246
= 1 9222
* 1520 1
* 127 59
= 9249 9250
* 6204 1
* 399 59
= 9252 9253
all 9254
spec 86 112 2621
spec 9255 1 9256
spec 9251 399 9257
subst 9248 9221 9224 9258 9246
subst 9233 9221 9234 9247 9259
subst 9233 9234 9231 9240 9260
subst 9232 9224 9231 9261 9229
subst 9223 9234 9231 9240 9247
subst 9223 9231 9224 9262 9263
subst 9223 9224 148 9230 9264
imp 682 1975
all 9266
all 9267
* 2317 868
s 9269
+ 9270 1
= 9271 4975
imp 9272 89
all 9273
imp 9274 89
+ 4980 9269
= 17 9276
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
imp 9275 9281
imp 9282 89
imp 9283 89
imp 9268 9284
imp 9285 89
imp 9286 89
imp 269 9287
imp 9288 89
imp 9289 89
all 9290
imp 9291 89
imp 9292 89
all 9293
imp 9294 89
+ 127 168
= 6636 1
+ 51 7636
+ 399 314
= 1 9299
= 9299 1
+ 127 6529
+ 51 112
+ 399 9303
= 9304 1
+ 51 133
+ 51 6635
= 9307 243
= 1283 7193
spec 15 127 2621
spec 9309 17 9310
refl 9306
law 9312
subst 9308 133 7636 9311 9313
+ 399 243
+ 51 1283
= 9315 9316
+ 270 8
+ 5 1899
= 9318 9319
all 9320
spec 34 127 2621
spec 9321 51 9322
spec 9317 17 9323
subst 9305 9306 9298 9314 9324
= 9299 1283
= 314 1
spec 6534 51 6535
+ 112 51
= 1 9329
= 9329 1
s 9083
= 9332 193
refl 6572
law 9334
subst 9333 6571 17 9086 9335
addS 17 0
law 9337
subst 9331 6572 168 9336 9338
refl 2672
law 9340
subst 9330 2672 168 9339 9341
subst 9327 2672 6529 9328 9342
refl 9296
law 9344
subst 9326 168 6529 9343 9345
subst 9301 9302 9298 9325 9346
subst 9300 9296 9298 9347 9345
+ 7636 51
+ 7653 51
= 9350 1
+ 51 127
+ 17 9352
+ 112 243
+ 51 113
= 9354 9355
+ 127 8
+ 5 128
= 9357 9358
all 9359
spec 34 17 2621
spec 9360 51 9361
spec 9356 127 9362
+ 127 51
+ 17 9364
+ 399 51
+ 112 9366
= 9367 113
spec 9309 51 9310
refl 9365
law 9370
subst 9368 9364 9352 9369 9371
+ 112 1283
= 7654 9373
+ 6495 1
= 9375 9357
all 9376
spec 23 17 2621
spec 9377 127 9378
spec 9374 51 9379
subst 9351 9365 9353 9372 9380
subst 9351 9353 9298 9363 9381
s 7636
= 1 9350
+ 7636 0
s 9385
+ 7653 0
s 9387
= 9388 193
add0 7636
law 9390
refl 9386
law 9392
subst 9389 9385 7636 9391 9393
addS 7636 0
law 9395
subst 9351 9386 9383 9394 9396
refl 9349
law 9398
subst 9384 9349 9383 9397 9399
= 6636 193
refl 1583
law 9402
subst 9401 133 7636 9311 9403
subst 9297 9383 9349 9400 9404
subst 9297 9349 9298 9382 9405
subst 9297 9298 9296 9348 9406
+ 868 689
= 169 9408
imp 9409 89
all 9410
imp 9411 89
imp 9412 1308
all 9413
all 9414
+ 689 399
s 9416
* 9417 5
s 9418
= 8579 9419
imp 9420 89
all 9421
imp 9422 89
* 1 9419
+ 9424 2200
= 17 9425
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
imp 9423 9430
imp 9431 89
imp 9432 89
imp 9415 9433
imp 9434 89
imp 9435 89
imp 269 9436
imp 9437 89
imp 9438 89
all 9439
imp 9440 89
imp 9441 89
all 9442
imp 9443 89
+ 1292 290
= 169 9445
imp 9446 89
all 9447
imp 9448 89
imp 9449 1975
all 9450
all 9451
s 1158
* 9453 5
s 9454
= 315 9455
imp 9456 89
all 9457
imp 9458 89
* 1 9455
+ 9460 112
= 17 9461
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
imp 9459 9466
imp 9467 89
imp 9468 89
imp 9452 9469
imp 9470 89
imp 9471 89
imp 269 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
s 9445
= 169 9481
imp 9482 89
all 9483
imp 9484 89
imp 9485 1975
all 9486
all 9487
s 9453
* 9489 5
s 9490
= 8176 9491
imp 9492 89
all 9493
imp 9494 89
* 1 9491
+ 9496 8174
= 17 9497
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
imp 9495 9502
imp 9503 89
imp 9504 89
imp 9488 9505
imp 9506 89
imp 9507 89
imp 269 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
all 9514
imp 9515 89
imp 9480 9516
spec 8233 133 8234
spec 9517 445 9518
= 8714 9455
imp 9520 89
all 9521
imp 9522 89
+ 9460 8712
= 17 9524
imp 9525 89
all 9526
imp 9527 89
imp 9528 89
imp 9523 9529
imp 9530 89
imp 9531 89
imp 9452 9532
imp 9533 89
imp 9534 89
imp 269 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
all 9541
imp 9542 89
imp 1989 9543
spec 9544 1 2621
mp 2099 9545 2621
mp 9444 9519 9546
subst 9295 1583 9296 9407 9547
subst 9220 9221 148 9265 9548
intro 9549
mp 8503 2621 2621
intro 9551
intro 9552
mp 8505 2621 9553
intro 9554
dne 9555
mp 8503 9550 9556
intro 9557
mp 2099 2621 2621
intro 9559
intro 9560
mp 8505 2621 9561
intro 9562
dne 9563
mp 2099 9558 9564
intro 9565
mp 8506 9566 2621
mp 9184 2621 9567
intro 9568
gen 9569
mp 8508 9145 9570
intro 9571
dne 9572
intro 9573
gen 9574
intro 9575
gen 9576
mp 8950 9094 9577
intro 9578
gen 9579
gen 9580
gen 9581
mp 1204 8909 9582
intro 9583
= 728 8443
imp 9585 89
all 9586
imp 9587 89
+ 8448 127
= 17 9589
imp 9590 89
all 9591
imp 9592 89
imp 9593 89
imp 9588 9594
imp 9595 89
imp 9596 89
imp 8440 9597
imp 9598 89
imp 9599 89
imp 269 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
all 9606
imp 9607 89
imp 8468 104
imp 9608 9609
all 9610
all 9611
imp 1125 9612
all 9613
= 728 256
imp 9615 89
all 9616
imp 9617 89
+ 261 127
= 17 9619
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
imp 9618 9624
imp 9625 89
imp 9626 89
imp 8412 9627
imp 9628 89
imp 9629 89
imp 269 9630
imp 9631 89
imp 9632 89
all 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
imp 8423 104
imp 9638 9639
all 9640
all 9641
ind 1125
imp 8964 1024
spec 1026 17 2621
spec 9644 1 9645
mp 8423 9646 2621
subst 5076 1 51 9647 5078
spec 9644 5 9645
mp 9638 9649 2621
subst 1527 51 1 9648 9650
intro 9651
intro 9652
gen 9653
gen 9654
mp 9642 9643 9655
= 17 8480
imp 9657 89
imp 8479 9658
imp 9659 89
imp 9660 89
all 9661
imp 8011 1143
all 9663
all 9664
= 315 8020
imp 9666 89
all 9667
imp 9668 89
+ 8025 112
= 17 9670
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
imp 9669 9675
imp 9676 89
imp 9677 89
imp 9665 9678
imp 9679 89
imp 9680 89
imp 269 9681
imp 9682 89
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
all 9687
imp 9688 89
imp 8279 2236
imp 9690 89
imp 9691 89
imp 269 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
imp 9700 8504
imp 9701 89
imp 9702 89
all 9703
imp 9704 89
imp 9689 9705
imp 937 1308
all 9707
all 9708
imp 9709 1040
imp 9710 89
imp 9711 89
imp 269 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 2026 9111
imp 9721 89
imp 9722 89
all 9723
imp 9724 89
imp 9720 9725
all 9726
spec 1096 112 2621
spec 9727 17 9728
spec 9706 5 9729
mp 9608 9730 2621
= 17 7257
imp 9732 89
imp 9700 9733
imp 9734 89
imp 9735 89
all 9736
= 728 8020
imp 9738 89
all 9739
imp 9740 89
+ 8025 127
= 17 9742
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
imp 9741 9747
imp 9748 89
imp 9749 89
imp 9665 9750
imp 9751 89
imp 9752 89
imp 269 9753
imp 9754 89
imp 9755 89
all 9756
imp 9757 89
imp 9758 89
all 9759
imp 9760 89
imp 8049 1308
all 9762
all 9763
= 315 8058
imp 9765 89
all 9766
imp 9767 89
+ 8063 112
= 17 9769
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
imp 9768 9774
imp 9775 89
imp 9776 89
imp 9764 9777
imp 9778 89
imp 9779 89
imp 269 9780
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
all 9786
imp 9787 89
imp 8309 3425
imp 9789 89
imp 9790 89
imp 269 9791
imp 9792 89
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
all 9797
imp 9798 89
imp 9799 9111
imp 9800 89
imp 9801 89
all 9802
imp 9803 89
imp 9788 9804
spec 9141 112 9142
spec 9805 5 9806
mp 9761 9807 2621
* 17 270
= 9809 1
mp 9732 2621 2621
intro 9811
intro 9812
mp 9734 2621 9813
intro 9814
dne 9815
subst 1468 17 7257 9816 4859
= 9809 9109
imp 8279 6032
imp 9819 89
imp 9820 89
imp 269 9821
imp 9822 89
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
= 1340 1745
imp 9830 89
all 9831
imp 9832 89
+ 1750 399
= 17 9834
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
imp 9833 9839
imp 9840 89
imp 9841 89
imp 8309 9842
imp 9843 89
imp 9844 89
imp 269 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
imp 9799 1527
imp 9853 9854
imp 8818 104
imp 8351 9856
all 9857
spec 9858 5 2621
spec 9855 1 9859
= 112 400
imp 9861 89
imp 9829 9862
mp 9829 2621 2621
intro 9864
intro 9865
mp 9863 2621 9866
intro 9867
dne 9868
mp 9829 9860 9869
mp 9700 2621 2621
intro 9871
intro 9872
mp 9734 2621 9873
intro 9874
dne 9875
mp 9700 9870 9876
refl 400
law 9878
subst 9818 5 1 9877 9879
subst 9810 7257 17 9817 9880
mp 9861 2621 2621
intro 9882
intro 9883
mp 9863 2621 9884
intro 9885
dne 9886
subst 3450 400 17 9881 9887
mp 5496 2621 9888
intro 9889
gen 9890
mp 9737 9808 9891
intro 9892
dne 9893
mp 37 2621 9894
intro 9895
gen 9896
mp 9662 9731 9897
intro 9898
dne 9899
intro 9900
intro 9901
gen 9902
gen 9903
intro 9904
gen 9905
mp 9614 9656 9906
gen 9907
mp 1127 9584 9908
intro 9909
imp 9662 89
= 112 7257
imp 9912 89
imp 9700 9913
imp 9914 89
imp 9915 89
all 9916
imp 9917 89
* 729 17
s 9919
= 7 9920
imp 9921 89
all 9922
imp 9923 89
* 1 9920
+ 9925 5
= 112 9926
imp 9927 89
all 9928
imp 9929 89
imp 9930 89
imp 9924 9931
imp 9932 89
imp 9933 89
all 9934
= 399 282
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
imp 280 9940
imp 9941 89
imp 9942 89
all 9943
imp 9944 89
all 9945
spec 515 5 2621
spec 9946 1 9947
spec 513 112 9948
= 127 9109
imp 9950 89
imp 9799 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
spec 9954 1 2621
= 127 262
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
imp 260 9962
imp 9963 89
= 270 282
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
imp 280 9969
imp 9970 89
= 270 1135
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
imp 1134 9976
imp 9977 89
imp 9971 9978
imp 1208 9979
all 9980
all 9981
= 169 1213
imp 9983 89
all 9984
imp 9985 89
+ 1218 17
= 127 9987
imp 9988 89
all 9989
imp 9990 89
imp 9991 89
imp 9986 9992
imp 9993 89
imp 9994 89
imp 9982 9995
imp 9996 89
imp 9997 89
imp 9964 9998
imp 9999 89
imp 10000 89
all 10001
imp 10002 89
spec 9698 17 2621
* 51 17
s 10005
= 238 10006
imp 10007 89
all 10008
imp 10009 89
* 1 10006
+ 10011 51
= 112 10012
imp 10013 89
all 10014
imp 10015 89
imp 10016 89
imp 10010 10017
imp 10018 89
* 294 127
s 10020
= 293 10021
imp 10022 89
all 10023
imp 10024 89
* 1 10021
+ 10026 291
= 399 10027
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
imp 10025 10032
imp 10033 89
imp 892 10034
imp 1055 10035
all 10036
all 10037
imp 10038 9934
imp 10039 89
imp 10040 89
imp 10019 10041
imp 10042 89
spec 10001 5 2621
mp 10019 2621 2621
= 315 1743
imp 10046 89
all 10047
imp 10048 89
= 7 555
imp 10050 89
all 10051
imp 10052 89
* 1 555
+ 10054 5
= 270 10055
imp 10056 89
all 10057
imp 10058 89
imp 10059 89
imp 10053 10060
imp 10061 89
s 314
* 10063 399
s 10064
= 1130 10065
imp 10066 89
all 10067
imp 10068 89
* 1 10065
+ 10070 1128
= 270 10071
imp 10072 89
all 10073
imp 10074 89
imp 10075 89
imp 10069 10076
imp 10077 89
imp 10062 10078
imp 10049 10079
* 294 270
s 10081
= 1295 10082
imp 10083 89
all 10084
imp 10085 89
* 1 10082
+ 10087 1293
= 689 10088
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
imp 10086 10093
imp 10094 89
imp 698 10095
imp 8049 10096
all 10097
spec 10098 5 2621
spec 10080 1 10099
= 2307 1741
imp 10101 89
all 10102
imp 10103 89
= 1790 5
imp 10105 89
all 10106
imp 10107 89
imp 10108 6341
imp 5544 10109
spec 7784 270 7785
spec 10110 933 10111
mp 1055 10112 2621
spec 102 270 2621
mp 10104 10113 10114
mp 8437 10100 10115
mp 892 10116 2621
intro 10117
intro 10118
gen 10119
gen 10120
mp 10038 2621 10121
mp 9933 10122 2621
intro 10123
mp 10040 10045 10124
intro 10125
mp 10043 10044 10126
intro 10127
mp 10003 10004 10128
intro 10129
mp 9700 2621 10130
* 8441 17
s 10132
= 983 10133
imp 10134 89
all 10135
imp 10136 89
* 1 10133
+ 10138 981
= 112 10139
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
imp 10137 10144
imp 10145 89
= 728 10133
imp 10147 89
all 10148
imp 10149 89
+ 10138 127
= 112 10151
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
imp 10150 10156
imp 10157 89
* 8018 112
s 10159
= 1340 10160
imp 10161 89
all 10162
imp 10163 89
* 1 10160
+ 10165 399
= 127 10166
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
imp 10164 10171
imp 10172 89
= 7 10160
imp 10174 89
all 10175
imp 10176 89
+ 10165 5
= 127 10178
imp 10179 89
all 10180
imp 10181 89
imp 10182 89
imp 10177 10183
imp 10184 89
imp 10185 3450
imp 10173 10186
* 8056 127
s 10188
= 169 10189
imp 10190 89
all 10191
imp 10192 89
* 1 10189
+ 10194 17
= 399 10195
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
imp 10193 10200
imp 10201 89
= 7 10189
imp 10203 89
all 10204
imp 10205 89
+ 10194 5
= 399 10207
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
imp 10206 10212
imp 10213 89
imp 10214 104
imp 10202 10215
all 10216
= 169 555
imp 10218 89
all 10219
imp 10220 89
+ 10054 17
= 270 10222
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
imp 10221 10227
imp 10228 89
imp 10062 104
imp 10229 10230
all 10231
all 10232
= 689 633
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
imp 631 10238
imp 10239 89
= 689 782
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
imp 781 10245
imp 10246 89
imp 10247 104
imp 10240 10248
all 10249
all 10250
all 10251
spec 795 17 2621
spec 10252 5 10253
spec 10233 316 10254
spec 10217 112 10255
spec 10187 7257 10256
mp 10158 10257 2621
= 1340 729
imp 10259 89
all 10260
imp 10261 89
= 2031 933
imp 10263 89
all 10264
imp 10265 89
* 933 112
s 10267
= 7 10268
imp 10269 89
all 10270
imp 10271 89
* 1 10268
+ 10273 5
= 127 10274
imp 10275 89
all 10276
imp 10277 89
imp 10278 89
imp 10272 10279
imp 10280 89
= 905 10160
imp 10282 89
all 10283
imp 10284 89
+ 10165 903
= 127 10286
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
imp 10285 10291
imp 10292 89
imp 10281 10293
imp 10266 10294
imp 8437 10035
all 10296
spec 10297 127 2621
spec 10295 1 10298
spec 92 316 2621
mp 10262 10299 10300
mp 9933 10301 2621
mp 10146 10258 10302
mp 9912 10131 10303
intro 10304
mp 9915 9957 10305
intro 10306
mp 9956 2621 10307
intro 10308
gen 10309
mp 9935 9949 10310
intro 10311
dne 10312
intro 10313
mp 1039 2621 2621
intro 10315
intro 10316
mp 1041 2621 10317
intro 10318
dne 10319
mp 1039 10314 10320
intro 10321
mp 940 2621 2621
intro 10323
intro 10324
mp 1041 2621 10325
intro 10326
dne 10327
mp 940 10322 10328
intro 10329
mp 1042 2621 2621
intro 10331
intro 10332
mp 1044 2621 10333
intro 10334
dne 10335
mp 1042 10330 10336
intro 10337
mp 269 2621 2621
intro 10339
intro 10340
mp 1044 2621 10341
intro 10342
dne 10343
mp 269 10338 10344
intro 10345
mp 1045 10346 2621
mp 9918 2621 10347
intro 10348
gen 10349
mp 1047 2621 10350
intro 10351
dne 10352
mp 9911 2621 10353
intro 10354
gen 10355
mp 1050 2621 10356
intro 10357
dne 10358
intro 10359
gen 10360
gen 10361
gen 10362
mp 1097 9910 10363
intro 10364
= 5 51
= 17 51
= 728 10006
imp 10368 89
all 10369
imp 10370 89
+ 10011 127
= 112 10372
imp 10373 89
all 10374
imp 10375 89
imp 10376 89
imp 10371 10377
imp 10378 89
= 7 10006
imp 10380 89
all 10381
imp 10382 89
+ 10011 5
= 112 10384
imp 10385 89
all 10386
imp 10387 89
imp 10388 89
imp 10383 10389
imp 10390 89
imp 10391 2669
imp 10379 10392
* 51 112
s 10394
= 169 10395
imp 10396 89
all 10397
imp 10398 89
* 1 10395
+ 10400 17
= 127 10401
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
imp 10399 10406
imp 10407 89
= 7 10395
imp 10409 89
all 10410
imp 10411 89
+ 10400 5
= 127 10413
imp 10414 89
all 10415
imp 10416 89
imp 10417 89
imp 10412 10418
imp 10419 89
imp 10420 104
imp 10408 10421
all 10422
= 270 633
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
imp 631 10428
imp 10429 89
= 270 782
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
imp 781 10435
imp 10436 89
imp 10437 104
imp 10430 10438
all 10439
all 10440
all 10441
spec 795 5 2621
spec 10442 1 10443
spec 793 0 10444
spec 10423 17 10445
spec 10393 51 10446
mp 1011 10447 2621
mp 269 10448 2621
intro 10449
mp 1011 2621 2621
intro 10451
intro 10452
mp 1013 2621 10453
intro 10454
dne 10455
mp 1011 10450 10456
intro 10457
mp 999 2621 2621
intro 10459
intro 10460
mp 1013 2621 10461
intro 10462
dne 10463
mp 999 10458 10464
intro 10465
mp 1014 2621 2621
intro 10467
intro 10468
mp 1016 2621 10469
intro 10470
dne 10471
mp 1014 10466 10472
intro 10473
mp 1016 2621 10341
intro 10475
dne 10476
mp 269 10474 10477
intro 10478
mp 1017 10479 2621
mp 10367 2621 10480
intro 10481
gen 10482
mp 1019 2621 10483
intro 10484
dne 10485
mp 10366 2621 10486
intro 10487
gen 10488
mp 1022 2621 10489
intro 10490
dne 10491
intro 10492
gen 10493
gen 10494
mp 1027 10365 10495
intro 10496
imp 1051 89
all 10498
imp 10499 89
imp 978 10500
all 10501
imp 1023 89
all 10503
imp 10504 89
ind 978
spec 10503 51 2621
mp 430 10507 7974
intro 10508
mp 10505 10506 10509
imp 8468 89
all 10511
imp 10512 89
spec 10511 6896 2621
* 112 270
s 10515
+ 10516 1
= 10517 8443
imp 10518 89
all 10519
imp 10520 89
+ 8448 10515
= 17 10522
imp 10523 89
all 10524
imp 10525 89
imp 10526 89
imp 10521 10527
imp 10528 89
imp 10529 89
imp 8440 10530
imp 10531 89
imp 10532 89
imp 269 10533
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
all 10539
imp 10540 89
imp 1085 10541
* 112 689
s 10543
+ 10544 1
= 10545 946
imp 10546 89
all 10547
imp 10548 89
+ 951 10543
= 17 10550
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
imp 10549 10555
imp 10556 89
imp 10557 89
imp 8491 10558
imp 10559 89
imp 10560 89
imp 269 10561
imp 10562 89
imp 10563 89
all 10564
imp 10565 89
imp 10566 89
all 10567
imp 10568 89
imp 1157 10569
all 10570
spec 974 17 2621
spec 10571 5 10572
spec 10542 1 10573
mp 932 10574 2621
mp 971 10514 10575
intro 10576
mp 10513 2621 10577
intro 10578
gen 10579
mp 977 2621 10580
intro 10581
dne 10582
intro 10583
gen 10584
mp 10502 10510 10585
gen 10586
mp 980 10497 10587
intro 10588
* 127 270
s 10590
+ 10591 1
= 10592 8443
imp 10593 89
all 10594
imp 10595 89
+ 8448 10590
= 17 10597
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
imp 10596 10602
imp 10603 89
imp 10604 89
imp 8440 10605
imp 10606 89
imp 10607 89
imp 269 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
* 399 689
s 10617
+ 10618 1
= 10619 8020
imp 10620 89
all 10621
imp 10622 89
+ 8025 10617
= 17 10624
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
imp 10623 10629
imp 10630 89
imp 10631 89
imp 9665 10632
imp 10633 89
imp 10634 89
imp 269 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
= 7 552
imp 10644 89
all 10645
imp 10646 89
* 1 552
+ 10648 5
= 270 10649
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
imp 10647 10654
imp 10655 89
imp 10656 289
imp 8011 10657
all 10658
all 10659
imp 10660 89
imp 10631 10661
imp 10662 89
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
all 10667
imp 698 289
imp 8049 10669
all 10670
all 10671
imp 10672 89
imp 9776 10673
imp 10674 89
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
all 10679
imp 10680 89
* 17 127
= 868 837
imp 10683 89
all 10684
imp 10685 89
imp 10686 89
imp 835 10687
imp 10688 89
imp 10689 289
imp 274 10690
all 10691
all 10692
imp 10693 89
imp 331 10694
imp 10695 89
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
all 10700
imp 10701 89
all 10702
all 10703
spec 860 5 2621
spec 10704 1 10705
spec 858 314 10706
spec 10681 10682 10707
* 270 290
s 10709
+ 10710 1
= 10711 8058
imp 10712 89
all 10713
imp 10714 89
+ 8063 10709
= 17 10716
imp 10717 89
all 10718
imp 10719 89
imp 10720 89
imp 10715 10721
imp 10722 89
imp 10723 89
imp 9764 10724
imp 10725 89
imp 10726 89
imp 269 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
imp 10732 89
all 10733
imp 10734 89
imp 8091 1975
all 10736
all 10737
* 689 868
s 10739
+ 10740 1
= 10741 8097
imp 10742 89
all 10743
imp 10744 89
+ 8102 10739
= 17 10746
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
imp 10745 10751
imp 10752 89
imp 10753 89
imp 10738 10754
imp 10755 89
imp 10756 89
imp 269 10757
imp 10758 89
imp 10759 89
all 10760
imp 10761 89
imp 10762 89
all 10763
imp 10764 89
= 112 262
imp 10766 89
all 10767
imp 10768 89
imp 10769 89
imp 260 10770
imp 10771 89
= 399 1300
imp 10773 89
all 10774
imp 10775 89
imp 10776 89
imp 1299 10777
imp 10778 89
imp 9942 10779
imp 8049 10780
all 10781
all 10782
= 112 10716
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
imp 10715 10788
imp 10789 89
imp 10790 89
imp 10783 10791
imp 10792 89
imp 10793 89
imp 10772 10794
imp 10795 89
imp 10796 89
all 10797
imp 10798 89
spec 10763 5 2621
spec 10797 1 2621
= 238 10395
imp 10802 89
all 10803
imp 10804 89
+ 10400 51
= 127 10806
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 10805 10811
imp 10812 89
= 243 933
imp 10814 89
all 10815
imp 10816 89
= 243 1741
imp 10818 89
all 10819
imp 10820 89
* 51 127
s 10822
= 7 10823
imp 10824 89
all 10825
imp 10826 89
* 1 10823
+ 10828 5
= 399 10829
imp 10830 89
all 10831
imp 10832 89
imp 10833 89
imp 10827 10834
imp 10835 89
imp 10836 10391
imp 10821 10837
spec 10659 0 2621
spec 10838 51 10839
spec 435 399 2621
mp 10817 10840 10841
mp 10813 10842 2621
mp 269 2621 10843
= 5 689
imp 10845 89
* 294 399
s 10847
= 1130 10848
imp 10849 89
all 10850
imp 10851 89
* 1 10848
+ 10853 1128
= 270 10854
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
imp 10852 10859
imp 10860 89
+ 294 1
= 10862 1743
imp 10863 89
all 10864
imp 10865 89
+ 10063 1
= 10867 2909
imp 10868 89
all 10869
imp 10870 89
* 10063 270
s 10872
= 7 10873
imp 10874 89
all 10875
imp 10876 89
* 1 10873
+ 10878 5
= 689 10879
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
imp 10877 10884
imp 10885 89
* 10063 127
s 10887
= 7 10888
imp 10889 89
all 10890
imp 10891 89
* 1 10888
+ 10893 5
= 399 10894
imp 10895 89
all 10896
imp 10897 89
imp 10898 89
imp 10892 10899
imp 10900 89
imp 10886 10901
imp 10871 10902
* 1 290
imp 844 10656
imp 8091 10905
all 10906
spec 10907 6 2621
spec 10903 10904 10908
= 10867 6
imp 10910 89
all 10911
imp 10912 89
imp 6341 10913
spec 175 6 2621
spec 10914 689 10915
mp 1208 10916 2621
mp 10866 10909 10917
* 314 270
s 10919
= 7 10920
imp 10921 89
all 10922
imp 10923 89
* 1 10920
+ 10925 5
= 689 10926
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
imp 10924 10931
imp 10932 89
= 1295 10873
imp 10934 89
all 10935
imp 10936 89
+ 10878 1293
= 689 10938
imp 10939 89
all 10940
imp 10941 89
imp 10942 89
imp 10937 10943
imp 10944 89
imp 10933 10945
imp 5564 10946
* 294 689
s 10948
= 1962 10949
imp 10950 89
all 10951
imp 10952 89
* 1 10949
+ 10954 1960
= 290 10955
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
imp 10953 10960
imp 10961 89
imp 844 10962
imp 1720 10963
all 10964
spec 10965 5 2621
spec 10947 1 10966
mp 1208 10967 2621
all 10907
imp 8131 878
all 10970
all 10971
= 315 2909
imp 10973 89
all 10974
imp 10975 89
imp 789 10933
imp 10976 10977
imp 10972 10978
= 169 3492
imp 10980 89
all 10981
imp 10982 89
* 168 868
s 10984
= 7 10985
imp 10986 89
all 10987
imp 10988 89
* 1 10985
+ 10990 5
= 1292 10991
imp 10992 89
all 10993
imp 10994 89
imp 10995 89
imp 10989 10996
imp 10997 89
imp 10998 844
imp 10983 10999
all 11000
all 11001
imp 10656 844
imp 8091 11003
imp 11002 11004
all 11005
* 168 1292
s 11007
= 7 11008
imp 11009 89
all 11010
imp 11011 89
* 1 11008
+ 11013 5
= 1959 11014
imp 11015 89
all 11016
imp 11017 89
imp 11018 89
imp 11012 11019
imp 11020 89
imp 11021 877
imp 682 11022
all 11023
all 11024
imp 698 877
imp 885 11026
imp 11025 11027
all 11028
all 11029
* 168 1959
s 11031
= 7 11032
imp 11033 89
all 11034
imp 11035 89
* 1 11032
+ 11037 5
= 1721 11038
imp 11039 89
all 11040
imp 11041 89
imp 11042 89
imp 11036 11043
imp 11044 89
= 1292 691
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
imp 688 11050
imp 11051 89
imp 11045 11052
imp 682 11053
all 11054
all 11055
= 290 808
imp 11057 89
all 11058
imp 11059 89
imp 11060 89
imp 806 11061
imp 11062 89
imp 11063 10998
imp 885 11064
imp 11056 11065
all 11066
all 11067
all 11068
* 168 1721
s 11070
= 7 11071
imp 11072 89
all 11073
imp 11074 89
* 1 11071
+ 11076 5
= 1800 11077
imp 11078 89
all 11079
imp 11080 89
imp 11081 89
imp 11075 11082
imp 11083 89
imp 11084 698
imp 682 11085
all 11086
all 11087
imp 892 11021
imp 885 11089
imp 11088 11090
all 11091
all 11092
all 11093
all 11094
= 2525 870
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
imp 867 11100
imp 11101 89
imp 11102 698
imp 682 11103
all 11104
all 11105
= 1721 691
imp 11107 89
all 11108
imp 11109 89
imp 11110 89
imp 688 11111
imp 11112 89
imp 892 11113
imp 885 11114
imp 11106 11115
all 11116
all 11117
all 11118
all 11119
all 11120
spec 901 399 2621
spec 11121 127 11122
spec 11095 112 11123
spec 11069 17 11124
spec 11030 1741 11125
spec 11006 5 11126
spec 10979 1 11127
mp 10969 11128 2621
mp 8011 11129 2621
mp 289 11130 2621
mp 10656 10968 11131
mp 10861 10918 11132
intro 11133
= 25 290
imp 11135 89
all 11136
imp 11137 89
imp 1528 6341
imp 121 11139
spec 210 5 2621
spec 11140 689 11141
= 315 6
imp 11143 89
all 11144
imp 11145 89
imp 11146 121
spec 459 5 2621
spec 11147 689 11148
mp 8011 11149 2621
mp 11138 11142 11150
mp 10846 11151 2621
mp 1208 11134 11152
mp 1142 2621 11153
intro 11154
* 17 1292
s 11156
+ 11157 1
s 6
* 11159 127
s 11160
= 11158 11161
imp 11162 89
all 11163
imp 11164 89
* 1 11161
+ 11166 11156
= 399 11167
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
imp 11165 11172
imp 11173 89
subst 1487 5 689 2621 3210
* 8135 127
s 11176
= 1295 11177
imp 11178 89
all 11179
imp 11180 89
* 1 11177
+ 11182 1293
= 399 11183
imp 11184 89
all 11185
imp 11186 89
imp 11187 89
imp 11181 11188
imp 11189 89
* 1743 112
s 11191
= 7 11192
imp 11193 89
all 11194
imp 11195 89
* 1 11192
+ 11197 5
= 127 11198
imp 11199 89
all 11200
imp 11201 89
imp 11202 89
imp 11196 11203
imp 11204 89
= 1742 11192
imp 11206 89
all 11207
imp 11208 89
+ 11197 689
= 127 11210
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
imp 11209 11215
imp 11216 89
* 2909 127
s 11218
= 1877 11219
imp 11220 89
all 11221
imp 11222 89
* 1 11219
+ 11224 290
= 399 11225
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
imp 11223 11230
imp 11231 89
= 7 11219
imp 11233 89
all 11234
imp 11235 89
+ 11224 5
= 399 11237
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
imp 11236 11242
imp 11243 89
imp 11244 7201
imp 11232 11245
* 3042 399
s 11247
= 169 11248
imp 11249 89
all 11250
imp 11251 89
* 1 11248
+ 11253 17
= 270 11254
imp 11255 89
all 11256
imp 11257 89
imp 11258 89
imp 11252 11259
imp 11260 89
= 7 11248
imp 11262 89
all 11263
imp 11264 89
+ 11253 5
= 270 11266
imp 11267 89
all 11268
imp 11269 89
imp 11270 89
imp 11265 11271
imp 11272 89
imp 11273 104
imp 11261 11274
all 11275
= 169 10920
imp 11277 89
all 11278
imp 11279 89
+ 10925 17
= 689 11281
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
imp 11280 11286
imp 11287 89
imp 10933 104
imp 11288 11289
all 11290
all 11291
= 290 633
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
imp 631 11297
imp 11298 89
= 290 782
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
imp 781 11304
imp 11305 89
imp 11306 104
imp 11299 11307
all 11308
all 11309
all 11310
spec 795 112 2621
spec 11311 17 11312
spec 11292 689 11313
spec 11276 270 11314
spec 11246 1 11315
* 1743 399
s 11317
= 1742 11318
imp 11319 89
all 11320
imp 11321 89
* 1 11318
+ 11323 689
= 270 11324
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
imp 11322 11329
imp 11330 89
= 1877 1743
imp 11332 89
all 11333
imp 11334 89
= 2910 2909
imp 11336 89
all 11337
imp 11338 89
* 2909 270
s 11340
= 7 11341
imp 11342 89
all 11343
imp 11344 89
* 1 11341
+ 11346 5
= 689 11347
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
imp 11345 11352
imp 11353 89
imp 11354 11244
imp 11339 11355
spec 10907 689 2621
spec 11356 270 11357
spec 92 1741 2621
mp 11335 11358 11359
mp 11331 11360 2621
mp 11217 11316 11361
= 169 596
imp 11363 89
all 11364
imp 11365 89
* 1 596
+ 11367 17
= 399 11368
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
imp 11366 11373
imp 11374 89
subst 11375 5 689 2621 2621
mp 11205 11362 11376
subst 11190 270 1 11377 2621
subst 11174 689 5 11175 11378
mp 1142 2621 11379
intro 11380
mp 10846 11155 11381
intro 11382
dne 11383
intro 11384
intro 11385
gen 11386
gen 11387
mp 9665 2621 11388
mp 10631 11389 2621
intro 11390
mp 10634 10844 11391
intro 11392
mp 10637 10801 11393
intro 11394
mp 10799 10800 11395
intro 11396
intro 11397
mp 10660 2621 2621
intro 11399
intro 11400
mp 10662 2621 11401
intro 11402
dne 11403
mp 10660 11398 11404
intro 11405
mp 10631 2621 2621
intro 11407
intro 11408
mp 10662 2621 11409
intro 11410
dne 11411
mp 10631 11406 11412
intro 11413
mp 10663 11414 2621
mp 10765 2621 11415
intro 11416
gen 11417
mp 10665 2621 11418
intro 11419
dne 11420
mp 10735 2621 11421
intro 11422
gen 11423
mp 10668 10708 11424
intro 11425
dne 11426
intro 11427
mp 331 2621 2621
intro 11429
intro 11430
mp 922 2621 11431
intro 11432
dne 11433
mp 331 11428 11434
intro 11435
mp 921 2621 2621
intro 11437
intro 11438
mp 922 2621 11439
intro 11440
dne 11441
mp 921 11436 11442
intro 11443
mp 923 2621 2621
intro 11445
intro 11446
mp 925 2621 11447
intro 11448
dne 11449
mp 923 11444 11450
intro 11451
mp 925 2621 10341
intro 11453
dne 11454
mp 269 11452 11455
intro 11456
mp 926 11457 2621
mp 10643 2621 11458
intro 11459
gen 11460
mp 928 2621 11461
intro 11462
dne 11463
mp 10616 2621 11464
intro 11465
gen 11466
mp 931 2621 11467
intro 11468
dne 11469
intro 11470
gen 11471
gen 11472
gen 11473
mp 975 10589 11474
intro 11475
* 314 689
s 11477
= 7 11478
imp 11479 89
all 11480
imp 11481 89
* 1 11478
+ 11483 5
= 290 11484
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
imp 11482 11489
imp 11490 89
imp 11491 89
all 11492
imp 877 89
all 11494
imp 11495 89
= 1292 282
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
imp 280 11501
imp 11502 89
imp 11503 89
all 11504
imp 11505 89
all 11506
spec 515 270 2621
spec 11507 399 11508
spec 11496 5 11509
= 169 11478
imp 11511 89
all 11512
imp 11513 89
+ 11483 17
= 290 11515
imp 11516 89
all 11517
imp 11518 89
imp 11519 89
imp 11514 11520
imp 11521 89
* 316 290
s 11523
= 7 11524
imp 11525 89
all 11526
imp 11527 89
* 1 11524
+ 11529 5
= 868 11530
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
imp 11528 11535
imp 11536 89
* 316 270
s 11538
= 169 11539
imp 11540 89
all 11541
imp 11542 89
* 1 11539
+ 11544 17
= 689 11545
imp 11546 89
all 11547
imp 11548 89
imp 11549 89
imp 11543 11550
imp 11551 89
= 7 11539
imp 11553 89
all 11554
imp 11555 89
+ 11544 5
= 689 11557
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
imp 11556 11562
imp 11563 89
imp 11564 104
imp 11552 11565
* 729 689
s 11567
= 169 11568
imp 11569 89
all 11570
imp 11571 89
* 1 11568
+ 11573 17
= 290 11574
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
imp 11572 11579
imp 11580 89
= 7 11568
imp 11582 89
all 11583
imp 11584 89
+ 11573 5
= 290 11586
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
imp 11585 11591
imp 11592 89
imp 11593 104
imp 11581 11594
all 11595
* 314 290
s 11597
= 169 11598
imp 11599 89
all 11600
imp 11601 89
* 1 11598
+ 11603 17
= 868 11604
imp 11605 89
all 11606
imp 11607 89
imp 11608 89
imp 11602 11609
imp 11610 89
= 7 11598
imp 11612 89
all 11613
imp 11614 89
+ 11603 5
= 868 11616
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
imp 11615 11621
imp 11622 89
imp 11623 104
imp 11611 11624
all 11625
all 11626
= 1292 633
imp 11628 89
all 11629
imp 11630 89
imp 11631 89
imp 631 11632
imp 11633 89
= 1292 782
imp 11635 89
all 11636
imp 11637 89
imp 11638 89
imp 781 11639
imp 11640 89
imp 11641 104
imp 11634 11642
all 11643
all 11644
all 11645
spec 795 399 2621
spec 11646 127 11647
spec 11627 17 11648
spec 11596 1 11649
spec 11566 5 11650
= 728 399
imp 11652 89
all 11653
imp 11654 89
imp 11537 11564
imp 11655 11656
imp 274 10999
all 11658
spec 11659 17 2621
spec 11657 1 11660
mp 7775 11661 2621
mp 11491 11662 2621
mp 10062 11651 11663
mp 10229 11664 2621
subst 11537 1 5 11665 2621
mp 11522 2621 11666
intro 11667
gen 11668
mp 11493 11510 11669
intro 11670
dne 11671
intro 11672
intro 11673
intro 11674
gen 11675
gen 11676
gen 11677
gen 11678
gen 11679
gen 11680
gen 11681
mp 902 11476 11682
intro 11683
imp 543 464
imp 379 11685
all 11686
+ 399 17
+ 11688 1
= 11689 5
imp 11690 89
all 11691
imp 11692 89
imp 11693 89
imp 11687 11694
imp 11695 89
imp 11696 89
imp 379 11697
imp 11698 89
imp 11699 89
all 11700
+ 4171 1
= 11702 5
imp 11703 89
all 11704
imp 11705 89
imp 11706 89
imp 467 11707
imp 11708 89
imp 11709 89
imp 379 11710
imp 11711 89
imp 11712 89
all 11713
imp 11714 89
spec 477 113 2621
spec 11715 5 11716
imp 877 289
imp 1055 11718
all 11719
all 11720
imp 11721 89
imp 1109 11722
imp 11723 89
imp 11724 89
all 11725
imp 11726 89
imp 11727 89
all 11728
imp 11729 89
imp 844 815
imp 274 11731
all 11732
all 11733
imp 11734 89
all 11735
imp 1339 464
imp 379 11737
all 11738
imp 877 815
imp 1055 11740
all 11741
all 11742
imp 11743 89
all 11744
imp 11745 89
imp 5790 11746
imp 11739 11747
imp 379 11748
= 2307 5
imp 11750 89
all 11751
imp 11752 89
imp 10998 815
imp 682 11754
all 11755
all 11756
imp 11757 89
all 11758
imp 11759 89
imp 11753 11760
imp 467 11761
imp 379 11762
all 11763
= 1959 691
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
imp 688 11769
imp 11770 89
imp 11771 815
imp 682 11772
all 11773
all 11774
imp 11775 89
all 11776
imp 11777 89
imp 10108 11778
imp 467 11779
imp 379 11780
all 11781
all 11782
spec 828 127 2621
spec 11783 112 11784
spec 11764 17 11785
spec 11749 1 11786
mp 379 11787 2621
mp 11687 11788 2621
= 1283 11688
imp 11790 89
all 11791
imp 11792 89
= 1899 4171
imp 11794 89
all 11795
imp 11796 89
imp 11706 5790
imp 11797 11798
= 2307 17
imp 11800 89
all 11801
imp 11802 89
imp 108 11753
imp 11803 11804
all 11805
spec 125 127 2621
spec 11806 6495 11807
spec 11799 1 11808
= 6495 6495
spec 11791 5 2621
refl 6495
law 11812
mp 11810 11811 11813
intro 11814
mp 11793 11809 11815
mp 11693 11816 2621
mp 7691 11789 11817
imp 10998 289
imp 1208 11819
all 11820
all 11821
imp 11822 89
imp 5999 11823
imp 11824 89
imp 11825 89
all 11826
imp 11827 89
imp 11828 89
all 11829
imp 11830 89
* 729 112
s 11832
= 728 11833
imp 11834 89
all 11835
imp 11836 89
* 1 11833
+ 11838 127
= 5 11839
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
imp 11837 11844
imp 11845 89
= 127 10649
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
imp 10647 11851
imp 11852 89
= 112 10649
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
imp 10647 11858
imp 11859 89
imp 11853 11860
imp 1055 11861
all 11862
all 11863
imp 11864 89
imp 11846 11865
imp 11866 89
imp 11867 89
all 11868
imp 1339 587
imp 379 11870
all 11871
imp 2030 668
imp 379 11873
all 11874
* 933 127
s 11876
= 169 11877
imp 11878 89
all 11879
imp 11880 89
* 1 11877
+ 11882 17
= 5 11883
imp 11884 89
all 11885
imp 11886 89
imp 11887 89
imp 11881 11888
imp 11889 89
= 399 691
imp 11891 89
all 11892
imp 11893 89
imp 11894 89
imp 688 11895
imp 11896 89
imp 11897 705
imp 1208 11898
all 11899
all 11900
imp 11901 89
imp 11890 11902
imp 11903 89
imp 11904 89
all 11905
imp 11906 89
imp 347 11907
imp 11875 11908
imp 664 11909
imp 347 547
imp 379 11911
all 11912
= 5 10222
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
imp 10221 11918
imp 11919 89
= 270 837
imp 11921 89
all 11922
imp 11923 89
imp 11924 89
imp 835 11925
imp 11926 89
= 112 837
imp 11928 89
all 11929
imp 11930 89
imp 11931 89
imp 835 11932
imp 11933 89
imp 11927 11934
imp 682 11935
all 11936
all 11937
imp 11938 89
imp 11920 11939
imp 11940 89
imp 11941 89
all 11942
imp 11943 89
imp 543 11944
imp 11913 11945
imp 539 11946
all 11947
spec 721 1 2621
spec 720 5 11949
spec 11948 112 11950
spec 11910 17 11951
mp 247 11952 2621
mp 11872 11953 2621
= 11702 17
imp 11955 89
all 11956
imp 11957 89
= 113 4171
imp 11959 89
all 11960
imp 11961 89
= 128 3893
imp 11963 89
all 11964
imp 11965 89
= 3894 5
imp 11967 89
all 11968
imp 11969 89
imp 11970 800
imp 11966 11971
spec 7738 11688 7739
spec 11972 5 11973
+ 17 399
= 11975 11688
spec 11960 399 2621
spec 6534 399 6535
mp 11976 11977 11978
intro 11979
mp 11962 11974 11980
mp 11958 11981 2621
mp 117 11954 11982
= 2031 2222
imp 11984 89
all 11985
imp 11986 89
+ 2227 270
= 17 11988
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
imp 11987 11993
imp 11994 89
imp 11021 289
imp 2217 11996
all 11997
all 11998
imp 11999 89
imp 11995 12000
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
spec 12006 1 2621
imp 877 11860
imp 1055 12010
all 12011
all 12012
imp 12013 89
imp 11846 12014
imp 12015 89
spec 11826 17 2621
mp 11846 2621 2621
= 399 10926
imp 12019 89
all 12020
imp 12021 89
imp 12022 89
imp 10924 12023
imp 12024 89
= 127 10926
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
imp 10924 12030
imp 12031 89
imp 12025 12032
imp 5544 12033
= 399 837
imp 12035 89
all 12036
imp 12037 89
imp 12038 89
imp 835 12039
imp 12040 89
imp 11927 12041
imp 2217 12042
all 12043
spec 12044 5 2621
spec 12034 1 12045
mp 1055 12046 2621
* 314 868
s 12048
= 7 12049
imp 12050 89
all 12051
imp 12052 89
* 1 12049
+ 12054 5
= 1292 12055
imp 12056 89
all 12057
imp 12058 89
imp 12059 89
imp 12053 12060
imp 12061 89
imp 12062 12025
imp 5544 12063
imp 11021 11927
imp 2217 12065
all 12066
spec 12067 5 2621
spec 12064 1 12068
mp 1055 12069 2621
mp 877 12070 2621
mp 11853 12047 12071
intro 12072
intro 12073
gen 12074
gen 12075
mp 12013 12018 12076
intro 12077
mp 12016 12017 12078
intro 12079
mp 11828 12009 12080
intro 12081
intro 12082
mp 11864 2621 2621
intro 12084
intro 12085
mp 11866 2621 12086
intro 12087
dne 12088
mp 11864 12083 12089
intro 12090
intro 12018
intro 12092
mp 11866 2621 12093
intro 12094
dne 12095
mp 11846 12091 12096
intro 12097
mp 11867 12098 2621
mp 12008 2621 12099
intro 12100
gen 12101
mp 11869 11983 12102
intro 12103
dne 12104
mp 11831 2621 12105
intro 12106
gen 12107
mp 11736 11818 12108
intro 12109
dne 12110
intro 12111
mp 11693 2621 2621
intro 12113
intro 12114
mp 11695 2621 12115
intro 12116
dne 12117
mp 11693 12112 12118
intro 12119
mp 11687 2621 2621
intro 12121
intro 12122
mp 11695 2621 12123
intro 12124
dne 12125
mp 11687 12120 12126
intro 12127
mp 11696 2621 2621
intro 12129
intro 12130
mp 11698 2621 12131
intro 12132
dne 12133
mp 11696 12128 12134
intro 12135
mp 379 2621 2621
intro 12137
intro 12138
mp 11698 2621 12139
intro 12140
dne 12141
mp 379 12136 12142
intro 12143
mp 11699 12144 2621
mp 11730 2621 12145
intro 12146
gen 12147
mp 11701 11717 12148
intro 12149
dne 12150
gen 12151
gen 12152
gen 12153
gen 12154
mp 861 11684 12155
intro 12156
imp 844 11860
imp 6494 12158
all 12159
all 12160
imp 12161 89
all 12162
imp 12163 89
imp 347 12164
all 12165
= 25 17
imp 12167 89
all 12168
imp 12169 89
spec 12165 5 2621
spec 92 5 2621
mp 12170 12171 12172
intro 12173
= 169 316
imp 12175 89
all 12176
imp 12177 89
imp 12178 12158
all 12179
all 12180
imp 12181 89
all 12182
imp 12183 89
imp 594 12184
imp 12165 12185
all 12186
= 2 17
imp 12188 89
all 12189
imp 12190 89
imp 398 816
all 12192
all 12193
imp 12194 89
all 12195
imp 12196 89
imp 12191 12197
ind 12165
= 0 282
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
imp 280 12204
imp 12205 89
imp 10656 12206
imp 398 12207
all 12208
all 12209
spec 12195 0 2621
= 315 0
imp 12212 89
all 12213
imp 12214 89
imp 97 6341
imp 12215 12216
spec 7784 0 7785
spec 12217 5 12218
mp 398 12219 2621
spec 97 5 2621
mp 12191 12220 12221
mp 7770 7771 12222
intro 12223
dne 12224
intro 12225
intro 12226
gen 12227
gen 12228
mp 12210 12211 12229
intro 12230
intro 12231
mp 12198 12199 12232
mp 347 2621 2621
= 169 729
imp 12235 89
all 12236
imp 12237 89
imp 877 705
imp 12238 12239
all 12240
all 12241
imp 12242 89
all 12243
imp 12244 89
imp 10933 89
all 12246
imp 844 89
all 12248
imp 12249 89
= 868 282
imp 12251 89
all 12252
imp 12253 89
imp 12254 89
imp 280 12255
imp 12256 89
imp 12257 89
all 12258
imp 12259 89
all 12260
spec 515 399 2621
spec 12261 127 12262
spec 12250 5 12263
imp 10998 11934
imp 937 12265
all 12266
all 12267
imp 12268 89
all 12269
imp 12270 89
* 316 399
s 12272
= 169 12273
imp 12274 89
all 12275
imp 12276 89
* 1 12273
+ 12278 17
= 5 12279
imp 12280 89
all 12281
imp 12282 89
imp 12283 89
imp 12277 12284
imp 12285 89
imp 12041 11934
imp 274 12287
all 12288
all 12289
imp 12290 89
imp 12286 12291
imp 12292 89
imp 12293 89
all 12294
= 59 270
imp 12296 89
all 12297
imp 12298 89
imp 1339 12299
imp 379 12300
all 12301
* 729 270
s 12303
= 169 12304
imp 12305 89
all 12306
imp 12307 89
* 1 12304
+ 12309 17
= 5 12310
imp 12311 89
all 12312
imp 12313 89
imp 12314 89
imp 12308 12315
imp 12316 89
= 270 870
imp 12318 89
all 12319
imp 12320 89
imp 12321 89
imp 867 12322
imp 12323 89
= 112 870
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
imp 867 12329
imp 12330 89
imp 12324 12331
imp 1055 12332
all 12333
all 12334
imp 12335 89
imp 12317 12336
imp 12337 89
imp 12338 89
all 12339
imp 12340 89
imp 1339 12341
imp 12302 12342
imp 1269 12343
= 59 689
imp 12345 89
all 12346
imp 12347 89
imp 347 12348
imp 379 12349
all 12350
= 5 11515
imp 12352 89
all 12353
imp 12354 89
imp 12355 89
imp 11514 12356
imp 12357 89
= 689 10991
imp 12359 89
all 12360
imp 12361 89
imp 12362 89
imp 10989 12363
imp 12364 89
= 112 10991
imp 12366 89
all 12367
imp 12368 89
imp 12369 89
imp 10989 12370
imp 12371 89
imp 12365 12372
imp 682 12373
all 12374
all 12375
imp 12376 89
imp 12358 12377
imp 12378 89
imp 12379 89
all 12380
imp 12381 89
imp 2030 12382
imp 12351 12383
imp 1932 12384
all 12385
= 290 691
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
imp 688 12391
imp 12392 89
imp 12393 705
imp 682 12394
all 12395
all 12396
imp 12397 89
imp 678 12398
imp 12399 89
imp 12400 89
all 12401
imp 12402 89
imp 347 12403
imp 671 12404
imp 664 12405
all 12406
all 12407
spec 721 5 2621
spec 12408 112 12409
spec 12386 17 12410
spec 12344 1 12411
mp 539 12412 2621
imp 2353 12299
imp 379 12414
spec 12415 1 2621
mp 379 12416 2621
= 128 270
imp 12418 89
all 12419
imp 12420 89
imp 7691 108
imp 4165 12422
spec 125 1 2621
spec 124 112 12424
spec 12423 399 12425
mp 543 12426 2621
mp 12421 12427 2621
mp 2030 12417 12428
intro 12429
intro 12430
gen 12431
mp 550 12413 12432
= 2307 127
imp 12434 89
all 12435
imp 12436 89
imp 10108 108
imp 11138 12438
spec 124 270 12424
spec 12439 112 12440
* 316 689
s 12442
= 7 12443
imp 12444 89
all 12445
imp 12446 89
* 1 12443
+ 12448 5
= 290 12449
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
imp 12447 12454
imp 12455 89
imp 12456 1876
imp 877 2908
all 12458
imp 11503 3041
all 12460
all 12461
spec 726 270 2621
spec 12462 399 12463
spec 12459 17 12464
spec 12457 1 12465
mp 10933 12466 2621
mp 2353 12441 12467
mp 12437 12468 2621
mp 543 12433 12469
imp 11021 12331
imp 8437 12471
all 12472
all 12473
imp 12474 89
all 12475
imp 12476 89
spec 12475 1 2621
= 5 399
imp 12479 89
= 315 689
imp 12481 89
all 12482
imp 12483 89
= 270 11616
imp 12485 89
all 12486
imp 12487 89
imp 12488 89
imp 11615 12489
imp 12490 89
= 127 11616
imp 12492 89
all 12493
imp 12494 89
imp 12495 89
imp 11615 12496
imp 12497 89
imp 12491 12498
imp 12484 12499
= 399 10991
imp 12501 89
all 12502
imp 12503 89
imp 12504 89
imp 10989 12505
imp 12506 89
imp 12365 12507
imp 1208 12508
all 12509
spec 12510 5 2621
spec 12500 1 12511
mp 274 12512 2621
* 314 1292
s 12514
= 7 12515
imp 12516 89
all 12517
imp 12518 89
* 1 12515
+ 12520 5
= 1959 12521
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
imp 12519 12526
imp 12527 89
imp 12528 12491
imp 12484 12529
imp 11045 12365
imp 1208 12531
all 12532
spec 12533 5 2621
spec 12530 1 12534
mp 274 12535 2621
mp 10998 12536 2621
mp 12041 12513 12537
intro 12538
spec 11140 399 11141
spec 11147 399 11148
mp 937 12541 2621
mp 1909 12540 12542
mp 12480 12543 2621
mp 274 12539 12544
mp 11934 2621 12545
intro 12546
* 6 290
s 12548
= 169 12549
imp 12550 89
all 12551
imp 12552 89
* 1 12549
+ 12554 17
= 127 12555
imp 12556 89
all 12557
imp 12558 89
imp 12559 89
imp 12553 12560
imp 12561 89
subst 1487 5 399 2621 3210
* 933 868
s 12564
= 7 12565
imp 12566 89
all 12567
imp 12568 89
* 1 12565
+ 12570 5
= 1292 12571
imp 12572 89
all 12573
imp 12574 89
imp 12575 89
imp 12569 12576
imp 12577 89
* 1741 290
s 12579
= 7 12580
imp 12581 89
all 12582
imp 12583 89
* 1 12580
+ 12585 5
= 127 12586
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
imp 12584 12591
imp 12592 89
= 728 12565
imp 12594 89
all 12595
imp 12596 89
+ 12570 127
= 1292 12598
imp 12599 89
all 12600
imp 12601 89
imp 12602 89
imp 12597 12603
imp 12604 89
* 1741 1292
s 12606
= 1340 12607
imp 12608 89
all 12609
imp 12610 89
* 1 12607
+ 12612 399
= 1959 12613
imp 12614 89
all 12615
imp 12616 89
imp 12617 89
imp 12611 12618
imp 12619 89
= 7 12607
imp 12621 89
all 12622
imp 12623 89
+ 12612 5
= 1959 12625
imp 12626 89
all 12627
imp 12628 89
imp 12629 89
imp 12624 12630
imp 12631 89
imp 12632 3450
imp 12620 12633
* 1743 1959
s 12635
= 169 12636
imp 12637 89
all 12638
imp 12639 89
* 1 12636
+ 12641 17
= 1721 12642
imp 12643 89
all 12644
imp 12645 89
imp 12646 89
imp 12640 12647
imp 12648 89
= 7 12636
imp 12650 89
all 12651
imp 12652 89
+ 12641 5
= 1721 12654
imp 12655 89
all 12656
imp 12657 89
imp 12658 89
imp 12653 12659
imp 12660 89
imp 12661 104
imp 12649 12662
all 12663
* 314 1721
s 12665
= 169 12666
imp 12667 89
all 12668
imp 12669 89
* 1 12666
+ 12671 17
= 1800 12672
imp 12673 89
all 12674
imp 12675 89
imp 12676 89
imp 12670 12677
imp 12678 89
= 7 12666
imp 12680 89
all 12681
imp 12682 89
+ 12671 5
= 1800 12684
imp 12685 89
all 12686
imp 12687 89
imp 12688 89
imp 12683 12689
imp 12690 89
imp 12691 104
imp 12679 12692
all 12693
all 12694
= 2525 633
imp 12696 89
all 12697
imp 12698 89
imp 12699 89
imp 631 12700
imp 12701 89
= 2525 782
imp 12703 89
all 12704
imp 12705 89
imp 12706 89
imp 781 12707
imp 12708 89
imp 12709 104
imp 12702 12710
all 12711
all 12712
all 12713
spec 795 868 2621
spec 12714 290 12715
spec 12695 399 12716
spec 12664 112 12717
spec 12634 1 12718
mp 12605 12719 2621
mp 12578 12720 2621
subst 12593 112 1 12721 2621
intro 12722
* 6 1292
s 12724
= 169 12725
imp 12726 89
all 12727
imp 12728 89
* 1 12725
+ 12730 17
= 1959 12731
imp 12732 89
all 12733
imp 12734 89
imp 12735 89
imp 12729 12736
imp 12737 89
refl 399
law 12739
subst 6824 399 5 12563 12740
subst 12738 5 399 12741 2621
mp 12578 12723 12742
subst 12562 399 5 12563 12743
mp 11934 2621 12744
intro 12745
mp 12480 12547 12746
intro 12747
dne 12748
intro 12749
intro 12750
gen 12751
gen 12752
mp 12268 12478 12753
intro 12754
intro 12755
mp 12290 2621 2621
intro 12757
intro 12758
mp 12292 2621 12759
intro 12760
dne 12761
mp 12290 12756 12762
intro 12763
mp 12286 2621 2621
intro 12765
intro 12766
mp 12292 2621 12767
intro 12768
dne 12769
mp 12286 12764 12770
intro 12771
mp 12293 12772 2621
mp 12477 2621 12773
intro 12774
gen 12775
mp 12295 12470 12776
intro 12777
dne 12778
mp 12271 2621 12779
intro 12780
gen 12781
mp 12247 12264 12782
intro 12783
dne 12784
mp 12245 2621 12785
intro 12786
gen 12787
mp 12163 12234 12788
intro 12789
dne 12790
intro 12791
= 25 168
imp 12793 89
all 12794
imp 12795 89
imp 186 108
imp 12796 12797
spec 124 193 12424
spec 12798 17 12799
spec 102 1 2621
mp 102 12800 12801
mp 594 12802 2621
mp 347 12792 12803
intro 12804
intro 12805
gen 12806
mp 12187 12233 12807
mp 12166 12174 12808
intro 12809
intro 12810
intro 12811
gen 12812
gen 12813
gen 12814
gen 12815
mp 829 12157 12816
intro 12817
+ 641 5
= 12819 399
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
imp 781 12824
imp 12825 89
+ 641 17
= 12827 399
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
imp 631 12832
imp 12833 89
= 315 12273
imp 12835 89
all 12836
imp 12837 89
* 12273 1
+ 12839 112
= 12840 270
imp 12841 89
all 12842
imp 12843 89
imp 12844 89
imp 12838 12845
imp 12846 89
= 7 12273
imp 12848 89
all 12849
imp 12850 89
+ 12839 5
= 12852 270
imp 12853 89
all 12854
imp 12855 89
imp 12856 89
imp 12851 12857
imp 12858 89
imp 12859 1527
imp 12847 12860
* 12304 1
+ 12862 17
= 12863 689
imp 12864 89
all 12865
imp 12866 89
imp 12867 89
imp 12308 12868
imp 12869 89
= 7 12304
imp 12871 89
all 12872
imp 12873 89
+ 12862 5
= 12875 689
imp 12876 89
all 12877
imp 12878 89
imp 12879 89
imp 12874 12880
imp 12881 89
imp 12882 104
imp 12870 12883
all 12884
= 752 290
imp 12886 89
all 12887
imp 12888 89
imp 12889 89
imp 751 12890
imp 12891 89
= 484 290
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
imp 482 12897
imp 12898 89
imp 12899 104
imp 12892 12900
all 12901
all 12902
spec 771 127 2621
spec 12903 275 12904
spec 12885 5 12905
spec 12861 1 12906
+ 12278 5
= 270 12908
imp 12909 89
all 12910
imp 12911 89
imp 12912 89
imp 12851 12913
imp 12914 89
imp 12915 12859
* 684 1
+ 12917 5
= 12918 689
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
imp 688 12923
imp 12924 89
imp 698 12925
all 12926
= 290 282
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
imp 280 12932
imp 12933 89
= 498 290
imp 12935 89
all 12936
imp 12937 89
imp 12938 89
imp 280 12939
imp 12940 89
imp 12934 12941
all 12942
all 12943
spec 776 127 2621
spec 12944 112 12945
spec 12927 17 12946
spec 12916 5 12947
mp 640 12948 2621
mp 12834 12907 12949
spec 12916 1 12947
mp 789 12951 2621
mp 12826 12950 12952
intro 12953
intro 12954
gen 12955
gen 12956
gen 12957
gen 12958
gen 12959
mp 796 12818 12960
intro 12961
mp 280 2621 2621
intro 12963
intro 12964
mp 288 2621 12965
intro 12966
dne 12967
mp 280 2621 12968
mp 286 2621 2621
intro 12970
intro 12971
mp 288 2621 12972
intro 12973
dne 12974
spec 12829 1 2621
* 599 5
+ 12977 17
= 12978 1
subst 6796 127 282 2621 7204
= 12978 42
= 641 632
spec 66 276 2621
spec 12982 1 12983
refl 498
law 12985
subst 12981 497 281 12984 12986
subst 12979 282 127 12980 12987
mp 499 12976 12988
intro 12989
mp 12831 2621 12990
intro 12991
gen 12992
mp 285 12975 12993
intro 12994
dne 12995
mp 502 12969 12996
intro 12997
intro 12998
gen 12999
gen 13000
gen 13001
gen 13002
mp 777 12962 13003
intro 13004
imp 738 89
all 13006
+ 317 17
= 734 13008
= 7190 6533
imp 13010 5516
spec 7196 17 7197
spec 13011 317 13012
+ 9919 127
= 13014 1
= 270 1
* 729 1
+ 13017 112
+ 9919 112
= 13018 13019
imp 347 1527
imp 121 13021
spec 214 5 2621
spec 13022 1 13023
= 315 729
imp 13025 89
all 13026
imp 13027 89
= 728 933
imp 13029 89
all 13030
imp 13031 89
+ 1059 112
= 13033 270
+ 13017 127
= 13035 270
imp 13036 204
imp 13034 13037
imp 13032 13038
= 1340 1741
imp 13040 89
all 13041
imp 13042 89
+ 1212 127
= 13044 689
* 933 1
+ 13046 399
= 13047 689
imp 13048 204
imp 13045 13049
imp 13043 13050
all 13051
= 2031 1743
imp 13053 89
all 13054
imp 13055 89
+ 2221 399
= 13057 290
* 1741 1
+ 13059 17
= 13060 290
imp 13061 204
imp 13058 13062
imp 13056 13063
all 13064
all 13065
= 728 2909
imp 13067 89
all 13068
imp 13069 89
+ 1744 112
= 13071 868
* 1743 1
+ 13073 17
= 13074 868
imp 13075 204
imp 13072 13076
imp 13070 13077
all 13078
all 13079
all 13080
all 7125
spec 746 399 2621
spec 13082 127 13083
spec 13081 17 13084
spec 13066 112 13085
spec 13052 1 13086
spec 13039 5 13087
mp 13028 13088 2621
mp 738 13089 2621
mp 735 13090 2621
mp 108 13024 13091
= 1340 933
imp 13093 89
all 13094
imp 13095 89
= 13014 270
= 13018 270
imp 13098 347
imp 13097 13099
imp 13096 13100
= 2031 1741
imp 13102 89
all 13103
imp 13104 89
+ 1212 399
= 13106 689
+ 13046 127
= 13108 689
imp 13109 204
imp 13107 13110
imp 13105 13111
all 13112
= 1742 1743
imp 13114 89
all 13115
imp 13116 89
+ 2221 270
= 13118 290
imp 13119 13062
imp 13117 13120
all 13121
all 13122
spec 13081 112 13084
spec 13123 17 13124
spec 13113 5 13125
spec 13101 1 13126
mp 733 13127 2621
mp 735 13128 2621
mp 738 13129 2621
mp 204 13092 13130
subst 1487 5 1 13131 3210
subst 5076 1 5 13132 5078
refl 13008
law 13134
subst 13020 5 1 13133 13135
= 1 13033
refl 737
law 13138
subst 13137 737 399 2621 13139
subst 13016 737 13008 13136 13140
subst 13015 399 13008 13141 2621
mp 13009 13013 13142
mp 5496 2621 13143
intro 13144
gen 13145
mp 13007 2621 13146
intro 13147
dne 13148
mp 37 2621 13149
intro 13150
gen 13151
mp 755 2621 13152
intro 13153
dne 13154
intro 13155
mp 763 2621 2621
intro 13157
intro 13158
mp 765 2621 13159
intro 13160
dne 13161
mp 763 13156 13162
intro 13163
mp 482 2621 2621
intro 13165
intro 13166
mp 765 2621 13167
intro 13168
dne 13169
mp 482 13164 13170
intro 13171
mp 766 13172 2621
intro 13173
mp 756 2621 2621
intro 13175
intro 13176
mp 758 2621 13177
intro 13178
dne 13179
mp 756 13174 13180
intro 13181
intro 7472
intro 13183
mp 758 2621 13184
intro 13185
dne 13186
mp 751 13182 13187
intro 13188
mp 759 13189 2621
intro 13190
intro 13191
gen 13192
gen 13193
gen 13194
gen 13195
mp 772 13005 13196
intro 13197
s 13014
+ 13199 1
= 13200 13014
imp 13201 89
all 13202
imp 13203 89
spec 181 734 2621
+ 13033 1
= 13206 13014
imp 13207 89
all 13208
imp 13209 89
= 13200 13033
imp 13211 89
all 13212
imp 13213 89
+ 10267 399
s 13215
+ 13216 1
* 933 17
+ 13218 127
= 13217 13219
imp 13220 89
all 13221
imp 13222 89
+ 13219 1
= 13224 5
imp 13225 89
all 13226
imp 13227 89
= 13217 5
imp 13229 89
all 13230
imp 13231 89
imp 13228 13232
imp 13223 13233
* 1741 127
+ 13235 270
s 13236
+ 13237 1
= 13238 17
imp 13239 89
all 13240
imp 13241 89
= 13238 5
imp 13243 89
all 13244
imp 13245 89
imp 108 13246
imp 13242 13247
all 13248
s 734
spec 125 13250 2621
spec 13249 737 13251
spec 13234 734 13252
+ 9919 729
+ 13254 1
= 13255 13033
imp 13256 89
all 13257
imp 13258 89
= 13200 13254
imp 13260 89
all 13261
imp 13262 89
+ 10267 933
= 13217 13264
imp 13265 89
all 13266
imp 13267 89
+ 13264 1
= 13269 5
imp 13270 89
all 13271
imp 13272 89
imp 13273 13232
imp 13268 13274
+ 317 316
spec 13249 13276 13251
spec 13275 737 13277
+ 9919 316
+ 13279 1
= 13280 13254
imp 13281 89
all 13282
imp 13283 89
= 13200 13279
imp 13285 89
all 13286
imp 13287 89
+ 10267 729
= 13217 13289
imp 13290 89
all 13291
imp 13292 89
+ 13289 1
= 13294 5
imp 13295 89
all 13296
imp 13297 89
imp 13298 13232
imp 13293 13299
+ 317 314
spec 13249 13301 13251
spec 13300 13276 13302
= 13250 13301
= 13199 1
imp 13305 13232
spec 110 13250 2621
spec 13306 13301 13307
= 1 13279
addS 317 112
law 13310
refl 13301
law 13312
subst 13309 13301 13250 13311 13313
mp 13304 13308 13314
mp 13288 13303 13315
+ 9919 1
= 13317 9919
imp 13318 89
all 13319
imp 13320 89
+ 10267 1
= 13322 10267
imp 13323 89
all 13324
imp 13325 89
+ 10267 5
= 13294 13327
imp 13328 89
all 13329
imp 13330 89
imp 6277 13331
imp 13326 13332
+ 13235 1
= 13334 13235
imp 13335 89
all 13336
imp 13337 89
+ 13235 17
+ 13339 1
+ 13235 5
= 13340 13341
imp 13342 89
all 13343
imp 13344 89
imp 108 13345
imp 13338 13346
all 13347
+ 11317 1
= 13349 112
imp 13350 89
all 13351
imp 13352 89
+ 11317 17
+ 13354 1
= 13355 135
imp 13356 89
all 13357
imp 13358 89
imp 108 13359
imp 13353 13360
all 13361
all 13362
spec 144 317 2621
spec 13363 317 13364
spec 13348 314 13365
spec 13333 316 13366
spec 92 317 2621
mp 13321 13367 13368
mp 733 13369 2621
mp 13284 13316 13370
mp 13263 13278 13371
+ 1059 1
= 13373 13033
imp 13374 89
all 13375
imp 13376 89
= 13255 1059
imp 13378 89
all 13379
imp 13380 89
= 13269 13218
imp 13382 89
all 13383
imp 13384 89
+ 13218 1
= 13386 5
imp 13387 89
all 13388
imp 13389 89
imp 13390 13273
imp 13385 13391
+ 13235 1741
+ 13393 1
= 13394 17
imp 13395 89
all 13396
imp 13397 89
= 13394 5
imp 13399 89
all 13400
imp 13401 89
imp 108 13402
imp 13398 13403
all 13404
spec 125 13276 2621
spec 13405 736 13406
spec 13392 737 13407
* 729 168
+ 13409 1
= 13410 1059
imp 13411 89
all 13412
imp 13413 89
= 13255 13409
imp 13415 89
all 13416
imp 13417 89
* 933 314
= 13269 13419
imp 13420 89
all 13421
imp 13422 89
+ 13419 1
= 13424 5
imp 13425 89
all 13426
imp 13427 89
imp 13428 13273
imp 13423 13429
* 316 6
spec 13405 13431 13406
spec 13430 736 13432
= 13276 13431
= 13254 1
imp 13435 13273
spec 110 13276 2621
spec 13436 13431 13437
= 1 13409
mulS 316 5
law 13440
refl 13431
law 13442
subst 13439 13431 13276 13441 13443
mp 13434 13438 13444
mp 13418 13433 13445
= 13424 1212
imp 13447 89
all 13448
imp 13449 89
imp 6341 13450
imp 10266 13451
= 1742 1741
imp 13453 89
all 13454
imp 13455 89
* 1741 17
+ 13457 1
= 13458 2221
imp 13459 89
all 13460
imp 13461 89
imp 108 13462
imp 13456 13463
all 13464
= 1877 112
imp 13466 89
all 13467
imp 13468 89
* 1743 17
+ 13470 1
= 13471 148
imp 13472 89
all 13473
imp 13474 89
imp 108 13475
imp 13469 13476
all 13477
all 13478
spec 157 316 2621
spec 13479 316 13480
spec 13465 6 13481
spec 13452 1 13482
mp 10262 13483 10300
mp 186 13484 2621
mp 13414 13446 13485
mp 13381 13408 13486
= 737 737
spec 13375 17 2621
mp 13488 13489 13139
intro 13490
mp 13377 13487 13491
mp 13259 13372 13492
mp 13214 13253 13493
= 737 734
= 13033 1
imp 13496 13228
spec 110 737 2621
spec 13497 734 13498
= 1 13014
refl 734
law 13501
subst 13500 734 399 2621 13502
subst 13496 399 734 13503 2621
mp 13495 13499 13504
mp 13210 13494 13505
mp 13204 13205 13506
intro 13507
mp 186 13508 6354
intro 13509
dne 13510
intro 13511
intro 13512
intro 13513
gen 13514
gen 13515
gen 13516
gen 13517
gen 13518
gen 13519
mp 747 13198 13520
intro 13521
+ 5 281
= 13523 127
spec 4163 281 2621
* 5 599
+ 17 13526
= 13527 1
spec 2674 281 2675
subst 13528 282 127 12980 13529
mp 13524 13525 13530
intro 13531
mp 4165 2621 13532
intro 13533
gen 13534
mp 285 12975 13535
intro 13536
dne 13537
intro 13538
gen 13539
gen 13540
gen 13541
gen 13542
mp 727 13522 13543
intro 13544
s 7149
* 13546 1
* 12273 17
s 13548
= 13547 13549
imp 13550 89
all 13551
imp 13552 89
imp 1543 13553
all 13554
imp 13555 89
all 13556
imp 204 547
imp 379 13558
all 13559
* 6 270
s 13561
* 13562 1
* 10920 17
s 13564
= 13563 13565
imp 13566 89
all 13567
imp 13568 89
imp 594 13569
all 13570
imp 13571 89
all 13572
imp 13573 89
imp 13560 13574
imp 539 13575
spec 613 17 2621
spec 13576 5 13577
mp 664 13578 2621
mp 671 13579 2621
+ 12278 112
= 5 13581
imp 13582 89
all 13583
imp 13584 89
imp 13585 89
imp 12838 13586
imp 13587 89
imp 844 11934
imp 274 13589
all 13590
all 13591
imp 13592 89
imp 13588 13593
imp 13594 89
imp 13595 89
all 13596
imp 13597 89
s 12977
* 598 399
+ 13600 17
* 13599 13601
+ 399 13602
= 13603 633
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
imp 631 13608
imp 13609 89
* 12304 112
s 13611
* 12303 689
+ 13613 127
* 13612 13614
+ 689 13615
= 13616 691
imp 13617 89
all 13618
imp 13619 89
imp 13620 89
imp 688 13621
imp 13622 89
imp 698 13623
imp 682 13624
all 13625
all 13626
imp 13627 89
imp 13610 13628
imp 13629 89
s 497
* 275 127
+ 13632 5
* 13631 13633
+ 127 13634
spec 13596 13635 2621
= 25 598
imp 13637 89
all 13638
imp 13639 89
imp 121 11146
spec 175 5 2621
spec 13641 275 13642
= 128 598
imp 13644 89
all 13645
imp 13646 89
imp 7691 121
imp 4875 13648
spec 5969 112 5970
spec 13649 275 13650
mp 2652 13651 2621
+ 10822 1
= 13653 598
imp 13654 89
all 13655
imp 13656 89
= 128 10822
imp 13658 89
all 13659
imp 13660 89
* 51 399
= 1283 13662
imp 13663 89
all 13664
imp 13665 89
+ 13662 1
= 13667 5
imp 13668 89
all 13669
imp 13670 89
imp 13671 7691
imp 13666 13672
imp 108 5790
imp 1903 13674
all 13675
spec 125 112 2621
spec 13676 10394 13677
spec 13673 275 13678
= 112 10394
spec 7711 10394 7712
= 1 10822
spec 56 112 2621
refl 10394
law 13684
subst 13682 10394 112 13683 13685
mp 13680 13681 13686
mp 13661 13679 13687
= 13667 317
imp 13689 89
all 13690
imp 13691 89
imp 7691 13692
imp 7034 13693
= 243 729
imp 13695 89
all 13696
imp 13697 89
+ 10005 1
= 13699 1059
imp 13700 89
all 13701
imp 13702 89
imp 108 13703
imp 13698 13704
all 13705
= 13699 148
imp 13707 89
all 13708
imp 13709 89
imp 108 13710
imp 664 13711
all 13712
all 13713
spec 157 51 2621
spec 13714 168 13715
spec 13706 112 13716
spec 13694 112 13717
spec 435 17 2621
mp 7030 13718 13719
mp 4589 13720 4844
mp 13657 13688 13721
mp 13647 13652 13722
mp 13640 13643 13723
mp 631 2621 13724
* 1 13633
+ 13726 127
* 13727 276
+ 13728 5
= 13635 13729
spec 13605 13727 2621
s 641
* 13732 13601
+ 399 13733
* 1 13601
+ 13735 399
* 13736 599
+ 13737 17
= 13734 13738
s 12839
* 12272 270
+ 13741 5
* 13740 13742
+ 270 13743
* 1 13742
+ 13745 270
* 13746 12273
+ 13747 5
= 13744 13748
all 13749
s 12862
* 12303 17
+ 13752 5
* 13751 13753
+ 17 13754
* 1 13753
+ 13756 17
* 13757 12304
+ 13758 5
= 13755 13759
all 13760
all 13761
spec 626 275 2621
spec 13762 127 13763
spec 13750 5 13764
spec 13739 1 13765
mp 13730 13731 13766
intro 13767
mp 13607 13725 13768
intro 13769
mp 13610 2621 13770
= 12917 13615
imp 13772 89
all 13773
imp 13774 89
* 11478 1
= 13776 5
imp 13777 89
all 13778
imp 13779 89
= 3929 11515
imp 13781 89
all 13782
imp 13783 89
imp 13784 89
imp 11514 13785
imp 13786 89
imp 13780 13787
imp 11522 13788
+ 13741 112
* 13549 13790
= 169 11524
imp 13792 89
all 13793
imp 13794 89
+ 11529 17
= 868 13796
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
imp 13795 13801
imp 13802 89
* 11524 1
= 13804 5
imp 13805 89
all 13806
imp 13807 89
= 3951 13796
imp 13809 89
all 13810
imp 13811 89
imp 13812 89
imp 13795 13813
imp 13814 89
imp 13808 13815
imp 13803 13816
all 13817
= 169 12049
imp 13819 89
all 13820
imp 13821 89
+ 12054 17
= 1292 13823
imp 13824 89
all 13825
imp 13826 89
imp 13827 89
imp 13822 13828
imp 13829 89
* 12049 1
= 13831 5
imp 13832 89
all 13833
imp 13834 89
+ 1292 5
= 13836 13823
imp 13837 89
all 13838
imp 13839 89
imp 13840 89
imp 13822 13841
imp 13842 89
imp 13835 13843
imp 13830 13844
all 13845
all 13846
= 1959 633
imp 13848 89
all 13849
imp 13850 89
imp 13851 89
imp 631 13852
imp 13853 89
+ 1959 5
= 13855 633
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
imp 631 13860
imp 13861 89
imp 645 13862
imp 13854 13863
all 13864
all 13865
all 13866
spec 659 270 2621
spec 13867 399 13868
spec 13847 5 13869
spec 13818 1 13870
spec 13789 13791 13871
mp 698 13872 2621
= 12917 13612
imp 13874 89
all 13875
imp 13876 89
* 933 689
s 13878
* 13879 127
s 13880
= 13776 13881
imp 13882 89
all 13883
imp 13884 89
* 13881 5
= 13776 13886
imp 13887 89
all 13888
imp 13889 89
imp 13885 13890
= 13804 17
imp 13892 89
all 13893
imp 13894 89
= 13804 69
imp 13896 89
all 13897
imp 13898 89
imp 13895 13899
all 13900
spec 456 13546 2621
spec 13901 13549 13902
spec 13891 13790 13903
* 6 689
s 13905
* 13906 1
= 13907 13881
imp 13908 89
all 13909
imp 13910 89
imp 1776 13911
spec 13912 5 2621
mp 682 13913 2621
mp 13877 13904 13914
mp 13775 13873 13915
intro 13916
intro 13917
gen 13918
gen 13919
mp 13627 13771 13920
intro 13921
mp 13630 13636 13922
intro 13923
mp 13598 2621 13924
intro 13925
gen 13926
mp 13557 13580 13927
intro 13928
dne 13929
intro 13930
intro 13931
intro 13932
gen 13933
gen 13934
gen 13935
gen 13936
mp 722 13545 13937
intro 13938
mp 631 2621 2621
intro 13940
intro 13941
mp 639 2621 13942
intro 13943
dne 13944
mp 631 2621 13945
mp 637 2621 2621
intro 13947
intro 13948
mp 639 2621 13949
intro 13950
dne 13951
+ 270 17
= 13953 13581
imp 13954 89
all 13955
imp 13956 89
= 12839 17
imp 13958 89
all 13959
+ 689 112
+ 12309 127
= 13961 13962
imp 13963 89
all 13964
imp 13965 89
* 8 12273
+ 13967 112
= 13953 13968
spec 13964 8 2621
* 18 12304
+ 13971 127
= 6533 13972
* 5 12273
+ 13974 112
= 1 689
refl 270
law 13977
subst 13976 270 13975 2621 13978
* 17 12304
+ 13980 127
+ 13981 1
= 13982 13972
* 12304 5
= 1 13984
refl 12839
law 13986
subst 13985 12839 17 2621 13987
subst 1468 17 12839 13988 4859
+ 13981 13984
= 13990 1
* 127 399
* 1 13992
* 5 13992
+ 400 112
+ 13994 13995
+ 5 13996
+ 7257 13997
+ 13993 13998
+ 1 13999
= 1 13972
= 13972 1
+ 13994 400
+ 5 14003
+ 7257 14004
+ 13993 14005
+ 1 14006
+ 14007 112
* 399 270
* 5 14009
* 17 14009
+ 14011 9809
+ 17 14012
+ 981 14013
+ 14010 14014
+ 5 14015
+ 14016 127
= 14017 1
+ 14006 112
+ 1 14019
+ 14015 127
+ 5 14021
= 14022 8
= 14021 1
+ 14005 112
+ 13993 14025
+ 14014 127
+ 14010 14027
+ 14010 1
= 14028 14029
= 14027 1
+ 14004 112
+ 7257 14032
+ 14013 127
+ 981 14034
= 14035 7980
= 14034 1
+ 14003 112
+ 5 14038
+ 14012 127
+ 17 14040
= 14041 25
+ 14012 1
+ 9809 1
+ 14011 14044
= 14043 14045
* 270 689
* 112 14047
+ 14048 5
+ 14049 1
+ 14048 8
= 14050 14051
all 14052
spec 23 13994 2621
spec 14053 400 14054
spec 14046 112 14055
refl 14039
law 14057
subst 14042 14038 13996 14056 14058
+ 14013 1
+ 17 14043
= 14060 14061
+ 112 8
= 159 14063
all 14064
spec 23 5 2621
spec 14065 14003 14066
spec 14062 112 14067
subst 14037 14039 13997 14059 14068
refl 14033
law 14070
subst 14036 14032 13997 14069 14071
+ 14014 1
+ 981 14060
= 14073 14074
+ 7985 5
+ 14076 1
+ 7985 8
= 14077 14078
all 14079
spec 23 7257 2621
spec 14080 14004 14081
spec 14075 112 14082
subst 14031 14033 13998 14072 14083
refl 14026
law 14085
subst 14030 14025 13998 14084 14086
+ 14015 1
+ 14010 14073
= 14088 14089
* 17 14047
+ 14091 5
+ 14092 1
+ 14091 8
= 14093 14094
all 14095
spec 23 13993 2621
spec 14096 14005 14097
spec 14090 112 14098
subst 14024 14026 13999 14087 14099
refl 14020
law 14101
subst 14023 14019 13999 14100 14102
+ 14016 1
+ 5 14088
= 14104 14105
spec 23 1 2621
spec 22 14006 14107
spec 14106 112 14108
subst 14018 14020 14000 14103 14109
= 13972 7190
= 13971 1
+ 13992 399
+ 51 14113
* 13 14114
+ 14009 270
+ 51 14116
* 7652 14117
= 14118 1
+ 13993 7257
+ 1 14120
+ 14121 14004
+ 14010 981
+ 5 14123
+ 14124 14013
= 14125 1
+ 14120 14004
+ 1 14127
+ 14123 14013
+ 5 14129
= 14130 8
+ 14123 1
+ 14010 7980
= 14132 14133
spec 14096 7257 14097
spec 14134 14004 14135
refl 14128
law 14137
subst 14131 14127 14006 14136 14138
+ 14124 1
+ 5 14132
= 14140 14141
spec 22 14120 14107
spec 14142 14004 14143
subst 14126 14128 14007 14139 14144
* 1 14114
* 5 14114
+ 14146 14147
* 5 14117
* 17 14117
+ 14149 14150
= 14151 1
+ 14121 14147
+ 14124 14150
= 14154 14140
= 14150 1
* 5 51
* 5 14113
+ 14157 14158
* 17 14116
+ 6537 14160
= 14161 1
+ 5 14158
+ 17 14160
= 14164 25
+ 14009 1
* 17 14166
+ 14011 70
= 14167 14168
* 112 8
+ 148 445
= 14170 14171
all 14172
spec 74 5 2621
spec 14173 13992 14174
spec 14169 399 14175
refl 14163
law 14177
subst 14165 14158 14003 14176 14178
+ 1 14160
= 14161 14180
refl 14159
law 14182
subst 14181 14157 5 9051 14183
subst 14162 14163 14004 14179 14184
* 17 243
+ 6537 70
= 14186 14187
spec 14173 51 14174
spec 14188 14113 14189
subst 14156 14159 14004 14185 14190
refl 14153
law 14192
subst 14155 14147 14004 14191 14193
+ 1 14150
= 14151 14195
= 14149 1
* 1 14113
+ 52 14198
* 5 14116
+ 14157 14200
= 14201 1
+ 1 14198
+ 5 14200
= 14204 8
* 5 14166
+ 14010 59
= 14206 14207
spec 74 1 2621
spec 73 13992 14209
spec 14208 399 14210
refl 14203
law 14212
subst 14205 14198 14120 14211 14213
+ 1 14200
= 14201 14215
spec 53 1 2621
refl 14199
law 14218
subst 14216 52 1 14217 14219
subst 14202 14203 14121 14214 14220
* 5 243
+ 14157 59
= 14222 14223
spec 73 51 14209
spec 14224 14113 14225
subst 14197 14199 14121 14221 14226
refl 14148
law 14228
subst 14196 14146 14121 14227 14229
subst 14152 14153 14122 14194 14230
* 7652 1
+ 59 70
= 14232 14233
spec 80 1 2621
spec 79 5 14235
spec 14234 14114 14236
subst 14119 14148 14122 14231 14237
subst 14119 14122 14007 14145 14238
* 13 12273
* 7652 12304
= 14241 14232
= 12304 1
+ 14113 51
+ 14116 51
= 14245 1
+ 51 399
+ 13992 14247
+ 14009 243
+ 51 14166
= 14249 14250
+ 14047 8
+ 14047 1
+ 5 14253
= 14252 14254
all 14255
spec 34 13992 2621
spec 14256 51 14257
spec 14251 399 14258
+ 13992 9366
+ 270 51
+ 14009 14261
= 14262 14166
+ 1 270
= 1899 14264
spec 15 399 2621
spec 14265 51 14266
refl 14260
law 14268
subst 14263 9366 14247 14267 14269
+ 14116 1
+ 14009 1899
= 14271 14272
+ 14047 5
+ 14274 1
= 14275 14252
all 14276
spec 23 13992 2621
spec 14277 399 14278
spec 14273 51 14279
subst 14246 14260 14248 14270 14280
subst 14246 14248 14114 14259 14281
s 14113
= 1 14245
+ 14113 0
s 14285
+ 14116 0
s 14287
= 14288 193
add0 14113
law 14290
refl 14286
law 14292
subst 14289 14285 14113 14291 14293
addS 14113 0
law 14295
subst 14246 14286 14283 14294 14296
refl 14244
law 14298
subst 14284 14244 14283 14297 14299
= 12304 193
= 12303 1
* 9352 399
* 14247 270
= 14304 1
+ 399 13992
spec 14265 13992 14266
+ 13662 13992
* 51 270
+ 14309 14009
+ 1 14009
= 14310 14311
spec 56 399 2621
refl 14308
law 14314
subst 14312 13662 399 14313 14315
* 14247 1
+ 55 4121
= 14317 14318
* 2670 1
+ 55 59
= 14320 14321
all 14322
spec 80 51 2621
spec 14323 127 14324
spec 14319 399 14325
subst 14305 14308 14306 14316 14326
subst 14305 14306 14113 14307 14327
= 12303 9109
= 729 1
= 1 9366
= 9366 1
+ 127 0
s 14333
= 8976 193
add0 127
law 14336
refl 14334
law 14338
subst 14335 14333 127 14337 14339
addS 127 0
law 14341
subst 14332 14334 316 14340 14342
refl 9364
law 14344
subst 14331 9364 316 14343 14345
subst 14330 9364 9352 9369 14346
refl 12272
law 14348
subst 14329 316 9352 14347 14349
subst 14302 14303 14113 14328 14350
refl 12273
law 14352
subst 14301 12272 14113 14351 14353
subst 14243 14283 14244 14300 14354
subst 14243 14244 14114 14282 14355
refl 14240
law 14357
subst 14242 12273 14114 14356 14358
= 13971 12309
spec 2674 1 2675
refl 13967
law 14362
subst 14360 8 13 14361 14363
subst 14112 14240 14115 14359 14364
subst 14112 14115 14007 14239 14365
refl 13968
law 14367
subst 14111 13967 14007 14366 14368
subst 14002 14008 14000 14110 14369
subst 14001 13968 14000 14370 14368
+ 13997 14121
+ 9809 127
+ 14011 14373
+ 17 14374
+ 14375 14124
= 14376 1
+ 7257 13996
+ 13993 14378
+ 1 14379
+ 5 14380
+ 981 14374
+ 14010 14382
+ 5 14383
+ 17 14384
= 14385 1
+ 5 14379
+ 1 14387
+ 17 14383
+ 5 14389
= 14390 8
= 14389 1
+ 5 14378
+ 13993 14393
+ 17 14382
+ 14010 14395
= 14396 14029
+ 17 7980
+ 981 25
= 14398 14399
+ 5 113
= 14063 14401
all 14402
spec 34 5 2621
spec 14403 7257 14404
spec 14400 13996 14405
refl 14394
law 14407
subst 14397 14393 13998 14406 14408
+ 17 14029
+ 14010 25
= 14410 14411
spec 14403 13993 14404
spec 14412 14378 14413
subst 14392 14394 13999 14409 14414
refl 14388
law 14416
subst 14391 14387 13999 14415 14417
spec 14403 1 14404
spec 32 14379 14419
subst 14386 14388 14000 14418 14420
+ 13996 14121
+ 5 14422
+ 14374 14124
+ 17 14424
= 14425 25
= 14424 1
+ 7257 13995
+ 13993 14428
+ 1 14429
+ 13994 14430
+ 981 14373
+ 14010 14432
+ 5 14433
+ 14011 14434
= 14435 1
+ 13994 14429
+ 1 14437
+ 14011 14433
+ 5 14439
= 14440 8
= 14439 1
+ 13994 14428
+ 13993 14443
+ 14011 14432
+ 14010 14445
= 14446 14029
+ 14011 7980
+ 14011 1
+ 981 14449
= 14448 14450
+ 14048 1
+ 5 14452
= 14051 14453
all 14454
spec 34 13994 2621
spec 14455 7257 14456
spec 14451 13995 14457
refl 14444
law 14459
subst 14447 14443 14378 14458 14460
+ 14011 14029
+ 14010 14449
= 14462 14463
spec 14455 13993 14456
spec 14464 14428 14465
subst 14442 14444 14379 14461 14466
refl 14438
law 14468
subst 14441 14437 14379 14467 14469
+ 14011 8
+ 5 14449
= 14471 14472
spec 14455 1 14456
spec 14473 14429 14474
subst 14436 14438 14380 14470 14475
+ 13995 14121
+ 13994 14477
+ 14373 14124
+ 14011 14479
= 14480 14449
= 14479 1
+ 7257 112
+ 13993 14483
+ 1 14484
+ 400 14485
+ 981 127
+ 14010 14487
+ 5 14488
+ 9809 14489
= 14490 1
+ 400 14484
+ 1 14492
+ 9809 14488
+ 5 14494
= 14495 8
= 14494 1
+ 400 14483
+ 13993 14498
+ 9809 14487
+ 14010 14500
= 14501 14029
+ 9809 7980
+ 981 14044
= 14503 14504
+ 10543 8
+ 10543 1
+ 5 14507
= 14506 14508
all 14509
spec 34 400 2621
spec 14510 7257 14511
spec 14505 112 14512
refl 14499
law 14514
subst 14502 14498 14428 14513 14515
+ 9809 14029
+ 14010 14044
= 14517 14518
spec 14510 13993 14511
spec 14519 14483 14520
subst 14497 14499 14429 14516 14521
refl 14493
law 14523
subst 14496 14492 14429 14522 14524
+ 9809 8
+ 5 14044
= 14526 14527
spec 14510 1 14511
spec 14528 14484 14529
subst 14491 14493 14430 14525 14530
+ 112 14121
+ 400 14532
+ 127 14124
+ 9809 14534
= 14535 14044
= 14534 1
+ 112 14120
+ 1 14538
+ 127 14123
+ 5 14540
= 14541 8
= 14540 1
+ 112 7257
+ 13993 14544
+ 127 981
+ 14010 14546
= 14547 14029
= 128 7190
spec 15 112 2621
spec 14549 7257 14550
refl 14545
law 14552
subst 14548 14544 14483 14551 14553
+ 127 14029
+ 14010 128
= 14555 14556
+ 399 8
+ 5 1283
= 14558 14559
all 14560
spec 34 112 2621
spec 14561 13993 14562
spec 14557 7257 14563
subst 14543 14545 14484 14554 14564
refl 14539
law 14566
subst 14542 14538 14484 14565 14567
spec 14561 1 14562
spec 9359 14120 14569
subst 14537 14539 14485 14568 14570
refl 14533
law 14572
subst 14536 14532 14485 14571 14573
+ 14373 1
+ 9809 128
= 14575 14576
+ 10543 5
+ 14578 1
= 14579 14506
all 14580
spec 23 400 2621
spec 14581 112 14582
spec 14577 14121 14583
subst 14482 14533 14486 14574 14584
subst 14482 14486 14430 14531 14585
refl 14478
law 14587
subst 14481 14477 14430 14586 14588
+ 14374 1
+ 14011 14575
= 14590 14591
spec 14053 13995 14054
spec 14592 14121 14593
subst 14427 14478 14431 14589 14594
subst 14427 14431 14380 14476 14595
refl 14423
law 14597
subst 14426 14422 14380 14596 14598
+ 14375 1
+ 17 14590
= 14600 14601
spec 14065 13996 14066
spec 14602 14121 14603
subst 14377 14423 14381 14599 14604
subst 14377 14381 14000 14421 14605
+ 13997 12839
+ 14375 13984
= 14608 14600
= 13984 1
* 14114 1
* 14117 5
= 14612 1
* 14113 1
+ 55 14614
* 14116 5
+ 255 14616
= 14617 1
+ 1 14614
+ 5 14616
= 14620 8
= 14616 1
* 13992 1
+ 14623 4121
* 14009 5
+ 14625 3987
= 14626 1
+ 13993 4121
+ 14010 3987
= 14629 14029
* 270 1
= 14631 9109
spec 66 399 2621
spec 14632 1 14633
refl 14628
law 14635
subst 14630 4121 7257 14634 14636
+ 1 3987
= 14626 14638
= 14625 1
* 127 7257
* 399 981
= 14642 1
* 8480 399
* 400 1
* 5 4121
= 14645 14646
spec 85 127 9238
spec 14647 399 14648
* 6557 399
* 6204 270
= 14651 9109
= 4121 7257
spec 66 127 2621
spec 14653 1 14654
refl 14650
law 14656
subst 14652 6557 8480 14655 14657
= 1 14651
* 3987 1
* 270 59
= 14660 14661
all 14662
spec 86 127 2621
spec 14663 1 14664
spec 9254 399 14665
subst 14659 14650 14641 14666 14657
subst 14643 14650 14644 14658 14667
subst 14643 14644 13993 14649 14668
* 127 4121
* 399 3987
= 14671 4121
refl 14670
law 14673
subst 14672 4121 7257 14634 14674
* 14009 1
* 399 14631
= 14676 14677
spec 14663 399 14664
spec 14678 1 14679
subst 14640 14670 14641 14675 14680
subst 14640 14641 13993 14669 14681
refl 14624
law 14683
subst 14639 14623 13993 14682 14684
subst 14627 14628 14120 14637 14685
* 14116 1
+ 14676 14631
= 14687 14688
* 14274 1
* 14047 1
+ 14691 59
= 14690 14692
all 14693
spec 80 13992 2621
spec 14694 399 14695
spec 14689 1 14696
subst 14622 14624 14120 14686 14697
refl 14619
law 14699
subst 14621 14614 14120 14698 14700
+ 1 14616
= 14617 14702
refl 14615
law 14704
subst 14703 55 1 7942 14705
subst 14618 14619 14121 14701 14706
* 14117 1
+ 55 14687
= 14708 14709
spec 14323 14113 14324
spec 14710 1 14711
subst 14613 14615 14121 14707 14712
= 13984 64
subst 14714 12273 14114 14356 13987
subst 14610 14611 14121 14713 14715
refl 14607
law 14717
subst 14609 12839 14121 14716 14718
+ 1 13984
= 13990 14720
= 13981 1
= 13981 7190
= 13980 1
= 13980 70
refl 13974
law 14726
subst 14725 12273 14114 14356 14727
subst 14724 14147 14004 14191 14728
refl 13975
law 14730
subst 14723 13974 14004 14729 14731
subst 14722 14032 13997 14069 14732
+ 13975 12839
refl 14734
law 14735
subst 14721 13975 13997 14733 14736
subst 13991 14607 14372 14719 14737
subst 13991 14372 14000 14606 14738
subst 13991 14000 13968 14371 14739
subst 13983 12839 17 13989 14740
subst 13973 13975 270 13979 14741
mp 13969 13970 14742
intro 14743
mp 13966 2621 14744
intro 14745
gen 14746
mp 13960 2621 14747
intro 14748
dne 14749
mp 13957 2621 14750
intro 14751
gen 14752
mp 636 13952 14753
intro 14754
dne 14755
mp 650 13946 14756
intro 14757
intro 14758
intro 14759
gen 14760
gen 14761
gen 14762
gen 14763
gen 14764
mp 660 13939 14765
intro 14766
* 318 1511
+ 112 14768
= 14769 1
* 1 1662
* 1 6427
* 112 112
* 17 14773
* 1 14774
+ 17 6427
+ 5 14776
+ 14775 14777
+ 14772 14778
+ 14771 14779
+ 64 14780
* 5 1511
+ 14782 112
* 14783 316
+ 14784 17
= 1 14785
= 14785 1
+ 14775 14776
+ 14772 14788
+ 14771 14789
+ 64 14790
+ 14791 5
* 5 10682
* 5 7943
* 127 127
* 112 14795
* 5 14796
+ 112 7943
+ 14797 14798
+ 14794 14799
+ 14793 14800
+ 6415 14801
+ 14802 17
= 14803 1
+ 14790 5
+ 64 14805
+ 14801 17
+ 6415 14807
= 14808 6426
= 14807 1
+ 14789 5
+ 14771 14811
+ 14800 17
+ 14793 14813
+ 14793 1
= 14814 14815
= 14813 1
+ 14788 5
+ 14772 14818
+ 14799 17
+ 14794 14820
+ 14794 1
= 14821 14822
= 14820 1
+ 14776 5
+ 14775 14825
+ 14798 17
+ 14797 14827
+ 14797 1
= 14828 14829
= 14827 1
+ 5 6427
+ 17 14832
+ 112 25
+ 17 113
= 14834 14835
spec 9360 5 9361
spec 14836 6427 14837
+ 6427 5
+ 17 14839
+ 7943 17
+ 112 14841
= 14842 113
+ 7943 1
+ 1 7943
= 14844 14845
spec 15 6427 2621
spec 14846 5 14847
refl 14840
law 14849
subst 14843 14839 14832 14848 14850
+ 14798 1
+ 112 14844
= 14852 14853
spec 9377 6427 9378
spec 14854 5 14855
subst 14831 14840 14833 14851 14856
subst 14831 14833 14777 14838 14857
refl 14826
law 14859
subst 14830 14825 14777 14858 14860
+ 14799 1
+ 14797 14852
= 14862 14863
* 399 399
* 127 14865
* 17 14866
+ 14867 5
+ 14868 1
+ 14867 8
= 14869 14870
all 14871
spec 23 14775 2621
spec 14872 14776 14873
spec 14864 5 14874
subst 14824 14826 14778 14861 14875
refl 14819
law 14877
subst 14823 14818 14778 14876 14878
+ 14800 1
+ 14794 14862
= 14880 14881
* 17 13992
+ 14883 5
+ 14884 1
+ 14883 8
= 14885 14886
all 14887
spec 23 14772 2621
spec 14888 14788 14889
spec 14882 5 14890
subst 14817 14819 14779 14879 14891
refl 14812
law 14893
subst 14816 14811 14779 14892 14894
+ 14801 1
+ 14793 14880
= 14896 14897
* 17 941
+ 14899 5
+ 14900 1
+ 14899 8
= 14901 14902
all 14903
spec 23 14771 2621
spec 14904 14789 14905
spec 14898 5 14906
subst 14810 14812 14780 14895 14907
refl 14806
law 14909
subst 14809 14805 14780 14908 14910
+ 14802 1
+ 6415 14896
= 14912 14913
+ 14839 1
+ 6427 8
= 14915 14916
all 14917
spec 23 64 2621
spec 14918 14790 14919
spec 14914 5 14920
subst 14804 14806 14781 14911 14921
= 14785 42
= 14784 1
+ 14772 17
+ 64 14925
* 14926 9303
+ 14794 112
+ 6415 14928
* 14929 9352
= 14930 1
+ 64 14771
+ 14932 14789
+ 6415 14793
+ 14934 1
+ 6415 14815
= 14935 14936
spec 14918 14771 14919
spec 14937 14789 14938
* 64 9303
* 14925 9303
+ 14940 14941
* 6415 9352
* 14928 9352
+ 14943 14944
= 14945 1
+ 14932 14941
+ 14934 14944
= 14948 14935
= 14944 1
+ 14772 14775
+ 14951 14776
+ 14794 14797
+ 14953 1
+ 14794 14829
= 14954 14955
spec 14888 14775 14889
spec 14956 14776 14957
* 14772 9303
* 17 9303
+ 14959 14960
* 14794 9352
* 112 9352
+ 14962 14963
= 14964 1
+ 14951 14960
+ 14953 14963
= 14967 14954
= 14963 1
+ 6537 6427
+ 6539 7943
= 14971 14845
refl 14970
law 14973
subst 14972 6537 17 6548 14974
spec 6555 112 6562
subst 14969 14970 14776 14975 14976
refl 14966
law 14978
subst 14968 14960 14776 14977 14979
+ 1 14963
= 14964 14981
= 14962 1
* 14772 51
* 14772 112
+ 14984 14985
* 14794 51
* 14794 127
+ 14987 14988
= 14989 1
+ 14772 14985
+ 14794 14988
= 14992 14822
= 14988 1
* 6427 112
* 1 14995
* 7943 127
* 5 14997
= 14998 59
* 7943 1
* 112 6557
= 15000 15001
all 9251
spec 86 17 2621
spec 15003 112 15004
spec 15002 112 15005
refl 14996
law 15007
subst 14999 14995 14774 15006 15008
* 14794 1
* 5 15000
= 15010 15011
spec 85 6427 9238
spec 15012 112 15013
subst 14994 14996 14775 15009 15014
refl 14991
law 15016
subst 14993 14985 14775 15015 15017
+ 1 14988
= 14989 15019
spec 53 14772 2621
refl 14986
law 15022
subst 15020 14984 14772 15021 15023
subst 14990 14991 14951 15018 15024
* 14794 243
+ 14987 15010
= 15026 15027
* 14883 8
* 14883 5
* 14883 1
+ 15030 15031
= 15029 15032
all 15033
spec 74 14772 2621
spec 15034 51 15035
spec 15028 112 15036
subst 14983 14986 14951 15025 15037
refl 14961
law 15039
subst 14982 14959 14951 15038 15040
subst 14965 14966 14952 14980 15041
* 14928 1
+ 15010 445
= 15043 15044
* 14884 1
+ 15031 59
= 15046 15047
all 15048
spec 80 14772 2621
spec 15049 17 15050
spec 15045 9303 15051
subst 14950 14961 14952 15042 15052
subst 14950 14952 14789 14958 15053
refl 14947
law 15055
subst 14949 14941 14789 15054 15056
+ 1 14944
= 14945 15058
= 14943 1
* 64 51
* 64 112
+ 15061 15062
* 6415 51
* 6415 127
+ 15064 15065
= 15066 1
+ 64 15062
+ 6415 15065
= 15069 6426
* 6415 1
* 5 70
= 15071 15072
spec 85 5 9238
spec 15073 112 15074
refl 15068
law 15076
subst 15070 15062 14771 15075 15077
+ 1 15065
= 15066 15079
spec 53 64 2621
refl 15063
law 15082
subst 15080 15061 64 15081 15083
subst 15067 15068 14932 15078 15084
* 6415 243
+ 15064 15071
= 15086 15087
* 6427 8
* 6427 5
* 6427 1
+ 15090 15091
= 15089 15092
all 15093
spec 74 64 2621
spec 15094 51 15095
spec 15088 112 15096
subst 15060 15063 14932 15085 15097
refl 14942
law 15099
subst 15059 14940 14932 15098 15100
subst 14946 14947 14933 15057 15101
* 14929 1
+ 15071 15043
= 15103 15104
* 14839 1
+ 15091 59
= 15106 15107
all 15108
spec 80 64 2621
spec 15109 14925 15110
spec 15105 9303 15111
subst 14931 14942 14933 15102 15112
subst 14931 14933 14791 14939 15113
* 14926 314
* 14929 316
= 15116 15103
spec 14549 51 14550
= 1 9364
= 9364 1
= 14334 193
add0 112
law 15122
refl 9332
law 15124
subst 15121 9083 112 15123 15125
addS 112 0
law 15127
subst 15120 9332 314 15126 15128
refl 9329
law 15130
subst 15119 9329 314 15129 15131
subst 6409 9329 9303 15118 15132
refl 15115
law 15134
subst 15117 314 9303 15133 15135
* 1 316
= 14784 15137
= 14783 1
+ 64 14772
+ 15140 17
+ 6415 14794
+ 15142 1
+ 6415 14822
= 15143 15144
spec 14918 14772 14919
spec 15145 17 15146
= 14783 6533
= 14782 1
* 1 14832
* 5 25
+ 6415 59
= 15151 15152
spec 73 5 14209
spec 15153 6427 15154
= 14782 59
= 1511 1
= 1511 42
spec 9242 17 9243
refl 616
law 15160
subst 15158 528 6427 15159 15161
subst 15157 14839 14832 14848 15162
refl 619
law 15164
subst 15156 616 14832 15163 15165
subst 15149 15150 15140 15155 15166
refl 620
law 15168
subst 15148 619 15140 15167 15169
subst 15139 15141 14926 15147 15170
refl 621
law 15172
subst 15138 620 14926 15171 15173
subst 14924 15115 14927 15136 15174
subst 14924 14927 14791 15114 15175
refl 622
law 15177
subst 14923 621 14791 15176 15178
subst 14787 14792 14781 14922 15179
subst 14786 622 14781 15180 15178
+ 14775 14832
+ 14772 15182
+ 14771 15183
+ 64 15184
+ 17 15185
+ 17 7943
+ 14797 15187
+ 14794 15188
+ 14793 15189
+ 6415 15190
+ 112 15191
= 15192 1
+ 17 15184
+ 64 15194
+ 112 15190
+ 6415 15196
= 15197 6426
= 15196 1
+ 17 15183
+ 14771 15200
+ 112 15189
+ 14793 15202
= 15203 14815
= 15202 1
+ 17 15182
+ 14772 15206
+ 112 15188
+ 14794 15208
= 15209 14822
= 15208 1
+ 14775 14833
+ 112 15187
+ 14797 15213
= 15214 14829
refl 15212
law 15216
subst 15215 14833 14777 14838 15217
+ 112 14829
+ 14797 113
= 15219 15220
spec 9360 14775 9361
spec 15221 14832 15222
subst 15211 15212 14778 15218 15223
refl 15207
law 15225
subst 15210 15206 14778 15224 15226
+ 112 14822
+ 14794 113
= 15228 15229
spec 9360 14772 9361
spec 15230 15182 15231
subst 15205 15207 14779 15227 15232
refl 15201
law 15234
subst 15204 15200 14779 15233 15235
+ 112 14815
+ 14793 113
= 15237 15238
spec 9360 14771 9361
spec 15239 15183 15240
subst 15199 15201 14780 15236 15241
refl 15195
law 15243
subst 15198 15194 14780 15242 15244
+ 112 6426
+ 6415 113
= 15246 15247
spec 9360 64 9361
spec 15248 15184 15249
subst 15193 15195 14781 15245 15250
= 14769 113
= 14768 1
+ 1 1086
+ 51 15254
* 15255 14832
+ 5 348
+ 51 15257
* 15258 15187
= 15259 1
+ 14771 14951
+ 64 15261
+ 14832 15262
+ 14793 14953
+ 6415 15264
+ 15187 15265
= 15266 1
+ 14775 6427
+ 14772 15268
+ 14771 15269
+ 64 15270
+ 5 15271
+ 14797 7943
+ 14794 15273
+ 14793 15274
+ 6415 15275
+ 17 15276
= 15277 1
+ 5 15270
+ 64 15279
+ 17 15275
+ 6415 15281
= 15282 6426
= 15281 1
+ 5 15269
+ 14771 15285
+ 17 15274
+ 14793 15287
= 15288 14815
= 15287 1
+ 5 15268
+ 14772 15291
+ 17 15273
+ 14794 15293
= 15294 14822
+ 17 14829
+ 14797 25
= 15296 15297
spec 14403 14775 14404
spec 15298 6427 15299
refl 15292
law 15301
subst 15295 15291 15182 15300 15302
+ 17 14822
+ 14794 25
= 15304 15305
spec 14403 14772 14404
spec 15306 15268 15307
subst 15290 15292 15183 15303 15308
refl 15286
law 15310
subst 15289 15285 15183 15309 15311
+ 17 14815
+ 14793 25
= 15313 15314
spec 14403 14771 14404
spec 15315 15269 15316
subst 15284 15286 15184 15312 15317
refl 15280
law 15319
subst 15283 15279 15184 15318 15320
+ 17 6426
+ 6415 25
= 15322 15323
spec 14403 64 14404
spec 15324 15270 15325
subst 15278 15280 15185 15321 15326
+ 6427 15262
+ 5 15328
+ 7943 15265
+ 17 15330
= 15331 25
= 15330 1
+ 6427 15261
+ 64 15334
+ 7943 15264
+ 6415 15336
= 15337 6426
= 15336 1
+ 6427 14951
+ 14771 15340
+ 7943 14953
+ 14793 15342
= 15343 14815
= 15342 1
+ 6427 14775
+ 14772 15346
+ 7943 14797
+ 14794 15348
= 15349 14822
spec 14846 14775 14847
refl 15347
law 15352
subst 15350 15346 15268 15351 15353
+ 7943 14822
+ 14794 14844
= 15355 15356
+ 13992 8
+ 13992 1
+ 5 15359
= 15358 15360
all 15361
spec 34 6427 2621
spec 15362 14772 15363
spec 15357 14775 15364
subst 15345 15347 15269 15354 15365
refl 15341
law 15367
subst 15344 15340 15269 15366 15368
+ 7943 14815
+ 14793 14844
= 15370 15371
spec 15362 14771 15363
spec 15372 14951 15373
subst 15339 15341 15270 15369 15374
refl 15335
law 15376
subst 15338 15334 15270 15375 15377
+ 7943 6426
+ 6415 14844
= 15379 15380
spec 15362 64 15363
spec 15381 15261 15382
subst 15333 15335 15271 15378 15383
refl 15329
law 15385
subst 15332 15328 15271 15384 15386
+ 15187 1
+ 17 14844
= 15388 15389
spec 14065 6427 14066
spec 15390 15262 15391
subst 15267 15329 15272 15387 15392
subst 15267 15272 15185 15327 15393
* 51 14832
* 15254 14832
+ 15395 15396
* 51 15187
* 15257 15187
+ 15398 15399
= 15400 1
+ 14832 15396
+ 15187 15399
= 15403 15388
= 15399 1
+ 14771 14775
+ 15140 15406
+ 14793 14797
+ 15142 15408
= 15409 1
+ 14772 15406
+ 64 15411
+ 14794 15408
+ 6415 15413
= 15414 6426
+ 14794 14815
+ 14793 14822
= 15416 15417
+ 14883 1
+ 5 15419
= 14886 15420
all 15421
spec 34 14772 2621
spec 15422 14771 15423
spec 15418 14775 15424
refl 15412
law 15426
subst 15415 15411 15261 15425 15427
spec 15145 15406 15146
subst 15410 15412 15262 15428 15429
* 1086 14832
+ 15150 15431
* 5 15187
* 348 15187
+ 15433 15434
= 15435 1
+ 15140 15431
+ 15142 15434
= 15438 15143
= 15434 1
* 1086 5
* 1086 6427
+ 15441 15442
* 348 17
* 348 7943
+ 15444 15445
= 15446 1
+ 14771 15442
+ 14793 15445
= 15449 14815
= 15445 1
* 112 6427
* 1 15452
* 127 7943
* 5 15454
= 15455 59
= 15454 1
* 528 112
* 1510 127
= 15459 8480
refl 15458
law 15461
subst 15460 528 6427 15159 15462
= 1 15459
* 1510 1
* 127 445
= 15465 15466
spec 9255 17 9256
spec 15467 112 15468
subst 15464 15458 15452 15469 15462
subst 15457 15458 14995 15463 15470
subst 15457 14995 14774 15006 15471
refl 15453
law 15473
subst 15456 15452 14774 15472 15474
spec 9237 6427 9239
subst 15451 15453 14775 15475 15476
refl 15448
law 15478
subst 15450 15442 14775 15477 15479
+ 1 15445
= 15446 15481
= 15444 1
* 1 148
* 5 146
= 15485 59
spec 9242 5 9243
refl 15484
law 15488
subst 15486 148 1662 15487 15489
spec 9237 5 9239
subst 15483 15484 14771 15490 15491
refl 15443
law 15493
subst 15482 15441 14771 15492 15494
subst 15447 15448 15406 15480 15495
* 348 25
+ 15444 9235
= 15497 15498
* 17 399
* 15500 8
* 15500 5
* 15500 1
+ 15502 15503
= 15501 15504
all 15505
spec 74 1086 2621
spec 15506 5 15507
spec 15499 6427 15508
subst 15440 15443 15406 15496 15509
refl 15437
law 15511
subst 15439 15431 15406 15510 15512
+ 1 15434
= 15435 15514
refl 15432
law 15516
subst 15515 15150 15140 15155 15517
subst 15436 15437 15407 15513 15518
* 15257 1
+ 59 9235
= 15520 15521
spec 79 1086 14235
spec 15522 14832 15523
subst 15405 15432 15407 15519 15524
subst 15405 15407 15262 15430 15525
refl 15402
law 15527
subst 15404 15396 15262 15526 15528
+ 1 15399
= 15400 15530
= 15398 1
* 51 6427
+ 255 15533
* 51 7943
+ 10005 15535
= 15536 1
+ 5 15533
+ 17 15535
= 15539 25
spec 56 6427 2621
refl 15538
law 15542
subst 15540 15533 6427 15541 15543
+ 1 15535
= 15536 15545
spec 56 5 2621
refl 15534
law 15548
subst 15546 255 5 15547 15549
subst 15537 15538 14832 15544 15550
* 51 25
+ 10005 55
= 15552 15553
* 51 8
+ 255 55
= 15555 15556
all 15557
spec 74 51 2621
spec 15558 5 15559
spec 15554 6427 15560
subst 15532 15534 14832 15551 15561
refl 15397
law 15563
subst 15531 15395 14832 15562 15564
subst 15401 15402 15263 15529 15565
* 15258 1
+ 55 15520
= 15567 15568
spec 14323 15254 14324
spec 15569 14832 15570
subst 15260 15397 15263 15566 15571
subst 15260 15263 15185 15394 15572
* 15255 616
* 15258 1511
= 15575 15567
refl 15574
law 15577
subst 15576 616 14832 15163 15578
* 1 1511
= 14768 15580
= 318 1
+ 15254 51
+ 15257 51
= 15584 1
+ 51 1086
+ 1 15586
+ 5 243
+ 51 8
= 15588 15589
spec 34 1 2621
spec 33 51 15591
spec 15590 1086 15592
+ 1086 51
+ 1 15594
+ 348 51
+ 5 15596
= 15597 8
+ 348 1
+ 1 348
= 15599 15600
spec 15 1086 2621
spec 15601 51 15602
refl 15595
law 15604
subst 15598 15594 15586 15603 15605
+ 15257 1
+ 5 15599
= 15607 15608
spec 22 1086 14107
spec 15609 51 15610
subst 15585 15595 15587 15606 15611
subst 15585 15587 15255 15593 15612
s 15254
= 1 15584
+ 15254 0
s 15616
+ 15257 0
s 15618
= 15619 193
add0 15254
law 15621
refl 15617
law 15623
subst 15620 15616 15254 15622 15624
addS 15254 0
law 15626
subst 15585 15617 15614 15625 15627
refl 15583
law 15629
subst 15615 15583 15614 15628 15630
= 318 193
= 317 1
* 9303 1
* 9352 5
= 15635 1
+ 55 445
+ 255 1520
= 15638 1
+ 1 445
+ 5 1520
= 15641 8
refl 15640
law 15643
subst 15642 445 1086 9244 15644
+ 1 1520
= 15638 15646
refl 15637
law 15648
subst 15647 55 1 7942 15649
subst 15639 15640 15254 15645 15650
* 9352 1
+ 55 6557
= 15652 15653
spec 14323 112 14324
spec 15654 1 15655
subst 15636 15637 15254 15651 15656
= 317 64
refl 483
law 15659
subst 15658 314 9303 15133 15660
subst 15633 15634 15254 15657 15661
refl 615
law 15663
subst 15632 483 15254 15662 15664
subst 15582 15614 15583 15631 15665
subst 15582 15583 15255 15613 15666
refl 617
law 15668
subst 15581 615 15255 15667 15669
subst 15253 15574 15256 15579 15670
subst 15253 15256 15185 15573 15671
refl 618
law 15673
subst 15252 617 15185 15672 15674
subst 14770 15186 14781 15251 15675
subst 14770 14781 622 15181 15676
gen 15677
gen 15678
gen 15679
gen 15680
mp 627 14767 15681
intro 15682
imp 594 13553
all 15684
imp 15685 89
all 15686
imp 15687 89
imp 204 15688
all 15689
spec 15689 1 2621
spec 92 1 2621
mp 92 15691 15692
intro 15693
imp 482 13553
all 15695
imp 15696 89
all 15697
imp 15698 89
imp 233 15699
imp 15689 15700
all 15701
= 7 0
imp 15703 89
all 15704
imp 15705 89
imp 15706 605
all 15707
imp 15708 89
all 15709
imp 15710 89
imp 97 15711
ind 15689
s 7084
* 15714 1
* 276 0
s 15716
= 15715 15717
imp 15718 89
all 15719
imp 15720 89
imp 15706 15721
all 15722
spec 15709 0 2621
spec 181 1 2621
imp 97 186
imp 398 15726
imp 108 6341
imp 1365 15728
all 15729
spec 125 193 2621
spec 15730 0 15731
spec 15727 1 15732
mp 15706 15733 2621
mp 97 15734 4861
mp 180 15725 15735
intro 15736
dne 15737
intro 15738
gen 15739
mp 15723 15724 15740
intro 15741
intro 15742
mp 15712 15713 15743
spec 12798 5 12799
mp 102 15745 12801
mp 233 15746 2621
mp 204 2621 15747
* 12304 17
s 15749
= 13563 15750
imp 15751 89
all 15752
imp 15753 89
imp 7441 15754
all 15755
imp 15756 89
all 15757
imp 15758 89
* 555 5
= 15760 13740
imp 15761 89
all 15762
imp 15763 89
imp 15764 89
all 15765
* 684 5
= 15767 13751
imp 15768 89
all 15769
imp 15770 89
imp 15771 89
all 15772
imp 15773 89
imp 1543 15774
imp 4589 15775
imp 12302 15776
imp 1269 15777
imp 2030 12348
imp 379 15779
all 15780
* 831 5
s 13776
= 15782 15783
imp 15784 89
all 15785
imp 15786 89
imp 15787 89
all 15788
imp 15789 89
imp 233 15790
imp 4165 15791
imp 15781 15792
imp 1932 15793
all 15794
= 59 290
imp 15796 89
all 15797
imp 15798 89
imp 543 15799
imp 379 15800
all 15801
* 863 5
* 11598 1
s 15804
= 15803 15805
imp 15806 89
all 15807
imp 15808 89
imp 15809 89
all 15810
imp 15811 89
imp 233 15812
imp 219 15813
imp 15802 15814
imp 1858 15815
all 15816
all 15817
spec 571 112 2621
spec 15818 17 15819
spec 15795 17 15820
spec 15778 5 15821
mp 539 15822 2621
mp 550 15823 2621
mp 4931 15824 4966
mp 885 15825 2621
* 13879 17
s 15827
= 13907 15828
imp 15829 89
all 15830
imp 15831 89
imp 7456 15832
all 15833
imp 15834 89
all 15835
imp 15836 89
= 7 933
imp 15838 89
all 15839
imp 15840 89
* 12549 1
* 12580 17
s 15843
= 15842 15844
imp 15845 89
all 15846
imp 15847 89
imp 15841 15848
all 15849
imp 15850 89
all 15851
imp 15852 89
* 127 15828
+ 15854 17
* 13879 15855
s 15856
= 13907 15857
imp 15858 89
all 15859
imp 15860 89
imp 7456 15861
all 15862
* 17 13740
+ 15864 1
spec 15851 15865 2621
* 863 1
= 15867 5
imp 15868 89
all 15869
imp 15870 89
s 13984
* 13612 15872
* 112 15872
+ 15874 5
* 12304 15875
s 15876
= 1 15857
* 13879 1
s 15879
* 127 15880
+ 15881 1
* 13879 15882
s 15883
* 13881 15880
= 15884 15885
* 12580 1
s 15887
* 5 15888
+ 15889 1
* 12580 15890
s 15891
* 12580 5
s 15893
* 15894 15888
= 15892 15895
all 15896
spec 582 12304 2621
spec 15897 112 15898
spec 15886 5 15899
refl 15877
law 15901
subst 15878 15877 15873 15900 15902
imp 6740 89
* 13881 15828
= 13907 15905
imp 15906 89
all 15907
imp 15908 89
* 12580 399
s 15910
= 15867 15911
imp 15912 89
all 15913
imp 15914 89
* 15911 5
= 15867 15916
imp 15917 89
all 15918
imp 15919 89
imp 15915 15920
= 13831 17
imp 15922 89
all 15923
imp 15924 89
= 13831 69
imp 15926 89
all 15927
imp 15928 89
imp 15925 15929
all 15930
* 193 270
s 15932
spec 456 15933 2621
spec 15931 13612 15934
spec 15921 15872 15935
= 15842 15911
imp 15937 89
all 15938
imp 15939 89
imp 1776 15940
spec 15941 1 2621
spec 210 1 2621
spec 209 127 15943
spec 459 1 2621
spec 458 127 15945
mp 7456 15946 2621
mp 1339 15944 15947
mp 15904 15948 2621
mp 1519 15942 15949
mp 13911 15936 15950
mp 15909 2621 15951
intro 15952
* 12580 112
s 15954
* 15911 15955
= 15842 15956
imp 15957 89
all 15958
imp 15959 89
subst 5076 1 127 2621 5078
* 933 290
s 15962
* 15963 1
= 15964 5
imp 15965 89
all 15966
imp 15967 89
* 15872 13612
= 1 15905
* 13881 1
* 1 13881
= 15971 15972
spec 66 13612 2621
spec 15973 15872 15974
refl 15873
law 15976
subst 15970 15873 15969 15975 15977
* 11568 1
= 15979 15828
imp 15980 89
all 15981
imp 15982 89
= 15964 15955
imp 15984 89
all 15985
imp 15986 89
* 15955 5
= 15964 15988
imp 15989 89
all 15990
imp 15991 89
imp 15987 15992
* 1741 868
s 15994
* 15995 1
= 15996 17
imp 15997 89
all 15998
imp 15999 89
= 15996 69
imp 16001 89
all 16002
imp 16003 89
imp 16000 16004
all 16005
spec 456 11539 2621
spec 16006 15872 16007
spec 15993 13612 16008
* 11539 17
= 16010 15872
spec 15981 17 2621
mp 16011 16012 2621
intro 16013
mp 15983 16009 16014
subst 15968 15969 15873 15978 16015
subst 15960 127 1 15961 16016
mp 15909 2621 16017
intro 16018
mp 15904 15953 16019
intro 16020
dne 16021
subst 15871 15873 15877 15903 16022
intro 16023
gen 16024
mp 15863 15866 16025
intro 16026
mp 15853 2621 16027
intro 16028
gen 16029
mp 15763 2621 16030
intro 16031
dne 16032
mp 15837 2621 16033
intro 16034
gen 16035
mp 15766 15826 16036
intro 16037
dne 16038
mp 15759 2621 16039
intro 16040
gen 16041
mp 15687 15748 16042
intro 16043
dne 16044
intro 16045
intro 16046
gen 16047
mp 15702 15744 16048
mp 15690 15694 16049
intro 16050
intro 16051
gen 16052
gen 16053
mp 614 15683 16054
intro 16055
s 148
* 17 16057
+ 16058 5
* 112 16059
s 16060
= 16061 1
* 17 17
* 5 16063
* 1 16064
+ 6896 6415
+ 16065 16066
+ 51 16067
s 528
* 16069 16057
= 1 16070
= 16070 1
+ 51 6415
+ 51 6896
* 16073 16074
+ 51 6427
+ 51 1662
* 16076 16077
= 16078 1
+ 16065 6415
+ 16074 16080
* 5 14774
+ 16082 6427
+ 16077 16083
= 16084 1
+ 6896 16080
+ 51 16086
+ 1662 16083
+ 51 16088
= 16089 243
+ 16082 1
+ 1662 16091
+ 1662 1
+ 16082 16093
= 16092 16094
+ 10682 8
+ 10682 1
+ 5 16097
= 16096 16098
all 16099
spec 34 6896 2621
spec 16100 16065 16101
spec 16095 6415 16102
refl 16087
law 16104
subst 16090 16086 16067 16103 16105
+ 16077 1
+ 51 16093
= 16107 16108
+ 2670 1
= 16110 15589
all 16111
spec 23 51 2621
spec 16112 6896 16113
spec 16109 16080 16114
subst 16085 16087 16068 16106 16115
* 51 16074
* 6415 16074
+ 16117 16118
* 51 16077
* 6427 16077
+ 16120 16121
= 16122 1
+ 16074 16118
+ 16077 16121
= 16125 16107
= 16121 1
+ 6415 16065
spec 6430 16065 6431
* 6415 6896
+ 15064 16130
* 6427 51
* 6427 1662
+ 16132 16133
= 16134 1
+ 6415 16130
+ 6427 16133
= 16137 6428
= 16133 1
* 1 16063
* 5 16140
* 5 14773
* 17 16142
= 16143 1
* 64 16063
spec 15073 16063 15074
* 59 16063
* 69 14773
* 1 14773
= 16148 16149
= 70 6896
spec 66 5 2621
spec 16151 1 16152
refl 16147
law 16154
subst 16150 59 64 16153 16155
= 1 16148
* 148 1
* 112 59
= 16158 16159
all 16160
spec 86 5 2621
spec 16161 1 16162
spec 84 16063 16163
subst 16157 16147 16141 16164 16155
subst 16144 16147 16145 16156 16165
subst 16144 16145 16065 16146 16166
* 17 6896
* 5 16168
* 112 1662
* 17 16170
= 16171 70
= 16170 1
* 6896 17
* 1662 1
* 5 445
= 16175 16176
spec 85 17 9238
spec 16177 17 16178
* 70 17
* 148 112
= 16181 1086
spec 6419 1 6420
refl 16180
law 16184
subst 16182 70 6896 16183 16185
= 1 16181
spec 15003 1 15004
spec 16160 17 16188
subst 16187 16180 16168 16189 16185
subst 16173 16180 16174 16186 16190
subst 16173 16174 16140 16179 16191
refl 16169
law 16193
subst 16172 16168 16140 16192 16194
* 17 445
= 15091 16196
spec 16161 17 16162
spec 16197 6896 16198
subst 16139 16169 16141 16195 16199
subst 16139 16141 16065 16167 16200
refl 16136
law 16202
subst 16138 16130 16065 16201 16203
+ 1 16133
= 16134 16205
spec 53 6415 2621
refl 16131
law 16208
subst 16206 15064 6415 16207 16209
subst 16135 16136 16128 16204 16210
* 6427 243
+ 16132 15091
= 16212 16213
* 7943 8
* 7943 5
+ 16216 15000
= 16215 16217
all 16218
spec 74 6415 2621
spec 16219 51 16220
spec 16214 6896 16221
subst 16127 16131 16128 16211 16222
subst 16127 16128 16080 16129 16223
refl 16124
law 16225
subst 16126 16118 16080 16224 16226
+ 1 16121
= 16122 16228
= 16120 1
* 51 51
* 51 6896
+ 16231 16232
* 51 1662
+ 16231 16234
= 16235 1
+ 51 16232
+ 51 16234
= 16238 243
spec 56 6896 2621
refl 16237
law 16241
subst 16239 16232 6896 16240 16242
+ 1 16234
= 16235 16244
spec 56 51 2621
refl 16233
law 16247
subst 16245 16231 51 16246 16248
subst 16236 16237 16074 16243 16249
* 51 243
+ 16231 55
= 16251 16252
spec 15558 51 15559
spec 16253 6896 16254
subst 16230 16233 16074 16250 16255
refl 16119
law 16257
subst 16229 16117 16074 16256 16258
subst 16123 16124 16081 16227 16259
* 16076 1
+ 55 15091
= 16261 16262
spec 14323 6415 14324
spec 16263 16074 16264
subst 16079 16119 16081 16260 16265
subst 16079 16081 16068 16116 16266
* 16073 573
* 16076 16057
= 16269 16261
= 16057 1
+ 6896 51
+ 1 1662
= 16093 16273
spec 15 6896 2621
spec 16274 51 16275
s 6896
+ 1662 51
= 1 16278
= 16278 1
+ 6896 0
s 16281
+ 1662 0
s 16283
= 16284 193
add0 6896
law 16286
refl 16282
law 16288
subst 16285 16281 6896 16287 16289
addS 6896 0
law 16291
subst 16280 16282 16277 16290 16292
refl 16272
law 16294
subst 16279 16272 16277 16293 16295
= 16057 193
refl 573
law 16298
subst 16297 70 6896 16183 16299
subst 16271 16277 16272 16296 16300
subst 16271 16272 16074 16276 16301
refl 16268
law 16303
subst 16270 573 16074 16302 16304
* 1 16057
= 16070 16306
= 16069 1
+ 6415 51
spec 6430 51 6431
s 6415
+ 6427 51
= 1 16312
= 16312 1
+ 6415 0
s 16315
+ 6427 0
s 16317
= 16318 193
add0 6415
law 16320
refl 16316
law 16322
subst 16319 16315 6415 16321 16323
addS 6415 0
law 16325
subst 16314 16316 16311 16324 16326
refl 16309
law 16328
subst 16313 16309 16311 16327 16329
= 16069 193
refl 578
law 16332
subst 16331 69 6415 6421 16333
subst 16308 16311 16309 16330 16334
subst 16308 16309 16073 16310 16335
refl 579
law 16337
subst 16307 578 16073 16336 16338
subst 16072 16268 16075 16305 16339
subst 16072 16075 16068 16267 16340
subst 16071 579 16068 16341 16338
+ 16067 51
+ 1662 6427
+ 16082 16344
+ 16345 51
= 16346 1
+ 51 16066
+ 16065 16348
+ 16082 243
+ 51 16091
= 16350 16351
* 17 14796
+ 16353 8
+ 16353 1
+ 5 16355
= 16354 16356
all 16357
spec 34 16065 2621
spec 16358 51 16359
spec 16352 16066 16360
+ 16066 51
+ 16065 16362
+ 16344 51
+ 16082 16364
= 16365 16091
= 16364 1
+ 6896 16073
+ 1662 243
= 16369 16108
spec 16100 51 16101
spec 16370 6415 16371
+ 6896 16309
+ 1662 16312
= 16374 16093
refl 16373
law 16376
subst 16375 16309 16073 16310 16377
+ 16344 1
+ 1662 6428
= 16379 16380
+ 10682 5
+ 16382 1
= 16383 16096
all 16384
spec 23 6896 2621
spec 16385 6415 16386
spec 16381 51 16387
subst 16367 16373 16368 16378 16388
subst 16367 16368 16348 16372 16389
refl 16363
law 16391
subst 16366 16362 16348 16390 16392
+ 16345 1
+ 16082 16379
= 16394 16395
+ 16353 5
+ 16397 1
= 16398 16354
all 16399
spec 23 16065 2621
spec 16400 16066 16401
spec 16396 51 16402
subst 16347 16363 16349 16393 16403
subst 16347 16349 16068 16361 16404
s 16067
= 1 16346
+ 16067 0
s 16408
+ 16345 0
s 16410
= 16411 193
add0 16067
law 16413
refl 16409
law 16415
subst 16412 16408 16067 16414 16416
addS 16067 0
law 16418
subst 16347 16409 16406 16417 16419
refl 16343
law 16421
subst 16407 16343 16406 16420 16422
= 16061 193
= 16060 1
* 1 6415
+ 16426 5
+ 1 16427
* 17 16428
* 5 6427
+ 16430 17
+ 5 16431
* 112 16432
= 16433 1
* 17 16427
+ 70 16435
* 112 16431
+ 148 16437
= 16438 1
+ 6896 16435
+ 1662 16437
= 16441 16093
= 16437 1
* 17 16426
+ 16444 69
* 112 16430
+ 16446 528
= 16447 1
+ 16065 69
+ 16082 528
= 16450 16091
refl 16449
law 16452
subst 16451 69 6415 6421 16453
= 16447 6546
= 16446 1
* 17 6415
* 1 16457
* 5 15452
= 16459 59
= 15452 1
* 6415 17
spec 16197 17 16198
* 69 17
= 15458 1086
refl 16464
law 16466
subst 16465 69 6415 6421 16467
= 1 15458
* 528 1
* 112 70
= 16470 16471
spec 15003 5 15004
spec 16472 17 16473
subst 16469 16464 16457 16474 16467
subst 16461 16464 16462 16468 16475
subst 16461 16462 16064 16463 16476
refl 16458
law 16478
subst 16460 16457 16064 16477 16479
* 6896 6415
spec 16177 6415 16178
* 70 6415
* 148 6427
= 16484 14772
refl 16483
law 16486
subst 16485 70 6896 16183 16487
= 1 16484
spec 16160 6415 16188
subst 16489 16483 16444 16490 16487
subst 16456 16483 16481 16488 16491
subst 16456 16481 16458 16482 16492
subst 16456 16458 16065 16480 16493
refl 16445
law 16495
subst 16455 16444 16065 16494 16496
subst 16448 16449 16080 16454 16497
+ 16430 1
* 112 16499
+ 16446 445
= 16500 16501
spec 6560 16426 6561
spec 16502 5 16503
subst 16443 16445 16080 16498 16504
refl 16440
law 16506
subst 16442 16435 16080 16505 16507
+ 1 16437
= 16438 16509
refl 16436
law 16511
subst 16510 70 6896 16183 16512
subst 16439 16440 16086 16508 16513
spec 6560 1 6561
spec 14172 16427 16515
subst 16434 16436 16086 16514 16516
subst 16434 16086 16067 16103 16517
= 16060 445
= 16059 1
+ 16427 1
+ 16431 5
= 16522 1
+ 16426 13
+ 16430 8
+ 5 16499
= 16525 16526
* 17 7943
+ 16528 8
+ 16528 1
+ 5 16530
= 16529 16531
all 16532
spec 34 16426 2621
spec 16533 1 16534
spec 16527 5 16535
+ 16426 8
+ 16430 18
= 16538 16499
refl 16537
law 16540
subst 16539 8 13 14361 16541
+ 16431 1
+ 16430 25
= 16543 16544
+ 16528 5
+ 16546 1
= 16547 16529
all 16548
spec 23 16426 2621
spec 16549 5 16550
spec 16545 1 16551
subst 16523 16537 16524 16542 16552
subst 16523 16524 16428 16536 16553
= 16059 13
= 16058 1
* 5 16074
* 17 16077
= 16558 1
+ 5 16426
spec 2674 16426 2675
* 5 6896
+ 14157 16562
* 17 1662
+ 6537 16564
= 16565 1
+ 5 16562
+ 17 16564
= 16568 25
= 16564 1
* 64 17
spec 15073 17 15074
* 59 17
* 69 112
= 16574 1086
refl 16573
law 16576
subst 16575 59 64 16153 16577
= 1 16574
spec 84 17 16163
subst 16579 16573 16562 16580 16577
subst 16570 16573 16571 16578 16581
subst 16570 16571 16426 16572 16582
refl 16567
law 16584
subst 16569 16562 16426 16583 16585
+ 1 16564
= 16565 16587
refl 16563
law 16589
subst 16588 14157 5 9051 16590
subst 16566 16567 16560 16586 16591
spec 14188 6896 14189
subst 16559 16563 16560 16592 16593
subst 16559 16560 16427 16561 16594
= 16058 70
refl 574
law 16597
subst 16596 573 16074 16302 16598
subst 16556 16557 16427 16595 16599
refl 575
law 16601
subst 16555 574 16427 16600 16602
subst 16520 16521 16428 16554 16603
refl 576
law 16605
subst 16519 575 16428 16604 16606
subst 16425 16429 16067 16518 16607
refl 577
law 16609
subst 16424 576 16067 16608 16610
subst 16062 16406 16343 16423 16611
subst 16062 16343 16068 16405 16612
subst 16062 16068 579 16342 16613
gen 16614
gen 16615
gen 16616
mp 583 16056 16617
intro 16618
* 10920 5
* 11539 1
s 16621
= 16620 16622
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
all 16627
imp 16628 89
= 58 399
imp 16630 89
all 16631
spec 12301 193 2621
spec 435 1 2621
mp 435 16633 16634
imp 800 186
imp 6494 16636
spec 15730 17 15731
spec 16637 112 16638
+ 193 5
= 16640 17
spec 592 5 2621
+ 6 17
= 16643 1
+ 51 13
+ 168 5
= 1 16646
= 16646 1
+ 6529 5
= 16649 1
+ 51 18
= 16651 243
refl 15589
law 16653
subst 16652 8 13 14361 16654
+ 6529 1
+ 51 25
= 16656 16657
spec 16112 5 16113
spec 16658 1 16659
subst 16650 15589 16645 16655 16660
= 16646 13
refl 7
law 16663
subst 16662 6 2670 6583 16664
subst 16648 16110 16645 16661 16665
subst 16647 7 16645 16666 16664
+ 243 5
spec 16112 1 16113
spec 16111 5 16669
= 16643 42
= 6 1
spec 15 1 2621
spec 14 51 16673
= 1 2667
= 2667 1
s 5426
= 6570 193
add0 1
law 16679
refl 16677
law 16681
subst 16678 5426 1 16680 16682
addS 1 0
law 16684
subst 16676 16677 193 16683 16685
refl 2149
law 16687
subst 16675 2149 193 16686 16688
subst 16672 2149 243 16674 16689
refl 16640
law 16691
subst 16671 193 243 16690 16692
subst 16644 16668 16645 16670 16693
subst 16644 16645 7 16667 16694
subst 16644 7 17 2621 16695
mp 16641 16642 16696
intro 16697
mp 594 16639 16698
mp 1424 16699 2621
mp 1543 16635 16700
* 12443 5
s 15979
= 16702 16703
imp 16704 89
all 16705
imp 16706 89
imp 16707 89
all 16708
imp 16709 89
* 10920 1
* 10919 10919
* 10919 16712
s 16713
= 16711 16714
imp 16715 89
all 16716
= 243 10919
imp 16718 89
all 16719
imp 16720 89
spec 526 551 2621
= 243 317
imp 16723 89
all 16724
imp 16725 89
imp 379 16726
imp 7034 16727
spec 443 168 2621
spec 16728 399 16729
mp 7030 16730 13719
mp 1932 16731 2621
mp 16721 16722 16732
* 729 290
s 16734
* 16735 5
s 15964
= 16736 16737
imp 16738 89
all 16739
imp 16740 89
imp 16741 89
all 16742
imp 16743 89
* 316 17
* 316 12442
* 16745 16746
+ 16747 5
* 12443 16748
= 16749 16703
imp 16750 89
all 16751
imp 16752 89
* 314 10919
* 4974 16754
+ 16755 1
spec 16742 16756 2621
* 10920 16756
* 11539 16755
s 16759
= 16758 16760
spec 16751 16755 2621
= 16749 1
* 10920 16755
+ 16764 16711
* 12443 16747
+ 16766 16702
= 16767 1
+ 16764 16714
* 12442 12442
* 12442 16770
s 16771
+ 16766 16772
= 16773 1
* 683 16755
s 16775
+ 16764 16776
* 11477 16747
s 16778
+ 16766 16779
= 16780 1
+ 10920 683
* 16782 16755
s 16783
+ 12443 11477
* 16785 16747
s 16786
* 1 16747
s 16788
= 16787 16789
= 1 11568
= 11568 1
+ 314 168
* 16793 270
s 16794
+ 316 314
* 16796 689
s 16797
= 16798 1
+ 10919 683
s 16800
= 1 16785
+ 12443 1
+ 12442 1
s 16804
= 16803 16805
spec 11 10919 2621
spec 16806 683 16807
refl 16782
law 16809
subst 16802 16782 16801 16808 16810
= 16798 193
* 16796 1
+ 736 483
= 16813 16814
+ 729 5
* 16816 1
+ 13017 59
= 16817 16818
all 16819
spec 80 314 2621
spec 16820 168 16821
spec 16815 270 16822
refl 16795
law 16824
subst 16812 16794 16800 16823 16825
subst 16799 16801 16782 16811 16826
s 9132
= 11568 16828
+ 314 17
s 16830
= 1 16796
addS 314 17
law 16833
refl 16793
law 16835
subst 16832 16793 16831 16834 16836
= 729 193
+ 316 112
= 1 16839
refl 16830
law 16841
subst 16840 16830 127 2621 16842
refl 316
law 16844
subst 16838 127 16830 16843 16845
subst 14330 16831 16793 16837 16846
refl 11539
law 16848
subst 16829 316 16793 16847 16849
subst 16792 16795 16782 16827 16850
subst 16791 11539 16782 16851 16849
refl 16784
law 16853
subst 16790 16782 11539 16852 16854
+ 16764 16775
s 16856
+ 16766 16778
s 16858
= 16859 193
= 1 16786
* 16785 1
* 12443 1
* 11477 1
+ 16863 16864
= 16862 16865
+ 16735 5
* 16867 1
* 16735 1
+ 16869 59
= 16868 16870
all 16871
spec 80 10920 2621
spec 16872 683 16873
spec 16866 16755 16874
refl 16783
law 16876
subst 16861 16783 16856 16875 16877
refl 16857
law 16879
subst 16860 16856 16783 16878 16880
addS 16764 16775
law 16882
subst 16781 16857 16784 16881 16883
subst 16781 16784 16760 16855 16884
+ 16766 193
= 16773 16886
= 1 16778
= 16778 1
* 168 4974
* 270 16754
* 16890 16891
* 689 16746
* 1 16893
= 16894 16771
* 314 16745
= 1 16896
= 16896 1
* 314 7096
* 314 17
* 316 16900
= 16901 736
refl 16899
law 16903
subst 16902 7096 270 2621 16904
+ 16430 1662
+ 6415 16906
+ 5 16907
= 1 16901
= 16901 1
+ 5 6415
* 9303 16911
* 9352 14776
= 16913 1
+ 16911 16906
+ 14776 1
+ 17 6428
= 16916 16917
spec 14065 6415 14066
spec 16918 16906 16919
* 51 16911
* 112 16911
+ 16921 16922
* 51 14776
* 127 14776
+ 16924 16925
= 16926 1
+ 16911 16922
+ 14776 16925
= 16929 16916
= 16925 1
+ 1662 16430
+ 1 10682
= 16097 16933
spec 15 1662 2621
spec 16934 16430 16935
* 112 6415
+ 148 16937
* 127 6427
+ 146 16939
= 16940 1
+ 1662 16937
+ 10682 16939
= 16943 16097
= 16939 1
* 5 528
* 17 1510
= 16947 70
refl 16946
law 16949
subst 16948 528 6427 15159 16950
* 1662 17
* 10682 1
* 17 6557
= 16953 16954
spec 16161 112 16162
spec 16955 17 16956
* 148 17
* 146 112
= 16959 1086
refl 16958
law 16961
subst 16960 148 1662 15487 16962
= 1 16959
* 146 1
* 127 70
= 16965 16966
spec 9255 5 9256
spec 16967 17 16968
subst 16964 16958 16937 16969 16962
subst 16945 16958 16952 16963 16970
subst 16945 16952 16946 16957 16971
subst 16945 16946 16430 16951 16972
refl 16942
law 16974
subst 16944 16937 16430 16973 16975
+ 1 16939
= 16940 16977
refl 16938
law 16979
subst 16978 148 1662 15487 16980
subst 16941 16942 16932 16976 16981
* 127 25
+ 146 6557
= 16983 16984
* 399 8
+ 6204 4121
= 16986 16987
all 16988
spec 74 112 2621
spec 16989 5 16990
spec 16985 6415 16991
subst 16931 16938 16932 16982 16992
subst 16931 16932 16906 16936 16993
refl 16928
law 16995
subst 16930 16922 16906 16994 16996
+ 1 16925
= 16926 16998
= 16924 1
* 51 6415
+ 255 17001
+ 10005 15533
= 17003 1
+ 5 17001
+ 17 15533
= 17006 25
spec 56 6415 2621
refl 17005
law 17009
subst 17007 17001 6415 17008 17010
+ 1 15533
= 17003 17012
refl 17002
law 17014
subst 17013 255 5 15547 17015
subst 17004 17005 16911 17011 17016
spec 15554 6415 15560
subst 17000 17002 16911 17017 17018
refl 16923
law 17020
subst 16999 16921 16911 17019 17021
subst 16927 16928 16915 16997 17022
spec 15654 16911 15655
subst 16914 16923 16915 17023 17024
subst 16914 16915 16908 16920 17025
* 9303 7096
* 9352 16900
= 17028 15652
= 16900 1
* 6529 5
* 9303 17
= 17032 1
+ 255 69
+ 10005 528
= 17035 1
+ 5 69
+ 17 528
= 17038 25
refl 17037
law 17040
subst 17039 69 6415 6421 17041
= 17035 6546
refl 17034
law 17044
subst 17043 255 5 15547 17045
subst 17036 17037 16911 17042 17046
= 15634 15637
spec 14323 17 14324
spec 17048 5 17049
subst 17033 17034 16911 17047 17050
= 16900 6896
refl 7096
law 17053
subst 17052 168 6529 9343 17054
subst 17030 17031 16911 17051 17055
refl 17027
law 17057
subst 17029 7096 16911 17056 17058
* 1 16900
= 16901 17060
subst 17061 314 9303 15133 16904
subst 16910 17027 16912 17059 17062
subst 16910 16912 16908 17026 17063
subst 16909 16899 16908 17064 16904
+ 5 1662
* 6529 17066
+ 17 10682
* 9303 17068
= 17069 1
+ 6415 16430
+ 17066 17071
+ 6427 16528
+ 17068 17073
= 17074 1
+ 1662 17071
+ 5 17076
+ 10682 17073
+ 17 17078
= 17079 25
= 17078 1
+ 6415 16932
+ 10682 16528
+ 6427 17083
= 17084 6428
refl 17082
law 17086
subst 17085 16932 16906 16936 17087
+ 10682 6428
+ 6427 16097
= 17089 17090
+ 941 8
+ 941 1
+ 5 17093
= 17092 17094
all 17095
spec 34 1662 2621
spec 17096 6415 17097
spec 17091 16430 17098
subst 17081 17082 16907 17088 17099
refl 17077
law 17101
subst 17080 17076 16907 17100 17102
+ 17068 1
+ 17 16097
= 17104 17105
spec 14065 1662 14066
spec 17106 17071 17107
subst 17075 17077 16908 17103 17108
* 51 17066
* 17 17066
+ 17110 17111
* 51 17068
* 112 17068
+ 17113 17114
= 17115 1
+ 17066 17111
+ 17068 17114
= 17118 17104
= 17114 1
+ 69 16564
* 112 10682
+ 528 17122
= 17123 1
+ 6415 16564
+ 6427 17122
= 17126 6428
= 17122 1
* 6415 112
spec 16197 112 16198
* 528 127
= 17131 8480
refl 16574
law 17133
subst 17132 69 6415 6421 17134
= 1 17131
spec 16472 112 16473
subst 17136 16574 16564 17137 17134
subst 17128 16574 17129 17135 17138
subst 17128 17129 16430 17130 17139
refl 17125
law 17141
subst 17127 16564 16430 17140 17142
+ 1 17122
= 17123 17144
refl 17121
law 17146
subst 17145 69 6415 6421 17147
subst 17124 17125 17071 17143 17148
* 112 25
+ 528 445
= 17150 17151
spec 6560 5 6561
spec 17152 1662 17153
subst 17120 17121 17071 17149 17154
refl 17117
law 17156
subst 17119 17111 17071 17155 17157
+ 1 17114
= 17115 17159
= 17113 1
+ 255 16234
* 51 10682
+ 10005 17163
= 17164 1
+ 5 16234
+ 17 17163
= 17167 25
spec 56 1662 2621
refl 17166
law 17170
subst 17168 16234 1662 17169 17171
+ 1 17163
= 17164 17173
refl 17162
law 17175
subst 17174 255 5 15547 17176
subst 17165 17166 17066 17172 17177
spec 15554 1662 15560
subst 17161 17162 17066 17178 17179
refl 17112
law 17181
subst 17160 17110 17066 17180 17182
subst 17116 17117 17072 17158 17183
spec 17048 17066 17049
subst 17070 17112 17072 17184 17185
subst 17070 17072 16908 17109 17186
* 6529 4974
* 9303 16745
= 17189 15634
= 16745 1
* 9303 5
* 9352 17
= 17193 1
+ 255 148
+ 10005 146
= 17196 1
+ 5 148
+ 17 146
= 17199 25
refl 17198
law 17201
subst 17200 148 1662 15487 17202
+ 1 146
= 17196 17204
refl 17195
law 17206
subst 17205 255 5 15547 17207
subst 17197 17198 17066 17203 17208
spec 15654 5 15655
subst 17194 17195 17066 17209 17210
= 16745 6896
refl 4974
law 17213
subst 17212 314 9303 15133 17214
subst 17191 17192 17066 17211 17215
refl 17188
law 17217
subst 17190 4974 17066 17216 17218
* 1 16745
= 16896 17220
refl 16890
law 17222
subst 17221 168 6529 9343 17223
subst 16898 17188 17067 17219 17224
subst 16898 17067 16908 17187 17225
subst 16898 16908 16899 17065 17226
subst 16898 16899 10919 16905 17227
subst 16897 16890 10919 17228 17223
* 12442 1
= 17230 16771
= 1 16893
= 16893 1
* 270 314
* 17234 10919
* 689 316
* 17236 12442
* 1 12442
= 17237 17238
* 689 1
= 17240 9132
spec 66 270 2621
spec 17241 314 17242
refl 17235
law 17244
subst 17239 17234 10919 17243 17245
= 1 17237
* 17236 1
* 689 736
= 17248 17249
* 4509 1
* 290 59
= 17251 17252
all 17253
spec 86 270 2621
spec 17254 314 17255
spec 17250 10919 17256
subst 17247 17235 16891 17257 17245
subst 17233 17235 16712 17246 17258
refl 16891
law 17260
subst 17232 16891 16712 17259 17261
refl 16713
law 17263
subst 17231 16712 16891 17262 17264
subst 16895 10919 16890 17229 17265
* 16745 1
* 11477 17267
* 16896 17240
= 17268 17269
* 11523 59
* 290 1
* 317 17272
= 17271 17273
all 17274
* 9919 59
* 1059 70
= 17276 17277
all 17278
all 17279
spec 534 168 2621
spec 17280 270 17281
spec 17275 4974 17282
spec 17270 16754 17283
subst 16889 16892 16713 17266 17284
refl 16775
law 17286
subst 16888 16775 16713 17285 17287
refl 16769
law 17289
subst 16887 16713 16775 17288 17290
subst 16774 16777 16760 16885 17291
+ 16766 1
= 16767 17293
refl 16765
law 17295
subst 17294 16711 16714 2621 17296
subst 16768 16769 16760 17292 17297
+ 16747 1
* 12443 17299
+ 16766 16863
= 17300 17301
* 16735 8
+ 16736 16869
= 17303 17304
all 17305
spec 74 10920 2621
spec 17306 16755 17307
spec 17302 1 17308
subst 16763 16765 16760 17298 17309
mp 16761 16762 17310
intro 17311
mp 16753 16757 17312
intro 17313
mp 16744 2621 17314
intro 17315
gen 17316
mp 16717 16733 17317
intro 17318
dne 17319
mp 16710 2621 17320
intro 17321
gen 17322
mp 16632 16701 17323
intro 17324
dne 17325
mp 16629 2621 17326
intro 17327
gen 17328
mp 232 2621 17329
intro 17330
dne 17331
intro 17332
intro 17333
intro 17334
intro 17335
gen 17336
gen 17337
gen 17338
gen 17339
mp 572 16619 17340
intro 17341
* 1510 69
= 17343 1
* 112 83
* 112 69
* 127 17346
= 17347 1
* 112 15072
* 146 148
= 1 17350
spec 16967 70 16968
refl 530
law 17353
subst 17351 530 17349 17352 17354
= 17347 6557
= 17346 1
* 17 148
= 1 17358
= 17358 1
= 17358 70
refl 15072
law 17362
subst 17361 70 6896 16183 17363
subst 17360 16562 16426 16583 17364
subst 17359 15072 16426 17365 17363
* 17 64
= 16937 1
* 1 69
= 16946 59
refl 17369
law 17371
subst 17370 69 6415 6421 17372
* 6896 5
spec 16177 5 16178
* 70 5
= 16958 6896
refl 17376
law 17378
subst 17377 70 6896 16183 17379
= 1 16958
spec 16160 5 16188
subst 17381 17376 17367 17382 17379
subst 17368 17376 17374 17380 17383
subst 17368 17374 17369 17375 17384
subst 17368 17369 16426 17373 17385
= 17346 445
refl 83
law 17388
subst 17387 59 64 16153 17389
subst 17357 17367 16426 17386 17390
subst 17357 16426 15072 17366 17391
refl 17345
law 17393
subst 17356 83 15072 17392 17394
subst 17348 17349 530 17355 17395
spec 15467 59 15468
subst 17344 17345 530 17396 17397
gen 17398
gen 17399
gen 17400
gen 17401
mp 535 17342 17402
intro 17403
* 17 16063
s 17405
= 7099 17406
imp 17407 89
all 17408
imp 17409 89
s 59
* 6 17411
= 17412 521
spec 17408 17411 2621
s 64
* 193 17415
* 1 1
* 1 17417
s 17418
= 17416 17419
* 6 5
s 17421
* 11159 17422
= 17423 1
+ 17417 17418
+ 17417 17425
+ 17417 17426
+ 1 17427
+ 1 17428
+ 1 17429
+ 51 17430
+ 51 17431
* 193 193
* 193 17433
s 17434
* 6 6
* 6 17436
s 17437
= 1 17438
= 17438 1
+ 17431 51
+ 519 520
+ 519 17442
+ 519 17443
+ 5 17444
+ 5 17445
+ 5 17446
+ 51 17447
+ 17448 51
= 17449 1
+ 17430 51
+ 51 17451
+ 17447 51
+ 51 17453
= 17454 243
= 17453 1
+ 51 17429
+ 1 17457
spec 15590 17429 15592
+ 17429 51
+ 1 17460
+ 17446 51
+ 5 17462
= 17463 8
= 17462 1
+ 51 17428
+ 1 17466
spec 15590 17428 15592
+ 17428 51
+ 1 17469
+ 17445 51
+ 5 17471
= 17472 8
= 17471 1
+ 51 17427
+ 1 17475
spec 15590 17427 15592
+ 17427 51
+ 1 17478
+ 17444 51
+ 5 17480
= 17481 8
= 17480 1
+ 51 17426
+ 17417 17484
+ 519 243
+ 519 1
+ 51 17487
= 17486 17488
+ 16063 8
+ 16063 1
+ 5 17491
= 17490 17492
all 17493
spec 34 17417 2621
spec 17494 51 17495
spec 17489 17426 17496
+ 17426 51
+ 17417 17498
+ 17443 51
+ 519 17500
= 17501 17487
= 17500 1
+ 51 17425
+ 17417 17504
spec 17489 17425 17496
+ 17425 51
+ 17417 17507
+ 17442 51
+ 519 17509
= 17510 17487
= 17509 1
+ 51 17418
+ 17417 17513
spec 17489 17418 17496
+ 17418 51
+ 17417 17516
+ 520 51
+ 519 17518
= 17519 17487
+ 520 1
+ 1 520
= 17521 17522
spec 15 17418 2621
spec 17523 51 17524
refl 17517
law 17526
subst 17520 17516 17513 17525 17527
+ 17442 1
+ 519 17521
= 17529 17530
+ 16063 5
+ 17532 1
= 17533 17490
all 17534
spec 23 17417 2621
spec 17535 17418 17536
spec 17531 51 17537
subst 17512 17517 17514 17528 17538
subst 17512 17514 17504 17515 17539
refl 17508
law 17541
subst 17511 17507 17504 17540 17542
+ 17443 1
+ 519 17529
= 17544 17545
spec 17535 17425 17536
spec 17546 51 17547
subst 17503 17508 17505 17543 17548
subst 17503 17505 17484 17506 17549
refl 17499
law 17551
subst 17502 17498 17484 17550 17552
+ 17444 1
+ 519 17544
= 17554 17555
spec 17535 17426 17536
spec 17556 51 17557
subst 17483 17499 17485 17553 17558
subst 17483 17485 17475 17497 17559
refl 17479
law 17561
subst 17482 17478 17475 17560 17562
+ 17445 1
+ 5 17554
= 17564 17565
spec 22 17427 14107
spec 17566 51 17567
subst 17474 17479 17476 17563 17568
subst 17474 17476 17466 17477 17569
refl 17470
law 17571
subst 17473 17469 17466 17570 17572
+ 17446 1
+ 5 17564
= 17574 17575
spec 22 17428 14107
spec 17576 51 17577
subst 17465 17470 17467 17573 17578
subst 17465 17467 17457 17468 17579
refl 17461
law 17581
subst 17464 17460 17457 17580 17582
+ 17447 1
+ 5 17574
= 17584 17585
spec 22 17429 14107
spec 17586 51 17587
subst 17456 17461 17458 17583 17588
subst 17456 17458 17431 17459 17589
refl 17452
law 17591
subst 17455 17451 17431 17590 17592
+ 17448 1
+ 51 17584
= 17594 17595
spec 16112 17430 16113
spec 17596 51 17597
subst 17450 17452 17432 17593 17598
s 17431
= 1 17449
+ 17431 0
s 17602
+ 17448 0
s 17604
= 17605 193
add0 17431
law 17607
refl 17603
law 17609
subst 17606 17602 17431 17608 17610
addS 17431 0
law 17612
subst 17450 17603 17600 17611 17613
refl 17441
law 17615
subst 17601 17441 17600 17614 17616
= 17438 193
= 17437 1
+ 1 17417
+ 1 17620
+ 51 17621
* 243 17622
+ 5 519
+ 5 17624
+ 51 17625
* 2670 17626
= 17627 1
+ 1 17426
+ 17622 17629
+ 5 17443
+ 17626 17631
= 17632 1
+ 17621 17629
+ 51 17634
+ 17625 17631
+ 51 17636
= 17637 243
= 17636 1
+ 17620 17629
+ 1 17640
+ 17624 17631
+ 5 17642
= 17643 8
= 17642 1
+ 17417 17629
+ 1 17646
+ 519 17631
+ 5 17648
= 17649 8
+ 519 8
+ 5 17487
= 17651 17652
spec 17494 1 17495
spec 17653 17426 17654
refl 17647
law 17656
subst 17650 17646 17428 17655 17657
+ 17624 1
= 17659 17652
spec 22 17417 14107
spec 17660 17629 17661
subst 17645 17647 17429 17658 17662
refl 17641
law 17664
subst 17644 17640 17429 17663 17665
+ 17625 1
+ 5 17659
= 17667 17668
spec 22 17620 14107
spec 17669 17629 17670
subst 17639 17641 17430 17666 17671
refl 17635
law 17673
subst 17638 17634 17430 17672 17674
+ 17626 1
+ 51 17667
= 17676 17677
spec 16112 17621 16113
spec 17678 17629 17679
subst 17633 17635 17431 17675 17680
* 51 17622
* 1 17622
+ 17682 17683
* 51 17626
* 5 17626
+ 17685 17686
= 17687 1
+ 17622 17683
+ 17626 17686
= 17690 17676
= 17686 1
* 1 17621
+ 52 17693
* 5 17625
+ 14157 17695
= 17696 1
+ 1 17693
+ 5 17695
= 17699 8
= 17695 1
* 1 17620
+ 17417 17702
* 5 17624
+ 519 17704
= 17705 17487
* 5 8
+ 519 59
= 17707 17708
spec 73 1 14209
spec 17709 17417 17710
refl 17703
law 17712
subst 17706 17702 17425 17711 17713
spec 17709 17620 17710
subst 17701 17703 17426 17714 17715
refl 17698
law 17717
subst 17700 17693 17426 17716 17718
+ 1 17695
= 17696 17720
refl 17694
law 17722
subst 17721 52 1 14217 17723
subst 17697 17698 17629 17719 17724
spec 14224 17621 14225
subst 17692 17694 17629 17725 17726
refl 17689
law 17728
subst 17691 17683 17629 17727 17729
+ 1 17686
= 17687 17731
= 17685 1
* 51 17621
+ 16231 17734
* 51 17625
+ 16231 17736
= 17737 1
+ 51 17734
+ 51 17736
= 17740 243
= 17736 1
* 51 17620
+ 55 17743
* 51 17624
+ 255 17745
= 17746 1
+ 1 17743
+ 5 17745
= 17749 8
= 17745 1
* 51 17417
+ 55 17752
* 51 519
+ 255 17754
= 17755 1
+ 1 17752
+ 5 17754
= 17758 8
spec 56 17417 2621
refl 17757
law 17761
subst 17759 17752 17417 17760 17762
+ 1 17754
= 17755 17764
refl 17753
law 17766
subst 17765 55 1 7942 17767
subst 17756 17757 17620 17763 17768
spec 15558 1 15559
spec 15557 17417 17770
subst 17751 17753 17620 17769 17771
refl 17748
law 17773
subst 17750 17743 17620 17772 17774
+ 1 17745
= 17746 17776
refl 17744
law 17778
subst 17777 55 1 7942 17779
subst 17747 17748 17621 17775 17780
spec 15557 17620 17770
subst 17742 17744 17621 17781 17782
refl 17739
law 17784
subst 17741 17734 17621 17783 17785
+ 1 17736
= 17737 17787
refl 17735
law 17789
subst 17788 16231 51 16246 17790
subst 17738 17739 17622 17786 17791
spec 16253 17621 16254
subst 17733 17735 17622 17792 17793
refl 17684
law 17795
subst 17732 17682 17622 17794 17796
subst 17688 17689 17630 17730 17797
spec 14323 1 14324
spec 14322 17622 17799
subst 17628 17684 17630 17798 17800
subst 17628 17630 17431 17681 17801
* 243 17433
* 2670 17436
= 17804 14320
= 17436 1
* 243 243
* 2670 2670
= 17808 1
+ 243 17620
spec 16111 17620 16669
* 1 243
+ 16251 17812
* 51 2670
* 5 2670
+ 17814 17815
= 17816 1
+ 243 17812
+ 2670 17815
= 17819 16110
= 17815 1
+ 52 17417
+ 14157 519
+ 1 519
= 17823 17824
refl 17822
law 17826
subst 17825 52 1 14217 17827
spec 14224 1 14225
subst 17821 17822 17620 17828 17829
refl 17818
law 17831
subst 17820 17812 17620 17830 17832
+ 1 17815
= 17816 17834
= 17814 1
+ 16231 255
= 17837 1
+ 51 55
+ 51 255
= 17840 243
refl 17839
law 17842
subst 17841 55 1 7942 17843
+ 1 255
= 17837 17845
refl 16252
law 17847
subst 17846 16231 51 16246 17848
subst 17838 17839 243 17844 17849
spec 16253 1 16254
subst 17836 16252 243 17850 17851
refl 17813
law 17853
subst 17835 16251 243 17852 17854
subst 17817 17818 17810 17833 17855
spec 14322 243 17799
subst 17809 17813 17810 17856 17857
subst 17809 17810 17622 17811 17858
* 243 193
* 2670 6
= 17861 14320
refl 17860
law 17863
subst 17862 193 243 16690 17864
* 1 6
= 17436 17866
refl 17433
law 17868
subst 17867 193 243 16690 17869
subst 17806 17860 17807 17865 17870
subst 17806 17807 17622 17859 17871
refl 17803
law 17873
subst 17805 17433 17622 17872 17874
* 1 17436
= 17437 17876
refl 17434
law 17878
subst 17877 193 243 16690 17879
subst 17619 17803 17623 17875 17880
subst 17619 17623 17431 17802 17881
refl 17435
law 17883
subst 17618 17434 17431 17882 17884
subst 17440 17600 17441 17617 17885
subst 17440 17441 17432 17599 17886
subst 17439 17435 17432 17887 17884
+ 51 243
+ 51 17620
* 17889 17890
+ 51 2670
+ 51 17624
* 17892 17893
= 17894 1
+ 1 17629
+ 51 17896
+ 17890 17897
+ 5 17631
+ 51 17899
+ 17893 17900
= 17901 1
+ 17620 17897
+ 51 17903
+ 17624 17900
+ 51 17905
= 17906 243
= 17905 1
+ 17417 17897
+ 1 17909
+ 519 17900
+ 5 17911
= 17912 8
= 17911 1
+ 17417 17896
+ 51 17915
+ 519 17899
+ 51 17917
= 17918 243
= 17917 1
spec 17653 17629 17654
subst 17920 17647 17429 17658 17921
refl 17916
law 17923
subst 17919 17915 17429 17922 17924
spec 17489 17896 17496
subst 17914 17916 17457 17925 17926
refl 17910
law 17928
subst 17913 17909 17457 17927 17929
spec 17660 17897 17661
subst 17908 17910 17458 17930 17931
subst 17908 17458 17431 17459 17932
refl 17904
law 17934
subst 17907 17903 17431 17933 17935
+ 17893 1
+ 51 17659
= 17937 17938
spec 16112 17620 16113
spec 17939 17897 17940
subst 17902 17904 17432 17936 17941
* 51 17890
* 243 17890
+ 17943 17944
* 51 17893
* 2670 17893
+ 17946 17947
= 17948 1
+ 17890 17944
+ 17893 17947
= 17951 17937
= 17947 1
+ 1 17425
+ 17890 17954
+ 5 17442
+ 17893 17956
= 17957 1
+ 17620 17954
+ 51 17959
+ 17624 17956
+ 51 17961
= 17962 243
= 17961 1
+ 17417 17954
+ 1 17965
+ 519 17956
+ 5 17967
= 17968 8
spec 17653 17425 17654
refl 17966
law 17971
subst 17969 17965 17629 17970 17972
spec 17660 17954 17661
subst 17964 17966 17896 17973 17974
refl 17960
law 17976
subst 17963 17959 17896 17975 17977
spec 17939 17954 17940
subst 17958 17960 17897 17978 17979
* 1 17890
+ 17943 17981
* 5 17893
+ 17946 17983
= 17984 1
+ 17890 17981
+ 17893 17983
= 17987 17937
= 17983 1
+ 52 17702
+ 14157 17704
= 17991 1
+ 1 17702
+ 5 17704
= 17994 8
refl 17993
law 17996
subst 17995 17702 17425 17711 17997
+ 1 17704
= 17991 17999
refl 17990
law 18001
subst 18000 52 1 14217 18002
subst 17992 17993 17954 17998 18003
spec 14224 17620 14225
subst 17989 17990 17954 18004 18005
refl 17986
law 18007
subst 17988 17981 17954 18006 18008
+ 1 17983
= 17984 18010
= 17946 1
+ 16231 17743
+ 16231 17745
= 18014 1
+ 51 17743
+ 51 17745
= 18017 243
refl 18016
law 18019
subst 18018 17743 17620 17772 18020
= 18014 17776
refl 18013
law 18023
subst 18022 16231 51 16246 18024
subst 18015 18016 17890 18021 18025
spec 16253 17620 16254
subst 18012 18013 17890 18026 18027
refl 17982
law 18029
subst 18011 17943 17890 18028 18030
subst 17985 17986 17955 18009 18031
spec 14322 17890 17799
subst 17953 17982 17955 18032 18033
subst 17953 17955 17897 17980 18034
refl 17950
law 18036
subst 17952 17944 17897 18035 18037
+ 1 17947
= 17948 18039
refl 17945
law 18041
subst 18040 17943 17890 18028 18042
subst 17949 17950 17898 18038 18043
* 17892 1
+ 55 14320
= 18045 18046
spec 14323 243 14324
spec 18047 17890 18048
subst 17895 17945 17898 18044 18049
subst 17895 17898 17432 17942 18050
* 193 1
s 18052
* 17889 18053
* 17892 17422
= 18055 18045
= 17422 1
+ 17620 51
+ 17624 51
= 18059 1
+ 51 17417
+ 1 18061
spec 15590 17417 15592
+ 17417 51
+ 1 18064
+ 519 51
+ 5 18066
= 18067 8
= 17487 17824
spec 15 17417 2621
spec 18069 51 18070
refl 18065
law 18072
subst 18068 18064 18061 18071 18073
spec 17660 51 17661
subst 18060 18065 18062 18074 18075
subst 18060 18062 17890 18063 18076
s 17620
= 1 18059
+ 17620 0
s 18080
+ 17624 0
s 18082
= 18083 193
add0 17620
law 18085
refl 18081
law 18087
subst 18084 18080 17620 18086 18088
addS 17620 0
law 18090
subst 18060 18081 18078 18089 18091
refl 18058
law 18093
subst 18079 18058 18078 18092 18094
= 17422 193
= 17421 1
* 243 1
* 2670 5
= 18099 1
+ 55 17417
+ 255 519
= 18102 17824
refl 18101
law 18104
subst 18103 55 1 7942 18105
spec 14322 1 17799
subst 18100 18101 17620 18106 18107
= 17421 64
refl 18052
law 18110
subst 18109 193 243 16690 18111
subst 18097 18098 17620 18108 18112
refl 18053
law 18114
subst 18096 18052 17620 18113 18115
subst 18057 18078 18058 18095 18116
subst 18057 18058 17890 18077 18117
refl 18054
law 18119
subst 18056 18053 17890 18118 18120
* 1 17422
= 17423 18122
s 193
= 11159 1
+ 243 51
+ 2670 51
= 18127 1
+ 51 2149
+ 51 2667
= 18130 243
refl 18129
law 18132
subst 18131 2149 243 16674 18133
spec 16111 51 16669
subst 18128 18129 17889 18134 18135
s 243
= 1 18127
+ 243 0
s 18139
+ 2670 0
s 18141
= 18142 193
add0 243
law 18144
refl 18140
law 18146
subst 18143 18139 243 18145 18147
addS 243 0
law 18149
subst 18128 18140 18137 18148 18150
refl 18126
law 18152
subst 18138 18126 18137 18151 18153
= 11159 193
refl 18124
law 18156
subst 18155 193 243 16690 18157
subst 18125 18137 18126 18154 18158
subst 18125 18126 17889 18136 18159
* 18124 18053
refl 18161
law 18162
subst 18123 18124 17889 18160 18163
subst 17424 18054 17891 18121 18164
subst 17424 17891 17432 18051 18165
subst 17424 17432 17435 17888 18166
subst 17420 193 5 7421 18167
mp 17413 17414 18168
intro 18169
mp 17410 2621 18170
intro 18171
gen 18172
mp 196 7407 18173
intro 18174
dne 18175
intro 18176
gen 18177
mp 527 17404 18178
intro 18179
spec 198 1 2621
mp 192 18181 7355
intro 18182
gen 18183
mp 518 18180 18184
intro 18185
imp 505 89
all 18187
= 12819 17
imp 18189 89
all 18190
imp 18191 89
imp 18192 89
imp 781 18193
imp 18194 89
imp 18195 89
all 18196
imp 18197 89
* 193 5
spec 495 18199 2621
spec 18198 17 18200
imp 789 89
all 18202
imp 18203 89
spec 18202 1 2621
imp 12826 789
* 552 1
+ 18207 5
= 18208 270
imp 18209 89
all 18210
imp 18211 89
imp 18212 89
imp 10647 18213
imp 18214 89
imp 18215 10656
all 18216
= 498 689
imp 18218 89
all 18219
imp 18220 89
imp 18221 89
imp 280 18222
imp 18223 89
= 689 282
imp 18225 89
all 18226
imp 18227 89
imp 18228 89
imp 280 18229
imp 18230 89
imp 18224 18231
all 18232
all 18233
spec 509 112 2621
spec 18234 17 18235
spec 18217 5 18236
spec 18206 1 18237
mp 505 18238 2621
mp 289 18205 18239
intro 18240
mp 18204 2621 18241
intro 18242
gen 18243
mp 18188 18201 18244
intro 18245
dne 18246
gen 18247
gen 18248
gen 18249
mp 516 18186 18250
intro 18251
mp 504 2621 12965
intro 18253
dne 18254
mp 280 2621 18255
mp 502 2621 2621
intro 18257
intro 18258
mp 504 2621 18259
intro 18260
dne 18261
spec 635 1 2621
= 1 12978
subst 18264 498 127 2621 12986
subst 7075 498 282 12987 18265
mp 283 18263 18266
intro 18267
mp 637 2621 18268
intro 18269
gen 18270
mp 501 18262 18271
intro 18272
dne 18273
mp 286 18256 18274
intro 18275
intro 18276
gen 18277
gen 18278
gen 18279
gen 18280
mp 510 18252 18281
intro 18282
= 484 168
imp 18284 89
all 18285
imp 18286 89
imp 18287 89
imp 482 18288
imp 18289 89
imp 18290 89
all 18291
imp 18292 89
imp 494 18293
all 18294
= 7426 0
imp 18296 89
all 18297
imp 18298 89
imp 18299 89
imp 7425 18300
imp 18301 89
imp 18302 89
all 18303
imp 18304 89
ind 494
+ 58 0
= 18307 0
imp 18308 89
all 18309
imp 18310 89
imp 18311 89
imp 435 18312
imp 18313 89
spec 18303 0 2621
mp 435 2621 16634
* 193 0
+ 18317 0
= 18318 0
spec 18309 0 2621
* 6 0
+ 18321 0
= 18322 1
mul0 193
law 18324
add0 18317
law 18326
subst 18323 18317 0 18325 18327
mp 18319 18320 18328
intro 18329
mp 18311 18316 18330
intro 18331
mp 18314 18315 18332
intro 18333
mp 18305 18306 18334
+ 736 5
= 18336 314
imp 18337 89
all 18338
imp 18339 89
imp 18340 89
imp 7441 18341
imp 18342 89
imp 18343 89
all 18344
imp 18345 89
mp 488 2621 2621
intro 18347
intro 18348
mp 490 2621 18349
intro 18350
dne 18351
+ 13017 5
= 18353 316
imp 18354 89
all 18355
imp 18356 89
imp 18357 89
imp 7456 18358
imp 18359 89
imp 18360 89
all 18361
imp 18362 89
= 6 314
imp 18364 89
= 10862 316
imp 18366 89
all 18367
imp 18368 89
+ 736 168
= 18370 314
imp 18371 89
all 18372
imp 18373 89
imp 18374 89
imp 18369 18375
imp 18376 89
spec 18361 6 2621
imp 6567 89
= 10867 5
imp 18380 89
all 18381
imp 18382 89
imp 18379 18383
imp 6341 18384
spec 210 6 2621
spec 18385 314 18386
mp 12178 18387 2621
mp 18365 18388 2621
mp 18369 2621 18389
+ 483 6
= 18391 168
spec 18372 1 2621
+ 317 168
= 18394 1
s 484
s 13008
= 18397 193
refl 18396
law 18399
subst 18398 484 17 2621 18400
addS 483 5
law 18402
subst 18395 18396 168 18401 18403
mp 18392 18393 18404
intro 18405
mp 18374 18390 18406
intro 18407
mp 18377 18378 18408
intro 18409
mp 18363 2621 18410
intro 18411
+ 736 0
= 18413 314
imp 18414 89
all 18415
imp 18416 89
imp 18417 89
imp 7034 18418
imp 18419 89
spec 18361 0 2621
spec 435 112 2621
mp 7034 2621 18422
* 314 193
+ 18424 0
= 18425 168
spec 18415 193 2621
+ 13431 0
= 18428 1
+ 483 314
= 13276 1
+ 64 1
+ 64 168
= 18432 18433
= 1 316
= 1 168
refl 6
law 18437
subst 18436 6 314 2621 18438
subst 18435 314 6 18439 6443
+ 58 6
refl 18441
law 18442
subst 18434 6 314 18440 18443
subst 18431 18391 168 18404 18444
mulS 314 1
law 18446
add0 18424
law 18448
subst 18429 18424 18430 18447 18449
subst 18429 18430 168 18445 18450
mp 18426 18427 18451
intro 18452
mp 18417 18423 18453
intro 18454
mp 18420 18421 18455
intro 18456
mp 18363 2621 18457
intro 18458
mp 18365 18412 18459
intro 18460
dne 18461
mp 18363 2621 18462
intro 18463
gen 18464
mp 487 18352 18465
intro 18466
dne 18467
intro 18468
mp 490 2621 13167
intro 18470
dne 18471
mp 482 18469 18472
mp 18346 2621 18473
intro 18474
gen 18475
mp 493 2621 18476
intro 18477
dne 18478
intro 18479
gen 18480
mp 18295 18335 18481
gen 18482
mp 496 18283 18483
intro 18484
= 8 314
imp 18486 89
all 18487
imp 18488 89
imp 18489 464
imp 379 18490
all 18491
imp 18492 468
imp 18493 89
imp 18494 89
imp 379 18495
imp 18496 89
imp 18497 89
all 18498
imp 18499 89
imp 476 18500
all 18501
imp 1634 464
imp 379 18503
all 18504
imp 18505 200
imp 18506 89
imp 18507 89
imp 379 18508
imp 18509 89
imp 18510 89
all 18511
imp 18512 89
ind 476
= 59 168
imp 18515 89
all 18516
imp 18517 89
imp 1634 18518
imp 379 18519
all 18520
imp 102 89
imp 18521 18522
imp 18523 89
imp 18524 89
imp 435 18525
imp 18526 89
spec 18511 193 2621
spec 181 0 2621
spec 4566 0 7570
mp 379 18530 2621
mp 1634 18531 2621
mp 1661 18529 18532
intro 18533
dne 18534
intro 18535
intro 18536
gen 18537
mp 18521 2621 18538
mp 102 18539 12801
intro 18540
mp 18524 18316 18541
intro 18542
mp 18527 18528 18543
intro 18544
mp 18513 18514 18545
= 8 316
imp 18547 89
all 18548
imp 18549 89
imp 18550 464
imp 379 18551
all 18552
imp 18553 5008
imp 18554 89
imp 18555 89
imp 379 18556
imp 18557 89
imp 18558 89
all 18559
imp 18560 89
* 5 168
= 243 18562
imp 18563 89
all 18564
imp 18565 89
* 17 314
= 59 18567
imp 18568 89
all 18569
imp 18570 89
imp 18489 18571
imp 379 18572
all 18573
= 113 18562
imp 18575 89
all 18576
imp 18577 89
imp 18578 89
imp 18574 18579
imp 18580 89
imp 18581 89
imp 18566 18582
imp 18583 89
spec 18559 17866 2621
spec 442 6 8523
mp 379 18586 2621
spec 435 5 2621
mp 7375 18587 18588
mp 18566 2621 18589
imp 18436 89
= 70 112
imp 18592 89
all 18593
imp 18594 89
= 70 148
imp 18596 89
all 18597
imp 18598 89
imp 18595 18599
spec 456 1 2621
spec 455 5 18601
spec 18600 168 18602
imp 543 587
imp 379 18604
spec 18605 1 2621
mp 379 18606 2621
spec 458 17 15945
spec 209 168 15943
mp 18489 18609 2621
mp 18591 18610 2621
mp 482 18608 18611
mp 347 18607 18612
mp 464 18603 18613
mp 18571 2621 18614
intro 18615
= 64 18562
spec 18569 5 2621
= 6896 18567
subst 5076 1 168 2621 5078
* 1 314
= 483 18621
spec 66 168 2621
spec 18622 5 18623
subst 18619 168 1 18620 18624
mp 18617 18618 18625
intro 18626
mp 18571 2621 18627
intro 18628
mp 18591 18616 18629
intro 18630
dne 18631
intro 18632
intro 18633
gen 18634
mp 18574 2621 18635
= 8 18562
imp 18637 89
all 18638
imp 18639 89
spec 7738 1 7739
spec 5968 17866 18641
mp 121 18642 2621
spec 385 1 2621
spec 384 6 18644
mp 7375 18645 18588
mp 18640 18643 18646
mp 18578 18636 18647
intro 18648
mp 18581 18590 18649
intro 18650
mp 18584 18585 18651
intro 18652
intro 18653
mp 121 2621 2621
intro 18655
intro 18656
mp 469 2621 18657
intro 18658
dne 18659
mp 121 18654 18660
intro 18661
mp 467 2621 2621
intro 18663
intro 18664
mp 469 2621 18665
intro 18666
dne 18667
mp 467 18662 18668
intro 18669
mp 470 2621 2621
intro 18671
intro 18672
mp 472 2621 18673
intro 18674
dne 18675
mp 470 18670 18676
intro 18677
mp 472 2621 12139
intro 18679
dne 18680
mp 379 18678 18681
intro 18682
mp 473 18683 2621
mp 18561 2621 18684
intro 18685
gen 18686
mp 475 2621 18687
intro 18688
dne 18689
intro 18690
gen 18691
mp 18502 18546 18692
gen 18693
mp 478 18485 18694
intro 18695
+ 2672 1
= 18697 2667
imp 18698 89
all 18699
imp 18700 89
= 9375 18
imp 18702 89
all 18703
imp 18704 89
imp 18705 2657
all 18706
spec 166 5 2621
spec 18707 1 18708
spec 164 51 18709
= 169 2667
imp 18711 89
all 18712
imp 18713 89
= 18697 168
imp 18715 89
all 18716
imp 18717 89
+ 9329 1
= 18719 314
imp 18720 89
all 18721
imp 18722 89
= 18719 5
imp 18724 89
all 18725
imp 18726 89
imp 6341 18727
imp 18723 18728
+ 9364 1
= 18730 17
imp 18731 89
all 18732
imp 18733 89
= 18730 5
imp 18735 89
all 18736
imp 18737 89
imp 108 18738
imp 18734 18739
all 18740
spec 125 2667 2621
spec 18741 6 18742
spec 18729 2149 18743
= 2667 6
imp 6568 18727
spec 110 2667 2621
spec 18746 6 18747
subst 18436 6 2670 6583 18438
subst 6568 2670 6 18749 2676
mp 18745 18748 18750
mp 18718 18744 18751
= 7 2667
imp 18753 89
all 18754
imp 18755 89
imp 186 6341
imp 7083 18757
spec 7784 193 7785
spec 18758 2149 18759
mp 173 18760 2621
= 193 2149
imp 16672 186
spec 110 193 2621
spec 18763 2149 18764
subst 16675 2149 243 16674 16688
subst 16672 243 2149 18766 16690
mp 18762 18765 18767
mp 18756 18761 18768
mp 18714 18752 18769
mp 18701 18710 18770
intro 18771
gen 18772
gen 18773
mp 460 18696 18774
intro 18775
= 6557 528
imp 18777 89
all 18778
imp 18779 89
* 112 64
= 18781 69
spec 18778 64 2621
* 127 6415
= 18784 1
* 445 5
* 1520 17
= 18787 6896
refl 18786
law 18789
subst 18788 445 17 2621 18790
= 1 18787
spec 9251 5 9257
subst 18792 18786 18781 18793 18790
subst 18785 18786 69 18791 18794
mp 18782 18783 18795
intro 18796
mp 18780 2621 18797
intro 18798
gen 18799
mp 448 2621 18800
intro 18801
dne 18802
intro 18803
gen 18804
gen 18805
gen 18806
mp 457 18776 18807
intro 18808
+ 16231 1
= 18810 69
imp 18811 89
all 18812
imp 18813 89
= 243 16231
imp 18815 89
all 18816
imp 18817 89
= 18810 5
imp 18819 89
all 18820
imp 18821 89
imp 18822 379
imp 18818 18823
spec 4567 16231 4568
spec 18824 59 18825
= 51 16231
= 51 1
imp 18828 379
spec 110 51 2621
spec 18829 16231 18830
= 1 16231
refl 16231
law 18833
subst 18832 16231 51 16246 18834
mp 18827 18831 18835
mp 18818 18826 18836
= 18810 148
imp 18838 89
all 18839
imp 18840 89
imp 379 18841
imp 664 18842
= 13699 1520
imp 18844 89
all 18845
imp 18846 89
imp 108 18847
imp 539 18848
all 18849
spec 13714 5 13715
spec 18850 51 18851
spec 18843 1 18852
mp 247 18853 2621
mp 379 18854 2621
mp 18814 18837 18855
intro 18856
intro 18857
gen 18858
gen 18859
mp 444 18809 18860
intro 18861
gen 7381
mp 436 18862 18863
intro 18864
= 51 262
imp 18866 89
all 18867
imp 18868 89
imp 18869 89
imp 260 18870
imp 18871 89
= 51 282
imp 18873 89
all 18874
imp 18875 89
imp 18876 89
imp 280 18877
imp 18878 89
s 348
+ 18880 1
= 18881 296
imp 18882 89
all 18883
imp 18884 89
+ 301 348
= 51 18886
imp 18887 89
all 18888
imp 18889 89
imp 18890 89
imp 18885 18891
imp 18892 89
imp 18879 18893
imp 398 18894
all 18895
all 18896
imp 18872 89
imp 18897 18898
imp 18899 89
imp 18900 89
imp 18872 18901
imp 18902 89
imp 18903 89
all 18904
imp 18905 89
spec 428 51 2621
s 16231
= 238 18908
imp 18909 89
all 18910
imp 18911 89
* 1 18908
+ 18913 51
= 51 18914
imp 18915 89
all 18916
imp 18917 89
imp 18918 89
imp 18912 18919
imp 18920 89
* 168 51
s 18922
= 7 18923
imp 18924 89
all 18925
imp 18926 89
* 1 18923
+ 18928 5
= 51 18929
imp 18930 89
all 18931
imp 18932 89
imp 18933 89
imp 18927 18934
imp 18935 89
s 1662
+ 18937 1
* 294 51
s 18939
= 18938 18940
imp 18941 89
all 18942
imp 18943 89
* 1 18940
+ 18945 1662
= 51 18946
imp 18947 89
all 18948
imp 18949 89
imp 18950 89
imp 18944 18951
imp 18952 89
imp 18936 18953
imp 398 18954
all 18955
all 18956
imp 18921 89
imp 18957 18958
imp 18959 89
imp 18960 89
imp 18921 18961
imp 18962 89
spec 18904 51 2621
+ 237 0
= 18965 18908
spec 18910 0 2621
= 18965 1
+ 51 51
= 1 18908
= 18908 1
= 1 18969
= 18969 1
+ 51 0
s 18974
= 18975 193
add0 51
law 18977
refl 18975
law 18979
subst 18976 18974 51 18978 18980
addS 51 0
law 18982
subst 18973 18975 237 18981 18983
refl 18969
law 18985
subst 18972 18969 237 18984 18986
= 18908 193
refl 18908
law 18989
subst 18988 16231 51 16246 18990
subst 18971 237 18969 18987 18991
subst 18970 18908 18969 18992 18990
+ 18969 0
add0 18969
law 18995
= 18965 5426
refl 18965
law 18998
subst 18997 237 18969 18987 18999
subst 18968 18994 18969 18996 19000
subst 18968 18969 18908 18993 19001
mp 18966 18967 19002
intro 19003
mp 18912 2621 19004
* 0 18908
+ 19006 51
= 51 19007
spec 18916 0 2621
= 1 19007
= 19007 1
+ 0 51
spec 3 51 2621
= 19007 2149
= 19006 1
* 0 18969
spec 49 18969 2621
= 19006 48
refl 19006
law 19019
subst 19018 18908 18969 18992 19020
subst 19015 19016 0 19017 19021
refl 19007
law 19023
subst 19014 19006 0 19022 19024
subst 19011 19012 51 19013 19025
subst 19010 19007 51 19026 19024
mp 19008 19009 19027
intro 19028
mp 18918 19005 19029
intro 19030
mp 18921 2621 19031
mp 18957 2621 12229
mp 18921 19033 19031
intro 19034
mp 18960 19032 19035
intro 19036
mp 18963 18964 19037
intro 19038
mp 18906 18907 19039
intro 19040
gen 19041
mp 431 18865 19042
intro 19043
= 1605 17
imp 19045 89
all 19046
imp 19047 89
= 113 148
imp 19049 89
all 19050
imp 19051 89
= 128 146
imp 19053 89
all 19054
imp 19055 89
imp 6181 800
imp 19056 19057
spec 7738 70 7739
spec 19058 5 19059
= 128 1520
imp 19061 89
all 19062
imp 19063 89
imp 379 19064
spec 385 17 2621
spec 19065 1 19066
mp 379 19067 7299
mp 19052 19060 19068
= 148 1
imp 19070 6181
spec 110 70 2621
spec 19071 5 19072
mp 387 19073 2621
mp 19048 19069 19074
intro 19075
mul0 17
law 19077
= 148 445
refl 70
law 19080
subst 19079 1 0 2621 19081
subst 19070 5342 0 19078 19082
= 1 148
subst 19084 70 5 2621 19081
subst 1527 70 0 19083 19085
mp 253 2621 19086
intro 19087
mp 192 19076 19088
mp 117 2621 19089
intro 19090
gen 19091
mp 389 2621 19092
intro 19093
dne 19094
intro 19095
intro 19096
gen 19097
gen 19098
mp 394 19044 19099
intro 19100
+ 6537 1
= 19102 69
imp 19103 89
all 19104
imp 19105 89
= 25 6537
imp 19107 89
all 19108
imp 19109 89
= 113 6539
imp 19111 89
all 19112
imp 19113 89
+ 6539 1
= 19115 5
imp 19116 89
all 19117
imp 19118 89
imp 19119 121
imp 19114 19120
spec 5969 14157 5970
spec 19121 59 19122
= 5 14157
imp 1527 121
spec 110 5 2621
spec 19125 14157 19126
= 1 6537
refl 14157
law 19129
subst 19128 14157 5 9051 19130
mp 19124 19127 19131
mp 19110 19123 19132
= 19115 148
imp 19134 89
all 19135
imp 19136 89
imp 379 19137
imp 4931 19138
all 6203
= 2183 148
imp 19141 89
all 19142
imp 19143 89
imp 108 19144
imp 7074 19145
all 19146
all 19147
spec 157 5 2621
spec 19148 5 19149
spec 19140 51 19150
spec 19139 1 19151
mp 12170 19152 12172
mp 379 19153 2621
mp 19106 19133 19154
intro 19155
gen 19156
gen 19157
mp 386 19101 19158
intro 19159
mp 366 2621 2621
intro 19161
intro 19162
mp 368 2621 19163
intro 19164
dne 19165
mp 363 2621 2621
intro 19167
intro 19168
mp 365 19166 19169
intro 19170
dne 19171
mp 242 19172 2621
mp 247 19173 2621
intro 19174
intro 19175
intro 19176
gen 19177
gen 19178
gen 19179
mp 375 19160 19180
intro 19181
imp 5076 89
spec 209 5 15943
imp 468 347
spec 206 5 2621
spec 19185 1 19186
mp 200 19187 2621
mp 204 19184 19188
spec 19125 1 19126
subst 5076 1 5 2621 5078
mp 104 19190 19191
mp 108 2621 19192
intro 19193
mp 19183 19189 19194
intro 19195
gen 19196
gen 19197
mp 236 19182 19198
intro 19199
imp 1424 216
imp 132 191
imp 19202 89
imp 19201 19203
imp 19204 89
imp 19205 89
all 19206
imp 19207 89
spec 19206 1 2621
intro 2621
mp 220 2621 19210
mp 117 2621 2621
intro 19212
dne 19213
intro 19214
mp 221 19211 19215
intro 19216
mp 224 19209 19217
intro 19218
mp 19208 2621 19219
intro 19220
gen 19221
mp 203 19188 19222
intro 19223
dne 19224
mp 227 2621 19225
intro 19226
= 5426 5
imp 204 19228
imp 108 1652
imp 19230 89
imp 19229 19231
imp 19232 89
spec 225 0 2621
= 6569 1
spec 213 5 5946
mp 204 19236 2621
mp 108 19237 2621
subst 19235 1 5 19238 16680
intro 19239
mp 19229 2621 19240
mp 19230 19241 5411
intro 19242
mp 19233 19234 19243
intro 19244
mp 227 2621 19245
intro 19246
mp 200 19227 19247
intro 19248
dne 19249
gen 19250
gen 19251
mp 229 19200 19252
intro 19253
spec 7784 1 7785
spec 15729 5 19255
spec 11140 1 11141
mp 108 19257 2621
mp 187 19258 2621
mp 186 19256 19259
mp 204 19260 2621
mp 7770 7771 19261
intro 19262
dne 19263
intro 19264
intro 19265
gen 19266
gen 19267
mp 215 19254 19268
intro 19269
mp 192 18181 2621
spec 1580 1 2621
+ 316 5
= 19273 1
= 1 133
refl 135
law 19276
subst 19275 135 17 2621 19277
subst 1468 17 135 19278 4859
= 19273 128
+ 51 6533
+ 112 193
+ 127 6
= 1 19283
= 19283 1
+ 127 2670
= 19286 1
+ 51 6495
= 19288 243
spec 14549 1 14550
refl 9355
law 19291
subst 19289 113 6533 19290 19292
+ 127 243
+ 51 128
= 19294 19295
spec 14561 51 14562
spec 19296 1 19297
subst 19287 9355 19281 19293 19298
= 19283 128
refl 19282
law 19301
subst 19300 193 243 16690 19302
subst 19285 9354 19281 19299 19303
subst 19284 19282 19281 19304 19302
+ 9303 1
+ 9352 5
= 19307 1
+ 9352 1
= 19309 19295
spec 16112 112 16113
spec 19310 1 19311
subst 19308 9355 19281 19293 19312
= 19273 13
refl 315
law 19315
subst 19314 314 9303 15133 19316
subst 19274 19306 19281 19313 19317
subst 19274 19281 19282 19305 19318
subst 19280 193 5 7421 19319
subst 19274 135 17 19279 19320
mp 1362 19272 19321
intro 19322
mp 1582 2621 19323
intro 19324
gen 19325
mp 196 19271 19326
intro 19327
dne 19328
mp 1365 2621 19329
intro 19330
= 112 113
subst 19332 0 1 5079 9089
subst 2669 25 5 2621 19333
mp 37 2621 19334
intro 19335
dne 19336
mp 1365 2621 19337
intro 19338
mp 192 19331 19339
intro 19340
dne 19341
mp 1365 2621 19342
intro 19343
gen 19344
mp 107 2621 19345
intro 19346
dne 19347
intro 19348
intro 19349
gen 19350
gen 19351
mp 211 19270 19352
intro 19353
= 8 168
imp 19355 89
all 19356
imp 19357 89
imp 1441 19358
all 19359
imp 206 19360
all 19361
imp 97 89
imp 19363 1634
all 19364
ind 206
mp 97 2621 4861
intro 19367
dne 19368
intro 19369
gen 19370
mp 19365 19366 19371
= 25 314
imp 19373 89
all 19374
imp 19375 89
spec 174 17 7909
spec 5009 1 2621
imp 800 7058
spec 175 17 2621
spec 19379 1 19380
mp 121 19381 2621
subst 1369 193 5 7421 19382
mp 1365 2621 19383
intro 19384
mp 468 19378 19385
mp 347 19377 19386
subst 18550 193 5 7421 19387
mp 19376 2621 19388
intro 19389
gen 19390
mp 196 19271 19391
intro 19392
dne 19393
mp 19358 2621 19394
intro 19395
spec 97 6 2621
subst 18489 0 1 5079 19397
mp 19358 2621 19398
intro 19399
mp 192 19396 19400
intro 19401
dne 19402
intro 19403
gen 19404
intro 19405
gen 19406
mp 19362 19372 19407
mp 207 19354 19408
intro 19409
= 193 0
imp 19411 89
= 6 193
imp 19413 89
all 19414
imp 19415 89
imp 19412 19416
imp 198 19417
all 19418
imp 1652 89
= 0 193
imp 19421 89
all 19422
imp 19423 89
imp 19420 19424
ind 198
mp 1652 2621 4837
intro 19427
dne 19428
intro 19429
mp 19425 19426 19430
= 193 193
spec 19414 1 2621
refl 193
law 19434
mp 19432 19433 19435
intro 19436
intro 19437
intro 19438
gen 19439
mp 19419 19431 19440
mp 199 19410 19441
intro 19442
mp 186 19256 2621
spec 110 1 2621
spec 109 5 19445
subst 1487 5 1 2621 3210
mp 5076 19446 19447
mp 204 19444 19448
mp 7770 7771 19449
intro 19450
intro 19451
gen 19452
gen 19453
mp 190 19443 19454
intro 19455
nz 1
law 19457
+ 5 193
= 19459 6569
+ 1 6
= 19461 5426
= 6 0
imp 19462 19463
+ 1 168
= 19465 13
= 168 5
imp 19466 19467
all 19468
spec 46 193 2621
spec 19469 0 19470
spec 19464 5 19471
+ 17 6
= 19473 1
= 1 6571
refl 6569
law 19476
subst 19475 6569 5 6575 19477
subst 16648 5 6569 19478 2621
+ 17 2670
= 19480 1
+ 17 243
= 19482 16657
spec 14403 51 14404
spec 19483 1 19484
subst 19481 15589 16645 16655 19485
= 19473 25
refl 19459
law 19488
subst 19487 193 243 16690 19489
subst 19474 15588 16645 19486 19490
subst 19474 16645 7 16667 19491
subst 19474 7 6569 19479 19492
mp 19460 19472 19493
mp 19411 19458 19494
mp 89 2621 19495
intro 19496
gen 19497
mp 179 2621 19498
intro 19499
dne 19500
intro 19501
gen 19502
mp 182 19456 19503
intro 19504
spec 7081 1 2621
= 6666 193
subst 7674 25 5 2621 7677
subst 1487 5 25 19508 3210
= 6666 1
+ 51 42
s 25
= 1 6667
= 6667 1
+ 42 51
+ 7613 51
= 19516 1
+ 1 6529
spec 15590 17 15592
+ 1 2672
+ 5 9329
= 19521 8
refl 19520
law 19523
subst 19522 2672 6529 9328 19524
= 7614 14401
spec 22 17 14107
spec 19526 51 19527
subst 19517 19520 19518 19525 19528
subst 19517 19518 19511 19519 19529
s 42
= 1 19516
+ 42 0
s 19533
+ 7613 0
s 19535
= 19536 193
add0 42
law 19538
refl 19534
law 19540
subst 19537 19533 42 19539 19541
addS 42 0
law 19543
subst 19517 19534 19531 19542 19544
refl 19515
law 19546
subst 19532 19515 19531 19545 19547
= 6667 193
refl 19512
law 19550
subst 19549 25 42 7675 19551
subst 19514 19531 19515 19548 19552
subst 19514 19515 19511 19530 19553
subst 19513 19512 19511 19554 19551
+ 9303 5
= 19556 1
+ 51 135
= 19558 243
refl 16657
law 19560
subst 19559 25 42 7675 19561
= 19306 9355
spec 16112 17 16113
spec 19563 1 19564
subst 19557 16657 19511 19562 19565
= 6666 13
refl 169
law 19568
subst 19567 168 6529 9343 19569
subst 19510 16656 19511 19566 19570
subst 19510 19511 19512 19555 19571
subst 19507 25 5 19509 19572
mp 170 19506 19573
intro 19574
mp 7083 2621 19575
intro 19576
gen 19577
mp 107 2621 19578
intro 19579
dne 19580
intro 19581
gen 19582
gen 19583
mp 176 19505 19584
intro 19585
spec 130 1 2621
+ 113 5
= 19588 18
= 9375 113
= 6495 112
imp 19590 19591
= 11689 8
= 11688 5
imp 19593 19594
all 19595
spec 40 113 2621
spec 19596 17 19597
spec 19592 5 19598
+ 6495 17
= 19600 1
+ 1 7613
+ 133 5
= 1 19603
= 19603 1
+ 7636 5
= 19606 1
+ 5 6533
spec 32 112 14419
+ 17 6495
= 19610 25
refl 14401
law 19612
subst 19611 113 6533 19290 19613
+ 17 128
= 7637 19615
spec 14065 112 14066
spec 19616 1 19617
subst 19607 14401 19608 19614 19618
subst 19607 19608 19602 19609 19619
= 19603 13
spec 14549 5 14550
refl 159
law 19623
subst 19621 135 7613 19622 19624
subst 19605 7614 19602 19620 19625
subst 19604 159 19602 19626 19624
+ 6533 5
+ 5 127
+ 19629 17
= 19630 1
+ 1 135
+ 5 133
= 19633 8
refl 19632
law 19635
subst 19634 135 7613 19622 19636
+ 19629 1
= 19638 9358
spec 22 112 14107
spec 19639 5 19640
subst 19631 19632 19602 19637 19641
= 19600 42
refl 19588
law 19644
subst 19643 113 6533 19290 19645
subst 19601 19628 19602 19642 19646
subst 19601 19602 159 19627 19647
subst 19601 159 18 2621 19648
mp 19589 19599 19649
mp 114 19587 19650
intro 19651
mp 132 2621 19652
intro 19653
gen 19654
mp 162 2621 19655
intro 19656
dne 19657
intro 19658
gen 19659
gen 19660
gen 19661
mp 167 19586 19662
intro 19663
= 2072 146
imp 19665 89
all 19666
imp 19667 89
= 1938 1166
imp 19669 89
all 19670
imp 19671 89
+ 1662 6557
+ 1166 19673
= 19674 146
spec 19670 19673 2621
+ 10682 64
+ 1937 19677
= 19678 1086
= 1 13953
refl 646
law 19681
subst 19680 646 127 2621 19682
subst 6796 127 646 19683 7204
* 13953 5
+ 10682 19685
+ 1937 19686
* 13953 1
= 19687 19688
= 1 6495
refl 113
law 19691
subst 19690 113 17 2621 19692
subst 1468 17 113 19693 4859
= 19687 1
+ 1662 941
+ 7257 19696
+ 64 19697
* 646 113
* 13953 6495
= 1 19700
= 19700 1
+ 5 399
* 19703 6533
+ 17 270
* 19705 19629
= 19706 1
+ 64 1662
+ 7257 941
+ 19708 19709
+ 6415 10682
+ 981 10590
+ 19711 19712
= 19713 1
+ 1662 19709
+ 64 19715
+ 10682 19712
+ 6415 19717
= 19718 6426
+ 10682 7980
+ 981 16097
= 19720 19721
spec 17096 7257 17097
spec 19722 941 19723
refl 19716
law 19725
subst 19719 19715 19697 19724 19726
+ 19711 1
+ 6415 16097
= 19728 19729
spec 14918 1662 14919
spec 19730 19709 19731
subst 19714 19716 19698 19727 19732
* 5 6533
* 399 6533
+ 19734 19735
* 17 19629
* 270 19629
+ 19737 19738
= 19739 1
+ 19708 19735
+ 19711 19738
= 19742 19728
= 19738 1
+ 4121 1166
+ 3987 1937
= 19746 1
+ 7257 1166
+ 981 1937
= 19749 7980
spec 14632 112 14633
refl 19748
law 19752
subst 19750 1166 941 19751 19753
+ 1 1937
= 19746 19755
refl 19745
law 19757
subst 19756 4121 7257 14634 19758
subst 19747 19748 19709 19754 19759
* 270 8
+ 3987 14631
= 19761 19762
* 689 8
+ 4483 17240
= 19764 19765
all 19766
spec 74 399 2621
spec 19767 1 19768
spec 19763 112 19769
subst 19744 19745 19709 19760 19770
refl 19741
law 19772
subst 19743 19735 19709 19771 19773
+ 1 19738
= 19739 19775
= 19737 1
+ 59 1662
+ 69 10682
= 19779 16933
refl 19778
law 19781
subst 19780 59 64 16153 19782
spec 14173 1 14174
spec 72 112 19784
subst 19777 19778 19708 19783 19785
refl 19736
law 19787
subst 19776 19734 19708 19786 19788
subst 19740 19741 19710 19774 19789
* 19705 1
+ 70 14631
= 19791 19792
* 135 1
+ 445 59
= 19794 19795
all 19796
spec 80 5 2621
spec 19797 399 19798
spec 19793 6533 19799
subst 19707 19736 19710 19790 19800
subst 19707 19710 19698 19733 19801
* 19703 113
* 19705 6495
= 19804 19791
refl 19803
law 19806
subst 19805 113 6533 19290 19807
* 1 6495
= 19700 19809
spec 14265 5 14266
refl 19699
law 19812
subst 19810 646 19703 19811 19813
subst 19702 19803 19704 19808 19814
subst 19702 19704 19698 19802 19815
subst 19701 19699 19698 19816 19813
+ 7257 1662
+ 64 19818
+ 941 19819
+ 981 10682
+ 6415 19821
+ 10590 19822
= 19823 1
+ 941 19818
+ 64 19825
+ 10590 19821
+ 6415 19827
= 19828 6426
= 19827 1
+ 941 1662
+ 7257 19831
+ 10590 10682
+ 981 19833
= 19834 7980
+ 10590 1
+ 1 10590
= 19836 19837
spec 15 941 2621
spec 19838 1662 19839
refl 19832
law 19841
subst 19835 19831 19696 19840 19842
+ 10590 7980
+ 981 19836
= 19844 19845
+ 10617 8
+ 10617 1
+ 5 19848
= 19847 19849
all 19850
spec 34 941 2621
spec 19851 7257 19852
spec 19846 1662 19853
subst 19830 19832 19697 19843 19854
refl 19826
law 19856
subst 19829 19825 19697 19855 19857
+ 10590 6426
+ 6415 19836
= 19859 19860
spec 19851 64 19852
spec 19861 19818 19862
subst 19824 19826 19698 19858 19863
* 646 1
+ 1662 19865
+ 941 19866
+ 10590 19686
= 19868 19836
= 19686 1
+ 64 7257
+ 1662 19871
+ 6415 981
+ 10682 19873
= 19874 1
+ 1662 7257
+ 64 19876
+ 10682 981
+ 6415 19878
= 19879 6426
spec 16934 7257 16935
refl 19877
law 19882
subst 19880 19876 19818 19881 19883
+ 10682 6426
= 19885 19729
spec 17096 64 17097
spec 19886 7257 19887
subst 19875 19877 19819 19884 19888
= 19686 16097
= 19685 1
* 19703 1
* 19705 5
= 19893 1
+ 59 4121
+ 69 3987
= 19896 1
+ 64 4121
+ 6415 3987
= 19899 6426
refl 19898
law 19901
subst 19900 4121 7257 14634 19902
= 19896 14638
refl 19895
law 19905
subst 19904 59 64 16153 19906
subst 19897 19898 19871 19903 19907
spec 19793 1 19799
subst 19894 19895 19871 19908 19909
= 19685 64
refl 19865
law 19912
subst 19911 646 19703 19811 19913
subst 19891 19892 19871 19910 19914
refl 19866
law 19916
subst 19890 19865 19871 19915 19917
subst 19870 19872 19819 19889 19918
refl 19867
law 19920
subst 19869 19866 19819 19919 19921
+ 1 19686
= 19687 19923
+ 1166 19866
refl 19925
law 19926
subst 19924 1166 941 19751 19927
subst 19695 19867 19820 19922 19928
subst 19695 19820 19698 19864 19929
subst 19695 19698 19699 19817 19930
subst 19689 113 17 19694 19931
subst 19679 646 127 19684 19932
mp 19675 19676 19933
intro 19934
mp 19672 2621 19935
intro 19936
gen 19937
mp 116 2621 19938
intro 19939
dne 19940
mp 19668 2621 19941
intro 19942
gen 19943
mp 131 2621 19944
intro 19945
dne 19946
intro 19947
intro 19948
gen 19949
gen 19950
gen 19951
gen 19952
mp 158 19664 19953
intro 19954
= 7694 133
imp 19956 89
all 19957
imp 19958 89
+ 1169 1
= 19960 6635
imp 19961 89
all 19962
imp 19963 89
+ 6635 8
= 19965 133
spec 19962 8 2621
+ 1169 18
= 19968 6533
+ 13953 1
= 19968 19970
= 19968 1
+ 5 7653
+ 1 19973
+ 646 113
+ 13953 6495
= 1 19976
= 19976 1
+ 19703 6533
+ 19705 19629
= 19980 1
+ 1 7653
+ 5 19982
spec 32 7653 14419
+ 399 6533
+ 5 19985
+ 270 19629
+ 17 19987
= 19988 25
= 19987 1
+ 1 6635
+ 5 1169
= 19992 8
spec 14265 112 14266
refl 19991
law 19995
subst 19993 6635 7653 19994 19996
+ 689 8
+ 5 2307
= 19998 19999
all 20000
spec 34 399 2621
spec 20001 1 20002
spec 9320 112 20003
subst 19990 19991 19982 19997 20004
refl 19986
law 20006
subst 19989 19985 19982 20005 20007
+ 19705 1
+ 17 1899
= 20009 20010
spec 14065 399 14066
spec 20011 6533 20012
subst 19981 19986 19983 20008 20013
subst 19981 19983 19974 19984 20014
+ 19703 113
+ 19705 6495
= 20017 20009
refl 20016
law 20019
subst 20018 113 6533 19290 20020
+ 1 6495
= 19976 20022
refl 19975
law 20024
subst 20023 646 19703 19811 20025
subst 19978 20016 19979 20021 20026
subst 19978 19979 19974 20015 20027
subst 19977 19975 19974 20028 20025
+ 7653 13
+ 127 270
+ 20031 7652
= 20032 1
+ 1 19703
+ 112 20034
+ 5 19705
+ 127 20036
= 20037 1
+ 112 19703
+ 1 20039
+ 127 19705
+ 5 20041
= 20042 8
+ 127 25
= 20044 19615
spec 14561 5 14562
spec 20045 399 20046
refl 20040
law 20048
subst 20043 20039 19973 20047 20049
spec 9359 19703 14569
subst 20038 20040 19974 20050 20051
+ 399 13
+ 112 20053
+ 270 7652
+ 127 20055
= 20056 128
= 20055 1
+ 1 646
+ 5 13953
= 20060 8
refl 20059
law 20062
subst 20061 646 19703 19811 20063
spec 9320 5 20003
subst 20058 20059 20034 20064 20065
refl 20054
law 20067
subst 20057 20053 20034 20066 20068
+ 20031 1
+ 127 1899
= 20070 20071
+ 646 1
= 20073 14558
all 20074
spec 23 112 2621
spec 20075 399 20076
spec 20072 13 20077
subst 20033 20054 20035 20069 20078
subst 20033 20035 19974 20052 20079
+ 7653 8
+ 20031 18
= 20082 20070
refl 20081
law 20084
subst 20083 8 13 14361 20085
+ 1 18
= 19968 20087
refl 19965
law 20089
subst 20088 6635 7653 19994 20090
subst 19972 20081 20030 20086 20091
subst 19972 20030 19974 20080 20092
subst 19972 19974 19975 20029 20093
subst 19971 113 17 19694 20094
subst 19969 646 127 19684 20095
mp 19966 19967 20096
intro 20097
mp 19964 2621 20098
intro 20099
gen 20100
mp 116 2621 20101
intro 20102
dne 20103
mp 19959 2621 20104
intro 20105
gen 20106
mp 131 2621 20107
intro 20108
dne 20109
intro 20110
intro 20111
gen 20112
gen 20113
gen 20114
gen 20115
mp 145 19955 20116
intro 20117
= 9357 17
spec 7072 8 2621
+ 399 18
= 20121 1
= 20121 13
= 1 11688
subst 20124 6495 112 2621 11813
refl 112
law 20126
subst 6740 112 6495 20125 20127
+ 1 19629
+ 11688 5
= 1 20130
= 20130 1
+ 11975 5
= 20133 1
+ 5 7190
spec 32 127 14419
+ 17 646
= 20137 25
spec 9309 1 9310
refl 9358
law 20140
subst 20138 128 7190 20139 20141
+ 11975 1
+ 17 1283
= 20143 20144
spec 14065 127 14066
spec 20145 1 20146
subst 20134 9358 20135 20142 20147
subst 20134 20135 20129 20136 20148
= 20130 13
spec 9309 5 9310
refl 9375
law 20152
subst 20150 6495 19629 20151 20153
subst 20132 19638 20129 20149 20154
subst 20131 9375 20129 20155 20153
+ 127 13
+ 399 7652
= 20158 1
+ 5 11688
= 20160 8
refl 20022
law 20162
subst 20161 6495 19629 20151 20163
spec 9321 1 9322
spec 14560 5 20165
subst 20159 20022 20129 20164 20166
= 20121 1283
refl 9357
law 20169
subst 20168 8 13 14361 20170
subst 20122 20157 20129 20167 20171
subst 20122 20129 9375 20156 20172
subst 20123 6495 112 20128 20173
subst 20122 113 17 19694 20174
mp 20119 20120 20175
intro 20176
mp 7074 2621 20177
intro 20178
gen 20179
mp 116 2621 20180
intro 20181
dne 20182
mp 2657 2621 20183
intro 20184
gen 20185
mp 116 2621 20186
intro 20187
dne 20188
intro 20189
intro 20190
gen 20191
gen 20192
gen 20193
mp 126 20118 20194
intro 20195
spec 106 0 2621
= 6571 1
subst 20198 5 1 2621 6575
mp 19235 20197 20199
intro 20200
intro 20201
gen 20202
gen 20203
mp 111 20196 20204
intro 20205
= 2149 193
spec 100 51 2621
= 1 6
subst 20209 193 243 16690 19435
subst 16676 243 193 20210 16674
mp 20207 20208 20211
intro 20212
gen 20213
mp 103 20206 20214
intro 20215
spec 95 1 2621
mp 3 20217 6892
intro 20218
gen 20219
mp 98 20216 20220
intro 20221
= 5426 1
spec 90 0 2621
mp 20223 20224 16680
intro 20225
gen 20226
mp 93 20222 20227
intro 20228
* 69 193
* 5 193
* 17 20231
= 20230 20232
imp 84 20233
all 20234
* 59 0
* 1 0
* 5 20237
= 20236 20238
ind 84
* 69 0
= 20241 1
= 5342 70
= 1 5413
mul0 1
law 20245
refl 20237
law 20247
subst 20244 20237 0 20246 20248
refl 5413
law 20250
subst 20243 0 20237 20249 20251
= 1 5342
subst 20253 5413 0 5429 20251
subst 4755 5413 20238 20252 20254
mul0 59
law 20256
subst 20242 0 20238 20255 20257
mp 20239 20240 20258
* 528 6
= 20260 1
+ 82 69
* 528 5
+ 20263 528
= 20264 1
+ 83 69
+ 17346 528
= 20267 1
+ 59 5
* 17 20269
+ 69 17
* 112 20271
= 20272 445
= 1 1595
mulS 5 1
law 20275
refl 20231
law 20277
subst 20274 20231 20269 20276 20278
refl 20270
law 20280
subst 20273 20269 20231 20279 20281
= 1 20272
* 112 1454
+ 17346 445
= 20284 20285
spec 6560 59 6561
spec 20286 5 20287
subst 20283 20270 20266 20288 20281
subst 20268 20270 20232 20282 20289
= 20264 6546
refl 20262
law 20292
subst 20291 82 83 2621 20293
subst 20265 20266 20232 20290 20294
mulS 69 1
law 20296
subst 20261 20262 20232 20295 20297
intro 20298
gen 20299
mp 20235 20259 20300
gen 20301
gen 20302
mp 87 20229 20303
intro 20304
* 6502 5
= 20306 1
* 1 18
* 5 6502
= 20309 1
+ 6896 64
+ 1662 6415
= 20312 1
+ 70 64
+ 148 6415
= 20315 1605
spec 66 1 2621
spec 65 5 20317
refl 20314
law 20319
subst 20316 64 59 20318 20320
= 20312 6416
spec 65 17 20317
refl 20311
law 20324
subst 20322 6896 70 20323 20325
subst 20313 20314 77 20321 20326
* 5 113
+ 1662 59
= 20328 20329
spec 73 17 14209
spec 20330 5 20331
subst 20310 20311 77 20327 20332
* 6502 1
* 1 6502
= 20334 20335
spec 66 18 2621
spec 20336 1 20337
subst 20307 20308 77 20333 20338
gen 20339
gen 20340
gen 20341
mp 81 20305 20342
intro 20343
* 17 19459
* 17 193
+ 69 20346
= 20345 20347
imp 72 20348
all 20349
* 5 5426
+ 59 5413
= 20351 20352
ind 72
* 17 6569
= 20355 1
= 69 1
+ 59 0
+ 69 0
= 20359 1454
refl 20358
law 20361
subst 20360 0 5413 20254 20362
= 1 20359
add0 59
law 20365
subst 20364 20358 59 20366 20362
subst 20357 20358 20352 20363 20367
= 20355 70
refl 20351
law 20370
subst 20369 5426 1 16680 20371
subst 20356 59 20352 20368 20372
mp 20353 20354 20373
* 112 19473
= 20375 1
* 17 9
s 18
* 112 20378
= 20379 1
+ 68 17
* 112 18
+ 20382 112
= 20383 1
+ 71 17
+ 528 148
+ 20386 112
= 20387 1
+ 70 17
+ 69 20389
+ 148 112
+ 528 20391
= 20392 1544
* 112 6
= 1 20394
mulS 17 1
law 20396
refl 20346
law 20398
subst 20395 20346 20389 20397 20399
refl 20390
law 20401
subst 20393 20389 20346 20400 20402
+ 20386 1
+ 528 1605
= 20404 20405
+ 5498 1
+ 1510 8
= 20407 20408
all 20409
spec 23 69 2621
spec 20410 70 20411
spec 20406 17 20412
subst 20388 20390 20347 20403 20413
= 20383 6533
refl 20381
law 20416
subst 20415 68 71 2621 20417
subst 20384 20385 20347 20414 20418
mulS 17 8
law 20420
subst 20380 20381 20347 20419 20421
= 20375 445
addS 5 1
law 20424
refl 20345
law 20426
subst 20423 19459 9 20425 20427
subst 20376 20377 20347 20422 20428
intro 20429
gen 20430
mp 20350 20374 20431
gen 20432
gen 20433
mp 75 20344 20434
intro 20435
= 20231 18199
imp 65 20437
all 20438
= 20237 48
ind 65
= 5413 1
= 1 6894
spec 49 1 2621
refl 48
law 20445
subst 20443 48 0 20444 20446
subst 20442 0 48 20447 20246
mp 20440 20441 20448
= 1595 1
= 20271 1
+ 64 5
* 6 17
= 1 20453
spec 62 1 2621
spec 61 5 20455
refl 18199
law 20457
subst 20454 18199 20452 20456 20458
= 20271 42
refl 20269
law 20461
subst 20460 59 64 2621 20462
subst 20451 20452 18199 20459 20463
subst 20450 20269 18199 20464 20276
intro 20465
gen 20466
mp 20439 20449 20467
gen 20468
mp 67 20436 20469
intro 20470
* 6 193
+ 20231 193
= 20472 20473
imp 61 20474
all 20475
+ 20237 0
= 18317 20477
ind 61
= 18321 1
= 1 5414
add0 20237
law 20482
refl 20477
law 20484
subst 20481 20477 20237 20483 20485
subst 4755 20237 20477 20486 20249
subst 20480 0 20477 20487 18325
mp 20478 20479 20488
* 168 6
= 20490 1
+ 7096 168
= 20492 1
+ 60 6
+ 69 5
+ 20495 168
= 20496 1
+ 60 5
s 20498
+ 20495 17
s 20500
= 20501 1
+ 20269 1
s 20503
+ 20271 5
s 20505
= 20506 1
+ 20269 193
+ 20271 6
= 20509 19461
refl 20508
law 20511
subst 20510 20269 20231 20279 20512
= 1 20509
addS 20269 1
law 20515
subst 20514 20508 20504 20516 20512
subst 20507 20508 20473 20513 20517
= 20501 193
+ 20495 1
+ 1454 5
= 20520 20521
+ 616 1
+ 1544 5
= 20523 20524
all 20525
spec 29 59 2621
spec 20526 1 20527
spec 20522 5 20528
refl 20499
law 20530
subst 20519 20498 20503 20529 20531
subst 20502 20504 20473 20518 20532
addS 60 5
law 20534
subst 20497 20499 20473 20533 20535
= 20492 19465
subst 20537 58 60 2621 18443
subst 20493 20494 20473 20536 20538
mulS 6 1
law 20540
subst 20491 18441 20473 20539 20541
intro 20542
gen 20543
mp 20476 20489 20544
gen 20545
mp 63 20471 20546
intro 20547
* 51 193
= 20549 193
imp 56 20550
all 20551
* 51 0
= 20553 0
ind 56
mul0 51
law 20556
mp 20554 20555 20557
* 51 6
= 20559 1
+ 55 51
+ 255 51
= 20562 1
+ 55 0
s 20564
+ 255 0
s 20566
= 20567 1
s 55
= 256 193
refl 20569
law 20571
subst 20570 55 1 2621 20572
= 20567 193
add0 55
law 20575
refl 20565
law 20577
subst 20574 20564 55 20576 20578
subst 20568 20569 193 20573 20579
addS 55 0
law 20581
subst 20563 20565 193 20580 20582
mulS 51 1
law 20584
subst 20560 20561 193 20583 20585
intro 20586
gen 20587
mp 20552 20558 20588
mp 57 20548 20589
intro 20590
= 14157 1
+ 20237 1
+ 5413 5
= 20594 1
= 20594 13
refl 20593
law 20597
subst 20596 20237 0 20246 20598
subst 20595 2 1 6892 20599
mulS 1 0
law 20601
subst 20592 20593 1 20600 20602
gen 20603
mp 54 20591 20604
intro 20605
* 0 193
= 20607 0
imp 49 20608
all 20609
* 0 0
= 20611 0
ind 49
mul0 0
law 20614
mp 20612 20613 20615
* 0 6
= 20617 1
+ 48 0
+ 6894 0
= 20620 1
add0 48
law 20622
subst 20621 48 0 2621 20623
mulS 0 1
law 20625
subst 20618 20619 0 20624 20626
intro 20627
gen 20628
mp 20610 20616 20629
mp 50 20606 20630
intro 20631
= 113 25
imp 20633 5496
= 128 8
imp 20635 6945
all 20636
spec 40 17 2621
spec 20637 5 20638
spec 20634 1 20639
= 135 1
spec 14 5 16673
subst 7670 13 8 20642 2621
subst 20641 42 8 20643 7675
mp 36 20640 20644
intro 20645
gen 20646
gen 20647
gen 20648
mp 47 20632 20649
intro 20650
+ 17 193
= 20652 19459
imp 20653 37
imp 38 20654
all 20655
= 6569 5426
imp 20657 104
ind 38
subst 20198 5426 1 16680 2621
subst 1527 6569 1 20660 19478
intro 20661
mp 20658 20659 20662
= 19512 9
inj 25 8
law 20665
+ 112 6
= 20667 1
subst 20668 19459 9 20425 2621
= 1 20667
addS 17 1
law 20671
refl 20652
law 20673
subst 20670 20652 19512 20672 20674
subst 19514 20652 9 20669 20675
mp 20664 20666 20676
mp 36 2621 20677
intro 20678
intro 20679
gen 20680
mp 20656 20663 20681
gen 20682
gen 20683
mp 41 20651 20684
intro 20685
+ 112 18
= 20687 1
+ 6502 5
= 20689 1
+ 7652 1
+ 7615 1
= 20692 14835
spec 14065 17 14066
spec 20693 1 20694
= 20689 13
refl 19
law 20697
subst 20696 18 7652 7714 20698
subst 20690 20691 31 20695 20699
= 1 20689
+ 6502 1
= 20702 14834
spec 9377 5 9378
spec 20703 1 20704
subst 20701 19 20 20705 20698
subst 20688 19 31 20700 20706
gen 20707
gen 20708
gen 20709
mp 35 20686 20710
intro 20711
+ 17 13
+ 135 17
= 1 20714
spec 9377 1 9378
spec 14064 5 20716
refl 26
law 20718
subst 20715 26 20713 20717 20719
= 20687 113
refl 20
law 20722
subst 20721 8 13 14361 20723
subst 20688 20713 26 20720 20724
subst 20690 20 26 20725 20705
gen 20726
gen 20727
gen 20728
mp 30 20712 20729
intro 20730
+ 18 193
+ 17 19459
= 20732 20733
imp 21 20734
all 20735
+ 8 0
+ 5 5426
= 20737 20738
ind 21
+ 18 0
= 20741 1
= 18 25
= 1 6569
refl 5426
law 20745
subst 20744 5426 1 16680 20746
refl 8
law 20748
subst 20743 1 5426 20747 20749
add0 8
law 20751
subst 20742 8 20738 20750 20752
mp 20739 20740 20753
+ 6502 6
= 20755 1
s 19
s 20689
= 20758 1
s 20
s 20687
= 20761 1
+ 17 9
+ 112 20378
= 20764 113
= 1 19473
subst 20766 19459 9 20425 19489
refl 20763
law 20768
subst 20765 9 19459 20767 20769
= 1 20764
addS 17 8
law 20772
subst 20771 20763 20760 20773 20769
subst 20762 20763 20733 20770 20774
= 20758 193
refl 20757
law 20777
subst 20776 19 20 2621 20778
subst 20759 20760 20733 20775 20779
addS 18 1
law 20781
subst 20756 20757 20733 20780 20782
intro 20783
gen 20784
mp 20736 20754 20785
gen 20786
gen 20787
mp 24 20731 20788
intro 20789
= 19459 16640
imp 14 20791
all 20792
= 5426 2
ind 14
+ 0 5
= 1 20796
refl 2
law 20798
subst 20797 2 1 6892 20799
subst 19235 1 2 20800 16680
mp 20794 20795 20801
= 20378 1
s 13
= 1 16643
spec 11 1 2621
spec 10 5 20806
subst 20805 16640 20804 20807 16692
= 20378 193
refl 9
law 20810
subst 20809 8 13 2621 20811
subst 20803 20804 16640 20808 20812
subst 19474 9 16640 20813 20425
intro 20814
gen 20815
mp 20793 20802 20816
gen 20817
mp 16 20790 20818
intro 20819
+ 6 193
s 19459
= 20821 20822
imp 10 20823
all 20824
+ 193 0
= 20826 16677
ind 10
+ 6 0
= 20829 1
subst 19413 1 5426 20747 19435
add0 193
law 20832
subst 20830 193 16677 20831 20833
mp 20827 20828 20834
+ 168 6
= 20836 1
s 7
s 16646
= 20839 1
s 9
s 20378
= 20842 193
refl 20841
law 20844
subst 20843 9 19459 20767 20845
= 20839 193
refl 20838
law 20848
subst 20847 7 9 2621 20849
subst 20840 20841 20822 20846 20850
addS 6 1
law 20852
subst 20837 20838 20822 20851 20853
intro 20854
gen 20855
mp 20825 20835 20856
gen 20857
mp 12 20820 20858
intro 20859
+ 0 193
= 20861 193
imp 3 20862
all 20863
= 5423 0
ind 3
mp 20865 20866 5425
+ 0 6
= 20868 1
s 2
s 20796
= 20871 193
refl 20870
law 20873
subst 20872 2 1 2621 20874
addS 0 1
law 20876
subst 20869 20870 193 20875 20877
intro 20878
gen 20879
mp 20864 20867 20880
mp 4 20860 20881"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 11
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 10
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 11 result9
    (link Peanis.Theory.pa target part9.rest 10 result10
    (link Peanis.Theory.pa target part10.rest 7 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((((n0 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → ((((n0 * n3) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n3) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = (n4 + (Nat.succ 0))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, ((n0 + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n1)) ∧ (∃ n6 : Nat, (((Nat.succ n1) + n6) = (n5 * n0)))))))))) → ((((n0 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (((n0 * n3) + n5) = n1))))) → ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n3 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n3)) ∧ (∃ n6 : Nat, (((Nat.succ n3) + n6) = (n5 * n0)))))))))) → (n2 = (n4 + (Nat.succ 0))))))))))))) :=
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
