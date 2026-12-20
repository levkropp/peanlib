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
= 21 12
imp 148 6
all 149
imp 150 6
imp 147 151
all 152
+ 22 1
= 154 12
imp 155 6
all 156
imp 157 6
= 16 22
imp 159 6
all 160
imp 161 6
imp 162 6
imp 158 163
imp 164 6
imp 153 165
imp 165 153
imp 167 6
imp 166 168
imp 169 6
all 170
all 171"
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
= 330 17
imp 1579 89
all 1580
imp 1581 89
= 563 5
imp 1583 89
all 1584
imp 1585 89
imp 1394 1586
imp 1582 1587
imp 1578 1588
imp 945 1589
imp 1500 1590
all 1591
all 1592
all 1593
all 1594
all 1595
imp 296 191
imp 297 191
= 304 355
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
imp 1306 1603
imp 1604 89
imp 1605 89
imp 831 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1302 1611
imp 303 1612
imp 1613 89
imp 1598 1614
imp 1615 89
imp 1616 89
imp 1597 1617
imp 1618 89
imp 1619 191
all 1620
all 1621
imp 473 191
imp 391 1623
all 1624
all 1625
all 1626
imp 503 191
imp 505 191
imp 1394 571
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 499 1634
imp 495 1635
imp 1636 89
imp 1629 1637
imp 1638 89
imp 1639 89
imp 1628 1640
imp 1641 89
imp 1642 104
imp 584 1643
all 1644
all 1645
all 1646
all 1647
= 169 51
imp 1649 89
all 1650
imp 1651 89
imp 1652 272
all 1653
all 1654
* 216 5
s 1656
= 330 1657
imp 1658 89
all 1659
imp 1660 89
* 1 1657
+ 1662 112
= 17 1663
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
imp 1661 1668
imp 1669 89
imp 1670 89
imp 1655 1671
imp 1672 89
imp 1673 89
imp 232 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
all 1682
imp 473 308
imp 117 1684
imp 383 1685
all 1686
all 1687
all 1688
all 1684
imp 108 1690
imp 303 1691
all 1692
all 1693
imp 303 89
imp 108 1695
imp 1696 89
imp 1697 1690
imp 1690 1697
hyp
= 330 253
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
imp 451 1705
imp 1706 89
imp 1707 89
imp 1394 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 387 1713
imp 495 1714
imp 1715 89
imp 394 1716
imp 1717 89
imp 1718 89
imp 1628 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
spec 1336 5 1700
spec 1724 1 1725
imp 383 89
imp 117 1727
imp 1728 89
imp 1201 89
= 330 5
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1735 451
spec 490 5 1700
spec 1736 17 1737
= 0 1
imp 1739 89
imp 308 1740
spec 189 0 1700
spec 1741 1 1742
imp 1642 308
spec 1744 1 1700
mp 473 1745 1700
mp 308 1743 1746
= 1 5
imp 391 297
imp 393 297
imp 236 416
all 1751
all 1752
imp 1753 343
imp 1754 89
imp 1755 89
imp 232 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 460
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 387 1769
imp 383 1770
imp 1771 89
imp 1750 1772
imp 1773 89
imp 1774 89
imp 1749 1775
imp 1776 89
imp 1505 393
imp 1507 393
imp 510 1525
all 1780
all 1781
imp 1782 547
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
imp 1793 1565
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 945 1798
imp 1500 1799
imp 1800 89
imp 1779 1801
imp 1802 89
imp 1803 89
imp 1778 1804
imp 1805 89
imp 1505 191
imp 1507 191
imp 399 1525
all 1809
all 1810
imp 1811 436
imp 1812 89
imp 1813 89
imp 232 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 1565
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 945 1827
imp 1500 1828
imp 1829 89
imp 1808 1830
imp 1831 89
imp 1832 89
imp 1807 1833
imp 1834 89
imp 1835 104
imp 1806 1836
all 1837
+ 395 1
= 1839 51
imp 1840 89
all 1841
imp 1842 89
imp 1843 393
= 217 395
imp 1845 89
all 1846
imp 1847 89
v n11
* 5 1849
s 1850
+ 1851 1
= 1852 258
imp 1853 89
all 1854
imp 1855 89
+ 263 1850
= 127 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1856 1862
imp 1863 89
imp 251 1864
imp 510 1865
all 1866
all 1867
imp 1868 547
imp 1869 89
imp 1870 89
imp 232 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
= 563 310
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
imp 562 1884
imp 1885 89
imp 1886 89
imp 1879 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 499 1892
imp 1848 1893
imp 1894 89
imp 506 1895
imp 1896 89
imp 1897 89
imp 1844 1898
imp 1899 89
imp 1843 191
imp 399 1865
all 1902
all 1903
imp 1904 436
imp 1905 89
imp 1906 89
imp 232 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 1887
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 499 1920
imp 1848 1921
imp 1922 89
imp 1629 1923
imp 1924 89
imp 1925 89
imp 1901 1926
imp 1927 89
imp 1928 104
imp 1900 1929
all 1930
all 1931
spec 1647 17 1700
spec 1932 5 1933
spec 1838 1 1934
spec 1644 0 1935
mp 473 1936 1700
= 7 127
imp 1938 89
all 1939
imp 1940 89
imp 503 297
imp 236 527
all 1943
all 1944
imp 1945 343
imp 1946 89
imp 1947 89
imp 232 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
= 169 253
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
imp 204 1961
imp 1962 89
imp 1963 89
imp 1956 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 308 1969
imp 495 1970
imp 1971 89
imp 299 1972
imp 1973 89
imp 1974 89
imp 1942 1975
imp 1976 89
imp 1941 1977
spec 378 17 1700
spec 1978 5 1979
mp 1201 1980 1700
mp 1777 1937 1981
refl 1
law 1983
subst 1748 1 0 1982 1984
mp 1739 1747 1985
intro 1986
mp 1730 1738 1987
mp 117 1700 1988
imp 391 89
imp 1117 89
imp 1991 1941
spec 486 17 1700
spec 1992 51 1993
imp 1642 191
imp 503 1995
= 330 691
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
imp 451 2001
imp 2002 89
imp 2003 89
imp 1822 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 387 2009
imp 1500 2010
imp 2011 89
imp 394 2012
imp 2013 89
imp 2014 89
imp 1807 2015
imp 2016 89
imp 2017 191
imp 1505 2018
all 2019
spec 1626 17 1700
spec 2020 5 2021
spec 1996 1 2022
mp 391 2023 1700
mp 473 2024 1700
subst 1748 1 0 2025 1984
mp 1739 1747 2026
intro 2027
mp 1990 1994 2028
mp 383 1989 2029
intro 2030
mp 1729 1700 2031
intro 2032
gen 2033
mp 1334 1726 2034
intro 2035
dne 2036
intro 2037
mp 1699 1700 2038
imp 1721 308
all 2040
imp 121 2041
imp 383 2042
spec 1693 5 1700
spec 2043 1 2044
mp 303 1700 1700
intro 2046
intro 2047
mp 1696 1700 2048
intro 2049
dne 2050
mp 303 2045 2051
mp 108 1700 1700
intro 2053
intro 2054
mp 1696 1700 2055
intro 2056
dne 2057
mp 108 2052 2058
intro 2059
mp 1698 2039 2060
intro 2061
gen 2062
gen 2063
intro 2064
imp 132 1744
imp 495 2066
= 1501 17
imp 2068 89
all 2069
imp 2070 89
imp 2017 308
imp 2071 2072
imp 1500 2073
all 2074
spec 1688 17 1700
spec 2075 5 2076
spec 2067 1 2077
mp 383 2078 1700
mp 117 2079 1700
mp 473 2080 1700
intro 2081
gen 2082
intro 2083
intro 2084
gen 2085
gen 2086
mp 1694 2065 2087
intro 2088
imp 1306 89
spec 486 1 1700
spec 485 0 2091
= 169 17
imp 2093 89
all 2094
imp 2095 89
spec 181 5 1700
= 330 127
imp 2098 89
all 2099
imp 2100 89
imp 1117 1734
imp 2101 2102
= 563 17
imp 2104 89
all 2105
imp 2106 89
imp 108 1586
imp 2107 2108
all 2109
spec 125 6 1700
spec 2110 17 2111
spec 2103 5 2112
imp 1652 325
all 2114
all 2115
= 1557 1657
imp 2117 89
all 2118
imp 2119 89
+ 1662 252
= 17 2121
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
imp 2120 2126
imp 2127 89
imp 2128 89
imp 2116 2129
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
= 7 51
imp 2141 89
all 2142
imp 2143 89
imp 1652 416
all 2145
all 2146
imp 2147 1671
imp 2148 89
imp 2149 89
imp 232 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 1734
imp 1652 2159
imp 584 2160
imp 499 2161
imp 495 2162
imp 1843 505
= 127 0
imp 2165 505
imp 1445 1865
all 2167
all 2168
imp 2169 1541
imp 2170 89
imp 2171 89
imp 232 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
= 8 395
imp 2181 89
all 2182
imp 2183 89
+ 748 1
= 2185 310
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2184 2190
imp 2191 89
imp 2192 89
imp 2180 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 1487 2198
imp 1848 2199
imp 2200 89
imp 2166 2201
imp 2202 89
imp 2203 89
imp 2164 2204
imp 2205 89
= 1557 5
imp 2207 89
all 2208
imp 2209 89
imp 1822 2210
imp 1582 2211
imp 2206 2212
imp 1487 2213
imp 1848 2214
all 2215
all 2216
= 217 309
imp 2218 89
all 2219
imp 2220 89
+ 309 1
= 2222 51
imp 2223 89
all 2224
imp 2225 89
imp 2226 505
v n12
* 5 2228
s 2229
+ 2230 1
= 2231 258
imp 2232 89
all 2233
imp 2234 89
+ 263 2229
= 127 2236
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
imp 2235 2241
imp 2242 89
imp 251 2243
imp 1445 2244
all 2245
all 2246
imp 2247 1541
imp 2248 89
imp 2249 89
imp 232 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
= 1557 401
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 1556 2263
imp 2264 89
imp 2265 89
imp 2258 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 945 2271
imp 2221 2272
imp 2273 89
imp 1508 2274
imp 2275 89
imp 2276 89
imp 2227 2277
imp 2278 89
imp 1915 1586
imp 1582 2280
imp 2279 2281
imp 945 2282
imp 2221 2283
all 2284
all 2285
all 2286
spec 1595 17 1700
spec 2287 5 2288
spec 2217 1 2289
spec 1592 51 2290
spec 2163 17 2291
mp 383 2292 1700
imp 1117 308
imp 945 2294
imp 108 308
imp 387 2296
all 2297
spec 125 51 1700
spec 2298 17 2299
spec 2295 5 2300
= 304 216
imp 2302 89
all 2303
imp 2304 89
imp 1253 308
imp 2305 2306
spec 2298 216 2299
spec 2307 17 2308
spec 102 51 1700
mp 2305 2309 2310
mp 383 2311 1700
mp 499 2301 2312
mp 117 2313 1700
mp 387 2293 2314
mp 473 2315 1700
spec 175 1 1700
spec 174 0 2317
mp 1306 2318 1700
mp 2144 2316 2319
spec 1682 17 1700
mp 2140 2320 2321
mp 1201 2113 2322
mp 117 2323 1700
mp 2096 2097 2324
intro 2325
mp 2090 2092 2326
intro 2327
intro 2328
intro 2329
gen 2330
gen 2331
gen 2332
mp 1689 2089 2333
intro 2334
imp 1652 706
all 2336
all 2337
imp 2338 1671
imp 2339 89
imp 2340 89
imp 232 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
spec 56 1 1700
* 112 127
s 2351
+ 2352 1
= 2353 1657
imp 2354 89
all 2355
imp 2356 89
+ 1662 2351
= 17 2358
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 2357 2363
imp 2364 89
imp 2365 89
imp 2338 2366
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
imp 720 2377
spec 1248 1 1700
spec 1247 0 2379
spec 2378 51 2380
spec 287 1 1700
mp 287 2381 2382
subst 2349 55 1 2350 2383
gen 2384
mp 1683 2335 2385
intro 2386
imp 503 89
imp 505 89
= 17 1
imp 451 2390
imp 121 2391
spec 214 5 1700
spec 2392 1 2393
imp 292 89
spec 490 1 1700
spec 489 5 2396
imp 1835 1827
imp 945 2398
imp 1500 2399
= 330 310
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
imp 451 2405
imp 2406 89
imp 2407 89
imp 1915 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 387 2413
imp 1848 2414
imp 2415 89
imp 394 2416
imp 2417 89
imp 2418 89
imp 1901 2419
imp 2420 89
imp 2421 2413
imp 387 2422
imp 1848 2423
all 2424
spec 478 112 1700
spec 2425 17 2426
spec 2400 5 2427
mp 495 2428 1700
mp 499 2429 1700
mp 584 2430 1700
= 563 127
imp 2432 89
all 2433
imp 2434 89
spec 181 112 1700
= 1557 17
imp 2437 89
all 2438
imp 2439 89
imp 108 2210
imp 2440 2441
= 2185 17
imp 2443 89
all 2444
imp 2445 89
= 2185 5
imp 2447 89
all 2448
imp 2449 89
imp 108 2450
imp 2446 2451
all 2452
spec 125 329 1700
spec 2453 1 2454
spec 2442 112 2455
imp 1552 2210
imp 2101 2457
imp 2206 2458
imp 1487 2459
imp 1848 2460
= 304 395
imp 2462 89
all 2463
imp 2464 89
imp 2226 1507
= 252 0
imp 2467 1507
= 169 511
imp 2469 89
all 2470
imp 2471 89
imp 2472 2244
all 2473
all 2474
s 309
* 2476 5
s 2477
= 330 2478
imp 2479 89
all 2480
imp 2481 89
* 1 2478
+ 2483 112
= 17 2484
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 2482 2489
imp 2490 89
imp 2491 89
imp 2475 2492
imp 2493 89
imp 2494 89
imp 232 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
= 8 309
imp 2504 89
all 2505
imp 2506 89
+ 2476 1
= 2508 401
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
imp 2507 2513
imp 2514 89
imp 2515 89
imp 2503 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2465 2521
imp 2221 2522
imp 2523 89
imp 2468 2524
imp 2525 89
imp 2526 89
imp 2466 2527
imp 2528 89
imp 1915 2450
imp 2107 2530
imp 2529 2531
imp 2465 2532
imp 2221 2533
all 2534
= 217 400
imp 2536 89
all 2537
imp 2538 89
= 304 309
imp 2540 89
all 2541
imp 2542 89
+ 400 1
= 2544 51
imp 2545 89
all 2546
imp 2547 89
imp 2548 505
= 395 0
imp 2550 505
v n13
* 5 2552
s 2553
+ 2554 1
= 2555 258
imp 2556 89
all 2557
imp 2558 89
+ 263 2553
= 127 2560
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 2559 2565
imp 2566 89
imp 251 2567
imp 1445 2568
all 2569
all 2570
imp 2571 1541
imp 2572 89
imp 2573 89
imp 232 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
= 8 400
imp 2583 89
all 2584
imp 2585 89
s 400
+ 2587 1
= 2588 512
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
imp 2586 2593
imp 2594 89
imp 2595 89
imp 2582 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2543 2601
imp 2539 2602
imp 2603 89
imp 2551 2604
imp 2605 89
imp 2606 89
imp 2549 2607
imp 2608 89
imp 399 2244
all 2610
all 2611
imp 2612 436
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
= 2508 5
imp 2624 89
all 2625
imp 2626 89
imp 2623 2627
imp 1582 2628
imp 2609 2629
imp 2543 2630
imp 2539 2631
all 2632
all 2633
= 217 511
imp 2635 89
all 2636
imp 2637 89
+ 511 1
= 2639 51
imp 2640 89
all 2641
imp 2642 89
imp 2643 505
v n14
* 5 2645
s 2646
+ 2647 1
= 2648 258
imp 2649 89
all 2650
imp 2651 89
+ 263 2646
= 127 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 2652 2658
imp 2659 89
imp 251 2660
imp 1445 2661
all 2662
all 2663
imp 2664 1541
imp 2665 89
imp 2666 89
imp 232 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
= 1557 1510
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 1556 2680
imp 2681 89
imp 2682 89
imp 2675 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 945 2688
imp 2638 2689
imp 2690 89
imp 1508 2691
imp 2692 89
imp 2693 89
imp 2644 2694
imp 2695 89
imp 399 2568
all 2697
all 2698
imp 2699 436
imp 2700 89
imp 2701 89
imp 232 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2710 1586
imp 1582 2711
imp 2696 2712
imp 945 2713
imp 2638 2714
all 2715
all 2716
all 2717
spec 1595 127 1700
spec 2718 112 2719
spec 2634 5 2720
spec 2535 17 2721
spec 2461 1 2722
mp 1500 2723 1700
mp 945 2724 1700
mp 1806 2725 1700
mp 1201 2726 1700
mp 558 2727 1700
mp 1586 2456 2728
mp 562 2729 1700
mp 2435 2436 2730
intro 2731
mp 567 1700 1700
intro 2733
intro 2734
mp 569 1700 2735
intro 2736
dne 2737
mp 567 2732 2738
intro 2739
mp 562 1700 1700
intro 2741
intro 2742
mp 569 1700 2743
intro 2744
dne 2745
mp 562 2740 2746
intro 2747
mp 570 1700 1700
intro 2749
intro 2750
mp 572 1700 2751
intro 2752
dne 2753
mp 570 2748 2754
intro 2755
mp 558 1700 1700
intro 2757
intro 2758
mp 572 1700 2759
intro 2760
dne 2761
mp 558 2756 2762
intro 2763
mp 573 2764 1700
mp 89 1700 2765
intro 2766
gen 2767
mp 575 2431 2768
intro 2769
dne 2770
intro 2771
mp 2395 2397 2772
mp 108 2394 2773
spec 1736 1 1737
spec 2400 1 2427
mp 495 2776 1700
mp 499 2777 1700
mp 1642 2778 1700
imp 1843 1507
imp 2165 1507
imp 2472 1865
all 2782
all 2783
imp 2784 2492
imp 2785 89
imp 2786 89
imp 232 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 2193
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 1487 2800
imp 1848 2801
imp 2802 89
imp 2781 2803
imp 2804 89
imp 2805 89
imp 2780 2806
imp 2807 89
imp 1793 2210
imp 840 2809
imp 2808 2810
imp 1487 2811
imp 1848 2812
imp 2226 2165
imp 2467 2165
= 169 1509
imp 2816 89
all 2817
imp 2818 89
imp 2819 2244
all 2820
all 2821
* 2587 5
s 2823
= 330 2824
imp 2825 89
all 2826
imp 2827 89
* 1 2824
+ 2829 112
= 17 2830
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
imp 2828 2835
imp 2836 89
imp 2837 89
imp 2822 2838
imp 2839 89
imp 2840 89
imp 232 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 2516
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2465 2854
imp 2221 2855
imp 2856 89
imp 2815 2857
imp 2858 89
imp 2859 89
imp 2814 2860
imp 2861 89
imp 2440 2530
imp 2862 2863
imp 2465 2864
imp 2221 2865
all 2866
spec 2634 17 2720
spec 2867 5 2868
spec 2813 1 2869
mp 1500 2870 1700
mp 945 2871 1700
mp 1578 2872 1700
mp 1582 2873 1700
mp 1394 2874 1700
mp 1586 2456 2875
mp 562 2876 1700
mp 2435 2436 2877
intro 2878
mp 567 2879 2738
intro 2880
mp 562 2881 2746
intro 2882
mp 1630 1700 2751
intro 2884
dne 2885
mp 570 2883 2886
intro 2887
mp 1394 1700 1700
intro 2889
intro 2890
mp 1630 1700 2891
intro 2892
dne 2893
mp 1394 2888 2894
intro 2895
mp 1631 2896 1700
mp 89 1700 2897
intro 2898
gen 2899
mp 1633 2779 2900
intro 2901
dne 2902
intro 2903
mp 488 2775 2904
mp 204 2774 2905
intro 2906
= 0 17
imp 2908 89
= 2 112
imp 2910 89
all 2911
imp 2912 89
imp 1740 308
imp 97 2914
spec 210 0 1700
spec 2915 17 2916
spec 97 17 1700
mp 2913 2917 2918
refl 0
law 2920
subst 191 0 17 1700 2921
mp 505 1700 2922
intro 2923
mp 2909 2919 2924
mp 499 2907 2925
intro 2926
= 1501 5
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
= 7 252
imp 2933 89
all 2934
imp 2935 89
imp 2932 2936
spec 486 112 1700
spec 2937 51 2938
mp 2388 2939 1700
mp 495 2927 2940
mp 104 1700 2941
intro 2942
= 304 253
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
imp 1306 2948
imp 2949 89
imp 2950 89
imp 1394 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 1302 2956
imp 495 2957
imp 2958 89
imp 1598 2959
imp 2960 89
imp 2961 89
imp 1628 2962
imp 2963 89
= 304 691
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 1306 2969
imp 2970 89
imp 2971 89
imp 1822 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 1302 2977
imp 1500 2978
imp 2979 89
imp 1598 2980
imp 2981 89
imp 2982 89
imp 1807 2983
imp 2984 89
imp 2985 191
spec 1621 112 1700
spec 2986 1 2987
= 169 691
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
imp 204 2993
imp 2994 89
imp 2995 89
imp 1793 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 308 3001
imp 1500 3002
imp 3003 89
imp 855 3004
imp 3005 89
imp 3006 89
imp 1778 3007
imp 3008 89
subst 3009 17 0 1700 1700
mp 2964 2988 3010
subst 1748 1 0 3011 1984
imp 297 393
imp 558 2951
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 1302 3018
imp 495 3019
imp 3020 89
imp 3013 3021
imp 3022 89
imp 3023 89
imp 504 3024
imp 3025 89
spec 2986 5 2987
imp 191 505
imp 1552 2996
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 308 3033
imp 1500 3034
imp 3035 89
imp 3028 3036
imp 3037 89
imp 3038 89
imp 1506 3039
imp 3040 89
subst 3041 17 0 1700 1700
mp 3026 3027 3042
subst 2390 0 1 3012 3043
mp 104 1700 3044
intro 3045
mp 2389 2943 3046
intro 3047
dne 3048
mp 104 1700 3049
intro 3050
imp 1835 191
imp 1505 3052
imp 2421 191
imp 1843 3054
all 3055
spec 1626 112 1700
spec 3056 17 3057
spec 3053 1 3058
mp 503 3059 1700
mp 1642 3060 1700
subst 1748 1 0 3061 1984
spec 3053 5 3058
mp 503 3063 1700
mp 584 3064 1700
subst 2390 0 1 3062 3065
mp 104 1700 3066
intro 3067
mp 2388 3051 3068
intro 3069
dne 3070
intro 3071
intro 3072
gen 3073
gen 3074
gen 3075
gen 3076
mp 1648 2387 3077
intro 3078
mp 392 1700 1700
intro 3080
intro 3081
mp 472 1700 3082
intro 3083
dne 3084
mp 391 3085 1700
intro 3086
intro 3087
gen 3088
gen 3089
gen 3090
mp 1627 3079 3091
intro 3092
mp 1616 1700 1700
intro 3094
intro 3095
mp 1618 1700 3096
intro 3097
dne 3098
mp 1598 1700 1700
intro 3100
intro 3101
mp 1615 3099 3102
intro 3103
dne 3104
mp 297 3105 2921
intro 3106
gen 3107
gen 3108
mp 1622 3093 3109
intro 3110
imp 2165 191
imp 1915 2193
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 1487 3117
imp 1848 3118
imp 3119 89
imp 3112 3120
imp 3121 89
imp 3122 89
imp 1901 3123
imp 3124 89
imp 3125 3117
imp 1487 3126
imp 1848 3127
imp 2226 191
= 330 401
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
imp 451 3134
imp 3135 89
imp 3136 89
imp 2623 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 387 3142
imp 2221 3143
imp 3144 89
imp 394 3145
imp 3146 89
imp 3147 89
imp 3129 3148
imp 3149 89
imp 3150 3142
imp 387 3151
imp 2221 3152
all 3153
spec 478 127 1700
spec 3154 112 3155
spec 3128 17 3156
mp 1500 3157 1700
mp 945 3158 1700
mp 1578 3159 1700
+ 691 1
= 3161 17
imp 3162 89
all 3163
imp 3164 89
* 17 309
= 2185 3166
imp 3167 89
all 3168
imp 3169 89
+ 3166 1
= 3171 5
imp 3172 89
all 3173
imp 3174 89
imp 3175 2450
imp 3170 3176
= 2508 17
imp 3178 89
all 3179
imp 3180 89
imp 108 2627
imp 3181 3182
all 3183
* 1 252
spec 125 420 1700
spec 3184 3185 3186
spec 3177 5 3187
mp 1561 3188 1700
imp 1782 1363
imp 3190 89
imp 3191 89
imp 232 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
= 169 2587
imp 3201 89
all 3202
imp 3203 89
imp 3204 1525
all 3205
all 3206
* 112 400
s 3208
+ 3209 1
s 748
* 3211 5
s 3212
= 3210 3213
imp 3214 89
all 3215
imp 3216 89
* 1 3213
+ 3218 3208
= 17 3219
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
imp 3217 3224
imp 3225 89
imp 3226 89
imp 3207 3227
imp 3228 89
imp 3229 89
imp 232 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
= 1557 127
imp 3239 89
all 3240
imp 3241 89
s 511
= 169 3243
imp 3244 89
all 3245
imp 3246 89
imp 3247 1865
all 3248
all 3249
* 127 511
s 3251
+ 3252 1
s 2476
* 3254 5
s 3255
= 3253 3256
imp 3257 89
all 3258
imp 3259 89
* 1 3256
+ 3261 3251
= 17 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
imp 3260 3267
imp 3268 89
imp 3269 89
imp 3250 3270
imp 3271 89
imp 3272 89
imp 232 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 2180 3175
imp 3281 3282
imp 3242 3283
imp 2543 3284
= 304 400
imp 3286 89
all 3287
imp 3288 89
= 2185 252
imp 3290 89
all 3291
imp 3292 89
s 1509
= 169 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 2244
all 3299
all 3300
s 2587
* 3302 5
s 3303
= 563 3304
imp 3305 89
all 3306
imp 3307 89
* 1 3304
+ 3309 127
= 17 3310
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
imp 3308 3315
imp 3316 89
imp 3317 89
imp 3301 3318
imp 3319 89
imp 3320 89
imp 232 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 2503 108
imp 3329 3330
imp 3293 3331
imp 3289 3332
all 3333
= 304 511
imp 3335 89
all 3336
imp 3337 89
= 2508 112
imp 3339 89
all 3340
imp 3341 89
s 1849
= 169 3343
imp 3344 89
all 3345
imp 3346 89
imp 3347 2568
all 3348
all 3349
s 3243
* 3351 5
s 3352
= 563 3353
imp 3354 89
all 3355
imp 3356 89
* 1 3353
+ 3358 127
= 17 3359
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
imp 3357 3364
imp 3365 89
imp 3366 89
imp 3350 3367
imp 3368 89
imp 3369 89
imp 232 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 510 2568
all 3379
all 3380
imp 3381 547
imp 3382 89
imp 3383 89
imp 232 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 108
imp 3378 3393
imp 3342 3394
imp 3338 3395
all 3396
all 3397
= 304 1509
imp 3399 89
all 3400
imp 3401 89
imp 2664 1464
imp 3403 89
imp 3404 89
imp 232 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 510 2661
all 3414
all 3415
imp 3416 547
imp 3417 89
imp 3418 89
imp 232 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 108
imp 3413 3428
imp 132 3429
imp 3402 3430
all 3431
all 3432
all 3433
spec 1495 252 1700
spec 3434 329 3435
spec 3398 17 3436
spec 3334 3185 3437
spec 3285 5 3438
spec 2307 252 2308
mp 2305 3440 2310
mp 1848 3441 1700
mp 2465 3439 3442
mp 840 3443 1700
* 112 511
s 3445
+ 3446 1
= 3447 3256
imp 3448 89
all 3449
imp 3450 89
+ 3261 3445
= 17 3452
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
imp 3451 3457
imp 3458 89
imp 3459 89
imp 3250 3460
imp 3461 89
imp 3462 89
imp 232 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 2795 3471
imp 752 2244
all 3473
all 3474
* 112 1509
s 3476
+ 3477 1
= 3478 758
imp 3479 89
all 3480
imp 3481 89
+ 763 3476
= 17 3483
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 3482 3488
imp 3489 89
imp 3490 89
imp 3475 3491
imp 3492 89
imp 3493 89
imp 232 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 2623 3502
all 3503
spec 1248 252 1700
spec 3504 112 3505
spec 3472 1 3506
mp 1552 3507 1700
mp 3238 3444 3508
mp 3200 3509 1700
mp 3165 3189 3510
intro 3511
mp 1561 1700 1700
intro 3513
intro 3514
mp 1563 1700 3515
intro 3516
dne 3517
mp 1561 3512 3518
intro 3519
mp 1556 1700 1700
intro 3521
intro 3522
mp 1563 1700 3523
intro 3524
dne 3525
mp 1556 3520 3526
intro 3527
mp 1564 1700 1700
intro 3529
intro 3530
mp 1566 1700 3531
intro 3532
dne 3533
mp 1564 3528 3534
intro 3535
mp 1552 1700 1700
intro 3537
intro 3538
mp 1566 1700 3539
intro 3540
dne 3541
mp 1552 3536 3542
intro 3543
mp 1567 3544 1700
mp 2440 1700 3545
intro 3546
gen 3547
mp 1569 3160 3548
intro 3549
dne 3550
intro 3551
intro 3552
intro 3553
intro 3554
intro 3555
gen 3556
gen 3557
gen 3558
gen 3559
gen 3560
mp 1596 3111 3561
intro 3562
= 882 5
imp 3564 89
all 3565
imp 3566 89
imp 192 121
imp 3567 3568
spec 1344 5 1700
spec 3569 1 3570
= 1501 127
imp 3572 89
all 3573
imp 3574 89
imp 2472 1525
all 3576
all 3577
= 1557 2478
imp 3579 89
all 3580
imp 3581 89
+ 2483 252
= 17 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3582 3588
imp 3589 89
imp 3590 89
imp 3578 3591
imp 3592 89
imp 3593 89
imp 232 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 1552 3567
imp 3602 3603
imp 3575 3604
= 1839 252
imp 3606 89
all 3607
imp 3608 89
imp 2819 1865
all 3610
all 3611
= 563 2824
imp 3613 89
all 3614
imp 3615 89
+ 2829 127
= 17 3617
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 3616 3622
imp 3623 89
imp 3624 89
imp 3612 3625
imp 3626 89
imp 3627 89
imp 232 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 2795 1341
imp 3636 3637
imp 3609 3638
all 3639
= 2222 112
imp 3641 89
all 3642
imp 3643 89
= 169 1849
imp 3645 89
all 3646
imp 3647 89
imp 3648 2244
all 3649
all 3650
* 3243 5
s 3652
= 563 3653
imp 3654 89
all 3655
imp 3656 89
* 1 3653
+ 3658 127
= 17 3659
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 3657 3664
imp 3665 89
imp 3666 89
imp 3651 3667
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
imp 510 2244
all 3679
all 3680
imp 3681 547
imp 3682 89
imp 3683 89
imp 232 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 3692 1341
imp 3678 3693
imp 3644 3694
all 3695
all 3696
imp 2571 1464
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
imp 3392 1341
imp 3708 3709
imp 132 3710
all 3711
all 3712
all 3713
spec 1482 127 1700
spec 3714 112 3715
spec 3697 17 3716
spec 3640 5 3717
spec 3605 1 3718
mp 132 3719 1700
mp 1475 3720 1700
mp 558 3721 1700
mp 1341 3571 3722
imp 1552 308
imp 1915 308
all 3725
spec 835 127 1700
mp 1487 3727 1700
spec 3726 17 3728
spec 3724 1 3729
mp 558 3730 1700
mp 308 1743 3731
subst 1748 1 0 1700 1984
mp 1739 3732 3733
intro 3734
mp 192 3723 3735
intro 3736
intro 3737
intro 3738
intro 3739
gen 3740
gen 3741
gen 3742
gen 3743
gen 3744
mp 1496 3563 3745
intro 3746
imp 1915 89
all 3748
imp 2623 89
all 3750
imp 3751 89
spec 1349 252 1700
spec 3752 1 3753
* 127 1
= 3755 112
imp 3756 89
all 3757
imp 3758 89
* 252 1
= 3760 5
imp 3761 89
all 3762
imp 3763 89
imp 2784 3591
imp 3765 89
imp 3766 89
imp 232 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
* 395 112
s 3776
+ 3777 1
= 3778 2478
imp 3779 89
all 3780
imp 3781 89
+ 2483 3776
= 17 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 3782 3788
imp 3789 89
imp 3790 89
imp 2784 3791
imp 3792 89
imp 3793 89
imp 232 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
* 309 127
s 3803
+ 3804 1
= 3805 2824
imp 3806 89
all 3807
imp 3808 89
+ 2829 3803
= 17 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
imp 3809 3815
imp 3816 89
imp 3817 89
imp 2822 3818
imp 3819 89
imp 3820 89
imp 232 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
* 127 5
= 3830 1
imp 2849 3831
imp 3829 3832
imp 3648 2568
all 3834
all 3835
imp 3836 3667
imp 3837 89
imp 3838 89
imp 232 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
= 330 3653
imp 3848 89
all 3849
imp 3850 89
+ 3658 112
= 17 3852
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
imp 3851 3857
imp 3858 89
imp 3859 89
imp 3836 3860
imp 3861 89
imp 3862 89
imp 232 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 104
imp 3847 3872
all 3873
imp 3416 1363
imp 3875 89
imp 3876 89
imp 232 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3427 104
imp 3885 3886
all 3887
all 3888
spec 1379 395 1700
spec 3889 127 3890
spec 3874 882 3891
spec 3833 17 3892
imp 1069 2244
all 3894
all 3895
* 329 5
s 3897
= 3805 3898
imp 3899 89
all 3900
imp 3901 89
* 1 3898
+ 3903 3803
= 17 3904
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
imp 3902 3909
imp 3910 89
imp 3911 89
imp 3896 3912
imp 3913 89
imp 3914 89
imp 232 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
+ 1849 309
= 169 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 2244
all 3929
all 3930
* 309 112
s 3932
+ 3933 1
+ 511 252
s 3935
* 3936 5
s 3937
= 3934 3938
imp 3939 89
all 3940
imp 3941 89
* 1 3938
+ 3943 3932
= 17 3944
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
imp 3942 3949
imp 3950 89
imp 3951 89
imp 3931 3952
imp 3953 89
imp 3954 89
imp 232 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3692 3963
+ 2228 395
= 169 3965
imp 3966 89
all 3967
imp 3968 89
imp 3969 2568
all 3970
all 3971
* 400 112
s 3973
+ 3974 1
+ 1509 127
s 3976
* 3977 5
s 3978
= 3975 3979
imp 3980 89
all 3981
imp 3982 89
* 1 3979
+ 3984 3973
= 17 3985
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
imp 3983 3990
imp 3991 89
imp 3992 89
imp 3972 3993
imp 3994 89
imp 3995 89
imp 232 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 2710 4004
all 4005
= 2185 2824
imp 4007 89
all 4008
imp 4009 89
+ 2829 395
= 17 4011
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
imp 4010 4016
imp 4017 89
imp 4018 89
imp 3612 4019
imp 4020 89
imp 4021 89
imp 232 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 3651 3860
imp 4031 89
imp 4032 89
imp 232 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 399 2661
all 4042
all 4043
imp 4044 436
imp 4045 89
imp 4046 89
imp 232 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
+ 2552 395
= 169 4056
imp 4057 89
all 4058
imp 4059 89
imp 4060 2661
all 4061
all 4062
+ 1849 127
s 4064
* 4065 5
s 4066
= 1405 4067
imp 4068 89
all 4069
imp 4070 89
* 1 4067
+ 4072 1403
= 17 4073
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 4071 4078
imp 4079 89
imp 4080 89
imp 4063 4081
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
imp 4055 4092
all 4093
all 4094
imp 4041 4095
v n15
* 5 4097
s 4098
+ 4099 1
= 4100 258
imp 4101 89
all 4102
imp 4103 89
+ 263 4098
= 127 4105
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
imp 4104 4110
imp 4111 89
imp 251 4112
imp 399 4113
all 4114
all 4115
imp 4116 436
imp 4117 89
imp 4118 89
imp 232 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 1399 4113
all 4128
all 4129
imp 4130 1423
imp 4131 89
imp 4132 89
imp 232 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4127 4141
all 4142
all 4143
imp 2710 4144
all 4145
spec 1440 395 1700
spec 4146 252 4147
spec 4096 112 4148
mp 4030 4149 1700
spec 4006 5 4150
spec 3964 1 4151
mp 1915 4152 1700
subst 3923 1037 127 1700 4153
mp 3802 3893 4154
mp 3775 4155 1700
= 882 882
= 3755 3830
imp 4158 89
spec 4159 1 1700
refl 882
law 4161
mp 4157 4160 4162
intro 4163
subst 3764 882 17 4156 4164
mp 3759 1700 4165
intro 4166
gen 4167
mp 3749 3754 4168
intro 4169
dne 4170
mp 886 1700 4171
intro 4172
gen 4173
mp 131 1700 4174
intro 4175
dne 4176
intro 4177
intro 4178
intro 4179
gen 4180
gen 4181
gen 4182
gen 4183
gen 4184
mp 1483 3747 4185
intro 4186
imp 752 527
all 4188
all 4189
imp 4190 772
imp 4191 89
imp 4192 89
imp 232 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
+ 400 748
= 169 4202
imp 4203 89
all 4204
imp 4205 89
imp 4206 527
all 4207
all 4208
+ 395 420
s 4210
* 4211 5
s 4212
= 1405 4213
imp 4214 89
all 4215
imp 4216 89
* 1 4213
+ 4218 1403
= 17 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 4217 4224
imp 4225 89
imp 4226 89
imp 4209 4227
imp 4228 89
imp 4229 89
imp 232 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4201 4238
all 4239
imp 1436 4240
all 4241
+ 309 0
= 169 4243
imp 4244 89
all 4245
imp 4246 89
imp 4247 416
all 4248
all 4249
* 127 112
s 4251
+ 4252 1
+ 252 0
s 4254
* 4255 5
s 4256
= 4253 4257
imp 4258 89
all 4259
imp 4260 89
* 1 4257
+ 4262 4251
= 17 4263
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 4261 4268
imp 4269 89
imp 4270 89
imp 4250 4271
imp 4272 89
imp 4273 89
imp 232 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 1764 4282
all 4283
ind 1436
+ 400 0
= 169 4286
imp 4287 89
all 4288
imp 4289 89
imp 4290 527
all 4291
all 4292
+ 395 0
s 4294
* 4295 5
s 4296
= 330 4297
imp 4298 89
all 4299
imp 4300 89
* 1 4297
+ 4302 112
= 17 4303
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
imp 4301 4308
imp 4309 89
imp 4310 89
imp 4293 4311
imp 4312 89
imp 4313 89
imp 232 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
= 1 69
= 70 17
imp 1956 721
spec 723 112 1700
spec 4325 1 4326
mp 1764 4327 1700
subst 1748 1 51 4328 1984
spec 53 5 1700
subst 4324 51 1 4329 4330
refl 59
law 4332
subst 4323 59 5 4331 4333
imp 1069 527
all 4335
all 4336
= 1557 3898
imp 4338 89
all 4339
imp 4340 89
+ 3903 252
= 17 4342
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
imp 4341 4347
imp 4348 89
imp 4349 89
imp 4337 4350
imp 4351 89
imp 4352 89
imp 232 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
+ 17 0
+ 112 0
= 1 4363
add0 17
law 4365
refl 4362
law 4367
subst 4364 4362 17 4366 4368
subst 4361 17 4362 4369 1700
subst 4322 5 59 4334 4370
intro 4371
gen 4372
mp 4284 4285 4373
= 5 3185
imp 4375 89
imp 1793 4376
imp 4377 89
imp 4378 89
all 4379
= 169 2476
imp 4381 89
all 4382
imp 4383 89
imp 4384 1525
all 4385
all 4386
s 531
* 4388 5
s 4389
= 330 4390
imp 4391 89
all 4392
imp 4393 89
* 1 4390
+ 4395 112
= 17 4396
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
imp 4394 4401
imp 4402 89
imp 4403 89
imp 4387 4404
imp 4405 89
imp 4406 89
imp 232 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
* 1 395
= 5 4416
imp 4417 89
imp 2180 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4415 4423
imp 752 1865
all 4425
all 4426
imp 4427 772
imp 4428 89
imp 4429 89
imp 232 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
* 1 309
= 5 4439
imp 4440 89
imp 3692 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4438 4446
all 4447
spec 808 127 1700
spec 4448 5 4449
spec 4424 1 4450
mp 4201 4451 1700
+ 511 2476
= 169 4453
imp 4454 89
all 4455
imp 4456 89
imp 4457 1525
all 4458
all 4459
* 395 127
s 4461
+ 4462 1
+ 309 531
s 4464
* 4465 5
s 4466
= 4463 4467
imp 4468 89
all 4469
imp 4470 89
* 1 4467
+ 4472 4461
= 17 4473
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
imp 4471 4478
imp 4479 89
imp 4480 89
imp 4460 4481
imp 4482 89
imp 4483 89
imp 232 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
+ 1509 2587
= 169 4493
imp 4494 89
all 4495
imp 4496 89
imp 4497 1865
all 4498
all 4499
s 4202
* 4501 5
s 4502
= 330 4503
imp 4504 89
all 4505
imp 4506 89
* 1 4503
+ 4508 112
= 17 4509
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 4507 4514
imp 4515 89
imp 4516 89
imp 4500 4517
imp 4518 89
imp 4519 89
imp 232 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
* 882 252
* 3830 395
= 4530 1
* 112 3185
* 127 691
= 4533 3755
= 1 17
refl 5
law 4536
subst 4535 5 3185 1700 4537
refl 4532
law 4539
subst 4534 3185 5 4538 4540
* 1 1219
= 1 4533
= 4533 1
* 798 252
* 452 1
* 5 3755
= 4546 4547
spec 86 1 1700
spec 85 112 4549
spec 4548 252 4550
= 4530 4416
* 1 127
= 3755 4553
spec 66 112 1700
spec 4554 1 4555
refl 4529
law 4557
subst 4552 882 798 4556 4558
= 1 4530
* 3830 1
* 127 59
= 4561 4562
* 252 5
* 4564 1
* 252 59
= 4565 4566
all 4567
spec 86 112 1700
spec 4568 1 4569
spec 4563 252 4570
subst 4560 4529 4532 4571 4558
subst 4544 4529 4545 4559 4572
subst 4544 4545 4542 4551 4573
subst 4543 4532 4542 4574 4540
subst 4531 4545 4542 4551 4559
subst 4531 4542 4532 4575 4576
subst 4531 4532 148 4541 4577
imp 1069 1865
all 4579
all 4580
* 3803 511
s 4582
+ 4583 1
= 4584 3898
imp 4585 89
all 4586
imp 4587 89
+ 3903 4582
= 17 4589
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 4588 4594
imp 4595 89
imp 4596 89
imp 4581 4597
imp 4598 89
imp 4599 89
imp 232 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
s 133
+ 127 168
+ 252 112
s 4611
= 4612 1
+ 17 127
+ 51 4614
+ 252 329
= 1 4616
= 4616 1
+ 51 17
+ 127 4619
+ 51 112
+ 252 4621
= 4622 1
+ 51 133
+ 51 4611
= 4625 304
+ 1 252
= 1501 4627
spec 15 127 1700
spec 4628 17 4629
refl 4624
law 4631
subst 4626 133 4614 4630 4632
+ 252 304
+ 51 1501
= 4634 4635
+ 395 8
+ 5 1839
= 4637 4638
all 4639
spec 34 127 1700
spec 4640 51 4641
spec 4636 17 4642
subst 4623 4624 4615 4633 4643
= 4616 1501
= 329 1
+ 17 51
+ 1 112
= 113 4648
spec 15 17 1700
spec 4649 51 4650
+ 112 51
= 1 4652
= 4652 1
s 4362
s 4363
= 4656 193
refl 4655
law 4658
subst 4657 4362 17 4366 4659
addS 17 0
law 4661
subst 4654 4655 168 4660 4662
refl 4647
law 4664
subst 4653 4647 168 4663 4665
subst 4646 4647 4619 4651 4666
refl 4610
law 4668
subst 4645 168 4619 4667 4669
subst 4618 4620 4615 4644 4670
subst 4617 4610 4615 4671 4669
+ 4614 51
+ 112 252
+ 4674 51
= 4675 1
+ 51 127
+ 17 4677
+ 112 304
+ 51 113
= 4679 4680
+ 127 8
+ 5 128
= 4682 4683
all 4684
spec 34 17 1700
spec 4685 51 4686
spec 4681 127 4687
+ 127 51
+ 17 4689
+ 252 51
+ 112 4691
= 4692 113
spec 4628 51 4629
refl 4690
law 4695
subst 4693 4689 4677 4694 4696
+ 4674 1
+ 112 1501
= 4698 4699
+ 127 5
+ 4701 1
= 4702 4682
all 4703
spec 23 17 1700
spec 4704 127 4705
spec 4700 51 4706
subst 4676 4690 4678 4697 4707
subst 4676 4678 4615 4688 4708
s 4614
= 1 4675
+ 4614 0
s 4712
+ 4674 0
s 4714
= 4715 193
add0 4614
law 4717
refl 4713
law 4719
subst 4716 4712 4614 4718 4720
addS 4614 0
law 4722
subst 4676 4713 4710 4721 4723
refl 4673
law 4725
subst 4711 4673 4710 4724 4726
= 4612 193
refl 4609
law 4729
subst 4728 133 4614 4630 4730
subst 4613 4710 4673 4727 4731
subst 4613 4673 4615 4709 4732
subst 4613 4615 4610 4672 4733
+ 511 309
= 169 4735
imp 4736 89
all 4737
imp 4738 89
imp 4739 1525
all 4740
all 4741
+ 309 252
s 4743
* 4744 5
s 4745
= 3778 4746
imp 4747 89
all 4748
imp 4749 89
* 1 4746
+ 4751 3776
= 17 4752
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
imp 4750 4757
imp 4758 89
imp 4759 89
imp 4742 4760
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
+ 1509 400
= 169 4772
imp 4773 89
all 4774
imp 4775 89
imp 4776 1865
all 4777
all 4778
s 1395
* 4780 5
s 4781
= 330 4782
imp 4783 89
all 4784
imp 4785 89
* 1 4782
+ 4787 112
= 17 4788
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
imp 4786 4793
imp 4794 89
imp 4795 89
imp 4779 4796
imp 4797 89
imp 4798 89
imp 232 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
s 4772
= 169 4808
imp 4809 89
all 4810
imp 4811 89
imp 4812 1865
all 4813
all 4814
s 4780
* 4816 5
s 4817
= 3447 4818
imp 4819 89
all 4820
imp 4821 89
* 1 4818
+ 4823 3445
= 17 4824
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 4822 4829
imp 4830 89
imp 4831 89
imp 4815 4832
imp 4833 89
imp 4834 89
imp 232 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4807 4843
spec 3504 133 3505
spec 4844 882 4845
= 3934 4782
imp 4847 89
all 4848
imp 4849 89
+ 4787 3932
= 17 4851
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
imp 4850 4856
imp 4857 89
imp 4858 89
imp 4779 4859
imp 4860 89
imp 4861 89
imp 232 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 2180 4870
spec 4871 1 1700
mp 1793 4872 1700
mp 4771 4846 4873
subst 4608 4609 4610 4734 4874
subst 4528 4529 148 4578 4875
intro 4876
mp 4375 1700 1700
intro 4878
intro 4879
mp 4377 1700 4880
intro 4881
dne 4882
mp 4375 4877 4883
intro 4884
mp 1793 1700 1700
intro 4886
intro 4887
mp 4377 1700 4888
intro 4889
dne 4890
mp 1793 4885 4891
intro 4892
mp 4378 4893 1700
mp 4492 1700 4894
intro 4895
gen 4896
mp 4380 4452 4897
intro 4898
dne 4899
intro 4900
gen 4901
intro 4902
gen 4903
mp 4242 4374 4904
intro 4905
gen 4906
gen 4907
gen 4908
mp 1441 4187 4909
intro 4910
imp 4384 416
all 4912
all 4913
= 563 4390
imp 4915 89
all 4916
imp 4917 89
+ 4395 127
= 17 4919
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
imp 4918 4924
imp 4925 89
imp 4926 89
imp 4914 4927
imp 4928 89
imp 4929 89
imp 232 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4914 4404
imp 4939 89
imp 4940 89
imp 232 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 4949 104
imp 4938 4950
all 4951
all 4952
imp 1378 4953
all 4954
= 563 219
imp 4956 89
all 4957
imp 4958 89
+ 224 127
= 17 4960
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
imp 4959 4965
imp 4966 89
imp 4967 89
imp 328 4968
imp 4969 89
imp 4970 89
imp 232 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 354 104
imp 4979 4980
all 4981
all 4982
ind 1378
imp 1764 721
spec 723 17 1700
spec 4985 1 4986
mp 354 4987 1700
subst 1748 1 51 4988 1984
spec 4985 5 4986
mp 4979 4990 1700
subst 2390 51 1 4989 4991
intro 4992
intro 4993
gen 4994
gen 4995
mp 4983 4984 4996
imp 1448 1541
imp 4998 89
imp 4999 89
imp 232 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
= 17 4553
imp 5009 89
imp 5008 5010
imp 5011 89
imp 5012 89
all 5013
imp 3204 527
all 5015
all 5016
= 330 3213
imp 5018 89
all 5019
imp 5020 89
+ 3218 112
= 17 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5021 5027
imp 5028 89
imp 5029 89
imp 5017 5030
imp 5031 89
imp 5032 89
imp 232 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 3578 2492
imp 5042 89
imp 5043 89
imp 232 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 4376
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5041 5057
imp 752 1525
all 5059
all 5060
imp 5061 772
imp 5062 89
imp 5063 89
imp 232 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 1879 4418
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5072 5077
all 5078
spec 808 112 1700
spec 5079 17 5080
spec 5058 5 5081
mp 4938 5082 1700
= 17 3185
imp 5084 89
imp 5052 5085
imp 5086 89
imp 5087 89
all 5088
= 563 3213
imp 5090 89
all 5091
imp 5092 89
+ 3218 127
= 17 5094
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
imp 5093 5099
imp 5100 89
imp 5101 89
imp 5017 5102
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
imp 3247 1525
all 5114
all 5115
= 330 3256
imp 5117 89
all 5118
imp 5119 89
+ 3261 112
= 17 5121
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
imp 5120 5126
imp 5127 89
imp 5128 89
imp 5116 5129
imp 5130 89
imp 5131 89
imp 232 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 3612 2838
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
imp 5151 4418
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
imp 5140 5156
spec 4448 112 4449
spec 5157 5 5158
mp 5113 5159 1700
= 112 17
= 127 1
* 17 395
= 5163 1
= 1 112
mp 5084 1700 1700
intro 5166
intro 5167
mp 5086 1700 5168
intro 5169
dne 5170
refl 17
law 5172
subst 5165 17 3185 5171 5173
= 5163 4416
= 563 2478
imp 5176 89
all 5177
imp 5178 89
+ 2483 127
= 17 5180
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
imp 5179 5185
imp 5186 89
imp 5187 89
imp 3578 5188
imp 5189 89
imp 5190 89
imp 232 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
= 1557 2824
imp 5200 89
all 5201
imp 5202 89
+ 2829 252
= 17 5204
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
imp 5203 5209
imp 5210 89
imp 5211 89
imp 3612 5212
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
imp 5151 2390
imp 5223 5224
imp 4041 104
imp 3678 5226
all 5227
spec 5228 5 1700
spec 5225 1 5229
= 112 253
imp 5231 89
imp 5199 5232
mp 5199 1700 1700
intro 5234
intro 5235
mp 5233 1700 5236
intro 5237
dne 5238
mp 5199 5230 5239
mp 5052 1700 1700
intro 5241
intro 5242
mp 5086 1700 5243
intro 5244
dne 5245
mp 5052 5240 5246
refl 253
law 5248
subst 5175 5 1 5247 5249
subst 5164 3185 17 5174 5250
mp 5231 1700 1700
intro 5252
intro 5253
mp 5233 1700 5254
intro 5255
dne 5256
subst 5162 253 17 5251 5257
mp 5161 1700 5258
intro 5259
gen 5260
mp 5089 5160 5261
intro 5262
dne 5263
mp 37 1700 5264
intro 5265
gen 5266
mp 5014 5083 5267
intro 5268
dne 5269
intro 5270
intro 5271
gen 5272
gen 5273
intro 5274
gen 5275
mp 4955 4997 5276
gen 5277
mp 1380 4911 5278
intro 5279
imp 783 89
all 5281
imp 5282 89
imp 1348 5283
all 5284
imp 720 89
all 5286
imp 5287 89
ind 1348
spec 5286 51 1700
mp 287 5290 2382
intro 5291
mp 5288 5289 5292
imp 4949 89
all 5294
imp 5295 89
* 1 17
spec 5294 5297 1700
* 112 395
s 5299
+ 5300 1
= 5301 4390
imp 5302 89
all 5303
imp 5304 89
+ 4395 5299
= 17 5306
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 5305 5311
imp 5312 89
imp 5313 89
imp 4914 5314
imp 5315 89
imp 5316 89
imp 232 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 797 5325
* 112 309
s 5327
+ 5328 1
= 5329 758
imp 5330 89
all 5331
imp 5332 89
+ 763 5327
= 17 5334
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
imp 5333 5339
imp 5340 89
imp 5341 89
imp 4190 5342
imp 5343 89
imp 5344 89
imp 232 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 1394 5353
all 5354
spec 1248 17 1700
spec 5355 5 5356
spec 5326 1 5357
mp 831 5358 1700
mp 1245 5298 5359
intro 5360
mp 5296 1700 5361
intro 5362
gen 5363
mp 1347 1700 5364
intro 5365
dne 5366
intro 5367
gen 5368
mp 5285 5293 5369
gen 5370
mp 1350 5280 5371
intro 5372
+ 148 1
= 5374 17
imp 5375 89
all 5376
imp 5377 89
= 113 148
imp 5379 89
all 5380
imp 5381 89
= 128 146
imp 5383 89
all 5384
imp 5385 89
= 147 5
imp 5387 89
all 5388
imp 5389 89
imp 5390 1117
imp 5386 5391
imp 108 2931
imp 2071 5393
all 5394
spec 125 17 1700
spec 5395 70 5396
spec 5392 5 5397
= 128 3830
imp 5399 89
all 5400
imp 5401 89
imp 308 5402
spec 903 17 1700
spec 5403 1 5404
spec 2915 1 2916
spec 97 1 1700
mp 97 5406 5407
subst 191 0 1 1700 2921
mp 191 1700 5409
intro 5410
mp 1740 5408 5411
mp 308 5405 5412
mp 5382 5398 5413
= 148 1
imp 5415 5390
spec 110 70 1700
spec 5416 5 5417
mp 1338 5418 1700
mp 5378 5414 5419
intro 5420
* 17 0
mul0 17
law 5423
= 148 882
refl 70
law 5426
subst 5425 1 0 1700 5427
subst 5415 5422 0 5424 5428
= 1 148
subst 5430 70 5 1700 5427
subst 2390 70 0 5429 5431
mp 393 1700 5432
intro 5433
mp 192 5421 5434
mp 117 1700 5435
intro 5436
gen 5437
mp 1340 1700 5438
intro 5439
dne 5440
intro 5441
intro 5442
gen 5443
gen 5444
mp 1345 5373 5445
intro 5446
imp 296 89
spec 198 1 1700
mp 192 5449 1700
imp 1642 89
all 5451
imp 5452 89
imp 2017 89
all 5454
imp 5455 89
subst 4535 5 193 1700 4537
= 1265 691
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 1263 5462
imp 5463 89
imp 5464 89
imp 1822 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 1259 5470
imp 1500 5471
imp 5472 89
imp 1255 5473
imp 5474 89
imp 5475 89
imp 1807 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
spec 1291 17 1700
mp 1990 1994 1700
mp 383 5482 5483
spec 5481 1 5484
subst 5456 193 5 5457 5485
mp 5453 1700 5486
intro 5487
gen 5488
mp 196 5450 5489
intro 5490
dne 5491
mp 1335 1700 5492
intro 5493
spec 1333 0 1700
imp 1764 863
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 308 5500
imp 383 5501
imp 5502 89
imp 299 5503
imp 5504 89
imp 5505 89
imp 1749 5506
imp 5507 89
spec 1328 5 1700
subst 5508 0 1 3733 5509
mp 376 5495 5510
intro 5511
mp 1335 1700 5512
intro 5513
mp 192 5494 5514
intro 5515
dne 5516
mp 1335 1700 5517
intro 5518
imp 391 5508
spec 1331 5 1700
spec 5520 1 5521
mp 296 5522 1700
mp 376 5495 5523
intro 5524
mp 1335 1700 5525
intro 5526
mp 5448 5519 5527
intro 5528
dne 5529
gen 5530
gen 5531
mp 1337 5447 5532
intro 5533
intro 2921
mp 298 1700 5535
mp 299 1700 5535
= 217 51
imp 5538 89
all 5539
imp 5540 89
spec 181 51 1700
imp 121 1253
imp 383 5543
imp 108 1253
imp 303 5545
all 5546
spec 125 216 1700
spec 5547 5 5548
spec 5544 51 5549
mp 303 5550 1700
mp 296 5551 1700
mp 5541 5542 5552
intro 5553
dne 5554
intro 5555
intro 5556
mp 370 5537 5557
intro 5558
mp 373 5536 5559
intro 5560
intro 5561
gen 5562
gen 5563
mp 1332 5534 5564
intro 5565
mp 1297 1700 5535
mp 1298 1700 5535
spec 181 0 1700
= 2 0
imp 5570 89
all 5571
imp 5572 89
imp 97 308
imp 1302 5574
spec 2298 0 2299
spec 5575 0 5576
mp 1302 5577 1700
spec 92 0 1700
mp 5573 5578 5579
mp 1302 5569 5580
intro 5581
dne 5582
intro 5583
intro 5584
mp 1322 5568 5585
intro 5586
mp 1325 5567 5587
intro 5588
gen 5589
mp 1329 5566 5590
intro 5591
s 6
= 5593 0
imp 5594 191
= 304 256
imp 5596 89
all 5597
imp 5598 89
= 8 1264
imp 5600 89
all 5601
imp 5602 89
s 1264
+ 5604 1
= 5605 452
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
imp 5603 5610
imp 5611 89
imp 5612 89
imp 447 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5599 5618
imp 383 5619
imp 5620 89
imp 5595 5621
imp 5622 89
imp 5623 89
imp 392 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 1289 5629
all 5630
= 51 0
imp 5632 191
= 304 51
imp 5634 89
all 5635
imp 5636 89
= 217 355
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
imp 1296 5642
imp 5643 89
imp 5644 89
imp 831 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5637 5650
imp 303 5651
imp 5652 89
imp 5633 5653
imp 5654 89
imp 5655 89
imp 1597 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
ind 1289
imp 5632 297
= 217 1307
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
imp 1296 5668
imp 5669 89
imp 5670 89
imp 720 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5637 5676
imp 1253 5677
imp 5678 89
imp 5663 5679
imp 5680 89
imp 5681 89
imp 1297 5682
imp 5683 89
spec 5659 0 1700
spec 378 1 1700
spec 377 51 5686
mp 1253 5687 1700
mp 5684 5685 5688
intro 5689
mp 5661 5662 5690
= 256 0
imp 5692 191
= 304 1264
imp 5694 89
all 5695
imp 5696 89
= 8 756
imp 5698 89
all 5699
imp 5700 89
s 756
+ 5702 1
= 5703 253
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
imp 5701 5708
imp 5709 89
imp 5710 89
imp 1394 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5697 5716
imp 495 5717
imp 5718 89
imp 5693 5719
imp 5720 89
imp 5721 89
imp 1628 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
= 304 329
imp 5728 89
all 5729
imp 5730 89
= 168 0
imp 5732 191
= 8 420
imp 5734 89
all 5735
imp 5736 89
+ 756 1
= 5738 253
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
imp 5737 5743
imp 5744 89
imp 5745 89
imp 1394 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 5731 5751
imp 495 5752
imp 5753 89
imp 5733 5754
imp 5755 89
imp 5756 89
imp 1628 5757
imp 5758 89
imp 5759 5751
imp 5731 5760
imp 495 5761
imp 2017 2009
imp 387 5763
imp 1500 5764
all 5765
spec 478 17 1700
spec 5766 6 5767
spec 5762 1 5768
mp 383 5769 1700
spec 483 5 1700
mp 1259 5770 5771
mp 1286 5772 1700
= 1264 0
imp 5774 191
= 304 756
imp 5776 89
all 5777
imp 5778 89
= 8 4388
imp 5780 89
all 5781
imp 5782 89
s 4388
+ 5784 1
= 5785 691
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
imp 5783 5790
imp 5791 89
imp 5792 89
imp 1822 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 5779 5798
imp 1500 5799
imp 5800 89
imp 5775 5801
imp 5802 89
imp 5803 89
imp 1807 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 503 1254
imp 5692 1254
imp 4384 527
all 5812
all 5813
imp 5814 4404
imp 5815 89
imp 5816 89
imp 232 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 5711
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5697 5830
imp 495 5831
imp 5832 89
imp 5811 5833
imp 5834 89
imp 5835 89
imp 5810 5836
imp 5837 89
spec 5807 6 1700
imp 1505 5732
imp 191 5732
imp 3207 5030
imp 5842 89
imp 5843 89
imp 232 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 5852 2996
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 308 5857
imp 1500 5858
imp 5859 89
imp 5841 5860
imp 5861 89
imp 5862 89
imp 5840 5863
imp 5864 89
+ 452 1
= 5866 1264
imp 5867 89
all 5868
imp 5869 89
* 17 252
+ 5871 1
= 5872 5
imp 5873 89
all 5874
imp 5875 89
= 8 5871
imp 5877 89
all 5878
imp 5879 89
= 452 1
imp 5880 5881
imp 5876 5882
spec 214 798 1700
spec 5883 256 5884
= 5703 5
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
imp 5890 5701
spec 490 256 1700
spec 5891 798 5892
mp 5610 5893 1700
mp 5870 5885 5894
mp 1269 5895 1700
imp 752 416
all 5897
all 5898
= 5301 758
imp 5900 89
all 5901
imp 5902 89
+ 763 5299
= 17 5904
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
imp 5903 5909
imp 5910 89
imp 5911 89
imp 5899 5912
imp 5913 89
imp 5914 89
imp 232 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
imp 5825 5865
imp 1500 5924
= 169 310
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 204 5930
imp 5931 89
imp 5932 89
imp 1879 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 308 5938
imp 1848 5939
imp 5940 89
imp 855 5941
imp 5942 89
imp 5943 89
imp 1844 5944
imp 5945 89
imp 1822 5946
imp 1848 5947
all 5948
spec 880 112 1700
spec 5949 6 5950
spec 5925 798 5951
mp 495 5952 1700
= 5329 4390
imp 5954 89
all 5955
imp 5956 89
+ 4395 5327
= 17 5958
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 5957 5963
imp 5964 89
imp 5965 89
imp 5814 5966
imp 5967 89
imp 5968 89
imp 232 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 558 5977
= 3210 758
imp 5979 89
all 5980
imp 5981 89
+ 763 3208
= 17 5983
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
imp 5982 5988
imp 5989 89
imp 5990 89
imp 5061 5991
imp 5992 89
imp 5993 89
imp 232 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 1822 6002
all 6003
spec 1248 112 1700
spec 6004 5 6005
spec 5978 1 6006
mp 447 6007 1700
mp 5923 5953 6008
subst 5865 798 256 5896 6009
mp 5838 5839 6010
intro 6011
mp 5809 1700 6012
intro 6013
imp 5692 393
imp 558 5711
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 5697 6020
imp 495 6021
imp 6022 89
imp 6015 6023
imp 6024 89
imp 6025 89
imp 504 6026
imp 6027 89
spec 5807 5 1700
imp 5774 505
imp 1552 5793
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 5779 6035
imp 1500 6036
imp 6037 89
imp 6030 6038
imp 6039 89
imp 6040 89
imp 1506 6041
imp 6042 89
imp 5707 6043
imp 5701 6044
imp 558 6045
imp 5779 6046
imp 1500 6047
= 304 4388
imp 6049 89
all 6050
imp 6051 89
= 756 0
imp 6053 393
= 8 3211
imp 6055 89
all 6056
imp 6057 89
s 3211
+ 6059 1
= 6060 310
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
imp 6058 6065
imp 6066 89
imp 6067 89
imp 1879 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 6052 6073
imp 1848 6074
imp 6075 89
imp 6054 6076
imp 6077 89
imp 6078 89
imp 1844 6079
imp 6080 89
imp 5789 6081
imp 5783 6082
imp 1822 6083
imp 6052 6084
imp 1848 6085
all 6086
imp 2226 393
= 563 401
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 562 6093
imp 6094 89
imp 6095 89
imp 3692 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 499 6101
imp 2221 6102
imp 6103 89
imp 506 6104
imp 6105 89
imp 6106 89
imp 6088 6107
imp 6108 89
imp 2404 6109
imp 451 6110
imp 1915 6111
imp 499 6112
imp 2221 6113
all 6114
all 6115
spec 592 112 1700
spec 6116 256 6117
spec 6087 5 6118
spec 6048 1 6119
mp 495 6120 1700
spec 483 168 1700
mp 5697 6121 6122
mp 447 6123 1700
= 330 1264
imp 6125 89
all 6126
imp 6127 89
= 25 420
imp 6129 89
all 6130
imp 6131 89
imp 1586 108
imp 6132 6133
spec 125 1 1700
spec 124 168 6135
spec 6134 256 6136
mp 1263 6137 1700
spec 102 168 1700
mp 6128 6138 6139
mp 5603 6124 6140
mp 5609 6141 1700
mp 6028 6029 6142
intro 6143
mp 5809 1700 6144
intro 6145
mp 5610 6014 6146
intro 6147
dne 6148
intro 6149
mp 1269 1700 1700
intro 6151
intro 6152
mp 1271 1700 6153
intro 6154
dne 6155
mp 1269 6150 6156
intro 6157
mp 1263 1700 1700
intro 6159
intro 6160
mp 1271 1700 6161
intro 6162
dne 6163
mp 1263 6158 6164
intro 6165
mp 1272 1700 1700
intro 6167
intro 6168
mp 1274 1700 6169
intro 6170
dne 6171
mp 1272 6166 6172
intro 6173
mp 447 1700 1700
intro 6175
intro 6176
mp 1274 1700 6177
intro 6178
dne 6179
mp 447 6174 6180
intro 6181
mp 1275 6182 1700
mp 5809 1700 6183
intro 6184
gen 6185
mp 1277 5773 6186
intro 6187
dne 6188
mp 5727 1700 6189
intro 6190
gen 6191
mp 1288 1700 6192
intro 6193
dne 6194
intro 6195
gen 6196
mp 5631 5691 6197
intro 6198
gen 6199
mp 1292 5592 6200
intro 6201
* 127 395
s 6203
+ 6204 1
= 6205 4390
imp 6206 89
all 6207
imp 6208 89
+ 4395 6203
= 17 6210
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
imp 6209 6215
imp 6216 89
imp 6217 89
imp 4914 6218
imp 6219 89
imp 6220 89
imp 232 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
* 252 309
s 6230
+ 6231 1
= 6232 3213
imp 6233 89
all 6234
imp 6235 89
+ 3218 6230
= 17 6237
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 6236 6242
imp 6243 89
imp 6244 89
imp 5017 6245
imp 6246 89
imp 6247 89
imp 232 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
= 7 958
imp 6257 89
all 6258
imp 6259 89
* 1 958
+ 6261 5
= 395 6262
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 6260 6267
imp 6268 89
imp 6269 251
imp 3204 6270
all 6271
all 6272
imp 6273 89
imp 6244 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
all 6280
imp 1084 251
imp 3247 6282
all 6283
all 6284
imp 6285 89
imp 5128 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
* 17 127
= 511 1154
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 1152 6300
imp 6301 89
imp 6302 251
imp 399 6303
all 6304
all 6305
imp 6306 89
imp 435 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
all 6315
all 6316
spec 1177 5 1700
spec 6317 1 6318
spec 1175 329 6319
spec 6294 6295 6320
* 395 400
s 6322
+ 6323 1
= 6324 3256
imp 6325 89
all 6326
imp 6327 89
+ 3261 6322
= 17 6329
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 6328 6334
imp 6335 89
imp 6336 89
imp 5116 6337
imp 6338 89
imp 6339 89
imp 232 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 3298 1865
all 6349
all 6350
* 309 511
s 6352
+ 6353 1
= 6354 3304
imp 6355 89
all 6356
imp 6357 89
+ 3309 6352
= 17 6359
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
imp 6358 6364
imp 6365 89
imp 6366 89
imp 6351 6367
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
= 112 225
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 223 6383
imp 6384 89
= 252 244
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
imp 242 6390
imp 6391 89
= 252 1517
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
imp 1516 6397
imp 6398 89
imp 6392 6399
imp 3247 6400
all 6401
all 6402
= 112 6329
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
imp 6328 6408
imp 6409 89
imp 6410 89
imp 6403 6411
imp 6412 89
imp 6413 89
imp 6385 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
spec 6376 5 1700
spec 6417 1 1700
* 51 112
s 6422
= 217 6423
imp 6424 89
all 6425
imp 6426 89
* 1 6423
+ 6428 51
= 127 6429
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 6427 6434
imp 6435 89
= 304 748
imp 6437 89
all 6438
imp 6439 89
= 304 2476
imp 6441 89
all 6442
imp 6443 89
* 51 127
s 6445
= 7 6446
imp 6447 89
all 6448
imp 6449 89
* 1 6446
+ 6451 5
= 252 6452
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
imp 6450 6457
imp 6458 89
* 51 17
s 6460
= 7 6461
imp 6462 89
all 6463
imp 6464 89
* 1 6461
+ 6466 5
= 112 6467
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
imp 6465 6472
imp 6473 89
imp 6459 6474
imp 6444 6475
spec 6272 0 1700
spec 6476 51 6477
spec 483 252 1700
mp 6440 6478 6479
mp 6436 6480 1700
mp 232 1700 6481
= 5 309
imp 6483 89
* 256 252
s 6485
= 514 6486
imp 6487 89
all 6488
imp 6489 89
* 1 6486
+ 6491 512
= 395 6492
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
imp 6490 6497
imp 6498 89
+ 256 1
= 6500 2587
imp 6501 89
all 6502
imp 6503 89
= 1265 3243
imp 6505 89
all 6506
imp 6507 89
* 1264 395
s 6509
= 7 6510
imp 6511 89
all 6512
imp 6513 89
* 1 6510
+ 6515 5
= 309 6516
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
imp 6514 6521
imp 6522 89
* 1264 127
s 6524
= 7 6525
imp 6526 89
all 6527
imp 6528 89
* 1 6525
+ 6530 5
= 252 6531
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
imp 6529 6536
imp 6537 89
imp 6523 6538
imp 6508 6539
* 1 400
imp 1161 6269
imp 3298 6542
all 6543
spec 6544 6 1700
spec 6540 6541 6545
= 1265 6
imp 6547 89
all 6548
imp 6549 89
imp 1734 6550
spec 175 6 1700
spec 6551 309 6552
mp 1445 6553 1700
mp 6504 6546 6554
= 330 511
imp 6556 89
all 6557
imp 6558 89
* 329 395
s 6560
= 7 6561
imp 6562 89
all 6563
imp 6564 89
* 1 6561
+ 6566 5
= 309 6567
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
imp 6565 6572
imp 6573 89
= 1512 6510
imp 6575 89
all 6576
imp 6577 89
+ 6515 1510
= 309 6579
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 6578 6584
imp 6585 89
imp 6574 6586
imp 6559 6587
* 256 309
s 6589
= 1852 6590
imp 6591 89
all 6592
imp 6593 89
* 1 6590
+ 6595 1850
= 400 6596
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
imp 6594 6601
imp 6602 89
imp 1161 6603
imp 2819 6604
all 6605
spec 6606 5 1700
spec 6588 1 6607
mp 1445 6608 1700
all 6544
imp 3347 1194
all 6611
all 6612
= 330 3243
imp 6614 89
all 6615
imp 6616 89
imp 683 6574
imp 6617 6618
imp 6613 6619
s 2228
= 169 6621
imp 6622 89
all 6623
imp 6624 89
* 168 511
s 6626
= 7 6627
imp 6628 89
all 6629
imp 6630 89
* 1 6627
+ 6632 5
= 1509 6633
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
imp 6631 6638
imp 6639 89
imp 6640 1161
imp 6625 6641
all 6642
all 6643
imp 6269 1161
imp 3298 6645
imp 6644 6646
all 6647
* 168 1509
s 6649
= 7 6650
imp 6651 89
all 6652
imp 6653 89
* 1 6650
+ 6655 5
= 1849 6656
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
imp 6654 6661
imp 6662 89
imp 6663 1193
imp 1069 6664
all 6665
all 6666
imp 1084 1193
imp 1201 6668
imp 6667 6669
all 6670
all 6671
* 168 1849
s 6673
= 7 6674
imp 6675 89
all 6676
imp 6677 89
* 1 6674
+ 6679 5
= 2228 6680
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
imp 6678 6685
imp 6686 89
= 1509 1077
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
imp 1075 6692
imp 6693 89
imp 6687 6694
imp 1069 6695
all 6696
all 6697
= 400 1125
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
imp 1123 6703
imp 6704 89
imp 6705 6640
imp 1201 6706
imp 6698 6707
all 6708
all 6709
all 6710
* 168 2228
s 6712
= 7 6713
imp 6714 89
all 6715
imp 6716 89
* 1 6713
+ 6718 5
= 2552 6719
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 6717 6724
imp 6725 89
imp 6726 1084
imp 1069 6727
all 6728
all 6729
imp 1208 6663
imp 1201 6731
imp 6730 6732
all 6733
all 6734
all 6735
all 6736
= 2645 1186
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
imp 1184 6742
imp 6743 89
imp 6744 1084
imp 1069 6745
all 6746
all 6747
= 2228 1077
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
imp 1075 6753
imp 6754 89
imp 1208 6755
imp 1201 6756
imp 6748 6757
all 6758
all 6759
all 6760
all 6761
all 6762
spec 1217 252 1700
spec 6763 127 6764
spec 6737 112 6765
spec 6711 17 6766
spec 6672 2476 6767
spec 6648 5 6768
spec 6620 1 6769
mp 6610 6770 1700
mp 3204 6771 1700
mp 251 6772 1700
mp 6269 6609 6773
mp 6499 6555 6774
intro 6775
= 25 400
imp 6777 89
all 6778
imp 6779 89
imp 2390 89
imp 6781 1734
imp 121 6782
spec 210 5 1700
spec 6783 309 6784
= 330 6
imp 6786 89
all 6787
imp 6788 89
imp 6789 121
spec 896 5 1700
spec 6790 309 6791
mp 3204 6792 1700
mp 6780 6785 6793
mp 6484 6794 1700
mp 1445 6776 6795
mp 526 1700 6796
intro 6797
* 17 1509
s 6799
+ 6800 1
* 5593 127
s 6802
= 6801 6803
imp 6804 89
all 6805
imp 6806 89
* 1 6803
+ 6808 6799
= 252 6809
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
imp 6807 6814
imp 6815 89
subst 4535 5 309 1700 4537
* 3351 127
s 6818
= 1512 6819
imp 6820 89
all 6821
imp 6822 89
* 1 6819
+ 6824 1510
= 252 6825
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
imp 6823 6830
imp 6831 89
* 2587 112
s 6833
= 7 6834
imp 6835 89
all 6836
imp 6837 89
* 1 6834
+ 6839 5
= 127 6840
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
imp 6838 6845
imp 6846 89
= 2508 6834
imp 6848 89
all 6849
imp 6850 89
+ 6839 309
= 127 6852
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
imp 6851 6857
imp 6858 89
* 3243 127
s 6860
= 2588 6861
imp 6862 89
all 6863
imp 6864 89
* 1 6861
+ 6866 400
= 252 6867
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
imp 6865 6872
imp 6873 89
= 7 6861
imp 6875 89
all 6876
imp 6877 89
+ 6866 5
= 252 6879
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
imp 6878 6884
imp 6885 89
= 309 1
imp 6886 6887
imp 6874 6888
* 3294 252
s 6890
= 169 6891
imp 6892 89
all 6893
imp 6894 89
* 1 6891
+ 6896 17
= 395 6897
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
imp 6895 6902
imp 6903 89
= 7 6891
imp 6905 89
all 6906
imp 6907 89
+ 6896 5
= 395 6909
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
imp 6908 6914
imp 6915 89
imp 6916 104
imp 6904 6917
all 6918
= 169 6561
imp 6920 89
all 6921
imp 6922 89
+ 6566 17
= 309 6924
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
imp 6923 6929
imp 6930 89
imp 6574 104
imp 6931 6932
all 6933
all 6934
= 400 664
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
imp 662 6940
imp 6941 89
= 400 676
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
imp 675 6947
imp 6948 89
imp 6949 104
imp 6942 6950
all 6951
all 6952
all 6953
spec 689 112 1700
spec 6954 17 6955
spec 6935 309 6956
spec 6919 395 6957
spec 6889 1 6958
* 2587 252
s 6960
= 2508 6961
imp 6962 89
all 6963
imp 6964 89
* 1 6961
+ 6966 309
= 395 6967
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
imp 6965 6972
imp 6973 89
= 2588 2587
imp 6975 89
all 6976
imp 6977 89
+ 3243 1
= 6979 3243
imp 6980 89
all 6981
imp 6982 89
* 3243 395
s 6984
= 7 6985
imp 6986 89
all 6987
imp 6988 89
* 1 6985
+ 6990 5
= 309 6991
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 6989 6996
imp 6997 89
imp 6998 6886
imp 6983 6999
spec 6544 309 1700
spec 7000 395 7001
spec 92 2476 1700
mp 6978 7002 7003
mp 6974 7004 1700
mp 6859 6959 7005
= 169 1002
imp 7007 89
all 7008
imp 7009 89
* 1 1002
+ 7011 17
= 252 7012
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
imp 7010 7017
imp 7018 89
subst 7019 5 309 1700 1700
mp 6847 7006 7020
subst 6832 395 1 7021 1700
subst 6816 309 5 6817 7022
mp 526 1700 7023
intro 7024
mp 6484 6798 7025
intro 7026
dne 7027
intro 7028
intro 7029
gen 7030
gen 7031
mp 5017 1700 7032
mp 6244 7033 1700
intro 7034
mp 6247 6482 7035
intro 7036
mp 6250 6421 7037
intro 7038
mp 6419 6420 7039
intro 7040
intro 7041
mp 6273 1700 1700
intro 7043
intro 7044
mp 6275 1700 7045
intro 7046
dne 7047
mp 6273 7042 7048
intro 7049
mp 6244 1700 1700
intro 7051
intro 7052
mp 6275 1700 7053
intro 7054
dne 7055
mp 6244 7050 7056
intro 7057
mp 6276 7058 1700
mp 6378 1700 7059
intro 7060
gen 7061
mp 6278 1700 7062
intro 7063
dne 7064
mp 6348 1700 7065
intro 7066
gen 7067
mp 6281 6321 7068
intro 7069
dne 7070
intro 7071
mp 435 1700 1700
intro 7073
intro 7074
mp 821 1700 7075
intro 7076
dne 7077
mp 435 7072 7078
intro 7079
mp 820 1700 1700
intro 7081
intro 7082
mp 821 1700 7083
intro 7084
dne 7085
mp 820 7080 7086
intro 7087
mp 822 1700 1700
intro 7089
intro 7090
mp 824 1700 7091
intro 7092
dne 7093
mp 822 7088 7094
intro 7095
mp 232 1700 1700
intro 7097
intro 7098
mp 824 1700 7099
intro 7100
dne 7101
mp 232 7096 7102
intro 7103
mp 825 7104 1700
mp 6256 1700 7105
intro 7106
gen 7107
mp 827 1700 7108
intro 7109
dne 7110
mp 6229 1700 7111
intro 7112
gen 7113
mp 830 1700 7114
intro 7115
dne 7116
intro 7117
gen 7118
gen 7119
gen 7120
mp 1249 6202 7121
intro 7122
* 329 309
s 7124
= 7 7125
imp 7126 89
all 7127
imp 7128 89
* 1 7125
+ 7130 5
= 400 7131
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
imp 7129 7136
imp 7137 89
imp 7138 89
all 7139
imp 1193 89
all 7141
imp 7142 89
= 1509 244
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
imp 242 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
all 7153
spec 746 395 1700
spec 7154 252 7155
spec 7143 5 7156
= 169 7125
imp 7158 89
all 7159
imp 7160 89
+ 7130 17
= 400 7162
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
imp 7161 7167
imp 7168 89
* 420 400
s 7170
= 7 7171
imp 7172 89
all 7173
imp 7174 89
* 1 7171
+ 7176 5
= 511 7177
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
imp 7175 7182
imp 7183 89
= 169 961
imp 7185 89
all 7186
imp 7187 89
* 1 961
+ 7189 17
= 395 7190
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
imp 7188 7195
imp 7196 89
= 7 961
imp 7198 89
all 7199
imp 7200 89
+ 7189 5
= 395 7202
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
imp 7201 7207
imp 7208 89
* 420 395
s 7210
= 169 7211
imp 7212 89
all 7213
imp 7214 89
* 1 7211
+ 7216 17
= 309 7217
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
imp 7215 7222
imp 7223 89
= 7 7211
imp 7225 89
all 7226
imp 7227 89
+ 7216 5
= 309 7229
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 7228 7234
imp 7235 89
imp 7236 104
imp 7224 7237
* 531 309
s 7239
= 169 7240
imp 7241 89
all 7242
imp 7243 89
* 1 7240
+ 7245 17
= 400 7246
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
imp 7244 7251
imp 7252 89
= 7 7240
imp 7254 89
all 7255
imp 7256 89
+ 7245 5
= 400 7258
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
imp 7257 7263
imp 7264 89
imp 7265 104
imp 7253 7266
all 7267
* 329 400
s 7269
= 169 7270
imp 7271 89
all 7272
imp 7273 89
* 1 7270
+ 7275 17
= 511 7276
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
imp 7274 7281
imp 7282 89
= 7 7270
imp 7284 89
all 7285
imp 7286 89
+ 7275 5
= 511 7288
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
imp 7287 7293
imp 7294 89
imp 7295 104
imp 7283 7296
all 7297
all 7298
= 1509 664
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
imp 662 7304
imp 7305 89
= 1509 676
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 675 7311
imp 7312 89
imp 7313 104
imp 7306 7314
all 7315
all 7316
all 7317
spec 689 252 1700
spec 7318 127 7319
spec 7299 17 7320
spec 7268 1 7321
spec 7238 5 7322
= 563 252
imp 7324 89
all 7325
imp 7326 89
imp 7184 7236
imp 7327 7328
imp 399 6641
all 7330
spec 7331 17 1700
spec 7329 1 7332
mp 2101 7333 1700
mp 7138 7334 1700
mp 7209 7323 7335
mp 7197 7336 1700
subst 7184 1 5 7337 1700
mp 7169 1700 7338
intro 7339
gen 7340
mp 7140 7157 7341
intro 7342
dne 7343
intro 7344
intro 7345
intro 7346
gen 7347
gen 7348
gen 7349
gen 7350
gen 7351
gen 7352
gen 7353
mp 1218 7123 7354
intro 7355
imp 562 908
imp 308 7357
all 7358
+ 252 17
+ 7360 1
= 7361 5
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
imp 7359 7366
imp 7367 89
imp 7368 89
imp 308 7369
imp 7370 89
imp 7371 89
all 7372
+ 395 112
+ 7374 1
= 7375 5
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
imp 911 7380
imp 7381 89
imp 7382 89
imp 308 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
spec 921 113 1700
spec 7388 5 7389
imp 1193 251
imp 510 7391
all 7392
all 7393
imp 7394 89
imp 1362 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
imp 1161 1132
imp 399 7404
all 7405
all 7406
imp 7407 89
all 7408
imp 1556 908
imp 308 7410
all 7411
= 1839 5
imp 7413 89
all 7414
imp 7415 89
imp 1193 1132
imp 510 7417
all 7418
all 7419
imp 7420 89
all 7421
imp 7422 89
imp 7416 7423
imp 7412 7424
imp 308 7425
= 2222 5
imp 7427 89
all 7428
imp 7429 89
imp 6640 1132
imp 1069 7431
all 7432
all 7433
imp 7434 89
all 7435
imp 7436 89
imp 7430 7437
imp 911 7438
imp 308 7439
all 7440
= 2544 5
imp 7442 89
all 7443
imp 7444 89
= 1849 1077
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
imp 1075 7450
imp 7451 89
imp 7452 1132
imp 1069 7453
all 7454
all 7455
imp 7456 89
all 7457
imp 7458 89
imp 7445 7459
imp 911 7460
imp 308 7461
all 7462
all 7463
spec 1145 127 1700
spec 7464 112 7465
spec 7441 17 7466
spec 7426 1 7467
mp 308 7468 1700
mp 7359 7469 1700
= 1501 7360
imp 7471 89
all 7472
imp 7473 89
= 1839 7374
imp 7475 89
all 7476
imp 7477 89
imp 7379 7416
imp 7478 7479
= 2222 17
imp 7481 89
all 7482
imp 7483 89
imp 108 7430
imp 7484 7485
all 7486
spec 125 127 1700
spec 7487 4701 7488
spec 7480 1 7489
= 4701 4701
spec 7472 5 1700
refl 4701
law 7493
mp 7491 7492 7494
intro 7495
mp 7474 7490 7496
mp 7365 7497 1700
mp 2931 7470 7498
= 1557 1450
imp 7500 89
all 7501
imp 7502 89
+ 1455 252
= 17 7504
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 7503 7509
imp 7510 89
imp 6640 251
imp 1445 7512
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
* 531 112
s 7525
= 563 7526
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
= 127 6262
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
imp 6260 7544
imp 7545 89
= 112 6262
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
imp 6260 7551
imp 7552 89
imp 7546 7553
imp 510 7554
all 7555
all 7556
imp 7557 89
imp 7539 7558
imp 7559 89
imp 7560 89
all 7561
imp 1556 993
imp 308 7563
all 7564
imp 2184 1055
imp 308 7566
all 7567
* 748 127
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
= 252 1077
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
imp 1075 7588
imp 7589 89
imp 7590 1091
imp 1445 7591
all 7592
all 7593
imp 7594 89
imp 7583 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 451 7600
imp 7568 7601
imp 499 7602
imp 451 949
imp 308 7604
all 7605
= 5 7190
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
imp 7188 7611
imp 7612 89
= 395 1154
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
imp 1152 7618
imp 7619 89
= 112 1154
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
imp 1152 7625
imp 7626 89
imp 7620 7627
imp 1069 7628
all 7629
all 7630
imp 7631 89
imp 7613 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
imp 562 7637
imp 7606 7638
imp 945 7639
all 7640
spec 1107 1 1700
spec 1106 5 7642
spec 7641 112 7643
spec 7603 17 7644
mp 387 7645 1700
mp 7565 7646 1700
= 7375 17
imp 7648 89
all 7649
imp 7650 89
= 113 7374
imp 7652 89
all 7653
imp 7654 89
+ 309 127
= 128 7656
imp 7657 89
all 7658
imp 7659 89
+ 7656 1
= 7661 5
imp 7662 89
all 7663
imp 7664 89
imp 7665 1117
imp 7660 7666
spec 5395 7360 5396
spec 7667 5 7668
+ 17 252
= 7670 7360
spec 7653 252 1700
spec 4649 252 4650
mp 7671 7672 7673
intro 7674
mp 7655 7669 7675
mp 7651 7676 1700
mp 117 7647 7677
= 2185 2478
imp 7679 89
all 7680
imp 7681 89
+ 2483 395
= 17 7683
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
imp 7682 7688
imp 7689 89
imp 6663 251
imp 2472 7691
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
spec 7701 1 1700
imp 1193 7553
imp 510 7705
all 7706
all 7707
imp 7708 89
imp 7539 7709
imp 7710 89
spec 7519 17 1700
mp 7539 1700 1700
= 330 400
imp 7714 89
all 7715
imp 7716 89
= 252 6567
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
imp 6565 7722
imp 7723 89
= 127 6567
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
imp 6565 7729
imp 7730 89
imp 7724 7731
imp 7717 7732
= 252 1154
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
imp 1152 7738
imp 7739 89
imp 7620 7740
imp 2472 7741
all 7742
spec 7743 5 1700
spec 7733 1 7744
mp 510 7745 1700
* 329 511
s 7747
= 7 7748
imp 7749 89
all 7750
imp 7751 89
* 1 7748
+ 7753 5
= 1509 7754
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
imp 7752 7759
imp 7760 89
imp 7761 7724
imp 7717 7762
imp 6663 7620
imp 2472 7764
all 7765
spec 7766 5 1700
spec 7763 1 7767
mp 510 7768 1700
mp 1193 7769 1700
mp 7546 7746 7770
intro 7771
intro 7772
gen 7773
gen 7774
mp 7708 7713 7775
intro 7776
mp 7711 7712 7777
intro 7778
mp 7521 7704 7779
intro 7780
intro 7781
mp 7557 1700 1700
intro 7783
intro 7784
mp 7559 1700 7785
intro 7786
dne 7787
mp 7557 7782 7788
intro 7789
intro 7713
intro 7791
mp 7559 1700 7792
intro 7793
dne 7794
mp 7539 7790 7795
intro 7796
mp 7560 7797 1700
mp 7703 1700 7798
intro 7799
gen 7800
mp 7562 7678 7801
intro 7802
dne 7803
mp 7524 1700 7804
intro 7805
gen 7806
mp 7409 7499 7807
intro 7808
dne 7809
intro 7810
mp 7365 1700 1700
intro 7812
intro 7813
mp 7367 1700 7814
intro 7815
dne 7816
mp 7365 7811 7817
intro 7818
mp 7359 1700 1700
intro 7820
intro 7821
mp 7367 1700 7822
intro 7823
dne 7824
mp 7359 7819 7825
intro 7826
mp 7368 1700 1700
intro 7828
intro 7829
mp 7370 1700 7830
intro 7831
dne 7832
mp 7368 7827 7833
intro 7834
mp 308 1700 1700
intro 7836
intro 7837
mp 7370 1700 7838
intro 7839
dne 7840
mp 308 7835 7841
intro 7842
mp 7371 7843 1700
mp 7403 1700 7844
intro 7845
gen 7846
mp 7373 7390 7847
intro 7848
dne 7849
gen 7850
gen 7851
gen 7852
gen 7853
mp 1178 7356 7854
intro 7855
= 169 127
imp 7857 89
all 7858
imp 7859 89
imp 1161 7553
imp 7860 7861
all 7862
all 7863
imp 7864 89
all 7865
imp 7866 89
imp 451 7867
all 7868
= 25 17
imp 7870 89
all 7871
imp 7872 89
spec 7868 5 1700
spec 92 5 1700
mp 7873 7874 7875
intro 7876
= 169 420
imp 7878 89
all 7879
imp 7880 89
imp 7881 7861
all 7882
all 7883
imp 7884 89
all 7885
imp 7886 89
imp 1000 7887
imp 7868 7888
all 7889
= 2 17
imp 7891 89
all 7892
imp 7893 89
imp 236 1133
all 7895
all 7896
imp 7897 89
all 7898
imp 7899 89
imp 7894 7900
ind 7868
= 0 244
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
imp 242 7907
imp 7908 89
imp 6269 7909
imp 236 7910
all 7911
all 7912
spec 7898 0 1700
= 330 0
imp 7915 89
all 7916
imp 7917 89
imp 97 1734
imp 7918 7919
spec 2110 0 2111
spec 7920 5 7921
mp 236 7922 1700
spec 97 5 1700
mp 7894 7923 7924
mp 2096 2097 7925
intro 7926
dne 7927
intro 7928
intro 7929
gen 7930
gen 7931
mp 7913 7914 7932
intro 7933
intro 7934
mp 7901 7902 7935
mp 451 1700 1700
= 169 531
imp 7938 89
all 7939
imp 7940 89
imp 1193 1091
imp 7941 7942
all 7943
all 7944
imp 7945 89
all 7946
imp 7947 89
imp 6574 89
all 7949
imp 1161 89
all 7951
imp 7952 89
= 511 244
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
imp 242 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
all 7963
spec 746 252 1700
spec 7964 127 7965
spec 7953 5 7966
imp 6640 7627
imp 752 7968
all 7969
all 7970
imp 7971 89
all 7972
imp 7973 89
* 420 252
s 7975
= 169 7976
imp 7977 89
all 7978
imp 7979 89
* 1 7976
+ 7981 17
= 5 7982
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
imp 7980 7987
imp 7988 89
imp 7740 7627
imp 399 7990
all 7991
all 7992
imp 7993 89
imp 7989 7994
imp 7995 89
imp 7996 89
all 7997
= 59 395
imp 7999 89
all 8000
imp 8001 89
imp 1556 8002
imp 308 8003
all 8004
* 531 395
s 8006
= 169 8007
imp 8008 89
all 8009
imp 8010 89
* 1 8007
+ 8012 17
= 5 8013
imp 8014 89
all 8015
imp 8016 89
imp 8017 89
imp 8011 8018
imp 8019 89
= 395 1186
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 1184 8025
imp 8026 89
= 112 1186
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
imp 1184 8032
imp 8033 89
imp 8027 8034
imp 510 8035
all 8036
all 8037
imp 8038 89
imp 8020 8039
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
imp 1556 8044
imp 8005 8045
imp 1487 8046
= 59 309
imp 8048 89
all 8049
imp 8050 89
imp 451 8051
imp 308 8052
all 8053
= 5 7162
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
imp 7161 8059
imp 8060 89
= 309 6633
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
imp 6631 8066
imp 8067 89
= 112 6633
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 6631 8073
imp 8074 89
imp 8068 8075
imp 1069 8076
all 8077
all 8078
imp 8079 89
imp 8061 8080
imp 8081 89
imp 8082 89
all 8083
imp 8084 89
imp 2184 8085
imp 8054 8086
imp 2465 8087
all 8088
= 400 1077
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
imp 1075 8094
imp 8095 89
imp 8096 1091
imp 1069 8097
all 8098
all 8099
imp 8100 89
imp 1065 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
imp 451 8106
imp 1058 8107
imp 499 8108
all 8109
all 8110
spec 1107 5 1700
spec 8111 112 8112
spec 8089 17 8113
spec 8047 1 8114
mp 945 8115 1700
imp 2507 8002
imp 308 8117
spec 8118 1 1700
mp 308 8119 1700
= 128 395
imp 8121 89
all 8122
imp 8123 89
= 25 252
imp 8125 89
all 8126
imp 8127 89
imp 2931 108
imp 8128 8129
spec 124 112 6135
spec 8130 252 8131
mp 562 8132 1700
mp 8124 8133 1700
mp 2184 8120 8134
intro 8135
intro 8136
gen 8137
mp 952 8116 8138
= 2222 127
imp 8140 89
all 8141
imp 8142 89
imp 7445 108
imp 6780 8144
spec 124 395 6135
spec 8145 112 8146
* 420 309
s 8148
= 7 8149
imp 8150 89
all 8151
imp 8152 89
* 1 8149
+ 8154 5
= 400 8155
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
imp 8153 8160
imp 8161 89
imp 8162 2586
= 8 511
imp 8164 89
all 8165
imp 8166 89
imp 1193 8167
all 8168
= 8 1509
imp 8170 89
all 8171
imp 8172 89
imp 7150 8173
all 8174
all 8175
spec 1112 395 1700
spec 8176 252 8177
spec 8169 17 8178
spec 8163 1 8179
mp 6574 8180 1700
mp 2507 8147 8181
mp 8143 8182 1700
mp 562 8139 8183
imp 6663 8034
imp 4384 8185
all 8186
all 8187
imp 8188 89
all 8189
imp 8190 89
spec 8189 1 1700
= 5 252
imp 8193 89
= 330 309
imp 8195 89
all 8196
imp 8197 89
= 395 7288
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
imp 7287 8203
imp 8204 89
= 127 7288
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 7287 8210
imp 8211 89
imp 8205 8212
imp 8198 8213
= 252 6633
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
imp 6631 8219
imp 8220 89
imp 8068 8221
imp 1445 8222
all 8223
spec 8224 5 1700
spec 8214 1 8225
mp 399 8226 1700
* 329 1509
s 8228
= 7 8229
imp 8230 89
all 8231
imp 8232 89
* 1 8229
+ 8234 5
= 1849 8235
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
imp 8233 8240
imp 8241 89
imp 8242 8205
imp 8198 8243
imp 6687 8068
imp 1445 8245
all 8246
spec 8247 5 1700
spec 8244 1 8248
mp 399 8249 1700
mp 6640 8250 1700
mp 7740 8227 8251
intro 8252
= 25 395
imp 8254 89
all 8255
imp 8256 89
spec 6783 252 6784
spec 6790 252 6791
mp 752 8259 1700
mp 8257 8258 8260
mp 8194 8261 1700
mp 399 8253 8262
mp 7627 1700 8263
intro 8264
* 6 400
s 8266
= 169 8267
imp 8268 89
all 8269
imp 8270 89
* 1 8267
+ 8272 17
= 127 8273
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
imp 8271 8278
imp 8279 89
subst 4535 5 252 1700 4537
* 748 511
s 8282
= 7 8283
imp 8284 89
all 8285
imp 8286 89
* 1 8283
+ 8288 5
= 1509 8289
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
imp 8287 8294
imp 8295 89
* 2476 400
s 8297
= 7 8298
imp 8299 89
all 8300
imp 8301 89
* 1 8298
+ 8303 5
= 127 8304
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
imp 8302 8309
imp 8310 89
= 563 8283
imp 8312 89
all 8313
imp 8314 89
+ 8288 127
= 1509 8316
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
imp 8315 8321
imp 8322 89
* 2476 1509
s 8324
= 1557 8325
imp 8326 89
all 8327
imp 8328 89
* 1 8325
+ 8330 252
= 1849 8331
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 8329 8336
imp 8337 89
= 7 8325
imp 8339 89
all 8340
imp 8341 89
+ 8330 5
= 1849 8343
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
imp 8342 8348
imp 8349 89
imp 8350 5162
imp 8338 8351
* 2587 1849
s 8353
= 169 8354
imp 8355 89
all 8356
imp 8357 89
* 1 8354
+ 8359 17
= 2228 8360
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
imp 8358 8365
imp 8366 89
= 7 8354
imp 8368 89
all 8369
imp 8370 89
+ 8359 5
= 2228 8372
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
imp 8371 8377
imp 8378 89
imp 8379 104
imp 8367 8380
all 8381
* 329 2228
s 8383
= 169 8384
imp 8385 89
all 8386
imp 8387 89
* 1 8384
+ 8389 17
= 2552 8390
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
= 2552 8402
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
imp 8401 8407
imp 8408 89
imp 8409 104
imp 8397 8410
all 8411
all 8412
= 2645 664
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 662 8418
imp 8419 89
= 2645 676
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
imp 675 8425
imp 8426 89
imp 8427 104
imp 8420 8428
all 8429
all 8430
all 8431
spec 689 511 1700
spec 8432 400 8433
spec 8413 252 8434
spec 8382 112 8435
spec 8352 1 8436
mp 8323 8437 1700
mp 8296 8438 1700
subst 8311 112 1 8439 1700
intro 8440
* 6 1509
s 8442
= 169 8443
imp 8444 89
all 8445
imp 8446 89
* 1 8443
+ 8448 17
= 1849 8449
imp 8450 89
all 8451
imp 8452 89
imp 8453 89
imp 8447 8454
imp 8455 89
= 1 395
refl 252
law 8458
subst 8457 252 5 8281 8459
subst 8456 5 252 8460 1700
mp 8296 8441 8461
subst 8280 252 5 8281 8462
mp 7627 1700 8463
intro 8464
mp 8194 8265 8465
intro 8466
dne 8467
intro 8468
intro 8469
gen 8470
gen 8471
mp 7971 8192 8472
intro 8473
intro 8474
mp 7993 1700 1700
intro 8476
intro 8477
mp 7995 1700 8478
intro 8479
dne 8480
mp 7993 8475 8481
intro 8482
mp 7989 1700 1700
intro 8484
intro 8485
mp 7995 1700 8486
intro 8487
dne 8488
mp 7989 8483 8489
intro 8490
mp 7996 8491 1700
mp 8191 1700 8492
intro 8493
gen 8494
mp 7998 8184 8495
intro 8496
dne 8497
mp 7974 1700 8498
intro 8499
gen 8500
mp 7950 7967 8501
intro 8502
dne 8503
mp 7948 1700 8504
intro 8505
gen 8506
mp 7866 7937 8507
intro 8508
dne 8509
intro 8510
= 25 168
imp 8512 89
all 8513
imp 8514 89
imp 186 108
imp 8515 8516
spec 124 193 6135
spec 8517 17 8518
spec 102 1 1700
mp 102 8519 8520
mp 1000 8521 1700
mp 451 8511 8522
intro 8523
intro 8524
gen 8525
mp 7890 7936 8526
mp 7869 7877 8527
intro 8528
intro 8529
intro 8530
gen 8531
gen 8532
gen 8533
gen 8534
mp 1146 7856 8535
intro 8536
mp 248 1700 1700
intro 8538
intro 8539
mp 250 1700 8540
intro 8541
dne 8542
+ 5 243
= 8544 127
spec 8126 243 1700
* 5 658
+ 17 8547
= 8548 1
= 1 252
refl 127
law 8551
subst 8550 127 244 1700 8552
= 25 42
spec 15 5 1700
spec 8554 243 8555
subst 8549 244 127 8553 8556
mp 8545 8546 8557
intro 8558
mp 8128 1700 8559
intro 8560
gen 8561
mp 247 8543 8562
intro 8563
dne 8564
intro 8565
gen 8566
gen 8567
gen 8568
gen 8569
mp 1113 8537 8570
intro 8571
* 6 252
s 8573
* 8574 1
* 7976 17
s 8576
= 8575 8577
imp 8578 89
all 8579
imp 8580 89
imp 1941 8581
all 8582
imp 8583 89
all 8584
imp 204 949
imp 308 8586
all 8587
* 6 395
s 8589
* 8590 1
* 6561 17
s 8592
= 8591 8593
imp 8594 89
all 8595
imp 8596 89
imp 1000 8597
all 8598
imp 8599 89
all 8600
imp 8601 89
imp 8588 8602
imp 945 8603
spec 1017 17 1700
spec 8604 5 8605
mp 499 8606 1700
mp 1058 8607 1700
= 330 7976
imp 8609 89
all 8610
imp 8611 89
+ 7981 112
= 5 8613
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
imp 8612 8618
imp 8619 89
imp 1161 7627
imp 399 8621
all 8622
all 8623
imp 8624 89
imp 8620 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
* 658 5
s 8631
* 657 252
+ 8633 17
* 8632 8634
+ 252 8635
= 8636 664
imp 8637 89
all 8638
imp 8639 89
imp 8640 89
imp 662 8641
imp 8642 89
* 8007 112
s 8644
* 8006 309
+ 8646 127
* 8645 8647
+ 309 8648
= 8649 1077
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
imp 1075 8654
imp 8655 89
imp 1084 8656
imp 1069 8657
all 8658
all 8659
imp 8660 89
imp 8643 8661
imp 8662 89
s 643
* 237 127
+ 8665 5
* 8664 8666
+ 127 8667
spec 8628 8668 1700
= 25 657
imp 8670 89
all 8671
imp 8672 89
imp 121 6789
spec 175 5 1700
spec 8674 237 8675
= 128 657
imp 8677 89
all 8678
imp 8679 89
= 25 127
imp 8681 89
all 8682
imp 8683 89
= 113 252
imp 8685 89
all 8686
imp 8687 89
imp 2931 121
imp 8688 8689
= 128 17
imp 8691 89
all 8692
imp 8693 89
imp 108 1117
imp 8694 8695
all 8696
spec 125 5 1700
spec 8697 112 8698
spec 8690 237 8699
mp 8684 8700 1700
+ 6445 1
= 8702 657
imp 8703 89
all 8704
imp 8705 89
= 128 6445
imp 8707 89
all 8708
imp 8709 89
* 51 252
= 1501 8711
imp 8712 89
all 8713
imp 8714 89
+ 8711 1
= 8716 5
imp 8717 89
all 8718
imp 8719 89
imp 8720 2931
imp 8715 8721
= 1839 17
imp 8723 89
all 8724
imp 8725 89
imp 108 7416
imp 8726 8727
all 8728
spec 125 112 1700
spec 8729 6422 8730
spec 8722 237 8731
= 112 6422
imp 5162 2931
spec 110 112 1700
spec 8734 6422 8735
= 1 6445
spec 56 112 1700
refl 6422
law 8739
subst 8737 6422 112 8738 8740
mp 8733 8736 8741
mp 8710 8732 8742
= 128 127
imp 8744 89
all 8745
imp 8746 89
= 304 420
imp 8748 89
all 8749
imp 8750 89
= 8716 421
imp 8752 89
all 8753
imp 8754 89
imp 2931 8755
imp 8751 8756
= 304 531
imp 8758 89
all 8759
imp 8760 89
+ 6460 1
= 8762 532
imp 8763 89
all 8764
imp 8765 89
imp 108 8766
imp 8761 8767
all 8768
= 8762 148
imp 8770 89
all 8771
imp 8772 89
imp 108 8773
imp 499 8774
all 8775
all 8776
spec 157 51 1700
spec 8777 168 8778
spec 8769 112 8779
spec 8757 112 8780
spec 483 17 1700
mp 5731 8781 8782
spec 92 112 1700
mp 8747 8783 8784
mp 8706 8743 8785
mp 8680 8701 8786
mp 8673 8676 8787
mp 662 1700 8788
* 1 8666
+ 8790 127
* 8791 238
+ 8792 5
= 8668 8793
spec 8638 8791 1700
s 1032
* 8796 8634
+ 252 8797
* 1 8634
+ 8799 252
* 8800 658
+ 8801 17
= 8798 8802
* 7976 1
s 8804
* 7975 395
+ 8806 5
* 8805 8807
+ 395 8808
* 1 8807
+ 8810 395
* 8811 7976
+ 8812 5
= 8809 8813
all 8814
* 8007 1
s 8816
* 8006 17
+ 8818 5
* 8817 8819
+ 17 8820
* 1 8819
+ 8822 17
* 8823 8007
+ 8824 5
= 8821 8825
all 8826
all 8827
spec 1030 237 1700
spec 8828 127 8829
spec 8815 5 8830
spec 8803 1 8831
mp 8794 8795 8832
intro 8833
mp 8640 8789 8834
intro 8835
mp 8643 1700 8836
* 1071 1
= 8838 8648
imp 8839 89
all 8840
imp 8841 89
* 7125 1
= 8843 5
imp 8844 89
all 8845
imp 8846 89
+ 400 5
= 8848 7162
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
imp 7161 8853
imp 8854 89
imp 8847 8855
imp 7169 8856
+ 8806 112
* 8577 8858
= 169 7171
imp 8860 89
all 8861
imp 8862 89
+ 7176 17
= 511 8864
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
imp 8863 8869
imp 8870 89
* 7171 1
= 8872 5
imp 8873 89
all 8874
imp 8875 89
+ 511 5
= 8877 8864
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
imp 8863 8882
imp 8883 89
imp 8876 8884
imp 8871 8885
all 8886
= 169 7748
imp 8888 89
all 8889
imp 8890 89
+ 7753 17
= 1509 8892
imp 8893 89
all 8894
imp 8895 89
imp 8896 89
imp 8891 8897
imp 8898 89
* 7748 1
= 8900 5
imp 8901 89
all 8902
imp 8903 89
+ 1509 5
= 8905 8892
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
imp 8891 8910
imp 8911 89
imp 8904 8912
imp 8899 8913
all 8914
all 8915
= 1849 664
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
imp 662 8921
imp 8922 89
+ 1849 5
= 8924 664
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
imp 662 8929
imp 8930 89
imp 1036 8931
imp 8923 8932
all 8933
all 8934
all 8935
spec 1050 395 1700
spec 8936 252 8937
spec 8916 5 8938
spec 8887 1 8939
spec 8857 8859 8940
mp 1084 8941 1700
= 8838 8645
imp 8943 89
all 8944
imp 8945 89
* 748 309
s 8947
* 8948 127
s 8949
= 8843 8950
imp 8951 89
all 8952
imp 8953 89
* 8950 5
= 8843 8955
imp 8956 89
all 8957
imp 8958 89
imp 8954 8959
= 8872 17
imp 8961 89
all 8962
imp 8963 89
= 8872 69
imp 8965 89
all 8966
imp 8967 89
imp 8964 8968
all 8969
spec 893 8574 1700
spec 8970 8577 8971
spec 8960 8858 8972
= 7 395
imp 8974 89
all 8975
imp 8976 89
* 6 309
s 8978
* 8979 1
= 8980 8950
imp 8981 89
all 8982
imp 8983 89
imp 8977 8984
spec 8985 5 1700
mp 1069 8986 1700
mp 8946 8973 8987
mp 8842 8942 8988
intro 8989
intro 8990
gen 8991
gen 8992
mp 8660 8837 8993
intro 8994
mp 8663 8669 8995
intro 8996
mp 8630 1700 8997
intro 8998
gen 8999
mp 8585 8608 9000
intro 9001
dne 9002
intro 9003
intro 9004
intro 9005
gen 9006
gen 9007
gen 9008
gen 9009
mp 1108 8572 9010
intro 9011
mp 662 1700 1700
intro 9013
intro 9014
mp 670 1700 9015
intro 9016
dne 9017
mp 662 1700 9018
mp 668 1700 1700
intro 9020
intro 9021
mp 670 1700 9022
intro 9023
dne 9024
+ 395 17
= 9026 8613
imp 9027 89
all 9028
imp 9029 89
= 8804 17
imp 9031 89
all 9032
+ 309 112
+ 8012 127
= 9034 9035
imp 9036 89
all 9037
imp 9038 89
* 8 7976
+ 9040 112
= 9026 9041
spec 9037 8 1700
* 18 8007
+ 9044 127
= 4648 9045
* 5 7976
+ 9047 112
= 1 309
refl 395
law 9050
subst 9049 395 9048 1700 9051
* 17 8007
+ 9053 127
+ 9054 1
= 9055 9045
* 8007 5
= 1 9057
refl 8804
law 9059
subst 9058 8804 17 1700 9060
subst 5165 17 8804 9061 5173
+ 9054 9057
= 9063 1
* 127 252
* 1 9065
* 5 9065
+ 253 112
+ 9067 9068
+ 5 9069
+ 3185 9070
+ 9066 9071
+ 1 9072
= 1 9045
= 9045 1
+ 9067 253
+ 5 9076
+ 3185 9077
+ 9066 9078
+ 1 9079
+ 9080 112
* 252 395
* 5 9082
* 17 9082
+ 9084 5163
+ 17 9085
+ 691 9086
+ 9083 9087
+ 5 9088
+ 9089 127
= 9090 1
+ 9079 112
+ 1 9092
+ 9088 127
+ 5 9094
= 9095 8
= 9094 1
+ 9078 112
+ 9066 9098
+ 9087 127
+ 9083 9100
+ 9083 1
= 9101 9102
= 9100 1
+ 9077 112
+ 3185 9105
+ 9086 127
+ 691 9107
= 9108 3161
= 9107 1
+ 9076 112
+ 5 9111
+ 9085 127
+ 17 9113
= 9114 25
+ 9085 1
+ 5163 1
+ 9084 9117
= 9116 9118
* 395 309
* 112 9120
+ 9121 5
+ 9122 1
+ 9121 8
= 9123 9124
all 9125
spec 23 9067 1700
spec 9126 253 9127
spec 9119 112 9128
refl 9112
law 9130
subst 9115 9111 9069 9129 9131
+ 9086 1
+ 17 9116
= 9133 9134
+ 112 8
= 159 9136
all 9137
spec 23 5 1700
spec 9138 9076 9139
spec 9135 112 9140
subst 9110 9112 9070 9132 9141
refl 9106
law 9143
subst 9109 9105 9070 9142 9144
+ 9087 1
+ 691 9133
= 9146 9147
+ 3166 5
+ 9149 1
+ 3166 8
= 9150 9151
all 9152
spec 23 3185 1700
spec 9153 9077 9154
spec 9148 112 9155
subst 9104 9106 9071 9145 9156
refl 9099
law 9158
subst 9103 9098 9071 9157 9159
+ 9088 1
+ 9083 9146
= 9161 9162
* 17 9120
+ 9164 5
+ 9165 1
+ 9164 8
= 9166 9167
all 9168
spec 23 9066 1700
spec 9169 9078 9170
spec 9163 112 9171
subst 9097 9099 9072 9160 9172
refl 9093
law 9174
subst 9096 9092 9072 9173 9175
+ 9089 1
+ 5 9161
= 9177 9178
spec 23 1 1700
spec 22 9079 9180
spec 9179 112 9181
subst 9091 9093 9073 9176 9182
+ 1 127
= 9045 9184
= 9044 1
+ 9065 252
+ 51 9187
* 13 9188
+ 5 17
+ 9082 395
+ 51 9191
* 9190 9192
= 9193 1
+ 9066 3185
+ 1 9195
+ 9196 9077
+ 9083 691
+ 5 9198
+ 9199 9086
= 9200 1
+ 9195 9077
+ 1 9202
+ 9198 9086
+ 5 9204
= 9205 8
+ 9198 1
+ 9083 3161
= 9207 9208
spec 9169 3185 9170
spec 9209 9077 9210
refl 9203
law 9212
subst 9206 9202 9079 9211 9213
+ 9199 1
+ 5 9207
= 9215 9216
spec 22 9195 9180
spec 9217 9077 9218
subst 9201 9203 9080 9214 9219
* 1 9188
* 5 9188
+ 9221 9222
* 5 9192
* 17 9192
+ 9224 9225
= 9226 1
+ 9196 9222
+ 9199 9225
= 9229 9215
= 9225 1
* 5 51
* 5 9187
+ 9232 9233
* 17 51
* 17 9191
+ 9235 9236
= 9237 1
+ 5 9233
+ 17 9236
= 9240 25
+ 9082 1
* 17 9242
+ 9084 70
= 9243 9244
* 112 8
+ 148 882
= 9246 9247
all 9248
spec 74 5 1700
spec 9249 9065 9250
spec 9245 252 9251
refl 9239
law 9253
subst 9241 9233 9076 9252 9254
+ 1 9236
= 9237 9256
refl 9234
law 9258
subst 9257 9232 5 4330 9259
subst 9238 9239 9077 9255 9260
* 17 304
+ 9235 70
= 9262 9263
spec 9249 51 9250
spec 9264 9187 9265
subst 9231 9234 9077 9261 9266
refl 9228
law 9268
subst 9230 9222 9077 9267 9269
+ 1 9225
= 9226 9271
= 9224 1
* 1 9187
+ 52 9274
* 5 9191
+ 9232 9276
= 9277 1
+ 1 9274
+ 5 9276
= 9280 8
* 5 9242
+ 9083 59
= 9282 9283
spec 74 1 1700
spec 73 9065 9285
spec 9284 252 9286
refl 9279
law 9288
subst 9281 9274 9195 9287 9289
+ 1 9276
= 9277 9291
spec 53 1 1700
refl 9275
law 9294
subst 9292 52 1 9293 9295
subst 9278 9279 9196 9290 9296
* 5 304
+ 9232 59
= 9298 9299
spec 73 51 9285
spec 9300 9187 9301
subst 9273 9275 9196 9297 9302
refl 9223
law 9304
subst 9272 9221 9196 9303 9305
subst 9227 9228 9197 9270 9306
* 9190 1
+ 59 70
= 9308 9309
spec 80 1 1700
spec 79 5 9311
spec 9310 9188 9312
subst 9194 9223 9197 9307 9313
subst 9194 9197 9080 9220 9314
* 13 7976
* 9190 8007
= 9317 9308
= 8007 1
+ 9187 51
+ 9191 51
= 9321 1
+ 51 252
+ 9065 9323
+ 9082 304
+ 51 9242
= 9325 9326
+ 9120 8
+ 9120 1
+ 5 9329
= 9328 9330
all 9331
spec 34 9065 1700
spec 9332 51 9333
spec 9327 252 9334
+ 9065 4691
+ 395 51
+ 9082 9337
= 9338 9242
+ 1 395
= 1839 9340
spec 15 252 1700
spec 9341 51 9342
refl 9336
law 9344
subst 9339 4691 9323 9343 9345
+ 9191 1
+ 9082 1839
= 9347 9348
+ 9120 5
+ 9350 1
= 9351 9328
all 9352
spec 23 9065 1700
spec 9353 252 9354
spec 9349 51 9355
subst 9322 9336 9324 9346 9356
subst 9322 9324 9188 9335 9357
s 9187
= 1 9321
+ 9187 0
s 9361
+ 9191 0
s 9363
= 9364 193
add0 9187
law 9366
refl 9362
law 9368
subst 9365 9361 9187 9367 9369
addS 9187 0
law 9371
subst 9322 9362 9359 9370 9372
refl 9320
law 9374
subst 9360 9320 9359 9373 9375
= 8007 193
= 8006 1
* 4677 252
* 9323 395
= 9380 1
+ 252 9065
spec 9341 9065 9342
+ 8711 9065
* 51 395
+ 9385 9082
+ 1 9082
= 9386 9387
spec 56 252 1700
refl 9384
law 9390
subst 9388 8711 252 9389 9391
* 9323 1
+ 55 3760
= 9393 9394
+ 51 5
* 9396 1
+ 55 59
= 9397 9398
all 9399
spec 80 51 1700
spec 9400 127 9401
spec 9395 252 9402
subst 9381 9384 9382 9392 9403
subst 9381 9382 9187 9383 9404
= 8006 4416
= 531 1
= 1 4691
= 4691 1
+ 127 0
s 9410
= 4255 193
add0 127
law 9413
refl 9411
law 9415
subst 9412 9410 127 9414 9416
addS 127 0
law 9418
subst 9409 9411 420 9417 9419
refl 4689
law 9421
subst 9408 4689 420 9420 9422
subst 9407 4689 4677 4694 9423
refl 7975
law 9425
subst 9406 420 4677 9424 9426
subst 9378 9379 9187 9405 9427
refl 7976
law 9429
subst 9377 7975 9187 9428 9430
subst 9319 9359 9320 9376 9431
subst 9319 9320 9188 9358 9432
refl 9316
law 9434
subst 9318 7976 9188 9433 9435
= 9044 8012
spec 8554 1 8555
refl 9040
law 9439
subst 9437 8 13 9438 9440
subst 9186 9316 9189 9436 9441
subst 9186 9189 9080 9315 9442
refl 9041
law 9444
subst 9185 9040 9080 9443 9445
subst 9075 9081 9073 9183 9446
subst 9074 9041 9073 9447 9445
+ 9070 9196
+ 5163 127
+ 9084 9450
+ 17 9451
+ 9452 9199
= 9453 1
+ 3185 9069
+ 9066 9455
+ 1 9456
+ 5 9457
+ 691 9451
+ 9083 9459
+ 5 9460
+ 17 9461
= 9462 1
+ 5 9456
+ 1 9464
+ 17 9460
+ 5 9466
= 9467 8
= 9466 1
+ 5 9455
+ 9066 9470
+ 17 9459
+ 9083 9472
= 9473 9102
+ 17 3161
+ 691 25
= 9475 9476
+ 5 113
= 9136 9478
all 9479
spec 34 5 1700
spec 9480 3185 9481
spec 9477 9069 9482
refl 9471
law 9484
subst 9474 9470 9071 9483 9485
+ 17 9102
+ 9083 25
= 9487 9488
spec 9480 9066 9481
spec 9489 9455 9490
subst 9469 9471 9072 9486 9491
refl 9465
law 9493
subst 9468 9464 9072 9492 9494
spec 9480 1 9481
spec 32 9456 9496
subst 9463 9465 9073 9495 9497
+ 9069 9196
+ 5 9499
+ 9451 9199
+ 17 9501
= 9502 25
= 9501 1
+ 3185 9068
+ 9066 9505
+ 1 9506
+ 9067 9507
+ 691 9450
+ 9083 9509
+ 5 9510
+ 9084 9511
= 9512 1
+ 9067 9506
+ 1 9514
+ 9084 9510
+ 5 9516
= 9517 8
= 9516 1
+ 9067 9505
+ 9066 9520
+ 9084 9509
+ 9083 9522
= 9523 9102
+ 9084 3161
+ 9084 1
+ 691 9526
= 9525 9527
+ 9121 1
+ 5 9529
= 9124 9530
all 9531
spec 34 9067 1700
spec 9532 3185 9533
spec 9528 9068 9534
refl 9521
law 9536
subst 9524 9520 9455 9535 9537
+ 9084 9102
+ 9083 9526
= 9539 9540
spec 9532 9066 9533
spec 9541 9505 9542
subst 9519 9521 9456 9538 9543
refl 9515
law 9545
subst 9518 9514 9456 9544 9546
+ 9084 8
+ 5 9526
= 9548 9549
spec 9532 1 9533
spec 9550 9506 9551
subst 9513 9515 9457 9547 9552
+ 9068 9196
+ 9067 9554
+ 9450 9199
+ 9084 9556
= 9557 9526
= 9556 1
+ 3185 112
+ 9066 9560
+ 1 9561
+ 253 9562
+ 691 127
+ 9083 9564
+ 5 9565
+ 5163 9566
= 9567 1
+ 253 9561
+ 1 9569
+ 5163 9565
+ 5 9571
= 9572 8
= 9571 1
+ 253 9560
+ 9066 9575
+ 5163 9564
+ 9083 9577
= 9578 9102
+ 5163 3161
+ 691 9117
= 9580 9581
+ 5327 8
+ 5327 1
+ 5 9584
= 9583 9585
all 9586
spec 34 253 1700
spec 9587 3185 9588
spec 9582 112 9589
refl 9576
law 9591
subst 9579 9575 9505 9590 9592
+ 5163 9102
+ 9083 9117
= 9594 9595
spec 9587 9066 9588
spec 9596 9560 9597
subst 9574 9576 9506 9593 9598
refl 9570
law 9600
subst 9573 9569 9506 9599 9601
+ 5163 8
+ 5 9117
= 9603 9604
spec 9587 1 9588
spec 9605 9561 9606
subst 9568 9570 9507 9602 9607
+ 112 9196
+ 253 9609
+ 127 9199
+ 5163 9611
= 9612 9117
= 9611 1
+ 112 9195
+ 1 9615
+ 127 9198
+ 5 9617
= 9618 8
= 9617 1
+ 112 3185
+ 9066 9621
+ 127 691
+ 9083 9623
= 9624 9102
= 128 9184
spec 15 112 1700
spec 9626 3185 9627
refl 9622
law 9629
subst 9625 9621 9560 9628 9630
+ 127 9102
+ 9083 128
= 9632 9633
+ 252 8
+ 5 1501
= 9635 9636
all 9637
spec 34 112 1700
spec 9638 9066 9639
spec 9634 3185 9640
subst 9620 9622 9561 9631 9641
refl 9616
law 9643
subst 9619 9615 9561 9642 9644
spec 9638 1 9639
spec 4684 9195 9646
subst 9614 9616 9562 9645 9647
refl 9610
law 9649
subst 9613 9609 9562 9648 9650
+ 9450 1
+ 5163 128
= 9652 9653
+ 5327 5
+ 9655 1
= 9656 9583
all 9657
spec 23 253 1700
spec 9658 112 9659
spec 9654 9196 9660
subst 9559 9610 9563 9651 9661
subst 9559 9563 9507 9608 9662
refl 9555
law 9664
subst 9558 9554 9507 9663 9665
+ 9451 1
+ 9084 9652
= 9667 9668
spec 9126 9068 9127
spec 9669 9196 9670
subst 9504 9555 9508 9666 9671
subst 9504 9508 9457 9553 9672
refl 9500
law 9674
subst 9503 9499 9457 9673 9675
+ 9452 1
+ 17 9667
= 9677 9678
spec 9138 9069 9139
spec 9679 9196 9680
subst 9454 9500 9458 9676 9681
subst 9454 9458 9073 9498 9682
+ 9070 8804
+ 9452 9057
= 9685 9677
= 9057 1
* 9188 1
* 9192 5
= 9689 1
* 9187 1
+ 55 9691
* 9191 5
+ 218 9693
= 9694 1
+ 1 9691
+ 5 9693
= 9697 8
= 9693 1
* 9065 1
+ 9700 3760
* 9082 5
* 395 5
+ 9702 9703
= 9704 1
+ 9066 3760
+ 9083 9703
= 9707 9102
* 395 1
= 9709 4416
spec 66 252 1700
spec 9710 1 9711
refl 9706
law 9713
subst 9708 3760 3185 9712 9714
+ 1 9703
= 9704 9716
= 9702 1
* 127 3185
* 252 691
= 9720 1
* 4553 252
* 253 1
* 5 3760
= 9723 9724
spec 85 127 4549
spec 9725 252 9726
* 3755 252
* 4564 395
= 9729 4416
= 3760 3185
spec 66 127 1700
spec 9731 1 9732
refl 9728
law 9734
subst 9730 3755 4553 9733 9735
= 1 9729
* 9703 1
* 395 59
= 9738 9739
all 9740
spec 86 127 1700
spec 9741 1 9742
spec 4567 252 9743
subst 9737 9728 9719 9744 9735
subst 9721 9728 9722 9736 9745
subst 9721 9722 9066 9727 9746
* 127 3760
* 252 9703
= 9749 3760
refl 9748
law 9751
subst 9750 3760 3185 9712 9752
* 9082 1
* 252 9709
= 9754 9755
spec 9741 252 9742
spec 9756 1 9757
subst 9718 9748 9719 9753 9758
subst 9718 9719 9066 9747 9759
refl 9701
law 9761
subst 9717 9700 9066 9760 9762
subst 9705 9706 9195 9715 9763
* 9191 1
+ 9754 9709
= 9765 9766
* 9350 1
* 9120 1
+ 9769 59
= 9768 9770
all 9771
spec 80 9065 1700
spec 9772 252 9773
spec 9767 1 9774
subst 9699 9701 9195 9764 9775
refl 9696
law 9777
subst 9698 9691 9195 9776 9778
+ 1 9693
= 9694 9780
refl 9692
law 9782
subst 9781 55 1 2350 9783
subst 9695 9696 9196 9779 9784
* 9192 1
+ 55 9765
= 9786 9787
spec 9400 9187 9401
spec 9788 1 9789
subst 9690 9692 9196 9785 9790
= 9057 64
subst 9792 7976 9188 9433 9060
subst 9687 9688 9196 9791 9793
refl 9684
law 9795
subst 9686 8804 9196 9794 9796
+ 1 9057
= 9063 9798
= 9054 1
= 9054 9184
= 9053 1
= 9053 70
refl 9047
law 9804
subst 9803 7976 9188 9433 9805
subst 9802 9222 9077 9267 9806
refl 9048
law 9808
subst 9801 9047 9077 9807 9809
subst 9800 9105 9070 9142 9810
+ 9048 8804
refl 9812
law 9813
subst 9799 9048 9070 9811 9814
subst 9064 9684 9449 9797 9815
subst 9064 9449 9073 9683 9816
subst 9064 9073 9041 9448 9817
subst 9056 8804 17 9062 9818
subst 9046 9048 395 9052 9819
mp 9042 9043 9820
intro 9821
mp 9039 1700 9822
intro 9823
gen 9824
mp 9033 1700 9825
intro 9826
dne 9827
mp 9030 1700 9828
intro 9829
gen 9830
mp 667 9025 9831
intro 9832
dne 9833
mp 1041 9019 9834
intro 9835
intro 9836
intro 9837
gen 9838
gen 9839
gen 9840
gen 9841
gen 9842
mp 1051 9012 9843
intro 9844
+ 4251 17
* 422 9846
+ 112 9847
= 9848 1
* 1 355
* 17 112
* 1 9851
* 112 112
* 17 9853
* 1 9854
+ 17 9851
+ 5 9856
+ 9855 9857
+ 9852 9858
+ 9850 9859
+ 64 9860
* 5 9846
+ 9862 112
* 9863 420
+ 9864 17
= 1 9865
= 9865 1
+ 9855 9856
+ 9852 9868
+ 9850 9869
+ 64 9870
+ 9871 5
* 5 6295
* 5 2351
* 127 127
* 112 9875
* 5 9876
+ 112 2351
+ 9877 9878
+ 9874 9879
+ 9873 9880
+ 1307 9881
+ 9882 17
= 9883 1
+ 9870 5
+ 64 9885
+ 9881 17
+ 1307 9887
+ 1307 1
= 9888 9889
= 9887 1
+ 9869 5
+ 9850 9892
+ 9880 17
+ 9873 9894
+ 9873 1
= 9895 9896
= 9894 1
+ 9868 5
+ 9852 9899
+ 9879 17
+ 9874 9901
+ 9874 1
= 9902 9903
= 9901 1
+ 9856 5
+ 9855 9906
+ 9878 17
+ 9877 9908
+ 9877 1
= 9909 9910
= 9908 1
+ 5 9851
+ 17 9913
+ 112 25
+ 17 113
= 9915 9916
spec 4685 5 4686
spec 9917 9851 9918
+ 9851 5
+ 17 9920
+ 2351 17
+ 112 9922
= 9923 113
+ 2351 1
+ 1 2351
= 9925 9926
spec 15 9851 1700
spec 9927 5 9928
refl 9921
law 9930
subst 9924 9920 9913 9929 9931
+ 9878 1
+ 112 9925
= 9933 9934
spec 4704 9851 4705
spec 9935 5 9936
subst 9912 9921 9914 9932 9937
subst 9912 9914 9857 9919 9938
refl 9907
law 9940
subst 9911 9906 9857 9939 9941
+ 9879 1
+ 9877 9933
= 9943 9944
* 252 252
* 127 9946
* 17 9947
+ 9948 5
+ 9949 1
+ 9948 8
= 9950 9951
all 9952
spec 23 9855 1700
spec 9953 9856 9954
spec 9945 5 9955
subst 9905 9907 9858 9942 9956
refl 9900
law 9958
subst 9904 9899 9858 9957 9959
+ 9880 1
+ 9874 9943
= 9961 9962
* 17 9065
+ 9964 5
+ 9965 1
+ 9964 8
= 9966 9967
all 9968
spec 23 9852 1700
spec 9969 9868 9970
spec 9963 5 9971
subst 9898 9900 9859 9960 9972
refl 9893
law 9974
subst 9897 9892 9859 9973 9975
+ 9881 1
+ 9873 9961
= 9977 9978
* 17 1219
+ 9980 5
+ 9981 1
+ 9980 8
= 9982 9983
all 9984
spec 23 9850 1700
spec 9985 9869 9986
spec 9979 5 9987
subst 9891 9893 9860 9976 9988
refl 9886
law 9990
subst 9890 9885 9860 9989 9991
+ 9882 1
+ 1307 9977
= 9993 9994
+ 9920 1
+ 9851 8
= 9996 9997
all 9998
spec 23 64 1700
spec 9999 9870 10000
spec 9995 5 10001
subst 9884 9886 9861 9992 10002
= 9865 42
= 9864 1
+ 9852 17
+ 64 10006
* 10007 4621
+ 9874 112
+ 1307 10009
* 10010 4677
= 10011 1
+ 64 9850
+ 10013 9869
+ 1307 9873
+ 10015 1
+ 1307 9896
= 10016 10017
spec 9999 9850 10000
spec 10018 9869 10019
* 64 4621
* 10006 4621
+ 10021 10022
* 1307 4677
* 10009 4677
+ 10024 10025
= 10026 1
+ 10013 10022
+ 10015 10025
= 10029 10016
= 10025 1
+ 9852 9855
+ 10032 9856
+ 9874 9877
+ 10034 1
+ 9874 9910
= 10035 10036
spec 9969 9855 9970
spec 10037 9856 10038
* 9852 4621
* 17 4621
+ 10040 10041
* 9874 4677
* 112 4677
+ 10043 10044
= 10045 1
+ 10032 10041
+ 10034 10044
= 10048 10035
= 10044 1
+ 9235 9851
* 112 51
+ 10052 2351
= 10053 9926
spec 53 17 1700
refl 10051
law 10056
subst 10054 9235 17 10055 10057
* 112 304
+ 10052 882
= 10059 10060
* 127 8
+ 3830 3755
= 10062 10063
all 10064
spec 74 17 1700
spec 10065 51 10066
spec 10061 112 10067
subst 10050 10051 9856 10058 10068
refl 10047
law 10070
subst 10049 10041 9856 10069 10071
+ 1 10044
= 10045 10073
= 10043 1
* 9852 51
* 9852 112
+ 10076 10077
* 9874 51
* 9874 127
+ 10079 10080
= 10081 1
+ 9852 10077
+ 9874 10080
= 10084 9903
= 10080 1
* 9851 112
* 1 10087
* 2351 127
* 5 10089
= 10090 59
* 2351 1
* 112 3755
= 10092 10093
all 4563
spec 86 17 1700
spec 10095 112 10096
spec 10094 112 10097
refl 10088
law 10099
subst 10091 10087 9854 10098 10100
* 9874 1
* 5 10092
= 10102 10103
spec 85 9851 4549
spec 10104 112 10105
subst 10086 10088 9855 10101 10106
refl 10083
law 10108
subst 10085 10077 9855 10107 10109
+ 1 10080
= 10081 10111
spec 53 9852 1700
refl 10078
law 10114
subst 10112 10076 9852 10113 10115
subst 10082 10083 10032 10110 10116
* 9874 304
+ 10079 10102
= 10118 10119
* 9964 8
* 9964 5
* 9964 1
+ 10122 10123
= 10121 10124
all 10125
spec 74 9852 1700
spec 10126 51 10127
spec 10120 112 10128
subst 10075 10078 10032 10117 10129
refl 10042
law 10131
subst 10074 10040 10032 10130 10132
subst 10046 10047 10033 10072 10133
* 10009 1
+ 10102 882
= 10135 10136
* 9965 1
+ 10123 59
= 10138 10139
all 10140
spec 80 9852 1700
spec 10141 17 10142
spec 10137 4621 10143
subst 10031 10042 10033 10134 10144
subst 10031 10033 9869 10039 10145
refl 10028
law 10147
subst 10030 10022 9869 10146 10148
+ 1 10025
= 10026 10150
= 10024 1
* 64 51
* 64 112
+ 10153 10154
* 1307 51
* 1307 127
+ 10156 10157
= 10158 1
+ 64 10154
+ 1307 10157
= 10161 9889
* 1307 1
* 5 70
= 10163 10164
spec 85 5 4549
spec 10165 112 10166
refl 10160
law 10168
subst 10162 10154 9850 10167 10169
+ 1 10157
= 10158 10171
spec 53 64 1700
refl 10155
law 10174
subst 10172 10153 64 10173 10175
subst 10159 10160 10013 10170 10176
* 1307 304
+ 10156 10163
= 10178 10179
* 9851 8
* 9851 5
* 9851 1
+ 10182 10183
= 10181 10184
all 10185
spec 74 64 1700
spec 10186 51 10187
spec 10180 112 10188
subst 10152 10155 10013 10177 10189
refl 10023
law 10191
subst 10151 10021 10013 10190 10192
subst 10027 10028 10014 10149 10193
* 10010 1
+ 10163 10135
= 10195 10196
* 9920 1
+ 10183 59
= 10198 10199
all 10200
spec 80 64 1700
spec 10201 10006 10202
spec 10197 4621 10203
subst 10012 10023 10014 10194 10204
subst 10012 10014 9871 10020 10205
* 10007 329
* 10010 420
= 10208 10195
= 420 1
spec 9626 51 9627
= 1 4689
= 4689 1
= 9411 193
add0 112
law 10215
refl 4656
law 10217
subst 10214 4363 112 10216 10218
addS 112 0
law 10220
subst 10213 4656 329 10219 10221
refl 4652
law 10223
subst 10212 4652 329 10222 10224
subst 10210 4652 4621 10211 10225
refl 10207
law 10227
subst 10209 329 4621 10226 10228
* 1 420
= 9864 10230
= 9863 1
+ 64 9852
+ 10233 17
+ 1307 9874
+ 10235 1
+ 1307 9903
= 10236 10237
spec 9999 9852 10000
spec 10238 17 10239
= 9863 4648
= 9862 1
* 1 9913
* 5 25
+ 1307 59
= 10244 10245
spec 73 5 9285
spec 10246 9851 10247
= 9862 59
= 9846 1
= 9846 42
spec 4554 17 4555
refl 1020
law 10253
subst 10251 934 9851 10252 10254
subst 10250 9920 9913 9929 10255
refl 1023
law 10257
subst 10249 1020 9913 10256 10258
subst 10242 10243 10233 10248 10259
refl 1024
law 10261
subst 10241 1023 10233 10260 10262
subst 10232 10234 10007 10240 10263
refl 1025
law 10265
subst 10231 1024 10007 10264 10266
subst 10005 10207 10008 10229 10267
subst 10005 10008 9871 10206 10268
refl 1026
law 10270
subst 10004 1025 9871 10269 10271
subst 9867 9872 9861 10003 10272
subst 9866 1026 9861 10273 10271
+ 9855 9913
+ 9852 10275
+ 9850 10276
+ 64 10277
+ 17 10278
+ 17 2351
+ 9877 10280
+ 9874 10281
+ 9873 10282
+ 1307 10283
+ 112 10284
= 10285 1
+ 17 10277
+ 64 10287
+ 112 10283
+ 1307 10289
= 10290 9889
= 10289 1
+ 17 10276
+ 9850 10293
+ 112 10282
+ 9873 10295
= 10296 9896
= 10295 1
+ 17 10275
+ 9852 10299
+ 112 10281
+ 9874 10301
= 10302 9903
= 10301 1
+ 9855 9914
+ 112 10280
+ 9877 10306
= 10307 9910
refl 10305
law 10309
subst 10308 9914 9857 9919 10310
+ 112 9910
+ 9877 113
= 10312 10313
spec 4685 9855 4686
spec 10314 9913 10315
subst 10304 10305 9858 10311 10316
refl 10300
law 10318
subst 10303 10299 9858 10317 10319
+ 112 9903
+ 9874 113
= 10321 10322
spec 4685 9852 4686
spec 10323 10275 10324
subst 10298 10300 9859 10320 10325
refl 10294
law 10327
subst 10297 10293 9859 10326 10328
+ 112 9896
+ 9873 113
= 10330 10331
spec 4685 9850 4686
spec 10332 10276 10333
subst 10292 10294 9860 10329 10334
refl 10288
law 10336
subst 10291 10287 9860 10335 10337
+ 112 9889
+ 1307 113
= 10339 10340
spec 4685 64 4686
spec 10341 10277 10342
subst 10286 10288 9861 10338 10343
= 9848 113
= 9847 1
+ 1 798
+ 51 10347
* 10348 9913
+ 5 452
+ 51 10350
* 10351 10280
= 10352 1
+ 9850 10032
+ 64 10354
+ 9913 10355
+ 9873 10034
+ 1307 10357
+ 10280 10358
= 10359 1
+ 9855 9851
+ 9852 10361
+ 9850 10362
+ 64 10363
+ 5 10364
+ 9877 2351
+ 9874 10366
+ 9873 10367
+ 1307 10368
+ 17 10369
= 10370 1
+ 5 10363
+ 64 10372
+ 17 10368
+ 1307 10374
= 10375 9889
= 10374 1
+ 5 10362
+ 9850 10378
+ 17 10367
+ 9873 10380
= 10381 9896
= 10380 1
+ 5 10361
+ 9852 10384
+ 17 10366
+ 9874 10386
= 10387 9903
+ 17 9910
+ 9877 25
= 10389 10390
spec 9480 9855 9481
spec 10391 9851 10392
refl 10385
law 10394
subst 10388 10384 10275 10393 10395
+ 17 9903
+ 9874 25
= 10397 10398
spec 9480 9852 9481
spec 10399 10361 10400
subst 10383 10385 10276 10396 10401
refl 10379
law 10403
subst 10382 10378 10276 10402 10404
+ 17 9896
+ 9873 25
= 10406 10407
spec 9480 9850 9481
spec 10408 10362 10409
subst 10377 10379 10277 10405 10410
refl 10373
law 10412
subst 10376 10372 10277 10411 10413
+ 17 9889
+ 1307 25
= 10415 10416
spec 9480 64 9481
spec 10417 10363 10418
subst 10371 10373 10278 10414 10419
+ 9851 10355
+ 5 10421
+ 2351 10358
+ 17 10423
= 10424 25
= 10423 1
+ 9851 10354
+ 64 10427
+ 2351 10357
+ 1307 10429
= 10430 9889
= 10429 1
+ 9851 10032
+ 9850 10433
+ 2351 10034
+ 9873 10435
= 10436 9896
= 10435 1
+ 9851 9855
+ 9852 10439
+ 2351 9877
+ 9874 10441
= 10442 9903
spec 9927 9855 9928
refl 10440
law 10445
subst 10443 10439 10361 10444 10446
+ 2351 9903
+ 9874 9925
= 10448 10449
+ 9065 8
+ 9065 1
+ 5 10452
= 10451 10453
all 10454
spec 34 9851 1700
spec 10455 9852 10456
spec 10450 9855 10457
subst 10438 10440 10362 10447 10458
refl 10434
law 10460
subst 10437 10433 10362 10459 10461
+ 2351 9896
+ 9873 9925
= 10463 10464
spec 10455 9850 10456
spec 10465 10032 10466
subst 10432 10434 10363 10462 10467
refl 10428
law 10469
subst 10431 10427 10363 10468 10470
+ 2351 9889
+ 1307 9925
= 10472 10473
spec 10455 64 10456
spec 10474 10354 10475
subst 10426 10428 10364 10471 10476
refl 10422
law 10478
subst 10425 10421 10364 10477 10479
+ 10280 1
+ 17 9925
= 10481 10482
spec 9138 9851 9139
spec 10483 10355 10484
subst 10360 10422 10365 10480 10485
subst 10360 10365 10278 10420 10486
* 51 9913
* 10347 9913
+ 10488 10489
* 51 10280
* 10350 10280
+ 10491 10492
= 10493 1
+ 9913 10489
+ 10280 10492
= 10496 10481
= 10492 1
+ 9850 9855
+ 10233 10499
+ 9873 9877
+ 10235 10501
= 10502 1
+ 9852 10499
+ 64 10504
+ 9874 10501
+ 1307 10506
= 10507 9889
+ 9874 9896
+ 9873 9903
= 10509 10510
+ 9964 1
+ 5 10512
= 9967 10513
all 10514
spec 34 9852 1700
spec 10515 9850 10516
spec 10511 9855 10517
refl 10505
law 10519
subst 10508 10504 10354 10518 10520
spec 10238 10499 10239
subst 10503 10505 10355 10521 10522
* 798 9913
+ 10243 10524
* 5 10280
* 452 10280
+ 10526 10527
= 10528 1
+ 10233 10524
+ 10235 10527
= 10531 10236
= 10527 1
* 798 5
* 798 9851
+ 10534 10535
* 452 17
* 452 2351
+ 10537 10538
= 10539 1
+ 9850 10535
+ 9873 10538
= 10542 9896
= 10538 1
* 112 9851
* 1 10545
* 127 2351
* 5 10547
= 10548 59
= 10547 1
* 934 112
* 4251 127
= 10552 4553
refl 10551
law 10554
subst 10553 934 9851 10252 10555
= 1 10552
* 4251 1
* 127 882
= 10558 10559
spec 4568 17 4569
spec 10560 112 10561
subst 10557 10551 10545 10562 10555
subst 10550 10551 10087 10556 10563
subst 10550 10087 9854 10098 10564
refl 10546
law 10566
subst 10549 10545 9854 10565 10567
spec 4548 9851 4550
subst 10544 10546 9855 10568 10569
refl 10541
law 10571
subst 10543 10535 9855 10570 10572
+ 1 10538
= 10539 10574
= 10537 1
* 1 148
* 5 146
= 10578 59
spec 4554 5 4555
refl 10577
law 10581
subst 10579 148 355 10580 10582
spec 4548 5 4550
subst 10576 10577 9850 10583 10584
refl 10536
law 10586
subst 10575 10534 9850 10585 10587
subst 10540 10541 10499 10573 10588
* 452 25
+ 10537 4546
= 10590 10591
* 5871 8
* 5871 5
* 5871 1
+ 10594 10595
= 10593 10596
all 10597
spec 74 798 1700
spec 10598 5 10599
spec 10592 9851 10600
subst 10533 10536 10499 10589 10601
refl 10530
law 10603
subst 10532 10524 10499 10602 10604
+ 1 10527
= 10528 10606
refl 10525
law 10608
subst 10607 10243 10233 10248 10609
subst 10529 10530 10500 10605 10610
* 10350 1
+ 59 4546
= 10612 10613
spec 79 798 9311
spec 10614 9913 10615
subst 10498 10525 10500 10611 10616
subst 10498 10500 10355 10523 10617
refl 10495
law 10619
subst 10497 10489 10355 10618 10620
+ 1 10492
= 10493 10622
= 10491 1
* 51 9851
+ 218 10625
* 51 2351
+ 6460 10627
= 10628 1
+ 5 10625
+ 17 10627
= 10631 25
spec 56 9851 1700
refl 10630
law 10634
subst 10632 10625 9851 10633 10635
+ 1 10627
= 10628 10637
spec 56 5 1700
refl 10626
law 10640
subst 10638 218 5 10639 10641
subst 10629 10630 9913 10636 10642
* 51 25
+ 6460 55
= 10644 10645
* 51 8
+ 218 55
= 10647 10648
all 10649
spec 74 51 1700
spec 10650 5 10651
spec 10646 9851 10652
subst 10624 10626 9913 10643 10653
refl 10490
law 10655
subst 10623 10488 9913 10654 10656
subst 10494 10495 10356 10621 10657
* 10351 1
+ 55 10612
= 10659 10660
spec 9400 10347 9401
spec 10661 9913 10662
subst 10353 10490 10356 10658 10663
subst 10353 10356 10278 10487 10664
* 10348 1020
* 10351 9846
= 10667 10659
refl 10666
law 10669
subst 10668 1020 9913 10256 10670
* 1 9846
= 9847 10672
= 422 1
+ 10347 51
+ 10350 51
= 10676 1
+ 51 798
+ 1 10678
+ 5 304
+ 51 8
= 10680 10681
spec 34 1 1700
spec 33 51 10683
spec 10682 798 10684
+ 798 51
+ 1 10686
+ 452 51
+ 5 10688
= 10689 8
+ 1 452
= 5866 10691
spec 15 798 1700
spec 10692 51 10693
refl 10687
law 10695
subst 10690 10686 10678 10694 10696
+ 10350 1
+ 5 5866
= 10698 10699
spec 22 798 9180
spec 10700 51 10701
subst 10677 10687 10679 10697 10702
subst 10677 10679 10348 10685 10703
s 10347
= 1 10676
+ 10347 0
s 10707
+ 10350 0
s 10709
= 10710 193
add0 10347
law 10712
refl 10708
law 10714
subst 10711 10707 10347 10713 10715
addS 10347 0
law 10717
subst 10677 10708 10705 10716 10718
refl 10675
law 10720
subst 10706 10675 10705 10719 10721
= 422 193
= 421 1
* 4621 1
* 4677 5
= 10726 1
+ 55 882
+ 218 3830
= 10729 1
+ 1 882
+ 5 3830
= 10732 8
refl 10731
law 10734
subst 10733 882 798 4556 10735
+ 1 3830
= 10729 10737
refl 10728
law 10739
subst 10738 55 1 2350 10740
subst 10730 10731 10347 10736 10741
* 4677 1
+ 55 3755
= 10743 10744
spec 9400 112 9401
spec 10745 1 10746
subst 10727 10728 10347 10742 10747
= 421 64
refl 616
law 10750
subst 10749 329 4621 10226 10751
subst 10724 10725 10347 10748 10752
refl 1019
law 10754
subst 10723 616 10347 10753 10755
subst 10674 10705 10675 10722 10756
subst 10674 10675 10348 10704 10757
refl 1021
law 10759
subst 10673 1019 10348 10758 10760
subst 10346 10666 10349 10671 10761
subst 10346 10349 10278 10665 10762
refl 1022
law 10764
subst 10345 1021 10278 10763 10765
subst 9849 10279 9861 10344 10766
subst 9849 9861 1026 10274 10767
gen 10768
gen 10769
gen 10770
gen 10771
mp 1031 9845 10772
intro 10773
imp 1000 8581
all 10775
imp 10776 89
all 10777
imp 10778 89
imp 204 10779
all 10780
spec 10780 1 1700
spec 92 1 1700
mp 92 10782 10783
intro 10784
imp 628 8581
all 10786
imp 10787 89
all 10788
imp 10789 89
imp 292 10790
imp 10780 10791
all 10792
= 7 0
imp 10794 89
all 10795
imp 10796 89
imp 10797 1009
all 10798
imp 10799 89
all 10800
imp 10801 89
imp 97 10802
ind 10780
* 6 112
s 10805
* 10806 1
* 238 0
s 10808
= 10807 10809
imp 10810 89
all 10811
imp 10812 89
imp 10797 10813
all 10814
spec 10800 0 1700
spec 181 1 1700
imp 97 186
imp 236 10818
imp 108 1734
imp 1582 10820
all 10821
spec 125 193 1700
spec 10822 0 10823
spec 10819 1 10824
mp 10797 10825 1700
mp 97 10826 5407
mp 180 10817 10827
intro 10828
dne 10829
intro 10830
gen 10831
mp 10815 10816 10832
intro 10833
intro 10834
mp 10803 10804 10835
spec 8517 5 8518
mp 102 10837 8520
mp 292 10838 1700
mp 204 1700 10839
= 7 420
imp 10841 89
all 10842
imp 10843 89
* 8007 17
s 10845
= 8591 10846
imp 10847 89
all 10848
imp 10849 89
imp 10844 10850
all 10851
imp 10852 89
all 10853
imp 10854 89
* 961 5
= 10856 8805
imp 10857 89
all 10858
imp 10859 89
imp 10860 89
all 10861
= 113 112
imp 10863 89
all 10864
imp 10865 89
* 1071 5
= 10867 8817
imp 10868 89
all 10869
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
imp 1941 10874
imp 8747 10875
imp 8005 10876
imp 1487 10877
imp 2184 8051
imp 308 10879
all 10880
* 1148 5
s 8843
= 10882 10883
imp 10884 89
all 10885
imp 10886 89
imp 10887 89
all 10888
imp 10889 89
imp 292 10890
imp 8128 10891
imp 10881 10892
imp 2465 10893
all 10894
= 59 400
imp 10896 89
all 10897
imp 10898 89
imp 562 10899
imp 308 10900
all 10901
* 1180 5
* 7270 1
s 10904
= 10903 10905
imp 10906 89
all 10907
imp 10908 89
imp 10909 89
all 10910
imp 10911 89
imp 292 10912
imp 956 10913
imp 10902 10914
imp 2543 10915
all 10916
all 10917
spec 977 112 1700
spec 10918 17 10919
spec 10895 17 10920
spec 10878 5 10921
mp 945 10922 1700
mp 952 10923 1700
spec 92 17 1700
mp 10866 10924 10925
mp 1201 10926 1700
= 7 531
imp 10928 89
all 10929
imp 10930 89
* 8948 17
s 10932
= 8980 10933
imp 10934 89
all 10935
imp 10936 89
imp 10931 10937
all 10938
imp 10939 89
all 10940
imp 10941 89
= 7 748
imp 10943 89
all 10944
imp 10945 89
* 8267 1
* 8298 17
s 10948
= 10947 10949
imp 10950 89
all 10951
imp 10952 89
imp 10946 10953
all 10954
imp 10955 89
all 10956
imp 10957 89
* 127 10933
+ 10959 17
* 8948 10960
s 10961
= 8980 10962
imp 10963 89
all 10964
imp 10965 89
imp 10931 10966
all 10967
* 17 8805
+ 10969 1
spec 10956 10970 1700
* 1180 1
= 10972 5
imp 10973 89
all 10974
imp 10975 89
s 9057
* 8645 10977
* 112 10977
+ 10979 5
* 8007 10980
s 10981
= 1 10962
* 8948 1
s 10984
* 127 10985
+ 10986 1
* 8948 10987
s 10988
* 8950 10985
= 10989 10990
* 8298 1
s 10992
* 5 10993
+ 10994 1
* 8298 10995
s 10996
* 8298 5
s 10998
* 10999 10993
= 10997 11000
all 11001
spec 988 8007 1700
spec 11002 112 11003
spec 10991 5 11004
refl 10982
law 11006
subst 10983 10982 10978 11005 11007
= 1 127
imp 11009 89
* 8950 10933
= 8980 11011
imp 11012 89
all 11013
imp 11014 89
* 8298 252
s 11016
= 10972 11017
imp 11018 89
all 11019
imp 11020 89
* 11017 5
= 10972 11022
imp 11023 89
all 11024
imp 11025 89
imp 11021 11026
= 8900 17
imp 11028 89
all 11029
imp 11030 89
= 8900 69
imp 11032 89
all 11033
imp 11034 89
imp 11031 11035
all 11036
* 193 395
s 11038
spec 893 11039 1700
spec 11037 8645 11040
spec 11027 10977 11041
= 10947 11017
imp 11043 89
all 11044
imp 11045 89
imp 8977 11046
spec 11047 1 1700
spec 210 1 1700
spec 209 127 11049
spec 896 1 1700
spec 895 127 11051
mp 10931 11052 1700
mp 1556 11050 11053
mp 11010 11054 1700
mp 2936 11048 11055
mp 8984 11042 11056
mp 11015 1700 11057
intro 11058
* 8298 112
s 11060
* 11017 11061
= 10947 11062
imp 11063 89
all 11064
imp 11065 89
subst 1748 1 127 1700 1984
* 748 400
s 11068
* 11069 1
= 11070 5
imp 11071 89
all 11072
imp 11073 89
* 10977 8645
= 1 11011
* 8950 1
* 1 8950
= 11077 11078
spec 66 8645 1700
spec 11079 10977 11080
refl 10978
law 11082
subst 11076 10978 11075 11081 11083
* 7240 1
= 11085 10933
imp 11086 89
all 11087
imp 11088 89
= 11070 11061
imp 11090 89
all 11091
imp 11092 89
* 11061 5
= 11070 11094
imp 11095 89
all 11096
imp 11097 89
imp 11093 11098
* 2476 511
s 11100
* 11101 1
= 11102 17
imp 11103 89
all 11104
imp 11105 89
= 11102 69
imp 11107 89
all 11108
imp 11109 89
imp 11106 11110
all 11111
spec 893 7211 1700
spec 11112 10977 11113
spec 11099 8645 11114
* 7211 17
= 11116 10977
spec 11087 17 1700
mp 11117 11118 1700
intro 11119
mp 11089 11115 11120
subst 11074 11075 10978 11084 11121
subst 11066 127 1 11067 11122
mp 11015 1700 11123
intro 11124
mp 11010 11059 11125
intro 11126
dne 11127
subst 10976 10978 10982 11008 11128
intro 11129
gen 11130
mp 10968 10971 11131
intro 11132
mp 10958 1700 11133
intro 11134
gen 11135
mp 10859 1700 11136
intro 11137
dne 11138
mp 10942 1700 11139
intro 11140
gen 11141
mp 10862 10927 11142
intro 11143
dne 11144
mp 10855 1700 11145
intro 11146
gen 11147
mp 10778 10840 11148
intro 11149
dne 11150
intro 11151
intro 11152
gen 11153
mp 10793 10836 11154
mp 10781 10785 11155
intro 11156
intro 11157
gen 11158
gen 11159
mp 1018 10774 11160
intro 11161
s 148
* 17 11163
+ 11164 5
* 112 11165
s 11166
= 11167 1
* 17 17
* 5 11169
* 1 11170
+ 5297 1307
+ 11171 11172
+ 51 11173
s 934
* 11175 11163
= 1 11176
= 11176 1
+ 51 1307
+ 51 5297
* 11179 11180
+ 51 9851
+ 51 355
* 11182 11183
= 11184 1
+ 11171 1307
+ 11180 11186
* 5 9854
+ 11188 9851
+ 11183 11189
= 11190 1
+ 5297 11186
+ 51 11192
+ 355 11189
+ 51 11194
= 11195 304
+ 11188 1
+ 355 11197
+ 355 1
+ 11188 11199
= 11198 11200
+ 6295 8
+ 6295 1
+ 5 11203
= 11202 11204
all 11205
spec 34 5297 1700
spec 11206 11171 11207
spec 11201 1307 11208
refl 11193
law 11210
subst 11196 11192 11173 11209 11211
+ 11183 1
+ 51 11199
= 11213 11214
+ 9396 1
= 11216 10681
all 11217
spec 23 51 1700
spec 11218 5297 11219
spec 11215 11186 11220
subst 11191 11193 11174 11212 11221
* 51 11180
* 1307 11180
+ 11223 11224
* 51 11183
* 9851 11183
+ 11226 11227
= 11228 1
+ 11180 11224
+ 11183 11227
= 11231 11213
= 11227 1
+ 1307 11171
+ 9851 1
+ 1 9851
= 11235 11236
spec 15 1307 1700
spec 11237 11171 11238
* 1307 5297
+ 10156 11240
* 9851 51
* 9851 355
+ 11242 11243
= 11244 1
+ 1307 11240
+ 9851 11243
= 11247 11235
= 11243 1
* 1 11169
* 5 11250
* 5 9853
* 17 11252
= 11253 1
* 64 11169
spec 10165 11169 10166
* 59 11169
* 69 9853
* 1 9853
= 11258 11259
= 70 5297
spec 66 5 1700
spec 11261 1 11262
refl 11257
law 11264
subst 11260 59 64 11263 11265
= 1 11258
* 148 1
* 112 59
= 11268 11269
all 11270
spec 86 5 1700
spec 11271 1 11272
spec 84 11169 11273
subst 11267 11257 11251 11274 11265
subst 11254 11257 11255 11266 11275
subst 11254 11255 11171 11256 11276
* 17 5297
* 5 11278
* 112 355
* 17 11280
= 11281 70
= 11280 1
* 5297 17
* 355 1
* 5 882
= 11285 11286
spec 85 17 4549
spec 11287 17 11288
* 70 17
* 148 112
= 11291 798
= 882 798
spec 66 17 1700
spec 11293 1 11294
refl 11290
law 11296
subst 11292 70 5297 11295 11297
= 1 11291
spec 10095 1 10096
spec 11270 17 11300
subst 11299 11290 11278 11301 11297
subst 11283 11290 11284 11298 11302
subst 11283 11284 11250 11289 11303
refl 11279
law 11305
subst 11282 11278 11250 11304 11306
* 17 882
= 10183 11308
spec 11271 17 11272
spec 11309 5297 11310
subst 11249 11279 11251 11307 11311
subst 11249 11251 11171 11277 11312
refl 11246
law 11314
subst 11248 11240 11171 11313 11315
+ 1 11243
= 11244 11317
spec 53 1307 1700
refl 11241
law 11320
subst 11318 10156 1307 11319 11321
subst 11245 11246 11234 11316 11322
* 9851 304
+ 11242 10183
= 11324 11325
* 2351 8
* 2351 5
+ 11328 10092
= 11327 11329
all 11330
spec 74 1307 1700
spec 11331 51 11332
spec 11326 5297 11333
subst 11233 11241 11234 11323 11334
subst 11233 11234 11186 11239 11335
refl 11230
law 11337
subst 11232 11224 11186 11336 11338
+ 1 11227
= 11228 11340
= 11226 1
* 51 51
* 51 5297
+ 11343 11344
* 51 355
+ 11343 11346
= 11347 1
+ 51 11344
+ 51 11346
= 11350 304
spec 56 5297 1700
refl 11349
law 11353
subst 11351 11344 5297 11352 11354
+ 1 11346
= 11347 11356
spec 56 51 1700
refl 11345
law 11359
subst 11357 11343 51 11358 11360
subst 11348 11349 11180 11355 11361
* 51 304
+ 11343 55
= 11363 11364
spec 10650 51 10651
spec 11365 5297 11366
subst 11342 11345 11180 11362 11367
refl 11225
law 11369
subst 11341 11223 11180 11368 11370
subst 11229 11230 11187 11339 11371
* 11182 1
+ 55 10183
= 11373 11374
spec 9400 1307 9401
spec 11375 11180 11376
subst 11185 11225 11187 11372 11377
subst 11185 11187 11174 11222 11378
* 11179 979
* 11182 11163
= 11381 11373
= 11163 1
+ 5297 51
+ 1 355
= 11199 11385
spec 15 5297 1700
spec 11386 51 11387
s 5297
+ 355 51
= 1 11390
= 11390 1
+ 5297 0
s 11393
+ 355 0
s 11395
= 11396 193
add0 5297
law 11398
refl 11394
law 11400
subst 11397 11393 5297 11399 11401
addS 5297 0
law 11403
subst 11392 11394 11389 11402 11404
refl 11384
law 11406
subst 11391 11384 11389 11405 11407
= 11163 193
refl 979
law 11410
subst 11409 70 5297 11295 11411
subst 11383 11389 11384 11408 11412
subst 11383 11384 11180 11388 11413
refl 11380
law 11415
subst 11382 979 11180 11414 11416
* 1 11163
= 11176 11418
= 11175 1
+ 1307 51
spec 11237 51 11238
s 1307
+ 9851 51
= 1 11424
= 11424 1
+ 1307 0
s 11427
+ 9851 0
s 11429
= 11430 193
add0 1307
law 11432
refl 11428
law 11434
subst 11431 11427 1307 11433 11435
addS 1307 0
law 11437
subst 11426 11428 11423 11436 11438
refl 11421
law 11440
subst 11425 11421 11423 11439 11441
= 11175 193
spec 11293 5 11294
refl 984
law 11445
subst 11443 69 1307 11444 11446
subst 11420 11423 11421 11442 11447
subst 11420 11421 11179 11422 11448
refl 985
law 11450
subst 11419 984 11179 11449 11451
subst 11178 11380 11181 11417 11452
subst 11178 11181 11174 11379 11453
subst 11177 985 11174 11454 11451
+ 11173 51
+ 355 9851
+ 11188 11457
+ 11458 51
= 11459 1
+ 51 11172
+ 11171 11461
+ 11188 304
+ 51 11197
= 11463 11464
* 17 9876
+ 11466 8
+ 11466 1
+ 5 11468
= 11467 11469
all 11470
spec 34 11171 1700
spec 11471 51 11472
spec 11465 11172 11473
+ 11172 51
+ 11171 11475
+ 11457 51
+ 11188 11477
= 11478 11197
= 11477 1
+ 5297 11179
+ 355 304
= 11482 11214
spec 11206 51 11207
spec 11483 1307 11484
+ 5297 11421
+ 355 11424
= 11487 11199
refl 11486
law 11489
subst 11488 11421 11179 11422 11490
+ 11457 1
+ 355 11235
= 11492 11493
+ 6295 5
+ 11495 1
= 11496 11202
all 11497
spec 23 5297 1700
spec 11498 1307 11499
spec 11494 51 11500
subst 11480 11486 11481 11491 11501
subst 11480 11481 11461 11485 11502
refl 11476
law 11504
subst 11479 11475 11461 11503 11505
+ 11458 1
+ 11188 11492
= 11507 11508
+ 11466 5
+ 11510 1
= 11511 11467
all 11512
spec 23 11171 1700
spec 11513 11172 11514
spec 11509 51 11515
subst 11460 11476 11462 11506 11516
subst 11460 11462 11174 11474 11517
s 11173
= 1 11459
+ 11173 0
s 11521
+ 11458 0
s 11523
= 11524 193
add0 11173
law 11526
refl 11522
law 11528
subst 11525 11521 11173 11527 11529
addS 11173 0
law 11531
subst 11460 11522 11519 11530 11532
refl 11456
law 11534
subst 11520 11456 11519 11533 11535
= 11167 193
= 11166 1
* 1 1307
+ 11539 5
+ 1 11540
* 17 11541
* 5 9851
+ 11543 17
+ 5 11544
* 112 11545
= 11546 1
* 17 11540
+ 70 11548
* 112 11544
+ 148 11550
= 11551 1
+ 5297 11548
+ 355 11550
= 11554 11199
= 11550 1
* 17 11539
+ 11557 69
* 112 11543
+ 11559 934
= 11560 1
+ 11171 69
+ 11188 934
= 11563 11197
refl 11562
law 11565
subst 11564 69 1307 11444 11566
+ 1 934
= 11560 11568
= 11559 1
* 17 1307
* 1 11571
* 5 10545
= 11573 59
= 10545 1
* 1307 17
spec 11309 17 11310
* 69 17
= 10551 798
refl 11578
law 11580
subst 11579 69 1307 11444 11581
= 1 10551
* 934 1
* 112 70
= 11584 11585
spec 10095 5 10096
spec 11586 17 11587
subst 11583 11578 11571 11588 11581
subst 11575 11578 11576 11582 11589
subst 11575 11576 11170 11577 11590
refl 11572
law 11592
subst 11574 11571 11170 11591 11593
* 5297 1307
spec 11287 1307 11288
* 70 1307
* 148 9851
= 11598 9852
refl 11597
law 11600
subst 11599 70 5297 11295 11601
= 1 11598
spec 11270 1307 11300
subst 11603 11597 11557 11604 11601
subst 11570 11597 11595 11602 11605
subst 11570 11595 11572 11596 11606
subst 11570 11572 11171 11594 11607
refl 11558
law 11609
subst 11569 11557 11171 11608 11610
subst 11561 11562 11186 11567 11611
+ 11543 1
* 112 11613
+ 11559 882
= 11614 11615
spec 10065 11539 10066
spec 11616 5 11617
subst 11556 11558 11186 11612 11618
refl 11553
law 11620
subst 11555 11548 11186 11619 11621
+ 1 11550
= 11551 11623
refl 11549
law 11625
subst 11624 70 5297 11295 11626
subst 11552 11553 11192 11622 11627
spec 10065 1 10066
spec 9248 11540 11629
subst 11547 11549 11192 11628 11630
subst 11547 11192 11173 11209 11631
= 11166 882
= 11165 1
+ 11540 1
+ 11544 5
= 11636 1
+ 11539 13
+ 11543 8
+ 5 11613
= 11639 11640
* 17 2351
+ 11642 8
+ 11642 1
+ 5 11644
= 11643 11645
all 11646
spec 34 11539 1700
spec 11647 1 11648
spec 11641 5 11649
+ 11539 8
+ 11543 18
= 11652 11613
refl 11651
law 11654
subst 11653 8 13 9438 11655
+ 11544 1
+ 11543 25
= 11657 11658
+ 11642 5
+ 11660 1
= 11661 11643
all 11662
spec 23 11539 1700
spec 11663 5 11664
spec 11659 1 11665
subst 11637 11651 11638 11656 11666
subst 11637 11638 11541 11650 11667
= 11165 13
= 11164 1
* 5 11180
* 17 11183
= 11672 1
+ 5 11539
spec 8554 11539 8555
* 5 5297
+ 9232 11676
* 17 355
+ 9235 11678
= 11679 1
+ 5 11676
+ 17 11678
= 11682 25
= 11678 1
* 64 17
spec 10165 17 10166
* 59 17
* 69 112
= 11688 798
refl 11687
law 11690
subst 11689 59 64 11263 11691
= 1 11688
spec 84 17 11273
subst 11693 11687 11676 11694 11691
subst 11684 11687 11685 11692 11695
subst 11684 11685 11539 11686 11696
refl 11681
law 11698
subst 11683 11676 11539 11697 11699
+ 1 11678
= 11679 11701
refl 11677
law 11703
subst 11702 9232 5 4330 11704
subst 11680 11681 11674 11700 11705
spec 9264 5297 9265
subst 11673 11677 11674 11706 11707
subst 11673 11674 11540 11675 11708
= 11164 70
refl 980
law 11711
subst 11710 979 11180 11414 11712
subst 11670 11671 11540 11709 11713
refl 981
law 11715
subst 11669 980 11540 11714 11716
subst 11634 11635 11541 11668 11717
refl 982
law 11719
subst 11633 981 11541 11718 11720
subst 11538 11542 11173 11632 11721
refl 983
law 11723
subst 11537 982 11173 11722 11724
subst 11168 11519 11456 11536 11725
subst 11168 11456 11174 11518 11726
subst 11168 11174 985 11455 11727
gen 11728
gen 11729
gen 11730
mp 989 11162 11731
intro 11732
* 6561 5
* 7211 1
s 11735
= 11734 11736
imp 11737 89
all 11738
imp 11739 89
imp 11740 89
all 11741
imp 11742 89
= 58 252
imp 11744 89
all 11745
spec 8004 193 1700
spec 483 1 1700
mp 483 11747 11748
= 113 127
imp 11750 89
all 11751
imp 11752 89
imp 1117 186
imp 7860 11754
spec 10822 17 10823
spec 11755 112 11756
+ 193 5
= 11758 17
spec 998 5 1700
+ 6 17
= 11761 1
+ 51 13
+ 168 5
= 1 11764
= 11764 1
+ 4619 5
= 11767 1
+ 51 18
= 11769 304
refl 10681
law 11771
subst 11770 8 13 9438 11772
+ 4619 1
+ 51 25
= 11774 11775
spec 11218 5 11219
spec 11776 1 11777
subst 11768 10681 11763 11773 11778
= 11764 13
= 168 1
+ 5 51
spec 8554 51 8555
= 1 4647
= 4647 1
+ 5 0
s 11786
= 4655 193
add0 5
law 11789
refl 11787
law 11791
subst 11788 11786 5 11790 11792
addS 5 0
law 11794
subst 11785 11787 6 11793 11795
refl 11782
law 11797
subst 11784 11782 6 11796 11798
subst 11781 11782 9396 11783 11799
refl 7
law 11801
subst 11780 6 9396 11800 11802
subst 11766 11216 11763 11779 11803
subst 11765 7 11763 11804 11802
+ 304 5
spec 11218 1 11219
spec 11217 5 11807
= 11761 42
= 6 1
+ 1 51
spec 15 1 1700
spec 14 51 11812
= 1 11782
= 11782 1
+ 1 0
s 11816
= 11787 193
add0 1
law 11819
refl 11817
law 11821
subst 11818 11816 1 11820 11822
addS 1 0
law 11824
subst 11815 11817 193 11823 11825
refl 11811
law 11827
subst 11814 11811 193 11826 11828
subst 11810 11811 304 11813 11829
refl 11758
law 11831
subst 11809 193 304 11830 11832
subst 11762 11806 11763 11808 11833
subst 11762 11763 7 11805 11834
subst 11762 7 17 1700 11835
mp 11759 11760 11836
intro 11837
mp 1000 11757 11838
mp 11753 11839 1700
mp 1941 11749 11840
* 8149 5
s 11085
= 11842 11843
imp 11844 89
all 11845
imp 11846 89
imp 11847 89
all 11848
imp 11849 89
* 6561 1
* 6560 6560
* 6560 11852
s 11853
= 11851 11854
imp 11855 89
all 11856
= 304 6560
imp 11858 89
all 11859
imp 11860 89
spec 932 957 1700
= 304 421
imp 11863 89
all 11864
imp 11865 89
imp 308 11866
imp 8751 11867
spec 816 168 1700
spec 11868 252 11869
mp 5731 11870 8782
mp 2465 11871 1700
mp 11861 11862 11872
* 531 400
s 11874
* 11875 5
s 11070
= 11876 11877
imp 11878 89
all 11879
imp 11880 89
imp 11881 89
all 11882
imp 11883 89
* 420 17
* 420 8148
* 11885 11886
+ 11887 5
* 8149 11888
= 11889 11843
imp 11890 89
all 11891
imp 11892 89
* 329 6560
* 3897 11894
+ 11895 1
spec 11882 11896 1700
* 6561 11896
* 7211 11895
s 11899
= 11898 11900
spec 11891 11895 1700
= 11889 1
* 6561 11895
+ 11904 11851
* 8149 11887
+ 11906 11842
= 11907 1
+ 11904 11854
* 8148 8148
* 8148 11910
s 11911
+ 11906 11912
= 11913 1
* 1070 11895
s 11915
+ 11904 11916
* 7124 11887
s 11918
+ 11906 11919
= 11920 1
+ 6561 1070
* 11922 11895
s 11923
+ 8149 7124
* 11925 11887
s 11926
* 1 11887
s 11928
= 11927 11929
= 1 7240
= 7240 1
+ 329 168
* 11933 395
s 11934
+ 420 329
* 11936 309
s 11937
= 11938 1
+ 6560 1070
s 11940
= 1 11925
+ 8149 1
+ 8148 1
s 11944
= 11943 11945
spec 11 6560 1700
spec 11946 1070 11947
refl 11922
law 11949
subst 11942 11922 11941 11948 11950
= 11938 193
* 11936 1
+ 600 616
= 11953 11954
+ 531 5
* 11956 1
* 531 1
+ 11958 59
= 11957 11959
all 11960
spec 80 329 1700
spec 11961 168 11962
spec 11955 395 11963
refl 11935
law 11965
subst 11952 11934 11940 11964 11966
subst 11939 11941 11922 11951 11967
s 4439
= 7240 11969
+ 329 17
s 11971
= 1 11936
addS 329 17
law 11974
refl 11933
law 11976
subst 11973 11933 11972 11975 11977
= 531 193
+ 420 112
= 1 11980
refl 11971
law 11982
subst 11981 11971 127 1700 11983
refl 420
law 11985
subst 11979 127 11971 11984 11986
subst 9407 11972 11933 11978 11987
refl 7211
law 11989
subst 11970 420 11933 11988 11990
subst 11932 11935 11922 11968 11991
subst 11931 7211 11922 11992 11990
refl 11924
law 11994
subst 11930 11922 7211 11993 11995
+ 11904 11915
s 11997
+ 11906 11918
s 11999
= 12000 193
= 1 11926
* 11925 1
* 8149 1
* 7124 1
+ 12004 12005
= 12003 12006
+ 11875 5
* 12008 1
* 11875 1
+ 12010 59
= 12009 12011
all 12012
spec 80 6561 1700
spec 12013 1070 12014
spec 12007 11895 12015
refl 11923
law 12017
subst 12002 11923 11997 12016 12018
refl 11998
law 12020
subst 12001 11997 11923 12019 12021
addS 11904 11915
law 12023
subst 11921 11998 11924 12022 12024
subst 11921 11924 11900 11996 12025
+ 11906 193
= 11913 12027
= 1 11918
= 11918 1
* 168 3897
* 395 11894
* 12031 12032
* 309 11886
* 1 12034
= 12035 11911
* 329 11885
= 1 12037
= 12037 1
* 168 5
* 329 12040
* 329 17
* 420 12042
= 12043 600
refl 12041
law 12045
subst 12044 12040 395 1700 12046
+ 11543 355
+ 1307 12048
+ 5 12049
= 1 12043
= 12043 1
+ 5 1307
* 4621 12053
* 4677 9856
= 12055 1
+ 12053 12048
+ 9856 1
+ 17 11235
= 12058 12059
spec 9138 1307 9139
spec 12060 12048 12061
* 51 12053
* 112 12053
+ 12063 12064
* 51 9856
* 127 9856
+ 12066 12067
= 12068 1
+ 12053 12064
+ 9856 12067
= 12071 12058
= 12067 1
+ 355 11543
+ 1 6295
= 11203 12075
spec 15 355 1700
spec 12076 11543 12077
* 112 1307
+ 148 12079
* 127 9851
+ 146 12081
= 12082 1
+ 355 12079
+ 6295 12081
= 12085 11203
= 12081 1
* 5 934
* 17 4251
= 12089 70
refl 12088
law 12091
subst 12090 934 9851 10252 12092
* 355 17
* 6295 1
* 17 3755
= 12095 12096
spec 11271 112 11272
spec 12097 17 12098
* 148 17
* 146 112
= 12101 798
refl 12100
law 12103
subst 12102 148 355 10580 12104
= 1 12101
* 146 1
* 127 70
= 12107 12108
spec 4568 5 4569
spec 12109 17 12110
subst 12106 12100 12079 12111 12104
subst 12087 12100 12094 12105 12112
subst 12087 12094 12088 12099 12113
subst 12087 12088 11543 12093 12114
refl 12084
law 12116
subst 12086 12079 11543 12115 12117
+ 1 12081
= 12082 12119
refl 12080
law 12121
subst 12120 148 355 10580 12122
subst 12083 12084 12074 12118 12123
* 127 25
+ 146 3755
= 12125 12126
* 252 8
+ 4564 3760
= 12128 12129
all 12130
spec 74 112 1700
spec 12131 5 12132
spec 12127 1307 12133
subst 12073 12080 12074 12124 12134
subst 12073 12074 12048 12078 12135
refl 12070
law 12137
subst 12072 12064 12048 12136 12138
+ 1 12067
= 12068 12140
= 12066 1
* 51 1307
+ 218 12143
+ 6460 10625
= 12145 1
+ 5 12143
+ 17 10625
= 12148 25
spec 56 1307 1700
refl 12147
law 12151
subst 12149 12143 1307 12150 12152
+ 1 10625
= 12145 12154
refl 12144
law 12156
subst 12155 218 5 10639 12157
subst 12146 12147 12053 12153 12158
spec 10646 1307 10652
subst 12142 12144 12053 12159 12160
refl 12065
law 12162
subst 12141 12063 12053 12161 12163
subst 12069 12070 12057 12139 12164
spec 10745 12053 10746
subst 12056 12065 12057 12165 12166
subst 12056 12057 12050 12062 12167
* 4621 12040
* 4677 12042
= 12170 10743
= 12042 1
* 4619 5
* 4621 17
= 12174 1
+ 218 69
+ 6460 934
= 12177 1
+ 5 69
+ 17 934
= 12180 25
refl 12179
law 12182
subst 12181 69 1307 11444 12183
= 12177 11568
refl 12176
law 12186
subst 12185 218 5 10639 12187
subst 12178 12179 12053 12184 12188
= 10725 10728
spec 9400 17 9401
spec 12190 5 12191
subst 12175 12176 12053 12189 12192
= 12042 5297
refl 12040
law 12195
subst 12194 168 4619 4667 12196
subst 12172 12173 12053 12193 12197
refl 12169
law 12199
subst 12171 12040 12053 12198 12200
* 1 12042
= 12043 12202
subst 12203 329 4621 10226 12046
subst 12052 12169 12054 12201 12204
subst 12052 12054 12050 12168 12205
subst 12051 12041 12050 12206 12046
+ 5 355
* 4619 12208
+ 17 6295
* 4621 12210
= 12211 1
+ 1307 11543
+ 12208 12213
+ 9851 11642
+ 12210 12215
= 12216 1
+ 355 12213
+ 5 12218
+ 6295 12215
+ 17 12220
= 12221 25
= 12220 1
+ 1307 12074
+ 6295 11642
+ 9851 12225
= 12226 11235
refl 12224
law 12228
subst 12227 12074 12048 12078 12229
+ 6295 11235
+ 9851 11203
= 12231 12232
+ 1219 8
+ 1219 1
+ 5 12235
= 12234 12236
all 12237
spec 34 355 1700
spec 12238 1307 12239
spec 12233 11543 12240
subst 12223 12224 12049 12230 12241
refl 12219
law 12243
subst 12222 12218 12049 12242 12244
+ 12210 1
+ 17 11203
= 12246 12247
spec 9138 355 9139
spec 12248 12213 12249
subst 12217 12219 12050 12245 12250
* 51 12208
* 17 12208
+ 12252 12253
* 51 12210
* 112 12210
+ 12255 12256
= 12257 1
+ 12208 12253
+ 12210 12256
= 12260 12246
= 12256 1
+ 69 11678
* 112 6295
+ 934 12264
= 12265 1
+ 1307 11678
+ 9851 12264
= 12268 11235
= 12264 1
* 1307 112
spec 11309 112 11310
* 934 127
= 12273 4553
refl 11688
law 12275
subst 12274 69 1307 11444 12276
= 1 12273
spec 11586 112 11587
subst 12278 11688 11678 12279 12276
subst 12270 11688 12271 12277 12280
subst 12270 12271 11543 12272 12281
refl 12267
law 12283
subst 12269 11678 11543 12282 12284
+ 1 12264
= 12265 12286
refl 12263
law 12288
subst 12287 69 1307 11444 12289
subst 12266 12267 12213 12285 12290
* 112 25
+ 934 882
= 12292 12293
spec 10065 5 10066
spec 12294 355 12295
subst 12262 12263 12213 12291 12296
refl 12259
law 12298
subst 12261 12253 12213 12297 12299
+ 1 12256
= 12257 12301
= 12255 1
+ 218 11346
* 51 6295
+ 6460 12305
= 12306 1
+ 5 11346
+ 17 12305
= 12309 25
spec 56 355 1700
refl 12308
law 12312
subst 12310 11346 355 12311 12313
+ 1 12305
= 12306 12315
refl 12304
law 12317
subst 12316 218 5 10639 12318
subst 12307 12308 12208 12314 12319
spec 10646 355 10652
subst 12303 12304 12208 12320 12321
refl 12254
law 12323
subst 12302 12252 12208 12322 12324
subst 12258 12259 12214 12300 12325
spec 12190 12208 12191
subst 12212 12254 12214 12326 12327
subst 12212 12214 12050 12251 12328
* 4619 3897
* 4621 11885
= 12331 10725
= 11885 1
* 4621 5
* 4677 17
= 12335 1
+ 218 148
+ 6460 146
= 12338 1
+ 5 148
+ 17 146
= 12341 25
refl 12340
law 12343
subst 12342 148 355 10580 12344
+ 1 146
= 12338 12346
refl 12337
law 12348
subst 12347 218 5 10639 12349
subst 12339 12340 12208 12345 12350
spec 10745 5 10746
subst 12336 12337 12208 12351 12352
= 11885 5297
refl 3897
law 12355
subst 12354 329 4621 10226 12356
subst 12333 12334 12208 12353 12357
refl 12330
law 12359
subst 12332 3897 12208 12358 12360
* 1 11885
= 12037 12362
refl 12031
law 12364
subst 12363 168 4619 4667 12365
subst 12039 12330 12209 12361 12366
subst 12039 12209 12050 12329 12367
subst 12039 12050 12041 12207 12368
subst 12039 12041 6560 12047 12369
subst 12038 12031 6560 12370 12365
* 8148 1
= 12372 11911
= 1 12034
= 12034 1
* 395 329
* 12376 6560
* 309 420
* 12378 8148
* 1 8148
= 12379 12380
* 309 1
= 12382 4439
spec 66 395 1700
spec 12383 329 12384
refl 12377
law 12386
subst 12381 12376 6560 12385 12387
= 1 12379
* 12378 1
* 309 600
= 12390 12391
* 400 5
* 12393 1
* 400 59
= 12394 12395
all 12396
spec 86 395 1700
spec 12397 329 12398
spec 12392 6560 12399
subst 12389 12377 12032 12400 12387
subst 12375 12377 11852 12388 12401
refl 12032
law 12403
subst 12374 12032 11852 12402 12404
refl 11853
law 12406
subst 12373 11852 12032 12405 12407
subst 12036 6560 12031 12371 12408
* 11885 1
* 7124 12410
* 12037 12382
= 12411 12412
* 7170 59
* 400 1
* 421 12415
= 12414 12416
all 12417
* 531 17
* 12419 59
* 532 70
= 12420 12421
all 12422
all 12423
spec 940 168 1700
spec 12424 395 12425
spec 12418 3897 12426
spec 12413 11894 12427
subst 12030 12033 11853 12409 12428
refl 11915
law 12430
subst 12029 11915 11853 12429 12431
refl 11909
law 12433
subst 12028 11853 11915 12432 12434
subst 11914 11917 11900 12026 12435
+ 11906 1
= 11907 12437
refl 11905
law 12439
subst 12438 11851 11854 1700 12440
subst 11908 11909 11900 12436 12441
+ 11887 1
* 8149 12443
+ 11906 12004
= 12444 12445
* 11875 8
+ 11876 12010
= 12447 12448
all 12449
spec 74 6561 1700
spec 12450 11895 12451
spec 12446 1 12452
subst 11903 11905 11900 12442 12453
mp 11901 11902 12454
intro 12455
mp 11893 11897 12456
intro 12457
mp 11884 1700 12458
intro 12459
gen 12460
mp 11857 11873 12461
intro 12462
dne 12463
mp 11850 1700 12464
intro 12465
gen 12466
mp 11746 11841 12467
intro 12468
dne 12469
mp 11743 1700 12470
intro 12471
gen 12472
mp 291 1700 12473
intro 12474
dne 12475
intro 12476
intro 12477
intro 12478
intro 12479
gen 12480
gen 12481
gen 12482
gen 12483
mp 978 11733 12484
intro 12485
* 4251 69
= 12487 1
* 112 83
* 112 69
* 127 12490
= 12491 1
* 112 10164
* 146 148
= 1 12494
spec 12109 70 12110
refl 936
law 12497
subst 12495 936 12493 12496 12498
= 12491 3755
= 12490 1
* 17 148
= 1 12502
= 12502 1
= 12502 70
refl 10164
law 12506
subst 12505 70 5297 11295 12507
subst 12504 11676 11539 11697 12508
subst 12503 10164 11539 12509 12507
* 17 64
= 12079 1
* 1 69
= 12088 59
refl 12513
law 12515
subst 12514 69 1307 11444 12516
* 5297 5
spec 11287 5 11288
* 70 5
= 12100 5297
refl 12520
law 12522
subst 12521 70 5297 11295 12523
= 1 12100
spec 11270 5 11300
subst 12525 12520 12511 12526 12523
subst 12512 12520 12518 12524 12527
subst 12512 12518 12513 12519 12528
subst 12512 12513 11539 12517 12529
= 12490 882
refl 83
law 12532
subst 12531 59 64 11263 12533
subst 12501 12511 11539 12530 12534
subst 12501 11539 10164 12510 12535
refl 12489
law 12537
subst 12500 83 10164 12536 12538
subst 12492 12493 936 12499 12539
spec 10560 59 10561
subst 12488 12489 936 12540 12541
gen 12542
gen 12543
gen 12544
gen 12545
mp 941 12486 12546
intro 12547
spec 923 1 1700
mp 308 12549 1700
* 168 1
* 17 11169
s 12552
= 12551 12553
imp 12554 89
all 12555
imp 12556 89
s 59
* 6 12558
= 12559 927
spec 12555 12558 1700
s 64
* 193 12562
* 1 1
* 1 12564
s 12565
= 12563 12566
* 6 5
s 12568
* 5593 12569
= 12570 1
+ 12564 12565
+ 12564 12572
+ 12564 12573
+ 1 12574
+ 1 12575
+ 1 12576
+ 51 12577
+ 51 12578
* 193 193
* 193 12580
s 12581
* 6 6
* 6 12583
s 12584
= 1 12585
= 12585 1
+ 12578 51
+ 925 926
+ 925 12589
+ 925 12590
+ 5 12591
+ 5 12592
+ 5 12593
+ 51 12594
+ 12595 51
= 12596 1
+ 12577 51
+ 51 12598
+ 12594 51
+ 51 12600
= 12601 304
= 12600 1
+ 51 12576
+ 1 12604
spec 10682 12576 10684
+ 12576 51
+ 1 12607
+ 12593 51
+ 5 12609
= 12610 8
= 12609 1
+ 51 12575
+ 1 12613
spec 10682 12575 10684
+ 12575 51
+ 1 12616
+ 12592 51
+ 5 12618
= 12619 8
= 12618 1
+ 51 12574
+ 1 12622
spec 10682 12574 10684
+ 12574 51
+ 1 12625
+ 12591 51
+ 5 12627
= 12628 8
= 12627 1
+ 51 12573
+ 12564 12631
+ 925 304
+ 925 1
+ 51 12634
= 12633 12635
+ 11169 8
+ 11169 1
+ 5 12638
= 12637 12639
all 12640
spec 34 12564 1700
spec 12641 51 12642
spec 12636 12573 12643
+ 12573 51
+ 12564 12645
+ 12590 51
+ 925 12647
= 12648 12634
= 12647 1
+ 51 12572
+ 12564 12651
spec 12636 12572 12643
+ 12572 51
+ 12564 12654
+ 12589 51
+ 925 12656
= 12657 12634
= 12656 1
+ 51 12565
+ 12564 12660
spec 12636 12565 12643
+ 12565 51
+ 12564 12663
+ 926 51
+ 925 12665
= 12666 12634
+ 926 1
+ 1 926
= 12668 12669
spec 15 12565 1700
spec 12670 51 12671
refl 12664
law 12673
subst 12667 12663 12660 12672 12674
+ 12589 1
+ 925 12668
= 12676 12677
+ 11169 5
+ 12679 1
= 12680 12637
all 12681
spec 23 12564 1700
spec 12682 12565 12683
spec 12678 51 12684
subst 12659 12664 12661 12675 12685
subst 12659 12661 12651 12662 12686
refl 12655
law 12688
subst 12658 12654 12651 12687 12689
+ 12590 1
+ 925 12676
= 12691 12692
spec 12682 12572 12683
spec 12693 51 12694
subst 12650 12655 12652 12690 12695
subst 12650 12652 12631 12653 12696
refl 12646
law 12698
subst 12649 12645 12631 12697 12699
+ 12591 1
+ 925 12691
= 12701 12702
spec 12682 12573 12683
spec 12703 51 12704
subst 12630 12646 12632 12700 12705
subst 12630 12632 12622 12644 12706
refl 12626
law 12708
subst 12629 12625 12622 12707 12709
+ 12592 1
+ 5 12701
= 12711 12712
spec 22 12574 9180
spec 12713 51 12714
subst 12621 12626 12623 12710 12715
subst 12621 12623 12613 12624 12716
refl 12617
law 12718
subst 12620 12616 12613 12717 12719
+ 12593 1
+ 5 12711
= 12721 12722
spec 22 12575 9180
spec 12723 51 12724
subst 12612 12617 12614 12720 12725
subst 12612 12614 12604 12615 12726
refl 12608
law 12728
subst 12611 12607 12604 12727 12729
+ 12594 1
+ 5 12721
= 12731 12732
spec 22 12576 9180
spec 12733 51 12734
subst 12603 12608 12605 12730 12735
subst 12603 12605 12578 12606 12736
refl 12599
law 12738
subst 12602 12598 12578 12737 12739
+ 12595 1
+ 51 12731
= 12741 12742
spec 11218 12577 11219
spec 12743 51 12744
subst 12597 12599 12579 12740 12745
s 12578
= 1 12596
+ 12578 0
s 12749
+ 12595 0
s 12751
= 12752 193
add0 12578
law 12754
refl 12750
law 12756
subst 12753 12749 12578 12755 12757
addS 12578 0
law 12759
subst 12597 12750 12747 12758 12760
refl 12588
law 12762
subst 12748 12588 12747 12761 12763
= 12585 193
= 12584 1
+ 1 12564
+ 1 12767
+ 51 12768
* 304 12769
+ 5 925
+ 5 12771
+ 51 12772
* 9396 12773
= 12774 1
+ 1 12573
+ 12769 12776
+ 5 12590
+ 12773 12778
= 12779 1
+ 12768 12776
+ 51 12781
+ 12772 12778
+ 51 12783
= 12784 304
= 12783 1
+ 12767 12776
+ 1 12787
+ 12771 12778
+ 5 12789
= 12790 8
= 12789 1
+ 12564 12776
+ 1 12793
+ 925 12778
+ 5 12795
= 12796 8
+ 925 8
+ 5 12634
= 12798 12799
spec 12641 1 12642
spec 12800 12573 12801
refl 12794
law 12803
subst 12797 12793 12575 12802 12804
+ 12771 1
= 12806 12799
spec 22 12564 9180
spec 12807 12776 12808
subst 12792 12794 12576 12805 12809
refl 12788
law 12811
subst 12791 12787 12576 12810 12812
+ 12772 1
+ 5 12806
= 12814 12815
spec 22 12767 9180
spec 12816 12776 12817
subst 12786 12788 12577 12813 12818
refl 12782
law 12820
subst 12785 12781 12577 12819 12821
+ 12773 1
+ 51 12814
= 12823 12824
spec 11218 12768 11219
spec 12825 12776 12826
subst 12780 12782 12578 12822 12827
* 51 12769
* 1 12769
+ 12829 12830
* 51 12773
* 5 12773
+ 12832 12833
= 12834 1
+ 12769 12830
+ 12773 12833
= 12837 12823
= 12833 1
* 1 12768
+ 52 12840
* 5 12772
+ 9232 12842
= 12843 1
+ 1 12840
+ 5 12842
= 12846 8
= 12842 1
* 1 12767
+ 12564 12849
* 5 12771
+ 925 12851
= 12852 12634
* 5 8
+ 925 59
= 12854 12855
spec 73 1 9285
spec 12856 12564 12857
refl 12850
law 12859
subst 12853 12849 12572 12858 12860
spec 12856 12767 12857
subst 12848 12850 12573 12861 12862
refl 12845
law 12864
subst 12847 12840 12573 12863 12865
+ 1 12842
= 12843 12867
refl 12841
law 12869
subst 12868 52 1 9293 12870
subst 12844 12845 12776 12866 12871
spec 9300 12768 9301
subst 12839 12841 12776 12872 12873
refl 12836
law 12875
subst 12838 12830 12776 12874 12876
+ 1 12833
= 12834 12878
= 12832 1
* 51 12768
+ 11343 12881
* 51 12772
+ 11343 12883
= 12884 1
+ 51 12881
+ 51 12883
= 12887 304
= 12883 1
* 51 12767
+ 55 12890
* 51 12771
+ 218 12892
= 12893 1
+ 1 12890
+ 5 12892
= 12896 8
= 12892 1
* 51 12564
+ 55 12899
* 51 925
+ 218 12901
= 12902 1
+ 1 12899
+ 5 12901
= 12905 8
spec 56 12564 1700
refl 12904
law 12908
subst 12906 12899 12564 12907 12909
+ 1 12901
= 12902 12911
refl 12900
law 12913
subst 12912 55 1 2350 12914
subst 12903 12904 12767 12910 12915
spec 10650 1 10651
spec 10649 12564 12917
subst 12898 12900 12767 12916 12918
refl 12895
law 12920
subst 12897 12890 12767 12919 12921
+ 1 12892
= 12893 12923
refl 12891
law 12925
subst 12924 55 1 2350 12926
subst 12894 12895 12768 12922 12927
spec 10649 12767 12917
subst 12889 12891 12768 12928 12929
refl 12886
law 12931
subst 12888 12881 12768 12930 12932
+ 1 12883
= 12884 12934
refl 12882
law 12936
subst 12935 11343 51 11358 12937
subst 12885 12886 12769 12933 12938
spec 11365 12768 11366
subst 12880 12882 12769 12939 12940
refl 12831
law 12942
subst 12879 12829 12769 12941 12943
subst 12835 12836 12777 12877 12944
spec 9400 1 9401
spec 9399 12769 12946
subst 12775 12831 12777 12945 12947
subst 12775 12777 12578 12828 12948
* 304 12580
* 9396 12583
= 12951 9397
= 12583 1
* 304 304
* 9396 9396
= 12955 1
+ 304 12767
spec 11217 12767 11807
* 1 304
+ 11363 12959
* 51 9396
* 5 9396
+ 12961 12962
= 12963 1
+ 304 12959
+ 9396 12962
= 12966 11216
= 12962 1
+ 52 12564
+ 9232 925
+ 1 925
= 12970 12971
refl 12969
law 12973
subst 12972 52 1 9293 12974
spec 9300 1 9301
subst 12968 12969 12767 12975 12976
refl 12965
law 12978
subst 12967 12959 12767 12977 12979
+ 1 12962
= 12963 12981
= 12961 1
+ 11343 218
= 12984 1
+ 51 55
+ 51 218
= 12987 304
refl 12986
law 12989
subst 12988 55 1 2350 12990
+ 1 218
= 12984 12992
refl 11364
law 12994
subst 12993 11343 51 11358 12995
subst 12985 12986 304 12991 12996
spec 11365 1 11366
subst 12983 11364 304 12997 12998
refl 12960
law 13000
subst 12982 11363 304 12999 13001
subst 12964 12965 12957 12980 13002
spec 9399 304 12946
subst 12956 12960 12957 13003 13004
subst 12956 12957 12769 12958 13005
* 304 193
* 9396 6
= 13008 9397
refl 13007
law 13010
subst 13009 193 304 11830 13011
* 1 6
= 12583 13013
refl 12580
law 13015
subst 13014 193 304 11830 13016
subst 12953 13007 12954 13012 13017
subst 12953 12954 12769 13006 13018
refl 12950
law 13020
subst 12952 12580 12769 13019 13021
* 1 12583
= 12584 13023
refl 12581
law 13025
subst 13024 193 304 11830 13026
subst 12766 12950 12770 13022 13027
subst 12766 12770 12578 12949 13028
refl 12582
law 13030
subst 12765 12581 12578 13029 13031
subst 12587 12747 12588 12764 13032
subst 12587 12588 12579 12746 13033
subst 12586 12582 12579 13034 13031
+ 51 304
+ 51 12767
* 13036 13037
+ 51 9396
+ 51 12771
* 13039 13040
= 13041 1
+ 1 12776
+ 51 13043
+ 13037 13044
+ 5 12778
+ 51 13046
+ 13040 13047
= 13048 1
+ 12767 13044
+ 51 13050
+ 12771 13047
+ 51 13052
= 13053 304
= 13052 1
+ 12564 13044
+ 1 13056
+ 925 13047
+ 5 13058
= 13059 8
= 13058 1
+ 12564 13043
+ 51 13062
+ 925 13046
+ 51 13064
= 13065 304
= 13064 1
spec 12800 12776 12801
subst 13067 12794 12576 12805 13068
refl 13063
law 13070
subst 13066 13062 12576 13069 13071
spec 12636 13043 12643
subst 13061 13063 12604 13072 13073
refl 13057
law 13075
subst 13060 13056 12604 13074 13076
spec 12807 13044 12808
subst 13055 13057 12605 13077 13078
subst 13055 12605 12578 12606 13079
refl 13051
law 13081
subst 13054 13050 12578 13080 13082
+ 13040 1
+ 51 12806
= 13084 13085
spec 11218 12767 11219
spec 13086 13044 13087
subst 13049 13051 12579 13083 13088
* 51 13037
* 304 13037
+ 13090 13091
* 51 13040
* 9396 13040
+ 13093 13094
= 13095 1
+ 13037 13091
+ 13040 13094
= 13098 13084
= 13094 1
+ 1 12572
+ 13037 13101
+ 5 12589
+ 13040 13103
= 13104 1
+ 12767 13101
+ 51 13106
+ 12771 13103
+ 51 13108
= 13109 304
= 13108 1
+ 12564 13101
+ 1 13112
+ 925 13103
+ 5 13114
= 13115 8
spec 12800 12572 12801
refl 13113
law 13118
subst 13116 13112 12776 13117 13119
spec 12807 13101 12808
subst 13111 13113 13043 13120 13121
refl 13107
law 13123
subst 13110 13106 13043 13122 13124
spec 13086 13101 13087
subst 13105 13107 13044 13125 13126
* 1 13037
+ 13090 13128
* 5 13040
+ 13093 13130
= 13131 1
+ 13037 13128
+ 13040 13130
= 13134 13084
= 13130 1
+ 52 12849
+ 9232 12851
= 13138 1
+ 1 12849
+ 5 12851
= 13141 8
refl 13140
law 13143
subst 13142 12849 12572 12858 13144
+ 1 12851
= 13138 13146
refl 13137
law 13148
subst 13147 52 1 9293 13149
subst 13139 13140 13101 13145 13150
spec 9300 12767 9301
subst 13136 13137 13101 13151 13152
refl 13133
law 13154
subst 13135 13128 13101 13153 13155
+ 1 13130
= 13131 13157
= 13093 1
+ 11343 12890
+ 11343 12892
= 13161 1
+ 51 12890
+ 51 12892
= 13164 304
refl 13163
law 13166
subst 13165 12890 12767 12919 13167
= 13161 12923
refl 13160
law 13170
subst 13169 11343 51 11358 13171
subst 13162 13163 13037 13168 13172
spec 11365 12767 11366
subst 13159 13160 13037 13173 13174
refl 13129
law 13176
subst 13158 13090 13037 13175 13177
subst 13132 13133 13102 13156 13178
spec 9399 13037 12946
subst 13100 13129 13102 13179 13180
subst 13100 13102 13044 13127 13181
refl 13097
law 13183
subst 13099 13091 13044 13182 13184
+ 1 13094
= 13095 13186
refl 13092
law 13188
subst 13187 13090 13037 13175 13189
subst 13096 13097 13045 13185 13190
* 13039 1
+ 55 9397
= 13192 13193
spec 9400 304 9401
spec 13194 13037 13195
subst 13042 13092 13045 13191 13196
subst 13042 13045 12579 13089 13197
* 193 1
s 13199
* 13036 13200
* 13039 12569
= 13202 13192
= 12569 1
+ 12767 51
+ 12771 51
= 13206 1
+ 51 12564
+ 1 13208
spec 10682 12564 10684
+ 12564 51
+ 1 13211
+ 925 51
+ 5 13213
= 13214 8
= 12634 12971
spec 15 12564 1700
spec 13216 51 13217
refl 13212
law 13219
subst 13215 13211 13208 13218 13220
spec 12807 51 12808
subst 13207 13212 13209 13221 13222
subst 13207 13209 13037 13210 13223
s 12767
= 1 13206
+ 12767 0
s 13227
+ 12771 0
s 13229
= 13230 193
add0 12767
law 13232
refl 13228
law 13234
subst 13231 13227 12767 13233 13235
addS 12767 0
law 13237
subst 13207 13228 13225 13236 13238
refl 13205
law 13240
subst 13226 13205 13225 13239 13241
= 12569 193
= 12568 1
* 304 1
* 9396 5
= 13246 1
+ 55 12564
+ 218 925
= 13249 12971
refl 13248
law 13251
subst 13250 55 1 2350 13252
spec 9399 1 12946
subst 13247 13248 12767 13253 13254
= 12568 64
refl 13199
law 13257
subst 13256 193 304 11830 13258
subst 13244 13245 12767 13255 13259
refl 13200
law 13261
subst 13243 13199 12767 13260 13262
subst 13204 13225 13205 13242 13263
subst 13204 13205 13037 13224 13264
refl 13201
law 13266
subst 13203 13200 13037 13265 13267
* 1 12569
= 12570 13269
s 193
= 5593 1
+ 304 51
+ 9396 51
= 13274 1
+ 51 11811
+ 51 11782
= 13277 304
refl 13276
law 13279
subst 13278 11811 304 11813 13280
spec 11217 51 11807
subst 13275 13276 13036 13281 13282
s 304
= 1 13274
+ 304 0
s 13286
+ 9396 0
s 13288
= 13289 193
add0 304
law 13291
refl 13287
law 13293
subst 13290 13286 304 13292 13294
addS 304 0
law 13296
subst 13275 13287 13284 13295 13297
refl 13273
law 13299
subst 13285 13273 13284 13298 13300
= 5593 193
refl 13271
law 13303
subst 13302 193 304 11830 13304
subst 13272 13284 13273 13301 13305
subst 13272 13273 13036 13283 13306
* 13271 13200
refl 13308
law 13309
subst 13270 13271 13036 13307 13310
subst 12571 13201 13038 13268 13311
subst 12571 13038 12579 13198 13312
subst 12571 12579 12582 13035 13313
subst 12567 193 5 5457 13314
mp 12560 12561 13315
intro 13316
mp 12557 1700 13317
intro 13318
gen 13319
mp 196 12550 13320
intro 13321
dne 13322
intro 13323
gen 13324
mp 933 12548 13325
intro 13326
mp 308 1743 1700
mp 1739 13328 3733
intro 13329
mp 192 5449 13330
intro 13331
gen 13332
mp 924 13327 13333
intro 13334
imp 1263 908
imp 308 13336
all 13337
imp 13338 912
imp 13339 89
imp 13340 89
imp 308 13341
imp 13342 89
imp 13343 89
all 13344
imp 13345 89
imp 920 13346
all 13347
imp 1306 908
imp 308 13349
all 13350
imp 13351 200
imp 13352 89
imp 13353 89
imp 308 13354
imp 13355 89
imp 13356 89
all 13357
imp 13358 89
ind 920
= 59 168
imp 13361 89
all 13362
imp 13363 89
imp 1306 13364
imp 308 13365
all 13366
imp 102 89
imp 13367 13368
imp 13369 89
imp 13370 89
imp 483 13371
imp 13372 89
spec 13357 193 1700
mp 483 1700 11748
spec 2298 1 2299
spec 2297 0 13376
mp 308 13377 1700
mp 1306 13378 1700
mp 1302 5569 13379
intro 13380
dne 13381
intro 13382
intro 13383
gen 13384
mp 13367 1700 13385
mp 102 13386 8520
intro 13387
mp 13370 13375 13388
intro 13389
mp 13373 13374 13390
intro 13391
mp 13359 13360 13392
imp 5737 908
imp 308 13394
all 13395
imp 13396 1991
imp 13397 89
imp 13398 89
imp 308 13399
imp 13400 89
imp 13401 89
all 13402
imp 13403 89
* 5 168
= 304 13405
imp 13406 89
all 13407
imp 13408 89
* 17 329
= 59 13410
imp 13411 89
all 13412
imp 13413 89
imp 1263 13414
imp 308 13415
all 13416
= 113 13405
imp 13418 89
all 13419
imp 13420 89
imp 13421 89
imp 13417 13422
imp 13423 89
imp 13424 89
imp 13409 13425
imp 13426 89
spec 13402 13013 1700
spec 816 1 1700
spec 815 6 13429
mp 308 13430 1700
mp 1259 13431 5771
mp 13409 1700 13432
= 1 168
imp 13434 89
= 70 112
imp 13436 89
all 13437
imp 13438 89
= 70 148
imp 13440 89
all 13441
imp 13442 89
imp 13439 13443
spec 893 1 1700
spec 892 5 13445
spec 13444 168 13446
imp 562 993
imp 308 13448
spec 13449 1 1700
mp 308 13450 1700
spec 895 17 11051
spec 209 168 11049
mp 1263 13453 1700
mp 13435 13454 1700
mp 628 13452 13455
mp 451 13451 13456
mp 908 13447 13457
mp 13414 1700 13458
intro 13459
= 64 13405
spec 13412 5 1700
= 5297 13410
subst 1748 1 168 1700 1984
* 1 329
= 616 13465
spec 66 168 1700
spec 13466 5 13467
subst 13463 168 1 13464 13468
mp 13461 13462 13469
intro 13470
mp 13414 1700 13471
intro 13472
mp 13435 13460 13473
intro 13474
dne 13475
intro 13476
intro 13477
gen 13478
mp 13417 1700 13479
= 8 13405
imp 13481 89
all 13482
imp 13483 89
spec 5395 1 5396
spec 8696 13013 13485
mp 121 13486 1700
spec 903 1 1700
spec 902 6 13488
mp 1259 13489 5771
mp 13484 13487 13490
mp 13421 13480 13491
intro 13492
mp 13424 13433 13493
intro 13494
mp 13427 13428 13495
intro 13496
intro 13497
mp 121 1700 1700
intro 13499
intro 13500
mp 913 1700 13501
intro 13502
dne 13503
mp 121 13498 13504
intro 13505
mp 911 1700 1700
intro 13507
intro 13508
mp 913 1700 13509
intro 13510
dne 13511
mp 911 13506 13512
intro 13513
mp 914 1700 1700
intro 13515
intro 13516
mp 916 1700 13517
intro 13518
dne 13519
mp 914 13514 13520
intro 13521
mp 916 1700 7838
intro 13523
dne 13524
mp 308 13522 13525
intro 13526
mp 917 13527 1700
mp 13404 1700 13528
intro 13529
gen 13530
mp 919 1700 13531
intro 13532
dne 13533
intro 13534
gen 13535
mp 13348 13393 13536
gen 13537
mp 922 13335 13538
intro 13539
+ 9235 1
= 13541 69
imp 13542 89
all 13543
imp 13544 89
= 25 9235
imp 13546 89
all 13547
imp 13548 89
= 113 10052
imp 13550 89
all 13551
imp 13552 89
+ 10052 1
= 13554 5
imp 13555 89
all 13556
imp 13557 89
imp 13558 121
imp 13553 13559
spec 8697 9232 8698
spec 13560 59 13561
= 5 9232
imp 2390 121
spec 110 5 1700
spec 13564 9232 13565
= 1 9235
refl 9232
law 13568
subst 13567 9232 5 4330 13569
mp 13563 13566 13570
mp 13549 13562 13571
= 13554 148
imp 13573 89
all 13574
imp 13575 89
imp 308 13576
imp 10866 13577
= 147 3830
imp 13579 89
all 13580
imp 13581 89
imp 108 13582
imp 8747 13583
all 13584
= 1501 112
imp 13586 89
all 13587
imp 13588 89
* 252 17
+ 13590 1
= 13591 148
imp 13592 89
all 13593
imp 13594 89
imp 108 13595
imp 13589 13596
all 13597
all 13598
spec 157 5 1700
spec 13599 5 13600
spec 13585 51 13601
spec 13578 1 13602
mp 7873 13603 7875
mp 308 13604 1700
mp 13545 13572 13605
intro 13606
gen 13607
gen 13608
mp 904 13540 13609
intro 13610
+ 4647 1
= 13612 11782
imp 13613 89
all 13614
imp 13615 89
= 4702 18
imp 13617 89
all 13618
imp 13619 89
imp 13620 8694
all 13621
spec 166 5 1700
spec 13622 1 13623
spec 164 51 13624
= 169 11782
imp 13626 89
all 13627
imp 13628 89
= 13612 168
imp 13630 89
all 13631
imp 13632 89
+ 4652 1
= 13634 329
imp 13635 89
all 13636
imp 13637 89
= 13634 5
imp 13639 89
all 13640
imp 13641 89
imp 1734 13642
imp 13638 13643
+ 4689 1
= 13645 17
imp 13646 89
all 13647
imp 13648 89
= 13645 5
imp 13650 89
all 13651
imp 13652 89
imp 108 13653
imp 13649 13654
all 13655
spec 125 11782 1700
spec 13656 6 13657
spec 13644 11811 13658
= 11782 6
imp 11785 13642
spec 110 11782 1700
spec 13661 6 13662
refl 6
law 13664
subst 13434 6 9396 11800 13665
subst 11785 9396 6 13666 11783
mp 13660 13663 13667
mp 13633 13659 13668
= 7 11782
imp 13670 89
all 13671
imp 13672 89
= 330 168
imp 13674 89
all 13675
imp 13676 89
imp 186 1734
imp 13677 13678
spec 2110 193 2111
spec 13679 11811 13680
mp 173 13681 1700
= 193 11811
imp 11810 186
spec 110 193 1700
spec 13684 11811 13685
subst 11814 11811 304 11813 11828
subst 11810 304 11811 13687 11830
mp 13683 13686 13688
mp 13673 13682 13689
mp 13629 13669 13690
mp 13616 13625 13691
intro 13692
gen 13693
gen 13694
mp 897 13611 13695
intro 13696
= 3755 934
imp 13698 89
all 13699
imp 13700 89
* 112 64
= 13702 69
spec 13699 64 1700
* 127 1307
= 13705 1
* 882 5
* 3830 17
= 13708 5297
refl 13707
law 13710
subst 13709 882 17 1700 13711
= 1 13708
spec 4563 5 4570
subst 13713 13707 13702 13714 13711
subst 13706 13707 69 13712 13715
mp 13703 13704 13716
intro 13717
mp 13701 1700 13718
intro 13719
gen 13720
mp 885 1700 13721
intro 13722
dne 13723
intro 13724
gen 13725
gen 13726
gen 13727
mp 894 13697 13728
intro 13729
= 7 355
imp 13731 89
all 13732
imp 13733 89
imp 503 505
imp 393 505
imp 5008 1708
imp 13737 89
imp 13738 89
all 13739
imp 13740 89
imp 387 13741
imp 495 13742
imp 13743 89
imp 13736 13744
imp 13745 89
imp 13746 89
imp 13735 13747
imp 13748 89
imp 859 13749
imp 204 13750
imp 797 13751
imp 387 13752
imp 495 13753
= 563 691
imp 13755 89
all 13756
imp 13757 89
imp 13758 89
imp 562 13759
imp 13760 89
imp 13761 89
imp 1793 13762
imp 13763 89
imp 13764 89
all 13765
imp 13766 89
imp 499 13767
imp 1500 13768
imp 13769 89
imp 506 13770
imp 13771 89
imp 13772 89
imp 1778 13773
imp 13774 89
imp 1704 13775
imp 451 13776
imp 1394 13777
imp 499 13778
imp 1500 13779
all 13780
imp 2000 1900
imp 451 13782
imp 1822 13783
imp 499 13784
imp 1848 13785
all 13786
all 13787
spec 592 17 1700
spec 13788 1 13789
spec 13781 5 13790
spec 13754 1 13791
mp 383 13792 1700
imp 797 308
imp 1394 308
all 13795
spec 835 17 1700
mp 499 13797 2312
spec 13796 5 13798
spec 13794 1 13799
mp 831 13800 1700
mp 308 13793 13801
mp 831 13802 1700
mp 92 13803 10783
+ 219 1
= 13805 355
imp 13806 89
all 13807
imp 13808 89
= 7 219
imp 13810 89
all 13811
imp 13812 89
= 169 6461
imp 13814 89
all 13815
imp 13816 89
+ 6461 1
= 13818 5
imp 13819 89
all 13820
imp 13821 89
imp 13822 186
imp 13817 13823
s 55
spec 10822 13825 10823
spec 13824 5297 13826
= 193 13825
spec 13684 13825 13685
= 1 219
= 219 1
= 219 193
refl 13825
law 13833
subst 13832 55 1 2350 13834
subst 13831 193 11811 11829 13835
subst 13831 11811 304 11813 13836
subst 13830 13825 304 13837 13834
subst 11810 304 13825 13838 11830
mp 13828 13829 13839
mp 13813 13827 13840
= 5374 355
imp 13842 89
all 13843
imp 13844 89
= 13805 148
imp 13846 89
all 13847
imp 13848 89
= 13818 146
imp 13850 89
all 13851
imp 13852 89
imp 5390 13822
imp 13853 13854
+ 6423 1
= 13856 17
imp 13857 89
all 13858
imp 13859 89
= 13856 5
imp 13861 89
all 13862
imp 13863 89
imp 108 13864
imp 13860 13865
all 13866
spec 125 13825 1700
spec 13867 70 13868
spec 13855 5297 13869
= 13818 3830
imp 13871 89
all 13872
imp 13873 89
imp 108 13874
imp 387 13875
imp 495 13876
= 13818 4564
imp 13878 89
all 13879
imp 13880 89
imp 108 13881
imp 387 13882
imp 1500 13883
all 13884
= 13818 148
imp 13886 89
all 13887
imp 13888 89
imp 108 13889
imp 387 13890
imp 383 13891
all 13892
all 13893
spec 852 51 1700
spec 13894 17 13895
spec 13885 1 13896
spec 13877 1 13897
mp 383 13898 1700
mp 308 13899 13801
mp 92 13900 10783
mp 13849 13870 13901
spec 5416 5297 5417
mp 11261 13903 11295
mp 13845 13902 13904
mp 13809 13841 13905
mp 13734 13804 13906
intro 13907
intro 13908
gen 13909
gen 13910
gen 13911
mp 881 13730 13912
intro 13913
+ 11885 1
= 13915 148
imp 13916 89
all 13917
imp 13918 89
= 842 11885
imp 13920 89
all 13921
imp 13922 89
= 1405 7525
imp 13924 89
all 13925
imp 13926 89
+ 7525 1
= 13928 5
imp 13929 89
all 13930
imp 13931 89
= 1405 5
imp 13933 89
all 13934
imp 13935 89
imp 13932 13936
imp 13927 13937
= 4463 17
imp 13939 89
all 13940
imp 13941 89
= 4463 5
imp 13943 89
all 13944
imp 13945 89
imp 108 13946
imp 13942 13947
all 13948
spec 125 11163 1700
spec 13949 3897 13950
spec 13938 70 13951
+ 146 51
+ 13953 1
= 13954 11885
imp 13955 89
all 13956
imp 13957 89
= 842 13953
imp 13959 89
all 13960
imp 13961 89
+ 1403 51
= 1405 13963
imp 13964 89
all 13965
imp 13966 89
+ 13963 1
= 13968 5
imp 13969 89
all 13970
imp 13971 89
imp 13972 13936
imp 13967 13973
+ 148 51
spec 13949 13975 13950
spec 13974 3897 13976
= 11163 13975
= 841 1
imp 13979 13936
spec 110 11163 1700
spec 13980 13975 13981
= 1 13953
= 13953 1
spec 12076 51 12077
= 13953 11811
refl 13975
law 13987
subst 13986 148 355 10580 13988
subst 13984 11390 11183 13985 13989
subst 13983 13975 11183 13990 13988
s 355
+ 6295 51
= 1 13993
= 13993 1
+ 6295 0
s 13996
= 13997 193
add0 355
law 13999
refl 11396
law 14001
subst 13998 11395 355 14000 14002
addS 355 0
law 14004
subst 13995 11396 13992 14003 14005
refl 11390
law 14007
subst 13994 11390 13992 14006 14008
= 841 193
refl 11163
law 14011
subst 14010 148 355 10580 14012
subst 13979 13992 11390 14009 14013
subst 13979 11390 11183 13985 14014
subst 13979 11183 13975 13991 14015
mp 13978 13982 14016
mp 13962 13977 14017
+ 146 17
+ 14019 1
= 14020 11885
imp 14021 89
all 14022
imp 14023 89
= 13954 14019
imp 14025 89
all 14026
imp 14027 89
+ 1403 112
= 13968 14029
imp 14030 89
all 14031
imp 14032 89
+ 14029 1
= 14034 5
imp 14035 89
all 14036
imp 14037 89
imp 14038 13972
imp 14033 14039
+ 4461 51
+ 14041 1
= 14042 17
imp 14043 89
all 14044
imp 14045 89
= 14042 5
imp 14047 89
all 14048
imp 14049 89
imp 108 14050
imp 14046 14051
all 14052
+ 148 5
spec 125 13975 1700
spec 14053 14054 14055
spec 14040 3897 14056
= 147 146
imp 14058 89
all 14059
imp 14060 89
+ 1403 1
= 14062 1403
imp 14063 89
all 14064
imp 14065 89
+ 1403 5
= 13968 14067
imp 14068 89
all 14069
imp 14070 89
imp 308 14071
imp 14066 14072
+ 4461 1
= 14074 4461
imp 14075 89
all 14076
imp 14077 89
+ 4461 17
+ 14079 1
+ 4461 5
= 14080 14081
imp 14082 89
all 14083
imp 14084 89
imp 108 14085
imp 14078 14086
all 14087
* 309 252
+ 14089 1
= 14090 112
imp 14091 89
all 14092
imp 14093 89
+ 14089 17
+ 14095 1
= 14096 135
imp 14097 89
all 14098
imp 14099 89
imp 108 14100
imp 14094 14101
all 14102
all 14103
spec 144 148 1700
spec 14104 148 14105
spec 14088 51 14106
spec 14073 5 14107
spec 92 148 1700
mp 14061 14108 14109
mp 387 14110 1700
mp 14028 14057 14111
= 14054 3897
= 14019 1
imp 14114 14038
spec 110 14054 1700
spec 14115 3897 14116
= 1 11885
subst 14118 3897 12208 12358 12356
+ 355 5
spec 12076 5 12077
= 14019 42
refl 14054
law 14123
subst 14122 148 355 10580 14124
subst 14114 14120 12208 14121 14125
subst 14114 12208 3897 14119 14126
mp 14113 14117 14127
mp 14024 14112 14128
mp 13958 14018 14129
mp 13923 13952 14130
= 13928 3830
imp 14132 89
all 14133
imp 14134 89
imp 121 14135
imp 3242 14136
* 748 17
+ 14138 1
= 14139 4564
imp 14140 89
all 14141
imp 14142 89
imp 108 14143
imp 3293 14144
all 14145
* 2476 17
+ 14147 1
= 14148 148
imp 14149 89
all 14150
imp 14151 89
imp 108 14152
imp 3342 14153
all 14154
all 14155
spec 157 329 1700
spec 14156 17 14157
spec 14146 5 14158
spec 14137 1 14159
mp 840 14160 1700
mp 108 14161 1700
mp 13919 14131 14162
intro 14163
intro 14164
intro 14165
gen 14166
gen 14167
gen 14168
gen 14169
mp 853 13914 14170
intro 14171
imp 783 308
all 14173
imp 833 14174
all 14175
imp 720 308
all 14177
ind 833
imp 354 721
spec 723 5 1700
spec 14180 1 14181
mp 720 14182 1700
subst 1748 1 51 14183 1984
spec 92 51 1700
subst 308 51 1 14184 14185
intro 14186
gen 14187
mp 14178 14179 14188
= 5 4553
imp 14190 89
imp 5008 14191
imp 14192 89
imp 14193 89
all 14194
imp 14195 89
imp 4949 14196
imp 4380 89
imp 4201 14198
all 14199
spec 808 17 1700
spec 14200 5 14201
spec 14197 1 14202
mp 783 14203 1700
mp 799 1700 1700
intro 14205
intro 14206
mp 801 1700 14207
intro 14208
dne 14209
subst 4535 5 798 14210 4537
spec 815 112 13429
imp 5008 308
spec 14213 1 1700
mp 797 1700 1700
intro 14215
intro 14216
mp 801 1700 14217
intro 14218
dne 14219
mp 797 14214 14220
mp 308 14212 14221
mp 945 14222 1700
subst 308 798 5 14211 14223
mp 387 1700 14224
intro 14225
gen 14226
mp 804 14204 14227
intro 14228
dne 14229
intro 14230
gen 14231
intro 14232
gen 14233
mp 14176 14189 14234
intro 14235
gen 14236
mp 836 14172 14237
intro 14238
+ 11343 1
= 14240 69
imp 14241 89
all 14242
imp 14243 89
= 304 11343
imp 14245 89
all 14246
imp 14247 89
= 14240 5
imp 14249 89
all 14250
imp 14251 89
imp 14252 308
imp 14248 14253
spec 2298 11343 2299
spec 14254 59 14255
= 51 11343
= 51 1
imp 14258 308
spec 110 51 1700
spec 14259 11343 14260
= 1 11343
refl 11343
law 14263
subst 14262 11343 51 11358 14264
mp 14257 14261 14265
mp 14248 14256 14266
= 14240 148
imp 14268 89
all 14269
imp 14270 89
imp 308 14271
imp 499 14272
= 8762 3830
imp 14274 89
all 14275
imp 14276 89
imp 108 14277
imp 945 14278
all 14279
spec 8777 5 8778
spec 14280 51 14281
spec 14273 1 14282
mp 387 14283 1700
mp 308 14284 1700
mp 14244 14267 14285
intro 14286
intro 14287
gen 14288
gen 14289
mp 817 14239 14290
intro 14291
imp 5014 89
= 112 3185
imp 14294 89
imp 5052 14295
imp 14296 89
imp 14297 89
all 14298
imp 14299 89
s 12419
= 7 14301
imp 14302 89
all 14303
imp 14304 89
* 1 14301
+ 14306 5
= 112 14307
imp 14308 89
all 14309
imp 14310 89
imp 14311 89
imp 14305 14312
imp 14313 89
imp 14314 89
all 14315
imp 6392 89
all 14317
imp 14318 89
all 14319
spec 746 5 1700
spec 14320 1 14321
spec 744 112 14322
= 127 4416
imp 14324 89
imp 5151 14325
imp 14326 89
imp 14327 89
all 14328
imp 14329 89
spec 14328 1 1700
= 127 225
imp 14332 89
all 14333
imp 14334 89
imp 14335 89
imp 223 14336
imp 14337 89
= 395 244
imp 14339 89
all 14340
imp 14341 89
imp 14342 89
imp 242 14343
imp 14344 89
= 395 519
imp 14346 89
all 14347
imp 14348 89
imp 14349 89
imp 518 14350
imp 14351 89
imp 14345 14352
imp 1445 14353
all 14354
all 14355
= 169 1450
imp 14357 89
all 14358
imp 14359 89
+ 1455 17
= 127 14361
imp 14362 89
all 14363
imp 14364 89
imp 14365 89
imp 14360 14366
imp 14367 89
imp 14368 89
imp 14356 14369
imp 14370 89
imp 14371 89
imp 14338 14372
imp 14373 89
imp 14374 89
all 14375
imp 14376 89
spec 5050 17 1700
= 217 6461
imp 14379 89
all 14380
imp 14381 89
+ 6466 51
= 112 14383
imp 14384 89
all 14385
imp 14386 89
imp 14387 89
imp 14382 14388
imp 14389 89
* 256 127
s 14391
= 403 14392
imp 14393 89
all 14394
imp 14395 89
* 1 14392
+ 14397 401
= 252 14398
imp 14399 89
all 14400
imp 14401 89
imp 14402 89
imp 14396 14403
imp 14404 89
imp 1208 14405
imp 510 14406
all 14407
all 14408
imp 14409 14315
imp 14410 89
imp 14411 89
imp 14390 14412
imp 14413 89
spec 14375 5 1700
mp 14390 1700 1700
= 330 2587
imp 14417 89
all 14418
imp 14419 89
* 1264 252
s 14421
= 514 14422
imp 14423 89
all 14424
imp 14425 89
* 1 14422
+ 14427 512
= 395 14428
imp 14429 89
all 14430
imp 14431 89
imp 14432 89
imp 14426 14433
imp 14434 89
imp 7209 14435
imp 14420 14436
* 256 395
s 14438
= 1512 14439
imp 14440 89
all 14441
imp 14442 89
* 1 14439
+ 14444 1510
= 309 14445
imp 14446 89
all 14447
imp 14448 89
imp 14449 89
imp 14443 14450
imp 14451 89
imp 1084 14452
imp 3247 14453
all 14454
spec 14455 5 1700
spec 14437 1 14456
= 2222 2476
imp 14458 89
all 14459
imp 14460 89
imp 7445 1734
imp 7717 14462
spec 2110 395 2111
spec 14463 748 14464
mp 510 14465 1700
spec 102 395 1700
mp 14461 14466 14467
mp 4384 14457 14468
mp 1208 14469 1700
intro 14470
intro 14471
gen 14472
gen 14473
mp 14409 1700 14474
mp 14314 14475 1700
intro 14476
mp 14411 14416 14477
intro 14478
mp 14414 14415 14479
intro 14480
mp 14377 14378 14481
intro 14482
mp 5052 1700 14483
* 4388 17
s 14485
= 693 14486
imp 14487 89
all 14488
imp 14489 89
* 1 14486
+ 14491 691
= 112 14492
imp 14493 89
all 14494
imp 14495 89
imp 14496 89
imp 14490 14497
imp 14498 89
= 563 14486
imp 14500 89
all 14501
imp 14502 89
+ 14491 127
= 112 14504
imp 14505 89
all 14506
imp 14507 89
imp 14508 89
imp 14503 14509
imp 14510 89
* 3211 112
s 14512
= 1557 14513
imp 14514 89
all 14515
imp 14516 89
* 1 14513
+ 14518 252
= 127 14519
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
imp 14517 14524
imp 14525 89
= 7 14513
imp 14527 89
all 14528
imp 14529 89
+ 14518 5
= 127 14531
imp 14532 89
all 14533
imp 14534 89
imp 14535 89
imp 14530 14536
imp 14537 89
imp 14538 5162
imp 14526 14539
* 3254 127
s 14541
= 169 14542
imp 14543 89
all 14544
imp 14545 89
* 1 14542
+ 14547 17
= 252 14548
imp 14549 89
all 14550
imp 14551 89
imp 14552 89
imp 14546 14553
imp 14554 89
= 7 14542
imp 14556 89
all 14557
imp 14558 89
+ 14547 5
= 252 14560
imp 14561 89
all 14562
imp 14563 89
imp 14564 89
imp 14559 14565
imp 14566 89
imp 14567 104
imp 14555 14568
all 14569
imp 7209 104
imp 7197 14571
all 14572
all 14573
= 309 664
imp 14575 89
all 14576
imp 14577 89
imp 14578 89
imp 662 14579
imp 14580 89
= 309 676
imp 14582 89
all 14583
imp 14584 89
imp 14585 89
imp 675 14586
imp 14587 89
imp 14588 104
imp 14581 14589
all 14590
all 14591
all 14592
spec 689 17 1700
spec 14593 5 14594
spec 14574 420 14595
spec 14570 112 14596
spec 14540 3185 14597
mp 14511 14598 1700
= 1557 531
imp 14600 89
all 14601
imp 14602 89
= 2185 748
imp 14604 89
all 14605
imp 14606 89
* 748 112
s 14608
= 7 14609
imp 14610 89
all 14611
imp 14612 89
* 1 14609
+ 14614 5
= 127 14615
imp 14616 89
all 14617
imp 14618 89
imp 14619 89
imp 14613 14620
imp 14621 89
= 312 14513
imp 14623 89
all 14624
imp 14625 89
+ 14518 310
= 127 14627
imp 14628 89
all 14629
imp 14630 89
imp 14631 89
imp 14626 14632
imp 14633 89
imp 14622 14634
imp 14607 14635
imp 4384 14406
all 14637
spec 14638 127 1700
spec 14636 1 14639
spec 92 420 1700
mp 14603 14640 14641
mp 14314 14642 1700
mp 14499 14599 14643
mp 14294 14484 14644
intro 14645
mp 14297 14331 14646
intro 14647
mp 14330 1700 14648
intro 14649
gen 14650
mp 14316 14323 14651
intro 14652
dne 14653
intro 14654
mp 771 1700 1700
intro 14656
intro 14657
mp 773 1700 14658
intro 14659
dne 14660
mp 771 14655 14661
intro 14662
mp 755 1700 1700
intro 14664
intro 14665
mp 773 1700 14666
intro 14667
dne 14668
mp 755 14663 14669
intro 14670
mp 774 1700 1700
intro 14672
intro 14673
mp 776 1700 14674
intro 14675
dne 14676
mp 774 14671 14677
intro 14678
mp 776 1700 7099
intro 14680
dne 14681
mp 232 14679 14682
intro 14683
mp 777 14684 1700
mp 14300 1700 14685
intro 14686
gen 14687
mp 779 1700 14688
intro 14689
dne 14690
mp 14293 1700 14691
intro 14692
gen 14693
mp 782 1700 14694
intro 14695
dne 14696
intro 14697
gen 14698
gen 14699
gen 14700
mp 809 14292 14701
intro 14702
imp 651 89
all 14704
+ 1032 5
= 14706 17
imp 14707 89
all 14708
imp 14709 89
imp 14710 89
imp 675 14711
imp 14712 89
imp 14713 89
all 14714
imp 14715 89
* 193 5
spec 735 14717 1700
spec 14716 17 14718
imp 683 89
all 14720
imp 14721 89
spec 14720 1 1700
= 14706 252
imp 14724 89
all 14725
imp 14726 89
imp 14727 89
imp 675 14728
imp 14729 89
imp 14730 683
* 958 1
+ 14732 5
= 14733 395
imp 14734 89
all 14735
imp 14736 89
imp 14737 89
imp 6260 14738
imp 14739 89
imp 14740 6269
all 14741
= 644 309
imp 14743 89
all 14744
imp 14745 89
imp 14746 89
imp 242 14747
imp 14748 89
= 309 244
imp 14750 89
all 14751
imp 14752 89
imp 14753 89
imp 242 14754
imp 14755 89
imp 14749 14756
all 14757
all 14758
spec 740 112 1700
spec 14759 17 14760
spec 14742 5 14761
spec 14731 1 14762
mp 651 14763 1700
mp 251 14723 14764
intro 14765
mp 14722 1700 14766
intro 14767
gen 14768
mp 14705 14719 14769
intro 14770
dne 14771
gen 14772
gen 14773
gen 14774
mp 747 14703 14775
intro 14776
mp 242 1700 1700
intro 14778
intro 14779
mp 650 1700 14780
intro 14781
dne 14782
mp 242 1700 14783
mp 648 1700 1700
intro 14785
intro 14786
mp 650 1700 14787
intro 14788
dne 14789
spec 666 1 1700
= 252 1
+ 8631 17
= 14793 42
= 1032 663
spec 66 238 1700
spec 14795 1 14796
refl 644
law 14798
subst 14794 643 243 14797 14799
= 1 14793
subst 14801 644 127 1700 14799
subst 14792 644 244 14800 14802
mp 245 14791 14803
intro 14804
mp 668 1700 14805
intro 14806
gen 14807
mp 647 14790 14808
intro 14809
dne 14810
mp 248 14784 14811
intro 14812
intro 14813
gen 14814
gen 14815
gen 14816
gen 14817
mp 741 14777 14818
intro 14819
= 629 168
imp 14821 89
all 14822
imp 14823 89
imp 14824 89
imp 628 14825
imp 14826 89
imp 14827 89
all 14828
imp 14829 89
imp 734 14830
all 14831
= 7 168
imp 14833 89
all 14834
imp 14835 89
+ 12551 5
= 14837 0
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
imp 14836 14842
imp 14843 89
imp 14844 89
all 14845
imp 14846 89
ind 734
+ 58 0
= 14849 0
imp 14850 89
all 14851
imp 14852 89
imp 14853 89
imp 483 14854
imp 14855 89
spec 14845 0 1700
* 193 0
+ 14858 0
= 14859 0
spec 14851 0 1700
* 6 0
+ 14862 0
= 14863 1
mul0 193
law 14865
add0 14858
law 14867
subst 14864 14858 0 14866 14868
mp 14860 14861 14869
intro 14870
mp 14853 13375 14871
intro 14872
mp 14856 14857 14873
intro 14874
mp 14847 14848 14875
+ 600 5
= 14877 329
imp 14878 89
all 14879
imp 14880 89
imp 14881 89
imp 10844 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
mp 728 1700 1700
intro 14888
intro 14889
mp 730 1700 14890
intro 14891
dne 14892
+ 11958 5
= 14894 420
imp 14895 89
all 14896
imp 14897 89
imp 14898 89
imp 10931 14899
imp 14900 89
imp 14901 89
all 14902
imp 14903 89
= 6 329
imp 14905 89
= 6500 420
imp 14907 89
all 14908
imp 14909 89
+ 600 168
= 14911 329
imp 14912 89
all 14913
imp 14914 89
imp 14915 89
imp 14910 14916
imp 14917 89
spec 14902 6 1700
imp 11781 89
= 1265 5
imp 14921 89
all 14922
imp 14923 89
imp 14920 14924
imp 1734 14925
spec 210 6 1700
spec 14926 329 14927
mp 7881 14928 1700
mp 14906 14929 1700
mp 14910 1700 14930
+ 616 6
= 14932 168
spec 14913 1 1700
+ 421 168
= 14935 1
s 629
+ 421 17
s 14938
= 14939 193
refl 14937
law 14941
subst 14940 629 17 1700 14942
addS 616 5
law 14944
subst 14936 14937 168 14943 14945
mp 14933 14934 14946
intro 14947
mp 14915 14931 14948
intro 14949
mp 14918 14919 14950
intro 14951
mp 14904 1700 14952
intro 14953
+ 600 0
= 14955 329
imp 14956 89
all 14957
imp 14958 89
imp 14959 89
imp 8751 14960
imp 14961 89
spec 14902 0 1700
spec 483 112 1700
mp 8751 1700 14964
* 329 193
+ 14966 0
= 14967 168
spec 14957 193 1700
* 420 6
+ 14970 0
= 14971 1
+ 616 329
+ 421 420
= 14974 1
+ 64 1
+ 64 168
= 14976 14977
= 1 420
subst 13434 6 329 1700 13665
refl 329
law 14981
subst 14979 329 6 14980 14982
+ 58 6
refl 14984
law 14985
subst 14978 6 329 14983 14986
subst 14975 14932 168 14946 14987
mulS 329 1
law 14989
add0 14966
law 14991
subst 14972 14966 14973 14990 14992
subst 14972 14973 168 14988 14993
mp 14968 14969 14994
intro 14995
mp 14959 14965 14996
intro 14997
mp 14962 14963 14998
intro 14999
mp 14904 1700 15000
intro 15001
mp 14906 14954 15002
intro 15003
dne 15004
mp 14904 1700 15005
intro 15006
gen 15007
mp 727 14893 15008
intro 15009
dne 15010
intro 15011
mp 628 1700 1700
intro 15013
intro 15014
mp 730 1700 15015
intro 15016
dne 15017
mp 628 15012 15018
mp 14887 1700 15019
intro 15020
gen 15021
mp 733 1700 15022
intro 15023
dne 15024
intro 15025
gen 15026
mp 14832 14876 15027
gen 15028
mp 736 14820 15029
intro 15030
= 5 51
= 17 51
= 563 6461
imp 15034 89
all 15035
imp 15036 89
+ 6466 127
= 112 15038
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
imp 15037 15043
imp 15044 89
= 112 1
imp 6474 15046
imp 15045 15047
= 169 6423
imp 15049 89
all 15050
imp 15051 89
+ 6428 17
= 127 15053
imp 15054 89
all 15055
imp 15056 89
imp 15057 89
imp 15052 15058
imp 15059 89
= 7 6423
imp 15061 89
all 15062
imp 15063 89
+ 6428 5
= 127 15065
imp 15066 89
all 15067
imp 15068 89
imp 15069 89
imp 15064 15070
imp 15071 89
imp 15072 104
imp 15060 15073
all 15074
= 395 664
imp 15076 89
all 15077
imp 15078 89
imp 15079 89
imp 662 15080
imp 15081 89
= 395 676
imp 15083 89
all 15084
imp 15085 89
imp 15086 89
imp 675 15087
imp 15088 89
imp 15089 104
imp 15082 15090
all 15091
all 15092
all 15093
spec 689 5 1700
spec 15094 1 15095
spec 687 0 15096
spec 15075 17 15097
spec 15048 51 15098
mp 342 15099 1700
mp 232 15100 1700
intro 15101
mp 342 1700 1700
intro 15103
intro 15104
mp 710 1700 15105
intro 15106
dne 15107
mp 342 15102 15108
intro 15109
mp 709 1700 1700
intro 15111
intro 15112
mp 710 1700 15113
intro 15114
dne 15115
mp 709 15110 15116
intro 15117
mp 711 1700 1700
intro 15119
intro 15120
mp 713 1700 15121
intro 15122
dne 15123
mp 711 15118 15124
intro 15125
mp 713 1700 7099
intro 15127
dne 15128
mp 232 15126 15129
intro 15130
mp 714 15131 1700
mp 15033 1700 15132
intro 15133
gen 15134
mp 716 1700 15135
intro 15136
dne 15137
mp 15032 1700 15138
intro 15139
gen 15140
mp 719 1700 15141
intro 15142
dne 15143
intro 15144
gen 15145
gen 15146
mp 724 15031 15147
intro 15148
+ 1032 17
= 15150 252
imp 15151 89
all 15152
imp 15153 89
imp 15154 89
imp 662 15155
imp 15156 89
+ 8804 112
= 15158 395
imp 15159 89
all 15160
imp 15161 89
imp 15162 89
imp 8612 15163
imp 15164 89
= 7 7976
imp 15166 89
all 15167
imp 15168 89
+ 8804 5
= 15170 395
imp 15171 89
all 15172
imp 15173 89
imp 15174 89
imp 15169 15175
imp 15176 89
imp 15177 2390
imp 15165 15178
+ 8816 17
= 15180 309
imp 15181 89
all 15182
imp 15183 89
imp 15184 89
imp 8011 15185
imp 15186 89
= 7 8007
imp 15188 89
all 15189
imp 15190 89
+ 8816 5
= 15192 309
imp 15193 89
all 15194
imp 15195 89
imp 15196 89
imp 15191 15197
imp 15198 89
imp 15199 104
imp 15187 15200
all 15201
= 617 400
imp 15203 89
all 15204
imp 15205 89
imp 15206 89
imp 615 15207
imp 15208 89
= 629 400
imp 15210 89
all 15211
imp 15212 89
imp 15213 89
imp 628 15214
imp 15215 89
imp 15216 104
imp 15209 15217
all 15218
all 15219
spec 641 127 1700
spec 15220 237 15221
spec 15202 5 15222
spec 15179 1 15223
+ 7981 5
= 395 15225
imp 15226 89
all 15227
imp 15228 89
imp 15229 89
imp 15169 15230
imp 15231 89
imp 15232 15177
+ 8838 5
= 15234 309
imp 15235 89
all 15236
imp 15237 89
imp 15238 89
imp 1075 15239
imp 15240 89
imp 1084 15241
all 15242
= 400 244
imp 15244 89
all 15245
imp 15246 89
imp 15247 89
imp 242 15248
imp 15249 89
= 644 400
imp 15251 89
all 15252
imp 15253 89
imp 15254 89
imp 242 15255
imp 15256 89
imp 15250 15257
all 15258
all 15259
spec 655 127 1700
spec 15260 112 15261
spec 15243 17 15262
spec 15233 5 15263
mp 671 15264 1700
mp 15157 15224 15265
spec 15233 1 15263
mp 683 15267 1700
mp 14730 15266 15268
intro 15269
intro 15270
gen 15271
gen 15272
gen 15273
gen 15274
gen 15275
mp 690 15149 15276
intro 15277
mp 250 1700 14780
intro 15279
dne 15280
mp 242 1700 15281
spec 15152 1 1700
= 14793 1
subst 15284 244 127 8553 14800
mp 645 15283 15285
intro 15286
mp 15154 1700 15287
intro 15288
gen 15289
mp 247 8543 15290
intro 15291
dne 15292
mp 648 15282 15293
intro 15294
intro 15295
gen 15296
gen 15297
gen 15298
gen 15299
mp 656 15278 15300
intro 15301
imp 602 89
all 15303
= 598 14938
= 9184 4648
= 127 112
imp 15306 15307
= 4627 13
= 252 5
imp 15309 15310
all 15311
spec 46 112 1700
spec 15312 17 15313
spec 15308 421 15314
+ 12419 127
= 15316 1
= 395 1
+ 11958 112
+ 12419 112
= 15319 15320
= 330 531
imp 15322 89
all 15323
imp 15324 89
= 563 748
imp 15326 89
all 15327
imp 15328 89
+ 532 112
= 15330 395
+ 11958 127
= 15332 395
imp 15333 204
imp 15331 15334
imp 15329 15335
= 1557 2476
imp 15337 89
all 15338
imp 15339 89
+ 1449 127
= 15341 309
* 748 1
+ 15343 252
= 15344 309
imp 15345 204
imp 15342 15346
imp 15340 15347
all 15348
= 2185 2587
imp 15350 89
all 15351
imp 15352 89
+ 2477 252
= 15354 400
* 2476 1
+ 15356 17
= 15357 400
imp 15358 204
imp 15355 15359
imp 15353 15360
all 15361
all 15362
= 563 3243
imp 15364 89
all 15365
imp 15366 89
+ 2823 112
= 15368 511
* 2587 1
+ 15370 17
= 15371 511
imp 15372 204
imp 15369 15373
imp 15367 15374
all 15375
all 15376
all 15377
= 598 1509
= 601 1509
imp 15380 204
imp 15379 15381
imp 597 15382
all 15383
all 15384
all 15385
all 15386
spec 610 252 1700
spec 15387 127 15388
spec 15378 17 15389
spec 15363 112 15390
spec 15349 1 15391
spec 15336 5 15392
mp 15325 15393 1700
mp 602 15394 1700
mp 599 15395 1700
mp 108 2394 15396
= 1557 748
imp 15398 89
all 15399
imp 15400 89
= 15316 395
= 15319 395
imp 15403 451
imp 15402 15404
imp 15401 15405
= 2185 2476
imp 15407 89
all 15408
imp 15409 89
+ 1449 252
= 15411 309
+ 15343 127
= 15413 309
imp 15414 204
imp 15412 15415
imp 15410 15416
all 15417
= 2508 2587
imp 15419 89
all 15420
imp 15421 89
+ 2477 395
= 15423 400
imp 15424 15359
imp 15422 15425
all 15426
all 15427
spec 15378 112 15389
spec 15428 17 15429
spec 15418 5 15430
spec 15406 1 15431
mp 597 15432 1700
mp 599 15433 1700
mp 602 15434 1700
mp 204 15397 15435
subst 4535 5 1 15436 4537
subst 1748 1 5 15437 1984
refl 14938
law 15439
subst 15321 5 1 15438 15440
= 1 15330
refl 601
law 15443
subst 15442 601 252 1700 15444
subst 15318 601 14938 15441 15445
subst 15317 252 14938 15446 1700
mp 15305 15315 15447
mp 5161 1700 15448
intro 15449
gen 15450
mp 15304 1700 15451
intro 15452
dne 15453
mp 37 1700 15454
intro 15455
gen 15456
mp 620 1700 15457
intro 15458
dne 15459
intro 15460
mp 633 1700 1700
intro 15462
intro 15463
mp 635 1700 15464
intro 15465
dne 15466
mp 633 15461 15467
intro 15468
mp 635 1700 15015
intro 15470
dne 15471
mp 628 15469 15472
intro 15473
mp 636 15474 1700
intro 15475
mp 621 1700 1700
intro 15477
intro 15478
mp 623 1700 15479
intro 15480
dne 15481
mp 621 15476 15482
intro 15483
mp 615 1700 1700
intro 15485
intro 15486
mp 623 1700 15487
intro 15488
dne 15489
mp 615 15484 15490
intro 15491
mp 624 15492 1700
intro 15493
intro 15494
gen 15495
gen 15496
gen 15497
gen 15498
mp 642 15302 15499
intro 15500
s 15316
+ 15502 1
= 15503 15316
imp 15504 89
all 15505
imp 15506 89
spec 181 598 1700
+ 15330 1
= 15509 15316
imp 15510 89
all 15511
imp 15512 89
= 15503 15330
imp 15514 89
all 15515
imp 15516 89
+ 14608 252
s 15518
+ 15519 1
+ 14138 127
= 15520 15521
imp 15522 89
all 15523
imp 15524 89
+ 15521 1
= 15526 5
imp 15527 89
all 15528
imp 15529 89
= 15520 5
imp 15531 89
all 15532
imp 15533 89
imp 15530 15534
imp 15525 15535
* 2476 127
+ 15537 395
s 15538
+ 15539 1
= 15540 17
imp 15541 89
all 15542
imp 15543 89
= 15540 5
imp 15545 89
all 15546
imp 15547 89
imp 108 15548
imp 15544 15549
all 15550
s 598
spec 125 15552 1700
spec 15551 601 15553
spec 15536 598 15554
+ 12419 531
+ 15556 1
= 15557 15330
imp 15558 89
all 15559
imp 15560 89
= 15503 15556
imp 15562 89
all 15563
imp 15564 89
+ 14608 748
= 15520 15566
imp 15567 89
all 15568
imp 15569 89
+ 15566 1
= 15571 5
imp 15572 89
all 15573
imp 15574 89
imp 15575 15534
imp 15570 15576
spec 15551 14974 15553
spec 15577 601 15578
+ 12419 420
+ 15580 1
= 15581 15556
imp 15582 89
all 15583
imp 15584 89
= 15503 15580
imp 15586 89
all 15587
imp 15588 89
+ 14608 531
= 15520 15590
imp 15591 89
all 15592
imp 15593 89
+ 15590 1
= 15595 5
imp 15596 89
all 15597
imp 15598 89
imp 15599 15534
imp 15594 15600
+ 421 329
spec 15551 15602 15553
spec 15601 14974 15603
= 15552 15602
= 15502 1
imp 15606 15534
spec 110 15552 1700
spec 15607 15602 15608
= 1 15580
addS 421 112
law 15611
refl 15602
law 15613
subst 15610 15602 15552 15612 15614
mp 15605 15609 15615
mp 15589 15604 15616
+ 12419 1
= 15618 12419
imp 15619 89
all 15620
imp 15621 89
+ 14608 1
= 15623 14608
imp 15624 89
all 15625
imp 15626 89
+ 14608 5
= 15595 15628
imp 15629 89
all 15630
imp 15631 89
imp 2210 15632
imp 15627 15633
+ 15537 1
= 15635 15537
imp 15636 89
all 15637
imp 15638 89
+ 15537 17
+ 15640 1
+ 15537 5
= 15641 15642
imp 15643 89
all 15644
imp 15645 89
imp 108 15646
imp 15639 15647
all 15648
+ 6960 1
= 15650 112
imp 15651 89
all 15652
imp 15653 89
+ 6960 17
+ 15655 1
= 15656 135
imp 15657 89
all 15658
imp 15659 89
imp 108 15660
imp 15654 15661
all 15662
all 15663
spec 144 421 1700
spec 15664 421 15665
spec 15649 329 15666
spec 15634 420 15667
spec 92 421 1700
mp 15622 15668 15669
mp 597 15670 1700
mp 15585 15617 15671
mp 15565 15579 15672
+ 532 1
= 15674 15330
imp 15675 89
all 15676
imp 15677 89
= 15557 532
imp 15679 89
all 15680
imp 15681 89
= 15571 14138
imp 15683 89
all 15684
imp 15685 89
= 14139 5
imp 15687 89
all 15688
imp 15689 89
imp 15690 15575
imp 15686 15691
+ 15537 2476
+ 15693 1
= 15694 17
imp 15695 89
all 15696
imp 15697 89
= 15694 5
imp 15699 89
all 15700
imp 15701 89
imp 108 15702
imp 15698 15703
all 15704
spec 125 14974 1700
spec 15705 600 15706
spec 15692 601 15707
* 531 168
+ 15709 1
= 15710 532
imp 15711 89
all 15712
imp 15713 89
= 15557 15709
imp 15715 89
all 15716
imp 15717 89
* 748 329
= 15571 15719
imp 15720 89
all 15721
imp 15722 89
+ 15719 1
= 15724 5
imp 15725 89
all 15726
imp 15727 89
imp 15728 15575
imp 15723 15729
spec 15705 14970 15706
spec 15730 600 15731
= 14974 14970
= 15556 1
imp 15734 15575
spec 110 14974 1700
spec 15735 14970 15736
= 1 15709
mulS 420 5
law 15739
refl 14970
law 15741
subst 15738 14970 14974 15740 15742
mp 15733 15737 15743
mp 15718 15732 15744
= 15724 1449
imp 15746 89
all 15747
imp 15748 89
imp 1734 15749
imp 14607 15750
= 2508 2476
imp 15752 89
all 15753
imp 15754 89
= 14148 2477
imp 15756 89
all 15757
imp 15758 89
imp 108 15759
imp 15755 15760
all 15761
= 2588 112
imp 15763 89
all 15764
imp 15765 89
* 2587 17
+ 15767 1
= 15768 148
imp 15769 89
all 15770
imp 15771 89
imp 108 15772
imp 15766 15773
all 15774
all 15775
spec 157 420 1700
spec 15776 420 15777
spec 15762 6 15778
spec 15751 1 15779
mp 14603 15780 14641
mp 186 15781 1700
mp 15714 15745 15782
mp 15682 15708 15783
= 601 601
spec 15676 17 1700
mp 15785 15786 15444
intro 15787
mp 15678 15784 15788
mp 15561 15673 15789
mp 15517 15555 15790
= 601 598
= 15330 1
imp 15793 15530
spec 110 601 1700
spec 15794 598 15795
= 1 15316
refl 598
law 15798
subst 15797 598 252 1700 15799
subst 15793 252 598 15800 1700
mp 15792 15796 15801
mp 15513 15791 15802
mp 15507 15508 15803
intro 15804
imp 204 89
spec 485 5 2091
mp 15806 15807 1700
mp 186 15805 15808
intro 15809
dne 15810
intro 15811
intro 15812
intro 15813
gen 15814
gen 15815
gen 15816
gen 15817
gen 15818
gen 15819
mp 611 15501 15820
intro 15821
imp 2931 1253
imp 1500 15823
spec 5547 112 5548
spec 15824 51 15825
mp 495 15826 1700
mp 503 15827 1700
mp 5541 5542 15828
intro 15829
dne 15830
intro 15831
mp 504 1700 15832
= 113 0
imp 15834 89
all 15835
imp 15836 89
spec 2295 0 2300
mp 499 15838 1700
imp 15046 1117
spec 110 17 1700
spec 15840 0 15841
mp 505 15842 1700
mp 15837 15839 15843
mp 1302 5569 15844
intro 15845
dne 15846
intro 15847
mp 506 1700 15848
spec 574 1 1700
mp 456 7937 1700
intro 15851
mp 459 6175 15852
intro 15853
mp 462 15850 15854
intro 15855
intro 15856
intro 15857
mp 578 15849 15858
intro 15859
mp 581 15833 15860
intro 15861
intro 15862
intro 15863
intro 15864
intro 15865
intro 15866
gen 15867
gen 15868
gen 15869
gen 15870
mp 593 15822 15871
intro 15872
mp 186 1700 15808
intro 15874
dne 15875
intro 15876
gen 15877
gen 15878
mp 491 15873 15879
intro 15880
imp 1748 89
spec 209 5 11049
imp 912 451
spec 206 5 1700
spec 15884 1 15885
mp 200 15886 1700
mp 204 15883 15887
spec 13564 1 13565
subst 1748 1 5 1700 1984
mp 104 15889 15890
mp 108 1700 15891
intro 15892
mp 15882 15888 15893
intro 15894
gen 15895
gen 15896
mp 487 15881 15897
intro 15898
imp 97 483
spec 175 0 1700
spec 15900 1 15901
mp 97 15902 5407
gen 15903
mp 484 15899 15904
intro 15905
mp 470 1700 1700
intro 15907
intro 15908
mp 472 1700 15909
intro 15910
dne 15911
mp 467 1700 1700
intro 15913
intro 15914
mp 469 15912 15915
intro 15916
dne 15917
mp 383 15918 1700
mp 387 15919 1700
intro 15920
intro 15921
intro 15922
gen 15923
gen 15924
gen 15925
mp 479 15906 15926
intro 15927
imp 709 276
imp 15929 89
imp 15930 89
imp 232 15931
imp 15932 89
imp 15933 89
all 15934
imp 15935 89
imp 15936 89
all 15937
imp 15938 89
= 7 6460
imp 15940 89
all 15941
imp 15942 89
imp 15943 89
imp 308 15944
imp 15945 89
imp 15946 89
imp 15939 15947
imp 15948 89
spec 366 51 1700
spec 287 5 1700
mp 15939 1700 15951
= 1 6460
refl 218
law 15954
subst 15953 218 5 10639 15955
subst 186 5 218 15956 1700
mp 15943 7836 15957
intro 15958
mp 15946 15952 15959
intro 15960
mp 15949 15950 15961
intro 15962
intro 15963
intro 15964
mp 370 5537 15965
intro 15966
mp 373 5536 15967
intro 15968
intro 15969
gen 15970
gen 15971
mp 379 15928 15972
intro 15973
= 51 225
imp 15975 89
all 15976
imp 15977 89
imp 15978 89
imp 223 15979
imp 15980 89
= 51 244
imp 15982 89
all 15983
imp 15984 89
imp 15985 89
imp 242 15986
imp 15987 89
s 452
+ 15989 1
= 15990 258
imp 15991 89
all 15992
imp 15993 89
+ 263 452
= 51 15995
imp 15996 89
all 15997
imp 15998 89
imp 15999 89
imp 15994 16000
imp 16001 89
imp 15988 16002
imp 236 16003
all 16004
all 16005
imp 15981 89
imp 16006 16007
imp 16008 89
imp 16009 89
imp 15981 16010
imp 16011 89
imp 16012 89
all 16013
imp 16014 89
spec 285 51 1700
s 11343
= 217 16017
imp 16018 89
all 16019
imp 16020 89
* 1 16017
+ 16022 51
= 51 16023
imp 16024 89
all 16025
imp 16026 89
imp 16027 89
imp 16021 16028
imp 16029 89
* 168 51
s 16031
= 7 16032
imp 16033 89
all 16034
imp 16035 89
* 1 16032
+ 16037 5
= 51 16038
imp 16039 89
all 16040
imp 16041 89
imp 16042 89
imp 16036 16043
imp 16044 89
+ 13992 1
* 256 51
s 16047
= 16046 16048
imp 16049 89
all 16050
imp 16051 89
* 1 16048
+ 16053 355
= 51 16054
imp 16055 89
all 16056
imp 16057 89
imp 16058 89
imp 16052 16059
imp 16060 89
imp 16045 16061
imp 236 16062
all 16063
all 16064
imp 16030 89
imp 16065 16066
imp 16067 89
imp 16068 89
imp 16030 16069
imp 16070 89
spec 16013 51 1700
+ 216 0
= 16073 16017
spec 16019 0 1700
= 16073 1
+ 51 51
= 1 16017
= 16017 1
= 1 16077
= 16077 1
+ 51 0
s 16082
= 16083 193
add0 51
law 16085
refl 16083
law 16087
subst 16084 16082 51 16086 16088
addS 51 0
law 16090
subst 16081 16083 216 16089 16091
refl 16077
law 16093
subst 16080 16077 216 16092 16094
= 16017 193
refl 16017
law 16097
subst 16096 11343 51 11358 16098
subst 16079 216 16077 16095 16099
subst 16078 16017 16077 16100 16098
+ 16077 0
add0 16077
law 16103
= 16073 11816
refl 16073
law 16106
subst 16105 216 16077 16095 16107
subst 16076 16102 16077 16104 16108
subst 16076 16077 16017 16101 16109
mp 16074 16075 16110
intro 16111
mp 16021 1700 16112
* 0 16017
+ 16114 51
= 51 16115
spec 16025 0 1700
= 1 16115
= 16115 1
+ 0 51
spec 3 51 1700
= 16115 11811
= 16114 1
* 0 16077
spec 49 16077 1700
= 16114 48
refl 16114
law 16127
subst 16126 16017 16077 16100 16128
subst 16123 16124 0 16125 16129
refl 16115
law 16131
subst 16122 16114 0 16130 16132
subst 16119 16120 51 16121 16133
subst 16118 16115 51 16134 16132
mp 16116 16117 16135
intro 16136
mp 16027 16113 16137
intro 16138
mp 16030 1700 16139
mp 16065 1700 7932
mp 16030 16141 16139
intro 16142
mp 16068 16140 16143
intro 16144
mp 16071 16072 16145
intro 16146
mp 16015 16016 16147
intro 16148
gen 16149
mp 288 15974 16150
intro 16151
spec 2110 1 2111
spec 10821 5 16153
spec 6783 1 6784
mp 108 16155 1700
mp 187 16156 1700
mp 186 16154 16157
mp 204 16158 1700
mp 2096 2097 16159
intro 16160
dne 16161
intro 16162
intro 16163
gen 16164
gen 16165
mp 215 16152 16166
intro 16167
spec 838 1 1700
+ 420 5
= 16170 1
= 1 133
refl 135
law 16173
subst 16172 135 17 1700 16174
subst 5165 17 135 16175 5173
= 16170 128
+ 51 4648
+ 112 193
+ 127 6
= 1 16180
= 16180 1
+ 127 9396
= 16183 1
+ 51 4701
= 16185 304
spec 9626 1 9627
refl 4680
law 16188
subst 16186 113 4648 16187 16189
+ 127 304
+ 51 128
= 16191 16192
spec 9638 51 9639
spec 16193 1 16194
subst 16184 4680 16178 16190 16195
= 16180 128
refl 16179
law 16198
subst 16197 193 304 11830 16199
subst 16182 4679 16178 16196 16200
subst 16181 16179 16178 16201 16199
+ 4621 1
+ 4677 5
= 16204 1
+ 4677 1
= 16206 16192
spec 11218 112 11219
spec 16207 1 16208
subst 16205 4680 16178 16190 16209
= 16170 13
refl 330
law 16212
subst 16211 329 4621 10226 16213
subst 16171 16203 16178 16210 16214
subst 16171 16178 16179 16202 16215
subst 16177 193 5 5457 16216
subst 16171 135 17 16176 16217
mp 1579 16169 16218
intro 16219
mp 840 1700 16220
intro 16221
gen 16222
mp 196 5450 16223
intro 16224
dne 16225
mp 1582 1700 16226
intro 16227
= 112 113
subst 16229 0 1 3733 4369
subst 15046 25 5 1700 16230
mp 37 1700 16231
intro 16232
dne 16233
mp 1582 1700 16234
intro 16235
mp 192 16228 16236
intro 16237
dne 16238
mp 1582 1700 16239
intro 16240
gen 16241
mp 107 1700 16242
intro 16243
dne 16244
intro 16245
intro 16246
gen 16247
gen 16248
mp 211 16168 16249
intro 16250
= 8 168
imp 16252 89
all 16253
imp 16254 89
imp 488 16255
all 16256
imp 206 16257
all 16258
imp 97 89
imp 16260 1306
all 16261
ind 206
mp 97 1700 5407
intro 16264
dne 16265
intro 16266
gen 16267
mp 16262 16263 16268
= 25 329
imp 16270 89
all 16271
imp 16272 89
spec 174 17 2317
imp 1991 562
spec 16275 1 1700
= 563 6
imp 16277 89
all 16278
imp 16279 89
imp 1117 16280
spec 175 17 1700
spec 16281 1 16282
mp 121 16283 1700
subst 1586 193 5 5457 16284
mp 1582 1700 16285
intro 16286
mp 912 16276 16287
mp 451 16274 16288
subst 5737 193 5 5457 16289
mp 16273 1700 16290
intro 16291
gen 16292
mp 196 5450 16293
intro 16294
dne 16295
mp 16255 1700 16296
intro 16297
spec 97 6 1700
subst 1263 0 1 3733 16299
mp 16255 1700 16300
intro 16301
mp 192 16298 16302
intro 16303
dne 16304
intro 16305
gen 16306
intro 16307
gen 16308
mp 16259 16269 16309
mp 207 16251 16310
intro 16311
= 193 0
imp 16313 89
= 6 193
imp 16315 89
all 16316
imp 16317 89
imp 16314 16318
imp 198 16319
all 16320
imp 297 89
= 0 193
imp 16323 89
all 16324
imp 16325 89
imp 16322 16326
ind 198
mp 297 1700 2921
intro 16329
dne 16330
intro 16331
mp 16327 16328 16332
= 193 193
spec 16316 1 1700
refl 193
law 16336
mp 16334 16335 16337
intro 16338
intro 16339
intro 16340
gen 16341
mp 16321 16333 16342
mp 199 16312 16343
intro 16344
mp 186 16154 1700
spec 110 1 1700
spec 109 5 16347
subst 4535 5 1 1700 4537
mp 1748 16348 16349
mp 204 16346 16350
mp 2096 2097 16351
intro 16352
intro 16353
gen 16354
gen 16355
mp 190 16345 16356
intro 16357
nz 1
law 16359
+ 5 193
= 16361 11786
+ 1 6
= 16363 11816
imp 16364 1254
+ 1 168
= 16366 13
= 168 5
imp 16367 16368
all 16369
spec 46 193 1700
spec 16370 0 16371
spec 16365 5 16372
+ 17 6
= 16374 1
= 1 4362
refl 11786
law 16377
subst 16376 11786 5 11790 16378
subst 11766 5 11786 16379 1700
+ 17 9396
= 16381 1
+ 17 304
= 16383 11775
spec 9480 51 9481
spec 16384 1 16385
subst 16382 10681 11763 11773 16386
= 16374 25
refl 16361
law 16389
subst 16388 193 304 11830 16390
subst 16375 10680 11763 16387 16391
subst 16375 11763 7 11805 16392
subst 16375 7 11786 16380 16393
mp 16362 16373 16394
mp 16313 16360 16395
mp 89 1700 16396
intro 16397
gen 16398
mp 179 1700 16399
intro 16400
dne 16401
intro 16402
gen 16403
mp 182 16358 16404
intro 16405
spec 13675 1 1700
+ 329 5
= 16408 193
= 1 135
refl 25
law 16411
subst 16410 25 5 1700 16412
subst 4535 5 25 16413 4537
= 16408 1
+ 51 42
s 25
s 135
= 1 16418
= 16418 1
+ 42 51
+ 5 112
+ 16422 51
= 16423 1
+ 1 4619
spec 10682 17 10684
+ 1 4647
+ 5 4652
= 16428 8
refl 16427
law 16430
subst 16429 4647 4619 4651 16431
+ 16422 1
= 16433 9478
spec 22 17 9180
spec 16434 51 16435
subst 16424 16427 16425 16432 16436
subst 16424 16425 16416 16426 16437
s 42
= 1 16423
+ 42 0
s 16441
+ 16422 0
s 16443
= 16444 193
add0 42
law 16446
refl 16442
law 16448
subst 16445 16441 42 16447 16449
addS 42 0
law 16451
subst 16424 16442 16439 16450 16452
refl 16421
law 16454
subst 16440 16421 16439 16453 16455
= 16418 193
spec 4649 1 4650
refl 16417
law 16459
subst 16457 25 42 16458 16460
subst 16420 16439 16421 16456 16461
subst 16420 16421 16416 16438 16462
subst 16419 16417 16416 16463 16460
+ 4621 5
= 16465 1
+ 51 135
= 16467 304
refl 11775
law 16469
subst 16468 25 42 16458 16470
= 16203 4680
spec 11218 17 11219
spec 16472 1 16473
subst 16466 11775 16416 16471 16474
= 16408 13
refl 169
law 16477
subst 16476 168 4619 4667 16478
subst 16415 11774 16416 16475 16479
subst 16415 16416 16417 16464 16480
subst 16409 25 5 16414 16481
mp 170 16407 16482
intro 16483
mp 13677 1700 16484
intro 16485
gen 16486
mp 107 1700 16487
intro 16488
dne 16489
intro 16490
gen 16491
gen 16492
mp 176 16406 16493
intro 16494
spec 130 1 1700
+ 113 5
= 16497 18
= 4702 113
= 4701 112
imp 16499 16500
= 7361 8
= 7360 5
imp 16502 16503
all 16504
spec 40 113 1700
spec 16505 17 16506
spec 16501 5 16507
+ 4701 17
= 16509 1
+ 1 16422
+ 133 5
= 1 16512
= 16512 1
+ 4614 5
= 16515 1
+ 5 4648
spec 32 112 9496
+ 17 4701
= 16519 25
refl 9478
law 16521
subst 16520 113 4648 16187 16522
+ 4614 1
+ 17 128
= 16524 16525
spec 9138 112 9139
spec 16526 1 16527
subst 16516 9478 16517 16523 16528
subst 16516 16517 16511 16518 16529
= 16512 13
spec 9626 5 9627
refl 159
law 16533
subst 16531 135 16422 16532 16534
subst 16514 16433 16511 16530 16535
subst 16513 159 16511 16536 16534
+ 4648 5
+ 5 127
+ 16539 17
= 16540 1
+ 1 135
+ 5 133
= 16543 8
refl 16542
law 16545
subst 16544 135 16422 16532 16546
+ 16539 1
= 16548 4683
spec 22 112 9180
spec 16549 5 16550
subst 16541 16542 16511 16547 16551
= 16509 42
refl 16497
law 16554
subst 16553 113 4648 16187 16555
subst 16510 16538 16511 16552 16556
subst 16510 16511 159 16537 16557
subst 16510 159 18 1700 16558
mp 16498 16508 16559
mp 114 16496 16560
intro 16561
mp 132 1700 16562
intro 16563
gen 16564
mp 162 1700 16565
intro 16566
dne 16567
intro 16568
gen 16569
gen 16570
gen 16571
mp 167 16495 16572
intro 16573
= 14062 146
imp 16575 89
all 16576
imp 16577 89
= 14074 1403
imp 16579 89
all 16580
imp 16581 89
+ 355 3755
+ 1403 16583
= 16584 146
spec 16580 16583 1700
+ 6295 64
+ 4461 16587
= 16588 798
= 1 9026
refl 1037
law 16591
subst 16590 1037 127 1700 16592
subst 8550 127 1037 16593 8552
* 9026 5
+ 6295 16595
+ 4461 16596
* 9026 1
= 16597 16598
= 1 4701
refl 113
law 16601
subst 16600 113 17 1700 16602
subst 5165 17 113 16603 5173
= 16597 1
+ 355 1219
+ 3185 16606
+ 64 16607
* 1037 113
* 9026 4701
= 1 16610
= 16610 1
+ 5 252
* 16613 4648
+ 17 395
* 16615 16539
= 16616 1
+ 64 355
+ 3185 1219
+ 16618 16619
+ 1307 6295
+ 691 6203
+ 16621 16622
= 16623 1
+ 355 16619
+ 64 16625
+ 6295 16622
+ 1307 16627
= 16628 9889
+ 6295 3161
+ 691 11203
= 16630 16631
spec 12238 3185 12239
spec 16632 1219 16633
refl 16626
law 16635
subst 16629 16625 16607 16634 16636
+ 16621 1
+ 1307 11203
= 16638 16639
spec 9999 355 10000
spec 16640 16619 16641
subst 16624 16626 16608 16637 16642
* 5 4648
* 252 4648
+ 16644 16645
* 17 16539
* 395 16539
+ 16647 16648
= 16649 1
+ 16618 16645
+ 16621 16648
= 16652 16638
= 16648 1
+ 3760 1403
+ 9703 4461
= 16656 1
+ 3185 1403
+ 691 4461
= 16659 3161
spec 9710 112 9711
refl 16658
law 16662
subst 16660 1403 1219 16661 16663
+ 1 4461
= 16656 16665
refl 16655
law 16667
subst 16666 3760 3185 9712 16668
subst 16657 16658 16619 16664 16669
* 395 8
+ 9703 9709
= 16671 16672
* 309 8
* 309 5
+ 16675 12382
= 16674 16676
all 16677
spec 74 252 1700
spec 16678 1 16679
spec 16673 112 16680
subst 16654 16655 16619 16670 16681
refl 16651
law 16683
subst 16653 16645 16619 16682 16684
+ 1 16648
= 16649 16686
= 16647 1
+ 59 355
+ 69 6295
= 16690 12075
refl 16689
law 16692
subst 16691 59 64 11263 16693
spec 9249 1 9250
spec 72 112 16695
subst 16688 16689 16618 16694 16696
refl 16646
law 16698
subst 16687 16644 16618 16697 16699
subst 16650 16651 16620 16685 16700
* 16615 1
+ 70 9709
= 16702 16703
* 135 1
+ 882 59
= 16705 16706
all 16707
spec 80 5 1700
spec 16708 252 16709
spec 16704 4648 16710
subst 16617 16646 16620 16701 16711
subst 16617 16620 16608 16643 16712
* 16613 113
* 16615 4701
= 16715 16702
refl 16714
law 16717
subst 16716 113 4648 16187 16718
* 1 4701
= 16610 16720
spec 9341 5 9342
refl 16609
law 16723
subst 16721 1037 16613 16722 16724
subst 16612 16714 16614 16719 16725
subst 16612 16614 16608 16713 16726
subst 16611 16609 16608 16727 16724
+ 3185 355
+ 64 16729
+ 1219 16730
+ 691 6295
+ 1307 16732
+ 6203 16733
= 16734 1
+ 1219 16729
+ 64 16736
+ 6203 16732
+ 1307 16738
= 16739 9889
= 16738 1
+ 1219 355
+ 3185 16742
+ 6203 6295
+ 691 16744
= 16745 3161
+ 6203 1
+ 1 6203
= 16747 16748
spec 15 1219 1700
spec 16749 355 16750
refl 16743
law 16752
subst 16746 16742 16606 16751 16753
+ 6203 3161
+ 691 16747
= 16755 16756
+ 6230 8
+ 6230 1
+ 5 16759
= 16758 16760
all 16761
spec 34 1219 1700
spec 16762 3185 16763
spec 16757 355 16764
subst 16741 16743 16607 16754 16765
refl 16737
law 16767
subst 16740 16736 16607 16766 16768
+ 6203 9889
+ 1307 16747
= 16770 16771
spec 16762 64 16763
spec 16772 16729 16773
subst 16735 16737 16608 16769 16774
* 1037 1
+ 355 16776
+ 1219 16777
+ 6203 16596
= 16779 16747
= 16596 1
+ 64 3185
+ 355 16782
+ 1307 691
+ 6295 16784
= 16785 1
+ 355 3185
+ 64 16787
+ 6295 691
+ 1307 16789
= 16790 9889
spec 12076 3185 12077
refl 16788
law 16793
subst 16791 16787 16729 16792 16794
+ 6295 9889
= 16796 16639
spec 12238 64 12239
spec 16797 3185 16798
subst 16786 16788 16730 16795 16799
= 16596 11203
= 16595 1
* 16613 1
* 16615 5
= 16804 1
+ 59 3760
+ 69 9703
= 16807 1
+ 64 3760
+ 1307 9703
= 16810 9889
refl 16809
law 16812
subst 16811 3760 3185 9712 16813
= 16807 9716
refl 16806
law 16816
subst 16815 59 64 11263 16817
subst 16808 16809 16782 16814 16818
spec 16704 1 16710
subst 16805 16806 16782 16819 16820
= 16595 64
refl 16776
law 16823
subst 16822 1037 16613 16722 16824
subst 16802 16803 16782 16821 16825
refl 16777
law 16827
subst 16801 16776 16782 16826 16828
subst 16781 16783 16730 16800 16829
refl 16778
law 16831
subst 16780 16777 16730 16830 16832
+ 1 16596
= 16597 16834
+ 1403 16777
refl 16836
law 16837
subst 16835 1403 1219 16661 16838
subst 16605 16778 16731 16833 16839
subst 16605 16731 16608 16775 16840
subst 16605 16608 16609 16728 16841
subst 16599 113 17 16604 16842
subst 16589 1037 127 16594 16843
mp 16585 16586 16844
intro 16845
mp 16582 1700 16846
intro 16847
gen 16848
mp 116 1700 16849
intro 16850
dne 16851
mp 16578 1700 16852
intro 16853
gen 16854
mp 131 1700 16855
intro 16856
dne 16857
intro 16858
intro 16859
gen 16860
gen 16861
gen 16862
gen 16863
mp 158 16574 16864
intro 16865
+ 4611 1
= 16867 133
imp 16868 89
all 16869
imp 16870 89
+ 1406 1
= 16872 4611
imp 16873 89
all 16874
imp 16875 89
+ 4611 8
= 16877 133
spec 16874 8 1700
+ 1406 18
= 16880 4648
+ 9026 1
= 16880 16882
= 16880 1
+ 5 4674
+ 1 16885
+ 1037 113
+ 9026 4701
= 1 16888
= 16888 1
+ 16613 4648
+ 16615 16539
= 16892 1
+ 1 4674
+ 5 16894
spec 32 4674 9496
+ 252 4648
+ 5 16897
+ 395 16539
+ 17 16899
= 16900 25
= 16899 1
+ 1 4611
+ 5 1406
= 16904 8
spec 9341 112 9342
refl 16903
law 16907
subst 16905 4611 4674 16906 16908
+ 309 8
+ 5 2222
= 16910 16911
all 16912
spec 34 252 1700
spec 16913 1 16914
spec 4639 112 16915
subst 16902 16903 16894 16909 16916
refl 16898
law 16918
subst 16901 16897 16894 16917 16919
+ 16615 1
+ 17 1839
= 16921 16922
spec 9138 252 9139
spec 16923 4648 16924
subst 16893 16898 16895 16920 16925
subst 16893 16895 16886 16896 16926
+ 16613 113
+ 16615 4701
= 16929 16921
refl 16928
law 16931
subst 16930 113 4648 16187 16932
+ 1 4701
= 16888 16934
refl 16887
law 16936
subst 16935 1037 16613 16722 16937
subst 16890 16928 16891 16933 16938
subst 16890 16891 16886 16927 16939
subst 16889 16887 16886 16940 16937
+ 4674 13
+ 127 395
+ 16943 9190
= 16944 1
+ 1 16613
+ 112 16946
+ 5 16615
+ 127 16948
= 16949 1
+ 112 16613
+ 1 16951
+ 127 16615
+ 5 16953
= 16954 8
+ 127 25
= 16956 16525
spec 9638 5 9639
spec 16957 252 16958
refl 16952
law 16960
subst 16955 16951 16885 16959 16961
spec 4684 16613 9646
subst 16950 16952 16886 16962 16963
+ 252 13
+ 112 16965
+ 395 9190
+ 127 16967
= 16968 128
= 16967 1
+ 1 1037
+ 5 9026
= 16972 8
refl 16971
law 16974
subst 16973 1037 16613 16722 16975
spec 4639 5 16915
subst 16970 16971 16946 16976 16977
refl 16966
law 16979
subst 16969 16965 16946 16978 16980
+ 16943 1
+ 127 1839
= 16982 16983
+ 1037 1
= 16985 9635
all 16986
spec 23 112 1700
spec 16987 252 16988
spec 16984 13 16989
subst 16945 16966 16947 16981 16990
subst 16945 16947 16886 16964 16991
+ 4674 8
+ 16943 18
= 16994 16982
refl 16993
law 16996
subst 16995 8 13 9438 16997
+ 1 18
= 16880 16999
refl 16877
law 17001
subst 17000 4611 4674 16906 17002
subst 16884 16993 16942 16998 17003
subst 16884 16942 16886 16992 17004
subst 16884 16886 16887 16941 17005
subst 16883 113 17 16604 17006
subst 16881 1037 127 16594 17007
mp 16878 16879 17008
intro 17009
mp 16876 1700 17010
intro 17011
gen 17012
mp 116 1700 17013
intro 17014
dne 17015
mp 16871 1700 17016
intro 17017
gen 17018
mp 131 1700 17019
intro 17020
dne 17021
intro 17022
intro 17023
gen 17024
gen 17025
gen 17026
gen 17027
mp 145 16866 17028
intro 17029
= 4682 17
spec 13587 8 1700
+ 252 18
= 17033 1
= 17033 13
= 1 7360
subst 17036 4701 112 1700 7494
refl 112
law 17038
subst 11009 112 4701 17037 17039
+ 1 16539
+ 7360 5
= 1 17042
= 17042 1
+ 7670 5
= 17045 1
+ 5 9184
spec 32 127 9496
+ 17 1037
= 17049 25
spec 4628 1 4629
refl 4683
law 17052
subst 17050 128 9184 17051 17053
+ 7670 1
+ 17 1501
= 17055 17056
spec 9138 127 9139
spec 17057 1 17058
subst 17046 4683 17047 17054 17059
subst 17046 17047 17041 17048 17060
= 17042 13
spec 4628 5 4629
refl 4702
law 17064
subst 17062 4701 16539 17063 17065
subst 17044 16548 17041 17061 17066
subst 17043 4702 17041 17067 17065
+ 127 13
+ 252 9190
= 17070 1
+ 5 7360
= 17072 8
refl 16934
law 17074
subst 17073 4701 16539 17063 17075
spec 4640 1 4641
spec 9637 5 17077
subst 17071 16934 17041 17076 17078
= 17033 1501
refl 4682
law 17081
subst 17080 8 13 9438 17082
subst 17034 17069 17041 17079 17083
subst 17034 17041 4702 17068 17084
subst 17035 4701 112 17040 17085
subst 17034 113 17 16604 17086
mp 17031 17032 17087
intro 17088
mp 13589 1700 17089
intro 17090
gen 17091
mp 116 1700 17092
intro 17093
dne 17094
mp 8694 1700 17095
intro 17096
gen 17097
mp 116 1700 17098
intro 17099
dne 17100
intro 17101
intro 17102
gen 17103
gen 17104
gen 17105
mp 126 17030 17106
intro 17107
= 11786 1
spec 106 0 1700
= 4362 1
subst 17111 5 1 1700 11790
mp 17109 17110 17112
intro 17113
intro 17114
gen 17115
gen 17116
mp 111 17108 17117
intro 17118
= 11811 193
spec 100 51 1700
= 1 6
subst 17122 193 304 11830 16337
subst 11815 304 193 17123 11813
mp 17120 17121 17124
intro 17125
gen 17126
mp 103 17119 17127
intro 17128
spec 95 1 1700
spec 3 1 1700
mp 3 17130 17131
intro 17132
gen 17133
mp 98 17129 17134
intro 17135
= 11816 1
spec 90 0 1700
mp 17137 17138 11820
intro 17139
gen 17140
mp 93 17136 17141
intro 17142
* 69 193
* 5 193
* 17 17145
= 17144 17146
imp 84 17147
all 17148
* 59 0
* 1 0
* 5 17151
= 17150 17152
ind 84
* 69 0
= 17155 1
* 5 0
= 5422 70
= 1 17157
mul0 1
law 17160
refl 17151
law 17162
subst 17159 17151 0 17161 17163
refl 17157
law 17165
subst 17158 0 17151 17164 17166
= 1 5422
mul0 5
law 17169
subst 17168 17157 0 17170 17166
subst 1739 17157 17152 17167 17171
mul0 59
law 17173
subst 17156 0 17152 17172 17174
mp 17153 17154 17175
* 934 6
= 17177 1
+ 82 69
* 934 5
+ 17180 934
= 17181 1
+ 83 69
+ 12490 934
= 17184 1
+ 59 5
* 17 17186
+ 69 17
* 112 17188
= 17189 882
* 17 6
= 1 17191
mulS 5 1
law 17193
refl 17145
law 17195
subst 17192 17145 17186 17194 17196
refl 17187
law 17198
subst 17190 17186 17145 17197 17199
= 1 17189
+ 69 1
* 112 17202
+ 12490 882
= 17203 17204
spec 10065 59 10066
spec 17205 5 17206
subst 17201 17187 17183 17207 17199
subst 17185 17187 17146 17200 17208
= 17181 11568
refl 17179
law 17211
subst 17210 82 83 1700 17212
subst 17182 17183 17146 17209 17213
mulS 69 1
law 17215
subst 17178 17179 17146 17214 17216
intro 17217
gen 17218
mp 17149 17176 17219
gen 17220
gen 17221
mp 87 17143 17222
intro 17223
+ 112 17
* 17225 5
= 17226 1
* 1 18
* 5 17225
= 17229 1
+ 5297 64
+ 355 1307
= 17232 1
+ 70 64
+ 148 1307
= 17235 5374
spec 66 1 1700
spec 65 5 17237
refl 17234
law 17239
subst 17236 64 59 17238 17240
+ 1 1307
= 17232 17242
spec 65 17 17237
refl 17231
law 17245
subst 17243 5297 70 17244 17246
subst 17233 17234 77 17241 17247
* 5 113
+ 355 59
= 17249 17250
spec 73 17 9285
spec 17251 5 17252
subst 17230 17231 77 17248 17253
* 17225 1
* 1 17225
= 17255 17256
spec 66 18 1700
spec 17257 1 17258
subst 17227 17228 77 17254 17259
gen 17260
gen 17261
gen 17262
mp 81 17224 17263
intro 17264
* 17 16361
* 17 193
+ 69 17267
= 17266 17268
imp 72 17269
all 17270
* 5 11816
+ 59 17157
= 17272 17273
ind 72
* 17 11786
= 17276 1
= 69 1
+ 59 0
+ 69 0
= 17280 17202
refl 17279
law 17282
subst 17281 0 17157 17171 17283
= 1 17280
add0 59
law 17286
subst 17285 17279 59 17287 17283
subst 17278 17279 17273 17284 17288
= 17276 70
refl 17272
law 17291
subst 17290 11816 1 11820 17292
subst 17277 59 17273 17289 17293
mp 17274 17275 17294
* 112 16374
= 17296 1
* 17 9
s 18
* 112 17299
= 17300 1
+ 68 17
* 112 18
+ 17303 112
= 17304 1
+ 71 17
+ 934 148
+ 17307 112
= 17308 1
+ 70 17
+ 69 17310
+ 148 112
+ 934 17312
+ 934 1
= 17313 17314
* 112 6
= 1 17316
mulS 17 1
law 17318
refl 17267
law 17320
subst 17317 17267 17310 17319 17321
refl 17311
law 17323
subst 17315 17310 17267 17322 17324
+ 17307 1
+ 934 5374
= 17326 17327
+ 4251 5
+ 17329 1
+ 4251 8
= 17330 17331
all 17332
spec 23 69 1700
spec 17333 70 17334
spec 17328 17 17335
subst 17309 17311 17268 17325 17336
= 17304 4648
refl 17302
law 17339
subst 17338 68 71 1700 17340
subst 17305 17306 17268 17337 17341
mulS 17 8
law 17343
subst 17301 17302 17268 17342 17344
= 17296 882
addS 5 1
law 17347
refl 17266
law 17349
subst 17346 16361 9 17348 17350
subst 17297 17298 17268 17345 17351
intro 17352
gen 17353
mp 17271 17295 17354
gen 17355
gen 17356
mp 75 17265 17357
intro 17358
= 17145 14717
imp 65 17360
all 17361
= 17151 48
ind 65
= 17157 1
* 0 5
= 1 17366
spec 49 1 1700
refl 48
law 17369
subst 17367 48 0 17368 17370
subst 17365 0 48 17371 17161
mp 17363 17364 17372
= 17191 1
= 17188 1
+ 64 5
* 6 17
= 1 17377
spec 62 1 1700
spec 61 5 17379
refl 14717
law 17381
subst 17378 14717 17376 17380 17382
= 17188 42
refl 17186
law 17385
subst 17384 59 64 1700 17386
subst 17375 17376 14717 17383 17387
subst 17374 17186 14717 17388 17194
intro 17389
gen 17390
mp 17362 17373 17391
gen 17392
mp 67 17359 17393
intro 17394
* 6 193
+ 17145 193
= 17396 17397
imp 61 17398
all 17399
+ 17151 0
= 14858 17401
ind 61
= 14862 1
+ 17157 0
= 1 17405
add0 17151
law 17407
refl 17401
law 17409
subst 17406 17401 17151 17408 17410
subst 1739 17151 17401 17411 17164
subst 17404 0 17401 17412 14866
mp 17402 17403 17413
* 168 6
= 17415 1
+ 12040 168
= 17417 1
+ 60 6
+ 69 5
+ 17420 168
= 17421 1
+ 60 5
s 17423
+ 17420 17
s 17425
= 17426 1
+ 17186 1
s 17428
+ 17188 5
s 17430
= 17431 1
+ 17186 193
+ 17188 6
= 17434 16363
refl 17433
law 17436
subst 17435 17186 17145 17197 17437
= 1 17434
addS 17186 1
law 17440
subst 17439 17433 17429 17441 17437
subst 17432 17433 17397 17438 17442
= 17426 193
+ 17420 1
+ 17202 5
= 17445 17446
+ 1020 1
+ 17314 5
= 17448 17449
all 17450
spec 29 59 1700
spec 17451 1 17452
spec 17447 5 17453
refl 17424
law 17455
subst 17444 17423 17428 17454 17456
subst 17427 17429 17397 17443 17457
addS 60 5
law 17459
subst 17422 17424 17397 17458 17460
= 17417 16366
subst 17462 58 60 1700 14986
subst 17418 17419 17397 17461 17463
mulS 6 1
law 17465
subst 17416 14984 17397 17464 17466
intro 17467
gen 17468
mp 17400 17414 17469
gen 17470
mp 63 17395 17471
intro 17472
* 51 193
= 17474 193
imp 56 17475
all 17476
* 51 0
= 17478 0
ind 56
mul0 51
law 17481
mp 17479 17480 17482
* 51 6
= 17484 1
+ 55 51
+ 218 51
= 17487 1
+ 55 0
s 17489
+ 218 0
s 17491
= 17492 1
subst 13832 55 1 1700 13834
= 17492 193
add0 55
law 17496
refl 17490
law 17498
subst 17495 17489 55 17497 17499
subst 17493 13825 193 17494 17500
addS 55 0
law 17502
subst 17488 17490 193 17501 17503
mulS 51 1
law 17505
subst 17485 17486 193 17504 17506
intro 17507
gen 17508
mp 17477 17483 17509
mp 57 17473 17510
intro 17511
= 9232 1
+ 17151 1
+ 17157 5
= 17515 1
= 17515 13
refl 17514
law 17518
subst 17517 17151 0 17161 17519
subst 17516 2 1 17131 17520
mulS 1 0
law 17522
subst 17513 17514 1 17521 17523
gen 17524
mp 54 17512 17525
intro 17526
* 0 193
= 17528 0
imp 49 17529
all 17530
* 0 0
= 17532 0
ind 49
mul0 0
law 17535
mp 17533 17534 17536
* 0 6
= 17538 1
+ 48 0
+ 17366 0
= 17541 1
add0 48
law 17543
subst 17542 48 0 1700 17544
mulS 0 1
law 17546
subst 17539 17540 0 17545 17547
intro 17548
gen 17549
mp 17531 17537 17550
mp 50 17527 17551
intro 17552
= 113 25
imp 17554 5161
= 128 8
= 127 5
imp 17556 17557
all 17558
spec 40 17 1700
spec 17559 5 17560
spec 17555 1 17561
= 135 1
= 16422 1
spec 14 5 11812
subst 17564 13 8 17565 1700
subst 17563 42 8 17566 16458
mp 36 17562 17567
intro 17568
gen 17569
gen 17570
gen 17571
mp 47 17553 17572
intro 17573
+ 17 193
= 17575 16361
imp 17576 37
imp 38 17577
all 17578
= 11786 11816
imp 17580 104
ind 38
subst 17111 11816 1 11820 1700
subst 2390 11786 1 17583 16379
intro 17584
mp 17581 17582 17585
= 16417 9
inj 25 8
law 17588
+ 112 6
= 17590 1
subst 17591 16361 9 17348 1700
= 1 17590
addS 17 1
law 17594
refl 17575
law 17596
subst 17593 17575 16417 17595 17597
subst 16420 17575 9 17592 17598
mp 17587 17589 17599
mp 36 1700 17600
intro 17601
intro 17602
gen 17603
mp 17579 17586 17604
gen 17605
gen 17606
mp 41 17574 17607
intro 17608
+ 112 18
= 17610 1
+ 17225 5
= 17612 1
+ 9190 1
+ 17 112
+ 17615 1
= 17616 9916
spec 9138 17 9139
spec 17617 1 17618
= 17612 13
spec 4649 5 4650
refl 19
law 17622
subst 17620 18 9190 17621 17623
subst 17613 17614 31 17619 17624
= 1 17612
+ 17225 1
= 17627 9915
spec 4704 5 4705
spec 17628 1 17629
subst 17626 19 20 17630 17623
subst 17611 19 31 17625 17631
gen 17632
gen 17633
gen 17634
mp 35 17609 17635
intro 17636
+ 17 13
+ 135 17
= 1 17639
spec 4704 1 4705
spec 9137 5 17641
refl 26
law 17643
subst 17640 26 17638 17642 17644
= 17610 113
refl 20
law 17647
subst 17646 8 13 9438 17648
subst 17611 17638 26 17645 17649
subst 17613 20 26 17650 17630
gen 17651
gen 17652
gen 17653
mp 30 17637 17654
intro 17655
+ 18 193
+ 17 16361
= 17657 17658
imp 21 17659
all 17660
+ 8 0
+ 5 11816
= 17662 17663
ind 21
+ 18 0
= 17666 1
= 18 25
= 1 11786
refl 11816
law 17670
subst 17669 11816 1 11820 17671
refl 8
law 17673
subst 17668 1 11816 17672 17674
add0 8
law 17676
subst 17667 8 17663 17675 17677
mp 17664 17665 17678
+ 17225 6
= 17680 1
s 19
s 17612
= 17683 1
s 20
s 17610
= 17686 1
+ 17 9
+ 112 17299
= 17689 113
= 1 16374
subst 17691 16361 9 17348 16390
refl 17688
law 17693
subst 17690 9 16361 17692 17694
= 1 17689
addS 17 8
law 17697
subst 17696 17688 17685 17698 17694
subst 17687 17688 17658 17695 17699
= 17683 193
refl 17682
law 17702
subst 17701 19 20 1700 17703
subst 17684 17685 17658 17700 17704
addS 18 1
law 17706
subst 17681 17682 17658 17705 17707
intro 17708
gen 17709
mp 17661 17679 17710
gen 17711
gen 17712
mp 24 17656 17713
intro 17714
= 16361 11758
imp 14 17716
all 17717
= 11816 2
ind 14
+ 0 5
= 1 17721
refl 2
law 17723
subst 17722 2 1 17131 17724
subst 17109 1 2 17725 11820
mp 17719 17720 17726
= 17299 1
s 13
= 1 11761
spec 11 1 1700
spec 10 5 17731
subst 17730 11758 17729 17732 11832
= 17299 193
refl 9
law 17735
subst 17734 8 13 1700 17736
subst 17728 17729 11758 17733 17737
subst 16375 9 11758 17738 17348
intro 17739
gen 17740
mp 17718 17727 17741
gen 17742
mp 16 17715 17743
intro 17744
+ 6 193
s 16361
= 17746 17747
imp 10 17748
all 17749
+ 193 0
= 17751 11817
ind 10
+ 6 0
= 17754 1
subst 16315 1 11816 17672 16337
add0 193
law 17757
subst 17755 193 11817 17756 17758
mp 17752 17753 17759
+ 168 6
= 17761 1
s 7
s 11764
= 17764 1
s 9
s 17299
= 17767 193
refl 17766
law 17769
subst 17768 9 16361 17692 17770
= 17764 193
refl 17763
law 17773
subst 17772 7 9 1700 17774
subst 17765 17766 17747 17771 17775
addS 6 1
law 17777
subst 17762 17763 17747 17776 17778
intro 17779
gen 17780
mp 17750 17760 17781
gen 17782
mp 12 17745 17783
intro 17784
+ 0 193
= 17786 193
imp 3 17787
all 17788
+ 0 0
= 17790 0
ind 3
add0 0
law 17793
mp 17791 17792 17794
+ 0 6
= 17796 1
s 2
s 17721
= 17799 193
refl 17798
law 17801
subst 17800 2 1 1700 17802
addS 0 1
law 17804
subst 17797 17798 193 17803 17805
intro 17806
gen 17807
mp 17789 17795 17808
mp 4 17785 17809"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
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
    (link Peanis.Theory.pa target part9.rest 7 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n3 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False))) → ((((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → False)) → False)) → ((((((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → False)) → False) → (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n3 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False)))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n1)) ∧ (∃ n4 : Nat, (((Nat.succ n1) + n4) = (n3 * n0)))))))))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)))) → ((∃ n2 : Nat, ((n0 + n2) = n1)) ∧ (∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)))) ∧ (((∃ n2 : Nat, ((n0 + n2) = n1)) ∧ (∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0))) → (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n1)) ∧ (∃ n4 : Nat, (((Nat.succ n1) + n4) = (n3 * n0)))))))))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)))))))) :=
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
