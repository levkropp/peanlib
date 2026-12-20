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
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n4
+ 11 3
= 12 1
imp 13 7
all 14
imp 15 7
= 3 0
imp 16 17
v n3
+ 19 3
= 20 1
imp 21 7
all 22
imp 23 7
imp 24 17
= 4 11
imp 26 7
all 27
imp 28 7
= 4 19
imp 30 7
all 31
imp 32 7
s 5
v n2
= 34 35
* 1 5
s 37
= 4 38
imp 39 7
all 40
imp 41 7
* 3 38
+ 43 1
= 35 44
imp 45 7
all 46
imp 47 7
imp 48 7
imp 42 49
imp 50 7
s 35
+ 52 3
v n6
= 53 54
imp 55 7
all 56
imp 57 7
+ 34 3
* 52 19
s 60
= 59 61
imp 62 7
all 63
imp 64 7
* 3 61
+ 66 5
= 11 67
imp 68 7
all 69
imp 70 7
imp 71 7
imp 65 72
imp 73 7
v n10
* 5 75
s 76
+ 77 3
s 52
* 79 19
s 80
= 78 81
imp 82 7
all 83
imp 84 7
* 3 81
+ 86 76
= 11 87
imp 88 7
all 89
imp 90 7
imp 91 7
imp 85 92
imp 93 7
imp 74 94
imp 58 95
all 96
all 97
s 19
+ 99 3
s 11
* 101 5
s 102
= 100 103
imp 104 7
all 105
imp 106 7
* 3 103
+ 108 19
= 35 109
imp 110 7
all 111
imp 112 7
imp 113 7
imp 107 114
imp 115 7
imp 116 7
imp 98 117
imp 118 7
imp 119 7
imp 51 120
imp 121 7
imp 122 7
all 123
imp 124 7
imp 125 7
all 126
imp 127 7
v n5
= 59 129
imp 130 7
all 131
imp 132 7
+ 129 3
* 5 54
= 134 135
imp 136 7
all 137
imp 138 7
imp 139 7
imp 133 140
imp 141 7
imp 142 7
imp 128 143
imp 144 7
imp 145 7
imp 36 146
imp 147 7
imp 148 7
all 149
imp 150 7
imp 151 7
all 152
imp 153 7
imp 33 154
imp 29 155
imp 156 7
imp 25 157
imp 158 7
imp 159 7
imp 18 160
imp 161 7
= 53 5
imp 163 7
all 164
imp 165 7
imp 162 166
all 167
v n8
* 5 169
s 170
+ 171 3
= 172 81
imp 173 7
all 174
imp 175 7
+ 86 170
= 11 177
imp 178 7
all 179
imp 180 7
imp 181 7
imp 176 182
imp 183 7
imp 74 184
imp 58 185
all 186
all 187
imp 188 117
imp 189 7
imp 190 7
imp 51 191
imp 192 7
imp 193 7
all 194
imp 195 7
imp 196 7
all 197
imp 198 7
= 59 19
imp 200 7
all 201
imp 202 7
imp 199 203
all 204
imp 168 205
imp 205 168
imp 207 7
imp 206 208
imp 209 7
all 210
all 211
imp 10 212
all 213"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
+ 51 1
= 223 5
imp 224 89
all 225
imp 226 89
imp 227 197
all 228
s 51
+ 230 1
* 51 5
s 232
= 231 233
imp 234 89
all 235
imp 236 89
* 1 233
+ 238 51
= 17 239
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
= 169 0
imp 247 89
all 248
imp 249 89
* 168 112
s 251
= 7 252
imp 253 89
all 254
imp 255 89
* 1 252
+ 257 5
= 127 258
imp 259 89
all 260
imp 261 89
imp 262 89
imp 256 263
imp 264 89
v n5
* 5 266
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 265 285
imp 250 286
all 287
all 288
imp 246 89
imp 289 290
imp 291 89
imp 292 89
imp 246 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
all 301
= 25 51
imp 303 89
all 304
imp 305 89
= 0 0
imp 306 307
imp 191 307
= 231 17
imp 310 89
all 311
imp 312 89
v n7
* 5 314
s 315
+ 316 1
= 317 272
imp 318 89
all 319
imp 320 89
+ 277 315
= 127 322
imp 323 89
all 324
imp 325 89
imp 326 89
imp 321 327
imp 328 89
imp 265 329
imp 250 330
all 331
all 332
s 112
+ 334 1
= 335 233
imp 336 89
all 337
imp 338 89
+ 238 112
= 17 340
imp 341 89
all 342
imp 343 89
imp 344 89
imp 339 345
imp 346 89
imp 347 89
imp 333 348
imp 349 89
imp 350 89
imp 246 351
imp 352 89
imp 353 89
all 354
imp 355 89
imp 356 89
all 357
imp 358 89
* 5 112
= 169 360
imp 361 89
all 362
imp 363 89
imp 364 89
imp 204 365
imp 366 89
imp 367 89
imp 359 368
imp 369 89
imp 370 89
all 371
imp 372 89
imp 227 373
imp 313 374
imp 375 89
imp 309 376
imp 377 89
imp 378 89
imp 308 379
imp 380 89
imp 219 381
all 382
all 383
= 231 112
imp 385 89
all 386
imp 387 89
= 223 17
imp 389 89
all 390
imp 391 89
= 113 51
imp 393 89
all 394
imp 395 89
imp 396 191
= 5 0
imp 398 191
v n6
= 169 400
imp 401 89
all 402
imp 403 89
v n8
* 5 405
s 406
+ 407 1
= 408 272
imp 409 89
all 410
imp 411 89
+ 277 406
= 127 413
imp 414 89
all 415
imp 416 89
imp 417 89
imp 412 418
imp 419 89
imp 265 420
imp 404 421
all 422
all 423
s 127
* 425 5
s 426
= 335 427
imp 428 89
all 429
imp 430 89
* 1 427
+ 432 112
= 17 433
imp 434 89
all 435
imp 436 89
imp 437 89
imp 431 438
imp 439 89
imp 440 89
imp 424 441
imp 442 89
imp 443 89
imp 246 444
imp 445 89
imp 446 89
all 447
imp 448 89
imp 449 89
all 450
imp 451 89
= 8 112
imp 453 89
all 454
imp 455 89
* 5 127
= 335 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 456 462
imp 463 89
imp 464 89
imp 452 465
imp 466 89
imp 467 89
all 468
imp 469 89
imp 392 470
imp 388 471
imp 472 89
imp 399 473
imp 474 89
imp 475 89
imp 397 476
imp 477 89
imp 478 470
imp 392 479
imp 388 480
all 481
all 482
all 483
= 223 6
imp 485 89
all 486
imp 487 89
all 488
imp 186 89
imp 490 204
all 491
all 492
= 231 127
imp 494 89
all 495
imp 496 89
= 223 112
imp 498 89
all 499
imp 500 89
= 128 51
imp 502 89
all 503
imp 504 89
imp 505 398
= 17 0
imp 507 398
= 169 314
imp 509 89
all 510
imp 511 89
v n9
* 5 513
s 514
+ 515 1
= 516 272
imp 517 89
all 518
imp 519 89
+ 277 514
= 127 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 520 526
imp 527 89
imp 265 528
imp 512 529
all 530
all 531
s 266
* 533 5
s 534
= 335 535
imp 536 89
all 537
imp 538 89
* 1 535
+ 540 112
= 17 541
imp 542 89
all 543
imp 544 89
imp 545 89
imp 539 546
imp 547 89
imp 548 89
imp 532 549
imp 550 89
imp 551 89
imp 246 552
imp 553 89
imp 554 89
all 555
imp 556 89
imp 557 89
all 558
imp 559 89
= 8 127
imp 561 89
all 562
imp 563 89
+ 425 1
= 565 267
imp 566 89
all 567
imp 568 89
imp 569 89
imp 564 570
imp 571 89
imp 572 89
imp 560 573
imp 574 89
imp 575 89
all 576
imp 577 89
imp 501 578
imp 497 579
imp 580 89
imp 508 581
imp 582 89
imp 583 89
imp 506 584
imp 585 89
imp 461 586
imp 456 587
imp 452 588
imp 501 589
imp 497 590
all 591
all 592
all 593
all 594
= 565 533
imp 596 89
all 597
imp 598 89
+ 426 112
= 600 266
* 425 1
+ 602 17
= 603 266
imp 604 204
imp 601 605
imp 599 606
all 607
all 608
all 609
all 610
all 611
all 612
= 169 334
imp 614 89
all 615
imp 616 89
* 334 1
+ 618 17
= 619 127
imp 620 89
all 621
imp 622 89
imp 623 89
imp 617 624
imp 625 89
= 7 334
imp 627 89
all 628
imp 629 89
+ 618 5
= 631 127
imp 632 89
all 633
imp 634 89
imp 635 89
imp 630 636
imp 637 89
imp 638 104
imp 626 639
all 640
all 641
all 642
all 643
* 252 1
+ 645 5
= 646 127
imp 647 89
all 648
imp 649 89
imp 650 89
imp 256 651
imp 652 89
imp 265 653
all 654
all 655
all 656
all 657
* 334 127
s 659
= 169 660
imp 661 89
all 662
imp 663 89
* 1 660
+ 665 17
= 266 666
imp 667 89
all 668
imp 669 89
imp 670 89
imp 664 671
imp 672 89
= 7 660
imp 674 89
all 675
imp 676 89
+ 665 5
= 266 678
imp 679 89
all 680
imp 681 89
imp 682 89
imp 677 683
imp 684 89
imp 685 104
imp 673 686
all 687
all 688
all 689
all 690
all 691
* 5 400
s 693
+ 694 1
= 695 272
imp 696 89
all 697
imp 698 89
+ 277 693
= 127 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 699 705
imp 706 89
imp 265 707
imp 250 708
all 709
all 710
imp 711 348
imp 712 89
imp 713 89
imp 246 714
imp 715 89
imp 716 89
all 717
imp 718 89
imp 719 89
all 720
imp 721 89
= 1 51
imp 722 723
all 724
all 725
= 631 17
imp 727 89
all 728
imp 729 89
imp 730 89
imp 630 731
imp 732 89
imp 733 89
all 734
imp 735 89
all 736
all 737
imp 653 265
all 739
all 740
all 741
all 742
imp 265 89
all 744
imp 745 89
all 746
all 747
all 748
s 400
= 169 750
imp 751 89
all 752
imp 753 89
imp 754 330
all 755
all 756
s 425
* 758 5
s 759
= 335 760
imp 761 89
all 762
imp 763 89
* 1 760
+ 765 112
= 17 766
imp 767 89
all 768
imp 769 89
imp 770 89
imp 764 771
imp 772 89
imp 773 89
imp 757 774
imp 775 89
imp 776 89
imp 246 777
imp 778 89
imp 779 89
all 780
imp 781 89
imp 782 89
all 783
imp 784 89
imp 512 421
all 786
all 787
imp 788 549
imp 789 89
imp 790 89
imp 246 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
* 1 112
= 5 800
imp 801 89
imp 799 802
imp 803 89
imp 804 89
all 805
imp 806 89
imp 785 807
all 808
all 809
all 810
= 223 69
imp 812 89
all 813
imp 814 89
imp 227 815
imp 392 816
all 817
all 818
imp 404 330
all 820
all 821
imp 822 441
imp 823 89
imp 824 89
imp 246 825
imp 826 89
imp 827 89
all 828
imp 829 89
imp 830 89
all 831
imp 832 89
imp 833 227
all 834
all 835
imp 227 836
all 837
= 565 112
imp 839 89
all 840
imp 841 89
s 146
+ 843 1
= 844 148
imp 845 89
all 846
imp 847 89
imp 108 848
imp 392 849
imp 842 850
all 851
all 852
all 853
all 854
imp 396 398
imp 191 398
= 169 457
imp 858 89
all 859
imp 860 89
imp 861 89
imp 204 862
imp 863 89
imp 864 89
imp 799 865
imp 866 89
imp 867 89
all 868
imp 869 89
imp 227 870
imp 388 871
imp 872 89
imp 857 873
imp 874 89
imp 875 89
imp 856 876
imp 877 89
imp 833 878
imp 388 879
all 880
all 881
all 882
* 112 1
= 884 17
imp 885 89
all 886
imp 887 89
= 884 69
imp 889 89
all 890
imp 891 89
imp 888 892
all 893
all 894
all 895
imp 173 108
all 897
all 898
= 25 69
imp 900 89
all 901
imp 902 89
imp 227 903
all 904
all 905
= 59 17
imp 907 89
all 908
imp 909 89
imp 456 910
imp 227 911
all 912
imp 121 89
imp 913 914
imp 915 89
imp 916 89
imp 227 917
imp 918 89
imp 919 89
all 920
imp 921 89
all 922
all 923
* 5 5
* 5 925
s 926
= 58 927
imp 928 89
all 929
imp 930 89
imp 227 931
all 932
* 112 17
* 934 59
* 148 70
= 935 936
all 937
all 938
all 939
all 940
= 223 127
imp 942 89
all 943
imp 944 89
= 59 266
imp 946 89
all 947
imp 948 89
imp 564 949
imp 227 950
all 951
= 25 112
imp 953 89
all 954
imp 955 89
* 168 266
s 957
* 958 5
* 334 266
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
imp 219 970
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
imp 227 994
all 995
= 7 112
imp 997 89
all 998
imp 999 89
* 6 127
s 1001
* 1002 1
* 660 17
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
imp 392 1015
all 1016
all 1017
s 618
+ 934 5
* 1019 1020
+ 17 1021
* 1 1020
+ 1023 17
* 1024 334
+ 1025 5
= 1022 1026
all 1027
all 1028
all 1029
all 1030
* 660 1
= 1032 5
imp 1033 89
all 1034
imp 1035 89
+ 266 5
= 1037 666
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 664 1042
imp 1043 89
imp 1036 1044
imp 673 1045
all 1046
all 1047
all 1048
all 1049
all 1050
= 59 127
imp 1052 89
all 1053
imp 1054 89
imp 456 1055
imp 227 1056
all 1057
= 5 666
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 664 1063
imp 1064 89
= 169 266
imp 1066 89
all 1067
imp 1068 89
* 168 400
s 1070
= 7 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 5
= 314 1077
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
imp 456 1101
imp 1058 1102
imp 501 1103
all 1104
all 1105
all 1106
all 1107
imp 265 564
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
imp 913 1140
imp 227 1141
all 1142
all 1143
all 1144
all 1145
* 168 314
s 1147
= 7 1148
imp 1149 89
all 1150
imp 1151 89
* 1 1148
+ 1153 5
= 405 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1152 1159
imp 1160 89
imp 1161 265
imp 404 1162
all 1163
all 1164
imp 1165 89
imp 440 1166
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
* 168 405
s 1179
= 7 1180
imp 1181 89
all 1182
imp 1183 89
* 1 1180
+ 1185 5
= 513 1186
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
= 266 1125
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
* 112 266
s 1219
+ 1220 1
= 1221 760
imp 1222 89
all 1223
imp 1224 89
+ 765 1219
= 17 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1225 1231
imp 1232 89
imp 1233 89
imp 757 1234
imp 1235 89
imp 1236 89
imp 246 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 833 1245
all 1246
all 1247
all 1248
= 231 5
imp 1250 89
all 1251
imp 1252 89
= 6 0
imp 1254 191
= 223 168
imp 1256 89
all 1257
imp 1258 89
= 8 334
imp 1260 89
all 1261
imp 1262 89
s 334
+ 1264 1
= 1265 457
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 452 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1259 1278
imp 388 1279
imp 1280 89
imp 1255 1281
imp 1282 89
imp 1283 89
imp 397 1284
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
imp 1296 307
imp 307 307
= 223 0
imp 1299 89
all 1300
imp 1301 89
= 8 0
imp 1303 89
all 1304
imp 1305 89
* 5 17
= 223 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1306 1312
imp 1313 89
imp 1314 89
imp 722 1315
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
imp 306 381
all 1330
all 1331
imp 478 89
all 1333
imp 1334 89
all 1335
all 1336
= 113 457
imp 1338 89
all 1339
imp 1340 89
imp 505 1254
imp 396 1254
= 6 334
v n10
* 5 1345
s 1346
+ 1347 1
= 1348 272
imp 1349 89
all 1350
imp 1351 89
+ 277 1346
= 127 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 265 1360
imp 404 1361
all 1362
all 1363
imp 1364 441
imp 1365 89
imp 1366 89
imp 246 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
= 7 266
imp 1376 89
all 1377
imp 1378 89
+ 266 1
= 1380 693
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
imp 1379 1385
imp 1386 89
imp 1387 89
imp 1375 1388
imp 1389 89
imp 1390 89
imp 1344 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 388 1399
imp 497 1400
imp 1401 89
imp 1343 1402
imp 1403 89
imp 1404 89
imp 1342 1405
imp 1406 89
imp 1341 1407
imp 1000 1408
imp 452 1409
imp 388 1410
imp 497 1411
all 1412
all 1413
all 1414
all 1415
imp 1341 89
imp 1000 1417
imp 1418 89
imp 1419 89
imp 452 1420
imp 1421 89
imp 1422 89
imp 1254 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1253 1431
imp 313 1432
imp 1433 89
imp 1297 1434
imp 1435 89
imp 1436 89
imp 308 1437
imp 1438 89
imp 1296 1439
all 1440
all 1441
imp 306 1439
all 1443
all 1444
imp 306 191
= 6 17
imp 404 529
all 1448
all 1449
imp 1450 441
imp 1451 89
imp 1452 89
imp 246 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
= 7 127
imp 1462 89
all 1463
imp 1464 89
= 128 267
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
imp 1465 1470
imp 1471 89
imp 1472 89
imp 1461 1473
imp 1474 89
imp 1475 89
imp 1447 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 313 1484
imp 388 1485
imp 1486 89
imp 1446 1487
imp 1488 89
imp 1489 89
imp 397 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
all 1495
all 1496
imp 1492 1484
imp 313 1498
imp 388 1499
all 1500
all 1501
all 1502
= 70 5
imp 1504 89
all 1505
imp 1506 89
imp 192 108
imp 1507 1508
all 1509
all 1510
imp 833 89
all 1512
imp 1513 89
all 1514
all 1515
= 565 535
imp 1517 89
all 1518
imp 1519 89
+ 540 127
= 17 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1520 1526
imp 1527 89
imp 1528 89
imp 788 1529
imp 1530 89
imp 1531 89
imp 246 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 799 104
imp 1540 1541
all 1542
all 1543
all 1544
all 1545
+ 405 400
= 169 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 529
all 1552
all 1553
* 266 112
s 1555
+ 1556 1
+ 400 127
s 1558
* 1559 5
s 1560
= 1557 1561
imp 1562 89
all 1563
imp 1564 89
* 1 1561
+ 1566 1555
= 17 1567
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 1565 1572
imp 1573 89
imp 1574 89
imp 1554 1575
imp 1576 89
imp 1577 89
imp 246 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1461 1586
all 1587
all 1588
imp 833 1589
all 1590
all 1591
all 1592
= 169 405
imp 1594 89
all 1595
imp 1596 89
imp 1597 529
all 1598
all 1599
* 750 5
s 1601
= 565 1602
imp 1603 89
all 1604
imp 1605 89
* 1 1602
+ 1607 127
= 17 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1606 1613
imp 1614 89
imp 1615 89
imp 1600 1616
imp 1617 89
imp 1618 89
imp 246 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 560 1507
imp 1627 1628
imp 132 1629
all 1630
all 1631
all 1632
all 1633
all 1634
= 223 266
imp 1636 89
all 1637
imp 1638 89
imp 560 108
imp 1627 1640
imp 132 1641
imp 1639 1642
all 1643
all 1644
all 1645
all 1646
all 1647
imp 1492 191
imp 306 1649
all 1650
all 1651
all 1652
imp 396 1649
all 1654
all 1655
all 1656
= 1380 51
imp 1658 89
all 1659
imp 1660 89
imp 1661 507
imp 505 507
= 231 266
imp 1664 89
all 1665
imp 1666 89
= 6 127
v n11
* 5 1669
s 1670
+ 1671 1
= 1672 272
imp 1673 89
all 1674
imp 1675 89
+ 277 1670
= 127 1677
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
imp 1676 1682
imp 1683 89
imp 265 1684
imp 404 1685
all 1686
all 1687
imp 1688 441
imp 1689 89
imp 1690 89
imp 246 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
= 7 400
imp 1700 89
all 1701
imp 1702 89
+ 400 1
= 1704 315
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
imp 1703 1709
imp 1710 89
imp 1711 89
imp 1699 1712
imp 1713 89
imp 1714 89
imp 1668 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 497 1723
imp 1667 1724
imp 1725 89
imp 1663 1726
imp 1727 89
imp 1728 89
imp 1662 1729
imp 1730 89
imp 1461 1465
imp 1201 1732
imp 1731 1733
all 1734
all 1735
all 1736
all 1737
all 1738
imp 1461 1117
imp 117 1740
imp 1731 1741
imp 1667 1742
all 1743
all 1744
all 1745
all 1746
all 1747
imp 1465 1201
imp 1461 1749
imp 1731 1750
imp 1667 1751
all 1752
all 1753
all 1754
all 1755
all 1756
imp 452 1000
all 1758
imp 505 191
imp 1447 1391
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 388 1768
imp 497 1769
imp 1770 89
imp 397 1771
imp 1772 89
imp 1773 89
imp 1760 1774
imp 1775 89
imp 1776 186
all 1777
imp 1759 1778
imp 1778 1759
hyp
imp 1661 191
imp 1447 1715
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 497 1790
imp 1667 1791
imp 1792 89
imp 1760 1793
imp 1794 89
imp 1795 89
imp 1782 1796
imp 1797 89
imp 1798 89
all 1799
= 1704 51
imp 1801 89
all 1802
imp 1803 89
imp 1804 191
= 231 400
imp 1806 89
all 1807
imp 1808 89
v n12
* 5 1810
s 1811
+ 1812 1
= 1813 272
imp 1814 89
all 1815
imp 1816 89
+ 277 1811
= 127 1818
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
imp 1817 1823
imp 1824 89
imp 265 1825
imp 404 1826
all 1827
all 1828
imp 1829 441
imp 1830 89
imp 1831 89
imp 246 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
= 128 406
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
imp 1465 1845
imp 1846 89
imp 1847 89
imp 1840 1848
imp 1849 89
imp 1850 89
imp 1447 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 313 1859
imp 1809 1860
imp 1861 89
imp 1446 1862
imp 1863 89
imp 1864 89
imp 1805 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
spec 1496 112 1781
spec 1870 17 1871
= 169 127
imp 1873 89
all 1874
imp 1875 89
imp 532 1529
imp 1877 89
imp 1878 89
imp 246 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
= 335 5
imp 1888 89
all 1889
imp 1890 89
imp 1804 398
imp 1661 398
= 6 112
= 7 314
imp 1895 89
all 1896
imp 1897 89
+ 314 1
= 1899 406
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 1898 1904
imp 1905 89
imp 1906 89
imp 1840 1907
imp 1908 89
imp 1909 89
imp 1894 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1667 1918
imp 1809 1919
imp 1920 89
imp 1893 1921
imp 1922 89
imp 1923 89
imp 1892 1924
imp 1925 89
= 565 17
imp 1927 89
all 1928
imp 1929 89
imp 1597 1361
all 1931
all 1932
= 335 1602
imp 1934 89
all 1935
imp 1936 89
+ 1607 112
= 17 1938
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
imp 1937 1943
imp 1944 89
imp 1945 89
imp 1933 1946
imp 1947 89
imp 1948 89
imp 246 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1957 1379
imp 1930 1958
imp 1926 1959
= 1899 51
imp 1961 89
all 1962
imp 1963 89
imp 1964 507
imp 1804 507
= 231 314
imp 1967 89
all 1968
imp 1969 89
v n13
* 5 1971
s 1972
+ 1973 1
= 1974 272
imp 1975 89
all 1976
imp 1977 89
+ 277 1972
= 127 1979
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
imp 1978 1984
imp 1985 89
imp 265 1986
imp 404 1987
all 1988
all 1989
imp 1990 441
imp 1991 89
imp 1992 89
imp 246 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
= 7 405
imp 2002 89
all 2003
imp 2004 89
+ 405 1
= 2006 514
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 2005 2011
imp 2012 89
imp 2013 89
imp 2001 2014
imp 2015 89
imp 2016 89
imp 1668 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 1809 2025
imp 1970 2026
imp 2027 89
imp 1966 2028
imp 2029 89
imp 2030 89
imp 1965 2031
imp 2032 89
imp 1699 1703
imp 1201 2034
imp 2033 2035
all 2036
= 2006 51
imp 2038 89
all 2039
imp 2040 89
imp 2041 507
= 231 405
imp 2043 89
all 2044
imp 2045 89
v n14
* 5 2047
s 2048
+ 2049 1
= 2050 272
imp 2051 89
all 2052
imp 2053 89
+ 277 2048
= 127 2055
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
imp 2054 2060
imp 2061 89
imp 265 2062
imp 404 2063
all 2064
all 2065
imp 2066 441
imp 2067 89
imp 2068 89
imp 246 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
= 7 513
imp 2078 89
all 2079
imp 2080 89
+ 513 1
= 2082 1346
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
imp 2081 2087
imp 2088 89
imp 2089 89
imp 2077 2090
imp 2091 89
imp 2092 89
imp 1668 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 1970 2101
imp 2046 2102
imp 2103 89
imp 1965 2104
imp 2105 89
imp 2106 89
imp 2042 2107
imp 2108 89
imp 1840 1898
imp 1201 2110
imp 2109 2111
all 2112
all 2113
= 2082 51
imp 2115 89
all 2116
imp 2117 89
imp 2118 507
= 231 513
imp 2120 89
all 2121
imp 2122 89
v n15
* 5 2124
s 2125
+ 2126 1
= 2127 272
imp 2128 89
all 2129
imp 2130 89
+ 277 2125
= 127 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 2131 2137
imp 2138 89
imp 265 2139
imp 404 2140
all 2141
all 2142
imp 2143 441
imp 2144 89
imp 2145 89
imp 246 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
= 1704 1670
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
imp 1703 2159
imp 2160 89
imp 2161 89
imp 2154 2162
imp 2163 89
imp 2164 89
imp 1668 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 497 2173
imp 2123 2174
imp 2175 89
imp 1663 2176
imp 2177 89
imp 2178 89
imp 2119 2179
imp 2180 89
imp 2001 1465
imp 1201 2182
imp 2181 2183
all 2184
all 2185
all 2186
spec 1738 127 1781
spec 2187 112 2188
spec 2114 1 2189
spec 2037 17 2190
spec 1960 5 2191
mp 1798 2192 1781
imp 1447 1910
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 1667 2201
imp 1809 2202
imp 2203 89
imp 1782 2204
imp 2205 89
imp 2206 89
imp 1805 2207
imp 2208 89
= 565 5
imp 2210 89
all 2211
imp 2212 89
imp 2209 2213
spec 2214 1 1781
mp 1798 2215 1781
mp 1891 2193 2216
mp 1887 2217 1781
mp 1876 1781 2218
intro 2219
gen 2220
mp 1800 1872 2221
intro 2222
dne 2223
intro 2224
gen 2225
intro 2226
mp 1780 1781 2227
imp 560 89
all 2229
imp 1375 89
all 2231
imp 2232 89
spec 1515 112 1781
spec 2233 5 2234
= 335 17
imp 2236 89
all 2237
imp 2238 89
imp 1894 1715
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 497 2247
imp 1667 2248
imp 2249 89
imp 506 2250
imp 2251 89
imp 2252 89
imp 1893 2253
imp 2254 89
imp 1668 1910
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 1667 2263
imp 1809 2264
imp 2265 89
imp 1662 2266
imp 2267 89
imp 2268 89
imp 1966 2269
imp 2270 89
imp 1379 842
imp 1957 2272
imp 2271 2273
imp 1809 2274
= 112 0
imp 1964 2276
imp 1804 2276
= 6 266
imp 2279 2017
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 1809 2287
imp 1970 2288
imp 2289 89
imp 2278 2290
imp 2291 89
imp 2292 89
imp 2277 2293
imp 2294 89
imp 1703 1876
imp 1699 2296
imp 2295 2297
imp 1970 2298
all 2299
imp 1898 1201
imp 1840 2301
imp 2109 2302
imp 2046 2303
all 2304
all 2305
imp 2001 1749
imp 2181 2307
imp 2123 2308
all 2309
all 2310
all 2311
spec 1756 127 1781
spec 2312 112 2313
spec 2306 5 2314
spec 2300 17 2315
spec 2275 1 2316
mp 1667 2317 1781
mp 2255 2318 1781
mp 560 2319 1781
spec 1958 1 1781
mp 560 2321 1781
mp 1465 2320 2322
mp 2239 1781 2323
intro 2324
gen 2325
mp 2230 2235 2326
intro 2327
dne 2328
intro 2329
gen 2330
intro 2331
mp 1779 2228 2332
intro 2333
gen 2334
gen 2335
intro 2336
gen 2337
intro 2338
imp 117 89
imp 1117 89
imp 2341 1465
spec 221 17 1781
spec 2342 5 2343
spec 181 1 1781
= 1380 5
imp 2346 89
all 2347
imp 2348 89
imp 2349 186
imp 1069 2350
imp 108 1891
imp 2239 2352
all 2353
spec 125 193 1781
spec 2354 112 2355
spec 2351 1 2356
mp 1465 2357 1781
imp 1661 2276
imp 2279 1910
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 1667 2367
imp 1809 2368
imp 2369 89
imp 2359 2370
imp 2371 89
imp 2372 89
imp 2278 2373
imp 2374 89
imp 512 1361
all 2376
all 2377
imp 2378 549
imp 2379 89
imp 2380 89
imp 246 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 2349
imp 132 2390
imp 2375 2391
imp 1809 2392
= 127 0
imp 1964 2394
imp 1804 2394
= 6 400
imp 2397 2017
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 1809 2405
imp 1970 2406
imp 2407 89
imp 2396 2408
imp 2409 89
imp 2410 89
imp 2395 2411
imp 2412 89
= 1380 17
imp 2414 89
all 2415
imp 2416 89
= 1704 5
imp 2418 89
all 2419
imp 2420 89
imp 1699 2421
imp 2417 2422
imp 2413 2423
imp 1970 2424
all 2425
= 1899 5
imp 2427 89
all 2428
imp 2429 89
imp 1840 2430
imp 117 2431
imp 2109 2432
imp 2046 2433
all 2434
all 2435
imp 2001 1117
imp 117 2437
imp 2181 2438
imp 2123 2439
all 2440
all 2441
all 2442
spec 1747 127 1781
spec 2443 112 2444
spec 2436 17 2445
spec 2426 5 2446
spec 2393 1 2447
mp 1667 2448 1781
mp 1731 2449 1781
mp 117 2450 1781
mp 1461 2451 1781
mp 1117 2358 2452
mp 180 2345 2453
intro 2454
mp 2340 2344 2455
intro 2456
intro 2457
intro 2458
intro 2459
gen 2460
gen 2461
gen 2462
gen 2463
gen 2464
mp 1757 2339 2465
intro 2466
imp 505 89
imp 2209 2201
imp 1667 2469
imp 1809 2470
imp 1964 191
= 128 514
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
imp 1465 2477
imp 2478 89
imp 2479 89
imp 2001 2480
imp 2481 89
imp 2482 89
imp 1447 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 313 2491
imp 1970 2492
imp 2493 89
imp 1446 2494
imp 2495 89
imp 2496 89
imp 2472 2497
imp 2498 89
imp 2499 2491
imp 313 2500
imp 1970 2501
all 2502
spec 1502 127 1781
spec 2503 112 2504
spec 2471 17 2505
mp 1667 2506 1781
imp 2349 89
imp 2508 1379
spec 221 112 1781
spec 2509 51 2510
mp 2468 2511 1781
mp 497 2507 2512
mp 1731 2513 1781
= 1704 112
imp 2515 89
all 2516
imp 2517 89
+ 315 1
= 2519 112
imp 2520 89
all 2521
imp 2522 89
* 17 405
= 1899 2524
imp 2525 89
all 2526
imp 2527 89
+ 2524 1
= 2529 5
imp 2530 89
all 2531
imp 2532 89
imp 2533 2430
imp 2528 2534
= 2006 17
imp 2536 89
all 2537
imp 2538 89
= 2006 5
imp 2540 89
all 2541
imp 2542 89
imp 108 2543
imp 2539 2544
all 2545
* 1 400
spec 125 266 1781
spec 2546 2547 2548
spec 2535 17 2549
mp 1708 2550 1781
imp 1597 1685
all 2552
all 2553
+ 533 1
= 2555 1602
imp 2556 89
all 2557
imp 2558 89
+ 1607 266
= 17 2560
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 2559 2565
imp 2566 89
imp 2567 89
imp 2554 2568
imp 2569 89
imp 2570 89
imp 246 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 754 1685
all 2580
all 2581
* 112 513
s 2583
+ 2584 1
= 2585 760
imp 2586 89
all 2587
imp 2588 89
+ 765 2583
= 17 2590
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
imp 2589 2595
imp 2596 89
imp 2597 89
imp 2582 2598
imp 2599 89
imp 2600 89
imp 246 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
= 223 314
imp 2610 89
all 2611
imp 2612 89
= 223 405
imp 2614 89
all 2615
imp 2616 89
= 335 266
imp 2618 89
all 2619
imp 2620 89
s 314
= 169 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 1826
all 2627
all 2628
* 127 1345
s 2630
+ 2631 1
s 533
* 2633 5
s 2634
= 2632 2635
imp 2636 89
all 2637
imp 2638 89
* 1 2635
+ 2640 2630
= 17 2641
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
imp 2639 2646
imp 2647 89
imp 2648 89
imp 2629 2649
imp 2650 89
imp 2651 89
imp 246 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
= 169 513
imp 2661 89
all 2662
imp 2663 89
imp 2664 1826
all 2665
all 2666
* 2622 5
s 2668
= 335 2669
imp 2670 89
all 2671
imp 2672 89
* 1 2669
+ 2674 112
= 17 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 2673 2680
imp 2681 89
imp 2682 89
imp 2667 2683
imp 2684 89
imp 2685 89
imp 246 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 2533
imp 2660 2695
imp 2621 2696
imp 2617 2697
= 223 513
imp 2699 89
all 2700
imp 2701 89
= 565 400
imp 2703 89
all 2704
imp 2705 89
s 405
= 169 2707
imp 2708 89
all 2709
imp 2710 89
imp 2711 1987
all 2712
all 2713
s 750
* 2715 5
s 2716
= 565 2717
imp 2718 89
all 2719
imp 2720 89
* 1 2717
+ 2722 127
= 17 2723
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
imp 2721 2728
imp 2729 89
imp 2730 89
imp 2714 2731
imp 2732 89
imp 2733 89
imp 246 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
= 169 1345
imp 2743 89
all 2744
imp 2745 89
imp 2746 1987
all 2747
all 2748
* 2707 5
s 2750
= 335 2751
imp 2752 89
all 2753
imp 2754 89
* 1 2751
+ 2756 112
= 17 2757
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 2755 2762
imp 2763 89
imp 2764 89
imp 2749 2765
imp 2766 89
imp 2767 89
imp 246 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 108
imp 2742 2777
imp 2706 2778
imp 2702 2779
all 2780
= 223 1345
imp 2782 89
all 2783
imp 2784 89
= 2555 112
imp 2786 89
all 2787
imp 2788 89
s 513
= 169 2790
imp 2791 89
all 2792
imp 2793 89
imp 2794 2063
all 2795
all 2796
s 2622
* 2798 5
s 2799
= 565 2800
imp 2801 89
all 2802
imp 2803 89
* 1 2800
+ 2805 127
= 17 2806
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
imp 2804 2811
imp 2812 89
imp 2813 89
imp 2797 2814
imp 2815 89
imp 2816 89
imp 246 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 512 2063
all 2826
all 2827
imp 2828 549
imp 2829 89
imp 2830 89
imp 246 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 108
imp 2825 2840
imp 2789 2841
imp 2785 2842
all 2843
all 2844
= 223 1669
imp 2846 89
all 2847
imp 2848 89
imp 1597 2140
all 2850
all 2851
imp 2852 1616
imp 2853 89
imp 2854 89
imp 246 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 512 2140
all 2864
all 2865
imp 2866 549
imp 2867 89
imp 2868 89
imp 246 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2877 108
imp 2863 2878
imp 132 2879
imp 2849 2880
all 2881
all 2882
all 2883
spec 1647 400 1781
spec 2884 6 2885
spec 2845 112 2886
spec 2781 2547 2887
spec 2698 17 2888
= 223 230
imp 2890 89
all 2891
imp 2892 89
imp 1253 227
imp 2893 2894
imp 108 227
imp 392 2896
all 2897
spec 125 51 1781
spec 2898 230 2899
spec 2895 400 2900
spec 102 51 1781
mp 2893 2901 2902
mp 1970 2903 1781
mp 2613 2889 2904
= 8 266
imp 2906 89
all 2907
imp 2908 89
= 1 168
refl 6
law 2911
subst 2910 6 127 1781 2912
subst 2909 127 6 2913 1781
mp 1876 2905 2914
imp 512 1826
all 2916
all 2917
imp 2918 549
imp 2919 89
imp 2920 89
imp 246 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
* 112 1345
s 2930
+ 2931 1
= 2932 2635
imp 2933 89
all 2934
imp 2935 89
+ 2640 2930
= 17 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2936 2942
imp 2943 89
imp 2944 89
imp 2629 2945
imp 2946 89
imp 2947 89
imp 246 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2929 2956
imp 754 1987
all 2958
all 2959
* 112 1669
s 2961
+ 2962 1
= 2963 760
imp 2964 89
all 2965
imp 2966 89
+ 765 2961
= 17 2968
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 2967 2973
imp 2974 89
imp 2975 89
imp 2960 2976
imp 2977 89
imp 2978 89
imp 246 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2001 2987
all 2988
spec 1248 400 1781
spec 2989 5 2990
spec 2957 1 2991
mp 1699 2992 1781
mp 2609 2915 2993
mp 2579 2994 1781
mp 2523 2551 2995
intro 2996
mp 1708 1781 1781
intro 2998
intro 2999
mp 1710 1781 3000
intro 3001
dne 3002
mp 1708 2997 3003
intro 3004
mp 1703 1781 1781
intro 3006
intro 3007
mp 1710 1781 3008
intro 3009
dne 3010
mp 1703 3005 3011
intro 3012
mp 1711 1781 1781
intro 3014
intro 3015
mp 1713 1781 3016
intro 3017
dne 3018
mp 1711 3013 3019
intro 3020
mp 1699 1781 1781
intro 3022
intro 3023
mp 1713 1781 3024
intro 3025
dne 3026
mp 1699 3021 3027
intro 3028
mp 1714 1781 1781
intro 3030
intro 3031
mp 1716 1781 3032
intro 3033
dne 3034
mp 1714 3029 3035
intro 3036
mp 1668 1781 1781
intro 3038
intro 3039
mp 1716 1781 3040
intro 3041
dne 3042
mp 1668 3037 3043
intro 3044
mp 1717 3045 1781
mp 2518 1781 3046
intro 3047
gen 3048
mp 1719 1781 3049
intro 3050
dne 3051
mp 2417 1781 3052
intro 3053
gen 3054
mp 1722 2514 3055
intro 3056
dne 3057
mp 1117 1781 3058
intro 3059
imp 227 2349
imp 1661 3061
= 1704 17
imp 3063 89
all 3064
imp 3065 89
imp 108 2421
imp 3066 3067
all 3068
spec 125 112 1781
spec 3069 51 3070
spec 3062 1 3071
mp 505 3072 1781
imp 2389 227
imp 1699 227
all 3075
spec 837 127 1781
spec 2895 127 2900
mp 2893 3078 2902
mp 1667 3079 1781
mp 1639 3077 3080
spec 3076 5 3081
spec 3074 1 3082
mp 1461 3083 1781
mp 227 3073 3084
mp 1117 1781 3085
intro 3086
mp 2468 3060 3087
intro 3088
dne 3089
intro 3090
intro 3091
intro 3092
intro 3093
gen 3094
gen 3095
gen 3096
gen 3097
gen 3098
mp 1748 2467 3099
intro 3100
imp 1661 89
= 335 400
imp 3103 89
all 3104
imp 3105 89
= 335 6
imp 3107 89
all 3108
imp 3109 89
= 565 168
imp 3111 89
all 3112
imp 3113 89
imp 186 2213
imp 3114 3115
= 2555 17
imp 3117 89
all 3118
imp 3119 89
= 2555 5
imp 3121 89
all 3122
imp 3123 89
imp 108 3124
imp 3120 3125
all 3126
spec 125 168 1781
spec 3127 193 3128
spec 3116 266 3129
= 565 6
imp 3131 89
all 3132
imp 3133 89
imp 1117 3134
spec 175 17 1781
spec 3135 1 3136
= 128 17
imp 3138 89
all 3139
imp 3140 89
= 1380 112
imp 3142 89
all 3143
imp 3144 89
+ 750 1
= 3146 2669
imp 3147 89
all 3148
imp 3149 89
+ 2674 400
= 17 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3150 3156
imp 3157 89
imp 3158 89
imp 2667 3159
imp 3160 89
imp 3161 89
imp 246 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 2929 1117
imp 3170 3171
imp 3145 3172
imp 2617 3173
= 1704 127
imp 3175 89
all 3176
imp 3177 89
= 565 2751
imp 3179 89
all 3180
imp 3181 89
+ 2756 127
= 17 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
imp 3182 3188
imp 3189 89
imp 3190 89
imp 2749 3191
imp 3192 89
imp 3193 89
imp 246 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 1597 1987
all 3203
all 3204
imp 3205 1946
imp 3206 89
imp 3207 89
imp 246 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 108
imp 3202 3217
imp 3178 3218
imp 2702 3219
all 3220
= 1899 112
imp 3222 89
all 3223
imp 3224 89
= 169 1669
imp 3226 89
all 3227
imp 3228 89
imp 3229 2063
all 3230
all 3231
* 2790 5
s 3233
= 565 3234
imp 3235 89
all 3236
imp 3237 89
* 1 3234
+ 3239 127
= 17 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3238 3245
imp 3246 89
imp 3247 89
imp 3232 3248
imp 3249 89
imp 3250 89
imp 246 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3259 2840
imp 3225 3260
imp 2785 3261
all 3262
all 3263
spec 2884 112 2885
spec 3264 5 3265
spec 3221 17 3266
spec 3174 1 3267
mp 2613 3268 2904
= 2555 6
imp 3270 89
all 3271
imp 3272 89
imp 3273 2349
spec 898 112 1781
spec 3274 5 3275
subst 3124 127 6 2913 1781
mp 3114 3276 3277
mp 3141 3269 3278
mp 2579 3279 1781
mp 1699 3280 1781
mp 121 3137 3281
mp 3110 3130 3282
mp 1703 3283 1781
intro 3284
mp 1708 3285 3003
intro 3286
mp 1703 3287 3011
intro 3288
mp 1711 3289 3019
intro 3290
mp 1699 3291 3027
intro 3292
mp 1714 3293 3035
intro 3294
mp 1668 3295 3043
intro 3296
mp 1717 3297 1781
mp 3106 1781 3298
intro 3299
gen 3300
mp 1719 1781 3301
intro 3302
dne 3303
mp 1069 1781 3304
intro 3305
gen 3306
mp 1722 2514 3307
intro 3308
dne 3309
intro 3310
imp 2421 89
imp 3312 1703
spec 221 127 1781
spec 3313 51 3314
mp 3102 3315 1781
mp 1667 3311 3316
mp 1465 1781 3317
intro 3318
= 169 17
imp 3320 89
all 3321
imp 3322 89
spec 181 5 1781
= 335 127
imp 3325 89
all 3326
imp 3327 89
imp 1117 1891
imp 3328 3329
imp 108 2213
imp 1930 3331
all 3332
spec 125 6 1781
spec 3333 17 3334
spec 3330 5 3335
mp 1201 3336 1781
= 1 112
imp 2209 191
imp 1661 3339
imp 2499 191
imp 306 3341
all 3342
spec 1652 127 1781
spec 3343 112 3344
spec 3340 17 3345
mp 505 3346 1781
mp 1731 3347 1781
refl 17
law 3349
subst 3338 17 0 3348 3350
spec 97 5 1781
subst 456 0 17 3351 3352
mp 117 3337 3353
mp 3323 3324 3354
intro 3355
dne 3356
mp 1465 1781 3357
intro 3358
mp 2468 3319 3359
intro 3360
dne 3361
mp 1465 1781 3362
intro 3363
imp 1804 3339
imp 1964 3341
all 3366
spec 1656 127 1781
spec 3367 112 3368
spec 3365 17 3369
mp 1661 3370 1781
mp 1731 3371 1781
subst 3338 17 0 3372 3350
subst 456 0 17 3373 3352
mp 117 3337 3374
mp 3323 3324 3375
intro 3376
dne 3377
mp 1465 1781 3378
intro 3379
mp 3102 3364 3380
intro 3381
dne 3382
intro 3383
intro 3384
intro 3385
gen 3386
gen 3387
gen 3388
gen 3389
gen 3390
mp 1739 3101 3391
intro 3392
mp 397 1781 1781
intro 3394
intro 3395
mp 1491 1781 3396
intro 3397
dne 3398
mp 396 3399 1781
intro 3400
intro 3401
gen 3402
gen 3403
gen 3404
mp 1657 3393 3405
intro 3406
mp 1489 1781 1781
intro 3408
intro 3409
mp 1491 1781 3410
intro 3411
dne 3412
mp 1446 1781 1781
intro 3414
intro 3415
mp 1488 3413 3416
intro 3417
dne 3418
mp 306 3419 1781
intro 3420
intro 3421
gen 3422
gen 3423
gen 3424
mp 1653 3407 3425
intro 3426
= 884 5
imp 3428 89
all 3429
imp 3430 89
imp 192 121
imp 3431 3432
spec 1510 5 1781
spec 3433 1 3434
= 1380 127
imp 3436 89
all 3437
imp 3438 89
imp 2664 1361
all 3440
all 3441
= 2555 2669
imp 3443 89
all 3444
imp 3445 89
+ 2674 266
= 17 3447
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
imp 3446 3452
imp 3453 89
imp 3454 89
imp 3442 3455
imp 3456 89
imp 3457 89
imp 246 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 1957 3431
imp 3466 3467
imp 3439 3468
= 1704 266
imp 3470 89
all 3471
imp 3472 89
imp 2746 1685
all 3474
all 3475
imp 3476 3191
imp 3477 89
imp 3478 89
imp 246 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 2664 1685
all 3488
all 3489
imp 3490 2683
imp 3491 89
imp 3492 89
imp 246 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 1507
imp 3487 3502
imp 3473 3503
all 3504
imp 3229 1826
all 3506
all 3507
imp 3508 3248
imp 3509 89
imp 3510 89
imp 246 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 2929 1507
imp 3519 3520
imp 3225 3521
all 3522
all 3523
imp 3205 1616
imp 3525 89
imp 3526 89
imp 246 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 512 1987
all 3536
all 3537
imp 3538 549
imp 3539 89
imp 3540 89
imp 246 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3549 1507
imp 3535 3550
imp 132 3551
all 3552
all 3553
all 3554
spec 1634 127 1781
spec 3555 112 3556
spec 3524 17 3557
spec 3505 5 3558
spec 3469 1 3559
mp 132 3560 1781
mp 1627 3561 1781
mp 560 3562 1781
mp 1507 3435 3563
= 0 1
imp 3565 89
imp 227 3566
spec 189 0 1781
spec 3567 1 3568
imp 1957 227
mp 1639 3077 1781
spec 3076 17 3571
spec 3570 1 3572
mp 560 3573 1781
mp 227 3569 3574
= 1 5
refl 1
law 3577
subst 3576 1 0 1781 3578
mp 3565 3575 3579
intro 3580
mp 192 3564 3581
intro 3582
intro 3583
intro 3584
intro 3585
gen 3586
gen 3587
gen 3588
gen 3589
gen 3590
mp 1648 3427 3591
intro 3592
imp 1699 89
all 3594
imp 1840 89
all 3596
imp 3597 89
spec 1515 266 1781
spec 3598 1 3599
* 127 1
= 3601 112
imp 3602 89
all 3603
imp 3604 89
* 266 1
= 3606 5
imp 3607 89
all 3608
imp 3609 89
imp 3490 3455
imp 3611 89
imp 3612 89
imp 246 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
* 400 112
s 3622
+ 3623 1
= 3624 2669
imp 3625 89
all 3626
imp 3627 89
+ 2674 3622
= 17 3629
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
imp 3628 3634
imp 3635 89
imp 3636 89
imp 3490 3637
imp 3638 89
imp 3639 89
imp 246 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 2746 1826
all 3649
all 3650
* 314 127
s 3652
+ 3653 1
= 3654 2751
imp 3655 89
all 3656
imp 3657 89
+ 2756 3652
= 17 3659
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 3658 3664
imp 3665 89
imp 3666 89
imp 3651 3667
imp 3668 89
imp 3669 89
imp 246 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3651 2765
imp 3679 89
imp 3680 89
imp 246 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
* 127 5
= 3690 1
imp 3689 3691
imp 3678 3692
imp 3229 1987
all 3694
all 3695
imp 3696 3248
imp 3697 89
imp 3698 89
imp 246 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
= 335 3234
imp 3708 89
all 3709
imp 3710 89
+ 3239 112
= 17 3712
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
imp 3711 3717
imp 3718 89
imp 3719 89
imp 3696 3720
imp 3721 89
imp 3722 89
imp 246 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3731 104
imp 3707 3732
all 3733
imp 2828 1529
imp 3735 89
imp 3736 89
imp 246 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 2839 104
imp 3745 3746
all 3747
all 3748
spec 1545 400 1781
spec 3749 127 3750
spec 3734 884 3751
spec 3693 17 3752
imp 1069 1826
all 3754
all 3755
* 334 5
s 3757
= 3654 3758
imp 3759 89
all 3760
imp 3761 89
* 1 3758
+ 3763 3652
= 17 3764
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
imp 3762 3769
imp 3770 89
imp 3771 89
imp 3756 3772
imp 3773 89
imp 3774 89
imp 246 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
+ 1669 314
= 169 3784
imp 3785 89
all 3786
imp 3787 89
imp 3788 1826
all 3789
all 3790
* 314 112
s 3792
+ 3793 1
+ 513 266
s 3795
* 3796 5
s 3797
= 3794 3798
imp 3799 89
all 3800
imp 3801 89
* 1 3798
+ 3803 3792
= 17 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 3802 3809
imp 3810 89
imp 3811 89
imp 3791 3812
imp 3813 89
imp 3814 89
imp 246 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 2929 3823
+ 1810 400
= 169 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 1987
all 3830
all 3831
* 405 112
s 3833
+ 3834 1
+ 1345 127
s 3836
* 3837 5
s 3838
= 3835 3839
imp 3840 89
all 3841
imp 3842 89
* 1 3839
+ 3844 3833
= 17 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 3843 3850
imp 3851 89
imp 3852 89
imp 3832 3853
imp 3854 89
imp 3855 89
imp 246 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 2001 3864
all 3865
= 3146 2751
imp 3867 89
all 3868
imp 3869 89
+ 2756 400
= 17 3871
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
imp 3870 3876
imp 3877 89
imp 3878 89
imp 3476 3879
imp 3880 89
imp 3881 89
imp 246 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3508 3720
imp 3891 89
imp 3892 89
imp 246 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
+ 1971 400
= 169 3902
imp 3903 89
all 3904
imp 3905 89
imp 3906 2063
all 3907
all 3908
+ 1669 127
s 3910
* 3911 5
s 3912
= 1557 3913
imp 3914 89
all 3915
imp 3916 89
* 1 3913
+ 3918 1555
= 17 3919
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 3917 3924
imp 3925 89
imp 3926 89
imp 3909 3927
imp 3928 89
imp 3929 89
imp 246 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 2077 3938
all 3939
all 3940
imp 3901 3941
imp 1551 2140
all 3943
all 3944
imp 3945 1575
imp 3946 89
imp 3947 89
imp 246 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 2154 3956
all 3957
all 3958
imp 2001 3959
all 3960
spec 1592 400 1781
spec 3961 266 3962
spec 3942 112 3963
mp 3890 3964 1781
spec 3866 5 3965
spec 3824 1 3966
mp 1699 3967 1781
subst 3783 1037 127 1781 3968
mp 3648 3753 3969
mp 3621 3970 1781
= 884 884
= 3601 3690
imp 3973 89
spec 3974 1 1781
refl 884
law 3976
mp 3972 3975 3977
intro 3978
subst 3610 884 17 3971 3979
mp 3605 1781 3980
intro 3981
gen 3982
mp 3595 3600 3983
intro 3984
dne 3985
mp 888 1781 3986
intro 3987
gen 3988
mp 131 1781 3989
intro 3990
dne 3991
intro 3992
intro 3993
intro 3994
gen 3995
gen 3996
gen 3997
gen 3998
gen 3999
mp 1635 3593 4000
intro 4001
imp 754 529
all 4003
all 4004
imp 4005 774
imp 4006 89
imp 4007 89
imp 246 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
+ 405 750
= 169 4017
imp 4018 89
all 4019
imp 4020 89
imp 4021 529
all 4022
all 4023
+ 400 425
s 4025
* 4026 5
s 4027
= 1557 4028
imp 4029 89
all 4030
imp 4031 89
* 1 4028
+ 4033 1555
= 17 4034
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
imp 4032 4039
imp 4040 89
imp 4041 89
imp 4024 4042
imp 4043 89
imp 4044 89
imp 246 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4016 4053
all 4054
imp 1588 4055
all 4056
imp 250 421
all 4058
all 4059
imp 4060 348
imp 4061 89
imp 4062 89
imp 246 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
+ 314 0
= 169 4072
imp 4073 89
all 4074
imp 4075 89
imp 4076 421
all 4077
all 4078
* 127 112
s 4080
+ 4081 1
+ 266 0
s 4083
* 4084 5
s 4085
= 4082 4086
imp 4087 89
all 4088
imp 4089 89
* 1 4086
+ 4091 4080
= 17 4092
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
imp 4090 4097
imp 4098 89
imp 4099 89
imp 4079 4100
imp 4101 89
imp 4102 89
imp 246 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4071 4111
all 4112
ind 1588
+ 405 0
= 169 4115
imp 4116 89
all 4117
imp 4118 89
imp 4119 529
all 4120
all 4121
+ 400 0
s 4123
* 4124 5
s 4125
= 335 4126
imp 4127 89
all 4128
imp 4129 89
* 1 4126
+ 4131 112
= 17 4132
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 4130 4137
imp 4138 89
imp 4139 89
imp 4122 4140
imp 4141 89
imp 4142 89
imp 246 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
= 1 69
= 70 17
imp 250 529
all 4154
all 4155
imp 4156 348
imp 4157 89
imp 4158 89
imp 246 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 723
spec 725 112 1781
spec 4168 1 4169
mp 4071 4170 1781
subst 3576 1 51 4171 3578
spec 53 5 1781
subst 4153 51 1 4172 4173
refl 59
law 4175
subst 4152 59 5 4174 4176
imp 1069 529
all 4178
all 4179
= 2555 3758
imp 4181 89
all 4182
imp 4183 89
+ 3763 266
= 17 4185
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
imp 4184 4190
imp 4191 89
imp 4192 89
imp 4180 4193
imp 4194 89
imp 4195 89
imp 246 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
+ 17 0
+ 112 0
= 1 4206
add0 17
law 4208
refl 4205
law 4210
subst 4207 4205 17 4209 4211
subst 4204 17 4205 4212 1781
subst 4151 5 59 4177 4213
intro 4214
gen 4215
mp 4113 4114 4216
* 1 266
= 5 4218
imp 4219 89
imp 2389 4220
imp 4221 89
imp 4222 89
all 4223
imp 2626 1361
all 4225
all 4226
= 335 2635
imp 4228 89
all 4229
imp 4230 89
+ 2640 112
= 17 4232
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 4231 4237
imp 4238 89
imp 4239 89
imp 4227 4240
imp 4241 89
imp 4242 89
imp 246 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 2554 1946
imp 4252 89
imp 4253 89
imp 246 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
= 5 2547
imp 4263 89
imp 4262 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4251 4269
imp 2582 774
imp 4271 89
imp 4272 89
imp 246 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
* 1 314
= 5 4282
imp 4283 89
imp 2929 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4281 4289
all 4290
spec 810 127 1781
spec 4291 5 4292
spec 4270 1 4293
mp 4016 4294 1781
+ 513 2622
= 169 4296
imp 4297 89
all 4298
imp 4299 89
imp 4300 1361
all 4301
all 4302
* 400 127
s 4304
+ 4305 1
+ 314 533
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
imp 246 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
+ 1345 2707
= 169 4336
imp 4337 89
all 4338
imp 4339 89
imp 4340 1685
all 4341
all 4342
s 4017
* 4344 5
s 4345
= 335 4346
imp 4347 89
all 4348
imp 4349 89
* 1 4346
+ 4351 112
= 17 4352
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
imp 4350 4357
imp 4358 89
imp 4359 89
imp 4343 4360
imp 4361 89
imp 4362 89
imp 246 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
* 884 266
* 3690 400
= 4373 1
* 112 4218
* 127 693
= 4376 3601
= 1 17
refl 5
law 4379
subst 4378 5 4218 1781 4380
refl 4375
law 4382
subst 4377 4218 5 4381 4383
* 1 1219
= 1 4376
= 4376 1
* 800 266
* 457 1
* 5 3601
= 4389 4390
spec 86 1 1781
spec 85 112 4392
spec 4391 266 4393
= 4373 2547
* 1 127
= 3601 4396
spec 66 112 1781
spec 4397 1 4398
refl 4372
law 4400
subst 4395 884 800 4399 4401
= 1 4373
* 3690 1
* 127 59
= 4404 4405
* 266 5
* 4407 1
* 266 59
= 4408 4409
all 4410
spec 86 112 1781
spec 4411 1 4412
spec 4406 266 4413
subst 4403 4372 4375 4414 4401
subst 4387 4372 4388 4402 4415
subst 4387 4388 4385 4394 4416
subst 4386 4375 4385 4417 4383
subst 4374 4388 4385 4394 4402
subst 4374 4385 4375 4418 4419
subst 4374 4375 148 4384 4420
imp 1069 1685
all 4422
all 4423
* 3652 513
s 4425
+ 4426 1
= 4427 3758
imp 4428 89
all 4429
imp 4430 89
+ 3763 4425
= 17 4432
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
imp 4431 4437
imp 4438 89
imp 4439 89
imp 4424 4440
imp 4441 89
imp 4442 89
imp 246 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
s 133
+ 127 168
+ 266 112
s 4454
= 4455 1
+ 17 127
+ 51 4457
+ 266 334
= 1 4459
= 4459 1
+ 51 17
+ 127 4462
+ 51 112
+ 266 4464
= 4465 1
+ 51 133
+ 51 4454
= 4468 223
+ 1 266
= 1380 4470
spec 15 127 1781
spec 4471 17 4472
refl 4467
law 4474
subst 4469 133 4457 4473 4475
+ 266 223
+ 51 1380
= 4477 4478
+ 400 8
+ 5 1704
= 4480 4481
all 4482
spec 34 127 1781
spec 4483 51 4484
spec 4479 17 4485
subst 4466 4467 4458 4476 4486
= 4459 1380
= 334 1
+ 17 51
+ 1 112
= 113 4491
spec 15 17 1781
spec 4492 51 4493
+ 112 51
= 1 4495
= 4495 1
s 4205
s 4206
= 4499 193
refl 4498
law 4501
subst 4500 4205 17 4209 4502
addS 17 0
law 4504
subst 4497 4498 168 4503 4505
refl 4490
law 4507
subst 4496 4490 168 4506 4508
subst 4489 4490 4462 4494 4509
refl 4453
law 4511
subst 4488 168 4462 4510 4512
subst 4461 4463 4458 4487 4513
subst 4460 4453 4458 4514 4512
+ 4457 51
+ 112 266
+ 4517 51
= 4518 1
+ 51 127
+ 17 4520
+ 112 223
+ 51 113
= 4522 4523
+ 127 8
+ 5 128
= 4525 4526
all 4527
spec 34 17 1781
spec 4528 51 4529
spec 4524 127 4530
+ 127 51
+ 17 4532
+ 266 51
+ 112 4534
= 4535 113
spec 4471 51 4472
refl 4533
law 4538
subst 4536 4532 4520 4537 4539
+ 4517 1
+ 112 1380
= 4541 4542
+ 127 5
+ 4544 1
= 4545 4525
all 4546
spec 23 17 1781
spec 4547 127 4548
spec 4543 51 4549
subst 4519 4533 4521 4540 4550
subst 4519 4521 4458 4531 4551
s 4457
= 1 4518
+ 4457 0
s 4555
+ 4517 0
s 4557
= 4558 193
add0 4457
law 4560
refl 4556
law 4562
subst 4559 4555 4457 4561 4563
addS 4457 0
law 4565
subst 4519 4556 4553 4564 4566
refl 4516
law 4568
subst 4554 4516 4553 4567 4569
= 4455 193
refl 4452
law 4572
subst 4571 133 4457 4473 4573
subst 4456 4553 4516 4570 4574
subst 4456 4516 4458 4552 4575
subst 4456 4458 4453 4515 4576
+ 513 314
= 169 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 1361
all 4583
all 4584
+ 314 266
s 4586
* 4587 5
s 4588
= 3624 4589
imp 4590 89
all 4591
imp 4592 89
* 1 4589
+ 4594 3622
= 17 4595
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
imp 4593 4600
imp 4601 89
imp 4602 89
imp 4585 4603
imp 4604 89
imp 4605 89
imp 246 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
+ 1345 405
= 169 4615
imp 4616 89
all 4617
imp 4618 89
imp 4619 1685
all 4620
all 4621
s 1547
* 4623 5
s 4624
= 335 4625
imp 4626 89
all 4627
imp 4628 89
* 1 4625
+ 4630 112
= 17 4631
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 4629 4636
imp 4637 89
imp 4638 89
imp 4622 4639
imp 4640 89
imp 4641 89
imp 246 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
s 4615
= 169 4651
imp 4652 89
all 4653
imp 4654 89
imp 4655 1685
all 4656
all 4657
s 4623
* 4659 5
s 4660
= 2585 4661
imp 4662 89
all 4663
imp 4664 89
* 1 4661
+ 4666 2583
= 17 4667
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
imp 4665 4672
imp 4673 89
imp 4674 89
imp 4658 4675
imp 4676 89
imp 4677 89
imp 246 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4650 4686
imp 754 1826
all 4688
all 4689
= 2932 760
imp 4691 89
all 4692
imp 4693 89
+ 765 2930
= 17 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
imp 4694 4700
imp 4701 89
imp 4702 89
imp 4690 4703
imp 4704 89
imp 4705 89
imp 246 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 1840 4714
all 4715
spec 1248 266 1781
spec 4716 133 4717
spec 4687 884 4718
= 3794 4625
imp 4720 89
all 4721
imp 4722 89
+ 4630 3792
= 17 4724
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
imp 4723 4729
imp 4730 89
imp 4731 89
imp 4622 4732
imp 4733 89
imp 4734 89
imp 246 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 4262 4743
spec 4744 1 1781
mp 2389 4745 1781
mp 4614 4719 4746
subst 4451 4452 4453 4577 4747
subst 4371 4372 148 4421 4748
intro 4749
mp 4219 1781 1781
intro 4751
intro 4752
mp 4221 1781 4753
intro 4754
dne 4755
mp 4219 4750 4756
intro 4757
mp 2389 1781 1781
intro 4759
intro 4760
mp 4221 1781 4761
intro 4762
dne 4763
mp 2389 4758 4764
intro 4765
mp 4222 4766 1781
mp 4335 1781 4767
intro 4768
gen 4769
mp 4224 4295 4770
intro 4771
dne 4772
intro 4773
gen 4774
intro 4775
gen 4776
mp 4057 4217 4777
intro 4778
gen 4779
gen 4780
gen 4781
mp 1593 4002 4782
intro 4783
imp 2626 421
all 4785
all 4786
= 565 2635
imp 4788 89
all 4789
imp 4790 89
+ 2640 127
= 17 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 4791 4797
imp 4798 89
imp 4799 89
imp 4787 4800
imp 4801 89
imp 4802 89
imp 246 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4787 4240
imp 4812 89
imp 4813 89
imp 246 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4822 104
imp 4811 4823
all 4824
all 4825
imp 1544 4826
all 4827
= 565 233
imp 4829 89
all 4830
imp 4831 89
+ 238 127
= 17 4833
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
imp 4832 4838
imp 4839 89
imp 4840 89
imp 333 4841
imp 4842 89
imp 4843 89
imp 246 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 359 104
imp 4852 4853
all 4854
all 4855
ind 1544
= 17 1
imp 4071 723
spec 725 17 1781
spec 4859 1 4860
mp 359 4861 1781
subst 3576 1 51 4862 3578
spec 4859 5 4860
mp 4852 4864 1781
subst 4858 51 1 4863 4865
intro 4866
intro 4867
gen 4868
gen 4869
mp 4856 4857 4870
imp 1600 1946
imp 4872 89
imp 4873 89
imp 246 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
= 17 4396
imp 4883 89
imp 4882 4884
imp 4885 89
imp 4886 89
all 4887
imp 2711 529
all 4889
all 4890
= 335 2717
imp 4892 89
all 4893
imp 4894 89
+ 2722 112
= 17 4896
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
imp 4895 4901
imp 4902 89
imp 4903 89
imp 4891 4904
imp 4905 89
imp 4906 89
imp 246 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 3442 2683
imp 4916 89
imp 4917 89
imp 246 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 4220
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4915 4931
imp 754 1361
all 4933
all 4934
imp 4935 774
imp 4936 89
imp 4937 89
imp 246 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 512 1685
all 4947
all 4948
imp 4949 549
imp 4950 89
imp 4951 89
imp 246 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 4264
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 4946 4965
all 4966
spec 810 112 1781
spec 4967 17 4968
spec 4932 5 4969
mp 4811 4970 1781
= 17 4218
imp 4972 89
imp 4926 4973
imp 4974 89
imp 4975 89
all 4976
imp 4891 2731
imp 4978 89
imp 4979 89
imp 246 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 2794 1361
all 4989
all 4990
= 335 2800
imp 4992 89
all 4993
imp 4994 89
+ 2805 112
= 17 4996
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
imp 4995 5001
imp 5002 89
imp 5003 89
imp 4991 5004
imp 5005 89
imp 5006 89
imp 246 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 3476 2765
imp 5016 89
imp 5017 89
imp 246 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 5026 4264
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 5015 5031
spec 4291 112 4292
spec 5032 5 5033
mp 4988 5034 1781
= 112 17
= 127 1
* 17 400
= 5038 1
mp 4972 1781 1781
intro 5040
intro 5041
mp 4974 1781 5042
intro 5043
dne 5044
subst 3338 17 4218 5045 3350
= 5038 2547
= 565 2669
imp 5048 89
all 5049
imp 5050 89
+ 2674 127
= 17 5052
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
imp 5051 5057
imp 5058 89
imp 5059 89
imp 3442 5060
imp 5061 89
imp 5062 89
imp 246 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
= 2555 2751
imp 5072 89
all 5073
imp 5074 89
+ 2756 266
= 17 5076
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
imp 5075 5081
imp 5082 89
imp 5083 89
imp 3476 5084
imp 5085 89
imp 5086 89
imp 246 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5026 4858
imp 5095 5096
imp 3901 104
imp 3519 5098
all 5099
spec 5100 5 1781
spec 5097 1 5101
= 112 267
imp 5103 89
imp 5071 5104
mp 5071 1781 1781
intro 5106
intro 5107
mp 5105 1781 5108
intro 5109
dne 5110
mp 5071 5102 5111
mp 4926 1781 1781
intro 5113
intro 5114
mp 4974 1781 5115
intro 5116
dne 5117
mp 4926 5112 5118
refl 267
law 5120
subst 5047 5 1 5119 5121
subst 5039 4218 17 5046 5122
mp 5103 1781 1781
intro 5124
intro 5125
mp 5105 1781 5126
intro 5127
dne 5128
subst 5037 267 17 5123 5129
mp 5036 1781 5130
intro 5131
gen 5132
mp 4977 5035 5133
intro 5134
dne 5135
mp 37 1781 5136
intro 5137
gen 5138
mp 4888 4971 5139
intro 5140
dne 5141
intro 5142
intro 5143
gen 5144
gen 5145
intro 5146
gen 5147
mp 4828 4871 5148
gen 5149
mp 1546 4784 5150
intro 5151
imp 785 89
all 5153
imp 5154 89
imp 1514 5155
all 5156
imp 722 89
all 5158
imp 5159 89
ind 1514
spec 5158 51 1781
spec 301 1 1781
mp 301 5162 5163
intro 5164
mp 5160 5161 5165
imp 4822 89
all 5167
imp 5168 89
* 1 17
spec 5167 5170 1781
* 112 400
s 5172
+ 5173 1
= 5174 2635
imp 5175 89
all 5176
imp 5177 89
+ 2640 5172
= 17 5179
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 5178 5184
imp 5185 89
imp 5186 89
imp 4787 5187
imp 5188 89
imp 5189 89
imp 246 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 799 5198
* 112 314
s 5200
+ 5201 1
= 5202 760
imp 5203 89
all 5204
imp 5205 89
+ 765 5200
= 17 5207
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
imp 5206 5212
imp 5213 89
imp 5214 89
imp 4005 5215
imp 5216 89
imp 5217 89
imp 246 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 1461 5226
all 5227
spec 1248 17 1781
spec 5228 5 5229
spec 5199 1 5230
mp 833 5231 1781
mp 1245 5171 5232
intro 5233
mp 5169 1781 5234
intro 5235
gen 5236
mp 1513 1781 5237
intro 5238
dne 5239
intro 5240
gen 5241
mp 5157 5166 5242
gen 5243
mp 1516 5152 5244
intro 5245
+ 148 1
= 5247 17
imp 5248 89
all 5249
imp 5250 89
= 113 148
imp 5252 89
all 5253
imp 5254 89
= 128 146
imp 5256 89
all 5257
imp 5258 89
= 147 5
imp 5260 89
all 5261
imp 5262 89
imp 5263 1117
imp 5259 5264
imp 108 2349
imp 2417 5266
all 5267
spec 125 17 1781
spec 5268 70 5269
spec 5265 5 5270
= 128 3690
imp 5272 89
all 5273
imp 5274 89
imp 227 5275
spec 905 17 1781
spec 5276 1 5277
imp 3566 227
imp 97 5279
spec 210 0 1781
spec 5280 1 5281
spec 97 1 1781
mp 97 5282 5283
refl 0
law 5285
subst 191 0 1 1781 5286
mp 191 1781 5287
intro 5288
mp 3566 5284 5289
mp 227 5278 5290
mp 5255 5271 5291
= 148 1
imp 5293 5263
spec 110 70 1781
spec 5294 5 5295
mp 1504 5296 1781
mp 5251 5292 5297
intro 5298
* 17 0
mul0 17
law 5301
= 148 884
refl 70
law 5304
subst 5303 1 0 1781 5305
subst 5293 5300 0 5302 5306
= 1 148
subst 5308 70 5 1781 5305
subst 4858 70 0 5307 5309
mp 398 1781 5310
intro 5311
mp 192 5299 5312
mp 117 1781 5313
intro 5314
gen 5315
mp 1506 1781 5316
intro 5317
dne 5318
intro 5319
intro 5320
gen 5321
gen 5322
mp 1511 5246 5323
intro 5324
mp 1486 1781 1781
intro 5326
intro 5327
mp 1488 3413 5328
intro 5329
dne 5330
mp 388 5331 1781
mp 313 5332 1781
intro 5333
intro 5334
intro 5335
gen 5336
gen 5337
gen 5338
mp 1503 5325 5339
intro 5340
imp 306 89
imp 1296 89
spec 228 1 1781
spec 2895 1 2900
mp 2893 5345 2902
mp 1253 5346 1781
mp 227 5344 5347
imp 1776 89
all 5349
imp 5350 89
= 335 267
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 456 5356
imp 5357 89
imp 5358 89
imp 1461 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 392 5364
imp 497 5365
imp 5366 89
imp 399 5367
imp 5368 89
imp 5369 89
imp 1760 5370
imp 5371 89
imp 5372 89
all 5373
= 335 693
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
imp 456 5379
imp 5380 89
imp 5381 89
imp 1375 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 392 5387
imp 1667 5388
imp 5389 89
imp 399 5390
imp 5391 89
imp 5392 89
imp 1782 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
spec 1336 17 1781
spec 5398 1 5399
imp 1800 89
imp 507 191
= 565 693
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
imp 564 5407
imp 5408 89
imp 5409 89
imp 1375 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 501 5415
imp 1667 5416
imp 5417 89
imp 5402 5418
imp 5419 89
imp 5420 89
imp 1782 5421
imp 5422 89
imp 5423 5415
imp 501 5424
imp 1667 5425
= 335 315
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
imp 456 5431
imp 5432 89
imp 5433 89
imp 1699 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 392 5439
imp 1809 5440
imp 5441 89
imp 399 5442
imp 5443 89
imp 5444 89
imp 1805 5445
imp 5446 89
imp 5447 5439
imp 392 5448
imp 1809 5449
all 5450
spec 483 112 1781
spec 5451 5 5452
spec 5426 1 5453
mp 497 5454 1781
= 231 168
imp 5456 89
all 5457
imp 5458 89
= 231 6
imp 5460 89
all 5461
imp 5462 89
imp 5463 227
spec 898 51 1781
spec 5464 5 5465
subst 1253 17 6 1781 1781
mp 5459 5466 5467
mp 392 5455 5468
mp 5372 5469 1781
imp 2209 89
all 5471
imp 5472 89
imp 1661 1254
imp 1344 1715
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 497 5482
imp 1667 5483
imp 5484 89
imp 1342 5485
imp 5486 89
imp 5487 89
imp 5474 5488
imp 5489 89
spec 5471 6 1781
= 168 0
imp 1804 5492
imp 1661 5492
= 6 425
imp 5495 1910
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 1667 5503
imp 1809 5504
imp 5505 89
imp 5494 5506
imp 5507 89
imp 5508 89
imp 5493 5509
imp 5510 89
imp 1384 5511
imp 1379 5512
imp 2389 5513
imp 1667 5514
imp 1809 5515
imp 1964 1254
imp 1804 1254
imp 1344 2017
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 1809 5526
imp 1970 5527
imp 5528 89
imp 5518 5529
imp 5530 89
imp 5531 89
imp 5517 5532
imp 5533 89
imp 1708 5534
imp 1703 5535
imp 1699 5536
imp 1809 5537
imp 1970 5538
all 5539
= 113 406
imp 5541 89
all 5542
imp 5543 89
imp 2041 1254
= 1380 1346
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
imp 1379 5550
imp 5551 89
imp 5552 89
imp 2077 5553
imp 5554 89
imp 5555 89
imp 1344 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 388 5564
imp 2046 5565
imp 5566 89
imp 1343 5567
imp 5568 89
imp 5569 89
imp 5545 5570
imp 5571 89
imp 5544 5572
imp 1000 5573
imp 1840 5574
imp 388 5575
imp 2046 5576
all 5577
all 5578
spec 1415 127 1781
spec 5579 112 5580
spec 5540 5 5581
spec 5516 1 5582
mp 1667 5583 1781
mp 497 5584 1781
mp 1461 5585 1781
= 1 127
refl 112
law 5588
subst 5587 112 168 1781 5589
spec 175 1 1781
spec 174 17 5591
mp 456 5592 1781
subst 186 168 112 5590 5593
mp 1465 5586 5594
= 8 5038
imp 5596 89
all 5597
imp 5598 89
subst 5599 168 112 5590 1781
mp 1469 5595 5600
mp 5490 5491 5601
intro 5602
intro 5603
mp 5355 1781 1781
intro 5605
intro 5606
mp 5357 1781 5607
intro 5608
dne 5609
mp 5355 5604 5610
intro 5611
mp 456 1781 1781
intro 5613
intro 5614
mp 5357 1781 5615
intro 5616
dne 5617
mp 456 5612 5618
intro 5619
mp 5358 1781 1781
intro 5621
intro 5622
mp 5360 1781 5623
intro 5624
dne 5625
mp 5358 5620 5626
intro 5627
mp 1461 1781 1781
intro 5629
intro 5630
mp 5360 1781 5631
intro 5632
dne 5633
mp 1461 5628 5634
intro 5635
mp 5361 5636 1781
mp 5473 1781 5637
intro 5638
gen 5639
mp 5363 5470 5640
intro 5641
dne 5642
mp 5401 1781 5643
intro 5644
gen 5645
mp 5374 5400 5646
intro 5647
dne 5648
mp 5351 1781 5649
intro 5650
gen 5651
mp 196 5348 5652
intro 5653
dne 5654
intro 5655
spec 221 1 1781
spec 220 51 5657
mp 5343 5658 1781
mp 1253 5656 5659
intro 5660
imp 914 1000
spec 221 5 1781
spec 5662 51 5663
mp 5342 5664 1781
mp 313 5661 5665
mp 1495 1781 5666
intro 5667
spec 1493 0 1781
imp 396 307
= 113 267
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
imp 1000 5675
imp 5676 89
imp 5677 89
imp 1461 5678
imp 5679 89
imp 5680 89
imp 1254 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 1253 5689
imp 388 5690
imp 5691 89
imp 1297 5692
imp 5693 89
imp 5694 89
imp 5670 5695
imp 5696 89
imp 1296 5697
spec 1441 5 1781
spec 5698 1 5699
mp 1296 5700 1781
mp 1439 5669 5701
intro 5702
mp 1495 1781 5703
intro 5704
mp 5343 5668 5705
intro 5706
dne 5707
mp 1495 1781 5708
intro 5709
imp 396 5697
spec 1444 5 1781
spec 5711 1 5712
mp 306 5713 1781
mp 1439 5669 5714
intro 5715
mp 1495 1781 5716
intro 5717
mp 5342 5710 5718
intro 5719
dne 5720
gen 5721
gen 5722
mp 1497 5341 5723
intro 5724
intro 5286
mp 308 1781 5726
mp 1297 1781 5726
= 231 51
imp 5729 89
all 5730
imp 5731 89
spec 181 51 1781
imp 121 1253
imp 388 5734
imp 108 1253
imp 313 5736
all 5737
spec 125 230 1781
spec 5738 5 5739
spec 5735 51 5740
mp 313 5741 1781
mp 306 5742 1781
mp 5732 5733 5743
intro 5744
dne 5745
intro 5746
intro 5747
mp 1433 5728 5748
intro 5749
mp 1436 5727 5750
intro 5751
intro 5752
gen 5753
gen 5754
mp 1445 5725 5755
intro 5756
spec 5738 1 5739
spec 5737 51 5758
mp 1253 5759 1781
mp 1296 5760 1781
mp 5732 5733 5761
intro 5762
dne 5763
intro 5764
intro 5765
mp 1433 5728 5766
intro 5767
mp 1436 5727 5768
intro 5769
intro 5770
gen 5771
gen 5772
mp 1442 5757 5773
intro 5774
imp 2349 1253
imp 1667 5776
spec 5738 112 5739
spec 5777 51 5778
mp 497 5779 1781
mp 505 5780 1781
mp 5732 5733 5781
intro 5782
dne 5783
intro 5784
mp 1342 1781 5785
imp 1117 1253
imp 497 5787
spec 5738 17 5739
spec 5788 51 5789
mp 388 5790 1781
mp 396 5791 1781
mp 5732 5733 5792
intro 5793
dne 5794
intro 5795
mp 1343 1781 5796
= 168 168
imp 560 1473
imp 5799 89
imp 5800 89
imp 5798 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
spec 1397 5 1781
= 6 6
imp 5808 1423
imp 5809 89
spec 5804 1 1781
mp 5808 1781 2912
mp 452 1781 1781
mp 1000 1781 1781
mp 1341 5814 1781
intro 5815
mp 1419 5813 5816
intro 5817
mp 1422 5812 5818
intro 5819
mp 5810 5811 5820
intro 5821
mp 5806 5807 5822
intro 5823
intro 5824
intro 5825
mp 1401 5797 5826
intro 5827
mp 1404 5786 5828
intro 5829
intro 5830
intro 5831
intro 5832
intro 5833
intro 5834
gen 5835
gen 5836
gen 5837
gen 5838
mp 1416 5775 5839
intro 5840
spec 198 1 1781
mp 192 5842 1781
imp 1461 573
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 501 5848
imp 497 5849
imp 5850 89
imp 5402 5851
imp 5852 89
imp 5853 89
imp 1760 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
subst 4378 5 193 1781 4380
= 1265 693
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
imp 1263 5865
imp 5866 89
imp 5867 89
imp 1375 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 1259 5873
imp 1667 5874
imp 5875 89
imp 1255 5876
imp 5877 89
imp 5878 89
imp 1782 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
spec 1291 17 1781
imp 396 89
spec 2342 51 2343
mp 5886 5887 1781
mp 388 5885 5888
spec 5884 1 5889
subst 5398 193 5 5860 5890
mp 5859 1781 5891
intro 5892
gen 5893
mp 196 5843 5894
intro 5895
dne 5896
mp 1335 1781 5897
intro 5898
spec 1333 0 1781
imp 4071 865
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 227 5905
imp 388 5906
imp 5907 89
imp 309 5908
imp 5909 89
imp 5910 89
imp 5670 5911
imp 5912 89
spec 1328 5 1781
subst 5913 0 1 3579 5914
mp 381 5900 5915
intro 5916
mp 1335 1781 5917
intro 5918
mp 192 5899 5919
intro 5920
dne 5921
mp 1335 1781 5922
intro 5923
imp 396 5913
spec 1331 5 1781
spec 5925 1 5926
mp 306 5927 1781
mp 381 5900 5928
intro 5929
mp 1335 1781 5930
intro 5931
mp 5342 5924 5932
intro 5933
dne 5934
gen 5935
gen 5936
mp 1337 5841 5937
intro 5938
mp 309 1781 5726
mp 375 5940 5748
intro 5941
mp 378 5727 5942
intro 5943
intro 5944
gen 5945
gen 5946
mp 1332 5939 5947
intro 5948
mp 1298 1781 5726
spec 181 0 1781
= 2 0
imp 5952 89
all 5953
imp 5954 89
imp 97 227
imp 1302 5956
spec 2898 0 2899
spec 5957 0 5958
mp 1302 5959 1781
spec 92 0 1781
mp 5955 5960 5961
mp 1302 5951 5962
intro 5963
dne 5964
intro 5965
intro 5966
mp 1322 5950 5967
intro 5968
mp 1325 5728 5969
intro 5970
gen 5971
mp 1329 5949 5972
intro 5973
s 6
= 5975 0
imp 5976 191
= 223 270
imp 5978 89
all 5979
imp 5980 89
= 8 1264
imp 5982 89
all 5983
imp 5984 89
s 1264
+ 5986 1
= 5987 457
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
imp 5985 5992
imp 5993 89
imp 5994 89
imp 452 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 5981 6000
imp 388 6001
imp 6002 89
imp 5977 6003
imp 6004 89
imp 6005 89
imp 397 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 1289 6011
all 6012
= 51 0
imp 6014 191
= 223 51
imp 6016 89
all 6017
imp 6018 89
= 231 360
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
imp 1296 6024
imp 6025 89
imp 6026 89
imp 833 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6019 6032
imp 313 6033
imp 6034 89
imp 6015 6035
imp 6036 89
imp 6037 89
imp 1446 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
ind 1289
imp 6014 307
= 231 1307
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
imp 1296 6050
imp 6051 89
imp 6052 89
imp 722 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 6019 6058
imp 1253 6059
imp 6060 89
imp 6045 6061
imp 6062 89
imp 6063 89
imp 1297 6064
imp 6065 89
spec 6041 0 1781
spec 383 1 1781
spec 382 51 6068
mp 1253 6069 1781
mp 6066 6067 6070
intro 6071
mp 6043 6044 6072
= 270 0
imp 6074 191
= 223 1264
imp 6076 89
all 6077
imp 6078 89
= 8 758
imp 6080 89
all 6081
imp 6082 89
s 758
+ 6084 1
= 6085 267
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
imp 6083 6090
imp 6091 89
imp 6092 89
imp 1461 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 6079 6098
imp 497 6099
imp 6100 89
imp 6075 6101
imp 6102 89
imp 6103 89
imp 1760 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
= 223 334
imp 6110 89
all 6111
imp 6112 89
imp 5492 191
= 8 425
imp 6115 89
all 6116
imp 6117 89
+ 758 1
= 6119 267
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
imp 6118 6124
imp 6125 89
imp 6126 89
imp 1461 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6113 6132
imp 497 6133
imp 6134 89
imp 6114 6135
imp 6136 89
imp 6137 89
imp 1760 6138
imp 6139 89
imp 6140 6132
imp 6113 6141
imp 497 6142
imp 5395 5387
imp 392 6144
imp 1667 6145
all 6146
spec 483 17 1781
spec 6147 6 6148
spec 6143 1 6149
mp 388 6150 1781
spec 488 5 1781
mp 1259 6151 6152
mp 1286 6153 1781
= 1264 0
imp 6155 191
= 223 758
imp 6157 89
all 6158
imp 6159 89
= 8 2633
imp 6161 89
all 6162
imp 6163 89
s 2633
+ 6165 1
= 6166 693
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
imp 6164 6171
imp 6172 89
imp 6173 89
imp 1375 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 6160 6179
imp 1667 6180
imp 6181 89
imp 6156 6182
imp 6183 89
imp 6184 89
imp 1782 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 6074 1254
imp 2626 529
all 6192
all 6193
imp 6194 4240
imp 6195 89
imp 6196 89
imp 246 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 6093
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6079 6210
imp 497 6211
imp 6212 89
imp 6191 6213
imp 6214 89
imp 6215 89
imp 1342 6216
imp 6217 89
spec 6188 6 1781
imp 191 5492
imp 2711 1361
all 6221
all 6222
imp 6223 4904
imp 6224 89
imp 6225 89
imp 246 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
= 169 693
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
imp 204 6239
imp 6240 89
imp 6241 89
imp 6234 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 227 6247
imp 1667 6248
imp 6249 89
imp 6220 6250
imp 6251 89
imp 6252 89
imp 5494 6253
imp 6254 89
+ 457 1
= 6256 1264
imp 6257 89
all 6258
imp 6259 89
* 17 266
+ 6261 1
= 6262 5
imp 6263 89
all 6264
imp 6265 89
= 8 6261
imp 6267 89
all 6268
imp 6269 89
= 457 1
imp 6270 6271
imp 6266 6272
spec 214 800 1781
spec 6273 270 6274
= 6085 5
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
imp 6280 6083
spec 492 270 1781
spec 6281 800 6282
mp 5992 6283 1781
mp 6260 6275 6284
mp 1269 6285 1781
imp 754 421
all 6287
all 6288
= 5174 760
imp 6290 89
all 6291
imp 6292 89
+ 765 5172
= 17 6294
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
imp 6293 6299
imp 6300 89
imp 6301 89
imp 6289 6302
imp 6303 89
imp 6304 89
imp 246 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6205 6255
imp 1667 6314
= 169 315
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
imp 204 6320
imp 6321 89
imp 6322 89
imp 4960 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 227 6328
imp 1809 6329
imp 6330 89
imp 857 6331
imp 6332 89
imp 6333 89
imp 1892 6334
imp 6335 89
imp 1375 6336
imp 1809 6337
all 6338
spec 882 112 1781
spec 6339 6 6340
spec 6315 800 6341
mp 497 6342 1781
= 5202 2635
imp 6344 89
all 6345
imp 6346 89
+ 2640 5200
= 17 6348
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
imp 6347 6353
imp 6354 89
imp 6355 89
imp 6194 6356
imp 6357 89
imp 6358 89
imp 246 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 560 6367
* 112 405
s 6369
+ 6370 1
= 6371 760
imp 6372 89
all 6373
imp 6374 89
+ 765 6369
= 17 6376
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
imp 6375 6381
imp 6382 89
imp 6383 89
imp 4935 6384
imp 6385 89
imp 6386 89
imp 246 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 1375 6395
all 6396
spec 1248 112 1781
spec 6397 5 6398
spec 6368 1 6399
mp 452 6400 1781
mp 6313 6343 6401
subst 6255 800 270 6286 6402
mp 6218 6219 6403
intro 6404
mp 6190 1781 6405
intro 6406
imp 6074 398
imp 560 6093
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 6079 6413
imp 497 6414
imp 6415 89
imp 6408 6416
imp 6417 89
imp 6418 89
imp 506 6419
imp 6420 89
spec 6188 5 1781
imp 6155 507
imp 1957 6174
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
imp 6160 6428
imp 1667 6429
imp 6430 89
imp 6423 6431
imp 6432 89
imp 6433 89
imp 1662 6434
imp 6435 89
imp 6089 6436
imp 6083 6437
imp 560 6438
imp 6160 6439
imp 1667 6440
= 223 2633
imp 6442 89
all 6443
imp 6444 89
= 758 0
imp 6446 398
= 8 2715
imp 6448 89
all 6449
imp 6450 89
s 2715
+ 6452 1
= 6453 315
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
imp 6451 6458
imp 6459 89
imp 6460 89
imp 4960 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
imp 6445 6466
imp 1809 6467
imp 6468 89
imp 6447 6469
imp 6470 89
imp 6471 89
imp 1892 6472
imp 6473 89
imp 6170 6474
imp 6164 6475
imp 1375 6476
imp 6445 6477
imp 1809 6478
all 6479
imp 1964 398
= 565 406
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
imp 564 6486
imp 6487 89
imp 6488 89
imp 2929 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 501 6494
imp 1970 6495
imp 6496 89
imp 508 6497
imp 6498 89
imp 6499 89
imp 6481 6500
imp 6501 89
imp 5430 6502
imp 456 6503
imp 1699 6504
imp 501 6505
imp 1970 6506
all 6507
all 6508
spec 594 112 1781
spec 6509 270 6510
spec 6480 5 6511
spec 6441 1 6512
mp 497 6513 1781
spec 488 168 1781
mp 6079 6514 6515
mp 452 6516 1781
= 335 1264
imp 6518 89
all 6519
imp 6520 89
= 25 425
imp 6522 89
all 6523
imp 6524 89
imp 2213 108
imp 6525 6526
spec 125 1 1781
spec 124 168 6528
spec 6527 270 6529
mp 1263 6530 1781
spec 102 168 1781
mp 6521 6531 6532
mp 5985 6517 6533
mp 5991 6534 1781
mp 6421 6422 6535
intro 6536
mp 6190 1781 6537
intro 6538
mp 5992 6407 6539
intro 6540
dne 6541
intro 6542
mp 1269 1781 1781
intro 6544
intro 6545
mp 1271 1781 6546
intro 6547
dne 6548
mp 1269 6543 6549
intro 6550
mp 1263 1781 1781
intro 6552
intro 6553
mp 1271 1781 6554
intro 6555
dne 6556
mp 1263 6551 6557
intro 6558
mp 1272 1781 1781
intro 6560
intro 6561
mp 1274 1781 6562
intro 6563
dne 6564
mp 1272 6559 6565
intro 6566
intro 5813
intro 6568
mp 1274 1781 6569
intro 6570
dne 6571
mp 452 6567 6572
intro 6573
mp 1275 6574 1781
mp 6190 1781 6575
intro 6576
gen 6577
mp 1277 6154 6578
intro 6579
dne 6580
mp 6109 1781 6581
intro 6582
gen 6583
mp 1288 1781 6584
intro 6585
dne 6586
intro 6587
gen 6588
mp 6013 6073 6589
intro 6590
gen 6591
mp 1292 5974 6592
intro 6593
* 127 400
s 6595
+ 6596 1
= 6597 2635
imp 6598 89
all 6599
imp 6600 89
+ 2640 6595
= 17 6602
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
imp 6601 6607
imp 6608 89
imp 6609 89
imp 4787 6610
imp 6611 89
imp 6612 89
imp 246 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
* 266 314
s 6622
+ 6623 1
= 6624 2717
imp 6625 89
all 6626
imp 6627 89
+ 2722 6622
= 17 6629
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
imp 6628 6634
imp 6635 89
imp 6636 89
imp 4891 6637
imp 6638 89
imp 6639 89
imp 246 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
= 7 958
imp 6649 89
all 6650
imp 6651 89
* 1 958
+ 6653 5
= 400 6654
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
imp 6652 6659
imp 6660 89
imp 6661 265
imp 2711 6662
all 6663
all 6664
imp 6665 89
imp 6636 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
all 6672
imp 1084 265
imp 2794 6674
all 6675
all 6676
imp 6677 89
imp 5003 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
* 17 127
= 513 1154
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
imp 1152 6692
imp 6693 89
imp 6694 265
imp 404 6695
all 6696
all 6697
imp 6698 89
imp 440 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
all 6707
all 6708
spec 1177 5 1781
spec 6709 1 6710
spec 1175 334 6711
spec 6686 6687 6712
* 400 405
s 6714
+ 6715 1
= 6716 2800
imp 6717 89
all 6718
imp 6719 89
+ 2805 6714
= 17 6721
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
imp 6720 6726
imp 6727 89
imp 6728 89
imp 4991 6729
imp 6730 89
imp 6731 89
imp 246 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
s 1345
= 169 6741
imp 6742 89
all 6743
imp 6744 89
imp 6745 1685
all 6746
all 6747
* 314 513
s 6749
+ 6750 1
s 2707
* 6752 5
s 6753
= 6751 6754
imp 6755 89
all 6756
imp 6757 89
* 1 6754
+ 6759 6749
= 17 6760
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
imp 6758 6765
imp 6766 89
imp 6767 89
imp 6748 6768
imp 6769 89
imp 6770 89
imp 246 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
= 112 239
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
imp 237 6784
imp 6785 89
= 266 258
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
imp 256 6791
imp 6792 89
= 266 1353
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
imp 1352 6798
imp 6799 89
imp 6793 6800
imp 2794 6801
all 6802
all 6803
= 112 6721
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
imp 6720 6809
imp 6810 89
imp 6811 89
imp 6804 6812
imp 6813 89
imp 6814 89
imp 6786 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
spec 6777 5 1781
spec 6818 1 1781
* 51 112
s 6823
= 231 6824
imp 6825 89
all 6826
imp 6827 89
* 1 6824
+ 6829 51
= 127 6830
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
imp 6828 6835
imp 6836 89
= 223 750
imp 6838 89
all 6839
imp 6840 89
= 223 2622
imp 6842 89
all 6843
imp 6844 89
* 51 127
s 6846
= 7 6847
imp 6848 89
all 6849
imp 6850 89
* 1 6847
+ 6852 5
= 266 6853
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
imp 6851 6858
imp 6859 89
* 51 17
s 6861
= 7 6862
imp 6863 89
all 6864
imp 6865 89
* 1 6862
+ 6867 5
= 112 6868
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
imp 6866 6873
imp 6874 89
imp 6860 6875
imp 6845 6876
spec 6664 0 1781
spec 6877 51 6878
spec 488 266 1781
mp 6841 6879 6880
mp 6837 6881 1781
mp 246 1781 6882
= 5 314
imp 6884 89
* 270 266
s 6886
= 516 6887
imp 6888 89
all 6889
imp 6890 89
* 1 6887
+ 6892 514
= 400 6893
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 6891 6898
imp 6899 89
+ 270 1
= 6901 2707
imp 6902 89
all 6903
imp 6904 89
= 1265 2790
imp 6906 89
all 6907
imp 6908 89
* 1264 400
s 6910
= 7 6911
imp 6912 89
all 6913
imp 6914 89
* 1 6911
+ 6916 5
= 314 6917
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 6915 6922
imp 6923 89
* 1264 127
s 6925
= 7 6926
imp 6927 89
all 6928
imp 6929 89
* 1 6926
+ 6931 5
= 266 6932
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
imp 6930 6937
imp 6938 89
imp 6924 6939
imp 6909 6940
* 1 405
imp 1161 6661
imp 6745 6943
all 6944
spec 6945 6 1781
spec 6941 6942 6946
= 1265 6
imp 6948 89
all 6949
imp 6950 89
imp 1891 6951
spec 175 6 1781
spec 6952 314 6953
mp 1597 6954 1781
mp 6905 6947 6955
= 335 513
imp 6957 89
all 6958
imp 6959 89
* 334 400
s 6961
= 7 6962
imp 6963 89
all 6964
imp 6965 89
* 1 6962
+ 6967 5
= 314 6968
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
imp 6966 6973
imp 6974 89
= 1348 6911
imp 6976 89
all 6977
imp 6978 89
+ 6916 1346
= 314 6980
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
imp 6979 6985
imp 6986 89
imp 6975 6987
imp 6960 6988
* 270 314
s 6990
= 1672 6991
imp 6992 89
all 6993
imp 6994 89
* 1 6991
+ 6996 1670
= 405 6997
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
imp 6995 7002
imp 7003 89
imp 1161 7004
imp 2746 7005
all 7006
spec 7007 5 1781
spec 6989 1 7008
mp 1597 7009 1781
all 6945
s 1669
= 169 7012
imp 7013 89
all 7014
imp 7015 89
imp 7016 1194
all 7017
all 7018
= 335 2790
imp 7020 89
all 7021
imp 7022 89
imp 685 6975
imp 7023 7024
imp 7019 7025
s 1810
= 169 7027
imp 7028 89
all 7029
imp 7030 89
* 168 513
s 7032
= 7 7033
imp 7034 89
all 7035
imp 7036 89
* 1 7033
+ 7038 5
= 1345 7039
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
imp 7037 7044
imp 7045 89
imp 7046 1161
imp 7031 7047
all 7048
all 7049
imp 6661 1161
imp 6745 7051
imp 7050 7052
all 7053
* 168 1345
s 7055
= 7 7056
imp 7057 89
all 7058
imp 7059 89
* 1 7056
+ 7061 5
= 1669 7062
imp 7063 89
all 7064
imp 7065 89
imp 7066 89
imp 7060 7067
imp 7068 89
imp 7069 1193
imp 1069 7070
all 7071
all 7072
imp 1084 1193
imp 1201 7074
imp 7073 7075
all 7076
all 7077
* 168 1669
s 7079
= 7 7080
imp 7081 89
all 7082
imp 7083 89
* 1 7080
+ 7085 5
= 1810 7086
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
imp 7084 7091
imp 7092 89
= 1345 1077
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
imp 1075 7098
imp 7099 89
imp 7093 7100
imp 1069 7101
all 7102
all 7103
= 405 1125
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
imp 1123 7109
imp 7110 89
imp 7111 7046
imp 1201 7112
imp 7104 7113
all 7114
all 7115
all 7116
* 168 1810
s 7118
= 7 7119
imp 7120 89
all 7121
imp 7122 89
* 1 7119
+ 7124 5
= 1971 7125
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
imp 7123 7130
imp 7131 89
imp 7132 1084
imp 1069 7133
all 7134
all 7135
imp 1208 7069
imp 1201 7137
imp 7136 7138
all 7139
all 7140
all 7141
all 7142
= 2047 1186
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
imp 1184 7148
imp 7149 89
imp 7150 1084
imp 1069 7151
all 7152
all 7153
= 1810 1077
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
imp 1075 7159
imp 7160 89
imp 1208 7161
imp 1201 7162
imp 7154 7163
all 7164
all 7165
all 7166
all 7167
all 7168
spec 1217 266 1781
spec 7169 127 7170
spec 7143 112 7171
spec 7117 17 7172
spec 7078 2622 7173
spec 7054 5 7174
spec 7026 1 7175
mp 7011 7176 1781
mp 2711 7177 1781
mp 265 7178 1781
mp 6661 7010 7179
mp 6900 6956 7180
intro 7181
= 25 405
imp 7183 89
all 7184
imp 7185 89
imp 4858 89
imp 7187 1891
imp 121 7188
spec 210 5 1781
spec 7189 314 7190
imp 3110 121
spec 898 5 1781
spec 7192 314 7193
mp 2711 7194 1781
mp 7186 7191 7195
mp 6885 7196 1781
mp 1597 7182 7197
mp 528 1781 7198
intro 7199
* 17 1345
s 7201
+ 7202 1
* 5975 127
s 7204
= 7203 7205
imp 7206 89
all 7207
imp 7208 89
* 1 7205
+ 7210 7201
= 266 7211
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
imp 7209 7216
imp 7217 89
subst 4378 5 314 1781 4380
s 2790
* 7220 127
s 7221
= 1348 7222
imp 7223 89
all 7224
imp 7225 89
* 1 7222
+ 7227 1346
= 266 7228
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
imp 7226 7233
imp 7234 89
* 2707 112
s 7236
= 7 7237
imp 7238 89
all 7239
imp 7240 89
* 1 7237
+ 7242 5
= 127 7243
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
imp 7241 7248
imp 7249 89
+ 2622 1
= 7251 7237
imp 7252 89
all 7253
imp 7254 89
+ 7242 314
= 127 7256
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
imp 7255 7261
imp 7262 89
+ 2707 1
* 2790 127
s 7265
= 7264 7266
imp 7267 89
all 7268
imp 7269 89
* 1 7266
+ 7271 405
= 266 7272
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
imp 7270 7277
imp 7278 89
= 7 7266
imp 7280 89
all 7281
imp 7282 89
+ 7271 5
= 266 7284
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
imp 7283 7289
imp 7290 89
= 314 1
imp 7291 7292
imp 7279 7293
* 6741 266
s 7295
= 169 7296
imp 7297 89
all 7298
imp 7299 89
* 1 7296
+ 7301 17
= 400 7302
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
imp 7300 7307
imp 7308 89
= 7 7296
imp 7310 89
all 7311
imp 7312 89
+ 7301 5
= 400 7314
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 7313 7319
imp 7320 89
imp 7321 104
imp 7309 7322
all 7323
= 169 6962
imp 7325 89
all 7326
imp 7327 89
+ 6967 17
= 314 7329
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
imp 7328 7334
imp 7335 89
imp 6975 104
imp 7336 7337
all 7338
all 7339
= 405 666
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
imp 664 7345
imp 7346 89
= 405 678
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
imp 677 7352
imp 7353 89
imp 7354 104
imp 7347 7355
all 7356
all 7357
all 7358
spec 691 112 1781
spec 7359 17 7360
spec 7340 314 7361
spec 7324 400 7362
spec 7294 1 7363
* 2707 266
s 7365
= 7251 7366
imp 7367 89
all 7368
imp 7369 89
* 1 7366
+ 7371 314
= 400 7372
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
imp 7370 7377
imp 7378 89
= 7264 2707
imp 7380 89
all 7381
imp 7382 89
+ 2790 1
= 7384 2790
imp 7385 89
all 7386
imp 7387 89
* 2790 400
s 7389
= 7 7390
imp 7391 89
all 7392
imp 7393 89
* 1 7390
+ 7395 5
= 314 7396
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
imp 7394 7401
imp 7402 89
imp 7403 7291
imp 7388 7404
spec 6945 314 1781
spec 7405 400 7406
spec 92 2622 1781
mp 7383 7407 7408
mp 7379 7409 1781
mp 7263 7364 7410
= 169 1002
imp 7412 89
all 7413
imp 7414 89
* 1 1002
+ 7416 17
= 266 7417
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
imp 7415 7422
imp 7423 89
subst 7424 5 314 1781 1781
mp 7250 7411 7425
subst 7235 400 1 7426 1781
subst 7218 314 5 7219 7427
mp 528 1781 7428
intro 7429
mp 6885 7200 7430
intro 7431
dne 7432
intro 7433
intro 7434
gen 7435
gen 7436
mp 4891 1781 7437
mp 6636 7438 1781
intro 7439
mp 6639 6883 7440
intro 7441
mp 6642 6822 7442
intro 7443
mp 6820 6821 7444
intro 7445
intro 7446
mp 6665 1781 1781
intro 7448
intro 7449
mp 6667 1781 7450
intro 7451
dne 7452
mp 6665 7447 7453
intro 7454
mp 6636 1781 1781
intro 7456
intro 7457
mp 6667 1781 7458
intro 7459
dne 7460
mp 6636 7455 7461
intro 7462
mp 6668 7463 1781
mp 6779 1781 7464
intro 7465
gen 7466
mp 6670 1781 7467
intro 7468
dne 7469
mp 6740 1781 7470
intro 7471
gen 7472
mp 6673 6713 7473
intro 7474
dne 7475
intro 7476
mp 440 1781 1781
intro 7478
intro 7479
mp 823 1781 7480
intro 7481
dne 7482
mp 440 7477 7483
intro 7484
mp 822 1781 1781
intro 7486
intro 7487
mp 823 1781 7488
intro 7489
dne 7490
mp 822 7485 7491
intro 7492
mp 824 1781 1781
intro 7494
intro 7495
mp 826 1781 7496
intro 7497
dne 7498
mp 824 7493 7499
intro 7500
mp 246 1781 1781
intro 7502
intro 7503
mp 826 1781 7504
intro 7505
dne 7506
mp 246 7501 7507
intro 7508
mp 827 7509 1781
mp 6648 1781 7510
intro 7511
gen 7512
mp 829 1781 7513
intro 7514
dne 7515
mp 6621 1781 7516
intro 7517
gen 7518
mp 832 1781 7519
intro 7520
dne 7521
intro 7522
gen 7523
gen 7524
gen 7525
mp 1249 6594 7526
intro 7527
* 334 314
s 7529
= 7 7530
imp 7531 89
all 7532
imp 7533 89
* 1 7530
+ 7535 5
= 405 7536
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
imp 7534 7541
imp 7542 89
imp 7543 89
all 7544
imp 1193 89
all 7546
imp 7547 89
= 1345 258
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
imp 256 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
all 7558
spec 748 400 1781
spec 7559 266 7560
spec 7548 5 7561
= 169 7530
imp 7563 89
all 7564
imp 7565 89
+ 7535 17
= 405 7567
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
imp 7566 7572
imp 7573 89
* 425 405
s 7575
= 7 7576
imp 7577 89
all 7578
imp 7579 89
* 1 7576
+ 7581 5
= 513 7582
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
imp 7580 7587
imp 7588 89
= 169 961
imp 7590 89
all 7591
imp 7592 89
* 1 961
+ 7594 17
= 400 7595
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
imp 7593 7600
imp 7601 89
= 7 961
imp 7603 89
all 7604
imp 7605 89
+ 7594 5
= 400 7607
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
imp 7606 7612
imp 7613 89
* 425 400
s 7615
= 169 7616
imp 7617 89
all 7618
imp 7619 89
* 1 7616
+ 7621 17
= 314 7622
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
imp 7620 7627
imp 7628 89
= 7 7616
imp 7630 89
all 7631
imp 7632 89
+ 7621 5
= 314 7634
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
imp 7633 7639
imp 7640 89
imp 7641 104
imp 7629 7642
* 533 314
s 7644
= 169 7645
imp 7646 89
all 7647
imp 7648 89
* 1 7645
+ 7650 17
= 405 7651
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
imp 7649 7656
imp 7657 89
= 7 7645
imp 7659 89
all 7660
imp 7661 89
+ 7650 5
= 405 7663
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
imp 7662 7668
imp 7669 89
imp 7670 104
imp 7658 7671
all 7672
* 334 405
s 7674
= 169 7675
imp 7676 89
all 7677
imp 7678 89
* 1 7675
+ 7680 17
= 513 7681
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
imp 7679 7686
imp 7687 89
= 7 7675
imp 7689 89
all 7690
imp 7691 89
+ 7680 5
= 513 7693
imp 7694 89
all 7695
imp 7696 89
imp 7697 89
imp 7692 7698
imp 7699 89
imp 7700 104
imp 7688 7701
all 7702
all 7703
= 1345 666
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
imp 664 7709
imp 7710 89
= 1345 678
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
imp 677 7716
imp 7717 89
imp 7718 104
imp 7711 7719
all 7720
all 7721
all 7722
spec 691 266 1781
spec 7723 127 7724
spec 7704 17 7725
spec 7673 1 7726
spec 7643 5 7727
= 565 266
imp 7729 89
all 7730
imp 7731 89
imp 7589 7641
imp 7732 7733
imp 404 7047
all 7735
spec 7736 17 1781
spec 7734 1 7737
mp 3328 7738 1781
mp 7543 7739 1781
mp 7614 7728 7740
mp 7602 7741 1781
subst 7589 1 5 7742 1781
mp 7574 1781 7743
intro 7744
gen 7745
mp 7545 7562 7746
intro 7747
dne 7748
intro 7749
intro 7750
intro 7751
gen 7752
gen 7753
gen 7754
gen 7755
gen 7756
gen 7757
gen 7758
mp 1218 7528 7759
intro 7760
imp 564 910
imp 227 7762
all 7763
+ 266 17
+ 7765 1
= 7766 5
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
imp 7764 7771
imp 7772 89
imp 7773 89
imp 227 7774
imp 7775 89
imp 7776 89
all 7777
+ 400 112
+ 7779 1
= 7780 5
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
imp 913 7785
imp 7786 89
imp 7787 89
imp 227 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
spec 923 113 1781
spec 7793 5 7794
imp 1193 265
imp 512 7796
all 7797
all 7798
imp 7799 89
imp 1528 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 1161 1132
imp 404 7809
all 7810
all 7811
imp 7812 89
all 7813
imp 2909 910
imp 227 7815
all 7816
imp 1193 1132
imp 512 7818
all 7819
all 7820
imp 7821 89
all 7822
imp 7823 89
imp 2421 7824
imp 7817 7825
imp 227 7826
imp 7046 1132
imp 1069 7828
all 7829
all 7830
imp 7831 89
all 7832
imp 7833 89
imp 2430 7834
imp 913 7835
imp 227 7836
all 7837
= 1669 1077
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
imp 1075 7843
imp 7844 89
imp 7845 1132
imp 1069 7846
all 7847
all 7848
imp 7849 89
all 7850
imp 7851 89
imp 2543 7852
imp 913 7853
imp 227 7854
all 7855
all 7856
spec 1145 127 1781
spec 7857 112 7858
spec 7838 17 7859
spec 7827 1 7860
mp 227 7861 1781
mp 7764 7862 1781
= 1380 7765
imp 7864 89
all 7865
imp 7866 89
= 1704 7779
imp 7868 89
all 7869
imp 7870 89
imp 7784 2421
imp 7871 7872
= 1899 17
imp 7874 89
all 7875
imp 7876 89
imp 108 2430
imp 7877 7878
all 7879
spec 125 127 1781
spec 7880 4544 7881
spec 7873 1 7882
= 4544 4544
spec 7865 5 1781
refl 4544
law 7886
mp 7884 7885 7887
intro 7888
mp 7867 7883 7889
mp 7770 7890 1781
mp 2349 7863 7891
imp 7046 265
imp 1597 7893
all 7894
all 7895
imp 7896 89
imp 2567 7897
imp 7898 89
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
all 7903
imp 7904 89
* 533 112
s 7906
= 565 7907
imp 7908 89
all 7909
imp 7910 89
* 1 7907
+ 7912 127
= 5 7913
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
imp 7911 7918
imp 7919 89
= 127 6654
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
imp 6652 7925
imp 7926 89
= 112 6654
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
imp 6652 7932
imp 7933 89
imp 7927 7934
imp 512 7935
all 7936
all 7937
imp 7938 89
imp 7920 7939
imp 7940 89
imp 7941 89
all 7942
imp 2909 993
imp 227 7944
all 7945
= 8 400
imp 7947 89
all 7948
imp 7949 89
imp 7950 1055
imp 227 7951
all 7952
* 750 127
s 7954
= 169 7955
imp 7956 89
all 7957
imp 7958 89
* 1 7955
+ 7960 17
= 5 7961
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
imp 7959 7966
imp 7967 89
= 266 1077
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
imp 1075 7973
imp 7974 89
imp 7975 1091
imp 1597 7976
all 7977
all 7978
imp 7979 89
imp 7968 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 456 7985
imp 7953 7986
imp 501 7987
imp 456 949
imp 227 7989
all 7990
= 5 7595
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
imp 7593 7996
imp 7997 89
= 400 1154
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
imp 1152 8003
imp 8004 89
= 112 1154
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
imp 1152 8010
imp 8011 89
imp 8005 8012
imp 1069 8013
all 8014
all 8015
imp 8016 89
imp 7998 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 564 8022
imp 7991 8023
imp 945 8024
all 8025
spec 1107 1 1781
spec 1106 5 8027
spec 8026 112 8028
spec 7988 17 8029
mp 392 8030 1781
mp 7946 8031 1781
= 7780 17
imp 8033 89
all 8034
imp 8035 89
= 113 7779
imp 8037 89
all 8038
imp 8039 89
+ 314 127
= 128 8041
imp 8042 89
all 8043
imp 8044 89
+ 8041 1
= 8046 5
imp 8047 89
all 8048
imp 8049 89
imp 8050 1117
imp 8045 8051
spec 5268 7765 5269
spec 8052 5 8053
+ 17 266
= 8055 7765
spec 8038 266 1781
spec 4492 266 4493
mp 8056 8057 8058
intro 8059
mp 8040 8054 8060
mp 8036 8061 1781
mp 117 8032 8062
imp 7069 265
imp 2664 8064
all 8065
all 8066
imp 8067 89
imp 3158 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
spec 8074 1 1781
imp 1193 7934
imp 512 8078
all 8079
all 8080
imp 8081 89
imp 7920 8082
imp 8083 89
spec 7900 17 1781
mp 7920 1781 1781
= 335 405
imp 8087 89
all 8088
imp 8089 89
= 266 6968
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
imp 6966 8095
imp 8096 89
= 127 6968
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
imp 6966 8102
imp 8103 89
imp 8097 8104
imp 8090 8105
= 266 1154
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
imp 1152 8111
imp 8112 89
imp 8005 8113
imp 2664 8114
all 8115
spec 8116 5 1781
spec 8106 1 8117
mp 512 8118 1781
* 334 513
s 8120
= 7 8121
imp 8122 89
all 8123
imp 8124 89
* 1 8121
+ 8126 5
= 1345 8127
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
imp 8125 8132
imp 8133 89
imp 8134 8097
imp 8090 8135
imp 7069 8005
imp 2664 8137
all 8138
spec 8139 5 1781
spec 8136 1 8140
mp 512 8141 1781
mp 1193 8142 1781
mp 7927 8119 8143
intro 8144
intro 8145
gen 8146
gen 8147
mp 8081 8086 8148
intro 8149
mp 8084 8085 8150
intro 8151
mp 7902 8077 8152
intro 8153
intro 8154
mp 7938 1781 1781
intro 8156
intro 8157
mp 7940 1781 8158
intro 8159
dne 8160
mp 7938 8155 8161
intro 8162
intro 8086
intro 8164
mp 7940 1781 8165
intro 8166
dne 8167
mp 7920 8163 8168
intro 8169
mp 7941 8170 1781
mp 8076 1781 8171
intro 8172
gen 8173
mp 7943 8063 8174
intro 8175
dne 8176
mp 7905 1781 8177
intro 8178
gen 8179
mp 7814 7892 8180
intro 8181
dne 8182
intro 8183
mp 7770 1781 1781
intro 8185
intro 8186
mp 7772 1781 8187
intro 8188
dne 8189
mp 7770 8184 8190
intro 8191
mp 7764 1781 1781
intro 8193
intro 8194
mp 7772 1781 8195
intro 8196
dne 8197
mp 7764 8192 8198
intro 8199
mp 7773 1781 1781
intro 8201
intro 8202
mp 7775 1781 8203
intro 8204
dne 8205
mp 7773 8200 8206
intro 8207
mp 227 1781 1781
intro 8209
intro 8210
mp 7775 1781 8211
intro 8212
dne 8213
mp 227 8208 8214
intro 8215
mp 7776 8216 1781
mp 7808 1781 8217
intro 8218
gen 8219
mp 7778 7795 8220
intro 8221
dne 8222
gen 8223
gen 8224
gen 8225
gen 8226
mp 1178 7761 8227
intro 8228
imp 1161 7934
imp 1876 8230
all 8231
all 8232
imp 8233 89
all 8234
imp 8235 89
imp 456 8236
all 8237
= 25 17
imp 8239 89
all 8240
imp 8241 89
spec 8237 5 1781
spec 92 5 1781
mp 8242 8243 8244
intro 8245
= 169 425
imp 8247 89
all 8248
imp 8249 89
imp 8250 8230
all 8251
all 8252
imp 8253 89
all 8254
imp 8255 89
imp 1000 8256
imp 8237 8257
all 8258
= 2 17
imp 8260 89
all 8261
imp 8262 89
imp 250 1133
all 8264
all 8265
imp 8266 89
all 8267
imp 8268 89
imp 8263 8269
ind 8237
= 0 258
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
imp 256 8276
imp 8277 89
imp 6661 8278
imp 250 8279
all 8280
all 8281
spec 8267 0 1781
= 335 0
imp 8284 89
all 8285
imp 8286 89
imp 97 1891
imp 8287 8288
spec 3333 0 3334
spec 8289 5 8290
mp 250 8291 1781
mp 8263 8292 3352
mp 3323 3324 8293
intro 8294
dne 8295
intro 8296
intro 8297
gen 8298
gen 8299
mp 8282 8283 8300
intro 8301
intro 8302
mp 8270 8271 8303
= 169 533
imp 8305 89
all 8306
imp 8307 89
imp 1193 1091
imp 8308 8309
all 8310
all 8311
imp 8312 89
all 8313
imp 8314 89
imp 6975 89
all 8316
imp 1161 89
all 8318
imp 8319 89
= 513 258
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 256 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
all 8330
spec 748 266 1781
spec 8331 127 8332
spec 8320 5 8333
imp 7046 8012
imp 754 8335
all 8336
all 8337
imp 8338 89
all 8339
imp 8340 89
* 425 266
s 8342
= 169 8343
imp 8344 89
all 8345
imp 8346 89
* 1 8343
+ 8348 17
= 5 8349
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
imp 8347 8354
imp 8355 89
imp 8113 8012
imp 404 8357
all 8358
all 8359
imp 8360 89
imp 8356 8361
imp 8362 89
imp 8363 89
all 8364
= 59 400
imp 8366 89
all 8367
imp 8368 89
imp 2909 8369
imp 227 8370
all 8371
* 533 400
s 8373
= 169 8374
imp 8375 89
all 8376
imp 8377 89
* 1 8374
+ 8379 17
= 5 8380
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
imp 8378 8385
imp 8386 89
= 400 1186
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
imp 1184 8392
imp 8393 89
= 112 1186
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
imp 1184 8399
imp 8400 89
imp 8394 8401
imp 512 8402
all 8403
all 8404
imp 8405 89
imp 8387 8406
imp 8407 89
imp 8408 89
all 8409
imp 8410 89
imp 2909 8411
imp 8372 8412
imp 1639 8413
= 223 400
imp 8415 89
all 8416
imp 8417 89
= 59 314
imp 8419 89
all 8420
imp 8421 89
imp 456 8422
imp 227 8423
all 8424
= 5 7567
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
imp 7566 8430
imp 8431 89
= 314 7039
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
imp 7037 8437
imp 8438 89
= 112 7039
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
imp 7037 8444
imp 8445 89
imp 8439 8446
imp 1069 8447
all 8448
all 8449
imp 8450 89
imp 8432 8451
imp 8452 89
imp 8453 89
all 8454
imp 8455 89
imp 7950 8456
imp 8425 8457
imp 8418 8458
all 8459
= 405 1077
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
imp 1075 8465
imp 8466 89
imp 8467 1091
imp 1069 8468
all 8469
all 8470
imp 8471 89
imp 1065 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
imp 456 8477
imp 1058 8478
imp 501 8479
all 8480
all 8481
spec 1107 5 1781
spec 8482 112 8483
spec 8460 17 8484
spec 8414 1 8485
mp 945 8486 1781
= 8 314
imp 8488 89
all 8489
imp 8490 89
imp 8491 8369
imp 227 8492
spec 8493 1 1781
mp 227 8494 1781
= 128 400
imp 8496 89
all 8497
imp 8498 89
= 25 266
imp 8500 89
all 8501
imp 8502 89
imp 2349 108
imp 8503 8504
spec 124 112 6528
spec 8505 266 8506
mp 564 8507 1781
mp 8499 8508 1781
mp 7950 8495 8509
intro 8510
intro 8511
gen 8512
mp 952 8487 8513
= 1899 127
imp 8515 89
all 8516
imp 8517 89
imp 2543 108
imp 7186 8519
spec 124 400 6528
spec 8520 112 8521
* 425 314
s 8523
= 7 8524
imp 8525 89
all 8526
imp 8527 89
* 1 8524
+ 8529 5
= 405 8530
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
imp 8528 8535
imp 8536 89
= 8 405
imp 8538 89
all 8539
imp 8540 89
imp 8537 8541
= 8 513
imp 8543 89
all 8544
imp 8545 89
imp 1193 8546
all 8547
= 8 1345
imp 8549 89
all 8550
imp 8551 89
imp 7555 8552
all 8553
all 8554
spec 1112 400 1781
spec 8555 266 8556
spec 8548 17 8557
spec 8542 1 8558
mp 6975 8559 1781
mp 8491 8522 8560
mp 8518 8561 1781
mp 564 8514 8562
imp 7069 8401
imp 2626 8564
all 8565
all 8566
imp 8567 89
all 8568
imp 8569 89
spec 8568 1 1781
= 5 266
imp 8572 89
= 335 314
imp 8574 89
all 8575
imp 8576 89
= 400 7693
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
imp 7692 8582
imp 8583 89
= 127 7693
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
imp 7692 8589
imp 8590 89
imp 8584 8591
imp 8577 8592
= 266 7039
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
imp 7037 8598
imp 8599 89
imp 8439 8600
imp 1597 8601
all 8602
spec 8603 5 1781
spec 8593 1 8604
mp 404 8605 1781
* 334 1345
s 8607
= 7 8608
imp 8609 89
all 8610
imp 8611 89
* 1 8608
+ 8613 5
= 1669 8614
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
imp 8612 8619
imp 8620 89
imp 8621 8584
imp 8577 8622
imp 7093 8439
imp 1597 8624
all 8625
spec 8626 5 1781
spec 8623 1 8627
mp 404 8628 1781
mp 7046 8629 1781
mp 8113 8606 8630
intro 8631
= 25 400
imp 8633 89
all 8634
imp 8635 89
spec 7189 266 7190
spec 7192 266 7193
mp 754 8638 1781
mp 8636 8637 8639
mp 8573 8640 1781
mp 404 8632 8641
mp 8012 1781 8642
intro 8643
* 6 405
s 8645
= 169 8646
imp 8647 89
all 8648
imp 8649 89
* 1 8646
+ 8651 17
= 127 8652
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
imp 8650 8657
imp 8658 89
subst 4378 5 266 1781 4380
* 750 513
s 8661
= 7 8662
imp 8663 89
all 8664
imp 8665 89
* 1 8662
+ 8667 5
= 1345 8668
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
imp 8666 8673
imp 8674 89
* 2622 405
s 8676
= 7 8677
imp 8678 89
all 8679
imp 8680 89
* 1 8677
+ 8682 5
= 127 8683
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
imp 8681 8688
imp 8689 89
= 565 8662
imp 8691 89
all 8692
imp 8693 89
+ 8667 127
= 1345 8695
imp 8696 89
all 8697
imp 8698 89
imp 8699 89
imp 8694 8700
imp 8701 89
* 2622 1345
s 8703
= 2555 8704
imp 8705 89
all 8706
imp 8707 89
* 1 8704
+ 8709 266
= 1669 8710
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
imp 8708 8715
imp 8716 89
= 7 8704
imp 8718 89
all 8719
imp 8720 89
+ 8709 5
= 1669 8722
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
imp 8721 8727
imp 8728 89
imp 8729 5037
imp 8717 8730
* 2707 1669
s 8732
= 169 8733
imp 8734 89
all 8735
imp 8736 89
* 1 8733
+ 8738 17
= 1810 8739
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
imp 8737 8744
imp 8745 89
= 7 8733
imp 8747 89
all 8748
imp 8749 89
+ 8738 5
= 1810 8751
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
imp 8750 8756
imp 8757 89
imp 8758 104
imp 8746 8759
all 8760
* 334 1810
s 8762
= 169 8763
imp 8764 89
all 8765
imp 8766 89
* 1 8763
+ 8768 17
= 1971 8769
imp 8770 89
all 8771
imp 8772 89
imp 8773 89
imp 8767 8774
imp 8775 89
= 7 8763
imp 8777 89
all 8778
imp 8779 89
+ 8768 5
= 1971 8781
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
imp 8780 8786
imp 8787 89
imp 8788 104
imp 8776 8789
all 8790
all 8791
= 2047 666
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
imp 664 8797
imp 8798 89
= 2047 678
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
imp 677 8804
imp 8805 89
imp 8806 104
imp 8799 8807
all 8808
all 8809
all 8810
spec 691 513 1781
spec 8811 405 8812
spec 8792 266 8813
spec 8761 112 8814
spec 8731 1 8815
mp 8702 8816 1781
mp 8675 8817 1781
subst 8690 112 1 8818 1781
intro 8819
* 6 1345
s 8821
= 169 8822
imp 8823 89
all 8824
imp 8825 89
* 1 8822
+ 8827 17
= 1669 8828
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
imp 8826 8833
imp 8834 89
= 1 400
refl 266
law 8837
subst 8836 266 5 8660 8838
subst 8835 5 266 8839 1781
mp 8675 8820 8840
subst 8659 266 5 8660 8841
mp 8012 1781 8842
intro 8843
mp 8573 8644 8844
intro 8845
dne 8846
intro 8847
intro 8848
gen 8849
gen 8850
mp 8338 8571 8851
intro 8852
intro 8853
mp 8360 1781 1781
intro 8855
intro 8856
mp 8362 1781 8857
intro 8858
dne 8859
mp 8360 8854 8860
intro 8861
mp 8356 1781 1781
intro 8863
intro 8864
mp 8362 1781 8865
intro 8866
dne 8867
mp 8356 8862 8868
intro 8869
mp 8363 8870 1781
mp 8570 1781 8871
intro 8872
gen 8873
mp 8365 8563 8874
intro 8875
dne 8876
mp 8341 1781 8877
intro 8878
gen 8879
mp 8317 8334 8880
intro 8881
dne 8882
mp 8315 1781 8883
intro 8884
gen 8885
mp 8235 5613 8886
intro 8887
dne 8888
intro 8889
= 25 168
imp 8891 89
all 8892
imp 8893 89
imp 186 108
imp 8894 8895
spec 124 193 6528
spec 8896 17 8897
spec 102 1 1781
mp 102 8898 8899
mp 1000 8900 1781
mp 456 8890 8901
intro 8902
intro 8903
gen 8904
mp 8259 8304 8905
mp 8238 8246 8906
intro 8907
intro 8908
intro 8909
gen 8910
gen 8911
gen 8912
gen 8913
mp 1146 8229 8914
intro 8915
mp 262 1781 1781
intro 8917
intro 8918
mp 264 1781 8919
intro 8920
dne 8921
+ 5 257
= 8923 127
spec 8501 257 1781
* 5 660
+ 17 8926
= 8927 1
= 1 266
refl 127
law 8930
subst 8929 127 258 1781 8931
= 25 42
spec 15 5 1781
spec 8933 257 8934
subst 8928 258 127 8932 8935
mp 8924 8925 8936
intro 8937
mp 8503 1781 8938
intro 8939
gen 8940
mp 261 8922 8941
intro 8942
dne 8943
intro 8944
gen 8945
gen 8946
gen 8947
gen 8948
mp 1113 8916 8949
intro 8950
* 6 266
s 8952
* 8953 1
* 8343 17
s 8955
= 8954 8956
imp 8957 89
all 8958
imp 8959 89
imp 1465 8960
all 8961
imp 8962 89
all 8963
imp 204 949
imp 227 8965
all 8966
* 6 400
s 8968
* 8969 1
* 6962 17
s 8971
= 8970 8972
imp 8973 89
all 8974
imp 8975 89
imp 1000 8976
all 8977
imp 8978 89
all 8979
imp 8980 89
imp 8967 8981
imp 945 8982
spec 1017 17 1781
spec 8983 5 8984
mp 501 8985 1781
mp 1058 8986 1781
= 335 8343
imp 8988 89
all 8989
imp 8990 89
+ 8348 112
= 5 8992
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
imp 8991 8997
imp 8998 89
imp 1161 8012
imp 404 9000
all 9001
all 9002
imp 9003 89
imp 8999 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
* 660 5
s 9010
* 659 266
+ 9012 17
* 9011 9013
+ 266 9014
= 9015 666
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
imp 664 9020
imp 9021 89
* 8374 112
s 9023
* 8373 314
+ 9025 127
* 9024 9026
+ 314 9027
= 9028 1077
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
imp 1075 9033
imp 9034 89
imp 1084 9035
imp 1069 9036
all 9037
all 9038
imp 9039 89
imp 9022 9040
imp 9041 89
s 645
* 251 127
+ 9044 5
* 9043 9045
+ 127 9046
spec 9007 9047 1781
= 25 659
imp 9049 89
all 9050
imp 9051 89
imp 121 3110
spec 175 5 1781
spec 9053 251 9054
= 128 659
imp 9056 89
all 9057
imp 9058 89
= 25 127
imp 9060 89
all 9061
imp 9062 89
= 113 266
imp 9064 89
all 9065
imp 9066 89
imp 2349 121
imp 9067 9068
imp 108 1117
imp 3141 9070
all 9071
spec 125 5 1781
spec 9072 112 9073
spec 9069 251 9074
mp 9063 9075 1781
+ 6846 1
= 9077 659
imp 9078 89
all 9079
imp 9080 89
= 128 6846
imp 9082 89
all 9083
imp 9084 89
* 51 266
= 1380 9086
imp 9087 89
all 9088
imp 9089 89
+ 9086 1
= 9091 5
imp 9092 89
all 9093
imp 9094 89
imp 9095 2349
imp 9090 9096
spec 3069 6823 3070
spec 9097 251 9098
= 112 6823
imp 5037 2349
spec 110 112 1781
spec 9101 6823 9102
= 1 6846
spec 56 112 1781
refl 6823
law 9106
subst 9104 6823 112 9105 9107
mp 9100 9103 9108
mp 9085 9099 9109
= 128 127
imp 9111 89
all 9112
imp 9113 89
= 223 425
imp 9115 89
all 9116
imp 9117 89
= 9091 426
imp 9119 89
all 9120
imp 9121 89
imp 2349 9122
imp 9118 9123
= 223 533
imp 9125 89
all 9126
imp 9127 89
+ 6861 1
= 9129 534
imp 9130 89
all 9131
imp 9132 89
imp 108 9133
imp 9128 9134
all 9135
= 9129 148
imp 9137 89
all 9138
imp 9139 89
imp 108 9140
imp 501 9141
all 9142
all 9143
spec 157 51 1781
spec 9144 168 9145
spec 9136 112 9146
spec 9124 112 9147
spec 488 17 1781
mp 6113 9148 9149
spec 92 112 1781
mp 9114 9150 9151
mp 9081 9110 9152
mp 9059 9076 9153
mp 9052 9055 9154
mp 664 1781 9155
* 1 9045
+ 9157 127
* 9158 252
+ 9159 5
= 9047 9160
spec 9017 9158 1781
s 1032
* 9163 9013
+ 266 9164
* 1 9013
+ 9166 266
* 9167 660
+ 9168 17
= 9165 9169
* 8343 1
s 9171
* 8342 400
+ 9173 5
* 9172 9174
+ 400 9175
* 1 9174
+ 9177 400
* 9178 8343
+ 9179 5
= 9176 9180
all 9181
* 8374 1
s 9183
* 8373 17
+ 9185 5
* 9184 9186
+ 17 9187
* 1 9186
+ 9189 17
* 9190 8374
+ 9191 5
= 9188 9192
all 9193
all 9194
spec 1030 251 1781
spec 9195 127 9196
spec 9182 5 9197
spec 9170 1 9198
mp 9161 9162 9199
intro 9200
mp 9019 9156 9201
intro 9202
mp 9022 1781 9203
* 1071 1
= 9205 9027
imp 9206 89
all 9207
imp 9208 89
* 7530 1
= 9210 5
imp 9211 89
all 9212
imp 9213 89
+ 405 5
= 9215 7567
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
imp 7566 9220
imp 9221 89
imp 9214 9222
imp 7574 9223
+ 9173 112
* 8956 9225
= 169 7576
imp 9227 89
all 9228
imp 9229 89
+ 7581 17
= 513 9231
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
imp 9230 9236
imp 9237 89
* 7576 1
= 9239 5
imp 9240 89
all 9241
imp 9242 89
+ 513 5
= 9244 9231
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
imp 9230 9249
imp 9250 89
imp 9243 9251
imp 9238 9252
all 9253
= 169 8121
imp 9255 89
all 9256
imp 9257 89
+ 8126 17
= 1345 9259
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
imp 9258 9264
imp 9265 89
* 8121 1
= 9267 5
imp 9268 89
all 9269
imp 9270 89
+ 1345 5
= 9272 9259
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
imp 9258 9277
imp 9278 89
imp 9271 9279
imp 9266 9280
all 9281
all 9282
= 1669 666
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
imp 664 9288
imp 9289 89
+ 1669 5
= 9291 666
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
imp 664 9296
imp 9297 89
imp 1036 9298
imp 9290 9299
all 9300
all 9301
all 9302
spec 1050 400 1781
spec 9303 266 9304
spec 9283 5 9305
spec 9254 1 9306
spec 9224 9226 9307
mp 1084 9308 1781
= 9205 9024
imp 9310 89
all 9311
imp 9312 89
* 750 314
s 9314
* 9315 127
s 9316
= 9210 9317
imp 9318 89
all 9319
imp 9320 89
* 9317 5
= 9210 9322
imp 9323 89
all 9324
imp 9325 89
imp 9321 9326
= 9239 17
imp 9328 89
all 9329
imp 9330 89
= 9239 69
imp 9332 89
all 9333
imp 9334 89
imp 9331 9335
all 9336
spec 895 8953 1781
spec 9337 8956 9338
spec 9327 9225 9339
* 6 314
s 9341
* 9342 1
= 9343 9317
imp 9344 89
all 9345
imp 9346 89
imp 1703 9347
spec 9348 5 1781
mp 1069 9349 1781
mp 9313 9340 9350
mp 9209 9309 9351
intro 9352
intro 9353
gen 9354
gen 9355
mp 9039 9204 9356
intro 9357
mp 9042 9048 9358
intro 9359
mp 9009 1781 9360
intro 9361
gen 9362
mp 8964 8987 9363
intro 9364
dne 9365
intro 9366
intro 9367
intro 9368
gen 9369
gen 9370
gen 9371
gen 9372
mp 1108 8951 9373
intro 9374
mp 664 1781 1781
intro 9376
intro 9377
mp 672 1781 9378
intro 9379
dne 9380
mp 664 1781 9381
mp 670 1781 1781
intro 9383
intro 9384
mp 672 1781 9385
intro 9386
dne 9387
+ 400 17
= 9389 8992
imp 9390 89
all 9391
imp 9392 89
= 9171 17
imp 9394 89
all 9395
+ 314 112
+ 8379 127
= 9397 9398
imp 9399 89
all 9400
imp 9401 89
* 8 8343
+ 9403 112
= 9389 9404
spec 9400 8 1781
* 18 8374
+ 9407 127
= 4491 9408
* 5 8343
+ 9410 112
= 1 314
refl 400
law 9413
subst 9412 400 9411 1781 9414
* 17 8374
+ 9416 127
+ 9417 1
= 9418 9408
* 8374 5
= 1 9420
refl 9171
law 9422
subst 9421 9171 17 1781 9423
subst 3338 17 9171 9424 3350
+ 9417 9420
= 9426 1
* 127 266
* 1 9428
* 5 9428
+ 267 112
+ 9430 9431
+ 5 9432
+ 4218 9433
+ 9429 9434
+ 1 9435
= 1 9408
= 9408 1
+ 9430 267
+ 5 9439
+ 4218 9440
+ 9429 9441
+ 1 9442
+ 9443 112
* 266 400
* 5 9445
* 17 9445
+ 9447 5038
+ 17 9448
+ 693 9449
+ 9446 9450
+ 5 9451
+ 9452 127
= 9453 1
+ 9442 112
+ 1 9455
+ 9451 127
+ 5 9457
= 9458 8
= 9457 1
+ 9441 112
+ 9429 9461
+ 9450 127
+ 9446 9463
+ 9446 1
= 9464 9465
= 9463 1
+ 9440 112
+ 4218 9468
+ 9449 127
+ 693 9470
+ 693 1
= 9471 9472
= 9470 1
+ 9439 112
+ 5 9475
+ 9448 127
+ 17 9477
= 9478 25
+ 9448 1
+ 5038 1
+ 9447 9481
= 9480 9482
* 400 314
* 112 9484
+ 9485 5
+ 9486 1
+ 9485 8
= 9487 9488
all 9489
spec 23 9430 1781
spec 9490 267 9491
spec 9483 112 9492
refl 9476
law 9494
subst 9479 9475 9432 9493 9495
+ 9449 1
+ 17 9480
= 9497 9498
+ 112 8
= 159 9500
all 9501
spec 23 5 1781
spec 9502 9439 9503
spec 9499 112 9504
subst 9474 9476 9433 9496 9505
refl 9469
law 9507
subst 9473 9468 9433 9506 9508
+ 9450 1
+ 693 9497
= 9510 9511
* 17 314
+ 9513 5
+ 9514 1
+ 9513 8
= 9515 9516
all 9517
spec 23 4218 1781
spec 9518 9440 9519
spec 9512 112 9520
subst 9467 9469 9434 9509 9521
refl 9462
law 9523
subst 9466 9461 9434 9522 9524
+ 9451 1
+ 9446 9510
= 9526 9527
* 17 9484
+ 9529 5
+ 9530 1
+ 9529 8
= 9531 9532
all 9533
spec 23 9429 1781
spec 9534 9441 9535
spec 9528 112 9536
subst 9460 9462 9435 9525 9537
refl 9456
law 9539
subst 9459 9455 9435 9538 9540
+ 9452 1
+ 5 9526
= 9542 9543
spec 23 1 1781
spec 22 9442 9545
spec 9544 112 9546
subst 9454 9456 9436 9541 9547
+ 1 127
= 9408 9549
= 9407 1
+ 9428 266
+ 51 9552
* 13 9553
+ 5 17
+ 9445 400
+ 51 9556
* 9555 9557
= 9558 1
+ 9429 4218
+ 1 9560
+ 9561 9440
+ 9446 693
+ 5 9563
+ 9564 9449
= 9565 1
+ 9560 9440
+ 1 9567
+ 9563 9449
+ 5 9569
= 9570 8
+ 9563 1
+ 9446 9472
= 9572 9573
spec 9534 4218 9535
spec 9574 9440 9575
refl 9568
law 9577
subst 9571 9567 9442 9576 9578
+ 9564 1
+ 5 9572
= 9580 9581
spec 22 9560 9545
spec 9582 9440 9583
subst 9566 9568 9443 9579 9584
* 1 9553
* 5 9553
+ 9586 9587
* 5 9557
* 17 9557
+ 9589 9590
= 9591 1
+ 9561 9587
+ 9564 9590
= 9594 9580
= 9590 1
* 5 51
* 5 9552
+ 9597 9598
* 17 51
* 17 9556
+ 9600 9601
= 9602 1
+ 5 9598
+ 17 9601
= 9605 25
+ 9445 1
* 17 9607
+ 9447 70
= 9608 9609
* 112 8
+ 148 884
= 9611 9612
all 9613
spec 74 5 1781
spec 9614 9428 9615
spec 9610 266 9616
refl 9604
law 9618
subst 9606 9598 9439 9617 9619
+ 1 9601
= 9602 9621
refl 9599
law 9623
subst 9622 9597 5 4173 9624
subst 9603 9604 9440 9620 9625
* 17 223
+ 9600 70
= 9627 9628
spec 9614 51 9615
spec 9629 9552 9630
subst 9596 9599 9440 9626 9631
refl 9593
law 9633
subst 9595 9587 9440 9632 9634
+ 1 9590
= 9591 9636
= 9589 1
* 1 9552
+ 52 9639
* 5 9556
+ 9597 9641
= 9642 1
+ 1 9639
+ 5 9641
= 9645 8
* 5 9607
+ 9446 59
= 9647 9648
spec 74 1 1781
spec 73 9428 9650
spec 9649 266 9651
refl 9644
law 9653
subst 9646 9639 9560 9652 9654
+ 1 9641
= 9642 9656
spec 53 1 1781
refl 9640
law 9659
subst 9657 52 1 9658 9660
subst 9643 9644 9561 9655 9661
* 5 223
+ 9597 59
= 9663 9664
spec 73 51 9650
spec 9665 9552 9666
subst 9638 9640 9561 9662 9667
refl 9588
law 9669
subst 9637 9586 9561 9668 9670
subst 9592 9593 9562 9635 9671
* 9555 1
+ 59 70
= 9673 9674
spec 80 1 1781
spec 79 5 9676
spec 9675 9553 9677
subst 9559 9588 9562 9672 9678
subst 9559 9562 9443 9585 9679
* 13 8343
* 9555 8374
= 9682 9673
= 8374 1
+ 9552 51
+ 9556 51
= 9686 1
+ 51 266
+ 9428 9688
+ 9445 223
+ 51 9607
= 9690 9691
+ 9484 8
+ 9484 1
+ 5 9694
= 9693 9695
all 9696
spec 34 9428 1781
spec 9697 51 9698
spec 9692 266 9699
+ 9428 4534
+ 400 51
+ 9445 9702
= 9703 9607
+ 1 400
= 1704 9705
spec 15 266 1781
spec 9706 51 9707
refl 9701
law 9709
subst 9704 4534 9688 9708 9710
+ 9556 1
+ 9445 1704
= 9712 9713
+ 9484 5
+ 9715 1
= 9716 9693
all 9717
spec 23 9428 1781
spec 9718 266 9719
spec 9714 51 9720
subst 9687 9701 9689 9711 9721
subst 9687 9689 9553 9700 9722
s 9552
= 1 9686
+ 9552 0
s 9726
+ 9556 0
s 9728
= 9729 193
add0 9552
law 9731
refl 9727
law 9733
subst 9730 9726 9552 9732 9734
addS 9552 0
law 9736
subst 9687 9727 9724 9735 9737
refl 9685
law 9739
subst 9725 9685 9724 9738 9740
= 8374 193
= 8373 1
* 4520 266
* 9688 400
= 9745 1
+ 266 9428
spec 9706 9428 9707
+ 9086 9428
* 51 400
+ 9750 9445
+ 1 9445
= 9751 9752
spec 56 266 1781
refl 9749
law 9755
subst 9753 9086 266 9754 9756
* 9688 1
+ 55 3606
= 9758 9759
+ 51 5
* 9761 1
+ 55 59
= 9762 9763
all 9764
spec 80 51 1781
spec 9765 127 9766
spec 9760 266 9767
subst 9746 9749 9747 9757 9768
subst 9746 9747 9552 9748 9769
= 8373 2547
= 533 1
= 1 4534
= 4534 1
+ 127 0
s 9775
= 4084 193
add0 127
law 9778
refl 9776
law 9780
subst 9777 9775 127 9779 9781
addS 127 0
law 9783
subst 9774 9776 425 9782 9784
refl 4532
law 9786
subst 9773 4532 425 9785 9787
subst 9772 4532 4520 4537 9788
refl 8342
law 9790
subst 9771 425 4520 9789 9791
subst 9743 9744 9552 9770 9792
refl 8343
law 9794
subst 9742 8342 9552 9793 9795
subst 9684 9724 9685 9741 9796
subst 9684 9685 9553 9723 9797
refl 9681
law 9799
subst 9683 8343 9553 9798 9800
= 9407 8379
spec 8933 1 8934
refl 9403
law 9804
subst 9802 8 13 9803 9805
subst 9551 9681 9554 9801 9806
subst 9551 9554 9443 9680 9807
refl 9404
law 9809
subst 9550 9403 9443 9808 9810
subst 9438 9444 9436 9548 9811
subst 9437 9404 9436 9812 9810
+ 9433 9561
+ 5038 127
+ 9447 9815
+ 17 9816
+ 9817 9564
= 9818 1
+ 4218 9432
+ 9429 9820
+ 1 9821
+ 5 9822
+ 693 9816
+ 9446 9824
+ 5 9825
+ 17 9826
= 9827 1
+ 5 9821
+ 1 9829
+ 17 9825
+ 5 9831
= 9832 8
= 9831 1
+ 5 9820
+ 9429 9835
+ 17 9824
+ 9446 9837
= 9838 9465
+ 17 9472
+ 693 25
= 9840 9841
+ 5 113
= 9500 9843
all 9844
spec 34 5 1781
spec 9845 4218 9846
spec 9842 9432 9847
refl 9836
law 9849
subst 9839 9835 9434 9848 9850
+ 17 9465
+ 9446 25
= 9852 9853
spec 9845 9429 9846
spec 9854 9820 9855
subst 9834 9836 9435 9851 9856
refl 9830
law 9858
subst 9833 9829 9435 9857 9859
spec 9845 1 9846
spec 32 9821 9861
subst 9828 9830 9436 9860 9862
+ 9432 9561
+ 5 9864
+ 9816 9564
+ 17 9866
= 9867 25
= 9866 1
+ 4218 9431
+ 9429 9870
+ 1 9871
+ 9430 9872
+ 693 9815
+ 9446 9874
+ 5 9875
+ 9447 9876
= 9877 1
+ 9430 9871
+ 1 9879
+ 9447 9875
+ 5 9881
= 9882 8
= 9881 1
+ 9430 9870
+ 9429 9885
+ 9447 9874
+ 9446 9887
= 9888 9465
+ 9447 9472
+ 9447 1
+ 693 9891
= 9890 9892
+ 9485 1
+ 5 9894
= 9488 9895
all 9896
spec 34 9430 1781
spec 9897 4218 9898
spec 9893 9431 9899
refl 9886
law 9901
subst 9889 9885 9820 9900 9902
+ 9447 9465
+ 9446 9891
= 9904 9905
spec 9897 9429 9898
spec 9906 9870 9907
subst 9884 9886 9821 9903 9908
refl 9880
law 9910
subst 9883 9879 9821 9909 9911
+ 9447 8
+ 5 9891
= 9913 9914
spec 9897 1 9898
spec 9915 9871 9916
subst 9878 9880 9822 9912 9917
+ 9431 9561
+ 9430 9919
+ 9815 9564
+ 9447 9921
= 9922 9891
= 9921 1
+ 4218 112
+ 9429 9925
+ 1 9926
+ 267 9927
+ 693 127
+ 9446 9929
+ 5 9930
+ 5038 9931
= 9932 1
+ 267 9926
+ 1 9934
+ 5038 9930
+ 5 9936
= 9937 8
= 9936 1
+ 267 9925
+ 9429 9940
+ 5038 9929
+ 9446 9942
= 9943 9465
+ 5038 9472
+ 693 9481
= 9945 9946
+ 5200 8
+ 5200 1
+ 5 9949
= 9948 9950
all 9951
spec 34 267 1781
spec 9952 4218 9953
spec 9947 112 9954
refl 9941
law 9956
subst 9944 9940 9870 9955 9957
+ 5038 9465
+ 9446 9481
= 9959 9960
spec 9952 9429 9953
spec 9961 9925 9962
subst 9939 9941 9871 9958 9963
refl 9935
law 9965
subst 9938 9934 9871 9964 9966
+ 5038 8
+ 5 9481
= 9968 9969
spec 9952 1 9953
spec 9970 9926 9971
subst 9933 9935 9872 9967 9972
+ 112 9561
+ 267 9974
+ 127 9564
+ 5038 9976
= 9977 9481
= 9976 1
+ 112 9560
+ 1 9980
+ 127 9563
+ 5 9982
= 9983 8
= 9982 1
+ 112 4218
+ 9429 9986
+ 127 693
+ 9446 9988
= 9989 9465
= 128 9549
spec 15 112 1781
spec 9991 4218 9992
refl 9987
law 9994
subst 9990 9986 9925 9993 9995
+ 127 9465
+ 9446 128
= 9997 9998
+ 266 8
+ 5 1380
= 10000 10001
all 10002
spec 34 112 1781
spec 10003 9429 10004
spec 9999 4218 10005
subst 9985 9987 9926 9996 10006
refl 9981
law 10008
subst 9984 9980 9926 10007 10009
spec 10003 1 10004
spec 4527 9560 10011
subst 9979 9981 9927 10010 10012
refl 9975
law 10014
subst 9978 9974 9927 10013 10015
+ 9815 1
+ 5038 128
= 10017 10018
+ 5200 5
+ 10020 1
= 10021 9948
all 10022
spec 23 267 1781
spec 10023 112 10024
spec 10019 9561 10025
subst 9924 9975 9928 10016 10026
subst 9924 9928 9872 9973 10027
refl 9920
law 10029
subst 9923 9919 9872 10028 10030
+ 9816 1
+ 9447 10017
= 10032 10033
spec 9490 9431 9491
spec 10034 9561 10035
subst 9869 9920 9873 10031 10036
subst 9869 9873 9822 9918 10037
refl 9865
law 10039
subst 9868 9864 9822 10038 10040
+ 9817 1
+ 17 10032
= 10042 10043
spec 9502 9432 9503
spec 10044 9561 10045
subst 9819 9865 9823 10041 10046
subst 9819 9823 9436 9863 10047
+ 9433 9171
+ 9817 9420
= 10050 10042
= 9420 1
* 9553 1
* 9557 5
= 10054 1
* 9552 1
+ 55 10056
* 9556 5
+ 232 10058
= 10059 1
+ 1 10056
+ 5 10058
= 10062 8
= 10058 1
* 9428 1
+ 10065 3606
* 9445 5
* 400 5
+ 10067 10068
= 10069 1
+ 9429 3606
+ 9446 10068
= 10072 9465
* 400 1
= 10074 2547
spec 66 266 1781
spec 10075 1 10076
refl 10071
law 10078
subst 10073 3606 4218 10077 10079
+ 1 10068
= 10069 10081
= 10067 1
* 127 4218
* 266 693
= 10085 1
* 4396 266
* 267 1
* 5 3606
= 10088 10089
spec 85 127 4392
spec 10090 266 10091
* 3601 266
* 4407 400
= 10094 2547
= 3606 4218
spec 66 127 1781
spec 10096 1 10097
refl 10093
law 10099
subst 10095 3601 4396 10098 10100
= 1 10094
* 10068 1
* 400 59
= 10103 10104
all 10105
spec 86 127 1781
spec 10106 1 10107
spec 4410 266 10108
subst 10102 10093 10084 10109 10100
subst 10086 10093 10087 10101 10110
subst 10086 10087 9429 10092 10111
* 127 3606
* 266 10068
= 10114 3606
refl 10113
law 10116
subst 10115 3606 4218 10077 10117
* 9445 1
* 266 10074
= 10119 10120
spec 10106 266 10107
spec 10121 1 10122
subst 10083 10113 10084 10118 10123
subst 10083 10084 9429 10112 10124
refl 10066
law 10126
subst 10082 10065 9429 10125 10127
subst 10070 10071 9560 10080 10128
* 9556 1
+ 10119 10074
= 10130 10131
* 9715 1
* 9484 1
+ 10134 59
= 10133 10135
all 10136
spec 80 9428 1781
spec 10137 266 10138
spec 10132 1 10139
subst 10064 10066 9560 10129 10140
refl 10061
law 10142
subst 10063 10056 9560 10141 10143
+ 1 10058
= 10059 10145
spec 56 1 1781
refl 10057
law 10148
subst 10146 55 1 10147 10149
subst 10060 10061 9561 10144 10150
* 9557 1
+ 55 10130
= 10152 10153
spec 9765 9552 9766
spec 10154 1 10155
subst 10055 10057 9561 10151 10156
= 9420 64
subst 10158 8343 9553 9798 9423
subst 10052 10053 9561 10157 10159
refl 10049
law 10161
subst 10051 9171 9561 10160 10162
+ 1 9420
= 9426 10164
= 9417 1
= 9417 9549
= 9416 1
= 9416 70
refl 9410
law 10170
subst 10169 8343 9553 9798 10171
subst 10168 9587 9440 9632 10172
refl 9411
law 10174
subst 10167 9410 9440 10173 10175
subst 10166 9468 9433 9506 10176
+ 9411 9171
refl 10178
law 10179
subst 10165 9411 9433 10177 10180
subst 9427 10049 9814 10163 10181
subst 9427 9814 9436 10048 10182
subst 9427 9436 9404 9813 10183
subst 9419 9171 17 9425 10184
subst 9409 9411 400 9415 10185
mp 9405 9406 10186
intro 10187
mp 9402 1781 10188
intro 10189
gen 10190
mp 9396 1781 10191
intro 10192
dne 10193
mp 9393 1781 10194
intro 10195
gen 10196
mp 669 9388 10197
intro 10198
dne 10199
mp 1041 9382 10200
intro 10201
intro 10202
intro 10203
gen 10204
gen 10205
gen 10206
gen 10207
gen 10208
mp 1051 9375 10209
intro 10210
+ 4080 17
* 427 10212
+ 112 10213
= 10214 1
* 1 360
* 17 112
* 1 10217
* 112 112
* 17 10219
* 1 10220
+ 17 10217
+ 5 10222
+ 10221 10223
+ 10218 10224
+ 10216 10225
+ 64 10226
* 5 10212
+ 10228 112
* 10229 425
+ 10230 17
= 1 10231
= 10231 1
+ 10221 10222
+ 10218 10234
+ 10216 10235
+ 64 10236
+ 10237 5
* 5 6687
* 112 127
* 5 10240
* 127 127
* 112 10242
* 5 10243
+ 112 10240
+ 10244 10245
+ 10241 10246
+ 10239 10247
+ 1307 10248
+ 10249 17
= 10250 1
+ 10236 5
+ 64 10252
+ 10248 17
+ 1307 10254
+ 1307 1
= 10255 10256
= 10254 1
+ 10235 5
+ 10216 10259
+ 10247 17
+ 10239 10261
+ 10239 1
= 10262 10263
= 10261 1
+ 10234 5
+ 10218 10266
+ 10246 17
+ 10241 10268
+ 10241 1
= 10269 10270
= 10268 1
+ 10222 5
+ 10221 10273
+ 10245 17
+ 10244 10275
+ 10244 1
= 10276 10277
= 10275 1
+ 5 10217
+ 17 10280
+ 112 25
+ 17 113
= 10282 10283
spec 4528 5 4529
spec 10284 10217 10285
+ 10217 5
+ 17 10287
+ 10240 17
+ 112 10289
= 10290 113
+ 10240 1
+ 1 10240
= 10292 10293
spec 15 10217 1781
spec 10294 5 10295
refl 10288
law 10297
subst 10291 10287 10280 10296 10298
+ 10245 1
+ 112 10292
= 10300 10301
spec 4547 10217 4548
spec 10302 5 10303
subst 10279 10288 10281 10299 10304
subst 10279 10281 10223 10286 10305
refl 10274
law 10307
subst 10278 10273 10223 10306 10308
+ 10246 1
+ 10244 10300
= 10310 10311
* 266 266
* 127 10313
* 17 10314
+ 10315 5
+ 10316 1
+ 10315 8
= 10317 10318
all 10319
spec 23 10221 1781
spec 10320 10222 10321
spec 10312 5 10322
subst 10272 10274 10224 10309 10323
refl 10267
law 10325
subst 10271 10266 10224 10324 10326
+ 10247 1
+ 10241 10310
= 10328 10329
* 17 9428
+ 10331 5
+ 10332 1
+ 10331 8
= 10333 10334
all 10335
spec 23 10218 1781
spec 10336 10234 10337
spec 10330 5 10338
subst 10265 10267 10225 10327 10339
refl 10260
law 10341
subst 10264 10259 10225 10340 10342
+ 10248 1
+ 10239 10328
= 10344 10345
* 17 1219
+ 10347 5
+ 10348 1
+ 10347 8
= 10349 10350
all 10351
spec 23 10216 1781
spec 10352 10235 10353
spec 10346 5 10354
subst 10258 10260 10226 10343 10355
refl 10253
law 10357
subst 10257 10252 10226 10356 10358
+ 10249 1
+ 1307 10344
= 10360 10361
+ 10287 1
+ 10217 8
= 10363 10364
all 10365
spec 23 64 1781
spec 10366 10236 10367
spec 10362 5 10368
subst 10251 10253 10227 10359 10369
= 10231 42
= 10230 1
+ 10218 17
+ 64 10373
* 10374 4464
+ 10241 112
+ 1307 10376
* 10377 4520
= 10378 1
+ 64 10216
+ 10380 10235
+ 1307 10239
+ 10382 1
+ 1307 10263
= 10383 10384
spec 10366 10216 10367
spec 10385 10235 10386
* 64 4464
* 10373 4464
+ 10388 10389
* 1307 4520
* 10376 4520
+ 10391 10392
= 10393 1
+ 10380 10389
+ 10382 10392
= 10396 10383
= 10392 1
+ 10218 10221
+ 10399 10222
+ 10241 10244
+ 10401 1
+ 10241 10277
= 10402 10403
spec 10336 10221 10337
spec 10404 10222 10405
* 10218 4464
* 17 4464
+ 10407 10408
* 10241 4520
* 112 4520
+ 10410 10411
= 10412 1
+ 10399 10408
+ 10401 10411
= 10415 10402
= 10411 1
+ 9600 10217
* 112 51
+ 10419 10240
= 10420 10293
spec 53 17 1781
refl 10418
law 10423
subst 10421 9600 17 10422 10424
* 112 223
+ 10419 884
= 10426 10427
* 127 8
+ 3690 3601
= 10429 10430
all 10431
spec 74 17 1781
spec 10432 51 10433
spec 10428 112 10434
subst 10417 10418 10222 10425 10435
refl 10414
law 10437
subst 10416 10408 10222 10436 10438
+ 1 10411
= 10412 10440
= 10410 1
* 10218 51
* 10218 112
+ 10443 10444
* 10241 51
* 10241 127
+ 10446 10447
= 10448 1
+ 10218 10444
+ 10241 10447
= 10451 10270
= 10447 1
* 10217 112
* 1 10454
* 10240 127
* 5 10456
= 10457 59
* 10240 1
* 112 3601
= 10459 10460
all 4406
spec 86 17 1781
spec 10462 112 10463
spec 10461 112 10464
refl 10455
law 10466
subst 10458 10454 10220 10465 10467
* 10241 1
* 5 10459
= 10469 10470
spec 85 10217 4392
spec 10471 112 10472
subst 10453 10455 10221 10468 10473
refl 10450
law 10475
subst 10452 10444 10221 10474 10476
+ 1 10447
= 10448 10478
spec 53 10218 1781
refl 10445
law 10481
subst 10479 10443 10218 10480 10482
subst 10449 10450 10399 10477 10483
* 10241 223
+ 10446 10469
= 10485 10486
* 10331 8
* 10331 5
* 10331 1
+ 10489 10490
= 10488 10491
all 10492
spec 74 10218 1781
spec 10493 51 10494
spec 10487 112 10495
subst 10442 10445 10399 10484 10496
refl 10409
law 10498
subst 10441 10407 10399 10497 10499
subst 10413 10414 10400 10439 10500
* 10376 1
+ 10469 884
= 10502 10503
* 10332 1
+ 10490 59
= 10505 10506
all 10507
spec 80 10218 1781
spec 10508 17 10509
spec 10504 4464 10510
subst 10398 10409 10400 10501 10511
subst 10398 10400 10235 10406 10512
refl 10395
law 10514
subst 10397 10389 10235 10513 10515
+ 1 10392
= 10393 10517
= 10391 1
* 64 51
* 64 112
+ 10520 10521
* 1307 51
* 1307 127
+ 10523 10524
= 10525 1
+ 64 10521
+ 1307 10524
= 10528 10256
* 1307 1
* 5 70
= 10530 10531
spec 85 5 4392
spec 10532 112 10533
refl 10527
law 10535
subst 10529 10521 10216 10534 10536
+ 1 10524
= 10525 10538
spec 53 64 1781
refl 10522
law 10541
subst 10539 10520 64 10540 10542
subst 10526 10527 10380 10537 10543
* 1307 223
+ 10523 10530
= 10545 10546
* 10217 8
* 10217 5
* 10217 1
+ 10549 10550
= 10548 10551
all 10552
spec 74 64 1781
spec 10553 51 10554
spec 10547 112 10555
subst 10519 10522 10380 10544 10556
refl 10390
law 10558
subst 10518 10388 10380 10557 10559
subst 10394 10395 10381 10516 10560
* 10377 1
+ 10530 10502
= 10562 10563
* 10287 1
+ 10550 59
= 10565 10566
all 10567
spec 80 64 1781
spec 10568 10373 10569
spec 10564 4464 10570
subst 10379 10390 10381 10561 10571
subst 10379 10381 10237 10387 10572
* 10374 334
* 10377 425
= 10575 10562
= 425 1
spec 9991 51 9992
= 1 4532
= 4532 1
= 9776 193
add0 112
law 10582
refl 4499
law 10584
subst 10581 4206 112 10583 10585
addS 112 0
law 10587
subst 10580 4499 334 10586 10588
refl 4495
law 10590
subst 10579 4495 334 10589 10591
subst 10577 4495 4464 10578 10592
refl 10574
law 10594
subst 10576 334 4464 10593 10595
* 1 425
= 10230 10597
= 10229 1
+ 64 10218
+ 10600 17
+ 1307 10241
+ 10602 1
+ 1307 10270
= 10603 10604
spec 10366 10218 10367
spec 10605 17 10606
= 10229 4491
= 10228 1
* 1 10280
* 5 25
+ 1307 59
= 10611 10612
spec 73 5 9650
spec 10613 10217 10614
= 10228 59
= 10212 1
= 10212 42
spec 4397 17 4398
refl 1020
law 10620
subst 10618 934 10217 10619 10621
subst 10617 10287 10280 10296 10622
refl 1023
law 10624
subst 10616 1020 10280 10623 10625
subst 10609 10610 10600 10615 10626
refl 1024
law 10628
subst 10608 1023 10600 10627 10629
subst 10599 10601 10374 10607 10630
refl 1025
law 10632
subst 10598 1024 10374 10631 10633
subst 10372 10574 10375 10596 10634
subst 10372 10375 10237 10573 10635
refl 1026
law 10637
subst 10371 1025 10237 10636 10638
subst 10233 10238 10227 10370 10639
subst 10232 1026 10227 10640 10638
+ 10221 10280
+ 10218 10642
+ 10216 10643
+ 64 10644
+ 17 10645
+ 17 10240
+ 10244 10647
+ 10241 10648
+ 10239 10649
+ 1307 10650
+ 112 10651
= 10652 1
+ 17 10644
+ 64 10654
+ 112 10650
+ 1307 10656
= 10657 10256
= 10656 1
+ 17 10643
+ 10216 10660
+ 112 10649
+ 10239 10662
= 10663 10263
= 10662 1
+ 17 10642
+ 10218 10666
+ 112 10648
+ 10241 10668
= 10669 10270
= 10668 1
+ 10221 10281
+ 112 10647
+ 10244 10673
= 10674 10277
refl 10672
law 10676
subst 10675 10281 10223 10286 10677
+ 112 10277
+ 10244 113
= 10679 10680
spec 4528 10221 4529
spec 10681 10280 10682
subst 10671 10672 10224 10678 10683
refl 10667
law 10685
subst 10670 10666 10224 10684 10686
+ 112 10270
+ 10241 113
= 10688 10689
spec 4528 10218 4529
spec 10690 10642 10691
subst 10665 10667 10225 10687 10692
refl 10661
law 10694
subst 10664 10660 10225 10693 10695
+ 112 10263
+ 10239 113
= 10697 10698
spec 4528 10216 4529
spec 10699 10643 10700
subst 10659 10661 10226 10696 10701
refl 10655
law 10703
subst 10658 10654 10226 10702 10704
+ 112 10256
+ 1307 113
= 10706 10707
spec 4528 64 4529
spec 10708 10644 10709
subst 10653 10655 10227 10705 10710
= 10214 113
= 10213 1
+ 1 800
+ 51 10714
* 10715 10280
+ 5 457
+ 51 10717
* 10718 10647
= 10719 1
+ 10216 10399
+ 64 10721
+ 10280 10722
+ 10239 10401
+ 1307 10724
+ 10647 10725
= 10726 1
+ 10221 10217
+ 10218 10728
+ 10216 10729
+ 64 10730
+ 5 10731
+ 10244 10240
+ 10241 10733
+ 10239 10734
+ 1307 10735
+ 17 10736
= 10737 1
+ 5 10730
+ 64 10739
+ 17 10735
+ 1307 10741
= 10742 10256
= 10741 1
+ 5 10729
+ 10216 10745
+ 17 10734
+ 10239 10747
= 10748 10263
= 10747 1
+ 5 10728
+ 10218 10751
+ 17 10733
+ 10241 10753
= 10754 10270
+ 17 10277
+ 10244 25
= 10756 10757
spec 9845 10221 9846
spec 10758 10217 10759
refl 10752
law 10761
subst 10755 10751 10642 10760 10762
+ 17 10270
+ 10241 25
= 10764 10765
spec 9845 10218 9846
spec 10766 10728 10767
subst 10750 10752 10643 10763 10768
refl 10746
law 10770
subst 10749 10745 10643 10769 10771
+ 17 10263
+ 10239 25
= 10773 10774
spec 9845 10216 9846
spec 10775 10729 10776
subst 10744 10746 10644 10772 10777
refl 10740
law 10779
subst 10743 10739 10644 10778 10780
+ 17 10256
+ 1307 25
= 10782 10783
spec 9845 64 9846
spec 10784 10730 10785
subst 10738 10740 10645 10781 10786
+ 10217 10722
+ 5 10788
+ 10240 10725
+ 17 10790
= 10791 25
= 10790 1
+ 10217 10721
+ 64 10794
+ 10240 10724
+ 1307 10796
= 10797 10256
= 10796 1
+ 10217 10399
+ 10216 10800
+ 10240 10401
+ 10239 10802
= 10803 10263
= 10802 1
+ 10217 10221
+ 10218 10806
+ 10240 10244
+ 10241 10808
= 10809 10270
spec 10294 10221 10295
refl 10807
law 10812
subst 10810 10806 10728 10811 10813
+ 10240 10270
+ 10241 10292
= 10815 10816
+ 9428 8
+ 9428 1
+ 5 10819
= 10818 10820
all 10821
spec 34 10217 1781
spec 10822 10218 10823
spec 10817 10221 10824
subst 10805 10807 10729 10814 10825
refl 10801
law 10827
subst 10804 10800 10729 10826 10828
+ 10240 10263
+ 10239 10292
= 10830 10831
spec 10822 10216 10823
spec 10832 10399 10833
subst 10799 10801 10730 10829 10834
refl 10795
law 10836
subst 10798 10794 10730 10835 10837
+ 10240 10256
+ 1307 10292
= 10839 10840
spec 10822 64 10823
spec 10841 10721 10842
subst 10793 10795 10731 10838 10843
refl 10789
law 10845
subst 10792 10788 10731 10844 10846
+ 10647 1
+ 17 10292
= 10848 10849
spec 9502 10217 9503
spec 10850 10722 10851
subst 10727 10789 10732 10847 10852
subst 10727 10732 10645 10787 10853
* 51 10280
* 10714 10280
+ 10855 10856
* 51 10647
* 10717 10647
+ 10858 10859
= 10860 1
+ 10280 10856
+ 10647 10859
= 10863 10848
= 10859 1
+ 10216 10221
+ 10600 10866
+ 10239 10244
+ 10602 10868
= 10869 1
+ 10218 10866
+ 64 10871
+ 10241 10868
+ 1307 10873
= 10874 10256
+ 10241 10263
+ 10239 10270
= 10876 10877
+ 10331 1
+ 5 10879
= 10334 10880
all 10881
spec 34 10218 1781
spec 10882 10216 10883
spec 10878 10221 10884
refl 10872
law 10886
subst 10875 10871 10721 10885 10887
spec 10605 10866 10606
subst 10870 10872 10722 10888 10889
* 800 10280
+ 10610 10891
* 5 10647
* 457 10647
+ 10893 10894
= 10895 1
+ 10600 10891
+ 10602 10894
= 10898 10603
= 10894 1
* 800 5
* 800 10217
+ 10901 10902
* 457 17
* 457 10240
+ 10904 10905
= 10906 1
+ 10216 10902
+ 10239 10905
= 10909 10263
= 10905 1
* 112 10217
* 1 10912
* 127 10240
* 5 10914
= 10915 59
= 10914 1
* 934 112
* 4080 127
= 10919 4396
refl 10918
law 10921
subst 10920 934 10217 10619 10922
= 1 10919
* 4080 1
* 127 884
= 10925 10926
spec 4411 17 4412
spec 10927 112 10928
subst 10924 10918 10912 10929 10922
subst 10917 10918 10454 10923 10930
subst 10917 10454 10220 10465 10931
refl 10913
law 10933
subst 10916 10912 10220 10932 10934
spec 4391 10217 4393
subst 10911 10913 10221 10935 10936
refl 10908
law 10938
subst 10910 10902 10221 10937 10939
+ 1 10905
= 10906 10941
= 10904 1
* 1 148
* 5 146
= 10945 59
spec 4397 5 4398
refl 10944
law 10948
subst 10946 148 360 10947 10949
spec 4391 5 4393
subst 10943 10944 10216 10950 10951
refl 10903
law 10953
subst 10942 10901 10216 10952 10954
subst 10907 10908 10866 10940 10955
* 457 25
+ 10904 4389
= 10957 10958
* 6261 8
* 6261 5
* 6261 1
+ 10961 10962
= 10960 10963
all 10964
spec 74 800 1781
spec 10965 5 10966
spec 10959 10217 10967
subst 10900 10903 10866 10956 10968
refl 10897
law 10970
subst 10899 10891 10866 10969 10971
+ 1 10894
= 10895 10973
refl 10892
law 10975
subst 10974 10610 10600 10615 10976
subst 10896 10897 10867 10972 10977
* 10717 1
+ 59 4389
= 10979 10980
spec 79 800 9676
spec 10981 10280 10982
subst 10865 10892 10867 10978 10983
subst 10865 10867 10722 10890 10984
refl 10862
law 10986
subst 10864 10856 10722 10985 10987
+ 1 10859
= 10860 10989
= 10858 1
* 51 10217
+ 232 10992
* 51 10240
+ 6861 10994
= 10995 1
+ 5 10992
+ 17 10994
= 10998 25
spec 56 10217 1781
refl 10997
law 11001
subst 10999 10992 10217 11000 11002
+ 1 10994
= 10995 11004
spec 56 5 1781
refl 10993
law 11007
subst 11005 232 5 11006 11008
subst 10996 10997 10280 11003 11009
* 51 25
+ 6861 55
= 11011 11012
* 51 8
+ 232 55
= 11014 11015
all 11016
spec 74 51 1781
spec 11017 5 11018
spec 11013 10217 11019
subst 10991 10993 10280 11010 11020
refl 10857
law 11022
subst 10990 10855 10280 11021 11023
subst 10861 10862 10723 10988 11024
* 10718 1
+ 55 10979
= 11026 11027
spec 9765 10714 9766
spec 11028 10280 11029
subst 10720 10857 10723 11025 11030
subst 10720 10723 10645 10854 11031
* 10715 1020
* 10718 10212
= 11034 11026
refl 11033
law 11036
subst 11035 1020 10280 10623 11037
* 1 10212
= 10213 11039
= 427 1
+ 10714 51
+ 10717 51
= 11043 1
+ 51 800
+ 1 11045
+ 5 223
+ 51 8
= 11047 11048
spec 34 1 1781
spec 33 51 11050
spec 11049 800 11051
+ 800 51
+ 1 11053
+ 457 51
+ 5 11055
= 11056 8
+ 1 457
= 6256 11058
spec 15 800 1781
spec 11059 51 11060
refl 11054
law 11062
subst 11057 11053 11045 11061 11063
+ 10717 1
+ 5 6256
= 11065 11066
spec 22 800 9545
spec 11067 51 11068
subst 11044 11054 11046 11064 11069
subst 11044 11046 10715 11052 11070
s 10714
= 1 11043
+ 10714 0
s 11074
+ 10717 0
s 11076
= 11077 193
add0 10714
law 11079
refl 11075
law 11081
subst 11078 11074 10714 11080 11082
addS 10714 0
law 11084
subst 11044 11075 11072 11083 11085
refl 11042
law 11087
subst 11073 11042 11072 11086 11088
= 427 193
= 426 1
* 4464 1
* 4520 5
= 11093 1
+ 55 884
+ 232 3690
= 11096 1
+ 1 884
+ 5 3690
= 11099 8
refl 11098
law 11101
subst 11100 884 800 4399 11102
+ 1 3690
= 11096 11104
refl 11095
law 11106
subst 11105 55 1 10147 11107
subst 11097 11098 10714 11103 11108
* 4520 1
+ 55 3601
= 11110 11111
spec 9765 112 9766
spec 11112 1 11113
subst 11094 11095 10714 11109 11114
= 426 64
refl 618
law 11117
subst 11116 334 4464 10593 11118
subst 11091 11092 10714 11115 11119
refl 1019
law 11121
subst 11090 618 10714 11120 11122
subst 11041 11072 11042 11089 11123
subst 11041 11042 10715 11071 11124
refl 1021
law 11126
subst 11040 1019 10715 11125 11127
subst 10713 11033 10716 11038 11128
subst 10713 10716 10645 11032 11129
refl 1022
law 11131
subst 10712 1021 10645 11130 11132
subst 10215 10646 10227 10711 11133
subst 10215 10227 1026 10641 11134
gen 11135
gen 11136
gen 11137
gen 11138
mp 1031 10211 11139
intro 11140
imp 1000 8960
all 11142
imp 11143 89
all 11144
imp 11145 89
imp 204 11146
all 11147
spec 11147 1 1781
spec 92 1 1781
mp 92 11149 11150
intro 11151
imp 630 8960
all 11153
imp 11154 89
all 11155
imp 11156 89
imp 219 11157
imp 11147 11158
all 11159
= 7 0
imp 11161 89
all 11162
imp 11163 89
imp 11164 1009
all 11165
imp 11166 89
all 11167
imp 11168 89
imp 97 11169
ind 11147
* 6 112
s 11172
* 11173 1
* 252 0
s 11175
= 11174 11176
imp 11177 89
all 11178
imp 11179 89
imp 11164 11180
all 11181
spec 11167 0 1781
imp 97 186
imp 250 11184
spec 2354 0 2355
spec 11185 1 11186
mp 11164 11187 1781
mp 97 11188 5283
mp 180 2345 11189
intro 11190
dne 11191
intro 11192
gen 11193
mp 11182 11183 11194
intro 11195
intro 11196
mp 11170 11171 11197
spec 8896 5 8897
mp 102 11199 8899
mp 219 11200 1781
mp 204 1781 11201
= 7 425
imp 11203 89
all 11204
imp 11205 89
* 8374 17
s 11207
= 8970 11208
imp 11209 89
all 11210
imp 11211 89
imp 11206 11212
all 11213
imp 11214 89
all 11215
imp 11216 89
* 961 5
= 11218 9172
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
all 11223
= 113 112
imp 11225 89
all 11226
imp 11227 89
* 1071 5
= 11229 9184
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
all 11234
imp 11235 89
imp 1465 11236
imp 9114 11237
imp 8372 11238
imp 1639 11239
imp 7950 8422
imp 227 11241
all 11242
* 1148 5
s 9210
= 11244 11245
imp 11246 89
all 11247
imp 11248 89
imp 11249 89
all 11250
imp 11251 89
imp 219 11252
imp 8503 11253
imp 11243 11254
imp 8418 11255
all 11256
= 59 405
imp 11258 89
all 11259
imp 11260 89
imp 564 11261
imp 227 11262
all 11263
* 1180 5
* 7675 1
s 11266
= 11265 11267
imp 11268 89
all 11269
imp 11270 89
imp 11271 89
all 11272
imp 11273 89
imp 219 11274
imp 956 11275
imp 11264 11276
imp 2613 11277
all 11278
all 11279
spec 977 112 1781
spec 11280 17 11281
spec 11257 17 11282
spec 11240 5 11283
mp 945 11284 1781
mp 952 11285 1781
spec 92 17 1781
mp 11228 11286 11287
mp 1201 11288 1781
= 7 533
imp 11290 89
all 11291
imp 11292 89
* 9315 17
s 11294
= 9343 11295
imp 11296 89
all 11297
imp 11298 89
imp 11293 11299
all 11300
imp 11301 89
all 11302
imp 11303 89
= 7 750
imp 11305 89
all 11306
imp 11307 89
* 8646 1
* 8677 17
s 11310
= 11309 11311
imp 11312 89
all 11313
imp 11314 89
imp 11308 11315
all 11316
imp 11317 89
all 11318
imp 11319 89
* 127 11295
+ 11321 17
* 9315 11322
s 11323
= 9343 11324
imp 11325 89
all 11326
imp 11327 89
imp 11293 11328
all 11329
* 17 9172
+ 11331 1
spec 11318 11332 1781
* 1180 1
= 11334 5
imp 11335 89
all 11336
imp 11337 89
s 9420
* 9024 11339
* 112 11339
+ 11341 5
* 8374 11342
s 11343
= 1 11324
* 9315 1
s 11346
* 127 11347
+ 11348 1
* 9315 11349
s 11350
* 9317 11347
= 11351 11352
* 8677 1
s 11354
* 5 11355
+ 11356 1
* 8677 11357
s 11358
* 8677 5
s 11360
* 11361 11355
= 11359 11362
all 11363
spec 988 8374 1781
spec 11364 112 11365
spec 11353 5 11366
refl 11344
law 11368
subst 11345 11344 11340 11367 11369
imp 5587 89
* 9317 11295
= 9343 11372
imp 11373 89
all 11374
imp 11375 89
* 8677 266
s 11377
= 11334 11378
imp 11379 89
all 11380
imp 11381 89
* 11378 5
= 11334 11383
imp 11384 89
all 11385
imp 11386 89
imp 11382 11387
= 9267 17
imp 11389 89
all 11390
imp 11391 89
= 9267 69
imp 11393 89
all 11394
imp 11395 89
imp 11392 11396
all 11397
* 193 400
s 11399
spec 895 11400 1781
spec 11398 9024 11401
spec 11388 11339 11402
= 11309 11378
imp 11404 89
all 11405
imp 11406 89
imp 1703 11407
spec 11408 1 1781
spec 210 1 1781
spec 209 127 11410
spec 898 1 1781
spec 897 127 11412
mp 11293 11413 1781
mp 2909 11411 11414
mp 11371 11415 1781
mp 1379 11409 11416
mp 9347 11403 11417
mp 11376 1781 11418
intro 11419
* 8677 112
s 11421
* 11378 11422
= 11309 11423
imp 11424 89
all 11425
imp 11426 89
subst 3576 1 127 1781 3578
* 750 405
s 11429
* 11430 1
= 11431 5
imp 11432 89
all 11433
imp 11434 89
* 11339 9024
= 1 11372
* 9317 1
* 1 9317
= 11438 11439
spec 66 9024 1781
spec 11440 11339 11441
refl 11340
law 11443
subst 11437 11340 11436 11442 11444
* 7645 1
= 11446 11295
imp 11447 89
all 11448
imp 11449 89
= 11431 11422
imp 11451 89
all 11452
imp 11453 89
* 11422 5
= 11431 11455
imp 11456 89
all 11457
imp 11458 89
imp 11454 11459
* 2622 513
s 11461
* 11462 1
= 11463 17
imp 11464 89
all 11465
imp 11466 89
= 11463 69
imp 11468 89
all 11469
imp 11470 89
imp 11467 11471
all 11472
spec 895 7616 1781
spec 11473 11339 11474
spec 11460 9024 11475
* 7616 17
= 11477 11339
spec 11448 17 1781
mp 11478 11479 1781
intro 11480
mp 11450 11476 11481
subst 11435 11436 11340 11445 11482
subst 11427 127 1 11428 11483
mp 11376 1781 11484
intro 11485
mp 11371 11420 11486
intro 11487
dne 11488
subst 11338 11340 11344 11370 11489
intro 11490
gen 11491
mp 11330 11333 11492
intro 11493
mp 11320 1781 11494
intro 11495
gen 11496
mp 11221 1781 11497
intro 11498
dne 11499
mp 11304 1781 11500
intro 11501
gen 11502
mp 11224 11289 11503
intro 11504
dne 11505
mp 11217 1781 11506
intro 11507
gen 11508
mp 11145 11202 11509
intro 11510
dne 11511
intro 11512
intro 11513
gen 11514
mp 11160 11198 11515
mp 11148 11152 11516
intro 11517
intro 11518
gen 11519
gen 11520
mp 1018 11141 11521
intro 11522
s 148
* 17 11524
+ 11525 5
* 112 11526
s 11527
= 11528 1
* 17 17
* 5 11530
* 1 11531
+ 5170 1307
+ 11532 11533
+ 51 11534
s 934
* 11536 11524
= 1 11537
= 11537 1
+ 51 1307
+ 51 5170
* 11540 11541
+ 51 10217
+ 51 360
* 11543 11544
= 11545 1
+ 11532 1307
+ 11541 11547
* 5 10220
+ 11549 10217
+ 11544 11550
= 11551 1
+ 5170 11547
+ 51 11553
+ 360 11550
+ 51 11555
= 11556 223
+ 11549 1
+ 360 11558
+ 360 1
+ 11549 11560
= 11559 11561
+ 6687 8
+ 6687 1
+ 5 11564
= 11563 11565
all 11566
spec 34 5170 1781
spec 11567 11532 11568
spec 11562 1307 11569
refl 11554
law 11571
subst 11557 11553 11534 11570 11572
+ 11544 1
+ 51 11560
= 11574 11575
+ 9761 1
= 11577 11048
all 11578
spec 23 51 1781
spec 11579 5170 11580
spec 11576 11547 11581
subst 11552 11554 11535 11573 11582
* 51 11541
* 1307 11541
+ 11584 11585
* 51 11544
* 10217 11544
+ 11587 11588
= 11589 1
+ 11541 11585
+ 11544 11588
= 11592 11574
= 11588 1
+ 1307 11532
+ 10217 1
+ 1 10217
= 11596 11597
spec 15 1307 1781
spec 11598 11532 11599
* 1307 5170
+ 10523 11601
* 10217 51
* 10217 360
+ 11603 11604
= 11605 1
+ 1307 11601
+ 10217 11604
= 11608 11596
= 11604 1
* 1 11530
* 5 11611
* 5 10219
* 17 11613
= 11614 1
* 64 11530
spec 10532 11530 10533
* 59 11530
* 69 10219
* 1 10219
= 11619 11620
= 70 5170
spec 66 5 1781
spec 11622 1 11623
refl 11618
law 11625
subst 11621 59 64 11624 11626
= 1 11619
* 148 1
* 112 59
= 11629 11630
all 11631
spec 86 5 1781
spec 11632 1 11633
spec 84 11530 11634
subst 11628 11618 11612 11635 11626
subst 11615 11618 11616 11627 11636
subst 11615 11616 11532 11617 11637
* 17 5170
* 5 11639
* 112 360
* 17 11641
= 11642 70
= 11641 1
* 5170 17
* 360 1
* 5 884
= 11646 11647
spec 85 17 4392
spec 11648 17 11649
* 70 17
* 148 112
= 11652 800
= 884 800
spec 66 17 1781
spec 11654 1 11655
refl 11651
law 11657
subst 11653 70 5170 11656 11658
= 1 11652
spec 10462 1 10463
spec 11631 17 11661
subst 11660 11651 11639 11662 11658
subst 11644 11651 11645 11659 11663
subst 11644 11645 11611 11650 11664
refl 11640
law 11666
subst 11643 11639 11611 11665 11667
* 17 884
= 10550 11669
spec 11632 17 11633
spec 11670 5170 11671
subst 11610 11640 11612 11668 11672
subst 11610 11612 11532 11638 11673
refl 11607
law 11675
subst 11609 11601 11532 11674 11676
+ 1 11604
= 11605 11678
spec 53 1307 1781
refl 11602
law 11681
subst 11679 10523 1307 11680 11682
subst 11606 11607 11595 11677 11683
* 10217 223
+ 11603 10550
= 11685 11686
* 10240 8
* 10240 5
+ 11689 10459
= 11688 11690
all 11691
spec 74 1307 1781
spec 11692 51 11693
spec 11687 5170 11694
subst 11594 11602 11595 11684 11695
subst 11594 11595 11547 11600 11696
refl 11591
law 11698
subst 11593 11585 11547 11697 11699
+ 1 11588
= 11589 11701
= 11587 1
* 51 51
* 51 5170
+ 11704 11705
* 51 360
+ 11704 11707
= 11708 1
+ 51 11705
+ 51 11707
= 11711 223
spec 56 5170 1781
refl 11710
law 11714
subst 11712 11705 5170 11713 11715
+ 1 11707
= 11708 11717
spec 56 51 1781
refl 11706
law 11720
subst 11718 11704 51 11719 11721
subst 11709 11710 11541 11716 11722
* 51 223
+ 11704 55
= 11724 11725
spec 11017 51 11018
spec 11726 5170 11727
subst 11703 11706 11541 11723 11728
refl 11586
law 11730
subst 11702 11584 11541 11729 11731
subst 11590 11591 11548 11700 11732
* 11543 1
+ 55 10550
= 11734 11735
spec 9765 1307 9766
spec 11736 11541 11737
subst 11546 11586 11548 11733 11738
subst 11546 11548 11535 11583 11739
* 11540 979
* 11543 11524
= 11742 11734
= 11524 1
+ 5170 51
+ 1 360
= 11560 11746
spec 15 5170 1781
spec 11747 51 11748
s 5170
+ 360 51
= 1 11751
= 11751 1
+ 5170 0
s 11754
+ 360 0
s 11756
= 11757 193
add0 5170
law 11759
refl 11755
law 11761
subst 11758 11754 5170 11760 11762
addS 5170 0
law 11764
subst 11753 11755 11750 11763 11765
refl 11745
law 11767
subst 11752 11745 11750 11766 11768
= 11524 193
refl 979
law 11771
subst 11770 70 5170 11656 11772
subst 11744 11750 11745 11769 11773
subst 11744 11745 11541 11749 11774
refl 11741
law 11776
subst 11743 979 11541 11775 11777
* 1 11524
= 11537 11779
= 11536 1
+ 1307 51
spec 11598 51 11599
s 1307
+ 10217 51
= 1 11785
= 11785 1
+ 1307 0
s 11788
+ 10217 0
s 11790
= 11791 193
add0 1307
law 11793
refl 11789
law 11795
subst 11792 11788 1307 11794 11796
addS 1307 0
law 11798
subst 11787 11789 11784 11797 11799
refl 11782
law 11801
subst 11786 11782 11784 11800 11802
= 11536 193
spec 11654 5 11655
refl 984
law 11806
subst 11804 69 1307 11805 11807
subst 11781 11784 11782 11803 11808
subst 11781 11782 11540 11783 11809
refl 985
law 11811
subst 11780 984 11540 11810 11812
subst 11539 11741 11542 11778 11813
subst 11539 11542 11535 11740 11814
subst 11538 985 11535 11815 11812
+ 11534 51
+ 360 10217
+ 11549 11818
+ 11819 51
= 11820 1
+ 51 11533
+ 11532 11822
+ 11549 223
+ 51 11558
= 11824 11825
* 17 10243
+ 11827 8
+ 11827 1
+ 5 11829
= 11828 11830
all 11831
spec 34 11532 1781
spec 11832 51 11833
spec 11826 11533 11834
+ 11533 51
+ 11532 11836
+ 11818 51
+ 11549 11838
= 11839 11558
= 11838 1
+ 5170 11540
+ 360 223
= 11843 11575
spec 11567 51 11568
spec 11844 1307 11845
+ 5170 11782
+ 360 11785
= 11848 11560
refl 11847
law 11850
subst 11849 11782 11540 11783 11851
+ 11818 1
+ 360 11596
= 11853 11854
+ 6687 5
+ 11856 1
= 11857 11563
all 11858
spec 23 5170 1781
spec 11859 1307 11860
spec 11855 51 11861
subst 11841 11847 11842 11852 11862
subst 11841 11842 11822 11846 11863
refl 11837
law 11865
subst 11840 11836 11822 11864 11866
+ 11819 1
+ 11549 11853
= 11868 11869
+ 11827 5
+ 11871 1
= 11872 11828
all 11873
spec 23 11532 1781
spec 11874 11533 11875
spec 11870 51 11876
subst 11821 11837 11823 11867 11877
subst 11821 11823 11535 11835 11878
s 11534
= 1 11820
+ 11534 0
s 11882
+ 11819 0
s 11884
= 11885 193
add0 11534
law 11887
refl 11883
law 11889
subst 11886 11882 11534 11888 11890
addS 11534 0
law 11892
subst 11821 11883 11880 11891 11893
refl 11817
law 11895
subst 11881 11817 11880 11894 11896
= 11528 193
= 11527 1
* 1 1307
+ 11900 5
+ 1 11901
* 17 11902
* 5 10217
+ 11904 17
+ 5 11905
* 112 11906
= 11907 1
* 17 11901
+ 70 11909
* 112 11905
+ 148 11911
= 11912 1
+ 5170 11909
+ 360 11911
= 11915 11560
= 11911 1
* 17 11900
+ 11918 69
* 112 11904
+ 11920 934
= 11921 1
+ 11532 69
+ 11549 934
= 11924 11558
refl 11923
law 11926
subst 11925 69 1307 11805 11927
+ 1 934
= 11921 11929
= 11920 1
* 17 1307
* 1 11932
* 5 10912
= 11934 59
= 10912 1
* 1307 17
spec 11670 17 11671
* 69 17
= 10918 800
refl 11939
law 11941
subst 11940 69 1307 11805 11942
= 1 10918
* 934 1
* 112 70
= 11945 11946
spec 10462 5 10463
spec 11947 17 11948
subst 11944 11939 11932 11949 11942
subst 11936 11939 11937 11943 11950
subst 11936 11937 11531 11938 11951
refl 11933
law 11953
subst 11935 11932 11531 11952 11954
* 5170 1307
spec 11648 1307 11649
* 70 1307
* 148 10217
= 11959 10218
refl 11958
law 11961
subst 11960 70 5170 11656 11962
= 1 11959
spec 11631 1307 11661
subst 11964 11958 11918 11965 11962
subst 11931 11958 11956 11963 11966
subst 11931 11956 11933 11957 11967
subst 11931 11933 11532 11955 11968
refl 11919
law 11970
subst 11930 11918 11532 11969 11971
subst 11922 11923 11547 11928 11972
+ 11904 1
* 112 11974
+ 11920 884
= 11975 11976
spec 10432 11900 10433
spec 11977 5 11978
subst 11917 11919 11547 11973 11979
refl 11914
law 11981
subst 11916 11909 11547 11980 11982
+ 1 11911
= 11912 11984
refl 11910
law 11986
subst 11985 70 5170 11656 11987
subst 11913 11914 11553 11983 11988
spec 10432 1 10433
spec 9613 11901 11990
subst 11908 11910 11553 11989 11991
subst 11908 11553 11534 11570 11992
= 11527 884
= 11526 1
+ 11901 1
+ 11905 5
= 11997 1
+ 11900 13
+ 11904 8
+ 5 11974
= 12000 12001
* 17 10240
+ 12003 8
+ 12003 1
+ 5 12005
= 12004 12006
all 12007
spec 34 11900 1781
spec 12008 1 12009
spec 12002 5 12010
+ 11900 8
+ 11904 18
= 12013 11974
refl 12012
law 12015
subst 12014 8 13 9803 12016
+ 11905 1
+ 11904 25
= 12018 12019
+ 12003 5
+ 12021 1
= 12022 12004
all 12023
spec 23 11900 1781
spec 12024 5 12025
spec 12020 1 12026
subst 11998 12012 11999 12017 12027
subst 11998 11999 11902 12011 12028
= 11526 13
= 11525 1
* 5 11541
* 17 11544
= 12033 1
+ 5 11900
spec 8933 11900 8934
* 5 5170
+ 9597 12037
* 17 360
+ 9600 12039
= 12040 1
+ 5 12037
+ 17 12039
= 12043 25
= 12039 1
* 64 17
spec 10532 17 10533
* 59 17
* 69 112
= 12049 800
refl 12048
law 12051
subst 12050 59 64 11624 12052
= 1 12049
spec 84 17 11634
subst 12054 12048 12037 12055 12052
subst 12045 12048 12046 12053 12056
subst 12045 12046 11900 12047 12057
refl 12042
law 12059
subst 12044 12037 11900 12058 12060
+ 1 12039
= 12040 12062
refl 12038
law 12064
subst 12063 9597 5 4173 12065
subst 12041 12042 12035 12061 12066
spec 9629 5170 9630
subst 12034 12038 12035 12067 12068
subst 12034 12035 11901 12036 12069
= 11525 70
refl 980
law 12072
subst 12071 979 11541 11775 12073
subst 12031 12032 11901 12070 12074
refl 981
law 12076
subst 12030 980 11901 12075 12077
subst 11995 11996 11902 12029 12078
refl 982
law 12080
subst 11994 981 11902 12079 12081
subst 11899 11903 11534 11993 12082
refl 983
law 12084
subst 11898 982 11534 12083 12085
subst 11529 11880 11817 11897 12086
subst 11529 11817 11535 11879 12087
subst 11529 11535 985 11816 12088
gen 12089
gen 12090
gen 12091
mp 989 11523 12092
intro 12093
* 6962 5
* 7616 1
s 12096
= 12095 12097
imp 12098 89
all 12099
imp 12100 89
imp 12101 89
all 12102
imp 12103 89
= 58 266
imp 12105 89
all 12106
spec 8371 193 1781
spec 488 1 1781
mp 488 12108 12109
= 113 127
imp 12111 89
all 12112
imp 12113 89
imp 1117 186
imp 1876 12115
spec 2354 17 2355
spec 12116 112 12117
+ 193 5
= 12119 17
spec 998 5 1781
+ 6 17
= 12122 1
+ 51 13
+ 168 5
= 1 12125
= 12125 1
+ 4462 5
= 12128 1
+ 51 18
= 12130 223
refl 11048
law 12132
subst 12131 8 13 9803 12133
+ 4462 1
+ 51 25
= 12135 12136
spec 11579 5 11580
spec 12137 1 12138
subst 12129 11048 12124 12134 12139
= 12125 13
= 168 1
+ 5 51
spec 8933 51 8934
= 1 4490
= 4490 1
+ 5 0
s 12147
= 4498 193
add0 5
law 12150
refl 12148
law 12152
subst 12149 12147 5 12151 12153
addS 5 0
law 12155
subst 12146 12148 6 12154 12156
refl 12143
law 12158
subst 12145 12143 6 12157 12159
subst 12142 12143 9761 12144 12160
refl 7
law 12162
subst 12141 6 9761 12161 12163
subst 12127 11577 12124 12140 12164
subst 12126 7 12124 12165 12163
+ 223 5
spec 11579 1 11580
spec 11578 5 12168
= 12122 42
= 6 1
+ 1 51
spec 15 1 1781
spec 14 51 12173
= 1 12143
= 12143 1
+ 1 0
s 12177
= 12148 193
add0 1
law 12180
refl 12178
law 12182
subst 12179 12177 1 12181 12183
addS 1 0
law 12185
subst 12176 12178 193 12184 12186
refl 12172
law 12188
subst 12175 12172 193 12187 12189
subst 12171 12172 223 12174 12190
refl 12119
law 12192
subst 12170 193 223 12191 12193
subst 12123 12167 12124 12169 12194
subst 12123 12124 7 12166 12195
subst 12123 7 17 1781 12196
mp 12120 12121 12197
intro 12198
mp 1000 12118 12199
mp 12114 12200 1781
mp 1465 12110 12201
* 8524 5
s 11446
= 12203 12204
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
* 6962 1
* 6961 6961
* 6961 12213
s 12214
= 12212 12215
imp 12216 89
all 12217
= 223 6961
imp 12219 89
all 12220
imp 12221 89
spec 932 957 1781
= 223 426
imp 12224 89
all 12225
imp 12226 89
imp 227 12227
imp 9118 12228
spec 818 168 1781
spec 12229 266 12230
mp 6113 12231 9149
mp 8418 12232 1781
mp 12222 12223 12233
* 533 405
s 12235
* 12236 5
s 11431
= 12237 12238
imp 12239 89
all 12240
imp 12241 89
imp 12242 89
all 12243
imp 12244 89
* 425 17
* 425 8523
* 12246 12247
+ 12248 5
* 8524 12249
= 12250 12204
imp 12251 89
all 12252
imp 12253 89
* 334 6961
* 3757 12255
+ 12256 1
spec 12243 12257 1781
* 6962 12257
* 7616 12256
s 12260
= 12259 12261
spec 12252 12256 1781
= 12250 1
* 6962 12256
+ 12265 12212
* 8524 12248
+ 12267 12203
= 12268 1
+ 12265 12215
* 8523 8523
* 8523 12271
s 12272
+ 12267 12273
= 12274 1
* 1070 12256
s 12276
+ 12265 12277
* 7529 12248
s 12279
+ 12267 12280
= 12281 1
+ 6962 1070
* 12283 12256
s 12284
+ 8524 7529
* 12286 12248
s 12287
* 1 12248
s 12289
= 12288 12290
= 1 7645
= 7645 1
+ 334 168
* 12294 400
s 12295
+ 425 334
* 12297 314
s 12298
= 12299 1
+ 6961 1070
s 12301
= 1 12286
+ 8524 1
+ 8523 1
s 12305
= 12304 12306
spec 11 6961 1781
spec 12307 1070 12308
refl 12283
law 12310
subst 12303 12283 12302 12309 12311
= 12299 193
* 12297 1
+ 602 618
= 12314 12315
+ 533 5
* 12317 1
* 533 1
+ 12319 59
= 12318 12320
all 12321
spec 80 334 1781
spec 12322 168 12323
spec 12316 400 12324
refl 12296
law 12326
subst 12313 12295 12301 12325 12327
subst 12300 12302 12283 12312 12328
s 4282
= 7645 12330
+ 334 17
s 12332
= 1 12297
addS 334 17
law 12335
refl 12294
law 12337
subst 12334 12294 12333 12336 12338
= 533 193
+ 425 112
= 1 12341
refl 12332
law 12343
subst 12342 12332 127 1781 12344
refl 425
law 12346
subst 12340 127 12332 12345 12347
subst 9772 12333 12294 12339 12348
refl 7616
law 12350
subst 12331 425 12294 12349 12351
subst 12293 12296 12283 12329 12352
subst 12292 7616 12283 12353 12351
refl 12285
law 12355
subst 12291 12283 7616 12354 12356
+ 12265 12276
s 12358
+ 12267 12279
s 12360
= 12361 193
= 1 12287
* 12286 1
* 8524 1
* 7529 1
+ 12365 12366
= 12364 12367
+ 12236 5
* 12369 1
* 12236 1
+ 12371 59
= 12370 12372
all 12373
spec 80 6962 1781
spec 12374 1070 12375
spec 12368 12256 12376
refl 12284
law 12378
subst 12363 12284 12358 12377 12379
refl 12359
law 12381
subst 12362 12358 12284 12380 12382
addS 12265 12276
law 12384
subst 12282 12359 12285 12383 12385
subst 12282 12285 12261 12357 12386
+ 12267 193
= 12274 12388
= 1 12279
= 12279 1
* 168 3757
* 400 12255
* 12392 12393
* 314 12247
* 1 12395
= 12396 12272
* 334 12246
= 1 12398
= 12398 1
* 168 5
* 334 12401
* 334 17
* 425 12403
= 12404 602
refl 12402
law 12406
subst 12405 12401 400 1781 12407
+ 11904 360
+ 1307 12409
+ 5 12410
= 1 12404
= 12404 1
+ 5 1307
* 4464 12414
* 4520 10222
= 12416 1
+ 12414 12409
+ 10222 1
+ 17 11596
= 12419 12420
spec 9502 1307 9503
spec 12421 12409 12422
* 51 12414
* 112 12414
+ 12424 12425
* 51 10222
* 127 10222
+ 12427 12428
= 12429 1
+ 12414 12425
+ 10222 12428
= 12432 12419
= 12428 1
+ 360 11904
+ 1 6687
= 11564 12436
spec 15 360 1781
spec 12437 11904 12438
* 112 1307
+ 148 12440
* 127 10217
+ 146 12442
= 12443 1
+ 360 12440
+ 6687 12442
= 12446 11564
= 12442 1
* 5 934
* 17 4080
= 12450 70
refl 12449
law 12452
subst 12451 934 10217 10619 12453
* 360 17
* 6687 1
* 17 3601
= 12456 12457
spec 11632 112 11633
spec 12458 17 12459
* 148 17
* 146 112
= 12462 800
refl 12461
law 12464
subst 12463 148 360 10947 12465
= 1 12462
* 146 1
* 127 70
= 12468 12469
spec 4411 5 4412
spec 12470 17 12471
subst 12467 12461 12440 12472 12465
subst 12448 12461 12455 12466 12473
subst 12448 12455 12449 12460 12474
subst 12448 12449 11904 12454 12475
refl 12445
law 12477
subst 12447 12440 11904 12476 12478
+ 1 12442
= 12443 12480
refl 12441
law 12482
subst 12481 148 360 10947 12483
subst 12444 12445 12435 12479 12484
* 127 25
+ 146 3601
= 12486 12487
* 266 8
+ 4407 3606
= 12489 12490
all 12491
spec 74 112 1781
spec 12492 5 12493
spec 12488 1307 12494
subst 12434 12441 12435 12485 12495
subst 12434 12435 12409 12439 12496
refl 12431
law 12498
subst 12433 12425 12409 12497 12499
+ 1 12428
= 12429 12501
= 12427 1
* 51 1307
+ 232 12504
+ 6861 10992
= 12506 1
+ 5 12504
+ 17 10992
= 12509 25
spec 56 1307 1781
refl 12508
law 12512
subst 12510 12504 1307 12511 12513
+ 1 10992
= 12506 12515
refl 12505
law 12517
subst 12516 232 5 11006 12518
subst 12507 12508 12414 12514 12519
spec 11013 1307 11019
subst 12503 12505 12414 12520 12521
refl 12426
law 12523
subst 12502 12424 12414 12522 12524
subst 12430 12431 12418 12500 12525
spec 11112 12414 11113
subst 12417 12426 12418 12526 12527
subst 12417 12418 12411 12423 12528
* 4464 12401
* 4520 12403
= 12531 11110
= 12403 1
* 4462 5
* 4464 17
= 12535 1
+ 232 69
+ 6861 934
= 12538 1
+ 5 69
+ 17 934
= 12541 25
refl 12540
law 12543
subst 12542 69 1307 11805 12544
= 12538 11929
refl 12537
law 12547
subst 12546 232 5 11006 12548
subst 12539 12540 12414 12545 12549
= 11092 11095
spec 9765 17 9766
spec 12551 5 12552
subst 12536 12537 12414 12550 12553
= 12403 5170
refl 12401
law 12556
subst 12555 168 4462 4510 12557
subst 12533 12534 12414 12554 12558
refl 12530
law 12560
subst 12532 12401 12414 12559 12561
* 1 12403
= 12404 12563
subst 12564 334 4464 10593 12407
subst 12413 12530 12415 12562 12565
subst 12413 12415 12411 12529 12566
subst 12412 12402 12411 12567 12407
+ 5 360
* 4462 12569
+ 17 6687
* 4464 12571
= 12572 1
+ 1307 11904
+ 12569 12574
+ 10217 12003
+ 12571 12576
= 12577 1
+ 360 12574
+ 5 12579
+ 6687 12576
+ 17 12581
= 12582 25
= 12581 1
+ 1307 12435
+ 6687 12003
+ 10217 12586
= 12587 11596
refl 12585
law 12589
subst 12588 12435 12409 12439 12590
+ 6687 11596
+ 10217 11564
= 12592 12593
+ 1219 8
+ 1219 1
+ 5 12596
= 12595 12597
all 12598
spec 34 360 1781
spec 12599 1307 12600
spec 12594 11904 12601
subst 12584 12585 12410 12591 12602
refl 12580
law 12604
subst 12583 12579 12410 12603 12605
+ 12571 1
+ 17 11564
= 12607 12608
spec 9502 360 9503
spec 12609 12574 12610
subst 12578 12580 12411 12606 12611
* 51 12569
* 17 12569
+ 12613 12614
* 51 12571
* 112 12571
+ 12616 12617
= 12618 1
+ 12569 12614
+ 12571 12617
= 12621 12607
= 12617 1
+ 69 12039
* 112 6687
+ 934 12625
= 12626 1
+ 1307 12039
+ 10217 12625
= 12629 11596
= 12625 1
* 1307 112
spec 11670 112 11671
* 934 127
= 12634 4396
refl 12049
law 12636
subst 12635 69 1307 11805 12637
= 1 12634
spec 11947 112 11948
subst 12639 12049 12039 12640 12637
subst 12631 12049 12632 12638 12641
subst 12631 12632 11904 12633 12642
refl 12628
law 12644
subst 12630 12039 11904 12643 12645
+ 1 12625
= 12626 12647
refl 12624
law 12649
subst 12648 69 1307 11805 12650
subst 12627 12628 12574 12646 12651
* 112 25
+ 934 884
= 12653 12654
spec 10432 5 10433
spec 12655 360 12656
subst 12623 12624 12574 12652 12657
refl 12620
law 12659
subst 12622 12614 12574 12658 12660
+ 1 12617
= 12618 12662
= 12616 1
+ 232 11707
* 51 6687
+ 6861 12666
= 12667 1
+ 5 11707
+ 17 12666
= 12670 25
spec 56 360 1781
refl 12669
law 12673
subst 12671 11707 360 12672 12674
+ 1 12666
= 12667 12676
refl 12665
law 12678
subst 12677 232 5 11006 12679
subst 12668 12669 12569 12675 12680
spec 11013 360 11019
subst 12664 12665 12569 12681 12682
refl 12615
law 12684
subst 12663 12613 12569 12683 12685
subst 12619 12620 12575 12661 12686
spec 12551 12569 12552
subst 12573 12615 12575 12687 12688
subst 12573 12575 12411 12612 12689
* 4462 3757
* 4464 12246
= 12692 11092
= 12246 1
* 4464 5
* 4520 17
= 12696 1
+ 232 148
+ 6861 146
= 12699 1
+ 5 148
+ 17 146
= 12702 25
refl 12701
law 12704
subst 12703 148 360 10947 12705
+ 1 146
= 12699 12707
refl 12698
law 12709
subst 12708 232 5 11006 12710
subst 12700 12701 12569 12706 12711
spec 11112 5 11113
subst 12697 12698 12569 12712 12713
= 12246 5170
refl 3757
law 12716
subst 12715 334 4464 10593 12717
subst 12694 12695 12569 12714 12718
refl 12691
law 12720
subst 12693 3757 12569 12719 12721
* 1 12246
= 12398 12723
refl 12392
law 12725
subst 12724 168 4462 4510 12726
subst 12400 12691 12570 12722 12727
subst 12400 12570 12411 12690 12728
subst 12400 12411 12402 12568 12729
subst 12400 12402 6961 12408 12730
subst 12399 12392 6961 12731 12726
* 8523 1
= 12733 12272
= 1 12395
= 12395 1
* 400 334
* 12737 6961
* 314 425
* 12739 8523
* 1 8523
= 12740 12741
* 314 1
= 12743 4282
spec 66 400 1781
spec 12744 334 12745
refl 12738
law 12747
subst 12742 12737 6961 12746 12748
= 1 12740
* 12739 1
* 314 602
= 12751 12752
* 405 5
* 12754 1
* 405 59
= 12755 12756
all 12757
spec 86 400 1781
spec 12758 334 12759
spec 12753 6961 12760
subst 12750 12738 12393 12761 12748
subst 12736 12738 12213 12749 12762
refl 12393
law 12764
subst 12735 12393 12213 12763 12765
refl 12214
law 12767
subst 12734 12213 12393 12766 12768
subst 12397 6961 12392 12732 12769
* 12246 1
* 7529 12771
* 12398 12743
= 12772 12773
* 7575 59
* 405 1
* 426 12776
= 12775 12777
all 12778
* 533 17
* 12780 59
* 534 70
= 12781 12782
all 12783
all 12784
spec 940 168 1781
spec 12785 400 12786
spec 12779 3757 12787
spec 12774 12255 12788
subst 12391 12394 12214 12770 12789
refl 12276
law 12791
subst 12390 12276 12214 12790 12792
refl 12270
law 12794
subst 12389 12214 12276 12793 12795
subst 12275 12278 12261 12387 12796
+ 12267 1
= 12268 12798
refl 12266
law 12800
subst 12799 12212 12215 1781 12801
subst 12269 12270 12261 12797 12802
+ 12248 1
* 8524 12804
+ 12267 12365
= 12805 12806
* 12236 8
+ 12237 12371
= 12808 12809
all 12810
spec 74 6962 1781
spec 12811 12256 12812
spec 12807 1 12813
subst 12264 12266 12261 12803 12814
mp 12262 12263 12815
intro 12816
mp 12254 12258 12817
intro 12818
mp 12245 1781 12819
intro 12820
gen 12821
mp 12218 12234 12822
intro 12823
dne 12824
mp 12211 1781 12825
intro 12826
gen 12827
mp 12107 12202 12828
intro 12829
dne 12830
mp 12104 1781 12831
intro 12832
gen 12833
mp 218 1781 12834
intro 12835
dne 12836
intro 12837
intro 12838
intro 12839
intro 12840
gen 12841
gen 12842
gen 12843
gen 12844
mp 978 12094 12845
intro 12846
* 4080 69
= 12848 1
* 112 83
* 112 69
* 127 12851
= 12852 1
* 112 10531
* 146 148
= 1 12855
spec 12470 70 12471
refl 936
law 12858
subst 12856 936 12854 12857 12859
= 12852 3601
= 12851 1
* 17 148
= 1 12863
= 12863 1
= 12863 70
refl 10531
law 12867
subst 12866 70 5170 11656 12868
subst 12865 12037 11900 12058 12869
subst 12864 10531 11900 12870 12868
* 17 64
= 12440 1
* 1 69
= 12449 59
refl 12874
law 12876
subst 12875 69 1307 11805 12877
* 5170 5
spec 11648 5 11649
* 70 5
= 12461 5170
refl 12881
law 12883
subst 12882 70 5170 11656 12884
= 1 12461
spec 11631 5 11661
subst 12886 12881 12872 12887 12884
subst 12873 12881 12879 12885 12888
subst 12873 12879 12874 12880 12889
subst 12873 12874 11900 12878 12890
= 12851 884
refl 83
law 12893
subst 12892 59 64 11624 12894
subst 12862 12872 11900 12891 12895
subst 12862 11900 10531 12871 12896
refl 12850
law 12898
subst 12861 83 10531 12897 12899
subst 12853 12854 936 12860 12900
spec 10927 59 10928
subst 12849 12850 936 12901 12902
gen 12903
gen 12904
gen 12905
gen 12906
mp 941 12847 12907
intro 12908
mp 227 5344 1781
* 168 1
* 17 11530
s 12912
= 12911 12913
imp 12914 89
all 12915
imp 12916 89
s 59
* 6 12918
= 12919 927
spec 12915 12918 1781
s 64
* 193 12922
* 1 1
* 1 12924
s 12925
= 12923 12926
* 6 5
s 12928
* 5975 12929
= 12930 1
+ 12924 12925
+ 12924 12932
+ 12924 12933
+ 1 12934
+ 1 12935
+ 1 12936
+ 51 12937
+ 51 12938
* 193 193
* 193 12940
s 12941
* 6 6
* 6 12943
s 12944
= 1 12945
= 12945 1
+ 12938 51
+ 925 926
+ 925 12949
+ 925 12950
+ 5 12951
+ 5 12952
+ 5 12953
+ 51 12954
+ 12955 51
= 12956 1
+ 12937 51
+ 51 12958
+ 12954 51
+ 51 12960
= 12961 223
= 12960 1
+ 51 12936
+ 1 12964
spec 11049 12936 11051
+ 12936 51
+ 1 12967
+ 12953 51
+ 5 12969
= 12970 8
= 12969 1
+ 51 12935
+ 1 12973
spec 11049 12935 11051
+ 12935 51
+ 1 12976
+ 12952 51
+ 5 12978
= 12979 8
= 12978 1
+ 51 12934
+ 1 12982
spec 11049 12934 11051
+ 12934 51
+ 1 12985
+ 12951 51
+ 5 12987
= 12988 8
= 12987 1
+ 51 12933
+ 12924 12991
+ 925 223
+ 925 1
+ 51 12994
= 12993 12995
+ 11530 8
+ 11530 1
+ 5 12998
= 12997 12999
all 13000
spec 34 12924 1781
spec 13001 51 13002
spec 12996 12933 13003
+ 12933 51
+ 12924 13005
+ 12950 51
+ 925 13007
= 13008 12994
= 13007 1
+ 51 12932
+ 12924 13011
spec 12996 12932 13003
+ 12932 51
+ 12924 13014
+ 12949 51
+ 925 13016
= 13017 12994
= 13016 1
+ 51 12925
+ 12924 13020
spec 12996 12925 13003
+ 12925 51
+ 12924 13023
+ 926 51
+ 925 13025
= 13026 12994
+ 926 1
+ 1 926
= 13028 13029
spec 15 12925 1781
spec 13030 51 13031
refl 13024
law 13033
subst 13027 13023 13020 13032 13034
+ 12949 1
+ 925 13028
= 13036 13037
+ 11530 5
+ 13039 1
= 13040 12997
all 13041
spec 23 12924 1781
spec 13042 12925 13043
spec 13038 51 13044
subst 13019 13024 13021 13035 13045
subst 13019 13021 13011 13022 13046
refl 13015
law 13048
subst 13018 13014 13011 13047 13049
+ 12950 1
+ 925 13036
= 13051 13052
spec 13042 12932 13043
spec 13053 51 13054
subst 13010 13015 13012 13050 13055
subst 13010 13012 12991 13013 13056
refl 13006
law 13058
subst 13009 13005 12991 13057 13059
+ 12951 1
+ 925 13051
= 13061 13062
spec 13042 12933 13043
spec 13063 51 13064
subst 12990 13006 12992 13060 13065
subst 12990 12992 12982 13004 13066
refl 12986
law 13068
subst 12989 12985 12982 13067 13069
+ 12952 1
+ 5 13061
= 13071 13072
spec 22 12934 9545
spec 13073 51 13074
subst 12981 12986 12983 13070 13075
subst 12981 12983 12973 12984 13076
refl 12977
law 13078
subst 12980 12976 12973 13077 13079
+ 12953 1
+ 5 13071
= 13081 13082
spec 22 12935 9545
spec 13083 51 13084
subst 12972 12977 12974 13080 13085
subst 12972 12974 12964 12975 13086
refl 12968
law 13088
subst 12971 12967 12964 13087 13089
+ 12954 1
+ 5 13081
= 13091 13092
spec 22 12936 9545
spec 13093 51 13094
subst 12963 12968 12965 13090 13095
subst 12963 12965 12938 12966 13096
refl 12959
law 13098
subst 12962 12958 12938 13097 13099
+ 12955 1
+ 51 13091
= 13101 13102
spec 11579 12937 11580
spec 13103 51 13104
subst 12957 12959 12939 13100 13105
s 12938
= 1 12956
+ 12938 0
s 13109
+ 12955 0
s 13111
= 13112 193
add0 12938
law 13114
refl 13110
law 13116
subst 13113 13109 12938 13115 13117
addS 12938 0
law 13119
subst 12957 13110 13107 13118 13120
refl 12948
law 13122
subst 13108 12948 13107 13121 13123
= 12945 193
= 12944 1
+ 1 12924
+ 1 13127
+ 51 13128
* 223 13129
+ 5 925
+ 5 13131
+ 51 13132
* 9761 13133
= 13134 1
+ 1 12933
+ 13129 13136
+ 5 12950
+ 13133 13138
= 13139 1
+ 13128 13136
+ 51 13141
+ 13132 13138
+ 51 13143
= 13144 223
= 13143 1
+ 13127 13136
+ 1 13147
+ 13131 13138
+ 5 13149
= 13150 8
= 13149 1
+ 12924 13136
+ 1 13153
+ 925 13138
+ 5 13155
= 13156 8
+ 925 8
+ 5 12994
= 13158 13159
spec 13001 1 13002
spec 13160 12933 13161
refl 13154
law 13163
subst 13157 13153 12935 13162 13164
+ 13131 1
= 13166 13159
spec 22 12924 9545
spec 13167 13136 13168
subst 13152 13154 12936 13165 13169
refl 13148
law 13171
subst 13151 13147 12936 13170 13172
+ 13132 1
+ 5 13166
= 13174 13175
spec 22 13127 9545
spec 13176 13136 13177
subst 13146 13148 12937 13173 13178
refl 13142
law 13180
subst 13145 13141 12937 13179 13181
+ 13133 1
+ 51 13174
= 13183 13184
spec 11579 13128 11580
spec 13185 13136 13186
subst 13140 13142 12938 13182 13187
* 51 13129
* 1 13129
+ 13189 13190
* 51 13133
* 5 13133
+ 13192 13193
= 13194 1
+ 13129 13190
+ 13133 13193
= 13197 13183
= 13193 1
* 1 13128
+ 52 13200
* 5 13132
+ 9597 13202
= 13203 1
+ 1 13200
+ 5 13202
= 13206 8
= 13202 1
* 1 13127
+ 12924 13209
* 5 13131
+ 925 13211
= 13212 12994
* 5 8
+ 925 59
= 13214 13215
spec 73 1 9650
spec 13216 12924 13217
refl 13210
law 13219
subst 13213 13209 12932 13218 13220
spec 13216 13127 13217
subst 13208 13210 12933 13221 13222
refl 13205
law 13224
subst 13207 13200 12933 13223 13225
+ 1 13202
= 13203 13227
refl 13201
law 13229
subst 13228 52 1 9658 13230
subst 13204 13205 13136 13226 13231
spec 9665 13128 9666
subst 13199 13201 13136 13232 13233
refl 13196
law 13235
subst 13198 13190 13136 13234 13236
+ 1 13193
= 13194 13238
= 13192 1
* 51 13128
+ 11704 13241
* 51 13132
+ 11704 13243
= 13244 1
+ 51 13241
+ 51 13243
= 13247 223
= 13243 1
* 51 13127
+ 55 13250
* 51 13131
+ 232 13252
= 13253 1
+ 1 13250
+ 5 13252
= 13256 8
= 13252 1
* 51 12924
+ 55 13259
* 51 925
+ 232 13261
= 13262 1
+ 1 13259
+ 5 13261
= 13265 8
spec 56 12924 1781
refl 13264
law 13268
subst 13266 13259 12924 13267 13269
+ 1 13261
= 13262 13271
refl 13260
law 13273
subst 13272 55 1 10147 13274
subst 13263 13264 13127 13270 13275
spec 11017 1 11018
spec 11016 12924 13277
subst 13258 13260 13127 13276 13278
refl 13255
law 13280
subst 13257 13250 13127 13279 13281
+ 1 13252
= 13253 13283
refl 13251
law 13285
subst 13284 55 1 10147 13286
subst 13254 13255 13128 13282 13287
spec 11016 13127 13277
subst 13249 13251 13128 13288 13289
refl 13246
law 13291
subst 13248 13241 13128 13290 13292
+ 1 13243
= 13244 13294
refl 13242
law 13296
subst 13295 11704 51 11719 13297
subst 13245 13246 13129 13293 13298
spec 11726 13128 11727
subst 13240 13242 13129 13299 13300
refl 13191
law 13302
subst 13239 13189 13129 13301 13303
subst 13195 13196 13137 13237 13304
spec 9765 1 9766
spec 9764 13129 13306
subst 13135 13191 13137 13305 13307
subst 13135 13137 12938 13188 13308
* 223 12940
* 9761 12943
= 13311 9762
= 12943 1
* 223 223
* 9761 9761
= 13315 1
+ 223 13127
spec 11578 13127 12168
* 1 223
+ 11724 13319
* 51 9761
* 5 9761
+ 13321 13322
= 13323 1
+ 223 13319
+ 9761 13322
= 13326 11577
= 13322 1
+ 52 12924
+ 9597 925
+ 1 925
= 13330 13331
refl 13329
law 13333
subst 13332 52 1 9658 13334
spec 9665 1 9666
subst 13328 13329 13127 13335 13336
refl 13325
law 13338
subst 13327 13319 13127 13337 13339
+ 1 13322
= 13323 13341
= 13321 1
+ 11704 232
= 13344 1
+ 51 55
+ 51 232
= 13347 223
refl 13346
law 13349
subst 13348 55 1 10147 13350
+ 1 232
= 13344 13352
refl 11725
law 13354
subst 13353 11704 51 11719 13355
subst 13345 13346 223 13351 13356
spec 11726 1 11727
subst 13343 11725 223 13357 13358
refl 13320
law 13360
subst 13342 11724 223 13359 13361
subst 13324 13325 13317 13340 13362
spec 9764 223 13306
subst 13316 13320 13317 13363 13364
subst 13316 13317 13129 13318 13365
* 223 193
* 9761 6
= 13368 9762
refl 13367
law 13370
subst 13369 193 223 12191 13371
* 1 6
= 12943 13373
refl 12940
law 13375
subst 13374 193 223 12191 13376
subst 13313 13367 13314 13372 13377
subst 13313 13314 13129 13366 13378
refl 13310
law 13380
subst 13312 12940 13129 13379 13381
* 1 12943
= 12944 13383
refl 12941
law 13385
subst 13384 193 223 12191 13386
subst 13126 13310 13130 13382 13387
subst 13126 13130 12938 13309 13388
refl 12942
law 13390
subst 13125 12941 12938 13389 13391
subst 12947 13107 12948 13124 13392
subst 12947 12948 12939 13106 13393
subst 12946 12942 12939 13394 13391
+ 51 223
+ 51 13127
* 13396 13397
+ 51 9761
+ 51 13131
* 13399 13400
= 13401 1
+ 1 13136
+ 51 13403
+ 13397 13404
+ 5 13138
+ 51 13406
+ 13400 13407
= 13408 1
+ 13127 13404
+ 51 13410
+ 13131 13407
+ 51 13412
= 13413 223
= 13412 1
+ 12924 13404
+ 1 13416
+ 925 13407
+ 5 13418
= 13419 8
= 13418 1
+ 12924 13403
+ 51 13422
+ 925 13406
+ 51 13424
= 13425 223
= 13424 1
spec 13160 13136 13161
subst 13427 13154 12936 13165 13428
refl 13423
law 13430
subst 13426 13422 12936 13429 13431
spec 12996 13403 13003
subst 13421 13423 12964 13432 13433
refl 13417
law 13435
subst 13420 13416 12964 13434 13436
spec 13167 13404 13168
subst 13415 13417 12965 13437 13438
subst 13415 12965 12938 12966 13439
refl 13411
law 13441
subst 13414 13410 12938 13440 13442
+ 13400 1
+ 51 13166
= 13444 13445
spec 11579 13127 11580
spec 13446 13404 13447
subst 13409 13411 12939 13443 13448
* 51 13397
* 223 13397
+ 13450 13451
* 51 13400
* 9761 13400
+ 13453 13454
= 13455 1
+ 13397 13451
+ 13400 13454
= 13458 13444
= 13454 1
+ 1 12932
+ 13397 13461
+ 5 12949
+ 13400 13463
= 13464 1
+ 13127 13461
+ 51 13466
+ 13131 13463
+ 51 13468
= 13469 223
= 13468 1
+ 12924 13461
+ 1 13472
+ 925 13463
+ 5 13474
= 13475 8
spec 13160 12932 13161
refl 13473
law 13478
subst 13476 13472 13136 13477 13479
spec 13167 13461 13168
subst 13471 13473 13403 13480 13481
refl 13467
law 13483
subst 13470 13466 13403 13482 13484
spec 13446 13461 13447
subst 13465 13467 13404 13485 13486
* 1 13397
+ 13450 13488
* 5 13400
+ 13453 13490
= 13491 1
+ 13397 13488
+ 13400 13490
= 13494 13444
= 13490 1
+ 52 13209
+ 9597 13211
= 13498 1
+ 1 13209
+ 5 13211
= 13501 8
refl 13500
law 13503
subst 13502 13209 12932 13218 13504
+ 1 13211
= 13498 13506
refl 13497
law 13508
subst 13507 52 1 9658 13509
subst 13499 13500 13461 13505 13510
spec 9665 13127 9666
subst 13496 13497 13461 13511 13512
refl 13493
law 13514
subst 13495 13488 13461 13513 13515
+ 1 13490
= 13491 13517
= 13453 1
+ 11704 13250
+ 11704 13252
= 13521 1
+ 51 13250
+ 51 13252
= 13524 223
refl 13523
law 13526
subst 13525 13250 13127 13279 13527
= 13521 13283
refl 13520
law 13530
subst 13529 11704 51 11719 13531
subst 13522 13523 13397 13528 13532
spec 11726 13127 11727
subst 13519 13520 13397 13533 13534
refl 13489
law 13536
subst 13518 13450 13397 13535 13537
subst 13492 13493 13462 13516 13538
spec 9764 13397 13306
subst 13460 13489 13462 13539 13540
subst 13460 13462 13404 13487 13541
refl 13457
law 13543
subst 13459 13451 13404 13542 13544
+ 1 13454
= 13455 13546
refl 13452
law 13548
subst 13547 13450 13397 13535 13549
subst 13456 13457 13405 13545 13550
* 13399 1
+ 55 9762
= 13552 13553
spec 9765 223 9766
spec 13554 13397 13555
subst 13402 13452 13405 13551 13556
subst 13402 13405 12939 13449 13557
* 193 1
s 13559
* 13396 13560
* 13399 12929
= 13562 13552
= 12929 1
+ 13127 51
+ 13131 51
= 13566 1
+ 51 12924
+ 1 13568
spec 11049 12924 11051
+ 12924 51
+ 1 13571
+ 925 51
+ 5 13573
= 13574 8
= 12994 13331
spec 15 12924 1781
spec 13576 51 13577
refl 13572
law 13579
subst 13575 13571 13568 13578 13580
spec 13167 51 13168
subst 13567 13572 13569 13581 13582
subst 13567 13569 13397 13570 13583
s 13127
= 1 13566
+ 13127 0
s 13587
+ 13131 0
s 13589
= 13590 193
add0 13127
law 13592
refl 13588
law 13594
subst 13591 13587 13127 13593 13595
addS 13127 0
law 13597
subst 13567 13588 13585 13596 13598
refl 13565
law 13600
subst 13586 13565 13585 13599 13601
= 12929 193
= 12928 1
* 223 1
* 9761 5
= 13606 1
+ 55 12924
+ 232 925
= 13609 13331
refl 13608
law 13611
subst 13610 55 1 10147 13612
spec 9764 1 13306
subst 13607 13608 13127 13613 13614
= 12928 64
refl 13559
law 13617
subst 13616 193 223 12191 13618
subst 13604 13605 13127 13615 13619
refl 13560
law 13621
subst 13603 13559 13127 13620 13622
subst 13564 13585 13565 13602 13623
subst 13564 13565 13397 13584 13624
refl 13561
law 13626
subst 13563 13560 13397 13625 13627
* 1 12929
= 12930 13629
s 193
= 5975 1
+ 223 51
+ 9761 51
= 13634 1
+ 51 12172
+ 51 12143
= 13637 223
refl 13636
law 13639
subst 13638 12172 223 12174 13640
spec 11578 51 12168
subst 13635 13636 13396 13641 13642
s 223
= 1 13634
+ 223 0
s 13646
+ 9761 0
s 13648
= 13649 193
add0 223
law 13651
refl 13647
law 13653
subst 13650 13646 223 13652 13654
addS 223 0
law 13656
subst 13635 13647 13644 13655 13657
refl 13633
law 13659
subst 13645 13633 13644 13658 13660
= 5975 193
refl 13631
law 13663
subst 13662 193 223 12191 13664
subst 13632 13644 13633 13661 13665
subst 13632 13633 13396 13643 13666
* 13631 13560
refl 13668
law 13669
subst 13630 13631 13396 13667 13670
subst 12931 13561 13398 13628 13671
subst 12931 13398 12939 13558 13672
subst 12931 12939 12942 13395 13673
subst 12927 193 5 5860 13674
mp 12920 12921 13675
intro 13676
mp 12917 1781 13677
intro 13678
gen 13679
mp 196 12910 13680
intro 13681
dne 13682
intro 13683
gen 13684
mp 933 12909 13685
intro 13686
imp 1263 910
imp 227 13688
all 13689
imp 13690 914
imp 13691 89
imp 13692 89
imp 227 13693
imp 13694 89
imp 13695 89
all 13696
imp 13697 89
imp 922 13698
all 13699
imp 1306 910
imp 227 13701
all 13702
imp 13703 200
imp 13704 89
imp 13705 89
imp 227 13706
imp 13707 89
imp 13708 89
all 13709
imp 13710 89
ind 922
= 59 168
imp 13713 89
all 13714
imp 13715 89
imp 1306 13716
imp 227 13717
all 13718
imp 102 89
imp 13719 13720
imp 13721 89
imp 13722 89
imp 488 13723
imp 13724 89
spec 13709 193 1781
mp 488 1781 12109
spec 2898 1 2899
spec 2897 0 13728
mp 227 13729 1781
mp 1306 13730 1781
mp 1302 5951 13731
intro 13732
dne 13733
intro 13734
intro 13735
gen 13736
mp 13719 1781 13737
mp 102 13738 8899
intro 13739
mp 13722 13727 13740
intro 13741
mp 13725 13726 13742
intro 13743
mp 13711 13712 13744
imp 6118 910
imp 227 13746
all 13747
imp 13748 2341
imp 13749 89
imp 13750 89
imp 227 13751
imp 13752 89
imp 13753 89
all 13754
imp 13755 89
* 5 168
= 223 13757
imp 13758 89
all 13759
imp 13760 89
* 17 334
= 59 13762
imp 13763 89
all 13764
imp 13765 89
imp 1263 13766
imp 227 13767
all 13768
= 113 13757
imp 13770 89
all 13771
imp 13772 89
imp 13773 89
imp 13769 13774
imp 13775 89
imp 13776 89
imp 13761 13777
imp 13778 89
spec 13754 13373 1781
spec 818 1 1781
spec 817 6 13781
mp 227 13782 1781
mp 1259 13783 6152
mp 13761 1781 13784
imp 2910 89
= 70 112
imp 13787 89
all 13788
imp 13789 89
= 70 148
imp 13791 89
all 13792
imp 13793 89
imp 13790 13794
spec 895 1 1781
spec 894 5 13796
spec 13795 168 13797
imp 564 993
imp 227 13799
spec 13800 1 1781
mp 227 13801 1781
spec 897 17 11412
spec 209 168 11410
mp 1263 13804 1781
mp 13786 13805 1781
mp 630 13803 13806
mp 456 13802 13807
mp 910 13798 13808
mp 13766 1781 13809
intro 13810
= 64 13757
spec 13764 5 1781
= 5170 13762
subst 3576 1 168 1781 3578
* 1 334
= 618 13816
spec 66 168 1781
spec 13817 5 13818
subst 13814 168 1 13815 13819
mp 13812 13813 13820
intro 13821
mp 13766 1781 13822
intro 13823
mp 13786 13811 13824
intro 13825
dne 13826
intro 13827
intro 13828
gen 13829
mp 13769 1781 13830
= 8 13757
imp 13832 89
all 13833
imp 13834 89
spec 5268 1 5269
spec 9071 13373 13836
mp 121 13837 1781
spec 905 1 1781
spec 904 6 13839
mp 1259 13840 6152
mp 13835 13838 13841
mp 13773 13831 13842
intro 13843
mp 13776 13785 13844
intro 13845
mp 13779 13780 13846
intro 13847
intro 13848
mp 121 1781 1781
intro 13850
intro 13851
mp 915 1781 13852
intro 13853
dne 13854
mp 121 13849 13855
intro 13856
mp 913 1781 1781
intro 13858
intro 13859
mp 915 1781 13860
intro 13861
dne 13862
mp 913 13857 13863
intro 13864
mp 916 1781 1781
intro 13866
intro 13867
mp 918 1781 13868
intro 13869
dne 13870
mp 916 13865 13871
intro 13872
mp 918 1781 8211
intro 13874
dne 13875
mp 227 13873 13876
intro 13877
mp 919 13878 1781
mp 13756 1781 13879
intro 13880
gen 13881
mp 921 1781 13882
intro 13883
dne 13884
intro 13885
gen 13886
mp 13700 13745 13887
gen 13888
mp 924 13687 13889
intro 13890
+ 9600 1
= 13892 69
imp 13893 89
all 13894
imp 13895 89
= 25 9600
imp 13897 89
all 13898
imp 13899 89
= 113 10419
imp 13901 89
all 13902
imp 13903 89
+ 10419 1
= 13905 5
imp 13906 89
all 13907
imp 13908 89
imp 13909 121
imp 13904 13910
spec 9072 9597 9073
spec 13911 59 13912
= 5 9597
imp 4858 121
spec 110 5 1781
spec 13915 9597 13916
= 1 9600
refl 9597
law 13919
subst 13918 9597 5 4173 13920
mp 13914 13917 13921
mp 13900 13913 13922
= 13905 148
imp 13924 89
all 13925
imp 13926 89
imp 227 13927
imp 11228 13928
= 147 3690
imp 13930 89
all 13931
imp 13932 89
imp 108 13933
imp 9114 13934
all 13935
* 266 17
+ 13937 1
= 13938 148
imp 13939 89
all 13940
imp 13941 89
imp 108 13942
imp 3145 13943
all 13944
all 13945
spec 157 5 1781
spec 13946 5 13947
spec 13936 51 13948
spec 13929 1 13949
mp 8242 13950 8244
mp 227 13951 1781
mp 13896 13923 13952
intro 13953
gen 13954
gen 13955
mp 906 13891 13956
intro 13957
+ 4490 1
= 13959 12143
imp 13960 89
all 13961
imp 13962 89
= 4545 18
imp 13964 89
all 13965
imp 13966 89
imp 13967 3141
all 13968
spec 166 5 1781
spec 13969 1 13970
spec 164 51 13971
= 169 12143
imp 13973 89
all 13974
imp 13975 89
= 13959 168
imp 13977 89
all 13978
imp 13979 89
+ 4495 1
= 13981 334
imp 13982 89
all 13983
imp 13984 89
= 13981 5
imp 13986 89
all 13987
imp 13988 89
imp 1891 13989
imp 13985 13990
+ 4532 1
= 13992 17
imp 13993 89
all 13994
imp 13995 89
= 13992 5
imp 13997 89
all 13998
imp 13999 89
imp 108 14000
imp 13996 14001
all 14002
spec 125 12143 1781
spec 14003 6 14004
spec 13991 12172 14005
= 12143 6
imp 12146 13989
spec 110 12143 1781
spec 14008 6 14009
subst 2910 6 9761 12161 2912
subst 12146 9761 6 14011 12144
mp 14007 14010 14012
mp 13980 14006 14013
= 7 12143
imp 14015 89
all 14016
imp 14017 89
= 335 168
imp 14019 89
all 14020
imp 14021 89
imp 186 1891
imp 14022 14023
spec 3333 193 3334
spec 14024 12172 14025
mp 173 14026 1781
= 193 12172
imp 12171 186
spec 110 193 1781
spec 14029 12172 14030
subst 12175 12172 223 12174 12189
subst 12171 223 12172 14032 12191
mp 14028 14031 14033
mp 14018 14027 14034
mp 13976 14014 14035
mp 13963 13972 14036
intro 14037
gen 14038
gen 14039
mp 899 13958 14040
intro 14041
= 3601 934
imp 14043 89
all 14044
imp 14045 89
* 112 64
= 14047 69
spec 14044 64 1781
* 127 1307
= 14050 1
* 884 5
* 3690 17
= 14053 5170
refl 14052
law 14055
subst 14054 884 17 1781 14056
= 1 14053
spec 4406 5 4413
subst 14058 14052 14047 14059 14056
subst 14051 14052 69 14057 14060
mp 14048 14049 14061
intro 14062
mp 14046 1781 14063
intro 14064
gen 14065
mp 887 1781 14066
intro 14067
dne 14068
intro 14069
gen 14070
gen 14071
gen 14072
mp 896 14042 14073
intro 14074
= 7 360
imp 14076 89
all 14077
imp 14078 89
imp 398 507
imp 4882 5359
imp 14081 89
imp 14082 89
all 14083
imp 14084 89
imp 392 14085
imp 497 14086
imp 14087 89
imp 14080 14088
imp 14089 89
imp 14090 89
imp 1663 14091
imp 14092 89
imp 861 14093
imp 204 14094
imp 799 14095
imp 392 14096
imp 497 14097
imp 2389 5410
imp 14099 89
imp 14100 89
all 14101
imp 14102 89
imp 501 14103
imp 1667 14104
imp 14105 89
imp 508 14106
imp 14107 89
imp 14108 89
imp 1893 14109
imp 14110 89
imp 5355 14111
imp 456 14112
imp 1461 14113
imp 501 14114
imp 1667 14115
all 14116
= 565 315
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
imp 564 14122
imp 14123 89
imp 14124 89
imp 4960 14125
imp 14126 89
imp 14127 89
all 14128
imp 14129 89
imp 501 14130
imp 1809 14131
imp 14132 89
imp 508 14133
imp 14134 89
imp 14135 89
imp 1892 14136
imp 14137 89
imp 5378 14138
imp 456 14139
imp 1375 14140
imp 501 14141
imp 1809 14142
all 14143
all 14144
spec 594 17 1781
spec 14145 1 14146
spec 14117 5 14147
spec 14098 1 14148
mp 388 14149 1781
imp 799 227
imp 1461 227
all 14152
spec 837 17 1781
spec 2895 17 2900
mp 2893 14155 2902
mp 388 14156 1781
mp 501 14154 14157
spec 14153 5 14158
spec 14151 1 14159
mp 833 14160 1781
mp 227 14150 14161
mp 833 14162 1781
mp 92 14163 11150
+ 233 1
= 14165 360
imp 14166 89
all 14167
imp 14168 89
= 7 233
imp 14170 89
all 14171
imp 14172 89
= 169 6862
imp 14174 89
all 14175
imp 14176 89
+ 6862 1
= 14178 5
imp 14179 89
all 14180
imp 14181 89
imp 14182 186
imp 14177 14183
s 55
spec 2354 14185 2355
spec 14184 5170 14186
= 193 14185
spec 14029 14185 14030
= 1 233
= 233 1
= 233 193
refl 14185
law 14193
subst 14192 55 1 10147 14194
subst 14191 193 12172 12190 14195
subst 14191 12172 223 12174 14196
subst 14190 14185 223 14197 14194
subst 12171 223 14185 14198 12191
mp 14188 14189 14199
mp 14173 14187 14200
= 5247 360
imp 14202 89
all 14203
imp 14204 89
= 14165 148
imp 14206 89
all 14207
imp 14208 89
= 14178 146
imp 14210 89
all 14211
imp 14212 89
imp 5263 14182
imp 14213 14214
+ 6824 1
= 14216 17
imp 14217 89
all 14218
imp 14219 89
= 14216 5
imp 14221 89
all 14222
imp 14223 89
imp 108 14224
imp 14220 14225
all 14226
spec 125 14185 1781
spec 14227 70 14228
spec 14215 5170 14229
= 14178 3690
imp 14231 89
all 14232
imp 14233 89
imp 108 14234
imp 392 14235
imp 497 14236
= 14178 4407
imp 14238 89
all 14239
imp 14240 89
imp 108 14241
imp 392 14242
imp 1667 14243
all 14244
= 14178 148
imp 14246 89
all 14247
imp 14248 89
imp 108 14249
imp 392 14250
imp 388 14251
all 14252
all 14253
spec 854 51 1781
spec 14254 17 14255
spec 14245 1 14256
spec 14237 1 14257
mp 388 14258 1781
mp 227 14259 14161
mp 92 14260 11150
mp 14209 14230 14261
spec 5294 5170 5295
mp 11622 14263 11656
mp 14205 14262 14264
mp 14169 14201 14265
mp 14079 14164 14266
intro 14267
intro 14268
gen 14269
gen 14270
gen 14271
mp 883 14075 14272
intro 14273
+ 12246 1
= 14275 148
imp 14276 89
all 14277
imp 14278 89
= 844 12246
imp 14280 89
all 14281
imp 14282 89
= 1557 7906
imp 14284 89
all 14285
imp 14286 89
+ 7906 1
= 14288 5
imp 14289 89
all 14290
imp 14291 89
= 1557 5
imp 14293 89
all 14294
imp 14295 89
imp 14292 14296
imp 14287 14297
= 4306 17
imp 14299 89
all 14300
imp 14301 89
= 4306 5
imp 14303 89
all 14304
imp 14305 89
imp 108 14306
imp 14302 14307
all 14308
spec 125 11524 1781
spec 14309 3757 14310
spec 14298 70 14311
+ 146 51
+ 14313 1
= 14314 12246
imp 14315 89
all 14316
imp 14317 89
= 844 14313
imp 14319 89
all 14320
imp 14321 89
+ 1555 51
= 1557 14323
imp 14324 89
all 14325
imp 14326 89
+ 14323 1
= 14328 5
imp 14329 89
all 14330
imp 14331 89
imp 14332 14296
imp 14327 14333
+ 148 51
spec 14309 14335 14310
spec 14334 3757 14336
= 11524 14335
= 843 1
imp 14339 14296
spec 110 11524 1781
spec 14340 14335 14341
= 1 14313
= 14313 1
spec 12437 51 12438
= 14313 12172
refl 14335
law 14347
subst 14346 148 360 10947 14348
subst 14344 11751 11544 14345 14349
subst 14343 14335 11544 14350 14348
s 360
+ 6687 51
= 1 14353
= 14353 1
+ 6687 0
s 14356
= 14357 193
add0 360
law 14359
refl 11757
law 14361
subst 14358 11756 360 14360 14362
addS 360 0
law 14364
subst 14355 11757 14352 14363 14365
refl 11751
law 14367
subst 14354 11751 14352 14366 14368
= 843 193
refl 11524
law 14371
subst 14370 148 360 10947 14372
subst 14339 14352 11751 14369 14373
subst 14339 11751 11544 14345 14374
subst 14339 11544 14335 14351 14375
mp 14338 14342 14376
mp 14322 14337 14377
+ 146 17
+ 14379 1
= 14380 12246
imp 14381 89
all 14382
imp 14383 89
= 14314 14379
imp 14385 89
all 14386
imp 14387 89
+ 1555 112
= 14328 14389
imp 14390 89
all 14391
imp 14392 89
+ 14389 1
= 14394 5
imp 14395 89
all 14396
imp 14397 89
imp 14398 14332
imp 14393 14399
+ 4304 51
+ 14401 1
= 14402 17
imp 14403 89
all 14404
imp 14405 89
= 14402 5
imp 14407 89
all 14408
imp 14409 89
imp 108 14410
imp 14406 14411
all 14412
+ 148 5
spec 125 14335 1781
spec 14413 14414 14415
spec 14400 3757 14416
= 147 146
imp 14418 89
all 14419
imp 14420 89
+ 1555 1
= 14422 1555
imp 14423 89
all 14424
imp 14425 89
+ 1555 5
= 14328 14427
imp 14428 89
all 14429
imp 14430 89
imp 227 14431
imp 14426 14432
+ 4304 1
= 14434 4304
imp 14435 89
all 14436
imp 14437 89
+ 4304 17
+ 14439 1
+ 4304 5
= 14440 14441
imp 14442 89
all 14443
imp 14444 89
imp 108 14445
imp 14438 14446
all 14447
* 314 266
+ 14449 1
= 14450 112
imp 14451 89
all 14452
imp 14453 89
+ 14449 17
+ 14455 1
= 14456 135
imp 14457 89
all 14458
imp 14459 89
imp 108 14460
imp 14454 14461
all 14462
all 14463
spec 144 148 1781
spec 14464 148 14465
spec 14448 51 14466
spec 14433 5 14467
spec 92 148 1781
mp 14421 14468 14469
mp 392 14470 1781
mp 14388 14417 14471
= 14414 3757
= 14379 1
imp 14474 14398
spec 110 14414 1781
spec 14475 3757 14476
= 1 12246
subst 14478 3757 12569 12719 12717
+ 360 5
spec 12437 5 12438
= 14379 42
refl 14414
law 14483
subst 14482 148 360 10947 14484
subst 14474 14480 12569 14481 14485
subst 14474 12569 3757 14479 14486
mp 14473 14477 14487
mp 14384 14472 14488
mp 14318 14378 14489
mp 14283 14312 14490
= 2555 127
imp 14492 89
all 14493
imp 14494 89
= 14288 3690
imp 14496 89
all 14497
imp 14498 89
imp 121 14499
imp 14495 14500
= 3146 266
imp 14502 89
all 14503
imp 14504 89
* 750 17
+ 14506 1
= 14507 4407
imp 14508 89
all 14509
imp 14510 89
imp 108 14511
imp 14505 14512
all 14513
= 7251 112
imp 14515 89
all 14516
imp 14517 89
* 2622 17
+ 14519 1
= 14520 148
imp 14521 89
all 14522
imp 14523 89
imp 108 14524
imp 14518 14525
all 14526
all 14527
spec 157 334 1781
spec 14528 17 14529
spec 14514 5 14530
spec 14501 1 14531
mp 842 14532 1781
mp 108 14533 1781
mp 14279 14491 14534
intro 14535
intro 14536
intro 14537
gen 14538
gen 14539
gen 14540
gen 14541
mp 855 14274 14542
intro 14543
imp 785 227
all 14545
imp 835 14546
all 14547
imp 722 227
all 14549
ind 835
imp 359 723
spec 725 5 1781
spec 14552 1 14553
mp 722 14554 1781
subst 3576 1 51 14555 3578
spec 92 51 1781
subst 227 51 1 14556 14557
intro 14558
gen 14559
mp 14550 14551 14560
= 5 4396
imp 14562 89
imp 4882 14563
imp 14564 89
imp 14565 89
all 14566
imp 14567 89
imp 4822 14568
imp 4224 89
imp 4016 14570
all 14571
spec 810 17 1781
spec 14572 5 14573
spec 14569 1 14574
mp 785 14575 1781
mp 801 1781 1781
intro 14577
intro 14578
mp 803 1781 14579
intro 14580
dne 14581
subst 4378 5 800 14582 4380
spec 817 112 13781
imp 4882 227
spec 14585 1 1781
mp 799 1781 1781
intro 14587
intro 14588
mp 803 1781 14589
intro 14590
dne 14591
mp 799 14586 14592
mp 227 14584 14593
mp 945 14594 1781
subst 227 800 5 14583 14595
mp 392 1781 14596
intro 14597
gen 14598
mp 806 14576 14599
intro 14600
dne 14601
intro 14602
gen 14603
intro 14604
gen 14605
mp 14548 14561 14606
intro 14607
gen 14608
mp 838 14544 14609
intro 14610
+ 11704 1
= 14612 69
imp 14613 89
all 14614
imp 14615 89
= 223 11704
imp 14617 89
all 14618
imp 14619 89
= 14612 5
imp 14621 89
all 14622
imp 14623 89
imp 14624 227
imp 14620 14625
spec 2898 11704 2899
spec 14626 59 14627
= 51 11704
= 51 1
imp 14630 227
spec 110 51 1781
spec 14631 11704 14632
= 1 11704
refl 11704
law 14635
subst 14634 11704 51 11719 14636
mp 14629 14633 14637
mp 14620 14628 14638
= 14612 148
imp 14640 89
all 14641
imp 14642 89
imp 227 14643
imp 501 14644
= 9129 3690
imp 14646 89
all 14647
imp 14648 89
imp 108 14649
imp 945 14650
all 14651
spec 9144 5 9145
spec 14652 51 14653
spec 14645 1 14654
mp 392 14655 1781
mp 227 14656 1781
mp 14616 14639 14657
intro 14658
intro 14659
gen 14660
gen 14661
mp 819 14611 14662
intro 14663
imp 4888 89
= 112 4218
imp 14666 89
imp 4926 14667
imp 14668 89
imp 14669 89
all 14670
imp 14671 89
s 12780
= 7 14673
imp 14674 89
all 14675
imp 14676 89
* 1 14673
+ 14678 5
= 112 14679
imp 14680 89
all 14681
imp 14682 89
imp 14683 89
imp 14677 14684
imp 14685 89
imp 14686 89
all 14687
imp 6793 89
all 14689
imp 14690 89
all 14691
spec 748 5 1781
spec 14692 1 14693
spec 746 112 14694
= 127 2547
imp 14696 89
imp 5026 14697
imp 14698 89
imp 14699 89
all 14700
imp 14701 89
spec 14700 1 1781
= 127 239
imp 14704 89
all 14705
imp 14706 89
imp 14707 89
imp 237 14708
imp 14709 89
= 400 258
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
imp 256 14715
imp 14716 89
= 400 521
imp 14718 89
all 14719
imp 14720 89
imp 14721 89
imp 520 14722
imp 14723 89
imp 14717 14724
imp 1597 14725
all 14726
all 14727
= 169 1602
imp 14729 89
all 14730
imp 14731 89
+ 1607 17
= 127 14733
imp 14734 89
all 14735
imp 14736 89
imp 14737 89
imp 14732 14738
imp 14739 89
imp 14740 89
imp 14728 14741
imp 14742 89
imp 14743 89
imp 14710 14744
imp 14745 89
imp 14746 89
all 14747
imp 14748 89
spec 4924 17 1781
= 231 6862
imp 14751 89
all 14752
imp 14753 89
+ 6867 51
= 112 14755
imp 14756 89
all 14757
imp 14758 89
imp 14759 89
imp 14754 14760
imp 14761 89
* 270 127
s 14763
= 408 14764
imp 14765 89
all 14766
imp 14767 89
* 1 14764
+ 14769 406
= 266 14770
imp 14771 89
all 14772
imp 14773 89
imp 14774 89
imp 14768 14775
imp 14776 89
imp 1208 14777
imp 512 14778
all 14779
all 14780
imp 14781 14687
imp 14782 89
imp 14783 89
imp 14762 14784
imp 14785 89
spec 14747 5 1781
mp 14762 1781 1781
= 335 2707
imp 14789 89
all 14790
imp 14791 89
* 1264 266
s 14793
= 516 14794
imp 14795 89
all 14796
imp 14797 89
* 1 14794
+ 14799 514
= 400 14800
imp 14801 89
all 14802
imp 14803 89
imp 14804 89
imp 14798 14805
imp 14806 89
imp 7614 14807
imp 14792 14808
* 270 400
s 14810
= 1348 14811
imp 14812 89
all 14813
imp 14814 89
* 1 14811
+ 14816 1346
= 314 14817
imp 14818 89
all 14819
imp 14820 89
imp 14821 89
imp 14815 14822
imp 14823 89
imp 1084 14824
imp 2794 14825
all 14826
spec 14827 5 1781
spec 14809 1 14828
= 1899 2622
imp 14830 89
all 14831
imp 14832 89
imp 2543 1891
imp 8090 14834
spec 3333 400 3334
spec 14835 750 14836
mp 512 14837 1781
spec 102 400 1781
mp 14833 14838 14839
mp 2626 14829 14840
mp 1208 14841 1781
intro 14842
intro 14843
gen 14844
gen 14845
mp 14781 1781 14846
mp 14686 14847 1781
intro 14848
mp 14783 14788 14849
intro 14850
mp 14786 14787 14851
intro 14852
mp 14749 14750 14853
intro 14854
mp 4926 1781 14855
* 2633 17
s 14857
= 695 14858
imp 14859 89
all 14860
imp 14861 89
* 1 14858
+ 14863 693
= 112 14864
imp 14865 89
all 14866
imp 14867 89
imp 14868 89
imp 14862 14869
imp 14870 89
= 565 14858
imp 14872 89
all 14873
imp 14874 89
+ 14863 127
= 112 14876
imp 14877 89
all 14878
imp 14879 89
imp 14880 89
imp 14875 14881
imp 14882 89
* 2715 112
s 14884
= 2555 14885
imp 14886 89
all 14887
imp 14888 89
* 1 14885
+ 14890 266
= 127 14891
imp 14892 89
all 14893
imp 14894 89
imp 14895 89
imp 14889 14896
imp 14897 89
= 7 14885
imp 14899 89
all 14900
imp 14901 89
+ 14890 5
= 127 14903
imp 14904 89
all 14905
imp 14906 89
imp 14907 89
imp 14902 14908
imp 14909 89
imp 14910 5037
imp 14898 14911
* 2798 127
s 14913
= 169 14914
imp 14915 89
all 14916
imp 14917 89
* 1 14914
+ 14919 17
= 266 14920
imp 14921 89
all 14922
imp 14923 89
imp 14924 89
imp 14918 14925
imp 14926 89
= 7 14914
imp 14928 89
all 14929
imp 14930 89
+ 14919 5
= 266 14932
imp 14933 89
all 14934
imp 14935 89
imp 14936 89
imp 14931 14937
imp 14938 89
imp 14939 104
imp 14927 14940
all 14941
imp 7614 104
imp 7602 14943
all 14944
all 14945
= 314 666
imp 14947 89
all 14948
imp 14949 89
imp 14950 89
imp 664 14951
imp 14952 89
= 314 678
imp 14954 89
all 14955
imp 14956 89
imp 14957 89
imp 677 14958
imp 14959 89
imp 14960 104
imp 14953 14961
all 14962
all 14963
all 14964
spec 691 17 1781
spec 14965 5 14966
spec 14946 425 14967
spec 14942 112 14968
spec 14912 4218 14969
mp 14883 14970 1781
= 2555 533
imp 14972 89
all 14973
imp 14974 89
= 3146 750
imp 14976 89
all 14977
imp 14978 89
* 750 112
s 14980
= 7 14981
imp 14982 89
all 14983
imp 14984 89
* 1 14981
+ 14986 5
= 127 14987
imp 14988 89
all 14989
imp 14990 89
imp 14991 89
imp 14985 14992
imp 14993 89
= 317 14885
imp 14995 89
all 14996
imp 14997 89
+ 14890 315
= 127 14999
imp 15000 89
all 15001
imp 15002 89
imp 15003 89
imp 14998 15004
imp 15005 89
imp 14994 15006
imp 14979 15007
imp 2626 14778
all 15009
spec 15010 127 1781
spec 15008 1 15011
spec 92 425 1781
mp 14975 15012 15013
mp 14686 15014 1781
mp 14871 14971 15015
mp 14666 14856 15016
intro 15017
mp 14669 14703 15018
intro 15019
mp 14702 1781 15020
intro 15021
gen 15022
mp 14688 14695 15023
intro 15024
dne 15025
intro 15026
mp 773 1781 1781
intro 15028
intro 15029
mp 775 1781 15030
intro 15031
dne 15032
mp 773 15027 15033
intro 15034
mp 757 1781 1781
intro 15036
intro 15037
mp 775 1781 15038
intro 15039
dne 15040
mp 757 15035 15041
intro 15042
mp 776 1781 1781
intro 15044
intro 15045
mp 778 1781 15046
intro 15047
dne 15048
mp 776 15043 15049
intro 15050
mp 778 1781 7504
intro 15052
dne 15053
mp 246 15051 15054
intro 15055
mp 779 15056 1781
mp 14672 1781 15057
intro 15058
gen 15059
mp 781 1781 15060
intro 15061
dne 15062
mp 14665 1781 15063
intro 15064
gen 15065
mp 784 1781 15066
intro 15067
dne 15068
intro 15069
gen 15070
gen 15071
gen 15072
mp 811 14664 15073
intro 15074
imp 653 89
all 15076
+ 1032 5
= 15078 17
imp 15079 89
all 15080
imp 15081 89
imp 15082 89
imp 677 15083
imp 15084 89
imp 15085 89
all 15086
imp 15087 89
* 193 5
spec 737 15089 1781
spec 15088 17 15090
imp 685 89
all 15092
imp 15093 89
spec 15092 1 1781
= 15078 266
imp 15096 89
all 15097
imp 15098 89
imp 15099 89
imp 677 15100
imp 15101 89
imp 15102 685
* 958 1
+ 15104 5
= 15105 400
imp 15106 89
all 15107
imp 15108 89
imp 15109 89
imp 6652 15110
imp 15111 89
imp 15112 6661
all 15113
= 646 314
imp 15115 89
all 15116
imp 15117 89
imp 15118 89
imp 256 15119
imp 15120 89
= 314 258
imp 15122 89
all 15123
imp 15124 89
imp 15125 89
imp 256 15126
imp 15127 89
imp 15121 15128
all 15129
all 15130
spec 742 112 1781
spec 15131 17 15132
spec 15114 5 15133
spec 15103 1 15134
mp 653 15135 1781
mp 265 15095 15136
intro 15137
mp 15094 1781 15138
intro 15139
gen 15140
mp 15077 15091 15141
intro 15142
dne 15143
gen 15144
gen 15145
gen 15146
mp 749 15075 15147
intro 15148
mp 256 1781 1781
intro 15150
intro 15151
mp 652 1781 15152
intro 15153
dne 15154
mp 256 1781 15155
mp 650 1781 1781
intro 15157
intro 15158
mp 652 1781 15159
intro 15160
dne 15161
spec 668 1 1781
= 266 1
+ 9010 17
= 15165 42
= 1032 665
spec 66 252 1781
spec 15167 1 15168
refl 646
law 15170
subst 15166 645 257 15169 15171
= 1 15165
subst 15173 646 127 1781 15171
subst 15164 646 258 15172 15174
mp 259 15163 15175
intro 15176
mp 670 1781 15177
intro 15178
gen 15179
mp 649 15162 15180
intro 15181
dne 15182
mp 262 15156 15183
intro 15184
intro 15185
gen 15186
gen 15187
gen 15188
gen 15189
mp 743 15149 15190
intro 15191
= 631 168
imp 15193 89
all 15194
imp 15195 89
imp 15196 89
imp 630 15197
imp 15198 89
imp 15199 89
all 15200
imp 15201 89
imp 736 15202
all 15203
= 7 168
imp 15205 89
all 15206
imp 15207 89
+ 12911 5
= 15209 0
imp 15210 89
all 15211
imp 15212 89
imp 15213 89
imp 15208 15214
imp 15215 89
imp 15216 89
all 15217
imp 15218 89
ind 736
+ 58 0
= 15221 0
imp 15222 89
all 15223
imp 15224 89
imp 15225 89
imp 488 15226
imp 15227 89
spec 15217 0 1781
* 193 0
+ 15230 0
= 15231 0
spec 15223 0 1781
* 6 0
+ 15234 0
= 15235 1
mul0 193
law 15237
add0 15230
law 15239
subst 15236 15230 0 15238 15240
mp 15232 15233 15241
intro 15242
mp 15225 13727 15243
intro 15244
mp 15228 15229 15245
intro 15246
mp 15219 15220 15247
+ 602 5
= 15249 334
imp 15250 89
all 15251
imp 15252 89
imp 15253 89
imp 11206 15254
imp 15255 89
imp 15256 89
all 15257
imp 15258 89
mp 730 1781 1781
intro 15260
intro 15261
mp 732 1781 15262
intro 15263
dne 15264
+ 12319 5
= 15266 425
imp 15267 89
all 15268
imp 15269 89
imp 15270 89
imp 11293 15271
imp 15272 89
imp 15273 89
all 15274
imp 15275 89
imp 1344 89
= 6901 425
imp 15278 89
all 15279
imp 15280 89
+ 602 168
= 15282 334
imp 15283 89
all 15284
imp 15285 89
imp 15286 89
imp 15281 15287
imp 15288 89
spec 15274 6 1781
imp 12142 89
= 1265 5
imp 15292 89
all 15293
imp 15294 89
imp 15291 15295
imp 1891 15296
spec 210 6 1781
spec 15297 334 15298
mp 8250 15299 1781
mp 15277 15300 1781
mp 15281 1781 15301
+ 618 6
= 15303 168
spec 15284 1 1781
+ 426 168
= 15306 1
s 631
+ 426 17
s 15309
= 15310 193
refl 15308
law 15312
subst 15311 631 17 1781 15313
addS 618 5
law 15315
subst 15307 15308 168 15314 15316
mp 15304 15305 15317
intro 15318
mp 15286 15302 15319
intro 15320
mp 15289 15290 15321
intro 15322
mp 15276 1781 15323
intro 15324
+ 602 0
= 15326 334
imp 15327 89
all 15328
imp 15329 89
imp 15330 89
imp 9118 15331
imp 15332 89
spec 15274 0 1781
spec 488 112 1781
mp 9118 1781 15335
* 334 193
+ 15337 0
= 15338 168
spec 15328 193 1781
* 425 6
+ 15341 0
= 15342 1
+ 618 334
+ 426 425
= 15345 1
+ 64 1
+ 64 168
= 15347 15348
= 1 425
subst 2910 6 334 1781 2912
refl 334
law 15352
subst 15350 334 6 15351 15353
+ 58 6
refl 15355
law 15356
subst 15349 6 334 15354 15357
subst 15346 15303 168 15317 15358
mulS 334 1
law 15360
add0 15337
law 15362
subst 15343 15337 15344 15361 15363
subst 15343 15344 168 15359 15364
mp 15339 15340 15365
intro 15366
mp 15330 15336 15367
intro 15368
mp 15333 15334 15369
intro 15370
mp 15276 1781 15371
intro 15372
mp 15277 15325 15373
intro 15374
dne 15375
mp 15276 1781 15376
intro 15377
gen 15378
mp 729 15265 15379
intro 15380
dne 15381
intro 15382
mp 630 1781 1781
intro 15384
intro 15385
mp 732 1781 15386
intro 15387
dne 15388
mp 630 15383 15389
mp 15259 1781 15390
intro 15391
gen 15392
mp 735 1781 15393
intro 15394
dne 15395
intro 15396
gen 15397
mp 15204 15248 15398
gen 15399
mp 738 15192 15400
intro 15401
= 5 51
= 17 51
= 565 6862
imp 15405 89
all 15406
imp 15407 89
+ 6867 127
= 112 15409
imp 15410 89
all 15411
imp 15412 89
imp 15413 89
imp 15408 15414
imp 15415 89
= 112 1
imp 6875 15417
imp 15416 15418
= 169 6824
imp 15420 89
all 15421
imp 15422 89
+ 6829 17
= 127 15424
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
imp 15423 15429
imp 15430 89
= 7 6824
imp 15432 89
all 15433
imp 15434 89
+ 6829 5
= 127 15436
imp 15437 89
all 15438
imp 15439 89
imp 15440 89
imp 15435 15441
imp 15442 89
imp 15443 104
imp 15431 15444
all 15445
= 400 666
imp 15447 89
all 15448
imp 15449 89
imp 15450 89
imp 664 15451
imp 15452 89
= 400 678
imp 15454 89
all 15455
imp 15456 89
imp 15457 89
imp 677 15458
imp 15459 89
imp 15460 104
imp 15453 15461
all 15462
all 15463
all 15464
spec 691 5 1781
spec 15465 1 15466
spec 689 0 15467
spec 15446 17 15468
spec 15419 51 15469
mp 347 15470 1781
mp 246 15471 1781
intro 15472
mp 347 1781 1781
intro 15474
intro 15475
mp 712 1781 15476
intro 15477
dne 15478
mp 347 15473 15479
intro 15480
mp 711 1781 1781
intro 15482
intro 15483
mp 712 1781 15484
intro 15485
dne 15486
mp 711 15481 15487
intro 15488
mp 713 1781 1781
intro 15490
intro 15491
mp 715 1781 15492
intro 15493
dne 15494
mp 713 15489 15495
intro 15496
mp 715 1781 7504
intro 15498
dne 15499
mp 246 15497 15500
intro 15501
mp 716 15502 1781
mp 15404 1781 15503
intro 15504
gen 15505
mp 718 1781 15506
intro 15507
dne 15508
mp 15403 1781 15509
intro 15510
gen 15511
mp 721 1781 15512
intro 15513
dne 15514
intro 15515
gen 15516
gen 15517
mp 726 15402 15518
intro 15519
+ 1032 17
= 15521 266
imp 15522 89
all 15523
imp 15524 89
imp 15525 89
imp 664 15526
imp 15527 89
+ 9171 112
= 15529 400
imp 15530 89
all 15531
imp 15532 89
imp 15533 89
imp 8991 15534
imp 15535 89
= 7 8343
imp 15537 89
all 15538
imp 15539 89
+ 9171 5
= 15541 400
imp 15542 89
all 15543
imp 15544 89
imp 15545 89
imp 15540 15546
imp 15547 89
imp 15548 4858
imp 15536 15549
+ 9183 17
= 15551 314
imp 15552 89
all 15553
imp 15554 89
imp 15555 89
imp 8378 15556
imp 15557 89
= 7 8374
imp 15559 89
all 15560
imp 15561 89
+ 9183 5
= 15563 314
imp 15564 89
all 15565
imp 15566 89
imp 15567 89
imp 15562 15568
imp 15569 89
imp 15570 104
imp 15558 15571
all 15572
= 619 405
imp 15574 89
all 15575
imp 15576 89
imp 15577 89
imp 617 15578
imp 15579 89
= 631 405
imp 15581 89
all 15582
imp 15583 89
imp 15584 89
imp 630 15585
imp 15586 89
imp 15587 104
imp 15580 15588
all 15589
all 15590
spec 643 127 1781
spec 15591 251 15592
spec 15573 5 15593
spec 15550 1 15594
+ 8348 5
= 400 15596
imp 15597 89
all 15598
imp 15599 89
imp 15600 89
imp 15540 15601
imp 15602 89
imp 15603 15548
+ 9205 5
= 15605 314
imp 15606 89
all 15607
imp 15608 89
imp 15609 89
imp 1075 15610
imp 15611 89
imp 1084 15612
all 15613
= 405 258
imp 15615 89
all 15616
imp 15617 89
imp 15618 89
imp 256 15619
imp 15620 89
= 646 405
imp 15622 89
all 15623
imp 15624 89
imp 15625 89
imp 256 15626
imp 15627 89
imp 15621 15628
all 15629
all 15630
spec 657 127 1781
spec 15631 112 15632
spec 15614 17 15633
spec 15604 5 15634
mp 673 15635 1781
mp 15528 15595 15636
spec 15604 1 15634
mp 685 15638 1781
mp 15102 15637 15639
intro 15640
intro 15641
gen 15642
gen 15643
gen 15644
gen 15645
gen 15646
mp 692 15520 15647
intro 15648
mp 264 1781 15152
intro 15650
dne 15651
mp 256 1781 15652
spec 15523 1 1781
= 15165 1
subst 15655 258 127 8932 15172
mp 647 15654 15656
intro 15657
mp 15525 1781 15658
intro 15659
gen 15660
mp 261 8922 15661
intro 15662
dne 15663
mp 650 15653 15664
intro 15665
intro 15666
gen 15667
gen 15668
gen 15669
gen 15670
mp 658 15649 15671
intro 15672
imp 604 89
all 15674
= 600 15309
= 9549 4491
= 127 112
imp 15677 15678
= 4470 13
= 266 5
imp 15680 15681
all 15682
spec 46 112 1781
spec 15683 17 15684
spec 15679 426 15685
+ 12780 127
= 15687 1
= 400 1
+ 12319 112
+ 12780 112
= 15690 15691
imp 456 4858
imp 121 15693
spec 214 5 1781
spec 15694 1 15695
= 335 533
imp 15697 89
all 15698
imp 15699 89
= 565 750
imp 15701 89
all 15702
imp 15703 89
+ 534 112
= 15705 400
+ 12319 127
= 15707 400
imp 15708 204
imp 15706 15709
imp 15704 15710
= 2555 2622
imp 15712 89
all 15713
imp 15714 89
+ 1601 127
= 15716 314
* 750 1
+ 15718 266
= 15719 314
imp 15720 204
imp 15717 15721
imp 15715 15722
all 15723
= 3146 2707
imp 15725 89
all 15726
imp 15727 89
+ 2668 266
= 15729 405
* 2622 1
+ 15731 17
= 15732 405
imp 15733 204
imp 15730 15734
imp 15728 15735
all 15736
all 15737
= 565 2790
imp 15739 89
all 15740
imp 15741 89
+ 2750 112
= 15743 513
* 2707 1
+ 15745 17
= 15746 513
imp 15747 204
imp 15744 15748
imp 15742 15749
all 15750
all 15751
all 15752
= 600 1345
= 603 1345
imp 15755 204
imp 15754 15756
imp 599 15757
all 15758
all 15759
all 15760
all 15761
spec 612 266 1781
spec 15762 127 15763
spec 15753 17 15764
spec 15738 112 15765
spec 15724 1 15766
spec 15711 5 15767
mp 15700 15768 1781
mp 604 15769 1781
mp 601 15770 1781
mp 108 15696 15771
= 2555 750
imp 15773 89
all 15774
imp 15775 89
= 15687 400
= 15690 400
imp 15778 456
imp 15777 15779
imp 15776 15780
= 3146 2622
imp 15782 89
all 15783
imp 15784 89
+ 1601 266
= 15786 314
+ 15718 127
= 15788 314
imp 15789 204
imp 15787 15790
imp 15785 15791
all 15792
= 7251 2707
imp 15794 89
all 15795
imp 15796 89
+ 2668 400
= 15798 405
imp 15799 15734
imp 15797 15800
all 15801
all 15802
spec 15753 112 15764
spec 15803 17 15804
spec 15793 5 15805
spec 15781 1 15806
mp 599 15807 1781
mp 601 15808 1781
mp 604 15809 1781
mp 204 15772 15810
subst 4378 5 1 15811 4380
subst 3576 1 5 15812 3578
refl 15309
law 15814
subst 15692 5 1 15813 15815
= 1 15705
refl 603
law 15818
subst 15817 603 266 1781 15819
subst 15689 603 15309 15816 15820
subst 15688 266 15309 15821 1781
mp 15676 15686 15822
mp 5036 1781 15823
intro 15824
gen 15825
mp 15675 1781 15826
intro 15827
dne 15828
mp 37 1781 15829
intro 15830
gen 15831
mp 622 1781 15832
intro 15833
dne 15834
intro 15835
mp 635 1781 1781
intro 15837
intro 15838
mp 637 1781 15839
intro 15840
dne 15841
mp 635 15836 15842
intro 15843
mp 637 1781 15386
intro 15845
dne 15846
mp 630 15844 15847
intro 15848
mp 638 15849 1781
intro 15850
mp 623 1781 1781
intro 15852
intro 15853
mp 625 1781 15854
intro 15855
dne 15856
mp 623 15851 15857
intro 15858
mp 617 1781 1781
intro 15860
intro 15861
mp 625 1781 15862
intro 15863
dne 15864
mp 617 15859 15865
intro 15866
mp 626 15867 1781
intro 15868
intro 15869
gen 15870
gen 15871
gen 15872
gen 15873
mp 644 15673 15874
intro 15875
s 15687
+ 15877 1
= 15878 15687
imp 15879 89
all 15880
imp 15881 89
spec 181 600 1781
+ 15705 1
= 15884 15687
imp 15885 89
all 15886
imp 15887 89
= 15878 15705
imp 15889 89
all 15890
imp 15891 89
+ 14980 266
s 15893
+ 15894 1
+ 14506 127
= 15895 15896
imp 15897 89
all 15898
imp 15899 89
+ 15896 1
= 15901 5
imp 15902 89
all 15903
imp 15904 89
= 15895 5
imp 15906 89
all 15907
imp 15908 89
imp 15905 15909
imp 15900 15910
* 2622 127
+ 15912 400
s 15913
+ 15914 1
= 15915 17
imp 15916 89
all 15917
imp 15918 89
= 15915 5
imp 15920 89
all 15921
imp 15922 89
imp 108 15923
imp 15919 15924
all 15925
s 600
spec 125 15927 1781
spec 15926 603 15928
spec 15911 600 15929
+ 12780 533
+ 15931 1
= 15932 15705
imp 15933 89
all 15934
imp 15935 89
= 15878 15931
imp 15937 89
all 15938
imp 15939 89
+ 14980 750
= 15895 15941
imp 15942 89
all 15943
imp 15944 89
+ 15941 1
= 15946 5
imp 15947 89
all 15948
imp 15949 89
imp 15950 15909
imp 15945 15951
spec 15926 15345 15928
spec 15952 603 15953
+ 12780 425
+ 15955 1
= 15956 15931
imp 15957 89
all 15958
imp 15959 89
= 15878 15955
imp 15961 89
all 15962
imp 15963 89
+ 14980 533
= 15895 15965
imp 15966 89
all 15967
imp 15968 89
+ 15965 1
= 15970 5
imp 15971 89
all 15972
imp 15973 89
imp 15974 15909
imp 15969 15975
+ 426 334
spec 15926 15977 15928
spec 15976 15345 15978
= 15927 15977
= 15877 1
imp 15981 15909
spec 110 15927 1781
spec 15982 15977 15983
= 1 15955
addS 426 112
law 15986
refl 15977
law 15988
subst 15985 15977 15927 15987 15989
mp 15980 15984 15990
mp 15964 15979 15991
+ 12780 1
= 15993 12780
imp 15994 89
all 15995
imp 15996 89
+ 14980 1
= 15998 14980
imp 15999 89
all 16000
imp 16001 89
+ 14980 5
= 15970 16003
imp 16004 89
all 16005
imp 16006 89
imp 3124 16007
imp 16002 16008
+ 15912 1
= 16010 15912
imp 16011 89
all 16012
imp 16013 89
+ 15912 17
+ 16015 1
+ 15912 5
= 16016 16017
imp 16018 89
all 16019
imp 16020 89
imp 108 16021
imp 16014 16022
all 16023
+ 7365 1
= 16025 112
imp 16026 89
all 16027
imp 16028 89
+ 7365 17
+ 16030 1
= 16031 135
imp 16032 89
all 16033
imp 16034 89
imp 108 16035
imp 16029 16036
all 16037
all 16038
spec 144 426 1781
spec 16039 426 16040
spec 16024 334 16041
spec 16009 425 16042
spec 92 426 1781
mp 15997 16043 16044
mp 599 16045 1781
mp 15960 15992 16046
mp 15940 15954 16047
+ 534 1
= 16049 15705
imp 16050 89
all 16051
imp 16052 89
= 15932 534
imp 16054 89
all 16055
imp 16056 89
= 15946 14506
imp 16058 89
all 16059
imp 16060 89
= 14507 5
imp 16062 89
all 16063
imp 16064 89
imp 16065 15950
imp 16061 16066
+ 15912 2622
+ 16068 1
= 16069 17
imp 16070 89
all 16071
imp 16072 89
= 16069 5
imp 16074 89
all 16075
imp 16076 89
imp 108 16077
imp 16073 16078
all 16079
spec 125 15345 1781
spec 16080 602 16081
spec 16067 603 16082
* 533 168
+ 16084 1
= 16085 534
imp 16086 89
all 16087
imp 16088 89
= 15932 16084
imp 16090 89
all 16091
imp 16092 89
* 750 334
= 15946 16094
imp 16095 89
all 16096
imp 16097 89
+ 16094 1
= 16099 5
imp 16100 89
all 16101
imp 16102 89
imp 16103 15950
imp 16098 16104
spec 16080 15341 16081
spec 16105 602 16106
= 15345 15341
= 15931 1
imp 16109 15950
spec 110 15345 1781
spec 16110 15341 16111
= 1 16084
mulS 425 5
law 16114
refl 15341
law 16116
subst 16113 15341 15345 16115 16117
mp 16108 16112 16118
mp 16093 16107 16119
= 16099 1601
imp 16121 89
all 16122
imp 16123 89
imp 1891 16124
imp 14979 16125
= 7251 2622
imp 16127 89
all 16128
imp 16129 89
= 14520 2668
imp 16131 89
all 16132
imp 16133 89
imp 108 16134
imp 16130 16135
all 16136
= 7264 112
imp 16138 89
all 16139
imp 16140 89
* 2707 17
+ 16142 1
= 16143 148
imp 16144 89
all 16145
imp 16146 89
imp 108 16147
imp 16141 16148
all 16149
all 16150
spec 157 425 1781
spec 16151 425 16152
spec 16137 6 16153
spec 16126 1 16154
mp 14975 16155 15013
mp 186 16156 1781
mp 16089 16120 16157
mp 16057 16083 16158
= 603 603
spec 16051 17 1781
mp 16160 16161 15819
intro 16162
mp 16053 16159 16163
mp 15936 16048 16164
mp 15892 15930 16165
= 603 600
= 15705 1
imp 16168 15905
spec 110 603 1781
spec 16169 600 16170
= 1 15687
refl 600
law 16173
subst 16172 600 266 1781 16174
subst 16168 266 600 16175 1781
mp 16167 16171 16176
mp 15888 16166 16177
mp 15882 15883 16178
intro 16179
imp 204 89
spec 220 5 5657
mp 16181 16182 1781
mp 186 16180 16183
intro 16184
dne 16185
intro 16186
intro 16187
intro 16188
gen 16189
gen 16190
gen 16191
gen 16192
gen 16193
gen 16194
mp 613 15876 16195
intro 16196
mp 506 1781 5785
= 113 0
imp 16199 89
all 16200
imp 16201 89
imp 1117 227
imp 945 16203
spec 2898 17 2899
spec 16204 0 16205
mp 501 16206 1781
imp 15417 1117
spec 110 17 1781
spec 16208 0 16209
mp 507 16210 1781
mp 16202 16207 16211
mp 1302 5951 16212
intro 16213
dne 16214
intro 16215
mp 508 1781 16216
spec 576 1 1781
mp 461 5613 1781
intro 16219
mp 464 5813 16220
intro 16221
mp 467 16218 16222
intro 16223
intro 16224
intro 16225
mp 580 16217 16226
intro 16227
mp 583 16198 16228
intro 16229
intro 16230
intro 16231
intro 16232
intro 16233
intro 16234
gen 16235
gen 16236
gen 16237
gen 16238
mp 595 16197 16239
intro 16240
mp 186 1781 16183
intro 16242
dne 16243
intro 16244
gen 16245
gen 16246
mp 493 16241 16247
intro 16248
imp 97 488
spec 175 0 1781
spec 16250 1 16251
mp 97 16252 5283
gen 16253
mp 489 16249 16254
intro 16255
mp 475 1781 1781
intro 16257
intro 16258
mp 477 1781 16259
intro 16260
dne 16261
mp 472 1781 1781
intro 16263
intro 16264
mp 474 16262 16265
intro 16266
dne 16267
mp 388 16268 1781
mp 392 16269 1781
intro 16270
intro 16271
intro 16272
gen 16273
gen 16274
gen 16275
mp 484 16256 16276
intro 16277
imp 711 290
imp 16279 89
imp 16280 89
imp 246 16281
imp 16282 89
imp 16283 89
all 16284
imp 16285 89
imp 16286 89
all 16287
imp 16288 89
= 7 6861
imp 16290 89
all 16291
imp 16292 89
imp 16293 89
imp 227 16294
imp 16295 89
imp 16296 89
imp 16289 16297
imp 16298 89
spec 371 51 1781
spec 301 5 1781
mp 16289 1781 16301
= 1 6861
refl 232
law 16304
subst 16303 232 5 11006 16305
subst 186 5 232 16306 1781
mp 16293 8209 16307
intro 16308
mp 16296 16302 16309
intro 16310
mp 16299 16300 16311
intro 16312
intro 16313
intro 16314
mp 375 5940 16315
intro 16316
mp 378 5727 16317
intro 16318
intro 16319
gen 16320
gen 16321
mp 384 16278 16322
intro 16323
= 51 239
imp 16325 89
all 16326
imp 16327 89
imp 16328 89
imp 237 16329
imp 16330 89
= 51 258
imp 16332 89
all 16333
imp 16334 89
imp 16335 89
imp 256 16336
imp 16337 89
s 457
+ 16339 1
= 16340 272
imp 16341 89
all 16342
imp 16343 89
+ 277 457
= 51 16345
imp 16346 89
all 16347
imp 16348 89
imp 16349 89
imp 16344 16350
imp 16351 89
imp 16338 16352
imp 250 16353
all 16354
all 16355
imp 16331 89
imp 16356 16357
imp 16358 89
imp 16359 89
imp 16331 16360
imp 16361 89
imp 16362 89
all 16363
imp 16364 89
spec 299 51 1781
s 11704
= 231 16367
imp 16368 89
all 16369
imp 16370 89
* 1 16367
+ 16372 51
= 51 16373
imp 16374 89
all 16375
imp 16376 89
imp 16377 89
imp 16371 16378
imp 16379 89
* 168 51
s 16381
= 7 16382
imp 16383 89
all 16384
imp 16385 89
* 1 16382
+ 16387 5
= 51 16388
imp 16389 89
all 16390
imp 16391 89
imp 16392 89
imp 16386 16393
imp 16394 89
+ 14352 1
* 270 51
s 16397
= 16396 16398
imp 16399 89
all 16400
imp 16401 89
* 1 16398
+ 16403 360
= 51 16404
imp 16405 89
all 16406
imp 16407 89
imp 16408 89
imp 16402 16409
imp 16410 89
imp 16395 16411
imp 250 16412
all 16413
all 16414
imp 16380 89
imp 16415 16416
imp 16417 89
imp 16418 89
imp 16380 16419
imp 16420 89
spec 16363 51 1781
+ 230 0
= 16423 16367
spec 16369 0 1781
= 16423 1
+ 51 51
= 1 16367
= 16367 1
= 1 16427
= 16427 1
+ 51 0
s 16432
= 16433 193
add0 51
law 16435
refl 16433
law 16437
subst 16434 16432 51 16436 16438
addS 51 0
law 16440
subst 16431 16433 230 16439 16441
refl 16427
law 16443
subst 16430 16427 230 16442 16444
= 16367 193
refl 16367
law 16447
subst 16446 11704 51 11719 16448
subst 16429 230 16427 16445 16449
subst 16428 16367 16427 16450 16448
+ 16427 0
add0 16427
law 16453
= 16423 12177
refl 16423
law 16456
subst 16455 230 16427 16445 16457
subst 16426 16452 16427 16454 16458
subst 16426 16427 16367 16451 16459
mp 16424 16425 16460
intro 16461
mp 16371 1781 16462
* 0 16367
+ 16464 51
= 51 16465
spec 16375 0 1781
= 1 16465
= 16465 1
+ 0 51
spec 3 51 1781
= 16465 12172
= 16464 1
* 0 16427
spec 49 16427 1781
= 16464 48
refl 16464
law 16477
subst 16476 16367 16427 16450 16478
subst 16473 16474 0 16475 16479
refl 16465
law 16481
subst 16472 16464 0 16480 16482
subst 16469 16470 51 16471 16483
subst 16468 16465 51 16484 16482
mp 16466 16467 16485
intro 16486
mp 16377 16463 16487
intro 16488
mp 16380 1781 16489
mp 16415 1781 8300
mp 16380 16491 16489
intro 16492
mp 16418 16490 16493
intro 16494
mp 16421 16422 16495
intro 16496
mp 16365 16366 16497
intro 16498
gen 16499
mp 302 16324 16500
intro 16501
mp 227 3569 1781
mp 3565 16503 3579
intro 16504
mp 192 5842 16505
intro 16506
gen 16507
mp 229 16502 16508
intro 16509
imp 3576 89
spec 209 5 11410
imp 914 456
spec 206 5 1781
spec 16513 1 16514
mp 200 16515 1781
mp 204 16512 16516
spec 13915 1 13916
subst 3576 1 5 1781 3578
mp 104 16518 16519
mp 108 1781 16520
intro 16521
mp 16511 16517 16522
intro 16523
gen 16524
gen 16525
mp 222 16510 16526
intro 16527
spec 3333 1 3334
spec 2353 5 16529
spec 7189 1 7190
mp 108 16531 1781
mp 187 16532 1781
mp 186 16530 16533
mp 204 16534 1781
mp 3323 3324 16535
intro 16536
dne 16537
intro 16538
intro 16539
gen 16540
gen 16541
mp 215 16528 16542
intro 16543
spec 840 1 1781
+ 425 5
= 16546 1
= 1 133
refl 135
law 16549
subst 16548 135 17 1781 16550
subst 3338 17 135 16551 3350
= 16546 128
+ 51 4491
+ 112 193
+ 127 6
= 1 16556
= 16556 1
+ 127 9761
= 16559 1
+ 51 4544
= 16561 223
spec 9991 1 9992
refl 4523
law 16564
subst 16562 113 4491 16563 16565
+ 127 223
+ 51 128
= 16567 16568
spec 10003 51 10004
spec 16569 1 16570
subst 16560 4523 16554 16566 16571
= 16556 128
refl 16555
law 16574
subst 16573 193 223 12191 16575
subst 16558 4522 16554 16572 16576
subst 16557 16555 16554 16577 16575
+ 4464 1
+ 4520 5
= 16580 1
+ 4520 1
= 16582 16568
spec 11579 112 11580
spec 16583 1 16584
subst 16581 4523 16554 16566 16585
= 16546 13
refl 335
law 16588
subst 16587 334 4464 10593 16589
subst 16547 16579 16554 16586 16590
subst 16547 16554 16555 16578 16591
subst 16553 193 5 5860 16592
subst 16547 135 17 16552 16593
mp 2236 16545 16594
intro 16595
mp 842 1781 16596
intro 16597
gen 16598
mp 196 5843 16599
intro 16600
dne 16601
mp 2239 1781 16602
intro 16603
= 112 113
subst 16605 0 1 3579 4212
subst 15417 25 5 1781 16606
mp 37 1781 16607
intro 16608
dne 16609
mp 2239 1781 16610
intro 16611
mp 192 16604 16612
intro 16613
dne 16614
mp 2239 1781 16615
intro 16616
gen 16617
mp 107 1781 16618
intro 16619
dne 16620
intro 16621
intro 16622
gen 16623
gen 16624
mp 211 16544 16625
intro 16626
= 8 168
imp 16628 89
all 16629
imp 16630 89
imp 490 16631
all 16632
imp 206 16633
all 16634
imp 97 89
imp 16636 1306
all 16637
ind 206
mp 97 1781 5283
intro 16640
dne 16641
intro 16642
gen 16643
mp 16638 16639 16644
= 25 334
imp 16646 89
all 16647
imp 16648 89
imp 2341 564
spec 16650 1 1781
mp 121 3137 1781
subst 2213 193 5 5860 16652
mp 2239 1781 16653
intro 16654
mp 914 16651 16655
mp 456 5592 16656
subst 6118 193 5 5860 16657
mp 16649 1781 16658
intro 16659
gen 16660
mp 196 5843 16661
intro 16662
dne 16663
mp 16631 1781 16664
intro 16665
spec 97 6 1781
subst 1263 0 1 3579 16667
mp 16631 1781 16668
intro 16669
mp 192 16666 16670
intro 16671
dne 16672
intro 16673
gen 16674
intro 16675
gen 16676
mp 16635 16645 16677
mp 207 16627 16678
intro 16679
= 193 0
imp 16681 89
= 6 193
imp 16683 89
all 16684
imp 16685 89
imp 16682 16686
imp 198 16687
all 16688
imp 307 89
= 0 193
imp 16691 89
all 16692
imp 16693 89
imp 16690 16694
ind 198
mp 307 1781 5286
intro 16697
dne 16698
intro 16699
mp 16695 16696 16700
= 193 193
spec 16684 1 1781
refl 193
law 16704
mp 16702 16703 16705
intro 16706
intro 16707
intro 16708
gen 16709
mp 16689 16701 16710
mp 199 16680 16711
intro 16712
mp 186 16530 1781
spec 110 1 1781
spec 109 5 16715
subst 4378 5 1 1781 4380
mp 3576 16716 16717
mp 204 16714 16718
mp 3323 3324 16719
intro 16720
intro 16721
gen 16722
gen 16723
mp 190 16713 16724
intro 16725
nz 1
law 16727
+ 5 193
= 16729 12147
+ 1 6
= 16731 12177
imp 16732 1254
+ 1 168
= 16734 13
= 168 5
imp 16735 16736
all 16737
spec 46 193 1781
spec 16738 0 16739
spec 16733 5 16740
+ 17 6
= 16742 1
= 1 4205
refl 12147
law 16745
subst 16744 12147 5 12151 16746
subst 12127 5 12147 16747 1781
+ 17 9761
= 16749 1
+ 17 223
= 16751 12136
spec 9845 51 9846
spec 16752 1 16753
subst 16750 11048 12124 12134 16754
= 16742 25
refl 16729
law 16757
subst 16756 193 223 12191 16758
subst 16743 11047 12124 16755 16759
subst 16743 12124 7 12166 16760
subst 16743 7 12147 16748 16761
mp 16730 16741 16762
mp 16681 16728 16763
mp 89 1781 16764
intro 16765
gen 16766
mp 179 1781 16767
intro 16768
dne 16769
intro 16770
gen 16771
mp 182 16726 16772
intro 16773
spec 14020 1 1781
+ 334 5
= 16776 193
= 1 135
refl 25
law 16779
subst 16778 25 5 1781 16780
subst 4378 5 25 16781 4380
= 16776 1
+ 51 42
s 25
s 135
= 1 16786
= 16786 1
+ 42 51
+ 5 112
+ 16790 51
= 16791 1
+ 1 4462
spec 11049 17 11051
+ 1 4490
+ 5 4495
= 16796 8
refl 16795
law 16798
subst 16797 4490 4462 4494 16799
+ 16790 1
= 16801 9843
spec 22 17 9545
spec 16802 51 16803
subst 16792 16795 16793 16800 16804
subst 16792 16793 16784 16794 16805
s 42
= 1 16791
+ 42 0
s 16809
+ 16790 0
s 16811
= 16812 193
add0 42
law 16814
refl 16810
law 16816
subst 16813 16809 42 16815 16817
addS 42 0
law 16819
subst 16792 16810 16807 16818 16820
refl 16789
law 16822
subst 16808 16789 16807 16821 16823
= 16786 193
spec 4492 1 4493
refl 16785
law 16827
subst 16825 25 42 16826 16828
subst 16788 16807 16789 16824 16829
subst 16788 16789 16784 16806 16830
subst 16787 16785 16784 16831 16828
+ 4464 5
= 16833 1
+ 51 135
= 16835 223
refl 12136
law 16837
subst 16836 25 42 16826 16838
= 16579 4523
spec 11579 17 11580
spec 16840 1 16841
subst 16834 12136 16784 16839 16842
= 16776 13
refl 169
law 16845
subst 16844 168 4462 4510 16846
subst 16783 12135 16784 16843 16847
subst 16783 16784 16785 16832 16848
subst 16777 25 5 16782 16849
mp 170 16775 16850
intro 16851
mp 14022 1781 16852
intro 16853
gen 16854
mp 107 1781 16855
intro 16856
dne 16857
intro 16858
gen 16859
gen 16860
mp 176 16774 16861
intro 16862
spec 130 1 1781
+ 113 5
= 16865 18
= 4545 113
= 4544 112
imp 16867 16868
= 7766 8
= 7765 5
imp 16870 16871
all 16872
spec 40 113 1781
spec 16873 17 16874
spec 16869 5 16875
+ 4544 17
= 16877 1
+ 1 16790
+ 133 5
= 1 16880
= 16880 1
+ 4457 5
= 16883 1
+ 5 4491
spec 32 112 9861
+ 17 4544
= 16887 25
refl 9843
law 16889
subst 16888 113 4491 16563 16890
+ 4457 1
+ 17 128
= 16892 16893
spec 9502 112 9503
spec 16894 1 16895
subst 16884 9843 16885 16891 16896
subst 16884 16885 16879 16886 16897
= 16880 13
spec 9991 5 9992
refl 159
law 16901
subst 16899 135 16790 16900 16902
subst 16882 16801 16879 16898 16903
subst 16881 159 16879 16904 16902
+ 4491 5
+ 5 127
+ 16907 17
= 16908 1
+ 1 135
+ 5 133
= 16911 8
refl 16910
law 16913
subst 16912 135 16790 16900 16914
+ 16907 1
= 16916 4526
spec 22 112 9545
spec 16917 5 16918
subst 16909 16910 16879 16915 16919
= 16877 42
refl 16865
law 16922
subst 16921 113 4491 16563 16923
subst 16878 16906 16879 16920 16924
subst 16878 16879 159 16905 16925
subst 16878 159 18 1781 16926
mp 16866 16876 16927
mp 114 16864 16928
intro 16929
mp 132 1781 16930
intro 16931
gen 16932
mp 162 1781 16933
intro 16934
dne 16935
intro 16936
gen 16937
gen 16938
gen 16939
mp 167 16863 16940
intro 16941
= 14422 146
imp 16943 89
all 16944
imp 16945 89
= 14434 1555
imp 16947 89
all 16948
imp 16949 89
+ 360 3601
+ 1555 16951
= 16952 146
spec 16948 16951 1781
+ 6687 64
+ 4304 16955
= 16956 800
= 1 9389
refl 1037
law 16959
subst 16958 1037 127 1781 16960
subst 8929 127 1037 16961 8931
* 9389 5
+ 6687 16963
+ 4304 16964
* 9389 1
= 16965 16966
= 1 4544
refl 113
law 16969
subst 16968 113 17 1781 16970
subst 3338 17 113 16971 3350
= 16965 1
+ 360 1219
+ 4218 16974
+ 64 16975
* 1037 113
* 9389 4544
= 1 16978
= 16978 1
+ 5 266
* 16981 4491
+ 17 400
* 16983 16907
= 16984 1
+ 64 360
+ 4218 1219
+ 16986 16987
+ 1307 6687
+ 693 6595
+ 16989 16990
= 16991 1
+ 360 16987
+ 64 16993
+ 6687 16990
+ 1307 16995
= 16996 10256
+ 6687 9472
+ 693 11564
= 16998 16999
spec 12599 4218 12600
spec 17000 1219 17001
refl 16994
law 17003
subst 16997 16993 16975 17002 17004
+ 16989 1
+ 1307 11564
= 17006 17007
spec 10366 360 10367
spec 17008 16987 17009
subst 16992 16994 16976 17005 17010
* 5 4491
* 266 4491
+ 17012 17013
* 17 16907
* 400 16907
+ 17015 17016
= 17017 1
+ 16986 17013
+ 16989 17016
= 17020 17006
= 17016 1
+ 3606 1555
+ 10068 4304
= 17024 1
+ 4218 1555
+ 693 4304
= 17027 9472
spec 10075 112 10076
refl 17026
law 17030
subst 17028 1555 1219 17029 17031
+ 1 4304
= 17024 17033
refl 17023
law 17035
subst 17034 3606 4218 10077 17036
subst 17025 17026 16987 17032 17037
* 400 8
+ 10068 10074
= 17039 17040
* 314 8
* 314 5
+ 17043 12743
= 17042 17044
all 17045
spec 74 266 1781
spec 17046 1 17047
spec 17041 112 17048
subst 17022 17023 16987 17038 17049
refl 17019
law 17051
subst 17021 17013 16987 17050 17052
+ 1 17016
= 17017 17054
= 17015 1
+ 59 360
+ 69 6687
= 17058 12436
refl 17057
law 17060
subst 17059 59 64 11624 17061
spec 9614 1 9615
spec 72 112 17063
subst 17056 17057 16986 17062 17064
refl 17014
law 17066
subst 17055 17012 16986 17065 17067
subst 17018 17019 16988 17053 17068
* 16983 1
+ 70 10074
= 17070 17071
* 135 1
+ 884 59
= 17073 17074
all 17075
spec 80 5 1781
spec 17076 266 17077
spec 17072 4491 17078
subst 16985 17014 16988 17069 17079
subst 16985 16988 16976 17011 17080
* 16981 113
* 16983 4544
= 17083 17070
refl 17082
law 17085
subst 17084 113 4491 16563 17086
* 1 4544
= 16978 17088
spec 9706 5 9707
refl 16977
law 17091
subst 17089 1037 16981 17090 17092
subst 16980 17082 16982 17087 17093
subst 16980 16982 16976 17081 17094
subst 16979 16977 16976 17095 17092
+ 4218 360
+ 64 17097
+ 1219 17098
+ 693 6687
+ 1307 17100
+ 6595 17101
= 17102 1
+ 1219 17097
+ 64 17104
+ 6595 17100
+ 1307 17106
= 17107 10256
= 17106 1
+ 1219 360
+ 4218 17110
+ 6595 6687
+ 693 17112
= 17113 9472
+ 6595 1
+ 1 6595
= 17115 17116
spec 15 1219 1781
spec 17117 360 17118
refl 17111
law 17120
subst 17114 17110 16974 17119 17121
+ 6595 9472
+ 693 17115
= 17123 17124
+ 6622 8
+ 6622 1
+ 5 17127
= 17126 17128
all 17129
spec 34 1219 1781
spec 17130 4218 17131
spec 17125 360 17132
subst 17109 17111 16975 17122 17133
refl 17105
law 17135
subst 17108 17104 16975 17134 17136
+ 6595 10256
+ 1307 17115
= 17138 17139
spec 17130 64 17131
spec 17140 17097 17141
subst 17103 17105 16976 17137 17142
* 1037 1
+ 360 17144
+ 1219 17145
+ 6595 16964
= 17147 17115
= 16964 1
+ 64 4218
+ 360 17150
+ 1307 693
+ 6687 17152
= 17153 1
+ 360 4218
+ 64 17155
+ 6687 693
+ 1307 17157
= 17158 10256
spec 12437 4218 12438
refl 17156
law 17161
subst 17159 17155 17097 17160 17162
+ 6687 10256
= 17164 17007
spec 12599 64 12600
spec 17165 4218 17166
subst 17154 17156 17098 17163 17167
= 16964 11564
= 16963 1
* 16981 1
* 16983 5
= 17172 1
+ 59 3606
+ 69 10068
= 17175 1
+ 64 3606
+ 1307 10068
= 17178 10256
refl 17177
law 17180
subst 17179 3606 4218 10077 17181
= 17175 10081
refl 17174
law 17184
subst 17183 59 64 11624 17185
subst 17176 17177 17150 17182 17186
spec 17072 1 17078
subst 17173 17174 17150 17187 17188
= 16963 64
refl 17144
law 17191
subst 17190 1037 16981 17090 17192
subst 17170 17171 17150 17189 17193
refl 17145
law 17195
subst 17169 17144 17150 17194 17196
subst 17149 17151 17098 17168 17197
refl 17146
law 17199
subst 17148 17145 17098 17198 17200
+ 1 16964
= 16965 17202
+ 1555 17145
refl 17204
law 17205
subst 17203 1555 1219 17029 17206
subst 16973 17146 17099 17201 17207
subst 16973 17099 16976 17143 17208
subst 16973 16976 16977 17096 17209
subst 16967 113 17 16972 17210
subst 16957 1037 127 16962 17211
mp 16953 16954 17212
intro 17213
mp 16950 1781 17214
intro 17215
gen 17216
mp 116 1781 17217
intro 17218
dne 17219
mp 16946 1781 17220
intro 17221
gen 17222
mp 131 1781 17223
intro 17224
dne 17225
intro 17226
intro 17227
gen 17228
gen 17229
gen 17230
gen 17231
mp 158 16942 17232
intro 17233
+ 4454 1
= 17235 133
imp 17236 89
all 17237
imp 17238 89
+ 1558 1
= 17240 4454
imp 17241 89
all 17242
imp 17243 89
+ 4454 8
= 17245 133
spec 17242 8 1781
+ 1558 18
= 17248 4491
+ 9389 1
= 17248 17250
= 17248 1
+ 5 4517
+ 1 17253
+ 1037 113
+ 9389 4544
= 1 17256
= 17256 1
+ 16981 4491
+ 16983 16907
= 17260 1
+ 1 4517
+ 5 17262
spec 32 4517 9861
+ 266 4491
+ 5 17265
+ 400 16907
+ 17 17267
= 17268 25
= 17267 1
+ 1 4454
+ 5 1558
= 17272 8
spec 9706 112 9707
refl 17271
law 17275
subst 17273 4454 4517 17274 17276
+ 314 8
+ 5 1899
= 17278 17279
all 17280
spec 34 266 1781
spec 17281 1 17282
spec 4482 112 17283
subst 17270 17271 17262 17277 17284
refl 17266
law 17286
subst 17269 17265 17262 17285 17287
+ 16983 1
+ 17 1704
= 17289 17290
spec 9502 266 9503
spec 17291 4491 17292
subst 17261 17266 17263 17288 17293
subst 17261 17263 17254 17264 17294
+ 16981 113
+ 16983 4544
= 17297 17289
refl 17296
law 17299
subst 17298 113 4491 16563 17300
+ 1 4544
= 17256 17302
refl 17255
law 17304
subst 17303 1037 16981 17090 17305
subst 17258 17296 17259 17301 17306
subst 17258 17259 17254 17295 17307
subst 17257 17255 17254 17308 17305
+ 4517 13
+ 127 400
+ 17311 9555
= 17312 1
+ 1 16981
+ 112 17314
+ 5 16983
+ 127 17316
= 17317 1
+ 112 16981
+ 1 17319
+ 127 16983
+ 5 17321
= 17322 8
+ 127 25
= 17324 16893
spec 10003 5 10004
spec 17325 266 17326
refl 17320
law 17328
subst 17323 17319 17253 17327 17329
spec 4527 16981 10011
subst 17318 17320 17254 17330 17331
+ 266 13
+ 112 17333
+ 400 9555
+ 127 17335
= 17336 128
= 17335 1
+ 1 1037
+ 5 9389
= 17340 8
refl 17339
law 17342
subst 17341 1037 16981 17090 17343
spec 4482 5 17283
subst 17338 17339 17314 17344 17345
refl 17334
law 17347
subst 17337 17333 17314 17346 17348
+ 17311 1
+ 127 1704
= 17350 17351
+ 1037 1
= 17353 10000
all 17354
spec 23 112 1781
spec 17355 266 17356
spec 17352 13 17357
subst 17313 17334 17315 17349 17358
subst 17313 17315 17254 17332 17359
+ 4517 8
+ 17311 18
= 17362 17350
refl 17361
law 17364
subst 17363 8 13 9803 17365
+ 1 18
= 17248 17367
refl 17245
law 17369
subst 17368 4454 4517 17274 17370
subst 17252 17361 17310 17366 17371
subst 17252 17310 17254 17360 17372
subst 17252 17254 17255 17309 17373
subst 17251 113 17 16972 17374
subst 17249 1037 127 16962 17375
mp 17246 17247 17376
intro 17377
mp 17244 1781 17378
intro 17379
gen 17380
mp 116 1781 17381
intro 17382
dne 17383
mp 17239 1781 17384
intro 17385
gen 17386
mp 131 1781 17387
intro 17388
dne 17389
intro 17390
intro 17391
gen 17392
gen 17393
gen 17394
gen 17395
mp 145 17234 17396
intro 17397
= 4525 17
spec 3143 8 1781
+ 266 18
= 17401 1
= 17401 13
= 1 7765
subst 17404 4544 112 1781 7887
subst 5587 112 4544 17405 5589
+ 1 16907
+ 7765 5
= 1 17408
= 17408 1
+ 8055 5
= 17411 1
+ 5 9549
spec 32 127 9861
+ 17 1037
= 17415 25
spec 4471 1 4472
refl 4526
law 17418
subst 17416 128 9549 17417 17419
+ 8055 1
+ 17 1380
= 17421 17422
spec 9502 127 9503
spec 17423 1 17424
subst 17412 4526 17413 17420 17425
subst 17412 17413 17407 17414 17426
= 17408 13
spec 4471 5 4472
refl 4545
law 17430
subst 17428 4544 16907 17429 17431
subst 17410 16916 17407 17427 17432
subst 17409 4545 17407 17433 17431
+ 127 13
+ 266 9555
= 17436 1
+ 5 7765
= 17438 8
refl 17302
law 17440
subst 17439 4544 16907 17429 17441
spec 4483 1 4484
spec 10002 5 17443
subst 17437 17302 17407 17442 17444
= 17401 1380
refl 4525
law 17447
subst 17446 8 13 9803 17448
subst 17402 17435 17407 17445 17449
subst 17402 17407 4545 17434 17450
subst 17403 4544 112 17406 17451
subst 17402 113 17 16972 17452
mp 17399 17400 17453
intro 17454
mp 3145 1781 17455
intro 17456
gen 17457
mp 116 1781 17458
intro 17459
dne 17460
mp 3141 1781 17461
intro 17462
gen 17463
mp 116 1781 17464
intro 17465
dne 17466
intro 17467
intro 17468
gen 17469
gen 17470
gen 17471
mp 126 17398 17472
intro 17473
= 12147 1
spec 106 0 1781
= 4205 1
subst 17477 5 1 1781 12151
mp 17475 17476 17478
intro 17479
intro 17480
gen 17481
gen 17482
mp 111 17474 17483
intro 17484
= 12172 193
spec 100 51 1781
= 1 6
subst 17488 193 223 12191 16705
subst 12176 223 193 17489 12174
mp 17486 17487 17490
intro 17491
gen 17492
mp 103 17485 17493
intro 17494
spec 95 1 1781
spec 3 1 1781
mp 3 17496 17497
intro 17498
gen 17499
mp 98 17495 17500
intro 17501
= 12177 1
spec 90 0 1781
mp 17503 17504 12181
intro 17505
gen 17506
mp 93 17502 17507
intro 17508
* 69 193
* 5 193
* 17 17511
= 17510 17512
imp 84 17513
all 17514
* 59 0
* 1 0
* 5 17517
= 17516 17518
ind 84
* 69 0
= 17521 1
* 5 0
= 5300 70
= 1 17523
mul0 1
law 17526
refl 17517
law 17528
subst 17525 17517 0 17527 17529
refl 17523
law 17531
subst 17524 0 17517 17530 17532
= 1 5300
mul0 5
law 17535
subst 17534 17523 0 17536 17532
subst 3565 17523 17518 17533 17537
mul0 59
law 17539
subst 17522 0 17518 17538 17540
mp 17519 17520 17541
* 934 6
= 17543 1
+ 82 69
* 934 5
+ 17546 934
= 17547 1
+ 83 69
+ 12851 934
= 17550 1
+ 59 5
* 17 17552
+ 69 17
* 112 17554
= 17555 884
* 17 6
= 1 17557
mulS 5 1
law 17559
refl 17511
law 17561
subst 17558 17511 17552 17560 17562
refl 17553
law 17564
subst 17556 17552 17511 17563 17565
= 1 17555
+ 69 1
* 112 17568
+ 12851 884
= 17569 17570
spec 10432 59 10433
spec 17571 5 17572
subst 17567 17553 17549 17573 17565
subst 17551 17553 17512 17566 17574
= 17547 11929
refl 17545
law 17577
subst 17576 82 83 1781 17578
subst 17548 17549 17512 17575 17579
mulS 69 1
law 17581
subst 17544 17545 17512 17580 17582
intro 17583
gen 17584
mp 17515 17542 17585
gen 17586
gen 17587
mp 87 17509 17588
intro 17589
+ 112 17
* 17591 5
= 17592 1
* 1 18
* 5 17591
= 17595 1
+ 5170 64
+ 360 1307
= 17598 1
+ 70 64
+ 148 1307
= 17601 5247
spec 66 1 1781
spec 65 5 17603
refl 17600
law 17605
subst 17602 64 59 17604 17606
+ 1 1307
= 17598 17608
spec 65 17 17603
refl 17597
law 17611
subst 17609 5170 70 17610 17612
subst 17599 17600 77 17607 17613
* 5 113
+ 360 59
= 17615 17616
spec 73 17 9650
spec 17617 5 17618
subst 17596 17597 77 17614 17619
* 17591 1
* 1 17591
= 17621 17622
spec 66 18 1781
spec 17623 1 17624
subst 17593 17594 77 17620 17625
gen 17626
gen 17627
gen 17628
mp 81 17590 17629
intro 17630
* 17 16729
* 17 193
+ 69 17633
= 17632 17634
imp 72 17635
all 17636
* 5 12177
+ 59 17523
= 17638 17639
ind 72
* 17 12147
= 17642 1
= 69 1
+ 59 0
+ 69 0
= 17646 17568
refl 17645
law 17648
subst 17647 0 17523 17537 17649
= 1 17646
add0 59
law 17652
subst 17651 17645 59 17653 17649
subst 17644 17645 17639 17650 17654
= 17642 70
refl 17638
law 17657
subst 17656 12177 1 12181 17658
subst 17643 59 17639 17655 17659
mp 17640 17641 17660
* 112 16742
= 17662 1
* 17 9
s 18
* 112 17665
= 17666 1
+ 68 17
* 112 18
+ 17669 112
= 17670 1
+ 71 17
+ 934 148
+ 17673 112
= 17674 1
+ 70 17
+ 69 17676
+ 148 112
+ 934 17678
+ 934 1
= 17679 17680
* 112 6
= 1 17682
mulS 17 1
law 17684
refl 17633
law 17686
subst 17683 17633 17676 17685 17687
refl 17677
law 17689
subst 17681 17676 17633 17688 17690
+ 17673 1
+ 934 5247
= 17692 17693
+ 4080 5
+ 17695 1
+ 4080 8
= 17696 17697
all 17698
spec 23 69 1781
spec 17699 70 17700
spec 17694 17 17701
subst 17675 17677 17634 17691 17702
= 17670 4491
refl 17668
law 17705
subst 17704 68 71 1781 17706
subst 17671 17672 17634 17703 17707
mulS 17 8
law 17709
subst 17667 17668 17634 17708 17710
= 17662 884
addS 5 1
law 17713
refl 17632
law 17715
subst 17712 16729 9 17714 17716
subst 17663 17664 17634 17711 17717
intro 17718
gen 17719
mp 17637 17661 17720
gen 17721
gen 17722
mp 75 17631 17723
intro 17724
= 17511 15089
imp 65 17726
all 17727
= 17517 48
ind 65
= 17523 1
* 0 5
= 1 17732
spec 49 1 1781
refl 48
law 17735
subst 17733 48 0 17734 17736
subst 17731 0 48 17737 17527
mp 17729 17730 17738
= 17557 1
= 17554 1
+ 64 5
* 6 17
= 1 17743
spec 62 1 1781
spec 61 5 17745
refl 15089
law 17747
subst 17744 15089 17742 17746 17748
= 17554 42
refl 17552
law 17751
subst 17750 59 64 1781 17752
subst 17741 17742 15089 17749 17753
subst 17740 17552 15089 17754 17560
intro 17755
gen 17756
mp 17728 17739 17757
gen 17758
mp 67 17725 17759
intro 17760
* 6 193
+ 17511 193
= 17762 17763
imp 61 17764
all 17765
+ 17517 0
= 15230 17767
ind 61
= 15234 1
+ 17523 0
= 1 17771
add0 17517
law 17773
refl 17767
law 17775
subst 17772 17767 17517 17774 17776
subst 3565 17517 17767 17777 17530
subst 17770 0 17767 17778 15238
mp 17768 17769 17779
* 168 6
= 17781 1
+ 12401 168
= 17783 1
+ 60 6
+ 69 5
+ 17786 168
= 17787 1
+ 60 5
s 17789
+ 17786 17
s 17791
= 17792 1
+ 17552 1
s 17794
+ 17554 5
s 17796
= 17797 1
+ 17552 193
+ 17554 6
= 17800 16731
refl 17799
law 17802
subst 17801 17552 17511 17563 17803
= 1 17800
addS 17552 1
law 17806
subst 17805 17799 17795 17807 17803
subst 17798 17799 17763 17804 17808
= 17792 193
+ 17786 1
+ 17568 5
= 17811 17812
+ 1020 1
+ 17680 5
= 17814 17815
all 17816
spec 29 59 1781
spec 17817 1 17818
spec 17813 5 17819
refl 17790
law 17821
subst 17810 17789 17794 17820 17822
subst 17793 17795 17763 17809 17823
addS 60 5
law 17825
subst 17788 17790 17763 17824 17826
= 17783 16734
subst 17828 58 60 1781 15357
subst 17784 17785 17763 17827 17829
mulS 6 1
law 17831
subst 17782 15355 17763 17830 17832
intro 17833
gen 17834
mp 17766 17780 17835
gen 17836
mp 63 17761 17837
intro 17838
* 51 193
= 17840 193
imp 56 17841
all 17842
* 51 0
= 17844 0
ind 56
mul0 51
law 17847
mp 17845 17846 17848
* 51 6
= 17850 1
+ 55 51
+ 232 51
= 17853 1
+ 55 0
s 17855
+ 232 0
s 17857
= 17858 1
subst 14192 55 1 1781 14194
= 17858 193
add0 55
law 17862
refl 17856
law 17864
subst 17861 17855 55 17863 17865
subst 17859 14185 193 17860 17866
addS 55 0
law 17868
subst 17854 17856 193 17867 17869
mulS 51 1
law 17871
subst 17851 17852 193 17870 17872
intro 17873
gen 17874
mp 17843 17849 17875
mp 57 17839 17876
intro 17877
= 9597 1
+ 17517 1
+ 17523 5
= 17881 1
= 17881 13
refl 17880
law 17884
subst 17883 17517 0 17527 17885
subst 17882 2 1 17497 17886
mulS 1 0
law 17888
subst 17879 17880 1 17887 17889
gen 17890
mp 54 17878 17891
intro 17892
* 0 193
= 17894 0
imp 49 17895
all 17896
* 0 0
= 17898 0
ind 49
mul0 0
law 17901
mp 17899 17900 17902
* 0 6
= 17904 1
+ 48 0
+ 17732 0
= 17907 1
add0 48
law 17909
subst 17908 48 0 1781 17910
mulS 0 1
law 17912
subst 17905 17906 0 17911 17913
intro 17914
gen 17915
mp 17897 17903 17916
mp 50 17893 17917
intro 17918
= 113 25
imp 17920 5036
= 128 8
= 127 5
imp 17922 17923
all 17924
spec 40 17 1781
spec 17925 5 17926
spec 17921 1 17927
= 135 1
= 16790 1
spec 14 5 12173
subst 17930 13 8 17931 1781
subst 17929 42 8 17932 16826
mp 36 17928 17933
intro 17934
gen 17935
gen 17936
gen 17937
mp 47 17919 17938
intro 17939
+ 17 193
= 17941 16729
imp 17942 37
imp 38 17943
all 17944
= 12147 12177
imp 17946 104
ind 38
subst 17477 12177 1 12181 1781
subst 4858 12147 1 17949 16747
intro 17950
mp 17947 17948 17951
= 16785 9
inj 25 8
law 17954
+ 112 6
= 17956 1
subst 17957 16729 9 17714 1781
= 1 17956
addS 17 1
law 17960
refl 17941
law 17962
subst 17959 17941 16785 17961 17963
subst 16788 17941 9 17958 17964
mp 17953 17955 17965
mp 36 1781 17966
intro 17967
intro 17968
gen 17969
mp 17945 17952 17970
gen 17971
gen 17972
mp 41 17940 17973
intro 17974
+ 112 18
= 17976 1
+ 17591 5
= 17978 1
+ 9555 1
+ 17 112
+ 17981 1
= 17982 10283
spec 9502 17 9503
spec 17983 1 17984
= 17978 13
spec 4492 5 4493
refl 19
law 17988
subst 17986 18 9555 17987 17989
subst 17979 17980 31 17985 17990
= 1 17978
+ 17591 1
= 17993 10282
spec 4547 5 4548
spec 17994 1 17995
subst 17992 19 20 17996 17989
subst 17977 19 31 17991 17997
gen 17998
gen 17999
gen 18000
mp 35 17975 18001
intro 18002
+ 17 13
+ 135 17
= 1 18005
spec 4547 1 4548
spec 9501 5 18007
refl 26
law 18009
subst 18006 26 18004 18008 18010
= 17976 113
refl 20
law 18013
subst 18012 8 13 9803 18014
subst 17977 18004 26 18011 18015
subst 17979 20 26 18016 17996
gen 18017
gen 18018
gen 18019
mp 30 18003 18020
intro 18021
+ 18 193
+ 17 16729
= 18023 18024
imp 21 18025
all 18026
+ 8 0
+ 5 12177
= 18028 18029
ind 21
+ 18 0
= 18032 1
= 18 25
= 1 12147
refl 12177
law 18036
subst 18035 12177 1 12181 18037
refl 8
law 18039
subst 18034 1 12177 18038 18040
add0 8
law 18042
subst 18033 8 18029 18041 18043
mp 18030 18031 18044
+ 17591 6
= 18046 1
s 19
s 17978
= 18049 1
s 20
s 17976
= 18052 1
+ 17 9
+ 112 17665
= 18055 113
= 1 16742
subst 18057 16729 9 17714 16758
refl 18054
law 18059
subst 18056 9 16729 18058 18060
= 1 18055
addS 17 8
law 18063
subst 18062 18054 18051 18064 18060
subst 18053 18054 18024 18061 18065
= 18049 193
refl 18048
law 18068
subst 18067 19 20 1781 18069
subst 18050 18051 18024 18066 18070
addS 18 1
law 18072
subst 18047 18048 18024 18071 18073
intro 18074
gen 18075
mp 18027 18045 18076
gen 18077
gen 18078
mp 24 18022 18079
intro 18080
= 16729 12119
imp 14 18082
all 18083
= 12177 2
ind 14
+ 0 5
= 1 18087
refl 2
law 18089
subst 18088 2 1 17497 18090
subst 17475 1 2 18091 12181
mp 18085 18086 18092
= 17665 1
s 13
= 1 12122
spec 11 1 1781
spec 10 5 18097
subst 18096 12119 18095 18098 12193
= 17665 193
refl 9
law 18101
subst 18100 8 13 1781 18102
subst 18094 18095 12119 18099 18103
subst 16743 9 12119 18104 17714
intro 18105
gen 18106
mp 18084 18093 18107
gen 18108
mp 16 18081 18109
intro 18110
+ 6 193
s 16729
= 18112 18113
imp 10 18114
all 18115
+ 193 0
= 18117 12178
ind 10
+ 6 0
= 18120 1
subst 16683 1 12177 18038 16705
add0 193
law 18123
subst 18121 193 12178 18122 18124
mp 18118 18119 18125
+ 168 6
= 18127 1
s 7
s 12125
= 18130 1
s 9
s 17665
= 18133 193
refl 18132
law 18135
subst 18134 9 16729 18058 18136
= 18130 193
refl 18129
law 18139
subst 18138 7 9 1781 18140
subst 18131 18132 18113 18137 18141
addS 6 1
law 18143
subst 18128 18129 18113 18142 18144
intro 18145
gen 18146
mp 18116 18126 18147
gen 18148
mp 12 18111 18149
intro 18150
+ 0 193
= 18152 193
imp 3 18153
all 18154
+ 0 0
= 18156 0
ind 3
add0 0
law 18159
mp 18157 18158 18160
+ 0 6
= 18162 1
s 2
s 18087
= 18165 193
refl 18164
law 18167
subst 18166 2 1 1781 18168
addS 0 1
law 18170
subst 18163 18164 193 18169 18171
intro 18172
gen 18173
mp 18155 18161 18174
mp 4 18151 18175"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 6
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 11
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 2
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 6 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 11 result9
    (link Peanis.Theory.pa target part9.rest 7 result10
    (link Peanis.Theory.pa target part10.rest 2 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, ((((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((Nat.succ n4) = n3) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n1 + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False)))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False))) → (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((Nat.succ n4) = n3) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n1 + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False)))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (∃ n4 : Nat, (∃ n5 : Nat, (((Nat.succ n4) = n3) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (∃ n6 : Nat, ((n1 + n6) = (n5 * n0)))))))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n1))))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)))) → (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (∃ n4 : Nat, (∃ n5 : Nat, (((Nat.succ n4) = n3) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (∃ n6 : Nat, ((n1 + n6) = (n5 * n0)))))))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))))))))) :=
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
