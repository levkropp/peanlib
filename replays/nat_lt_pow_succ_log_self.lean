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
= 5 0
imp 16 17
v n2
= 19 0
imp 20 17
= 4 11
imp 22 7
all 23
imp 24 7
+ 1 3
v n3
= 26 27
imp 28 7
all 29
imp 30 7
* 1 5
s 32
= 4 33
imp 34 7
all 35
imp 36 7
* 3 33
+ 38 1
= 19 39
imp 40 7
all 41
imp 42 7
imp 43 7
imp 37 44
imp 45 7
s 19
+ 47 3
v n7
= 48 49
imp 50 7
all 51
imp 52 7
s 5
+ 54 3
* 47 27
s 56
= 55 57
imp 58 7
all 59
imp 60 7
* 3 57
+ 62 5
= 11 63
imp 64 7
all 65
imp 66 7
imp 67 7
imp 61 68
imp 69 7
v n9
* 5 71
s 72
+ 73 3
s 47
* 75 27
s 76
= 74 77
imp 78 7
all 79
imp 80 7
* 3 77
+ 82 72
= 11 83
imp 84 7
all 85
imp 86 7
imp 87 7
imp 81 88
imp 89 7
imp 70 90
imp 53 91
all 92
all 93
s 27
+ 95 3
v n5
s 97
* 98 5
s 99
= 96 100
imp 101 7
all 102
imp 103 7
* 3 100
+ 105 27
= 19 106
imp 107 7
all 108
imp 109 7
imp 110 7
imp 104 111
imp 112 7
imp 113 7
imp 94 114
imp 115 7
imp 116 7
imp 46 117
imp 118 7
imp 119 7
all 120
imp 121 7
imp 122 7
all 123
imp 124 7
+ 5 3
= 126 11
imp 127 7
all 128
imp 129 7
s 11
+ 131 3
* 5 97
= 132 133
imp 134 7
all 135
imp 136 7
imp 137 7
imp 130 138
imp 139 7
imp 140 7
imp 125 141
imp 142 7
imp 143 7
all 144
imp 145 7
imp 31 146
imp 25 147
imp 148 7
imp 21 149
imp 150 7
imp 151 7
imp 18 152
imp 153 7
v n6
s 155
= 48 156
imp 157 7
all 158
imp 159 7
v n8
* 5 161
s 162
+ 163 3
= 164 77
imp 165 7
all 166
imp 167 7
+ 82 162
= 11 169
imp 170 7
all 171
imp 172 7
imp 173 7
imp 168 174
imp 175 7
imp 70 176
imp 160 177
all 178
all 179
s 131
* 181 5
s 182
= 96 183
imp 184 7
all 185
imp 186 7
* 3 183
+ 188 27
= 19 189
imp 190 7
all 191
imp 192 7
imp 193 7
imp 187 194
imp 195 7
imp 196 7
imp 180 197
imp 198 7
imp 199 7
imp 46 200
imp 201 7
imp 202 7
all 203
imp 204 7
imp 205 7
all 206
imp 207 7
= 96 5
imp 209 7
all 210
imp 211 7
imp 208 212
imp 154 213
all 214
all 215
all 216
imp 10 217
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
imp 186 89
imp 223 204
all 224
all 225
s 51
+ 227 1
= 228 112
imp 229 89
all 230
imp 231 89
+ 51 1
= 233 17
imp 234 89
all 235
imp 236 89
= 113 51
imp 238 89
all 239
imp 240 89
imp 241 191
= 5 0
imp 243 191
* 51 5
s 245
= 228 246
imp 247 89
all 248
imp 249 89
* 1 246
+ 251 51
= 17 252
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
v n6
= 169 260
imp 261 89
all 262
imp 263 89
* 168 112
s 265
= 7 266
imp 267 89
all 268
imp 269 89
* 1 266
+ 271 5
= 127 272
imp 273 89
all 274
imp 275 89
imp 276 89
imp 270 277
imp 278 89
v n8
* 5 280
s 281
+ 282 1
s 168
* 284 112
s 285
= 283 286
imp 287 89
all 288
imp 289 89
* 1 286
+ 291 281
= 127 292
imp 293 89
all 294
imp 295 89
imp 296 89
imp 290 297
imp 298 89
imp 279 299
imp 264 300
all 301
all 302
s 112
+ 304 1
s 127
* 306 5
s 307
= 305 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 112
= 17 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
imp 321 89
imp 303 322
imp 323 89
imp 324 89
imp 259 325
imp 326 89
imp 327 89
all 328
imp 329 89
imp 330 89
all 331
imp 332 89
= 8 112
imp 334 89
all 335
imp 336 89
* 5 127
= 305 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 337 343
imp 344 89
imp 345 89
imp 333 346
imp 347 89
imp 348 89
all 349
imp 350 89
imp 237 351
imp 232 352
imp 353 89
imp 244 354
imp 355 89
imp 356 89
imp 242 357
imp 358 89
imp 359 351
imp 237 360
imp 232 361
all 362
all 363
all 364
= 233 5
imp 366 89
all 367
imp 368 89
= 25 69
imp 370 89
all 371
imp 372 89
imp 369 373
all 374
all 375
= 70 5
imp 377 89
all 378
imp 379 89
imp 192 108
imp 380 381
all 382
all 383
= 169 0
imp 385 89
all 386
imp 387 89
v n5
* 5 389
s 390
+ 391 1
= 392 286
imp 393 89
all 394
imp 395 89
+ 291 390
= 127 397
imp 398 89
all 399
imp 400 89
imp 401 89
imp 396 402
imp 403 89
imp 279 404
imp 388 405
all 406
all 407
imp 259 89
imp 408 409
imp 410 89
imp 411 89
imp 259 412
imp 413 89
imp 414 89
all 415
imp 416 89
imp 417 89
all 418
imp 419 89
all 420
= 233 6
imp 422 89
all 423
imp 424 89
all 425
= 233 69
imp 427 89
all 428
imp 429 89
imp 369 430
imp 237 431
all 432
all 433
* 112 1
= 435 17
imp 436 89
all 437
imp 438 89
= 435 69
imp 440 89
all 441
imp 442 89
imp 439 443
all 444
all 445
all 446
imp 173 108
all 448
all 449
= 59 17
imp 451 89
all 452
imp 453 89
imp 337 454
imp 369 455
all 456
imp 121 89
imp 457 458
imp 459 89
imp 460 89
imp 369 461
imp 462 89
imp 463 89
all 464
imp 465 89
all 466
all 467
= 7 304
imp 469 89
all 470
imp 471 89
* 304 1
+ 473 5
= 474 17
imp 475 89
all 476
imp 477 89
imp 478 89
imp 472 479
imp 480 89
imp 481 89
all 482
imp 483 89
all 484
all 485
* 266 1
+ 487 5
= 488 127
imp 489 89
all 490
imp 491 89
imp 492 89
imp 270 493
imp 494 89
imp 495 279
all 496
all 497
all 498
all 499
imp 279 89
all 501
imp 502 89
all 503
all 504
all 505
imp 369 197
all 507
* 5 5
* 5 509
s 510
= 58 511
imp 512 89
all 513
imp 514 89
imp 369 515
all 516
* 112 17
* 518 59
* 148 70
= 519 520
all 521
all 522
all 523
all 524
= 233 127
imp 526 89
all 527
imp 528 89
= 8 127
imp 530 89
all 531
imp 532 89
= 59 389
imp 534 89
all 535
imp 536 89
imp 533 537
imp 369 538
all 539
= 25 112
imp 541 89
all 542
imp 543 89
* 168 389
s 545
* 546 5
* 304 389
s 548
* 549 1
s 550
= 547 551
imp 552 89
all 553
imp 554 89
imp 555 89
all 556
imp 557 89
imp 219 558
imp 544 559
imp 540 560
imp 529 561
all 562
all 563
all 564
all 565
s 70
* 5 567
+ 568 1
* 17 569
s 570
s 69
* 572 567
= 571 573
all 574
all 575
all 576
= 59 112
imp 578 89
all 579
imp 580 89
imp 204 581
imp 369 582
all 583
= 7 112
imp 585 89
all 586
imp 587 89
* 6 127
s 589
* 590 1
* 304 127
s 592
* 593 17
s 594
= 591 595
imp 596 89
all 597
imp 598 89
imp 588 599
all 600
imp 601 89
all 602
imp 603 89
imp 584 604
imp 237 605
all 606
all 607
s 473
+ 518 5
* 609 610
+ 17 611
* 1 610
+ 613 17
* 614 304
+ 615 5
= 612 616
all 617
all 618
all 619
all 620
= 169 593
imp 622 89
all 623
imp 624 89
* 1 593
+ 626 17
= 389 627
imp 628 89
all 629
imp 630 89
imp 631 89
imp 625 632
imp 633 89
* 593 1
= 635 5
imp 636 89
all 637
imp 638 89
+ 389 5
= 640 627
imp 641 89
all 642
imp 643 89
imp 644 89
imp 625 645
imp 646 89
imp 639 647
imp 634 648
all 649
all 650
all 651
all 652
all 653
= 233 112
imp 655 89
all 656
imp 657 89
= 59 127
imp 659 89
all 660
imp 661 89
imp 337 662
imp 369 663
all 664
= 5 627
imp 666 89
all 667
imp 668 89
imp 669 89
imp 625 670
imp 671 89
= 169 389
imp 673 89
all 674
imp 675 89
* 168 260
s 677
= 7 678
imp 679 89
all 680
imp 681 89
v n7
* 1 678
+ 684 5
= 683 685
imp 686 89
all 687
imp 688 89
imp 689 89
imp 682 690
imp 691 89
= 112 685
imp 693 89
all 694
imp 695 89
imp 696 89
imp 682 697
imp 698 89
imp 692 699
imp 676 700
all 701
all 702
imp 703 89
imp 672 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 337 709
imp 665 710
imp 658 711
all 712
all 713
all 714
all 715
imp 279 533
all 717
all 718
all 719
all 720
+ 306 1
s 389
= 722 723
imp 724 89
all 725
imp 726 89
+ 307 112
= 728 389
* 306 1
+ 730 17
= 731 389
imp 732 204
imp 729 733
imp 727 734
all 735
all 736
all 737
all 738
all 739
all 740
= 169 304
imp 742 89
all 743
imp 744 89
+ 473 17
= 746 127
imp 747 89
all 748
imp 749 89
imp 750 89
imp 745 751
imp 752 89
= 474 127
imp 754 89
all 755
imp 756 89
imp 757 89
imp 472 758
imp 759 89
imp 760 104
imp 753 761
all 762
all 763
all 764
all 765
imp 279 495
all 767
all 768
all 769
all 770
= 7 593
imp 772 89
all 773
imp 774 89
+ 626 5
= 389 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 775 781
imp 782 89
imp 783 104
imp 634 784
all 785
all 786
all 787
all 788
all 789
= 128 5
imp 791 89
all 792
imp 793 89
* 168 127
s 795
= 7 796
imp 797 89
all 798
imp 799 89
* 1 796
+ 801 5
= 112 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 800 807
imp 808 89
imp 692 809
imp 676 810
all 811
all 812
imp 813 89
all 814
imp 815 89
imp 794 816
imp 457 817
imp 369 818
all 819
all 820
all 821
all 822
* 168 683
s 824
= 7 825
imp 826 89
all 827
imp 828 89
* 1 825
+ 830 5
= 280 831
imp 832 89
all 833
imp 834 89
imp 835 89
imp 829 836
imp 837 89
imp 838 279
imp 264 839
all 840
all 841
imp 842 89
imp 321 843
imp 844 89
imp 845 89
all 846
imp 847 89
imp 848 89
all 849
imp 850 89
all 851
all 852
all 853
all 854
* 168 280
s 856
= 7 857
imp 858 89
all 859
imp 860 89
v n9
* 1 857
+ 863 5
= 862 864
imp 865 89
all 866
imp 867 89
imp 868 89
imp 861 869
imp 870 89
imp 871 692
imp 676 872
all 873
all 874
= 169 112
imp 876 89
all 877
imp 878 89
= 389 802
imp 880 89
all 881
imp 882 89
imp 883 89
imp 800 884
imp 885 89
imp 886 692
imp 879 887
imp 875 888
all 889
all 890
all 891
all 892
all 893
all 894
all 895
* 5 683
s 897
+ 898 1
= 899 286
imp 900 89
all 901
imp 902 89
+ 291 897
= 127 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 903 909
imp 910 89
imp 279 911
imp 264 912
all 913
all 914
imp 915 322
imp 916 89
imp 917 89
imp 259 918
imp 919 89
imp 920 89
all 921
imp 922 89
imp 923 89
all 924
imp 925 89
s 260
= 169 927
imp 928 89
all 929
imp 930 89
imp 931 912
all 932
all 933
* 112 389
s 935
+ 936 1
s 306
* 938 5
s 939
= 937 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 935
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
imp 953 89
imp 934 954
imp 955 89
imp 956 89
imp 259 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 926 965
all 966
all 967
all 968
imp 926 89
all 970
imp 971 89
all 972
all 973
* 5 260
s 975
+ 976 1
= 977 286
imp 978 89
all 979
imp 980 89
+ 291 975
= 127 982
imp 983 89
all 984
imp 985 89
imp 986 89
imp 981 987
imp 988 89
imp 279 989
imp 388 990
all 991
all 992
= 305 246
imp 994 89
all 995
imp 996 89
+ 251 112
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
imp 259 1009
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
= 305 940
imp 1022 89
all 1023
imp 1024 89
+ 945 112
= 17 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1025 1031
imp 1032 89
imp 1033 89
imp 934 1034
imp 1035 89
imp 1036 89
imp 259 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
= 169 683
imp 1046 89
all 1047
imp 1048 89
imp 1049 300
all 1050
all 1051
* 723 5
s 1053
= 305 1054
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
imp 259 1071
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
= 722 1054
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
imp 259 1107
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
* 5 862
s 1122
+ 1123 1
= 1124 286
imp 1125 89
all 1126
imp 1127 89
+ 291 1122
= 127 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1128 1134
imp 1135 89
imp 279 1136
imp 264 1137
all 1138
all 1139
imp 1140 322
imp 1141 89
imp 1142 89
imp 259 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
+ 280 260
= 169 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 1137
all 1157
all 1158
* 389 112
s 1160
+ 1161 1
+ 260 127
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
imp 259 1183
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
imp 926 1194
all 1195
all 1196
all 1197
= 169 280
imp 1199 89
all 1200
imp 1201 89
imp 1202 1137
all 1203
all 1204
* 927 5
s 1206
= 722 1207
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
imp 259 1224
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
imp 259 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 380
imp 1232 1247
imp 132 1248
all 1249
all 1250
all 1251
all 1252
all 1253
imp 926 369
all 1255
all 1256
imp 369 1257
all 1258
= 233 389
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
= 228 389
imp 1273 89
all 1274
imp 1275 89
+ 389 1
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
= 1289 286
imp 1290 89
all 1291
imp 1292 89
+ 291 1287
= 127 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1293 1299
imp 1300 89
imp 279 1301
imp 1202 1302
all 1303
all 1304
= 305 1207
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
imp 259 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
= 8 389
imp 1330 89
all 1331
imp 1332 89
+ 723 1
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
imp 529 1347
imp 1276 1348
imp 1349 89
imp 1285 1350
imp 1351 89
imp 1352 89
imp 1283 1353
imp 1354 89
= 305 17
imp 1356 89
all 1357
imp 1358 89
= 722 5
imp 1360 89
all 1361
imp 1362 89
imp 1151 1363
imp 1359 1364
imp 1355 1365
imp 529 1366
imp 1276 1367
all 1368
all 1369
all 1370
all 1371
all 1372
imp 533 544
imp 1151 1374
imp 1355 1375
imp 1276 1376
all 1377
all 1378
all 1379
all 1380
all 1381
imp 1276 1366
all 1383
all 1384
all 1385
all 1386
all 1387
imp 931 300
all 1389
all 1390
imp 1391 1034
imp 1392 89
imp 1393 89
imp 259 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
= 169 168
imp 1403 89
all 1404
imp 1405 89
= 128 51
imp 1407 89
all 1408
imp 1409 89
imp 1410 243
imp 1282 243
= 228 127
imp 1413 89
all 1414
imp 1415 89
= 722 390
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
imp 533 1421
imp 1422 89
imp 1423 89
imp 1246 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 658 1429
imp 1416 1430
imp 1431 89
imp 1412 1432
imp 1433 89
imp 1434 89
imp 1411 1435
imp 1436 89
= 305 304
imp 1438 89
all 1439
imp 1440 89
s 683
= 169 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 1137
all 1447
all 1448
s 723
* 1450 5
s 1451
= 305 1452
imp 1453 89
all 1454
imp 1455 89
* 1 1452
+ 1457 112
= 17 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 1456 1463
imp 1464 89
imp 1465 89
imp 1449 1466
imp 1467 89
imp 1468 89
imp 259 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 1477 1363
imp 1441 1478
imp 1355 1479
imp 1276 1480
= 228 260
imp 1482 89
all 1483
imp 1484 89
+ 260 1
= 1486 51
imp 1487 89
all 1488
imp 1489 89
imp 1490 1284
= 127 0
imp 1492 1284
= 169 862
imp 1494 89
all 1495
imp 1496 89
v n11
* 5 1498
s 1499
+ 1500 1
= 1501 286
imp 1502 89
all 1503
imp 1504 89
+ 291 1499
= 127 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 1505 1511
imp 1512 89
imp 279 1513
imp 1497 1514
all 1515
all 1516
* 1442 5
s 1518
= 305 1519
imp 1520 89
all 1521
imp 1522 89
* 1 1519
+ 1524 112
= 17 1525
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
imp 1523 1530
imp 1531 89
imp 1532 89
imp 1517 1533
imp 1534 89
imp 1535 89
imp 259 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
= 8 260
imp 1545 89
all 1546
imp 1547 89
+ 927 1
= 1549 897
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
imp 1548 1554
imp 1555 89
imp 1556 89
imp 1544 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1263 1562
imp 1485 1563
imp 1564 89
imp 1493 1565
imp 1566 89
imp 1567 89
imp 1491 1568
imp 1569 89
= 722 17
imp 1571 89
all 1572
imp 1573 89
imp 264 1302
all 1575
all 1576
imp 1577 322
imp 1578 89
imp 1579 89
imp 259 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
= 1334 5
imp 1589 89
all 1590
imp 1591 89
imp 1588 1592
imp 1574 1593
imp 1570 1594
imp 1485 1595
all 1596
= 228 683
imp 1598 89
all 1599
imp 1600 89
+ 683 1
= 1602 51
imp 1603 89
all 1604
imp 1605 89
imp 1606 1282
= 389 0
imp 1608 1282
= 233 260
imp 1610 89
all 1611
imp 1612 89
v n12
* 5 1614
s 1615
+ 1616 1
= 1617 286
imp 1618 89
all 1619
imp 1620 89
+ 291 1615
= 127 1622
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1621 1627
imp 1628 89
imp 279 1629
imp 1202 1630
all 1631
all 1632
imp 1633 1318
imp 1634 89
imp 1635 89
imp 259 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
= 8 683
imp 1645 89
all 1646
imp 1647 89
+ 1442 1
= 1649 281
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
imp 1648 1654
imp 1655 89
imp 1656 89
imp 1644 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1613 1662
imp 1601 1663
imp 1664 89
imp 1609 1665
imp 1666 89
imp 1667 89
imp 1607 1668
imp 1669 89
imp 264 1514
all 1671
all 1672
imp 1673 322
imp 1674 89
imp 1675 89
imp 259 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
= 1549 5
imp 1685 89
all 1686
imp 1687 89
imp 1684 1688
imp 1359 1689
imp 1670 1690
imp 1601 1691
all 1692
all 1693
= 228 280
imp 1695 89
all 1696
imp 1697 89
+ 280 1
= 1699 51
imp 1700 89
all 1701
imp 1702 89
imp 1703 1282
v n13
* 5 1705
s 1706
+ 1707 1
= 1708 286
imp 1709 89
all 1710
imp 1711 89
+ 291 1706
= 127 1713
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
imp 1712 1718
imp 1719 89
imp 279 1720
imp 1202 1721
all 1722
all 1723
imp 1724 1318
imp 1725 89
imp 1726 89
imp 259 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
= 1334 1122
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 1333 1740
imp 1741 89
imp 1742 89
imp 1735 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 529 1748
imp 1698 1749
imp 1750 89
imp 1285 1751
imp 1752 89
imp 1753 89
imp 1704 1754
imp 1755 89
imp 264 1630
all 1757
all 1758
imp 1759 322
imp 1760 89
imp 1761 89
imp 259 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1770 1363
imp 1359 1771
imp 1756 1772
imp 1698 1773
all 1774
all 1775
all 1776
hyp
spec 1387 112 1778
spec 1777 17 1779
spec 1694 5 1780
spec 1597 6 1781
spec 1481 1 1782
mp 1416 1783 1778
mp 1437 1784 1778
spec 92 6 1778
mp 1406 1785 1786
mp 1402 1787 1778
intro 1788
intro 1789
gen 1790
gen 1791
gen 1792
intro 1793
gen 1794
intro 1795
imp 533 89
spec 221 1 1778
spec 220 112 1798
= 305 112
imp 1800 89
all 1801
imp 1802 89
spec 181 17 1778
= 722 112
imp 1805 89
all 1806
imp 1807 89
imp 121 1363
imp 1808 1809
= 1334 17
imp 1811 89
all 1812
imp 1813 89
imp 108 1592
imp 1814 1815
all 1816
spec 125 168 1778
spec 1817 5 1818
spec 1810 17 1819
mp 1359 1820 1778
imp 1049 1302
all 1822
all 1823
imp 1824 1068
imp 1825 89
imp 1826 89
imp 259 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
= 113 127
imp 1836 89
all 1837
imp 1838 89
imp 1333 1839
imp 1835 1840
imp 1570 1841
imp 1485 1842
imp 1606 1492
imp 1608 1492
= 169 1286
imp 1846 89
all 1847
imp 1848 89
imp 1849 1630
all 1850
all 1851
s 280
* 1853 5
s 1854
= 305 1855
imp 1856 89
all 1857
imp 1858 89
* 1 1855
+ 1860 112
= 17 1861
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
imp 1859 1866
imp 1867 89
imp 1868 89
imp 1852 1869
imp 1870 89
imp 1871 89
imp 259 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 1657
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1613 1885
imp 1601 1886
imp 1887 89
imp 1845 1888
imp 1889 89
imp 1890 89
imp 1844 1891
imp 1892 89
= 25 389
imp 1894 89
all 1895
imp 1896 89
imp 1548 1897
imp 1684 1898
imp 1893 1899
imp 1601 1900
all 1901
= 260 0
imp 1903 1282
= 233 683
imp 1905 89
all 1906
imp 1907 89
= 8 280
imp 1909 89
all 1910
imp 1911 89
+ 1853 1
= 1913 1122
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 1912 1918
imp 1919 89
imp 1920 89
imp 1735 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1908 1926
imp 1698 1927
imp 1928 89
imp 1904 1929
imp 1930 89
imp 1931 89
imp 1704 1932
imp 1933 89
imp 1648 544
imp 1770 1935
imp 1934 1936
imp 1698 1937
all 1938
all 1939
= 228 862
imp 1941 89
all 1942
imp 1943 89
+ 862 1
= 1945 51
imp 1946 89
all 1947
imp 1948 89
imp 1949 1282
v n14
* 5 1951
s 1952
+ 1953 1
= 1954 286
imp 1955 89
all 1956
imp 1957 89
+ 291 1952
= 127 1959
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
imp 1958 1964
imp 1965 89
imp 279 1966
imp 1202 1967
all 1968
all 1969
imp 1970 1318
imp 1971 89
imp 1972 89
imp 259 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
= 1334 1287
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
imp 1333 1986
imp 1987 89
imp 1988 89
imp 1981 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 529 1994
imp 1944 1995
imp 1996 89
imp 1285 1997
imp 1998 89
imp 1999 89
imp 1950 2000
imp 2001 89
imp 264 1721
all 2003
all 2004
imp 2005 322
imp 2006 89
imp 2007 89
imp 259 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 2016 1374
imp 2002 2017
imp 1944 2018
all 2019
all 2020
all 2021
spec 1381 127 1778
spec 2022 112 2023
spec 1940 17 2024
spec 1902 5 2025
spec 1843 1 2026
mp 1276 2027 1778
mp 1355 2028 1778
mp 1151 2029 1778
mp 533 2030 1778
mp 544 1821 2031
mp 1803 1804 2032
intro 2033
mp 1797 1799 2034
intro 2035
intro 2036
intro 2037
intro 2038
gen 2039
gen 2040
gen 2041
gen 2042
gen 2043
mp 1388 1796 2044
intro 2045
imp 1359 89
imp 1363 89
imp 2048 533
spec 225 17 1778
spec 2049 5 2050
= 722 127
imp 2052 89
all 2053
imp 2054 89
spec 181 112 1778
= 1549 17
imp 2057 89
all 2058
imp 2059 89
imp 108 1688
imp 2060 2061
all 2062
spec 125 304 1778
spec 2063 1 2064
spec 1816 112 2065
imp 1835 1592
imp 1808 2067
imp 1570 2068
imp 1263 2069
imp 1485 2070
imp 1814 1689
imp 1893 2072
imp 1613 2073
imp 1601 2074
all 2075
= 1649 5
imp 2077 89
all 2078
imp 2079 89
imp 1770 2080
imp 1359 2081
imp 1934 2082
imp 1908 2083
imp 1698 2084
all 2085
all 2086
imp 2016 1363
imp 1359 2088
imp 2002 2089
imp 529 2090
imp 1944 2091
all 2092
all 2093
all 2094
spec 1372 127 1778
spec 2095 112 2096
spec 2087 17 2097
spec 2076 5 2098
spec 2071 1 2099
mp 1276 2100 1778
imp 108 369
imp 237 2102
all 2103
spec 125 51 1778
spec 2104 1 2105
spec 2103 112 2106
imp 1835 369
imp 1684 369
all 2109
spec 1258 127 1778
= 233 227
imp 2112 89
all 2113
imp 2114 89
= 228 5
imp 2116 89
all 2117
imp 2118 89
imp 2119 369
imp 2115 2120
spec 2104 227 2105
spec 2121 127 2122
spec 102 51 1778
mp 2115 2123 2124
mp 1276 2125 1778
mp 1263 2111 2126
spec 2110 5 2127
spec 2108 1 2128
mp 1151 2129 1778
mp 369 2107 2130
mp 533 2131 1778
mp 529 2101 2132
mp 1355 2133 1778
mp 1359 2134 1778
mp 1151 2135 1778
mp 1363 2066 2136
mp 533 2137 1778
mp 2055 2056 2138
intro 2139
mp 2047 2051 2140
intro 2141
intro 2142
intro 2143
intro 2144
gen 2145
gen 2146
gen 2147
gen 2148
gen 2149
mp 1382 2046 2150
intro 2151
imp 1490 191
imp 1492 191
imp 1684 1557
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 1263 2159
imp 1485 2160
imp 2161 89
imp 2154 2162
imp 2163 89
imp 2164 89
imp 2153 2165
imp 2166 89
imp 2167 2159
imp 1263 2168
imp 1485 2169
imp 1606 191
= 305 281
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
imp 337 2176
imp 2177 89
imp 2178 89
imp 1770 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 237 2184
imp 1601 2185
imp 2186 89
imp 244 2187
imp 2188 89
imp 2189 89
imp 2171 2190
imp 2191 89
imp 2192 2184
imp 237 2193
imp 1601 2194
all 2195
spec 364 127 1778
spec 2196 112 2197
spec 2170 17 2198
mp 1276 2199 1778
mp 529 2200 1778
mp 1355 2201 1778
+ 975 1
= 2203 17
imp 2204 89
all 2205
imp 2206 89
* 17 683
= 1549 2208
imp 2209 89
all 2210
imp 2211 89
+ 2208 1
= 2213 5
imp 2214 89
all 2215
imp 2216 89
imp 2217 1688
imp 2212 2218
= 1649 17
imp 2220 89
all 2221
imp 2222 89
imp 108 2080
imp 2223 2224
all 2225
* 1 389
spec 125 306 1778
spec 2226 2227 2228
spec 2219 5 2229
mp 1338 2230 1778
imp 1824 1104
imp 2232 89
imp 2233 89
imp 259 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
= 169 1853
imp 2243 89
all 2244
imp 2245 89
imp 2246 1302
all 2247
all 2248
* 112 280
s 2250
+ 2251 1
s 927
* 2253 5
s 2254
= 2252 2255
imp 2256 89
all 2257
imp 2258 89
* 1 2255
+ 2260 2250
= 17 2261
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
imp 2259 2266
imp 2267 89
imp 2268 89
imp 2249 2269
imp 2270 89
imp 2271 89
imp 259 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
= 1334 127
imp 2281 89
all 2282
imp 2283 89
s 862
= 169 2285
imp 2286 89
all 2287
imp 2288 89
imp 2289 1514
all 2290
all 2291
* 127 862
s 2293
+ 2294 1
s 1442
* 2296 5
s 2297
= 2295 2298
imp 2299 89
all 2300
imp 2301 89
* 1 2298
+ 2303 2293
= 17 2304
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
imp 2302 2309
imp 2310 89
imp 2311 89
imp 2292 2312
imp 2313 89
imp 2314 89
imp 259 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 1202 1514
all 2324
all 2325
imp 2326 1318
imp 2327 89
imp 2328 89
imp 259 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2337 2217
imp 2323 2338
imp 2284 2339
imp 1908 2340
= 233 280
imp 2342 89
all 2343
imp 2344 89
= 1549 389
imp 2346 89
all 2347
imp 2348 89
s 1286
= 169 2350
imp 2351 89
all 2352
imp 2353 89
imp 2354 1630
all 2355
all 2356
s 1853
* 2358 5
s 2359
= 722 2360
imp 2361 89
all 2362
imp 2363 89
* 1 2360
+ 2365 127
= 17 2366
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 2364 2371
imp 2372 89
imp 2373 89
imp 2357 2374
imp 2375 89
imp 2376 89
imp 259 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 1497 1630
all 2386
all 2387
imp 2388 1533
imp 2389 89
imp 2390 89
imp 259 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2399 108
imp 2385 2400
imp 2349 2401
imp 2345 2402
all 2403
= 233 862
imp 2405 89
all 2406
imp 2407 89
= 1649 112
imp 2409 89
all 2410
imp 2411 89
s 1498
= 169 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 1721
all 2418
all 2419
s 2285
* 2421 5
s 2422
= 722 2423
imp 2424 89
all 2425
imp 2426 89
* 1 2423
+ 2428 127
= 17 2429
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
imp 2427 2434
imp 2435 89
imp 2436 89
imp 2420 2437
imp 2438 89
imp 2439 89
imp 259 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 1049 1721
all 2449
all 2450
imp 2451 1068
imp 2452 89
imp 2453 89
imp 259 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2462 108
imp 2448 2463
imp 2412 2464
imp 2408 2465
all 2466
all 2467
= 233 1286
imp 2469 89
all 2470
imp 2471 89
imp 1970 1221
imp 2473 89
imp 2474 89
imp 259 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 1049 1967
all 2484
all 2485
imp 2486 1068
imp 2487 89
imp 2488 89
imp 259 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 108
imp 2483 2498
imp 132 2499
imp 2472 2500
all 2501
all 2502
all 2503
spec 1271 389 1778
spec 2504 304 2505
spec 2468 17 2506
spec 2404 2227 2507
spec 2341 5 2508
spec 2121 389 2122
mp 2115 2510 2124
mp 1485 2511 1778
mp 1613 2509 2512
mp 1808 2513 1778
* 112 862
s 2515
+ 2516 1
= 2517 2298
imp 2518 89
all 2519
imp 2520 89
+ 2303 2515
= 17 2522
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
imp 2521 2527
imp 2528 89
imp 2529 89
imp 2292 2530
imp 2531 89
imp 2532 89
imp 259 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 1544 2541
imp 931 1630
all 2543
all 2544
* 112 1286
s 2546
+ 2547 1
= 2548 940
imp 2549 89
all 2550
imp 2551 89
+ 945 2546
= 17 2553
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 2552 2558
imp 2559 89
imp 2560 89
imp 2545 2561
imp 2562 89
imp 2563 89
imp 259 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 1770 2572
all 2573
spec 968 389 1778
spec 2574 112 2575
spec 2542 1 2576
mp 1329 2577 1778
mp 2280 2514 2578
mp 2242 2579 1778
mp 2207 2231 2580
intro 2581
mp 1338 1778 1778
intro 2583
intro 2584
mp 1340 1778 2585
intro 2586
dne 2587
mp 1338 2582 2588
intro 2589
mp 1333 1778 1778
intro 2591
intro 2592
mp 1340 1778 2593
intro 2594
dne 2595
mp 1333 2590 2596
intro 2597
mp 1341 1778 1778
intro 2599
intro 2600
mp 1343 1778 2601
intro 2602
dne 2603
mp 1341 2598 2604
intro 2605
mp 1329 1778 1778
intro 2607
intro 2608
mp 1343 1778 2609
intro 2610
dne 2611
mp 1329 2606 2612
intro 2613
mp 1344 2614 1778
mp 1814 1778 2615
intro 2616
gen 2617
mp 1346 2202 2618
intro 2619
dne 2620
intro 2621
intro 2622
intro 2623
intro 2624
intro 2625
gen 2626
gen 2627
gen 2628
gen 2629
gen 2630
mp 1373 2152 2631
intro 2632
= 435 5
imp 2634 89
all 2635
imp 2636 89
imp 192 121
imp 2637 2638
spec 383 5 1778
spec 2639 1 2640
= 1277 127
imp 2642 89
all 2643
imp 2644 89
imp 1497 1302
all 2646
all 2647
= 1334 1519
imp 2649 89
all 2650
imp 2651 89
+ 1524 389
= 17 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 2652 2658
imp 2659 89
imp 2660 89
imp 2648 2661
imp 2662 89
imp 2663 89
imp 259 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 1329 2637
imp 2672 2673
imp 2645 2674
= 1486 389
imp 2676 89
all 2677
imp 2678 89
imp 1849 1514
all 2680
all 2681
= 722 1855
imp 2683 89
all 2684
imp 2685 89
+ 1860 127
= 17 2687
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
imp 2686 2692
imp 2693 89
imp 2694 89
imp 2682 2695
imp 2696 89
imp 2697 89
imp 259 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 1544 380
imp 2706 2707
imp 2679 2708
all 2709
= 1602 112
imp 2711 89
all 2712
imp 2713 89
= 169 1498
imp 2715 89
all 2716
imp 2717 89
imp 2718 1630
all 2719
all 2720
* 2285 5
s 2722
= 722 2723
imp 2724 89
all 2725
imp 2726 89
* 1 2723
+ 2728 127
= 17 2729
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 2727 2734
imp 2735 89
imp 2736 89
imp 2721 2737
imp 2738 89
imp 2739 89
imp 259 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 1049 1630
all 2749
all 2750
imp 2751 1068
imp 2752 89
imp 2753 89
imp 259 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 380
imp 2748 2763
imp 2714 2764
all 2765
all 2766
imp 1724 1221
imp 2768 89
imp 2769 89
imp 259 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2462 380
imp 2778 2779
imp 132 2780
all 2781
all 2782
all 2783
spec 1253 127 1778
spec 2784 112 2785
spec 2767 17 2786
spec 2710 5 2787
spec 2675 1 2788
mp 132 2789 1778
mp 1232 2790 1778
mp 1246 2791 1778
mp 380 2641 2792
= 0 1
imp 2794 89
imp 369 2795
spec 189 0 1778
spec 2796 1 2797
imp 1329 369
mp 1263 2111 1778
spec 2110 17 2800
spec 2799 1 2801
mp 1246 2802 1778
mp 369 2798 2803
= 1 5
refl 1
law 2806
subst 2805 1 0 1778 2807
mp 2794 2804 2808
intro 2809
mp 192 2793 2810
intro 2811
intro 2812
intro 2813
intro 2814
gen 2815
gen 2816
gen 2817
gen 2818
gen 2819
mp 1272 2633 2820
intro 2821
imp 1045 369
all 2823
imp 1256 2824
all 2825
imp 1017 369
all 2827
ind 1256
imp 388 912
all 2830
all 2831
imp 2832 1006
imp 2833 89
imp 2834 89
imp 259 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2843 1018
spec 1020 5 1778
spec 2844 1 2845
mp 1017 2846 1778
subst 2805 1 51 2847 2807
spec 92 51 1778
subst 369 51 1 2848 2849
intro 2850
gen 2851
mp 2828 2829 2852
imp 1446 300
all 2854
all 2855
imp 2856 1466
imp 2857 89
imp 2858 89
imp 259 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 1205 1318
imp 2868 89
imp 2869 89
imp 259 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
* 1 127
= 5 2879
imp 2880 89
imp 2878 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2867 2886
imp 931 1137
all 2888
all 2889
imp 2890 1034
imp 2891 89
imp 2892 89
imp 259 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
= 5 2227
imp 2902 89
imp 1835 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2901 2908
all 2909
spec 1090 17 1778
spec 2910 5 2911
spec 2887 1 2912
mp 1045 2913 1778
= 1 17
mp 1081 1778 1778
intro 2916
intro 2917
mp 1083 1778 2918
intro 2919
dne 2920
refl 5
law 2922
subst 2915 5 1080 2921 2923
spec 433 1 1778
spec 432 112 2925
imp 2878 369
spec 2927 1 1778
mp 1079 1778 1778
intro 2929
intro 2930
mp 1083 1778 2931
intro 2932
dne 2933
mp 1079 2928 2934
mp 369 2926 2935
mp 529 2936 1778
subst 369 1080 5 2924 2937
mp 237 1778 2938
intro 2939
gen 2940
mp 1086 2914 2941
intro 2942
dne 2943
intro 2944
gen 2945
intro 2946
gen 2947
mp 2826 2853 2948
intro 2949
gen 2950
mp 1259 2822 2951
intro 2952
imp 1684 89
all 2954
imp 1770 89
all 2956
imp 2957 89
spec 973 389 1778
spec 2958 1 2959
* 127 1
= 2961 112
imp 2962 89
all 2963
imp 2964 89
* 389 1
= 2966 5
imp 2967 89
all 2968
imp 2969 89
imp 1517 2661
imp 2971 89
imp 2972 89
imp 259 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
* 260 112
s 2982
+ 2983 1
= 2984 1519
imp 2985 89
all 2986
imp 2987 89
+ 1524 2982
= 17 2989
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
imp 2988 2994
imp 2995 89
imp 2996 89
imp 1517 2997
imp 2998 89
imp 2999 89
imp 259 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
* 683 127
s 3009
+ 3010 1
= 3011 1855
imp 3012 89
all 3013
imp 3014 89
+ 1860 3009
= 17 3016
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
imp 3015 3021
imp 3022 89
imp 3023 89
imp 1852 3024
imp 3025 89
imp 3026 89
imp 259 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
* 127 5
= 3036 1
imp 1880 3037
imp 3035 3038
imp 2718 1721
all 3040
all 3041
imp 3042 2737
imp 3043 89
imp 3044 89
imp 259 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
= 305 2723
imp 3054 89
all 3055
imp 3056 89
+ 2728 112
= 17 3058
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 3057 3063
imp 3064 89
imp 3065 89
imp 3042 3066
imp 3067 89
imp 3068 89
imp 259 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 104
imp 3053 3078
all 3079
imp 2486 1104
imp 3081 89
imp 3082 89
imp 259 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 2497 104
imp 3091 3092
all 3093
all 3094
spec 1120 260 1778
spec 3095 127 3096
spec 3080 435 3097
spec 3039 17 3098
imp 676 1630
all 3100
all 3101
* 304 5
s 3103
= 3011 3104
imp 3105 89
all 3106
imp 3107 89
* 1 3104
+ 3109 3009
= 17 3110
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 3108 3115
imp 3116 89
imp 3117 89
imp 3102 3118
imp 3119 89
imp 3120 89
imp 259 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
+ 1498 683
= 169 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 1630
all 3135
all 3136
* 683 112
s 3138
+ 3139 1
+ 862 389
s 3141
* 3142 5
s 3143
= 3140 3144
imp 3145 89
all 3146
imp 3147 89
* 1 3144
+ 3149 3138
= 17 3150
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
imp 3148 3155
imp 3156 89
imp 3157 89
imp 3137 3158
imp 3159 89
imp 3160 89
imp 259 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 2762 3169
+ 1614 260
= 169 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 1721
all 3176
all 3177
* 280 112
s 3179
+ 3180 1
+ 1286 127
s 3182
* 3183 5
s 3184
= 3181 3185
imp 3186 89
all 3187
imp 3188 89
* 1 3185
+ 3190 3179
= 17 3191
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
imp 3189 3196
imp 3197 89
imp 3198 89
imp 3178 3199
imp 3200 89
imp 3201 89
imp 259 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 2016 3210
all 3211
= 1549 1855
imp 3213 89
all 3214
imp 3215 89
+ 1860 260
= 17 3217
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 3216 3222
imp 3223 89
imp 3224 89
imp 2682 3225
imp 3226 89
imp 3227 89
imp 259 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 2721 3066
imp 3237 89
imp 3238 89
imp 259 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 264 1967
all 3248
all 3249
imp 3250 322
imp 3251 89
imp 3252 89
imp 259 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
+ 1705 260
= 169 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 1967
all 3267
all 3268
+ 1498 127
s 3270
* 3271 5
s 3272
= 1162 3273
imp 3274 89
all 3275
imp 3276 89
* 1 3273
+ 3278 1160
= 17 3279
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 3277 3284
imp 3285 89
imp 3286 89
imp 3269 3287
imp 3288 89
imp 3289 89
imp 259 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3261 3298
all 3299
all 3300
imp 3247 3301
v n15
* 5 3303
s 3304
+ 3305 1
= 3306 286
imp 3307 89
all 3308
imp 3309 89
+ 291 3304
= 127 3311
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 3310 3316
imp 3317 89
imp 279 3318
imp 264 3319
all 3320
all 3321
imp 3322 322
imp 3323 89
imp 3324 89
imp 259 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 1156 3319
all 3334
all 3335
imp 3336 1180
imp 3337 89
imp 3338 89
imp 259 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3333 3347
all 3348
all 3349
imp 2016 3350
all 3351
spec 1197 260 1778
spec 3352 389 3353
spec 3302 112 3354
mp 3236 3355 1778
spec 3212 5 3356
spec 3170 1 3357
mp 1684 3358 1778
subst 3129 640 127 1778 3359
mp 3008 3099 3360
mp 2981 3361 1778
= 435 435
= 2961 3036
imp 3364 89
spec 3365 1 1778
refl 435
law 3367
mp 3363 3366 3368
intro 3369
subst 2970 435 17 3362 3370
mp 2965 1778 3371
intro 3372
gen 3373
mp 2955 2960 3374
intro 3375
dne 3376
mp 439 1778 3377
intro 3378
gen 3379
mp 131 1778 3380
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
mp 1254 2953 3391
intro 3392
+ 280 927
= 169 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 1137
all 3399
all 3400
+ 260 306
s 3402
* 3403 5
s 3404
= 1162 3405
imp 3406 89
all 3407
imp 3408 89
* 1 3405
+ 3410 1160
= 17 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 3409 3416
imp 3417 89
imp 3418 89
imp 3401 3419
imp 3420 89
imp 3421 89
imp 259 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 2901 3430
all 3431
imp 1193 3432
all 3433
imp 388 300
all 3435
all 3436
imp 3437 1006
imp 3438 89
imp 3439 89
imp 259 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
+ 683 0
= 169 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 300
all 3454
all 3455
* 127 112
s 3457
+ 3458 1
+ 389 0
s 3460
* 3461 5
s 3462
= 3459 3463
imp 3464 89
all 3465
imp 3466 89
* 1 3463
+ 3468 3457
= 17 3469
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
imp 3467 3474
imp 3475 89
imp 3476 89
imp 3456 3477
imp 3478 89
imp 3479 89
imp 259 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3448 3488
all 3489
ind 1193
+ 280 0
= 169 3492
imp 3493 89
all 3494
imp 3495 89
imp 3496 1137
all 3497
all 3498
+ 260 0
s 3500
* 3501 5
s 3502
= 305 3503
imp 3504 89
all 3505
imp 3506 89
* 1 3503
+ 3508 112
= 17 3509
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
imp 3507 3514
imp 3515 89
imp 3516 89
imp 3499 3517
imp 3518 89
imp 3519 89
imp 259 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
= 1 69
= 70 17
imp 388 1137
all 3531
all 3532
imp 3533 1006
imp 3534 89
imp 3535 89
imp 259 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3544 1018
spec 1020 112 1778
spec 3545 1 3546
mp 3448 3547 1778
subst 2805 1 51 3548 2807
spec 53 5 1778
subst 3530 51 1 3549 3550
refl 59
law 3552
subst 3529 59 5 3551 3553
imp 676 1137
all 3555
all 3556
= 1334 3104
imp 3558 89
all 3559
imp 3560 89
+ 3109 389
= 17 3562
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
imp 3561 3567
imp 3568 89
imp 3569 89
imp 3557 3570
imp 3571 89
imp 3572 89
imp 259 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
+ 17 0
+ 112 0
= 1 3583
add0 17
law 3585
refl 3582
law 3587
subst 3584 3582 17 3586 3588
subst 3581 17 3582 3589 1778
subst 3528 5 59 3554 3590
intro 3591
gen 3592
mp 3490 3491 3593
imp 1446 1302
all 3595
all 3596
imp 3597 1466
imp 3598 89
imp 3599 89
imp 259 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
* 1 260
= 5 3609
imp 3610 89
imp 2337 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3608 3616
imp 931 1514
all 3618
all 3619
imp 3620 1034
imp 3621 89
imp 3622 89
imp 259 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
* 1 683
= 5 3632
imp 3633 89
imp 2762 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3631 3639
all 3640
spec 1090 127 1778
spec 3641 5 3642
spec 3617 1 3643
mp 2901 3644 1778
+ 862 1442
= 169 3646
imp 3647 89
all 3648
imp 3649 89
imp 3650 1302
all 3651
all 3652
* 260 127
s 3654
+ 3655 1
+ 683 723
s 3657
* 3658 5
s 3659
= 3656 3660
imp 3661 89
all 3662
imp 3663 89
* 1 3660
+ 3665 3654
= 17 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3664 3671
imp 3672 89
imp 3673 89
imp 3653 3674
imp 3675 89
imp 3676 89
imp 259 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
+ 1286 1853
= 169 3686
imp 3687 89
all 3688
imp 3689 89
imp 3690 1514
all 3691
all 3692
s 3394
* 3694 5
s 3695
= 305 3696
imp 3697 89
all 3698
imp 3699 89
* 1 3696
+ 3701 112
= 17 3702
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 3700 3707
imp 3708 89
imp 3709 89
imp 3693 3710
imp 3711 89
imp 3712 89
imp 259 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
* 435 389
* 3036 260
= 3723 1
* 112 2227
* 127 975
= 3726 2961
subst 2915 5 2227 1778 2923
refl 3725
law 3729
subst 3727 2227 5 3728 3730
* 1 935
= 1 3726
= 3726 1
* 1080 389
* 338 1
* 5 2961
= 3736 3737
spec 86 1 1778
spec 85 112 3739
spec 3738 389 3740
= 3723 3609
= 2961 2879
spec 66 112 1778
spec 3743 1 3744
refl 3722
law 3746
subst 3742 435 1080 3745 3747
= 1 3723
* 3036 1
* 127 59
= 3750 3751
* 389 5
* 3753 1
* 389 59
= 3754 3755
all 3756
spec 86 112 1778
spec 3757 1 3758
spec 3752 389 3759
subst 3749 3722 3725 3760 3747
subst 3734 3722 3735 3748 3761
subst 3734 3735 3732 3741 3762
subst 3733 3725 3732 3763 3730
subst 3724 3735 3732 3741 3748
subst 3724 3732 3725 3764 3765
subst 3724 3725 148 3731 3766
imp 676 1514
all 3768
all 3769
* 3009 862
s 3771
+ 3772 1
= 3773 3104
imp 3774 89
all 3775
imp 3776 89
+ 3109 3771
= 17 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
imp 3777 3783
imp 3784 89
imp 3785 89
imp 3770 3786
imp 3787 89
imp 3788 89
imp 259 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
s 133
+ 127 168
+ 389 112
s 3800
= 3801 1
+ 17 127
+ 51 3803
+ 389 304
= 1 3805
= 3805 1
+ 51 17
+ 127 3808
+ 51 112
+ 389 3810
= 3811 1
+ 51 133
+ 51 3800
= 3814 233
+ 1 389
= 1277 3816
spec 15 127 1778
spec 3817 17 3818
refl 3813
law 3820
subst 3815 133 3803 3819 3821
+ 389 233
+ 51 1277
= 3823 3824
+ 260 8
+ 5 1486
= 3826 3827
all 3828
spec 34 127 1778
spec 3829 51 3830
spec 3825 17 3831
subst 3812 3813 3804 3822 3832
= 3805 1277
= 304 1
+ 17 51
+ 1 112
= 113 3837
spec 15 17 1778
spec 3838 51 3839
+ 112 51
= 1 3841
= 3841 1
s 3582
s 3583
= 3845 193
refl 3844
law 3847
subst 3846 3582 17 3586 3848
addS 17 0
law 3850
subst 3843 3844 168 3849 3851
refl 3836
law 3853
subst 3842 3836 168 3852 3854
subst 3835 3836 3808 3840 3855
refl 3799
law 3857
subst 3834 168 3808 3856 3858
subst 3807 3809 3804 3833 3859
subst 3806 3799 3804 3860 3858
+ 3803 51
+ 112 389
+ 3863 51
= 3864 1
+ 51 127
+ 17 3866
+ 112 233
+ 51 113
= 3868 3869
+ 127 8
+ 5 128
= 3871 3872
all 3873
spec 34 17 1778
spec 3874 51 3875
spec 3870 127 3876
+ 127 51
+ 17 3878
+ 389 51
+ 112 3880
= 3881 113
spec 3817 51 3818
refl 3879
law 3884
subst 3882 3878 3866 3883 3885
+ 3863 1
+ 112 1277
= 3887 3888
+ 127 5
+ 3890 1
= 3891 3871
all 3892
spec 23 17 1778
spec 3893 127 3894
spec 3889 51 3895
subst 3865 3879 3867 3886 3896
subst 3865 3867 3804 3877 3897
s 3803
= 1 3864
+ 3803 0
s 3901
+ 3863 0
s 3903
= 3904 193
add0 3803
law 3906
refl 3902
law 3908
subst 3905 3901 3803 3907 3909
addS 3803 0
law 3911
subst 3865 3902 3899 3910 3912
refl 3862
law 3914
subst 3900 3862 3899 3913 3915
= 3801 193
refl 3798
law 3918
subst 3917 133 3803 3819 3919
subst 3802 3899 3862 3916 3920
subst 3802 3862 3804 3898 3921
subst 3802 3804 3799 3861 3922
+ 862 683
= 169 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 1302
all 3929
all 3930
+ 683 389
s 3932
* 3933 5
s 3934
= 2984 3935
imp 3936 89
all 3937
imp 3938 89
* 1 3935
+ 3940 2982
= 17 3941
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
imp 3939 3946
imp 3947 89
imp 3948 89
imp 3931 3949
imp 3950 89
imp 3951 89
imp 259 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
+ 1286 280
= 169 3961
imp 3962 89
all 3963
imp 3964 89
imp 3965 1514
all 3966
all 3967
s 1152
* 3969 5
s 3970
= 305 3971
imp 3972 89
all 3973
imp 3974 89
* 1 3971
+ 3976 112
= 17 3977
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
imp 3975 3982
imp 3983 89
imp 3984 89
imp 3968 3985
imp 3986 89
imp 3987 89
imp 259 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
s 3961
= 169 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 1514
all 4002
all 4003
s 3969
* 4005 5
s 4006
= 2517 4007
imp 4008 89
all 4009
imp 4010 89
* 1 4007
+ 4012 2515
= 17 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4011 4018
imp 4019 89
imp 4020 89
imp 4004 4021
imp 4022 89
imp 4023 89
imp 259 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 3996 4032
spec 2574 133 2575
spec 4033 435 4034
= 3140 3971
imp 4036 89
all 4037
imp 4038 89
+ 3976 3138
= 17 4040
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
imp 4039 4045
imp 4046 89
imp 4047 89
imp 3968 4048
imp 4049 89
imp 4050 89
imp 259 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 2337 4059
spec 4060 1 1778
mp 1835 4061 1778
mp 3960 4035 4062
subst 3797 3798 3799 3923 4063
subst 3721 3722 148 3767 4064
intro 4065
mp 2902 1778 1778
intro 4067
intro 4068
mp 2904 1778 4069
intro 4070
dne 4071
mp 2902 4066 4072
intro 4073
mp 1835 1778 1778
intro 4075
intro 4076
mp 2904 1778 4077
intro 4078
dne 4079
mp 1835 4074 4080
intro 4081
mp 2905 4082 1778
mp 3685 1778 4083
intro 4084
gen 4085
mp 2907 3645 4086
intro 4087
dne 4088
intro 4089
gen 4090
intro 4091
gen 4092
mp 3434 3594 4093
intro 4094
gen 4095
gen 4096
gen 4097
mp 1198 3393 4098
intro 4099
= 722 1452
imp 4101 89
all 4102
imp 4103 89
+ 1457 127
= 17 4105
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
imp 4104 4110
imp 4111 89
imp 4112 89
imp 2856 4113
imp 4114 89
imp 4115 89
imp 259 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 2867 104
imp 4124 4125
all 4126
all 4127
imp 1119 4128
all 4129
= 722 246
imp 4131 89
all 4132
imp 4133 89
+ 251 127
= 17 4135
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
imp 4134 4140
imp 4141 89
imp 4142 89
imp 2832 4143
imp 4144 89
imp 4145 89
imp 259 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 2843 104
imp 4154 4155
all 4156
all 4157
ind 1119
= 17 1
imp 3448 1018
spec 1020 17 1778
spec 4161 1 4162
mp 2843 4163 1778
subst 2805 1 51 4164 2807
spec 4161 5 4162
mp 4154 4166 1778
subst 4160 51 1 4165 4167
intro 4168
intro 4169
gen 4170
gen 4171
mp 4158 4159 4172
= 17 2879
imp 4174 89
imp 2878 4175
imp 4176 89
imp 4177 89
all 4178
imp 2246 1137
all 4180
all 4181
= 305 2255
imp 4183 89
all 4184
imp 4185 89
+ 2260 112
= 17 4187
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
imp 4186 4192
imp 4193 89
imp 4194 89
imp 4182 4195
imp 4196 89
imp 4197 89
imp 259 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 2648 1533
imp 4207 89
imp 4208 89
imp 259 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 2903
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4206 4222
imp 931 1302
all 4224
all 4225
imp 4226 1034
imp 4227 89
imp 4228 89
imp 259 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 1049 1514
all 4238
all 4239
imp 4240 1068
imp 4241 89
imp 4242 89
imp 259 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4251 3611
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4237 4256
all 4257
spec 1090 112 1778
spec 4258 17 4259
spec 4223 5 4260
mp 4124 4261 1778
= 17 2227
imp 4263 89
imp 4217 4264
imp 4265 89
imp 4266 89
all 4267
= 722 2255
imp 4269 89
all 4270
imp 4271 89
+ 2260 127
= 17 4273
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
imp 4272 4278
imp 4279 89
imp 4280 89
imp 4182 4281
imp 4282 89
imp 4283 89
imp 259 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 2289 1302
all 4293
all 4294
= 305 2298
imp 4296 89
all 4297
imp 4298 89
+ 2303 112
= 17 4300
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
imp 4299 4305
imp 4306 89
imp 4307 89
imp 4295 4308
imp 4309 89
imp 4310 89
imp 259 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 2682 1869
imp 4320 89
imp 4321 89
imp 259 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4330 3611
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4319 4335
spec 3641 112 3642
spec 4336 5 4337
mp 4292 4338 1778
= 112 17
= 127 1
* 17 260
= 4342 1
= 1 112
mp 4263 1778 1778
intro 4345
intro 4346
mp 4265 1778 4347
intro 4348
dne 4349
refl 17
law 4351
subst 4344 17 2227 4350 4352
= 4342 3609
= 722 1519
imp 4355 89
all 4356
imp 4357 89
+ 1524 127
= 17 4359
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
imp 4358 4364
imp 4365 89
imp 4366 89
imp 2648 4367
imp 4368 89
imp 4369 89
imp 259 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
= 1334 1855
imp 4379 89
all 4380
imp 4381 89
+ 1860 389
= 17 4383
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
imp 4382 4388
imp 4389 89
imp 4390 89
imp 2682 4391
imp 4392 89
imp 4393 89
imp 259 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4330 4160
imp 4402 4403
imp 3247 104
imp 2748 4405
all 4406
spec 4407 5 1778
spec 4404 1 4408
= 112 390
imp 4410 89
imp 4378 4411
mp 4378 1778 1778
intro 4413
intro 4414
mp 4412 1778 4415
intro 4416
dne 4417
mp 4378 4409 4418
mp 4217 1778 1778
intro 4420
intro 4421
mp 4265 1778 4422
intro 4423
dne 4424
mp 4217 4419 4425
refl 390
law 4427
subst 4354 5 1 4426 4428
subst 4343 2227 17 4353 4429
mp 4410 1778 1778
intro 4431
intro 4432
mp 4412 1778 4433
intro 4434
dne 4435
subst 4341 390 17 4430 4436
mp 4340 1778 4437
intro 4438
gen 4439
mp 4268 4339 4440
intro 4441
dne 4442
mp 37 1778 4443
intro 4444
gen 4445
mp 4179 4262 4446
intro 4447
dne 4448
intro 4449
intro 4450
gen 4451
gen 4452
intro 4453
gen 4454
mp 4130 4173 4455
gen 4456
mp 1121 4100 4457
intro 4458
imp 4179 89
= 112 2227
imp 4461 89
imp 4217 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
* 723 17
s 4468
= 7 4469
imp 4470 89
all 4471
imp 4472 89
* 1 4469
+ 4474 5
= 112 4475
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
imp 4473 4480
imp 4481 89
imp 4482 89
all 4483
= 389 272
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
imp 270 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
all 4494
spec 505 5 1778
spec 4495 1 4496
spec 503 112 4497
= 127 3609
imp 4499 89
imp 4330 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
spec 4503 1 1778
= 127 252
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
imp 250 4511
imp 4512 89
= 260 272
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
imp 270 4518
imp 4519 89
= 260 1129
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
imp 1128 4525
imp 4526 89
imp 4520 4527
imp 1202 4528
all 4529
all 4530
= 169 1207
imp 4532 89
all 4533
imp 4534 89
+ 1212 17
= 127 4536
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
imp 4535 4541
imp 4542 89
imp 4543 89
imp 4531 4544
imp 4545 89
imp 4546 89
imp 4513 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
spec 4215 17 1778
* 51 17
s 4554
= 228 4555
imp 4556 89
all 4557
imp 4558 89
* 1 4555
+ 4560 51
= 112 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 4559 4566
imp 4567 89
* 284 127
s 4569
= 283 4570
imp 4571 89
all 4572
imp 4573 89
* 1 4570
+ 4575 281
= 389 4576
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 4574 4581
imp 4582 89
imp 886 4583
imp 1049 4584
all 4585
all 4586
imp 4587 4483
imp 4588 89
imp 4589 89
imp 4568 4590
imp 4591 89
spec 4550 5 1778
mp 4568 1778 1778
= 305 1853
imp 4595 89
all 4596
imp 4597 89
= 7 549
imp 4599 89
all 4600
imp 4601 89
* 1 549
+ 4603 5
= 260 4604
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 4602 4609
imp 4610 89
s 304
* 4612 389
s 4613
= 1124 4614
imp 4615 89
all 4616
imp 4617 89
* 1 4614
+ 4619 1122
= 260 4620
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
imp 4618 4625
imp 4626 89
imp 4611 4627
imp 4598 4628
* 284 260
s 4630
= 1289 4631
imp 4632 89
all 4633
imp 4634 89
* 1 4631
+ 4636 1287
= 683 4637
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 4635 4642
imp 4643 89
imp 692 4644
imp 2289 4645
all 4646
spec 4647 5 1778
spec 4629 1 4648
= 1602 1442
imp 4650 89
all 4651
imp 4652 89
= 305 280
imp 4654 89
all 4655
imp 4656 89
= 1699 5
imp 4658 89
all 4659
imp 4660 89
= 305 5
imp 4662 89
all 4663
imp 4664 89
imp 4661 4665
imp 4657 4666
imp 108 1363
imp 1574 4668
all 4669
spec 125 6 1778
spec 4670 260 4671
spec 4667 927 4672
mp 1049 4673 1778
spec 102 260 1778
mp 4653 4674 4675
mp 1446 4649 4676
mp 886 4677 1778
intro 4678
intro 4679
gen 4680
gen 4681
mp 4587 1778 4682
mp 4482 4683 1778
intro 4684
mp 4589 4594 4685
intro 4686
mp 4592 4593 4687
intro 4688
mp 4552 4553 4689
intro 4690
mp 4217 1778 4691
* 1450 17
s 4693
= 977 4694
imp 4695 89
all 4696
imp 4697 89
* 1 4694
+ 4699 975
= 112 4700
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 4698 4705
imp 4706 89
= 722 4694
imp 4708 89
all 4709
imp 4710 89
+ 4699 127
= 112 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 4711 4717
imp 4718 89
* 2253 112
s 4720
= 1334 4721
imp 4722 89
all 4723
imp 4724 89
* 1 4721
+ 4726 389
= 127 4727
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
imp 4725 4732
imp 4733 89
= 7 4721
imp 4735 89
all 4736
imp 4737 89
+ 4726 5
= 127 4739
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
imp 4738 4744
imp 4745 89
imp 4746 4341
imp 4734 4747
* 2296 127
s 4749
= 169 4750
imp 4751 89
all 4752
imp 4753 89
* 1 4750
+ 4755 17
= 389 4756
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
imp 4754 4761
imp 4762 89
= 7 4750
imp 4764 89
all 4765
imp 4766 89
+ 4755 5
= 389 4768
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 4767 4773
imp 4774 89
imp 4775 104
imp 4763 4776
all 4777
= 169 549
imp 4779 89
all 4780
imp 4781 89
+ 4603 17
= 260 4783
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
imp 4782 4788
imp 4789 89
imp 4611 104
imp 4790 4791
all 4792
all 4793
= 683 627
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 625 4799
imp 4800 89
= 683 776
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 775 4806
imp 4807 89
imp 4808 104
imp 4801 4809
all 4810
all 4811
all 4812
spec 789 17 1778
spec 4813 5 4814
spec 4794 306 4815
spec 4778 112 4816
spec 4748 2227 4817
mp 4719 4818 1778
= 1334 723
imp 4820 89
all 4821
imp 4822 89
= 1549 927
imp 4824 89
all 4825
imp 4826 89
* 927 112
s 4828
= 7 4829
imp 4830 89
all 4831
imp 4832 89
* 1 4829
+ 4834 5
= 127 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
imp 4833 4840
imp 4841 89
= 899 4721
imp 4843 89
all 4844
imp 4845 89
+ 4726 897
= 127 4847
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
imp 4846 4852
imp 4853 89
imp 4842 4854
imp 4827 4855
imp 1446 4584
all 4857
spec 4858 127 1778
spec 4856 1 4859
spec 92 306 1778
mp 4823 4860 4861
mp 4482 4862 1778
mp 4707 4819 4863
mp 4461 4692 4864
intro 4865
mp 4464 4506 4866
intro 4867
mp 4505 1778 4868
intro 4869
gen 4870
mp 4484 4498 4871
intro 4872
dne 4873
intro 4874
mp 1033 1778 1778
intro 4876
intro 4877
mp 1035 1778 4878
intro 4879
dne 4880
mp 1033 4875 4881
intro 4882
mp 934 1778 1778
intro 4884
intro 4885
mp 1035 1778 4886
intro 4887
dne 4888
mp 934 4883 4889
intro 4890
mp 1036 1778 1778
intro 4892
intro 4893
mp 1038 1778 4894
intro 4895
dne 4896
mp 1036 4891 4897
intro 4898
mp 259 1778 1778
intro 4900
intro 4901
mp 1038 1778 4902
intro 4903
dne 4904
mp 259 4899 4905
intro 4906
mp 1039 4907 1778
mp 4467 1778 4908
intro 4909
gen 4910
mp 1041 1778 4911
intro 4912
dne 4913
mp 4460 1778 4914
intro 4915
gen 4916
mp 1044 1778 4917
intro 4918
dne 4919
intro 4920
gen 4921
gen 4922
gen 4923
mp 1091 4459 4924
intro 4925
= 5 51
= 17 51
= 722 4555
imp 4929 89
all 4930
imp 4931 89
+ 4560 127
= 112 4933
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
imp 4932 4938
imp 4939 89
= 7 4555
imp 4941 89
all 4942
imp 4943 89
+ 4560 5
= 112 4945
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
imp 4944 4950
imp 4951 89
= 112 1
imp 4952 4953
imp 4940 4954
* 51 112
s 4956
= 169 4957
imp 4958 89
all 4959
imp 4960 89
* 1 4957
+ 4962 17
= 127 4963
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
imp 4961 4968
imp 4969 89
= 7 4957
imp 4971 89
all 4972
imp 4973 89
+ 4962 5
= 127 4975
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 4974 4980
imp 4981 89
imp 4982 104
imp 4970 4983
all 4984
= 260 627
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
imp 625 4990
imp 4991 89
= 260 776
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
imp 775 4997
imp 4998 89
imp 4999 104
imp 4992 5000
all 5001
all 5002
all 5003
spec 789 5 1778
spec 5004 1 5005
spec 787 0 5006
spec 4985 17 5007
spec 4955 51 5008
mp 1005 5009 1778
mp 259 5010 1778
intro 5011
mp 1005 1778 1778
intro 5013
intro 5014
mp 1007 1778 5015
intro 5016
dne 5017
mp 1005 5012 5018
intro 5019
mp 993 1778 1778
intro 5021
intro 5022
mp 1007 1778 5023
intro 5024
dne 5025
mp 993 5020 5026
intro 5027
mp 1008 1778 1778
intro 5029
intro 5030
mp 1010 1778 5031
intro 5032
dne 5033
mp 1008 5028 5034
intro 5035
mp 1010 1778 4902
intro 5037
dne 5038
mp 259 5036 5039
intro 5040
mp 1011 5041 1778
mp 4928 1778 5042
intro 5043
gen 5044
mp 1013 1778 5045
intro 5046
dne 5047
mp 4927 1778 5048
intro 5049
gen 5050
mp 1016 1778 5051
intro 5052
dne 5053
intro 5054
gen 5055
gen 5056
mp 1021 4926 5057
intro 5058
imp 1045 89
all 5060
imp 5061 89
imp 972 5062
all 5063
imp 1017 89
all 5065
imp 5066 89
ind 972
spec 5065 51 1778
spec 420 1 1778
mp 420 5069 5070
intro 5071
mp 5067 5068 5072
imp 2867 89
all 5074
imp 5075 89
* 1 17
spec 5074 5077 1778
* 112 260
s 5079
+ 5080 1
= 5081 1452
imp 5082 89
all 5083
imp 5084 89
+ 1457 5079
= 17 5086
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
imp 5085 5091
imp 5092 89
imp 5093 89
imp 2856 5094
imp 5095 89
imp 5096 89
imp 259 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 1079 5105
* 112 683
s 5107
+ 5108 1
= 5109 940
imp 5110 89
all 5111
imp 5112 89
+ 945 5107
= 17 5114
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
imp 5113 5119
imp 5120 89
imp 5121 89
imp 2890 5122
imp 5123 89
imp 5124 89
imp 259 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 1151 5133
all 5134
spec 968 17 1778
spec 5135 5 5136
spec 5106 1 5137
mp 926 5138 1778
mp 965 5078 5139
intro 5140
mp 5076 1778 5141
intro 5142
gen 5143
mp 971 1778 5144
intro 5145
dne 5146
intro 5147
gen 5148
mp 5064 5073 5149
gen 5150
mp 974 5059 5151
intro 5152
* 127 260
s 5154
+ 5155 1
= 5156 1452
imp 5157 89
all 5158
imp 5159 89
+ 1457 5154
= 17 5161
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
imp 5160 5166
imp 5167 89
imp 5168 89
imp 2856 5169
imp 5170 89
imp 5171 89
imp 259 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
* 389 683
s 5181
+ 5182 1
= 5183 2255
imp 5184 89
all 5185
imp 5186 89
+ 2260 5181
= 17 5188
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
imp 5187 5193
imp 5194 89
imp 5195 89
imp 4182 5196
imp 5197 89
imp 5198 89
imp 259 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
= 7 546
imp 5208 89
all 5209
imp 5210 89
* 1 546
+ 5212 5
= 260 5213
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
imp 5211 5218
imp 5219 89
imp 5220 279
imp 2246 5221
all 5222
all 5223
imp 5224 89
imp 5195 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 692 279
imp 2289 5233
all 5234
all 5235
imp 5236 89
imp 4307 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
* 17 127
= 862 831
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
imp 829 5251
imp 5252 89
imp 5253 279
imp 264 5254
all 5255
all 5256
imp 5257 89
imp 321 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
all 5266
all 5267
spec 854 5 1778
spec 5268 1 5269
spec 852 304 5270
spec 5245 5246 5271
* 260 280
s 5273
+ 5274 1
= 5275 2298
imp 5276 89
all 5277
imp 5278 89
+ 2303 5273
= 17 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5279 5285
imp 5286 89
imp 5287 89
imp 4295 5288
imp 5289 89
imp 5290 89
imp 259 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 2354 1514
all 5300
all 5301
* 683 862
s 5303
+ 5304 1
= 5305 2360
imp 5306 89
all 5307
imp 5308 89
+ 2365 5303
= 17 5310
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
imp 5309 5315
imp 5316 89
imp 5317 89
imp 5302 5318
imp 5319 89
imp 5320 89
imp 259 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
= 112 252
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
imp 250 5334
imp 5335 89
= 389 1294
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
imp 1293 5341
imp 5342 89
imp 4491 5343
imp 2289 5344
all 5345
all 5346
= 112 5280
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 5279 5352
imp 5353 89
imp 5354 89
imp 5347 5355
imp 5356 89
imp 5357 89
imp 5336 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
spec 5327 5 1778
spec 5361 1 1778
= 228 4957
imp 5366 89
all 5367
imp 5368 89
+ 4962 51
= 127 5370
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 5369 5375
imp 5376 89
= 233 927
imp 5378 89
all 5379
imp 5380 89
= 233 1442
imp 5382 89
all 5383
imp 5384 89
* 51 127
s 5386
= 7 5387
imp 5388 89
all 5389
imp 5390 89
* 1 5387
+ 5392 5
= 389 5393
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 5391 5398
imp 5399 89
imp 5400 4952
imp 5385 5401
spec 5223 0 1778
spec 5402 51 5403
spec 425 389 1778
mp 5381 5404 5405
mp 5377 5406 1778
mp 259 1778 5407
= 5 683
imp 5409 89
* 284 389
s 5411
= 1124 5412
imp 5413 89
all 5414
imp 5415 89
* 1 5412
+ 5417 1122
= 260 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5416 5423
imp 5424 89
+ 284 1
= 5426 1853
imp 5427 89
all 5428
imp 5429 89
+ 4612 1
= 5431 2285
imp 5432 89
all 5433
imp 5434 89
* 4612 260
s 5436
= 7 5437
imp 5438 89
all 5439
imp 5440 89
* 1 5437
+ 5442 5
= 683 5443
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
imp 5441 5448
imp 5449 89
* 4612 127
s 5451
= 7 5452
imp 5453 89
all 5454
imp 5455 89
* 1 5452
+ 5457 5
= 389 5458
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
imp 5456 5463
imp 5464 89
imp 5450 5465
imp 5435 5466
* 1 280
imp 838 5220
imp 2354 5469
all 5470
spec 5471 6 1778
spec 5467 5468 5472
= 5431 6
imp 5474 89
all 5475
imp 5476 89
imp 4665 5477
spec 175 6 1778
spec 5478 683 5479
mp 1202 5480 1778
mp 5430 5473 5481
= 305 862
imp 5483 89
all 5484
imp 5485 89
* 304 260
s 5487
= 7 5488
imp 5489 89
all 5490
imp 5491 89
* 1 5488
+ 5493 5
= 683 5494
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
imp 5492 5499
imp 5500 89
= 1289 5437
imp 5502 89
all 5503
imp 5504 89
+ 5442 1287
= 683 5506
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
imp 5505 5511
imp 5512 89
imp 5501 5513
imp 5486 5514
* 284 683
s 5516
= 1501 5517
imp 5518 89
all 5519
imp 5520 89
* 1 5517
+ 5522 1499
= 280 5523
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
imp 5521 5528
imp 5529 89
imp 838 5530
imp 1849 5531
all 5532
spec 5533 5 1778
spec 5515 1 5534
mp 1202 5535 1778
all 5471
imp 2417 872
all 5538
all 5539
= 305 2285
imp 5541 89
all 5542
imp 5543 89
imp 783 5501
imp 5544 5545
imp 5540 5546
s 1614
= 169 5548
imp 5549 89
all 5550
imp 5551 89
* 168 862
s 5553
= 7 5554
imp 5555 89
all 5556
imp 5557 89
* 1 5554
+ 5559 5
= 1286 5560
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
imp 5558 5565
imp 5566 89
imp 5567 838
imp 5552 5568
all 5569
all 5570
imp 5220 838
imp 2354 5572
imp 5571 5573
all 5574
* 168 1286
s 5576
= 7 5577
imp 5578 89
all 5579
imp 5580 89
* 1 5577
+ 5582 5
= 1498 5583
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
imp 5581 5588
imp 5589 89
imp 5590 871
imp 676 5591
all 5592
all 5593
imp 692 871
imp 879 5595
imp 5594 5596
all 5597
all 5598
* 168 1498
s 5600
= 7 5601
imp 5602 89
all 5603
imp 5604 89
* 1 5601
+ 5606 5
= 1614 5607
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
imp 5605 5612
imp 5613 89
= 1286 685
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 682 5619
imp 5620 89
imp 5614 5621
imp 676 5622
all 5623
all 5624
= 280 802
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
imp 800 5630
imp 5631 89
imp 5632 5567
imp 879 5633
imp 5625 5634
all 5635
all 5636
all 5637
* 168 1614
s 5639
= 7 5640
imp 5641 89
all 5642
imp 5643 89
* 1 5640
+ 5645 5
= 1705 5646
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
imp 5644 5651
imp 5652 89
imp 5653 692
imp 676 5654
all 5655
all 5656
imp 886 5590
imp 879 5658
imp 5657 5659
all 5660
all 5661
all 5662
all 5663
= 1951 864
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 861 5669
imp 5670 89
imp 5671 692
imp 676 5672
all 5673
all 5674
= 1614 685
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 682 5680
imp 5681 89
imp 886 5682
imp 879 5683
imp 5675 5684
all 5685
all 5686
all 5687
all 5688
all 5689
spec 895 389 1778
spec 5690 127 5691
spec 5664 112 5692
spec 5638 17 5693
spec 5599 1442 5694
spec 5575 5 5695
spec 5547 1 5696
mp 5537 5697 1778
mp 2246 5698 1778
mp 279 5699 1778
mp 5220 5536 5700
mp 5425 5482 5701
intro 5702
= 25 280
imp 5704 89
all 5705
imp 5706 89
imp 4160 89
imp 5708 4665
imp 121 5709
spec 210 5 1778
spec 5710 683 5711
= 305 6
imp 5713 89
all 5714
imp 5715 89
imp 5716 121
spec 449 5 1778
spec 5717 683 5718
mp 2246 5719 1778
mp 5707 5712 5720
mp 5410 5721 1778
mp 1202 5703 5722
mp 1136 1778 5723
intro 5724
* 17 1286
s 5726
+ 5727 1
s 6
* 5729 127
s 5730
= 5728 5731
imp 5732 89
all 5733
imp 5734 89
* 1 5731
+ 5736 5726
= 389 5737
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 5735 5742
imp 5743 89
subst 2915 5 683 1778 2923
* 2421 127
s 5746
= 1289 5747
imp 5748 89
all 5749
imp 5750 89
* 1 5747
+ 5752 1287
= 389 5753
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
imp 5751 5758
imp 5759 89
* 1853 112
s 5761
= 7 5762
imp 5763 89
all 5764
imp 5765 89
* 1 5762
+ 5767 5
= 127 5768
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
imp 5766 5773
imp 5774 89
= 1649 5762
imp 5776 89
all 5777
imp 5778 89
+ 5767 683
= 127 5780
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
imp 5779 5785
imp 5786 89
* 2285 127
s 5788
= 1913 5789
imp 5790 89
all 5791
imp 5792 89
* 1 5789
+ 5794 280
= 389 5795
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
imp 5793 5800
imp 5801 89
= 7 5789
imp 5803 89
all 5804
imp 5805 89
+ 5794 5
= 389 5807
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
imp 5806 5812
imp 5813 89
= 683 1
imp 5814 5815
imp 5802 5816
* 2350 389
s 5818
= 169 5819
imp 5820 89
all 5821
imp 5822 89
* 1 5819
+ 5824 17
= 260 5825
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
imp 5823 5830
imp 5831 89
= 7 5819
imp 5833 89
all 5834
imp 5835 89
+ 5824 5
= 260 5837
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
imp 5836 5842
imp 5843 89
imp 5844 104
imp 5832 5845
all 5846
= 169 5488
imp 5848 89
all 5849
imp 5850 89
+ 5493 17
= 683 5852
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
imp 5851 5857
imp 5858 89
imp 5501 104
imp 5859 5860
all 5861
all 5862
= 280 627
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
imp 625 5868
imp 5869 89
= 280 776
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
imp 775 5875
imp 5876 89
imp 5877 104
imp 5870 5878
all 5879
all 5880
all 5881
spec 789 112 1778
spec 5882 17 5883
spec 5863 683 5884
spec 5847 260 5885
spec 5817 1 5886
* 1853 389
s 5888
= 1649 5889
imp 5890 89
all 5891
imp 5892 89
* 1 5889
+ 5894 683
= 260 5895
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 5893 5900
imp 5901 89
= 1913 1853
imp 5903 89
all 5904
imp 5905 89
+ 2285 1
= 5907 2285
imp 5908 89
all 5909
imp 5910 89
* 2285 260
s 5912
= 7 5913
imp 5914 89
all 5915
imp 5916 89
* 1 5913
+ 5918 5
= 683 5919
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
imp 5917 5924
imp 5925 89
imp 5926 5814
imp 5911 5927
spec 5471 683 1778
spec 5928 260 5929
spec 92 1442 1778
mp 5906 5930 5931
mp 5902 5932 1778
mp 5787 5887 5933
= 169 590
imp 5935 89
all 5936
imp 5937 89
* 1 590
+ 5939 17
= 389 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 5938 5945
imp 5946 89
subst 5947 5 683 1778 1778
mp 5775 5934 5948
subst 5760 260 1 5949 1778
subst 5744 683 5 5745 5950
mp 1136 1778 5951
intro 5952
mp 5410 5725 5953
intro 5954
dne 5955
intro 5956
intro 5957
gen 5958
gen 5959
mp 4182 1778 5960
mp 5195 5961 1778
intro 5962
mp 5198 5408 5963
intro 5964
mp 5201 5365 5965
intro 5966
mp 5363 5364 5967
intro 5968
intro 5969
mp 5224 1778 1778
intro 5971
intro 5972
mp 5226 1778 5973
intro 5974
dne 5975
mp 5224 5970 5976
intro 5977
mp 5195 1778 1778
intro 5979
intro 5980
mp 5226 1778 5981
intro 5982
dne 5983
mp 5195 5978 5984
intro 5985
mp 5227 5986 1778
mp 5329 1778 5987
intro 5988
gen 5989
mp 5229 1778 5990
intro 5991
dne 5992
mp 5299 1778 5993
intro 5994
gen 5995
mp 5232 5272 5996
intro 5997
dne 5998
intro 5999
mp 321 1778 1778
intro 6001
intro 6002
mp 916 1778 6003
intro 6004
dne 6005
mp 321 6000 6006
intro 6007
mp 915 1778 1778
intro 6009
intro 6010
mp 916 1778 6011
intro 6012
dne 6013
mp 915 6008 6014
intro 6015
mp 917 1778 1778
intro 6017
intro 6018
mp 919 1778 6019
intro 6020
dne 6021
mp 917 6016 6022
intro 6023
mp 919 1778 4902
intro 6025
dne 6026
mp 259 6024 6027
intro 6028
mp 920 6029 1778
mp 5207 1778 6030
intro 6031
gen 6032
mp 922 1778 6033
intro 6034
dne 6035
mp 5180 1778 6036
intro 6037
gen 6038
mp 925 1778 6039
intro 6040
dne 6041
intro 6042
gen 6043
gen 6044
gen 6045
mp 969 5153 6046
intro 6047
* 304 683
s 6049
= 7 6050
imp 6051 89
all 6052
imp 6053 89
* 1 6050
+ 6055 5
= 280 6056
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
imp 6054 6061
imp 6062 89
imp 6063 89
all 6064
imp 871 89
all 6066
imp 6067 89
= 1286 272
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
imp 270 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
all 6078
spec 505 260 1778
spec 6079 389 6080
spec 6068 5 6081
= 169 6050
imp 6083 89
all 6084
imp 6085 89
+ 6055 17
= 280 6087
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
imp 6086 6092
imp 6093 89
* 306 280
s 6095
= 7 6096
imp 6097 89
all 6098
imp 6099 89
* 1 6096
+ 6101 5
= 862 6102
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
imp 6100 6107
imp 6108 89
* 306 260
s 6110
= 169 6111
imp 6112 89
all 6113
imp 6114 89
* 1 6111
+ 6116 17
= 683 6117
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
imp 6115 6122
imp 6123 89
= 7 6111
imp 6125 89
all 6126
imp 6127 89
+ 6116 5
= 683 6129
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
imp 6128 6134
imp 6135 89
imp 6136 104
imp 6124 6137
* 723 683
s 6139
= 169 6140
imp 6141 89
all 6142
imp 6143 89
* 1 6140
+ 6145 17
= 280 6146
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
imp 6144 6151
imp 6152 89
= 7 6140
imp 6154 89
all 6155
imp 6156 89
+ 6145 5
= 280 6158
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
imp 6157 6163
imp 6164 89
imp 6165 104
imp 6153 6166
all 6167
* 304 280
s 6169
= 169 6170
imp 6171 89
all 6172
imp 6173 89
* 1 6170
+ 6175 17
= 862 6176
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
imp 6174 6181
imp 6182 89
= 7 6170
imp 6184 89
all 6185
imp 6186 89
+ 6175 5
= 862 6188
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
imp 6187 6193
imp 6194 89
imp 6195 104
imp 6183 6196
all 6197
all 6198
= 1286 627
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
imp 625 6204
imp 6205 89
= 1286 776
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
imp 775 6211
imp 6212 89
imp 6213 104
imp 6206 6214
all 6215
all 6216
all 6217
spec 789 389 1778
spec 6218 127 6219
spec 6199 17 6220
spec 6168 1 6221
spec 6138 5 6222
= 305 127
imp 6224 89
all 6225
imp 6226 89
= 722 389
imp 6228 89
all 6229
imp 6230 89
imp 6109 6136
imp 6231 6232
imp 264 5568
all 6234
spec 6235 17 1778
spec 6233 1 6236
mp 6227 6237 1778
mp 6063 6238 1778
mp 4611 6223 6239
mp 4790 6240 1778
subst 6109 1 5 6241 1778
mp 6094 1778 6242
intro 6243
gen 6244
mp 6065 6082 6245
intro 6246
dne 6247
intro 6248
intro 6249
intro 6250
gen 6251
gen 6252
gen 6253
gen 6254
gen 6255
gen 6256
gen 6257
mp 896 6048 6258
intro 6259
imp 533 454
imp 369 6261
all 6262
+ 389 17
+ 6264 1
= 6265 5
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
imp 6263 6270
imp 6271 89
imp 6272 89
imp 369 6273
imp 6274 89
imp 6275 89
all 6276
+ 260 112
+ 6278 1
= 6279 5
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
imp 457 6284
imp 6285 89
imp 6286 89
imp 369 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
spec 467 113 1778
spec 6292 5 6293
imp 871 279
imp 1049 6295
all 6296
all 6297
imp 6298 89
imp 1103 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 838 809
imp 264 6308
all 6309
all 6310
imp 6311 89
all 6312
= 1277 5
imp 6314 89
all 6315
imp 6316 89
imp 1333 454
imp 369 6318
all 6319
= 1486 5
imp 6321 89
all 6322
imp 6323 89
imp 871 809
imp 1049 6325
all 6326
all 6327
imp 6328 89
all 6329
imp 6330 89
imp 6324 6331
imp 6320 6332
imp 369 6333
= 1602 5
imp 6335 89
all 6336
imp 6337 89
imp 5567 809
imp 676 6339
all 6340
all 6341
imp 6342 89
all 6343
imp 6344 89
imp 6338 6345
imp 457 6346
imp 369 6347
all 6348
= 1498 685
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
imp 682 6354
imp 6355 89
imp 6356 809
imp 676 6357
all 6358
all 6359
imp 6360 89
all 6361
imp 6362 89
imp 4661 6363
imp 457 6364
imp 369 6365
all 6366
all 6367
spec 822 127 1778
spec 6368 112 6369
spec 6349 17 6370
spec 6334 1 6371
mp 369 6372 1778
mp 6263 6373 1778
= 1277 6264
imp 6375 89
all 6376
imp 6377 89
= 1486 6278
imp 6379 89
all 6380
imp 6381 89
imp 6283 6324
imp 6382 6383
= 1602 17
imp 6385 89
all 6386
imp 6387 89
imp 108 6338
imp 6388 6389
all 6390
spec 125 127 1778
spec 6391 3890 6392
spec 6384 1 6393
= 3890 3890
spec 6376 5 1778
refl 3890
law 6397
mp 6395 6396 6398
intro 6399
mp 6378 6394 6400
mp 6269 6401 1778
mp 6317 6374 6402
= 1334 1207
imp 6404 89
all 6405
imp 6406 89
+ 1212 389
= 17 6408
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
imp 6407 6413
imp 6414 89
imp 5567 279
imp 1202 6416
all 6417
all 6418
imp 6419 89
imp 6415 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
* 723 112
s 6429
= 722 6430
imp 6431 89
all 6432
imp 6433 89
* 1 6430
+ 6435 127
= 5 6436
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 6434 6441
imp 6442 89
= 127 5213
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
imp 5211 6448
imp 6449 89
= 112 5213
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
imp 5211 6455
imp 6456 89
imp 6450 6457
imp 1049 6458
all 6459
all 6460
imp 6461 89
imp 6443 6462
imp 6463 89
imp 6464 89
all 6465
imp 1333 581
imp 369 6467
all 6468
imp 1548 662
imp 369 6470
all 6471
* 927 127
s 6473
= 169 6474
imp 6475 89
all 6476
imp 6477 89
* 1 6474
+ 6479 17
= 5 6480
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
imp 6478 6485
imp 6486 89
= 389 685
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
imp 682 6492
imp 6493 89
imp 6494 699
imp 1202 6495
all 6496
all 6497
imp 6498 89
imp 6487 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 337 6504
imp 6472 6505
imp 658 6506
imp 337 537
imp 369 6508
all 6509
= 5 4783
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
imp 4782 6515
imp 6516 89
= 260 831
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
imp 829 6522
imp 6523 89
= 112 831
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
imp 829 6529
imp 6530 89
imp 6524 6531
imp 676 6532
all 6533
all 6534
imp 6535 89
imp 6517 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 533 6541
imp 6510 6542
imp 529 6543
all 6544
spec 715 1 1778
spec 714 5 6546
spec 6545 112 6547
spec 6507 17 6548
mp 237 6549 1778
mp 6469 6550 1778
= 6279 17
imp 6552 89
all 6553
imp 6554 89
= 113 6278
imp 6556 89
all 6557
imp 6558 89
+ 683 127
= 128 6560
imp 6561 89
all 6562
imp 6563 89
+ 6560 1
= 6565 5
imp 6566 89
all 6567
imp 6568 89
imp 6569 794
imp 6564 6570
= 1277 17
imp 6572 89
all 6573
imp 6574 89
imp 108 6317
imp 6575 6576
all 6577
spec 125 17 1778
spec 6578 6264 6579
spec 6571 5 6580
+ 17 389
= 6582 6264
spec 6557 389 1778
spec 3838 389 3839
mp 6583 6584 6585
intro 6586
mp 6559 6581 6587
mp 6555 6588 1778
mp 117 6551 6589
= 1549 1519
imp 6591 89
all 6592
imp 6593 89
+ 1524 260
= 17 6595
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
imp 6594 6600
imp 6601 89
imp 5590 279
imp 1497 6603
all 6604
all 6605
imp 6606 89
imp 6602 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
spec 6613 1 1778
imp 871 6457
imp 1049 6617
all 6618
all 6619
imp 6620 89
imp 6443 6621
imp 6622 89
spec 6423 17 1778
mp 6443 1778 1778
= 389 5494
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
imp 5492 6630
imp 6631 89
= 127 5494
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
imp 5492 6637
imp 6638 89
imp 6632 6639
imp 4657 6640
= 389 831
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 829 6646
imp 6647 89
imp 6524 6648
imp 1497 6649
all 6650
spec 6651 5 1778
spec 6641 1 6652
mp 1049 6653 1778
* 304 862
s 6655
= 7 6656
imp 6657 89
all 6658
imp 6659 89
* 1 6656
+ 6661 5
= 1286 6662
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
imp 6660 6667
imp 6668 89
imp 6669 6632
imp 4657 6670
imp 5590 6524
imp 1497 6672
all 6673
spec 6674 5 1778
spec 6671 1 6675
mp 1049 6676 1778
mp 871 6677 1778
mp 6450 6654 6678
intro 6679
intro 6680
gen 6681
gen 6682
mp 6620 6625 6683
intro 6684
mp 6623 6624 6685
intro 6686
mp 6425 6616 6687
intro 6688
intro 6689
mp 6461 1778 1778
intro 6691
intro 6692
mp 6463 1778 6693
intro 6694
dne 6695
mp 6461 6690 6696
intro 6697
intro 6625
intro 6699
mp 6463 1778 6700
intro 6701
dne 6702
mp 6443 6698 6703
intro 6704
mp 6464 6705 1778
mp 6615 1778 6706
intro 6707
gen 6708
mp 6466 6590 6709
intro 6710
dne 6711
mp 6428 1778 6712
intro 6713
gen 6714
mp 6313 6403 6715
intro 6716
dne 6717
intro 6718
mp 6269 1778 1778
intro 6720
intro 6721
mp 6271 1778 6722
intro 6723
dne 6724
mp 6269 6719 6725
intro 6726
mp 6263 1778 1778
intro 6728
intro 6729
mp 6271 1778 6730
intro 6731
dne 6732
mp 6263 6727 6733
intro 6734
mp 6272 1778 1778
intro 6736
intro 6737
mp 6274 1778 6738
intro 6739
dne 6740
mp 6272 6735 6741
intro 6742
mp 369 1778 1778
intro 6744
intro 6745
mp 6274 1778 6746
intro 6747
dne 6748
mp 369 6743 6749
intro 6750
mp 6275 6751 1778
mp 6307 1778 6752
intro 6753
gen 6754
mp 6277 6294 6755
intro 6756
dne 6757
gen 6758
gen 6759
gen 6760
gen 6761
mp 855 6260 6762
intro 6763
= 169 127
imp 6765 89
all 6766
imp 6767 89
imp 838 6457
imp 6768 6769
all 6770
all 6771
imp 6772 89
all 6773
imp 6774 89
imp 337 6775
all 6776
= 25 17
imp 6778 89
all 6779
imp 6780 89
spec 6776 5 1778
spec 92 5 1778
mp 6781 6782 6783
intro 6784
= 169 306
imp 6786 89
all 6787
imp 6788 89
imp 6789 6769
all 6790
all 6791
imp 6792 89
all 6793
imp 6794 89
imp 588 6795
imp 6776 6796
all 6797
= 2 17
imp 6799 89
all 6800
imp 6801 89
imp 388 810
all 6803
all 6804
imp 6805 89
all 6806
imp 6807 89
imp 6802 6808
ind 6776
= 0 272
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
imp 270 6815
imp 6816 89
imp 5220 6817
imp 388 6818
all 6819
all 6820
spec 6806 0 1778
= 169 17
imp 6823 89
all 6824
imp 6825 89
spec 181 5 1778
= 305 0
imp 6828 89
all 6829
imp 6830 89
imp 97 4665
imp 6831 6832
spec 4670 0 4671
spec 6833 5 6834
mp 388 6835 1778
spec 97 5 1778
mp 6802 6836 6837
mp 6826 6827 6838
intro 6839
dne 6840
intro 6841
intro 6842
gen 6843
gen 6844
mp 6821 6822 6845
intro 6846
intro 6847
mp 6809 6810 6848
mp 337 1778 1778
= 169 723
imp 6851 89
all 6852
imp 6853 89
imp 871 699
imp 6854 6855
all 6856
all 6857
imp 6858 89
all 6859
imp 6860 89
imp 5501 89
all 6862
imp 838 89
all 6864
imp 6865 89
= 862 272
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 270 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
all 6876
spec 505 389 1778
spec 6877 127 6878
spec 6866 5 6879
imp 5567 6531
imp 931 6881
all 6882
all 6883
imp 6884 89
all 6885
imp 6886 89
* 306 389
s 6888
= 169 6889
imp 6890 89
all 6891
imp 6892 89
* 1 6889
+ 6894 17
= 5 6895
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
imp 6893 6900
imp 6901 89
imp 6648 6531
imp 264 6903
all 6904
all 6905
imp 6906 89
imp 6902 6907
imp 6908 89
imp 6909 89
all 6910
= 59 260
imp 6912 89
all 6913
imp 6914 89
imp 1333 6915
imp 369 6916
all 6917
* 723 260
s 6919
= 169 6920
imp 6921 89
all 6922
imp 6923 89
* 1 6920
+ 6925 17
= 5 6926
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 6924 6931
imp 6932 89
= 260 864
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
imp 861 6938
imp 6939 89
= 112 864
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
imp 861 6945
imp 6946 89
imp 6940 6947
imp 1049 6948
all 6949
all 6950
imp 6951 89
imp 6933 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
imp 1333 6957
imp 6918 6958
imp 1263 6959
= 59 683
imp 6961 89
all 6962
imp 6963 89
imp 337 6964
imp 369 6965
all 6966
= 5 6087
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
imp 6086 6972
imp 6973 89
= 683 5560
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 5558 6979
imp 6980 89
= 112 5560
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
imp 5558 6986
imp 6987 89
imp 6981 6988
imp 676 6989
all 6990
all 6991
imp 6992 89
imp 6974 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 1548 6998
imp 6967 6999
imp 1613 7000
all 7001
= 280 685
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
imp 682 7007
imp 7008 89
imp 7009 699
imp 676 7010
all 7011
all 7012
imp 7013 89
imp 672 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 337 7019
imp 665 7020
imp 658 7021
all 7022
all 7023
spec 715 5 1778
spec 7024 112 7025
spec 7002 17 7026
spec 6960 1 7027
mp 529 7028 1778
imp 1648 6915
imp 369 7030
spec 7031 1 1778
mp 369 7032 1778
= 128 260
imp 7034 89
all 7035
imp 7036 89
imp 6317 108
imp 1897 7038
spec 125 1 1778
spec 124 112 7040
spec 7039 389 7041
mp 533 7042 1778
mp 7037 7043 1778
mp 1548 7033 7044
intro 7045
intro 7046
gen 7047
mp 540 7029 7048
= 1602 127
imp 7050 89
all 7051
imp 7052 89
imp 4661 108
imp 5707 7054
spec 124 260 7040
spec 7055 112 7056
* 306 683
s 7058
= 7 7059
imp 7060 89
all 7061
imp 7062 89
* 1 7059
+ 7064 5
= 280 7065
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
imp 7063 7070
imp 7071 89
imp 7072 1912
= 8 862
imp 7074 89
all 7075
imp 7076 89
imp 871 7077
all 7078
= 8 1286
imp 7080 89
all 7081
imp 7082 89
imp 6075 7083
all 7084
all 7085
spec 720 260 1778
spec 7086 389 7087
spec 7079 17 7088
spec 7073 1 7089
mp 5501 7090 1778
mp 1648 7057 7091
mp 7053 7092 1778
mp 533 7049 7093
imp 5590 6947
imp 1446 7095
all 7096
all 7097
imp 7098 89
all 7099
imp 7100 89
spec 7099 1 1778
= 5 389
imp 7103 89
= 305 683
imp 7105 89
all 7106
imp 7107 89
= 260 6188
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 6187 7113
imp 7114 89
= 127 6188
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
imp 6187 7120
imp 7121 89
imp 7115 7122
imp 7108 7123
= 389 5560
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
imp 5558 7129
imp 7130 89
imp 6981 7131
imp 1202 7132
all 7133
spec 7134 5 1778
spec 7124 1 7135
mp 264 7136 1778
* 304 1286
s 7138
= 7 7139
imp 7140 89
all 7141
imp 7142 89
* 1 7139
+ 7144 5
= 1498 7145
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
imp 7143 7150
imp 7151 89
imp 7152 7115
imp 7108 7153
imp 5614 6981
imp 1202 7155
all 7156
spec 7157 5 1778
spec 7154 1 7158
mp 264 7159 1778
mp 5567 7160 1778
mp 6648 7137 7161
intro 7162
= 25 260
imp 7164 89
all 7165
imp 7166 89
spec 5710 389 5711
spec 5717 389 5718
mp 931 7169 1778
mp 7167 7168 7170
mp 7104 7171 1778
mp 264 7163 7172
mp 6531 1778 7173
intro 7174
* 6 280
s 7176
= 169 7177
imp 7178 89
all 7179
imp 7180 89
* 1 7177
+ 7182 17
= 127 7183
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
imp 7181 7188
imp 7189 89
subst 2915 5 389 1778 2923
* 927 862
s 7192
= 7 7193
imp 7194 89
all 7195
imp 7196 89
* 1 7193
+ 7198 5
= 1286 7199
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
imp 7197 7204
imp 7205 89
* 1442 280
s 7207
= 7 7208
imp 7209 89
all 7210
imp 7211 89
* 1 7208
+ 7213 5
= 127 7214
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 7212 7219
imp 7220 89
= 722 7193
imp 7222 89
all 7223
imp 7224 89
+ 7198 127
= 1286 7226
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
imp 7225 7231
imp 7232 89
* 1442 1286
s 7234
= 1334 7235
imp 7236 89
all 7237
imp 7238 89
* 1 7235
+ 7240 389
= 1498 7241
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
imp 7239 7246
imp 7247 89
= 7 7235
imp 7249 89
all 7250
imp 7251 89
+ 7240 5
= 1498 7253
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
imp 7252 7258
imp 7259 89
imp 7260 4341
imp 7248 7261
* 1853 1498
s 7263
= 169 7264
imp 7265 89
all 7266
imp 7267 89
* 1 7264
+ 7269 17
= 1614 7270
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
imp 7268 7275
imp 7276 89
= 7 7264
imp 7278 89
all 7279
imp 7280 89
+ 7269 5
= 1614 7282
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
imp 7281 7287
imp 7288 89
imp 7289 104
imp 7277 7290
all 7291
* 304 1614
s 7293
= 169 7294
imp 7295 89
all 7296
imp 7297 89
* 1 7294
+ 7299 17
= 1705 7300
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
imp 7298 7305
imp 7306 89
= 7 7294
imp 7308 89
all 7309
imp 7310 89
+ 7299 5
= 1705 7312
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
imp 7311 7317
imp 7318 89
imp 7319 104
imp 7307 7320
all 7321
all 7322
= 1951 627
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
imp 625 7328
imp 7329 89
= 1951 776
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
imp 775 7335
imp 7336 89
imp 7337 104
imp 7330 7338
all 7339
all 7340
all 7341
spec 789 862 1778
spec 7342 280 7343
spec 7323 389 7344
spec 7292 112 7345
spec 7262 1 7346
mp 7233 7347 1778
mp 7206 7348 1778
subst 7221 112 1 7349 1778
intro 7350
* 6 1286
s 7352
= 169 7353
imp 7354 89
all 7355
imp 7356 89
* 1 7353
+ 7358 17
= 1498 7359
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
imp 7357 7364
imp 7365 89
= 1 260
refl 389
law 7368
subst 7367 389 5 7191 7369
subst 7366 5 389 7370 1778
mp 7206 7351 7371
subst 7190 389 5 7191 7372
mp 6531 1778 7373
intro 7374
mp 7104 7175 7375
intro 7376
dne 7377
intro 7378
intro 7379
gen 7380
gen 7381
mp 6884 7102 7382
intro 7383
intro 7384
mp 6906 1778 1778
intro 7386
intro 7387
mp 6908 1778 7388
intro 7389
dne 7390
mp 6906 7385 7391
intro 7392
mp 6902 1778 1778
intro 7394
intro 7395
mp 6908 1778 7396
intro 7397
dne 7398
mp 6902 7393 7399
intro 7400
mp 6909 7401 1778
mp 7101 1778 7402
intro 7403
gen 7404
mp 6911 7094 7405
intro 7406
dne 7407
mp 6887 1778 7408
intro 7409
gen 7410
mp 6863 6880 7411
intro 7412
dne 7413
mp 6861 1778 7414
intro 7415
gen 7416
mp 6774 6850 7417
intro 7418
dne 7419
intro 7420
= 25 168
imp 7422 89
all 7423
imp 7424 89
imp 186 108
imp 7425 7426
spec 124 193 7040
spec 7427 17 7428
spec 102 1 1778
mp 102 7429 7430
mp 588 7431 1778
mp 337 7421 7432
intro 7433
intro 7434
gen 7435
mp 6798 6849 7436
mp 6777 6785 7437
intro 7438
intro 7439
intro 7440
gen 7441
gen 7442
gen 7443
gen 7444
mp 823 6764 7445
intro 7446
+ 635 5
= 7448 389
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
imp 775 7453
imp 7454 89
+ 635 17
= 7456 389
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
imp 625 7461
imp 7462 89
= 305 6889
imp 7464 89
all 7465
imp 7466 89
* 6889 1
+ 7468 112
= 7469 260
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
imp 7467 7474
imp 7475 89
= 7 6889
imp 7477 89
all 7478
imp 7479 89
+ 7468 5
= 7481 260
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
imp 7480 7486
imp 7487 89
imp 7488 4160
imp 7476 7489
* 6920 1
+ 7491 17
= 7492 683
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
imp 6924 7497
imp 7498 89
= 7 6920
imp 7500 89
all 7501
imp 7502 89
+ 7491 5
= 7504 683
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 7503 7509
imp 7510 89
imp 7511 104
imp 7499 7512
all 7513
= 746 280
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
imp 745 7519
imp 7520 89
= 474 280
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
imp 472 7526
imp 7527 89
imp 7528 104
imp 7521 7529
all 7530
all 7531
spec 765 127 1778
spec 7532 265 7533
spec 7514 5 7534
spec 7490 1 7535
+ 6894 5
= 260 7537
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 7480 7542
imp 7543 89
imp 7544 7488
* 678 1
+ 7546 5
= 7547 683
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
imp 682 7552
imp 7553 89
imp 692 7554
all 7555
= 280 272
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
imp 270 7561
imp 7562 89
= 488 280
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
imp 270 7568
imp 7569 89
imp 7563 7570
all 7571
all 7572
spec 770 127 1778
spec 7573 112 7574
spec 7556 17 7575
spec 7545 5 7576
mp 634 7577 1778
mp 7463 7536 7578
spec 7545 1 7576
mp 783 7580 1778
mp 7455 7579 7581
intro 7582
intro 7583
gen 7584
gen 7585
gen 7586
gen 7587
gen 7588
mp 790 7447 7589
intro 7590
mp 270 1778 1778
intro 7592
intro 7593
mp 278 1778 7594
intro 7595
dne 7596
mp 270 1778 7597
mp 276 1778 1778
intro 7599
intro 7600
mp 278 1778 7601
intro 7602
dne 7603
spec 7458 1 1778
* 593 5
+ 7606 17
= 7607 1
= 1 389
refl 127
law 7610
subst 7609 127 272 1778 7611
= 7607 42
= 635 626
spec 66 266 1778
spec 7614 1 7615
refl 488
law 7617
subst 7613 487 271 7616 7618
subst 7608 272 127 7612 7619
mp 489 7605 7620
intro 7621
mp 7460 1778 7622
intro 7623
gen 7624
mp 275 7604 7625
intro 7626
dne 7627
mp 492 7598 7628
intro 7629
intro 7630
gen 7631
gen 7632
gen 7633
gen 7634
mp 771 7591 7635
intro 7636
imp 732 89
all 7638
+ 307 17
= 728 7640
+ 1 127
= 7642 3837
= 127 112
imp 7643 7644
= 3816 13
= 389 5
imp 7646 7647
all 7648
spec 46 112 1778
spec 7649 17 7650
spec 7645 307 7651
+ 4468 127
= 7653 1
= 260 1
* 723 1
+ 7656 112
+ 4468 112
= 7657 7658
imp 337 4160
imp 121 7660
spec 214 5 1778
spec 7661 1 7662
= 305 723
imp 7664 89
all 7665
imp 7666 89
= 722 927
imp 7668 89
all 7669
imp 7670 89
+ 1053 112
= 7672 260
+ 7656 127
= 7674 260
imp 7675 204
imp 7673 7676
imp 7671 7677
= 1334 1442
imp 7679 89
all 7680
imp 7681 89
+ 1206 127
= 7683 683
* 927 1
+ 7685 389
= 7686 683
imp 7687 204
imp 7684 7688
imp 7682 7689
all 7690
= 1549 1853
imp 7692 89
all 7693
imp 7694 89
+ 1518 389
= 7696 280
* 1442 1
+ 7698 17
= 7699 280
imp 7700 204
imp 7697 7701
imp 7695 7702
all 7703
all 7704
= 722 2285
imp 7706 89
all 7707
imp 7708 89
+ 1854 112
= 7710 862
* 1853 1
+ 7712 17
= 7713 862
imp 7714 204
imp 7711 7715
imp 7709 7716
all 7717
all 7718
all 7719
= 728 1286
= 731 1286
imp 7722 204
imp 7721 7723
imp 727 7724
all 7725
all 7726
all 7727
all 7728
spec 740 389 1778
spec 7729 127 7730
spec 7720 17 7731
spec 7705 112 7732
spec 7691 1 7733
spec 7678 5 7734
mp 7667 7735 1778
mp 732 7736 1778
mp 729 7737 1778
mp 108 7663 7738
= 1334 927
imp 7740 89
all 7741
imp 7742 89
= 7653 260
= 7657 260
imp 7745 337
imp 7744 7746
imp 7743 7747
= 1549 1442
imp 7749 89
all 7750
imp 7751 89
+ 1206 389
= 7753 683
+ 7685 127
= 7755 683
imp 7756 204
imp 7754 7757
imp 7752 7758
all 7759
= 1649 1853
imp 7761 89
all 7762
imp 7763 89
+ 1518 260
= 7765 280
imp 7766 7701
imp 7764 7767
all 7768
all 7769
spec 7720 112 7731
spec 7770 17 7771
spec 7760 5 7772
spec 7748 1 7773
mp 727 7774 1778
mp 729 7775 1778
mp 732 7776 1778
mp 204 7739 7777
subst 2915 5 1 7778 2923
subst 2805 1 5 7779 2807
refl 7640
law 7781
subst 7659 5 1 7780 7782
= 1 7672
refl 731
law 7785
subst 7784 731 389 1778 7786
subst 7655 731 7640 7783 7787
subst 7654 389 7640 7788 1778
mp 7641 7652 7789
mp 4340 1778 7790
intro 7791
gen 7792
mp 7639 1778 7793
intro 7794
dne 7795
mp 37 1778 7796
intro 7797
gen 7798
mp 749 1778 7799
intro 7800
dne 7801
intro 7802
mp 757 1778 1778
intro 7804
intro 7805
mp 759 1778 7806
intro 7807
dne 7808
mp 757 7803 7809
intro 7810
mp 472 1778 1778
intro 7812
intro 7813
mp 759 1778 7814
intro 7815
dne 7816
mp 472 7811 7817
intro 7818
mp 760 7819 1778
intro 7820
mp 750 1778 1778
intro 7822
intro 7823
mp 752 1778 7824
intro 7825
dne 7826
mp 750 7821 7827
intro 7828
mp 745 1778 1778
intro 7830
intro 7831
mp 752 1778 7832
intro 7833
dne 7834
mp 745 7829 7835
intro 7836
mp 753 7837 1778
intro 7838
intro 7839
gen 7840
gen 7841
gen 7842
gen 7843
mp 766 7637 7844
intro 7845
s 7653
+ 7847 1
= 7848 7653
imp 7849 89
all 7850
imp 7851 89
spec 181 728 1778
+ 7672 1
= 7854 7653
imp 7855 89
all 7856
imp 7857 89
= 7848 7672
imp 7859 89
all 7860
imp 7861 89
+ 4828 389
s 7863
+ 7864 1
* 927 17
+ 7866 127
= 7865 7867
imp 7868 89
all 7869
imp 7870 89
+ 7867 1
= 7872 5
imp 7873 89
all 7874
imp 7875 89
= 7865 5
imp 7877 89
all 7878
imp 7879 89
imp 7876 7880
imp 7871 7881
* 1442 127
+ 7883 260
s 7884
+ 7885 1
= 7886 17
imp 7887 89
all 7888
imp 7889 89
= 7886 5
imp 7891 89
all 7892
imp 7893 89
imp 108 7894
imp 7890 7895
all 7896
s 728
spec 125 7898 1778
spec 7897 731 7899
spec 7882 728 7900
+ 4468 723
+ 7902 1
= 7903 7672
imp 7904 89
all 7905
imp 7906 89
= 7848 7902
imp 7908 89
all 7909
imp 7910 89
+ 4828 927
= 7865 7912
imp 7913 89
all 7914
imp 7915 89
+ 7912 1
= 7917 5
imp 7918 89
all 7919
imp 7920 89
imp 7921 7880
imp 7916 7922
+ 307 306
spec 7897 7924 7899
spec 7923 731 7925
+ 4468 306
+ 7927 1
= 7928 7902
imp 7929 89
all 7930
imp 7931 89
= 7848 7927
imp 7933 89
all 7934
imp 7935 89
+ 4828 723
= 7865 7937
imp 7938 89
all 7939
imp 7940 89
+ 7937 1
= 7942 5
imp 7943 89
all 7944
imp 7945 89
imp 7946 7880
imp 7941 7947
+ 307 304
spec 7897 7949 7899
spec 7948 7924 7950
= 7898 7949
= 7847 1
imp 7953 7880
spec 110 7898 1778
spec 7954 7949 7955
= 1 7927
addS 307 112
law 7958
refl 7949
law 7960
subst 7957 7949 7898 7959 7961
mp 7952 7956 7962
mp 7936 7951 7963
+ 4468 1
= 7965 4468
imp 7966 89
all 7967
imp 7968 89
+ 4828 1
= 7970 4828
imp 7971 89
all 7972
imp 7973 89
+ 4828 5
= 7942 7975
imp 7976 89
all 7977
imp 7978 89
imp 1592 7979
imp 7974 7980
+ 7883 1
= 7982 7883
imp 7983 89
all 7984
imp 7985 89
+ 7883 17
+ 7987 1
+ 7883 5
= 7988 7989
imp 7990 89
all 7991
imp 7992 89
imp 108 7993
imp 7986 7994
all 7995
+ 5888 1
= 7997 112
imp 7998 89
all 7999
imp 8000 89
+ 5888 17
+ 8002 1
= 8003 135
imp 8004 89
all 8005
imp 8006 89
imp 108 8007
imp 8001 8008
all 8009
all 8010
spec 144 307 1778
spec 8011 307 8012
spec 7996 304 8013
spec 7981 306 8014
spec 92 307 1778
mp 7969 8015 8016
mp 727 8017 1778
mp 7932 7964 8018
mp 7911 7926 8019
+ 1053 1
= 8021 7672
imp 8022 89
all 8023
imp 8024 89
= 7903 1053
imp 8026 89
all 8027
imp 8028 89
= 7917 7866
imp 8030 89
all 8031
imp 8032 89
+ 7866 1
= 8034 5
imp 8035 89
all 8036
imp 8037 89
imp 8038 7921
imp 8033 8039
+ 7883 1442
+ 8041 1
= 8042 17
imp 8043 89
all 8044
imp 8045 89
= 8042 5
imp 8047 89
all 8048
imp 8049 89
imp 108 8050
imp 8046 8051
all 8052
spec 125 7924 1778
spec 8053 730 8054
spec 8040 731 8055
* 723 168
+ 8057 1
= 8058 1053
imp 8059 89
all 8060
imp 8061 89
= 7903 8057
imp 8063 89
all 8064
imp 8065 89
* 927 304
= 7917 8067
imp 8068 89
all 8069
imp 8070 89
+ 8067 1
= 8072 5
imp 8073 89
all 8074
imp 8075 89
imp 8076 7921
imp 8071 8077
* 306 6
spec 8053 8079 8054
spec 8078 730 8080
= 7924 8079
= 7902 1
imp 8083 7921
spec 110 7924 1778
spec 8084 8079 8085
= 1 8057
mulS 306 5
law 8088
refl 8079
law 8090
subst 8087 8079 7924 8089 8091
mp 8082 8086 8092
mp 8066 8081 8093
= 8072 1206
imp 8095 89
all 8096
imp 8097 89
imp 4665 8098
imp 4827 8099
= 1649 1442
imp 8101 89
all 8102
imp 8103 89
* 1442 17
+ 8105 1
= 8106 1518
imp 8107 89
all 8108
imp 8109 89
imp 108 8110
imp 8104 8111
all 8112
= 1913 112
imp 8114 89
all 8115
imp 8116 89
* 1853 17
+ 8118 1
= 8119 148
imp 8120 89
all 8121
imp 8122 89
imp 108 8123
imp 8117 8124
all 8125
all 8126
spec 157 306 1778
spec 8127 306 8128
spec 8113 6 8129
spec 8100 1 8130
mp 4823 8131 4861
mp 186 8132 1778
mp 8062 8094 8133
mp 8029 8056 8134
= 731 731
spec 8023 17 1778
mp 8136 8137 7786
intro 8138
mp 8025 8135 8139
mp 7907 8020 8140
mp 7862 7901 8141
= 731 728
= 7672 1
imp 8144 7876
spec 110 731 1778
spec 8145 728 8146
= 1 7653
refl 728
law 8149
subst 8148 728 389 1778 8150
subst 8144 389 728 8151 1778
mp 8143 8147 8152
mp 7858 8142 8153
mp 7852 7853 8154
intro 8155
imp 204 89
spec 220 5 1798
mp 8157 8158 1778
mp 186 8156 8159
intro 8160
dne 8161
intro 8162
intro 8163
intro 8164
gen 8165
gen 8166
gen 8167
gen 8168
gen 8169
gen 8170
mp 741 7846 8171
intro 8172
+ 5 271
= 8174 127
spec 1895 271 1778
* 5 593
+ 17 8177
= 8178 1
= 25 42
spec 15 5 1778
spec 8180 271 8181
subst 8179 272 127 7612 8182
mp 8175 8176 8183
intro 8184
mp 1897 1778 8185
intro 8186
gen 8187
mp 275 7604 8188
intro 8189
dne 8190
intro 8191
gen 8192
gen 8193
gen 8194
gen 8195
mp 721 8173 8196
intro 8197
= 7 127
imp 8199 89
all 8200
imp 8201 89
* 6 389
s 8203
* 8204 1
* 6889 17
s 8206
= 8205 8207
imp 8208 89
all 8209
imp 8210 89
imp 8202 8211
all 8212
imp 8213 89
all 8214
imp 204 537
imp 369 8216
all 8217
* 6 260
s 8219
* 8220 1
* 5488 17
s 8222
= 8221 8223
imp 8224 89
all 8225
imp 8226 89
imp 588 8227
all 8228
imp 8229 89
all 8230
imp 8231 89
imp 8218 8232
imp 529 8233
spec 607 17 1778
spec 8234 5 8235
mp 658 8236 1778
mp 665 8237 1778
+ 6894 112
= 5 8239
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
imp 7467 8244
imp 8245 89
imp 838 6531
imp 264 8247
all 8248
all 8249
imp 8250 89
imp 8246 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
s 7606
* 592 389
+ 8258 17
* 8257 8259
+ 389 8260
= 8261 627
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
imp 625 8266
imp 8267 89
* 6920 112
s 8269
* 6919 683
+ 8271 127
* 8270 8272
+ 683 8273
= 8274 685
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
imp 682 8279
imp 8280 89
imp 692 8281
imp 676 8282
all 8283
all 8284
imp 8285 89
imp 8268 8286
imp 8287 89
s 487
* 265 127
+ 8290 5
* 8289 8291
+ 127 8292
spec 8254 8293 1778
= 25 592
imp 8295 89
all 8296
imp 8297 89
imp 121 5716
spec 175 5 1778
spec 8299 265 8300
= 128 592
imp 8302 89
all 8303
imp 8304 89
= 25 127
imp 8306 89
all 8307
imp 8308 89
= 113 389
imp 8310 89
all 8311
imp 8312 89
imp 6317 121
imp 8313 8314
= 128 17
imp 8316 89
all 8317
imp 8318 89
imp 108 794
imp 8319 8320
all 8321
spec 125 5 1778
spec 8322 112 8323
spec 8315 265 8324
mp 8309 8325 1778
+ 5386 1
= 8327 592
imp 8328 89
all 8329
imp 8330 89
= 128 5386
imp 8332 89
all 8333
imp 8334 89
* 51 389
= 1277 8336
imp 8337 89
all 8338
imp 8339 89
+ 8336 1
= 8341 5
imp 8342 89
all 8343
imp 8344 89
imp 8345 6317
imp 8340 8346
= 1486 17
imp 8348 89
all 8349
imp 8350 89
imp 108 6324
imp 8351 8352
all 8353
spec 125 112 1778
spec 8354 4956 8355
spec 8347 265 8356
= 112 4956
imp 4341 6317
spec 110 112 1778
spec 8359 4956 8360
= 1 5386
spec 56 112 1778
refl 4956
law 8364
subst 8362 4956 112 8363 8365
mp 8358 8361 8366
mp 8335 8357 8367
= 128 127
imp 8369 89
all 8370
imp 8371 89
= 233 304
imp 8373 89
all 8374
imp 8375 89
= 233 306
imp 8377 89
all 8378
imp 8379 89
= 8341 307
imp 8381 89
all 8382
imp 8383 89
imp 6317 8384
imp 8380 8385
= 233 723
imp 8387 89
all 8388
imp 8389 89
+ 4554 1
= 8391 1053
imp 8392 89
all 8393
imp 8394 89
imp 108 8395
imp 8390 8396
all 8397
= 8391 148
imp 8399 89
all 8400
imp 8401 89
imp 108 8402
imp 658 8403
all 8404
all 8405
spec 157 51 1778
spec 8406 168 8407
spec 8398 112 8408
spec 8386 112 8409
spec 425 17 1778
mp 8376 8410 8411
spec 92 112 1778
mp 8372 8412 8413
mp 8331 8368 8414
mp 8305 8326 8415
mp 8298 8301 8416
mp 625 1778 8417
* 1 8291
+ 8419 127
* 8420 266
+ 8421 5
= 8293 8422
spec 8263 8420 1778
s 635
* 8425 8259
+ 389 8426
* 1 8259
+ 8428 389
* 8429 593
+ 8430 17
= 8427 8431
s 7468
* 6888 260
+ 8434 5
* 8433 8435
+ 260 8436
* 1 8435
+ 8438 260
* 8439 6889
+ 8440 5
= 8437 8441
all 8442
s 7491
* 6919 17
+ 8445 5
* 8444 8446
+ 17 8447
* 1 8446
+ 8449 17
* 8450 6920
+ 8451 5
= 8448 8452
all 8453
all 8454
spec 620 265 1778
spec 8455 127 8456
spec 8443 5 8457
spec 8432 1 8458
mp 8423 8424 8459
intro 8460
mp 8265 8418 8461
intro 8462
mp 8268 1778 8463
= 7546 8273
imp 8465 89
all 8466
imp 8467 89
* 6050 1
= 8469 5
imp 8470 89
all 8471
imp 8472 89
+ 280 5
= 8474 6087
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
imp 6086 8479
imp 8480 89
imp 8473 8481
imp 6094 8482
+ 8434 112
* 8207 8484
= 169 6096
imp 8486 89
all 8487
imp 8488 89
+ 6101 17
= 862 8490
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
imp 8489 8495
imp 8496 89
* 6096 1
= 8498 5
imp 8499 89
all 8500
imp 8501 89
+ 862 5
= 8503 8490
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
imp 8489 8508
imp 8509 89
imp 8502 8510
imp 8497 8511
all 8512
= 169 6656
imp 8514 89
all 8515
imp 8516 89
+ 6661 17
= 1286 8518
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
imp 8517 8523
imp 8524 89
* 6656 1
= 8526 5
imp 8527 89
all 8528
imp 8529 89
+ 1286 5
= 8531 8518
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
imp 8517 8536
imp 8537 89
imp 8530 8538
imp 8525 8539
all 8540
all 8541
= 1498 627
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
imp 625 8547
imp 8548 89
+ 1498 5
= 8550 627
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
imp 625 8555
imp 8556 89
imp 639 8557
imp 8549 8558
all 8559
all 8560
all 8561
spec 653 260 1778
spec 8562 389 8563
spec 8542 5 8564
spec 8513 1 8565
spec 8483 8485 8566
mp 692 8567 1778
= 7546 8270
imp 8569 89
all 8570
imp 8571 89
* 927 683
s 8573
* 8574 127
s 8575
= 8469 8576
imp 8577 89
all 8578
imp 8579 89
* 8576 5
= 8469 8581
imp 8582 89
all 8583
imp 8584 89
imp 8580 8585
= 8498 17
imp 8587 89
all 8588
imp 8589 89
= 8498 69
imp 8591 89
all 8592
imp 8593 89
imp 8590 8594
all 8595
spec 446 8204 1778
spec 8596 8207 8597
spec 8586 8484 8598
= 7 260
imp 8600 89
all 8601
imp 8602 89
* 6 683
s 8604
* 8605 1
= 8606 8576
imp 8607 89
all 8608
imp 8609 89
imp 8603 8610
spec 8611 5 1778
mp 676 8612 1778
mp 8572 8599 8613
mp 8468 8568 8614
intro 8615
intro 8616
gen 8617
gen 8618
mp 8285 8464 8619
intro 8620
mp 8288 8294 8621
intro 8622
mp 8256 1778 8623
intro 8624
gen 8625
mp 8215 8238 8626
intro 8627
dne 8628
intro 8629
intro 8630
intro 8631
gen 8632
gen 8633
gen 8634
gen 8635
mp 716 8198 8636
intro 8637
mp 625 1778 1778
intro 8639
intro 8640
mp 633 1778 8641
intro 8642
dne 8643
mp 625 1778 8644
mp 631 1778 1778
intro 8646
intro 8647
mp 633 1778 8648
intro 8649
dne 8650
+ 260 17
= 8652 8239
imp 8653 89
all 8654
imp 8655 89
= 7468 17
imp 8657 89
all 8658
+ 683 112
+ 6925 127
= 8660 8661
imp 8662 89
all 8663
imp 8664 89
* 8 6889
+ 8666 112
= 8652 8667
spec 8663 8 1778
* 18 6920
+ 8670 127
= 3837 8671
* 5 6889
+ 8673 112
= 1 683
refl 260
law 8676
subst 8675 260 8674 1778 8677
* 17 6920
+ 8679 127
+ 8680 1
= 8681 8671
* 6920 5
= 1 8683
refl 7468
law 8685
subst 8684 7468 17 1778 8686
subst 4344 17 7468 8687 4352
+ 8680 8683
= 8689 1
* 127 389
* 1 8691
* 5 8691
+ 390 112
+ 8693 8694
+ 5 8695
+ 2227 8696
+ 8692 8697
+ 1 8698
= 1 8671
= 8671 1
+ 8693 390
+ 5 8702
+ 2227 8703
+ 8692 8704
+ 1 8705
+ 8706 112
* 389 260
* 5 8708
* 17 8708
+ 8710 4342
+ 17 8711
+ 975 8712
+ 8709 8713
+ 5 8714
+ 8715 127
= 8716 1
+ 8705 112
+ 1 8718
+ 8714 127
+ 5 8720
= 8721 8
= 8720 1
+ 8704 112
+ 8692 8724
+ 8713 127
+ 8709 8726
+ 8709 1
= 8727 8728
= 8726 1
+ 8703 112
+ 2227 8731
+ 8712 127
+ 975 8733
= 8734 2203
= 8733 1
+ 8702 112
+ 5 8737
+ 8711 127
+ 17 8739
= 8740 25
+ 8711 1
+ 4342 1
+ 8710 8743
= 8742 8744
* 260 683
* 112 8746
+ 8747 5
+ 8748 1
+ 8747 8
= 8749 8750
all 8751
spec 23 8693 1778
spec 8752 390 8753
spec 8745 112 8754
refl 8738
law 8756
subst 8741 8737 8695 8755 8757
+ 8712 1
+ 17 8742
= 8759 8760
+ 112 8
= 159 8762
all 8763
spec 23 5 1778
spec 8764 8702 8765
spec 8761 112 8766
subst 8736 8738 8696 8758 8767
refl 8732
law 8769
subst 8735 8731 8696 8768 8770
+ 8713 1
+ 975 8759
= 8772 8773
+ 2208 5
+ 8775 1
+ 2208 8
= 8776 8777
all 8778
spec 23 2227 1778
spec 8779 8703 8780
spec 8774 112 8781
subst 8730 8732 8697 8771 8782
refl 8725
law 8784
subst 8729 8724 8697 8783 8785
+ 8714 1
+ 8709 8772
= 8787 8788
* 17 8746
+ 8790 5
+ 8791 1
+ 8790 8
= 8792 8793
all 8794
spec 23 8692 1778
spec 8795 8704 8796
spec 8789 112 8797
subst 8723 8725 8698 8786 8798
refl 8719
law 8800
subst 8722 8718 8698 8799 8801
+ 8715 1
+ 5 8787
= 8803 8804
spec 23 1 1778
spec 22 8705 8806
spec 8805 112 8807
subst 8717 8719 8699 8802 8808
= 8671 7642
= 8670 1
+ 8691 389
+ 51 8812
* 13 8813
+ 5 17
+ 8708 260
+ 51 8816
* 8815 8817
= 8818 1
+ 8692 2227
+ 1 8820
+ 8821 8703
+ 8709 975
+ 5 8823
+ 8824 8712
= 8825 1
+ 8820 8703
+ 1 8827
+ 8823 8712
+ 5 8829
= 8830 8
+ 8823 1
+ 8709 2203
= 8832 8833
spec 8795 2227 8796
spec 8834 8703 8835
refl 8828
law 8837
subst 8831 8827 8705 8836 8838
+ 8824 1
+ 5 8832
= 8840 8841
spec 22 8820 8806
spec 8842 8703 8843
subst 8826 8828 8706 8839 8844
* 1 8813
* 5 8813
+ 8846 8847
* 5 8817
* 17 8817
+ 8849 8850
= 8851 1
+ 8821 8847
+ 8824 8850
= 8854 8840
= 8850 1
* 5 51
* 5 8812
+ 8857 8858
* 17 51
* 17 8816
+ 8860 8861
= 8862 1
+ 5 8858
+ 17 8861
= 8865 25
+ 8708 1
* 17 8867
+ 8710 70
= 8868 8869
* 112 8
+ 148 435
= 8871 8872
all 8873
spec 74 5 1778
spec 8874 8691 8875
spec 8870 389 8876
refl 8864
law 8878
subst 8866 8858 8702 8877 8879
+ 1 8861
= 8862 8881
refl 8859
law 8883
subst 8882 8857 5 3550 8884
subst 8863 8864 8703 8880 8885
* 17 233
+ 8860 70
= 8887 8888
spec 8874 51 8875
spec 8889 8812 8890
subst 8856 8859 8703 8886 8891
refl 8853
law 8893
subst 8855 8847 8703 8892 8894
+ 1 8850
= 8851 8896
= 8849 1
* 1 8812
+ 52 8899
* 5 8816
+ 8857 8901
= 8902 1
+ 1 8899
+ 5 8901
= 8905 8
* 5 8867
+ 8709 59
= 8907 8908
spec 74 1 1778
spec 73 8691 8910
spec 8909 389 8911
refl 8904
law 8913
subst 8906 8899 8820 8912 8914
+ 1 8901
= 8902 8916
spec 53 1 1778
refl 8900
law 8919
subst 8917 52 1 8918 8920
subst 8903 8904 8821 8915 8921
* 5 233
+ 8857 59
= 8923 8924
spec 73 51 8910
spec 8925 8812 8926
subst 8898 8900 8821 8922 8927
refl 8848
law 8929
subst 8897 8846 8821 8928 8930
subst 8852 8853 8822 8895 8931
* 8815 1
+ 59 70
= 8933 8934
spec 80 1 1778
spec 79 5 8936
spec 8935 8813 8937
subst 8819 8848 8822 8932 8938
subst 8819 8822 8706 8845 8939
* 13 6889
* 8815 6920
= 8942 8933
= 6920 1
+ 8812 51
+ 8816 51
= 8946 1
+ 51 389
+ 8691 8948
+ 8708 233
+ 51 8867
= 8950 8951
+ 8746 8
+ 8746 1
+ 5 8954
= 8953 8955
all 8956
spec 34 8691 1778
spec 8957 51 8958
spec 8952 389 8959
+ 8691 3880
+ 260 51
+ 8708 8962
= 8963 8867
+ 1 260
= 1486 8965
spec 15 389 1778
spec 8966 51 8967
refl 8961
law 8969
subst 8964 3880 8948 8968 8970
+ 8816 1
+ 8708 1486
= 8972 8973
+ 8746 5
+ 8975 1
= 8976 8953
all 8977
spec 23 8691 1778
spec 8978 389 8979
spec 8974 51 8980
subst 8947 8961 8949 8971 8981
subst 8947 8949 8813 8960 8982
s 8812
= 1 8946
+ 8812 0
s 8986
+ 8816 0
s 8988
= 8989 193
add0 8812
law 8991
refl 8987
law 8993
subst 8990 8986 8812 8992 8994
addS 8812 0
law 8996
subst 8947 8987 8984 8995 8997
refl 8945
law 8999
subst 8985 8945 8984 8998 9000
= 6920 193
= 6919 1
* 3866 389
* 8948 260
= 9005 1
+ 389 8691
spec 8966 8691 8967
+ 8336 8691
* 51 260
+ 9010 8708
+ 1 8708
= 9011 9012
spec 56 389 1778
refl 9009
law 9015
subst 9013 8336 389 9014 9016
* 8948 1
+ 55 2966
= 9018 9019
+ 51 5
* 9021 1
+ 55 59
= 9022 9023
all 9024
spec 80 51 1778
spec 9025 127 9026
spec 9020 389 9027
subst 9006 9009 9007 9017 9028
subst 9006 9007 8812 9008 9029
= 6919 3609
= 723 1
= 1 3880
= 3880 1
+ 127 0
s 9035
= 3461 193
add0 127
law 9038
refl 9036
law 9040
subst 9037 9035 127 9039 9041
addS 127 0
law 9043
subst 9034 9036 306 9042 9044
refl 3878
law 9046
subst 9033 3878 306 9045 9047
subst 9032 3878 3866 3883 9048
refl 6888
law 9050
subst 9031 306 3866 9049 9051
subst 9003 9004 8812 9030 9052
refl 6889
law 9054
subst 9002 6888 8812 9053 9055
subst 8944 8984 8945 9001 9056
subst 8944 8945 8813 8983 9057
refl 8941
law 9059
subst 8943 6889 8813 9058 9060
= 8670 6925
spec 8180 1 8181
refl 8666
law 9064
subst 9062 8 13 9063 9065
subst 8811 8941 8814 9061 9066
subst 8811 8814 8706 8940 9067
refl 8667
law 9069
subst 8810 8666 8706 9068 9070
subst 8701 8707 8699 8809 9071
subst 8700 8667 8699 9072 9070
+ 8696 8821
+ 4342 127
+ 8710 9075
+ 17 9076
+ 9077 8824
= 9078 1
+ 2227 8695
+ 8692 9080
+ 1 9081
+ 5 9082
+ 975 9076
+ 8709 9084
+ 5 9085
+ 17 9086
= 9087 1
+ 5 9081
+ 1 9089
+ 17 9085
+ 5 9091
= 9092 8
= 9091 1
+ 5 9080
+ 8692 9095
+ 17 9084
+ 8709 9097
= 9098 8728
+ 17 2203
+ 975 25
= 9100 9101
+ 5 113
= 8762 9103
all 9104
spec 34 5 1778
spec 9105 2227 9106
spec 9102 8695 9107
refl 9096
law 9109
subst 9099 9095 8697 9108 9110
+ 17 8728
+ 8709 25
= 9112 9113
spec 9105 8692 9106
spec 9114 9080 9115
subst 9094 9096 8698 9111 9116
refl 9090
law 9118
subst 9093 9089 8698 9117 9119
spec 9105 1 9106
spec 32 9081 9121
subst 9088 9090 8699 9120 9122
+ 8695 8821
+ 5 9124
+ 9076 8824
+ 17 9126
= 9127 25
= 9126 1
+ 2227 8694
+ 8692 9130
+ 1 9131
+ 8693 9132
+ 975 9075
+ 8709 9134
+ 5 9135
+ 8710 9136
= 9137 1
+ 8693 9131
+ 1 9139
+ 8710 9135
+ 5 9141
= 9142 8
= 9141 1
+ 8693 9130
+ 8692 9145
+ 8710 9134
+ 8709 9147
= 9148 8728
+ 8710 2203
+ 8710 1
+ 975 9151
= 9150 9152
+ 8747 1
+ 5 9154
= 8750 9155
all 9156
spec 34 8693 1778
spec 9157 2227 9158
spec 9153 8694 9159
refl 9146
law 9161
subst 9149 9145 9080 9160 9162
+ 8710 8728
+ 8709 9151
= 9164 9165
spec 9157 8692 9158
spec 9166 9130 9167
subst 9144 9146 9081 9163 9168
refl 9140
law 9170
subst 9143 9139 9081 9169 9171
+ 8710 8
+ 5 9151
= 9173 9174
spec 9157 1 9158
spec 9175 9131 9176
subst 9138 9140 9082 9172 9177
+ 8694 8821
+ 8693 9179
+ 9075 8824
+ 8710 9181
= 9182 9151
= 9181 1
+ 2227 112
+ 8692 9185
+ 1 9186
+ 390 9187
+ 975 127
+ 8709 9189
+ 5 9190
+ 4342 9191
= 9192 1
+ 390 9186
+ 1 9194
+ 4342 9190
+ 5 9196
= 9197 8
= 9196 1
+ 390 9185
+ 8692 9200
+ 4342 9189
+ 8709 9202
= 9203 8728
+ 4342 2203
+ 975 8743
= 9205 9206
+ 5107 8
+ 5107 1
+ 5 9209
= 9208 9210
all 9211
spec 34 390 1778
spec 9212 2227 9213
spec 9207 112 9214
refl 9201
law 9216
subst 9204 9200 9130 9215 9217
+ 4342 8728
+ 8709 8743
= 9219 9220
spec 9212 8692 9213
spec 9221 9185 9222
subst 9199 9201 9131 9218 9223
refl 9195
law 9225
subst 9198 9194 9131 9224 9226
+ 4342 8
+ 5 8743
= 9228 9229
spec 9212 1 9213
spec 9230 9186 9231
subst 9193 9195 9132 9227 9232
+ 112 8821
+ 390 9234
+ 127 8824
+ 4342 9236
= 9237 8743
= 9236 1
+ 112 8820
+ 1 9240
+ 127 8823
+ 5 9242
= 9243 8
= 9242 1
+ 112 2227
+ 8692 9246
+ 127 975
+ 8709 9248
= 9249 8728
= 128 7642
spec 15 112 1778
spec 9251 2227 9252
refl 9247
law 9254
subst 9250 9246 9185 9253 9255
+ 127 8728
+ 8709 128
= 9257 9258
+ 389 8
+ 5 1277
= 9260 9261
all 9262
spec 34 112 1778
spec 9263 8692 9264
spec 9259 2227 9265
subst 9245 9247 9186 9256 9266
refl 9241
law 9268
subst 9244 9240 9186 9267 9269
spec 9263 1 9264
spec 3873 8820 9271
subst 9239 9241 9187 9270 9272
refl 9235
law 9274
subst 9238 9234 9187 9273 9275
+ 9075 1
+ 4342 128
= 9277 9278
+ 5107 5
+ 9280 1
= 9281 9208
all 9282
spec 23 390 1778
spec 9283 112 9284
spec 9279 8821 9285
subst 9184 9235 9188 9276 9286
subst 9184 9188 9132 9233 9287
refl 9180
law 9289
subst 9183 9179 9132 9288 9290
+ 9076 1
+ 8710 9277
= 9292 9293
spec 8752 8694 8753
spec 9294 8821 9295
subst 9129 9180 9133 9291 9296
subst 9129 9133 9082 9178 9297
refl 9125
law 9299
subst 9128 9124 9082 9298 9300
+ 9077 1
+ 17 9292
= 9302 9303
spec 8764 8695 8765
spec 9304 8821 9305
subst 9079 9125 9083 9301 9306
subst 9079 9083 8699 9123 9307
+ 8696 7468
+ 9077 8683
= 9310 9302
= 8683 1
* 8813 1
* 8817 5
= 9314 1
* 8812 1
+ 55 9316
* 8816 5
+ 245 9318
= 9319 1
+ 1 9316
+ 5 9318
= 9322 8
= 9318 1
* 8691 1
+ 9325 2966
* 8708 5
* 260 5
+ 9327 9328
= 9329 1
+ 8692 2966
+ 8709 9328
= 9332 8728
* 260 1
= 9334 3609
spec 66 389 1778
spec 9335 1 9336
refl 9331
law 9338
subst 9333 2966 2227 9337 9339
+ 1 9328
= 9329 9341
= 9327 1
* 127 2227
* 389 975
= 9345 1
* 2879 389
* 390 1
* 5 2966
= 9348 9349
spec 85 127 3739
spec 9350 389 9351
* 2961 389
* 3753 260
= 9354 3609
= 2966 2227
spec 66 127 1778
spec 9356 1 9357
refl 9353
law 9359
subst 9355 2961 2879 9358 9360
= 1 9354
* 9328 1
* 260 59
= 9363 9364
all 9365
spec 86 127 1778
spec 9366 1 9367
spec 3756 389 9368
subst 9362 9353 9344 9369 9360
subst 9346 9353 9347 9361 9370
subst 9346 9347 8692 9352 9371
* 127 2966
* 389 9328
= 9374 2966
refl 9373
law 9376
subst 9375 2966 2227 9337 9377
* 8708 1
* 389 9334
= 9379 9380
spec 9366 389 9367
spec 9381 1 9382
subst 9343 9373 9344 9378 9383
subst 9343 9344 8692 9372 9384
refl 9326
law 9386
subst 9342 9325 8692 9385 9387
subst 9330 9331 8820 9340 9388
* 8816 1
+ 9379 9334
= 9390 9391
* 8975 1
* 8746 1
+ 9394 59
= 9393 9395
all 9396
spec 80 8691 1778
spec 9397 389 9398
spec 9392 1 9399
subst 9324 9326 8820 9389 9400
refl 9321
law 9402
subst 9323 9316 8820 9401 9403
+ 1 9318
= 9319 9405
spec 56 1 1778
refl 9317
law 9408
subst 9406 55 1 9407 9409
subst 9320 9321 8821 9404 9410
* 8817 1
+ 55 9390
= 9412 9413
spec 9025 8812 9026
spec 9414 1 9415
subst 9315 9317 8821 9411 9416
= 8683 64
subst 9418 6889 8813 9058 8686
subst 9312 9313 8821 9417 9419
refl 9309
law 9421
subst 9311 7468 8821 9420 9422
+ 1 8683
= 8689 9424
= 8680 1
= 8680 7642
= 8679 1
= 8679 70
refl 8673
law 9430
subst 9429 6889 8813 9058 9431
subst 9428 8847 8703 8892 9432
refl 8674
law 9434
subst 9427 8673 8703 9433 9435
subst 9426 8731 8696 8768 9436
+ 8674 7468
refl 9438
law 9439
subst 9425 8674 8696 9437 9440
subst 8690 9309 9074 9423 9441
subst 8690 9074 8699 9308 9442
subst 8690 8699 8667 9073 9443
subst 8682 7468 17 8688 9444
subst 8672 8674 260 8678 9445
mp 8668 8669 9446
intro 9447
mp 8665 1778 9448
intro 9449
gen 9450
mp 8659 1778 9451
intro 9452
dne 9453
mp 8656 1778 9454
intro 9455
gen 9456
mp 630 8651 9457
intro 9458
dne 9459
mp 644 8645 9460
intro 9461
intro 9462
intro 9463
gen 9464
gen 9465
gen 9466
gen 9467
gen 9468
mp 654 8638 9469
intro 9470
+ 3457 17
* 308 9472
+ 112 9473
= 9474 1
* 5 112
* 1 9476
* 17 112
* 1 9478
* 112 112
* 17 9480
* 1 9481
+ 17 9478
+ 5 9483
+ 9482 9484
+ 9479 9485
+ 9477 9486
+ 64 9487
* 5 9472
+ 9489 112
* 9490 306
+ 9491 17
= 1 9492
= 9492 1
+ 9482 9483
+ 9479 9495
+ 9477 9496
+ 64 9497
+ 9498 5
* 5 17
* 5 5246
* 112 127
* 5 9502
* 127 127
* 112 9504
* 5 9505
+ 112 9502
+ 9506 9507
+ 9503 9508
+ 9501 9509
+ 9500 9510
+ 9511 17
= 9512 1
+ 9497 5
+ 64 9514
+ 9510 17
+ 9500 9516
+ 9500 1
= 9517 9518
= 9516 1
+ 9496 5
+ 9477 9521
+ 9509 17
+ 9501 9523
+ 9501 1
= 9524 9525
= 9523 1
+ 9495 5
+ 9479 9528
+ 9508 17
+ 9503 9530
+ 9503 1
= 9531 9532
= 9530 1
+ 9483 5
+ 9482 9535
+ 9507 17
+ 9506 9537
+ 9506 1
= 9538 9539
= 9537 1
+ 5 9478
+ 17 9542
+ 112 25
+ 17 113
= 9544 9545
spec 3874 5 3875
spec 9546 9478 9547
+ 9478 5
+ 17 9549
+ 9502 17
+ 112 9551
= 9552 113
+ 9502 1
+ 1 9502
= 9554 9555
spec 15 9478 1778
spec 9556 5 9557
refl 9550
law 9559
subst 9553 9549 9542 9558 9560
+ 9507 1
+ 112 9554
= 9562 9563
spec 3893 9478 3894
spec 9564 5 9565
subst 9541 9550 9543 9561 9566
subst 9541 9543 9484 9548 9567
refl 9536
law 9569
subst 9540 9535 9484 9568 9570
+ 9508 1
+ 9506 9562
= 9572 9573
* 389 389
* 127 9575
* 17 9576
+ 9577 5
+ 9578 1
+ 9577 8
= 9579 9580
all 9581
spec 23 9482 1778
spec 9582 9483 9583
spec 9574 5 9584
subst 9534 9536 9485 9571 9585
refl 9529
law 9587
subst 9533 9528 9485 9586 9588
+ 9509 1
+ 9503 9572
= 9590 9591
* 17 8691
+ 9593 5
+ 9594 1
+ 9593 8
= 9595 9596
all 9597
spec 23 9479 1778
spec 9598 9495 9599
spec 9592 5 9600
subst 9527 9529 9486 9589 9601
refl 9522
law 9603
subst 9526 9521 9486 9602 9604
+ 9510 1
+ 9501 9590
= 9606 9607
* 17 935
+ 9609 5
+ 9610 1
+ 9609 8
= 9611 9612
all 9613
spec 23 9477 1778
spec 9614 9496 9615
spec 9608 5 9616
subst 9520 9522 9487 9605 9617
refl 9515
law 9619
subst 9519 9514 9487 9618 9620
+ 9511 1
+ 9500 9606
= 9622 9623
+ 9549 1
+ 9478 8
= 9625 9626
all 9627
spec 23 64 1778
spec 9628 9497 9629
spec 9624 5 9630
subst 9513 9515 9488 9621 9631
= 9492 42
= 9491 1
+ 9479 17
+ 64 9635
* 9636 3810
+ 9503 112
+ 9500 9638
* 9639 3866
= 9640 1
+ 64 9477
+ 9642 9496
+ 9500 9501
+ 9644 1
+ 9500 9525
= 9645 9646
spec 9628 9477 9629
spec 9647 9496 9648
* 64 3810
* 9635 3810
+ 9650 9651
* 9500 3866
* 9638 3866
+ 9653 9654
= 9655 1
+ 9642 9651
+ 9644 9654
= 9658 9645
= 9654 1
+ 9479 9482
+ 9661 9483
+ 9503 9506
+ 9663 1
+ 9503 9539
= 9664 9665
spec 9598 9482 9599
spec 9666 9483 9667
* 9479 3810
* 17 3810
+ 9669 9670
* 9503 3866
* 112 3866
+ 9672 9673
= 9674 1
+ 9661 9670
+ 9663 9673
= 9677 9664
= 9673 1
+ 8860 9478
* 112 51
+ 9681 9502
= 9682 9555
spec 53 17 1778
refl 9680
law 9685
subst 9683 8860 17 9684 9686
* 112 233
+ 9681 435
= 9688 9689
* 127 8
+ 3036 2961
= 9691 9692
all 9693
spec 74 17 1778
spec 9694 51 9695
spec 9690 112 9696
subst 9679 9680 9483 9687 9697
refl 9676
law 9699
subst 9678 9670 9483 9698 9700
+ 1 9673
= 9674 9702
= 9672 1
* 9479 51
* 9479 112
+ 9705 9706
* 9503 51
* 9503 127
+ 9708 9709
= 9710 1
+ 9479 9706
+ 9503 9709
= 9713 9532
= 9709 1
* 9478 112
* 1 9716
* 9502 127
* 5 9718
= 9719 59
* 9502 1
* 112 2961
= 9721 9722
all 3752
spec 86 17 1778
spec 9724 112 9725
spec 9723 112 9726
refl 9717
law 9728
subst 9720 9716 9481 9727 9729
* 9503 1
* 5 9721
= 9731 9732
spec 85 9478 3739
spec 9733 112 9734
subst 9715 9717 9482 9730 9735
refl 9712
law 9737
subst 9714 9706 9482 9736 9738
+ 1 9709
= 9710 9740
spec 53 9479 1778
refl 9707
law 9743
subst 9741 9705 9479 9742 9744
subst 9711 9712 9661 9739 9745
* 9503 233
+ 9708 9731
= 9747 9748
* 9593 8
* 9593 5
* 9593 1
+ 9751 9752
= 9750 9753
all 9754
spec 74 9479 1778
spec 9755 51 9756
spec 9749 112 9757
subst 9704 9707 9661 9746 9758
refl 9671
law 9760
subst 9703 9669 9661 9759 9761
subst 9675 9676 9662 9701 9762
* 9638 1
+ 9731 435
= 9764 9765
* 9594 1
+ 9752 59
= 9767 9768
all 9769
spec 80 9479 1778
spec 9770 17 9771
spec 9766 3810 9772
subst 9660 9671 9662 9763 9773
subst 9660 9662 9496 9668 9774
refl 9657
law 9776
subst 9659 9651 9496 9775 9777
+ 1 9654
= 9655 9779
= 9653 1
* 64 51
* 64 112
+ 9782 9783
* 9500 51
* 9500 127
+ 9785 9786
= 9787 1
+ 64 9783
+ 9500 9786
= 9790 9518
* 9500 1
* 5 70
= 9792 9793
spec 85 5 3739
spec 9794 112 9795
refl 9789
law 9797
subst 9791 9783 9477 9796 9798
+ 1 9786
= 9787 9800
spec 53 64 1778
refl 9784
law 9803
subst 9801 9782 64 9802 9804
subst 9788 9789 9642 9799 9805
* 9500 233
+ 9785 9792
= 9807 9808
* 9478 8
* 9478 5
* 9478 1
+ 9811 9812
= 9810 9813
all 9814
spec 74 64 1778
spec 9815 51 9816
spec 9809 112 9817
subst 9781 9784 9642 9806 9818
refl 9652
law 9820
subst 9780 9650 9642 9819 9821
subst 9656 9657 9643 9778 9822
* 9639 1
+ 9792 9764
= 9824 9825
* 9549 1
+ 9812 59
= 9827 9828
all 9829
spec 80 64 1778
spec 9830 9635 9831
spec 9826 3810 9832
subst 9641 9652 9643 9823 9833
subst 9641 9643 9498 9649 9834
* 9636 304
* 9639 306
= 9837 9824
= 306 1
spec 9251 51 9252
= 1 3878
= 3878 1
= 9036 193
add0 112
law 9844
refl 3845
law 9846
subst 9843 3583 112 9845 9847
addS 112 0
law 9849
subst 9842 3845 304 9848 9850
refl 3841
law 9852
subst 9841 3841 304 9851 9853
subst 9839 3841 3810 9840 9854
refl 9836
law 9856
subst 9838 304 3810 9855 9857
* 1 306
= 9491 9859
= 9490 1
+ 64 9479
+ 9862 17
+ 9500 9503
+ 9864 1
+ 9500 9532
= 9865 9866
spec 9628 9479 9629
spec 9867 17 9868
= 9490 3837
= 9489 1
* 1 9542
* 5 25
+ 9500 59
= 9873 9874
spec 73 5 8910
spec 9875 9478 9876
= 9489 59
= 9472 1
= 9472 42
spec 3743 17 3744
refl 610
law 9882
subst 9880 518 9478 9881 9883
subst 9879 9549 9542 9558 9884
refl 613
law 9886
subst 9878 610 9542 9885 9887
subst 9871 9872 9862 9877 9888
refl 614
law 9890
subst 9870 613 9862 9889 9891
subst 9861 9863 9636 9869 9892
refl 615
law 9894
subst 9860 614 9636 9893 9895
subst 9634 9836 9637 9858 9896
subst 9634 9637 9498 9835 9897
refl 616
law 9899
subst 9633 615 9498 9898 9900
subst 9494 9499 9488 9632 9901
subst 9493 616 9488 9902 9900
+ 9482 9542
+ 9479 9904
+ 9477 9905
+ 64 9906
+ 17 9907
+ 17 9502
+ 9506 9909
+ 9503 9910
+ 9501 9911
+ 9500 9912
+ 112 9913
= 9914 1
+ 17 9906
+ 64 9916
+ 112 9912
+ 9500 9918
= 9919 9518
= 9918 1
+ 17 9905
+ 9477 9922
+ 112 9911
+ 9501 9924
= 9925 9525
= 9924 1
+ 17 9904
+ 9479 9928
+ 112 9910
+ 9503 9930
= 9931 9532
= 9930 1
+ 9482 9543
+ 112 9909
+ 9506 9935
= 9936 9539
refl 9934
law 9938
subst 9937 9543 9484 9548 9939
+ 112 9539
+ 9506 113
= 9941 9942
spec 3874 9482 3875
spec 9943 9542 9944
subst 9933 9934 9485 9940 9945
refl 9929
law 9947
subst 9932 9928 9485 9946 9948
+ 112 9532
+ 9503 113
= 9950 9951
spec 3874 9479 3875
spec 9952 9904 9953
subst 9927 9929 9486 9949 9954
refl 9923
law 9956
subst 9926 9922 9486 9955 9957
+ 112 9525
+ 9501 113
= 9959 9960
spec 3874 9477 3875
spec 9961 9905 9962
subst 9921 9923 9487 9958 9963
refl 9917
law 9965
subst 9920 9916 9487 9964 9966
+ 112 9518
+ 9500 113
= 9968 9969
spec 3874 64 3875
spec 9970 9906 9971
subst 9915 9917 9488 9967 9972
= 9474 113
= 9473 1
+ 1 1080
+ 51 9976
* 9977 9542
+ 5 338
+ 51 9979
* 9980 9909
= 9981 1
+ 9477 9661
+ 64 9983
+ 9542 9984
+ 9501 9663
+ 9500 9986
+ 9909 9987
= 9988 1
+ 9482 9478
+ 9479 9990
+ 9477 9991
+ 64 9992
+ 5 9993
+ 9506 9502
+ 9503 9995
+ 9501 9996
+ 9500 9997
+ 17 9998
= 9999 1
+ 5 9992
+ 64 10001
+ 17 9997
+ 9500 10003
= 10004 9518
= 10003 1
+ 5 9991
+ 9477 10007
+ 17 9996
+ 9501 10009
= 10010 9525
= 10009 1
+ 5 9990
+ 9479 10013
+ 17 9995
+ 9503 10015
= 10016 9532
+ 17 9539
+ 9506 25
= 10018 10019
spec 9105 9482 9106
spec 10020 9478 10021
refl 10014
law 10023
subst 10017 10013 9904 10022 10024
+ 17 9532
+ 9503 25
= 10026 10027
spec 9105 9479 9106
spec 10028 9990 10029
subst 10012 10014 9905 10025 10030
refl 10008
law 10032
subst 10011 10007 9905 10031 10033
+ 17 9525
+ 9501 25
= 10035 10036
spec 9105 9477 9106
spec 10037 9991 10038
subst 10006 10008 9906 10034 10039
refl 10002
law 10041
subst 10005 10001 9906 10040 10042
+ 17 9518
+ 9500 25
= 10044 10045
spec 9105 64 9106
spec 10046 9992 10047
subst 10000 10002 9907 10043 10048
+ 9478 9984
+ 5 10050
+ 9502 9987
+ 17 10052
= 10053 25
= 10052 1
+ 9478 9983
+ 64 10056
+ 9502 9986
+ 9500 10058
= 10059 9518
= 10058 1
+ 9478 9661
+ 9477 10062
+ 9502 9663
+ 9501 10064
= 10065 9525
= 10064 1
+ 9478 9482
+ 9479 10068
+ 9502 9506
+ 9503 10070
= 10071 9532
spec 9556 9482 9557
refl 10069
law 10074
subst 10072 10068 9990 10073 10075
+ 9502 9532
+ 9503 9554
= 10077 10078
+ 8691 8
+ 8691 1
+ 5 10081
= 10080 10082
all 10083
spec 34 9478 1778
spec 10084 9479 10085
spec 10079 9482 10086
subst 10067 10069 9991 10076 10087
refl 10063
law 10089
subst 10066 10062 9991 10088 10090
+ 9502 9525
+ 9501 9554
= 10092 10093
spec 10084 9477 10085
spec 10094 9661 10095
subst 10061 10063 9992 10091 10096
refl 10057
law 10098
subst 10060 10056 9992 10097 10099
+ 9502 9518
+ 9500 9554
= 10101 10102
spec 10084 64 10085
spec 10103 9983 10104
subst 10055 10057 9993 10100 10105
refl 10051
law 10107
subst 10054 10050 9993 10106 10108
+ 9909 1
+ 17 9554
= 10110 10111
spec 8764 9478 8765
spec 10112 9984 10113
subst 9989 10051 9994 10109 10114
subst 9989 9994 9907 10049 10115
* 51 9542
* 9976 9542
+ 10117 10118
* 51 9909
* 9979 9909
+ 10120 10121
= 10122 1
+ 9542 10118
+ 9909 10121
= 10125 10110
= 10121 1
+ 9477 9482
+ 9862 10128
+ 9501 9506
+ 9864 10130
= 10131 1
+ 9479 10128
+ 64 10133
+ 9503 10130
+ 9500 10135
= 10136 9518
+ 9503 9525
+ 9501 9532
= 10138 10139
+ 9593 1
+ 5 10141
= 9596 10142
all 10143
spec 34 9479 1778
spec 10144 9477 10145
spec 10140 9482 10146
refl 10134
law 10148
subst 10137 10133 9983 10147 10149
spec 9867 10128 9868
subst 10132 10134 9984 10150 10151
* 1080 9542
+ 9872 10153
* 5 9909
* 338 9909
+ 10155 10156
= 10157 1
+ 9862 10153
+ 9864 10156
= 10160 9865
= 10156 1
* 1080 5
* 1080 9478
+ 10163 10164
* 338 17
* 338 9502
+ 10166 10167
= 10168 1
+ 9477 10164
+ 9501 10167
= 10171 9525
= 10167 1
* 112 9478
* 1 10174
* 127 9502
* 5 10176
= 10177 59
= 10176 1
* 518 112
* 3457 127
= 10181 2879
refl 10180
law 10183
subst 10182 518 9478 9881 10184
= 1 10181
* 3457 1
* 127 435
= 10187 10188
spec 3757 17 3758
spec 10189 112 10190
subst 10186 10180 10174 10191 10184
subst 10179 10180 9716 10185 10192
subst 10179 9716 9481 9727 10193
refl 10175
law 10195
subst 10178 10174 9481 10194 10196
spec 3738 9478 3740
subst 10173 10175 9482 10197 10198
refl 10170
law 10200
subst 10172 10164 9482 10199 10201
+ 1 10167
= 10168 10203
= 10166 1
* 1 148
* 5 146
= 10207 59
spec 3743 5 3744
refl 10206
law 10210
subst 10208 148 9476 10209 10211
spec 3738 5 3740
subst 10205 10206 9477 10212 10213
refl 10165
law 10215
subst 10204 10163 9477 10214 10216
subst 10169 10170 10128 10202 10217
* 338 25
+ 10166 3736
= 10219 10220
* 17 389
* 10222 8
* 10222 5
* 10222 1
+ 10224 10225
= 10223 10226
all 10227
spec 74 1080 1778
spec 10228 5 10229
spec 10221 9478 10230
subst 10162 10165 10128 10218 10231
refl 10159
law 10233
subst 10161 10153 10128 10232 10234
+ 1 10156
= 10157 10236
refl 10154
law 10238
subst 10237 9872 9862 9877 10239
subst 10158 10159 10129 10235 10240
* 9979 1
+ 59 3736
= 10242 10243
spec 79 1080 8936
spec 10244 9542 10245
subst 10127 10154 10129 10241 10246
subst 10127 10129 9984 10152 10247
refl 10124
law 10249
subst 10126 10118 9984 10248 10250
+ 1 10121
= 10122 10252
= 10120 1
* 51 9478
+ 245 10255
* 51 9502
+ 4554 10257
= 10258 1
+ 5 10255
+ 17 10257
= 10261 25
spec 56 9478 1778
refl 10260
law 10264
subst 10262 10255 9478 10263 10265
+ 1 10257
= 10258 10267
spec 56 5 1778
refl 10256
law 10270
subst 10268 245 5 10269 10271
subst 10259 10260 9542 10266 10272
* 51 25
+ 4554 55
= 10274 10275
* 51 8
+ 245 55
= 10277 10278
all 10279
spec 74 51 1778
spec 10280 5 10281
spec 10276 9478 10282
subst 10254 10256 9542 10273 10283
refl 10119
law 10285
subst 10253 10117 9542 10284 10286
subst 10123 10124 9985 10251 10287
* 9980 1
+ 55 10242
= 10289 10290
spec 9025 9976 9026
spec 10291 9542 10292
subst 9982 10119 9985 10288 10293
subst 9982 9985 9907 10116 10294
* 9977 610
* 9980 9472
= 10297 10289
refl 10296
law 10299
subst 10298 610 9542 9885 10300
* 1 9472
= 9473 10302
= 308 1
+ 9976 51
+ 9979 51
= 10306 1
+ 51 1080
+ 1 10308
+ 5 233
+ 51 8
= 10310 10311
spec 34 1 1778
spec 33 51 10313
spec 10312 1080 10314
+ 1080 51
+ 1 10316
+ 338 51
+ 5 10318
= 10319 8
+ 338 1
+ 1 338
= 10321 10322
spec 15 1080 1778
spec 10323 51 10324
refl 10317
law 10326
subst 10320 10316 10308 10325 10327
+ 9979 1
+ 5 10321
= 10329 10330
spec 22 1080 8806
spec 10331 51 10332
subst 10307 10317 10309 10328 10333
subst 10307 10309 9977 10315 10334
s 9976
= 1 10306
+ 9976 0
s 10338
+ 9979 0
s 10340
= 10341 193
add0 9976
law 10343
refl 10339
law 10345
subst 10342 10338 9976 10344 10346
addS 9976 0
law 10348
subst 10307 10339 10336 10347 10349
refl 10305
law 10351
subst 10337 10305 10336 10350 10352
= 308 193
= 307 1
* 3810 1
* 3866 5
= 10357 1
+ 55 435
+ 245 3036
= 10360 1
+ 1 435
+ 5 3036
= 10363 8
refl 10362
law 10365
subst 10364 435 1080 3745 10366
+ 1 3036
= 10360 10368
refl 10359
law 10370
subst 10369 55 1 9407 10371
subst 10361 10362 9976 10367 10372
* 3866 1
+ 55 2961
= 10374 10375
spec 9025 112 9026
spec 10376 1 10377
subst 10358 10359 9976 10373 10378
= 307 64
refl 473
law 10381
subst 10380 304 3810 9855 10382
subst 10355 10356 9976 10379 10383
refl 609
law 10385
subst 10354 473 9976 10384 10386
subst 10304 10336 10305 10353 10387
subst 10304 10305 9977 10335 10388
refl 611
law 10390
subst 10303 609 9977 10389 10391
subst 9975 10296 9978 10301 10392
subst 9975 9978 9907 10295 10393
refl 612
law 10395
subst 9974 611 9907 10394 10396
subst 9475 9908 9488 9973 10397
subst 9475 9488 616 9903 10398
gen 10399
gen 10400
gen 10401
gen 10402
mp 621 9471 10403
intro 10404
imp 588 8211
all 10406
imp 10407 89
all 10408
imp 10409 89
imp 204 10410
all 10411
spec 10411 1 1778
spec 92 1 1778
mp 92 10413 10414
intro 10415
imp 472 8211
all 10417
imp 10418 89
all 10419
imp 10420 89
imp 219 10421
imp 10411 10422
all 10423
= 7 0
imp 10425 89
all 10426
imp 10427 89
imp 10428 599
all 10429
imp 10430 89
all 10431
imp 10432 89
imp 97 10433
ind 10411
* 6 112
s 10436
* 10437 1
* 266 0
s 10439
= 10438 10440
imp 10441 89
all 10442
imp 10443 89
imp 10428 10444
all 10445
spec 10431 0 1778
spec 181 1 1778
imp 97 186
imp 388 10449
imp 108 4665
imp 1359 10451
all 10452
spec 125 193 1778
spec 10453 0 10454
spec 10450 1 10455
mp 10428 10456 1778
spec 97 1 1778
mp 97 10457 10458
mp 180 10448 10459
intro 10460
dne 10461
intro 10462
gen 10463
mp 10446 10447 10464
intro 10465
intro 10466
mp 10434 10435 10467
spec 7427 5 7428
mp 102 10469 7430
mp 219 10470 1778
mp 204 1778 10471
= 7 306
imp 10473 89
all 10474
imp 10475 89
* 6920 17
s 10477
= 8221 10478
imp 10479 89
all 10480
imp 10481 89
imp 10476 10482
all 10483
imp 10484 89
all 10485
imp 10486 89
* 549 5
= 10488 8433
imp 10489 89
all 10490
imp 10491 89
imp 10492 89
all 10493
= 113 112
imp 10495 89
all 10496
imp 10497 89
* 678 5
= 10499 8444
imp 10500 89
all 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
imp 8202 10506
imp 8372 10507
imp 6918 10508
imp 1263 10509
imp 1548 6964
imp 369 10511
all 10512
* 825 5
s 8469
= 10514 10515
imp 10516 89
all 10517
imp 10518 89
imp 10519 89
all 10520
imp 10521 89
imp 219 10522
imp 1897 10523
imp 10513 10524
imp 1613 10525
all 10526
= 59 280
imp 10528 89
all 10529
imp 10530 89
imp 533 10531
imp 369 10532
all 10533
* 857 5
* 6170 1
s 10536
= 10535 10537
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
all 10542
imp 10543 89
imp 219 10544
imp 544 10545
imp 10534 10546
imp 1908 10547
all 10548
all 10549
spec 565 112 1778
spec 10550 17 10551
spec 10527 17 10552
spec 10510 5 10553
mp 529 10554 1778
mp 540 10555 1778
spec 92 17 1778
mp 10498 10556 10557
mp 879 10558 1778
= 7 723
imp 10560 89
all 10561
imp 10562 89
* 8574 17
s 10564
= 8606 10565
imp 10566 89
all 10567
imp 10568 89
imp 10563 10569
all 10570
imp 10571 89
all 10572
imp 10573 89
= 7 927
imp 10575 89
all 10576
imp 10577 89
* 7177 1
* 7208 17
s 10580
= 10579 10581
imp 10582 89
all 10583
imp 10584 89
imp 10578 10585
all 10586
imp 10587 89
all 10588
imp 10589 89
* 127 10565
+ 10591 17
* 8574 10592
s 10593
= 8606 10594
imp 10595 89
all 10596
imp 10597 89
imp 10563 10598
all 10599
* 17 8433
+ 10601 1
spec 10588 10602 1778
* 857 1
= 10604 5
imp 10605 89
all 10606
imp 10607 89
s 8683
* 8270 10609
* 112 10609
+ 10611 5
* 6920 10612
s 10613
= 1 10594
* 8574 1
s 10616
* 127 10617
+ 10618 1
* 8574 10619
s 10620
* 8576 10617
= 10621 10622
* 7208 1
s 10624
* 5 10625
+ 10626 1
* 7208 10627
s 10628
* 7208 5
s 10630
* 10631 10625
= 10629 10632
all 10633
spec 576 6920 1778
spec 10634 112 10635
spec 10623 5 10636
refl 10614
law 10638
subst 10615 10614 10610 10637 10639
= 1 127
imp 10641 89
* 8576 10565
= 8606 10643
imp 10644 89
all 10645
imp 10646 89
* 7208 389
s 10648
= 10604 10649
imp 10650 89
all 10651
imp 10652 89
* 10649 5
= 10604 10654
imp 10655 89
all 10656
imp 10657 89
imp 10653 10658
= 8526 17
imp 10660 89
all 10661
imp 10662 89
= 8526 69
imp 10664 89
all 10665
imp 10666 89
imp 10663 10667
all 10668
* 193 260
s 10670
spec 446 10671 1778
spec 10669 8270 10672
spec 10659 10609 10673
= 7 389
imp 10675 89
all 10676
imp 10677 89
= 10579 10649
imp 10679 89
all 10680
imp 10681 89
imp 8603 10682
spec 10683 1 1778
spec 210 1 1778
spec 209 127 10685
spec 449 1 1778
spec 448 127 10687
mp 10563 10688 1778
mp 1333 10686 10689
mp 10642 10690 1778
mp 10678 10684 10691
mp 8610 10674 10692
mp 10647 1778 10693
intro 10694
* 7208 112
s 10696
* 10649 10697
= 10579 10698
imp 10699 89
all 10700
imp 10701 89
subst 2805 1 127 1778 2807
* 927 280
s 10704
* 10705 1
= 10706 5
imp 10707 89
all 10708
imp 10709 89
* 10609 8270
= 1 10643
* 8576 1
* 1 8576
= 10713 10714
spec 66 8270 1778
spec 10715 10609 10716
refl 10610
law 10718
subst 10712 10610 10711 10717 10719
* 6140 1
= 10721 10565
imp 10722 89
all 10723
imp 10724 89
= 10706 10697
imp 10726 89
all 10727
imp 10728 89
* 10697 5
= 10706 10730
imp 10731 89
all 10732
imp 10733 89
imp 10729 10734
* 1442 862
s 10736
* 10737 1
= 10738 17
imp 10739 89
all 10740
imp 10741 89
= 10738 69
imp 10743 89
all 10744
imp 10745 89
imp 10742 10746
all 10747
spec 446 6111 1778
spec 10748 10609 10749
spec 10735 8270 10750
* 6111 17
= 10752 10609
spec 10723 17 1778
mp 10753 10754 1778
intro 10755
mp 10725 10751 10756
subst 10710 10711 10610 10720 10757
subst 10702 127 1 10703 10758
mp 10647 1778 10759
intro 10760
mp 10642 10695 10761
intro 10762
dne 10763
subst 10608 10610 10614 10640 10764
intro 10765
gen 10766
mp 10600 10603 10767
intro 10768
mp 10590 1778 10769
intro 10770
gen 10771
mp 10491 1778 10772
intro 10773
dne 10774
mp 10574 1778 10775
intro 10776
gen 10777
mp 10494 10559 10778
intro 10779
dne 10780
mp 10487 1778 10781
intro 10782
gen 10783
mp 10409 10472 10784
intro 10785
dne 10786
intro 10787
intro 10788
gen 10789
mp 10424 10468 10790
mp 10412 10416 10791
intro 10792
intro 10793
gen 10794
gen 10795
mp 608 10405 10796
intro 10797
s 148
* 17 10799
+ 10800 5
* 112 10801
s 10802
= 10803 1
* 17 17
* 5 10805
* 1 10806
+ 5077 9500
+ 10807 10808
+ 51 10809
s 518
* 10811 10799
= 1 10812
= 10812 1
+ 51 9500
+ 51 5077
* 10815 10816
+ 51 9478
+ 51 9476
* 10818 10819
= 10820 1
+ 10807 9500
+ 10816 10822
* 5 9481
+ 10824 9478
+ 10819 10825
= 10826 1
+ 5077 10822
+ 51 10828
+ 9476 10825
+ 51 10830
= 10831 233
+ 10824 1
+ 9476 10833
+ 9476 1
+ 10824 10835
= 10834 10836
+ 5246 8
+ 5246 1
+ 5 10839
= 10838 10840
all 10841
spec 34 5077 1778
spec 10842 10807 10843
spec 10837 9500 10844
refl 10829
law 10846
subst 10832 10828 10809 10845 10847
+ 10819 1
+ 51 10835
= 10849 10850
+ 9021 1
= 10852 10311
all 10853
spec 23 51 1778
spec 10854 5077 10855
spec 10851 10822 10856
subst 10827 10829 10810 10848 10857
* 51 10816
* 9500 10816
+ 10859 10860
* 51 10819
* 9478 10819
+ 10862 10863
= 10864 1
+ 10816 10860
+ 10819 10863
= 10867 10849
= 10863 1
+ 9500 10807
+ 9478 1
+ 1 9478
= 10871 10872
spec 15 9500 1778
spec 10873 10807 10874
* 9500 5077
+ 9785 10876
* 9478 51
* 9478 9476
+ 10878 10879
= 10880 1
+ 9500 10876
+ 9478 10879
= 10883 10871
= 10879 1
* 1 10805
* 5 10886
* 5 9480
* 17 10888
= 10889 1
* 64 10805
spec 9794 10805 9795
* 59 10805
* 69 9480
* 1 9480
= 10894 10895
= 70 5077
spec 66 5 1778
spec 10897 1 10898
refl 10893
law 10900
subst 10896 59 64 10899 10901
= 1 10894
* 148 1
* 112 59
= 10904 10905
all 10906
spec 86 5 1778
spec 10907 1 10908
spec 84 10805 10909
subst 10903 10893 10887 10910 10901
subst 10890 10893 10891 10902 10911
subst 10890 10891 10807 10892 10912
* 17 5077
* 5 10914
* 112 9476
* 17 10916
= 10917 70
= 10916 1
* 5077 17
* 9476 1
* 5 435
= 10921 10922
spec 85 17 3739
spec 10923 17 10924
* 70 17
* 148 112
= 10927 1080
= 435 1080
spec 66 17 1778
spec 10929 1 10930
refl 10926
law 10932
subst 10928 70 5077 10931 10933
= 1 10927
spec 9724 1 9725
spec 10906 17 10936
subst 10935 10926 10914 10937 10933
subst 10919 10926 10920 10934 10938
subst 10919 10920 10886 10925 10939
refl 10915
law 10941
subst 10918 10914 10886 10940 10942
* 17 435
= 9812 10944
spec 10907 17 10908
spec 10945 5077 10946
subst 10885 10915 10887 10943 10947
subst 10885 10887 10807 10913 10948
refl 10882
law 10950
subst 10884 10876 10807 10949 10951
+ 1 10879
= 10880 10953
spec 53 9500 1778
refl 10877
law 10956
subst 10954 9785 9500 10955 10957
subst 10881 10882 10870 10952 10958
* 9478 233
+ 10878 9812
= 10960 10961
* 9502 8
* 9502 5
+ 10964 9721
= 10963 10965
all 10966
spec 74 9500 1778
spec 10967 51 10968
spec 10962 5077 10969
subst 10869 10877 10870 10959 10970
subst 10869 10870 10822 10875 10971
refl 10866
law 10973
subst 10868 10860 10822 10972 10974
+ 1 10863
= 10864 10976
= 10862 1
* 51 51
* 51 5077
+ 10979 10980
* 51 9476
+ 10979 10982
= 10983 1
+ 51 10980
+ 51 10982
= 10986 233
spec 56 5077 1778
refl 10985
law 10989
subst 10987 10980 5077 10988 10990
+ 1 10982
= 10983 10992
spec 56 51 1778
refl 10981
law 10995
subst 10993 10979 51 10994 10996
subst 10984 10985 10816 10991 10997
* 51 233
+ 10979 55
= 10999 11000
spec 10280 51 10281
spec 11001 5077 11002
subst 10978 10981 10816 10998 11003
refl 10861
law 11005
subst 10977 10859 10816 11004 11006
subst 10865 10866 10823 10975 11007
* 10818 1
+ 55 9812
= 11009 11010
spec 9025 9500 9026
spec 11011 10816 11012
subst 10821 10861 10823 11008 11013
subst 10821 10823 10810 10858 11014
* 10815 567
* 10818 10799
= 11017 11009
= 10799 1
+ 5077 51
+ 1 9476
= 10835 11021
spec 15 5077 1778
spec 11022 51 11023
s 5077
+ 9476 51
= 1 11026
= 11026 1
+ 5077 0
s 11029
+ 9476 0
s 11031
= 11032 193
add0 5077
law 11034
refl 11030
law 11036
subst 11033 11029 5077 11035 11037
addS 5077 0
law 11039
subst 11028 11030 11025 11038 11040
refl 11020
law 11042
subst 11027 11020 11025 11041 11043
= 10799 193
refl 567
law 11046
subst 11045 70 5077 10931 11047
subst 11019 11025 11020 11044 11048
subst 11019 11020 10816 11024 11049
refl 11016
law 11051
subst 11018 567 10816 11050 11052
* 1 10799
= 10812 11054
= 10811 1
+ 9500 51
spec 10873 51 10874
s 9500
+ 9478 51
= 1 11060
= 11060 1
+ 9500 0
s 11063
+ 9478 0
s 11065
= 11066 193
add0 9500
law 11068
refl 11064
law 11070
subst 11067 11063 9500 11069 11071
addS 9500 0
law 11073
subst 11062 11064 11059 11072 11074
refl 11057
law 11076
subst 11061 11057 11059 11075 11077
= 10811 193
spec 10929 5 10930
refl 572
law 11081
subst 11079 69 9500 11080 11082
subst 11056 11059 11057 11078 11083
subst 11056 11057 10815 11058 11084
refl 573
law 11086
subst 11055 572 10815 11085 11087
subst 10814 11016 10817 11053 11088
subst 10814 10817 10810 11015 11089
subst 10813 573 10810 11090 11087
+ 10809 51
+ 9476 9478
+ 10824 11093
+ 11094 51
= 11095 1
+ 51 10808
+ 10807 11097
+ 10824 233
+ 51 10833
= 11099 11100
* 17 9505
+ 11102 8
+ 11102 1
+ 5 11104
= 11103 11105
all 11106
spec 34 10807 1778
spec 11107 51 11108
spec 11101 10808 11109
+ 10808 51
+ 10807 11111
+ 11093 51
+ 10824 11113
= 11114 10833
= 11113 1
+ 5077 10815
+ 9476 233
= 11118 10850
spec 10842 51 10843
spec 11119 9500 11120
+ 5077 11057
+ 9476 11060
= 11123 10835
refl 11122
law 11125
subst 11124 11057 10815 11058 11126
+ 11093 1
+ 9476 10871
= 11128 11129
+ 5246 5
+ 11131 1
= 11132 10838
all 11133
spec 23 5077 1778
spec 11134 9500 11135
spec 11130 51 11136
subst 11116 11122 11117 11127 11137
subst 11116 11117 11097 11121 11138
refl 11112
law 11140
subst 11115 11111 11097 11139 11141
+ 11094 1
+ 10824 11128
= 11143 11144
+ 11102 5
+ 11146 1
= 11147 11103
all 11148
spec 23 10807 1778
spec 11149 10808 11150
spec 11145 51 11151
subst 11096 11112 11098 11142 11152
subst 11096 11098 10810 11110 11153
s 10809
= 1 11095
+ 10809 0
s 11157
+ 11094 0
s 11159
= 11160 193
add0 10809
law 11162
refl 11158
law 11164
subst 11161 11157 10809 11163 11165
addS 10809 0
law 11167
subst 11096 11158 11155 11166 11168
refl 11092
law 11170
subst 11156 11092 11155 11169 11171
= 10803 193
= 10802 1
* 1 9500
+ 11175 5
+ 1 11176
* 17 11177
* 5 9478
+ 11179 17
+ 5 11180
* 112 11181
= 11182 1
* 17 11176
+ 70 11184
* 112 11180
+ 148 11186
= 11187 1
+ 5077 11184
+ 9476 11186
= 11190 10835
= 11186 1
* 17 11175
+ 11193 69
* 112 11179
+ 11195 518
= 11196 1
+ 10807 69
+ 10824 518
= 11199 10833
refl 11198
law 11201
subst 11200 69 9500 11080 11202
+ 1 518
= 11196 11204
= 11195 1
* 17 9500
* 1 11207
* 5 10174
= 11209 59
= 10174 1
* 9500 17
spec 10945 17 10946
* 69 17
= 10180 1080
refl 11214
law 11216
subst 11215 69 9500 11080 11217
= 1 10180
* 518 1
* 112 70
= 11220 11221
spec 9724 5 9725
spec 11222 17 11223
subst 11219 11214 11207 11224 11217
subst 11211 11214 11212 11218 11225
subst 11211 11212 10806 11213 11226
refl 11208
law 11228
subst 11210 11207 10806 11227 11229
* 5077 9500
spec 10923 9500 10924
* 70 9500
* 148 9478
= 11234 9479
refl 11233
law 11236
subst 11235 70 5077 10931 11237
= 1 11234
spec 10906 9500 10936
subst 11239 11233 11193 11240 11237
subst 11206 11233 11231 11238 11241
subst 11206 11231 11208 11232 11242
subst 11206 11208 10807 11230 11243
refl 11194
law 11245
subst 11205 11193 10807 11244 11246
subst 11197 11198 10822 11203 11247
+ 11179 1
* 112 11249
+ 11195 435
= 11250 11251
spec 9694 11175 9695
spec 11252 5 11253
subst 11192 11194 10822 11248 11254
refl 11189
law 11256
subst 11191 11184 10822 11255 11257
+ 1 11186
= 11187 11259
refl 11185
law 11261
subst 11260 70 5077 10931 11262
subst 11188 11189 10828 11258 11263
spec 9694 1 9695
spec 8873 11176 11265
subst 11183 11185 10828 11264 11266
subst 11183 10828 10809 10845 11267
= 10802 435
= 10801 1
+ 11176 1
+ 11180 5
= 11272 1
+ 11175 13
+ 11179 8
+ 5 11249
= 11275 11276
* 17 9502
+ 11278 8
+ 11278 1
+ 5 11280
= 11279 11281
all 11282
spec 34 11175 1778
spec 11283 1 11284
spec 11277 5 11285
+ 11175 8
+ 11179 18
= 11288 11249
refl 11287
law 11290
subst 11289 8 13 9063 11291
+ 11180 1
+ 11179 25
= 11293 11294
+ 11278 5
+ 11296 1
= 11297 11279
all 11298
spec 23 11175 1778
spec 11299 5 11300
spec 11295 1 11301
subst 11273 11287 11274 11292 11302
subst 11273 11274 11177 11286 11303
= 10801 13
= 10800 1
* 5 10816
* 17 10819
= 11308 1
+ 5 11175
spec 8180 11175 8181
* 5 5077
+ 8857 11312
* 17 9476
+ 8860 11314
= 11315 1
+ 5 11312
+ 17 11314
= 11318 25
= 11314 1
* 64 17
spec 9794 17 9795
* 59 17
* 69 112
= 11324 1080
refl 11323
law 11326
subst 11325 59 64 10899 11327
= 1 11324
spec 84 17 10909
subst 11329 11323 11312 11330 11327
subst 11320 11323 11321 11328 11331
subst 11320 11321 11175 11322 11332
refl 11317
law 11334
subst 11319 11312 11175 11333 11335
+ 1 11314
= 11315 11337
refl 11313
law 11339
subst 11338 8857 5 3550 11340
subst 11316 11317 11310 11336 11341
spec 8889 5077 8890
subst 11309 11313 11310 11342 11343
subst 11309 11310 11176 11311 11344
= 10800 70
refl 568
law 11347
subst 11346 567 10816 11050 11348
subst 11306 11307 11176 11345 11349
refl 569
law 11351
subst 11305 568 11176 11350 11352
subst 11270 11271 11177 11304 11353
refl 570
law 11355
subst 11269 569 11177 11354 11356
subst 11174 11178 10809 11268 11357
refl 571
law 11359
subst 11173 570 10809 11358 11360
subst 10804 11155 11092 11172 11361
subst 10804 11092 10810 11154 11362
subst 10804 10810 573 11091 11363
gen 11364
gen 11365
gen 11366
mp 577 10798 11367
intro 11368
* 5488 5
* 6111 1
s 11371
= 11370 11372
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
= 58 389
imp 11380 89
all 11381
spec 6917 193 1778
spec 425 1 1778
mp 425 11383 11384
imp 794 186
imp 6768 11386
spec 10453 17 10454
spec 11387 112 11388
+ 193 5
= 11390 17
spec 586 5 1778
+ 6 17
= 11393 1
+ 51 13
+ 168 5
= 1 11396
= 11396 1
+ 3808 5
= 11399 1
+ 51 18
= 11401 233
refl 10311
law 11403
subst 11402 8 13 9063 11404
+ 3808 1
+ 51 25
= 11406 11407
spec 10854 5 10855
spec 11408 1 11409
subst 11400 10311 11395 11405 11410
= 11396 13
= 168 1
+ 5 51
spec 8180 51 8181
= 1 3836
= 3836 1
+ 5 0
s 11418
= 3844 193
add0 5
law 11421
refl 11419
law 11423
subst 11420 11418 5 11422 11424
addS 5 0
law 11426
subst 11417 11419 6 11425 11427
refl 11414
law 11429
subst 11416 11414 6 11428 11430
subst 11413 11414 9021 11415 11431
refl 7
law 11433
subst 11412 6 9021 11432 11434
subst 11398 10852 11395 11411 11435
subst 11397 7 11395 11436 11434
+ 233 5
spec 10854 1 10855
spec 10853 5 11439
= 11393 42
= 6 1
+ 1 51
spec 15 1 1778
spec 14 51 11444
= 1 11414
= 11414 1
+ 1 0
s 11448
= 11419 193
add0 1
law 11451
refl 11449
law 11453
subst 11450 11448 1 11452 11454
addS 1 0
law 11456
subst 11447 11449 193 11455 11457
refl 11443
law 11459
subst 11446 11443 193 11458 11460
subst 11442 11443 233 11445 11461
refl 11390
law 11463
subst 11441 193 233 11462 11464
subst 11394 11438 11395 11440 11465
subst 11394 11395 7 11437 11466
subst 11394 7 17 1778 11467
mp 11391 11392 11468
intro 11469
mp 588 11389 11470
mp 1839 11471 1778
mp 8202 11385 11472
* 7059 5
s 10721
= 11474 11475
imp 11476 89
all 11477
imp 11478 89
imp 11479 89
all 11480
imp 11481 89
* 5488 1
* 5487 5487
* 5487 11484
s 11485
= 11483 11486
imp 11487 89
all 11488
= 233 5487
imp 11490 89
all 11491
imp 11492 89
spec 516 545 1778
= 233 307
imp 11495 89
all 11496
imp 11497 89
imp 369 11498
imp 8380 11499
spec 433 168 1778
spec 11500 389 11501
mp 8376 11502 8411
mp 1613 11503 1778
mp 11493 11494 11504
* 723 280
s 11506
* 11507 5
s 10706
= 11508 11509
imp 11510 89
all 11511
imp 11512 89
imp 11513 89
all 11514
imp 11515 89
* 306 17
* 306 7058
* 11517 11518
+ 11519 5
* 7059 11520
= 11521 11475
imp 11522 89
all 11523
imp 11524 89
* 304 5487
* 3103 11526
+ 11527 1
spec 11514 11528 1778
* 5488 11528
* 6111 11527
s 11531
= 11530 11532
spec 11523 11527 1778
= 11521 1
* 5488 11527
+ 11536 11483
* 7059 11519
+ 11538 11474
= 11539 1
+ 11536 11486
* 7058 7058
* 7058 11542
s 11543
+ 11538 11544
= 11545 1
* 677 11527
s 11547
+ 11536 11548
* 6049 11519
s 11550
+ 11538 11551
= 11552 1
+ 5488 677
* 11554 11527
s 11555
+ 7059 6049
* 11557 11519
s 11558
* 1 11519
s 11560
= 11559 11561
= 1 6140
= 6140 1
+ 304 168
* 11565 260
s 11566
+ 306 304
* 11568 683
s 11569
= 11570 1
+ 5487 677
s 11572
= 1 11557
+ 7059 1
+ 7058 1
s 11576
= 11575 11577
spec 11 5487 1778
spec 11578 677 11579
refl 11554
law 11581
subst 11574 11554 11573 11580 11582
= 11570 193
* 11568 1
+ 730 473
= 11585 11586
+ 723 5
* 11588 1
+ 7656 59
= 11589 11590
all 11591
spec 80 304 1778
spec 11592 168 11593
spec 11587 260 11594
refl 11567
law 11596
subst 11584 11566 11572 11595 11597
subst 11571 11573 11554 11583 11598
s 3632
= 6140 11600
+ 304 17
s 11602
= 1 11568
addS 304 17
law 11605
refl 11565
law 11607
subst 11604 11565 11603 11606 11608
= 723 193
+ 306 112
= 1 11611
refl 11602
law 11613
subst 11612 11602 127 1778 11614
refl 306
law 11616
subst 11610 127 11602 11615 11617
subst 9032 11603 11565 11609 11618
refl 6111
law 11620
subst 11601 306 11565 11619 11621
subst 11564 11567 11554 11599 11622
subst 11563 6111 11554 11623 11621
refl 11556
law 11625
subst 11562 11554 6111 11624 11626
+ 11536 11547
s 11628
+ 11538 11550
s 11630
= 11631 193
= 1 11558
* 11557 1
* 7059 1
* 6049 1
+ 11635 11636
= 11634 11637
+ 11507 5
* 11639 1
* 11507 1
+ 11641 59
= 11640 11642
all 11643
spec 80 5488 1778
spec 11644 677 11645
spec 11638 11527 11646
refl 11555
law 11648
subst 11633 11555 11628 11647 11649
refl 11629
law 11651
subst 11632 11628 11555 11650 11652
addS 11536 11547
law 11654
subst 11553 11629 11556 11653 11655
subst 11553 11556 11532 11627 11656
+ 11538 193
= 11545 11658
= 1 11550
= 11550 1
* 168 3103
* 260 11526
* 11662 11663
* 683 11518
* 1 11665
= 11666 11543
* 304 11517
= 1 11668
= 11668 1
* 168 5
* 304 11671
* 304 17
* 306 11673
= 11674 730
refl 11672
law 11676
subst 11675 11671 260 1778 11677
+ 11179 9476
+ 9500 11679
+ 5 11680
= 1 11674
= 11674 1
+ 5 9500
* 3810 11684
* 3866 9483
= 11686 1
+ 11684 11679
+ 9483 1
+ 17 10871
= 11689 11690
spec 8764 9500 8765
spec 11691 11679 11692
* 51 11684
* 112 11684
+ 11694 11695
* 51 9483
* 127 9483
+ 11697 11698
= 11699 1
+ 11684 11695
+ 9483 11698
= 11702 11689
= 11698 1
+ 9476 11179
+ 1 5246
= 10839 11706
spec 15 9476 1778
spec 11707 11179 11708
* 112 9500
+ 148 11710
* 127 9478
+ 146 11712
= 11713 1
+ 9476 11710
+ 5246 11712
= 11716 10839
= 11712 1
* 5 518
* 17 3457
= 11720 70
refl 11719
law 11722
subst 11721 518 9478 9881 11723
* 9476 17
* 5246 1
* 17 2961
= 11726 11727
spec 10907 112 10908
spec 11728 17 11729
* 148 17
* 146 112
= 11732 1080
refl 11731
law 11734
subst 11733 148 9476 10209 11735
= 1 11732
* 146 1
* 127 70
= 11738 11739
spec 3757 5 3758
spec 11740 17 11741
subst 11737 11731 11710 11742 11735
subst 11718 11731 11725 11736 11743
subst 11718 11725 11719 11730 11744
subst 11718 11719 11179 11724 11745
refl 11715
law 11747
subst 11717 11710 11179 11746 11748
+ 1 11712
= 11713 11750
refl 11711
law 11752
subst 11751 148 9476 10209 11753
subst 11714 11715 11705 11749 11754
* 127 25
+ 146 2961
= 11756 11757
* 389 8
+ 3753 2966
= 11759 11760
all 11761
spec 74 112 1778
spec 11762 5 11763
spec 11758 9500 11764
subst 11704 11711 11705 11755 11765
subst 11704 11705 11679 11709 11766
refl 11701
law 11768
subst 11703 11695 11679 11767 11769
+ 1 11698
= 11699 11771
= 11697 1
* 51 9500
+ 245 11774
+ 4554 10255
= 11776 1
+ 5 11774
+ 17 10255
= 11779 25
spec 56 9500 1778
refl 11778
law 11782
subst 11780 11774 9500 11781 11783
+ 1 10255
= 11776 11785
refl 11775
law 11787
subst 11786 245 5 10269 11788
subst 11777 11778 11684 11784 11789
spec 10276 9500 10282
subst 11773 11775 11684 11790 11791
refl 11696
law 11793
subst 11772 11694 11684 11792 11794
subst 11700 11701 11688 11770 11795
spec 10376 11684 10377
subst 11687 11696 11688 11796 11797
subst 11687 11688 11681 11693 11798
* 3810 11671
* 3866 11673
= 11801 10374
= 11673 1
* 3808 5
* 3810 17
= 11805 1
+ 245 69
+ 4554 518
= 11808 1
+ 5 69
+ 17 518
= 11811 25
refl 11810
law 11813
subst 11812 69 9500 11080 11814
= 11808 11204
refl 11807
law 11817
subst 11816 245 5 10269 11818
subst 11809 11810 11684 11815 11819
= 10356 10359
spec 9025 17 9026
spec 11821 5 11822
subst 11806 11807 11684 11820 11823
= 11673 5077
refl 11671
law 11826
subst 11825 168 3808 3856 11827
subst 11803 11804 11684 11824 11828
refl 11800
law 11830
subst 11802 11671 11684 11829 11831
* 1 11673
= 11674 11833
subst 11834 304 3810 9855 11677
subst 11683 11800 11685 11832 11835
subst 11683 11685 11681 11799 11836
subst 11682 11672 11681 11837 11677
+ 5 9476
* 3808 11839
+ 17 5246
* 3810 11841
= 11842 1
+ 9500 11179
+ 11839 11844
+ 9478 11278
+ 11841 11846
= 11847 1
+ 9476 11844
+ 5 11849
+ 5246 11846
+ 17 11851
= 11852 25
= 11851 1
+ 9500 11705
+ 5246 11278
+ 9478 11856
= 11857 10871
refl 11855
law 11859
subst 11858 11705 11679 11709 11860
+ 5246 10871
+ 9478 10839
= 11862 11863
+ 935 8
+ 935 1
+ 5 11866
= 11865 11867
all 11868
spec 34 9476 1778
spec 11869 9500 11870
spec 11864 11179 11871
subst 11854 11855 11680 11861 11872
refl 11850
law 11874
subst 11853 11849 11680 11873 11875
+ 11841 1
+ 17 10839
= 11877 11878
spec 8764 9476 8765
spec 11879 11844 11880
subst 11848 11850 11681 11876 11881
* 51 11839
* 17 11839
+ 11883 11884
* 51 11841
* 112 11841
+ 11886 11887
= 11888 1
+ 11839 11884
+ 11841 11887
= 11891 11877
= 11887 1
+ 69 11314
* 112 5246
+ 518 11895
= 11896 1
+ 9500 11314
+ 9478 11895
= 11899 10871
= 11895 1
* 9500 112
spec 10945 112 10946
* 518 127
= 11904 2879
refl 11324
law 11906
subst 11905 69 9500 11080 11907
= 1 11904
spec 11222 112 11223
subst 11909 11324 11314 11910 11907
subst 11901 11324 11902 11908 11911
subst 11901 11902 11179 11903 11912
refl 11898
law 11914
subst 11900 11314 11179 11913 11915
+ 1 11895
= 11896 11917
refl 11894
law 11919
subst 11918 69 9500 11080 11920
subst 11897 11898 11844 11916 11921
* 112 25
+ 518 435
= 11923 11924
spec 9694 5 9695
spec 11925 9476 11926
subst 11893 11894 11844 11922 11927
refl 11890
law 11929
subst 11892 11884 11844 11928 11930
+ 1 11887
= 11888 11932
= 11886 1
+ 245 10982
* 51 5246
+ 4554 11936
= 11937 1
+ 5 10982
+ 17 11936
= 11940 25
spec 56 9476 1778
refl 11939
law 11943
subst 11941 10982 9476 11942 11944
+ 1 11936
= 11937 11946
refl 11935
law 11948
subst 11947 245 5 10269 11949
subst 11938 11939 11839 11945 11950
spec 10276 9476 10282
subst 11934 11935 11839 11951 11952
refl 11885
law 11954
subst 11933 11883 11839 11953 11955
subst 11889 11890 11845 11931 11956
spec 11821 11839 11822
subst 11843 11885 11845 11957 11958
subst 11843 11845 11681 11882 11959
* 3808 3103
* 3810 11517
= 11962 10356
= 11517 1
* 3810 5
* 3866 17
= 11966 1
+ 245 148
+ 4554 146
= 11969 1
+ 5 148
+ 17 146
= 11972 25
refl 11971
law 11974
subst 11973 148 9476 10209 11975
+ 1 146
= 11969 11977
refl 11968
law 11979
subst 11978 245 5 10269 11980
subst 11970 11971 11839 11976 11981
spec 10376 5 10377
subst 11967 11968 11839 11982 11983
= 11517 5077
refl 3103
law 11986
subst 11985 304 3810 9855 11987
subst 11964 11965 11839 11984 11988
refl 11961
law 11990
subst 11963 3103 11839 11989 11991
* 1 11517
= 11668 11993
refl 11662
law 11995
subst 11994 168 3808 3856 11996
subst 11670 11961 11840 11992 11997
subst 11670 11840 11681 11960 11998
subst 11670 11681 11672 11838 11999
subst 11670 11672 5487 11678 12000
subst 11669 11662 5487 12001 11996
* 7058 1
= 12003 11543
= 1 11665
= 11665 1
* 260 304
* 12007 5487
* 683 306
* 12009 7058
* 1 7058
= 12010 12011
* 683 1
= 12013 3632
spec 66 260 1778
spec 12014 304 12015
refl 12008
law 12017
subst 12012 12007 5487 12016 12018
= 1 12010
* 12009 1
* 683 730
= 12021 12022
* 280 5
* 12024 1
* 280 59
= 12025 12026
all 12027
spec 86 260 1778
spec 12028 304 12029
spec 12023 5487 12030
subst 12020 12008 11663 12031 12018
subst 12006 12008 11484 12019 12032
refl 11663
law 12034
subst 12005 11663 11484 12033 12035
refl 11485
law 12037
subst 12004 11484 11663 12036 12038
subst 11667 5487 11662 12002 12039
* 11517 1
* 6049 12041
* 11668 12013
= 12042 12043
* 6095 59
* 280 1
* 307 12046
= 12045 12047
all 12048
* 4468 59
* 1053 70
= 12050 12051
all 12052
all 12053
spec 524 168 1778
spec 12054 260 12055
spec 12049 3103 12056
spec 12044 11526 12057
subst 11661 11664 11485 12040 12058
refl 11547
law 12060
subst 11660 11547 11485 12059 12061
refl 11541
law 12063
subst 11659 11485 11547 12062 12064
subst 11546 11549 11532 11657 12065
+ 11538 1
= 11539 12067
refl 11537
law 12069
subst 12068 11483 11486 1778 12070
subst 11540 11541 11532 12066 12071
+ 11519 1
* 7059 12073
+ 11538 11635
= 12074 12075
* 11507 8
+ 11508 11641
= 12077 12078
all 12079
spec 74 5488 1778
spec 12080 11527 12081
spec 12076 1 12082
subst 11535 11537 11532 12072 12083
mp 11533 11534 12084
intro 12085
mp 11525 11529 12086
intro 12087
mp 11516 1778 12088
intro 12089
gen 12090
mp 11489 11505 12091
intro 12092
dne 12093
mp 11482 1778 12094
intro 12095
gen 12096
mp 11382 11473 12097
intro 12098
dne 12099
mp 11379 1778 12100
intro 12101
gen 12102
mp 218 1778 12103
intro 12104
dne 12105
intro 12106
intro 12107
intro 12108
intro 12109
gen 12110
gen 12111
gen 12112
gen 12113
mp 566 11369 12114
intro 12115
* 3457 69
= 12117 1
* 112 83
* 112 69
* 127 12120
= 12121 1
* 112 9793
* 146 148
= 1 12124
spec 11740 70 11741
refl 520
law 12127
subst 12125 520 12123 12126 12128
= 12121 2961
= 12120 1
* 17 148
= 1 12132
= 12132 1
= 12132 70
refl 9793
law 12136
subst 12135 70 5077 10931 12137
subst 12134 11312 11175 11333 12138
subst 12133 9793 11175 12139 12137
* 17 64
= 11710 1
* 1 69
= 11719 59
refl 12143
law 12145
subst 12144 69 9500 11080 12146
* 5077 5
spec 10923 5 10924
* 70 5
= 11731 5077
refl 12150
law 12152
subst 12151 70 5077 10931 12153
= 1 11731
spec 10906 5 10936
subst 12155 12150 12141 12156 12153
subst 12142 12150 12148 12154 12157
subst 12142 12148 12143 12149 12158
subst 12142 12143 11175 12147 12159
= 12120 435
refl 83
law 12162
subst 12161 59 64 10899 12163
subst 12131 12141 11175 12160 12164
subst 12131 11175 9793 12140 12165
refl 12119
law 12167
subst 12130 83 9793 12166 12168
subst 12122 12123 520 12129 12169
spec 10189 59 10190
subst 12118 12119 520 12170 12171
gen 12172
gen 12173
gen 12174
gen 12175
mp 525 12116 12176
intro 12177
spec 507 1 1778
mp 369 12179 1778
* 168 1
* 17 10805
s 12182
= 12181 12183
imp 12184 89
all 12185
imp 12186 89
s 59
* 6 12188
= 12189 511
spec 12185 12188 1778
s 64
* 193 12192
* 1 1
* 1 12194
s 12195
= 12193 12196
subst 2915 5 193 1778 2923
* 6 5
s 12199
* 5729 12200
= 12201 1
+ 12194 12195
+ 12194 12203
+ 12194 12204
+ 1 12205
+ 1 12206
+ 1 12207
+ 51 12208
+ 51 12209
* 193 193
* 193 12211
s 12212
* 6 6
* 6 12214
s 12215
= 1 12216
= 12216 1
+ 12209 51
+ 509 510
+ 509 12220
+ 509 12221
+ 5 12222
+ 5 12223
+ 5 12224
+ 51 12225
+ 12226 51
= 12227 1
+ 12208 51
+ 51 12229
+ 12225 51
+ 51 12231
= 12232 233
= 12231 1
+ 51 12207
+ 1 12235
spec 10312 12207 10314
+ 12207 51
+ 1 12238
+ 12224 51
+ 5 12240
= 12241 8
= 12240 1
+ 51 12206
+ 1 12244
spec 10312 12206 10314
+ 12206 51
+ 1 12247
+ 12223 51
+ 5 12249
= 12250 8
= 12249 1
+ 51 12205
+ 1 12253
spec 10312 12205 10314
+ 12205 51
+ 1 12256
+ 12222 51
+ 5 12258
= 12259 8
= 12258 1
+ 51 12204
+ 12194 12262
+ 509 233
+ 509 1
+ 51 12265
= 12264 12266
+ 10805 8
+ 10805 1
+ 5 12269
= 12268 12270
all 12271
spec 34 12194 1778
spec 12272 51 12273
spec 12267 12204 12274
+ 12204 51
+ 12194 12276
+ 12221 51
+ 509 12278
= 12279 12265
= 12278 1
+ 51 12203
+ 12194 12282
spec 12267 12203 12274
+ 12203 51
+ 12194 12285
+ 12220 51
+ 509 12287
= 12288 12265
= 12287 1
+ 51 12195
+ 12194 12291
spec 12267 12195 12274
+ 12195 51
+ 12194 12294
+ 510 51
+ 509 12296
= 12297 12265
+ 510 1
+ 1 510
= 12299 12300
spec 15 12195 1778
spec 12301 51 12302
refl 12295
law 12304
subst 12298 12294 12291 12303 12305
+ 12220 1
+ 509 12299
= 12307 12308
+ 10805 5
+ 12310 1
= 12311 12268
all 12312
spec 23 12194 1778
spec 12313 12195 12314
spec 12309 51 12315
subst 12290 12295 12292 12306 12316
subst 12290 12292 12282 12293 12317
refl 12286
law 12319
subst 12289 12285 12282 12318 12320
+ 12221 1
+ 509 12307
= 12322 12323
spec 12313 12203 12314
spec 12324 51 12325
subst 12281 12286 12283 12321 12326
subst 12281 12283 12262 12284 12327
refl 12277
law 12329
subst 12280 12276 12262 12328 12330
+ 12222 1
+ 509 12322
= 12332 12333
spec 12313 12204 12314
spec 12334 51 12335
subst 12261 12277 12263 12331 12336
subst 12261 12263 12253 12275 12337
refl 12257
law 12339
subst 12260 12256 12253 12338 12340
+ 12223 1
+ 5 12332
= 12342 12343
spec 22 12205 8806
spec 12344 51 12345
subst 12252 12257 12254 12341 12346
subst 12252 12254 12244 12255 12347
refl 12248
law 12349
subst 12251 12247 12244 12348 12350
+ 12224 1
+ 5 12342
= 12352 12353
spec 22 12206 8806
spec 12354 51 12355
subst 12243 12248 12245 12351 12356
subst 12243 12245 12235 12246 12357
refl 12239
law 12359
subst 12242 12238 12235 12358 12360
+ 12225 1
+ 5 12352
= 12362 12363
spec 22 12207 8806
spec 12364 51 12365
subst 12234 12239 12236 12361 12366
subst 12234 12236 12209 12237 12367
refl 12230
law 12369
subst 12233 12229 12209 12368 12370
+ 12226 1
+ 51 12362
= 12372 12373
spec 10854 12208 10855
spec 12374 51 12375
subst 12228 12230 12210 12371 12376
s 12209
= 1 12227
+ 12209 0
s 12380
+ 12226 0
s 12382
= 12383 193
add0 12209
law 12385
refl 12381
law 12387
subst 12384 12380 12209 12386 12388
addS 12209 0
law 12390
subst 12228 12381 12378 12389 12391
refl 12219
law 12393
subst 12379 12219 12378 12392 12394
= 12216 193
= 12215 1
+ 1 12194
+ 1 12398
+ 51 12399
* 233 12400
+ 5 509
+ 5 12402
+ 51 12403
* 9021 12404
= 12405 1
+ 1 12204
+ 12400 12407
+ 5 12221
+ 12404 12409
= 12410 1
+ 12399 12407
+ 51 12412
+ 12403 12409
+ 51 12414
= 12415 233
= 12414 1
+ 12398 12407
+ 1 12418
+ 12402 12409
+ 5 12420
= 12421 8
= 12420 1
+ 12194 12407
+ 1 12424
+ 509 12409
+ 5 12426
= 12427 8
+ 509 8
+ 5 12265
= 12429 12430
spec 12272 1 12273
spec 12431 12204 12432
refl 12425
law 12434
subst 12428 12424 12206 12433 12435
+ 12402 1
= 12437 12430
spec 22 12194 8806
spec 12438 12407 12439
subst 12423 12425 12207 12436 12440
refl 12419
law 12442
subst 12422 12418 12207 12441 12443
+ 12403 1
+ 5 12437
= 12445 12446
spec 22 12398 8806
spec 12447 12407 12448
subst 12417 12419 12208 12444 12449
refl 12413
law 12451
subst 12416 12412 12208 12450 12452
+ 12404 1
+ 51 12445
= 12454 12455
spec 10854 12399 10855
spec 12456 12407 12457
subst 12411 12413 12209 12453 12458
* 51 12400
* 1 12400
+ 12460 12461
* 51 12404
* 5 12404
+ 12463 12464
= 12465 1
+ 12400 12461
+ 12404 12464
= 12468 12454
= 12464 1
* 1 12399
+ 52 12471
* 5 12403
+ 8857 12473
= 12474 1
+ 1 12471
+ 5 12473
= 12477 8
= 12473 1
* 1 12398
+ 12194 12480
* 5 12402
+ 509 12482
= 12483 12265
* 5 8
+ 509 59
= 12485 12486
spec 73 1 8910
spec 12487 12194 12488
refl 12481
law 12490
subst 12484 12480 12203 12489 12491
spec 12487 12398 12488
subst 12479 12481 12204 12492 12493
refl 12476
law 12495
subst 12478 12471 12204 12494 12496
+ 1 12473
= 12474 12498
refl 12472
law 12500
subst 12499 52 1 8918 12501
subst 12475 12476 12407 12497 12502
spec 8925 12399 8926
subst 12470 12472 12407 12503 12504
refl 12467
law 12506
subst 12469 12461 12407 12505 12507
+ 1 12464
= 12465 12509
= 12463 1
* 51 12399
+ 10979 12512
* 51 12403
+ 10979 12514
= 12515 1
+ 51 12512
+ 51 12514
= 12518 233
= 12514 1
* 51 12398
+ 55 12521
* 51 12402
+ 245 12523
= 12524 1
+ 1 12521
+ 5 12523
= 12527 8
= 12523 1
* 51 12194
+ 55 12530
* 51 509
+ 245 12532
= 12533 1
+ 1 12530
+ 5 12532
= 12536 8
spec 56 12194 1778
refl 12535
law 12539
subst 12537 12530 12194 12538 12540
+ 1 12532
= 12533 12542
refl 12531
law 12544
subst 12543 55 1 9407 12545
subst 12534 12535 12398 12541 12546
spec 10280 1 10281
spec 10279 12194 12548
subst 12529 12531 12398 12547 12549
refl 12526
law 12551
subst 12528 12521 12398 12550 12552
+ 1 12523
= 12524 12554
refl 12522
law 12556
subst 12555 55 1 9407 12557
subst 12525 12526 12399 12553 12558
spec 10279 12398 12548
subst 12520 12522 12399 12559 12560
refl 12517
law 12562
subst 12519 12512 12399 12561 12563
+ 1 12514
= 12515 12565
refl 12513
law 12567
subst 12566 10979 51 10994 12568
subst 12516 12517 12400 12564 12569
spec 11001 12399 11002
subst 12511 12513 12400 12570 12571
refl 12462
law 12573
subst 12510 12460 12400 12572 12574
subst 12466 12467 12408 12508 12575
spec 9025 1 9026
spec 9024 12400 12577
subst 12406 12462 12408 12576 12578
subst 12406 12408 12209 12459 12579
* 233 12211
* 9021 12214
= 12582 9022
= 12214 1
* 233 233
* 9021 9021
= 12586 1
+ 233 12398
spec 10853 12398 11439
* 1 233
+ 10999 12590
* 51 9021
* 5 9021
+ 12592 12593
= 12594 1
+ 233 12590
+ 9021 12593
= 12597 10852
= 12593 1
+ 52 12194
+ 8857 509
+ 1 509
= 12601 12602
refl 12600
law 12604
subst 12603 52 1 8918 12605
spec 8925 1 8926
subst 12599 12600 12398 12606 12607
refl 12596
law 12609
subst 12598 12590 12398 12608 12610
+ 1 12593
= 12594 12612
= 12592 1
+ 10979 245
= 12615 1
+ 51 55
+ 51 245
= 12618 233
refl 12617
law 12620
subst 12619 55 1 9407 12621
+ 1 245
= 12615 12623
refl 11000
law 12625
subst 12624 10979 51 10994 12626
subst 12616 12617 233 12622 12627
spec 11001 1 11002
subst 12614 11000 233 12628 12629
refl 12591
law 12631
subst 12613 10999 233 12630 12632
subst 12595 12596 12588 12611 12633
spec 9024 233 12577
subst 12587 12591 12588 12634 12635
subst 12587 12588 12400 12589 12636
* 233 193
* 9021 6
= 12639 9022
refl 12638
law 12641
subst 12640 193 233 11462 12642
* 1 6
= 12214 12644
refl 12211
law 12646
subst 12645 193 233 11462 12647
subst 12584 12638 12585 12643 12648
subst 12584 12585 12400 12637 12649
refl 12581
law 12651
subst 12583 12211 12400 12650 12652
* 1 12214
= 12215 12654
refl 12212
law 12656
subst 12655 193 233 11462 12657
subst 12397 12581 12401 12653 12658
subst 12397 12401 12209 12580 12659
refl 12213
law 12661
subst 12396 12212 12209 12660 12662
subst 12218 12378 12219 12395 12663
subst 12218 12219 12210 12377 12664
subst 12217 12213 12210 12665 12662
+ 51 233
+ 51 12398
* 12667 12668
+ 51 9021
+ 51 12402
* 12670 12671
= 12672 1
+ 1 12407
+ 51 12674
+ 12668 12675
+ 5 12409
+ 51 12677
+ 12671 12678
= 12679 1
+ 12398 12675
+ 51 12681
+ 12402 12678
+ 51 12683
= 12684 233
= 12683 1
+ 12194 12675
+ 1 12687
+ 509 12678
+ 5 12689
= 12690 8
= 12689 1
+ 12194 12674
+ 51 12693
+ 509 12677
+ 51 12695
= 12696 233
= 12695 1
spec 12431 12407 12432
subst 12698 12425 12207 12436 12699
refl 12694
law 12701
subst 12697 12693 12207 12700 12702
spec 12267 12674 12274
subst 12692 12694 12235 12703 12704
refl 12688
law 12706
subst 12691 12687 12235 12705 12707
spec 12438 12675 12439
subst 12686 12688 12236 12708 12709
subst 12686 12236 12209 12237 12710
refl 12682
law 12712
subst 12685 12681 12209 12711 12713
+ 12671 1
+ 51 12437
= 12715 12716
spec 10854 12398 10855
spec 12717 12675 12718
subst 12680 12682 12210 12714 12719
* 51 12668
* 233 12668
+ 12721 12722
* 51 12671
* 9021 12671
+ 12724 12725
= 12726 1
+ 12668 12722
+ 12671 12725
= 12729 12715
= 12725 1
+ 1 12203
+ 12668 12732
+ 5 12220
+ 12671 12734
= 12735 1
+ 12398 12732
+ 51 12737
+ 12402 12734
+ 51 12739
= 12740 233
= 12739 1
+ 12194 12732
+ 1 12743
+ 509 12734
+ 5 12745
= 12746 8
spec 12431 12203 12432
refl 12744
law 12749
subst 12747 12743 12407 12748 12750
spec 12438 12732 12439
subst 12742 12744 12674 12751 12752
refl 12738
law 12754
subst 12741 12737 12674 12753 12755
spec 12717 12732 12718
subst 12736 12738 12675 12756 12757
* 1 12668
+ 12721 12759
* 5 12671
+ 12724 12761
= 12762 1
+ 12668 12759
+ 12671 12761
= 12765 12715
= 12761 1
+ 52 12480
+ 8857 12482
= 12769 1
+ 1 12480
+ 5 12482
= 12772 8
refl 12771
law 12774
subst 12773 12480 12203 12489 12775
+ 1 12482
= 12769 12777
refl 12768
law 12779
subst 12778 52 1 8918 12780
subst 12770 12771 12732 12776 12781
spec 8925 12398 8926
subst 12767 12768 12732 12782 12783
refl 12764
law 12785
subst 12766 12759 12732 12784 12786
+ 1 12761
= 12762 12788
= 12724 1
+ 10979 12521
+ 10979 12523
= 12792 1
+ 51 12521
+ 51 12523
= 12795 233
refl 12794
law 12797
subst 12796 12521 12398 12550 12798
= 12792 12554
refl 12791
law 12801
subst 12800 10979 51 10994 12802
subst 12793 12794 12668 12799 12803
spec 11001 12398 11002
subst 12790 12791 12668 12804 12805
refl 12760
law 12807
subst 12789 12721 12668 12806 12808
subst 12763 12764 12733 12787 12809
spec 9024 12668 12577
subst 12731 12760 12733 12810 12811
subst 12731 12733 12675 12758 12812
refl 12728
law 12814
subst 12730 12722 12675 12813 12815
+ 1 12725
= 12726 12817
refl 12723
law 12819
subst 12818 12721 12668 12806 12820
subst 12727 12728 12676 12816 12821
* 12670 1
+ 55 9022
= 12823 12824
spec 9025 233 9026
spec 12825 12668 12826
subst 12673 12723 12676 12822 12827
subst 12673 12676 12210 12720 12828
* 193 1
s 12830
* 12667 12831
* 12670 12200
= 12833 12823
= 12200 1
+ 12398 51
+ 12402 51
= 12837 1
+ 51 12194
+ 1 12839
spec 10312 12194 10314
+ 12194 51
+ 1 12842
+ 509 51
+ 5 12844
= 12845 8
= 12265 12602
spec 15 12194 1778
spec 12847 51 12848
refl 12843
law 12850
subst 12846 12842 12839 12849 12851
spec 12438 51 12439
subst 12838 12843 12840 12852 12853
subst 12838 12840 12668 12841 12854
s 12398
= 1 12837
+ 12398 0
s 12858
+ 12402 0
s 12860
= 12861 193
add0 12398
law 12863
refl 12859
law 12865
subst 12862 12858 12398 12864 12866
addS 12398 0
law 12868
subst 12838 12859 12856 12867 12869
refl 12836
law 12871
subst 12857 12836 12856 12870 12872
= 12200 193
= 12199 1
* 233 1
* 9021 5
= 12877 1
+ 55 12194
+ 245 509
= 12880 12602
refl 12879
law 12882
subst 12881 55 1 9407 12883
spec 9024 1 12577
subst 12878 12879 12398 12884 12885
= 12199 64
refl 12830
law 12888
subst 12887 193 233 11462 12889
subst 12875 12876 12398 12886 12890
refl 12831
law 12892
subst 12874 12830 12398 12891 12893
subst 12835 12856 12836 12873 12894
subst 12835 12836 12668 12855 12895
refl 12832
law 12897
subst 12834 12831 12668 12896 12898
* 1 12200
= 12201 12900
s 193
= 5729 1
+ 233 51
+ 9021 51
= 12905 1
+ 51 11443
+ 51 11414
= 12908 233
refl 12907
law 12910
subst 12909 11443 233 11445 12911
spec 10853 51 11439
subst 12906 12907 12667 12912 12913
s 233
= 1 12905
+ 233 0
s 12917
+ 9021 0
s 12919
= 12920 193
add0 233
law 12922
refl 12918
law 12924
subst 12921 12917 233 12923 12925
addS 233 0
law 12927
subst 12906 12918 12915 12926 12928
refl 12904
law 12930
subst 12916 12904 12915 12929 12931
= 5729 193
refl 12902
law 12934
subst 12933 193 233 11462 12935
subst 12903 12915 12904 12932 12936
subst 12903 12904 12667 12914 12937
* 12902 12831
refl 12939
law 12940
subst 12901 12902 12667 12938 12941
subst 12202 12832 12669 12899 12942
subst 12202 12669 12210 12829 12943
subst 12202 12210 12213 12666 12944
subst 12197 193 5 12198 12945
mp 12190 12191 12946
intro 12947
mp 12187 1778 12948
intro 12949
gen 12950
mp 196 12180 12951
intro 12952
dne 12953
intro 12954
gen 12955
mp 517 12178 12956
intro 12957
spec 198 1 1778
mp 369 2798 1778
mp 2794 12960 2808
intro 12961
mp 192 12959 12962
intro 12963
gen 12964
mp 508 12958 12965
intro 12966
imp 495 89
all 12968
= 7448 17
imp 12970 89
all 12971
imp 12972 89
imp 12973 89
imp 775 12974
imp 12975 89
imp 12976 89
all 12977
imp 12978 89
* 193 5
spec 485 12980 1778
spec 12979 17 12981
imp 783 89
all 12983
imp 12984 89
spec 12983 1 1778
imp 7455 783
* 546 1
+ 12988 5
= 12989 260
imp 12990 89
all 12991
imp 12992 89
imp 12993 89
imp 5211 12994
imp 12995 89
imp 12996 5220
all 12997
= 488 683
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
imp 270 13003
imp 13004 89
= 683 272
imp 13006 89
all 13007
imp 13008 89
imp 13009 89
imp 270 13010
imp 13011 89
imp 13005 13012
all 13013
all 13014
spec 499 112 1778
spec 13015 17 13016
spec 12998 5 13017
spec 12987 1 13018
mp 495 13019 1778
mp 279 12986 13020
intro 13021
mp 12985 1778 13022
intro 13023
gen 13024
mp 12969 12982 13025
intro 13026
dne 13027
gen 13028
gen 13029
gen 13030
mp 506 12967 13031
intro 13032
mp 494 1778 7594
intro 13034
dne 13035
mp 270 1778 13036
mp 492 1778 1778
intro 13038
intro 13039
mp 494 1778 13040
intro 13041
dne 13042
spec 629 1 1778
= 389 1
= 1 7607
subst 13046 488 127 1778 7618
subst 13045 488 272 7619 13047
mp 273 13044 13048
intro 13049
mp 631 1778 13050
intro 13051
gen 13052
mp 491 13043 13053
intro 13054
dne 13055
mp 276 13037 13056
intro 13057
intro 13058
gen 13059
gen 13060
gen 13061
gen 13062
mp 500 13033 13063
intro 13064
= 474 168
imp 13066 89
all 13067
imp 13068 89
imp 13069 89
imp 472 13070
imp 13071 89
imp 13072 89
all 13073
imp 13074 89
imp 484 13075
all 13076
= 7 168
imp 13078 89
all 13079
imp 13080 89
+ 12181 5
= 13082 0
imp 13083 89
all 13084
imp 13085 89
imp 13086 89
imp 13081 13087
imp 13088 89
imp 13089 89
all 13090
imp 13091 89
ind 484
+ 58 0
= 13094 0
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
imp 425 13099
imp 13100 89
spec 13090 0 1778
mp 425 1778 11384
* 193 0
+ 13104 0
= 13105 0
spec 13096 0 1778
* 6 0
+ 13108 0
= 13109 1
mul0 193
law 13111
add0 13104
law 13113
subst 13110 13104 0 13112 13114
mp 13106 13107 13115
intro 13116
mp 13098 13103 13117
intro 13118
mp 13101 13102 13119
intro 13120
mp 13092 13093 13121
+ 730 5
= 13123 304
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
imp 10476 13128
imp 13129 89
imp 13130 89
all 13131
imp 13132 89
mp 478 1778 1778
intro 13134
intro 13135
mp 480 1778 13136
intro 13137
dne 13138
+ 7656 5
= 13140 306
imp 13141 89
all 13142
imp 13143 89
imp 13144 89
imp 10563 13145
imp 13146 89
imp 13147 89
all 13148
imp 13149 89
= 6 304
imp 13151 89
= 5426 306
imp 13153 89
all 13154
imp 13155 89
+ 730 168
= 13157 304
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
imp 13156 13162
imp 13163 89
spec 13148 6 1778
imp 11413 89
= 5431 5
imp 13167 89
all 13168
imp 13169 89
imp 13166 13170
imp 4665 13171
spec 210 6 1778
spec 13172 304 13173
mp 6789 13174 1778
mp 13152 13175 1778
mp 13156 1778 13176
+ 473 6
= 13178 168
spec 13159 1 1778
+ 307 168
= 13181 1
s 474
s 7640
= 13184 193
refl 13183
law 13186
subst 13185 474 17 1778 13187
addS 473 5
law 13189
subst 13182 13183 168 13188 13190
mp 13179 13180 13191
intro 13192
mp 13161 13177 13193
intro 13194
mp 13164 13165 13195
intro 13196
mp 13150 1778 13197
intro 13198
+ 730 0
= 13200 304
imp 13201 89
all 13202
imp 13203 89
imp 13204 89
imp 8380 13205
imp 13206 89
spec 13148 0 1778
spec 425 112 1778
mp 8380 1778 13209
* 304 193
+ 13211 0
= 13212 168
spec 13202 193 1778
+ 8079 0
= 13215 1
+ 473 304
= 7924 1
+ 64 1
+ 64 168
= 13219 13220
= 1 306
= 1 168
refl 6
law 13224
subst 13223 6 304 1778 13225
refl 304
law 13227
subst 13222 304 6 13226 13228
+ 58 6
refl 13230
law 13231
subst 13221 6 304 13229 13232
subst 13218 13178 168 13191 13233
mulS 304 1
law 13235
add0 13211
law 13237
subst 13216 13211 13217 13236 13238
subst 13216 13217 168 13234 13239
mp 13213 13214 13240
intro 13241
mp 13204 13210 13242
intro 13243
mp 13207 13208 13244
intro 13245
mp 13150 1778 13246
intro 13247
mp 13152 13199 13248
intro 13249
dne 13250
mp 13150 1778 13251
intro 13252
gen 13253
mp 477 13139 13254
intro 13255
dne 13256
intro 13257
mp 480 1778 7814
intro 13259
dne 13260
mp 472 13258 13261
mp 13133 1778 13262
intro 13263
gen 13264
mp 483 1778 13265
intro 13266
dne 13267
intro 13268
gen 13269
mp 13077 13122 13270
gen 13271
mp 486 13065 13272
intro 13273
= 8 304
imp 13275 89
all 13276
imp 13277 89
imp 13278 454
imp 369 13279
all 13280
imp 13281 458
imp 13282 89
imp 13283 89
imp 369 13284
imp 13285 89
imp 13286 89
all 13287
imp 13288 89
imp 466 13289
all 13290
= 8 0
imp 13292 89
all 13293
imp 13294 89
imp 13295 454
imp 369 13296
all 13297
imp 13298 200
imp 13299 89
imp 13300 89
imp 369 13301
imp 13302 89
imp 13303 89
all 13304
imp 13305 89
ind 466
= 59 168
imp 13308 89
all 13309
imp 13310 89
imp 13295 13311
imp 369 13312
all 13313
imp 102 89
imp 13314 13315
imp 13316 89
imp 13317 89
imp 425 13318
imp 13319 89
spec 13304 193 1778
= 233 0
imp 13322 89
all 13323
imp 13324 89
spec 181 0 1778
spec 2103 0 2106
mp 369 13327 1778
mp 13295 13328 1778
mp 13325 13326 13329
intro 13330
dne 13331
intro 13332
intro 13333
gen 13334
mp 13314 1778 13335
mp 102 13336 7430
intro 13337
mp 13317 13103 13338
intro 13339
mp 13320 13321 13340
intro 13341
mp 13306 13307 13342
= 8 306
imp 13344 89
all 13345
imp 13346 89
imp 13347 454
imp 369 13348
all 13349
imp 794 89
imp 13350 13351
imp 13352 89
imp 13353 89
imp 369 13354
imp 13355 89
imp 13356 89
all 13357
imp 13358 89
* 5 168
= 233 13360
imp 13361 89
all 13362
imp 13363 89
* 17 304
= 59 13365
imp 13366 89
all 13367
imp 13368 89
imp 13278 13369
imp 369 13370
all 13371
= 113 13360
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
imp 13372 13377
imp 13378 89
imp 13379 89
imp 13364 13380
imp 13381 89
spec 13357 12644 1778
= 233 168
imp 13384 89
all 13385
imp 13386 89
spec 432 6 2925
mp 369 13388 1778
spec 425 5 1778
mp 13387 13389 13390
mp 13364 1778 13391
imp 13223 89
= 70 112
imp 13394 89
all 13395
imp 13396 89
= 70 148
imp 13398 89
all 13399
imp 13400 89
imp 13397 13401
spec 446 1 1778
spec 445 5 13403
spec 13402 168 13404
imp 533 581
imp 369 13406
spec 13407 1 1778
mp 369 13408 1778
spec 448 17 10687
spec 209 168 10685
mp 13278 13411 1778
mp 13393 13412 1778
mp 472 13410 13413
mp 337 13409 13414
mp 454 13405 13415
mp 13369 1778 13416
intro 13417
= 64 13360
spec 13367 5 1778
= 5077 13365
subst 2805 1 168 1778 2807
* 1 304
= 473 13423
spec 66 168 1778
spec 13424 5 13425
subst 13421 168 1 13422 13426
mp 13419 13420 13427
intro 13428
mp 13369 1778 13429
intro 13430
mp 13393 13418 13431
intro 13432
dne 13433
intro 13434
intro 13435
gen 13436
mp 13372 1778 13437
= 8 13360
imp 13439 89
all 13440
imp 13441 89
spec 6578 1 6579
spec 8321 12644 13443
mp 121 13444 1778
spec 375 1 1778
spec 374 6 13446
mp 13387 13447 13390
mp 13442 13445 13448
mp 13376 13438 13449
intro 13450
mp 13379 13392 13451
intro 13452
mp 13382 13383 13453
intro 13454
intro 13455
mp 121 1778 1778
intro 13457
intro 13458
mp 459 1778 13459
intro 13460
dne 13461
mp 121 13456 13462
intro 13463
mp 457 1778 1778
intro 13465
intro 13466
mp 459 1778 13467
intro 13468
dne 13469
mp 457 13464 13470
intro 13471
mp 460 1778 1778
intro 13473
intro 13474
mp 462 1778 13475
intro 13476
dne 13477
mp 460 13472 13478
intro 13479
mp 462 1778 6746
intro 13481
dne 13482
mp 369 13480 13483
intro 13484
mp 463 13485 1778
mp 13359 1778 13486
intro 13487
gen 13488
mp 465 1778 13489
intro 13490
dne 13491
intro 13492
gen 13493
mp 13291 13343 13494
gen 13495
mp 468 13274 13496
intro 13497
+ 3836 1
= 13499 11414
imp 13500 89
all 13501
imp 13502 89
= 3891 18
imp 13504 89
all 13505
imp 13506 89
imp 13507 8319
all 13508
spec 166 5 1778
spec 13509 1 13510
spec 164 51 13511
= 169 11414
imp 13513 89
all 13514
imp 13515 89
= 13499 168
imp 13517 89
all 13518
imp 13519 89
+ 3841 1
= 13521 304
imp 13522 89
all 13523
imp 13524 89
= 13521 5
imp 13526 89
all 13527
imp 13528 89
imp 4665 13529
imp 13525 13530
+ 3878 1
= 13532 17
imp 13533 89
all 13534
imp 13535 89
= 13532 5
imp 13537 89
all 13538
imp 13539 89
imp 108 13540
imp 13536 13541
all 13542
spec 125 11414 1778
spec 13543 6 13544
spec 13531 11443 13545
= 11414 6
imp 11417 13529
spec 110 11414 1778
spec 13548 6 13549
subst 13223 6 9021 11432 13225
subst 11417 9021 6 13551 11415
mp 13547 13550 13552
mp 13520 13546 13553
= 7 11414
imp 13555 89
all 13556
imp 13557 89
= 305 168
imp 13559 89
all 13560
imp 13561 89
imp 186 4665
imp 13562 13563
spec 4670 193 4671
spec 13564 11443 13565
mp 173 13566 1778
= 193 11443
imp 11442 186
spec 110 193 1778
spec 13569 11443 13570
subst 11446 11443 233 11445 11460
subst 11442 233 11443 13572 11462
mp 13568 13571 13573
mp 13558 13567 13574
mp 13516 13554 13575
mp 13503 13512 13576
intro 13577
gen 13578
gen 13579
mp 450 13498 13580
intro 13581
= 2961 518
imp 13583 89
all 13584
imp 13585 89
* 112 64
= 13587 69
spec 13584 64 1778
* 127 9500
= 13590 1
* 435 5
* 3036 17
= 13593 5077
refl 13592
law 13595
subst 13594 435 17 1778 13596
= 1 13593
spec 3752 5 3759
subst 13598 13592 13587 13599 13596
subst 13591 13592 69 13597 13600
mp 13588 13589 13601
intro 13602
mp 13586 1778 13603
intro 13604
gen 13605
mp 438 1778 13606
intro 13607
dne 13608
intro 13609
gen 13610
gen 13611
gen 13612
mp 447 13582 13613
intro 13614
+ 10979 1
= 13616 69
imp 13617 89
all 13618
imp 13619 89
= 233 10979
imp 13621 89
all 13622
imp 13623 89
= 13616 5
imp 13625 89
all 13626
imp 13627 89
imp 13628 369
imp 13624 13629
spec 2104 10979 2105
spec 13630 59 13631
= 51 10979
= 51 1
imp 13634 369
spec 110 51 1778
spec 13635 10979 13636
= 1 10979
refl 10979
law 13639
subst 13638 10979 51 10994 13640
mp 13633 13637 13641
mp 13624 13632 13642
= 13616 148
imp 13644 89
all 13645
imp 13646 89
imp 369 13647
imp 658 13648
= 8391 3036
imp 13650 89
all 13651
imp 13652 89
imp 108 13653
imp 529 13654
all 13655
spec 8406 5 8407
spec 13656 51 13657
spec 13649 1 13658
mp 237 13659 1778
mp 369 13660 1778
mp 13620 13643 13661
intro 13662
intro 13663
gen 13664
gen 13665
mp 434 13615 13666
intro 13667
imp 97 425
spec 175 0 1778
spec 13669 1 13670
mp 97 13671 10458
gen 13672
mp 426 13668 13673
intro 13674
= 51 252
imp 13676 89
all 13677
imp 13678 89
imp 13679 89
imp 250 13680
imp 13681 89
= 51 272
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
imp 270 13687
imp 13688 89
s 338
+ 13690 1
= 13691 286
imp 13692 89
all 13693
imp 13694 89
+ 291 338
= 51 13696
imp 13697 89
all 13698
imp 13699 89
imp 13700 89
imp 13695 13701
imp 13702 89
imp 13689 13703
imp 388 13704
all 13705
all 13706
imp 13682 89
imp 13707 13708
imp 13709 89
imp 13710 89
imp 13682 13711
imp 13712 89
imp 13713 89
all 13714
imp 13715 89
spec 418 51 1778
s 10979
= 228 13718
imp 13719 89
all 13720
imp 13721 89
* 1 13718
+ 13723 51
= 51 13724
imp 13725 89
all 13726
imp 13727 89
imp 13728 89
imp 13722 13729
imp 13730 89
* 168 51
s 13732
= 7 13733
imp 13734 89
all 13735
imp 13736 89
* 1 13733
+ 13738 5
= 51 13739
imp 13740 89
all 13741
imp 13742 89
imp 13743 89
imp 13737 13744
imp 13745 89
s 9476
+ 13747 1
* 284 51
s 13749
= 13748 13750
imp 13751 89
all 13752
imp 13753 89
* 1 13750
+ 13755 9476
= 51 13756
imp 13757 89
all 13758
imp 13759 89
imp 13760 89
imp 13754 13761
imp 13762 89
imp 13746 13763
imp 388 13764
all 13765
all 13766
imp 13731 89
imp 13767 13768
imp 13769 89
imp 13770 89
imp 13731 13771
imp 13772 89
spec 13714 51 1778
+ 227 0
= 13775 13718
spec 13720 0 1778
= 13775 1
+ 51 51
= 1 13718
= 13718 1
= 1 13779
= 13779 1
+ 51 0
s 13784
= 13785 193
add0 51
law 13787
refl 13785
law 13789
subst 13786 13784 51 13788 13790
addS 51 0
law 13792
subst 13783 13785 227 13791 13793
refl 13779
law 13795
subst 13782 13779 227 13794 13796
= 13718 193
refl 13718
law 13799
subst 13798 10979 51 10994 13800
subst 13781 227 13779 13797 13801
subst 13780 13718 13779 13802 13800
+ 13779 0
add0 13779
law 13805
= 13775 11448
refl 13775
law 13808
subst 13807 227 13779 13797 13809
subst 13778 13804 13779 13806 13810
subst 13778 13779 13718 13803 13811
mp 13776 13777 13812
intro 13813
mp 13722 1778 13814
* 0 13718
+ 13816 51
= 51 13817
spec 13726 0 1778
= 1 13817
= 13817 1
+ 0 51
spec 3 51 1778
= 13817 11443
= 13816 1
* 0 13779
spec 49 13779 1778
= 13816 48
refl 13816
law 13829
subst 13828 13718 13779 13802 13830
subst 13825 13826 0 13827 13831
refl 13817
law 13833
subst 13824 13816 0 13832 13834
subst 13821 13822 51 13823 13835
subst 13820 13817 51 13836 13834
mp 13818 13819 13837
intro 13838
mp 13728 13815 13839
intro 13840
mp 13731 1778 13841
mp 13767 1778 6845
mp 13731 13843 13841
intro 13844
mp 13770 13842 13845
intro 13846
mp 13773 13774 13847
intro 13848
mp 13716 13717 13849
intro 13850
gen 13851
mp 421 13675 13852
intro 13853
+ 148 1
= 13855 17
imp 13856 89
all 13857
imp 13858 89
= 113 148
imp 13860 89
all 13861
imp 13862 89
= 128 146
imp 13864 89
all 13865
imp 13866 89
= 147 5
imp 13868 89
all 13869
imp 13870 89
imp 13871 794
imp 13867 13872
spec 6578 70 6579
spec 13873 5 13874
= 128 3036
imp 13876 89
all 13877
imp 13878 89
imp 369 13879
spec 375 17 1778
spec 13880 1 13881
imp 2795 369
imp 97 13883
spec 210 0 1778
spec 13884 1 13885
mp 97 13886 10458
refl 0
law 13888
subst 191 0 1 1778 13889
mp 191 1778 13890
intro 13891
mp 2795 13887 13892
mp 369 13882 13893
mp 13863 13875 13894
= 148 1
imp 13896 13871
spec 110 70 1778
spec 13897 5 13898
mp 377 13899 1778
mp 13859 13895 13900
intro 13901
* 17 0
mul0 17
law 13904
= 148 435
refl 70
law 13907
subst 13906 1 0 1778 13908
subst 13896 13903 0 13905 13909
= 1 148
subst 13911 70 5 1778 13908
subst 4160 70 0 13910 13912
mp 243 1778 13913
intro 13914
mp 192 13902 13915
mp 117 1778 13916
intro 13917
gen 13918
mp 379 1778 13919
intro 13920
dne 13921
intro 13922
intro 13923
gen 13924
gen 13925
mp 384 13854 13926
intro 13927
+ 8860 1
= 13929 69
imp 13930 89
all 13931
imp 13932 89
= 25 8860
imp 13934 89
all 13935
imp 13936 89
= 113 9681
imp 13938 89
all 13939
imp 13940 89
+ 9681 1
= 13942 5
imp 13943 89
all 13944
imp 13945 89
imp 13946 121
imp 13941 13947
spec 8322 8857 8323
spec 13948 59 13949
= 5 8857
imp 4160 121
spec 110 5 1778
spec 13952 8857 13953
= 1 8860
refl 8857
law 13956
subst 13955 8857 5 3550 13957
mp 13951 13954 13958
mp 13937 13950 13959
= 13942 148
imp 13961 89
all 13962
imp 13963 89
imp 369 13964
imp 10498 13965
= 147 3036
imp 13967 89
all 13968
imp 13969 89
imp 108 13970
imp 8372 13971
all 13972
= 1277 112
imp 13974 89
all 13975
imp 13976 89
* 389 17
+ 13978 1
= 13979 148
imp 13980 89
all 13981
imp 13982 89
imp 108 13983
imp 13977 13984
all 13985
all 13986
spec 157 5 1778
spec 13987 5 13988
spec 13973 51 13989
spec 13966 1 13990
mp 6781 13991 6783
mp 369 13992 1778
mp 13933 13960 13993
intro 13994
gen 13995
gen 13996
mp 376 13928 13997
intro 13998
mp 356 1778 1778
intro 14000
intro 14001
mp 358 1778 14002
intro 14003
dne 14004
mp 353 1778 1778
intro 14006
intro 14007
mp 355 14005 14008
intro 14009
dne 14010
mp 232 14011 1778
mp 237 14012 1778
intro 14013
intro 14014
intro 14015
gen 14016
gen 14017
gen 14018
mp 365 13999 14019
intro 14020
mp 186 1778 8159
intro 14022
dne 14023
intro 14024
gen 14025
gen 14026
mp 226 14021 14027
intro 14028
imp 2805 89
spec 209 5 10685
imp 458 337
spec 206 5 1778
spec 14032 1 14033
mp 200 14034 1778
mp 204 14031 14035
spec 13952 1 13953
subst 2805 1 5 1778 2807
mp 104 14037 14038
mp 108 1778 14039
intro 14040
mp 14030 14036 14041
intro 14042
gen 14043
gen 14044
mp 222 14029 14045
intro 14046
spec 4670 1 4671
spec 10452 5 14048
spec 5710 1 5711
mp 108 14050 1778
mp 187 14051 1778
mp 186 14049 14052
mp 204 14053 1778
mp 6826 6827 14054
intro 14055
dne 14056
intro 14057
intro 14058
gen 14059
gen 14060
mp 215 14047 14061
intro 14062
mp 192 12959 1778
spec 1806 1 1778
+ 306 5
= 14066 1
= 1 133
refl 135
law 14069
subst 14068 135 17 1778 14070
subst 4344 17 135 14071 4352
= 14066 128
+ 51 3837
+ 112 193
+ 127 6
= 1 14076
= 14076 1
+ 127 9021
= 14079 1
+ 51 3890
= 14081 233
spec 9251 1 9252
refl 3869
law 14084
subst 14082 113 3837 14083 14085
+ 127 233
+ 51 128
= 14087 14088
spec 9263 51 9264
spec 14089 1 14090
subst 14080 3869 14074 14086 14091
= 14076 128
refl 14075
law 14094
subst 14093 193 233 11462 14095
subst 14078 3868 14074 14092 14096
subst 14077 14075 14074 14097 14095
+ 3810 1
+ 3866 5
= 14100 1
+ 3866 1
= 14102 14088
spec 10854 112 10855
spec 14103 1 14104
subst 14101 3869 14074 14086 14105
= 14066 13
refl 305
law 14108
subst 14107 304 3810 9855 14109
subst 14067 14099 14074 14106 14110
subst 14067 14074 14075 14098 14111
subst 14073 193 5 12198 14112
subst 14067 135 17 14072 14113
mp 1356 14065 14114
intro 14115
mp 1808 1778 14116
intro 14117
gen 14118
mp 196 14064 14119
intro 14120
dne 14121
mp 1359 1778 14122
intro 14123
= 112 113
subst 14125 0 1 2808 3589
subst 4953 25 5 1778 14126
mp 37 1778 14127
intro 14128
dne 14129
mp 1359 1778 14130
intro 14131
mp 192 14124 14132
intro 14133
dne 14134
mp 1359 1778 14135
intro 14136
gen 14137
mp 107 1778 14138
intro 14139
dne 14140
intro 14141
intro 14142
gen 14143
gen 14144
mp 211 14063 14145
intro 14146
= 8 168
imp 14148 89
all 14149
imp 14150 89
imp 223 14151
all 14152
imp 206 14153
all 14154
imp 97 89
imp 14156 13295
all 14157
ind 206
mp 97 1778 10458
intro 14160
dne 14161
intro 14162
gen 14163
mp 14158 14159 14164
= 25 304
imp 14166 89
all 14167
imp 14168 89
spec 175 1 1778
spec 174 17 14170
imp 13351 533
spec 14172 1 1778
= 722 6
imp 14174 89
all 14175
imp 14176 89
imp 794 14177
spec 175 17 1778
spec 14178 1 14179
mp 121 14180 1778
subst 1363 193 5 12198 14181
mp 1359 1778 14182
intro 14183
mp 458 14173 14184
mp 337 14171 14185
subst 13347 193 5 12198 14186
mp 14169 1778 14187
intro 14188
gen 14189
mp 196 14064 14190
intro 14191
dne 14192
mp 14151 1778 14193
intro 14194
spec 97 6 1778
subst 13278 0 1 2808 14196
mp 14151 1778 14197
intro 14198
mp 192 14195 14199
intro 14200
dne 14201
intro 14202
gen 14203
intro 14204
gen 14205
mp 14155 14165 14206
mp 207 14147 14207
intro 14208
= 193 0
imp 14210 89
= 6 193
imp 14212 89
all 14213
imp 14214 89
imp 14211 14215
imp 198 14216
all 14217
= 0 0
imp 14219 89
= 0 193
imp 14221 89
all 14222
imp 14223 89
imp 14220 14224
ind 198
mp 14219 1778 13889
intro 14227
dne 14228
intro 14229
mp 14225 14226 14230
= 193 193
spec 14213 1 1778
refl 193
law 14234
mp 14232 14233 14235
intro 14236
intro 14237
intro 14238
gen 14239
mp 14218 14231 14240
mp 199 14209 14241
intro 14242
mp 186 14049 1778
spec 110 1 1778
spec 109 5 14245
subst 2915 5 1 1778 2923
mp 2805 14246 14247
mp 204 14244 14248
mp 6826 6827 14249
intro 14250
intro 14251
gen 14252
gen 14253
mp 190 14243 14254
intro 14255
nz 1
law 14257
+ 5 193
= 14259 11418
+ 1 6
= 14261 11448
= 6 0
imp 14262 14263
+ 1 168
= 14265 13
= 168 5
imp 14266 14267
all 14268
spec 46 193 1778
spec 14269 0 14270
spec 14264 5 14271
+ 17 6
= 14273 1
= 1 3582
refl 11418
law 14276
subst 14275 11418 5 11422 14277
subst 11398 5 11418 14278 1778
+ 17 9021
= 14280 1
+ 17 233
= 14282 11407
spec 9105 51 9106
spec 14283 1 14284
subst 14281 10311 11395 11405 14285
= 14273 25
refl 14259
law 14288
subst 14287 193 233 11462 14289
subst 14274 10310 11395 14286 14290
subst 14274 11395 7 11437 14291
subst 14274 7 11418 14279 14292
mp 14260 14272 14293
mp 14210 14258 14294
mp 89 1778 14295
intro 14296
gen 14297
mp 179 1778 14298
intro 14299
dne 14300
intro 14301
gen 14302
mp 182 14256 14303
intro 14304
spec 13560 1 1778
+ 304 5
= 14307 193
= 1 135
refl 25
law 14310
subst 14309 25 5 1778 14311
subst 2915 5 25 14312 2923
= 14307 1
+ 51 42
s 25
s 135
= 1 14317
= 14317 1
+ 42 51
+ 5 112
+ 14321 51
= 14322 1
+ 1 3808
spec 10312 17 10314
+ 1 3836
+ 5 3841
= 14327 8
refl 14326
law 14329
subst 14328 3836 3808 3840 14330
+ 14321 1
= 14332 9103
spec 22 17 8806
spec 14333 51 14334
subst 14323 14326 14324 14331 14335
subst 14323 14324 14315 14325 14336
s 42
= 1 14322
+ 42 0
s 14340
+ 14321 0
s 14342
= 14343 193
add0 42
law 14345
refl 14341
law 14347
subst 14344 14340 42 14346 14348
addS 42 0
law 14350
subst 14323 14341 14338 14349 14351
refl 14320
law 14353
subst 14339 14320 14338 14352 14354
= 14317 193
spec 3838 1 3839
refl 14316
law 14358
subst 14356 25 42 14357 14359
subst 14319 14338 14320 14355 14360
subst 14319 14320 14315 14337 14361
subst 14318 14316 14315 14362 14359
+ 3810 5
= 14364 1
+ 51 135
= 14366 233
refl 11407
law 14368
subst 14367 25 42 14357 14369
= 14099 3869
spec 10854 17 10855
spec 14371 1 14372
subst 14365 11407 14315 14370 14373
= 14307 13
refl 169
law 14376
subst 14375 168 3808 3856 14377
subst 14314 11406 14315 14374 14378
subst 14314 14315 14316 14363 14379
subst 14308 25 5 14313 14380
mp 170 14306 14381
intro 14382
mp 13562 1778 14383
intro 14384
gen 14385
mp 107 1778 14386
intro 14387
dne 14388
intro 14389
gen 14390
gen 14391
mp 176 14305 14392
intro 14393
spec 130 1 1778
+ 113 5
= 14396 18
= 3891 113
= 3890 112
imp 14398 14399
= 6265 8
= 6264 5
imp 14401 14402
all 14403
spec 40 113 1778
spec 14404 17 14405
spec 14400 5 14406
+ 3890 17
= 14408 1
+ 1 14321
+ 133 5
= 1 14411
= 14411 1
+ 3803 5
= 14414 1
+ 5 3837
spec 32 112 9121
+ 17 3890
= 14418 25
refl 9103
law 14420
subst 14419 113 3837 14083 14421
+ 3803 1
+ 17 128
= 14423 14424
spec 8764 112 8765
spec 14425 1 14426
subst 14415 9103 14416 14422 14427
subst 14415 14416 14410 14417 14428
= 14411 13
spec 9251 5 9252
refl 159
law 14432
subst 14430 135 14321 14431 14433
subst 14413 14332 14410 14429 14434
subst 14412 159 14410 14435 14433
+ 3837 5
+ 5 127
+ 14438 17
= 14439 1
+ 1 135
+ 5 133
= 14442 8
refl 14441
law 14444
subst 14443 135 14321 14431 14445
+ 14438 1
= 14447 3872
spec 22 112 8806
spec 14448 5 14449
subst 14440 14441 14410 14446 14450
= 14408 42
refl 14396
law 14453
subst 14452 113 3837 14083 14454
subst 14409 14437 14410 14451 14455
subst 14409 14410 159 14436 14456
subst 14409 159 18 1778 14457
mp 14397 14407 14458
mp 114 14395 14459
intro 14460
mp 132 1778 14461
intro 14462
gen 14463
mp 162 1778 14464
intro 14465
dne 14466
intro 14467
gen 14468
gen 14469
gen 14470
mp 167 14394 14471
intro 14472
+ 1160 1
= 14474 146
imp 14475 89
all 14476
imp 14477 89
+ 3654 1
= 14479 1160
imp 14480 89
all 14481
imp 14482 89
+ 9476 2961
+ 1160 14484
= 14485 146
spec 14481 14484 1778
+ 5246 64
+ 3654 14488
= 14489 1080
= 1 8652
refl 640
law 14492
subst 14491 640 127 1778 14493
subst 7609 127 640 14494 7611
* 8652 5
+ 5246 14496
+ 3654 14497
* 8652 1
= 14498 14499
= 1 3890
refl 113
law 14502
subst 14501 113 17 1778 14503
subst 4344 17 113 14504 4352
= 14498 1
+ 9476 935
+ 2227 14507
+ 64 14508
* 640 113
* 8652 3890
= 1 14511
= 14511 1
+ 5 389
* 14514 3837
+ 17 260
* 14516 14438
= 14517 1
+ 64 9476
+ 2227 935
+ 14519 14520
+ 9500 5246
+ 975 5154
+ 14522 14523
= 14524 1
+ 9476 14520
+ 64 14526
+ 5246 14523
+ 9500 14528
= 14529 9518
+ 5246 2203
+ 975 10839
= 14531 14532
spec 11869 2227 11870
spec 14533 935 14534
refl 14527
law 14536
subst 14530 14526 14508 14535 14537
+ 14522 1
+ 9500 10839
= 14539 14540
spec 9628 9476 9629
spec 14541 14520 14542
subst 14525 14527 14509 14538 14543
* 5 3837
* 389 3837
+ 14545 14546
* 17 14438
* 260 14438
+ 14548 14549
= 14550 1
+ 14519 14546
+ 14522 14549
= 14553 14539
= 14549 1
+ 2966 1160
+ 9328 3654
= 14557 1
+ 2227 1160
+ 975 3654
= 14560 2203
spec 9335 112 9336
refl 14559
law 14563
subst 14561 1160 935 14562 14564
+ 1 3654
= 14557 14566
refl 14556
law 14568
subst 14567 2966 2227 9337 14569
subst 14558 14559 14520 14565 14570
* 260 8
+ 9328 9334
= 14572 14573
* 683 8
* 683 5
+ 14576 12013
= 14575 14577
all 14578
spec 74 389 1778
spec 14579 1 14580
spec 14574 112 14581
subst 14555 14556 14520 14571 14582
refl 14552
law 14584
subst 14554 14546 14520 14583 14585
+ 1 14549
= 14550 14587
= 14548 1
+ 59 9476
+ 69 5246
= 14591 11706
refl 14590
law 14593
subst 14592 59 64 10899 14594
spec 8874 1 8875
spec 72 112 14596
subst 14589 14590 14519 14595 14597
refl 14547
law 14599
subst 14588 14545 14519 14598 14600
subst 14551 14552 14521 14586 14601
* 14516 1
+ 70 9334
= 14603 14604
* 135 1
+ 435 59
= 14606 14607
all 14608
spec 80 5 1778
spec 14609 389 14610
spec 14605 3837 14611
subst 14518 14547 14521 14602 14612
subst 14518 14521 14509 14544 14613
* 14514 113
* 14516 3890
= 14616 14603
refl 14615
law 14618
subst 14617 113 3837 14083 14619
* 1 3890
= 14511 14621
spec 8966 5 8967
refl 14510
law 14624
subst 14622 640 14514 14623 14625
subst 14513 14615 14515 14620 14626
subst 14513 14515 14509 14614 14627
subst 14512 14510 14509 14628 14625
+ 2227 9476
+ 64 14630
+ 935 14631
+ 975 5246
+ 9500 14633
+ 5154 14634
= 14635 1
+ 935 14630
+ 64 14637
+ 5154 14633
+ 9500 14639
= 14640 9518
= 14639 1
+ 935 9476
+ 2227 14643
+ 5154 5246
+ 975 14645
= 14646 2203
+ 5154 1
+ 1 5154
= 14648 14649
spec 15 935 1778
spec 14650 9476 14651
refl 14644
law 14653
subst 14647 14643 14507 14652 14654
+ 5154 2203
+ 975 14648
= 14656 14657
+ 5181 8
+ 5181 1
+ 5 14660
= 14659 14661
all 14662
spec 34 935 1778
spec 14663 2227 14664
spec 14658 9476 14665
subst 14642 14644 14508 14655 14666
refl 14638
law 14668
subst 14641 14637 14508 14667 14669
+ 5154 9518
+ 9500 14648
= 14671 14672
spec 14663 64 14664
spec 14673 14630 14674
subst 14636 14638 14509 14670 14675
* 640 1
+ 9476 14677
+ 935 14678
+ 5154 14497
= 14680 14648
= 14497 1
+ 64 2227
+ 9476 14683
+ 9500 975
+ 5246 14685
= 14686 1
+ 9476 2227
+ 64 14688
+ 5246 975
+ 9500 14690
= 14691 9518
spec 11707 2227 11708
refl 14689
law 14694
subst 14692 14688 14630 14693 14695
+ 5246 9518
= 14697 14540
spec 11869 64 11870
spec 14698 2227 14699
subst 14687 14689 14631 14696 14700
= 14497 10839
= 14496 1
* 14514 1
* 14516 5
= 14705 1
+ 59 2966
+ 69 9328
= 14708 1
+ 64 2966
+ 9500 9328
= 14711 9518
refl 14710
law 14713
subst 14712 2966 2227 9337 14714
= 14708 9341
refl 14707
law 14717
subst 14716 59 64 10899 14718
subst 14709 14710 14683 14715 14719
spec 14605 1 14611
subst 14706 14707 14683 14720 14721
= 14496 64
refl 14677
law 14724
subst 14723 640 14514 14623 14725
subst 14703 14704 14683 14722 14726
refl 14678
law 14728
subst 14702 14677 14683 14727 14729
subst 14682 14684 14631 14701 14730
refl 14679
law 14732
subst 14681 14678 14631 14731 14733
+ 1 14497
= 14498 14735
+ 1160 14678
refl 14737
law 14738
subst 14736 1160 935 14562 14739
subst 14506 14679 14632 14734 14740
subst 14506 14632 14509 14676 14741
subst 14506 14509 14510 14629 14742
subst 14500 113 17 14505 14743
subst 14490 640 127 14495 14744
mp 14486 14487 14745
intro 14746
mp 14483 1778 14747
intro 14748
gen 14749
mp 116 1778 14750
intro 14751
dne 14752
mp 14478 1778 14753
intro 14754
gen 14755
mp 131 1778 14756
intro 14757
dne 14758
intro 14759
intro 14760
gen 14761
gen 14762
gen 14763
gen 14764
mp 158 14473 14765
intro 14766
+ 3800 1
= 14768 133
imp 14769 89
all 14770
imp 14771 89
+ 1163 1
= 14773 3800
imp 14774 89
all 14775
imp 14776 89
+ 3800 8
= 14778 133
spec 14775 8 1778
+ 1163 18
= 14781 3837
+ 8652 1
= 14781 14783
= 14781 1
+ 5 3863
+ 1 14786
+ 640 113
+ 8652 3890
= 1 14789
= 14789 1
+ 14514 3837
+ 14516 14438
= 14793 1
+ 1 3863
+ 5 14795
spec 32 3863 9121
+ 389 3837
+ 5 14798
+ 260 14438
+ 17 14800
= 14801 25
= 14800 1
+ 1 3800
+ 5 1163
= 14805 8
spec 8966 112 8967
refl 14804
law 14808
subst 14806 3800 3863 14807 14809
+ 683 8
+ 5 1602
= 14811 14812
all 14813
spec 34 389 1778
spec 14814 1 14815
spec 3828 112 14816
subst 14803 14804 14795 14810 14817
refl 14799
law 14819
subst 14802 14798 14795 14818 14820
+ 14516 1
+ 17 1486
= 14822 14823
spec 8764 389 8765
spec 14824 3837 14825
subst 14794 14799 14796 14821 14826
subst 14794 14796 14787 14797 14827
+ 14514 113
+ 14516 3890
= 14830 14822
refl 14829
law 14832
subst 14831 113 3837 14083 14833
+ 1 3890
= 14789 14835
refl 14788
law 14837
subst 14836 640 14514 14623 14838
subst 14791 14829 14792 14834 14839
subst 14791 14792 14787 14828 14840
subst 14790 14788 14787 14841 14838
+ 3863 13
+ 127 260
+ 14844 8815
= 14845 1
+ 1 14514
+ 112 14847
+ 5 14516
+ 127 14849
= 14850 1
+ 112 14514
+ 1 14852
+ 127 14516
+ 5 14854
= 14855 8
+ 127 25
= 14857 14424
spec 9263 5 9264
spec 14858 389 14859
refl 14853
law 14861
subst 14856 14852 14786 14860 14862
spec 3873 14514 9271
subst 14851 14853 14787 14863 14864
+ 389 13
+ 112 14866
+ 260 8815
+ 127 14868
= 14869 128
= 14868 1
+ 1 640
+ 5 8652
= 14873 8
refl 14872
law 14875
subst 14874 640 14514 14623 14876
spec 3828 5 14816
subst 14871 14872 14847 14877 14878
refl 14867
law 14880
subst 14870 14866 14847 14879 14881
+ 14844 1
+ 127 1486
= 14883 14884
+ 640 1
= 14886 9260
all 14887
spec 23 112 1778
spec 14888 389 14889
spec 14885 13 14890
subst 14846 14867 14848 14882 14891
subst 14846 14848 14787 14865 14892
+ 3863 8
+ 14844 18
= 14895 14883
refl 14894
law 14897
subst 14896 8 13 9063 14898
+ 1 18
= 14781 14900
refl 14778
law 14902
subst 14901 3800 3863 14807 14903
subst 14785 14894 14843 14899 14904
subst 14785 14843 14787 14893 14905
subst 14785 14787 14788 14842 14906
subst 14784 113 17 14505 14907
subst 14782 640 127 14495 14908
mp 14779 14780 14909
intro 14910
mp 14777 1778 14911
intro 14912
gen 14913
mp 116 1778 14914
intro 14915
dne 14916
mp 14772 1778 14917
intro 14918
gen 14919
mp 131 1778 14920
intro 14921
dne 14922
intro 14923
intro 14924
gen 14925
gen 14926
gen 14927
gen 14928
mp 145 14767 14929
intro 14930
= 3871 17
spec 13975 8 1778
+ 389 18
= 14934 1
= 14934 13
= 1 6264
subst 14937 3890 112 1778 6398
refl 112
law 14939
subst 10641 112 3890 14938 14940
+ 1 14438
+ 6264 5
= 1 14943
= 14943 1
+ 6582 5
= 14946 1
+ 5 7642
spec 32 127 9121
+ 17 640
= 14950 25
spec 3817 1 3818
refl 3872
law 14953
subst 14951 128 7642 14952 14954
+ 6582 1
+ 17 1277
= 14956 14957
spec 8764 127 8765
spec 14958 1 14959
subst 14947 3872 14948 14955 14960
subst 14947 14948 14942 14949 14961
= 14943 13
spec 3817 5 3818
refl 3891
law 14965
subst 14963 3890 14438 14964 14966
subst 14945 14447 14942 14962 14967
subst 14944 3891 14942 14968 14966
+ 127 13
+ 389 8815
= 14971 1
+ 5 6264
= 14973 8
refl 14835
law 14975
subst 14974 3890 14438 14964 14976
spec 3829 1 3830
spec 9262 5 14978
subst 14972 14835 14942 14977 14979
= 14934 1277
refl 3871
law 14982
subst 14981 8 13 9063 14983
subst 14935 14970 14942 14980 14984
subst 14935 14942 3891 14969 14985
subst 14936 3890 112 14941 14986
subst 14935 113 17 14505 14987
mp 14932 14933 14988
intro 14989
mp 13977 1778 14990
intro 14991
gen 14992
mp 116 1778 14993
intro 14994
dne 14995
mp 8319 1778 14996
intro 14997
gen 14998
mp 116 1778 14999
intro 15000
dne 15001
intro 15002
intro 15003
gen 15004
gen 15005
gen 15006
mp 126 14931 15007
intro 15008
= 11418 1
spec 106 0 1778
= 3582 1
subst 15012 5 1 1778 11422
mp 15010 15011 15013
intro 15014
intro 15015
gen 15016
gen 15017
mp 111 15009 15018
intro 15019
= 11443 193
spec 100 51 1778
= 1 6
subst 15023 193 233 11462 14235
subst 11447 233 193 15024 11445
mp 15021 15022 15025
intro 15026
gen 15027
mp 103 15020 15028
intro 15029
spec 95 1 1778
spec 3 1 1778
mp 3 15031 15032
intro 15033
gen 15034
mp 98 15030 15035
intro 15036
= 11448 1
spec 90 0 1778
mp 15038 15039 11452
intro 15040
gen 15041
mp 93 15037 15042
intro 15043
* 69 193
* 5 193
* 17 15046
= 15045 15047
imp 84 15048
all 15049
* 59 0
* 1 0
* 5 15052
= 15051 15053
ind 84
* 69 0
= 15056 1
* 5 0
= 13903 70
= 1 15058
mul0 1
law 15061
refl 15052
law 15063
subst 15060 15052 0 15062 15064
refl 15058
law 15066
subst 15059 0 15052 15065 15067
= 1 13903
mul0 5
law 15070
subst 15069 15058 0 15071 15067
subst 2794 15058 15053 15068 15072
mul0 59
law 15074
subst 15057 0 15053 15073 15075
mp 15054 15055 15076
* 518 6
= 15078 1
+ 82 69
* 518 5
+ 15081 518
= 15082 1
+ 83 69
+ 12120 518
= 15085 1
+ 59 5
* 17 15087
+ 69 17
* 112 15089
= 15090 435
* 17 6
= 1 15092
mulS 5 1
law 15094
refl 15046
law 15096
subst 15093 15046 15087 15095 15097
refl 15088
law 15099
subst 15091 15087 15046 15098 15100
= 1 15090
+ 69 1
* 112 15103
+ 12120 435
= 15104 15105
spec 9694 59 9695
spec 15106 5 15107
subst 15102 15088 15084 15108 15100
subst 15086 15088 15047 15101 15109
= 15082 11204
refl 15080
law 15112
subst 15111 82 83 1778 15113
subst 15083 15084 15047 15110 15114
mulS 69 1
law 15116
subst 15079 15080 15047 15115 15117
intro 15118
gen 15119
mp 15050 15077 15120
gen 15121
gen 15122
mp 87 15044 15123
intro 15124
+ 112 17
* 15126 5
= 15127 1
* 1 18
* 5 15126
= 15130 1
+ 5077 64
+ 9476 9500
= 15133 1
+ 70 64
+ 148 9500
= 15136 13855
spec 66 1 1778
spec 65 5 15138
refl 15135
law 15140
subst 15137 64 59 15139 15141
+ 1 9500
= 15133 15143
spec 65 17 15138
refl 15132
law 15146
subst 15144 5077 70 15145 15147
subst 15134 15135 77 15142 15148
* 5 113
+ 9476 59
= 15150 15151
spec 73 17 8910
spec 15152 5 15153
subst 15131 15132 77 15149 15154
* 15126 1
* 1 15126
= 15156 15157
spec 66 18 1778
spec 15158 1 15159
subst 15128 15129 77 15155 15160
gen 15161
gen 15162
gen 15163
mp 81 15125 15164
intro 15165
* 17 14259
* 17 193
+ 69 15168
= 15167 15169
imp 72 15170
all 15171
* 5 11448
+ 59 15058
= 15173 15174
ind 72
* 17 11418
= 15177 1
= 69 1
+ 59 0
+ 69 0
= 15181 15103
refl 15180
law 15183
subst 15182 0 15058 15072 15184
= 1 15181
add0 59
law 15187
subst 15186 15180 59 15188 15184
subst 15179 15180 15174 15185 15189
= 15177 70
refl 15173
law 15192
subst 15191 11448 1 11452 15193
subst 15178 59 15174 15190 15194
mp 15175 15176 15195
* 112 14273
= 15197 1
* 17 9
s 18
* 112 15200
= 15201 1
+ 68 17
* 112 18
+ 15204 112
= 15205 1
+ 71 17
+ 518 148
+ 15208 112
= 15209 1
+ 70 17
+ 69 15211
+ 148 112
+ 518 15213
+ 518 1
= 15214 15215
* 112 6
= 1 15217
mulS 17 1
law 15219
refl 15168
law 15221
subst 15218 15168 15211 15220 15222
refl 15212
law 15224
subst 15216 15211 15168 15223 15225
+ 15208 1
+ 518 13855
= 15227 15228
+ 3457 5
+ 15230 1
+ 3457 8
= 15231 15232
all 15233
spec 23 69 1778
spec 15234 70 15235
spec 15229 17 15236
subst 15210 15212 15169 15226 15237
= 15205 3837
refl 15203
law 15240
subst 15239 68 71 1778 15241
subst 15206 15207 15169 15238 15242
mulS 17 8
law 15244
subst 15202 15203 15169 15243 15245
= 15197 435
addS 5 1
law 15248
refl 15167
law 15250
subst 15247 14259 9 15249 15251
subst 15198 15199 15169 15246 15252
intro 15253
gen 15254
mp 15172 15196 15255
gen 15256
gen 15257
mp 75 15166 15258
intro 15259
= 15046 12980
imp 65 15261
all 15262
= 15052 48
ind 65
= 15058 1
* 0 5
= 1 15267
spec 49 1 1778
refl 48
law 15270
subst 15268 48 0 15269 15271
subst 15266 0 48 15272 15062
mp 15264 15265 15273
= 15092 1
= 15089 1
+ 64 5
* 6 17
= 1 15278
spec 62 1 1778
spec 61 5 15280
refl 12980
law 15282
subst 15279 12980 15277 15281 15283
= 15089 42
refl 15087
law 15286
subst 15285 59 64 1778 15287
subst 15276 15277 12980 15284 15288
subst 15275 15087 12980 15289 15095
intro 15290
gen 15291
mp 15263 15274 15292
gen 15293
mp 67 15260 15294
intro 15295
* 6 193
+ 15046 193
= 15297 15298
imp 61 15299
all 15300
+ 15052 0
= 13104 15302
ind 61
= 13108 1
+ 15058 0
= 1 15306
add0 15052
law 15308
refl 15302
law 15310
subst 15307 15302 15052 15309 15311
subst 2794 15052 15302 15312 15065
subst 15305 0 15302 15313 13112
mp 15303 15304 15314
* 168 6
= 15316 1
+ 11671 168
= 15318 1
+ 60 6
+ 69 5
+ 15321 168
= 15322 1
+ 60 5
s 15324
+ 15321 17
s 15326
= 15327 1
+ 15087 1
s 15329
+ 15089 5
s 15331
= 15332 1
+ 15087 193
+ 15089 6
= 15335 14261
refl 15334
law 15337
subst 15336 15087 15046 15098 15338
= 1 15335
addS 15087 1
law 15341
subst 15340 15334 15330 15342 15338
subst 15333 15334 15298 15339 15343
= 15327 193
+ 15321 1
+ 15103 5
= 15346 15347
+ 610 1
+ 15215 5
= 15349 15350
all 15351
spec 29 59 1778
spec 15352 1 15353
spec 15348 5 15354
refl 15325
law 15356
subst 15345 15324 15329 15355 15357
subst 15328 15330 15298 15344 15358
addS 60 5
law 15360
subst 15323 15325 15298 15359 15361
= 15318 14265
subst 15363 58 60 1778 13232
subst 15319 15320 15298 15362 15364
mulS 6 1
law 15366
subst 15317 13230 15298 15365 15367
intro 15368
gen 15369
mp 15301 15315 15370
gen 15371
mp 63 15296 15372
intro 15373
* 51 193
= 15375 193
imp 56 15376
all 15377
* 51 0
= 15379 0
ind 56
mul0 51
law 15382
mp 15380 15381 15383
* 51 6
= 15385 1
+ 55 51
+ 245 51
= 15388 1
+ 55 0
s 15390
+ 245 0
s 15392
= 15393 1
s 55
= 246 193
refl 15395
law 15397
subst 15396 55 1 1778 15398
= 15393 193
add0 55
law 15401
refl 15391
law 15403
subst 15400 15390 55 15402 15404
subst 15394 15395 193 15399 15405
addS 55 0
law 15407
subst 15389 15391 193 15406 15408
mulS 51 1
law 15410
subst 15386 15387 193 15409 15411
intro 15412
gen 15413
mp 15378 15384 15414
mp 57 15374 15415
intro 15416
= 8857 1
+ 15052 1
+ 15058 5
= 15420 1
= 15420 13
refl 15419
law 15423
subst 15422 15052 0 15062 15424
subst 15421 2 1 15032 15425
mulS 1 0
law 15427
subst 15418 15419 1 15426 15428
gen 15429
mp 54 15417 15430
intro 15431
* 0 193
= 15433 0
imp 49 15434
all 15435
* 0 0
= 15437 0
ind 49
mul0 0
law 15440
mp 15438 15439 15441
* 0 6
= 15443 1
+ 48 0
+ 15267 0
= 15446 1
add0 48
law 15448
subst 15447 48 0 1778 15449
mulS 0 1
law 15451
subst 15444 15445 0 15450 15452
intro 15453
gen 15454
mp 15436 15442 15455
mp 50 15432 15456
intro 15457
= 113 25
imp 15459 4340
= 128 8
= 127 5
imp 15461 15462
all 15463
spec 40 17 1778
spec 15464 5 15465
spec 15460 1 15466
= 135 1
= 14321 1
spec 14 5 11444
subst 15469 13 8 15470 1778
subst 15468 42 8 15471 14357
mp 36 15467 15472
intro 15473
gen 15474
gen 15475
gen 15476
mp 47 15458 15477
intro 15478
+ 17 193
= 15480 14259
imp 15481 37
imp 38 15482
all 15483
= 11418 11448
imp 15485 104
ind 38
subst 15012 11448 1 11452 1778
subst 4160 11418 1 15488 14278
intro 15489
mp 15486 15487 15490
= 14316 9
inj 25 8
law 15493
+ 112 6
= 15495 1
subst 15496 14259 9 15249 1778
= 1 15495
addS 17 1
law 15499
refl 15480
law 15501
subst 15498 15480 14316 15500 15502
subst 14319 15480 9 15497 15503
mp 15492 15494 15504
mp 36 1778 15505
intro 15506
intro 15507
gen 15508
mp 15484 15491 15509
gen 15510
gen 15511
mp 41 15479 15512
intro 15513
+ 112 18
= 15515 1
+ 15126 5
= 15517 1
+ 8815 1
+ 17 112
+ 15520 1
= 15521 9545
spec 8764 17 8765
spec 15522 1 15523
= 15517 13
spec 3838 5 3839
refl 19
law 15527
subst 15525 18 8815 15526 15528
subst 15518 15519 31 15524 15529
= 1 15517
+ 15126 1
= 15532 9544
spec 3893 5 3894
spec 15533 1 15534
subst 15531 19 20 15535 15528
subst 15516 19 31 15530 15536
gen 15537
gen 15538
gen 15539
mp 35 15514 15540
intro 15541
+ 17 13
+ 135 17
= 1 15544
spec 3893 1 3894
spec 8763 5 15546
refl 26
law 15548
subst 15545 26 15543 15547 15549
= 15515 113
refl 20
law 15552
subst 15551 8 13 9063 15553
subst 15516 15543 26 15550 15554
subst 15518 20 26 15555 15535
gen 15556
gen 15557
gen 15558
mp 30 15542 15559
intro 15560
+ 18 193
+ 17 14259
= 15562 15563
imp 21 15564
all 15565
+ 8 0
+ 5 11448
= 15567 15568
ind 21
+ 18 0
= 15571 1
= 18 25
= 1 11418
refl 11448
law 15575
subst 15574 11448 1 11452 15576
refl 8
law 15578
subst 15573 1 11448 15577 15579
add0 8
law 15581
subst 15572 8 15568 15580 15582
mp 15569 15570 15583
+ 15126 6
= 15585 1
s 19
s 15517
= 15588 1
s 20
s 15515
= 15591 1
+ 17 9
+ 112 15200
= 15594 113
= 1 14273
subst 15596 14259 9 15249 14289
refl 15593
law 15598
subst 15595 9 14259 15597 15599
= 1 15594
addS 17 8
law 15602
subst 15601 15593 15590 15603 15599
subst 15592 15593 15563 15600 15604
= 15588 193
refl 15587
law 15607
subst 15606 19 20 1778 15608
subst 15589 15590 15563 15605 15609
addS 18 1
law 15611
subst 15586 15587 15563 15610 15612
intro 15613
gen 15614
mp 15566 15584 15615
gen 15616
gen 15617
mp 24 15561 15618
intro 15619
= 14259 11390
imp 14 15621
all 15622
= 11448 2
ind 14
+ 0 5
= 1 15626
refl 2
law 15628
subst 15627 2 1 15032 15629
subst 15010 1 2 15630 11452
mp 15624 15625 15631
= 15200 1
s 13
= 1 11393
spec 11 1 1778
spec 10 5 15636
subst 15635 11390 15634 15637 11464
= 15200 193
refl 9
law 15640
subst 15639 8 13 1778 15641
subst 15633 15634 11390 15638 15642
subst 14274 9 11390 15643 15249
intro 15644
gen 15645
mp 15623 15632 15646
gen 15647
mp 16 15620 15648
intro 15649
+ 6 193
s 14259
= 15651 15652
imp 10 15653
all 15654
+ 193 0
= 15656 11449
ind 10
+ 6 0
= 15659 1
subst 14212 1 11448 15577 14235
add0 193
law 15662
subst 15660 193 11449 15661 15663
mp 15657 15658 15664
+ 168 6
= 15666 1
s 7
s 11396
= 15669 1
s 9
s 15200
= 15672 193
refl 15671
law 15674
subst 15673 9 14259 15597 15675
= 15669 193
refl 15668
law 15678
subst 15677 7 9 1778 15679
subst 15670 15671 15652 15676 15680
addS 6 1
law 15682
subst 15667 15668 15652 15681 15683
intro 15684
gen 15685
mp 15655 15665 15686
gen 15687
mp 12 15650 15688
intro 15689
+ 0 193
= 15691 193
imp 3 15692
all 15693
+ 0 0
= 15695 0
ind 3
add0 0
law 15698
mp 15696 15697 15699
+ 0 6
= 15701 1
s 2
s 15626
= 15704 193
refl 15703
law 15706
subst 15705 2 1 1778 15707
addS 0 1
law 15709
subst 15702 15703 193 15708 15710
intro 15711
gen 15712
mp 15694 15700 15713
mp 4 15690 15714"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 5 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n2)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∃ n5 : Nat, (((Nat.succ n1) + n5) = (n4 * n0)))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n2))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n1) + n4) = n3))))))))) :=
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
