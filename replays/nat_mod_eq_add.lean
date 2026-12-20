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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n5
v n6
v n1
* 1 2
+ 0 3
v n4
v n0
* 1 6
+ 5 7
= 4 8
bot
imp 9 10
all 11
imp 12 10
imp 13 10
all 14
imp 15 10
v n3
+ 17 3
v n2
+ 19 7
= 18 20
imp 21 10
all 22
imp 23 10
imp 24 10
all 25
imp 26 10
+ 0 17
+ 28 3
+ 5 19
+ 30 7
= 29 31
imp 32 10
all 33
imp 34 10
imp 35 10
all 36
imp 37 10
imp 27 38
imp 16 39
all 40
all 41
all 42
all 43
all 44"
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
* 0 1
= 36 0
all 37
* 6 1
* 5 1
+ 40 1
= 39 41
all 42
all 43
* 1 5
= 40 45
all 46
all 47
* 17 8
* 17 5
* 17 1
+ 50 51
= 49 52
all 53
all 54
all 55
v n4
v n5
* 58 5
+ 57 59
v n3
* 58 1
+ 61 62
= 60 63
bot
imp 64 65
all 66
imp 67 65
imp 68 65
all 69
imp 70 65
+ 61 59
+ 17 62
= 72 73
imp 74 65
all 75
imp 76 65
imp 77 65
all 78
imp 79 65
= 60 73
imp 81 65
all 82
imp 83 65
imp 84 65
all 85
imp 86 65
imp 80 87
imp 71 88
all 89
all 90
all 91
all 92
+ 57 17
+ 94 59
+ 61 17
+ 96 62
= 95 97
imp 98 65
all 99
imp 100 65
imp 101 65
all 102
imp 103 65
imp 71 104
all 105
all 106
all 107
all 108
+ 17 57
+ 110 59
+ 17 61
+ 112 62
= 111 113
imp 114 65
all 115
imp 116 65
imp 117 65
all 118
imp 119 65
imp 71 120
all 121
all 122
all 123
all 124
+ 57 61
v n6
* 127 5
+ 126 128
* 127 1
+ 94 130
= 129 131
imp 132 65
all 133
imp 134 65
imp 135 65
all 136
imp 137 65
+ 58 61
+ 139 128
+ 126 130
= 140 141
imp 142 65
all 143
imp 144 65
imp 145 65
all 146
imp 147 65
+ 127 57
v n7
* 150 5
+ 149 151
+ 58 57
* 150 1
+ 153 154
= 152 155
imp 156 65
all 157
imp 158 65
imp 159 65
all 160
imp 161 65
+ 153 151
+ 17 154
= 163 164
imp 165 65
all 166
imp 167 65
imp 168 65
all 169
imp 170 65
= 152 164
imp 172 65
all 173
imp 174 65
imp 175 65
all 176
imp 177 65
imp 171 178
imp 162 179
+ 150 58
v n8
* 182 5
+ 181 183
* 182 1
+ 61 185
= 184 186
imp 187 65
all 188
imp 189 65
imp 190 65
all 191
imp 192 65
+ 61 183
+ 17 185
= 194 195
imp 196 65
all 197
imp 198 65
imp 199 65
all 200
imp 201 65
= 184 195
imp 203 65
all 204
imp 205 65
imp 206 65
all 207
imp 208 65
imp 202 209
imp 193 210
all 211
v n9
* 213 5
+ 57 214
* 213 1
+ 61 216
= 215 217
imp 218 65
all 219
imp 220 65
imp 221 65
all 222
imp 223 65
+ 61 214
+ 17 216
= 225 226
imp 227 65
all 228
imp 229 65
imp 230 65
all 231
imp 232 65
= 215 226
imp 234 65
all 235
imp 236 65
imp 237 65
all 238
imp 239 65
imp 233 240
imp 224 241
all 242
all 243
+ 61 5
hyp
spec 92 57 246
spec 244 245 247
spec 212 18 248
spec 180 25 249
+ 58 128
+ 57 130
= 251 252
imp 253 65
all 254
imp 255 65
imp 256 65
all 257
imp 258 65
+ 127 151
+ 58 154
= 260 261
imp 262 65
all 263
imp 264 65
imp 265 65
all 266
imp 267 65
+ 127 17
+ 269 151
+ 58 17
+ 271 154
= 270 272
imp 273 65
all 274
imp 275 65
imp 276 65
all 277
imp 278 65
imp 268 279
+ 150 183
= 281 186
imp 282 65
all 283
imp 284 65
imp 285 65
all 286
imp 287 65
+ 150 17
+ 289 183
+ 96 185
= 290 291
imp 292 65
all 293
imp 294 65
imp 295 65
all 296
imp 297 65
imp 288 298
all 299
+ 94 214
+ 96 216
= 301 302
imp 303 65
all 304
imp 305 65
imp 306 65
all 307
imp 308 65
imp 224 309
all 310
all 311
spec 108 57 246
spec 312 61 313
spec 300 17 314
spec 280 5 315
mp 259 316 246
mp 148 250 317
+ 61 128
+ 17 130
= 319 320
imp 321 65
all 322
imp 323 65
imp 324 65
all 325
imp 326 65
+ 57 151
+ 61 154
= 328 329
imp 330 65
all 331
imp 332 65
imp 333 65
all 334
imp 335 65
+ 110 151
+ 112 154
= 337 338
imp 339 65
all 340
imp 341 65
imp 342 65
all 343
imp 344 65
imp 336 345
+ 58 183
= 347 186
imp 348 65
all 349
imp 350 65
imp 351 65
all 352
imp 353 65
+ 17 58
+ 355 183
+ 112 185
= 356 357
imp 358 65
all 359
imp 360 65
imp 361 65
all 362
imp 363 65
imp 354 364
all 365
+ 110 214
+ 112 216
= 367 368
imp 369 65
all 370
imp 371 65
imp 372 65
all 373
imp 374 65
imp 224 375
all 376
all 377
spec 124 57 246
spec 378 5 379
spec 366 1 380
spec 346 17 381
mp 327 382 246
mp 138 318 383
intro 384
intro 385
gen 386
gen 387
gen 388
gen 389
gen 390
intro 391
+ 61 58
+ 393 128
+ 61 57
+ 395 130
= 394 396
imp 397 65
all 398
imp 399 65
imp 400 65
all 401
imp 402 65
+ 57 127
+ 404 151
+ 57 58
+ 406 154
= 405 407
imp 408 65
all 409
imp 410 65
imp 411 65
all 412
imp 413 65
* 127 17
+ 393 415
= 416 396
imp 417 65
all 418
imp 419 65
spec 412 5 246
spec 418 1 246
= 416 1
+ 17 60
+ 58 415
+ 61 425
= 426 1
+ 17 63
+ 57 128
+ 61 429
= 430 1
* 1 58
+ 432 112
+ 395 128
= 1 434
= 434 1
+ 112 432
* 5 127
+ 395 438
= 439 1
+ 432 61
+ 17 441
+ 438 1
+ 61 443
+ 61 1
+ 438 445
= 444 446
+ 57 8
+ 57 1
+ 5 449
= 448 450
all 451
spec 34 17 246
spec 452 432 453
spec 447 61 454
+ 61 432
+ 17 456
+ 57 438
+ 61 458
= 459 445
+ 1 57
= 449 461
spec 15 61 246
spec 462 432 463
refl 457
law 465
subst 460 456 441 464 466
+ 395 1
+ 61 449
= 468 469
+ 57 5
+ 471 1
= 472 448
all 473
spec 23 17 246
spec 474 61 475
spec 470 432 476
subst 440 457 442 467 477
subst 440 442 433 455 478
= 434 468
* 1 127
= 130 481
spec 47 58 246
spec 482 1 483
refl 113
law 485
subst 480 62 432 484 486
subst 436 437 433 479 487
subst 435 113 433 488 486
= 430 445
= 429 1
= 429 449
refl 63
law 493
subst 492 62 432 484 494
subst 491 456 441 464 495
refl 428
law 497
subst 490 63 441 496 498
subst 431 442 433 455 499
subst 431 433 113 489 500
= 426 445
refl 424
law 503
subst 502 60 63 246 504
subst 427 428 113 501 505
* 5 58
+ 507 110
= 1 426
+ 507 57
+ 17 510
* 17 127
+ 512 1
+ 61 513
+ 512 445
= 514 515
spec 452 507 453
spec 516 57 517
= 425 1
+ 57 507
+ 58 1
+ 1 58
= 521 522
spec 15 57 246
spec 523 507 524
= 425 521
spec 482 5 483
refl 60
law 528
subst 526 59 507 527 529
subst 519 520 510 525 530
subst 502 60 510 531 504
subst 427 511 508 518 532
subst 509 424 508 533 504
+ 110 507
+ 393 512
= 536 1
+ 17 520
+ 58 512
+ 61 539
= 540 445
refl 538
law 542
subst 541 520 510 525 543
+ 393 1
+ 61 521
= 545 546
spec 474 57 475
spec 547 507 548
subst 537 538 511 544 549
subst 537 511 508 518 550
= 416 545
refl 111
law 553
subst 552 59 507 527 554
subst 423 535 508 551 555
subst 423 508 424 534 556
subst 423 424 113 506 557
mp 114 422 558
intro 559
mp 420 421 560
intro 561
mp 414 246 562
intro 563
gen 564
mp 67 246 565
intro 566
dne 567
mp 403 246 568
intro 569
gen 570
mp 70 246 571
intro 572
dne 573
intro 574
gen 575
gen 576
gen 577
gen 578
mp 125 392 579
intro 580
+ 139 415
= 582 141
imp 583 65
all 584
imp 585 65
spec 160 5 246
spec 584 1 246
= 582 1
+ 60 17
+ 425 61
= 591 1
+ 63 17
+ 429 61
= 594 1
= 1 129
= 129 1
+ 1 128
= 129 598
spec 462 17 463
refl 97
law 601
subst 599 96 112 600 602
subst 597 113 437 487 603
subst 597 437 433 479 604
subst 596 97 433 605 602
+ 441 17
+ 438 57
+ 608 61
= 609 1
+ 432 96
+ 438 126
= 612 443
refl 611
law 614
subst 613 96 112 600 615
+ 608 1
+ 438 449
= 617 618
* 17 150
+ 620 5
+ 621 1
+ 620 8
= 622 623
all 624
spec 23 432 246
spec 625 61 626
spec 619 17 627
subst 610 611 433 616 628
+ 1 61
= 594 630
refl 593
law 632
subst 631 63 441 496 633
subst 595 607 433 629 634
subst 595 433 97 606 635
= 591 630
refl 590
law 638
subst 637 60 63 246 639
subst 592 593 97 636 640
= 1 591
+ 510 17
+ 512 58
+ 644 61
= 645 1
+ 507 94
+ 512 139
= 648 513
spec 523 17 524
refl 647
law 651
subst 649 94 110 650 652
+ 644 1
+ 512 521
= 654 655
* 61 150
+ 657 5
+ 658 1
+ 657 8
= 659 660
all 661
spec 23 507 246
spec 662 57 663
spec 656 17 664
subst 646 647 508 653 665
subst 637 60 510 531 639
subst 592 643 508 666 667
subst 642 590 508 668 639
+ 1 415
= 582 670
refl 95
law 672
subst 671 94 110 650 673
subst 589 111 535 555 674
subst 589 535 508 551 675
subst 589 508 590 669 676
subst 589 590 97 641 677
mp 98 588 678
intro 679
mp 586 587 680
intro 681
mp 162 246 682
intro 683
gen 684
mp 67 246 685
intro 686
dne 687
mp 148 246 688
intro 689
gen 690
mp 70 246 691
intro 692
dne 693
intro 694
gen 695
gen 696
gen 697
gen 698
mp 109 581 699
intro 700
+ 61 130
= 251 702
imp 703 65
all 704
imp 705 65
imp 706 65
all 707
imp 708 65
+ 57 154
= 260 710
imp 711 65
all 712
imp 713 65
imp 714 65
all 715
imp 716 65
+ 58 151
= 718 710
imp 719 65
all 720
imp 721 65
imp 722 65
all 723
+ 58 185
= 281 725
imp 726 65
all 727
imp 728 65
imp 729 65
all 730
imp 731 65
+ 182 214
+ 127 216
= 733 734
imp 735 65
all 736
imp 737 65
imp 738 65
all 739
imp 740 65
* 182 94
+ 150 742
= 743 725
imp 744 65
all 745
imp 746 65
spec 739 245 246
* 150 245
+ 127 749
* 150 25
+ 57 751
= 750 752
spec 745 25 246
= 743 1
* 150 61
+ 127 756
+ 757 151
* 182 57
+ 150 759
* 182 17
+ 760 761
= 762 1
* 150 17
+ 58 764
+ 765 151
* 182 61
+ 127 767
+ 768 761
= 769 1
+ 718 764
+ 127 761
+ 772 767
= 773 1
+ 710 764
+ 347 767
= 776 1
* 1 150
+ 620 57
+ 778 779
* 182 245
+ 58 781
= 1 782
= 782 1
+ 778 620
+ 57 785
* 5 182
* 61 182
+ 787 788
+ 58 789
= 790 1
+ 57 620
+ 778 792
+ 58 788
+ 787 794
+ 787 1
= 795 796
spec 523 620 524
refl 793
law 799
subst 797 792 779 798 800
+ 58 796
+ 787 521
= 802 803
+ 127 8
+ 127 1
+ 5 806
= 805 807
all 808
spec 34 57 246
spec 809 778 810
spec 804 620 811
subst 791 793 780 801 812
= 782 521
= 781 1
+ 1 17
* 150 816
+ 5 61
* 182 818
= 819 1
+ 154 764
+ 183 767
= 822 1
+ 778 764
+ 787 767
= 825 796
* 1 182
= 185 827
spec 47 150 246
spec 828 17 829
refl 824
law 831
subst 826 764 620 830 832
+ 1 767
= 822 834
spec 828 1 829
refl 821
law 837
subst 835 154 778 836 838
subst 823 824 785 833 839
* 182 8
+ 183 185
= 841 842
* 213 8
+ 214 216
= 844 845
all 846
spec 55 150 246
spec 847 1 848
spec 843 17 849
subst 820 821 785 840 850
= 781 185
= 445 630
spec 15 17 246
spec 853 1 854
refl 751
law 856
subst 852 25 816 855 857
subst 815 817 785 851 858
refl 752
law 860
subst 814 751 785 859 861
subst 784 786 780 813 862
subst 783 752 780 863 861
+ 778 57
+ 865 620
+ 787 58
+ 867 788
= 868 1
+ 867 1
= 870 803
* 17 213
+ 872 5
+ 873 1
+ 872 8
= 874 875
all 876
spec 23 778 246
spec 877 57 878
spec 871 620 879
subst 869 793 780 801 880
+ 865 764
+ 867 767
= 883 870
refl 882
law 885
subst 884 764 620 830 886
= 776 834
= 347 1
+ 57 778
spec 523 778 524
= 347 521
refl 710
law 893
subst 892 154 778 836 894
subst 889 890 865 891 895
refl 775
law 897
subst 888 710 865 896 898
subst 777 882 866 887 899
subst 777 866 780 881 900
subst 777 780 752 864 901
= 773 834
refl 771
law 904
subst 903 718 710 246 905
subst 774 775 752 902 906
* 5 150
+ 620 58
+ 908 909
= 1 773
+ 908 58
+ 912 620
* 17 182
+ 914 127
+ 915 788
= 916 1
+ 58 620
+ 908 918
+ 127 788
+ 914 920
+ 914 1
= 921 922
+ 1 127
= 806 924
spec 15 58 246
spec 925 620 926
refl 919
law 928
subst 923 918 909 927 929
+ 915 1
+ 914 806
= 931 932
* 61 213
+ 934 5
+ 935 1
+ 934 8
= 936 937
all 938
spec 23 908 246
spec 939 58 940
spec 933 620 941
subst 917 919 910 930 942
+ 912 764
+ 915 767
= 945 931
refl 944
law 947
subst 946 764 620 830 948
= 772 1
+ 58 908
spec 925 908 926
= 772 806
spec 828 5 829
refl 718
law 955
subst 953 151 908 954 956
subst 950 951 912 952 957
subst 903 718 912 958 905
subst 774 944 913 949 959
subst 774 913 910 943 960
subst 911 771 910 961 905
+ 909 908
+ 788 127
+ 964 914
= 965 1
+ 620 912
+ 788 922
+ 788 1
+ 914 969
= 968 970
* 57 213
+ 972 8
+ 972 1
+ 5 974
= 973 975
all 976
spec 34 620 246
spec 977 908 978
spec 971 58 979
+ 620 951
+ 127 914
+ 788 982
= 983 969
refl 981
law 985
subst 984 951 912 952 986
+ 964 1
+ 788 806
= 988 989
+ 972 5
+ 991 1
= 992 973
all 993
spec 23 620 246
spec 994 58 995
spec 990 908 996
subst 966 981 967 987 997
subst 966 967 910 980 998
+ 909 151
+ 964 761
= 1001 988
refl 1000
law 1003
subst 1002 151 908 954 1004
+ 1 761
= 769 1006
= 768 1
= 768 806
refl 765
law 1010
subst 1009 764 620 830 1011
subst 1008 918 909 927 1012
refl 766
law 1014
subst 1007 765 909 1013 1015
subst 770 1000 963 1005 1016
subst 770 963 910 999 1017
subst 770 910 771 962 1018
subst 770 771 752 907 1019
= 762 1006
refl 758
law 1022
subst 1021 757 765 246 1023
subst 763 766 752 1020 1024
+ 657 127
+ 908 1026
= 1 762
+ 1026 908
* 57 182
+ 1030 150
+ 1031 914
= 1032 1
+ 908 127
+ 657 1034
+ 1030 922
+ 1030 1
+ 914 1037
= 1036 1038
* 58 213
+ 1040 8
+ 1040 1
+ 5 1042
= 1041 1043
all 1044
spec 34 657 246
spec 1045 908 1046
spec 1039 127 1047
+ 127 908
+ 657 1049
+ 150 914
+ 1030 1051
= 1052 1037
+ 150 1
+ 1 150
= 1054 1055
spec 15 127 246
spec 1056 908 1057
refl 1050
law 1059
subst 1053 1049 1034 1058 1060
+ 1031 1
+ 1030 1054
= 1062 1063
+ 1040 5
+ 1065 1
= 1066 1041
all 1067
spec 23 657 246
spec 1068 127 1069
spec 1064 908 1070
subst 1033 1050 1035 1061 1071
subst 1033 1035 1027 1048 1072
+ 1026 151
+ 1031 761
= 1075 1062
refl 1074
law 1077
subst 1076 151 908 954 1078
= 760 1
+ 127 657
spec 1056 657 1057
= 760 1054
spec 828 61 829
refl 757
law 1085
subst 1083 756 657 1084 1086
subst 1080 1081 1026 1082 1087
subst 1021 757 1026 1088 1023
subst 763 1074 1029 1079 1089
subst 763 1029 1027 1073 1090
subst 1028 758 1027 1091 1023
+ 908 657
+ 127 1093
+ 914 1030
+ 150 1095
= 1096 1
+ 908 1081
+ 150 1030
+ 914 1099
= 1100 922
refl 1098
law 1102
subst 1101 1081 1026 1082 1103
+ 150 922
+ 914 1054
= 1105 1106
+ 182 8
+ 182 1
+ 5 1109
= 1108 1110
all 1111
spec 34 127 246
spec 1112 908 1113
spec 1107 657 1114
subst 1097 1098 1027 1104 1115
= 743 1054
= 742 1
* 150 818
* 182 110
= 1120 1
+ 151 756
+ 761 759
= 1123 1
+ 908 756
+ 914 759
= 1126 922
refl 1125
law 1128
subst 1127 756 657 1084 1129
+ 1 759
= 1123 1131
refl 1122
law 1133
subst 1132 151 908 954 1134
subst 1124 1125 1093 1130 1135
* 182 25
+ 761 185
= 1137 1138
spec 847 5 848
spec 1139 61 1140
subst 1121 1122 1093 1136 1141
= 742 185
spec 462 5 463
refl 749
law 1145
subst 1143 245 818 1144 1146
subst 1118 1119 1093 1142 1147
refl 750
law 1149
subst 1117 749 1093 1148 1150
subst 755 1094 1027 1116 1151
subst 755 1027 758 1092 1152
subst 755 758 752 1025 1153
mp 753 754 1154
intro 1155
mp 747 748 1156
intro 1157
mp 741 246 1158
intro 1159
gen 1160
mp 721 246 1161
intro 1162
dne 1163
mp 732 246 1164
intro 1165
gen 1166
mp 724 246 1167
intro 1168
dne 1169
mp 717 246 1170
intro 1171
gen 1172
mp 67 246 1173
intro 1174
dne 1175
mp 709 246 1176
intro 1177
gen 1178
mp 70 246 1179
intro 1180
dne 1181
intro 1182
intro 1183
gen 1184
gen 1185
gen 1186
gen 1187
mp 93 701 1188
intro 1189
s 1
+ 5 1191
* 17 1192
* 17 1191
+ 50 1194
= 1193 1195
imp 53 1196
all 1197
+ 1 0
* 5 1199
* 5 0
+ 40 1201
= 1200 1202
ind 53
+ 5 0
* 17 1205
= 1206 1
= 50 1
+ 40 0
+ 50 0
+ 50 1
= 1210 1211
* 17 0
= 1 1213
mul0 5
law 1215
refl 1201
law 1217
subst 1214 1201 0 1216 1218
refl 1209
law 1220
subst 1212 0 1201 1219 1221
= 1 1210
add0 40
law 1224
subst 1223 1209 40 1225 1221
subst 1208 1209 1202 1222 1226
= 1206 51
add0 1
law 1229
refl 1200
law 1231
subst 1228 1199 1 1230 1232
subst 1207 40 1202 1227 1233
mp 1203 1204 1234
+ 17 6
* 61 1236
= 1237 1
* 17 9
s 18
* 61 1240
= 1241 1
+ 49 17
* 61 18
+ 1244 61
= 1245 1
+ 52 17
* 61 17
* 61 5
+ 1248 1249
+ 1250 61
= 1251 1
+ 51 17
+ 50 1253
+ 1249 61
+ 1248 1255
+ 1248 1
= 1256 1257
* 61 6
= 1 1259
mulS 17 1
law 1261
refl 1194
law 1263
subst 1260 1194 1253 1262 1264
refl 1254
law 1266
subst 1258 1253 1194 1265 1267
+ 1250 1
+ 1249 1
+ 1248 1270
= 1269 1271
* 57 61
+ 1273 5
+ 1274 1
+ 1273 8
= 1275 1276
all 1277
spec 23 50 246
spec 1278 51 1279
spec 1272 17 1280
subst 1252 1254 1195 1268 1281
= 1245 630
refl 1243
law 1284
subst 1283 49 52 246 1285
subst 1246 1247 1195 1282 1286
mulS 17 8
law 1288
subst 1242 1243 1195 1287 1289
* 61 1
= 1237 1291
addS 5 1
law 1293
refl 1193
law 1295
subst 1292 1192 9 1294 1296
subst 1238 1239 1195 1290 1297
intro 1298
gen 1299
mp 1198 1235 1300
gen 1301
gen 1302
mp 56 1190 1303
intro 1304
* 5 1191
* 1191 5
= 1306 1307
imp 46 1308
all 1309
* 1 0
= 1311 36
ind 46
= 1201 1
* 0 5
= 1 1315
spec 37 1 246
refl 36
law 1318
subst 1316 36 0 1317 1319
mul0 1
law 1321
subst 1314 0 36 1320 1322
mp 1312 1313 1323
* 17 6
= 1325 1
+ 40 5
+ 50 17
= 1328 1
+ 45 5
* 6 17
= 1 1331
spec 43 1 246
spec 42 5 1333
refl 1307
law 1335
subst 1332 1307 1330 1334 1336
= 1328 816
refl 1327
law 1339
subst 1338 40 45 246 1340
subst 1329 1330 1307 1337 1341
mulS 5 1
law 1343
subst 1326 1327 1307 1342 1344
intro 1345
gen 1346
mp 1310 1324 1347
gen 1348
mp 48 1305 1349
intro 1350
* 6 1191
+ 1306 1191
= 1352 1353
imp 42 1354
all 1355
* 1191 0
+ 1311 0
= 1357 1358
ind 42
* 6 0
= 1361 1
= 0 1
+ 1201 0
= 1 1364
add0 1311
law 1366
refl 1358
law 1368
subst 1365 1358 1311 1367 1369
= 1 1201
refl 1311
law 1372
subst 1371 1311 0 1322 1373
subst 1363 1311 1358 1370 1374
mul0 1191
law 1376
subst 1362 0 1358 1375 1377
mp 1359 1360 1378
s 17
* 1380 6
= 1381 1
+ 39 6
* 1380 5
+ 1384 1380
= 1385 1
+ 41 6
+ 50 5
+ 1388 1380
= 1389 1
+ 41 5
s 1391
+ 1388 17
s 1393
= 1394 1
+ 1327 1
s 1396
+ 1328 5
s 1398
= 1399 1
+ 1327 1191
+ 1328 6
+ 1 6
= 1402 1403
= 1 1325
refl 1306
law 1406
subst 1405 1306 1327 1344 1407
refl 1401
law 1409
subst 1404 1327 1306 1408 1410
= 1 1402
addS 1327 1
law 1413
subst 1412 1401 1397 1414 1410
subst 1400 1401 1353 1411 1415
= 1394 1191
+ 1388 1
+ 1211 5
= 1418 1419
+ 1248 5
+ 1421 1
+ 1257 5
= 1422 1423
all 1424
spec 29 40 246
spec 1425 1 1426
spec 1420 5 1427
refl 1392
law 1429
subst 1417 1391 1396 1428 1430
subst 1395 1397 1353 1416 1431
addS 41 5
law 1433
subst 1390 1392 1353 1432 1434
+ 1 1380
= 1385 1436
refl 1383
law 1438
subst 1437 39 41 246 1439
subst 1386 1387 1353 1435 1440
mulS 6 1
law 1442
subst 1382 1383 1353 1441 1443
intro 1444
gen 1445
mp 1356 1379 1446
gen 1447
mp 44 1351 1448
intro 1449
* 0 1191
= 1451 0
imp 37 1452
all 1453
* 0 0
= 1455 0
ind 37
mul0 0
law 1458
mp 1456 1457 1459
* 0 6
= 1461 1
+ 36 0
+ 1315 0
= 1464 1
add0 36
law 1466
subst 1465 36 0 246 1467
mulS 0 1
law 1469
subst 1462 1463 0 1468 1470
intro 1471
gen 1472
mp 1454 1460 1473
mp 38 1450 1474
intro 1475
+ 61 18
= 1477 1
+ 96 5
= 1479 1
+ 5 17
+ 1481 1
+ 112 1
+ 17 445
= 1483 1484
+ 245 1
+ 61 8
= 1486 1487
all 1488
spec 23 5 246
spec 1489 17 1490
spec 1485 1 1491
= 1479 13
spec 853 5 854
refl 19
law 1495
subst 1493 18 1481 1494 1496
subst 1480 1482 31 1492 1497
= 1 1479
+ 96 1
+ 61 25
= 1500 1501
spec 474 5 475
spec 1502 1 1503
subst 1499 19 20 1504 1496
subst 1478 19 31 1498 1505
gen 1506
gen 1507
gen 1508
mp 35 1476 1509
intro 1510
+ 17 13
+ 245 17
= 1 1513
spec 474 1 475
spec 1488 5 1515
refl 26
law 1517
subst 1514 26 1512 1516 1518
= 1477 445
= 25 816
spec 15 5 246
spec 1521 1 1522
refl 20
law 1524
subst 1520 8 13 1523 1525
subst 1478 1512 26 1519 1526
subst 1480 20 26 1527 1504
gen 1528
gen 1529
gen 1530
mp 30 1511 1531
intro 1532
+ 18 1191
+ 17 1192
= 1534 1535
imp 21 1536
all 1537
+ 8 0
+ 5 1199
= 1539 1540
ind 21
+ 18 0
= 1543 1
= 18 25
= 1 1205
refl 1199
law 1547
subst 1546 1199 1 1230 1548
refl 8
law 1550
subst 1545 1 1199 1549 1551
add0 8
law 1553
subst 1544 8 1540 1552 1554
mp 1541 1542 1555
+ 96 6
= 1557 1
s 19
s 1479
= 1560 1
s 20
s 1477
= 1563 1
+ 17 9
+ 61 1240
= 1566 445
= 1 1236
refl 1192
law 1569
subst 1568 1192 9 1294 1570
refl 1565
law 1572
subst 1567 9 1192 1571 1573
= 1 1566
addS 17 8
law 1576
subst 1575 1565 1562 1577 1573
subst 1564 1565 1535 1574 1578
= 1560 1191
refl 1559
law 1581
subst 1580 19 20 246 1582
subst 1561 1562 1535 1579 1583
addS 18 1
law 1585
subst 1558 1559 1535 1584 1586
intro 1587
gen 1588
mp 1538 1556 1589
gen 1590
gen 1591
mp 24 1533 1592
intro 1593
+ 1191 5
= 1192 1595
imp 14 1596
all 1597
= 1199 2
ind 14
= 1205 1
+ 0 5
= 1 1602
spec 3 1 246
refl 2
law 1605
subst 1603 2 1 1604 1606
subst 1601 1 2 1607 1230
mp 1599 1600 1608
= 1236 1
= 1240 1
s 13
+ 6 17
= 1 1613
spec 11 1 246
spec 10 5 1615
refl 1595
law 1617
subst 1614 1595 1612 1616 1618
= 1240 1191
refl 9
law 1621
subst 1620 8 13 246 1622
subst 1611 1612 1595 1619 1623
subst 1610 9 1595 1624 1294
intro 1625
gen 1626
mp 1598 1609 1627
gen 1628
mp 16 1594 1629
intro 1630
+ 6 1191
s 1192
= 1632 1633
imp 10 1634
all 1635
+ 1191 0
s 1199
= 1637 1638
ind 10
+ 6 0
= 1641 1
= 6 1191
refl 1191
law 1644
subst 1643 1 1199 1549 1645
add0 1191
law 1647
subst 1642 1191 1638 1646 1648
mp 1639 1640 1649
+ 1380 6
= 1651 1
s 7
+ 1380 5
s 1654
= 1655 1
s 9
s 1240
= 1658 1191
refl 1657
law 1660
subst 1659 9 1192 1571 1661
= 1655 1191
refl 1653
law 1664
subst 1663 7 9 246 1665
subst 1656 1657 1633 1662 1666
addS 6 1
law 1668
subst 1652 1653 1633 1667 1669
intro 1670
gen 1671
mp 1636 1650 1672
gen 1673
mp 12 1631 1674
intro 1675
+ 0 1191
= 1677 1191
imp 3 1678
all 1679
+ 0 0
= 1681 0
ind 3
add0 0
law 1684
mp 1682 1683 1685
+ 0 6
= 1687 1
s 2
s 1602
= 1690 1191
refl 1689
law 1692
subst 1691 2 1 246 1693
addS 0 1
law 1695
subst 1688 1689 1191 1694 1696
intro 1697
gen 1698
mp 1680 1686 1699
mp 4 1676 1700"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n0 * n5)) = (n2 + (n0 * n6))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n3 + (n0 * n5)) = (n4 + (n0 * n6))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((n1 + n3) + (n0 * n5)) = ((n2 + n4) + (n0 * n6))) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n0 * n5)) = (n2 + (n0 * n6))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((n3 + (n0 * n5)) = (n4 + (n0 * n6))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((n1 + n3) + (n0 * n5)) = ((n2 + n4) + (n0 * n6)))))))))))) :=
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
