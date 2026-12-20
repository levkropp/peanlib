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
v n4
v n1
* 1 2
+ 0 3
v n2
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
s 5
+ 17 6
= 18 2
imp 19 10
all 20
imp 21 10
+ 5 0
+ 23 6
= 24 2
imp 25 10
all 26
imp 27 10
imp 22 28
imp 16 29
all 30
all 31
all 32"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 56 0
bot
imp 79 80
all 81
imp 82 80
all 83
= 8 5
imp 85 80
all 86
imp 87 80
all 88
= 2 5
imp 90 80
all 91
imp 92 80
all 93
= 8 6
imp 95 80
all 96
imp 97 80
all 98
= 5 1
= 25 5
imp 101 80
all 102
imp 103 80
imp 100 104
all 105
all 106
v n3
+ 108 1
= 109 17
imp 110 80
all 111
imp 112 80
= 109 5
imp 114 80
all 115
imp 116 80
imp 104 117
imp 113 118
all 119
all 120
all 121
v n4
+ 123 1
= 124 108
imp 125 80
all 126
imp 127 80
+ 123 17
+ 129 1
+ 108 5
= 130 131
imp 132 80
all 133
imp 134 80
imp 104 135
imp 128 136
all 137
all 138
all 139
all 140
* 123 17
+ 142 1
* 108 5
= 143 144
imp 145 80
all 146
imp 147 80
imp 104 148
imp 128 149
all 150
all 151
all 152
all 153
+ 131 1
= 155 18
imp 156 80
all 157
imp 158 80
imp 159 113
all 160
all 161
all 162
s 17
+ 164 1
= 165 6
imp 166 80
all 167
imp 168 80
imp 104 169
all 170
all 171
= 7 5
imp 173 80
all 174
imp 175 80
imp 176 80
all 177
= 165 5
imp 179 80
all 180
imp 181 80
imp 100 80
imp 182 183
all 184
all 185
= 1 0
imp 187 80
s 1
= 5 189
imp 190 80
all 191
imp 192 80
imp 188 193
all 194
imp 104 80
= 8 17
imp 197 80
all 198
imp 199 80
imp 196 200
all 201
all 202
imp 183 182
imp 104 204
all 205
all 206
imp 200 100
imp 104 208
all 209
all 210
+ 51 1
= 212 5
imp 213 80
all 214
imp 215 80
= 25 66
imp 217 80
all 218
imp 219 80
imp 216 220
all 221
all 222
= 67 5
imp 224 80
all 225
imp 226 80
imp 188 104
imp 227 228
all 229
all 230
= 8 0
imp 232 80
all 233
imp 234 80
imp 235 187
all 236
* 108 1
= 238 17
imp 239 80
all 240
imp 241 80
= 238 18
imp 243 80
all 244
imp 245 80
= 238 5
imp 247 80
all 248
imp 249 80
imp 246 250
imp 242 251
all 252
all 253
all 254
imp 246 242
imp 250 256
all 257
all 258
all 259
+ 17 144
+ 0 238
= 261 262
imp 263 80
all 264
imp 265 80
imp 266 80
all 267
imp 268 80
imp 269 227
all 270
all 271
+ 17 123
v n5
* 274 5
+ 273 275
+ 17 108
* 274 1
+ 277 278
= 276 279
imp 280 80
all 281
imp 282 80
imp 283 80
all 284
imp 285 80
+ 123 275
+ 108 278
= 287 288
imp 289 80
all 290
imp 291 80
imp 292 80
all 293
imp 294 80
imp 286 295
all 296
all 297
all 298
all 299
* 123 5
+ 108 301
* 123 1
+ 17 303
= 302 304
imp 305 80
all 306
imp 307 80
imp 308 80
all 309
imp 310 80
+ 17 301
+ 108 303
= 312 313
imp 314 80
all 315
imp 316 80
imp 317 80
all 318
imp 319 80
imp 311 320
all 321
all 322
all 323
imp 295 286
all 325
all 326
all 327
all 328
imp 227 269
all 330
all 331
+ 108 17
+ 333 303
= 302 334
imp 335 80
all 336
imp 337 80
imp 338 80
all 339
imp 340 80
imp 341 250
imp 250 341
imp 343 80
imp 342 344
imp 345 80
all 346
all 347
all 348
= 25 164
imp 350 80
all 351
imp 352 80
s 108
= 109 354
imp 355 80
all 356
imp 357 80
+ 354 1
= 359 5
imp 360 80
all 361
imp 362 80
imp 363 117
imp 358 364
= 124 17
imp 366 80
all 367
imp 368 80
= 124 5
imp 370 80
all 371
imp 372 80
imp 104 373
imp 369 374
all 375
hyp
spec 121 5 377
spec 376 6 378
spec 365 1 379
spec 98 5 377
mp 353 380 381
mp 182 382 377
+ 108 123
+ 384 1
= 385 17
imp 386 80
all 387
imp 388 80
= 155 17
imp 390 80
all 391
imp 392 80
= 385 131
imp 394 80
all 395
imp 396 80
+ 123 274
+ 398 1
= 399 129
imp 400 80
all 401
imp 402 80
= 130 5
imp 404 80
all 405
imp 406 80
= 399 5
imp 408 80
all 409
imp 410 80
imp 407 411
imp 403 412
v n6
+ 274 414
+ 415 1
= 416 17
imp 417 80
all 418
imp 419 80
= 416 5
imp 421 80
all 422
imp 423 80
imp 104 424
imp 420 425
all 426
spec 121 277 377
spec 427 25 428
spec 413 5 429
= 109 108
imp 431 80
all 432
imp 433 80
= 124 123
imp 435 80
all 436
imp 437 80
+ 274 1
= 439 5
imp 440 80
all 441
imp 442 80
+ 123 5
= 399 444
imp 445 80
all 446
imp 447 80
imp 443 448
imp 438 449
= 439 274
imp 451 80
all 452
imp 453 80
+ 274 17
+ 455 1
+ 274 5
= 456 457
imp 458 80
all 459
imp 460 80
imp 104 461
imp 454 462
all 463
+ 414 1
= 465 108
imp 466 80
all 467
imp 468 80
+ 414 17
+ 470 1
= 471 131
imp 472 80
all 473
imp 474 80
imp 104 475
imp 469 476
all 477
all 478
spec 140 17 377
spec 479 17 480
spec 464 108 481
spec 450 1 482
spec 88 17 377
mp 434 483 484
= 303 5
imp 486 80
all 487
imp 488 80
= 278 5
imp 490 80
all 491
imp 492 80
imp 188 443
imp 493 494
spec 230 108 377
spec 495 1 496
+ 129 278
= 287 498
imp 499 80
all 500
imp 501 80
imp 502 80
all 503
imp 504 80
imp 505 489
imp 489 505
imp 507 80
imp 506 508
* 414 5
+ 274 510
* 414 1
+ 455 512
= 511 513
imp 514 80
all 515
imp 516 80
imp 517 80
all 518
imp 519 80
imp 520 493
imp 493 520
imp 522 80
imp 521 523
imp 524 80
v n7
* 526 5
+ 108 527
* 526 1
+ 333 529
= 528 530
imp 531 80
all 532
imp 533 80
imp 534 80
all 535
imp 536 80
= 512 5
imp 538 80
all 539
imp 540 80
imp 537 541
imp 541 537
imp 543 80
imp 542 544
imp 545 80
all 546
spec 348 108 377
spec 547 17 548
spec 525 1 549
mp 506 377 377
intro 551
intro 552
mp 509 550 553
intro 554
dne 555
+ 17 512
= 511 557
imp 558 80
all 559
imp 560 80
imp 561 80
all 562
imp 563 80
= 1 131
refl 25
law 566
subst 565 25 5 377 567
subst 564 5 25 568 377
mp 505 556 569
mp 489 497 570
mp 188 571 377
mp 373 485 572
mp 397 430 573
= 131 1
imp 575 407
spec 106 25 377
spec 576 5 577
mp 101 578 377
mp 393 574 579
intro 580
= 359 17
imp 582 80
all 583
imp 584 80
s 123
+ 586 1
= 587 5
imp 588 80
all 589
imp 590 80
= 108 1
imp 592 80
imp 591 593
spec 185 17 377
spec 594 5 595
mp 585 596 377
+ 17 0
+ 108 0
= 599 1
= 599 109
= 1 5
refl 1
law 603
subst 602 1 0 377 604
refl 598
law 606
subst 601 0 1 605 607
subst 600 25 5 377 608
= 1 599
add0 17
law 611
subst 610 598 17 612 607
subst 592 598 5 609 613
mp 37 597 614
intro 615
mp 188 581 616
mp 389 377 617
intro 618
gen 619
mp 103 383 620
intro 621
dne 622
intro 623
intro 624
gen 625
gen 626
gen 627
intro 628
+ 0 303
= 312 630
imp 631 80
all 632
imp 633 80
imp 634 80
all 635
imp 636 80
+ 17 275
+ 0 278
= 638 639
imp 640 80
all 641
imp 642 80
imp 643 80
all 644
imp 645 80
imp 646 489
spec 271 17 377
spec 647 1 648
+ 333 301
+ 599 303
= 650 651
imp 652 80
all 653
imp 654 80
imp 655 80
all 656
imp 657 80
+ 277 275
+ 598 278
= 659 660
imp 661 80
all 662
imp 663 80
imp 664 80
all 665
imp 666 80
+ 108 275
= 668 639
imp 669 80
all 670
imp 671 80
imp 672 80
all 673
imp 674 80
imp 667 675
+ 273 510
+ 277 512
= 677 678
imp 679 80
all 680
imp 681 80
imp 682 80
all 683
imp 684 80
+ 123 510
+ 108 512
= 686 687
imp 688 80
all 689
imp 690 80
imp 691 80
all 692
imp 693 80
imp 685 694
all 695
+ 273 527
+ 277 529
= 697 698
imp 699 80
all 700
imp 701 80
imp 702 80
all 703
imp 704 80
+ 123 527
+ 108 529
= 706 707
imp 708 80
all 709
imp 710 80
imp 711 80
all 712
imp 713 80
imp 705 714
all 715
all 716
spec 299 17 377
spec 717 1 718
spec 696 0 719
spec 676 5 720
+ 123 108
+ 722 275
+ 17 278
= 723 724
imp 725 80
all 726
imp 727 80
imp 728 80
all 729
imp 730 80
+ 5 0
= 1 598
add0 5
law 734
refl 732
law 736
subst 733 732 5 735 737
+ 123 278
= 638 739
imp 740 80
all 741
imp 742 80
imp 743 80
all 744
imp 745 80
refl 8
law 747
= 287 724
imp 749 80
all 750
imp 751 80
imp 752 80
all 753
imp 754 80
imp 755 746
+ 108 510
= 757 557
imp 758 80
all 759
imp 760 80
imp 761 80
all 762
imp 763 80
+ 17 510
= 765 687
imp 766 80
all 767
imp 768 80
imp 769 80
all 770
imp 771 80
imp 764 772
all 773
spec 323 17 377
spec 774 5 775
spec 756 8 776
mp 341 777 377
subst 746 8 8 748 778
subst 731 5 732 738 779
mp 658 721 780
mp 637 649 781
intro 782
mp 342 377 783
= 650 313
imp 785 80
all 786
imp 787 80
imp 788 80
all 789
imp 790 80
+ 722 278
= 638 792
imp 793 80
all 794
imp 795 80
imp 796 80
all 797
imp 798 80
imp 731 799
spec 774 8 775
spec 800 5 801
+ 123 0
+ 803 278
= 638 804
imp 805 80
all 806
imp 807 80
imp 808 80
all 809
imp 810 80
imp 675 667
imp 694 685
all 813
imp 714 705
all 815
all 816
spec 328 17 377
spec 817 1 818
spec 814 0 819
spec 812 5 820
imp 489 646
spec 331 17 377
spec 822 1 823
mp 250 824 377
mp 637 821 825
subst 811 8 8 748 826
subst 731 732 5 735 827
mp 791 802 828
intro 829
mp 343 784 830
intro 831
gen 832
gen 833
gen 834
mp 349 629 835
intro 836
= 302 630
imp 838 80
all 839
imp 840 80
imp 841 80
all 842
imp 843 80
* 108 0
+ 17 845
= 846 262
imp 847 80
all 848
imp 849 80
spec 842 0 377
* 17 0
+ 5 852
+ 0 67
= 853 854
spec 848 1 377
= 846 1
= 17 1
= 144 1
* 1 17
+ 0 144
= 1 861
= 861 1
+ 0 860
spec 3 860 377
= 861 2
* 1 108
= 238 867
spec 63 17 377
spec 868 1 869
refl 854
law 871
subst 866 67 860 870 872
subst 863 864 860 865 873
subst 862 854 860 874 872
subst 859 860 854 875 870
= 1 144
refl 67
law 878
subst 877 67 5 377 879
subst 858 67 854 876 880
= 846 25
mul0 17
law 883
refl 853
law 885
subst 882 852 0 884 886
subst 857 732 5 735 887
subst 857 5 854 881 888
mp 855 856 889
intro 890
mp 850 851 891
intro 892
mp 844 377 893
intro 894
gen 895
mp 226 377 896
intro 897
dne 898
intro 899
gen 900
gen 901
mp 332 837 902
intro 903
+ 108 274
+ 905 510
+ 384 512
= 906 907
imp 908 80
all 909
imp 910 80
imp 911 80
all 912
imp 913 80
+ 123 414
+ 915 527
+ 398 529
= 916 917
imp 918 80
all 919
imp 920 80
imp 921 80
all 922
imp 923 80
* 414 17
+ 905 925
= 926 907
imp 927 80
all 928
imp 929 80
spec 922 5 377
spec 928 1 377
= 926 1
+ 17 287
+ 274 925
+ 108 935
= 936 1
+ 17 288
+ 108 686
= 939 1
* 1 274
+ 941 277
+ 384 510
= 1 943
= 943 1
+ 277 941
* 5 414
+ 384 947
= 948 1
+ 941 108
+ 17 950
+ 947 1
+ 108 952
+ 947 109
= 953 954
+ 123 8
+ 5 124
= 956 957
all 958
spec 34 17 377
spec 959 941 960
spec 955 108 961
+ 108 941
+ 17 963
+ 123 947
+ 108 965
= 966 109
+ 1 123
= 124 968
spec 15 108 377
spec 969 941 970
refl 964
law 972
subst 967 963 950 971 973
+ 108 124
= 385 975
+ 444 1
= 977 956
all 978
spec 23 17 377
spec 979 108 980
spec 976 941 981
subst 949 964 951 974 982
subst 949 951 942 962 983
= 943 385
* 1 414
= 512 986
spec 63 274 377
spec 987 1 988
refl 279
law 990
subst 985 278 941 989 991
subst 945 946 942 984 992
subst 944 279 942 993 991
= 939 109
= 686 1
= 686 124
refl 288
law 998
subst 997 278 941 989 999
subst 996 963 950 971 1000
refl 938
law 1002
subst 995 288 950 1001 1003
subst 940 951 942 962 1004
subst 940 942 279 994 1005
= 936 109
refl 934
law 1008
subst 1007 287 288 377 1009
subst 937 938 279 1006 1010
* 5 274
+ 1012 273
= 1 936
+ 1012 123
+ 17 1015
* 17 414
+ 1017 1
+ 108 1018
+ 1017 109
= 1019 1020
spec 959 1012 960
spec 1021 123 1022
= 935 1
+ 123 1012
+ 1 274
= 439 1026
spec 15 123 377
spec 1027 1012 1028
= 935 439
spec 987 5 988
refl 287
law 1032
subst 1030 275 1012 1031 1033
subst 1024 1025 1015 1029 1034
subst 1007 287 1015 1035 1009
subst 937 1016 1013 1023 1036
subst 1014 934 1013 1037 1009
+ 273 1012
+ 905 1017
= 1040 1
+ 17 1025
+ 274 1017
+ 108 1043
= 1044 109
refl 1042
law 1046
subst 1045 1025 1015 1029 1047
+ 905 1
+ 108 439
= 1049 1050
spec 979 123 980
spec 1051 1012 1052
subst 1041 1042 1016 1048 1053
subst 1041 1016 1013 1023 1054
= 926 1049
refl 276
law 1057
subst 1056 275 1012 1031 1058
subst 933 1039 1013 1055 1059
subst 933 1013 934 1038 1060
subst 933 934 279 1011 1061
mp 280 932 1062
intro 1063
mp 930 931 1064
intro 1065
mp 924 377 1066
intro 1067
gen 1068
mp 291 377 1069
intro 1070
dne 1071
mp 914 377 1072
intro 1073
gen 1074
mp 294 377 1075
intro 1076
dne 1077
intro 1078
gen 1079
gen 1080
gen 1081
gen 1082
mp 329 904 1083
intro 1084
= 668 739
imp 1086 80
all 1087
imp 1088 80
imp 1089 80
all 1090
imp 1091 80
+ 274 512
= 686 1093
imp 1094 80
all 1095
imp 1096 80
imp 1097 80
all 1098
imp 1099 80
spec 1098 1 377
= 304 302
spec 1087 5 377
* 274 17
+ 123 1104
= 1 1105
refl 302
law 1107
subst 1106 302 304 377 1108
mp 1102 1103 1109
intro 1110
mp 1089 1101 1111
intro 1112
mp 1100 377 1113
intro 1114
gen 1115
mp 307 377 1116
intro 1117
dne 1118
mp 1092 377 1119
intro 1120
gen 1121
mp 310 377 1122
intro 1123
dne 1124
intro 1125
gen 1126
gen 1127
gen 1128
mp 324 1085 1129
intro 1130
+ 123 512
= 511 1132
imp 1133 80
all 1134
imp 1135 80
imp 1136 80
all 1137
imp 1138 80
+ 414 527
+ 274 529
= 1140 1141
imp 1142 80
all 1143
imp 1144 80
imp 1145 80
all 1146
imp 1147 80
= 935 1132
imp 1149 80
all 1150
imp 1151 80
spec 1146 5 377
spec 1150 1 377
= 934 938
+ 1 935
+ 1 686
= 1156 1157
= 935 686
imp 1158 1159
* 526 108
+ 414 1161
+ 1 1162
= 1163 13
= 1162 5
imp 1164 1165
all 1166
spec 46 287 377
spec 1167 288 1168
spec 1160 17 1169
= 1 939
subst 1171 938 942 1005 1003
subst 945 942 938 1172 993
subst 933 279 938 1173 377
= 1 926
subst 1175 276 1013 1060 1058
subst 937 1013 276 1176 1037
subst 937 276 938 1174 1177
mp 1155 1170 1178
mp 289 1154 1179
intro 1180
mp 1152 1153 1181
intro 1182
mp 1148 377 1183
intro 1184
gen 1185
mp 282 377 1186
intro 1187
dne 1188
mp 1139 377 1189
intro 1190
gen 1191
mp 285 377 1192
intro 1193
dne 1194
intro 1195
gen 1196
gen 1197
gen 1198
gen 1199
mp 300 1131 1200
intro 1201
= 303 108
imp 1203 80
all 1204
imp 1205 80
+ 108 142
= 303 1207
imp 1208 80
all 1209
imp 1210 80
= 303 142
imp 1212 80
all 1213
imp 1214 80
= 278 444
imp 1216 80
all 1217
imp 1218 80
= 278 123
imp 1220 80
all 1221
imp 1222 80
imp 1219 1223
imp 493 1224
= 512 18
imp 1226 80
all 1227
imp 1228 80
= 512 17
imp 1230 80
all 1231
imp 1232 80
imp 1229 1233
imp 541 1234
all 1235
spec 259 108 377
spec 1236 17 1237
spec 1225 144 1238
= 144 144
spec 1213 5 377
refl 144
law 1242
mp 1240 1241 1243
intro 1244
mp 1215 1239 1245
= 238 261
spec 1209 1 377
= 301 1
= 1 1207
refl 261
law 1251
subst 1250 261 262 377 1252
+ 0 301
= 1 1254
= 1254 1
+ 0 867
spec 3 867 377
= 1254 2
* 1 123
= 303 1260
spec 63 108 377
spec 1261 1 1262
refl 262
law 1264
subst 1259 238 867 1263 1265
subst 1256 1257 867 1258 1266
subst 1255 262 867 1267 1265
subst 1249 867 262 1268 1263
subst 1249 262 261 1253 1269
mp 1247 1248 1270
intro 1271
mp 1211 1246 1272
mp 1206 377 1273
intro 1274
gen 1275
mp 265 377 1276
intro 1277
dne 1278
mp 242 377 1279
intro 1280
gen 1281
mp 268 377 1282
intro 1283
dne 1284
intro 1285
gen 1286
gen 1287
mp 272 1202 1288
intro 1289
+ 5 17
= 238 1291
imp 1292 80
all 1293
imp 1294 80
= 303 17
imp 1296 80
all 1297
imp 1298 80
= 303 18
imp 1300 80
all 1301
imp 1302 80
imp 1303 489
imp 1299 1304
= 278 17
imp 1306 80
all 1307
imp 1308 80
= 278 18
imp 1310 80
all 1311
imp 1312 80
imp 1313 493
imp 1309 1314
all 1315
spec 254 17 377
spec 1316 1 1317
spec 1305 5 1318
mp 250 1319 377
= 25 42
spec 15 5 377
spec 1321 1 1322
subst 489 8 13 1323 377
mp 1295 1320 1324
intro 1325
intro 1326
gen 1327
gen 1328
gen 1329
mp 260 1290 1330
intro 1331
= 303 333
imp 1333 80
all 1334
= 278 108
imp 1336 80
all 1337
imp 1338 80
+ 722 1
= 1340 123
imp 1341 80
all 1342
imp 1343 80
= 17 0
= 1 108
refl 17
law 1347
subst 1346 17 0 377 1348
spec 83 123 377
subst 541 0 17 1349 1350
intro 1351
= 109 0
imp 1353 80
all 1354
imp 1355 80
spec 236 17 377
+ 0 123
= 385 1358
imp 1359 80
all 1360
imp 1361 80
+ 0 5
= 977 1363
imp 1364 80
all 1365
imp 1366 80
= 124 0
imp 1368 80
all 1369
imp 1370 80
imp 1367 1371
+ 457 1
= 1373 18
imp 1374 80
all 1375
imp 1376 80
= 439 17
imp 1378 80
all 1379
imp 1380 80
imp 1377 1381
all 1382
spec 162 17 377
spec 1383 0 1384
spec 1372 108 1385
= 1340 1358
imp 1387 80
all 1388
imp 1389 80
= 385 722
imp 1391 80
all 1392
imp 1393 80
+ 274 123
= 399 1395
imp 1396 80
all 1397
imp 1398 80
+ 1395 1
= 1400 5
imp 1401 80
all 1402
imp 1403 80
imp 1404 411
imp 1399 1405
+ 0 108
spec 427 333 428
spec 1406 1407 1408
= 277 333
= 384 1
imp 1411 411
spec 106 277 377
spec 1412 333 1413
= 1 722
spec 969 17 970
refl 333
law 1417
subst 1415 333 277 1416 1418
mp 1410 1414 1419
mp 1394 1409 1420
= 124 1358
imp 1422 80
all 1423
imp 1424 80
= 1400 274
imp 1426 80
all 1427
imp 1428 80
imp 443 1404
imp 1429 1430
+ 414 274
+ 1432 1
= 1433 17
imp 1434 80
all 1435
imp 1436 80
= 1433 5
imp 1438 80
all 1439
imp 1440 80
imp 104 1441
imp 1437 1442
all 1443
spec 121 333 377
spec 1444 108 1445
spec 1431 1407 1446
mp 1344 1447 377
= 108 1407
= 123 1
imp 1450 443
spec 106 108 377
spec 1451 1407 1452
= 1 1358
spec 3 108 377
refl 1407
law 1456
subst 1454 1407 108 1455 1457
mp 1449 1453 1458
mp 1425 1448 1459
mp 1390 1421 1460
mp 1362 1386 1461
mp 1356 1357 1462
mp 1345 1352 1463
intro 1464
+ 275 1
= 1466 123
imp 1467 80
all 1468
imp 1469 80
= 1340 275
imp 1471 80
all 1472
imp 1473 80
= 1400 925
imp 1475 80
all 1476
imp 1477 80
+ 925 1
= 1479 5
imp 1480 80
all 1481
imp 1482 80
imp 1483 1404
imp 1478 1484
spec 1444 303 1445
spec 1485 108 1486
= 333 303
= 722 1
imp 1489 1404
spec 106 333 377
spec 1490 303 1491
= 1 275
refl 303
law 1494
subst 1493 303 333 377 1495
mp 1488 1492 1496
mp 1474 1487 1497
+ 1104 1
= 1499 123
imp 1500 80
all 1501
imp 1502 80
= 1466 1104
imp 1504 80
all 1505
imp 1506 80
* 414 108
= 1479 1508
imp 1509 80
all 1510
imp 1511 80
+ 1508 1
= 1513 5
imp 1514 80
all 1515
imp 1516 80
imp 1517 1483
imp 1512 1518
+ 1161 1
= 1520 17
imp 1521 80
all 1522
imp 1523 80
= 1520 5
imp 1525 80
all 1526
imp 1527 80
imp 104 1528
imp 1524 1529
all 1530
spec 121 303 377
spec 1531 301 1532
spec 1519 108 1533
= 465 414
imp 1535 80
all 1536
imp 1537 80
= 1479 510
imp 1539 80
all 1540
imp 1541 80
imp 104 1542
imp 1538 1543
+ 526 1
= 1545 526
imp 1546 80
all 1547
imp 1548 80
* 526 17
+ 1550 1
= 1551 527
imp 1552 80
all 1553
imp 1554 80
imp 104 1555
imp 1549 1556
all 1557
v n8
+ 1559 1
= 1560 108
imp 1561 80
all 1562
imp 1563 80
* 1559 17
+ 1565 1
= 1566 144
imp 1567 80
all 1568
imp 1569 80
imp 104 1570
imp 1564 1571
all 1572
all 1573
spec 153 123 377
spec 1574 123 1575
spec 1558 1 1576
spec 1544 5 1577
spec 88 123 377
mp 454 1578 1579
imp 117 80
= 8 108
imp 1582 80
all 1583
imp 1584 80
imp 1581 1585
spec 202 5 377
spec 1586 1 1587
mp 196 1588 377
mp 200 1580 1589
mp 1507 1534 1590
= 301 108
= 1104 1
imp 1593 1517
spec 106 301 377
spec 1594 108 1595
mp 1592 1596 377
mp 1503 1591 1597
mp 1470 1498 1598
mp 1344 1465 1599
mp 1339 377 1600
intro 1601
= 512 123
imp 1603 80
all 1604
imp 1605 80
spec 1604 1 377
= 739 722
+ 1 510
= 1609 968
= 510 123
imp 1610 1611
+ 1 1550
= 1613 13
= 1550 5
imp 1614 1615
all 1616
spec 46 278 377
spec 1617 108 1618
spec 1612 123 1619
= 511 1
+ 1104 278
+ 1508 510
= 1623 1
* 274 25
* 414 131
= 1626 1
= 1626 512
refl 1625
law 1629
subst 1628 25 5 377 1630
subst 1627 275 722 377 1631
= 1 1626
* 414 109
+ 1508 512
= 1634 1635
* 526 8
+ 527 529
= 1637 1638
all 1639
spec 71 274 377
spec 1640 17 1641
spec 1636 1 1642
subst 1633 1625 1622 1643 1630
subst 1624 1625 722 1632 1644
= 511 1609
= 1 1508
refl 1104
law 1648
subst 1647 1104 123 377 1649
refl 739
law 1651
subst 1646 123 1104 1650 1652
subst 1621 1622 722 1645 1653
mp 1608 1620 1654
mp 1336 1607 1655
intro 1656
mp 1606 377 1657
intro 1658
gen 1659
mp 103 377 1660
intro 1661
dne 1662
mp 1339 377 1663
intro 1664
mp 196 1602 1665
intro 1666
dne 1667
mp 1339 377 1668
intro 1669
gen 1670
mp 1335 377 1671
intro 1672
dne 1673
mp 1299 377 1674
intro 1675
gen 1676
mp 241 377 1677
intro 1678
dne 1679
intro 1680
intro 1681
gen 1682
gen 1683
gen 1684
mp 255 1332 1685
intro 1686
spec 210 1 377
spec 209 0 1688
mp 235 1689 377
spec 93 1 377
mp 93 1690 1691
intro 1692
gen 1693
mp 237 1687 1694
intro 1695
+ 144 1
= 1697 17
imp 1698 80
all 1699
imp 1700 80
= 109 144
imp 1702 80
all 1703
imp 1704 80
= 124 142
imp 1706 80
all 1707
imp 1708 80
= 143 5
imp 1710 80
all 1711
imp 1712 80
imp 1713 373
imp 1709 1714
imp 104 443
imp 1381 1716
all 1717
spec 121 17 377
spec 1718 67 1719
spec 1715 5 1720
= 124 301
imp 1722 80
all 1723
imp 1724 80
imp 216 1725
spec 222 17 377
spec 1726 1 1727
= 0 1
imp 1729 80
imp 1730 216
imp 93 1731
spec 206 0 377
spec 1732 1 1733
mp 93 1734 1691
refl 0
law 1736
subst 187 0 1 377 1737
mp 187 377 1738
intro 1739
mp 1730 1735 1740
mp 216 1728 1741
mp 1705 1721 1742
imp 859 1713
spec 106 67 377
spec 1744 5 1745
mp 224 1746 377
mp 1701 1743 1747
intro 1748
= 5 0
= 144 238
subst 1751 1 0 377 879
subst 859 852 0 884 1752
subst 858 67 0 1753 880
mp 1750 377 1754
intro 1755
mp 188 1749 1756
mp 113 377 1757
intro 1758
gen 1759
mp 226 377 1760
intro 1761
dne 1762
intro 1763
intro 1764
gen 1765
gen 1766
mp 231 1696 1767
intro 1768
* 17 51
+ 1770 1
= 1771 66
imp 1772 80
all 1773
imp 1774 80
= 25 1770
imp 1776 80
all 1777
imp 1778 80
* 108 51
= 109 1780
imp 1781 80
all 1782
imp 1783 80
+ 1780 1
= 1785 5
imp 1786 80
all 1787
imp 1788 80
imp 1789 117
imp 1784 1790
* 5 51
spec 376 1792 378
spec 1791 56 1793
= 5 1792
imp 858 117
spec 106 5 377
spec 1796 1792 1797
= 1 1770
spec 53 5 377
refl 1792
law 1801
subst 1799 1792 5 1800 1802
mp 1795 1798 1803
mp 1779 1794 1804
= 25 17
imp 1806 80
all 1807
imp 1808 80
= 1785 144
imp 1810 80
all 1811
imp 1812 80
imp 216 1813
imp 434 1814
= 143 301
imp 1816 80
all 1817
imp 1818 80
imp 104 1819
imp 438 1820
all 1821
= 439 108
imp 1823 80
all 1824
imp 1825 80
= 1499 144
imp 1827 80
all 1828
imp 1829 80
imp 104 1830
imp 1826 1831
all 1832
all 1833
spec 153 5 377
spec 1834 5 1835
spec 1822 51 1836
spec 1815 1 1837
spec 88 5 377
mp 1809 1838 1839
mp 216 1840 377
mp 1775 1805 1841
intro 1842
gen 1843
gen 1844
mp 223 1769 1845
intro 1846
= 165 17
imp 1848 80
all 1849
imp 1850 80
spec 177 5 377
imp 104 363
imp 585 1853
= 587 17
imp 1855 80
all 1856
imp 1857 80
imp 104 591
imp 1858 1859
all 1860
spec 121 6 377
spec 1861 1 1862
spec 1854 5 1863
imp 858 80
imp 1865 363
imp 117 1866
spec 206 5 377
spec 1867 1 1868
mp 104 1869 377
mp 183 1870 377
mp 182 1864 1871
mp 200 1872 377
mp 1851 1852 1873
intro 1874
dne 1875
intro 1876
intro 1877
gen 1878
gen 1879
mp 211 1847 1880
intro 1881
spec 194 1 377
mp 188 1883 377
= 587 108
imp 1885 80
all 1886
imp 1887 80
spec 1886 1 377
+ 586 5
= 1890 1
= 1 129
refl 131
law 1893
subst 1892 131 17 377 1894
subst 1346 17 131 1895 1348
= 1890 124
= 1 17
refl 5
law 1899
subst 1898 5 189 377 1900
+ 1 108
+ 51 1902
+ 108 189
+ 123 6
= 1 1905
= 1905 1
+ 108 212
+ 51 5
+ 123 1909
= 1910 1
+ 51 109
+ 51 444
= 1913 212
spec 969 1 970
refl 1912
law 1916
subst 1914 109 1902 1915 1917
+ 123 212
+ 51 124
= 1919 1920
+ 274 8
+ 5 439
= 1922 1923
all 1924
spec 34 108 377
spec 1925 51 1926
spec 1921 1 1927
subst 1911 1912 1903 1918 1928
= 1905 124
= 6 1
+ 1 51
spec 15 1 377
spec 14 51 1933
+ 5 51
= 1 1935
= 1935 1
+ 1 0
s 1938
s 732
= 1940 189
add0 1
law 1942
refl 1939
law 1944
subst 1941 1938 1 1943 1945
addS 1 0
law 1947
subst 1937 1939 189 1946 1948
refl 1932
law 1950
subst 1936 1932 189 1949 1951
subst 1931 1932 212 1934 1952
refl 1904
law 1954
subst 1930 189 212 1953 1955
subst 1907 1908 1903 1929 1956
subst 1906 1904 1903 1957 1955
+ 51 108
+ 1959 1
+ 51 123
+ 1961 5
= 1962 1
+ 1961 1
= 1964 1920
+ 1909 1
+ 51 8
= 1966 1967
all 1968
spec 23 51 377
spec 1969 108 1970
spec 1965 1 1971
subst 1963 1912 1903 1918 1972
= 1890 13
= 586 1
+ 108 51
spec 969 51 970
+ 123 51
= 1 1978
= 1978 1
s 599
s 803
= 1982 189
add0 108
law 1984
refl 1981
law 1986
subst 1983 599 108 1985 1987
addS 108 0
law 1989
subst 1980 1981 354 1988 1990
refl 1976
law 1992
subst 1979 1976 354 1991 1993
subst 1975 1976 1959 1977 1994
refl 359
law 1996
subst 1974 354 1959 1995 1997
subst 1891 1960 1903 1973 1998
subst 1891 1903 1904 1958 1999
subst 1897 189 5 1901 2000
subst 1891 131 17 1896 2001
mp 582 1889 2002
intro 2003
mp 1888 377 2004
intro 2005
gen 2006
mp 192 1884 2007
intro 2008
dne 2009
mp 585 377 2010
intro 2011
= 108 109
subst 2013 0 1 605 613
subst 592 25 5 377 2014
mp 37 377 2015
intro 2016
dne 2017
mp 585 377 2018
intro 2019
mp 188 2012 2020
intro 2021
dne 2022
mp 585 377 2023
intro 2024
gen 2025
mp 103 377 2026
intro 2027
dne 2028
intro 2029
intro 2030
gen 2031
gen 2032
mp 207 1882 2033
intro 2034
imp 182 80
= 8 164
imp 2037 80
all 2038
imp 2039 80
imp 2036 2040
all 2041
imp 202 2042
all 2043
imp 93 80
imp 2045 235
all 2046
ind 202
mp 93 377 1691
intro 2049
dne 2050
intro 2051
gen 2052
mp 2047 2048 2053
= 25 354
imp 2055 80
all 2056
imp 2057 80
= 8 586
imp 2059 80
all 2060
imp 2061 80
spec 171 1 377
spec 170 17 2063
imp 373 80
= 8 123
imp 2066 80
all 2067
imp 2068 80
imp 2065 2069
spec 2070 1 377
= 587 6
imp 2072 80
all 2073
imp 2074 80
imp 373 2075
spec 171 17 377
spec 2076 1 2077
mp 117 2078 377
subst 591 189 5 1901 2079
mp 585 377 2080
intro 2081
mp 1581 2071 2082
mp 1585 2064 2083
subst 2062 189 5 1901 2084
mp 2058 377 2085
intro 2086
gen 2087
mp 192 1884 2088
intro 2089
dne 2090
mp 2040 377 2091
intro 2092
= 8 354
imp 2094 80
all 2095
imp 2096 80
spec 93 6 377
subst 2097 0 1 605 2098
mp 2040 377 2099
intro 2100
mp 188 2093 2101
intro 2102
dne 2103
intro 2104
gen 2105
intro 2106
gen 2107
mp 2044 2054 2108
mp 203 2035 2109
intro 2110
= 189 0
imp 2112 80
= 6 189
imp 2114 80
all 2115
imp 2116 80
imp 2113 2117
imp 194 2118
all 2119
= 0 0
imp 2121 80
= 0 189
imp 2123 80
all 2124
imp 2125 80
imp 2122 2126
ind 194
mp 2121 377 1737
intro 2129
dne 2130
intro 2131
mp 2127 2128 2132
= 189 189
spec 2115 1 377
refl 189
law 2136
mp 2134 2135 2137
intro 2138
intro 2139
intro 2140
gen 2141
mp 2120 2133 2142
mp 195 2111 2143
intro 2144
mp 182 1864 377
spec 106 1 377
spec 105 5 2147
subst 1898 5 1 377 1900
mp 602 2148 2149
mp 200 2146 2150
mp 1851 1852 2151
intro 2152
intro 2153
gen 2154
gen 2155
mp 186 2145 2156
intro 2157
nz 1
law 2159
+ 5 189
= 2161 732
+ 1 6
= 2163 1938
= 6 0
imp 2164 2165
+ 1 164
= 2167 13
= 164 5
imp 2168 2169
all 2170
spec 46 189 377
spec 2171 0 2172
spec 2166 5 2173
+ 17 6
= 2175 1
+ 164 5
= 2177 1
subst 2178 5 732 738 377
+ 51 13
= 1 2177
+ 51 17
+ 2182 5
= 2183 1
+ 51 18
= 2185 212
refl 1967
law 2187
subst 2186 8 13 1323 2188
+ 2182 1
+ 51 25
= 2190 2191
spec 1969 5 1970
spec 2192 1 2193
subst 2184 1967 2180 2189 2194
= 2177 13
= 164 1
spec 1321 51 1322
+ 17 51
= 1 2199
= 2199 1
s 598
= 2202 189
refl 1940
law 2204
subst 2203 732 5 735 2205
addS 5 0
law 2207
subst 2201 1940 6 2206 2208
refl 1935
law 2210
subst 2200 1935 6 2209 2211
subst 2197 1935 1909 2198 2212
refl 7
law 2214
subst 2196 6 1909 2213 2215
subst 2178 1966 2180 2195 2216
subst 2181 7 2180 2217 2215
+ 5 212
+ 17 1909
= 2220 1
+ 17 212
= 2222 2191
+ 108 8
+ 5 109
= 2224 2225
all 2226
spec 34 5 377
spec 2227 51 2228
spec 2223 1 2229
subst 2221 1967 2180 2189 2230
= 2175 25
refl 2161
law 2233
subst 2232 189 212 1953 2234
subst 2176 2219 2180 2231 2235
subst 2176 2180 7 2218 2236
subst 2176 7 732 2179 2237
mp 2162 2174 2238
mp 2112 2160 2239
mp 80 377 2240
intro 2241
gen 2242
mp 175 377 2243
intro 2244
dne 2245
intro 2246
gen 2247
mp 178 2158 2248
intro 2249
= 359 164
imp 2251 80
all 2252
imp 2253 80
spec 2252 1 377
+ 354 5
= 2256 189
subst 1898 5 25 568 1900
= 2256 1
+ 51 42
s 25
s 131
= 1 2262
= 2262 1
+ 42 51
+ 5 108
+ 2266 51
= 2267 1
+ 1 2182
= 2219 1967
spec 34 1 377
spec 33 51 2271
spec 2270 17 2272
+ 1 2199
+ 5 1976
= 2275 8
= 109 1902
spec 15 17 377
spec 2277 51 2278
refl 2274
law 2280
subst 2276 2199 2182 2279 2281
+ 2266 1
= 2283 2225
spec 23 1 377
spec 22 17 2285
spec 2284 51 2286
subst 2268 2274 2269 2282 2287
subst 2268 2269 2260 2273 2288
s 42
= 1 2267
+ 42 0
s 2292
+ 2266 0
s 2294
= 2295 189
add0 42
law 2297
refl 2293
law 2299
subst 2296 2292 42 2298 2300
addS 42 0
law 2302
subst 2268 2293 2290 2301 2303
refl 2265
law 2305
subst 2291 2265 2290 2304 2306
= 2262 189
spec 2277 1 2278
refl 2261
law 2310
subst 2308 25 42 2309 2311
subst 2264 2290 2265 2307 2312
subst 2264 2265 2260 2289 2313
subst 2263 2261 2260 2314 2311
+ 1959 5
= 2316 1
+ 51 131
= 2318 212
refl 2191
law 2320
subst 2319 25 42 2309 2321
= 1960 1912
spec 1969 17 1970
spec 2323 1 2324
subst 2317 2191 2260 2322 2325
= 2256 13
= 354 1
= 1 1976
= 1976 1
= 1981 189
refl 2202
law 2332
subst 2331 598 17 612 2333
addS 17 0
law 2335
subst 2330 2202 164 2334 2336
refl 2199
law 2338
subst 2329 2199 164 2337 2339
subst 2328 2199 2182 2279 2340
refl 165
law 2342
subst 2327 164 2182 2341 2343
subst 2259 2190 2260 2326 2344
subst 2259 2260 2261 2315 2345
subst 2257 25 5 2258 2346
mp 166 2255 2347
intro 2348
mp 2254 377 2349
intro 2350
gen 2351
mp 103 377 2352
intro 2353
dne 2354
intro 2355
gen 2356
gen 2357
mp 172 2250 2358
intro 2359
spec 126 1 377
+ 109 5
= 2362 18
= 977 109
= 444 108
imp 2364 2365
= 456 8
= 455 5
imp 2367 2368
all 2369
spec 40 109 377
spec 2370 17 2371
spec 2366 5 2372
+ 444 17
= 2374 1
+ 1 2266
+ 129 5
= 1 2377
= 2377 1
+ 273 5
= 2380 1
+ 5 1902
spec 2227 1 2228
spec 32 108 2383
+ 17 444
= 2385 25
refl 2225
law 2387
subst 2386 109 1902 1915 2388
+ 273 1
+ 17 124
= 2390 2391
= 155 2224
all 2393
spec 23 5 377
spec 2394 108 2395
spec 2392 1 2396
subst 2381 2225 2382 2389 2397
subst 2381 2382 2376 2384 2398
= 2377 13
spec 969 5 970
refl 155
law 2402
subst 2400 131 2266 2401 2403
subst 2379 2283 2376 2399 2404
subst 2378 155 2376 2405 2403
+ 1902 5
+ 5 123
+ 2408 17
= 2409 1
+ 1 131
+ 5 129
= 2412 8
refl 2411
law 2414
subst 2413 131 2266 2401 2415
+ 2408 1
= 2417 957
spec 22 108 2285
spec 2418 5 2419
subst 2410 2411 2376 2416 2420
= 2374 42
refl 2362
law 2423
subst 2422 109 1902 1915 2424
subst 2375 2407 2376 2421 2425
subst 2375 2376 155 2406 2426
subst 2375 155 18 377 2427
mp 2363 2373 2428
mp 110 2361 2429
intro 2430
mp 128 377 2431
intro 2432
gen 2433
mp 158 377 2434
intro 2435
dne 2436
intro 2437
gen 2438
gen 2439
gen 2440
mp 163 2360 2441
intro 2442
* 274 108
+ 2444 1
= 2445 142
imp 2446 80
all 2447
imp 2448 80
* 414 123
+ 2450 1
= 2451 2444
imp 2452 80
all 2453
imp 2454 80
* 5 108
+ 2456 303
+ 2444 2457
= 2458 142
spec 2453 2457 377
* 17 123
+ 2461 61
+ 2450 2462
= 2463 867
= 1 274
= 1 470
refl 457
law 2467
subst 2466 457 123 377 2468
refl 123
law 2470
subst 2465 123 457 2469 2471
* 470 5
+ 2461 2473
+ 2450 2474
* 470 1
= 2475 2476
= 1 444
refl 109
law 2479
subst 2478 109 17 377 2480
subst 1346 17 109 2481 1348
= 2475 1
* 108 274
+ 2456 2484
+ 941 2485
+ 61 2486
* 457 109
* 470 444
= 1 2489
= 2489 1
+ 5 274
* 2492 1902
+ 17 414
* 2494 2408
= 2495 1
+ 61 2456
+ 941 2484
+ 2497 2498
* 5 17
+ 2500 2461
* 123 414
+ 947 2502
+ 2501 2503
= 2504 1
+ 2456 2498
+ 61 2506
+ 2461 2503
+ 2500 2508
+ 2500 1
= 2509 2510
+ 2461 952
+ 2461 1
+ 947 2513
= 2512 2514
+ 2484 8
+ 2484 1
+ 5 2517
= 2516 2518
all 2519
spec 34 2456 377
spec 2520 941 2521
spec 2515 2484 2522
refl 2507
law 2524
subst 2511 2506 2486 2523 2525
+ 2501 1
+ 2500 2513
= 2527 2528
* 17 108
+ 2530 5
+ 2531 1
+ 2530 8
= 2532 2533
all 2534
spec 23 61 377
spec 2535 2456 2536
spec 2529 2498 2537
subst 2505 2507 2487 2526 2538
* 5 1902
* 274 1902
+ 2540 2541
* 17 2408
* 414 2408
+ 2543 2544
= 2545 1
+ 2497 2541
+ 2501 2544
= 2548 2527
= 2544 1
+ 278 2444
+ 510 2450
= 2552 1
+ 941 2444
+ 947 2450
= 2555 952
spec 987 108 988
refl 2554
law 2558
subst 2556 2444 2484 2557 2559
+ 1 2450
= 2552 2561
refl 2551
law 2563
subst 2562 278 941 989 2564
subst 2553 2554 2498 2560 2565
* 414 8
+ 510 512
= 2567 2568
spec 1640 1 1641
spec 2569 108 2570
subst 2550 2551 2498 2566 2571
refl 2547
law 2573
subst 2549 2541 2498 2572 2574
+ 1 2544
= 2545 2576
= 2543 1
+ 56 2456
+ 66 2461
+ 1 2461
= 2580 2581
= 67 860
spec 63 5 377
spec 2583 1 2584
refl 2579
law 2586
subst 2582 56 61 2585 2587
* 108 8
+ 144 238
= 2589 2590
all 2591
spec 71 5 377
spec 2592 1 2593
spec 69 108 2594
subst 2578 2579 2497 2588 2595
refl 2542
law 2597
subst 2577 2540 2497 2596 2598
subst 2546 2547 2499 2575 2599
* 2494 1
+ 67 512
= 2601 2602
* 131 1
+ 238 56
= 2604 2605
all 2606
spec 77 5 377
spec 2607 274 2608
spec 2603 1902 2609
subst 2496 2542 2499 2600 2610
subst 2496 2499 2487 2539 2611
* 2492 109
* 2494 444
= 2614 2601
refl 2613
law 2616
subst 2615 109 1902 1915 2617
* 1 444
= 2489 2619
+ 1 414
= 465 2621
spec 15 274 377
spec 2622 5 2623
refl 2488
law 2625
subst 2620 457 2492 2624 2626
subst 2491 2613 2493 2618 2627
subst 2491 2493 2487 2612 2628
subst 2490 2488 2487 2629 2626
+ 941 2456
+ 61 2631
+ 2484 2632
+ 947 2461
+ 2500 2634
+ 2502 2635
= 2636 1
+ 2484 2631
+ 61 2638
+ 2502 2634
+ 2500 2640
= 2641 2510
= 2640 1
+ 2484 2456
+ 941 2644
+ 2502 2461
+ 947 2646
= 2647 952
+ 2502 1
+ 1 2502
= 2649 2650
spec 15 2484 377
spec 2651 2456 2652
refl 2645
law 2654
subst 2648 2644 2485 2653 2655
+ 2502 952
+ 947 2649
= 2657 2658
* 274 526
+ 2660 8
+ 2660 1
+ 5 2662
= 2661 2663
all 2664
spec 34 2484 377
spec 2665 941 2666
spec 2659 2456 2667
subst 2643 2645 2486 2656 2668
refl 2639
law 2670
subst 2642 2638 2486 2669 2671
+ 2502 2510
+ 2500 2649
= 2673 2674
spec 2665 61 2666
spec 2675 2631 2676
subst 2637 2639 2487 2672 2677
* 457 1
+ 2456 2679
+ 2484 2680
+ 2502 2474
= 2682 2649
= 2474 1
+ 61 941
+ 2456 2685
+ 2500 947
+ 2461 2687
= 2688 1
+ 2456 941
+ 61 2690
+ 2461 947
+ 2500 2692
= 2693 2510
= 2513 2581
spec 15 2456 377
spec 2695 941 2696
refl 2691
law 2698
subst 2694 2690 2631 2697 2699
+ 2461 2510
= 2701 2528
spec 2520 61 2521
spec 2702 941 2703
subst 2689 2691 2632 2700 2704
= 2474 2513
= 2473 1
* 2492 1
* 2494 5
= 2709 1
+ 56 278
+ 66 510
= 2712 1
+ 61 278
+ 2500 510
= 2715 2510
refl 2714
law 2717
subst 2716 278 941 989 2718
= 2712 1609
refl 2711
law 2721
subst 2720 56 61 2585 2722
subst 2713 2714 2685 2719 2723
spec 2603 1 2609
subst 2710 2711 2685 2724 2725
= 2473 61
refl 2679
law 2728
subst 2727 457 2492 2624 2729
subst 2707 2708 2685 2726 2730
refl 2680
law 2732
subst 2706 2679 2685 2731 2733
subst 2684 2686 2632 2705 2734
refl 2681
law 2736
subst 2683 2680 2632 2735 2737
+ 1 2474
= 2475 2739
+ 2444 2680
refl 2741
law 2742
subst 2740 2444 2484 2557 2743
subst 2483 2681 2633 2738 2744
subst 2483 2633 2487 2678 2745
subst 2483 2487 2488 2630 2746
subst 2477 109 17 2482 2747
subst 2464 457 123 2472 2748
mp 2459 2460 2749
intro 2750
mp 2455 377 2751
intro 2752
gen 2753
mp 112 377 2754
intro 2755
dne 2756
mp 2449 377 2757
intro 2758
gen 2759
mp 127 377 2760
intro 2761
dne 2762
intro 2763
intro 2764
gen 2765
gen 2766
gen 2767
gen 2768
mp 154 2443 2769
intro 2770
+ 274 108
+ 2772 1
= 2773 129
imp 2774 80
all 2775
imp 2776 80
+ 414 123
+ 2778 1
= 2779 2772
imp 2780 80
all 2781
imp 2782 80
+ 2772 8
= 2784 129
spec 2781 8 377
+ 2778 18
= 2787 1902
= 2787 471
= 2787 1
+ 5 905
+ 1 2791
+ 457 109
+ 470 444
= 1 2794
= 2794 1
+ 2492 1902
+ 2494 2408
= 2798 1
+ 1 905
+ 5 2800
spec 32 905 2383
+ 274 1902
+ 5 2803
+ 414 2408
+ 17 2805
= 2806 25
= 2805 1
+ 1 2772
+ 5 2778
= 2810 8
spec 2622 108 2623
refl 2809
law 2813
subst 2811 2772 905 2812 2814
+ 414 8
+ 5 465
= 2816 2817
+ 526 8
+ 5 1545
= 2819 2820
all 2821
spec 34 274 377
spec 2822 1 2823
spec 2818 108 2824
subst 2808 2809 2800 2815 2825
refl 2804
law 2827
subst 2807 2803 2800 2826 2828
+ 2494 1
+ 17 465
= 2830 2831
spec 2394 274 2395
spec 2832 1902 2833
subst 2799 2804 2801 2829 2834
subst 2799 2801 2792 2802 2835
+ 2492 109
+ 2494 444
= 2838 2830
refl 2837
law 2840
subst 2839 109 1902 1915 2841
+ 1 444
= 2794 2843
refl 2793
law 2845
subst 2844 457 2492 2624 2846
subst 2796 2837 2797 2842 2847
subst 2796 2797 2792 2836 2848
subst 2795 2793 2792 2849 2846
+ 905 13
+ 915 1291
= 2852 1
+ 1 2492
+ 108 2854
+ 5 2494
+ 123 2856
= 2857 1
+ 108 2492
+ 1 2859
+ 123 2494
+ 5 2861
= 2862 8
+ 123 25
= 2864 2391
spec 1925 5 1926
spec 2865 274 2866
refl 2860
law 2868
subst 2863 2859 2791 2867 2869
spec 1925 1 1926
spec 958 2492 2871
subst 2858 2860 2792 2870 2872
+ 274 13
+ 108 2874
+ 414 1291
+ 123 2876
= 2877 124
= 2876 1
+ 1 457
+ 5 470
= 2881 8
refl 2880
law 2883
subst 2882 457 2492 2624 2884
spec 2818 5 2824
subst 2879 2880 2854 2885 2886
refl 2875
law 2888
subst 2878 2874 2854 2887 2889
+ 915 1
+ 123 465
= 2891 2892
= 1373 1922
all 2894
spec 23 108 377
spec 2895 274 2896
spec 2893 13 2897
subst 2853 2875 2855 2890 2898
subst 2853 2855 2792 2873 2899
+ 905 8
+ 915 18
= 2902 2891
refl 2901
law 2904
subst 2903 8 13 1323 2905
+ 1 18
= 2787 2907
refl 2784
law 2909
subst 2908 2772 905 2812 2910
subst 2790 2901 2851 2906 2911
subst 2790 2851 2792 2900 2912
subst 2790 2792 2793 2850 2913
subst 2789 109 17 2482 2914
subst 2788 457 123 2472 2915
mp 2785 2786 2916
intro 2917
mp 2783 377 2918
intro 2919
gen 2920
mp 112 377 2921
intro 2922
dne 2923
mp 2777 377 2924
intro 2925
gen 2926
mp 127 377 2927
intro 2928
dne 2929
intro 2930
intro 2931
gen 2932
gen 2933
gen 2934
gen 2935
mp 141 2771 2936
intro 2937
= 956 17
spec 1824 8 377
+ 274 18
= 2941 1
= 2941 13
= 1 123
= 1 455
refl 444
law 2946
subst 2945 444 108 377 2947
refl 108
law 2949
subst 2944 108 444 2948 2950
+ 1 2408
+ 455 5
= 1 2953
= 2953 1
+ 17 274
+ 2956 5
= 2957 1
+ 5 968
spec 32 123 2383
+ 17 457
= 2961 25
spec 1027 1 1028
refl 957
law 2964
subst 2962 124 968 2963 2965
+ 2956 1
+ 17 439
= 2967 2968
spec 2394 123 2395
spec 2969 1 2970
subst 2958 957 2959 2966 2971
subst 2958 2959 2952 2960 2972
= 2953 13
spec 1027 5 1028
refl 977
law 2976
subst 2974 444 2408 2975 2977
subst 2955 2417 2952 2973 2978
subst 2954 977 2952 2979 2977
+ 123 13
+ 274 1291
= 2982 1
+ 5 455
= 2984 8
refl 2843
law 2986
subst 2985 444 2408 2975 2987
all 2818
spec 34 123 377
spec 2989 1 2990
spec 1924 5 2991
subst 2983 2843 2952 2988 2992
= 2941 439
refl 956
law 2995
subst 2994 8 13 1323 2996
subst 2942 2981 2952 2993 2997
subst 2942 2952 977 2980 2998
subst 2943 444 108 2951 2999
subst 2942 109 17 2482 3000
mp 2939 2940 3001
intro 3002
mp 1826 377 3003
intro 3004
gen 3005
mp 112 377 3006
intro 3007
dne 3008
mp 369 377 3009
intro 3010
gen 3011
mp 112 377 3012
intro 3013
dne 3014
intro 3015
intro 3016
gen 3017
gen 3018
gen 3019
mp 122 2938 3020
intro 3021
= 732 1
spec 102 0 377
= 598 1
subst 3025 5 1 377 735
mp 3023 3024 3026
intro 3027
intro 3028
gen 3029
gen 3030
mp 107 3022 3031
intro 3032
= 1932 189
spec 96 51 377
= 1 6
subst 3036 189 212 1953 2137
subst 1937 212 189 3037 1934
mp 3034 3035 3038
intro 3039
gen 3040
mp 99 3033 3041
intro 3042
spec 91 1 377
spec 3 1 377
mp 3 3044 3045
intro 3046
gen 3047
mp 94 3043 3048
intro 3049
= 1938 1
spec 86 0 377
mp 3051 3052 1943
intro 3053
gen 3054
mp 89 3050 3055
intro 3056
* 1 0
= 3058 0
spec 81 0 377
mul0 1
law 3061
mp 3059 3060 3062
intro 3063
gen 3064
mp 84 3057 3065
intro 3066
* 333 5
= 3068 1
* 1 18
* 5 333
= 3071 1
+ 860 61
+ 2456 2500
= 3074 1
+ 67 61
+ 144 2500
= 3077 1697
spec 63 1 377
spec 62 5 3079
refl 3076
law 3081
subst 3078 61 56 3080 3082
+ 1 2500
= 3074 3084
spec 62 17 3079
refl 3073
law 3087
subst 3085 860 67 3086 3088
subst 3075 3076 74 3083 3089
* 5 109
+ 2456 56
= 3091 3092
spec 71 1 377
spec 70 17 3094
spec 3093 5 3095
subst 3072 3073 74 3090 3096
* 333 1
* 1 333
= 3098 3099
spec 63 18 377
spec 3100 1 3101
subst 3069 3070 74 3097 3102
gen 3103
gen 3104
gen 3105
mp 78 3067 3106
intro 3107
* 17 2161
* 17 189
+ 66 3110
= 3109 3111
imp 69 3112
all 3113
* 5 1938
* 5 0
+ 56 3116
= 3115 3117
ind 69
* 17 732
= 3120 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 3124 3125
= 1 852
mul0 5
law 3128
refl 3116
law 3130
subst 3127 3116 0 3129 3131
refl 3123
law 3133
subst 3126 0 3116 3132 3134
= 1 3124
add0 56
law 3137
subst 3136 3123 56 3138 3134
subst 3122 3123 3117 3135 3139
= 3120 67
refl 3115
law 3142
subst 3141 1938 1 1943 3143
subst 3121 56 3117 3140 3144
mp 3118 3119 3145
* 108 2175
= 3147 1
* 17 9
s 18
* 108 3150
= 3151 1
+ 65 17
* 108 18
+ 3154 108
= 3155 1
+ 68 17
* 108 17
+ 3158 144
+ 3159 108
= 3160 1
+ 67 17
+ 66 3162
+ 144 108
+ 3158 3164
+ 3158 1
= 3165 3166
* 108 6
= 1 3168
mulS 17 1
law 3170
refl 3110
law 3172
subst 3169 3110 3162 3171 3173
refl 3163
law 3175
subst 3167 3162 3110 3174 3176
+ 3159 1
+ 3158 1697
= 3178 3179
* 123 108
+ 3181 5
+ 3182 1
+ 3181 8
= 3183 3184
all 3185
spec 23 66 377
spec 3186 67 3187
spec 3180 17 3188
subst 3161 3163 3111 3177 3189
= 3155 1902
refl 3153
law 3192
subst 3191 65 68 377 3193
subst 3156 3157 3111 3190 3194
mulS 17 8
law 3196
subst 3152 3153 3111 3195 3197
= 3147 238
addS 5 1
law 3200
refl 3109
law 3202
subst 3199 2161 9 3201 3203
subst 3148 3149 3111 3198 3204
intro 3205
gen 3206
mp 3114 3146 3207
gen 3208
gen 3209
mp 72 3108 3210
intro 3211
* 5 189
* 189 5
= 3213 3214
imp 62 3215
all 3216
= 3058 48
ind 62
= 3116 1
* 0 5
= 1 3221
spec 49 1 377
refl 48
law 3224
subst 3222 48 0 3223 3225
subst 3220 0 48 3226 3062
mp 3218 3219 3227
* 17 6
= 3229 1
+ 56 5
+ 66 17
= 3232 1
+ 61 5
* 6 17
= 1 3235
spec 59 1 377
spec 58 5 3237
refl 3214
law 3239
subst 3236 3214 3234 3238 3240
= 3232 42
refl 3231
law 3243
subst 3242 56 61 377 3244
subst 3233 3234 3214 3241 3245
mulS 5 1
law 3247
subst 3230 3231 3214 3246 3248
intro 3249
gen 3250
mp 3217 3228 3251
gen 3252
mp 64 3212 3253
intro 3254
* 6 189
+ 3213 189
= 3256 3257
imp 58 3258
all 3259
* 189 0
+ 3058 0
= 3261 3262
ind 58
* 6 0
= 3265 1
+ 3116 0
= 1 3267
add0 3058
law 3269
refl 3262
law 3271
subst 3268 3262 3058 3270 3272
= 1 3116
refl 3058
law 3275
subst 3274 3058 0 3062 3276
subst 1729 3058 3262 3273 3277
mul0 189
law 3279
subst 3266 0 3262 3278 3280
mp 3263 3264 3281
* 164 6
= 3283 1
+ 55 6
* 164 5
+ 3286 164
= 3287 1
+ 57 6
+ 66 5
+ 3290 164
= 3291 1
+ 57 5
s 3293
+ 3290 17
s 3295
= 3296 1
+ 3231 1
s 3298
+ 3232 5
s 3300
= 3301 1
+ 3231 189
+ 3232 6
= 3304 2163
= 1 3229
refl 3213
law 3307
subst 3306 3213 3231 3248 3308
refl 3303
law 3310
subst 3305 3231 3213 3309 3311
= 1 3304
addS 3231 1
law 3314
subst 3313 3303 3299 3315 3311
subst 3302 3303 3257 3312 3316
= 3296 189
+ 3290 1
+ 3125 5
= 3319 3320
+ 3158 5
+ 3322 1
+ 3166 5
= 3323 3324
all 3325
spec 29 56 377
spec 3326 1 3327
spec 3321 5 3328
refl 3294
law 3330
subst 3318 3293 3298 3329 3331
subst 3297 3299 3257 3317 3332
addS 57 5
law 3334
subst 3292 3294 3257 3333 3335
= 3287 2167
refl 3285
law 3338
subst 3337 55 57 377 3339
subst 3288 3289 3257 3336 3340
mulS 6 1
law 3342
subst 3284 3285 3257 3341 3343
intro 3344
gen 3345
mp 3260 3282 3346
gen 3347
mp 60 3255 3348
intro 3349
= 1792 1
+ 3058 1
+ 3116 5
= 3353 1
= 3353 13
refl 3352
law 3356
subst 3355 3058 0 3062 3357
subst 3354 2 1 3045 3358
mulS 1 0
law 3360
subst 3351 3352 1 3359 3361
gen 3362
mp 54 3350 3363
intro 3364
* 0 189
= 3366 0
imp 49 3367
all 3368
* 0 0
= 3370 0
ind 49
mul0 0
law 3373
mp 3371 3372 3374
* 0 6
= 3376 1
+ 48 0
+ 3221 0
= 3379 1
add0 48
law 3381
subst 3380 48 0 377 3382
mulS 0 1
law 3384
subst 3377 3378 0 3383 3385
intro 3386
gen 3387
mp 3369 3375 3388
mp 50 3365 3389
intro 3390
= 109 25
= 108 17
imp 3392 3393
= 124 8
= 123 5
imp 3395 3396
all 3397
spec 40 17 377
spec 3398 5 3399
spec 3394 1 3400
= 2266 1
spec 14 5 1933
subst 3402 13 8 3403 377
subst 575 42 8 3404 2309
mp 36 3401 3405
intro 3406
gen 3407
gen 3408
gen 3409
mp 47 3391 3410
intro 3411
+ 17 189
= 3413 2161
imp 3414 37
imp 38 3415
all 3416
= 732 1938
imp 3418 100
ind 38
subst 3025 1938 1 1943 377
subst 858 732 1 3421 738
intro 3422
mp 3419 3420 3423
= 2261 9
inj 25 8
law 3426
+ 108 6
= 3428 1
subst 3429 2161 9 3201 377
= 1 3428
addS 17 1
law 3432
refl 3413
law 3434
subst 3431 3413 2261 3433 3435
subst 2264 3413 9 3430 3436
mp 3425 3427 3437
mp 36 377 3438
intro 3439
intro 3440
gen 3441
mp 3417 3424 3442
gen 3443
gen 3444
mp 41 3412 3445
intro 3446
+ 108 18
= 3448 1
+ 333 5
= 3450 1
+ 1291 1
+ 277 1
+ 17 109
= 3453 3454
spec 2394 17 2395
spec 3455 1 3456
= 3450 13
spec 2277 5 2278
refl 19
law 3460
subst 3458 18 1291 3459 3461
subst 3451 3452 31 3457 3462
= 1 3450
+ 333 1
+ 108 25
= 3465 3466
spec 979 5 980
spec 3467 1 3468
subst 3464 19 20 3469 3461
subst 3449 19 31 3463 3470
gen 3471
gen 3472
gen 3473
mp 35 3447 3474
intro 3475
+ 17 13
+ 131 17
= 1 3478
spec 979 1 980
spec 2393 5 3480
refl 26
law 3482
subst 3479 26 3477 3481 3483
= 3448 109
refl 20
law 3486
subst 3485 8 13 1323 3487
subst 3449 3477 26 3484 3488
subst 3451 20 26 3489 3469
gen 3490
gen 3491
gen 3492
mp 30 3476 3493
intro 3494
+ 18 189
+ 17 2161
= 3496 3497
imp 21 3498
all 3499
+ 8 0
+ 5 1938
= 3501 3502
ind 21
+ 18 0
= 3505 1
= 18 25
= 1 732
refl 1938
law 3509
subst 3508 1938 1 1943 3510
subst 3507 1 1938 3511 748
add0 8
law 3513
subst 3506 8 3502 3512 3514
mp 3503 3504 3515
+ 333 6
= 3517 1
s 19
s 3450
= 3520 1
s 20
s 3448
= 3523 1
+ 17 9
+ 108 3150
= 3526 109
= 1 2175
subst 3528 2161 9 3201 2234
refl 3525
law 3530
subst 3527 9 2161 3529 3531
= 1 3526
addS 17 8
law 3534
subst 3533 3525 3522 3535 3531
subst 3524 3525 3497 3532 3536
= 3520 189
refl 3519
law 3539
subst 3538 19 20 377 3540
subst 3521 3522 3497 3537 3541
addS 18 1
law 3543
subst 3518 3519 3497 3542 3544
intro 3545
gen 3546
mp 3500 3516 3547
gen 3548
gen 3549
mp 24 3495 3550
intro 3551
+ 189 5
= 2161 3553
imp 14 3554
all 3555
= 1938 2
ind 14
= 1 1363
refl 2
law 3560
subst 3559 2 1 3045 3561
subst 3023 1 2 3562 1943
mp 3557 3558 3563
= 3150 1
s 13
+ 6 17
= 1 3567
spec 11 1 377
spec 10 5 3569
refl 3553
law 3571
subst 3568 3553 3566 3570 3572
= 3150 189
refl 9
law 3575
subst 3574 8 13 377 3576
subst 3565 3566 3553 3573 3577
subst 2176 9 3553 3578 3201
intro 3579
gen 3580
mp 3556 3564 3581
gen 3582
mp 16 3552 3583
intro 3584
+ 6 189
s 2161
= 3586 3587
imp 10 3588
all 3589
+ 189 0
= 3591 1939
ind 10
+ 6 0
= 3594 1
subst 2114 1 1938 3511 2137
add0 189
law 3597
subst 3595 189 1939 3596 3598
mp 3592 3593 3599
+ 164 6
= 3601 1
s 7
s 2177
= 3604 1
s 9
s 3150
= 3607 189
refl 3606
law 3609
subst 3608 9 2161 3529 3610
= 3604 189
refl 3603
law 3613
subst 3612 7 9 377 3614
subst 3605 3606 3587 3611 3615
addS 6 1
law 3617
subst 3602 3603 3587 3616 3618
intro 3619
gen 3620
mp 3590 3600 3621
gen 3622
mp 12 3585 3623
intro 3624
+ 0 189
= 3626 189
imp 3 3627
all 3628
+ 0 0
= 3630 0
ind 3
add0 0
law 3633
mp 3631 3632 3634
+ 0 6
= 3636 1
s 2
s 1363
= 3639 189
refl 3638
law 3641
subst 3640 2 1 377 3642
addS 0 1
law 3644
subst 3637 3638 189 3643 3645
intro 3646
gen 3647
mp 3629 3635 3648
mp 4 3625 3649"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 5 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((n1 + n0) + n3) = n2) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4))))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)) → (∃ n3 : Nat, (((n1 + n0) + n3) = n2))))))) :=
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
