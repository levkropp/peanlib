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
  peanis_table% "v n4
v n5
v n1
* 1 2
+ 0 3
v n3
v n2
* 1 6
+ 5 7
v n0
* 1 9
+ 8 10
= 4 11
bot
imp 12 13
all 14
imp 15 13
imp 16 13
all 17
imp 18 13
+ 5 10
= 4 20
imp 21 13
all 22
imp 23 13
imp 24 13
all 25
imp 26 13
imp 19 27
imp 27 19
imp 29 13
imp 28 30
imp 31 13
all 32
all 33
all 34
all 35"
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
* 57 5
+ 61 94
* 57 1
+ 17 96
= 95 97
imp 98 65
all 99
imp 100 65
imp 101 65
all 102
imp 103 65
+ 17 94
+ 61 96
= 105 106
imp 107 65
all 108
imp 109 65
imp 110 65
all 111
imp 112 65
imp 104 113
all 114
all 115
all 116
* 58 17
+ 61 118
+ 119 62
= 60 120
imp 121 65
all 122
imp 123 65
imp 124 65
all 125
imp 126 65
imp 71 127
imp 127 71
hyp
+ 119 59
= 131 63
imp 132 65
all 133
imp 134 65
imp 135 65
all 136
imp 137 65
v n6
* 139 5
+ 58 140
* 139 61
+ 57 142
* 139 1
+ 143 144
= 141 145
imp 146 65
all 147
imp 148 65
imp 149 65
all 150
imp 151 65
+ 143 140
+ 17 144
= 153 154
imp 155 65
all 156
imp 157 65
imp 158 65
all 159
imp 160 65
= 141 154
imp 162 65
all 163
imp 164 65
imp 165 65
all 166
imp 167 65
imp 161 168
imp 152 169
v n7
* 171 5
+ 139 172
* 171 1
+ 61 174
= 173 175
imp 176 65
all 177
imp 178 65
imp 179 65
all 180
imp 181 65
+ 61 172
+ 17 174
= 183 184
imp 185 65
all 186
imp 187 65
imp 188 65
all 189
imp 190 65
= 173 184
imp 192 65
all 193
imp 194 65
imp 195 65
all 196
imp 197 65
imp 191 198
imp 182 199
all 200
* 61 1
+ 5 202
v n8
* 204 5
+ 57 205
* 204 1
+ 61 207
= 206 208
imp 209 65
all 210
imp 211 65
imp 212 65
all 213
imp 214 65
+ 61 205
+ 17 207
= 216 217
imp 218 65
all 219
imp 220 65
imp 221 65
all 222
imp 223 65
= 206 217
imp 225 65
all 226
imp 227 65
imp 228 65
all 229
imp 230 65
imp 224 231
imp 215 232
all 233
all 234
spec 92 61 130
spec 235 17 236
spec 201 203 237
spec 170 5 238
mp 127 239 130
* 57 0
+ 105 241
= 242 97
imp 243 65
all 244
imp 245 65
spec 136 0 130
* 61 0
+ 203 248
= 249 203
spec 244 1 130
= 242 1
* 1 61
+ 253 5
= 1 105
= 105 1
+ 5 253
+ 1 17
= 25 258
spec 15 5 130
spec 259 253 260
= 105 25
* 1 57
= 96 263
spec 47 61 130
spec 264 1 265
refl 203
law 267
subst 262 202 253 266 268
subst 256 257 254 261 269
subst 255 203 254 270 268
+ 254 0
add0 254
law 273
+ 254 248
* 5 57
+ 276 17
+ 277 241
+ 277 1
= 278 279
mul0 61
law 281
refl 275
law 283
subst 280 248 0 282 284
+ 1 241
= 242 286
refl 249
law 288
subst 287 203 254 270 289
subst 252 275 272 285 290
subst 252 272 254 274 291
subst 252 254 203 271 292
mp 250 251 293
intro 294
mp 246 247 295
intro 296
mp 138 240 297
intro 298
mp 129 130 299
= 72 120
imp 301 65
all 302
imp 303 65
imp 304 65
all 305
imp 306 65
+ 57 144
= 141 308
imp 309 65
all 310
imp 311 65
imp 312 65
all 313
imp 314 65
+ 57 140
= 316 154
imp 317 65
all 318
imp 319 65
imp 320 65
all 321
imp 322 65
imp 323 168
imp 315 324
spec 201 5 237
spec 325 203 326
mp 71 327 130
+ 17 140
= 329 145
imp 330 65
all 331
imp 332 65
imp 333 65
all 334
imp 335 65
imp 161 336
+ 17 172
= 338 175
imp 339 65
all 340
imp 341 65
imp 342 65
all 343
imp 344 65
imp 191 345
all 346
spec 116 61 130
spec 347 203 348
spec 337 5 349
mp 138 350 297
mp 307 328 351
intro 352
mp 128 300 353
intro 354
gen 355
gen 356
gen 357
gen 358
intro 359
+ 57 62
= 72 361
imp 362 65
all 363
imp 364 65
imp 365 65
all 366
imp 367 65
+ 58 144
= 316 369
imp 370 65
all 371
imp 372 65
imp 373 65
all 374
imp 375 65
spec 374 1 130
= 97 95
spec 363 5 130
+ 57 118
= 1 380
refl 95
law 382
subst 381 95 97 130 383
mp 378 379 384
intro 385
mp 365 377 386
intro 387
mp 376 130 388
intro 389
gen 390
mp 100 130 391
intro 392
dne 393
mp 368 130 394
intro 395
gen 396
mp 103 130 397
intro 398
dne 399
intro 400
gen 401
gen 402
gen 403
mp 117 360 404
intro 405
+ 61 144
= 141 407
imp 408 65
all 409
imp 410 65
imp 411 65
all 412
imp 413 65
+ 57 174
= 173 415
imp 416 65
all 417
imp 418 65
imp 419 65
all 420
imp 421 65
+ 58 172
= 423 415
imp 424 65
all 425
imp 426 65
imp 427 65
all 428
+ 171 205
+ 58 207
= 430 431
imp 432 65
all 433
imp 434 65
imp 435 65
all 436
imp 437 65
v n9
* 439 5
+ 204 440
* 439 1
+ 139 442
= 441 443
imp 444 65
all 445
imp 446 65
imp 447 65
all 448
imp 449 65
+ 57 17
* 204 451
+ 171 452
= 453 431
imp 454 65
all 455
imp 456 65
+ 61 5
spec 448 458 130
* 171 458
+ 139 460
* 171 25
+ 57 462
= 461 463
spec 455 25 130
= 453 1
* 171 61
+ 139 467
+ 468 172
* 204 57
+ 171 470
* 204 17
+ 471 472
= 473 1
* 171 17
+ 58 475
+ 476 172
* 204 61
+ 139 478
+ 479 472
= 480 1
+ 423 475
+ 139 472
+ 483 478
= 484 1
+ 415 475
+ 58 205
+ 487 478
= 488 1
* 1 171
* 17 171
+ 491 57
+ 490 492
* 204 458
+ 58 494
= 1 495
= 495 1
+ 490 491
+ 57 498
* 5 204
* 61 204
+ 500 501
+ 58 502
= 503 1
+ 57 491
+ 490 505
+ 58 501
+ 500 507
+ 500 1
= 508 509
+ 58 1
+ 1 58
= 511 512
spec 15 57 130
spec 513 491 514
refl 506
law 516
subst 510 505 492 515 517
+ 58 509
+ 500 511
= 519 520
+ 139 8
+ 139 1
+ 5 523
= 522 524
all 525
spec 34 57 130
spec 526 490 527
spec 521 491 528
subst 504 506 493 518 529
= 495 511
= 494 1
* 171 258
+ 5 61
* 204 534
= 535 1
+ 174 475
+ 205 478
= 538 1
+ 490 475
+ 500 478
= 541 509
* 1 204
= 207 543
spec 47 171 130
spec 544 17 545
refl 540
law 547
subst 542 475 491 546 548
+ 1 478
= 538 550
spec 544 1 545
refl 537
law 553
subst 551 174 490 552 554
subst 539 540 498 549 555
* 204 8
+ 205 207
= 557 558
* 439 8
+ 440 442
= 560 561
all 562
spec 55 171 130
spec 563 1 564
spec 559 17 565
subst 536 537 498 556 566
= 494 207
+ 61 1
+ 1 61
= 569 570
spec 15 17 130
spec 571 1 572
refl 462
law 574
subst 568 25 258 573 575
subst 532 533 498 567 576
refl 463
law 578
subst 531 462 498 577 579
subst 497 499 493 530 580
subst 496 463 493 581 579
+ 490 57
+ 583 491
+ 500 58
+ 585 501
= 586 1
+ 585 1
= 588 520
* 17 439
+ 590 5
+ 591 1
+ 590 8
= 592 593
all 594
spec 23 490 130
spec 595 57 596
spec 589 491 597
subst 587 506 493 518 598
+ 583 475
+ 585 478
= 601 588
refl 600
law 603
subst 602 475 491 546 604
= 488 550
= 487 1
+ 57 490
spec 513 490 514
= 487 511
refl 415
law 611
subst 610 174 490 552 612
subst 607 608 583 609 613
refl 486
law 615
subst 606 415 583 614 616
subst 489 600 584 605 617
subst 489 584 493 599 618
subst 489 493 463 582 619
= 484 550
refl 482
law 622
subst 621 423 415 130 623
subst 485 486 463 620 624
* 5 171
+ 491 58
+ 626 627
= 1 484
+ 626 58
+ 630 491
* 17 204
+ 632 139
+ 633 501
= 634 1
+ 58 491
+ 626 636
+ 139 501
+ 632 638
+ 632 1
= 639 640
+ 1 139
= 523 642
spec 15 58 130
spec 643 491 644
refl 637
law 646
subst 641 636 627 645 647
+ 633 1
+ 632 523
= 649 650
* 61 439
+ 652 5
+ 653 1
+ 652 8
= 654 655
all 656
spec 23 626 130
spec 657 58 658
spec 651 491 659
subst 635 637 628 648 660
+ 630 475
+ 633 478
= 663 649
refl 662
law 665
subst 664 475 491 546 666
= 483 1
+ 58 626
spec 643 626 644
= 483 523
spec 544 5 545
refl 423
law 673
subst 671 172 626 672 674
subst 668 669 630 670 675
subst 621 423 630 676 623
subst 485 662 631 667 677
subst 485 631 628 661 678
subst 629 482 628 679 623
+ 627 626
+ 501 139
+ 682 632
= 683 1
+ 491 630
+ 501 640
+ 501 1
+ 632 687
= 686 688
* 57 439
+ 690 8
+ 690 1
+ 5 692
= 691 693
all 694
spec 34 491 130
spec 695 626 696
spec 689 58 697
+ 491 669
+ 139 632
+ 501 700
= 701 687
refl 699
law 703
subst 702 669 630 670 704
+ 682 1
+ 501 523
= 706 707
+ 690 5
+ 709 1
= 710 691
all 711
spec 23 491 130
spec 712 58 713
spec 708 626 714
subst 684 699 685 705 715
subst 684 685 628 698 716
+ 627 172
+ 682 472
= 719 706
refl 718
law 721
subst 720 172 626 672 722
+ 1 472
= 480 724
= 479 1
= 479 523
refl 476
law 728
subst 727 475 491 546 729
subst 726 636 627 645 730
refl 477
law 732
subst 725 476 627 731 733
subst 481 718 681 723 734
subst 481 681 628 717 735
subst 481 628 482 680 736
subst 481 482 463 625 737
= 473 724
refl 469
law 740
subst 739 468 476 130 741
subst 474 477 463 738 742
* 61 171
+ 744 139
+ 626 745
= 1 473
+ 745 626
* 57 204
+ 749 171
+ 750 632
= 751 1
+ 626 139
+ 744 753
+ 749 640
+ 749 1
+ 632 756
= 755 757
* 58 439
+ 759 8
+ 759 1
+ 5 761
= 760 762
all 763
spec 34 744 130
spec 764 626 765
spec 758 139 766
+ 139 626
+ 744 768
+ 171 632
+ 749 770
= 771 756
+ 171 1
+ 1 171
= 773 774
spec 15 139 130
spec 775 626 776
refl 769
law 778
subst 772 768 753 777 779
+ 750 1
+ 749 773
= 781 782
+ 759 5
+ 784 1
= 785 760
all 786
spec 23 744 130
spec 787 139 788
spec 783 626 789
subst 752 769 754 780 790
subst 752 754 746 767 791
+ 745 172
+ 750 472
= 794 781
refl 793
law 796
subst 795 172 626 672 797
= 471 1
+ 139 744
spec 775 744 776
= 471 773
spec 544 61 545
refl 468
law 804
subst 802 467 744 803 805
subst 799 800 745 801 806
subst 739 468 745 807 741
subst 474 793 748 798 808
subst 474 748 746 792 809
subst 747 469 746 810 741
+ 626 744
+ 139 812
+ 632 749
+ 171 814
= 815 1
+ 626 800
+ 171 749
+ 632 818
= 819 640
refl 817
law 821
subst 820 800 745 801 822
+ 171 640
+ 632 773
= 824 825
+ 204 8
+ 204 1
+ 5 828
= 827 829
all 830
spec 34 139 130
spec 831 626 832
spec 826 744 833
subst 816 817 746 823 834
= 453 773
= 452 1
* 171 534
+ 17 57
* 204 839
= 840 1
+ 172 467
+ 472 470
= 843 1
+ 626 467
+ 632 470
= 846 640
refl 845
law 848
subst 847 467 744 803 849
+ 1 470
= 843 851
refl 842
law 853
subst 852 172 626 672 854
subst 844 845 812 850 855
* 204 25
+ 472 207
= 857 858
spec 563 5 564
spec 859 61 860
subst 841 842 812 856 861
= 452 207
+ 57 1
+ 1 57
= 864 865
spec 15 61 130
spec 866 5 867
refl 460
law 869
subst 863 458 534 868 870
subst 837 838 812 862 871
refl 461
law 873
subst 836 460 812 872 874
subst 466 813 746 835 875
subst 466 746 469 811 876
subst 466 469 463 743 877
mp 464 465 878
intro 879
mp 457 459 880
intro 881
mp 450 130 882
intro 883
gen 884
mp 426 130 885
intro 886
dne 887
mp 438 130 888
intro 889
gen 890
mp 429 130 891
intro 892
dne 893
mp 422 130 894
intro 895
gen 896
mp 67 130 897
intro 898
dne 899
mp 414 130 900
intro 901
gen 902
mp 70 130 903
intro 904
dne 905
intro 906
intro 907
gen 908
gen 909
gen 910
gen 911
mp 93 406 912
intro 913
s 1
+ 5 915
* 17 916
* 17 915
+ 50 918
= 917 919
imp 53 920
all 921
+ 1 0
* 5 923
* 5 0
+ 40 925
= 924 926
ind 53
+ 5 0
* 17 929
= 930 1
= 50 1
+ 40 0
+ 50 0
+ 50 1
= 934 935
* 17 0
= 1 937
mul0 5
law 939
refl 925
law 941
subst 938 925 0 940 942
refl 933
law 944
subst 936 0 925 943 945
= 1 934
add0 40
law 948
subst 947 933 40 949 945
subst 932 933 926 946 950
= 930 51
add0 1
law 953
refl 924
law 955
subst 952 923 1 954 956
subst 931 40 926 951 957
mp 927 928 958
+ 17 6
* 61 960
= 961 1
* 17 9
s 18
* 61 964
= 965 1
+ 49 17
* 61 18
+ 968 61
= 969 1
+ 52 17
* 61 17
* 61 5
+ 972 973
+ 974 61
= 975 1
+ 51 17
+ 50 977
+ 973 61
+ 972 979
+ 972 1
= 980 981
* 61 6
= 1 983
mulS 17 1
law 985
refl 918
law 987
subst 984 918 977 986 988
refl 978
law 990
subst 982 977 918 989 991
+ 974 1
+ 973 1
+ 972 994
= 993 995
* 57 61
+ 997 5
+ 998 1
+ 997 8
= 999 1000
all 1001
spec 23 50 130
spec 1002 51 1003
spec 996 17 1004
subst 976 978 919 992 1005
= 969 570
refl 967
law 1008
subst 1007 49 52 130 1009
subst 970 971 919 1006 1010
mulS 17 8
law 1012
subst 966 967 919 1011 1013
= 961 202
addS 5 1
law 1016
refl 917
law 1018
subst 1015 916 9 1017 1019
subst 962 963 919 1014 1020
intro 1021
gen 1022
mp 922 959 1023
gen 1024
gen 1025
mp 56 914 1026
intro 1027
* 5 915
* 915 5
= 1029 1030
imp 46 1031
all 1032
* 1 0
= 1034 36
ind 46
= 925 1
* 0 5
= 1 1038
spec 37 1 130
refl 36
law 1041
subst 1039 36 0 1040 1042
mul0 1
law 1044
subst 1037 0 36 1043 1045
mp 1035 1036 1046
* 17 6
= 1048 1
+ 40 5
+ 50 17
= 1051 1
+ 45 5
* 6 17
= 1 1054
spec 43 1 130
spec 42 5 1056
refl 1030
law 1058
subst 1055 1030 1053 1057 1059
= 1051 258
refl 1050
law 1062
subst 1061 40 45 130 1063
subst 1052 1053 1030 1060 1064
mulS 5 1
law 1066
subst 1049 1050 1030 1065 1067
intro 1068
gen 1069
mp 1033 1047 1070
gen 1071
mp 48 1028 1072
intro 1073
* 6 915
+ 1029 915
= 1075 1076
imp 42 1077
all 1078
* 915 0
+ 1034 0
= 1080 1081
ind 42
* 6 0
= 1084 1
= 0 1
+ 925 0
= 1 1087
add0 1034
law 1089
refl 1081
law 1091
subst 1088 1081 1034 1090 1092
= 1 925
refl 1034
law 1095
subst 1094 1034 0 1045 1096
subst 1086 1034 1081 1093 1097
mul0 915
law 1099
subst 1085 0 1081 1098 1100
mp 1082 1083 1101
s 17
* 1103 6
= 1104 1
+ 39 6
* 1103 5
+ 1107 1103
= 1108 1
+ 41 6
+ 50 5
+ 1111 1103
= 1112 1
+ 41 5
s 1114
+ 1111 17
s 1116
= 1117 1
+ 1050 1
s 1119
+ 1051 5
s 1121
= 1122 1
+ 1050 915
+ 1051 6
+ 1 6
= 1125 1126
= 1 1048
refl 1029
law 1129
subst 1128 1029 1050 1067 1130
refl 1124
law 1132
subst 1127 1050 1029 1131 1133
= 1 1125
addS 1050 1
law 1136
subst 1135 1124 1120 1137 1133
subst 1123 1124 1076 1134 1138
= 1117 915
+ 1111 1
+ 935 5
= 1141 1142
+ 972 5
+ 1144 1
+ 981 5
= 1145 1146
all 1147
spec 29 40 130
spec 1148 1 1149
spec 1143 5 1150
refl 1115
law 1152
subst 1140 1114 1119 1151 1153
subst 1118 1120 1076 1139 1154
addS 41 5
law 1156
subst 1113 1115 1076 1155 1157
+ 1 1103
= 1108 1159
refl 1106
law 1161
subst 1160 39 41 130 1162
subst 1109 1110 1076 1158 1163
mulS 6 1
law 1165
subst 1105 1106 1076 1164 1166
intro 1167
gen 1168
mp 1079 1102 1169
gen 1170
mp 44 1074 1171
intro 1172
* 0 915
= 1174 0
imp 37 1175
all 1176
* 0 0
= 1178 0
ind 37
mul0 0
law 1181
mp 1179 1180 1182
* 0 6
= 1184 1
+ 36 0
+ 1038 0
= 1187 1
add0 36
law 1189
subst 1188 36 0 130 1190
mulS 0 1
law 1192
subst 1185 1186 0 1191 1193
intro 1194
gen 1195
mp 1177 1183 1196
mp 38 1173 1197
intro 1198
+ 61 18
= 1200 1
+ 61 17
+ 1202 5
= 1203 1
+ 5 17
+ 1205 1
+ 17 61
+ 1207 1
+ 17 569
= 1208 1209
+ 458 1
+ 61 8
= 1211 1212
all 1213
spec 23 5 130
spec 1214 17 1215
spec 1210 1 1216
= 1203 13
spec 571 5 572
refl 19
law 1220
subst 1218 18 1205 1219 1221
subst 1204 1206 31 1217 1222
= 1 1203
+ 1202 1
+ 61 25
= 1225 1226
+ 57 5
+ 1228 1
+ 57 8
= 1229 1230
all 1231
spec 23 17 130
spec 1232 5 1233
spec 1227 1 1234
subst 1224 19 20 1235 1221
subst 1201 19 31 1223 1236
gen 1237
gen 1238
gen 1239
mp 35 1199 1240
intro 1241
+ 17 13
+ 458 17
= 1 1244
spec 1232 1 1233
spec 1213 5 1246
refl 26
law 1248
subst 1245 26 1243 1247 1249
= 1200 569
spec 259 1 260
refl 20
law 1253
subst 1251 8 13 1252 1254
subst 1201 1243 26 1250 1255
subst 1204 20 26 1256 1235
gen 1257
gen 1258
gen 1259
mp 30 1242 1260
intro 1261
+ 18 915
+ 17 916
= 1263 1264
imp 21 1265
all 1266
+ 8 0
+ 5 923
= 1268 1269
ind 21
+ 18 0
= 1272 1
= 18 25
= 1 929
refl 923
law 1276
subst 1275 923 1 954 1277
refl 8
law 1279
subst 1274 1 923 1278 1280
add0 8
law 1282
subst 1273 8 1269 1281 1283
mp 1270 1271 1284
+ 1202 6
= 1286 1
s 19
s 1203
= 1289 1
s 20
s 1200
= 1292 1
+ 17 9
+ 61 964
= 1295 569
= 1 960
refl 916
law 1298
subst 1297 916 9 1017 1299
refl 1294
law 1301
subst 1296 9 916 1300 1302
= 1 1295
addS 17 8
law 1305
subst 1304 1294 1291 1306 1302
subst 1293 1294 1264 1303 1307
= 1289 915
refl 1288
law 1310
subst 1309 19 20 130 1311
subst 1290 1291 1264 1308 1312
addS 18 1
law 1314
subst 1287 1288 1264 1313 1315
intro 1316
gen 1317
mp 1267 1285 1318
gen 1319
gen 1320
mp 24 1262 1321
intro 1322
+ 915 5
= 916 1324
imp 14 1325
all 1326
= 923 2
ind 14
= 929 1
+ 0 5
= 1 1331
spec 3 1 130
refl 2
law 1334
subst 1332 2 1 1333 1335
subst 1330 1 2 1336 954
mp 1328 1329 1337
= 960 1
= 964 1
s 13
+ 6 17
= 1 1342
spec 11 1 130
spec 10 5 1344
refl 1324
law 1346
subst 1343 1324 1341 1345 1347
= 964 915
refl 9
law 1350
subst 1349 8 13 130 1351
subst 1340 1341 1324 1348 1352
subst 1339 9 1324 1353 1017
intro 1354
gen 1355
mp 1327 1338 1356
gen 1357
mp 16 1323 1358
intro 1359
+ 6 915
s 916
= 1361 1362
imp 10 1363
all 1364
+ 915 0
s 923
= 1366 1367
ind 10
+ 6 0
= 1370 1
= 6 915
refl 915
law 1373
subst 1372 1 923 1278 1374
add0 915
law 1376
subst 1371 915 1367 1375 1377
mp 1368 1369 1378
+ 1103 6
= 1380 1
s 7
+ 1103 5
s 1383
= 1384 1
s 9
s 964
= 1387 915
refl 1386
law 1389
subst 1388 9 916 1300 1390
= 1384 915
refl 1382
law 1393
subst 1392 7 9 130 1394
subst 1385 1386 1362 1391 1395
addS 6 1
law 1397
subst 1381 1382 1362 1396 1398
intro 1399
gen 1400
mp 1365 1379 1401
gen 1402
mp 12 1360 1403
intro 1404
+ 0 915
= 1406 915
imp 3 1407
all 1408
+ 0 0
= 1410 0
ind 3
add0 0
law 1413
mp 1411 1412 1414
+ 0 6
= 1416 1
s 2
s 1331
= 1419 915
refl 1418
law 1421
subst 1420 2 1 130 1422
addS 0 1
law 1424
subst 1417 1418 915 1423 1425
intro 1426
gen 1427
mp 1409 1415 1428
mp 4 1405 1429"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = ((n2 + (n0 * n3)) + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = ((n2 + (n0 * n3)) + (n0 * n5))) → False)) → False) → False)) → False)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = ((n2 + (n0 * n3)) + (n0 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n2 + (n0 * n5)))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n2 + (n0 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = ((n2 + (n0 * n3)) + (n0 * n5))))))))))) :=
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
