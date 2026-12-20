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
v n0
* 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
v n5
* 3 0
+ 20 21
v n4
* 3 1
+ 23 24
= 22 25
imp 26 5
all 27
imp 28 5
imp 29 5
all 30
imp 31 5
* 9 0
+ 20 33
* 9 1
+ 23 35
= 34 36
imp 37 5
all 38
imp 39 5
imp 40 5
all 41
imp 42 5
imp 43 5
imp 32 44
imp 45 5
* 3 9
* 47 0
+ 20 48
* 47 1
+ 23 50
= 49 51
imp 52 5
all 53
imp 54 5
imp 55 5
all 56
imp 57 5
imp 46 58
imp 58 46
imp 60 5
imp 59 61
imp 62 5
imp 19 63
all 64
all 65
all 66
all 67"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
* 137 5
+ 122 241
* 137 1
+ 17 243
= 242 244
imp 245 89
all 246
imp 247 89
imp 248 89
all 249
imp 250 89
+ 17 241
+ 122 243
= 252 253
imp 254 89
all 255
imp 256 89
imp 257 89
all 258
imp 259 89
imp 251 260
all 261
all 262
all 263
imp 226 89
all 265
imp 266 89
imp 267 201
all 268
* 122 1
= 270 17
imp 271 89
all 272
imp 273 89
= 270 18
imp 275 89
all 276
imp 277 89
= 270 5
imp 279 89
all 280
imp 281 89
imp 278 282
imp 274 283
all 284
all 285
all 286
imp 278 274
imp 282 288
all 289
all 290
all 291
+ 17 158
+ 0 270
= 293 294
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
= 70 5
imp 302 89
all 303
imp 304 89
imp 301 305
all 306
all 307
+ 17 137
v n5
* 310 5
+ 309 311
+ 17 122
* 310 1
+ 313 314
= 312 315
imp 316 89
all 317
imp 318 89
imp 319 89
all 320
imp 321 89
+ 137 311
+ 122 314
= 323 324
imp 325 89
all 326
imp 327 89
imp 328 89
all 329
imp 330 89
imp 322 331
all 332
all 333
all 334
all 335
imp 331 322
all 337
all 338
all 339
all 340
imp 305 301
all 342
all 343
+ 122 17
+ 345 243
= 242 346
imp 347 89
all 348
imp 349 89
imp 350 89
all 351
imp 352 89
imp 353 282
imp 282 353
imp 355 89
imp 354 356
imp 357 89
all 358
all 359
all 360
= 243 5
imp 362 89
all 363
imp 364 89
imp 331 365
imp 365 331
imp 367 89
imp 366 368
imp 369 89
imp 115 370
all 371
all 372
all 373
all 374
v n6
* 376 5
+ 137 377
* 376 1
+ 122 379
= 378 380
imp 381 89
all 382
imp 383 89
imp 384 89
all 385
imp 386 89
= 314 5
imp 388 89
all 389
imp 390 89
= 379 5
imp 392 89
all 393
imp 394 89
imp 391 305
imp 395 396
all 397
imp 398 89
imp 365 399
imp 400 89
imp 401 89
imp 391 402
imp 403 89
+ 137 69
+ 122 70
= 405 406
imp 407 89
all 408
imp 409 89
imp 410 89
all 411
imp 412 89
imp 404 413
imp 331 414
imp 387 415
all 416
all 417
all 418
all 419
all 420
+ 51 1
= 422 5
imp 423 89
all 424
imp 425 89
imp 426 207
all 427
= 7 17
imp 429 89
all 430
imp 431 89
imp 210 432
all 433
all 434
s 137
+ 436 1
s 310
= 437 438
imp 439 89
all 440
imp 441 89
* 436 5
+ 443 122
= 444 310
* 436 1
+ 446 17
= 447 310
imp 448 214
imp 445 449
imp 442 450
all 451
all 452
all 453
all 454
all 455
all 456
s 122
+ 458 1
= 459 310
imp 460 89
all 461
imp 462 89
* 137 122
+ 464 17
= 465 310
imp 466 89
imp 463 467
imp 468 89
= 7 310
imp 470 89
all 471
imp 472 89
+ 241 1
= 474 310
imp 475 89
imp 473 476
imp 477 89
= 122 5
= 17 1
imp 480 89
imp 479 481
imp 482 89
imp 478 483
imp 469 484
all 485
all 486
all 487
all 488
all 489
all 490
= 17 0
= 5 0
imp 492 493
= 422 122
imp 495 89
all 496
imp 497 89
= 7 137
imp 499 89
all 500
imp 501 89
* 122 17
+ 503 1
= 504 137
imp 505 89
imp 502 506
imp 507 89
imp 508 89
all 509
imp 510 89
imp 498 511
imp 512 89
imp 494 513
imp 514 89
imp 492 201
+ 158 1
= 517 137
imp 518 89
imp 502 519
imp 520 89
imp 521 89
all 522
imp 523 89
imp 498 524
imp 525 89
imp 516 526
imp 527 89
imp 528 114
imp 515 529
all 530
all 531
all 532
all 533
= 7 122
imp 535 89
all 536
imp 537 89
+ 69 1
= 539 122
imp 540 89
imp 538 541
imp 542 89
imp 543 515
all 544
all 545
all 546
all 547
= 517 17
imp 549 89
imp 502 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 498 555
imp 556 89
imp 516 557
imp 558 89
imp 559 302
imp 274 560
all 561
all 562
all 563
= 270 69
imp 565 89
all 566
imp 567 89
imp 274 568
all 569
all 570
all 571
= 59 17
imp 573 89
all 574
imp 575 89
imp 576 576
imp 102 577
all 578
imp 579 89
imp 92 580
imp 581 89
imp 582 89
imp 102 583
imp 584 89
all 585
= 422 6
imp 587 89
all 588
imp 589 89
all 590
= 7 458
imp 592 89
all 593
imp 594 89
* 458 1
+ 596 5
= 597 17
imp 598 89
all 599
imp 600 89
imp 601 89
imp 595 602
imp 603 89
imp 604 89
all 605
imp 606 89
all 607
all 608
imp 543 89
all 610
imp 611 89
imp 612 89
all 613
imp 614 89
imp 426 615
all 616
all 617
= 1 122
imp 492 619
+ 270 5
= 621 137
imp 622 89
all 623
imp 624 89
imp 625 89
imp 538 626
imp 627 89
imp 498 628
imp 629 89
imp 620 630
imp 631 89
imp 543 632
all 633
all 634
all 635
all 636
= 1 17
imp 493 638
= 422 17
imp 640 89
all 641
imp 642 89
+ 70 5
= 644 122
imp 645 89
all 646
imp 647 89
imp 648 89
imp 432 649
imp 650 89
imp 643 651
imp 652 89
imp 639 653
imp 654 89
imp 655 89
all 656
imp 657 89
all 658
all 659
imp 183 118
all 661
all 662
= 59 122
imp 664 89
all 665
imp 666 89
= 59 137
imp 668 89
all 669
imp 670 89
imp 667 576
imp 671 672
all 673
imp 674 89
imp 576 675
imp 676 89
imp 677 89
imp 667 678
imp 679 89
imp 671 576
imp 667 681
all 682
imp 683 89
imp 667 684
imp 685 89
imp 686 89
imp 576 687
imp 688 89
imp 680 689
all 690
all 691
all 692
+ 122 311
+ 17 314
= 694 695
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
= 323 695
imp 703 89
all 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 702 709
imp 331 710
all 711
all 712
all 713
all 714
= 243 122
imp 716 89
all 717
imp 718 89
imp 251 702
imp 719 720
all 721
all 722
all 723
all 724
= 59 310
imp 726 89
all 727
imp 728 89
imp 729 576
imp 671 730
all 731
imp 732 89
imp 671 733
imp 734 89
imp 735 89
imp 667 736
imp 737 89
imp 667 730
all 739
imp 740 89
imp 671 741
imp 742 89
imp 743 89
imp 576 744
imp 745 89
imp 738 746
imp 331 747
all 748
all 749
all 750
all 751
imp 493 201
imp 643 612
imp 754 89
imp 753 755
imp 756 89
imp 757 89
all 758
imp 759 89
all 760
all 761
imp 632 543
imp 515 763
imp 498 764
all 765
all 766
all 767
all 768
imp 632 540
imp 515 770
all 771
all 772
all 773
all 774
+ 137 270
= 293 776
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 655 783
all 784
all 785
all 786
= 122 0
= 5 17
imp 788 789
= 422 137
imp 791 89
all 792
imp 793 89
= 179 137
imp 795 89
all 796
imp 797 89
+ 243 17
= 799 122
imp 800 89
all 801
imp 802 89
imp 803 89
imp 798 804
imp 805 89
imp 794 806
imp 807 89
imp 790 808
imp 809 89
imp 729 681
all 811
imp 812 89
imp 667 813
imp 814 89
imp 815 89
imp 671 816
imp 817 89
imp 746 818
imp 810 819
all 820
all 821
all 822
all 823
= 25 122
imp 825 89
all 826
imp 827 89
imp 680 89
all 829
imp 830 89
imp 828 831
all 832
all 833
all 834
all 831
all 836
imp 305 282
imp 274 838
all 839
all 840
all 841
* 503 1
= 843 158
imp 844 89
all 845
imp 846 89
imp 305 847
all 848
all 849
all 850
imp 492 89
imp 847 305
imp 852 853
all 854
all 855
all 856
= 270 310
imp 858 89
all 859
imp 860 89
= 270 137
imp 862 89
all 863
imp 864 89
= 59 376
imp 866 89
all 867
imp 868 89
imp 729 671
imp 869 870
all 871
imp 872 89
imp 865 873
imp 874 89
imp 875 89
imp 861 876
imp 877 89
* 17 310
= 59 879
imp 880 89
all 881
imp 882 89
* 17 137
= 59 884
imp 885 89
all 886
imp 887 89
* 17 122
= 59 889
imp 890 89
all 891
imp 892 89
imp 888 893
imp 883 894
imp 878 895
all 896
all 897
all 898
all 899
all 900
= 0 0
imp 902 201
= 422 0
imp 904 89
all 905
imp 906 89
= 7 0
imp 908 89
all 909
imp 910 89
* 0 5
+ 912 1
= 913 17
imp 914 89
imp 911 915
imp 916 89
imp 917 89
all 918
imp 919 89
imp 907 920
imp 921 89
imp 903 922
imp 923 89
imp 924 201
all 925
all 926
= 70 137
imp 928 89
all 929
imp 930 89
= 70 122
imp 932 89
all 933
imp 934 89
imp 671 667
imp 729 936
all 937
imp 938 89
imp 935 939
imp 940 89
imp 941 89
imp 931 942
imp 943 89
= 539 464
imp 945 89
imp 538 946
imp 947 89
imp 948 89
all 949
imp 950 89
imp 643 951
imp 952 89
imp 753 953
imp 954 89
imp 365 305
imp 391 956
all 957
imp 958 89
imp 282 959
imp 960 89
imp 961 89
imp 365 962
imp 963 89
imp 955 964
imp 944 965
all 966
all 967
all 968
all 969
imp 114 305
all 971
all 972
= 1 51
imp 576 974
imp 667 975
all 976
= 55 17
imp 978 89
all 979
imp 980 89
= 59 51
imp 982 89
all 983
imp 984 89
imp 576 985
imp 667 986
all 987
imp 988 89
imp 97 989
imp 990 89
imp 991 89
imp 981 992
imp 993 89
imp 977 994
all 995
all 996
= 70 69
imp 998 89
all 999
imp 1000 89
= 59 69
imp 1002 89
all 1003
imp 1004 89
= 843 5
imp 1006 89
all 1007
imp 1008 89
imp 305 1009
imp 282 1010
all 1011
imp 1012 89
imp 1005 1013
imp 1014 89
imp 1015 89
imp 1001 1016
imp 1017 89
imp 977 1018
all 1019
all 1020
* 503 5
+ 310 1022
+ 137 843
= 1023 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
+ 310 158
= 1032 776
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
+ 310 69
+ 137 70
= 1040 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
imp 1039 1049
imp 1050 89
imp 1031 1051
imp 1051 1031
hyp
+ 376 241
+ 310 243
= 1055 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
+ 376 158
+ 310 270
= 1064 1065
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 282 305
imp 365 1073
all 1074
imp 1075 89
imp 305 1076
imp 1077 89
imp 1078 89
imp 282 1079
imp 1080 89
+ 376 69
+ 310 70
= 1082 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1081 1090
imp 1072 1091
imp 1063 1092
v n7
+ 1094 311
= 1095 324
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
all 1100
imp 1101 89
+ 1094 241
= 1103 253
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
+ 1094 69
= 1111 406
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 964 1118
imp 1110 1119
imp 1102 1120
all 1121
* 1094 5
+ 137 1123
* 1094 1
+ 122 1125
= 1124 1126
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
= 1125 5
imp 1134 89
all 1135
imp 1136 89
imp 1137 396
all 1138
imp 1139 89
imp 365 1140
imp 1141 89
imp 1142 89
imp 395 1143
imp 1144 89
imp 1145 413
imp 331 1146
imp 1133 1147
all 1148
all 1149
all 1150
spec 420 5 1054
spec 1151 1 1152
spec 418 122 1153
spec 1122 17 1154
spec 1093 59 1155
mp 1039 1054 1054
intro 1157
intro 1158
mp 1050 1054 1159
intro 1160
dne 1161
mp 1039 1156 1162
mp 1048 1054 1054
intro 1164
intro 1165
mp 1050 1054 1166
intro 1167
dne 1168
mp 1048 1163 1169
imp 671 975
all 1171
= 270 158
imp 1173 89
all 1174
imp 1175 89
= 59 158
imp 1177 89
all 1178
imp 1179 89
* 156 1
= 1181 5
imp 1182 89
all 1183
imp 1184 89
imp 305 1185
imp 365 1186
all 1187
imp 1188 89
imp 1180 1189
imp 1190 89
imp 1191 89
imp 1176 1192
imp 1193 89
imp 1172 1194
spec 1020 5 1054
spec 1195 1 1196
mp 977 1197 1054
mp 1018 1170 1198
intro 1199
mp 1053 1054 1200
= 270 503
imp 1202 89
all 1203
imp 1204 89
* 464 5
+ 376 1206
* 464 1
+ 17 1208
= 1207 1209
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
= 1055 244
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1216 1223
imp 1205 1224
= 243 464
imp 1226 89
all 1227
imp 1228 89
* 310 137
* 1230 5
+ 122 1231
* 1230 1
+ 17 1233
= 1232 1234
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
imp 1241 702
imp 1229 1242
all 1243
= 314 122
imp 1245 89
all 1246
imp 1247 89
+ 122 377
+ 17 379
= 1249 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
imp 251 1257
imp 1248 1258
all 1259
all 1260
spec 724 5 1054
spec 1261 59 1262
spec 1244 122 1263
spec 1225 17 1264
= 59 59
spec 999 1 1054
refl 59
law 1268
mp 1266 1267 1269
intro 1270
mp 1001 1265 1271
mp 1031 1272 1054
mp 1039 1054 1273
= 70 503
imp 1275 89
all 1276
imp 1277 89
+ 17 270
= 1064 1279
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1216 1286
imp 1278 1287
= 270 464
imp 1289 89
all 1290
imp 1291 89
imp 1241 251
imp 1292 1293
all 1294
spec 724 1 1054
spec 723 59 1296
spec 1295 122 1297
spec 1288 17 1298
= 64 59
spec 1003 5 1054
= 1 69
* 1 17
= 70 1303
spec 66 5 1054
spec 1304 1 1305
subst 1302 59 64 1306 1269
mp 1300 1301 1307
intro 1308
mp 1005 1299 1309
mp 1031 1310 1054
mp 1048 1274 1311
intro 1312
intro 1313
mp 1052 1201 1314
intro 1315
intro 1316
gen 1317
gen 1318
gen 1319
gen 1320
intro 1321
= 51 0
imp 1323 99
= 422 51
imp 1325 89
all 1326
imp 1327 89
= 7 51
imp 1329 89
all 1330
imp 1331 89
* 51 69
+ 1333 1
= 1334 69
imp 1335 89
imp 1332 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1328 1341
imp 1342 89
imp 1324 1343
imp 1344 89
= 55 122
imp 1346 89
all 1347
imp 1348 89
imp 667 985
imp 671 1350
all 1351
imp 1352 89
imp 981 1353
imp 1354 89
imp 1355 89
imp 1349 1356
imp 1357 89
imp 1323 201
* 51 5
+ 1360 1
= 1361 503
imp 1362 89
imp 1332 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1328 1368
imp 1369 89
imp 1359 1370
imp 1371 89
imp 1372 1081
imp 1358 1373
= 70 310
imp 1375 89
all 1376
imp 1377 89
imp 869 936
all 1379
imp 1380 89
imp 935 1381
imp 1382 89
imp 1383 89
imp 1378 1384
imp 1385 89
* 310 122
= 539 1387
imp 1388 89
imp 538 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 643 1394
imp 1395 89
imp 753 1396
imp 1397 89
imp 395 956
all 1399
imp 1400 89
imp 282 1401
imp 1402 89
imp 1403 89
imp 391 1404
imp 1405 89
imp 1398 1406
imp 1386 1407
all 1408
all 1409
spec 969 5 1054
spec 1410 1 1411
spec 967 51 1412
spec 1374 59 1413
imp 671 986
all 1415
imp 1416 89
imp 97 1417
imp 1418 89
imp 1419 89
imp 1349 1420
imp 1421 89
imp 1172 1422
spec 996 5 1054
spec 1423 1 1424
mp 977 1425 1054
mp 994 1414 1426
* 51 59
+ 1428 0
= 1429 59
imp 1430 89
imp 1328 1431
imp 1432 89
= 69 0
imp 1323 1434
* 51 503
+ 1436 1
= 1437 503
imp 1438 89
imp 1332 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1328 1444
imp 1445 89
imp 1435 1446
imp 1447 89
imp 1338 1448
imp 1323 493
* 51 17
+ 1451 1
= 1452 464
imp 1453 89
imp 1332 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 1328 1459
imp 1460 89
imp 1450 1461
imp 1462 89
imp 1365 1463
all 1464
= 504 1230
imp 1466 89
imp 502 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 498 1472
imp 1473 89
imp 494 1474
imp 1475 89
imp 948 1476
all 1477
all 1478
spec 547 59 1054
spec 1479 51 1480
spec 1465 59 1481
spec 1449 0 1482
spec 590 0 1054
mp 1328 1054 1484
+ 1333 0
= 1486 1
+ 64 0
add0 64
law 1489
+ 1 0
= 1486 1491
= 1333 1
* 51 64
spec 56 64 1054
= 1333 55
refl 1428
law 1497
subst 1496 59 64 1306 1498
subst 1493 1494 64 1495 1499
refl 1429
law 1501
subst 1492 1428 64 1500 1502
subst 1487 1488 64 1490 1503
subst 1487 64 59 1307 1504
mp 1430 1485 1505
intro 1506
mp 1433 1483 1507
mp 1345 1427 1508
intro 1509
gen 1510
gen 1511
mp 1021 1322 1512
intro 1513
spec 97 5 1054
mp 981 1054 1515
spec 97 1 1054
mp 97 1054 1517
spec 972 1 1054
spec 971 51 1519
imp 667 974
imp 671 1521
spec 1522 1 1054
mp 667 1523 1054
mp 576 1524 1054
mp 974 1520 1525
intro 1526
intro 1527
gen 1528
mp 988 1518 1529
intro 1530
mp 991 1516 1531
intro 1532
intro 1533
gen 1534
gen 1535
mp 997 1514 1536
intro 1537
spec 92 5 1054
subst 282 5 1 1054 1539
intro 1540
gen 1541
gen 1542
mp 973 1538 1543
intro 1544
imp 493 89
mp 941 1054 1054
intro 1547
intro 1548
mp 943 1054 1549
intro 1550
dne 1551
mp 935 1054 1054
intro 1553
intro 1554
mp 940 1552 1555
intro 1556
dne 1557
= 314 17
imp 1559 89
all 1560
imp 1561 89
spec 1560 1 1054
= 122 203
imp 1564 89
all 1565
spec 208 17 1054
mp 852 1567 1054
= 311 17
* 311 203
= 1570 230
* 376 17
* 1572 203
* 122 203
= 1573 1574
= 1572 122
imp 1575 1576
* 1094 122
* 1578 203
= 1579 231
= 1578 5
imp 1580 1581
all 1582
spec 239 311 1054
spec 1583 17 1584
spec 1577 1 1585
* 1572 1
= 1587 270
* 1572 137
= 1589 1
* 310 158
* 376 156
= 1592 1
* 376 310
= 1594 1
* 1 137
= 243 1596
spec 66 122 1054
spec 1597 17 1598
= 1 464
imp 788 492
+ 464 1
= 1602 1594
imp 1603 89
imp 473 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 794 1609
imp 1610 89
imp 1601 1611
imp 1612 89
= 243 1594
imp 1614 89
all 1615
imp 1616 89
* 1094 376
= 314 1618
imp 1619 89
all 1620
imp 1621 89
= 137 0
imp 1623 201
= 422 310
imp 1625 89
all 1626
imp 1627 89
= 7 376
imp 1629 89
all 1630
imp 1631 89
+ 311 1
= 1633 1618
imp 1634 89
imp 1632 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1628 1640
imp 1641 89
imp 1624 1642
imp 1643 89
imp 1644 1614
imp 1622 1645
= 379 17
imp 1647 89
all 1648
imp 1649 89
= 310 0
imp 1651 201
= 422 376
imp 1653 89
all 1654
imp 1655 89
= 7 1094
imp 1657 89
all 1658
imp 1659 89
+ 377 1
= 1661 17
imp 1662 89
imp 1660 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1656 1668
imp 1669 89
imp 1652 1670
imp 1671 89
imp 1672 388
imp 1650 1673
all 1674
spec 563 122 1054
spec 1675 1230 1676
spec 1646 17 1677
= 243 376
imp 1679 89
all 1680
imp 1681 89
= 314 1094
imp 1683 89
all 1684
imp 1685 89
= 314 1123
imp 1687 89
all 1688
imp 1689 89
imp 1686 1690
= 379 69
imp 1692 89
all 1693
imp 1694 89
imp 1650 1695
all 1696
spec 571 122 1054
spec 1697 310 1698
spec 1691 137 1699
= 243 310
imp 1701 89
all 1702
imp 1703 89
= 59 1094
imp 1705 89
all 1706
imp 1707 89
imp 869 729
imp 1708 1709
all 1710
imp 1711 89
imp 1704 1712
imp 1713 89
imp 1714 89
imp 1682 1715
mp 1682 1054 1054
intro 1717
intro 1718
mp 1716 1054 1719
intro 1720
dne 1721
mp 1682 1700 1722
mp 1617 1678 1723
mp 1613 1724 1054
refl 503
law 1726
subst 1600 503 1230 1725 1727
subst 1595 503 889 1599 1728
= 1592 379
refl 1591
law 1731
subst 1730 158 137 1054 1732
subst 1593 1230 889 1729 1733
* 122 310
* 5 1735
= 1 1592
* 5 122
* 310 1738
* 376 884
= 1740 1
* 5 1387
* 376 137
* 17 1743
= 1744 70
* 1 376
= 379 1746
spec 66 310 1054
spec 1747 122 1748
refl 1742
law 1750
subst 1745 1387 1735 1749 1751
* 5 310
* 1753 122
* 17 376
* 1755 1
* 17 379
= 1756 1757
* 158 1
* 122 59
= 1759 1760
all 1761
spec 86 5 1054
spec 1762 310 1763
spec 1758 122 1764
* 311 122
= 1589 1596
spec 1747 5 1748
refl 1766
law 1769
subst 1767 311 1753 1768 1770
= 1 1589
* 376 70
= 1587 1773
* 1123 1
* 1094 59
= 1775 1776
all 1777
spec 86 310 1054
spec 1778 5 1779
spec 1774 122 1780
subst 1772 1766 1739 1781 1770
subst 1741 1766 1754 1771 1782
subst 1741 1754 1742 1765 1783
subst 1741 1742 1736 1752 1784
spec 1597 5 1598
subst 1730 158 1738 1786 1732
subst 1593 1739 1736 1785 1787
subst 1737 1591 1736 1788 1732
* 1755 137
= 1790 1
subst 1791 1742 1736 1752 1765
subst 1590 1754 1736 1792 1771
subst 1590 1736 1591 1789 1793
subst 1590 1591 889 1734 1794
subst 1588 122 203 1054 1795
mp 1571 1586 1796
mp 1569 1054 1797
intro 1798
gen 1799
mp 1566 1568 1800
intro 1801
dne 1802
mp 362 1563 1803
intro 1804
mp 1562 1054 1805
intro 1806
gen 1807
mp 934 1558 1808
intro 1809
dne 1810
mp 365 1054 1811
mp 931 1054 1054
intro 1813
intro 1814
mp 943 1054 1815
intro 1816
dne 1817
= 243 17
imp 1819 89
all 1820
imp 1821 89
spec 1820 1 1054
= 241 17
* 241 203
= 1825 230
* 310 17
* 1827 203
= 1828 1574
= 1827 122
imp 1829 1830
* 376 122
* 1832 203
= 1833 231
= 1832 5
imp 1834 1835
all 1836
spec 239 241 1054
spec 1837 17 1838
spec 1831 1 1839
* 1827 1
= 1841 270
* 1827 137
= 1843 1
* 158 137
* 156 310
= 1846 1
* 1 310
= 1846 1848
refl 1845
law 1850
subst 1849 158 310 1054 1851
subst 1847 1230 889 1729 1852
* 122 137
* 5 1854
= 1 1846
* 1738 137
* 884 1
* 17 243
= 1858 1859
spec 1762 122 1763
spec 1860 137 1861
subst 1849 158 1738 1786 1851
subst 1847 1857 1855 1862 1863
subst 1856 1845 1855 1864 1851
* 5 137
* 1866 122
* 879 137
= 1868 1
* 5 464
* 17 1230
= 1871 70
= 314 1848
spec 66 137 1054
spec 1873 122 1874
refl 1870
law 1876
subst 1872 464 1854 1875 1877
* 879 1
* 17 314
= 1879 1880
spec 1762 137 1763
spec 1881 122 1882
subst 1869 1870 1855 1878 1883
= 1843 1596
spec 1873 5 1874
* 241 122
refl 1887
law 1888
subst 1885 241 1866 1886 1889
subst 1844 1867 1855 1884 1890
subst 1844 1855 1845 1865 1891
subst 1844 1845 889 1853 1892
subst 1842 122 203 1054 1893
mp 1826 1840 1894
mp 1824 1054 1895
intro 1896
gen 1897
mp 1566 1568 1898
intro 1899
dne 1900
mp 279 1823 1901
intro 1902
mp 1822 1054 1903
intro 1904
gen 1905
mp 930 1818 1906
intro 1907
dne 1908
mp 282 1054 1909
= 314 1866
imp 1911 89
all 1912
= 314 1753
imp 1914 89
all 1915
imp 1916 89
* 5 376
= 314 1918
imp 1919 89
all 1920
imp 1921 89
imp 1716 89
= 314 376
imp 1924 89
all 1925
imp 1926 89
v n8
= 59 1928
imp 1929 89
all 1930
imp 1931 89
imp 1708 869
imp 1932 1933
all 1934
imp 1935 89
imp 1927 1936
imp 1937 89
imp 1938 89
imp 1686 1939
imp 1940 89
* 17 1094
= 59 1942
imp 1943 89
all 1944
imp 1945 89
= 59 1755
imp 1947 89
all 1948
imp 1949 89
imp 1950 883
imp 1946 1951
imp 1941 1952
= 379 1928
imp 1954 89
all 1955
imp 1956 89
= 379 1094
imp 1958 89
all 1959
imp 1960 89
v n9
= 59 1962
imp 1963 89
all 1964
imp 1965 89
imp 1932 1708
imp 1966 1967
all 1968
imp 1969 89
imp 1961 1970
imp 1971 89
imp 1972 89
imp 1957 1973
imp 1974 89
* 17 1928
= 59 1976
imp 1977 89
all 1978
imp 1979 89
imp 1946 1950
imp 1980 1981
imp 1975 1982
all 1983
= 270 1962
imp 1985 89
all 1986
imp 1987 89
= 270 1928
imp 1989 89
all 1990
imp 1991 89
v n10
= 59 1993
imp 1994 89
all 1995
imp 1996 89
imp 1966 671
imp 1997 1998
all 1999
imp 2000 89
imp 1992 2001
imp 2002 89
imp 2003 89
imp 1988 2004
imp 2005 89
* 17 1962
= 59 2007
imp 2008 89
all 2009
imp 2010 89
imp 1980 893
imp 2011 2012
imp 2006 2013
all 2014
all 2015
= 270 1993
imp 2017 89
all 2018
imp 2019 89
v n11
= 59 2021
imp 2022 89
all 2023
imp 2024 89
imp 2025 870
all 2026
imp 2027 89
imp 865 2028
imp 2029 89
imp 2030 89
imp 2020 2031
imp 2032 89
* 17 1993
= 59 2034
imp 2035 89
all 2036
imp 2037 89
imp 2038 894
imp 2033 2039
all 2040
all 2041
all 2042
spec 900 310 1054
spec 2043 137 2044
spec 2016 122 2045
spec 1984 1 2046
spec 1953 137 2047
mp 1923 2048 1054
spec 1747 1 1748
= 1 377
refl 314
law 2052
subst 2051 314 5 1054 2053
subst 480 314 1848 2050 2054
subst 395 5 1848 2055 1054
mp 1922 2049 2056
spec 1915 1 1054
spec 1873 1 1874
mp 1597 2058 2059
intro 2060
mp 1917 2057 2061
spec 717 1 1054
= 310 203
imp 2064 89
all 2065
imp 1623 89
spec 208 137 1054
mp 2067 2068 1054
= 241 122
= 1825 1574
* 137 203
= 1828 2072
= 1827 137
imp 2073 2074
spec 1837 122 1838
spec 2075 1 2076
= 1841 243
* 1827 376
= 2079 1
* 1594 17
= 2081 1
* 1618 5
* 1928 1094
* 2084 17
= 2085 1
* 1094 377
* 1094 17
* 1928 2088
= 2089 1
* 1094 879
* 122 376
* 1928 2092
= 2093 1
* 2088 310
* 1928 122
* 2096 376
= 2097 1746
refl 2095
law 2099
subst 2098 2088 122 1054 2100
* 310 1094
* 17 2102
= 1 2097
= 2097 1
* 1942 310
* 122 1928
* 2107 376
= 2108 1
* 1094 310
* 17 2110
* 1928 376
* 122 2112
= 2113 270
* 1928 1
* 1 1928
= 2115 2116
spec 66 1094 1054
spec 2117 310 2118
refl 2111
law 2120
subst 2114 2110 2102 2119 2121
* 2107 1
* 122 2115
= 2123 2124
* 241 1
* 137 59
= 2126 2127
all 2128
spec 86 17 1054
spec 2129 1094 2130
spec 2125 310 2131
subst 2109 2111 2103 2122 2132
spec 2117 17 2118
subst 2098 2088 1942 2134 2100
subst 2105 2106 2103 2133 2135
subst 2104 2095 2103 2136 2100
* 2096 1
* 1928 270
= 2138 2139
* 1962 5
* 2141 1
* 1962 59
= 2142 2143
all 2144
spec 86 1094 1054
spec 2145 17 2146
spec 2140 310 2147
subst 2104 2095 2091 2148 2100
subst 2094 2095 2106 2135 2149
subst 2094 2106 2111 2132 2150
subst 2094 2111 2103 2122 2151
subst 2094 2103 2095 2137 2152
subst 2094 2095 1735 2101 2153
= 2089 2115
refl 2087
law 2156
subst 2155 377 879 1054 2157
subst 2090 2091 1735 2154 2158
* 376 1094
* 5 2160
= 1 2089
* 1094 1918
* 1928 1942
= 2164 1
* 5 1618
* 17 2084
= 2167 70
spec 2117 376 2118
refl 2166
law 2170
subst 2168 1618 2160 2169 2171
* 5 1094
* 2173 376
* 1976 1
* 17 2115
= 2175 2176
spec 1762 1094 1763
spec 2177 376 2178
* 1123 376
* 1928 17
* 2181 1094
* 1 1094
= 2182 2183
spec 2117 5 2118
refl 2180
law 2186
subst 2184 1123 2173 2185 2187
= 1 2182
* 2181 1
* 1928 70
= 2190 2191
spec 2145 5 2146
spec 2192 376 2193
subst 2189 2180 2163 2194 2187
subst 2165 2180 2174 2188 2195
subst 2165 2174 2166 2179 2196
subst 2165 2166 2161 2172 2197
= 1125 2183
spec 66 376 1054
spec 2199 5 2200
subst 2155 377 1918 2201 2157
subst 2090 2163 2161 2198 2202
subst 2162 2087 2161 2203 2157
* 2160 5
* 1094 1928
* 2206 17
= 2207 1
* 376 2173
* 1094 1976
= 2210 1
* 1918 1094
* 1942 1
* 17 1125
= 2213 2214
spec 1762 376 1763
spec 2215 1094 2216
* 377 1094
* 2088 1928
= 2219 2116
refl 2218
law 2221
subst 2220 377 1918 2201 2222
= 1 2219
* 2088 1
* 1094 70
= 2225 2226
* 1928 5
* 2228 1
* 1928 59
= 2229 2230
all 2231
spec 86 376 1054
spec 2232 5 2233
spec 2227 1094 2234
subst 2224 2218 2209 2235 2222
subst 2211 2218 2212 2223 2236
subst 2211 2212 2161 2217 2237
* 376 1123
* 1094 2181
= 2240 1125
refl 2239
law 2242
subst 2241 1123 2173 2185 2243
* 2206 1
* 1094 2115
= 2245 2246
spec 2232 1094 2233
spec 2247 5 2248
subst 2208 2239 2209 2244 2249
subst 2208 2209 2161 2238 2250
= 2085 1303
refl 2083
law 2253
subst 2252 1618 2160 2169 2254
subst 2086 2205 2161 2251 2255
subst 2086 2161 2087 2204 2256
subst 2086 2087 1735 2159 2257
= 2081 1303
imp 1651 1623
+ 1594 1
= 2261 2084
imp 2262 89
imp 1660 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 1656 2268
imp 2269 89
imp 2260 2270
imp 2271 89
= 379 2084
imp 2273 89
all 2274
imp 2275 89
* 1962 1928
= 1125 2277
imp 2278 89
all 2279
imp 2280 89
= 376 0
imp 2282 201
= 422 1094
imp 2284 89
all 2285
imp 2286 89
= 7 1928
imp 2288 89
all 2289
imp 2290 89
+ 1123 1
= 2292 2277
imp 2293 89
imp 2291 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2287 2299
imp 2300 89
imp 2283 2301
imp 2302 89
imp 2303 2273
imp 2281 2304
= 2115 17
imp 2306 89
all 2307
imp 2308 89
= 1094 0
imp 2310 201
= 422 1928
imp 2312 89
all 2313
imp 2314 89
= 7 1962
imp 2316 89
all 2317
imp 2318 89
+ 2228 1
= 2320 17
imp 2321 89
imp 2319 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2315 2327
imp 2328 89
imp 2311 2329
imp 2330 89
imp 2331 1134
imp 2309 2332
all 2333
spec 563 310 1054
spec 2334 1618 2335
spec 2305 137 2336
= 1125 1962
imp 2338 89
all 2339
imp 2340 89
= 1125 2141
imp 2342 89
all 2343
imp 2344 89
imp 2341 2345
= 2115 69
imp 2347 89
all 2348
imp 2349 89
imp 2309 2350
all 2351
spec 571 310 1054
spec 2352 1094 2353
spec 2346 376 2354
mp 1957 1054 1054
intro 2356
intro 2357
mp 1974 1054 2358
intro 2359
dne 2360
mp 1957 2355 2361
mp 2276 2337 2362
mp 2272 2363 1054
refl 1231
law 2365
subst 2259 1230 1618 2364 2366
subst 2082 2083 1735 2258 2367
* 137 310
* 5 2369
= 1 2081
* 2369 5
* 310 376
* 2373 17
= 2374 1
* 137 1753
* 310 1755
= 2377 1
* 1866 310
spec 1881 310 1882
* 241 310
= 2079 1746
refl 2381
law 2383
subst 2382 241 1866 1886 2384
= 1 2079
* 310 70
= 1841 2387
* 377 1
* 376 59
= 2389 2390
all 2391
spec 86 137 1054
spec 2392 5 2393
spec 2388 310 2394
subst 2386 2381 2376 2395 2384
subst 2378 2381 2379 2385 2396
subst 2378 2379 2370 2380 2397
* 137 311
* 310 1572
= 2400 314
refl 2399
law 2402
subst 2401 311 1753 1768 2403
* 2373 1
* 310 379
= 2405 2406
spec 2392 310 2393
spec 2407 5 2408
subst 2375 2399 2376 2404 2409
subst 2375 2376 2370 2398 2410
spec 1747 137 1748
subst 2259 1230 2369 2412 2366
subst 2082 2372 2370 2411 2413
subst 2371 1231 2370 2414 2366
subst 2080 2379 2370 2380 2385
subst 2080 2370 1231 2415 2416
subst 2080 1231 1735 2368 2417
subst 2078 310 203 1054 2418
mp 2071 2077 2419
mp 2070 1054 2420
intro 2421
gen 2422
mp 2066 2069 2423
intro 2424
dne 2425
mp 271 2063 2426
intro 2427
mp 719 1054 2428
intro 2429
gen 2430
mp 1913 2062 2431
intro 2432
dne 2433
mp 274 1054 2434
intro 2435
gen 2436
mp 390 1054 2437
intro 2438
dne 2439
intro 2440
intro 2441
gen 2442
mp 958 1910 2443
intro 2444
mp 961 1812 2445
intro 2446
mp 964 1054 2447
intro 2448
= 1 5
= 913 464
imp 2451 89
imp 911 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 907 2457
imp 2458 89
imp 903 2459
imp 2460 89
= 913 1230
imp 2462 89
imp 911 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 907 2468
imp 2469 89
imp 903 2470
imp 2471 89
imp 2472 201
spec 926 503 1054
spec 2473 1 2474
imp 201 493
* 5 17
+ 2477 1
= 2478 1230
imp 2479 89
imp 432 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 426 2485
imp 2486 89
imp 2476 2487
imp 2488 89
subst 2489 5 0 1054 1054
mp 2461 2475 2490
refl 1
law 2492
subst 2450 1 0 2491 2493
= 270 0
imp 2495 89
all 2496
imp 2497 89
= 48 5
imp 2499 89
all 2500
imp 2501 89
imp 365 2502
imp 391 2503
all 2504
imp 2505 89
imp 2498 2506
imp 2507 89
= 243 0
imp 2509 89
all 2510
imp 2511 89
spec 102 122 1054
mp 2512 1054 2513
spec 102 17 1054
mp 2498 1054 2515
imp 395 365
imp 1682 2517
imp 305 391
imp 1562 2519
all 2520
spec 841 17 1054
spec 2521 137 2522
spec 2518 1 2523
mp 861 1054 1054
intro 2525
intro 2526
mp 877 1054 2527
intro 2528
dne 2529
mp 861 2524 2530
mp 391 2531 1054
subst 576 17 0 1054 2532
intro 2533
intro 2534
gen 2535
mp 2505 2516 2536
intro 2537
mp 2508 2514 2538
intro 2539
subst 404 0 1 2494 2540
mp 964 1054 2541
intro 2542
mp 1546 2449 2543
intro 2544
dne 2545
intro 2546
intro 2547
gen 2548
gen 2549
gen 2550
gen 2551
mp 970 1545 2552
intro 2553
mp 903 1054 1054
intro 2555
intro 2556
mp 923 1054 2557
intro 2558
dne 2559
refl 0
law 2561
mp 902 2560 2562
intro 2563
gen 2564
gen 2565
mp 927 2554 2566
intro 2567
= 59 2092
imp 2569 89
all 2570
imp 2571 89
= 59 1735
imp 2573 89
all 2574
imp 2575 89
* 137 1094
= 59 2577
imp 2578 89
all 2579
imp 2580 89
* 137 376
= 59 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 576
imp 2581 2587
all 2588
imp 2589 89
imp 2576 2590
imp 2591 89
imp 2592 89
imp 2572 2593
imp 2594 89
imp 2595 89
all 2596
* 310 1928
= 59 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 672
all 2603
imp 2604 89
imp 576 2605
imp 2606 89
imp 2607 89
imp 2581 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
spec 836 1866 1054
spec 2613 1738 2614
= 70 1854
imp 2616 89
all 2617
imp 2618 89
= 270 1735
imp 2620 89
all 2621
imp 2622 89
= 270 2092
imp 2624 89
all 2625
imp 2626 89
mp 2592 1054 1054
intro 2628
intro 2629
mp 2594 1054 2630
intro 2631
dne 2632
mp 2589 1054 1054
intro 2634
intro 2635
mp 2591 2633 2636
intro 2637
dne 2638
spec 2588 17 2639
= 879 879
spec 2625 310 1054
refl 879
law 2643
mp 2641 2642 2644
intro 2645
mp 2627 2640 2646
= 884 884
spec 2621 137 1054
refl 884
law 2650
mp 2648 2649 2651
intro 2652
mp 2623 2647 2653
= 270 2369
imp 2655 89
all 2656
imp 2657 89
= 70 2369
imp 2659 89
all 2660
imp 2661 89
imp 282 365
imp 719 2663
spec 2521 5 2522
spec 2664 1854 2665
= 270 2582
imp 2667 89
all 2668
imp 2669 89
= 270 2577
imp 2671 89
all 2672
imp 2673 89
= 59 2102
imp 2675 89
all 2676
imp 2677 89
imp 2678 667
imp 2602 2679
= 70 2582
imp 2681 89
all 2682
imp 2683 89
all 2680
imp 2685 89
imp 2684 2686
= 70 2577
imp 2688 89
all 2689
imp 2690 89
imp 2687 89
imp 2692 89
imp 2691 2693
mp 2692 1054 1054
intro 2695
intro 2696
mp 2694 1054 2697
intro 2698
dne 2699
mp 2685 1054 1054
intro 2701
intro 2702
mp 2687 2700 2703
intro 2704
dne 2705
spec 2680 17 2706
mp 2674 2707 1054
mp 2670 2708 1054
mp 274 2666 2709
= 59 2373
imp 2711 89
all 2712
imp 2713 89
= 1841 311
imp 2715 89
all 2716
imp 2717 89
imp 305 2718
= 1587 377
imp 2720 89
all 2721
imp 2722 89
imp 305 2723
all 2724
spec 850 122 1054
spec 2725 1 2726
spec 2719 137 2727
mp 1938 1054 1054
intro 2729
intro 2730
mp 1940 1054 2731
intro 2732
dne 2733
mp 1935 1054 1054
intro 2735
intro 2736
mp 1937 2734 2737
intro 2738
dne 2739
spec 1934 1 2740
= 2126 2577
imp 2742 89
all 2743
imp 2744 89
imp 788 89
imp 2718 305
imp 2067 2747
imp 1651 89
imp 2723 305
imp 2749 2750
all 2751
spec 856 122 1054
spec 2752 1 2753
spec 2748 376 2754
mp 2746 2755 1054
= 1 241
refl 270
law 2758
subst 2757 270 5 1054 2759
mp 2691 1054 1054
intro 2761
intro 2762
mp 2694 1054 2763
intro 2764
dne 2765
subst 2602 5 270 2760 2766
mp 2745 2756 2767
mp 1708 2741 2768
= 2126 2582
imp 2770 89
all 2771
imp 2772 89
spec 2748 310 2754
mp 2746 2774 1054
mp 2684 1054 1054
intro 2776
intro 2777
mp 2687 2700 2778
intro 2779
dne 2780
subst 2678 5 270 2760 2781
mp 2773 2775 2782
mp 869 2769 2783
mp 729 2728 2784
subst 2714 270 5 1054 2785
mp 2662 2710 2786
mp 2658 1054 2787
intro 2788
gen 2789
mp 281 2654 2790
intro 2791
dne 2792
mp 2619 1054 2793
intro 2794
gen 2795
mp 2597 2615 2796
intro 2797
dne 2798
mp 893 1054 2799
intro 2800
= 1 889
* 1 122
= 2803 0
refl 5
law 2805
subst 638 5 0 1054 2806
spec 49 17 1054
subst 2804 0 5 2807 2808
refl 2477
law 2810
subst 2802 2477 0 2809 2811
spec 102 1 1054
subst 305 0 2477 2812 2813
mp 893 1054 2814
intro 2815
mp 1546 2801 2816
intro 2817
dne 2818
intro 2819
intro 2820
intro 2821
gen 2822
gen 2823
gen 2824
gen 2825
gen 2826
mp 901 2568 2827
intro 2828
spec 272 1 1054
= 137 203
imp 2831 89
all 2832
spec 208 122 1054
mp 2746 2834 1054
= 158 17
* 158 203
= 2837 230
* 156 203
= 2839 1574
= 156 122
imp 2840 2841
* 1387 203
= 2843 231
= 1387 5
imp 2844 2845
all 2846
spec 239 158 1054
spec 2847 17 2848
spec 2842 1 2849
= 1181 270
* 1230 17
= 2852 1
spec 1873 17 1874
subst 2853 156 884 2854 1054
= 1 2852
* 1854 5
* 2369 17
= 2858 1
* 122 1866
* 137 879
= 2861 1
* 137 70
= 1181 2863
* 311 1
* 310 59
= 2865 2866
all 2867
spec 86 122 1054
spec 2868 5 2869
spec 2864 137 2870
subst 1856 1845 2860 2871 1851
subst 2862 1845 1857 1863 2872
subst 2862 1857 1855 1862 2873
* 122 241
* 137 1827
= 2876 243
refl 2875
law 2878
subst 2877 241 1866 1886 2879
* 2369 1
* 137 314
= 2881 2882
spec 2868 137 2869
spec 2883 5 2884
subst 2859 2875 2860 2880 2885
subst 2859 2860 1855 2874 2886
= 2852 1303
refl 1206
law 2889
subst 2888 464 1854 1875 2890
subst 2853 2857 1855 2887 2891
subst 2856 1206 1855 2892 2890
subst 1847 1855 1206 2893 1864
subst 1847 1206 884 2855 2894
subst 2851 137 203 1054 2895
mp 2838 2850 2896
mp 2836 1054 2897
intro 2898
gen 2899
mp 2833 2835 2900
intro 2901
dne 2902
mp 302 2830 2903
intro 2904
mp 274 1054 2905
intro 2906
gen 2907
mp 846 1054 2908
intro 2909
dne 2910
intro 2911
intro 2912
gen 2913
gen 2914
gen 2915
mp 857 2829 2916
intro 2917
= 1208 156
imp 2919 89
all 2920
imp 2921 89
spec 2920 1 1054
= 1206 1
* 122 70
* 137 158
= 2926 243
refl 2925
law 2928
subst 2927 70 5 1054 2929
* 1 889
= 1 2926
= 2926 1
* 122 1303
* 137 1738
= 2935 1
* 1 503
= 1870 59
refl 2937
law 2939
subst 2938 503 889 1599 2940
* 2803 17
* 1866 1
* 5 243
= 2943 2944
spec 86 1 1054
spec 85 122 2946
spec 2945 17 2947
* 270 17
= 1887 2803
spec 1597 1 1598
refl 2949
law 2952
subst 2950 270 2803 2951 2953
= 1 1887
spec 2868 1 2869
spec 2128 17 2956
subst 2955 2949 2934 2957 2953
subst 2936 2949 2942 2954 2958
subst 2936 2942 2937 2948 2959
subst 2936 2937 2931 2941 2960
= 270 2803
spec 66 17 1054
spec 2962 1 2963
subst 2927 70 1303 2964 2929
subst 2933 2934 2931 2961 2965
subst 2932 2925 2931 2966 2929
* 889 1
= 2857 1
* 17 2803
= 2860 1
* 1303 122
* 1738 1
* 5 270
= 2973 2974
spec 85 17 2946
spec 2975 122 2976
* 70 122
= 1845 1596
refl 2978
law 2980
subst 2979 70 1303 2964 2981
= 1 1845
spec 2129 1 2130
spec 1761 122 2984
subst 2983 2978 2970 2985 2981
subst 2971 2978 2972 2982 2986
subst 2971 2972 2931 2977 2987
* 17 270
= 2875 270
refl 2989
law 2991
subst 2990 270 2803 2951 2992
* 1854 1
* 122 243
= 2994 2995
spec 2129 122 2130
spec 2996 1 2997
subst 2969 2989 2970 2993 2998
subst 2969 2970 2931 2988 2999
= 1206 64
refl 843
law 3002
subst 3001 503 889 1599 3003
subst 2924 2968 2931 3000 3004
subst 2924 2931 2925 2967 3005
subst 2924 2925 158 2930 3006
mp 844 2923 3007
intro 3008
mp 2922 1054 3009
intro 3010
gen 3011
mp 304 1054 3012
intro 3013
dne 3014
intro 3015
gen 3016
gen 3017
gen 3018
mp 851 2918 3019
intro 3020
= 2127 17
spec 1246 59 1054
* 310 69
= 3024 1
* 1827 5
= 3026 1
= 3026 64
refl 2126
law 3029
subst 3028 241 122 1054 3030
subst 3027 270 17 1054 3031
= 1 3026
spec 2388 1 2394
subst 3033 2126 2127 3034 3030
subst 3025 2126 17 3032 3035
mp 3022 3023 3036
intro 3037
mp 1248 1054 3038
intro 3039
gen 3040
mp 273 1054 3041
intro 3042
dne 3043
mp 1822 1054 3044
intro 3045
gen 3046
mp 273 1054 3047
intro 3048
dne 3049
intro 3050
intro 3051
gen 3052
gen 3053
gen 3054
mp 842 3021 3055
intro 3056
= 25 17
imp 3058 89
all 3059
imp 3060 89
= 123 122
imp 3062 89
all 3063
imp 3064 89
imp 729 672
all 3066
imp 3067 89
imp 576 3068
imp 3069 89
imp 3070 89
imp 671 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3065 3076
= 25 137
imp 3078 89
all 3079
imp 3080 89
imp 3081 831
all 3082
spec 834 5 1054
spec 3083 5 3084
spec 3077 1 3085
spec 107 5 1054
mp 3061 3086 3087
gen 3088
gen 3089
mp 837 3057 3090
intro 3091
= 25 458
imp 3093 89
all 3094
imp 3095 89
imp 3096 831
all 3097
all 3098
imp 834 3099
all 3100
= 25 0
imp 3102 89
all 3103
imp 3104 89
imp 3105 831
all 3106
all 3107
ind 834
imp 667 577
all 3110
imp 3111 89
imp 92 3112
imp 3113 89
imp 3114 89
imp 576 3115
imp 3116 89
spec 829 1 1054
= 70 17
imp 3119 89
all 3120
imp 3121 89
imp 667 667
imp 576 3123
all 3124
imp 3125 89
imp 3122 3126
imp 3127 89
imp 3128 89
imp 305 3129
imp 3130 89
spec 268 5 1054
mp 3105 3132 1054
subst 638 5 0 3133 2806
spec 585 1 1054
subst 3131 0 5 3134 3135
mp 3117 3118 3136
intro 3137
intro 3138
gen 3139
gen 3140
mp 3108 3109 3141
imp 492 2450
= 621 17
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
imp 538 3148
imp 3149 89
imp 498 3150
imp 3151 89
imp 3143 3152
imp 3153 89
imp 3154 89
all 3155
spec 659 1 1054
spec 658 5 3157
imp 818 89
all 3159
imp 3160 89
imp 746 89
all 3162
= 8 137
imp 3164 89
all 3165
imp 3166 89
= 25 310
imp 3168 89
all 3169
imp 3170 89
imp 3171 831
= 25 376
imp 3173 89
all 3174
imp 3175 89
imp 3176 831
all 3177
spec 3178 1 1054
spec 3172 17 3179
= 7 436
imp 3181 89
all 3182
imp 3183 89
spec 662 1 1054
spec 661 122 3185
= 123 436
imp 3187 89
all 3188
imp 3189 89
= 138 5
imp 3191 89
all 3192
imp 3193 89
imp 3194 196
imp 798 3195
= 459 17
imp 3197 89
all 3198
imp 3199 89
= 459 5
imp 3201 89
all 3202
imp 3203 89
imp 118 3204
imp 3200 3205
all 3206
spec 135 203 1054
spec 3207 17 3208
spec 3196 458 3209
mp 3151 1054 1054
intro 3211
intro 3212
mp 3153 1054 3213
intro 3214
dne 3215
= 0 17
imp 3217 89
= 2 122
imp 3219 89
all 3220
imp 3221 89
= 0 1
imp 3223 89
imp 3224 426
imp 112 3225
spec 220 0 1054
spec 3226 17 3227
spec 112 17 1054
mp 3222 3228 3229
subst 201 0 17 1054 2562
mp 492 1054 3231
intro 3232
mp 3218 3230 3233
mp 498 3216 3234
mp 538 1054 1054
intro 3236
intro 3237
mp 3149 3235 3238
intro 3239
dne 3240
mp 538 3210 3241
mp 3190 3242 1054
mp 3184 3186 3243
mp 3167 3180 3244
imp 869 730
all 3246
imp 3247 89
imp 671 3248
imp 3249 89
imp 3250 89
imp 729 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
spec 3254 1 1054
= 17 122
imp 1623 3258
+ 314 122
= 3260 137
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
imp 463 3265
imp 3266 89
imp 1628 3267
imp 3268 89
imp 3259 3269
imp 3270 89
imp 869 576
imp 671 3272
all 3273
imp 3274 89
imp 729 3275
imp 3276 89
imp 3277 89
imp 667 3278
imp 3279 89
imp 3280 3253
imp 3271 3281
= 5 137
imp 1651 3283
= 179 376
imp 3285 89
all 3286
imp 3287 89
+ 379 17
= 3289 310
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
imp 3288 3294
imp 3295 89
imp 1656 3296
imp 3297 89
imp 3284 3298
imp 3299 89
imp 1708 576
imp 667 3301
all 3302
imp 3303 89
imp 869 3304
imp 3305 89
imp 3306 89
imp 576 3307
imp 3308 89
imp 1708 3272
all 3310
imp 3311 89
imp 729 3312
imp 3313 89
imp 3314 89
imp 869 3315
imp 3316 89
imp 3309 3317
imp 3300 3318
all 3319
imp 2282 789
= 179 1094
imp 3322 89
all 3323
imp 3324 89
+ 1125 17
= 3326 122
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
imp 3325 3331
imp 3332 89
imp 2287 3333
imp 3334 89
imp 3321 3335
imp 3336 89
imp 1932 576
imp 667 3338
all 3339
imp 3340 89
imp 1708 3341
imp 3342 89
imp 3343 89
imp 576 3344
imp 3345 89
imp 1932 681
all 3347
imp 3348 89
imp 667 3349
imp 3350 89
imp 3351 89
imp 1708 3352
imp 3353 89
imp 3346 3354
imp 3337 3355
all 3356
all 3357
spec 823 122 1054
spec 3358 17 3359
spec 3320 5 3360
spec 3282 1 3361
mp 810 3362 1054
mp 746 3363 1054
mp 818 3257 3364
intro 3365
mp 3256 1054 3366
intro 3367
gen 3368
mp 3163 3245 3369
intro 3370
dne 3371
mp 3161 1054 3372
intro 3373
gen 3374
mp 3156 3158 3375
intro 3376
dne 3377
mp 831 1054 3378
intro 3379
subst 3131 0 5 2807 3135
mp 3117 3118 3381
intro 3382
mp 831 1054 3383
intro 3384
mp 1546 3380 3385
intro 3386
dne 3387
intro 3388
gen 3389
gen 3390
intro 3391
gen 3392
mp 3101 3142 3393
mp 835 3092 3394
intro 3395
imp 729 3272
all 3397
imp 3398 89
imp 729 3399
imp 3400 89
imp 3401 89
imp 671 3402
imp 3403 89
imp 3404 3253
imp 869 672
all 3406
imp 3407 89
imp 576 3408
imp 3409 89
imp 3410 89
imp 729 3411
imp 3412 89
imp 667 3272
all 3414
imp 3415 89
imp 729 3416
imp 3417 89
imp 3418 89
imp 576 3419
imp 3420 89
imp 3413 3421
all 3422
spec 692 17 1054
spec 3423 122 3424
spec 3405 1 3425
+ 137 314
= 694 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
+ 310 379
= 378 3435
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3280 3404
imp 3442 3443
+ 310 1123
= 3445 1126
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 729 3301
all 3453
imp 3454 89
imp 869 3455
imp 3456 89
imp 3457 89
imp 671 3458
imp 3459 89
imp 3460 3309
imp 3452 3461
all 3462
+ 137 2228
+ 122 2115
= 3464 3465
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 671 3338
all 3473
imp 3474 89
imp 1708 3475
imp 3476 89
imp 3477 89
imp 667 3478
imp 3479 89
imp 3480 3346
imp 3472 3481
all 3482
all 3483
spec 751 122 1054
spec 3484 5 3485
spec 3463 17 3486
spec 3444 1 3487
imp 1623 619
+ 314 5
= 3490 137
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
imp 473 3495
imp 3496 89
imp 1628 3497
imp 3498 89
imp 3489 3499
imp 3500 89
+ 17 377
= 3502 3435
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3501 3509
= 1 137
imp 493 3511
= 644 310
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
imp 432 3517
imp 3518 89
imp 643 3519
imp 3520 89
imp 3512 3521
imp 3522 89
+ 376 270
= 293 3524
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3523 3531
all 3532
spec 786 17 1054
spec 3533 122 3534
spec 3510 5 3535
mp 810 3536 1054
mp 3434 3488 3537
mp 746 3538 1054
mp 738 3426 3539
intro 3540
intro 3541
gen 3542
gen 3543
gen 3544
gen 3545
mp 824 3396 3546
intro 3547
imp 528 89
all 3549
= 539 310
imp 3551 89
imp 538 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 643 3557
imp 3558 89
imp 753 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
spec 761 17 1054
spec 3564 5 3565
= 242 1056
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
spec 3571 1 1054
+ 5 70
* 17 0
+ 122 3576
= 3575 3577
spec 778 0 1054
= 293 1
+ 158 17
= 3581 1
* 122 0
+ 137 3583
= 1 3584
= 3584 1
+ 122 0
add0 122
law 3588
= 3584 138
mul0 17
law 3591
refl 3577
law 3593
subst 3590 3576 0 3592 3594
subst 3586 3587 122 3589 3595
subst 3585 3577 122 3596 3594
= 5 122
imp 492 3598
= 179 122
imp 3600 89
all 3601
imp 3602 89
+ 270 17
= 3604 137
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 3603 3609
imp 3610 89
imp 498 3611
imp 3612 89
imp 3599 3613
imp 3614 89
imp 788 493
= 157 310
imp 3617 89
imp 473 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 794 3623
imp 3624 89
imp 3616 3625
imp 3626 89
imp 788 3511
+ 243 5
= 3629 310
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
imp 502 3634
imp 3635 89
imp 794 3636
imp 3637 89
imp 3628 3638
imp 3639 89
imp 3640 518
imp 3627 3641
imp 1623 493
+ 1827 1
= 3644 376
imp 3645 89
imp 1632 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 1628 3651
imp 3652 89
imp 3643 3653
imp 3654 89
= 1 310
imp 1623 3656
= 3490 376
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
imp 473 3662
imp 3663 89
imp 1628 3664
imp 3665 89
imp 3657 3666
imp 3667 89
imp 3668 475
imp 3655 3669
all 3670
= 504 1094
imp 3672 89
imp 502 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 498 3678
imp 3679 89
imp 494 3680
imp 3681 89
= 1 376
imp 492 3683
= 621 1094
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
imp 538 3689
imp 3690 89
imp 498 3691
imp 3692 89
imp 3684 3693
imp 3694 89
= 539 376
imp 3695 3696
imp 3682 3697
all 3698
all 3699
spec 774 122 1054
spec 3700 17 3701
spec 3671 1 3702
spec 3642 5 3703
mp 528 3704 1054
mp 3615 3705 1054
subst 3582 122 3577 3597 3706
+ 1303 5
= 1 3581
= 3581 42
refl 644
law 3711
subst 3710 70 1303 2964 3712
subst 3709 644 3708 3713 3712
+ 5 1303
= 25 42
spec 15 5 1054
spec 3716 1303 3717
= 293 25
refl 3575
law 3720
subst 3719 70 1303 2964 3721
subst 3580 3715 3708 3718 3722
subst 3580 3708 644 3714 3723
subst 3580 644 3577 3707 3724
mp 3578 3579 3725
intro 3726
mp 780 3574 3727
intro 3728
mp 3573 1054 3729
intro 3730
gen 3731
mp 3550 3566 3732
intro 3733
dne 3734
intro 3735
gen 3736
gen 3737
gen 3738
mp 787 3548 3739
intro 3740
= 1602 310
imp 3742 89
imp 473 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 794 3748
imp 3749 89
imp 1601 3750
imp 3751 89
imp 3640 508
imp 3752 3753
imp 794 3754
imp 3668 478
imp 3655 3756
imp 1628 3757
all 3758
imp 3696 89
imp 538 3760
imp 3761 89
imp 3695 3762
imp 3682 3763
imp 498 3764
all 3765
all 3766
spec 768 122 1054
spec 3767 17 3768
spec 3759 5 3769
spec 3755 1 3770
mp 498 3771 3234
mp 515 3772 1054
mp 632 3773 1054
mp 540 1054 1054
intro 3775
intro 3776
mp 542 3774 3777
intro 3778
dne 3779
mp 540 1054 3780
intro 3781
+ 503 5
= 3783 1
mp 620 1054 1054
intro 3785
intro 3786
mp 631 1054 3787
intro 3788
dne 3789
mp 492 3790 1054
spec 3 1 1054
= 3783 13
= 503 1
spec 49 5 1054
= 503 1303
refl 69
law 3797
subst 3796 17 0 1054 3798
subst 3794 912 0 3795 3799
refl 539
law 3801
subst 3793 69 0 3800 3802
subst 3784 2 1 3792 3803
subst 3784 1 122 3791 3804
mp 540 1054 3805
intro 3806
mp 852 3782 3807
intro 3808
dne 3809
intro 3810
intro 3811
gen 3812
gen 3813
gen 3814
gen 3815
mp 775 3741 3816
intro 3817
mp 512 1054 1054
intro 3819
intro 3820
mp 514 1054 3821
intro 3822
dne 3823
mp 498 3824 1054
= 3783 137
imp 3826 89
imp 798 3827
imp 3828 89
= 799 310
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
imp 798 3834
imp 3835 89
imp 463 3831
imp 3837 89
+ 1230 1
= 3839 376
imp 3840 89
imp 1632 3841
imp 3842 89
= 122 1
imp 789 89
imp 3844 3845
= 179 310
imp 3847 89
all 3848
imp 3849 89
+ 464 5
= 3851 310
imp 3852 89
imp 3850 3853
imp 3854 89
= 459 376
imp 3856 89
all 3857
imp 3858 89
+ 1230 17
= 3860 376
imp 3861 89
imp 3859 3862
imp 3863 89
= 1633 376
imp 3865 89
imp 1632 3866
imp 3867 89
= 137 5
imp 3869 481
imp 3870 89
imp 3868 3871
imp 3864 3872
= 437 1094
imp 3874 89
all 3875
imp 3876 89
+ 1594 122
= 3878 1094
imp 3879 89
imp 3877 3880
imp 3881 89
= 1661 1094
imp 3883 89
imp 1660 3884
imp 3885 89
= 310 5
imp 3844 89
imp 3887 3888
imp 3889 89
imp 3886 3890
imp 3882 3891
all 3892
= 459 1928
imp 3894 89
all 3895
imp 3896 89
+ 1618 17
= 3898 1928
imp 3899 89
imp 3897 3900
imp 3901 89
= 2292 1928
imp 3903 89
imp 2291 3904
imp 3905 89
= 376 5
imp 3907 481
imp 3908 89
imp 3906 3909
imp 3902 3910
all 3911
all 3912
= 459 1962
imp 3914 89
all 3915
imp 3916 89
+ 2096 17
= 3918 1962
imp 3919 89
imp 3917 3920
imp 3921 89
= 2320 1962
imp 3923 89
imp 2319 3924
imp 3925 89
imp 3926 483
imp 3922 3927
all 3928
all 3929
all 3930
= 465 1993
imp 3932 89
imp 463 3933
imp 3934 89
= 474 1993
imp 3936 89
imp 473 3937
imp 3938 89
imp 3939 483
imp 3935 3940
all 3941
all 3942
all 3943
all 3944
spec 490 310 1054
spec 3945 137 3946
spec 3931 122 3947
spec 3913 5 3948
spec 3893 1 3949
spec 3873 17 3950
mp 3855 3951 1054
mp 3838 3952 1054
mp 789 1054 1054
intro 3954
intro 3955
mp 3846 3953 3956
intro 3957
dne 3958
subst 3843 5 17 3959 1054
intro 3960
mp 463 1054 1054
mp 3830 3962 1054
intro 3963
mp 3838 3961 3964
mp 469 1054 3965
intro 3966
gen 3967
mp 3832 1054 3968
intro 3969
dne 3970
intro 3971
mp 3833 1054 1054
intro 3973
intro 3974
mp 3835 1054 3975
intro 3976
dne 3977
mp 3833 3972 3978
intro 3979
mp 798 1054 1054
intro 3981
intro 3982
mp 3835 1054 3983
intro 3984
dne 3985
mp 798 3980 3986
intro 3987
imp 788 3283
imp 794 3836
imp 3990 89
imp 3989 3991
mp 3990 1054 1054
intro 3993
intro 3994
mp 3992 1054 3995
intro 3996
dne 3997
mp 794 3998 1054
mp 3836 3988 3999
intro 4000
mp 505 1054 1054
intro 4002
intro 4003
mp 507 1054 4004
intro 4005
dne 4006
mp 505 4001 4007
intro 4008
mp 502 1054 1054
intro 4010
intro 4011
mp 507 1054 4012
intro 4013
dne 4014
mp 502 4009 4015
intro 4016
mp 508 4017 1054
mp 3829 1054 4018
intro 4019
gen 4020
mp 510 3825 4021
intro 4022
dne 4023
intro 4024
intro 4025
intro 4026
gen 4027
gen 4028
gen 4029
gen 4030
mp 769 3818 4031
intro 4032
= 539 137
imp 4034 89
imp 538 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 426 4043
spec 617 5 1054
spec 4044 1 4045
spec 3226 1 3227
spec 112 1 1054
mp 112 4047 4048
subst 201 0 1 1054 2562
mp 201 1054 4050
intro 4051
mp 3224 4049 4052
mp 426 4046 4053
imp 3550 89
imp 788 201
imp 478 89
all 4057
imp 4058 89
imp 794 4059
imp 4060 89
imp 4056 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
spec 4064 5 1054
imp 508 3752
imp 478 3655
all 4069
imp 3762 3682
all 4071
all 4072
spec 547 122 1054
spec 4073 17 4074
spec 4070 5 4075
spec 4068 1 4076
mp 543 4077 1054
mp 515 4067 4078
intro 4079
mp 4066 1054 4080
intro 4081
gen 4082
mp 611 1054 4083
intro 4084
dne 4085
mp 4055 1054 4086
intro 4087
gen 4088
mp 614 4054 4089
intro 4090
dne 4091
mp 760 1054 4092
intro 4093
imp 201 902
* 5 0
+ 4096 1
= 4097 17
imp 4098 89
imp 432 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 426 4104
imp 4105 89
imp 4095 4106
imp 4107 89
spec 758 0 1054
intro 2562
mp 4095 1054 4110
imp 426 3224
spec 199 0 1054
spec 4112 1 4113
mp 426 4114 1054
subst 2450 1 0 1054 2493
mp 3223 4115 4116
intro 4117
dne 4118
intro 4119
mp 4105 4111 4120
intro 4121
mp 4108 4109 4122
intro 4123
mp 760 1054 4124
intro 4125
mp 202 4094 4126
intro 4127
dne 4128
gen 4129
gen 4130
mp 762 4033 4131
intro 4132
+ 122 69
+ 0 70
= 4134 4135
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
spec 307 1 1054
spec 306 5 4143
= 405 4135
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
= 4134 1041
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
+ 137 158
= 4159 1065
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
= 1032 1279
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
= 4159 1279
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4173 4180
imp 4166 4181
+ 310 241
= 4183 253
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
= 4183 244
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 251 4197
imp 4190 4198
all 4199
spec 714 1 1054
spec 713 5 4201
spec 4200 17 4202
spec 4182 0 4203
= 293 1065
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4173 4211
spec 263 1 1054
spec 262 17 4213
spec 4212 5 4214
+ 310 377
= 4216 1250
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 4173
imp 1378 4224
= 270 376
imp 4226 89
all 4227
imp 4228 89
+ 122 1123
+ 17 1125
= 4230 4231
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 251
imp 4229 4239
all 4240
spec 723 122 1296
spec 4241 17 4242
spec 4225 5 4243
mp 735 1054 1054
intro 4245
intro 4246
mp 737 1054 4247
intro 4248
dne 4249
mp 671 1054 1054
intro 4251
intro 4252
mp 734 4250 4253
intro 4254
dne 4255
mp 671 4244 4256
mp 331 4257 1054
mp 413 4215 4258
mp 4158 4204 4259
spec 343 1 1054
spec 342 17 4261
mp 667 1054 1054
intro 4263
intro 4264
mp 737 1054 4265
intro 4266
dne 4267
mp 667 4262 4268
mp 4151 4260 4269
mp 4142 4144 4270
mp 576 1054 4271
mp 671 1054 4256
imp 869 667
imp 729 4274
all 4275
imp 4276 89
imp 1378 4277
imp 4278 89
imp 4279 89
imp 931 4280
mp 4279 1054 1054
intro 4282
intro 4283
mp 4281 1054 4284
intro 4285
dne 4286
mp 4276 1054 1054
intro 4288
intro 4289
mp 4278 4287 4290
intro 4291
dne 4292
spec 4275 1 4293
= 1040 4135
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
spec 306 122 4143
imp 4173 1286
imp 1072 4303
= 1103 244
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 251 4311
imp 1110 4312
all 4313
spec 713 122 4201
spec 4314 17 4315
spec 4304 0 4316
= 405 1083
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
spec 4212 122 4214
= 70 376
imp 4326 89
all 4327
imp 4328 89
= 3445 4231
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4336 4173
imp 4329 4337
= 270 1094
imp 4339 89
all 4340
imp 4341 89
+ 122 2228
+ 17 2115
= 4343 4344
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4351 251
imp 4342 4352
all 4353
spec 723 137 1296
spec 4354 17 4355
spec 4338 122 4356
mp 729 4357 1054
+ 137 379
= 4216 4359
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
+ 376 1123
= 4367 4231
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
+ 17 1123
+ 376 1125
= 4375 4376
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4374 4383
+ 17 2228
= 4385 3465
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4351 4392
all 4393
spec 263 137 1054
spec 4394 122 4395
spec 4384 17 4396
mp 4366 4397 1054
mp 3442 4358 4398
mp 4324 4325 4399
mp 1048 4317 4400
mp 667 4262 1054
mp 4151 4401 4402
mp 4301 4302 4403
mp 671 4294 4404
mp 729 4405 1054
intro 4406
intro 4407
gen 4408
mp 740 4273 4409
intro 4410
mp 743 4272 4411
intro 4412
intro 4413
intro 4414
gen 4415
gen 4416
gen 4417
gen 4418
mp 752 4133 4419
intro 4420
+ 137 1125
= 3445 4422
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
+ 376 2228
+ 310 2115
= 4430 4431
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
* 1094 503
+ 310 4439
= 4440 4422
imp 4441 89
all 4442
imp 4443 89
spec 4436 69 1054
* 376 69
+ 137 4446
+ 122 1773
= 4447 4448
spec 4442 70 1054
= 4440 1
* 1572 5
+ 137 4452
* 1578 17
+ 310 4454
= 4455 1
+ 310 1572
= 4457 1
= 378 1
+ 122 1587
* 1578 5
+ 137 4461
= 4462 1
* 1 1755
+ 4464 122
* 1094 158
+ 137 4466
= 1 4467
= 4467 1
+ 122 4464
+ 1 137
= 138 4471
spec 15 122 1054
spec 4472 4464 4473
= 4467 138
= 4466 1
* 376 1303
* 1094 1738
= 4478 1
* 1 1572
* 5 1578
= 4481 59
spec 2199 17 2200
refl 4480
law 4484
subst 4482 1572 1755 4483 4485
* 1746 17
* 2173 1
* 5 1125
= 4488 4489
spec 85 376 2946
spec 4490 17 4491
* 379 17
* 1123 122
= 4494 2803
spec 2199 1 2200
refl 4493
law 4497
subst 4495 379 1746 4496 4498
= 1 4494
spec 2232 1 2233
spec 1777 17 4501
subst 4500 4493 4477 4502 4498
subst 4479 4493 4487 4499 4503
subst 4479 4487 4480 4492 4504
subst 4479 4480 4464 4486 4505
= 4466 1125
refl 1773
law 4508
subst 4507 70 1303 2964 4509
subst 4476 4477 4464 4506 4510
refl 4448
law 4512
subst 4475 1773 4464 4511 4513
subst 4469 4470 4465 4474 4514
subst 4468 4448 4465 4515 4513
= 4462 138
= 4461 1
* 122 1094
* 4519 5
= 4520 1
* 17 1746
* 122 2173
= 4523 1
* 1303 376
spec 2975 376 2976
* 70 376
* 158 1094
= 4528 2183
refl 4527
law 4530
subst 4529 70 1303 2964 4531
= 1 4528
spec 1761 376 2984
subst 4533 4527 4522 4534 4531
subst 4524 4527 4525 4532 4535
subst 4524 4525 4464 4526 4536
* 122 1123
= 4538 270
refl 1757
law 4540
subst 4539 379 1746 4496 4541
* 4519 1
* 122 1125
= 4543 4544
spec 2129 376 2130
spec 4545 1 4546
subst 4521 1757 4522 4542 4547
subst 4521 4522 4464 4537 4548
= 4461 64
refl 1587
law 4551
subst 4550 1572 1755 4483 4552
subst 4518 1756 4464 4549 4553
refl 4460
law 4555
subst 4517 1587 4464 4554 4556
subst 4463 4470 4465 4474 4557
subst 4463 4465 4448 4516 4558
+ 137 64
= 378 4560
= 1 1578
refl 1572
law 4563
subst 4562 1572 310 1054 4564
refl 324
law 4566
subst 4561 310 1572 4565 4567
subst 4459 4460 4448 4559 4568
subst 4458 324 4448 4569 1054
+ 310 1303
= 4455 4571
refl 4453
law 4573
subst 4572 1572 310 1054 4574
subst 4456 323 4448 4570 4575
* 5 1755
+ 4577 137
= 1 4455
+ 137 4577
+ 310 1
+ 1 310
= 4581 4582
spec 15 137 1054
spec 4583 4577 4584
= 4455 4581
= 4454 1
* 1755 5
* 4519 17
= 4589 1
* 17 1918
* 122 1942
= 4592 1
* 2477 376
= 2968 2989
spec 1762 17 1763
spec 4595 376 4596
* 69 376
* 503 1094
= 4599 2183
spec 2962 5 2963
refl 4598
law 4602
subst 4600 69 2477 4601 4603
= 1 4599
= 843 2925
spec 2129 5 2130
spec 4606 376 4607
subst 4605 4598 4591 4608 4603
subst 4593 4598 4594 4604 4609
subst 4593 4594 4577 4597 4610
* 17 377
* 122 2088
= 4613 270
refl 4612
law 4615
subst 4614 377 1918 2201 4616
spec 4545 5 4546
subst 4590 4612 4591 4617 4618
subst 4590 4591 4577 4611 4619
= 4454 1303
refl 4452
law 4622
subst 4621 1572 1755 4483 4623
subst 4587 4588 4577 4620 4624
subst 4586 4452 4577 4625 4574
subst 4456 4580 4578 4585 4626
subst 4579 4453 4578 4627 4574
= 4440 4581
= 4439 1
* 376 2477
* 1094 889
= 4632 1
* 5 1572
* 17 1578
= 4635 70
refl 4634
law 4637
subst 4636 1572 1755 4483 4638
* 1918 17
spec 2215 17 2216
* 377 17
* 2088 122
= 4643 2803
refl 4642
law 4645
subst 4644 377 1918 2201 4646
= 1 4643
spec 2227 17 2234
subst 4648 4642 4631 4649 4646
subst 4633 4642 4640 4647 4650
subst 4633 4640 4634 4641 4651
subst 4633 4634 4577 4639 4652
= 4439 1125
refl 4446
law 4655
subst 4654 69 2477 4601 4656
subst 4630 4631 4577 4653 4657
refl 4447
law 4659
subst 4629 4446 4577 4658 4660
subst 4451 4580 4578 4585 4661
subst 4451 4578 4453 4628 4662
subst 4451 4453 4448 4576 4663
mp 4449 4450 4664
intro 4665
mp 4444 4445 4666
intro 4667
mp 4438 1054 4668
intro 4669
gen 4670
mp 327 1054 4671
intro 4672
dne 4673
mp 4429 1054 4674
intro 4675
gen 4676
mp 330 1054 4677
intro 4678
dne 4679
mp 387 1054 4680
intro 4681
gen 4682
mp 718 1054 4683
intro 4684
dne 4685
intro 4686
intro 4687
gen 4688
gen 4689
gen 4690
gen 4691
mp 725 4421 4692
intro 4693
= 4216 380
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
= 4367 4422
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
+ 1094 2228
= 4709 4431
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
+ 1928 2141
* 1962 1
+ 376 4718
= 4717 4719
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
* 1928 143
+ 1094 4727
= 4728 4431
imp 4729 89
all 4730
imp 4731 89
spec 4724 145 1054
* 1094 145
+ 376 4734
* 1094 25
+ 137 4736
= 4735 4737
spec 4730 25 1054
= 4728 1
+ 376 1578
+ 4741 1123
* 1928 137
+ 1094 4743
+ 4744 2181
= 4745 1
+ 310 2088
+ 4747 1123
+ 376 2096
+ 4749 2181
= 4750 1
+ 3445 2088
+ 376 2181
+ 4753 2096
= 4754 1
+ 4422 2088
+ 310 2228
+ 4757 2096
= 4758 1
+ 1942 137
+ 2183 4760
* 1928 145
+ 310 4762
= 1 4763
= 4763 1
+ 2183 1942
+ 137 4766
* 5 1928
+ 4768 2107
+ 310 4769
= 4770 1
+ 137 1942
+ 2183 4772
+ 310 2107
+ 4768 4774
+ 4768 1
= 4775 4776
spec 4583 1942 4584
refl 4773
law 4779
subst 4777 4772 4760 4778 4780
+ 310 4776
+ 4768 4581
= 4782 4783
+ 376 8
+ 376 1
+ 5 4786
= 4785 4787
all 4788
spec 34 137 1054
spec 4789 2183 4790
spec 4784 1942 4791
subst 4771 4773 4761 4781 4792
= 4763 4581
= 4762 1
* 1094 42
+ 5 122
* 1928 4797
= 4798 1
+ 1125 2088
+ 2228 2096
= 4801 1
+ 2183 2088
+ 4768 2096
= 4804 4776
refl 4803
law 4806
subst 4805 2088 1942 2134 4807
+ 1 2096
= 4801 4809
spec 2117 1 2118
refl 4800
law 4812
subst 4810 1125 2183 4811 4813
subst 4802 4803 4766 4808 4814
* 1928 8
+ 2228 2115
= 4816 4817
* 1962 8
+ 2141 4718
= 4819 4820
all 4821
spec 74 1094 1054
spec 4822 1 4823
spec 4818 17 4824
subst 4799 4800 4766 4815 4825
= 4762 2115
+ 1 122
= 123 4828
spec 15 17 1054
spec 4829 1 4830
refl 4736
law 4832
subst 4827 25 42 4831 4833
subst 4795 4796 4766 4826 4834
refl 4737
law 4836
subst 4794 4736 4766 4835 4837
subst 4765 4767 4761 4793 4838
subst 4764 4737 4761 4839 4837
+ 2183 137
+ 4841 1942
+ 4768 310
+ 4843 2107
= 4844 1
+ 4843 1
= 4846 4783
+ 2007 5
+ 4848 1
+ 2007 8
= 4849 4850
all 4851
spec 23 2183 1054
spec 4852 137 4853
spec 4847 1942 4854
subst 4845 4773 4761 4781 4855
+ 4841 2088
+ 4843 2096
= 4858 4846
refl 4857
law 4860
subst 4859 2088 1942 2134 4861
= 4758 4809
= 4757 1
+ 137 2183
spec 4583 2183 4584
= 4757 4581
refl 4422
law 4868
subst 4867 1125 2183 4811 4869
subst 4864 4865 4841 4866 4870
refl 4756
law 4872
subst 4863 4422 4841 4871 4873
subst 4759 4857 4842 4862 4874
subst 4759 4842 4761 4856 4875
subst 4759 4761 4737 4840 4876
= 4754 4809
refl 4752
law 4879
subst 4878 3445 4422 1054 4880
subst 4755 4756 4737 4877 4881
+ 1942 310
+ 2173 4883
= 1 4754
+ 2173 310
+ 4886 1942
+ 1976 376
+ 4888 2107
= 4889 1
+ 310 1942
+ 2173 4891
+ 376 2107
+ 1976 4893
+ 1976 1
= 4894 4895
+ 1 376
= 4786 4897
spec 15 310 1054
spec 4898 1942 4899
refl 4892
law 4901
subst 4896 4891 4883 4900 4902
+ 4888 1
+ 1976 4786
= 4904 4905
* 122 1962
+ 4907 5
+ 4908 1
+ 4907 8
= 4909 4910
all 4911
spec 23 2173 1054
spec 4912 310 4913
spec 4906 1942 4914
subst 4890 4892 4884 4903 4915
+ 4886 2088
+ 4888 2096
= 4918 4904
refl 4917
law 4920
subst 4919 2088 1942 2134 4921
= 4753 1
+ 310 2173
spec 4898 2173 4899
= 4753 4786
refl 3445
law 4927
subst 4926 1123 2173 2185 4928
subst 4923 4924 4886 4925 4929
subst 4878 3445 4886 4930 4880
subst 4755 4917 4887 4922 4931
subst 4755 4887 4884 4916 4932
subst 4885 4752 4884 4933 4880
+ 4883 2173
+ 2107 376
+ 4936 1976
= 4937 1
+ 1942 4886
+ 2107 4895
+ 2107 1
+ 1976 4941
= 4940 4942
* 137 1962
+ 4944 8
+ 4944 1
+ 5 4946
= 4945 4947
all 4948
spec 34 1942 1054
spec 4949 2173 4950
spec 4943 310 4951
+ 1942 4924
+ 376 1976
+ 2107 4954
= 4955 4941
refl 4953
law 4957
subst 4956 4924 4886 4925 4958
+ 4936 1
+ 2107 4786
= 4960 4961
+ 4944 5
+ 4963 1
= 4964 4945
all 4965
spec 23 1942 1054
spec 4966 310 4967
spec 4962 2173 4968
subst 4938 4953 4939 4959 4969
subst 4938 4939 4884 4952 4970
+ 4883 1123
+ 4936 2181
= 4973 4960
refl 4972
law 4975
subst 4974 1123 2173 2185 4976
+ 1 2181
= 4750 4978
= 4749 1
= 4749 4786
refl 4747
law 4982
subst 4981 2088 1942 2134 4983
subst 4980 4891 4883 4900 4984
refl 4748
law 4986
subst 4979 4747 4883 4985 4987
subst 4751 4972 4935 4977 4988
subst 4751 4935 4884 4971 4989
subst 4751 4884 4752 4934 4990
subst 4751 4752 4737 4882 4991
= 4745 4978
refl 4742
law 4994
subst 4993 4741 4747 1054 4995
subst 4746 4748 4737 4992 4996
+ 4519 376
+ 2173 4998
= 1 4745
+ 4998 2173
* 137 1928
+ 5002 1094
+ 5003 1976
= 5004 1
+ 2173 376
+ 4519 5006
+ 5002 4895
+ 5002 1
+ 1976 5009
= 5008 5010
* 310 1962
+ 5012 8
+ 5012 1
+ 5 5014
= 5013 5015
all 5016
spec 34 4519 1054
spec 5017 2173 5018
spec 5011 376 5019
+ 376 2173
+ 4519 5021
+ 1094 1976
+ 5002 5023
= 5024 5009
+ 1094 1
+ 1 1094
= 5026 5027
spec 15 376 1054
spec 5028 2173 5029
refl 5022
law 5031
subst 5025 5021 5006 5030 5032
+ 5003 1
+ 5002 5026
= 5034 5035
+ 5012 5
+ 5037 1
= 5038 5013
all 5039
spec 23 4519 1054
spec 5040 376 5041
spec 5036 2173 5042
subst 5005 5022 5007 5033 5043
subst 5005 5007 4999 5020 5044
+ 4998 1123
+ 5003 2181
= 5047 5034
refl 5046
law 5049
subst 5048 1123 2173 2185 5050
= 4744 1
+ 376 4519
spec 5028 4519 5029
= 4744 5026
spec 2117 122 2118
refl 4741
law 5057
subst 5055 1578 4519 5056 5058
subst 5052 5053 4998 5054 5059
subst 4993 4741 4998 5060 4995
subst 4746 5046 5001 5051 5061
subst 4746 5001 4999 5045 5062
subst 5000 4742 4999 5063 4995
+ 2173 4519
+ 376 5065
+ 1976 5002
+ 1094 5067
= 5068 1
+ 2173 5053
+ 1094 5002
+ 1976 5071
= 5072 4895
refl 5070
law 5074
subst 5073 5053 4998 5054 5075
+ 1094 4895
+ 1976 5026
= 5077 5078
+ 1928 8
+ 1928 1
+ 5 5081
= 5080 5082
all 5083
spec 34 376 1054
spec 5084 2173 5085
spec 5079 4519 5086
subst 5069 5070 4999 5076 5087
= 4728 5026
= 4727 1
* 1094 4797
* 1928 309
= 5092 1
+ 1123 1578
+ 2181 4743
= 5095 1
+ 2173 1578
+ 1976 4743
= 5098 4895
refl 5097
law 5100
subst 5099 1578 4519 5056 5101
+ 1 4743
= 5095 5103
refl 5094
law 5105
subst 5104 1123 2173 2185 5106
subst 5096 5097 5065 5102 5107
* 1928 25
+ 2181 2115
= 5109 5110
spec 4822 5 4823
spec 5111 122 5112
subst 5093 5094 5065 5108 5113
= 4727 2115
spec 4472 5 4473
refl 4734
law 5117
subst 5115 145 4797 5116 5118
subst 5090 5091 5065 5114 5119
refl 4735
law 5121
subst 5089 4734 5065 5120 5122
subst 4740 5066 4999 5088 5123
subst 4740 4999 4742 5064 5124
subst 4740 4742 4737 4997 5125
mp 4738 4739 5126
intro 5127
mp 4732 4733 5128
intro 5129
mp 4726 1054 5130
intro 5131
gen 5132
mp 4425 1054 5133
intro 5134
dne 5135
mp 4716 1054 5136
intro 5137
gen 5138
mp 4428 1054 5139
intro 5140
dne 5141
mp 4708 1054 5142
intro 5143
gen 5144
mp 327 1054 5145
intro 5146
dne 5147
mp 4701 1054 5148
intro 5149
gen 5150
mp 330 1054 5151
intro 5152
dne 5153
intro 5154
intro 5155
gen 5156
gen 5157
gen 5158
gen 5159
mp 715 4694 5160
intro 5161
mp 677 1054 1054
intro 5163
intro 5164
mp 679 1054 5165
intro 5166
dne 5167
mp 576 1054 1054
intro 5169
intro 5170
mp 676 5168 5171
intro 5172
dne 5173
mp 576 1054 5174
mp 679 1054 4265
intro 5176
dne 5177
mp 667 1054 5178
mp 938 1054 1054
intro 5180
intro 5181
mp 940 1552 5182
intro 5183
dne 5184
spec 937 1 5185
mp 671 5186 1054
mp 667 5187 1054
intro 5188
intro 5189
gen 5190
mp 683 5179 5191
intro 5192
mp 686 5175 5193
intro 5194
intro 5195
gen 5196
gen 5197
gen 5198
mp 693 5162 5199
intro 5200
+ 17 51
+ 5202 1
+ 5 51
= 5203 5204
imp 5205 89
all 5206
imp 5207 89
+ 137 5
+ 5209 1
= 5210 18
imp 5211 89
all 5212
imp 5213 89
= 138 17
imp 5215 89
all 5216
imp 5217 89
imp 5214 5218
all 5219
spec 176 5 1054
spec 5220 1 5221
spec 174 51 5222
= 179 5204
imp 5224 89
all 5225
imp 5226 89
= 5203 178
imp 5228 89
all 5229
imp 5230 89
+ 122 51
+ 5232 1
= 5233 458
imp 5234 89
all 5235
imp 5236 89
= 5233 5
imp 5238 89
all 5239
imp 5240 89
imp 3204 5241
imp 5237 5242
+ 1 51
+ 137 51
+ 5245 1
= 5246 17
imp 5247 89
all 5248
imp 5249 89
= 5246 5
imp 5251 89
all 5252
imp 5253 89
imp 118 5254
imp 5250 5255
all 5256
spec 135 5204 1054
spec 5257 6 5258
spec 5243 5244 5259
= 5204 6
= 5202 1
imp 5262 5241
spec 120 5204 1054
spec 5263 6 5264
+ 51 5
= 1 178
= 178 1
spec 3716 51 3717
= 1 5202
+ 5 0
s 5271
+ 17 0
s 5273
= 5274 203
add0 5
law 5276
refl 5272
law 5278
subst 5275 5271 5 5277 5279
addS 5 0
law 5281
subst 5262 5272 6 5280 5282
refl 5204
law 5284
subst 5270 5204 6 5283 5285
subst 5268 5204 5266 5269 5286
refl 6
law 5288
subst 5267 6 5266 5287 5289
subst 5262 5266 6 5290 5269
mp 5261 5265 5291
mp 5231 5260 5292
= 7 5204
imp 5294 89
all 5295
imp 5296 89
= 459 178
imp 5298 89
all 5299
imp 5300 89
imp 196 3204
imp 5301 5302
= 437 17
imp 5304 89
all 5305
imp 5306 89
= 437 5
imp 5308 89
all 5309
imp 5310 89
imp 118 5311
imp 5307 5312
all 5313
spec 135 6 1054
spec 5314 203 5315
spec 5303 5244 5316
mp 183 5317 1054
= 203 5244
= 6 1
imp 5320 196
spec 120 203 1054
spec 5321 5244 5322
= 1 5204
spec 15 1 1054
spec 14 51 5325
refl 5244
law 5327
subst 5324 5244 422 5326 5328
= 5204 1
s 1491
= 5272 203
add0 1
law 5333
refl 5331
law 5335
subst 5332 1491 1 5334 5336
addS 1 0
law 5338
subst 5330 5331 203 5337 5339
subst 5324 5244 203 5340 5328
subst 5320 5244 422 5326 5341
subst 5320 422 5244 5329 5342
mp 5319 5323 5343
mp 5297 5318 5344
mp 5227 5293 5345
mp 5208 5223 5346
intro 5347
gen 5348
gen 5349
mp 663 5201 5350
intro 5351
imp 632 89
all 5353
imp 5354 89
imp 3640 89
all 5356
imp 5357 89
spec 5356 1 1054
imp 508 3640
imp 478 3668
all 5361
imp 3762 3695
all 5363
all 5364
spec 636 122 1054
spec 5365 17 5366
spec 5362 5 5367
spec 5360 1 5368
mp 543 5369 1054
mp 632 5359 5370
intro 5371
mp 5358 1054 5372
intro 5373
gen 5374
mp 611 1054 5375
intro 5376
dne 5377
mp 5355 1054 5378
intro 5379
gen 5380
mp 614 4054 5381
intro 5382
dne 5383
mp 658 1054 5384
intro 5385
= 5 5
imp 201 5387
+ 59 17
= 5389 17
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
imp 196 5394
imp 5395 89
imp 426 5396
imp 5397 89
imp 5388 5398
imp 5399 89
spec 656 5 1054
intro 2806
mp 5388 1054 5402
mp 5397 5403 4120
intro 5404
mp 5400 5401 5405
intro 5406
mp 658 1054 5407
intro 5408
mp 202 5386 5409
intro 5410
dne 5411
gen 5412
gen 5413
mp 660 5352 5414
intro 5415
spec 4112 17 4113
= 422 178
imp 5418 89
all 5419
imp 5420 89
imp 196 426
imp 5421 5422
imp 118 426
imp 643 5424
all 5425
spec 135 51 1054
spec 5426 203 5427
spec 5423 17 5428
imp 112 590
spec 185 0 1054
spec 5430 1 5431
mp 112 5432 4048
mp 590 5429 5433
mp 542 1054 3238
intro 5435
dne 5436
mp 538 5434 5437
mp 498 5417 5438
refl 17
law 5440
subst 619 17 0 1054 5441
mp 3217 5439 5442
intro 5443
dne 5444
intro 5445
mp 620 1054 5446
mp 538 1054 5437
spec 623 5 1054
mp 542 1054 3777
intro 5450
dne 5451
mp 540 5449 5452
intro 5453
mp 625 5448 5454
intro 5455
intro 5456
mp 629 5447 5457
intro 5458
intro 5459
gen 5460
gen 5461
gen 5462
gen 5463
mp 637 5416 5464
intro 5465
spec 427 1 1054
mp 426 5467 1054
imp 524 89
all 5469
imp 5470 89
imp 3557 89
all 5472
imp 5473 89
subst 638 5 203 1054 2806
= 7 178
imp 5476 89
all 5477
imp 5478 89
* 178 1
+ 5480 5
= 5481 137
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
imp 5479 5486
imp 5487 89
imp 5488 89
all 5489
spec 608 1 1054
spec 607 17 5491
* 458 5
+ 5493 1
= 5494 310
imp 5495 89
imp 3184 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
= 7 438
imp 5505 89
all 5506
imp 5507 89
+ 443 1
= 5509 376
imp 5510 89
imp 5508 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
spec 5517 1 1054
= 179 458
imp 5521 89
all 5522
imp 5523 89
imp 5524 5483
imp 5525 89
spec 5499 5 1054
mp 5524 1054 1054
mp 5482 5528 1054
intro 5529
mp 5526 5527 5530
intro 5531
mp 5501 5520 5532
intro 5533
mp 5519 1054 5534
intro 5535
gen 5536
mp 5484 1054 5537
intro 5538
dne 5539
intro 5540
mp 5485 1054 1054
intro 5542
intro 5543
mp 5487 1054 5544
intro 5545
dne 5546
mp 5485 5541 5547
intro 5548
mp 5479 1054 1054
intro 5550
intro 5551
mp 5487 1054 5552
intro 5553
dne 5554
mp 5479 5549 5555
intro 5556
mp 5488 5557 1054
mp 5504 1054 5558
intro 5559
gen 5560
mp 5490 5492 5561
intro 5562
dne 5563
subst 5474 203 5 5475 5564
mp 5471 1054 5565
intro 5566
gen 5567
mp 206 5468 5568
intro 5569
dne 5570
intro 5571
gen 5572
gen 5573
mp 618 5466 5574
intro 5575
= 597 178
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
imp 595 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 607 5586
all 5587
= 5481 0
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
imp 5479 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
ind 607
+ 58 0
= 5600 0
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
imp 590 5605
imp 5606 89
spec 5596 0 1054
spec 590 1 1054
mp 590 1054 5609
* 203 0
+ 5611 0
= 5612 0
spec 5602 0 1054
* 6 0
+ 5615 0
= 5616 1
mul0 203
law 5618
add0 5611
law 5620
subst 5617 5611 0 5619 5621
mp 5613 5614 5622
intro 5623
mp 5604 5610 5624
intro 5625
mp 5607 5608 5626
intro 5627
mp 5598 5599 5628
+ 446 5
= 5630 458
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
imp 3184 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
mp 601 1054 1054
intro 5641
intro 5642
mp 603 1054 5643
intro 5644
dne 5645
* 438 1
+ 5647 5
= 5648 436
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
imp 5508 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
= 6 458
imp 5659 89
s 178
+ 5661 1
= 5662 436
imp 5663 89
all 5664
imp 5665 89
+ 446 178
= 5667 458
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 5666 5672
imp 5673 89
spec 5656 6 1054
= 179 436
imp 5676 89
all 5677
imp 5678 89
imp 5268 89
s 458
+ 5681 1
= 5682 5
imp 5683 89
all 5684
imp 5685 89
imp 5680 5686
imp 3204 5687
spec 220 6 1054
spec 5688 458 5689
mp 5679 5690 1054
mp 5660 5691 1054
mp 5666 1054 5692
+ 596 6
= 5694 178
spec 5669 1 1054
+ 443 178
= 5697 1
s 597
+ 443 17
s 5700
= 5701 203
refl 5699
law 5703
subst 5702 597 17 1054 5704
addS 596 5
law 5706
subst 5698 5699 178 5705 5707
mp 5695 5696 5708
intro 5709
mp 5671 5693 5710
intro 5711
mp 5674 5675 5712
intro 5713
mp 5658 1054 5714
intro 5715
= 422 436
imp 5717 89
all 5718
imp 5719 89
+ 446 0
= 5721 458
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
imp 5720 5726
imp 5727 89
spec 5656 0 1054
spec 590 122 1054
mp 5720 1054 5730
* 458 203
+ 5732 0
= 5733 178
spec 5723 203 1054
* 436 6
+ 5736 0
= 5737 1
+ 596 458
+ 443 436
= 5740 1
+ 64 1
+ 64 178
= 5742 5743
= 1 436
subst 5267 6 458 1054 5289
refl 458
law 5747
subst 5745 458 6 5746 5748
+ 58 6
refl 5750
law 5751
subst 5744 6 458 5749 5752
subst 5741 5694 178 5708 5753
mulS 458 1
law 5755
add0 5732
law 5757
subst 5738 5732 5739 5756 5758
subst 5738 5739 178 5754 5759
mp 5734 5735 5760
intro 5761
mp 5725 5731 5762
intro 5763
mp 5728 5729 5764
intro 5765
mp 5658 1054 5766
intro 5767
mp 5660 5716 5768
intro 5769
dne 5770
mp 5658 1054 5771
intro 5772
gen 5773
mp 600 5646 5774
intro 5775
dne 5776
intro 5777
mp 595 1054 1054
intro 5779
intro 5780
mp 603 1054 5781
intro 5782
dne 5783
mp 595 5778 5784
mp 5640 1054 5785
intro 5786
gen 5787
mp 606 1054 5788
intro 5789
dne 5790
intro 5791
gen 5792
mp 5588 5629 5793
gen 5794
mp 609 5576 5795
intro 5796
gen 5433
mp 591 5797 5798
intro 5799
mp 102 1054 2813
spec 92 1 1054
mp 92 1054 5802
intro 1054
intro 5804
gen 5805
mp 579 5803 5806
intro 5807
mp 582 5801 5808
intro 5809
gen 5810
mp 586 5800 5811
intro 5812
= 243 503
imp 5814 89
all 5815
imp 5816 89
* 122 64
= 5818 69
spec 5815 64 1054
* 137 2477
= 5821 1
* 270 5
* 241 17
= 5824 1303
refl 5823
law 5826
subst 5825 270 17 1054 5827
= 1 5824
spec 2128 5 2956
subst 5829 5823 5818 5830 5827
subst 5822 5823 69 5828 5831
mp 5819 5820 5832
intro 5833
mp 5817 1054 5834
intro 5835
gen 5836
mp 273 1054 5837
intro 5838
dne 5839
intro 5840
gen 5841
gen 5842
gen 5843
mp 572 5813 5844
intro 5845
= 156 1
= 156 243
= 474 122
imp 5849 89
imp 473 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 794 5855
imp 5856 89
imp 4056 5857
imp 5858 89
= 157 122
imp 5860 89
imp 473 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 794 5866
imp 5867 89
imp 3616 5868
imp 5869 89
imp 1623 492
+ 1387 1
= 5872 137
imp 5873 89
imp 1632 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 1628 5879
imp 5880 89
imp 5871 5881
imp 5882 89
= 1633 137
imp 5884 89
imp 1632 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
imp 1628 5890
imp 5891 89
imp 1624 5892
imp 5893 89
imp 5894 480
imp 5883 5895
imp 1651 493
+ 1572 1
= 5898 310
imp 5899 89
imp 1660 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 1656 5905
imp 5906 89
imp 5897 5907
imp 5908 89
= 1661 310
imp 5910 89
imp 1660 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 1656 5916
imp 5917 89
imp 1652 5918
imp 5919 89
imp 5920 114
imp 5909 5921
all 5922
= 504 376
imp 5924 89
imp 502 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 498 5930
imp 5931 89
imp 494 5932
imp 5933 89
= 517 376
imp 5935 89
imp 502 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 498 5941
imp 5942 89
imp 516 5943
imp 5944 89
imp 5945 114
imp 5934 5946
all 5947
all 5948
spec 533 17 1054
spec 5949 122 5950
spec 5923 5 5951
spec 5896 1 5952
mp 5870 5953 1054
+ 270 0
= 5955 17
imp 5956 89
imp 794 5957
imp 5958 89
= 3644 137
imp 5960 89
imp 1632 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
imp 1628 5966
imp 5967 89
imp 3643 5968
imp 5969 89
imp 5852 5970
imp 5887 5909
all 5972
imp 3554 5934
all 5974
all 5975
spec 547 17 1054
spec 5976 122 5977
spec 5973 1 5978
spec 5971 0 5979
= 0 122
imp 5981 89
= 2 137
imp 5983 89
all 5984
imp 5985 89
spec 3226 122 3227
spec 112 122 1054
mp 5986 5987 5988
subst 201 0 122 1054 2562
mp 788 1054 5990
intro 5991
mp 5982 5989 5992
mp 794 1054 5993
+ 241 0
= 5995 1
subst 2757 270 2803 2951 2759
+ 2803 0
add0 2803
law 5999
= 5995 1491
refl 5955
law 6002
subst 6001 270 2803 2951 6003
subst 5996 5998 2803 6000 6004
subst 5996 2803 270 5997 6005
subst 5996 270 17 1054 6006
mp 5956 5994 6007
intro 6008
mp 5959 5980 6009
mp 5859 5954 6010
refl 158
law 6012
subst 5848 5 1 6011 6013
subst 5847 270 17 1054 6014
mp 2836 1054 6015
intro 6016
* 0 17
= 6018 1
= 912 1
= 912 64
refl 122
law 6022
subst 3511 122 0 1054 6023
refl 48
law 6025
subst 6021 0 122 6024 6026
subst 6020 270 17 1054 6027
= 1 912
spec 49 1 1054
subst 6029 48 0 6030 6026
subst 6019 0 48 6031 3795
subst 6019 48 17 6028 6032
= 156 1303
subst 6034 122 0 1054 6013
subst 5847 912 17 6033 6035
mp 2836 1054 6036
intro 6037
mp 2746 6017 6038
intro 6039
dne 6040
mp 2836 1054 6041
intro 6042
gen 6043
mp 273 1054 6044
intro 6045
dne 6046
intro 6047
intro 6048
gen 6049
gen 6050
gen 6051
mp 564 5846 6052
intro 6053
mp 494 1054 5446
spec 509 1 1054
mp 543 6056 1054
intro 6057
intro 6058
mp 512 6055 6059
intro 6060
intro 6061
gen 6062
gen 6063
gen 6064
gen 6065
mp 548 6054 6066
intro 6067
mp 498 3824 3234
mp 3624 1054 1054
intro 6070
intro 6071
mp 3626 1054 6072
intro 6073
dne 6074
mp 794 6075 5993
= 122 17
imp 6077 197
= 5872 376
imp 6079 89
imp 1632 6080
imp 6081 89
= 137 122
imp 6083 481
imp 6084 89
imp 6082 6085
imp 3864 6086
spec 3893 17 3949
spec 6087 1 6088
mp 3855 6089 1054
mp 3620 6090 1054
mp 6077 1054 1054
intro 6092
intro 6093
mp 6078 6091 6094
intro 6095
dne 6096
intro 6097
mp 3617 1054 1054
intro 6099
intro 6100
mp 3619 1054 6101
intro 6102
dne 6103
mp 3617 6098 6104
intro 6105
mp 473 1054 1054
intro 6107
intro 6108
mp 3619 1054 6109
intro 6110
dne 6111
mp 473 6106 6112
intro 6113
mp 3620 6114 1054
mp 6077 1054 6115
intro 6116
gen 6117
mp 3622 6076 6118
intro 6119
dne 6120
intro 6121
mp 505 6122 4007
intro 6123
mp 502 6124 4015
intro 6125
mp 508 6126 1054
mp 37 1054 6127
intro 6128
gen 6129
mp 510 6069 6130
intro 6131
dne 6132
mp 114 1054 6133
intro 6134
mp 516 1054 1054
intro 6136
intro 6137
mp 527 1054 6138
intro 6139
dne 6140
mp 492 6141 1054
subst 2450 1 0 6142 2493
mp 494 1054 1054
intro 6144
intro 6145
mp 514 1054 6146
intro 6147
dne 6148
mp 492 6149 1054
subst 480 0 1 6143 6150
mp 114 1054 6151
intro 6152
mp 852 6135 6153
intro 6154
dne 6155
intro 6156
intro 6157
gen 6158
gen 6159
gen 6160
gen 6161
mp 534 6068 6162
intro 6163
spec 427 137 1054
= 422 458
imp 6166 89
all 6167
imp 6168 89
imp 5311 426
imp 5720 6170
spec 5426 178 5427
spec 6171 137 6172
spec 5430 17 5431
mp 3222 6174 3229
mp 6169 6173 6175
intro 3962
intro 6177
mp 468 1054 6178
intro 6179
dne 6180
mp 463 6176 6181
mp 1628 6165 6182
= 137 17
imp 479 89
imp 6184 6185
imp 6186 89
= 437 6
imp 6188 89
all 6189
imp 6190 89
* 203 137
+ 6192 122
= 6193 376
imp 6194 89
imp 6191 6195
imp 6196 89
* 203 17
+ 6198 5
= 6199 376
imp 6200 89
imp 183 6201
imp 6202 89
= 123 310
imp 6204 89
all 6205
imp 6206 89
= 4581 122
imp 6208 89
all 6209
imp 6210 89
= 4786 5
imp 6212 89
all 6213
imp 6214 89
= 8 376
imp 6216 89
all 6217
imp 6218 89
= 310 1
imp 6219 6220
imp 6215 6221
spec 224 137 1054
spec 6222 17 6223
* 6 122
+ 6225 17
= 6226 1094
+ 58 137
= 6228 1094
imp 6229 3167
imp 6227 6230
imp 5301 6231
= 437 458
imp 6233 89
all 6234
imp 6235 89
* 178 5
+ 6237 122
= 6238 1928
+ 5480 310
= 6240 1928
imp 6241 214
imp 6239 6242
imp 6236 6243
all 6244
+ 438 1
= 6246 436
imp 6247 89
all 6248
imp 6249 89
+ 5493 137
= 6251 1962
+ 596 17
= 6253 1962
imp 6254 214
imp 6252 6255
imp 6250 6256
all 6257
all 6258
= 444 1993
= 447 1993
imp 6261 214
imp 6260 6262
imp 442 6263
all 6264
all 6265
all 6266
= 444 2021
= 447 2021
imp 6269 214
imp 6268 6270
imp 442 6271
all 6272
all 6273
all 6274
all 6275
spec 456 376 1054
spec 6276 1 6277
spec 6267 5 6278
spec 6259 122 6279
spec 6245 17 6280
spec 6232 137 6281
mp 183 6282 1054
mp 6200 6283 1054
mp 6194 6284 1054
mp 6211 6224 6285
= 6246 178
imp 6287 89
all 6288
imp 6289 89
* 6 310
+ 6291 137
= 6292 1094
+ 58 17
= 6294 1094
imp 6295 6219
imp 6293 6296
imp 6290 6297
s 376
+ 6299 1
= 6300 458
imp 6301 89
all 6302
imp 6303 89
+ 6237 310
= 6305 1928
+ 5480 122
= 6307 1928
imp 6308 214
imp 6306 6309
imp 6304 6310
all 6311
s 1094
+ 6313 1
= 6314 436
imp 6315 89
all 6316
imp 6317 89
+ 5493 376
= 6319 1962
imp 6320 6255
imp 6318 6321
all 6322
all 6323
spec 6267 122 6278
spec 6324 5 6325
spec 6312 137 6326
spec 6298 17 6327
mp 6191 6328 1054
mp 6194 6329 1054
mp 6200 6330 1054
mp 6207 6286 6331
mp 6184 1054 6332
+ 6192 5
= 6193 6334
= 4471 42
imp 6336 6184
= 4582 13
imp 6338 3887
all 6339
spec 46 122 1054
spec 6340 5 6341
spec 6337 6192 6342
= 6292 1
= 1094 1
= 6226 6294
refl 137
law 6347
subst 3656 137 17 6332 6348
refl 6199
law 6350
subst 6346 17 137 6349 6351
= 1 6226
subst 6353 6199 376 1054 6351
subst 6345 6199 6334 6352 6354
subst 6344 376 6334 6355 1054
mp 6335 6343 6356
mp 479 6333 6357
intro 6358
intro 6359
mp 6200 1054 1054
intro 6361
intro 6362
mp 6202 1054 6363
intro 6364
dne 6365
mp 6200 6360 6366
intro 6367
mp 183 1054 1054
intro 6369
intro 6370
mp 6202 1054 6371
intro 6372
dne 6373
mp 183 6368 6374
intro 6375
+ 2803 17
= 6377 1094
imp 6378 89
imp 3204 6379
imp 6380 89
subst 6381 310 203 1054 1054
mp 6203 6376 6382
intro 6383
mp 6194 1054 1054
intro 6385
intro 6386
mp 6196 1054 6387
intro 6388
dne 6389
mp 6194 6384 6390
intro 6391
mp 6191 1054 1054
intro 6393
intro 6394
mp 6196 1054 6395
intro 6396
dne 6397
mp 6191 6392 6398
intro 6399
= 6246 5
imp 6401 89
all 6402
imp 6403 89
+ 1848 137
= 6405 1094
imp 6406 89
imp 6404 6407
imp 6408 89
subst 6409 310 203 1054 1054
mp 6197 6400 6410
mp 6187 1054 6411
intro 6412
gen 6413
mp 2066 6183 6414
intro 6415
dne 6416
intro 6417
intro 6418
gen 6419
gen 6420
gen 6421
gen 6422
gen 6423
gen 6424
mp 491 6164 6425
intro 6426
* 438 17
+ 6428 137
s 6429
+ 6430 1
= 6431 6429
imp 6432 89
all 6433
imp 6434 89
spec 191 444 1054
* 438 5
+ 6437 122
+ 6438 1
= 6439 6429
imp 6440 89
all 6441
imp 6442 89
= 6431 6438
imp 6444 89
all 6445
imp 6446 89
* 6299 122
+ 6448 310
s 6449
+ 6450 1
* 6299 17
+ 6452 137
= 6451 6453
imp 6454 89
all 6455
imp 6456 89
+ 6453 1
= 6458 5
imp 6459 89
all 6460
imp 6461 89
= 6451 5
imp 6463 89
all 6464
imp 6465 89
imp 6462 6466
imp 6457 6467
* 6313 137
+ 6469 376
s 6470
+ 6471 1
= 6472 17
imp 6473 89
all 6474
imp 6475 89
= 6472 5
imp 6477 89
all 6478
imp 6479 89
imp 118 6480
imp 6476 6481
all 6482
s 444
spec 135 6484 1054
spec 6483 447 6485
spec 6468 444 6486
+ 6428 438
+ 6488 1
= 6489 6438
imp 6490 89
all 6491
imp 6492 89
= 6431 6488
imp 6494 89
all 6495
imp 6496 89
+ 6448 6299
= 6451 6498
imp 6499 89
all 6500
imp 6501 89
+ 6498 1
= 6503 5
imp 6504 89
all 6505
imp 6506 89
imp 6507 6466
imp 6502 6508
spec 6483 5740 6485
spec 6509 447 6510
+ 6428 436
+ 6512 1
= 6513 6488
imp 6514 89
all 6515
imp 6516 89
= 6431 6512
imp 6518 89
all 6519
imp 6520 89
+ 6448 438
= 6451 6522
imp 6523 89
all 6524
imp 6525 89
+ 6522 1
= 6527 5
imp 6528 89
all 6529
imp 6530 89
imp 6531 6466
imp 6526 6532
+ 443 458
spec 6483 6534 6485
spec 6533 5740 6535
= 6484 6534
= 6430 1
imp 6538 6466
spec 120 6484 1054
spec 6539 6534 6540
= 1 6512
addS 443 122
law 6543
refl 6534
law 6545
subst 6542 6534 6484 6544 6546
mp 6537 6541 6547
mp 6521 6536 6548
+ 6428 1
= 6550 6428
imp 6551 89
all 6552
imp 6553 89
+ 6448 1
= 6555 6448
imp 6556 89
all 6557
imp 6558 89
+ 6448 5
= 6527 6560
imp 6561 89
all 6562
imp 6563 89
imp 6404 6564
imp 6559 6565
+ 6469 1
= 6567 6469
imp 6568 89
all 6569
imp 6570 89
+ 6469 17
+ 6572 1
+ 6469 5
= 6573 6574
imp 6575 89
all 6576
imp 6577 89
imp 118 6578
imp 6571 6579
all 6580
s 1928
* 6582 310
+ 6583 1
= 6584 122
imp 6585 89
all 6586
imp 6587 89
+ 6583 17
+ 6589 1
= 6590 145
imp 6591 89
all 6592
imp 6593 89
imp 118 6594
imp 6588 6595
all 6596
all 6597
spec 154 443 1054
spec 6598 443 6599
spec 6581 458 6600
spec 6566 436 6601
spec 107 443 1054
mp 6554 6602 6603
mp 442 6604 1054
mp 6517 6549 6605
mp 6497 6511 6606
+ 6437 1
= 6608 6438
imp 6609 89
all 6610
imp 6611 89
= 6489 6437
imp 6613 89
all 6614
imp 6615 89
= 6503 6452
imp 6617 89
all 6618
imp 6619 89
+ 6452 1
= 6621 5
imp 6622 89
all 6623
imp 6624 89
imp 6625 6507
imp 6620 6626
+ 6469 6313
+ 6628 1
= 6629 17
imp 6630 89
all 6631
imp 6632 89
= 6629 5
imp 6634 89
all 6635
imp 6636 89
imp 118 6637
imp 6633 6638
all 6639
spec 135 5740 1054
spec 6640 446 6641
spec 6627 447 6642
* 438 178
+ 6644 1
= 6645 6437
imp 6646 89
all 6647
imp 6648 89
= 6489 6644
imp 6650 89
all 6651
imp 6652 89
* 6299 458
= 6503 6654
imp 6655 89
all 6656
imp 6657 89
+ 6654 1
= 6659 5
imp 6660 89
all 6661
imp 6662 89
imp 6663 6507
imp 6658 6664
spec 6640 5736 6641
spec 6665 446 6666
= 5740 5736
= 6488 1
imp 6669 6507
spec 120 5740 1054
spec 6670 5736 6671
= 1 6644
mulS 436 5
law 6674
refl 5736
law 6676
subst 6673 5736 5740 6675 6677
mp 6668 6672 6678
mp 6653 6667 6679
= 6246 438
imp 6681 89
all 6682
imp 6683 89
= 6300 6299
imp 6685 89
all 6686
imp 6687 89
* 6299 5
= 6659 6689
imp 6690 89
all 6691
imp 6692 89
imp 3204 6693
imp 6688 6694
= 6314 6313
imp 6696 89
all 6697
imp 6698 89
* 6313 17
+ 6700 1
* 6313 5
= 6701 6702
imp 6703 89
all 6704
imp 6705 89
imp 118 6706
imp 6699 6707
all 6708
+ 6582 1
= 6710 122
imp 6711 89
all 6712
imp 6713 89
* 6582 17
+ 6715 1
= 6716 158
imp 6717 89
all 6718
imp 6719 89
imp 118 6720
imp 6714 6721
all 6722
all 6723
spec 167 436 1054
spec 6724 436 6725
spec 6709 6 6726
spec 6695 1 6727
spec 107 436 1054
mp 6684 6728 6729
mp 196 6730 1054
mp 6649 6680 6731
mp 6616 6643 6732
= 447 447
spec 6610 17 1054
refl 447
law 6736
mp 6734 6735 6737
intro 6738
mp 6612 6733 6739
mp 6493 6607 6740
mp 6447 6487 6741
= 447 444
= 6438 1
imp 6744 6462
spec 120 447 1054
spec 6745 444 6746
= 1 6429
refl 444
law 6749
subst 6748 444 310 1054 6750
subst 6744 310 444 6751 1054
mp 6743 6747 6752
mp 6443 6742 6753
mp 6435 6436 6754
intro 6755
imp 214 89
spec 434 1 1054
spec 433 5 6758
mp 6757 6759 1054
mp 196 6756 6760
intro 6761
dne 6762
intro 6763
intro 6764
intro 6765
gen 6766
gen 6767
gen 6768
gen 6769
gen 6770
gen 6771
mp 457 6427 6772
intro 6773
imp 2450 89
spec 220 1 1054
spec 219 5 6776
imp 131 89
= 8 122
imp 6779 89
all 6780
imp 6781 89
imp 6778 6782
spec 216 5 1054
spec 6783 1 6784
mp 210 6785 1054
mp 214 6777 6786
imp 480 131
spec 120 5 1054
spec 6788 1 6789
subst 2450 1 5 1054 2493
mp 114 6790 6791
mp 118 1054 6792
intro 6793
mp 6775 6787 6794
intro 6795
gen 6796
gen 6797
mp 435 6774 6798
intro 6799
spec 208 1 1054
mp 202 6801 4118
intro 6802
gen 6803
mp 428 6800 6804
intro 6805
imp 127 89
imp 4180 783
spec 262 5 4213
spec 6808 17 6809
imp 3194 89
imp 6811 3167
spec 216 17 1054
spec 6812 5 6813
mp 6807 6814 1054
imp 4166 305
imp 305 4166
imp 6817 89
imp 6816 6818
= 123 137
+ 376 243
= 4183 6821
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6828 282
imp 282 6828
imp 6830 89
imp 6829 6831
imp 6832 89
imp 6820 6833
+ 376 311
= 6835 324
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 365
imp 365 6842
imp 6844 89
imp 6843 6845
imp 6846 89
imp 3191 6847
all 6848
imp 387 391
imp 391 387
imp 6851 89
imp 6850 6852
imp 6853 89
imp 115 6854
all 6855
all 6856
spec 374 5 1054
spec 6857 17 6858
spec 6849 122 6859
spec 6834 1 6860
mp 825 6861 1054
mp 6817 1054 1054
intro 6863
intro 6864
mp 6819 6862 6865
intro 6866
dne 6867
imp 395 282
imp 1137 6869
all 6870
imp 6871 89
imp 1562 6872
imp 6873 89
imp 6874 89
imp 1650 6875
mp 6874 1054 1054
intro 6877
intro 6878
mp 6876 1054 6879
intro 6880
dne 6881
mp 6871 1054 1054
intro 6883
intro 6884
mp 6873 6882 6885
intro 6886
dne 6887
spec 6870 1 6888
+ 310 1125
= 1124 6890
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
all 6895
imp 6896 89
imp 6897 395
imp 395 6897
imp 6899 89
imp 6898 6900
+ 376 2115
= 4757 6902
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 6909 1137
imp 1137 6909
imp 6911 89
imp 6910 6912
imp 6913 89
imp 6820 6914
+ 376 2141
+ 122 4718
= 6916 6917
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
= 2115 5
imp 6925 89
all 6926
imp 6927 89
imp 6924 6928
imp 6928 6924
imp 6930 89
imp 6929 6931
imp 6932 89
imp 3191 6933
all 6934
* 1993 5
+ 137 6936
* 1993 1
+ 122 6938
= 6937 6939
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
= 4718 5
imp 6947 89
all 6948
imp 6949 89
imp 6946 6950
imp 6950 6946
imp 6952 89
imp 6951 6953
imp 6954 89
imp 115 6955
all 6956
all 6957
spec 374 310 1054
spec 6958 17 6959
spec 6935 122 6960
spec 6915 1 6961
mp 825 6962 1054
mp 6898 1054 1054
intro 6964
intro 6965
mp 6901 6963 6966
intro 6967
dne 6968
= 4430 4344
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
= 4385 6902
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 6976 6983
+ 122 2141
+ 17 4718
= 6985 6986
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
+ 17 2141
= 6994 6917
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 6993 7001
all 7002
spec 263 310 1054
spec 7003 122 7004
spec 6984 17 7005
mp 4429 7006 1054
mp 6897 6969 7007
mp 395 6889 7008
imp 3442 391
imp 391 3442
imp 7011 89
imp 7010 7012
= 3445 4376
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 7020 395
imp 395 7020
imp 7022 89
imp 7021 7023
imp 7024 89
imp 6820 7025
= 4430 3465
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
imp 7033 1137
imp 1137 7033
imp 7035 89
imp 7034 7036
imp 7037 89
imp 3191 7038
all 7039
+ 137 2141
= 7041 6917
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 7048 6928
imp 6928 7048
imp 7050 89
imp 7049 7051
imp 7052 89
imp 115 7053
all 7054
all 7055
spec 374 137 1054
spec 7056 17 7057
spec 7040 122 7058
spec 7026 1 7059
mp 825 7060 1054
mp 7010 1054 1054
intro 7062
intro 7063
mp 7013 7061 7064
intro 7065
dne 7066
mp 3442 7067 4398
mp 391 7009 7068
mp 305 6868 7069
mp 4166 1054 7070
intro 7071
gen 7072
mp 827 6815 7073
intro 7074
dne 7075
mp 4158 6810 7076
mp 413 1054 7077
intro 7078
imp 1039 305
imp 305 1039
imp 7081 89
imp 7080 7082
imp 1063 282
imp 282 1063
imp 7085 89
imp 7084 7086
imp 7087 89
imp 139 7088
= 4581 5
imp 1102 365
imp 365 1102
imp 7092 89
imp 7091 7093
imp 7094 89
imp 7090 7095
all 7096
spec 6857 122 6858
spec 7097 17 7098
spec 7089 1 7099
mp 124 7100 1054
mp 7081 1054 1054
intro 7102
intro 7103
mp 7083 7101 7104
intro 7105
dne 7106
imp 4429 395
imp 395 4429
imp 7109 89
imp 7108 7110
imp 4438 1137
imp 1137 4438
imp 7113 89
imp 7112 7114
imp 7115 89
imp 139 7116
+ 1094 2141
= 7118 6917
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 7125 6928
imp 6928 7125
imp 7127 89
imp 7126 7128
imp 7129 89
imp 7090 7130
all 7131
spec 6958 122 6959
spec 7132 17 7133
spec 7117 1 7134
mp 124 7135 1054
mp 7108 1054 1054
intro 7137
intro 7138
mp 7111 7136 7139
intro 7140
dne 7141
mp 4429 7142 1054
mp 395 6889 7143
imp 4366 391
imp 391 4366
imp 7146 89
imp 7145 7147
= 4367 6890
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
imp 7155 395
imp 395 7155
imp 7157 89
imp 7156 7158
imp 7159 89
imp 139 7160
= 4709 3465
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 7168 1137
imp 1137 7168
imp 7170 89
imp 7169 7171
imp 7172 89
imp 7090 7173
all 7174
spec 7056 122 7057
spec 7175 17 7176
spec 7161 1 7177
mp 124 7178 1054
mp 7145 1054 1054
intro 7180
intro 7181
mp 7148 7179 7182
intro 7183
dne 7184
mp 4366 7185 1054
mp 391 7144 7186
mp 305 7107 7187
mp 1039 1054 7188
intro 7189
gen 7190
mp 126 1054 7191
intro 7192
dne 7193
mp 413 1054 7194
intro 7195
mp 6807 7079 7196
intro 7197
dne 7198
intro 7199
intro 7200
intro 7201
gen 7202
gen 7203
gen 7204
gen 7205
gen 7206
mp 421 6806 7207
intro 7208
+ 143 314
= 323 7210
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 7217 365
imp 365 7217
imp 7219 89
imp 7218 7220
+ 310 17
+ 7222 379
= 4216 7223
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 7230 391
imp 391 7230
imp 7232 89
imp 7231 7233
imp 7234 89
+ 345 1125
= 4230 7236
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
imp 7243 395
imp 395 7243
imp 7245 89
imp 7244 7246
imp 7247 89
all 7248
spec 360 122 1054
spec 7249 17 7250
spec 7235 1 7251
mp 7218 1054 1054
intro 7253
intro 7254
mp 7221 7252 7255
intro 7256
dne 7257
= 1 145
refl 25
law 7260
subst 7259 25 5 1054 7261
subst 4223 5 25 7262 1054
mp 7217 7258 7263
intro 7264
mp 366 1054 7265
mp 7219 1054 1054
intro 7267
intro 7268
mp 7221 7252 7269
intro 7270
dne 7271
mp 365 7272 1054
subst 4223 25 5 1054 7273
intro 7274
mp 367 7266 7275
intro 7276
intro 7277
gen 7278
gen 7279
gen 7280
gen 7281
mp 375 7209 7282
intro 7283
+ 0 243
= 252 7285
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
+ 17 311
+ 0 314
= 7293 7294
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 7301 365
spec 307 17 1054
spec 7302 1 7303
+ 345 241
+ 3587 243
= 7305 7306
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
+ 313 311
+ 5273 314
= 7314 7315
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
= 694 7294
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7322 7329
+ 309 377
+ 313 379
= 7331 7332
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 7339 387
all 7340
+ 309 1123
+ 313 1125
= 7342 7343
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7350 1133
all 7351
all 7352
spec 335 17 1054
spec 7353 1 7354
spec 7341 0 7355
spec 7330 5 7356
+ 137 122
+ 7358 311
= 7359 695
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
= 1 5273
refl 5271
law 7368
subst 7367 5271 5 5277 7369
= 7293 3427
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
refl 8
law 7378
imp 709 7377
= 3502 380
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 1257 7387
all 7388
spec 263 17 1054
spec 7389 5 7390
spec 7380 8 7391
mp 353 7392 1054
subst 7377 8 8 7379 7393
subst 7366 5 5271 7370 7394
mp 7313 7357 7395
mp 7292 7304 7396
intro 7397
mp 354 1054 7398
= 7305 253
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
all 7404
imp 7405 89
+ 7358 314
= 7293 7407
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
imp 7366 7414
spec 7389 8 7390
spec 7415 5 7416
+ 137 0
+ 7418 314
= 7293 7419
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 7329 7322
imp 387 7339
all 7428
imp 1133 7350
all 7430
all 7431
spec 340 17 1054
spec 7432 1 7433
spec 7429 0 7434
spec 7427 5 7435
imp 365 7301
spec 343 17 1054
spec 7437 1 7438
mp 282 7439 1054
mp 7292 7436 7440
subst 7426 8 8 7379 7441
subst 7366 5271 5 5277 7442
mp 7406 7417 7443
intro 7444
mp 355 7399 7445
intro 7446
gen 7447
gen 7448
gen 7449
mp 361 7284 7450
intro 7451
= 242 7285
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
+ 17 3583
= 7460 294
imp 7461 89
all 7462
imp 7463 89
spec 7457 0 1054
+ 5 3576
= 7466 4135
spec 7462 1 1054
= 7460 1
= 158 1
+ 0 158
= 1 7471
= 7471 1
+ 0 1303
spec 3 1303 1054
= 7471 2
refl 4135
law 7477
subst 7476 70 1303 2964 7478
subst 7473 7474 1303 7475 7479
subst 7472 4135 1303 7480 7478
subst 7470 1303 4135 7481 2964
= 1 158
refl 70
law 7484
subst 7483 70 5 1054 7485
subst 480 70 4135 7482 7486
= 7460 25
refl 7466
law 7489
subst 7488 3576 0 3592 7490
subst 7469 5271 5 5277 7491
subst 7469 5 4135 7487 7492
mp 7467 7468 7493
intro 7494
mp 7464 7465 7495
intro 7496
mp 7459 1054 7497
intro 7498
gen 7499
mp 304 1054 7500
intro 7501
dne 7502
intro 7503
gen 7504
gen 7505
mp 344 7452 7506
intro 7507
+ 122 310
+ 7509 377
+ 122 137
+ 7511 379
= 7510 7512
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
+ 137 376
+ 7520 1123
+ 137 310
+ 7522 1125
= 7521 7523
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
+ 7509 1572
= 7531 7512
imp 7532 89
all 7533
imp 7534 89
spec 7528 5 1054
spec 7533 1 1054
= 7531 1
+ 17 323
+ 122 4457
= 7540 1
+ 17 324
+ 122 378
= 7543 1
+ 1848 313
+ 7511 377
= 1 7546
= 7546 1
+ 313 1848
+ 7511 1918
= 7550 1
+ 1848 122
+ 17 7552
+ 1918 1
+ 122 7554
+ 1918 123
= 7555 7556
+ 137 8
+ 5 138
= 7558 7559
all 7560
spec 34 17 1054
spec 7561 1848 7562
spec 7557 122 7563
+ 122 1848
+ 17 7565
+ 137 1918
+ 122 7567
= 7568 123
spec 4472 1848 4473
refl 7566
law 7571
subst 7569 7565 7552 7570 7572
+ 7511 1
+ 122 138
= 7574 7575
= 5210 7558
all 7577
spec 23 17 1054
spec 7578 122 7579
spec 7576 1848 7580
subst 7551 7566 7553 7573 7581
subst 7551 7553 7545 7564 7582
= 7546 7574
refl 315
law 7585
subst 7584 314 1848 2050 7586
subst 7548 7549 7545 7583 7587
subst 7547 315 7545 7588 7586
= 7543 123
= 378 138
subst 7591 314 1848 2050 4567
subst 4459 7565 7552 7570 7592
refl 7542
law 7594
subst 7590 324 7552 7593 7595
subst 7544 7553 7545 7564 7596
subst 7544 7545 315 7589 7597
= 7540 123
refl 7539
law 7600
subst 7599 323 324 1054 7601
subst 7541 7542 315 7598 7602
+ 1753 309
= 1 7540
+ 1753 137
+ 17 7606
+ 1755 1
+ 122 7608
+ 1755 123
= 7609 7610
spec 7561 1753 7562
spec 7611 137 7612
+ 137 1753
spec 4583 1753 4584
= 4457 4581
refl 323
law 7617
subst 7616 311 1753 1768 7618
subst 4458 7614 7606 7615 7619
subst 7599 323 7606 7620 7601
subst 7541 7607 7604 7613 7621
subst 7605 7539 7604 7622 7601
+ 309 1753
+ 7509 1755
= 7625 1
+ 17 7614
+ 310 1755
+ 122 7628
= 7629 123
refl 7627
law 7631
subst 7630 7614 7606 7615 7632
+ 7509 1
+ 122 4581
= 7634 7635
spec 7578 137 7579
spec 7636 1753 7637
subst 7626 7627 7607 7633 7638
subst 7626 7607 7604 7613 7639
= 7531 7634
refl 312
law 7642
subst 7641 311 1753 1768 7643
subst 7538 7624 7604 7640 7644
subst 7538 7604 7539 7623 7645
subst 7538 7539 315 7603 7646
mp 316 7537 7647
intro 7648
mp 7535 7536 7649
intro 7650
mp 7530 1054 7651
intro 7652
gen 7653
mp 327 1054 7654
intro 7655
dne 7656
mp 7519 1054 7657
intro 7658
gen 7659
mp 330 1054 7660
intro 7661
dne 7662
intro 7663
gen 7664
gen 7665
gen 7666
gen 7667
mp 341 7508 7668
intro 7669
= 4457 4359
imp 7671 89
all 7672
imp 7673 89
spec 7153 5 1054
spec 7672 1 1054
= 7539 7542
+ 1 4457
+ 1 378
= 7678 7679
= 4457 378
imp 7680 7681
+ 1 4741
= 7683 13
= 4741 5
imp 7684 7685
all 7686
spec 46 323 1054
spec 7687 324 7688
spec 7682 17 7689
= 1 7543
subst 7691 7542 7545 7597 7595
subst 7548 7545 7542 7692 7588
subst 7538 315 7542 7693 1054
= 1 7531
subst 7695 312 7604 7645 7643
subst 7541 7604 312 7696 7622
subst 7541 312 7542 7694 7697
mp 7677 7690 7698
mp 325 7676 7699
intro 7700
mp 7674 7675 7701
intro 7702
mp 7155 1054 7703
intro 7704
gen 7705
mp 318 1054 7706
intro 7707
dne 7708
mp 4366 1054 7709
intro 7710
gen 7711
mp 321 1054 7712
intro 7713
dne 7714
intro 7715
gen 7716
gen 7717
gen 7718
gen 7719
mp 336 7670 7720
intro 7721
+ 122 156
= 243 7723
imp 7724 89
all 7725
imp 7726 89
= 243 156
imp 7728 89
all 7729
imp 7730 89
= 314 5209
imp 7732 89
all 7733
imp 7734 89
= 314 137
imp 7736 89
all 7737
imp 7738 89
imp 7735 7739
imp 391 7740
= 379 18
imp 7742 89
all 7743
imp 7744 89
imp 7745 1650
imp 395 7746
all 7747
spec 291 122 1054
spec 7748 17 7749
spec 7741 158 7750
= 158 158
spec 7729 5 1054
mp 7752 7753 6013
intro 7754
mp 7731 7751 7755
= 270 293
spec 7725 1 1054
= 241 1
= 1 7723
refl 293
law 7761
subst 7760 293 294 1054 7762
+ 0 241
= 1 7764
= 7764 1
+ 0 2803
spec 3 2803 1054
= 7764 2
refl 294
law 7770
subst 7769 270 2803 2951 7771
subst 7766 7767 2803 7768 7772
subst 7765 294 2803 7773 7771
subst 7759 2803 294 7774 2951
subst 7759 294 293 7763 7775
mp 7757 7758 7776
intro 7777
mp 7727 7756 7778
mp 719 1054 7779
intro 7780
gen 7781
mp 297 1054 7782
intro 7783
dne 7784
mp 274 1054 7785
intro 7786
gen 7787
mp 300 1054 7788
intro 7789
dne 7790
intro 7791
gen 7792
gen 7793
mp 308 7722 7794
intro 7795
+ 5 17
= 270 7797
imp 7798 89
all 7799
imp 7800 89
= 243 18
imp 7802 89
all 7803
imp 7804 89
imp 7805 365
imp 1822 7806
= 314 18
imp 7808 89
all 7809
imp 7810 89
imp 7811 391
imp 1562 7812
all 7813
spec 286 17 1054
spec 7814 1 7815
spec 7807 5 7816
mp 282 7817 1054
spec 3716 1 3717
subst 365 8 13 7819 1054
mp 7801 7818 7820
intro 7821
intro 7822
gen 7823
gen 7824
gen 7825
mp 292 7796 7826
intro 7827
= 243 345
imp 7829 89
all 7830
+ 7358 1
= 7832 137
imp 7833 89
all 7834
imp 7835 89
spec 102 137 1054
subst 395 0 17 5442 7837
intro 7838
= 123 0
imp 7840 89
all 7841
imp 7842 89
spec 268 17 1054
+ 0 137
= 7574 7845
imp 7846 89
all 7847
imp 7848 89
+ 0 5
= 5210 7850
imp 7851 89
all 7852
imp 7853 89
= 138 0
imp 7855 89
all 7856
imp 7857 89
imp 7854 7858
+ 310 5
+ 7860 1
= 7861 18
imp 7862 89
all 7863
imp 7864 89
= 4581 17
imp 7866 89
all 7867
imp 7868 89
imp 7865 7869
all 7870
spec 176 17 1054
spec 7871 0 7872
spec 7859 122 7873
= 7832 7845
imp 7875 89
all 7876
imp 7877 89
= 7574 7358
imp 7879 89
all 7880
imp 7881 89
+ 7522 1
+ 310 137
= 7883 7884
imp 7885 89
all 7886
imp 7887 89
+ 7884 1
= 7889 5
imp 7890 89
all 7891
imp 7892 89
= 7883 5
imp 7894 89
all 7895
imp 7896 89
imp 7893 7897
imp 7888 7898
+ 0 122
+ 310 376
+ 7901 1
= 7902 17
imp 7903 89
all 7904
imp 7905 89
= 7902 5
imp 7907 89
all 7908
imp 7909 89
imp 118 7910
imp 7906 7911
all 7912
spec 135 313 1054
spec 7913 345 7914
spec 7899 7900 7915
= 313 345
= 7511 1
imp 7918 7897
spec 120 313 1054
spec 7919 345 7920
= 1 7358
spec 4472 17 4473
refl 345
law 7924
subst 7922 345 313 7923 7925
mp 7917 7921 7926
mp 7882 7916 7927
= 138 7845
imp 7929 89
all 7930
imp 7931 89
= 7889 310
imp 7933 89
all 7934
imp 7935 89
imp 7090 89
all 7937
imp 7938 89
imp 7939 7893
imp 7936 7940
+ 376 310
+ 7942 1
= 7943 17
imp 7944 89
all 7945
imp 7946 89
= 7943 5
imp 7948 89
all 7949
imp 7950 89
imp 118 7951
imp 7947 7952
all 7953
spec 135 345 1054
spec 7954 122 7955
spec 7941 7900 7956
mp 7836 7957 1054
= 122 7900
= 137 1
imp 7960 7939
spec 120 122 1054
spec 7961 7900 7962
= 1 7845
spec 3 122 1054
refl 7900
law 7966
subst 7964 7900 122 7965 7967
mp 7959 7963 7968
mp 7932 7958 7969
mp 7878 7928 7970
mp 7849 7874 7971
mp 7843 7844 7972
mp 492 7839 7973
intro 7974
all 5885
imp 7976 89
= 7832 311
imp 7978 89
all 7979
imp 7980 89
= 7889 1572
imp 7982 89
all 7983
imp 7984 89
= 5898 5
imp 7986 89
all 7987
imp 7988 89
imp 7989 7893
imp 7985 7990
spec 7954 243 7955
spec 7991 122 7992
= 345 243
= 7358 1
imp 7995 7893
spec 120 345 1054
spec 7996 243 7997
= 1 311
refl 243
law 8000
subst 7999 243 345 1054 8001
mp 7994 7998 8002
mp 7981 7993 8003
all 5961
imp 8005 89
= 1633 1827
imp 8007 89
all 8008
imp 8009 89
= 5898 1832
imp 8011 89
all 8012
imp 8013 89
+ 1832 1
= 8015 5
imp 8016 89
all 8017
imp 8018 89
imp 8019 7989
imp 8014 8020
+ 1578 1
= 8022 17
imp 8023 89
all 8024
imp 8025 89
= 8022 5
imp 8027 89
all 8028
imp 8029 89
imp 118 8030
imp 8026 8031
all 8032
spec 135 243 1054
spec 8033 241 8034
spec 8021 122 8035
= 4581 310
imp 8037 89
all 8038
imp 8039 89
= 4786 376
imp 8041 89
all 8042
imp 8043 89
= 5898 377
imp 8045 89
all 8046
imp 8047 89
imp 118 8048
imp 8044 8049
= 5026 1094
imp 8051 89
all 8052
imp 8053 89
+ 2088 1
= 8055 1123
imp 8056 89
all 8057
imp 8058 89
imp 118 8059
imp 8054 8060
all 8061
= 5081 122
imp 8063 89
all 8064
imp 8065 89
+ 2181 1
= 8067 158
imp 8068 89
all 8069
imp 8070 89
imp 118 8071
imp 8066 8072
all 8073
all 8074
spec 167 137 1054
spec 8075 137 8076
spec 8062 1 8077
spec 8050 5 8078
spec 107 137 1054
mp 8040 8079 8080
mp 214 8081 6786
mp 8010 8036 8082
= 1827 1
imp 8084 8019
spec 120 241 1054
spec 8085 122 8086
mp 2070 8087 1054
mp 8006 8083 8088
mp 7977 8004 8089
mp 7836 7975 8090
mp 1248 1054 8091
intro 8092
= 379 137
imp 8094 89
all 8095
imp 8096 89
spec 8095 1 1054
= 3427 7358
+ 1 377
= 8100 4471
= 377 137
imp 8101 8102
+ 1 2088
= 8104 13
= 2088 5
imp 8105 8106
all 8107
spec 46 314 1054
spec 8108 122 8109
spec 8103 137 8110
= 4216 1
+ 1827 314
+ 1832 377
= 8114 1
* 310 25
* 376 145
= 8117 1
= 8117 379
refl 8116
law 8120
subst 8119 25 5 1054 8121
subst 8118 311 7358 1054 8122
= 1 8117
* 376 123
+ 1832 379
= 8125 8126
* 1094 8
+ 1123 1125
= 8128 8129
all 8130
spec 74 310 1054
spec 8131 17 8132
spec 8127 1 8133
subst 8124 8116 8113 8134 8121
subst 8115 8116 7358 8123 8135
= 4216 8100
= 1 1832
refl 1827
law 8139
subst 8138 1827 137 1054 8140
refl 3427
law 8142
subst 8137 137 1827 8141 8143
subst 8112 8113 7358 8136 8144
mp 8099 8111 8145
mp 1245 8098 8146
intro 8147
mp 8097 1054 8148
intro 8149
gen 8150
mp 117 1054 8151
intro 8152
dne 8153
mp 1248 1054 8154
intro 8155
mp 210 8093 8156
intro 8157
dne 8158
mp 1248 1054 8159
intro 8160
gen 8161
mp 7831 1054 8162
intro 8163
dne 8164
mp 1822 1054 8165
intro 8166
gen 8167
mp 273 1054 8168
intro 8169
dne 8170
intro 8171
intro 8172
gen 8173
gen 8174
gen 8175
mp 287 7828 8176
intro 8177
spec 224 1 1054
spec 223 0 8179
mp 267 8180 1054
mp 112 8181 4048
intro 8182
gen 8183
mp 269 8178 8184
intro 8185
spec 3440 1 1054
= 244 242
spec 3429 5 1054
+ 137 1827
= 1 8190
refl 242
law 8192
subst 8191 242 244 1054 8193
mp 8188 8189 8194
intro 8195
mp 3431 8187 8196
intro 8197
mp 3442 1054 8198
intro 8199
gen 8200
mp 247 1054 8201
intro 8202
dne 8203
mp 3434 1054 8204
intro 8205
gen 8206
mp 250 1054 8207
intro 8208
dne 8209
intro 8210
gen 8211
gen 8212
gen 8213
mp 264 8186 8214
intro 8215
= 231 230
imp 6820 89
all 8218
imp 8219 89
= 230 1574
imp 8221 3258
imp 8220 8222
= 1574 231
imp 8224 479
imp 5218 8225
all 8226
spec 236 5 1054
spec 8227 17 8228
spec 8223 1 8229
mp 828 8230 6815
* 122 6
= 1 8232
refl 230
law 8234
subst 8233 230 231 1054 8235
mp 8217 8231 8236
subst 638 5 17 8237 2806
mp 37 1054 8238
intro 8239
= 1574 230
imp 8241 6077
imp 142 8242
= 2072 231
imp 8244 3869
imp 7869 8245
all 8246
spec 236 17 1054
spec 8247 5 8248
spec 8243 1 8249
mp 127 8250 1054
mp 232 8251 1054
mp 37 1054 8252
intro 8253
mp 6807 8240 8254
intro 8255
dne 8256
intro 8257
gen 8258
gen 8259
gen 8260
mp 240 8216 8261
intro 8262
* 1 6
= 8264 0
= 137 138
= 1 7418
refl 3587
law 8268
subst 8267 3587 122 3589 8269
subst 8266 0 1 4116 8270
subst 7960 123 17 1054 8271
intro 8272
= 5742 0
= 2478 0
imp 8275 201
spec 228 64 1054
spec 8276 1 8277
+ 2477 5
= 8279 1
* 5 178
= 1 8281
mulS 1 5
law 8283
refl 8264
law 8285
subst 8282 8264 5742 8284 8286
subst 8280 8264 0 1054 8287
mp 8274 8278 8288
mp 201 8273 8289
intro 8290
+ 8232 8264
+ 8232 0
= 8292 8293
+ 1 8281
= 8295 1491
= 8281 0
imp 8296 8297
* 17 458
+ 1 8299
= 8300 13
= 8299 5
imp 8301 8302
all 8303
spec 46 8264 1054
spec 8304 0 8305
spec 8298 8232 8306
* 137 178
+ 8308 8281
= 8309 1
* 123 6
* 5209 178
= 8312 1
* 17 6
* 122 178
= 8315 1
+ 8308 0
= 1 8317
add0 8232
law 8319
refl 8293
law 8321
subst 8318 8293 8232 8320 8322
= 1 8308
refl 8232
law 8325
subst 8324 8232 8314 1054 8326
subst 8316 8232 8293 8323 8327
* 1 178
= 8312 8329
refl 8311
law 8331
subst 8330 123 17 1054 8332
subst 8313 8314 8293 8328 8333
+ 1738 122
+ 64 8335
+ 1 8336
= 1 8312
* 4828 5266
+ 5 137
+ 51 17
* 8340 8341
= 8342 1
+ 1 64
+ 8344 8335
+ 5 2477
+ 8346 1
+ 5 2478
= 8347 8348
spec 23 1 1054
spec 22 64 8350
spec 8349 8335 8351
* 1 5266
* 122 5266
+ 8353 8354
* 5 8341
* 137 8341
+ 8356 8357
= 8358 1
+ 8344 8354
+ 8346 8357
= 8361 8347
= 8357 1
+ 122 1738
spec 4472 1738 4473
* 122 51
+ 8366 158
* 137 51
+ 8368 156
= 8369 1
+ 122 158
+ 137 156
= 8372 138
refl 8371
law 8374
subst 8373 158 1738 1786 8375
+ 1 156
= 8369 8377
spec 53 122 1054
refl 8367
law 8380
subst 8378 8366 122 8379 8381
subst 8370 8371 8364 8376 8382
* 137 422
+ 8368 243
= 8384 8385
* 310 8
+ 311 314
= 8387 8388
all 8389
spec 74 122 1054
spec 8390 51 8391
spec 8386 5 8392
subst 8363 8367 8364 8383 8393
subst 8363 8364 8335 8365 8394
refl 8360
law 8396
subst 8362 8354 8335 8395 8397
+ 1 8357
= 8358 8399
= 8356 1
+ 52 64
* 5 51
+ 8403 2477
+ 1 2477
= 8404 8405
spec 53 1 1054
refl 8402
law 8408
subst 8406 52 1 8407 8409
* 5 422
+ 8403 59
= 8411 8412
spec 74 1 1054
spec 73 51 8414
spec 8413 5 8415
subst 8401 8402 8344 8410 8416
refl 8355
law 8418
subst 8400 8353 8344 8417 8419
subst 8359 8360 8345 8398 8420
* 8340 1
+ 59 243
= 8422 8423
spec 80 1 1054
spec 79 122 8425
spec 8424 5266 8426
subst 8343 8355 8345 8421 8427
subst 8343 8345 8337 8352 8428
* 4828 6
* 8340 178
= 8431 8422
refl 8430
law 8433
subst 8432 6 5266 5287 8434
spec 4472 1 4473
subst 8330 123 4828 8436 8332
subst 8313 8430 8339 8435 8437
subst 8313 8339 8337 8429 8438
subst 8338 8311 8337 8439 8332
+ 8335 8344
+ 884 137
+ 8442 8346
= 8443 1
+ 64 122
+ 1 8445
+ 1738 8446
+ 2477 137
+ 5 8448
+ 884 8449
= 8450 1
+ 1738 8445
+ 1 8452
+ 884 8448
+ 5 8454
= 8455 8
+ 884 2478
+ 884 1
+ 2477 8458
= 8457 8459
+ 1735 8
+ 1735 1
+ 5 8462
= 8461 8463
all 8464
spec 34 1738 1054
spec 8465 64 8466
spec 8460 122 8467
refl 8453
law 8469
subst 8456 8452 8336 8468 8470
+ 884 8
+ 5 8458
= 8472 8473
spec 8465 1 8466
spec 8474 8445 8475
subst 8451 8453 8337 8471 8476
+ 122 8344
+ 1738 8478
+ 137 8346
+ 884 8480
= 8481 8458
= 8480 1
+ 122 64
+ 1 8484
+ 137 2477
+ 5 8486
= 8487 8
spec 4472 64 4473
refl 8485
law 8490
subst 8488 8484 8445 8489 8491
+ 310 8
+ 5 4581
= 8493 8494
all 8495
spec 34 122 1054
spec 8496 1 8497
spec 7560 64 8498
subst 8483 8485 8446 8492 8499
refl 8479
law 8501
subst 8482 8478 8446 8500 8502
+ 8442 1
+ 884 138
= 8504 8505
+ 1735 5
+ 8507 1
= 8508 8461
all 8509
spec 23 1738 1054
spec 8510 122 8511
spec 8506 8344 8512
subst 8444 8479 8447 8503 8513
subst 8444 8447 8337 8477 8514
+ 8335 8264
+ 8442 8281
= 8517 8504
= 8281 1
= 8281 59
subst 8520 6 5266 5287 8286
subst 8519 8353 8344 8417 8521
refl 8516
law 8523
subst 8518 8264 8344 8522 8524
= 8309 8295
= 8308 1
= 8308 243
subst 8528 6 5266 5287 8326
subst 8527 8354 8335 8395 8529
refl 8292
law 8531
subst 8526 8232 8335 8530 8532
subst 8310 8516 8441 8525 8533
subst 8310 8441 8337 8515 8534
subst 8310 8337 8311 8440 8535
subst 8310 8311 8293 8334 8536
mp 8294 8307 8537
mp 8265 8291 8538
mp 6077 1054 8539
intro 8540
gen 8541
mp 126 1054 8542
intro 8543
dne 8544
intro 8545
intro 8546
gen 8547
gen 8548
gen 8549
mp 237 8263 8550
intro 8551
+ 5 203
= 8553 0
= 203 0
imp 8554 8555
imp 227 8556
all 8557
= 1491 0
imp 8559 902
ind 227
mp 8560 8561 4110
= 9 0
nz 8
law 8564
s 18
= 8566 1
+ 17 6
= 1 8568
addS 5 1
law 8570
refl 8553
law 8572
subst 8569 8553 9 8571 8573
subst 8567 8553 0 1054 8574
mp 8563 8565 8575
intro 8576
dne 8577
intro 8578
intro 8579
gen 8580
mp 8558 8562 8581
gen 8582
mp 229 8552 8583
intro 8584
= 179 17
imp 8586 89
all 8587
imp 8588 89
spec 191 5 1054
spec 5314 1 5315
spec 3206 5 8591
imp 481 3204
imp 131 8593
spec 220 5 1054
spec 8594 1 8595
mp 118 8596 1054
mp 197 8597 1054
mp 196 8592 8598
mp 214 8599 1054
mp 8589 8590 8600
intro 8601
dne 8602
intro 8603
intro 8604
gen 8605
gen 8606
mp 225 8585 8607
intro 8608
mp 202 6801 1054
= 437 122
imp 8611 89
all 8612
imp 8613 89
spec 8612 1 1054
+ 436 5
= 8616 1
= 1 143
refl 145
law 8619
subst 8618 145 17 1054 8620
subst 619 17 145 8621 5441
= 8616 138
+ 51 4828
+ 122 203
+ 137 6
= 1 8626
= 8626 1
+ 122 422
+ 137 5266
= 8630 1
+ 51 123
+ 51 5209
= 8633 422
refl 8632
law 8635
subst 8634 123 4828 8436 8636
+ 137 422
+ 51 138
= 8638 8639
spec 8496 51 8497
spec 8640 1 8641
subst 8631 8632 8624 8637 8642
= 8626 138
refl 8625
law 8645
subst 8644 203 422 5342 8646
subst 8628 8629 8624 8643 8647
subst 8627 8625 8624 8648 8646
+ 51 122
+ 8650 1
+ 51 137
+ 8652 5
= 8653 1
+ 8652 1
= 8655 8639
+ 5266 1
+ 51 8
= 8657 8658
all 8659
spec 23 51 1054
spec 8660 122 8661
spec 8656 1 8662
subst 8654 8632 8624 8637 8663
= 8616 13
= 436 1
spec 4472 51 4473
= 1 5245
= 5245 1
s 3587
s 7418
= 8671 203
refl 8670
law 8673
subst 8672 3587 122 3589 8674
addS 122 0
law 8676
subst 8669 8670 458 8675 8677
refl 5232
law 8679
subst 8668 5232 458 8678 8680
subst 8666 5232 8650 8667 8681
refl 459
law 8683
subst 8665 458 8650 8682 8684
subst 8617 8651 8624 8664 8685
subst 8617 8624 8625 8649 8686
subst 8623 203 5 5475 8687
subst 8617 145 17 8622 8688
mp 3197 8615 8689
intro 8690
mp 8614 1054 8691
intro 8692
gen 8693
mp 206 8610 8694
intro 8695
dne 8696
mp 3200 1054 8697
intro 8698
= 122 123
= 1 3587
add0 17
law 8702
refl 5273
law 8704
subst 8701 5273 17 8703 8705
subst 8700 0 1 4116 8706
subst 3844 25 5 1054 8707
mp 37 1054 8708
intro 8709
dne 8710
mp 3200 1054 8711
intro 8712
mp 202 8699 8713
intro 8714
dne 8715
mp 3200 1054 8716
intro 8717
gen 8718
mp 117 1054 8719
intro 8720
dne 8721
intro 8722
intro 8723
gen 8724
gen 8725
mp 221 8609 8726
intro 8727
imp 196 89
= 8 178
imp 8730 89
all 8731
imp 8732 89
imp 8729 8733
all 8734
imp 216 8735
all 8736
imp 112 89
imp 8738 267
all 8739
ind 216
mp 112 1054 4048
intro 8742
dne 8743
intro 8744
gen 8745
mp 8740 8741 8746
= 8 436
imp 8748 89
all 8749
imp 8750 89
spec 185 1 1054
spec 184 17 8752
spec 6812 1 1054
imp 3194 6191
spec 185 17 1054
spec 8755 1 8756
mp 131 8757 1054
subst 5311 203 5 5475 8758
mp 3200 1054 8759
intro 8760
mp 6778 8754 8761
mp 6782 8753 8762
subst 8751 203 5 5475 8763
mp 3096 1054 8764
intro 8765
gen 8766
mp 206 8610 8767
intro 8768
dne 8769
mp 8733 1054 8770
intro 8771
= 8 458
imp 8773 89
all 8774
imp 8775 89
spec 112 6 1054
subst 8776 0 1 4116 8777
mp 8733 1054 8778
intro 8779
mp 202 8772 8780
intro 8781
dne 8782
intro 8783
gen 8784
intro 8785
gen 8786
mp 8737 8747 8787
mp 217 8728 8788
intro 8789
imp 8555 89
= 6 203
imp 8792 89
all 8793
imp 8794 89
imp 8791 8795
imp 208 8796
all 8797
imp 902 89
= 0 203
imp 8800 89
all 8801
imp 8802 89
imp 8799 8803
ind 208
mp 902 1054 2562
intro 8806
dne 8807
intro 8808
mp 8804 8805 8809
= 203 203
spec 8793 1 1054
refl 203
law 8813
mp 8811 8812 8814
intro 8815
intro 8816
intro 8817
gen 8818
mp 8798 8810 8819
mp 209 8790 8820
intro 8821
mp 196 8592 1054
spec 120 1 1054
spec 119 5 8824
subst 638 5 1 1054 2806
mp 2450 8825 8826
mp 214 8823 8827
mp 8589 8590 8828
intro 8829
intro 8830
gen 8831
gen 8832
mp 200 8822 8833
intro 8834
nz 1
law 8836
= 8553 5271
+ 1 6
= 8839 1491
= 6 0
imp 8840 8841
+ 1 178
= 8843 13
= 178 5
imp 8844 8845
all 8846
spec 46 203 1054
spec 8847 0 8848
spec 8842 5 8849
= 8568 1
+ 178 5
= 8852 1
subst 8853 5 5271 7370 1054
+ 51 13
= 1 8852
+ 8341 5
= 8857 1
+ 51 18
= 8859 422
refl 8658
law 8861
subst 8860 8 13 7819 8862
+ 8341 1
+ 51 25
= 8864 8865
spec 8660 5 8661
spec 8866 1 8867
subst 8858 8658 8855 8863 8868
= 8852 13
refl 7
law 8871
subst 8870 6 5266 5287 8872
subst 8853 8657 8855 8869 8873
subst 8856 7 8855 8874 8872
+ 5 422
+ 17 5266
= 8877 1
+ 17 422
= 8879 8865
+ 122 8
+ 5 123
= 8881 8882
all 8883
spec 34 5 1054
spec 8884 51 8885
spec 8880 1 8886
subst 8878 8658 8855 8863 8887
= 8568 25
subst 8889 203 422 5342 8573
subst 8851 8876 8855 8888 8890
subst 8851 8855 7 8875 8891
subst 8851 7 5271 8854 8892
mp 8838 8850 8893
mp 8555 8837 8894
mp 89 1054 8895
intro 8896
gen 8897
mp 189 1054 8898
intro 8899
dne 8900
intro 8901
gen 8902
mp 192 8835 8903
intro 8904
spec 5299 1 1054
+ 458 5
= 8907 203
subst 638 5 25 7262 2806
= 8907 1
+ 51 42
s 25
s 145
= 1 8913
= 8913 1
+ 42 51
+ 4797 51
= 8917 1
+ 1 8341
= 8876 8658
spec 34 1 1054
spec 33 51 8921
spec 8920 17 8922
+ 1 5202
+ 5 5232
= 8925 8
spec 4829 51 4830
refl 8924
law 8928
subst 8926 5202 8341 8927 8929
+ 4797 1
= 8931 8882
spec 22 17 8350
spec 8932 51 8933
subst 8918 8924 8919 8930 8934
subst 8918 8919 8911 8923 8935
s 42
= 1 8917
+ 42 0
s 8939
+ 4797 0
s 8941
= 8942 203
add0 42
law 8944
refl 8940
law 8946
subst 8943 8939 42 8945 8947
addS 42 0
law 8949
subst 8918 8940 8937 8948 8950
refl 8916
law 8952
subst 8938 8916 8937 8951 8953
= 8913 203
refl 8912
law 8956
subst 8955 25 42 4831 8957
subst 8915 8937 8916 8954 8958
subst 8915 8916 8911 8936 8959
subst 8914 8912 8911 8960 8957
+ 8650 5
= 8962 1
+ 51 145
= 8964 422
refl 8865
law 8966
subst 8965 25 42 4831 8967
= 8651 8632
spec 8660 17 8661
spec 8969 1 8970
subst 8963 8865 8911 8968 8971
= 8907 13
= 458 1
= 1 5232
= 5232 1
= 8670 203
refl 5274
law 8978
subst 8977 5273 17 8703 8979
addS 17 0
law 8981
subst 8976 5274 178 8980 8982
refl 5202
law 8984
subst 8975 5202 178 8983 8985
subst 8974 5202 8341 8927 8986
refl 179
law 8988
subst 8973 178 8341 8987 8989
subst 8910 8864 8911 8972 8990
subst 8910 8911 8912 8961 8991
subst 8908 25 5 8909 8992
mp 180 8906 8993
intro 8994
mp 5301 1054 8995
intro 8996
gen 8997
mp 117 1054 8998
intro 8999
dne 9000
intro 9001
gen 9002
gen 9003
mp 186 8905 9004
intro 9005
spec 140 1 1054
+ 123 5
= 9008 18
= 5210 123
= 5209 122
imp 9010 9011
+ 7222 1
= 9013 8
= 7222 5
imp 9014 9015
all 9016
spec 40 123 1054
spec 9017 17 9018
spec 9012 5 9019
+ 5209 17
= 9021 1
+ 1 4797
+ 143 5
= 1 9024
= 9024 1
+ 309 5
= 9027 1
+ 5 4828
spec 8884 1 8885
spec 32 122 9030
+ 17 5209
= 9032 25
refl 8882
law 9034
subst 9033 123 4828 8436 9035
+ 309 1
+ 17 138
= 9037 9038
= 169 8881
all 9040
spec 23 5 1054
spec 9041 122 9042
spec 9039 1 9043
subst 9028 8882 9029 9036 9044
subst 9028 9029 9023 9031 9045
= 9024 13
refl 169
law 9048
subst 9047 145 4797 5116 9049
subst 9026 8931 9023 9046 9050
subst 9025 169 9023 9051 9049
+ 4828 5
+ 8340 17
= 9054 1
+ 1 145
+ 5 143
= 9057 8
refl 9056
law 9059
subst 9058 145 4797 5116 9060
+ 8340 1
= 9062 7559
spec 22 122 8350
spec 9063 5 9064
subst 9055 9056 9023 9061 9065
= 9021 42
refl 9008
law 9068
subst 9067 123 4828 8436 9069
subst 9022 9053 9023 9066 9070
subst 9022 9023 169 9052 9071
subst 9022 169 18 1054 9072
mp 9009 9020 9073
mp 124 9007 9074
intro 9075
mp 142 1054 9076
intro 9077
gen 9078
mp 172 1054 9079
intro 9080
dne 9081
intro 9082
gen 9083
gen 9084
gen 9085
mp 177 9006 9086
intro 9087
= 5872 156
imp 9089 89
all 9090
imp 9091 89
+ 1743 1
= 9093 1387
imp 9094 89
all 9095
imp 9096 89
+ 1738 243
+ 1387 9098
= 9099 156
spec 9095 9098 1054
+ 884 64
+ 1743 9102
= 9103 2803
+ 376 17
= 1 9105
refl 7860
law 9107
subst 9106 7860 137 1054 9108
subst 3656 137 7860 9109 6348
* 9105 5
+ 884 9111
+ 1743 9112
* 9105 1
= 9113 9114
= 1 5209
refl 123
law 9117
subst 9116 123 17 1054 9118
subst 619 17 123 9119 5441
= 9113 1
+ 1738 1735
+ 1848 9122
+ 64 9123
* 7860 123
* 9105 5209
= 1 9126
= 9126 1
+ 5 310
* 9129 4828
+ 17 376
* 9131 8340
= 9132 1
+ 64 1738
+ 1848 1735
+ 9134 9135
+ 2477 884
+ 1918 2582
+ 9137 9138
= 9139 1
+ 1738 9135
+ 64 9141
+ 884 9138
+ 2477 9143
= 9144 2478
+ 884 7554
+ 1918 8458
= 9146 9147
spec 8465 1848 8466
spec 9148 1735 9149
refl 9142
law 9151
subst 9145 9141 9123 9150 9152
+ 9137 1
= 9154 8459
+ 889 5
+ 9156 1
+ 889 8
= 9157 9158
all 9159
spec 23 64 1054
spec 9160 1738 9161
spec 9155 9135 9162
subst 9140 9142 9124 9153 9163
* 5 4828
* 310 4828
+ 9165 9166
* 17 8340
* 376 8340
+ 9168 9169
= 9170 1
+ 9134 9166
+ 9137 9169
= 9173 9154
= 9169 1
+ 314 1387
+ 377 1743
= 9177 1
+ 1848 1387
+ 1918 1743
= 9180 7554
refl 9179
law 9182
subst 9181 1387 1735 1749 9183
+ 1 1743
= 9177 9185
refl 9176
law 9187
subst 9186 314 1848 2050 9188
subst 9178 9179 9135 9184 9189
* 376 8
+ 377 379
= 9191 9192
spec 8131 1 8132
spec 9193 122 9194
subst 9175 9176 9135 9190 9195
refl 9172
law 9197
subst 9174 9166 9135 9196 9198
+ 1 9169
= 9170 9200
= 9168 1
+ 59 1738
+ 69 884
+ 1 884
= 9204 9205
refl 9203
law 9207
subst 9206 59 64 1306 9208
* 122 8
+ 158 270
= 9210 9211
all 9212
spec 74 5 1054
spec 9213 1 9214
spec 72 122 9215
subst 9202 9203 9134 9209 9216
refl 9167
law 9218
subst 9201 9165 9134 9217 9219
subst 9171 9172 9136 9199 9220
* 9131 1
+ 70 379
= 9222 9223
* 145 1
+ 270 59
= 9225 9226
all 9227
spec 80 5 1054
spec 9228 310 9229
spec 9224 4828 9230
subst 9133 9167 9136 9221 9231
subst 9133 9136 9124 9164 9232
* 9129 123
* 9131 5209
= 9235 9222
refl 9234
law 9237
subst 9236 123 4828 8436 9238
* 1 5209
= 9126 9240
spec 4898 5 4899
refl 9125
law 9243
subst 9241 7860 9129 9242 9244
subst 9128 9234 9130 9239 9245
subst 9128 9130 9124 9233 9246
subst 9127 9125 9124 9247 9244
+ 1848 1738
+ 64 9249
+ 1735 9250
+ 1918 884
+ 2477 9252
+ 2582 9253
= 9254 1
+ 1735 9249
+ 64 9256
+ 2582 9252
+ 2477 9258
= 9259 2478
= 9258 1
+ 1735 1738
+ 1848 9262
+ 2582 884
+ 1918 9264
= 9265 7554
+ 2582 1
+ 1 2582
= 9267 9268
spec 15 1735 1054
spec 9269 1738 9270
refl 9263
law 9272
subst 9266 9262 9122 9271 9273
+ 2582 7554
+ 1918 9267
= 9275 9276
+ 2102 8
+ 2102 1
+ 5 9279
= 9278 9280
all 9281
spec 34 1735 1054
spec 9282 1848 9283
spec 9277 1738 9284
subst 9261 9263 9123 9274 9285
refl 9257
law 9287
subst 9260 9256 9123 9286 9288
+ 2582 2478
+ 2477 9267
= 9290 9291
spec 9282 64 9283
spec 9292 9249 9293
subst 9255 9257 9124 9289 9294
* 7860 1
+ 1738 9296
+ 1735 9297
+ 2582 9112
= 9299 9267
= 9112 1
+ 64 1848
+ 1738 9302
+ 2477 1918
+ 884 9304
= 9305 1
+ 1738 1848
+ 64 9307
+ 884 1918
+ 2477 9309
= 9310 2478
= 8458 9205
spec 15 1738 1054
spec 9312 1848 9313
refl 9308
law 9315
subst 9311 9307 9249 9314 9316
spec 8460 1848 8467
subst 9306 9308 9250 9317 9318
= 9112 8458
= 9111 1
* 9129 1
* 9131 5
= 9323 1
+ 59 314
+ 69 377
= 9326 1
+ 64 314
+ 2477 377
= 9329 2478
refl 9328
law 9331
subst 9330 314 1848 2050 9332
= 9326 8100
refl 9325
law 9335
subst 9334 59 64 1306 9336
subst 9327 9328 9302 9333 9337
spec 9224 1 9230
subst 9324 9325 9302 9338 9339
= 9111 64
refl 9296
law 9342
subst 9341 7860 9129 9242 9343
subst 9321 9322 9302 9340 9344
refl 9297
law 9346
subst 9320 9296 9302 9345 9347
subst 9301 9303 9250 9319 9348
refl 9298
law 9350
subst 9300 9297 9250 9349 9351
+ 1 9112
= 9113 9353
+ 1387 9297
refl 9355
law 9356
subst 9354 1387 1735 1749 9357
subst 9121 9298 9251 9352 9358
subst 9121 9251 9124 9295 9359
subst 9121 9124 9125 9248 9360
subst 9115 123 17 9120 9361
subst 9104 7860 137 9110 9362
mp 9100 9101 9363
intro 9364
mp 9097 1054 9365
intro 9366
gen 9367
mp 126 1054 9368
intro 9369
dne 9370
mp 9092 1054 9371
intro 9372
gen 9373
mp 141 1054 9374
intro 9375
dne 9376
intro 9377
intro 9378
gen 9379
gen 9380
gen 9381
gen 9382
mp 168 9088 9383
intro 9384
+ 310 122
+ 9386 1
= 9387 143
imp 9388 89
all 9389
imp 9390 89
+ 376 137
+ 9392 1
= 9393 9386
imp 9394 89
all 9395
imp 9396 89
+ 9386 8
= 9398 143
spec 9395 8 1054
+ 9392 18
= 9401 4828
+ 9105 1
= 9401 9403
= 9401 1
+ 5 7509
+ 1 9406
+ 7860 123
+ 9105 5209
= 1 9409
= 9409 1
+ 9129 4828
+ 9131 8340
= 9413 1
+ 1 7509
+ 5 9415
spec 32 7509 9030
+ 310 4828
+ 5 9418
+ 376 8340
+ 17 9420
= 9421 25
= 9420 1
+ 1 9386
+ 5 9392
= 9425 8
spec 4898 122 4899
refl 9424
law 9428
subst 9426 9386 7509 9427 9429
+ 1094 8
+ 5 5026
= 9431 9432
all 9433
spec 34 310 1054
spec 9434 1 9435
spec 4788 122 9436
subst 9423 9424 9415 9430 9437
refl 9419
law 9439
subst 9422 9418 9415 9438 9440
+ 9131 1
+ 17 4786
= 9442 9443
spec 9041 310 9042
spec 9444 4828 9445
subst 9414 9419 9416 9441 9446
subst 9414 9416 9407 9417 9447
+ 9129 123
+ 9131 5209
= 9450 9442
refl 9449
law 9452
subst 9451 123 4828 8436 9453
+ 1 5209
= 9409 9455
refl 9408
law 9457
subst 9456 7860 9129 9242 9458
subst 9411 9449 9412 9454 9459
subst 9411 9412 9407 9448 9460
subst 9410 9408 9407 9461 9458
+ 7509 13
+ 7520 7797
= 9464 1
+ 1 9129
+ 122 9466
+ 5 9131
+ 137 9468
= 9469 1
+ 122 9129
+ 1 9471
+ 137 9131
+ 5 9473
= 9474 8
+ 137 25
= 9476 9038
spec 8496 5 8497
spec 9477 310 9478
refl 9472
law 9480
subst 9475 9471 9406 9479 9481
spec 7560 9129 8498
subst 9470 9472 9407 9482 9483
+ 310 13
+ 122 9485
+ 376 7797
+ 137 9487
= 9488 138
= 9487 1
+ 1 7860
+ 5 9105
= 9492 8
refl 9491
law 9494
subst 9493 7860 9129 9242 9495
spec 4788 5 9436
subst 9490 9491 9466 9496 9497
refl 9486
law 9499
subst 9489 9485 9466 9498 9500
+ 7520 1
+ 137 4786
= 9502 9503
= 7861 8493
all 9505
spec 23 122 1054
spec 9506 310 9507
spec 9504 13 9508
subst 9465 9486 9467 9501 9509
subst 9465 9467 9407 9484 9510
+ 7509 8
+ 7520 18
= 9513 9502
refl 9512
law 9515
subst 9514 8 13 7819 9516
+ 1 18
= 9401 9518
refl 9398
law 9520
subst 9519 9386 7509 9427 9521
subst 9405 9512 9463 9517 9522
subst 9405 9463 9407 9511 9523
subst 9405 9407 9408 9462 9524
subst 9404 123 17 9120 9525
subst 9402 7860 137 9110 9526
mp 9399 9400 9527
intro 9528
mp 9397 1054 9529
intro 9530
gen 9531
mp 126 1054 9532
intro 9533
dne 9534
mp 9391 1054 9535
intro 9536
gen 9537
mp 141 1054 9538
intro 9539
dne 9540
intro 9541
intro 9542
gen 9543
gen 9544
gen 9545
gen 9546
mp 155 9385 9547
intro 9548
= 7558 17
spec 6209 8 1054
+ 310 18
= 9552 1
= 9552 13
= 1 7222
refl 5209
law 9556
subst 9555 5209 122 1054 9557
subst 3511 122 5209 9558 6023
+ 1 8340
+ 7222 5
= 1 9561
= 9561 1
+ 17 310
+ 9564 5
= 9565 1
+ 5 4471
spec 32 137 9030
+ 17 7860
= 9569 25
spec 4583 1 4584
refl 7559
law 9572
subst 9570 138 4471 9571 9573
+ 9564 1
+ 17 4581
= 9575 9576
spec 9041 137 9042
spec 9577 1 9578
subst 9566 7559 9567 9574 9579
subst 9566 9567 9560 9568 9580
= 9561 13
spec 4583 5 4584
refl 5210
law 9584
subst 9582 5209 8340 9583 9585
subst 9563 9062 9560 9581 9586
subst 9562 5210 9560 9587 9585
+ 137 13
+ 310 7797
= 9590 1
+ 5 7222
= 9592 8
refl 9455
law 9594
subst 9593 5209 8340 9583 9595
spec 4789 1 4790
spec 8495 5 9597
subst 9591 9455 9560 9596 9598
= 9552 4581
refl 7558
law 9601
subst 9600 8 13 7819 9602
subst 9553 9589 9560 9599 9603
subst 9553 9560 5210 9588 9604
subst 9554 5209 122 9559 9605
subst 9553 123 17 9120 9606
mp 9550 9551 9607
intro 9608
mp 6211 1054 9609
intro 9610
gen 9611
mp 126 1054 9612
intro 9613
dne 9614
mp 5218 1054 9615
intro 9616
gen 9617
mp 126 1054 9618
intro 9619
dne 9620
intro 9621
intro 9622
gen 9623
gen 9624
gen 9625
mp 136 9549 9626
intro 9627
= 5271 1
spec 116 0 1054
= 5273 1
subst 9631 5 1 1054 5277
mp 9629 9630 9632
intro 9633
intro 9634
gen 9635
gen 9636
mp 121 9628 9637
intro 9638
spec 110 1 1054
mp 3 9640 3792
intro 9641
gen 9642
mp 113 9639 9643
intro 9644
= 1491 1
spec 105 0 1054
mp 9646 9647 5334
intro 9648
gen 9649
mp 108 9645 9650
intro 9651
* 1 0
= 9653 0
spec 100 0 1054
mul0 1
law 9656
mp 9654 9655 9657
intro 9658
gen 9659
mp 103 9652 9660
intro 9661
spec 95 1 1054
spec 56 1 1054
mp 56 9663 9664
intro 9665
gen 9666
mp 98 9662 9667
intro 9668
spec 90 51 1054
mp 53 9670 8407
intro 9671
gen 9672
mp 93 9669 9673
intro 9674
* 69 203
* 17 231
= 9676 9677
imp 84 9678
all 9679
* 59 0
* 5 9653
= 9681 9682
ind 84
* 69 0
= 9685 1
= 3576 70
= 1 4096
refl 9653
law 9689
subst 9688 9653 0 9657 9690
refl 4096
law 9692
subst 9687 0 9653 9691 9693
= 1 3576
mul0 5
law 9696
subst 9695 4096 0 9697 9693
subst 3223 4096 9682 9694 9698
mul0 59
law 9700
subst 9686 0 9682 9699 9701
mp 9683 9684 9702
* 503 6
= 9704 1
+ 82 69
+ 1022 503
= 9707 1
+ 83 69
* 122 69
+ 9710 503
= 9711 1
+ 59 5
* 17 9713
+ 69 17
* 122 9715
= 9716 270
= 1 8314
mulS 5 1
law 9719
refl 231
law 9721
subst 9718 231 9713 9720 9722
refl 9714
law 9724
subst 9717 9713 231 9723 9725
= 1 9716
* 122 539
+ 9710 270
= 9728 9729
* 137 8
+ 241 243
= 9731 9732
all 9733
spec 74 17 1054
spec 9734 59 9735
spec 9730 5 9736
subst 9727 9714 9709 9737 9725
subst 9712 9714 9677 9726 9738
+ 1 503
= 9707 9740
refl 9706
law 9742
subst 9741 82 83 1054 9743
subst 9708 9709 9677 9739 9744
mulS 69 1
law 9746
subst 9705 9706 9677 9745 9747
intro 9748
gen 9749
mp 9680 9703 9750
gen 9751
gen 9752
mp 87 9675 9753
intro 9754
* 345 5
= 9756 1
* 1 18
* 5 345
= 9759 1
+ 1303 64
+ 1738 2477
= 9762 1
+ 70 64
+ 158 2477
= 9765 517
spec 66 1 1054
spec 65 5 9767
refl 9764
law 9769
subst 9766 64 59 9768 9770
= 9762 8405
spec 65 17 9767
refl 9761
law 9774
subst 9772 1303 70 9773 9775
subst 9763 9764 77 9771 9776
* 5 123
+ 1738 59
= 9778 9779
spec 73 17 8414
spec 9780 5 9781
subst 9760 9761 77 9777 9782
* 345 1
* 1 345
= 9784 9785
spec 66 18 1054
spec 9786 1 9787
subst 9757 9758 77 9783 9788
gen 9789
gen 9790
gen 9791
mp 81 9755 9792
intro 9793
* 17 8553
+ 69 230
= 9795 9796
imp 72 9797
all 9798
* 5 1491
+ 59 4096
= 9800 9801
ind 72
* 17 5271
= 9804 1
= 69 1
+ 59 0
+ 69 0
= 9808 539
refl 9807
law 9810
subst 9809 0 4096 9698 9811
= 1 9808
add0 59
law 9814
subst 9813 9807 59 9815 9811
subst 9806 9807 9801 9812 9816
= 9804 70
refl 9800
law 9819
subst 9818 1491 1 5334 9820
subst 9805 59 9801 9817 9821
mp 9802 9803 9822
* 122 8568
= 9824 1
* 17 9
* 122 8566
= 9827 1
+ 68 17
* 122 18
+ 9830 122
= 9831 1
+ 71 17
+ 503 158
+ 9834 122
= 9835 1
+ 70 17
+ 69 9837
+ 158 122
+ 503 9839
= 9840 504
mulS 17 1
law 9842
subst 8233 230 9837 9843 8235
refl 9838
law 9845
subst 9841 9837 230 9844 9846
+ 9834 1
+ 503 517
= 9848 9849
+ 3851 1
+ 464 8
= 9851 9852
all 9853
spec 23 69 1054
spec 9854 70 9855
spec 9850 17 9856
subst 9836 9838 9796 9847 9857
= 9831 4828
refl 9829
law 9860
subst 9859 68 71 1054 9861
subst 9832 9833 9796 9858 9862
mulS 17 8
law 9864
subst 9828 9829 9796 9863 9865
= 9824 270
refl 9795
law 9868
subst 9867 8553 9 8571 9869
subst 9825 9826 9796 9866 9870
intro 9871
gen 9872
mp 9799 9823 9873
gen 9874
gen 9875
mp 75 9794 9876
intro 9877
* 203 5
= 231 9879
imp 65 9880
all 9881
= 9653 48
ind 65
= 4096 1
subst 9885 0 48 6031 9657
mp 9883 9884 9886
= 8314 1
= 9715 1
+ 64 5
* 6 17
= 1 9891
spec 62 1 1054
spec 61 5 9893
refl 9879
law 9895
subst 9892 9879 9890 9894 9896
= 9715 42
refl 9713
law 9899
subst 9898 59 64 1054 9900
subst 9889 9890 9879 9897 9901
subst 9888 9713 9879 9902 9720
intro 9903
gen 9904
mp 9882 9887 9905
gen 9906
mp 67 9878 9907
intro 9908
* 6 203
+ 231 203
= 9910 9911
imp 61 9912
all 9913
+ 9653 0
= 5611 9915
ind 61
= 5615 1
+ 4096 0
= 1 9919
add0 9653
law 9921
refl 9915
law 9923
subst 9920 9915 9653 9922 9924
subst 3223 9653 9915 9925 9691
subst 9918 0 9915 9926 5619
mp 9916 9917 9927
* 178 6
= 9929 1
+ 6237 178
= 9931 1
+ 60 6
+ 69 5
+ 9934 178
= 9935 1
+ 60 5
s 9937
+ 9934 17
s 9939
= 9940 1
+ 9713 1
s 9942
+ 9715 5
s 9944
= 9945 1
+ 9713 203
+ 9715 6
= 9948 8839
refl 9947
law 9950
subst 9949 9713 231 9723 9951
= 1 9948
addS 9713 1
law 9954
subst 9953 9947 9943 9955 9951
subst 9946 9947 9911 9952 9956
= 9940 203
+ 9934 1
+ 539 5
= 9959 9960
+ 3783 1
+ 504 5
= 9962 9963
all 9964
spec 29 59 1054
spec 9965 1 9966
spec 9961 5 9967
refl 9938
law 9969
subst 9958 9937 9942 9968 9970
subst 9941 9943 9911 9957 9971
addS 60 5
law 9973
subst 9936 9938 9911 9972 9974
= 9931 8843
subst 9976 58 60 1054 5752
subst 9932 9933 9911 9975 9977
mulS 6 1
law 9979
subst 9930 5750 9911 9978 9980
intro 9981
gen 9982
mp 9914 9928 9983
gen 9984
mp 63 9909 9985
intro 9986
* 51 203
= 9988 203
imp 56 9989
all 9990
* 51 0
= 9992 0
ind 56
mul0 51
law 9995
mp 9993 9994 9996
* 51 6
= 9998 1
+ 55 51
+ 1360 51
= 10001 1
+ 55 0
s 10003
+ 1360 0
s 10005
= 10006 1
s 55
s 1360
= 10009 203
refl 10008
law 10011
subst 10010 55 1 1054 10012
= 10006 203
add0 55
law 10015
refl 10004
law 10017
subst 10014 10003 55 10016 10018
subst 10007 10008 203 10013 10019
addS 55 0
law 10021
subst 10002 10004 203 10020 10022
mulS 51 1
law 10024
subst 9999 10000 203 10023 10025
intro 10026
gen 10027
mp 9991 9997 10028
mp 57 9987 10029
intro 10030
= 8403 1
+ 9653 1
+ 4096 5
= 10034 1
= 10034 13
refl 10033
law 10037
subst 10036 9653 0 9657 10038
subst 10035 2 1 3792 10039
mulS 1 0
law 10041
subst 10032 10033 1 10040 10042
gen 10043
mp 54 10031 10044
intro 10045
* 0 203
= 10047 0
imp 49 10048
all 10049
* 0 0
= 10051 0
ind 49
mul0 0
law 10054
mp 10052 10053 10055
* 0 6
= 10057 1
+ 48 0
+ 912 0
= 10060 1
add0 48
law 10062
subst 10061 48 0 1054 10063
mulS 0 1
law 10065
subst 10058 10059 0 10064 10066
intro 10067
gen 10068
mp 10050 10056 10069
mp 50 10046 10070
intro 10071
= 123 25
imp 10073 6077
= 138 8
imp 10075 3869
all 10076
spec 40 17 1054
spec 10077 5 10078
spec 10074 1 10079
= 145 1
= 4797 1
spec 14 5 5325
subst 10082 13 8 10083 1054
subst 10081 42 8 10084 4831
mp 36 10080 10085
intro 10086
gen 10087
gen 10088
gen 10089
mp 47 10072 10090
intro 10091
+ 17 203
= 10093 8553
imp 10094 37
imp 38 10095
all 10096
= 5271 1491
imp 10098 114
ind 38
subst 9631 1491 1 5334 1054
subst 480 5271 1 10101 7370
intro 10102
mp 10099 10100 10103
= 8912 9
inj 25 8
law 10106
+ 122 6
= 10108 1
subst 10109 8553 9 8571 1054
= 1 10108
addS 17 1
law 10112
refl 10093
law 10114
subst 10111 10093 8912 10113 10115
subst 8915 10093 9 10110 10116
mp 10105 10107 10117
mp 36 1054 10118
intro 10119
intro 10120
gen 10121
mp 10097 10104 10122
gen 10123
gen 10124
mp 41 10092 10125
intro 10126
+ 122 18
= 10128 1
+ 345 5
= 10130 1
+ 7797 1
+ 313 1
+ 17 123
= 10133 10134
spec 9041 17 9042
spec 10135 1 10136
= 10130 13
spec 4829 5 4830
refl 19
law 10140
subst 10138 18 7797 10139 10141
subst 10131 10132 31 10137 10142
= 1 10130
+ 345 1
+ 122 25
= 10145 10146
spec 7578 5 7579
spec 10147 1 10148
subst 10144 19 20 10149 10141
subst 10129 19 31 10143 10150
gen 10151
gen 10152
gen 10153
mp 35 10127 10154
intro 10155
+ 17 13
+ 145 17
= 1 10158
spec 7578 1 7579
spec 9040 5 10160
refl 26
law 10162
subst 10159 26 10157 10161 10163
= 10128 123
refl 20
law 10166
subst 10165 8 13 7819 10167
subst 10129 10157 26 10164 10168
subst 10131 20 26 10169 10149
gen 10170
gen 10171
gen 10172
mp 30 10156 10173
intro 10174
+ 18 203
+ 17 8553
= 10176 10177
imp 21 10178
all 10179
+ 8 0
+ 5 1491
= 10181 10182
ind 21
+ 18 0
= 10185 1
= 18 25
= 1 5271
refl 1491
law 10189
subst 10188 1491 1 5334 10190
subst 10187 1 1491 10191 7379
add0 8
law 10193
subst 10186 8 10182 10192 10194
mp 10183 10184 10195
+ 345 6
= 10197 1
s 19
s 10130
= 10200 1
s 20
s 10128
= 10203 1
+ 17 9
+ 122 8566
= 10206 123
refl 10205
law 10208
subst 10207 9 8553 8574 10209
= 1 10206
addS 17 8
law 10212
subst 10211 10205 10202 10213 10209
subst 10204 10205 10177 10210 10214
= 10200 203
refl 10199
law 10217
subst 10216 19 20 1054 10218
subst 10201 10202 10177 10215 10219
addS 18 1
law 10221
subst 10198 10199 10177 10220 10222
intro 10223
gen 10224
mp 10180 10196 10225
gen 10226
gen 10227
mp 24 10175 10228
intro 10229
+ 203 5
= 8553 10231
imp 14 10232
all 10233
= 1491 2
ind 14
= 1 7850
refl 2
law 10238
subst 10237 2 1 3792 10239
subst 9629 1 2 10240 5334
mp 10235 10236 10241
s 13
+ 6 17
= 1 10244
spec 11 1 1054
spec 10 5 10246
refl 10231
law 10248
subst 10245 10231 10243 10247 10249
= 8566 203
refl 9
law 10252
subst 10251 8 13 1054 10253
subst 8567 10243 10231 10250 10254
subst 8851 9 10231 10255 8571
intro 10256
gen 10257
mp 10234 10242 10258
gen 10259
mp 16 10230 10260
intro 10261
+ 6 203
s 8553
= 10263 10264
imp 10 10265
all 10266
+ 203 0
= 10268 5331
ind 10
+ 6 0
= 10271 1
subst 8792 1 1491 10191 8814
add0 203
law 10274
subst 10272 203 5331 10273 10275
mp 10269 10270 10276
+ 178 6
= 10278 1
s 7
s 8852
= 10281 1
s 9
s 8566
= 10284 203
refl 10283
law 10286
subst 10285 9 8553 8574 10287
= 10281 203
refl 10280
law 10290
subst 10289 7 9 1054 10291
subst 10282 10283 10264 10288 10292
addS 6 1
law 10294
subst 10279 10280 10264 10293 10295
intro 10296
gen 10297
mp 10267 10277 10298
gen 10299
mp 12 10262 10300
intro 10301
+ 0 203
= 10303 203
imp 3 10304
all 10305
+ 0 0
= 10307 0
ind 3
add0 0
law 10310
mp 10308 10309 10311
+ 0 6
= 10313 1
s 2
s 7850
= 10316 203
refl 10315
law 10318
subst 10317 2 1 1054 10319
addS 0 1
law 10321
subst 10314 10315 203 10320 10322
intro 10323
gen 10324
mp 10306 10312 10325
mp 4 10302 10326"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 11
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 4
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 10
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 11 result4
    (link Peanis.Theory.pa target part4.rest 4 result5
    (link Peanis.Theory.pa target part5.rest 10 result6
    (link Peanis.Theory.pa target part6.rest 5 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (n4 = (Nat.succ 0))))) → (((((((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n2 * n4)) = (n1 + (n2 * n5))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n3 * n4)) = (n1 + (n3 * n5))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + ((n2 * n3) * n4)) = (n1 + ((n2 * n3) * n5))) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + ((n2 * n3) * n4)) = (n1 + ((n2 * n3) * n5))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n2 * n4)) = (n1 + (n2 * n5))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n3 * n4)) = (n1 + (n3 * n5))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n2)) → ((∃ n5 : Nat, ((n4 * n5) = n3)) → (n4 = (Nat.succ 0))))) → ((((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n2 * n4)) = (n1 + (n2 * n5))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n3 * n4)) = (n1 + (n3 * n5)))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n0 + ((n2 * n3) * n4)) = (n1 + ((n2 * n3) * n5)))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + ((n2 * n3) * n4)) = (n1 + ((n2 * n3) * n5))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n2 * n4)) = (n1 + (n2 * n5))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n3 * n4)) = (n1 + (n3 * n5))))))))))))) :=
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
