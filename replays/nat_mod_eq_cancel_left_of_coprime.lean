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
v n5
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
v n6
= 2 14
imp 15 5
all 16
imp 17 5
v n3
= 2 19
imp 20 5
all 21
imp 22 5
imp 23 13
imp 18 24
all 25
imp 26 5
imp 13 27
imp 28 5
imp 29 5
imp 8 30
imp 31 5
z
s 33
= 1 34
imp 32 35
all 36
v n4
* 9 38
* 3 0
+ 39 40
* 9 19
* 3 1
+ 42 43
= 41 44
imp 45 5
all 46
imp 47 5
imp 48 5
all 49
imp 50 5
+ 38 40
+ 19 43
= 52 53
imp 54 5
all 55
imp 56 5
imp 57 5
all 58
imp 59 5
imp 51 60
imp 37 61
all 62
all 63
all 64
all 65"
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
* 122 310
v n6
* 377 5
+ 376 378
* 122 137
* 377 1
+ 380 381
= 379 382
imp 383 89
all 384
imp 385 89
imp 386 89
all 387
imp 388 89
= 381 158
imp 390 89
all 391
imp 392 89
imp 393 305
all 394
+ 310 69
+ 137 70
= 396 397
imp 398 89
all 399
imp 400 89
imp 401 89
all 402
imp 403 89
imp 395 404
imp 389 405
all 406
all 407
all 408
all 409
all 410
= 59 17
imp 412 89
all 413
imp 414 89
imp 415 415
imp 102 416
all 417
imp 418 89
imp 92 419
imp 420 89
imp 421 89
imp 102 422
imp 423 89
all 424
+ 51 1
= 426 5
imp 427 89
all 428
imp 429 89
imp 430 207
all 431
= 426 6
imp 433 89
all 434
imp 435 89
all 436
s 122
= 7 438
imp 439 89
all 440
imp 441 89
* 438 1
+ 443 5
= 444 17
imp 445 89
all 446
imp 447 89
imp 448 89
imp 442 449
imp 450 89
imp 451 89
all 452
imp 453 89
all 454
all 455
= 7 122
imp 457 89
all 458
imp 459 89
+ 69 1
= 461 122
imp 462 89
imp 460 463
imp 464 89
imp 465 89
all 466
imp 467 89
imp 468 89
all 469
imp 470 89
imp 430 471
all 472
all 473
= 17 0
= 1 122
imp 475 476
= 426 122
imp 478 89
all 479
imp 480 89
+ 270 5
= 482 137
imp 483 89
all 484
imp 485 89
imp 486 89
imp 460 487
imp 488 89
imp 481 489
imp 490 89
imp 477 491
imp 492 89
imp 465 493
all 494
all 495
all 496
all 497
= 5 0
= 1 17
imp 499 500
= 426 17
imp 502 89
all 503
imp 504 89
= 7 17
imp 506 89
all 507
imp 508 89
+ 70 5
= 510 122
imp 511 89
all 512
imp 513 89
imp 514 89
imp 509 515
imp 516 89
imp 505 517
imp 518 89
imp 501 519
imp 520 89
imp 521 89
all 522
imp 523 89
all 524
all 525
imp 183 118
all 527
all 528
= 59 122
imp 530 89
all 531
imp 532 89
= 59 137
imp 534 89
all 535
imp 536 89
imp 533 415
imp 537 538
all 539
imp 540 89
imp 415 541
imp 542 89
imp 543 89
imp 533 544
imp 545 89
imp 537 415
imp 533 547
all 548
imp 549 89
imp 533 550
imp 551 89
imp 552 89
imp 415 553
imp 554 89
imp 546 555
all 556
all 557
all 558
+ 122 311
+ 17 314
= 560 561
imp 562 89
all 563
imp 564 89
imp 565 89
all 566
imp 567 89
= 323 561
imp 569 89
all 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 568 575
imp 331 576
all 577
all 578
all 579
all 580
= 243 122
imp 582 89
all 583
imp 584 89
imp 251 568
imp 585 586
all 587
all 588
all 589
all 590
= 59 310
imp 592 89
all 593
imp 594 89
imp 595 415
imp 537 596
all 597
imp 598 89
imp 537 599
imp 600 89
imp 601 89
imp 533 602
imp 603 89
imp 533 596
all 605
imp 606 89
imp 537 607
imp 608 89
imp 609 89
imp 415 610
imp 611 89
imp 604 612
imp 331 613
all 614
all 615
all 616
all 617
imp 475 499
= 7 137
imp 620 89
all 621
imp 622 89
* 122 17
+ 624 1
= 625 137
imp 626 89
imp 623 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 481 632
imp 633 89
imp 619 634
imp 635 89
imp 465 636
all 637
all 638
all 639
all 640
imp 499 201
imp 505 468
imp 643 89
imp 642 644
imp 645 89
imp 646 89
all 647
imp 648 89
all 649
all 650
imp 210 509
all 652
all 653
s 137
+ 655 1
s 310
= 656 657
imp 658 89
all 659
imp 660 89
* 655 5
+ 662 122
= 663 310
* 655 1
+ 665 17
= 666 310
imp 667 214
imp 664 668
imp 661 669
all 670
all 671
all 672
all 673
all 674
all 675
+ 438 1
= 677 310
imp 678 89
all 679
imp 680 89
* 137 122
+ 682 17
= 683 310
imp 684 89
imp 681 685
imp 686 89
= 7 310
imp 688 89
all 689
imp 690 89
+ 241 1
= 692 310
imp 693 89
imp 691 694
imp 695 89
= 122 5
= 17 1
imp 698 89
imp 697 699
imp 700 89
imp 696 701
imp 687 702
all 703
all 704
all 705
all 706
all 707
all 708
imp 493 465
imp 636 710
imp 481 711
all 712
all 713
all 714
all 715
imp 493 462
imp 636 717
all 718
all 719
all 720
all 721
+ 137 270
= 293 723
imp 724 89
all 725
imp 726 89
imp 727 89
all 728
imp 729 89
imp 521 730
all 731
all 732
all 733
= 122 0
= 5 17
imp 735 736
= 426 137
imp 738 89
all 739
imp 740 89
= 179 137
imp 742 89
all 743
imp 744 89
+ 243 17
= 746 122
imp 747 89
all 748
imp 749 89
imp 750 89
imp 745 751
imp 752 89
imp 741 753
imp 754 89
imp 737 755
imp 756 89
imp 595 547
all 758
imp 759 89
imp 533 760
imp 761 89
imp 762 89
imp 537 763
imp 764 89
imp 612 765
imp 757 766
all 767
all 768
all 769
all 770
= 25 122
imp 772 89
all 773
imp 774 89
imp 546 89
all 776
imp 777 89
imp 775 778
all 779
all 780
all 781
all 778
all 783
imp 305 282
imp 274 785
all 786
all 787
all 788
* 624 1
= 790 158
imp 791 89
all 792
imp 793 89
imp 305 794
all 795
all 796
all 797
imp 475 89
imp 794 305
imp 799 800
all 801
all 802
all 803
= 270 310
imp 805 89
all 806
imp 807 89
= 270 137
imp 809 89
all 810
imp 811 89
= 59 377
imp 813 89
all 814
imp 815 89
imp 595 537
imp 816 817
all 818
imp 819 89
imp 812 820
imp 821 89
imp 822 89
imp 808 823
imp 824 89
* 17 310
= 59 826
imp 827 89
all 828
imp 829 89
* 17 137
= 59 831
imp 832 89
all 833
imp 834 89
* 17 122
= 59 836
imp 837 89
all 838
imp 839 89
imp 835 840
imp 830 841
imp 825 842
all 843
all 844
all 845
all 846
all 847
imp 114 305
all 849
all 850
= 1 51
imp 415 852
imp 533 853
all 854
= 55 17
imp 856 89
all 857
imp 858 89
= 59 51
imp 860 89
all 861
imp 862 89
imp 415 863
imp 533 864
all 865
imp 866 89
imp 97 867
imp 868 89
imp 869 89
imp 859 870
imp 871 89
imp 855 872
all 873
all 874
= 270 69
imp 876 89
all 877
imp 878 89
imp 274 879
all 880
all 881
all 882
imp 533 852
imp 415 884
all 885
= 59 624
imp 887 89
all 888
imp 889 89
imp 890 533
imp 533 890
imp 892 89
imp 891 893
imp 894 89
imp 886 895
all 896
all 897
all 898
imp 595 853
all 900
+ 831 311
+ 836 314
= 902 903
imp 904 89
all 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 910 331
imp 901 911
all 912
all 913
all 914
all 915
= 25 69
imp 917 89
all 918
imp 919 89
imp 430 920
all 921
all 922
imp 202 118
imp 305 924
all 925
all 926
= 48 5
imp 928 89
all 929
imp 930 89
imp 931 201
all 932
imp 415 114
imp 305 934
all 935
all 936
imp 863 852
all 938
imp 537 884
all 940
imp 941 852
imp 852 941
imp 943 89
imp 942 944
imp 945 89
imp 546 946
all 947
all 948
all 949
imp 816 853
all 951
+ 826 378
+ 831 381
= 953 954
imp 955 89
all 956
imp 957 89
imp 958 89
all 959
imp 960 89
+ 310 378
+ 137 381
= 962 963
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 961 970
imp 952 971
v n7
= 59 973
imp 974 89
all 975
imp 976 89
imp 977 853
all 978
* 17 377
* 973 5
+ 980 981
* 973 1
+ 836 983
= 982 984
imp 985 89
all 986
imp 987 89
imp 988 89
all 989
imp 990 89
+ 377 981
+ 122 983
= 992 993
imp 994 89
all 995
imp 996 89
imp 997 89
all 998
imp 999 89
imp 991 1000
imp 979 1001
all 1002
v n8
= 59 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 853
all 1009
* 1004 5
+ 831 1011
* 1004 1
+ 836 1013
= 1012 1014
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
+ 137 1011
+ 122 1013
= 1022 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 1021 1030
imp 1010 1031
all 1032
all 1033
hyp
spec 915 122 1035
spec 1034 17 1036
spec 1003 5 1037
spec 972 1 1038
imp 816 538
all 1040
imp 1041 89
imp 415 1042
imp 1043 89
imp 1044 89
imp 595 1045
imp 1046 89
imp 1047 89
all 1048
imp 977 538
all 1050
imp 1051 89
imp 415 1052
imp 1053 89
imp 1054 89
imp 816 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
spec 783 122 1035
spec 1060 1 1061
imp 816 884
all 1063
imp 1064 852
imp 852 1064
imp 1066 89
imp 1065 1067
imp 977 547
all 1069
imp 1070 89
imp 533 1071
imp 1072 89
imp 1073 89
imp 816 1074
imp 1075 89
imp 537 852
imp 977 1077
all 1078
imp 1079 852
imp 852 1079
imp 1081 89
imp 1080 1082
imp 1083 89
imp 1076 1084
imp 1008 538
all 1086
imp 1087 89
imp 415 1088
imp 1089 89
imp 1090 89
imp 977 1091
imp 1092 89
imp 1008 884
all 1094
imp 1095 852
imp 852 1095
imp 1097 89
imp 1096 1098
imp 1099 89
imp 1093 1100
all 1101
spec 949 137 1035
spec 1102 5 1103
spec 1085 1 1104
mp 1047 1105 1035
mp 1066 1035 1035
intro 1107
intro 1108
mp 1068 1106 1109
intro 1110
dne 1111
imp 1076 852
spec 1113 1 1035
mp 1047 1114 1035
mp 852 1112 1115
mp 1064 1035 1116
intro 1117
gen 1118
mp 1049 1062 1119
intro 1120
dne 1121
mp 901 1039 1122
+ 17 381
= 379 1124
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
refl 64
law 1132
+ 17 378
= 1134 382
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
* 1 17
refl 1142
law 1143
subst 1141 1142 1142 1144 1035
subst 1131 64 64 1133 1145
mp 910 1123 1146
intro 1147
intro 1148
gen 1149
gen 1150
gen 1151
gen 1152
intro 1153
spec 940 1 1035
mp 533 1035 1035
intro 1156
intro 1157
mp 545 1035 1158
intro 1159
dne 1160
mp 533 1155 1161
mp 543 1035 1035
intro 1163
intro 1164
mp 545 1035 1165
intro 1166
dne 1167
mp 415 1035 1035
intro 1169
intro 1170
mp 542 1168 1171
intro 1172
dne 1173
mp 415 1162 1174
intro 1175
mp 942 1035 1176
spec 938 1 1035
imp 537 533
imp 595 1179
= 70 122
imp 1181 89
all 1182
imp 1183 89
all 1180
imp 1185 89
imp 1184 1186
= 70 137
imp 1188 89
all 1189
imp 1190 89
imp 1187 89
imp 1192 89
imp 1191 1193
mp 1192 1035 1035
intro 1195
intro 1196
mp 1194 1035 1197
intro 1198
dne 1199
mp 1185 1035 1035
intro 1201
intro 1202
mp 1187 1200 1203
intro 1204
dne 1205
spec 1180 1 1206
mp 537 1207 1035
mp 533 1208 1035
subst 305 5 51 1035 1209
mp 863 1178 1210
intro 1211
intro 1212
gen 1213
intro 1214
mp 943 1177 1215
intro 1216
intro 1217
gen 1218
gen 1219
gen 1220
mp 950 1154 1221
intro 1222
spec 936 1 1035
spec 935 51 1224
mp 863 1225 1035
spec 97 1 1035
mp 97 1226 1227
intro 1228
gen 1229
mp 939 1223 1230
intro 1231
imp 499 89
= 8 122
imp 1234 89
all 1235
imp 1236 89
imp 1237 698
imp 131 1238
spec 224 5 1035
spec 1239 1 1240
imp 202 131
imp 282 1242
spec 926 5 1035
spec 1243 1 1244
mp 305 1245 1035
mp 202 1246 1035
mp 118 1241 1247
spec 926 1 1035
spec 925 5 1249
mp 415 1250 1035
mp 1233 1251 1035
mp 214 1248 1252
mp 114 1035 1253
intro 1254
= 1 5
refl 5
law 1257
subst 500 5 0 1035 1258
subst 114 0 5 1259 1035
intro 1260
= 48 17
imp 1262 89
all 1263
imp 1264 89
spec 932 5 1035
subst 533 1 0 1035 1035
mp 1265 1266 1267
mp 499 1261 1268
refl 1
law 1270
subst 1256 1 5 1269 1271
mp 114 1035 1272
intro 1273
mp 202 1255 1274
intro 1275
dne 1276
mp 114 1035 1277
intro 1278
subst 1256 1 0 1035 1271
subst 698 0 1 1280 1035
intro 1281
spec 932 1 1035
subst 415 5 0 1035 1035
mp 931 1283 1284
mp 201 1282 1285
mp 114 1035 1286
intro 1287
mp 1233 1279 1288
intro 1289
dne 1290
intro 1291
intro 1292
gen 1293
gen 1294
mp 937 1232 1295
intro 1296
spec 49 1 1035
* 0 5
= 1 1299
refl 48
law 1301
subst 1300 48 5 1035 1302
subst 698 48 0 1298 1303
mp 499 1035 1304
intro 1305
gen 1306
mp 930 1035 1307
intro 1308
dne 1309
intro 1310
gen 1311
mp 933 1297 1312
intro 1313
+ 158 1
= 1315 17
imp 1316 89
all 1317
imp 1318 89
= 123 158
imp 1320 89
all 1321
imp 1322 89
= 138 156
imp 1324 89
all 1325
imp 1326 89
= 157 5
imp 1328 89
all 1329
imp 1330 89
= 138 5
imp 1332 89
all 1333
imp 1334 89
imp 1331 1335
imp 1327 1336
+ 310 1
= 1338 17
imp 1339 89
all 1340
imp 1341 89
= 1338 5
imp 1343 89
all 1344
imp 1345 89
imp 118 1346
imp 1342 1347
all 1348
spec 135 17 1035
spec 1349 70 1350
spec 1337 5 1351
= 138 241
imp 1353 89
all 1354
imp 1355 89
imp 430 1356
spec 922 17 1035
spec 1357 1 1358
= 0 1
imp 1360 89
imp 1361 430
imp 112 1362
spec 220 0 1035
spec 1363 1 1364
spec 112 1 1035
mp 112 1365 1366
refl 0
law 1368
subst 201 0 1 1035 1369
mp 201 1035 1370
intro 1371
mp 1361 1367 1372
mp 430 1359 1373
mp 1323 1352 1374
= 158 1
imp 1376 1331
spec 120 70 1035
spec 1377 5 1378
mp 302 1379 1035
mp 1319 1375 1380
intro 1381
* 17 0
mul0 17
law 1384
= 158 270
refl 70
law 1387
subst 1386 1 0 1035 1388
subst 1376 1383 0 1385 1389
= 1 158
subst 1391 70 5 1035 1388
subst 698 70 0 1390 1392
mp 499 1035 1393
intro 1394
mp 202 1382 1395
mp 127 1035 1396
intro 1397
gen 1398
mp 304 1035 1399
intro 1400
dne 1401
intro 1402
intro 1403
gen 1404
gen 1405
mp 927 1314 1406
intro 1407
* 17 51
+ 1409 1
= 1410 69
imp 1411 89
all 1412
imp 1413 89
= 25 1409
imp 1415 89
all 1416
imp 1417 89
* 122 51
= 123 1419
imp 1420 89
all 1421
imp 1422 89
+ 1419 1
= 1424 5
imp 1425 89
all 1426
imp 1427 89
imp 1428 131
imp 1423 1429
= 138 17
imp 1431 89
all 1432
imp 1433 89
imp 118 1335
imp 1434 1435
all 1436
* 5 51
spec 135 5 1035
spec 1437 1438 1439
spec 1430 59 1440
= 5 1438
imp 698 131
spec 120 5 1035
spec 1443 1438 1444
= 1 1409
spec 53 5 1035
refl 1438
law 1448
subst 1446 1438 5 1447 1449
mp 1442 1445 1450
mp 1418 1441 1451
= 25 17
imp 1453 89
all 1454
imp 1455 89
= 123 122
imp 1457 89
all 1458
imp 1459 89
= 1424 158
imp 1461 89
all 1462
imp 1463 89
imp 430 1464
imp 1460 1465
= 138 137
imp 1467 89
all 1468
imp 1469 89
= 157 241
imp 1471 89
all 1472
imp 1473 89
imp 118 1474
imp 1470 1475
all 1476
= 1338 122
imp 1478 89
all 1479
imp 1480 89
* 310 17
+ 1482 1
= 1483 158
imp 1484 89
all 1485
imp 1486 89
imp 118 1487
imp 1481 1488
all 1489
all 1490
spec 167 5 1035
spec 1491 5 1492
spec 1477 51 1493
spec 1466 1 1494
spec 107 5 1035
mp 1456 1495 1496
mp 430 1497 1035
mp 1414 1452 1498
intro 1499
gen 1500
gen 1501
mp 923 1408 1502
intro 1503
= 314 69
imp 1505 89
all 1506
imp 1507 89
= 314 5
imp 1509 89
all 1510
imp 1511 89
imp 1508 1512
all 1513
* 122 377
+ 1515 981
+ 376 983
= 1516 1517
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
= 983 158
imp 1525 89
all 1526
imp 1527 89
imp 1528 305
all 1529
+ 377 69
+ 310 70
= 1531 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1530 1539
imp 1524 1540
all 1541
* 122 973
+ 1543 1011
+ 380 1013
= 1544 1545
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
= 1013 158
imp 1553 89
all 1554
imp 1555 89
imp 1556 305
all 1557
+ 973 69
= 1559 397
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1558 1566
imp 1552 1567
all 1568
all 1569
v n9
* 1571 5
+ 376 1572
* 1571 1
+ 380 1574
= 1573 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
= 1574 158
imp 1583 89
all 1584
imp 1585 89
imp 1586 305
all 1587
imp 1588 404
imp 1582 1589
all 1590
all 1591
all 1592
spec 410 122 1035
spec 1593 17 1594
spec 1570 5 1595
spec 1542 1 1596
spec 406 122 1597
mp 910 1598 1035
* 5 17
= 314 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 1512
imp 1512 1604
imp 1606 89
imp 1605 1607
imp 415 1077
all 1609
imp 840 415
imp 415 840
imp 1612 89
imp 1611 1613
imp 1614 89
imp 1610 1615
spec 898 1 1035
spec 897 5 1617
spec 1616 137 1618
mp 1064 1619 1035
mp 1605 1035 1035
intro 1621
intro 1622
mp 1608 1620 1623
intro 1624
dne 1625
= 381 5
imp 1627 89
all 1628
imp 1629 89
= 70 1142
spec 66 5 1035
spec 1631 1 1632
subst 1630 59 64 1633 1035
mp 1604 1626 1634
intro 1635
gen 1636
mp 1514 1599 1637
intro 1638
intro 1639
gen 1640
gen 1641
gen 1642
gen 1643
mp 916 1504 1644
intro 1645
spec 53 17 1035
= 59 158
imp 1648 89
all 1649
imp 1650 89
imp 533 863
imp 415 1652
all 1653
imp 1654 89
imp 859 1655
imp 1656 89
imp 1657 89
imp 97 1658
imp 1659 89
= 55 122
imp 1661 89
all 1662
imp 1663 89
imp 537 863
imp 533 1665
all 1666
imp 1667 89
imp 1664 1668
imp 1669 89
imp 1670 89
imp 859 1671
imp 1672 89
= 59 156
imp 1674 89
all 1675
imp 1676 89
= 59 682
imp 1678 89
all 1679
imp 1680 89
* 137 51
= 59 1682
imp 1683 89
all 1684
imp 1685 89
imp 1681 1686
imp 1677 1687
imp 1673 1688
= 55 137
imp 1690 89
all 1691
imp 1692 89
imp 595 863
imp 537 1694
all 1695
imp 1696 89
imp 1693 1697
imp 1698 89
imp 1699 89
imp 1664 1700
imp 1701 89
= 59 1409
imp 1703 89
all 1704
imp 1705 89
imp 835 1706
imp 840 1707
imp 1702 1708
all 1709
imp 816 537
imp 595 1711
all 1712
imp 1713 89
imp 808 1714
imp 1715 89
imp 1716 89
imp 812 1717
imp 1718 89
imp 830 840
imp 835 1720
imp 1719 1721
all 1722
all 1723
spec 847 1 1035
spec 846 5 1725
spec 1724 51 1726
spec 1710 17 1727
spec 1689 1 1728
spec 874 1 1035
spec 873 5 1730
mp 886 1731 1035
mp 1660 1729 1732
= 1142 70
spec 1649 17 1035
* 1 122
= 270 1736
spec 66 17 1035
spec 1737 1 1738
subst 1391 70 1142 1739 1388
mp 1734 1735 1740
intro 1741
mp 1651 1733 1742
mp 890 1743 1035
subst 305 1409 17 1647 1744
intro 1745
mp 891 1035 1746
= 70 241
imp 1748 89
all 1749
imp 1750 89
imp 1191 1751
spec 882 1 1035
spec 881 17 1753
spec 1752 5 1754
mp 533 1755 1035
intro 1756
mp 892 1747 1757
intro 1758
intro 1759
gen 1760
gen 1761
gen 1762
mp 899 1646 1763
intro 1764
= 243 624
imp 1766 89
all 1767
imp 1768 89
* 122 64
= 1770 69
spec 1767 64 1035
* 137 1600
= 1773 1
* 270 5
* 241 17
= 1776 1142
refl 1775
law 1778
subst 1777 270 17 1035 1779
= 1 1776
* 241 1
* 137 59
= 1782 1783
* 311 1
* 310 59
= 1785 1786
all 1787
spec 86 122 1035
spec 1788 1 1789
spec 1784 5 1790
subst 1781 1775 1770 1791 1779
subst 1774 1775 69 1780 1792
mp 1771 1772 1793
intro 1794
mp 1769 1035 1795
intro 1796
gen 1797
mp 273 1035 1798
intro 1799
dne 1800
intro 1801
gen 1802
gen 1803
gen 1804
mp 883 1765 1805
intro 1806
spec 97 5 1035
mp 859 1035 1808
mp 97 1035 1227
spec 850 1 1035
spec 849 51 1811
mp 533 1155 1035
mp 415 1813 1035
mp 852 1812 1814
intro 1815
intro 1816
gen 1817
mp 866 1810 1818
intro 1819
mp 869 1809 1820
intro 1821
intro 1822
gen 1823
gen 1824
mp 875 1807 1825
intro 1826
spec 92 5 1035
subst 282 5 1 1035 1828
intro 1829
gen 1830
gen 1831
mp 851 1827 1832
intro 1833
= 59 1515
imp 1835 89
all 1836
imp 1837 89
= 59 376
imp 1839 89
all 1840
imp 1841 89
* 137 973
= 59 1843
imp 1844 89
all 1845
imp 1846 89
* 137 377
= 59 1848
imp 1849 89
all 1850
imp 1851 89
imp 1852 415
imp 1847 1853
all 1854
imp 1855 89
imp 1842 1856
imp 1857 89
imp 1858 89
imp 1838 1859
imp 1860 89
imp 1861 89
all 1862
* 310 1004
= 59 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 538
all 1869
imp 1870 89
imp 415 1871
imp 1872 89
imp 1873 89
imp 1847 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
* 5 122
* 5 137
spec 783 1881 1035
spec 1879 1880 1882
= 70 380
imp 1884 89
all 1885
imp 1886 89
= 270 376
imp 1888 89
all 1889
imp 1890 89
= 270 1515
imp 1892 89
all 1893
imp 1894 89
mp 1858 1035 1035
intro 1896
intro 1897
mp 1860 1035 1898
intro 1899
dne 1900
mp 1855 1035 1035
intro 1902
intro 1903
mp 1857 1901 1904
intro 1905
dne 1906
spec 1854 17 1907
= 826 826
spec 1893 310 1035
refl 826
law 1911
mp 1909 1910 1912
intro 1913
mp 1895 1908 1914
= 831 831
spec 1889 137 1035
refl 831
law 1918
mp 1916 1917 1919
intro 1920
mp 1891 1915 1921
* 137 310
= 270 1923
imp 1924 89
all 1925
imp 1926 89
= 70 1923
imp 1928 89
all 1929
imp 1930 89
imp 282 365
imp 585 1932
= 314 17
imp 1934 89
all 1935
imp 1936 89
imp 305 1512
imp 1937 1938
all 1939
spec 788 17 1035
spec 1940 5 1941
spec 1933 380 1942
= 270 1848
imp 1944 89
all 1945
imp 1946 89
= 270 1843
imp 1948 89
all 1949
imp 1950 89
* 310 973
= 59 1952
imp 1953 89
all 1954
imp 1955 89
imp 1956 533
imp 1868 1957
= 70 1848
imp 1959 89
all 1960
imp 1961 89
all 1958
imp 1963 89
imp 1962 1964
= 70 1843
imp 1966 89
all 1967
imp 1968 89
imp 1965 89
imp 1970 89
imp 1969 1971
mp 1970 1035 1035
intro 1973
intro 1974
mp 1972 1035 1975
intro 1976
dne 1977
mp 1963 1035 1035
intro 1979
intro 1980
mp 1965 1978 1981
intro 1982
dne 1983
spec 1958 17 1984
mp 1951 1985 1035
mp 1947 1986 1035
mp 274 1943 1987
* 310 377
= 59 1989
imp 1990 89
all 1991
imp 1992 89
* 1482 1
= 1994 311
imp 1995 89
all 1996
imp 1997 89
imp 305 1998
* 377 17
* 2000 1
= 2001 378
imp 2002 89
all 2003
imp 2004 89
imp 305 2005
all 2006
spec 797 122 1035
spec 2007 1 2008
spec 1999 137 2009
imp 977 816
imp 1008 2011
= 314 377
imp 2013 89
all 2014
imp 2015 89
all 2012
imp 2017 89
imp 2016 2018
= 314 973
imp 2020 89
all 2021
imp 2022 89
imp 2019 89
imp 2024 89
imp 2023 2025
mp 2024 1035 1035
intro 2027
intro 2028
mp 2026 1035 2029
intro 2030
dne 2031
mp 2017 1035 1035
intro 2033
intro 2034
mp 2019 2032 2035
intro 2036
dne 2037
spec 2012 1 2038
= 1782 1843
imp 2040 89
all 2041
imp 2042 89
imp 735 89
= 137 0
imp 2045 89
imp 1998 305
imp 2046 2047
= 310 0
imp 2049 89
imp 2005 305
imp 2050 2051
all 2052
spec 803 122 1035
spec 2053 1 2054
spec 2048 377 2055
mp 2044 2056 1035
= 1 241
refl 270
law 2059
subst 2058 270 5 1035 2060
mp 1969 1035 1035
intro 2062
intro 2063
mp 1972 1035 2064
intro 2065
dne 2066
subst 1868 5 270 2061 2067
mp 2043 2057 2068
mp 977 2039 2069
= 1782 1848
imp 2071 89
all 2072
imp 2073 89
spec 2048 310 2055
mp 2044 2075 1035
mp 1962 1035 1035
intro 2077
intro 2078
mp 1965 1978 2079
intro 2080
dne 2081
subst 1956 5 270 2061 2082
mp 2074 2076 2083
mp 816 2070 2084
mp 595 2010 2085
subst 1993 270 5 1035 2086
mp 1931 1988 2087
mp 1927 1035 2088
intro 2089
gen 2090
mp 281 1922 2091
intro 2092
dne 2093
mp 1887 1035 2094
intro 2095
gen 2096
mp 1863 1883 2097
intro 2098
dne 2099
mp 840 1035 2100
intro 2101
= 1 836
= 1736 0
spec 49 17 1035
subst 2104 0 5 1259 2105
refl 1600
law 2107
subst 2103 1600 0 2106 2108
spec 102 1 1035
subst 305 0 1600 2109 2110
mp 840 1035 2111
intro 2112
mp 1233 2102 2113
intro 2114
dne 2115
intro 2116
intro 2117
intro 2118
gen 2119
gen 2120
gen 2121
gen 2122
gen 2123
mp 848 1834 2124
intro 2125
spec 272 1 1035
= 137 203
imp 2128 89
all 2129
spec 208 122 1035
mp 2044 2131 1035
= 158 17
* 158 203
= 2134 230
* 156 203
* 122 203
= 2136 2137
= 156 122
imp 2138 2139
* 310 122
* 2141 203
= 2142 231
= 2141 5
imp 2143 2144
all 2145
spec 239 158 1035
spec 2146 17 2147
spec 2140 1 2148
* 156 1
= 2150 270
* 156 310
= 2152 1
* 682 5
* 310 137
* 2155 17
= 2156 1
* 1 310
= 314 2158
spec 66 137 1035
spec 2159 17 2160
subst 2157 156 831 2161 1035
* 5 380
= 1 2156
* 380 5
* 1923 17
= 2166 1
* 122 1881
* 137 826
= 2169 1
* 1880 137
* 831 1
* 17 243
= 2172 2173
* 158 1
* 122 59
= 2175 2176
all 2177
spec 86 5 1035
spec 2178 122 2179
spec 2174 137 2180
* 158 137
= 2152 2158
* 1 137
= 243 2184
spec 66 122 1035
spec 2185 5 2186
refl 2182
law 2188
subst 2183 158 1880 2187 2189
= 1 2152
* 137 70
= 2150 2192
spec 1788 5 1789
spec 2193 137 2194
subst 2191 2182 2168 2195 2189
subst 2170 2182 2171 2190 2196
subst 2170 2171 2163 2181 2197
* 122 241
* 137 1482
= 2200 243
spec 2159 5 2160
refl 2199
law 2203
subst 2201 241 1881 2202 2204
* 1923 1
* 137 314
= 2206 2207
spec 1788 137 1789
spec 2208 5 2209
subst 2167 2199 2168 2205 2210
subst 2167 2168 2163 2198 2211
= 2156 1142
spec 2159 122 2160
refl 2154
law 2215
subst 2213 682 380 2214 2216
subst 2157 2165 2163 2212 2217
subst 2164 2154 2163 2218 2216
subst 2153 2171 2163 2181 2190
subst 2153 2163 2154 2219 2220
subst 2153 2154 831 2162 2221
subst 2151 137 203 1035 2222
mp 2135 2149 2223
mp 2133 1035 2224
intro 2225
gen 2226
mp 2130 2132 2227
intro 2228
dne 2229
mp 302 2127 2230
intro 2231
mp 274 1035 2232
intro 2233
gen 2234
mp 793 1035 2235
intro 2236
dne 2237
intro 2238
intro 2239
gen 2240
gen 2241
gen 2242
mp 804 2126 2243
intro 2244
* 682 1
= 2246 156
imp 2247 89
all 2248
imp 2249 89
spec 2248 1 1035
= 2154 1
* 122 70
* 137 158
= 2254 243
refl 2253
law 2256
subst 2255 70 5 1035 2257
* 1 836
= 1 2254
= 2254 1
* 122 1142
* 137 1880
= 2263 1
* 1 624
* 5 682
= 2266 59
spec 2185 17 2186
refl 2265
law 2269
subst 2267 624 836 2268 2270
* 1736 17
* 1881 1
* 5 243
= 2273 2274
spec 86 1 1035
spec 85 122 2276
spec 2275 17 2277
* 270 17
* 241 122
= 2280 1736
spec 2185 1 2186
refl 2279
law 2283
subst 2281 270 1736 2282 2284
= 1 2280
spec 1784 17 1790
subst 2286 2279 2262 2287 2284
subst 2264 2279 2272 2285 2288
subst 2264 2272 2265 2278 2289
subst 2264 2265 2259 2271 2290
subst 2255 70 1142 1739 2257
subst 2261 2262 2259 2291 2292
subst 2260 2253 2259 2293 2257
* 836 1
= 2165 1
* 17 1736
= 2168 1
* 1142 122
* 1880 1
* 5 270
= 2300 2301
spec 85 17 2276
spec 2302 122 2303
* 70 122
= 2182 2184
refl 2305
law 2307
subst 2306 70 1142 1739 2308
= 1 2182
all 1784
spec 86 17 1035
spec 2311 1 2312
spec 2177 122 2313
subst 2310 2305 2297 2314 2308
subst 2298 2305 2299 2309 2315
subst 2298 2299 2259 2304 2316
* 17 270
= 2199 270
refl 2318
law 2320
subst 2319 270 1736 2282 2321
* 380 1
* 122 243
= 2323 2324
spec 2311 122 2312
spec 2325 1 2326
subst 2296 2318 2297 2322 2327
subst 2296 2297 2259 2317 2328
= 2154 64
refl 790
law 2331
subst 2330 624 836 2268 2332
subst 2252 2295 2259 2329 2333
subst 2252 2259 2253 2294 2334
subst 2252 2253 158 2258 2335
mp 791 2251 2336
intro 2337
mp 2250 1035 2338
intro 2339
gen 2340
mp 304 1035 2341
intro 2342
dne 2343
intro 2344
gen 2345
gen 2346
gen 2347
mp 798 2245 2348
intro 2349
= 243 17
imp 2351 89
all 2352
imp 2353 89
= 314 122
imp 2355 89
all 2356
imp 2357 89
= 1783 17
spec 2356 59 1035
* 310 69
= 2361 1
* 1482 5
= 2363 1
= 2363 64
refl 1782
law 2366
subst 2365 241 122 1035 2367
subst 2364 270 17 1035 2368
= 1 2363
* 310 70
= 1994 2371
* 378 1
* 377 59
= 2373 2374
all 2375
spec 86 137 1035
spec 2376 5 2377
spec 2372 1 2378
subst 2370 1782 1783 2379 2367
subst 2362 1782 17 2369 2380
mp 2359 2360 2381
intro 2382
mp 2358 1035 2383
intro 2384
gen 2385
mp 273 1035 2386
intro 2387
dne 2388
mp 2354 1035 2389
intro 2390
gen 2391
mp 273 1035 2392
intro 2393
dne 2394
intro 2395
intro 2396
gen 2397
gen 2398
gen 2399
mp 789 2350 2400
intro 2401
imp 595 538
all 2403
imp 2404 89
imp 415 2405
imp 2406 89
imp 2407 89
imp 537 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 1460 2413
= 25 137
imp 2415 89
all 2416
imp 2417 89
imp 2418 778
all 2419
spec 781 5 1035
spec 2420 5 2421
spec 2414 1 2422
mp 1456 2423 1496
gen 2424
gen 2425
mp 784 2402 2426
intro 2427
= 25 438
imp 2429 89
all 2430
imp 2431 89
imp 2432 778
all 2433
all 2434
imp 781 2435
all 2436
= 25 0
imp 2438 89
all 2439
imp 2440 89
imp 2441 778
all 2442
all 2443
ind 781
imp 533 416
all 2446
imp 2447 89
imp 92 2448
imp 2449 89
imp 2450 89
imp 415 2451
imp 2452 89
spec 776 1 1035
= 70 17
imp 2455 89
all 2456
imp 2457 89
imp 533 533
imp 415 2459
all 2460
imp 2461 89
imp 2458 2462
imp 2463 89
imp 2464 89
imp 305 2465
imp 2466 89
spec 268 5 1035
mp 2441 2468 1035
subst 500 5 0 2469 1258
spec 424 1 1035
subst 2467 0 5 2470 2471
mp 2453 2454 2472
intro 2473
intro 2474
gen 2475
gen 2476
mp 2444 2445 2477
imp 475 1256
= 482 17
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
imp 460 2484
imp 2485 89
imp 481 2486
imp 2487 89
imp 2479 2488
imp 2489 89
imp 2490 89
all 2491
spec 525 1 1035
spec 524 5 2493
imp 765 89
all 2495
imp 2496 89
imp 612 89
all 2498
= 8 137
imp 2500 89
all 2501
imp 2502 89
= 25 310
imp 2504 89
all 2505
imp 2506 89
imp 2507 778
= 25 377
imp 2509 89
all 2510
imp 2511 89
imp 2512 778
all 2513
spec 2514 1 1035
spec 2508 17 2515
= 7 655
imp 2517 89
all 2518
imp 2519 89
spec 528 1 1035
spec 527 122 2521
= 123 655
imp 2523 89
all 2524
imp 2525 89
imp 1335 196
imp 745 2527
= 677 17
imp 2529 89
all 2530
imp 2531 89
= 677 5
imp 2533 89
all 2534
imp 2535 89
imp 118 2536
imp 2532 2537
all 2538
spec 135 203 1035
spec 2539 17 2540
spec 2528 438 2541
mp 2487 1035 1035
intro 2543
intro 2544
mp 2489 1035 2545
intro 2546
dne 2547
= 0 17
imp 2549 89
= 2 122
imp 2551 89
all 2552
imp 2553 89
spec 1363 17 1364
spec 112 17 1035
mp 2554 2555 2556
subst 201 0 17 1035 1369
mp 475 1035 2558
intro 2559
mp 2550 2557 2560
mp 481 2548 2561
mp 460 1035 1035
intro 2563
intro 2564
mp 2485 2562 2565
intro 2566
dne 2567
mp 460 2542 2568
mp 2526 2569 1035
mp 2520 2522 2570
mp 2503 2516 2571
imp 816 596
all 2573
imp 2574 89
imp 537 2575
imp 2576 89
imp 2577 89
imp 595 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
spec 2581 1 1035
= 17 122
imp 2045 2585
= 426 310
imp 2587 89
all 2588
imp 2589 89
+ 314 122
= 2591 137
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 681 2596
imp 2597 89
imp 2590 2598
imp 2599 89
imp 2586 2600
imp 2601 89
imp 816 415
imp 537 2603
all 2604
imp 2605 89
imp 595 2606
imp 2607 89
imp 2608 89
imp 533 2609
imp 2610 89
imp 2611 2580
imp 2602 2612
= 5 137
imp 2049 2614
= 426 377
imp 2616 89
all 2617
imp 2618 89
= 179 377
imp 2620 89
all 2621
imp 2622 89
+ 381 17
= 2624 310
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
imp 2623 2629
imp 2630 89
imp 2619 2631
imp 2632 89
imp 2615 2633
imp 2634 89
imp 977 415
imp 533 2636
all 2637
imp 2638 89
imp 816 2639
imp 2640 89
imp 2641 89
imp 415 2642
imp 2643 89
imp 977 2603
all 2645
imp 2646 89
imp 595 2647
imp 2648 89
imp 2649 89
imp 816 2650
imp 2651 89
imp 2644 2652
imp 2635 2653
all 2654
= 377 0
imp 2656 736
= 426 973
imp 2658 89
all 2659
imp 2660 89
= 179 973
imp 2662 89
all 2663
imp 2664 89
+ 983 17
= 2666 122
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
imp 2665 2671
imp 2672 89
imp 2661 2673
imp 2674 89
imp 2657 2675
imp 2676 89
imp 1008 415
imp 533 2678
all 2679
imp 2680 89
imp 977 2681
imp 2682 89
imp 2683 89
imp 415 2684
imp 2685 89
imp 1008 547
all 2687
imp 2688 89
imp 533 2689
imp 2690 89
imp 2691 89
imp 977 2692
imp 2693 89
imp 2686 2694
imp 2677 2695
all 2696
all 2697
spec 770 122 1035
spec 2698 17 2699
spec 2655 5 2700
spec 2613 1 2701
mp 757 2702 1035
mp 612 2703 1035
mp 765 2584 2704
intro 2705
mp 2583 1035 2706
intro 2707
gen 2708
mp 2499 2572 2709
intro 2710
dne 2711
mp 2497 1035 2712
intro 2713
gen 2714
mp 2492 2494 2715
intro 2716
dne 2717
mp 778 1035 2718
intro 2719
subst 2467 0 5 1259 2471
mp 2453 2454 2721
intro 2722
mp 778 1035 2723
intro 2724
mp 1233 2720 2725
intro 2726
dne 2727
intro 2728
gen 2729
gen 2730
intro 2731
gen 2732
mp 2437 2478 2733
mp 782 2428 2734
intro 2735
imp 595 2603
all 2737
imp 2738 89
imp 595 2739
imp 2740 89
imp 2741 89
imp 537 2742
imp 2743 89
imp 2744 2580
imp 533 2603
all 2746
imp 2747 89
imp 595 2748
imp 2749 89
imp 2750 89
imp 415 2751
imp 2752 89
imp 1047 2753
all 2754
spec 558 17 1035
spec 2755 122 2756
spec 2745 1 2757
+ 137 314
= 560 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
+ 137 378
+ 310 381
= 2767 2768
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2611 2744
imp 2775 2776
+ 310 981
= 2778 993
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 595 2636
all 2786
imp 2787 89
imp 816 2788
imp 2789 89
imp 2790 89
imp 537 2791
imp 2792 89
imp 2793 2644
imp 2785 2794
all 2795
imp 537 2678
all 2797
imp 2798 89
imp 977 2799
imp 2800 89
imp 2801 89
imp 533 2802
imp 2803 89
imp 2804 2686
imp 1030 2805
all 2806
all 2807
spec 617 122 1035
spec 2808 5 2809
spec 2796 17 2810
spec 2777 1 2811
imp 2045 476
+ 314 5
= 2814 137
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
imp 691 2819
imp 2820 89
imp 2590 2821
imp 2822 89
imp 2813 2823
imp 2824 89
= 1134 2768
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2825 2832
= 1 137
imp 499 2834
= 510 310
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
imp 509 2840
imp 2841 89
imp 505 2842
imp 2843 89
imp 2835 2844
imp 2845 89
+ 377 270
= 293 2847
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2846 2854
all 2855
spec 733 17 1035
spec 2856 122 2857
spec 2833 5 2858
mp 757 2859 1035
mp 2766 2812 2860
mp 612 2861 1035
mp 604 2758 2862
intro 2863
intro 2864
gen 2865
gen 2866
gen 2867
gen 2868
mp 771 2736 2869
intro 2870
imp 475 201
= 1315 137
imp 2873 89
imp 623 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 481 2879
imp 2880 89
imp 2872 2881
imp 2882 89
imp 2883 89
all 2884
= 461 310
imp 2886 89
imp 460 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 505 2892
imp 2893 89
imp 642 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
spec 650 17 1035
spec 2899 5 2900
+ 310 243
= 242 2902
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
spec 2907 1 1035
+ 5 70
+ 122 1383
= 2911 2912
spec 725 0 1035
= 293 1
+ 158 17
= 2916 1
* 122 0
+ 137 2918
= 1 2919
= 2919 1
+ 122 0
add0 122
law 2923
= 2919 138
refl 2912
law 2926
subst 2925 1383 0 1385 2927
subst 2921 2922 122 2924 2928
subst 2920 2912 122 2929 2927
= 5 122
imp 475 2931
= 179 122
imp 2933 89
all 2934
imp 2935 89
+ 270 17
= 2937 137
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2936 2942
imp 2943 89
imp 481 2944
imp 2945 89
imp 2932 2946
imp 2947 89
imp 735 499
= 157 310
imp 2950 89
imp 691 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 741 2956
imp 2957 89
imp 2949 2958
imp 2959 89
imp 735 2834
+ 243 5
= 2962 310
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
imp 623 2967
imp 2968 89
imp 741 2969
imp 2970 89
imp 2961 2971
imp 2972 89
imp 2973 2873
imp 2960 2974
imp 2045 499
= 7 377
imp 2977 89
all 2978
imp 2979 89
= 1483 377
imp 2981 89
imp 2980 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2590 2987
imp 2988 89
imp 2976 2989
imp 2990 89
= 1 310
imp 2045 2992
= 2814 377
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 691 2998
imp 2999 89
imp 2590 3000
imp 3001 89
imp 2993 3002
imp 3003 89
imp 3004 693
imp 2991 3005
all 3006
= 625 973
imp 3008 89
imp 623 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 481 3014
imp 3015 89
imp 619 3016
imp 3017 89
= 1 377
imp 475 3019
= 482 973
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
imp 460 3025
imp 3026 89
imp 481 3027
imp 3028 89
imp 3020 3029
imp 3030 89
= 461 377
imp 3031 3032
imp 3018 3033
all 3034
all 3035
spec 721 122 1035
spec 3036 17 3037
spec 3007 1 3038
spec 2975 5 3039
mp 2883 3040 1035
mp 2948 3041 1035
subst 2917 122 2912 2930 3042
+ 1142 5
= 1 2916
= 2916 42
refl 510
law 3047
subst 3046 70 1142 1739 3048
subst 3045 510 3044 3049 3048
+ 5 1142
= 25 42
spec 15 5 1035
spec 3052 1142 3053
= 293 25
refl 2911
law 3056
subst 3055 70 1142 1739 3057
subst 2915 3051 3044 3054 3058
subst 2915 3044 510 3050 3059
subst 2915 510 2912 3043 3060
mp 2913 2914 3061
intro 3062
mp 727 2910 3063
intro 3064
mp 2909 1035 3065
intro 3066
gen 3067
mp 2885 2901 3068
intro 3069
dne 3070
intro 3071
gen 3072
gen 3073
gen 3074
mp 734 2871 3075
intro 3076
imp 735 475
+ 682 1
= 3079 310
imp 3080 89
imp 691 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 741 3086
imp 3087 89
imp 3078 3088
imp 3089 89
imp 2973 629
imp 3090 3091
imp 741 3092
imp 3004 696
imp 2991 3094
imp 2590 3095
all 3096
imp 3032 89
imp 460 3098
imp 3099 89
imp 3031 3100
imp 3018 3101
imp 481 3102
all 3103
all 3104
spec 715 122 1035
spec 3105 17 3106
spec 3097 5 3107
spec 3093 1 3108
mp 481 3109 2561
mp 636 3110 1035
mp 493 3111 1035
mp 462 1035 1035
intro 3113
intro 3114
mp 464 3112 3115
intro 3116
dne 3117
mp 462 1035 3118
intro 3119
+ 624 5
= 3121 1
mp 477 1035 1035
intro 3123
intro 3124
mp 492 1035 3125
intro 3126
dne 3127
mp 475 3128 1035
spec 3 1 1035
= 3121 13
= 624 1
spec 49 5 1035
= 624 1142
refl 69
law 3135
subst 3134 17 0 1035 3136
subst 3132 1299 0 3133 3137
refl 461
law 3139
subst 3131 69 0 3138 3140
subst 3122 2 1 3130 3141
subst 3122 1 122 3129 3142
mp 462 1035 3143
intro 3144
mp 799 3120 3145
intro 3146
dne 3147
intro 3148
intro 3149
gen 3150
gen 3151
gen 3152
gen 3153
mp 722 3077 3154
intro 3155
mp 633 1035 1035
intro 3157
intro 3158
mp 635 1035 3159
intro 3160
dne 3161
mp 481 3162 1035
= 3121 137
imp 3164 89
imp 745 3165
imp 3166 89
= 746 310
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
imp 745 3172
imp 3173 89
imp 681 3169
imp 3175 89
+ 2155 1
= 3177 377
imp 3178 89
imp 2980 3179
imp 3180 89
= 122 1
imp 736 89
imp 3182 3183
= 179 310
imp 3185 89
all 3186
imp 3187 89
+ 682 5
= 3189 310
imp 3190 89
imp 3188 3191
imp 3192 89
= 677 377
imp 3194 89
all 3195
imp 3196 89
+ 2155 17
= 3198 377
imp 3199 89
imp 3197 3200
imp 3201 89
+ 311 1
= 3203 377
imp 3204 89
imp 2980 3205
imp 3206 89
= 137 5
imp 3208 699
imp 3209 89
imp 3207 3210
imp 3202 3211
= 656 973
imp 3213 89
all 3214
imp 3215 89
* 377 310
+ 3217 122
= 3218 973
imp 3219 89
imp 3216 3220
imp 3221 89
= 7 973
imp 3223 89
all 3224
imp 3225 89
+ 378 1
= 3227 973
imp 3228 89
imp 3226 3229
imp 3230 89
= 310 5
imp 3182 89
imp 3232 3233
imp 3234 89
imp 3231 3235
imp 3222 3236
all 3237
= 677 1004
imp 3239 89
all 3240
imp 3241 89
* 973 377
+ 3243 17
= 3244 1004
imp 3245 89
imp 3242 3246
imp 3247 89
= 7 1004
imp 3249 89
all 3250
imp 3251 89
+ 981 1
= 3253 1004
imp 3254 89
imp 3252 3255
imp 3256 89
= 377 5
imp 3258 699
imp 3259 89
imp 3257 3260
imp 3248 3261
all 3262
all 3263
= 677 1571
imp 3265 89
all 3266
imp 3267 89
* 1004 122
+ 3269 17
= 3270 1571
imp 3271 89
imp 3268 3272
imp 3273 89
= 7 1571
imp 3275 89
all 3276
imp 3277 89
+ 1011 1
= 3279 1571
imp 3280 89
imp 3278 3281
imp 3282 89
imp 3283 701
imp 3274 3284
all 3285
all 3286
all 3287
v n10
= 683 3289
imp 3290 89
imp 681 3291
imp 3292 89
= 692 3289
imp 3294 89
imp 691 3295
imp 3296 89
imp 3297 701
imp 3293 3298
all 3299
all 3300
all 3301
all 3302
spec 708 310 1035
spec 3303 137 3304
spec 3288 122 3305
spec 3264 5 3306
spec 3238 1 3307
spec 3212 17 3308
mp 3193 3309 1035
mp 3176 3310 1035
mp 736 1035 1035
intro 3312
intro 3313
mp 3184 3311 3314
intro 3315
dne 3316
subst 3181 5 17 3317 1035
intro 3318
mp 681 1035 1035
mp 3168 3320 1035
intro 3321
mp 3176 3319 3322
mp 687 1035 3323
intro 3324
gen 3325
mp 3170 1035 3326
intro 3327
dne 3328
intro 3329
mp 3171 1035 1035
intro 3331
intro 3332
mp 3173 1035 3333
intro 3334
dne 3335
mp 3171 3330 3336
intro 3337
mp 745 1035 1035
intro 3339
intro 3340
mp 3173 1035 3341
intro 3342
dne 3343
mp 745 3338 3344
intro 3345
imp 735 2614
imp 741 3174
imp 3348 89
imp 3347 3349
mp 3348 1035 1035
intro 3351
intro 3352
mp 3350 1035 3353
intro 3354
dne 3355
mp 741 3356 1035
mp 3174 3346 3357
intro 3358
mp 626 1035 1035
intro 3360
intro 3361
mp 628 1035 3362
intro 3363
dne 3364
mp 626 3359 3365
intro 3366
mp 623 1035 1035
intro 3368
intro 3369
mp 628 1035 3370
intro 3371
dne 3372
mp 623 3367 3373
intro 3374
mp 629 3375 1035
mp 3167 1035 3376
intro 3377
gen 3378
mp 631 3163 3379
intro 3380
dne 3381
intro 3382
intro 3383
intro 3384
gen 3385
gen 3386
gen 3387
gen 3388
mp 716 3156 3389
intro 3390
= 310 203
imp 3392 89
all 3393
spec 431 137 1035
= 426 438
imp 3396 89
all 3397
imp 3398 89
= 426 655
imp 3400 89
all 3401
imp 3402 89
= 656 5
imp 3404 89
all 3405
imp 3406 89
imp 3407 430
imp 3403 3408
imp 118 430
imp 505 3410
all 3411
spec 135 51 1035
spec 3412 178 3413
spec 3409 137 3414
imp 112 436
spec 185 0 1035
spec 3416 17 3417
mp 2554 3418 2556
mp 3399 3415 3419
intro 3320
intro 3421
mp 686 1035 3422
intro 3423
dne 3424
mp 681 3420 3425
mp 2590 3395 3426
= 137 17
imp 697 89
imp 3428 3429
imp 3430 89
= 656 6
imp 3432 89
all 3433
imp 3434 89
* 203 137
+ 3436 122
= 3437 377
imp 3438 89
imp 3435 3439
imp 3440 89
* 203 17
+ 3442 5
= 3443 377
imp 3444 89
imp 183 3445
imp 3446 89
= 123 310
imp 3448 89
all 3449
imp 3450 89
+ 377 1
= 3452 5
imp 3453 89
all 3454
imp 3455 89
= 8 377
imp 3457 89
all 3458
imp 3459 89
= 310 1
imp 3460 3461
imp 3456 3462
spec 224 137 1035
spec 3463 17 3464
= 677 178
imp 3466 89
all 3467
imp 3468 89
* 6 122
+ 3470 17
= 3471 973
+ 58 137
= 3473 973
imp 3474 2503
imp 3472 3475
imp 3469 3476
= 656 438
imp 3478 89
all 3479
imp 3480 89
* 178 5
+ 3482 122
= 3483 1004
* 178 1
+ 3485 310
= 3486 1004
imp 3487 214
imp 3484 3488
imp 3481 3489
all 3490
+ 657 1
= 3492 655
imp 3493 89
all 3494
imp 3495 89
* 438 5
+ 3497 137
= 3498 1571
+ 443 17
= 3500 1571
imp 3501 214
imp 3499 3502
imp 3496 3503
all 3504
all 3505
= 663 3289
= 666 3289
imp 3508 214
imp 3507 3509
imp 661 3510
all 3511
all 3512
all 3513
v n11
= 663 3515
= 666 3515
imp 3517 214
imp 3516 3518
imp 661 3519
all 3520
all 3521
all 3522
all 3523
spec 675 377 1035
spec 3524 1 3525
spec 3514 5 3526
spec 3506 122 3527
spec 3491 17 3528
spec 3477 137 3529
mp 183 3530 1035
mp 3444 3531 1035
mp 3438 3532 1035
mp 1481 3465 3533
= 3492 178
imp 3535 89
all 3536
imp 3537 89
* 6 310
+ 3539 137
= 3540 973
+ 58 17
= 3542 973
imp 3543 3460
imp 3541 3544
imp 3538 3545
s 377
+ 3547 1
= 3548 438
imp 3549 89
all 3550
imp 3551 89
+ 3482 310
= 3553 1004
+ 3485 122
= 3555 1004
imp 3556 214
imp 3554 3557
imp 3552 3558
all 3559
s 973
+ 3561 1
= 3562 655
imp 3563 89
all 3564
imp 3565 89
+ 3497 377
= 3567 1571
imp 3568 3502
imp 3566 3569
all 3570
all 3571
spec 3514 122 3526
spec 3572 5 3573
spec 3560 137 3574
spec 3546 17 3575
mp 3435 3576 1035
mp 3438 3577 1035
mp 3444 3578 1035
mp 3451 3534 3579
mp 3428 1035 3580
+ 3436 5
= 3437 3582
+ 1 137
= 3584 42
imp 3585 3428
+ 1 310
= 3587 13
imp 3588 3232
all 3589
spec 46 122 1035
spec 3590 5 3591
spec 3586 3436 3592
= 3540 1
= 973 1
= 3471 3542
refl 137
law 3597
subst 2992 137 17 3580 3598
refl 3443
law 3600
subst 3596 17 137 3599 3601
= 1 3471
subst 3603 3443 377 1035 3601
subst 3595 3443 3582 3602 3604
subst 3594 377 3582 3605 1035
mp 3583 3593 3606
mp 697 3581 3607
intro 3608
intro 3609
mp 3444 1035 1035
intro 3611
intro 3612
mp 3446 1035 3613
intro 3614
dne 3615
mp 3444 3610 3616
intro 3617
mp 183 1035 1035
intro 3619
intro 3620
mp 3446 1035 3621
intro 3622
dne 3623
mp 183 3618 3624
intro 3625
+ 1736 17
= 3627 973
imp 3628 89
imp 2536 3629
imp 3630 89
subst 3631 310 203 1035 1035
mp 3447 3626 3632
intro 3633
mp 3438 1035 1035
intro 3635
intro 3636
mp 3440 1035 3637
intro 3638
dne 3639
mp 3438 3634 3640
intro 3641
mp 3435 1035 1035
intro 3643
intro 3644
mp 3440 1035 3645
intro 3646
dne 3647
mp 3435 3642 3648
intro 3649
= 3492 5
imp 3651 89
all 3652
imp 3653 89
+ 2158 137
= 3655 973
imp 3656 89
imp 3654 3657
imp 3658 89
subst 3659 310 203 1035 1035
mp 3441 3650 3660
mp 3431 1035 3661
intro 3662
gen 3663
mp 3394 3427 3664
intro 3665
dne 3666
intro 3667
intro 3668
gen 3669
gen 3670
gen 3671
gen 3672
gen 3673
gen 3674
mp 709 3391 3675
intro 3676
* 657 17
+ 3678 137
s 3679
+ 3680 1
= 3681 3679
imp 3682 89
all 3683
imp 3684 89
spec 191 663 1035
* 657 5
+ 3687 122
+ 3688 1
= 3689 3679
imp 3690 89
all 3691
imp 3692 89
= 3681 3688
imp 3694 89
all 3695
imp 3696 89
* 3547 122
+ 3698 310
s 3699
+ 3700 1
* 3547 17
+ 3702 137
= 3701 3703
imp 3704 89
all 3705
imp 3706 89
+ 3703 1
= 3708 5
imp 3709 89
all 3710
imp 3711 89
= 3701 5
imp 3713 89
all 3714
imp 3715 89
imp 3712 3716
imp 3707 3717
* 3561 137
+ 3719 377
s 3720
+ 3721 1
= 3722 17
imp 3723 89
all 3724
imp 3725 89
= 3722 5
imp 3727 89
all 3728
imp 3729 89
imp 118 3730
imp 3726 3731
all 3732
s 663
spec 135 3734 1035
spec 3733 666 3735
spec 3718 663 3736
+ 3678 657
+ 3738 1
= 3739 3688
imp 3740 89
all 3741
imp 3742 89
= 3681 3738
imp 3744 89
all 3745
imp 3746 89
+ 3698 3547
= 3701 3748
imp 3749 89
all 3750
imp 3751 89
+ 3748 1
= 3753 5
imp 3754 89
all 3755
imp 3756 89
imp 3757 3716
imp 3752 3758
+ 662 655
spec 3733 3760 3735
spec 3759 666 3761
+ 3678 655
+ 3763 1
= 3764 3738
imp 3765 89
all 3766
imp 3767 89
= 3681 3763
imp 3769 89
all 3770
imp 3771 89
+ 3698 657
= 3701 3773
imp 3774 89
all 3775
imp 3776 89
+ 3773 1
= 3778 5
imp 3779 89
all 3780
imp 3781 89
imp 3782 3716
imp 3777 3783
+ 662 438
spec 3733 3785 3735
spec 3784 3760 3786
= 3734 3785
= 3680 1
imp 3789 3716
spec 120 3734 1035
spec 3790 3785 3791
= 1 3763
addS 662 122
law 3794
refl 3785
law 3796
subst 3793 3785 3734 3795 3797
mp 3788 3792 3798
mp 3772 3787 3799
+ 3678 1
= 3801 3678
imp 3802 89
all 3803
imp 3804 89
+ 3698 1
= 3806 3698
imp 3807 89
all 3808
imp 3809 89
+ 3698 5
= 3778 3811
imp 3812 89
all 3813
imp 3814 89
imp 3654 3815
imp 3810 3816
+ 3719 1
= 3818 3719
imp 3819 89
all 3820
imp 3821 89
+ 3719 17
+ 3823 1
+ 3719 5
= 3824 3825
imp 3826 89
all 3827
imp 3828 89
imp 118 3829
imp 3822 3830
all 3831
s 1004
* 3833 310
+ 3834 1
= 3835 122
imp 3836 89
all 3837
imp 3838 89
+ 3834 17
+ 3840 1
= 3841 145
imp 3842 89
all 3843
imp 3844 89
imp 118 3845
imp 3839 3846
all 3847
all 3848
spec 154 662 1035
spec 3849 662 3850
spec 3832 438 3851
spec 3817 655 3852
spec 107 662 1035
mp 3805 3853 3854
mp 661 3855 1035
mp 3768 3800 3856
mp 3747 3762 3857
+ 3687 1
= 3859 3688
imp 3860 89
all 3861
imp 3862 89
= 3739 3687
imp 3864 89
all 3865
imp 3866 89
= 3753 3702
imp 3868 89
all 3869
imp 3870 89
+ 3702 1
= 3872 5
imp 3873 89
all 3874
imp 3875 89
imp 3876 3757
imp 3871 3877
+ 3719 3561
+ 3879 1
= 3880 17
imp 3881 89
all 3882
imp 3883 89
= 3880 5
imp 3885 89
all 3886
imp 3887 89
imp 118 3888
imp 3884 3889
all 3890
spec 135 3760 1035
spec 3891 665 3892
spec 3878 666 3893
* 657 178
+ 3895 1
= 3896 3687
imp 3897 89
all 3898
imp 3899 89
= 3739 3895
imp 3901 89
all 3902
imp 3903 89
* 3547 438
= 3753 3905
imp 3906 89
all 3907
imp 3908 89
+ 3905 1
= 3910 5
imp 3911 89
all 3912
imp 3913 89
imp 3914 3757
imp 3909 3915
* 655 6
spec 3891 3917 3892
spec 3916 665 3918
= 3760 3917
= 3738 1
imp 3921 3757
spec 120 3760 1035
spec 3922 3917 3923
= 1 3895
mulS 655 5
law 3926
refl 3917
law 3928
subst 3925 3917 3760 3927 3929
mp 3920 3924 3930
mp 3904 3919 3931
= 3492 657
imp 3933 89
all 3934
imp 3935 89
= 3548 3547
imp 3937 89
all 3938
imp 3939 89
* 3547 5
= 3910 3941
imp 3942 89
all 3943
imp 3944 89
imp 2536 3945
imp 3940 3946
= 3562 3561
imp 3948 89
all 3949
imp 3950 89
* 3561 17
+ 3952 1
* 3561 5
= 3953 3954
imp 3955 89
all 3956
imp 3957 89
imp 118 3958
imp 3951 3959
all 3960
+ 3833 1
= 3962 122
imp 3963 89
all 3964
imp 3965 89
* 3833 17
+ 3967 1
= 3968 158
imp 3969 89
all 3970
imp 3971 89
imp 118 3972
imp 3966 3973
all 3974
all 3975
spec 167 655 1035
spec 3976 655 3977
spec 3961 6 3978
spec 3947 1 3979
spec 107 655 1035
mp 3936 3980 3981
mp 196 3982 1035
mp 3900 3932 3983
mp 3867 3894 3984
= 666 666
spec 3861 17 1035
refl 666
law 3988
mp 3986 3987 3989
intro 3990
mp 3863 3985 3991
mp 3743 3858 3992
mp 3697 3737 3993
= 666 663
= 3688 1
imp 3996 3712
spec 120 666 1035
spec 3997 663 3998
= 1 3679
refl 663
law 4001
subst 4000 663 310 1035 4002
subst 3996 310 663 4003 1035
mp 3995 3999 4004
mp 3693 3994 4005
mp 3685 3686 4006
intro 4007
imp 214 89
spec 653 1 1035
spec 652 5 4010
mp 4009 4011 1035
mp 196 4008 4012
intro 4013
dne 4014
intro 4015
intro 4016
intro 4017
gen 4018
gen 4019
gen 4020
gen 4021
gen 4022
gen 4023
mp 676 3677 4024
intro 4025
imp 1256 89
spec 220 1 1035
spec 219 5 4028
imp 131 89
imp 4030 1237
spec 216 5 1035
spec 4031 1 4032
mp 210 4033 1035
mp 214 4029 4034
spec 1443 1 1444
subst 1256 1 5 1035 1271
mp 114 4036 4037
mp 118 1035 4038
intro 4039
mp 4027 4035 4040
intro 4041
gen 4042
gen 4043
mp 654 4026 4044
intro 4045
= 461 137
imp 4047 89
imp 460 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 430 4056
spec 473 5 1035
spec 4057 1 4058
mp 430 4059 1373
imp 2885 89
imp 735 201
imp 696 89
all 4063
imp 4064 89
imp 741 4065
imp 4066 89
imp 4062 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
spec 4070 5 1035
imp 629 3090
imp 696 2991
all 4075
imp 3100 3018
all 4077
all 4078
spec 640 122 1035
spec 4079 17 4080
spec 4076 5 4081
spec 4074 1 4082
mp 465 4083 1035
mp 636 4073 4084
intro 4085
mp 4072 1035 4086
intro 4087
gen 4088
mp 467 1035 4089
intro 4090
dne 4091
mp 4061 1035 4092
intro 4093
gen 4094
mp 470 4060 4095
intro 4096
dne 4097
mp 649 1035 4098
intro 4099
= 0 0
imp 201 4101
* 5 0
+ 4103 1
= 4104 17
imp 4105 89
imp 509 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 430 4111
imp 4112 89
imp 4102 4113
imp 4114 89
spec 647 0 1035
intro 1369
mp 4102 1035 4117
imp 430 1361
spec 199 0 1035
spec 4119 1 4120
mp 430 4121 1035
mp 1360 4122 1280
intro 4123
dne 4124
intro 4125
mp 4112 4118 4126
intro 4127
mp 4115 4116 4128
intro 4129
mp 649 1035 4130
intro 4131
mp 202 4100 4132
intro 4133
dne 4134
gen 4135
gen 4136
mp 651 4046 4137
intro 4138
spec 4119 17 4120
= 426 178
imp 4141 89
all 4142
imp 4143 89
imp 196 430
imp 4144 4145
spec 3412 203 3413
spec 4146 17 4147
spec 3416 1 3417
mp 112 4149 1366
mp 436 4148 4150
mp 464 1035 2565
intro 4152
dne 4153
mp 460 4151 4154
mp 481 4140 4155
refl 17
law 4157
subst 476 17 0 1035 4158
mp 2549 4156 4159
intro 4160
dne 4161
intro 4162
mp 619 1035 4163
spec 630 1 1035
mp 465 4165 1035
intro 4166
intro 4167
mp 633 4164 4168
intro 4169
intro 4170
gen 4171
gen 4172
gen 4173
gen 4174
mp 641 4139 4175
intro 4176
+ 122 69
+ 0 70
= 4178 4179
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
spec 307 1 1035
spec 306 5 4187
+ 137 69
= 4189 4179
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
= 4178 397
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
+ 137 158
+ 310 270
= 4204 4205
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
+ 310 158
+ 17 270
= 4213 4214
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
= 4204 4214
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4221 4228
imp 4212 4229
+ 310 241
= 4231 253
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
= 4231 244
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 251 4245
imp 4238 4246
all 4247
spec 580 1 1035
spec 579 5 4249
spec 4248 17 4250
spec 4230 0 4251
+ 122 70
= 4189 4253
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
= 293 4205
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4221 4267
spec 263 1 1035
spec 262 17 4269
spec 4268 5 4270
= 70 310
imp 4272 89
all 4273
imp 4274 89
= 962 1124
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 4221
imp 4275 4283
= 270 377
imp 4285 89
all 4286
imp 4287 89
+ 122 981
+ 17 983
= 4289 4290
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 251
imp 4288 4298
all 4299
spec 590 1 1035
spec 589 122 4301
spec 4300 17 4302
spec 4284 5 4303
mp 601 1035 1035
intro 4305
intro 4306
mp 603 1035 4307
intro 4308
dne 4309
mp 537 1035 1035
intro 4311
intro 4312
mp 600 4310 4313
intro 4314
dne 4315
mp 537 4304 4316
mp 331 4317 1035
mp 4260 4271 4318
mp 4203 4252 4319
spec 343 1 1035
spec 342 17 4321
mp 603 1035 1158
intro 4323
dne 4324
mp 533 4322 4325
mp 4196 4320 4326
mp 4186 4188 4327
mp 415 1035 4328
mp 537 1035 4316
imp 816 533
imp 595 4331
all 4332
imp 4333 89
imp 4275 4334
imp 4335 89
imp 4336 89
imp 1191 4337
mp 4336 1035 1035
intro 4339
intro 4340
mp 4338 1035 4341
intro 4342
dne 4343
mp 4333 1035 1035
intro 4345
intro 4346
mp 4335 4344 4347
intro 4348
dne 4349
spec 4332 1 4350
= 396 4179
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
spec 306 122 4187
+ 377 158
= 4360 4205
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
= 4360 4214
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4221 4374
imp 4367 4375
+ 973 241
= 4377 253
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
= 4377 244
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 251 4391
imp 4384 4392
all 4393
spec 579 122 4249
spec 4394 17 4395
spec 4376 0 4396
= 4189 1532
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
spec 4268 122 4270
= 70 377
imp 4406 89
all 4407
imp 4408 89
= 2778 4290
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 4221
imp 4409 4417
= 270 973
imp 4419 89
all 4420
imp 4421 89
+ 122 1011
+ 17 1013
= 4423 4424
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 251
imp 4422 4432
all 4433
spec 589 137 4301
spec 4434 17 4435
spec 4418 122 4436
mp 595 4437 1035
= 992 4290
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
+ 17 981
+ 377 983
= 4446 4447
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4445 4454
+ 17 1011
= 4456 1023
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4431 4463
all 4464
spec 263 137 1035
spec 4465 122 4466
spec 4455 17 4467
mp 970 4468 1035
mp 2775 4438 4469
mp 4404 4405 4470
mp 404 4397 4471
mp 533 4322 1035
mp 4196 4472 4473
mp 4358 4359 4474
mp 537 4351 4475
mp 595 4476 1035
intro 4477
intro 4478
gen 4479
mp 606 4330 4480
intro 4481
mp 609 4329 4482
intro 4483
intro 4484
intro 4485
gen 4486
gen 4487
gen 4488
gen 4489
mp 618 4177 4490
intro 4491
+ 122 381
= 2767 4493
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
+ 137 983
= 2778 4501
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
+ 377 1011
+ 310 1013
= 4509 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
* 973 624
+ 310 4518
= 4519 4501
imp 4520 89
all 4521
imp 4522 89
spec 4515 69 1035
* 377 69
+ 137 4525
* 377 70
+ 122 4527
= 4526 4528
spec 4521 70 1035
= 4519 1
* 2000 5
+ 137 4532
* 973 122
* 4534 17
+ 310 4535
= 4536 1
+ 310 2000
= 4538 1
= 2767 1
+ 122 2001
* 4534 5
+ 137 4542
= 4543 1
* 1 980
+ 4545 122
* 973 158
+ 137 4547
= 1 4548
= 4548 1
+ 122 4545
= 138 3584
spec 15 122 1035
spec 4552 4545 4553
= 4548 138
= 4547 1
* 377 1142
* 973 1880
= 4558 1
* 1 2000
* 5 4534
= 4561 59
* 1 973
= 983 4563
spec 66 377 1035
spec 4564 17 4565
refl 4560
law 4567
subst 4562 2000 980 4566 4568
* 1 377
* 4570 17
* 5 973
* 4572 1
* 5 983
= 4573 4574
spec 85 377 2276
spec 4575 17 4576
* 381 17
* 981 122
= 4579 1736
spec 4564 1 4565
refl 4578
law 4582
subst 4580 381 4570 4581 4583
= 1 4579
* 981 1
* 973 59
= 4586 4587
* 1011 1
* 1004 59
= 4589 4590
all 4591
spec 86 377 1035
spec 4592 1 4593
spec 4588 17 4594
subst 4585 4578 4557 4595 4583
subst 4559 4578 4571 4584 4596
subst 4559 4571 4560 4577 4597
subst 4559 4560 4545 4569 4598
= 4547 983
refl 4527
law 4601
subst 4600 70 1142 1739 4602
subst 4556 4557 4545 4599 4603
refl 4528
law 4605
subst 4555 4527 4545 4604 4606
subst 4550 4551 4546 4554 4607
subst 4549 4528 4546 4608 4606
= 4543 138
= 4542 1
* 980 1
* 1543 5
= 4613 1
* 17 4570
* 122 4572
= 4616 1
* 1142 377
spec 2302 377 2303
* 70 377
* 158 973
= 4621 4563
refl 4620
law 4623
subst 4622 70 1142 1739 4624
= 1 4621
spec 2177 377 2313
subst 4626 4620 4615 4627 4624
subst 4617 4620 4618 4625 4628
subst 4617 4618 4545 4619 4629
* 17 381
* 122 981
= 4632 270
refl 4631
law 4634
subst 4633 381 4570 4581 4635
* 1543 1
* 122 983
= 4637 4638
spec 2311 377 2312
spec 4639 1 4640
subst 4614 4631 4615 4636 4641
subst 4614 4615 4545 4630 4642
= 4542 64
refl 2001
law 4645
subst 4644 2000 980 4566 4646
subst 4611 4612 4545 4643 4647
refl 4541
law 4649
subst 4610 2001 4545 4648 4650
subst 4544 4551 4546 4554 4651
subst 4544 4546 4528 4609 4652
+ 137 64
= 2767 4654
= 1 4534
refl 2000
law 4657
subst 4656 2000 310 1035 4658
refl 324
law 4660
subst 4655 310 2000 4659 4661
subst 4540 4541 4528 4653 4662
subst 4539 324 4528 4663 1035
+ 310 1142
= 4536 4665
refl 4533
law 4667
subst 4666 2000 310 1035 4668
subst 4537 323 4528 4664 4669
* 5 980
+ 4671 137
= 1 4536
+ 137 4671
= 1338 3587
spec 15 137 1035
spec 4675 4671 4676
= 4536 1338
= 4535 1
* 980 5
* 1543 17
= 4681 1
* 5 377
* 17 4683
* 17 973
* 122 4685
= 4686 1
* 1600 377
= 2295 2318
spec 2178 17 2179
spec 4689 377 4690
* 69 377
* 624 973
= 4693 4563
spec 1737 5 1738
refl 4692
law 4696
subst 4694 69 1600 4695 4697
= 1 4693
= 790 2253
spec 2311 5 2312
spec 4700 377 4701
subst 4699 4692 4684 4702 4697
subst 4687 4692 4688 4698 4703
subst 4687 4688 4671 4691 4704
* 17 378
* 973 17
* 122 4707
= 4708 270
spec 4564 5 4565
refl 4706
law 4711
subst 4709 378 4683 4710 4712
spec 4639 5 4640
subst 4682 4706 4684 4713 4714
subst 4682 4684 4671 4705 4715
= 4535 1142
refl 4532
law 4718
subst 4717 2000 980 4566 4719
subst 4679 4680 4671 4716 4720
subst 4678 4532 4671 4721 4668
subst 4537 4674 4672 4677 4722
subst 4673 4533 4672 4723 4668
= 4519 1338
= 4518 1
* 377 1600
* 973 836
= 4728 1
* 5 2000
* 17 4534
= 4731 70
refl 4730
law 4733
subst 4732 2000 980 4566 4734
* 4683 17
* 4685 1
* 17 983
= 4737 4738
spec 2178 377 2179
spec 4739 17 4740
* 378 17
* 4707 122
= 4743 1736
refl 4742
law 4745
subst 4744 378 4683 4710 4746
= 1 4743
* 4707 1
* 973 70
= 4749 4750
spec 4592 5 4593
spec 4751 17 4752
subst 4748 4742 4727 4753 4746
subst 4729 4742 4736 4747 4754
subst 4729 4736 4730 4741 4755
subst 4729 4730 4671 4735 4756
= 4518 983
refl 4525
law 4759
subst 4758 69 1600 4695 4760
subst 4726 4727 4671 4757 4761
refl 4526
law 4763
subst 4725 4525 4671 4762 4764
subst 4531 4674 4672 4677 4765
subst 4531 4672 4533 4724 4766
subst 4531 4533 4528 4670 4767
mp 4529 4530 4768
intro 4769
mp 4523 4524 4770
intro 4771
mp 4517 1035 4772
intro 4773
gen 4774
mp 327 1035 4775
intro 4776
dne 4777
mp 4508 1035 4778
intro 4779
gen 4780
mp 330 1035 4781
intro 4782
dne 4783
mp 4500 1035 4784
intro 4785
gen 4786
mp 584 1035 4787
intro 4788
dne 4789
intro 4790
intro 4791
gen 4792
gen 4793
gen 4794
gen 4795
mp 591 4492 4796
intro 4797
= 962 4493
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
= 992 4501
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
+ 973 1011
= 4813 4510
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
+ 1004 1572
+ 377 1574
= 4821 4822
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
* 1004 143
+ 973 4830
= 4831 4510
imp 4832 89
all 4833
imp 4834 89
spec 4827 145 1035
* 973 145
+ 377 4837
* 973 25
+ 137 4839
= 4838 4840
spec 4833 25 1035
= 4831 1
+ 377 4534
+ 4844 981
* 1004 137
+ 973 4846
* 1004 17
+ 4847 4848
= 4849 1
+ 310 4707
+ 4851 981
+ 377 3269
+ 4853 4848
= 4854 1
+ 2778 4707
+ 377 4848
+ 4857 3269
= 4858 1
+ 4501 4707
+ 310 1011
+ 4861 3269
= 4862 1
+ 4685 137
+ 4563 4864
* 1004 145
+ 310 4866
= 1 4867
= 4867 1
+ 4563 4685
+ 137 4870
* 5 1004
* 122 1004
+ 4872 4873
+ 310 4874
= 4875 1
+ 137 4685
+ 4563 4877
+ 310 4873
+ 4872 4879
+ 4872 1
= 4880 4881
spec 4675 4685 4676
refl 4878
law 4884
subst 4882 4877 4864 4883 4885
+ 310 4881
+ 4872 1338
= 4887 4888
+ 377 8
+ 5 3452
= 4890 4891
all 4892
spec 34 137 1035
spec 4893 4563 4894
spec 4889 4685 4895
subst 4876 4878 4865 4886 4896
= 4867 1338
= 4866 1
* 973 42
+ 5 122
* 1004 4901
= 4902 1
+ 983 4707
+ 1011 3269
= 4905 1
+ 4563 4707
+ 4872 3269
= 4908 4881
* 1 1004
= 1013 4910
spec 66 973 1035
spec 4911 17 4912
refl 4907
law 4914
subst 4909 4707 4685 4913 4915
+ 1 3269
= 4905 4917
spec 4911 1 4912
refl 4904
law 4920
subst 4918 983 4563 4919 4921
subst 4906 4907 4870 4916 4922
* 1004 8
+ 1011 1013
= 4924 4925
* 1571 8
+ 1572 1574
= 4927 4928
all 4929
spec 74 973 1035
spec 4930 1 4931
spec 4926 17 4932
subst 4903 4904 4870 4923 4933
= 4866 1013
+ 1 122
= 123 4936
spec 15 17 1035
spec 4937 1 4938
refl 4839
law 4940
subst 4935 25 42 4939 4941
subst 4899 4900 4870 4934 4942
refl 4840
law 4944
subst 4898 4839 4870 4943 4945
subst 4869 4871 4865 4897 4946
subst 4868 4840 4865 4947 4945
+ 4563 137
+ 4949 4685
+ 4872 310
+ 4951 4873
= 4952 1
+ 4951 1
= 4954 4888
* 17 1571
+ 4956 5
+ 4957 1
+ 4956 8
= 4958 4959
all 4960
spec 23 4563 1035
spec 4961 137 4962
spec 4955 4685 4963
subst 4953 4878 4865 4886 4964
+ 4949 4707
+ 4951 3269
= 4967 4954
refl 4966
law 4969
subst 4968 4707 4685 4913 4970
= 4862 4917
= 4861 1
+ 137 4563
spec 4675 4563 4676
= 4861 1338
refl 4501
law 4977
subst 4976 983 4563 4919 4978
subst 4973 4974 4949 4975 4979
refl 4860
law 4981
subst 4972 4501 4949 4980 4982
subst 4863 4966 4950 4971 4983
subst 4863 4950 4865 4965 4984
subst 4863 4865 4840 4948 4985
= 4858 4917
refl 4856
law 4988
subst 4987 2778 4501 1035 4989
subst 4859 4860 4840 4986 4990
+ 4685 310
+ 4572 4992
= 1 4858
+ 4572 310
+ 4995 4685
* 17 1004
+ 4997 377
+ 4998 4873
= 4999 1
+ 310 4685
+ 4572 5001
+ 377 4873
+ 4997 5003
+ 4997 1
= 5004 5005
+ 1 377
= 3452 5007
spec 15 310 1035
spec 5008 4685 5009
refl 5002
law 5011
subst 5006 5001 4992 5010 5012
+ 4998 1
+ 4997 3452
= 5014 5015
* 122 1571
+ 5017 5
+ 5018 1
+ 5017 8
= 5019 5020
all 5021
spec 23 4572 1035
spec 5022 310 5023
spec 5016 4685 5024
subst 5000 5002 4993 5013 5025
+ 4995 4707
+ 4998 3269
= 5028 5014
refl 5027
law 5030
subst 5029 4707 4685 4913 5031
= 4857 1
+ 310 4572
spec 5008 4572 5009
= 4857 3452
spec 4911 5 4912
refl 2778
law 5038
subst 5036 981 4572 5037 5039
subst 5033 5034 4995 5035 5040
subst 4987 2778 4995 5041 4989
subst 4859 5027 4996 5032 5042
subst 4859 4996 4993 5026 5043
subst 4994 4856 4993 5044 4989
+ 4992 4572
+ 4873 377
+ 5047 4997
= 5048 1
+ 4685 4995
+ 4873 5005
+ 4873 1
+ 4997 5052
= 5051 5053
* 137 1571
+ 5055 8
+ 5055 1
+ 5 5057
= 5056 5058
all 5059
spec 34 4685 1035
spec 5060 4572 5061
spec 5054 310 5062
+ 4685 5034
+ 377 4997
+ 4873 5065
= 5066 5052
refl 5064
law 5068
subst 5067 5034 4995 5035 5069
+ 5047 1
+ 4873 3452
= 5071 5072
+ 5055 5
+ 5074 1
= 5075 5056
all 5076
spec 23 4685 1035
spec 5077 310 5078
spec 5073 4572 5079
subst 5049 5064 5050 5070 5080
subst 5049 5050 4993 5063 5081
+ 4992 981
+ 5047 4848
= 5084 5071
refl 5083
law 5086
subst 5085 981 4572 5037 5087
+ 1 4848
= 4854 5089
= 4853 1
= 4853 3452
refl 4851
law 5093
subst 5092 4707 4685 4913 5094
subst 5091 5001 4992 5010 5095
refl 4852
law 5097
subst 5090 4851 4992 5096 5098
subst 4855 5083 5046 5088 5099
subst 4855 5046 4993 5082 5100
subst 4855 4993 4856 5045 5101
subst 4855 4856 4840 4991 5102
= 4849 5089
refl 4845
law 5105
subst 5104 4844 4851 1035 5106
subst 4850 4852 4840 5103 5107
+ 1543 377
+ 4572 5109
= 1 4849
+ 5109 4572
* 137 1004
+ 5113 973
+ 5114 4997
= 5115 1
+ 4572 377
+ 1543 5117
+ 5113 5005
+ 5113 1
+ 4997 5120
= 5119 5121
* 310 1571
+ 5123 8
+ 5123 1
+ 5 5125
= 5124 5126
all 5127
spec 34 1543 1035
spec 5128 4572 5129
spec 5122 377 5130
+ 377 4572
+ 1543 5132
+ 973 4997
+ 5113 5134
= 5135 5120
+ 973 1
+ 1 973
= 5137 5138
spec 15 377 1035
spec 5139 4572 5140
refl 5133
law 5142
subst 5136 5132 5117 5141 5143
+ 5114 1
+ 5113 5137
= 5145 5146
+ 5123 5
+ 5148 1
= 5149 5124
all 5150
spec 23 1543 1035
spec 5151 377 5152
spec 5147 4572 5153
subst 5116 5133 5118 5144 5154
subst 5116 5118 5110 5131 5155
+ 5109 981
+ 5114 4848
= 5158 5145
refl 5157
law 5160
subst 5159 981 4572 5037 5161
= 4847 1
+ 377 1543
spec 5139 1543 5140
= 4847 5137
spec 4911 122 4912
refl 4844
law 5168
subst 5166 4534 1543 5167 5169
subst 5163 5164 5109 5165 5170
subst 5104 4844 5109 5171 5106
subst 4850 5157 5112 5162 5172
subst 4850 5112 5110 5156 5173
subst 5111 4845 5110 5174 5106
+ 4572 1543
+ 377 5176
+ 4997 5113
+ 973 5178
= 5179 1
+ 4572 5164
+ 973 5113
+ 4997 5182
= 5183 5005
refl 5181
law 5185
subst 5184 5164 5109 5165 5186
+ 973 5005
+ 4997 5137
= 5188 5189
+ 1004 8
+ 1004 1
+ 5 5192
= 5191 5193
all 5194
spec 34 377 1035
spec 5195 4572 5196
spec 5190 1543 5197
subst 5180 5181 5110 5187 5198
= 4831 5137
= 4830 1
* 973 4901
* 1004 309
= 5203 1
+ 981 4534
+ 4848 4846
= 5206 1
+ 4572 4534
+ 4997 4846
= 5209 5005
refl 5208
law 5211
subst 5210 4534 1543 5167 5212
+ 1 4846
= 5206 5214
refl 5205
law 5216
subst 5215 981 4572 5037 5217
subst 5207 5208 5176 5213 5218
* 1004 25
+ 4848 1013
= 5220 5221
spec 4930 5 4931
spec 5222 122 5223
subst 5204 5205 5176 5219 5224
= 4830 1013
spec 4552 5 4553
refl 4837
law 5228
subst 5226 145 4901 5227 5229
subst 5201 5202 5176 5225 5230
refl 4838
law 5232
subst 5200 4837 5176 5231 5233
subst 4843 5177 5110 5199 5234
subst 4843 5110 4845 5175 5235
subst 4843 4845 4840 5108 5236
mp 4841 4842 5237
intro 5238
mp 4835 4836 5239
intro 5240
mp 4829 1035 5241
intro 5242
gen 5243
mp 4504 1035 5244
intro 5245
dne 5246
mp 4820 1035 5247
intro 5248
gen 5249
mp 4507 1035 5250
intro 5251
dne 5252
mp 4812 1035 5253
intro 5254
gen 5255
mp 327 1035 5256
intro 5257
dne 5258
mp 4805 1035 5259
intro 5260
gen 5261
mp 330 1035 5262
intro 5263
dne 5264
intro 5265
intro 5266
gen 5267
gen 5268
gen 5269
gen 5270
mp 581 4798 5271
intro 5272
mp 415 1035 1174
mp 533 1035 1161
intro 1209
intro 5276
gen 5277
mp 549 5275 5278
intro 5279
mp 552 5274 5280
intro 5281
intro 5282
gen 5283
gen 5284
gen 5285
mp 559 5273 5286
intro 5287
+ 17 51
+ 5289 1
+ 5 51
= 5290 5291
imp 5292 89
all 5293
imp 5294 89
+ 137 5
+ 5296 1
= 5297 18
imp 5298 89
all 5299
imp 5300 89
imp 5301 1434
all 5302
spec 176 5 1035
spec 5303 1 5304
spec 174 51 5305
= 179 5291
imp 5307 89
all 5308
imp 5309 89
= 5290 178
imp 5311 89
all 5312
imp 5313 89
+ 122 51
+ 5315 1
= 5316 438
imp 5317 89
all 5318
imp 5319 89
= 5316 5
imp 5321 89
all 5322
imp 5323 89
imp 2536 5324
imp 5320 5325
+ 1 51
+ 137 51
+ 5328 1
= 5329 17
imp 5330 89
all 5331
imp 5332 89
= 5329 5
imp 5334 89
all 5335
imp 5336 89
imp 118 5337
imp 5333 5338
all 5339
spec 135 5291 1035
spec 5340 6 5341
spec 5326 5327 5342
= 5291 6
= 5289 1
imp 5345 5324
spec 120 5291 1035
spec 5346 6 5347
+ 51 5
= 1 178
= 178 1
spec 3052 51 3053
= 1 5289
+ 5 0
s 5354
+ 17 0
s 5356
= 5357 203
add0 5
law 5359
refl 5355
law 5361
subst 5358 5354 5 5360 5362
addS 5 0
law 5364
subst 5345 5355 6 5363 5365
refl 5291
law 5367
subst 5353 5291 6 5366 5368
subst 5351 5291 5349 5352 5369
refl 6
law 5371
subst 5350 6 5349 5370 5372
subst 5345 5349 6 5373 5352
mp 5344 5348 5374
mp 5314 5343 5375
= 7 5291
imp 5377 89
all 5378
imp 5379 89
imp 196 2536
imp 3469 5381
= 656 17
imp 5383 89
all 5384
imp 5385 89
imp 118 3407
imp 5386 5387
all 5388
spec 135 6 1035
spec 5389 203 5390
spec 5382 5327 5391
mp 183 5392 1035
= 203 5327
= 6 1
imp 5395 196
spec 120 203 1035
spec 5396 5327 5397
= 1 5291
spec 15 1 1035
spec 14 51 5400
refl 5327
law 5402
subst 5399 5327 426 5401 5403
= 5291 1
+ 1 0
s 5406
= 5355 203
add0 1
law 5409
refl 5407
law 5411
subst 5408 5406 1 5410 5412
addS 1 0
law 5414
subst 5405 5407 203 5413 5415
subst 5399 5327 203 5416 5403
subst 5395 5327 426 5401 5417
subst 5395 426 5327 5404 5418
mp 5394 5398 5419
mp 5380 5393 5420
mp 5310 5376 5421
mp 5295 5306 5422
intro 5423
gen 5424
gen 5425
mp 529 5288 5426
intro 5427
imp 493 89
all 5429
imp 5430 89
imp 2973 89
all 5432
imp 5433 89
spec 5432 1 1035
imp 629 2973
imp 696 3004
all 5437
imp 3100 3031
all 5439
all 5440
spec 497 122 1035
spec 5441 17 5442
spec 5438 5 5443
spec 5436 1 5444
mp 465 5445 1035
mp 493 5435 5446
intro 5447
mp 5434 1035 5448
intro 5449
gen 5450
mp 467 1035 5451
intro 5452
dne 5453
mp 5431 1035 5454
intro 5455
gen 5456
mp 470 4060 5457
intro 5458
dne 5459
mp 524 1035 5460
intro 5461
= 5 5
imp 201 5463
+ 59 17
= 5465 17
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
imp 196 5470
imp 5471 89
imp 430 5472
imp 5473 89
imp 5464 5474
imp 5475 89
spec 522 5 1035
intro 1258
mp 5464 1035 5478
mp 5473 5479 4126
intro 5480
mp 5476 5477 5481
intro 5482
mp 524 1035 5483
intro 5484
mp 202 5462 5485
intro 5486
dne 5487
gen 5488
gen 5489
mp 526 5428 5490
intro 5491
mp 477 1035 4163
mp 460 1035 4154
spec 484 5 1035
mp 464 1035 3115
intro 5496
dne 5497
mp 462 5495 5498
intro 5499
mp 486 5494 5500
intro 5501
intro 5502
mp 490 5493 5503
intro 5504
intro 5505
gen 5506
gen 5507
gen 5508
gen 5509
mp 498 5492 5510
intro 5511
spec 431 1 1035
mp 430 5513 1035
imp 2879 89
all 5515
imp 5516 89
imp 2892 89
all 5518
imp 5519 89
subst 500 5 203 1035 1258
= 7 178
imp 5522 89
all 5523
imp 5524 89
+ 3485 5
= 5526 137
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
imp 5525 5531
imp 5532 89
imp 5533 89
all 5534
spec 455 1 1035
spec 454 17 5536
+ 3497 1
= 5538 310
imp 5539 89
imp 2520 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
= 7 657
imp 5549 89
all 5550
imp 5551 89
+ 662 1
= 5553 377
imp 5554 89
imp 5552 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
spec 5561 1 1035
= 179 438
imp 5565 89
all 5566
imp 5567 89
imp 5568 5528
imp 5569 89
spec 5543 5 1035
mp 5568 1035 1035
mp 5527 5572 1035
intro 5573
mp 5570 5571 5574
intro 5575
mp 5545 5564 5576
intro 5577
mp 5563 1035 5578
intro 5579
gen 5580
mp 5529 1035 5581
intro 5582
dne 5583
intro 5584
mp 5530 1035 1035
intro 5586
intro 5587
mp 5532 1035 5588
intro 5589
dne 5590
mp 5530 5585 5591
intro 5592
mp 5525 1035 1035
intro 5594
intro 5595
mp 5532 1035 5596
intro 5597
dne 5598
mp 5525 5593 5599
intro 5600
mp 5533 5601 1035
mp 5548 1035 5602
intro 5603
gen 5604
mp 5535 5537 5605
intro 5606
dne 5607
subst 5520 203 5 5521 5608
mp 5517 1035 5609
intro 5610
gen 5611
mp 206 5514 5612
intro 5613
dne 5614
intro 5615
gen 5616
gen 5617
mp 474 5512 5618
intro 5619
= 444 178
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 442 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 454 5630
all 5631
= 5526 0
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
imp 5525 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
ind 454
+ 58 0
= 5644 0
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
imp 436 5649
imp 5650 89
spec 5640 0 1035
spec 436 1 1035
mp 436 1035 5653
* 203 0
+ 5655 0
= 5656 0
spec 5646 0 1035
* 6 0
+ 5659 0
= 5660 1
mul0 203
law 5662
add0 5655
law 5664
subst 5661 5655 0 5663 5665
mp 5657 5658 5666
intro 5667
mp 5648 5654 5668
intro 5669
mp 5651 5652 5670
intro 5671
mp 5642 5643 5672
+ 665 5
= 5674 438
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 2520 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
mp 448 1035 1035
intro 5685
intro 5686
mp 450 1035 5687
intro 5688
dne 5689
* 657 1
+ 5691 5
= 5692 655
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 5552 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
= 6 438
imp 5703 89
s 178
+ 5705 1
= 5706 655
imp 5707 89
all 5708
imp 5709 89
+ 665 178
= 5711 438
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
imp 5710 5716
imp 5717 89
spec 5700 6 1035
= 179 655
imp 5720 89
all 5721
imp 5722 89
imp 5351 89
s 438
+ 5725 1
= 5726 5
imp 5727 89
all 5728
imp 5729 89
imp 5724 5730
imp 2536 5731
spec 220 6 1035
spec 5732 438 5733
mp 5723 5734 1035
mp 5704 5735 1035
mp 5710 1035 5736
+ 443 6
= 5738 178
spec 5713 1 1035
+ 662 178
= 5741 1
s 444
+ 662 17
s 5744
= 5745 203
refl 5743
law 5747
subst 5746 444 17 1035 5748
addS 443 5
law 5750
subst 5742 5743 178 5749 5751
mp 5739 5740 5752
intro 5753
mp 5715 5737 5754
intro 5755
mp 5718 5719 5756
intro 5757
mp 5702 1035 5758
intro 5759
+ 665 0
= 5761 438
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
imp 3403 5766
imp 5767 89
spec 5700 0 1035
spec 436 122 1035
mp 3403 1035 5770
* 438 203
+ 5772 0
= 5773 178
spec 5763 203 1035
+ 3917 0
= 5776 1
+ 443 438
= 3760 1
+ 64 1
+ 64 178
= 5780 5781
= 1 655
subst 5350 6 438 1035 5372
refl 438
law 5785
subst 5783 438 6 5784 5786
+ 58 6
refl 5788
law 5789
subst 5782 6 438 5787 5790
subst 5779 5738 178 5752 5791
mulS 438 1
law 5793
add0 5772
law 5795
subst 5777 5772 5778 5794 5796
subst 5777 5778 178 5792 5797
mp 5774 5775 5798
intro 5799
mp 5765 5771 5800
intro 5801
mp 5768 5769 5802
intro 5803
mp 5702 1035 5804
intro 5805
mp 5704 5760 5806
intro 5807
dne 5808
mp 5702 1035 5809
intro 5810
gen 5811
mp 447 5690 5812
intro 5813
dne 5814
intro 5815
mp 442 1035 1035
intro 5817
intro 5818
mp 450 1035 5819
intro 5820
dne 5821
mp 442 5816 5822
mp 5684 1035 5823
intro 5824
gen 5825
mp 453 1035 5826
intro 5827
dne 5828
intro 5829
gen 5830
mp 5632 5673 5831
gen 5832
mp 456 5620 5833
intro 5834
gen 4150
mp 437 5835 5836
intro 5837
spec 208 1 1035
mp 202 5839 4124
intro 5840
gen 5841
mp 432 5838 5842
intro 5843
mp 102 1035 2110
spec 92 1 1035
mp 92 1035 5846
intro 1035
intro 5848
gen 5849
mp 418 5847 5850
intro 5851
mp 421 5845 5852
intro 5853
gen 5854
mp 425 5844 5855
intro 5856
imp 142 89
= 123 137
imp 5859 89
all 5860
imp 1346 89
= 8 310
imp 5863 89
all 5864
imp 5865 89
imp 5862 5866
spec 216 122 1035
spec 5867 17 5868
mp 5858 5869 1035
= 4213 2847
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 305
imp 305 5877
imp 5879 89
imp 5878 5880
= 138 310
+ 377 241
+ 973 243
= 5883 5884
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5891 282
imp 282 5891
imp 5893 89
imp 5892 5894
imp 5895 89
imp 5882 5896
+ 973 311
= 5898 324
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 365
imp 365 5905
imp 5907 89
imp 5906 5908
imp 5909 89
imp 1343 5910
all 5911
imp 4500 1512
imp 1512 4500
imp 5914 89
imp 5913 5915
imp 5916 89
imp 115 5917
all 5918
all 5919
spec 374 5 1035
spec 5920 122 5921
spec 5912 137 5922
spec 5897 1 5923
mp 5859 5924 1035
mp 5879 1035 1035
intro 5926
intro 5927
mp 5881 5925 5928
intro 5929
dne 5930
= 983 241
imp 5932 89
all 5933
imp 5934 89
imp 5935 282
spec 5936 1 1035
+ 1923 981
+ 1848 983
= 5938 5939
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 393
imp 393 5946
imp 5948 89
imp 5947 5949
+ 836 70
= 5951 831
+ 380 1
= 5953 376
+ 1989 1011
+ 1952 1013
= 5955 5956
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
= 983 5
imp 5964 89
all 5965
imp 5966 89
imp 5963 5967
imp 5967 5963
imp 5969 89
imp 5968 5970
imp 5971 89
imp 5954 5972
+ 1923 1
= 5974 5
* 377 973
+ 5976 1572
+ 122 1574
= 5977 5978
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
= 1013 5
imp 5986 89
all 5987
imp 5988 89
imp 5985 5989
imp 5989 5985
imp 5991 89
imp 5990 5992
imp 5993 89
imp 5975 5994
all 5995
* 3289 5
+ 137 5997
* 3289 1
+ 122 5999
= 5998 6000
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
= 1574 5
imp 6008 89
all 6009
imp 6010 89
imp 6007 6011
imp 6011 6007
imp 6013 89
imp 6012 6014
imp 6015 89
imp 115 6016
all 6017
all 6018
spec 374 310 1035
spec 6019 836 6020
spec 5996 831 6021
spec 5973 70 6022
+ 380 158
= 6024 1
* 17 123
* 122 5296
= 6027 270
refl 6026
law 6029
subst 6028 123 137 1035 6030
+ 1142 836
= 1 6027
= 6027 1
* 17 4936
+ 5 137
* 122 6036
= 6037 1
+ 70 836
+ 158 380
+ 1 380
= 6040 6041
refl 6039
law 6043
subst 6042 70 1142 1739 6044
* 122 8
+ 158 270
= 6046 6047
* 137 8
+ 241 243
= 6049 6050
all 6051
spec 74 17 1035
spec 6052 1 6053
spec 6048 122 6054
subst 6038 6039 6032 6045 6055
spec 4552 1 4553
subst 6028 123 4936 6057 6030
subst 6034 6035 6032 6056 6058
subst 6033 6026 6032 6059 6030
+ 836 1142
= 5953 6041
spec 15 836 1035
spec 6062 1142 6063
= 6024 5953
refl 5951
law 6066
subst 6065 70 1142 1739 6067
subst 6025 6061 6032 6064 6068
subst 6025 6032 6026 6060 6069
subst 6025 6026 831 6031 6070
mp 5952 6023 6071
mp 5947 1035 1035
intro 6073
intro 6074
mp 5950 6072 6075
intro 6076
dne 6077
+ 1848 981
+ 1923 983
= 6079 6080
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
+ 1952 1011
= 6088 4424
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
= 4456 5956
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6095 6102
+ 122 1572
+ 17 1574
= 6104 6105
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
+ 17 1572
= 6113 5978
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 6112 6120
all 6121
spec 263 310 1035
spec 6122 831 6123
spec 6103 836 6124
mp 6087 6125 1035
mp 5946 6078 6126
mp 393 5937 6127
mp 305 5931 6128
mp 5877 1035 6129
intro 6130
gen 6131
mp 5861 5870 6132
intro 6133
dne 6134
mp 4404 4405 6135
mp 404 1035 6136
intro 6137
imp 4367 305
imp 305 4367
imp 6140 89
imp 6139 6141
= 1338 137
+ 377 243
= 4377 6144
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 282
imp 282 6151
imp 6153 89
imp 6152 6154
imp 6155 89
imp 6143 6156
+ 1004 311
= 6158 324
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 6165 365
imp 365 6165
imp 6167 89
imp 6166 6168
imp 6169 89
imp 3453 6170
all 6171
spec 5920 137 5921
spec 6172 122 6173
spec 6157 1 6174
mp 139 6175 1035
mp 6140 1035 1035
intro 6177
intro 6178
mp 6142 6176 6179
intro 6180
dne 6181
imp 6087 393
imp 393 6087
imp 6184 89
imp 6183 6185
+ 831 70
= 6187 836
+ 376 1
= 6189 380
+ 1989 1013
= 6088 6191
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6198 5967
imp 5967 6198
imp 6200 89
imp 6199 6201
imp 6202 89
imp 6190 6203
+ 1848 1
= 6205 5
* 377 1004
+ 6207 1572
= 6208 5978
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6215 5989
imp 5989 6215
imp 6217 89
imp 6216 6218
imp 6219 89
imp 6206 6220
all 6221
spec 6019 831 6020
spec 6222 836 6223
spec 6204 70 6224
+ 376 158
= 6226 1
* 17 138
+ 310 5
* 122 6229
= 6230 270
refl 6228
law 6232
subst 6231 138 122 1035 6233
+ 1142 831
= 1 6230
= 6230 1
* 17 3584
+ 5 310
* 122 6239
= 6240 1
+ 70 831
+ 158 376
+ 1 376
= 6243 6244
refl 6242
law 6246
subst 6245 70 1142 1739 6247
spec 6048 137 6054
subst 6241 6242 6235 6248 6249
spec 4675 1 4676
subst 6231 138 3584 6251 6233
subst 6237 6238 6235 6250 6252
subst 6236 6228 6235 6253 6233
+ 831 1142
= 6189 6244
spec 15 831 1035
spec 6256 1142 6257
= 6226 6189
refl 6187
law 6260
subst 6259 70 1142 1739 6261
subst 6227 6255 6235 6258 6262
subst 6227 6235 6228 6254 6263
subst 6227 6228 836 6234 6264
mp 6188 6225 6265
mp 6183 1035 1035
intro 6267
intro 6268
mp 6186 6266 6269
intro 6270
dne 6271
mp 6087 6272 1035
mp 393 5937 6273
mp 305 6182 6274
mp 4367 1035 6275
intro 6276
gen 6277
mp 141 1035 6278
intro 6279
dne 6280
mp 404 1035 6281
intro 6282
mp 5858 6138 6283
intro 6284
dne 6285
intro 6286
intro 6287
gen 6288
gen 6289
gen 6290
gen 6291
gen 6292
mp 411 5857 6293
intro 6294
+ 143 314
= 323 6296
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 365
imp 365 6303
imp 6305 89
imp 6304 6306
+ 310 17
+ 6308 381
= 962 6309
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 6316 1512
imp 1512 6316
imp 6318 89
imp 6317 6319
imp 6320 89
+ 345 983
= 4289 6322
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 6329 1630
imp 1630 6329
imp 6331 89
imp 6330 6332
imp 6333 89
all 6334
spec 360 122 1035
spec 6335 17 6336
spec 6321 1 6337
mp 6304 1035 1035
intro 6339
intro 6340
mp 6307 6338 6341
intro 6342
dne 6343
= 1 145
refl 25
law 6346
subst 6345 25 5 1035 6347
subst 4282 5 25 6348 1035
mp 6303 6344 6349
intro 6350
mp 366 1035 6351
mp 6305 1035 1035
intro 6353
intro 6354
mp 6307 6338 6355
intro 6356
dne 6357
mp 365 6358 1035
subst 4282 25 5 1035 6359
intro 6360
mp 367 6352 6361
intro 6362
intro 6363
gen 6364
gen 6365
gen 6366
gen 6367
mp 375 6295 6368
intro 6369
+ 0 243
= 252 6371
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
+ 17 311
+ 0 314
= 6379 6380
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6387 365
spec 307 17 1035
spec 6388 1 6389
+ 345 241
+ 2922 243
= 6391 6392
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
+ 313 311
+ 5356 314
= 6400 6401
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
= 560 6380
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 6408 6415
+ 309 378
+ 313 381
= 6417 6418
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 6425 4500
all 6426
+ 309 981
+ 313 983
= 6428 6429
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
+ 137 981
= 6437 993
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 6436 6444
all 6445
all 6446
spec 335 17 1035
spec 6447 1 6448
spec 6427 0 6449
spec 6416 5 6450
+ 137 122
+ 6452 311
= 6453 561
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
= 1 5356
refl 5354
law 6462
subst 6461 5354 5 5360 6463
= 6379 2759
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
refl 8
law 6472
imp 575 6471
+ 122 378
= 6475 1124
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
= 1134 4493
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
imp 6482 6489
all 6490
spec 263 17 1035
spec 6491 5 6492
spec 6474 8 6493
mp 353 6494 1035
subst 6471 8 8 6473 6495
subst 6460 5 5354 6464 6496
mp 6399 6451 6497
mp 6378 6390 6498
intro 6499
mp 354 1035 6500
= 6391 253
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
+ 6452 314
= 6379 6509
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 6460 6516
spec 6491 8 6492
spec 6517 5 6518
+ 137 0
+ 6520 314
= 6379 6521
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 6415 6408
imp 4500 6425
all 6530
imp 6444 6436
all 6532
all 6533
spec 340 17 1035
spec 6534 1 6535
spec 6531 0 6536
spec 6529 5 6537
imp 365 6387
spec 343 17 1035
spec 6539 1 6540
mp 282 6541 1035
mp 6378 6538 6542
subst 6528 8 8 6473 6543
subst 6460 5354 5 5360 6544
mp 6508 6519 6545
intro 6546
mp 355 6501 6547
intro 6548
gen 6549
gen 6550
gen 6551
mp 361 6370 6552
intro 6553
= 242 6371
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
+ 17 2918
= 6562 294
imp 6563 89
all 6564
imp 6565 89
spec 6559 0 1035
+ 5 1383
= 6568 4179
spec 6564 1 1035
= 6562 1
+ 0 158
= 1 6572
= 6572 1
+ 0 1142
spec 3 1142 1035
= 6572 2
refl 4179
law 6578
subst 6577 70 1142 1739 6579
subst 6574 6575 1142 6576 6580
subst 6573 4179 1142 6581 6579
subst 1376 1142 4179 6582 1739
subst 698 70 4179 6583 1392
= 6562 25
refl 6568
law 6586
subst 6585 1383 0 1385 6587
subst 6571 5354 5 5360 6588
subst 6571 5 4179 6584 6589
mp 6569 6570 6590
intro 6591
mp 6566 6567 6592
intro 6593
mp 6561 1035 6594
intro 6595
gen 6596
mp 304 1035 6597
intro 6598
dne 6599
intro 6600
gen 6601
gen 6602
mp 344 6554 6603
intro 6604
+ 122 310
+ 6606 378
+ 122 137
+ 6608 381
= 6607 6609
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
+ 137 377
+ 6617 981
+ 137 310
+ 6619 983
= 6618 6620
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
+ 6606 2000
= 6628 6609
imp 6629 89
all 6630
imp 6631 89
spec 6625 5 1035
spec 6630 1 1035
= 6628 1
+ 17 323
+ 122 4538
= 6637 1
+ 17 324
+ 122 2767
= 6640 1
+ 2158 313
+ 6608 378
= 1 6643
= 6643 1
+ 313 2158
+ 6608 4683
= 6647 1
+ 2158 122
+ 17 6649
+ 4683 1
+ 122 6651
+ 4683 123
= 6652 6653
+ 137 8
+ 5 138
= 6655 6656
all 6657
spec 34 17 1035
spec 6658 2158 6659
spec 6654 122 6660
+ 122 2158
+ 17 6662
+ 137 4683
+ 122 6664
= 6665 123
spec 4552 2158 4553
refl 6663
law 6668
subst 6666 6662 6649 6667 6669
+ 6608 1
+ 122 138
= 6671 6672
= 5297 6655
all 6674
spec 23 17 1035
spec 6675 122 6676
spec 6673 2158 6677
subst 6648 6663 6650 6670 6678
subst 6648 6650 6642 6661 6679
= 6643 6671
= 381 4570
spec 66 310 1035
spec 6682 1 6683
refl 315
law 6685
subst 6681 314 2158 6684 6686
subst 6645 6646 6642 6680 6687
subst 6644 315 6642 6688 6686
= 6640 123
= 2767 138
subst 6691 314 2158 6684 4661
subst 4540 6662 6649 6667 6692
refl 6639
law 6694
subst 6690 324 6649 6693 6695
subst 6641 6650 6642 6661 6696
subst 6641 6642 315 6689 6697
= 6637 123
refl 6636
law 6700
subst 6699 323 324 1035 6701
subst 6638 6639 315 6698 6702
* 5 310
+ 6704 309
= 1 6637
+ 6704 137
+ 17 6707
+ 980 1
+ 122 6709
+ 980 123
= 6710 6711
spec 6658 6704 6659
spec 6712 137 6713
+ 137 6704
spec 4675 6704 4676
= 4538 1338
spec 6682 5 6683
refl 323
law 6719
subst 6717 311 6704 6718 6720
subst 4539 6715 6707 6716 6721
subst 6699 323 6707 6722 6701
subst 6638 6708 6705 6714 6723
subst 6706 6636 6705 6724 6701
+ 309 6704
+ 6606 980
= 6727 1
+ 17 6715
+ 310 980
+ 122 6730
= 6731 123
refl 6729
law 6733
subst 6732 6715 6707 6716 6734
+ 6606 1
+ 122 1338
= 6736 6737
spec 6675 137 6676
spec 6738 6704 6739
subst 6728 6729 6708 6735 6740
subst 6728 6708 6705 6714 6741
= 6628 6736
refl 312
law 6744
subst 6743 311 6704 6718 6745
subst 6635 6726 6705 6742 6746
subst 6635 6705 6636 6725 6747
subst 6635 6636 315 6703 6748
mp 316 6634 6749
intro 6750
mp 6632 6633 6751
intro 6752
mp 6627 1035 6753
intro 6754
gen 6755
mp 327 1035 6756
intro 6757
dne 6758
mp 6616 1035 6759
intro 6760
gen 6761
mp 330 1035 6762
intro 6763
dne 6764
intro 6765
gen 6766
gen 6767
gen 6768
gen 6769
mp 341 6605 6770
intro 6771
+ 310 983
= 992 6773
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
= 4538 963
imp 6781 89
all 6782
imp 6783 89
spec 6778 5 1035
spec 6782 1 1035
= 6636 6639
+ 1 4538
+ 1 2767
= 6788 6789
= 4538 2767
imp 6790 6791
+ 1 4844
= 6793 13
= 4844 5
imp 6794 6795
all 6796
spec 46 323 1035
spec 6797 324 6798
spec 6792 17 6799
= 1 6640
subst 6801 6639 6642 6697 6695
subst 6645 6642 6639 6802 6688
subst 6635 315 6639 6803 1035
= 1 6628
subst 6805 312 6705 6747 6745
subst 6638 6705 312 6806 6724
subst 6638 312 6639 6804 6807
mp 6787 6800 6808
mp 325 6786 6809
intro 6810
mp 6784 6785 6811
intro 6812
mp 6780 1035 6813
intro 6814
gen 6815
mp 318 1035 6816
intro 6817
dne 6818
mp 970 1035 6819
intro 6820
gen 6821
mp 321 1035 6822
intro 6823
dne 6824
intro 6825
gen 6826
gen 6827
gen 6828
gen 6829
mp 336 6772 6830
intro 6831
+ 122 156
= 243 6833
imp 6834 89
all 6835
imp 6836 89
= 243 156
imp 6838 89
all 6839
imp 6840 89
= 314 5296
imp 6842 89
all 6843
imp 6844 89
= 314 137
imp 6846 89
all 6847
imp 6848 89
imp 6845 6849
imp 1512 6850
= 381 18
imp 6852 89
all 6853
imp 6854 89
= 381 17
imp 6856 89
all 6857
imp 6858 89
imp 6855 6859
imp 1630 6860
all 6861
spec 291 122 1035
spec 6862 17 6863
spec 6851 158 6864
= 158 158
spec 6839 5 1035
refl 158
law 6868
mp 6866 6867 6869
intro 6870
mp 6841 6865 6871
= 270 293
spec 6835 1 1035
= 241 1
= 1 6833
refl 293
law 6877
subst 6876 293 294 1035 6878
+ 0 241
= 1 6880
= 6880 1
+ 0 1736
spec 3 1736 1035
= 6880 2
refl 294
law 6886
subst 6885 270 1736 2282 6887
subst 6882 6883 1736 6884 6888
subst 6881 294 1736 6889 6887
subst 6875 1736 294 6890 2282
subst 6875 294 293 6879 6891
mp 6873 6874 6892
intro 6893
mp 6837 6872 6894
mp 585 1035 6895
intro 6896
gen 6897
mp 297 1035 6898
intro 6899
dne 6900
mp 274 1035 6901
intro 6902
gen 6903
mp 300 1035 6904
intro 6905
dne 6906
intro 6907
gen 6908
gen 6909
mp 308 6832 6910
intro 6911
+ 5 17
= 270 6913
imp 6914 89
all 6915
imp 6916 89
= 243 18
imp 6918 89
all 6919
imp 6920 89
imp 6921 365
imp 2354 6922
= 314 18
imp 6924 89
all 6925
imp 6926 89
imp 6927 1512
imp 1937 6928
all 6929
spec 286 17 1035
spec 6930 1 6931
spec 6923 5 6932
mp 282 6933 1035
spec 3052 1 3053
subst 365 8 13 6935 1035
mp 6917 6934 6936
intro 6937
intro 6938
gen 6939
gen 6940
gen 6941
mp 292 6912 6942
intro 6943
= 243 345
imp 6945 89
all 6946
+ 6452 1
= 6948 137
imp 6949 89
all 6950
imp 6951 89
spec 102 137 1035
subst 1630 0 17 4159 6953
intro 6954
= 123 0
imp 6956 89
all 6957
imp 6958 89
spec 268 17 1035
+ 0 137
= 6671 6961
imp 6962 89
all 6963
imp 6964 89
+ 0 5
= 5297 6966
imp 6967 89
all 6968
imp 6969 89
= 138 0
imp 6971 89
all 6972
imp 6973 89
imp 6970 6974
+ 6229 1
= 6976 18
imp 6977 89
all 6978
imp 6979 89
imp 6980 1342
all 6981
spec 176 17 1035
spec 6982 0 6983
spec 6975 122 6984
= 6948 6961
imp 6986 89
all 6987
imp 6988 89
= 6671 6452
imp 6990 89
all 6991
imp 6992 89
+ 6619 1
+ 310 137
= 6994 6995
imp 6996 89
all 6997
imp 6998 89
+ 6995 1
= 7000 5
imp 7001 89
all 7002
imp 7003 89
= 6994 5
imp 7005 89
all 7006
imp 7007 89
imp 7004 7008
imp 6999 7009
+ 0 122
+ 310 377
+ 7012 1
= 7013 17
imp 7014 89
all 7015
imp 7016 89
= 7013 5
imp 7018 89
all 7019
imp 7020 89
imp 118 7021
imp 7017 7022
all 7023
spec 135 313 1035
spec 7024 345 7025
spec 7010 7011 7026
= 313 345
= 6608 1
imp 7029 7008
spec 120 313 1035
spec 7030 345 7031
= 1 6452
spec 4552 17 4553
refl 345
law 7035
subst 7033 345 313 7034 7036
mp 7028 7032 7037
mp 6993 7027 7038
= 138 6961
imp 7040 89
all 7041
imp 7042 89
= 7000 310
imp 7044 89
all 7045
imp 7046 89
imp 1346 7004
imp 7047 7048
+ 377 310
+ 7050 1
= 7051 17
imp 7052 89
all 7053
imp 7054 89
= 7051 5
imp 7056 89
all 7057
imp 7058 89
imp 118 7059
imp 7055 7060
all 7061
spec 135 345 1035
spec 7062 122 7063
spec 7049 7011 7064
mp 6952 7065 1035
= 122 7011
= 137 1
imp 7068 1346
spec 120 122 1035
spec 7069 7011 7070
= 1 6961
spec 3 122 1035
refl 7011
law 7074
subst 7072 7011 122 7073 7075
mp 7067 7071 7076
mp 7043 7066 7077
mp 6989 7039 7078
mp 6965 6985 7079
mp 6959 6960 7080
mp 475 6955 7081
intro 7082
= 3203 137
imp 7084 89
all 7085
imp 7086 89
= 6948 311
imp 7088 89
all 7089
imp 7090 89
= 7000 2000
imp 7092 89
all 7093
imp 7094 89
+ 2000 1
= 7096 5
imp 7097 89
all 7098
imp 7099 89
imp 7100 7004
imp 7095 7101
spec 7062 243 7063
spec 7102 122 7103
= 345 243
= 6452 1
imp 7106 7004
spec 120 345 1035
spec 7107 243 7108
= 1 311
refl 243
law 7111
subst 7110 243 345 1035 7112
mp 7105 7109 7113
mp 7091 7104 7114
= 1483 137
imp 7116 89
all 7117
imp 7118 89
= 3203 1482
imp 7120 89
all 7121
imp 7122 89
* 377 122
= 7096 7124
imp 7125 89
all 7126
imp 7127 89
+ 7124 1
= 7129 5
imp 7130 89
all 7131
imp 7132 89
imp 7133 7100
imp 7128 7134
+ 4534 1
= 7136 17
imp 7137 89
all 7138
imp 7139 89
= 7136 5
imp 7141 89
all 7142
imp 7143 89
imp 118 7144
imp 7140 7145
all 7146
spec 135 243 1035
spec 7147 241 7148
spec 7135 122 7149
= 1338 310
imp 7151 89
all 7152
imp 7153 89
= 3452 377
imp 7155 89
all 7156
imp 7157 89
= 7096 378
imp 7159 89
all 7160
imp 7161 89
imp 118 7162
imp 7158 7163
= 5137 973
imp 7165 89
all 7166
imp 7167 89
+ 4707 1
= 7169 981
imp 7170 89
all 7171
imp 7172 89
imp 118 7173
imp 7168 7174
all 7175
= 5192 122
imp 7177 89
all 7178
imp 7179 89
+ 4848 1
= 7181 158
imp 7182 89
all 7183
imp 7184 89
imp 118 7185
imp 7180 7186
all 7187
all 7188
spec 167 137 1035
spec 7189 137 7190
spec 7176 1 7191
spec 7164 5 7192
spec 107 137 1035
mp 7154 7193 7194
mp 214 7195 4034
mp 7123 7150 7196
= 241 122
= 1482 1
imp 7199 7133
spec 120 241 1035
spec 7200 122 7201
mp 7198 7202 1035
mp 7119 7197 7203
mp 7087 7115 7204
mp 6952 7083 7205
mp 2358 1035 7206
intro 7207
= 381 137
imp 7209 89
all 7210
imp 7211 89
spec 7210 1 1035
= 2759 6452
+ 1 378
= 7215 3584
= 378 137
imp 7216 7217
+ 1 4707
= 7219 13
= 4707 5
imp 7220 7221
all 7222
spec 46 314 1035
spec 7223 122 7224
spec 7218 137 7225
= 962 1
+ 1482 314
+ 7124 378
= 7229 1
* 310 25
* 377 145
= 7232 1
= 7232 381
refl 7231
law 7235
subst 7234 25 5 1035 7236
subst 7233 311 6452 1035 7237
= 1 7232
* 377 123
+ 7124 381
= 7240 7241
* 973 8
+ 981 983
= 7243 7244
all 7245
spec 74 310 1035
spec 7246 17 7247
spec 7242 1 7248
subst 7239 7231 7228 7249 7236
subst 7230 7231 6452 7238 7250
= 962 7215
= 1 7124
refl 1482
law 7254
subst 7253 1482 137 1035 7255
refl 2759
law 7257
subst 7252 137 1482 7256 7258
subst 7227 7228 6452 7251 7259
mp 7214 7226 7260
mp 2355 7213 7261
intro 7262
mp 7212 1035 7263
intro 7264
gen 7265
mp 117 1035 7266
intro 7267
dne 7268
mp 2358 1035 7269
intro 7270
mp 210 7208 7271
intro 7272
dne 7273
mp 2358 1035 7274
intro 7275
gen 7276
mp 6947 1035 7277
intro 7278
dne 7279
mp 2354 1035 7280
intro 7281
gen 7282
mp 273 1035 7283
intro 7284
dne 7285
intro 7286
intro 7287
gen 7288
gen 7289
gen 7290
mp 287 6944 7291
intro 7292
spec 224 1 1035
spec 223 0 7294
mp 267 7295 1035
mp 112 7296 1366
intro 7297
gen 7298
mp 269 7293 7299
intro 7300
spec 2773 1 1035
= 244 242
spec 2761 5 1035
+ 137 1482
= 1 7305
refl 242
law 7307
subst 7306 242 244 1035 7308
mp 7303 7304 7309
intro 7310
mp 2763 7302 7311
intro 7312
mp 2775 1035 7313
intro 7314
gen 7315
mp 247 1035 7316
intro 7317
dne 7318
mp 2766 1035 7319
intro 7320
gen 7321
mp 250 1035 7322
intro 7323
dne 7324
intro 7325
gen 7326
gen 7327
gen 7328
mp 264 7301 7329
intro 7330
imp 127 89
= 231 230
imp 5861 89
= 230 2137
imp 7335 2585
imp 7334 7336
= 2137 231
imp 7338 697
imp 1434 7339
all 7340
spec 236 5 1035
spec 7341 17 7342
spec 7337 1 7343
imp 1335 89
imp 7345 2503
spec 216 17 1035
spec 7346 5 7347
mp 7332 7348 1035
mp 775 7344 7349
* 122 6
= 1 7351
refl 230
law 7353
subst 7352 230 231 1035 7354
mp 7333 7350 7355
subst 500 5 17 7356 1258
mp 37 1035 7357
intro 7358
= 2137 230
= 122 17
imp 7360 7361
imp 142 7362
* 137 203
= 7364 231
imp 7365 3208
imp 1342 7366
all 7367
spec 236 17 1035
spec 7368 5 7369
spec 7363 1 7370
mp 127 7371 1035
mp 232 7372 1035
mp 37 1035 7373
intro 7374
mp 7332 7359 7375
intro 7376
dne 7377
intro 7378
gen 7379
gen 7380
gen 7381
mp 240 7331 7382
intro 7383
* 1 6
= 7385 0
= 137 138
= 1 6520
refl 2922
law 7389
subst 7388 2922 122 2924 7390
subst 7387 0 1 1280 7391
subst 7068 123 17 1035 7392
intro 7393
= 5780 0
+ 1600 1
= 7396 0
imp 7397 201
spec 228 64 1035
spec 7398 1 7399
+ 1600 5
= 7401 1
* 5 178
= 1 7403
mulS 1 5
law 7405
refl 7385
law 7407
subst 7404 7385 5780 7406 7408
subst 7402 7385 0 1035 7409
mp 7395 7400 7410
mp 201 7394 7411
intro 7412
+ 7351 7385
+ 7351 0
= 7414 7415
+ 1 7403
= 7417 5406
= 7403 0
imp 7418 7419
* 17 438
+ 1 7421
= 7422 13
= 7421 5
imp 7423 7424
all 7425
spec 46 7385 1035
spec 7426 0 7427
spec 7420 7351 7428
* 137 178
+ 7430 7403
= 7431 1
* 123 6
* 5296 178
= 7434 1
* 17 6
* 122 178
= 7437 1
+ 7430 0
= 1 7439
add0 7351
law 7441
refl 7415
law 7443
subst 7440 7415 7351 7442 7444
= 1 7430
refl 7351
law 7447
subst 7446 7351 7436 1035 7448
subst 7438 7351 7415 7445 7449
* 1 178
= 7434 7451
refl 7433
law 7453
subst 7452 123 17 1035 7454
subst 7435 7436 7415 7450 7455
+ 1880 122
+ 64 7457
+ 1 7458
= 1 7434
* 4936 5349
+ 51 17
* 6036 7462
= 7463 1
+ 1 64
+ 7465 7457
+ 5 1600
+ 7467 1
+ 5 7396
= 7468 7469
spec 23 1 1035
spec 22 64 7471
spec 7470 7457 7472
* 1 5349
* 122 5349
+ 7474 7475
* 5 7462
* 137 7462
+ 7477 7478
= 7479 1
+ 7465 7475
+ 7467 7478
= 7482 7468
= 7478 1
+ 122 1880
spec 4552 1880 4553
+ 1419 158
+ 1682 156
= 7488 1
+ 122 158
+ 137 156
= 7491 138
refl 7490
law 7493
subst 7492 158 1880 2187 7494
+ 1 156
= 7488 7496
spec 53 122 1035
refl 7487
law 7499
subst 7497 1419 122 7498 7500
subst 7489 7490 7485 7495 7501
* 137 426
+ 1682 243
= 7503 7504
* 310 8
+ 311 314
= 7506 7507
all 7508
spec 74 122 1035
spec 7509 51 7510
spec 7505 5 7511
subst 7484 7487 7485 7502 7512
subst 7484 7485 7457 7486 7513
refl 7481
law 7515
subst 7483 7475 7457 7514 7516
+ 1 7478
= 7479 7518
= 7477 1
+ 52 64
+ 1438 1600
+ 1 1600
= 7522 7523
spec 53 1 1035
refl 7521
law 7526
subst 7524 52 1 7525 7527
* 5 426
+ 1438 59
= 7529 7530
spec 74 1 1035
spec 73 51 7532
spec 7531 5 7533
subst 7520 7521 7465 7528 7534
refl 7476
law 7536
subst 7519 7474 7465 7535 7537
subst 7480 7481 7466 7517 7538
* 6036 1
+ 59 243
= 7540 7541
spec 80 1 1035
spec 79 122 7543
spec 7542 5349 7544
subst 7464 7476 7466 7539 7545
subst 7464 7466 7459 7473 7546
* 4936 6
* 6036 178
= 7549 7540
refl 7548
law 7551
subst 7550 6 5349 5370 7552
subst 7452 123 4936 6057 7454
subst 7435 7548 7461 7553 7554
subst 7435 7461 7459 7547 7555
subst 7460 7433 7459 7556 7454
+ 7457 7465
+ 831 137
+ 7559 7467
= 7560 1
+ 64 122
+ 1 7562
+ 1880 7563
+ 1600 137
+ 5 7565
+ 831 7566
= 7567 1
+ 1880 7562
+ 1 7569
+ 831 7565
+ 5 7571
= 7572 8
+ 831 7396
+ 831 1
+ 1600 7575
= 7574 7576
+ 376 8
+ 5 6189
= 7578 7579
all 7580
spec 34 1880 1035
spec 7581 64 7582
spec 7577 122 7583
refl 7570
law 7585
subst 7573 7569 7458 7584 7586
+ 831 8
+ 5 7575
= 7588 7589
spec 7581 1 7582
spec 7590 7562 7591
subst 7568 7570 7459 7587 7592
+ 122 7465
+ 1880 7594
+ 137 7467
+ 831 7596
= 7597 7575
= 7596 1
+ 122 64
+ 1 7600
+ 137 1600
+ 5 7602
= 7603 8
spec 4552 64 4553
refl 7601
law 7606
subst 7604 7600 7562 7605 7607
+ 310 8
+ 5 1338
= 7609 7610
all 7611
spec 34 122 1035
spec 7612 1 7613
spec 6657 64 7614
subst 7599 7601 7563 7608 7615
refl 7595
law 7617
subst 7598 7594 7563 7616 7618
+ 7559 1
+ 831 138
= 7620 7621
+ 376 5
+ 7623 1
= 7624 7578
all 7625
spec 23 1880 1035
spec 7626 122 7627
spec 7622 7465 7628
subst 7561 7595 7564 7619 7629
subst 7561 7564 7459 7593 7630
+ 7457 7385
+ 7559 7403
= 7633 7620
= 7403 1
= 7403 59
subst 7636 6 5349 5370 7408
subst 7635 7474 7465 7535 7637
refl 7632
law 7639
subst 7634 7385 7465 7638 7640
= 7431 7417
= 7430 1
= 7430 243
subst 7644 6 5349 5370 7448
subst 7643 7475 7457 7514 7645
refl 7414
law 7647
subst 7642 7351 7457 7646 7648
subst 7432 7632 7558 7641 7649
subst 7432 7558 7459 7631 7650
subst 7432 7459 7433 7557 7651
subst 7432 7433 7415 7456 7652
mp 7416 7429 7653
mp 7386 7413 7654
mp 7361 1035 7655
intro 7656
gen 7657
mp 126 1035 7658
intro 7659
dne 7660
intro 7661
intro 7662
gen 7663
gen 7664
gen 7665
mp 237 7384 7666
intro 7667
+ 5 203
= 7669 0
= 203 0
imp 7670 7671
imp 227 7672
all 7673
= 5406 0
imp 7675 4101
ind 227
mp 7676 7677 4117
= 9 0
nz 8
law 7680
s 18
= 7682 1
+ 17 6
= 1 7684
addS 5 1
law 7686
refl 7669
law 7688
subst 7685 7669 9 7687 7689
subst 7683 7669 0 1035 7690
mp 7679 7681 7691
intro 7692
dne 7693
intro 7694
intro 7695
gen 7696
mp 7674 7678 7697
gen 7698
mp 229 7668 7699
intro 7700
= 179 17
imp 7702 89
all 7703
imp 7704 89
spec 191 5 1035
spec 5389 1 5390
spec 2538 5 7707
imp 699 2536
imp 131 7709
spec 220 5 1035
spec 7710 1 7711
mp 118 7712 1035
mp 197 7713 1035
mp 196 7708 7714
mp 214 7715 1035
mp 7705 7706 7716
intro 7717
dne 7718
intro 7719
intro 7720
gen 7721
gen 7722
mp 225 7701 7723
intro 7724
mp 202 5839 1035
= 656 122
imp 7727 89
all 7728
imp 7729 89
spec 7728 1 1035
+ 655 5
= 7732 1
= 1 143
refl 145
law 7735
subst 7734 145 17 1035 7736
subst 476 17 145 7737 4158
= 7732 138
+ 51 4936
+ 122 203
+ 137 6
= 1 7742
= 7742 1
+ 122 426
+ 137 5349
= 7746 1
+ 51 123
+ 51 5296
= 7749 426
refl 7748
law 7751
subst 7750 123 4936 6057 7752
+ 137 426
+ 51 138
= 7754 7755
spec 7612 51 7613
spec 7756 1 7757
subst 7747 7748 7740 7753 7758
= 7742 138
refl 7741
law 7761
subst 7760 203 426 5418 7762
subst 7744 7745 7740 7759 7763
subst 7743 7741 7740 7764 7762
+ 51 122
+ 7766 1
+ 51 137
+ 7768 5
= 7769 1
+ 7768 1
= 7771 7755
+ 5349 1
+ 51 8
= 7773 7774
all 7775
spec 23 51 1035
spec 7776 122 7777
spec 7772 1 7778
subst 7770 7748 7740 7753 7779
= 7732 13
= 655 1
spec 4552 51 4553
= 1 5328
= 5328 1
s 2922
s 6520
= 7787 203
refl 7786
law 7789
subst 7788 2922 122 2924 7790
addS 122 0
law 7792
subst 7785 7786 438 7791 7793
refl 5315
law 7795
subst 7784 5315 438 7794 7796
subst 7782 5315 7766 7783 7797
refl 677
law 7799
subst 7781 438 7766 7798 7800
subst 7733 7767 7740 7780 7801
subst 7733 7740 7741 7765 7802
subst 7739 203 5 5521 7803
subst 7733 145 17 7738 7804
mp 2529 7731 7805
intro 7806
mp 7730 1035 7807
intro 7808
gen 7809
mp 206 7726 7810
intro 7811
dne 7812
mp 2532 1035 7813
intro 7814
= 122 123
= 1 2922
add0 17
law 7818
refl 5356
law 7820
subst 7817 5356 17 7819 7821
subst 7816 0 1 1280 7822
subst 3182 25 5 1035 7823
mp 37 1035 7824
intro 7825
dne 7826
mp 2532 1035 7827
intro 7828
mp 202 7815 7829
intro 7830
dne 7831
mp 2532 1035 7832
intro 7833
gen 7834
mp 117 1035 7835
intro 7836
dne 7837
intro 7838
intro 7839
gen 7840
gen 7841
mp 221 7725 7842
intro 7843
imp 196 89
= 8 178
imp 7846 89
all 7847
imp 7848 89
imp 7845 7849
all 7850
imp 216 7851
all 7852
imp 112 89
imp 7854 267
all 7855
ind 216
mp 112 1035 1366
intro 7858
dne 7859
intro 7860
gen 7861
mp 7856 7857 7862
= 8 655
imp 7864 89
all 7865
imp 7866 89
spec 185 1 1035
spec 184 17 7868
spec 7346 1 1035
imp 1335 3435
spec 185 17 1035
spec 7871 1 7872
mp 131 7873 1035
subst 3407 203 5 5521 7874
mp 2532 1035 7875
intro 7876
mp 4030 7870 7877
mp 1237 7869 7878
subst 7867 203 5 5521 7879
mp 2432 1035 7880
intro 7881
gen 7882
mp 206 7726 7883
intro 7884
dne 7885
mp 7849 1035 7886
intro 7887
= 8 438
imp 7889 89
all 7890
imp 7891 89
spec 112 6 1035
subst 7892 0 1 1280 7893
mp 7849 1035 7894
intro 7895
mp 202 7888 7896
intro 7897
dne 7898
intro 7899
gen 7900
intro 7901
gen 7902
mp 7853 7863 7903
mp 217 7844 7904
intro 7905
imp 7671 89
= 6 203
imp 7908 89
all 7909
imp 7910 89
imp 7907 7911
imp 208 7912
all 7913
imp 4101 89
= 0 203
imp 7916 89
all 7917
imp 7918 89
imp 7915 7919
ind 208
mp 4101 1035 1369
intro 7922
dne 7923
intro 7924
mp 7920 7921 7925
= 203 203
spec 7909 1 1035
refl 203
law 7929
mp 7927 7928 7930
intro 7931
intro 7932
intro 7933
gen 7934
mp 7914 7926 7935
mp 209 7906 7936
intro 7937
mp 196 7708 1035
spec 120 1 1035
spec 119 5 7940
subst 500 5 1 1035 1258
mp 1256 7941 7942
mp 214 7939 7943
mp 7705 7706 7944
intro 7945
intro 7946
gen 7947
gen 7948
mp 200 7938 7949
intro 7950
nz 1
law 7952
= 7669 5354
+ 1 6
= 7955 5406
= 6 0
imp 7956 7957
+ 1 178
= 7959 13
= 178 5
imp 7960 7961
all 7962
spec 46 203 1035
spec 7963 0 7964
spec 7958 5 7965
= 7684 1
+ 178 5
= 7968 1
subst 7969 5 5354 6464 1035
+ 51 13
= 1 7968
+ 7462 5
= 7973 1
+ 51 18
= 7975 426
refl 7774
law 7977
subst 7976 8 13 6935 7978
+ 7462 1
+ 51 25
= 7980 7981
spec 7776 5 7777
spec 7982 1 7983
subst 7974 7774 7971 7979 7984
= 7968 13
refl 7
law 7987
subst 7986 6 5349 5370 7988
subst 7969 7773 7971 7985 7989
subst 7972 7 7971 7990 7988
+ 5 426
+ 17 5349
= 7993 1
+ 17 426
= 7995 7981
+ 122 8
+ 5 123
= 7997 7998
all 7999
spec 34 5 1035
spec 8000 51 8001
spec 7996 1 8002
subst 7994 7774 7971 7979 8003
= 7684 25
subst 8005 203 426 5418 7689
subst 7967 7992 7971 8004 8006
subst 7967 7971 7 7991 8007
subst 7967 7 5354 7970 8008
mp 7954 7966 8009
mp 7671 7953 8010
mp 89 1035 8011
intro 8012
gen 8013
mp 189 1035 8014
intro 8015
dne 8016
intro 8017
gen 8018
mp 192 7951 8019
intro 8020
spec 3467 1 1035
+ 438 5
= 8023 203
subst 500 5 25 6348 1258
= 8023 1
+ 51 42
s 25
s 145
= 1 8029
= 8029 1
+ 42 51
+ 4901 51
= 8033 1
+ 1 7462
= 7992 7774
spec 34 1 1035
spec 33 51 8037
spec 8036 17 8038
+ 1 5289
+ 5 5315
= 8041 8
spec 4937 51 4938
refl 8040
law 8044
subst 8042 5289 7462 8043 8045
+ 4901 1
= 8047 7998
spec 22 17 7471
spec 8048 51 8049
subst 8034 8040 8035 8046 8050
subst 8034 8035 8027 8039 8051
s 42
= 1 8033
+ 42 0
s 8055
+ 4901 0
s 8057
= 8058 203
add0 42
law 8060
refl 8056
law 8062
subst 8059 8055 42 8061 8063
addS 42 0
law 8065
subst 8034 8056 8053 8064 8066
refl 8032
law 8068
subst 8054 8032 8053 8067 8069
= 8029 203
refl 8028
law 8072
subst 8071 25 42 4939 8073
subst 8031 8053 8032 8070 8074
subst 8031 8032 8027 8052 8075
subst 8030 8028 8027 8076 8073
+ 7766 5
= 8078 1
+ 51 145
= 8080 426
refl 7981
law 8082
subst 8081 25 42 4939 8083
= 7767 7748
spec 7776 17 7777
spec 8085 1 8086
subst 8079 7981 8027 8084 8087
= 8023 13
= 438 1
= 1 5315
= 5315 1
= 7786 203
refl 5357
law 8094
subst 8093 5356 17 7819 8095
addS 17 0
law 8097
subst 8092 5357 178 8096 8098
refl 5289
law 8100
subst 8091 5289 178 8099 8101
subst 8090 5289 7462 8043 8102
refl 179
law 8104
subst 8089 178 7462 8103 8105
subst 8026 7980 8027 8088 8106
subst 8026 8027 8028 8077 8107
subst 8024 25 5 8025 8108
mp 180 8022 8109
intro 8110
mp 3469 1035 8111
intro 8112
gen 8113
mp 117 1035 8114
intro 8115
dne 8116
intro 8117
gen 8118
gen 8119
mp 186 8021 8120
intro 8121
spec 140 1 1035
+ 123 5
= 8124 18
= 5297 123
= 5296 122
imp 8126 8127
+ 6308 1
= 8129 8
= 6308 5
imp 8130 8131
all 8132
spec 40 123 1035
spec 8133 17 8134
spec 8128 5 8135
+ 5296 17
= 8137 1
+ 1 4901
+ 143 5
= 1 8140
= 8140 1
+ 309 5
= 8143 1
+ 5 4936
spec 8000 1 8001
spec 32 122 8146
+ 17 5296
= 8148 25
refl 7998
law 8150
subst 8149 123 4936 6057 8151
+ 309 1
+ 17 138
= 8153 8154
= 169 7997
all 8156
spec 23 5 1035
spec 8157 122 8158
spec 8155 1 8159
subst 8144 7998 8145 8152 8160
subst 8144 8145 8139 8147 8161
= 8140 13
refl 169
law 8164
subst 8163 145 4901 5227 8165
subst 8142 8047 8139 8162 8166
subst 8141 169 8139 8167 8165
+ 4936 5
+ 6036 17
= 8170 1
+ 1 145
+ 5 143
= 8173 8
refl 8172
law 8175
subst 8174 145 4901 5227 8176
+ 6036 1
= 8178 6656
spec 22 122 7471
spec 8179 5 8180
subst 8171 8172 8139 8177 8181
= 8137 42
refl 8124
law 8184
subst 8183 123 4936 6057 8185
subst 8138 8169 8139 8182 8186
subst 8138 8139 169 8168 8187
subst 8138 169 18 1035 8188
mp 8125 8136 8189
mp 124 8123 8190
intro 8191
mp 142 1035 8192
intro 8193
gen 8194
mp 172 1035 8195
intro 8196
dne 8197
intro 8198
gen 8199
gen 8200
gen 8201
mp 177 8122 8202
intro 8203
+ 2141 1
= 8205 156
imp 8206 89
all 8207
imp 8208 89
* 377 137
+ 8210 1
= 8211 2141
imp 8212 89
all 8213
imp 8214 89
+ 1880 243
+ 2141 8216
= 8217 156
spec 8213 8216 1035
+ 831 64
+ 8210 8220
= 8221 1736
+ 377 17
= 1 8223
refl 6229
law 8225
subst 8224 6229 137 1035 8226
subst 2992 137 6229 8227 3598
* 8223 5
+ 831 8229
+ 8210 8230
* 8223 1
= 8231 8232
= 1 5296
refl 123
law 8235
subst 8234 123 17 1035 8236
subst 476 17 123 8237 4158
= 8231 1
+ 1880 376
+ 2158 8240
+ 64 8241
* 6229 123
* 8223 5296
= 1 8244
= 8244 1
* 6239 4936
+ 17 377
* 8248 6036
= 8249 1
+ 64 1880
+ 2158 376
+ 8251 8252
+ 1600 831
+ 4683 1848
+ 8254 8255
= 8256 1
+ 1880 8252
+ 64 8258
+ 831 8255
+ 1600 8260
= 8261 7396
+ 831 6651
+ 4683 7575
= 8263 8264
spec 7581 2158 7582
spec 8265 376 8266
refl 8259
law 8268
subst 8262 8258 8241 8267 8269
+ 8254 1
= 8271 7576
+ 836 5
+ 8273 1
+ 836 8
= 8274 8275
all 8276
spec 23 64 1035
spec 8277 1880 8278
spec 8272 8252 8279
subst 8257 8259 8242 8270 8280
* 5 4936
* 310 4936
+ 8282 8283
* 17 6036
* 377 6036
+ 8285 8286
= 8287 1
+ 8251 8283
+ 8254 8286
= 8290 8271
= 8286 1
+ 314 2141
+ 378 8210
= 8294 1
+ 2158 2141
+ 4683 8210
= 8297 6651
spec 6682 122 6683
refl 8296
law 8300
subst 8298 2141 376 8299 8301
+ 1 8210
= 8294 8303
refl 8293
law 8305
subst 8304 314 2158 6684 8306
subst 8295 8296 8252 8302 8307
* 377 8
+ 378 381
= 8309 8310
spec 7246 1 7247
spec 8311 122 8312
subst 8292 8293 8252 8308 8313
refl 8289
law 8315
subst 8291 8283 8252 8314 8316
+ 1 8286
= 8287 8318
= 8285 1
+ 59 1880
+ 69 831
+ 1 831
= 8322 8323
refl 8321
law 8325
subst 8324 59 64 1633 8326
all 6048
spec 74 5 1035
spec 8328 1 8329
spec 72 122 8330
subst 8320 8321 8251 8327 8331
refl 8284
law 8333
subst 8319 8282 8251 8332 8334
subst 8288 8289 8253 8317 8335
* 8248 1
+ 70 381
= 8337 8338
* 145 1
+ 270 59
= 8340 8341
all 8342
spec 80 5 1035
spec 8343 310 8344
spec 8339 4936 8345
subst 8250 8284 8253 8336 8346
subst 8250 8253 8242 8281 8347
* 6239 123
* 8248 5296
= 8350 8337
refl 8349
law 8352
subst 8351 123 4936 6057 8353
* 1 5296
= 8244 8355
spec 5008 5 5009
refl 8243
law 8358
subst 8356 6229 6239 8357 8359
subst 8246 8349 8247 8354 8360
subst 8246 8247 8242 8348 8361
subst 8245 8243 8242 8362 8359
+ 2158 1880
+ 64 8364
+ 376 8365
+ 4683 831
+ 1600 8367
+ 1848 8368
= 8369 1
+ 376 8364
+ 64 8371
+ 1848 8367
+ 1600 8373
= 8374 7396
= 8373 1
+ 376 1880
+ 2158 8377
+ 1848 831
+ 4683 8379
= 8380 6651
+ 1 1848
= 6205 8382
spec 15 376 1035
spec 8383 1880 8384
refl 8378
law 8386
subst 8381 8377 8240 8385 8387
+ 1848 6651
+ 4683 6205
= 8389 8390
+ 1952 8
+ 1952 1
+ 5 8393
= 8392 8394
all 8395
spec 34 376 1035
spec 8396 2158 8397
spec 8391 1880 8398
subst 8376 8378 8241 8388 8399
refl 8372
law 8401
subst 8375 8371 8241 8400 8402
+ 1848 7396
+ 1600 6205
= 8404 8405
spec 8396 64 8397
spec 8406 8364 8407
subst 8370 8372 8242 8403 8408
* 6229 1
+ 1880 8410
+ 376 8411
+ 1848 8230
= 8413 6205
= 8230 1
+ 64 2158
+ 1880 8416
+ 1600 4683
+ 831 8418
= 8419 1
+ 1880 2158
+ 64 8421
+ 831 4683
+ 1600 8423
= 8424 7396
= 7575 8323
spec 15 1880 1035
spec 8426 2158 8427
refl 8422
law 8429
subst 8425 8421 8364 8428 8430
spec 7577 2158 7583
subst 8420 8422 8365 8431 8432
= 8230 7575
= 8229 1
* 6239 1
* 8248 5
= 8437 1
+ 59 314
+ 69 378
= 8440 1
+ 64 314
+ 1600 378
= 8443 7396
refl 8442
law 8445
subst 8444 314 2158 6684 8446
= 8440 7215
refl 8439
law 8449
subst 8448 59 64 1633 8450
subst 8441 8442 8416 8447 8451
spec 8339 1 8345
subst 8438 8439 8416 8452 8453
= 8229 64
refl 8410
law 8456
subst 8455 6229 6239 8357 8457
subst 8435 8436 8416 8454 8458
refl 8411
law 8460
subst 8434 8410 8416 8459 8461
subst 8415 8417 8365 8433 8462
refl 8412
law 8464
subst 8414 8411 8365 8463 8465
+ 1 8230
= 8231 8467
+ 2141 8411
refl 8469
law 8470
subst 8468 2141 376 8299 8471
subst 8239 8412 8366 8466 8472
subst 8239 8366 8242 8409 8473
subst 8239 8242 8243 8363 8474
subst 8233 123 17 8238 8475
subst 8222 6229 137 8228 8476
mp 8218 8219 8477
intro 8478
mp 8215 1035 8479
intro 8480
gen 8481
mp 126 1035 8482
intro 8483
dne 8484
mp 8209 1035 8485
intro 8486
gen 8487
mp 141 1035 8488
intro 8489
dne 8490
intro 8491
intro 8492
gen 8493
gen 8494
gen 8495
gen 8496
mp 168 8204 8497
intro 8498
+ 310 122
+ 8500 1
= 8501 143
imp 8502 89
all 8503
imp 8504 89
+ 377 137
+ 8506 1
= 8507 8500
imp 8508 89
all 8509
imp 8510 89
+ 8500 8
= 8512 143
spec 8509 8 1035
+ 8506 18
= 8515 4936
+ 8223 1
= 8515 8517
= 8515 1
+ 5 6606
+ 1 8520
+ 6229 123
+ 8223 5296
= 1 8523
= 8523 1
+ 6239 4936
+ 8248 6036
= 8527 1
+ 1 6606
+ 5 8529
spec 32 6606 8146
+ 310 4936
+ 5 8532
+ 377 6036
+ 17 8534
= 8535 25
= 8534 1
+ 1 8500
+ 5 8506
= 8539 8
spec 5008 122 5009
refl 8538
law 8542
subst 8540 8500 6606 8541 8543
+ 973 8
+ 5 5137
= 8545 8546
all 8547
spec 34 310 1035
spec 8548 1 8549
spec 4892 122 8550
subst 8537 8538 8529 8544 8551
refl 8533
law 8553
subst 8536 8532 8529 8552 8554
+ 8248 1
+ 17 3452
= 8556 8557
spec 8157 310 8158
spec 8558 4936 8559
subst 8528 8533 8530 8555 8560
subst 8528 8530 8521 8531 8561
+ 6239 123
+ 8248 5296
= 8564 8556
refl 8563
law 8566
subst 8565 123 4936 6057 8567
+ 1 5296
= 8523 8569
refl 8522
law 8571
subst 8570 6229 6239 8357 8572
subst 8525 8563 8526 8568 8573
subst 8525 8526 8521 8562 8574
subst 8524 8522 8521 8575 8572
+ 6606 13
+ 6617 6913
= 8578 1
+ 1 6239
+ 122 8580
+ 5 8248
+ 137 8582
= 8583 1
+ 122 6239
+ 1 8585
+ 137 8248
+ 5 8587
= 8588 8
+ 137 25
= 8590 8154
spec 7612 5 7613
spec 8591 310 8592
refl 8586
law 8594
subst 8589 8585 8520 8593 8595
spec 6657 6239 7614
subst 8584 8586 8521 8596 8597
+ 310 13
+ 122 8599
+ 377 6913
+ 137 8601
= 8602 138
= 8601 1
+ 1 6229
+ 5 8223
= 8606 8
refl 8605
law 8608
subst 8607 6229 6239 8357 8609
spec 4892 5 8550
subst 8604 8605 8580 8610 8611
refl 8600
law 8613
subst 8603 8599 8580 8612 8614
+ 6617 1
+ 137 3452
= 8616 8617
= 6976 7609
all 8619
spec 23 122 1035
spec 8620 310 8621
spec 8618 13 8622
subst 8579 8600 8581 8615 8623
subst 8579 8581 8521 8598 8624
+ 6606 8
+ 6617 18
= 8627 8616
refl 8626
law 8629
subst 8628 8 13 6935 8630
+ 1 18
= 8515 8632
refl 8512
law 8634
subst 8633 8500 6606 8541 8635
subst 8519 8626 8577 8631 8636
subst 8519 8577 8521 8625 8637
subst 8519 8521 8522 8576 8638
subst 8518 123 17 8238 8639
subst 8516 6229 137 8228 8640
mp 8513 8514 8641
intro 8642
mp 8511 1035 8643
intro 8644
gen 8645
mp 126 1035 8646
intro 8647
dne 8648
mp 8505 1035 8649
intro 8650
gen 8651
mp 141 1035 8652
intro 8653
dne 8654
intro 8655
intro 8656
gen 8657
gen 8658
gen 8659
gen 8660
mp 155 8499 8661
intro 8662
= 6655 17
spec 1479 8 1035
+ 310 18
= 8666 1
= 8666 13
= 1 6308
refl 5296
law 8670
subst 8669 5296 122 1035 8671
refl 122
law 8673
subst 2834 122 5296 8672 8674
+ 1 6036
+ 6308 5
= 1 8677
= 8677 1
+ 17 310
+ 8680 5
= 8681 1
+ 5 3584
spec 32 137 8146
+ 17 6229
= 8685 25
refl 6656
law 8687
subst 8686 138 3584 6251 8688
+ 8680 1
+ 17 1338
= 8690 8691
spec 8157 137 8158
spec 8692 1 8693
subst 8682 6656 8683 8689 8694
subst 8682 8683 8676 8684 8695
= 8677 13
spec 4675 5 4676
refl 5297
law 8699
subst 8697 5296 6036 8698 8700
subst 8679 8178 8676 8696 8701
subst 8678 5297 8676 8702 8700
+ 137 13
+ 310 6913
= 8705 1
+ 5 6308
= 8707 8
refl 8569
law 8709
subst 8708 5296 6036 8698 8710
spec 4893 1 4894
spec 7611 5 8712
subst 8706 8569 8676 8711 8713
= 8666 1338
refl 6655
law 8716
subst 8715 8 13 6935 8717
subst 8667 8704 8676 8714 8718
subst 8667 8676 5297 8703 8719
subst 8668 5296 122 8675 8720
subst 8667 123 17 8238 8721
mp 8664 8665 8722
intro 8723
mp 1481 1035 8724
intro 8725
gen 8726
mp 126 1035 8727
intro 8728
dne 8729
mp 1434 1035 8730
intro 8731
gen 8732
mp 126 1035 8733
intro 8734
dne 8735
intro 8736
intro 8737
gen 8738
gen 8739
gen 8740
mp 136 8663 8741
intro 8742
= 5354 1
spec 116 0 1035
= 5356 1
subst 8746 5 1 1035 5360
mp 8744 8745 8747
intro 8748
intro 8749
gen 8750
gen 8751
mp 121 8743 8752
intro 8753
spec 110 1 1035
mp 3 8755 3130
intro 8756
gen 8757
mp 113 8754 8758
intro 8759
= 5406 1
spec 105 0 1035
mp 8761 8762 5410
intro 8763
gen 8764
mp 108 8760 8765
intro 8766
* 1 0
= 8768 0
spec 100 0 1035
mul0 1
law 8771
mp 8769 8770 8772
intro 8773
gen 8774
mp 103 8767 8775
intro 8776
spec 95 1 1035
spec 56 1 1035
mp 56 8778 8779
intro 8780
gen 8781
mp 98 8777 8782
intro 8783
spec 90 51 1035
mp 53 8785 7525
intro 8786
gen 8787
mp 93 8784 8788
intro 8789
* 69 203
* 17 231
= 8791 8792
imp 84 8793
all 8794
* 59 0
* 5 8768
= 8796 8797
ind 84
* 69 0
= 8800 1
= 1383 70
= 1 4103
refl 8768
law 8804
subst 8803 8768 0 8772 8805
refl 4103
law 8807
subst 8802 0 8768 8806 8808
= 1 1383
mul0 5
law 8811
subst 8810 4103 0 8812 8808
subst 1360 4103 8797 8809 8813
mul0 59
law 8815
subst 8801 0 8797 8814 8816
mp 8798 8799 8817
* 624 6
= 8819 1
+ 82 69
* 624 5
+ 8822 624
= 8823 1
+ 83 69
* 122 69
+ 8826 624
= 8827 1
+ 59 5
* 17 8829
+ 69 17
* 122 8831
= 8832 270
= 1 7436
mulS 5 1
law 8835
refl 231
law 8837
subst 8834 231 8829 8836 8838
refl 8830
law 8840
subst 8833 8829 231 8839 8841
= 1 8832
* 122 461
+ 8826 270
= 8844 8845
spec 6052 59 6053
spec 8846 5 8847
subst 8843 8830 8825 8848 8841
subst 8828 8830 8792 8842 8849
+ 1 624
= 8823 8851
refl 8821
law 8853
subst 8852 82 83 1035 8854
subst 8824 8825 8792 8850 8855
mulS 69 1
law 8857
subst 8820 8821 8792 8856 8858
intro 8859
gen 8860
mp 8795 8818 8861
gen 8862
gen 8863
mp 87 8790 8864
intro 8865
* 345 5
= 8867 1
* 1 18
* 5 345
= 8870 1
+ 1142 64
+ 1880 1600
= 8873 1
+ 70 64
+ 158 1600
= 8876 1315
spec 66 1 1035
spec 65 5 8878
refl 8875
law 8880
subst 8877 64 59 8879 8881
= 8873 7523
spec 65 17 8878
refl 8872
law 8885
subst 8883 1142 70 8884 8886
subst 8874 8875 77 8882 8887
* 5 123
+ 1880 59
= 8889 8890
spec 73 17 7532
spec 8891 5 8892
subst 8871 8872 77 8888 8893
* 345 1
* 1 345
= 8895 8896
spec 66 18 1035
spec 8897 1 8898
subst 8868 8869 77 8894 8899
gen 8900
gen 8901
gen 8902
mp 81 8866 8903
intro 8904
* 17 7669
+ 69 230
= 8906 8907
imp 72 8908
all 8909
* 5 5406
+ 59 4103
= 8911 8912
ind 72
* 17 5354
= 8915 1
= 69 1
+ 59 0
+ 69 0
= 8919 461
refl 8918
law 8921
subst 8920 0 4103 8813 8922
= 1 8919
add0 59
law 8925
subst 8924 8918 59 8926 8922
subst 8917 8918 8912 8923 8927
= 8915 70
refl 8911
law 8930
subst 8929 5406 1 5410 8931
subst 8916 59 8912 8928 8932
mp 8913 8914 8933
* 122 7684
= 8935 1
* 17 9
* 122 7682
= 8938 1
+ 68 17
* 122 18
+ 8941 122
= 8942 1
+ 71 17
+ 624 158
+ 8945 122
= 8946 1
+ 70 17
+ 69 8948
+ 158 122
+ 624 8950
= 8951 625
mulS 17 1
law 8953
subst 7352 230 8948 8954 7354
refl 8949
law 8956
subst 8952 8948 230 8955 8957
+ 8945 1
+ 624 1315
= 8959 8960
+ 3189 1
+ 682 8
= 8962 8963
all 8964
spec 23 69 1035
spec 8965 70 8966
spec 8961 17 8967
subst 8947 8949 8907 8958 8968
= 8942 4936
refl 8940
law 8971
subst 8970 68 71 1035 8972
subst 8943 8944 8907 8969 8973
mulS 17 8
law 8975
subst 8939 8940 8907 8974 8976
= 8935 270
refl 8906
law 8979
subst 8978 7669 9 7687 8980
subst 8936 8937 8907 8977 8981
intro 8982
gen 8983
mp 8910 8934 8984
gen 8985
gen 8986
mp 75 8905 8987
intro 8988
* 203 5
= 231 8990
imp 65 8991
all 8992
= 8768 48
ind 65
= 4103 1
subst 1300 48 0 1298 1302
subst 8996 0 48 8997 8772
mp 8994 8995 8998
= 7436 1
= 8831 1
+ 64 5
* 6 17
= 1 9003
spec 62 1 1035
spec 61 5 9005
refl 8990
law 9007
subst 9004 8990 9002 9006 9008
= 8831 42
refl 8829
law 9011
subst 9010 59 64 1035 9012
subst 9001 9002 8990 9009 9013
subst 9000 8829 8990 9014 8836
intro 9015
gen 9016
mp 8993 8999 9017
gen 9018
mp 67 8989 9019
intro 9020
* 6 203
+ 231 203
= 9022 9023
imp 61 9024
all 9025
+ 8768 0
= 5655 9027
ind 61
= 5659 1
+ 4103 0
= 1 9031
add0 8768
law 9033
refl 9027
law 9035
subst 9032 9027 8768 9034 9036
subst 1360 8768 9027 9037 8806
subst 9030 0 9027 9038 5663
mp 9028 9029 9039
* 178 6
= 9041 1
+ 3482 178
= 9043 1
+ 60 6
+ 69 5
+ 9046 178
= 9047 1
+ 60 5
s 9049
+ 9046 17
s 9051
= 9052 1
+ 8829 1
s 9054
+ 8831 5
s 9056
= 9057 1
+ 8829 203
+ 8831 6
= 9060 7955
refl 9059
law 9062
subst 9061 8829 231 8839 9063
= 1 9060
addS 8829 1
law 9066
subst 9065 9059 9055 9067 9063
subst 9058 9059 9023 9064 9068
= 9052 203
+ 9046 1
+ 461 5
= 9071 9072
+ 3121 1
+ 625 5
= 9074 9075
all 9076
spec 29 59 1035
spec 9077 1 9078
spec 9073 5 9079
refl 9050
law 9081
subst 9070 9049 9054 9080 9082
subst 9053 9055 9023 9069 9083
addS 60 5
law 9085
subst 9048 9050 9023 9084 9086
= 9043 7959
subst 9088 58 60 1035 5790
subst 9044 9045 9023 9087 9089
mulS 6 1
law 9091
subst 9042 5788 9023 9090 9092
intro 9093
gen 9094
mp 9026 9040 9095
gen 9096
mp 63 9021 9097
intro 9098
* 51 203
= 9100 203
imp 56 9101
all 9102
* 51 0
= 9104 0
ind 56
mul0 51
law 9107
mp 9105 9106 9108
* 51 6
= 9110 1
+ 55 51
* 51 5
+ 9113 51
= 9114 1
+ 55 0
s 9116
+ 9113 0
s 9118
= 9119 1
s 55
s 9113
= 9122 203
refl 9121
law 9124
subst 9123 55 1 1035 9125
= 9119 203
add0 55
law 9128
refl 9117
law 9130
subst 9127 9116 55 9129 9131
subst 9120 9121 203 9126 9132
addS 55 0
law 9134
subst 9115 9117 203 9133 9135
mulS 51 1
law 9137
subst 9111 9112 203 9136 9138
intro 9139
gen 9140
mp 9103 9109 9141
mp 57 9099 9142
intro 9143
= 1438 1
+ 8768 1
+ 4103 5
= 9147 1
= 9147 13
refl 9146
law 9150
subst 9149 8768 0 8772 9151
subst 9148 2 1 3130 9152
mulS 1 0
law 9154
subst 9145 9146 1 9153 9155
gen 9156
mp 54 9144 9157
intro 9158
* 0 203
= 9160 0
imp 49 9161
all 9162
* 0 0
= 9164 0
ind 49
mul0 0
law 9167
mp 9165 9166 9168
* 0 6
= 9170 1
+ 48 0
+ 1299 0
= 9173 1
add0 48
law 9175
subst 9174 48 0 1035 9176
mulS 0 1
law 9178
subst 9171 9172 0 9177 9179
intro 9180
gen 9181
mp 9163 9169 9182
mp 50 9159 9183
intro 9184
= 123 25
imp 9186 7361
= 138 8
imp 9188 3208
all 9189
spec 40 17 1035
spec 9190 5 9191
spec 9187 1 9192
= 145 1
= 4901 1
spec 14 5 5400
subst 9195 13 8 9196 1035
subst 9194 42 8 9197 4939
mp 36 9193 9198
intro 9199
gen 9200
gen 9201
gen 9202
mp 47 9185 9203
intro 9204
+ 17 203
= 9206 7669
imp 9207 37
imp 38 9208
all 9209
= 5354 5406
imp 9211 114
ind 38
subst 8746 5406 1 5410 1035
subst 698 5354 1 9214 6464
intro 9215
mp 9212 9213 9216
= 8028 9
inj 25 8
law 9219
+ 122 6
= 9221 1
subst 9222 7669 9 7687 1035
= 1 9221
addS 17 1
law 9225
refl 9206
law 9227
subst 9224 9206 8028 9226 9228
subst 8031 9206 9 9223 9229
mp 9218 9220 9230
mp 36 1035 9231
intro 9232
intro 9233
gen 9234
mp 9210 9217 9235
gen 9236
gen 9237
mp 41 9205 9238
intro 9239
+ 122 18
= 9241 1
+ 345 5
= 9243 1
+ 6913 1
+ 313 1
+ 17 123
= 9246 9247
spec 8157 17 8158
spec 9248 1 9249
= 9243 13
spec 4937 5 4938
refl 19
law 9253
subst 9251 18 6913 9252 9254
subst 9244 9245 31 9250 9255
= 1 9243
+ 345 1
+ 122 25
= 9258 9259
spec 6675 5 6676
spec 9260 1 9261
subst 9257 19 20 9262 9254
subst 9242 19 31 9256 9263
gen 9264
gen 9265
gen 9266
mp 35 9240 9267
intro 9268
+ 17 13
+ 145 17
= 1 9271
spec 6675 1 6676
spec 8156 5 9273
refl 26
law 9275
subst 9272 26 9270 9274 9276
= 9241 123
refl 20
law 9279
subst 9278 8 13 6935 9280
subst 9242 9270 26 9277 9281
subst 9244 20 26 9282 9262
gen 9283
gen 9284
gen 9285
mp 30 9269 9286
intro 9287
+ 18 203
+ 17 7669
= 9289 9290
imp 21 9291
all 9292
+ 8 0
+ 5 5406
= 9294 9295
ind 21
+ 18 0
= 9298 1
= 18 25
= 1 5354
refl 5406
law 9302
subst 9301 5406 1 5410 9303
subst 9300 1 5406 9304 6473
add0 8
law 9306
subst 9299 8 9295 9305 9307
mp 9296 9297 9308
+ 345 6
= 9310 1
s 19
s 9243
= 9313 1
s 20
s 9241
= 9316 1
+ 17 9
+ 122 7682
= 9319 123
refl 9318
law 9321
subst 9320 9 7669 7690 9322
= 1 9319
addS 17 8
law 9325
subst 9324 9318 9315 9326 9322
subst 9317 9318 9290 9323 9327
= 9313 203
refl 9312
law 9330
subst 9329 19 20 1035 9331
subst 9314 9315 9290 9328 9332
addS 18 1
law 9334
subst 9311 9312 9290 9333 9335
intro 9336
gen 9337
mp 9293 9309 9338
gen 9339
gen 9340
mp 24 9288 9341
intro 9342
+ 203 5
= 7669 9344
imp 14 9345
all 9346
= 5406 2
ind 14
= 1 6966
refl 2
law 9351
subst 9350 2 1 3130 9352
subst 8744 1 2 9353 5410
mp 9348 9349 9354
s 13
+ 6 17
= 1 9357
spec 11 1 1035
spec 10 5 9359
refl 9344
law 9361
subst 9358 9344 9356 9360 9362
= 7682 203
refl 9
law 9365
subst 9364 8 13 1035 9366
subst 7683 9356 9344 9363 9367
subst 7967 9 9344 9368 7687
intro 9369
gen 9370
mp 9347 9355 9371
gen 9372
mp 16 9343 9373
intro 9374
+ 6 203
s 7669
= 9376 9377
imp 10 9378
all 9379
+ 203 0
= 9381 5407
ind 10
+ 6 0
= 9384 1
subst 7908 1 5406 9304 7930
add0 203
law 9387
subst 9385 203 5407 9386 9388
mp 9382 9383 9389
+ 178 6
= 9391 1
s 7
s 7968
= 9394 1
s 9
s 7682
= 9397 203
refl 9396
law 9399
subst 9398 9 7669 7690 9400
= 9394 203
refl 9393
law 9403
subst 9402 7 9 1035 9404
subst 9395 9396 9377 9401 9405
addS 6 1
law 9407
subst 9392 9393 9377 9406 9408
intro 9409
gen 9410
mp 9380 9390 9411
gen 9412
mp 12 9375 9413
intro 9414
+ 0 203
= 9416 203
imp 3 9417
all 9418
+ 0 0
= 9420 0
ind 3
add0 0
law 9423
mp 9421 9422 9424
+ 0 6
= 9426 1
s 2
s 6966
= 9429 203
refl 9428
law 9431
subst 9430 2 1 1035 9432
addS 0 1
law 9434
subst 9427 9428 203 9433 9435
intro 9436
gen 9437
mp 9419 9425 9438
mp 4 9415 9439"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 12
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 6
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 10
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 13
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 12 result3
    (link Peanis.Theory.pa target part3.rest 6 result4
    (link Peanis.Theory.pa target part4.rest 10 result5
    (link Peanis.Theory.pa target part5.rest 13 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (n4 = (Nat.succ 0)))) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n3 * n1) + (n0 * n4)) = ((n3 * n2) + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∃ n5 : Nat, ((n4 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n4 * n5) = n3)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (∃ n6 : Nat, ((n5 * n6) = n4))))))) → (n4 = (Nat.succ 0)))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((n3 * n1) + (n0 * n4)) = ((n3 * n2) + (n0 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n2 + (n0 * n5))))))))))) :=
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
