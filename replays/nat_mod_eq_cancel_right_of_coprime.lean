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
* 38 9
* 3 0
+ 39 40
* 19 9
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
* 1 17
= 70 1132
spec 66 5 1035
spec 1133 1 1134
+ 17 378
+ 682 381
= 1136 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
* 1 122
= 270 1145
spec 66 17 1035
spec 1146 1 1147
subst 1144 70 1132 1148 1035
subst 1131 59 64 1135 1149
mp 910 1123 1150
intro 1151
intro 1152
gen 1153
gen 1154
gen 1155
gen 1156
intro 1157
spec 940 1 1035
mp 533 1035 1035
intro 1160
intro 1161
mp 545 1035 1162
intro 1163
dne 1164
mp 533 1159 1165
mp 543 1035 1035
intro 1167
intro 1168
mp 545 1035 1169
intro 1170
dne 1171
mp 415 1035 1035
intro 1173
intro 1174
mp 542 1172 1175
intro 1176
dne 1177
mp 415 1166 1178
intro 1179
mp 942 1035 1180
spec 938 1 1035
imp 537 533
imp 595 1183
= 70 122
imp 1185 89
all 1186
imp 1187 89
all 1184
imp 1189 89
imp 1188 1190
= 70 137
imp 1192 89
all 1193
imp 1194 89
imp 1191 89
imp 1196 89
imp 1195 1197
mp 1196 1035 1035
intro 1199
intro 1200
mp 1198 1035 1201
intro 1202
dne 1203
mp 1189 1035 1035
intro 1205
intro 1206
mp 1191 1204 1207
intro 1208
dne 1209
spec 1184 1 1210
mp 537 1211 1035
mp 533 1212 1035
subst 305 5 51 1035 1213
mp 863 1182 1214
intro 1215
intro 1216
gen 1217
intro 1218
mp 943 1181 1219
intro 1220
intro 1221
gen 1222
gen 1223
gen 1224
mp 950 1158 1225
intro 1226
spec 936 1 1035
spec 935 51 1228
mp 863 1229 1035
spec 97 1 1035
mp 97 1230 1231
intro 1232
gen 1233
mp 939 1227 1234
intro 1235
imp 499 89
= 8 122
imp 1238 89
all 1239
imp 1240 89
imp 1241 698
imp 131 1242
spec 224 5 1035
spec 1243 1 1244
imp 202 131
imp 282 1246
spec 926 5 1035
spec 1247 1 1248
mp 305 1249 1035
mp 202 1250 1035
mp 118 1245 1251
spec 926 1 1035
spec 925 5 1253
mp 415 1254 1035
mp 1237 1255 1035
mp 214 1252 1256
mp 114 1035 1257
intro 1258
= 1 5
refl 5
law 1261
subst 500 5 0 1035 1262
subst 114 0 5 1263 1035
intro 1264
= 48 17
imp 1266 89
all 1267
imp 1268 89
spec 932 5 1035
subst 533 1 0 1035 1035
mp 1269 1270 1271
mp 499 1265 1272
refl 1
law 1274
subst 1260 1 5 1273 1275
mp 114 1035 1276
intro 1277
mp 202 1259 1278
intro 1279
dne 1280
mp 114 1035 1281
intro 1282
subst 1260 1 0 1035 1275
subst 698 0 1 1284 1035
intro 1285
spec 932 1 1035
subst 415 5 0 1035 1035
mp 931 1287 1288
mp 201 1286 1289
mp 114 1035 1290
intro 1291
mp 1237 1283 1292
intro 1293
dne 1294
intro 1295
intro 1296
gen 1297
gen 1298
mp 937 1236 1299
intro 1300
spec 49 1 1035
* 0 5
= 1 1303
refl 48
law 1305
subst 1304 48 5 1035 1306
subst 698 48 0 1302 1307
mp 499 1035 1308
intro 1309
gen 1310
mp 930 1035 1311
intro 1312
dne 1313
intro 1314
gen 1315
mp 933 1301 1316
intro 1317
+ 158 1
= 1319 17
imp 1320 89
all 1321
imp 1322 89
= 123 158
imp 1324 89
all 1325
imp 1326 89
= 138 156
imp 1328 89
all 1329
imp 1330 89
= 157 5
imp 1332 89
all 1333
imp 1334 89
= 138 5
imp 1336 89
all 1337
imp 1338 89
imp 1335 1339
imp 1331 1340
+ 310 1
= 1342 17
imp 1343 89
all 1344
imp 1345 89
= 1342 5
imp 1347 89
all 1348
imp 1349 89
imp 118 1350
imp 1346 1351
all 1352
spec 135 17 1035
spec 1353 70 1354
spec 1341 5 1355
= 138 241
imp 1357 89
all 1358
imp 1359 89
imp 430 1360
spec 922 17 1035
spec 1361 1 1362
= 0 1
imp 1364 89
imp 1365 430
imp 112 1366
spec 220 0 1035
spec 1367 1 1368
spec 112 1 1035
mp 112 1369 1370
refl 0
law 1372
subst 201 0 1 1035 1373
mp 201 1035 1374
intro 1375
mp 1365 1371 1376
mp 430 1363 1377
mp 1327 1356 1378
= 158 1
imp 1380 1335
spec 120 70 1035
spec 1381 5 1382
mp 302 1383 1035
mp 1323 1379 1384
intro 1385
* 17 0
mul0 17
law 1388
= 158 270
refl 70
law 1391
subst 1390 1 0 1035 1392
subst 1380 1387 0 1389 1393
= 1 158
subst 1395 70 5 1035 1392
subst 698 70 0 1394 1396
mp 499 1035 1397
intro 1398
mp 202 1386 1399
mp 127 1035 1400
intro 1401
gen 1402
mp 304 1035 1403
intro 1404
dne 1405
intro 1406
intro 1407
gen 1408
gen 1409
mp 927 1318 1410
intro 1411
* 17 51
+ 1413 1
= 1414 69
imp 1415 89
all 1416
imp 1417 89
= 25 1413
imp 1419 89
all 1420
imp 1421 89
* 122 51
= 123 1423
imp 1424 89
all 1425
imp 1426 89
+ 1423 1
= 1428 5
imp 1429 89
all 1430
imp 1431 89
imp 1432 131
imp 1427 1433
= 138 17
imp 1435 89
all 1436
imp 1437 89
imp 118 1339
imp 1438 1439
all 1440
* 5 51
spec 135 5 1035
spec 1441 1442 1443
spec 1434 59 1444
= 5 1442
imp 698 131
spec 120 5 1035
spec 1447 1442 1448
= 1 1413
spec 53 5 1035
refl 1442
law 1452
subst 1450 1442 5 1451 1453
mp 1446 1449 1454
mp 1422 1445 1455
= 25 17
imp 1457 89
all 1458
imp 1459 89
= 123 122
imp 1461 89
all 1462
imp 1463 89
= 1428 158
imp 1465 89
all 1466
imp 1467 89
imp 430 1468
imp 1464 1469
= 138 137
imp 1471 89
all 1472
imp 1473 89
= 157 241
imp 1475 89
all 1476
imp 1477 89
imp 118 1478
imp 1474 1479
all 1480
= 1342 122
imp 1482 89
all 1483
imp 1484 89
* 310 17
+ 1486 1
= 1487 158
imp 1488 89
all 1489
imp 1490 89
imp 118 1491
imp 1485 1492
all 1493
all 1494
spec 167 5 1035
spec 1495 5 1496
spec 1481 51 1497
spec 1470 1 1498
spec 107 5 1035
mp 1460 1499 1500
mp 430 1501 1035
mp 1418 1456 1502
intro 1503
gen 1504
gen 1505
mp 923 1412 1506
intro 1507
= 314 69
imp 1509 89
all 1510
imp 1511 89
= 314 5
imp 1513 89
all 1514
imp 1515 89
imp 1512 1516
all 1517
* 122 377
+ 1519 981
+ 376 983
= 1520 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
= 983 158
imp 1529 89
all 1530
imp 1531 89
imp 1532 305
all 1533
+ 377 69
+ 310 70
= 1535 1536
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1534 1543
imp 1528 1544
all 1545
* 122 973
+ 1547 1011
+ 380 1013
= 1548 1549
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
= 1013 158
imp 1557 89
all 1558
imp 1559 89
imp 1560 305
all 1561
+ 973 69
= 1563 397
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1562 1570
imp 1556 1571
all 1572
all 1573
v n9
* 1575 5
+ 376 1576
* 1575 1
+ 380 1578
= 1577 1579
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
= 1578 158
imp 1587 89
all 1588
imp 1589 89
imp 1590 305
all 1591
imp 1592 404
imp 1586 1593
all 1594
all 1595
all 1596
spec 410 122 1035
spec 1597 17 1598
spec 1574 5 1599
spec 1546 1 1600
spec 406 122 1601
mp 910 1602 1035
* 5 17
= 314 1604
imp 1605 89
all 1606
imp 1607 89
imp 1608 1516
imp 1516 1608
imp 1610 89
imp 1609 1611
imp 415 1077
all 1613
imp 840 415
imp 415 840
imp 1616 89
imp 1615 1617
imp 1618 89
imp 1614 1619
spec 898 1 1035
spec 897 5 1621
spec 1620 137 1622
mp 1064 1623 1035
mp 1609 1035 1035
intro 1625
intro 1626
mp 1612 1624 1627
intro 1628
dne 1629
= 381 5
imp 1631 89
all 1632
imp 1633 89
subst 1634 59 64 1135 1035
mp 1608 1630 1635
intro 1636
gen 1637
mp 1518 1603 1638
intro 1639
intro 1640
gen 1641
gen 1642
gen 1643
gen 1644
mp 916 1508 1645
intro 1646
spec 53 17 1035
= 59 158
imp 1649 89
all 1650
imp 1651 89
imp 533 863
imp 415 1653
all 1654
imp 1655 89
imp 859 1656
imp 1657 89
imp 1658 89
imp 97 1659
imp 1660 89
= 55 122
imp 1662 89
all 1663
imp 1664 89
imp 537 863
imp 533 1666
all 1667
imp 1668 89
imp 1665 1669
imp 1670 89
imp 1671 89
imp 859 1672
imp 1673 89
= 59 156
imp 1675 89
all 1676
imp 1677 89
= 59 682
imp 1679 89
all 1680
imp 1681 89
* 137 51
= 59 1683
imp 1684 89
all 1685
imp 1686 89
imp 1682 1687
imp 1678 1688
imp 1674 1689
= 55 137
imp 1691 89
all 1692
imp 1693 89
imp 595 863
imp 537 1695
all 1696
imp 1697 89
imp 1694 1698
imp 1699 89
imp 1700 89
imp 1665 1701
imp 1702 89
= 59 1413
imp 1704 89
all 1705
imp 1706 89
imp 835 1707
imp 840 1708
imp 1703 1709
all 1710
imp 816 537
imp 595 1712
all 1713
imp 1714 89
imp 808 1715
imp 1716 89
imp 1717 89
imp 812 1718
imp 1719 89
imp 830 840
imp 835 1721
imp 1720 1722
all 1723
all 1724
spec 847 1 1035
spec 846 5 1726
spec 1725 51 1727
spec 1711 17 1728
spec 1690 1 1729
spec 874 1 1035
spec 873 5 1731
mp 886 1732 1035
mp 1661 1730 1733
= 1132 70
spec 1650 17 1035
subst 1395 70 1132 1148 1392
mp 1735 1736 1737
intro 1738
mp 1652 1734 1739
mp 890 1740 1035
subst 305 1413 17 1648 1741
intro 1742
mp 891 1035 1743
= 70 241
imp 1745 89
all 1746
imp 1747 89
imp 1195 1748
spec 882 1 1035
spec 881 17 1750
spec 1749 5 1751
mp 533 1752 1035
intro 1753
mp 892 1744 1754
intro 1755
intro 1756
gen 1757
gen 1758
gen 1759
mp 899 1647 1760
intro 1761
= 243 624
imp 1763 89
all 1764
imp 1765 89
* 122 64
= 1767 69
spec 1764 64 1035
* 137 1604
= 1770 1
* 270 5
* 241 17
= 1773 1132
refl 1772
law 1775
subst 1774 270 17 1035 1776
= 1 1773
* 241 1
* 137 59
= 1779 1780
* 311 1
* 310 59
= 1782 1783
all 1784
spec 86 122 1035
spec 1785 1 1786
spec 1781 5 1787
subst 1778 1772 1767 1788 1776
subst 1771 1772 69 1777 1789
mp 1768 1769 1790
intro 1791
mp 1766 1035 1792
intro 1793
gen 1794
mp 273 1035 1795
intro 1796
dne 1797
intro 1798
gen 1799
gen 1800
gen 1801
mp 883 1762 1802
intro 1803
spec 97 5 1035
mp 859 1035 1805
mp 97 1035 1231
spec 850 1 1035
spec 849 51 1808
mp 533 1159 1035
mp 415 1810 1035
mp 852 1809 1811
intro 1812
intro 1813
gen 1814
mp 866 1807 1815
intro 1816
mp 869 1806 1817
intro 1818
intro 1819
gen 1820
gen 1821
mp 875 1804 1822
intro 1823
spec 92 5 1035
subst 282 5 1 1035 1825
intro 1826
gen 1827
gen 1828
mp 851 1824 1829
intro 1830
= 59 1519
imp 1832 89
all 1833
imp 1834 89
= 59 376
imp 1836 89
all 1837
imp 1838 89
* 137 973
= 59 1840
imp 1841 89
all 1842
imp 1843 89
* 137 377
= 59 1845
imp 1846 89
all 1847
imp 1848 89
imp 1849 415
imp 1844 1850
all 1851
imp 1852 89
imp 1839 1853
imp 1854 89
imp 1855 89
imp 1835 1856
imp 1857 89
imp 1858 89
all 1859
* 310 1004
= 59 1861
imp 1862 89
all 1863
imp 1864 89
imp 1865 538
all 1866
imp 1867 89
imp 415 1868
imp 1869 89
imp 1870 89
imp 1844 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
* 5 122
* 5 137
spec 783 1878 1035
spec 1876 1877 1879
= 70 380
imp 1881 89
all 1882
imp 1883 89
= 270 376
imp 1885 89
all 1886
imp 1887 89
= 270 1519
imp 1889 89
all 1890
imp 1891 89
mp 1855 1035 1035
intro 1893
intro 1894
mp 1857 1035 1895
intro 1896
dne 1897
mp 1852 1035 1035
intro 1899
intro 1900
mp 1854 1898 1901
intro 1902
dne 1903
spec 1851 17 1904
= 826 826
spec 1890 310 1035
refl 826
law 1908
mp 1906 1907 1909
intro 1910
mp 1892 1905 1911
= 831 831
spec 1886 137 1035
refl 831
law 1915
mp 1913 1914 1916
intro 1917
mp 1888 1912 1918
* 137 310
= 270 1920
imp 1921 89
all 1922
imp 1923 89
= 70 1920
imp 1925 89
all 1926
imp 1927 89
imp 282 365
imp 585 1929
= 314 17
imp 1931 89
all 1932
imp 1933 89
imp 305 1516
imp 1934 1935
all 1936
spec 788 17 1035
spec 1937 5 1938
spec 1930 380 1939
= 270 1845
imp 1941 89
all 1942
imp 1943 89
= 270 1840
imp 1945 89
all 1946
imp 1947 89
* 310 973
= 59 1949
imp 1950 89
all 1951
imp 1952 89
imp 1953 533
imp 1865 1954
= 70 1845
imp 1956 89
all 1957
imp 1958 89
all 1955
imp 1960 89
imp 1959 1961
= 70 1840
imp 1963 89
all 1964
imp 1965 89
imp 1962 89
imp 1967 89
imp 1966 1968
mp 1967 1035 1035
intro 1970
intro 1971
mp 1969 1035 1972
intro 1973
dne 1974
mp 1960 1035 1035
intro 1976
intro 1977
mp 1962 1975 1978
intro 1979
dne 1980
spec 1955 17 1981
mp 1948 1982 1035
mp 1944 1983 1035
mp 274 1940 1984
* 310 377
= 59 1986
imp 1987 89
all 1988
imp 1989 89
* 1486 1
= 1991 311
imp 1992 89
all 1993
imp 1994 89
imp 305 1995
* 377 17
* 1997 1
= 1998 378
imp 1999 89
all 2000
imp 2001 89
imp 305 2002
all 2003
spec 797 122 1035
spec 2004 1 2005
spec 1996 137 2006
imp 977 816
imp 1008 2008
= 314 377
imp 2010 89
all 2011
imp 2012 89
all 2009
imp 2014 89
imp 2013 2015
= 314 973
imp 2017 89
all 2018
imp 2019 89
imp 2016 89
imp 2021 89
imp 2020 2022
mp 2021 1035 1035
intro 2024
intro 2025
mp 2023 1035 2026
intro 2027
dne 2028
mp 2014 1035 1035
intro 2030
intro 2031
mp 2016 2029 2032
intro 2033
dne 2034
spec 2009 1 2035
= 1779 1840
imp 2037 89
all 2038
imp 2039 89
imp 735 89
= 137 0
imp 2042 89
imp 1995 305
imp 2043 2044
= 310 0
imp 2046 89
imp 2002 305
imp 2047 2048
all 2049
spec 803 122 1035
spec 2050 1 2051
spec 2045 377 2052
mp 2041 2053 1035
= 1 241
refl 270
law 2056
subst 2055 270 5 1035 2057
mp 1966 1035 1035
intro 2059
intro 2060
mp 1969 1035 2061
intro 2062
dne 2063
subst 1865 5 270 2058 2064
mp 2040 2054 2065
mp 977 2036 2066
= 1779 1845
imp 2068 89
all 2069
imp 2070 89
spec 2045 310 2052
mp 2041 2072 1035
mp 1959 1035 1035
intro 2074
intro 2075
mp 1962 1975 2076
intro 2077
dne 2078
subst 1953 5 270 2058 2079
mp 2071 2073 2080
mp 816 2067 2081
mp 595 2007 2082
subst 1990 270 5 1035 2083
mp 1928 1985 2084
mp 1924 1035 2085
intro 2086
gen 2087
mp 281 1919 2088
intro 2089
dne 2090
mp 1884 1035 2091
intro 2092
gen 2093
mp 1860 1880 2094
intro 2095
dne 2096
mp 840 1035 2097
intro 2098
= 1 836
= 1145 0
spec 49 17 1035
subst 2101 0 5 1263 2102
refl 1604
law 2104
subst 2100 1604 0 2103 2105
spec 102 1 1035
subst 305 0 1604 2106 2107
mp 840 1035 2108
intro 2109
mp 1237 2099 2110
intro 2111
dne 2112
intro 2113
intro 2114
intro 2115
gen 2116
gen 2117
gen 2118
gen 2119
gen 2120
mp 848 1831 2121
intro 2122
spec 272 1 1035
= 137 203
imp 2125 89
all 2126
spec 208 122 1035
mp 2041 2128 1035
= 158 17
* 158 203
= 2131 230
* 156 203
* 122 203
= 2133 2134
= 156 122
imp 2135 2136
* 310 122
* 2138 203
= 2139 231
= 2138 5
imp 2140 2141
all 2142
spec 239 158 1035
spec 2143 17 2144
spec 2137 1 2145
* 156 1
= 2147 270
* 156 310
= 2149 1
* 682 5
* 310 137
* 2152 17
= 2153 1
* 1 310
= 314 2155
spec 66 137 1035
spec 2156 17 2157
subst 2154 156 831 2158 1035
* 5 380
= 1 2153
* 380 5
* 1920 17
= 2163 1
* 122 1878
* 137 826
= 2166 1
* 1877 137
* 831 1
* 17 243
= 2169 2170
* 158 1
* 122 59
= 2172 2173
all 2174
spec 86 5 1035
spec 2175 122 2176
spec 2171 137 2177
* 158 137
= 2149 2155
* 1 137
= 243 2181
spec 66 122 1035
spec 2182 5 2183
refl 2179
law 2185
subst 2180 158 1877 2184 2186
= 1 2149
* 137 70
= 2147 2189
spec 1785 5 1786
spec 2190 137 2191
subst 2188 2179 2165 2192 2186
subst 2167 2179 2168 2187 2193
subst 2167 2168 2160 2178 2194
* 122 241
* 137 1486
= 2197 243
spec 2156 5 2157
refl 2196
law 2200
subst 2198 241 1878 2199 2201
* 1920 1
* 137 314
= 2203 2204
spec 1785 137 1786
spec 2205 5 2206
subst 2164 2196 2165 2202 2207
subst 2164 2165 2160 2195 2208
= 2153 1132
spec 2156 122 2157
refl 2151
law 2212
subst 2210 682 380 2211 2213
subst 2154 2162 2160 2209 2214
subst 2161 2151 2160 2215 2213
subst 2150 2168 2160 2178 2187
subst 2150 2160 2151 2216 2217
subst 2150 2151 831 2159 2218
subst 2148 137 203 1035 2219
mp 2132 2146 2220
mp 2130 1035 2221
intro 2222
gen 2223
mp 2127 2129 2224
intro 2225
dne 2226
mp 302 2124 2227
intro 2228
mp 274 1035 2229
intro 2230
gen 2231
mp 793 1035 2232
intro 2233
dne 2234
intro 2235
intro 2236
gen 2237
gen 2238
gen 2239
mp 804 2123 2240
intro 2241
* 682 1
= 2243 156
imp 2244 89
all 2245
imp 2246 89
spec 2245 1 1035
= 2151 1
* 122 70
* 137 158
= 2251 243
refl 2250
law 2253
subst 2252 70 5 1035 2254
* 1 836
= 1 2251
= 2251 1
* 122 1132
* 137 1877
= 2260 1
* 1 624
* 5 682
= 2263 59
spec 2182 17 2183
refl 2262
law 2266
subst 2264 624 836 2265 2267
* 1145 17
* 1878 1
* 5 243
= 2270 2271
spec 86 1 1035
spec 85 122 2273
spec 2272 17 2274
* 270 17
* 241 122
= 2277 1145
spec 2182 1 2183
refl 2276
law 2280
subst 2278 270 1145 2279 2281
= 1 2277
spec 1781 17 1787
subst 2283 2276 2259 2284 2281
subst 2261 2276 2269 2282 2285
subst 2261 2269 2262 2275 2286
subst 2261 2262 2256 2268 2287
subst 2252 70 1132 1148 2254
subst 2258 2259 2256 2288 2289
subst 2257 2250 2256 2290 2254
* 836 1
= 2162 1
* 17 1145
= 2165 1
* 1132 122
* 1877 1
* 5 270
= 2297 2298
spec 85 17 2273
spec 2299 122 2300
* 70 122
= 2179 2181
refl 2302
law 2304
subst 2303 70 1132 1148 2305
= 1 2179
all 1781
spec 86 17 1035
spec 2308 1 2309
spec 2174 122 2310
subst 2307 2302 2294 2311 2305
subst 2295 2302 2296 2306 2312
subst 2295 2296 2256 2301 2313
* 17 270
= 2196 270
refl 2315
law 2317
subst 2316 270 1145 2279 2318
* 380 1
* 122 243
= 2320 2321
spec 2308 122 2309
spec 2322 1 2323
subst 2293 2315 2294 2319 2324
subst 2293 2294 2256 2314 2325
= 2151 64
refl 790
law 2328
subst 2327 624 836 2265 2329
subst 2249 2292 2256 2326 2330
subst 2249 2256 2250 2291 2331
subst 2249 2250 158 2255 2332
mp 791 2248 2333
intro 2334
mp 2247 1035 2335
intro 2336
gen 2337
mp 304 1035 2338
intro 2339
dne 2340
intro 2341
gen 2342
gen 2343
gen 2344
mp 798 2242 2345
intro 2346
= 243 17
imp 2348 89
all 2349
imp 2350 89
= 314 122
imp 2352 89
all 2353
imp 2354 89
= 1780 17
spec 2353 59 1035
* 310 69
= 2358 1
* 1486 5
= 2360 1
= 2360 64
refl 1779
law 2363
subst 2362 241 122 1035 2364
subst 2361 270 17 1035 2365
= 1 2360
* 310 70
= 1991 2368
* 378 1
* 377 59
= 2370 2371
all 2372
spec 86 137 1035
spec 2373 5 2374
spec 2369 1 2375
subst 2367 1779 1780 2376 2364
subst 2359 1779 17 2366 2377
mp 2356 2357 2378
intro 2379
mp 2355 1035 2380
intro 2381
gen 2382
mp 273 1035 2383
intro 2384
dne 2385
mp 2351 1035 2386
intro 2387
gen 2388
mp 273 1035 2389
intro 2390
dne 2391
intro 2392
intro 2393
gen 2394
gen 2395
gen 2396
mp 789 2347 2397
intro 2398
imp 595 538
all 2400
imp 2401 89
imp 415 2402
imp 2403 89
imp 2404 89
imp 537 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 1464 2410
= 25 137
imp 2412 89
all 2413
imp 2414 89
imp 2415 778
all 2416
spec 781 5 1035
spec 2417 5 2418
spec 2411 1 2419
mp 1460 2420 1500
gen 2421
gen 2422
mp 784 2399 2423
intro 2424
= 25 438
imp 2426 89
all 2427
imp 2428 89
imp 2429 778
all 2430
all 2431
imp 781 2432
all 2433
= 25 0
imp 2435 89
all 2436
imp 2437 89
imp 2438 778
all 2439
all 2440
ind 781
imp 533 416
all 2443
imp 2444 89
imp 92 2445
imp 2446 89
imp 2447 89
imp 415 2448
imp 2449 89
spec 776 1 1035
= 70 17
imp 2452 89
all 2453
imp 2454 89
imp 533 533
imp 415 2456
all 2457
imp 2458 89
imp 2455 2459
imp 2460 89
imp 2461 89
imp 305 2462
imp 2463 89
spec 268 5 1035
mp 2438 2465 1035
subst 500 5 0 2466 1262
spec 424 1 1035
subst 2464 0 5 2467 2468
mp 2450 2451 2469
intro 2470
intro 2471
gen 2472
gen 2473
mp 2441 2442 2474
imp 475 1260
= 482 17
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
imp 460 2481
imp 2482 89
imp 481 2483
imp 2484 89
imp 2476 2485
imp 2486 89
imp 2487 89
all 2488
spec 525 1 1035
spec 524 5 2490
imp 765 89
all 2492
imp 2493 89
imp 612 89
all 2495
= 8 137
imp 2497 89
all 2498
imp 2499 89
= 25 310
imp 2501 89
all 2502
imp 2503 89
imp 2504 778
= 25 377
imp 2506 89
all 2507
imp 2508 89
imp 2509 778
all 2510
spec 2511 1 1035
spec 2505 17 2512
= 7 655
imp 2514 89
all 2515
imp 2516 89
spec 528 1 1035
spec 527 122 2518
= 123 655
imp 2520 89
all 2521
imp 2522 89
imp 1339 196
imp 745 2524
= 677 17
imp 2526 89
all 2527
imp 2528 89
= 677 5
imp 2530 89
all 2531
imp 2532 89
imp 118 2533
imp 2529 2534
all 2535
spec 135 203 1035
spec 2536 17 2537
spec 2525 438 2538
mp 2484 1035 1035
intro 2540
intro 2541
mp 2486 1035 2542
intro 2543
dne 2544
= 0 17
imp 2546 89
= 2 122
imp 2548 89
all 2549
imp 2550 89
spec 1367 17 1368
spec 112 17 1035
mp 2551 2552 2553
subst 201 0 17 1035 1373
mp 475 1035 2555
intro 2556
mp 2547 2554 2557
mp 481 2545 2558
mp 460 1035 1035
intro 2560
intro 2561
mp 2482 2559 2562
intro 2563
dne 2564
mp 460 2539 2565
mp 2523 2566 1035
mp 2517 2519 2567
mp 2500 2513 2568
imp 816 596
all 2570
imp 2571 89
imp 537 2572
imp 2573 89
imp 2574 89
imp 595 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
spec 2578 1 1035
= 17 122
imp 2042 2582
= 426 310
imp 2584 89
all 2585
imp 2586 89
+ 314 122
= 2588 137
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
imp 681 2593
imp 2594 89
imp 2587 2595
imp 2596 89
imp 2583 2597
imp 2598 89
imp 816 415
imp 537 2600
all 2601
imp 2602 89
imp 595 2603
imp 2604 89
imp 2605 89
imp 533 2606
imp 2607 89
imp 2608 2577
imp 2599 2609
= 5 137
imp 2046 2611
= 426 377
imp 2613 89
all 2614
imp 2615 89
= 179 377
imp 2617 89
all 2618
imp 2619 89
+ 381 17
= 2621 310
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
imp 2620 2626
imp 2627 89
imp 2616 2628
imp 2629 89
imp 2612 2630
imp 2631 89
imp 977 415
imp 533 2633
all 2634
imp 2635 89
imp 816 2636
imp 2637 89
imp 2638 89
imp 415 2639
imp 2640 89
imp 977 2600
all 2642
imp 2643 89
imp 595 2644
imp 2645 89
imp 2646 89
imp 816 2647
imp 2648 89
imp 2641 2649
imp 2632 2650
all 2651
= 377 0
imp 2653 736
= 426 973
imp 2655 89
all 2656
imp 2657 89
= 179 973
imp 2659 89
all 2660
imp 2661 89
+ 983 17
= 2663 122
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
imp 2662 2668
imp 2669 89
imp 2658 2670
imp 2671 89
imp 2654 2672
imp 2673 89
imp 1008 415
imp 533 2675
all 2676
imp 2677 89
imp 977 2678
imp 2679 89
imp 2680 89
imp 415 2681
imp 2682 89
imp 1008 547
all 2684
imp 2685 89
imp 533 2686
imp 2687 89
imp 2688 89
imp 977 2689
imp 2690 89
imp 2683 2691
imp 2674 2692
all 2693
all 2694
spec 770 122 1035
spec 2695 17 2696
spec 2652 5 2697
spec 2610 1 2698
mp 757 2699 1035
mp 612 2700 1035
mp 765 2581 2701
intro 2702
mp 2580 1035 2703
intro 2704
gen 2705
mp 2496 2569 2706
intro 2707
dne 2708
mp 2494 1035 2709
intro 2710
gen 2711
mp 2489 2491 2712
intro 2713
dne 2714
mp 778 1035 2715
intro 2716
subst 2464 0 5 1263 2468
mp 2450 2451 2718
intro 2719
mp 778 1035 2720
intro 2721
mp 1237 2717 2722
intro 2723
dne 2724
intro 2725
gen 2726
gen 2727
intro 2728
gen 2729
mp 2434 2475 2730
mp 782 2425 2731
intro 2732
imp 595 2600
all 2734
imp 2735 89
imp 595 2736
imp 2737 89
imp 2738 89
imp 537 2739
imp 2740 89
imp 2741 2577
imp 533 2600
all 2743
imp 2744 89
imp 595 2745
imp 2746 89
imp 2747 89
imp 415 2748
imp 2749 89
imp 1047 2750
all 2751
spec 558 17 1035
spec 2752 122 2753
spec 2742 1 2754
+ 137 314
= 560 2756
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
+ 137 378
+ 310 381
= 2764 2765
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2608 2741
imp 2772 2773
+ 310 981
= 2775 993
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 595 2633
all 2783
imp 2784 89
imp 816 2785
imp 2786 89
imp 2787 89
imp 537 2788
imp 2789 89
imp 2790 2641
imp 2782 2791
all 2792
imp 537 2675
all 2794
imp 2795 89
imp 977 2796
imp 2797 89
imp 2798 89
imp 533 2799
imp 2800 89
imp 2801 2683
imp 1030 2802
all 2803
all 2804
spec 617 122 1035
spec 2805 5 2806
spec 2793 17 2807
spec 2774 1 2808
imp 2042 476
+ 314 5
= 2811 137
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
imp 691 2816
imp 2817 89
imp 2587 2818
imp 2819 89
imp 2810 2820
imp 2821 89
= 1136 2765
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2822 2829
= 1 137
imp 499 2831
= 510 310
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
imp 509 2837
imp 2838 89
imp 505 2839
imp 2840 89
imp 2832 2841
imp 2842 89
+ 377 270
= 293 2844
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2843 2851
all 2852
spec 733 17 1035
spec 2853 122 2854
spec 2830 5 2855
mp 757 2856 1035
mp 2763 2809 2857
mp 612 2858 1035
mp 604 2755 2859
intro 2860
intro 2861
gen 2862
gen 2863
gen 2864
gen 2865
mp 771 2733 2866
intro 2867
imp 475 201
= 1319 137
imp 2870 89
imp 623 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 481 2876
imp 2877 89
imp 2869 2878
imp 2879 89
imp 2880 89
all 2881
= 461 310
imp 2883 89
imp 460 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 505 2889
imp 2890 89
imp 642 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
spec 650 17 1035
spec 2896 5 2897
+ 310 243
= 242 2899
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
spec 2904 1 1035
+ 5 70
+ 122 1387
= 2908 2909
spec 725 0 1035
= 293 1
+ 158 17
= 2913 1
* 122 0
+ 137 2915
= 1 2916
= 2916 1
+ 122 0
add0 122
law 2920
= 2916 138
refl 2909
law 2923
subst 2922 1387 0 1389 2924
subst 2918 2919 122 2921 2925
subst 2917 2909 122 2926 2924
= 5 122
imp 475 2928
= 179 122
imp 2930 89
all 2931
imp 2932 89
+ 270 17
= 2934 137
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
imp 2933 2939
imp 2940 89
imp 481 2941
imp 2942 89
imp 2929 2943
imp 2944 89
imp 735 499
= 157 310
imp 2947 89
imp 691 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 741 2953
imp 2954 89
imp 2946 2955
imp 2956 89
imp 735 2831
+ 243 5
= 2959 310
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
imp 623 2964
imp 2965 89
imp 741 2966
imp 2967 89
imp 2958 2968
imp 2969 89
imp 2970 2870
imp 2957 2971
imp 2042 499
= 7 377
imp 2974 89
all 2975
imp 2976 89
= 1487 377
imp 2978 89
imp 2977 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2587 2984
imp 2985 89
imp 2973 2986
imp 2987 89
= 1 310
imp 2042 2989
= 2811 377
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
imp 691 2995
imp 2996 89
imp 2587 2997
imp 2998 89
imp 2990 2999
imp 3000 89
imp 3001 693
imp 2988 3002
all 3003
= 625 973
imp 3005 89
imp 623 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 481 3011
imp 3012 89
imp 619 3013
imp 3014 89
= 1 377
imp 475 3016
= 482 973
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 460 3022
imp 3023 89
imp 481 3024
imp 3025 89
imp 3017 3026
imp 3027 89
= 461 377
imp 3028 3029
imp 3015 3030
all 3031
all 3032
spec 721 122 1035
spec 3033 17 3034
spec 3004 1 3035
spec 2972 5 3036
mp 2880 3037 1035
mp 2945 3038 1035
subst 2914 122 2909 2927 3039
+ 1132 5
= 1 2913
= 2913 42
refl 510
law 3044
subst 3043 70 1132 1148 3045
subst 3042 510 3041 3046 3045
+ 5 1132
= 25 42
spec 15 5 1035
spec 3049 1132 3050
= 293 25
refl 2908
law 3053
subst 3052 70 1132 1148 3054
subst 2912 3048 3041 3051 3055
subst 2912 3041 510 3047 3056
subst 2912 510 2909 3040 3057
mp 2910 2911 3058
intro 3059
mp 727 2907 3060
intro 3061
mp 2906 1035 3062
intro 3063
gen 3064
mp 2882 2898 3065
intro 3066
dne 3067
intro 3068
gen 3069
gen 3070
gen 3071
mp 734 2868 3072
intro 3073
imp 735 475
+ 682 1
= 3076 310
imp 3077 89
imp 691 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 741 3083
imp 3084 89
imp 3075 3085
imp 3086 89
imp 2970 629
imp 3087 3088
imp 741 3089
imp 3001 696
imp 2988 3091
imp 2587 3092
all 3093
imp 3029 89
imp 460 3095
imp 3096 89
imp 3028 3097
imp 3015 3098
imp 481 3099
all 3100
all 3101
spec 715 122 1035
spec 3102 17 3103
spec 3094 5 3104
spec 3090 1 3105
mp 481 3106 2558
mp 636 3107 1035
mp 493 3108 1035
mp 462 1035 1035
intro 3110
intro 3111
mp 464 3109 3112
intro 3113
dne 3114
mp 462 1035 3115
intro 3116
+ 624 5
= 3118 1
mp 477 1035 1035
intro 3120
intro 3121
mp 492 1035 3122
intro 3123
dne 3124
mp 475 3125 1035
spec 3 1 1035
= 3118 13
= 624 1
spec 49 5 1035
= 624 1132
refl 69
law 3132
subst 3131 17 0 1035 3133
subst 3129 1303 0 3130 3134
refl 461
law 3136
subst 3128 69 0 3135 3137
subst 3119 2 1 3127 3138
subst 3119 1 122 3126 3139
mp 462 1035 3140
intro 3141
mp 799 3117 3142
intro 3143
dne 3144
intro 3145
intro 3146
gen 3147
gen 3148
gen 3149
gen 3150
mp 722 3074 3151
intro 3152
mp 633 1035 1035
intro 3154
intro 3155
mp 635 1035 3156
intro 3157
dne 3158
mp 481 3159 1035
= 3118 137
imp 3161 89
imp 745 3162
imp 3163 89
= 746 310
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 745 3169
imp 3170 89
imp 681 3166
imp 3172 89
+ 2152 1
= 3174 377
imp 3175 89
imp 2977 3176
imp 3177 89
= 122 1
imp 736 89
imp 3179 3180
= 179 310
imp 3182 89
all 3183
imp 3184 89
+ 682 5
= 3186 310
imp 3187 89
imp 3185 3188
imp 3189 89
= 677 377
imp 3191 89
all 3192
imp 3193 89
+ 2152 17
= 3195 377
imp 3196 89
imp 3194 3197
imp 3198 89
+ 311 1
= 3200 377
imp 3201 89
imp 2977 3202
imp 3203 89
= 137 5
imp 3205 699
imp 3206 89
imp 3204 3207
imp 3199 3208
= 656 973
imp 3210 89
all 3211
imp 3212 89
* 377 310
+ 3214 122
= 3215 973
imp 3216 89
imp 3213 3217
imp 3218 89
= 7 973
imp 3220 89
all 3221
imp 3222 89
+ 378 1
= 3224 973
imp 3225 89
imp 3223 3226
imp 3227 89
= 310 5
imp 3179 89
imp 3229 3230
imp 3231 89
imp 3228 3232
imp 3219 3233
all 3234
= 677 1004
imp 3236 89
all 3237
imp 3238 89
* 973 377
+ 3240 17
= 3241 1004
imp 3242 89
imp 3239 3243
imp 3244 89
= 7 1004
imp 3246 89
all 3247
imp 3248 89
+ 981 1
= 3250 1004
imp 3251 89
imp 3249 3252
imp 3253 89
= 377 5
imp 3255 699
imp 3256 89
imp 3254 3257
imp 3245 3258
all 3259
all 3260
= 677 1575
imp 3262 89
all 3263
imp 3264 89
* 1004 122
+ 3266 17
= 3267 1575
imp 3268 89
imp 3265 3269
imp 3270 89
= 7 1575
imp 3272 89
all 3273
imp 3274 89
+ 1011 1
= 3276 1575
imp 3277 89
imp 3275 3278
imp 3279 89
imp 3280 701
imp 3271 3281
all 3282
all 3283
all 3284
v n10
= 683 3286
imp 3287 89
imp 681 3288
imp 3289 89
= 692 3286
imp 3291 89
imp 691 3292
imp 3293 89
imp 3294 701
imp 3290 3295
all 3296
all 3297
all 3298
all 3299
spec 708 310 1035
spec 3300 137 3301
spec 3285 122 3302
spec 3261 5 3303
spec 3235 1 3304
spec 3209 17 3305
mp 3190 3306 1035
mp 3173 3307 1035
mp 736 1035 1035
intro 3309
intro 3310
mp 3181 3308 3311
intro 3312
dne 3313
subst 3178 5 17 3314 1035
intro 3315
mp 681 1035 1035
mp 3165 3317 1035
intro 3318
mp 3173 3316 3319
mp 687 1035 3320
intro 3321
gen 3322
mp 3167 1035 3323
intro 3324
dne 3325
intro 3326
mp 3168 1035 1035
intro 3328
intro 3329
mp 3170 1035 3330
intro 3331
dne 3332
mp 3168 3327 3333
intro 3334
mp 745 1035 1035
intro 3336
intro 3337
mp 3170 1035 3338
intro 3339
dne 3340
mp 745 3335 3341
intro 3342
imp 735 2611
imp 741 3171
imp 3345 89
imp 3344 3346
mp 3345 1035 1035
intro 3348
intro 3349
mp 3347 1035 3350
intro 3351
dne 3352
mp 741 3353 1035
mp 3171 3343 3354
intro 3355
mp 626 1035 1035
intro 3357
intro 3358
mp 628 1035 3359
intro 3360
dne 3361
mp 626 3356 3362
intro 3363
mp 623 1035 1035
intro 3365
intro 3366
mp 628 1035 3367
intro 3368
dne 3369
mp 623 3364 3370
intro 3371
mp 629 3372 1035
mp 3164 1035 3373
intro 3374
gen 3375
mp 631 3160 3376
intro 3377
dne 3378
intro 3379
intro 3380
intro 3381
gen 3382
gen 3383
gen 3384
gen 3385
mp 716 3153 3386
intro 3387
= 310 203
imp 3389 89
all 3390
spec 431 137 1035
= 426 438
imp 3393 89
all 3394
imp 3395 89
= 426 655
imp 3397 89
all 3398
imp 3399 89
= 656 5
imp 3401 89
all 3402
imp 3403 89
imp 3404 430
imp 3400 3405
imp 118 430
imp 505 3407
all 3408
spec 135 51 1035
spec 3409 178 3410
spec 3406 137 3411
imp 112 436
spec 185 0 1035
spec 3413 17 3414
mp 2551 3415 2553
mp 3396 3412 3416
intro 3317
intro 3418
mp 686 1035 3419
intro 3420
dne 3421
mp 681 3417 3422
mp 2587 3392 3423
= 137 17
imp 697 89
imp 3425 3426
imp 3427 89
= 656 6
imp 3429 89
all 3430
imp 3431 89
* 203 137
+ 3433 122
= 3434 377
imp 3435 89
imp 3432 3436
imp 3437 89
* 203 17
+ 3439 5
= 3440 377
imp 3441 89
imp 183 3442
imp 3443 89
= 123 310
imp 3445 89
all 3446
imp 3447 89
+ 377 1
= 3449 5
imp 3450 89
all 3451
imp 3452 89
= 8 377
imp 3454 89
all 3455
imp 3456 89
= 310 1
imp 3457 3458
imp 3453 3459
spec 224 137 1035
spec 3460 17 3461
= 677 178
imp 3463 89
all 3464
imp 3465 89
* 6 122
+ 3467 17
= 3468 973
+ 58 137
= 3470 973
imp 3471 2500
imp 3469 3472
imp 3466 3473
= 656 438
imp 3475 89
all 3476
imp 3477 89
* 178 5
+ 3479 122
= 3480 1004
* 178 1
+ 3482 310
= 3483 1004
imp 3484 214
imp 3481 3485
imp 3478 3486
all 3487
+ 657 1
= 3489 655
imp 3490 89
all 3491
imp 3492 89
* 438 5
+ 3494 137
= 3495 1575
+ 443 17
= 3497 1575
imp 3498 214
imp 3496 3499
imp 3493 3500
all 3501
all 3502
= 663 3286
= 666 3286
imp 3505 214
imp 3504 3506
imp 661 3507
all 3508
all 3509
all 3510
v n11
= 663 3512
= 666 3512
imp 3514 214
imp 3513 3515
imp 661 3516
all 3517
all 3518
all 3519
all 3520
spec 675 377 1035
spec 3521 1 3522
spec 3511 5 3523
spec 3503 122 3524
spec 3488 17 3525
spec 3474 137 3526
mp 183 3527 1035
mp 3441 3528 1035
mp 3435 3529 1035
mp 1485 3462 3530
= 3489 178
imp 3532 89
all 3533
imp 3534 89
* 6 310
+ 3536 137
= 3537 973
+ 58 17
= 3539 973
imp 3540 3457
imp 3538 3541
imp 3535 3542
s 377
+ 3544 1
= 3545 438
imp 3546 89
all 3547
imp 3548 89
+ 3479 310
= 3550 1004
+ 3482 122
= 3552 1004
imp 3553 214
imp 3551 3554
imp 3549 3555
all 3556
s 973
+ 3558 1
= 3559 655
imp 3560 89
all 3561
imp 3562 89
+ 3494 377
= 3564 1575
imp 3565 3499
imp 3563 3566
all 3567
all 3568
spec 3511 122 3523
spec 3569 5 3570
spec 3557 137 3571
spec 3543 17 3572
mp 3432 3573 1035
mp 3435 3574 1035
mp 3441 3575 1035
mp 3448 3531 3576
mp 3425 1035 3577
+ 3433 5
= 3434 3579
+ 1 137
= 3581 42
imp 3582 3425
+ 1 310
= 3584 13
imp 3585 3229
all 3586
spec 46 122 1035
spec 3587 5 3588
spec 3583 3433 3589
= 3537 1
= 973 1
= 3468 3539
refl 137
law 3594
subst 2989 137 17 3577 3595
refl 3440
law 3597
subst 3593 17 137 3596 3598
= 1 3468
subst 3600 3440 377 1035 3598
subst 3592 3440 3579 3599 3601
subst 3591 377 3579 3602 1035
mp 3580 3590 3603
mp 697 3578 3604
intro 3605
intro 3606
mp 3441 1035 1035
intro 3608
intro 3609
mp 3443 1035 3610
intro 3611
dne 3612
mp 3441 3607 3613
intro 3614
mp 183 1035 1035
intro 3616
intro 3617
mp 3443 1035 3618
intro 3619
dne 3620
mp 183 3615 3621
intro 3622
+ 1145 17
= 3624 973
imp 3625 89
imp 2533 3626
imp 3627 89
subst 3628 310 203 1035 1035
mp 3444 3623 3629
intro 3630
mp 3435 1035 1035
intro 3632
intro 3633
mp 3437 1035 3634
intro 3635
dne 3636
mp 3435 3631 3637
intro 3638
mp 3432 1035 1035
intro 3640
intro 3641
mp 3437 1035 3642
intro 3643
dne 3644
mp 3432 3639 3645
intro 3646
= 3489 5
imp 3648 89
all 3649
imp 3650 89
+ 2155 137
= 3652 973
imp 3653 89
imp 3651 3654
imp 3655 89
subst 3656 310 203 1035 1035
mp 3438 3647 3657
mp 3428 1035 3658
intro 3659
gen 3660
mp 3391 3424 3661
intro 3662
dne 3663
intro 3664
intro 3665
gen 3666
gen 3667
gen 3668
gen 3669
gen 3670
gen 3671
mp 709 3388 3672
intro 3673
* 657 17
+ 3675 137
s 3676
+ 3677 1
= 3678 3676
imp 3679 89
all 3680
imp 3681 89
spec 191 663 1035
* 657 5
+ 3684 122
+ 3685 1
= 3686 3676
imp 3687 89
all 3688
imp 3689 89
= 3678 3685
imp 3691 89
all 3692
imp 3693 89
* 3544 122
+ 3695 310
s 3696
+ 3697 1
* 3544 17
+ 3699 137
= 3698 3700
imp 3701 89
all 3702
imp 3703 89
+ 3700 1
= 3705 5
imp 3706 89
all 3707
imp 3708 89
= 3698 5
imp 3710 89
all 3711
imp 3712 89
imp 3709 3713
imp 3704 3714
* 3558 137
+ 3716 377
s 3717
+ 3718 1
= 3719 17
imp 3720 89
all 3721
imp 3722 89
= 3719 5
imp 3724 89
all 3725
imp 3726 89
imp 118 3727
imp 3723 3728
all 3729
s 663
spec 135 3731 1035
spec 3730 666 3732
spec 3715 663 3733
+ 3675 657
+ 3735 1
= 3736 3685
imp 3737 89
all 3738
imp 3739 89
= 3678 3735
imp 3741 89
all 3742
imp 3743 89
+ 3695 3544
= 3698 3745
imp 3746 89
all 3747
imp 3748 89
+ 3745 1
= 3750 5
imp 3751 89
all 3752
imp 3753 89
imp 3754 3713
imp 3749 3755
+ 662 655
spec 3730 3757 3732
spec 3756 666 3758
+ 3675 655
+ 3760 1
= 3761 3735
imp 3762 89
all 3763
imp 3764 89
= 3678 3760
imp 3766 89
all 3767
imp 3768 89
+ 3695 657
= 3698 3770
imp 3771 89
all 3772
imp 3773 89
+ 3770 1
= 3775 5
imp 3776 89
all 3777
imp 3778 89
imp 3779 3713
imp 3774 3780
+ 662 438
spec 3730 3782 3732
spec 3781 3757 3783
= 3731 3782
= 3677 1
imp 3786 3713
spec 120 3731 1035
spec 3787 3782 3788
= 1 3760
addS 662 122
law 3791
refl 3782
law 3793
subst 3790 3782 3731 3792 3794
mp 3785 3789 3795
mp 3769 3784 3796
+ 3675 1
= 3798 3675
imp 3799 89
all 3800
imp 3801 89
+ 3695 1
= 3803 3695
imp 3804 89
all 3805
imp 3806 89
+ 3695 5
= 3775 3808
imp 3809 89
all 3810
imp 3811 89
imp 3651 3812
imp 3807 3813
+ 3716 1
= 3815 3716
imp 3816 89
all 3817
imp 3818 89
+ 3716 17
+ 3820 1
+ 3716 5
= 3821 3822
imp 3823 89
all 3824
imp 3825 89
imp 118 3826
imp 3819 3827
all 3828
s 1004
* 3830 310
+ 3831 1
= 3832 122
imp 3833 89
all 3834
imp 3835 89
+ 3831 17
+ 3837 1
= 3838 145
imp 3839 89
all 3840
imp 3841 89
imp 118 3842
imp 3836 3843
all 3844
all 3845
spec 154 662 1035
spec 3846 662 3847
spec 3829 438 3848
spec 3814 655 3849
spec 107 662 1035
mp 3802 3850 3851
mp 661 3852 1035
mp 3765 3797 3853
mp 3744 3759 3854
+ 3684 1
= 3856 3685
imp 3857 89
all 3858
imp 3859 89
= 3736 3684
imp 3861 89
all 3862
imp 3863 89
= 3750 3699
imp 3865 89
all 3866
imp 3867 89
+ 3699 1
= 3869 5
imp 3870 89
all 3871
imp 3872 89
imp 3873 3754
imp 3868 3874
+ 3716 3558
+ 3876 1
= 3877 17
imp 3878 89
all 3879
imp 3880 89
= 3877 5
imp 3882 89
all 3883
imp 3884 89
imp 118 3885
imp 3881 3886
all 3887
spec 135 3757 1035
spec 3888 665 3889
spec 3875 666 3890
* 657 178
+ 3892 1
= 3893 3684
imp 3894 89
all 3895
imp 3896 89
= 3736 3892
imp 3898 89
all 3899
imp 3900 89
* 3544 438
= 3750 3902
imp 3903 89
all 3904
imp 3905 89
+ 3902 1
= 3907 5
imp 3908 89
all 3909
imp 3910 89
imp 3911 3754
imp 3906 3912
* 655 6
spec 3888 3914 3889
spec 3913 665 3915
= 3757 3914
= 3735 1
imp 3918 3754
spec 120 3757 1035
spec 3919 3914 3920
= 1 3892
mulS 655 5
law 3923
refl 3914
law 3925
subst 3922 3914 3757 3924 3926
mp 3917 3921 3927
mp 3901 3916 3928
= 3489 657
imp 3930 89
all 3931
imp 3932 89
= 3545 3544
imp 3934 89
all 3935
imp 3936 89
* 3544 5
= 3907 3938
imp 3939 89
all 3940
imp 3941 89
imp 2533 3942
imp 3937 3943
= 3559 3558
imp 3945 89
all 3946
imp 3947 89
* 3558 17
+ 3949 1
* 3558 5
= 3950 3951
imp 3952 89
all 3953
imp 3954 89
imp 118 3955
imp 3948 3956
all 3957
+ 3830 1
= 3959 122
imp 3960 89
all 3961
imp 3962 89
* 3830 17
+ 3964 1
= 3965 158
imp 3966 89
all 3967
imp 3968 89
imp 118 3969
imp 3963 3970
all 3971
all 3972
spec 167 655 1035
spec 3973 655 3974
spec 3958 6 3975
spec 3944 1 3976
spec 107 655 1035
mp 3933 3977 3978
mp 196 3979 1035
mp 3897 3929 3980
mp 3864 3891 3981
= 666 666
spec 3858 17 1035
refl 666
law 3985
mp 3983 3984 3986
intro 3987
mp 3860 3982 3988
mp 3740 3855 3989
mp 3694 3734 3990
= 666 663
= 3685 1
imp 3993 3709
spec 120 666 1035
spec 3994 663 3995
= 1 3676
refl 663
law 3998
subst 3997 663 310 1035 3999
subst 3993 310 663 4000 1035
mp 3992 3996 4001
mp 3690 3991 4002
mp 3682 3683 4003
intro 4004
imp 214 89
spec 653 1 1035
spec 652 5 4007
mp 4006 4008 1035
mp 196 4005 4009
intro 4010
dne 4011
intro 4012
intro 4013
intro 4014
gen 4015
gen 4016
gen 4017
gen 4018
gen 4019
gen 4020
mp 676 3674 4021
intro 4022
imp 1260 89
spec 220 1 1035
spec 219 5 4025
imp 131 89
imp 4027 1241
spec 216 5 1035
spec 4028 1 4029
mp 210 4030 1035
mp 214 4026 4031
spec 1447 1 1448
subst 1260 1 5 1035 1275
mp 114 4033 4034
mp 118 1035 4035
intro 4036
mp 4024 4032 4037
intro 4038
gen 4039
gen 4040
mp 654 4023 4041
intro 4042
= 461 137
imp 4044 89
imp 460 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 430 4053
spec 473 5 1035
spec 4054 1 4055
mp 430 4056 1377
imp 2882 89
imp 735 201
imp 696 89
all 4060
imp 4061 89
imp 741 4062
imp 4063 89
imp 4059 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
spec 4067 5 1035
imp 629 3087
imp 696 2988
all 4072
imp 3097 3015
all 4074
all 4075
spec 640 122 1035
spec 4076 17 4077
spec 4073 5 4078
spec 4071 1 4079
mp 465 4080 1035
mp 636 4070 4081
intro 4082
mp 4069 1035 4083
intro 4084
gen 4085
mp 467 1035 4086
intro 4087
dne 4088
mp 4058 1035 4089
intro 4090
gen 4091
mp 470 4057 4092
intro 4093
dne 4094
mp 649 1035 4095
intro 4096
= 0 0
imp 201 4098
* 5 0
+ 4100 1
= 4101 17
imp 4102 89
imp 509 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 430 4108
imp 4109 89
imp 4099 4110
imp 4111 89
spec 647 0 1035
intro 1373
mp 4099 1035 4114
imp 430 1365
spec 199 0 1035
spec 4116 1 4117
mp 430 4118 1035
mp 1364 4119 1284
intro 4120
dne 4121
intro 4122
mp 4109 4115 4123
intro 4124
mp 4112 4113 4125
intro 4126
mp 649 1035 4127
intro 4128
mp 202 4097 4129
intro 4130
dne 4131
gen 4132
gen 4133
mp 651 4043 4134
intro 4135
spec 4116 17 4117
= 426 178
imp 4138 89
all 4139
imp 4140 89
imp 196 430
imp 4141 4142
spec 3409 203 3410
spec 4143 17 4144
spec 3413 1 3414
mp 112 4146 1370
mp 436 4145 4147
mp 464 1035 2562
intro 4149
dne 4150
mp 460 4148 4151
mp 481 4137 4152
refl 17
law 4154
subst 476 17 0 1035 4155
mp 2546 4153 4156
intro 4157
dne 4158
intro 4159
mp 619 1035 4160
spec 630 1 1035
mp 465 4162 1035
intro 4163
intro 4164
mp 633 4161 4165
intro 4166
intro 4167
gen 4168
gen 4169
gen 4170
gen 4171
mp 641 4136 4172
intro 4173
+ 122 69
+ 0 70
= 4175 4176
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
spec 307 1 1035
spec 306 5 4184
+ 137 69
= 4186 4176
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
= 4175 397
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
+ 137 158
+ 310 270
= 4201 4202
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
+ 310 158
+ 17 270
= 4210 4211
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
= 4201 4211
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4218 4225
imp 4209 4226
+ 310 241
= 4228 253
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
= 4228 244
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 251 4242
imp 4235 4243
all 4244
spec 580 1 1035
spec 579 5 4246
spec 4245 17 4247
spec 4227 0 4248
+ 122 70
= 4186 4250
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
= 293 4202
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4218 4264
spec 263 1 1035
spec 262 17 4266
spec 4265 5 4267
= 70 310
imp 4269 89
all 4270
imp 4271 89
= 962 1124
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 4218
imp 4272 4280
= 270 377
imp 4282 89
all 4283
imp 4284 89
+ 122 981
+ 17 983
= 4286 4287
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 251
imp 4285 4295
all 4296
spec 590 1 1035
spec 589 122 4298
spec 4297 17 4299
spec 4281 5 4300
mp 601 1035 1035
intro 4302
intro 4303
mp 603 1035 4304
intro 4305
dne 4306
mp 537 1035 1035
intro 4308
intro 4309
mp 600 4307 4310
intro 4311
dne 4312
mp 537 4301 4313
mp 331 4314 1035
mp 4257 4268 4315
mp 4200 4249 4316
spec 343 1 1035
spec 342 17 4318
mp 603 1035 1162
intro 4320
dne 4321
mp 533 4319 4322
mp 4193 4317 4323
mp 4183 4185 4324
mp 415 1035 4325
mp 537 1035 4313
imp 816 533
imp 595 4328
all 4329
imp 4330 89
imp 4272 4331
imp 4332 89
imp 4333 89
imp 1195 4334
mp 4333 1035 1035
intro 4336
intro 4337
mp 4335 1035 4338
intro 4339
dne 4340
mp 4330 1035 1035
intro 4342
intro 4343
mp 4332 4341 4344
intro 4345
dne 4346
spec 4329 1 4347
= 396 4176
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
spec 306 122 4184
+ 377 158
= 4357 4202
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
= 4357 4211
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 4218 4371
imp 4364 4372
+ 973 241
= 4374 253
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
= 4374 244
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 251 4388
imp 4381 4389
all 4390
spec 579 122 4246
spec 4391 17 4392
spec 4373 0 4393
= 4186 1536
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
spec 4265 122 4267
= 70 377
imp 4403 89
all 4404
imp 4405 89
= 2775 4287
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 4218
imp 4406 4414
= 270 973
imp 4416 89
all 4417
imp 4418 89
+ 122 1011
+ 17 1013
= 4420 4421
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 251
imp 4419 4429
all 4430
spec 589 137 4298
spec 4431 17 4432
spec 4415 122 4433
mp 595 4434 1035
= 992 4287
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
+ 17 981
+ 377 983
= 4443 4444
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4442 4451
+ 17 1011
= 4453 1023
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 4428 4460
all 4461
spec 263 137 1035
spec 4462 122 4463
spec 4452 17 4464
mp 970 4465 1035
mp 2772 4435 4466
mp 4401 4402 4467
mp 404 4394 4468
mp 533 4319 1035
mp 4193 4469 4470
mp 4355 4356 4471
mp 537 4348 4472
mp 595 4473 1035
intro 4474
intro 4475
gen 4476
mp 606 4327 4477
intro 4478
mp 609 4326 4479
intro 4480
intro 4481
intro 4482
gen 4483
gen 4484
gen 4485
gen 4486
mp 618 4174 4487
intro 4488
+ 122 381
= 2764 4490
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
+ 137 983
= 2775 4498
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
+ 377 1011
+ 310 1013
= 4506 4507
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
* 973 624
+ 310 4515
= 4516 4498
imp 4517 89
all 4518
imp 4519 89
spec 4512 69 1035
* 377 69
+ 137 4522
* 377 70
+ 122 4524
= 4523 4525
spec 4518 70 1035
= 4516 1
* 1997 5
+ 137 4529
* 973 122
* 4531 17
+ 310 4532
= 4533 1
+ 310 1997
= 4535 1
= 2764 1
+ 122 1998
* 4531 5
+ 137 4539
= 4540 1
* 1 980
+ 4542 122
* 973 158
+ 137 4544
= 1 4545
= 4545 1
+ 122 4542
= 138 3581
spec 15 122 1035
spec 4549 4542 4550
= 4545 138
= 4544 1
* 377 1132
* 973 1877
= 4555 1
* 1 1997
* 5 4531
= 4558 59
* 1 973
= 983 4560
spec 66 377 1035
spec 4561 17 4562
refl 4557
law 4564
subst 4559 1997 980 4563 4565
* 1 377
* 4567 17
* 5 973
* 4569 1
* 5 983
= 4570 4571
spec 85 377 2273
spec 4572 17 4573
* 381 17
* 981 122
= 4576 1145
spec 4561 1 4562
refl 4575
law 4579
subst 4577 381 4567 4578 4580
= 1 4576
* 981 1
* 973 59
= 4583 4584
* 1011 1
* 1004 59
= 4586 4587
all 4588
spec 86 377 1035
spec 4589 1 4590
spec 4585 17 4591
subst 4582 4575 4554 4592 4580
subst 4556 4575 4568 4581 4593
subst 4556 4568 4557 4574 4594
subst 4556 4557 4542 4566 4595
= 4544 983
refl 4524
law 4598
subst 4597 70 1132 1148 4599
subst 4553 4554 4542 4596 4600
refl 4525
law 4602
subst 4552 4524 4542 4601 4603
subst 4547 4548 4543 4551 4604
subst 4546 4525 4543 4605 4603
= 4540 138
= 4539 1
* 980 1
* 1547 5
= 4610 1
* 17 4567
* 122 4569
= 4613 1
* 1132 377
spec 2299 377 2300
* 70 377
* 158 973
= 4618 4560
refl 4617
law 4620
subst 4619 70 1132 1148 4621
= 1 4618
spec 2174 377 2310
subst 4623 4617 4612 4624 4621
subst 4614 4617 4615 4622 4625
subst 4614 4615 4542 4616 4626
* 17 381
* 122 981
= 4629 270
refl 4628
law 4631
subst 4630 381 4567 4578 4632
* 1547 1
* 122 983
= 4634 4635
spec 2308 377 2309
spec 4636 1 4637
subst 4611 4628 4612 4633 4638
subst 4611 4612 4542 4627 4639
= 4539 64
refl 1998
law 4642
subst 4641 1997 980 4563 4643
subst 4608 4609 4542 4640 4644
refl 4538
law 4646
subst 4607 1998 4542 4645 4647
subst 4541 4548 4543 4551 4648
subst 4541 4543 4525 4606 4649
+ 137 64
= 2764 4651
= 1 4531
refl 1997
law 4654
subst 4653 1997 310 1035 4655
refl 324
law 4657
subst 4652 310 1997 4656 4658
subst 4537 4538 4525 4650 4659
subst 4536 324 4525 4660 1035
+ 310 1132
= 4533 4662
refl 4530
law 4664
subst 4663 1997 310 1035 4665
subst 4534 323 4525 4661 4666
* 5 980
+ 4668 137
= 1 4533
+ 137 4668
= 1342 3584
spec 15 137 1035
spec 4672 4668 4673
= 4533 1342
= 4532 1
* 980 5
* 1547 17
= 4678 1
* 5 377
* 17 4680
* 17 973
* 122 4682
= 4683 1
* 1604 377
= 2292 2315
spec 2175 17 2176
spec 4686 377 4687
* 69 377
* 624 973
= 4690 4560
spec 1146 5 1147
refl 4689
law 4693
subst 4691 69 1604 4692 4694
= 1 4690
= 790 2250
spec 2308 5 2309
spec 4697 377 4698
subst 4696 4689 4681 4699 4694
subst 4684 4689 4685 4695 4700
subst 4684 4685 4668 4688 4701
* 17 378
* 973 17
* 122 4704
= 4705 270
spec 4561 5 4562
refl 4703
law 4708
subst 4706 378 4680 4707 4709
spec 4636 5 4637
subst 4679 4703 4681 4710 4711
subst 4679 4681 4668 4702 4712
= 4532 1132
refl 4529
law 4715
subst 4714 1997 980 4563 4716
subst 4676 4677 4668 4713 4717
subst 4675 4529 4668 4718 4665
subst 4534 4671 4669 4674 4719
subst 4670 4530 4669 4720 4665
= 4516 1342
= 4515 1
* 377 1604
* 973 836
= 4725 1
* 5 1997
* 17 4531
= 4728 70
refl 4727
law 4730
subst 4729 1997 980 4563 4731
* 4680 17
* 4682 1
* 17 983
= 4734 4735
spec 2175 377 2176
spec 4736 17 4737
* 378 17
* 4704 122
= 4740 1145
refl 4739
law 4742
subst 4741 378 4680 4707 4743
= 1 4740
* 4704 1
* 973 70
= 4746 4747
spec 4589 5 4590
spec 4748 17 4749
subst 4745 4739 4724 4750 4743
subst 4726 4739 4733 4744 4751
subst 4726 4733 4727 4738 4752
subst 4726 4727 4668 4732 4753
= 4515 983
refl 4522
law 4756
subst 4755 69 1604 4692 4757
subst 4723 4724 4668 4754 4758
refl 4523
law 4760
subst 4722 4522 4668 4759 4761
subst 4528 4671 4669 4674 4762
subst 4528 4669 4530 4721 4763
subst 4528 4530 4525 4667 4764
mp 4526 4527 4765
intro 4766
mp 4520 4521 4767
intro 4768
mp 4514 1035 4769
intro 4770
gen 4771
mp 327 1035 4772
intro 4773
dne 4774
mp 4505 1035 4775
intro 4776
gen 4777
mp 330 1035 4778
intro 4779
dne 4780
mp 4497 1035 4781
intro 4782
gen 4783
mp 584 1035 4784
intro 4785
dne 4786
intro 4787
intro 4788
gen 4789
gen 4790
gen 4791
gen 4792
mp 591 4489 4793
intro 4794
= 962 4490
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
= 992 4498
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
+ 973 1011
= 4810 4507
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
+ 1004 1576
+ 377 1578
= 4818 4819
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
* 1004 143
+ 973 4827
= 4828 4507
imp 4829 89
all 4830
imp 4831 89
spec 4824 145 1035
* 973 145
+ 377 4834
* 973 25
+ 137 4836
= 4835 4837
spec 4830 25 1035
= 4828 1
+ 377 4531
+ 4841 981
* 1004 137
+ 973 4843
* 1004 17
+ 4844 4845
= 4846 1
+ 310 4704
+ 4848 981
+ 377 3266
+ 4850 4845
= 4851 1
+ 2775 4704
+ 377 4845
+ 4854 3266
= 4855 1
+ 4498 4704
+ 310 1011
+ 4858 3266
= 4859 1
+ 4682 137
+ 4560 4861
* 1004 145
+ 310 4863
= 1 4864
= 4864 1
+ 4560 4682
+ 137 4867
* 5 1004
* 122 1004
+ 4869 4870
+ 310 4871
= 4872 1
+ 137 4682
+ 4560 4874
+ 310 4870
+ 4869 4876
+ 4869 1
= 4877 4878
spec 4672 4682 4673
refl 4875
law 4881
subst 4879 4874 4861 4880 4882
+ 310 4878
+ 4869 1342
= 4884 4885
+ 377 8
+ 5 3449
= 4887 4888
all 4889
spec 34 137 1035
spec 4890 4560 4891
spec 4886 4682 4892
subst 4873 4875 4862 4883 4893
= 4864 1342
= 4863 1
* 973 42
+ 5 122
* 1004 4898
= 4899 1
+ 983 4704
+ 1011 3266
= 4902 1
+ 4560 4704
+ 4869 3266
= 4905 4878
* 1 1004
= 1013 4907
spec 66 973 1035
spec 4908 17 4909
refl 4904
law 4911
subst 4906 4704 4682 4910 4912
+ 1 3266
= 4902 4914
spec 4908 1 4909
refl 4901
law 4917
subst 4915 983 4560 4916 4918
subst 4903 4904 4867 4913 4919
* 1004 8
+ 1011 1013
= 4921 4922
* 1575 8
+ 1576 1578
= 4924 4925
all 4926
spec 74 973 1035
spec 4927 1 4928
spec 4923 17 4929
subst 4900 4901 4867 4920 4930
= 4863 1013
+ 1 122
= 123 4933
spec 15 17 1035
spec 4934 1 4935
refl 4836
law 4937
subst 4932 25 42 4936 4938
subst 4896 4897 4867 4931 4939
refl 4837
law 4941
subst 4895 4836 4867 4940 4942
subst 4866 4868 4862 4894 4943
subst 4865 4837 4862 4944 4942
+ 4560 137
+ 4946 4682
+ 4869 310
+ 4948 4870
= 4949 1
+ 4948 1
= 4951 4885
* 17 1575
+ 4953 5
+ 4954 1
+ 4953 8
= 4955 4956
all 4957
spec 23 4560 1035
spec 4958 137 4959
spec 4952 4682 4960
subst 4950 4875 4862 4883 4961
+ 4946 4704
+ 4948 3266
= 4964 4951
refl 4963
law 4966
subst 4965 4704 4682 4910 4967
= 4859 4914
= 4858 1
+ 137 4560
spec 4672 4560 4673
= 4858 1342
refl 4498
law 4974
subst 4973 983 4560 4916 4975
subst 4970 4971 4946 4972 4976
refl 4857
law 4978
subst 4969 4498 4946 4977 4979
subst 4860 4963 4947 4968 4980
subst 4860 4947 4862 4962 4981
subst 4860 4862 4837 4945 4982
= 4855 4914
refl 4853
law 4985
subst 4984 2775 4498 1035 4986
subst 4856 4857 4837 4983 4987
+ 4682 310
+ 4569 4989
= 1 4855
+ 4569 310
+ 4992 4682
* 17 1004
+ 4994 377
+ 4995 4870
= 4996 1
+ 310 4682
+ 4569 4998
+ 377 4870
+ 4994 5000
+ 4994 1
= 5001 5002
+ 1 377
= 3449 5004
spec 15 310 1035
spec 5005 4682 5006
refl 4999
law 5008
subst 5003 4998 4989 5007 5009
+ 4995 1
+ 4994 3449
= 5011 5012
* 122 1575
+ 5014 5
+ 5015 1
+ 5014 8
= 5016 5017
all 5018
spec 23 4569 1035
spec 5019 310 5020
spec 5013 4682 5021
subst 4997 4999 4990 5010 5022
+ 4992 4704
+ 4995 3266
= 5025 5011
refl 5024
law 5027
subst 5026 4704 4682 4910 5028
= 4854 1
+ 310 4569
spec 5005 4569 5006
= 4854 3449
spec 4908 5 4909
refl 2775
law 5035
subst 5033 981 4569 5034 5036
subst 5030 5031 4992 5032 5037
subst 4984 2775 4992 5038 4986
subst 4856 5024 4993 5029 5039
subst 4856 4993 4990 5023 5040
subst 4991 4853 4990 5041 4986
+ 4989 4569
+ 4870 377
+ 5044 4994
= 5045 1
+ 4682 4992
+ 4870 5002
+ 4870 1
+ 4994 5049
= 5048 5050
* 137 1575
+ 5052 8
+ 5052 1
+ 5 5054
= 5053 5055
all 5056
spec 34 4682 1035
spec 5057 4569 5058
spec 5051 310 5059
+ 4682 5031
+ 377 4994
+ 4870 5062
= 5063 5049
refl 5061
law 5065
subst 5064 5031 4992 5032 5066
+ 5044 1
+ 4870 3449
= 5068 5069
+ 5052 5
+ 5071 1
= 5072 5053
all 5073
spec 23 4682 1035
spec 5074 310 5075
spec 5070 4569 5076
subst 5046 5061 5047 5067 5077
subst 5046 5047 4990 5060 5078
+ 4989 981
+ 5044 4845
= 5081 5068
refl 5080
law 5083
subst 5082 981 4569 5034 5084
+ 1 4845
= 4851 5086
= 4850 1
= 4850 3449
refl 4848
law 5090
subst 5089 4704 4682 4910 5091
subst 5088 4998 4989 5007 5092
refl 4849
law 5094
subst 5087 4848 4989 5093 5095
subst 4852 5080 5043 5085 5096
subst 4852 5043 4990 5079 5097
subst 4852 4990 4853 5042 5098
subst 4852 4853 4837 4988 5099
= 4846 5086
refl 4842
law 5102
subst 5101 4841 4848 1035 5103
subst 4847 4849 4837 5100 5104
+ 1547 377
+ 4569 5106
= 1 4846
+ 5106 4569
* 137 1004
+ 5110 973
+ 5111 4994
= 5112 1
+ 4569 377
+ 1547 5114
+ 5110 5002
+ 5110 1
+ 4994 5117
= 5116 5118
* 310 1575
+ 5120 8
+ 5120 1
+ 5 5122
= 5121 5123
all 5124
spec 34 1547 1035
spec 5125 4569 5126
spec 5119 377 5127
+ 377 4569
+ 1547 5129
+ 973 4994
+ 5110 5131
= 5132 5117
+ 973 1
+ 1 973
= 5134 5135
spec 15 377 1035
spec 5136 4569 5137
refl 5130
law 5139
subst 5133 5129 5114 5138 5140
+ 5111 1
+ 5110 5134
= 5142 5143
+ 5120 5
+ 5145 1
= 5146 5121
all 5147
spec 23 1547 1035
spec 5148 377 5149
spec 5144 4569 5150
subst 5113 5130 5115 5141 5151
subst 5113 5115 5107 5128 5152
+ 5106 981
+ 5111 4845
= 5155 5142
refl 5154
law 5157
subst 5156 981 4569 5034 5158
= 4844 1
+ 377 1547
spec 5136 1547 5137
= 4844 5134
spec 4908 122 4909
refl 4841
law 5165
subst 5163 4531 1547 5164 5166
subst 5160 5161 5106 5162 5167
subst 5101 4841 5106 5168 5103
subst 4847 5154 5109 5159 5169
subst 4847 5109 5107 5153 5170
subst 5108 4842 5107 5171 5103
+ 4569 1547
+ 377 5173
+ 4994 5110
+ 973 5175
= 5176 1
+ 4569 5161
+ 973 5110
+ 4994 5179
= 5180 5002
refl 5178
law 5182
subst 5181 5161 5106 5162 5183
+ 973 5002
+ 4994 5134
= 5185 5186
+ 1004 8
+ 1004 1
+ 5 5189
= 5188 5190
all 5191
spec 34 377 1035
spec 5192 4569 5193
spec 5187 1547 5194
subst 5177 5178 5107 5184 5195
= 4828 5134
= 4827 1
* 973 4898
* 1004 309
= 5200 1
+ 981 4531
+ 4845 4843
= 5203 1
+ 4569 4531
+ 4994 4843
= 5206 5002
refl 5205
law 5208
subst 5207 4531 1547 5164 5209
+ 1 4843
= 5203 5211
refl 5202
law 5213
subst 5212 981 4569 5034 5214
subst 5204 5205 5173 5210 5215
* 1004 25
+ 4845 1013
= 5217 5218
spec 4927 5 4928
spec 5219 122 5220
subst 5201 5202 5173 5216 5221
= 4827 1013
spec 4549 5 4550
refl 4834
law 5225
subst 5223 145 4898 5224 5226
subst 5198 5199 5173 5222 5227
refl 4835
law 5229
subst 5197 4834 5173 5228 5230
subst 4840 5174 5107 5196 5231
subst 4840 5107 4842 5172 5232
subst 4840 4842 4837 5105 5233
mp 4838 4839 5234
intro 5235
mp 4832 4833 5236
intro 5237
mp 4826 1035 5238
intro 5239
gen 5240
mp 4501 1035 5241
intro 5242
dne 5243
mp 4817 1035 5244
intro 5245
gen 5246
mp 4504 1035 5247
intro 5248
dne 5249
mp 4809 1035 5250
intro 5251
gen 5252
mp 327 1035 5253
intro 5254
dne 5255
mp 4802 1035 5256
intro 5257
gen 5258
mp 330 1035 5259
intro 5260
dne 5261
intro 5262
intro 5263
gen 5264
gen 5265
gen 5266
gen 5267
mp 581 4795 5268
intro 5269
mp 415 1035 1178
mp 533 1035 1165
intro 1213
intro 5273
gen 5274
mp 549 5272 5275
intro 5276
mp 552 5271 5277
intro 5278
intro 5279
gen 5280
gen 5281
gen 5282
mp 559 5270 5283
intro 5284
+ 17 51
+ 5286 1
+ 5 51
= 5287 5288
imp 5289 89
all 5290
imp 5291 89
+ 137 5
+ 5293 1
= 5294 18
imp 5295 89
all 5296
imp 5297 89
imp 5298 1438
all 5299
spec 176 5 1035
spec 5300 1 5301
spec 174 51 5302
= 179 5288
imp 5304 89
all 5305
imp 5306 89
= 5287 178
imp 5308 89
all 5309
imp 5310 89
+ 122 51
+ 5312 1
= 5313 438
imp 5314 89
all 5315
imp 5316 89
= 5313 5
imp 5318 89
all 5319
imp 5320 89
imp 2533 5321
imp 5317 5322
+ 1 51
+ 137 51
+ 5325 1
= 5326 17
imp 5327 89
all 5328
imp 5329 89
= 5326 5
imp 5331 89
all 5332
imp 5333 89
imp 118 5334
imp 5330 5335
all 5336
spec 135 5288 1035
spec 5337 6 5338
spec 5323 5324 5339
= 5288 6
= 5286 1
imp 5342 5321
spec 120 5288 1035
spec 5343 6 5344
+ 51 5
= 1 178
= 178 1
spec 3049 51 3050
= 1 5286
+ 5 0
s 5351
+ 17 0
s 5353
= 5354 203
add0 5
law 5356
refl 5352
law 5358
subst 5355 5351 5 5357 5359
addS 5 0
law 5361
subst 5342 5352 6 5360 5362
refl 5288
law 5364
subst 5350 5288 6 5363 5365
subst 5348 5288 5346 5349 5366
refl 6
law 5368
subst 5347 6 5346 5367 5369
subst 5342 5346 6 5370 5349
mp 5341 5345 5371
mp 5311 5340 5372
= 7 5288
imp 5374 89
all 5375
imp 5376 89
imp 196 2533
imp 3466 5378
= 656 17
imp 5380 89
all 5381
imp 5382 89
imp 118 3404
imp 5383 5384
all 5385
spec 135 6 1035
spec 5386 203 5387
spec 5379 5324 5388
mp 183 5389 1035
= 203 5324
= 6 1
imp 5392 196
spec 120 203 1035
spec 5393 5324 5394
= 1 5288
spec 15 1 1035
spec 14 51 5397
refl 5324
law 5399
subst 5396 5324 426 5398 5400
= 5288 1
+ 1 0
s 5403
= 5352 203
add0 1
law 5406
refl 5404
law 5408
subst 5405 5403 1 5407 5409
addS 1 0
law 5411
subst 5402 5404 203 5410 5412
subst 5396 5324 203 5413 5400
subst 5392 5324 426 5398 5414
subst 5392 426 5324 5401 5415
mp 5391 5395 5416
mp 5377 5390 5417
mp 5307 5373 5418
mp 5292 5303 5419
intro 5420
gen 5421
gen 5422
mp 529 5285 5423
intro 5424
imp 493 89
all 5426
imp 5427 89
imp 2970 89
all 5429
imp 5430 89
spec 5429 1 1035
imp 629 2970
imp 696 3001
all 5434
imp 3097 3028
all 5436
all 5437
spec 497 122 1035
spec 5438 17 5439
spec 5435 5 5440
spec 5433 1 5441
mp 465 5442 1035
mp 493 5432 5443
intro 5444
mp 5431 1035 5445
intro 5446
gen 5447
mp 467 1035 5448
intro 5449
dne 5450
mp 5428 1035 5451
intro 5452
gen 5453
mp 470 4057 5454
intro 5455
dne 5456
mp 524 1035 5457
intro 5458
= 5 5
imp 201 5460
+ 59 17
= 5462 17
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
imp 196 5467
imp 5468 89
imp 430 5469
imp 5470 89
imp 5461 5471
imp 5472 89
spec 522 5 1035
intro 1262
mp 5461 1035 5475
mp 5470 5476 4123
intro 5477
mp 5473 5474 5478
intro 5479
mp 524 1035 5480
intro 5481
mp 202 5459 5482
intro 5483
dne 5484
gen 5485
gen 5486
mp 526 5425 5487
intro 5488
mp 477 1035 4160
mp 460 1035 4151
spec 484 5 1035
mp 464 1035 3112
intro 5493
dne 5494
mp 462 5492 5495
intro 5496
mp 486 5491 5497
intro 5498
intro 5499
mp 490 5490 5500
intro 5501
intro 5502
gen 5503
gen 5504
gen 5505
gen 5506
mp 498 5489 5507
intro 5508
spec 431 1 1035
mp 430 5510 1035
imp 2876 89
all 5512
imp 5513 89
imp 2889 89
all 5515
imp 5516 89
subst 500 5 203 1035 1262
= 7 178
imp 5519 89
all 5520
imp 5521 89
+ 3482 5
= 5523 137
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
imp 5522 5528
imp 5529 89
imp 5530 89
all 5531
spec 455 1 1035
spec 454 17 5533
+ 3494 1
= 5535 310
imp 5536 89
imp 2517 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
= 7 657
imp 5546 89
all 5547
imp 5548 89
+ 662 1
= 5550 377
imp 5551 89
imp 5549 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
spec 5558 1 1035
= 179 438
imp 5562 89
all 5563
imp 5564 89
imp 5565 5525
imp 5566 89
spec 5540 5 1035
mp 5565 1035 1035
mp 5524 5569 1035
intro 5570
mp 5567 5568 5571
intro 5572
mp 5542 5561 5573
intro 5574
mp 5560 1035 5575
intro 5576
gen 5577
mp 5526 1035 5578
intro 5579
dne 5580
intro 5581
mp 5527 1035 1035
intro 5583
intro 5584
mp 5529 1035 5585
intro 5586
dne 5587
mp 5527 5582 5588
intro 5589
mp 5522 1035 1035
intro 5591
intro 5592
mp 5529 1035 5593
intro 5594
dne 5595
mp 5522 5590 5596
intro 5597
mp 5530 5598 1035
mp 5545 1035 5599
intro 5600
gen 5601
mp 5532 5534 5602
intro 5603
dne 5604
subst 5517 203 5 5518 5605
mp 5514 1035 5606
intro 5607
gen 5608
mp 206 5511 5609
intro 5610
dne 5611
intro 5612
gen 5613
gen 5614
mp 474 5509 5615
intro 5616
= 444 178
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
imp 442 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 454 5627
all 5628
= 5523 0
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
imp 5522 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
ind 454
+ 58 0
= 5641 0
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 436 5646
imp 5647 89
spec 5637 0 1035
spec 436 1 1035
mp 436 1035 5650
* 203 0
+ 5652 0
= 5653 0
spec 5643 0 1035
* 6 0
+ 5656 0
= 5657 1
mul0 203
law 5659
add0 5652
law 5661
subst 5658 5652 0 5660 5662
mp 5654 5655 5663
intro 5664
mp 5645 5651 5665
intro 5666
mp 5648 5649 5667
intro 5668
mp 5639 5640 5669
+ 665 5
= 5671 438
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 2517 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
mp 448 1035 1035
intro 5682
intro 5683
mp 450 1035 5684
intro 5685
dne 5686
* 657 1
+ 5688 5
= 5689 655
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
imp 5549 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
= 6 438
imp 5700 89
s 178
+ 5702 1
= 5703 655
imp 5704 89
all 5705
imp 5706 89
+ 665 178
= 5708 438
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 5707 5713
imp 5714 89
spec 5697 6 1035
= 179 655
imp 5717 89
all 5718
imp 5719 89
imp 5348 89
s 438
+ 5722 1
= 5723 5
imp 5724 89
all 5725
imp 5726 89
imp 5721 5727
imp 2533 5728
spec 220 6 1035
spec 5729 438 5730
mp 5720 5731 1035
mp 5701 5732 1035
mp 5707 1035 5733
+ 443 6
= 5735 178
spec 5710 1 1035
+ 662 178
= 5738 1
s 444
+ 662 17
s 5741
= 5742 203
refl 5740
law 5744
subst 5743 444 17 1035 5745
addS 443 5
law 5747
subst 5739 5740 178 5746 5748
mp 5736 5737 5749
intro 5750
mp 5712 5734 5751
intro 5752
mp 5715 5716 5753
intro 5754
mp 5699 1035 5755
intro 5756
+ 665 0
= 5758 438
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
imp 3400 5763
imp 5764 89
spec 5697 0 1035
spec 436 122 1035
mp 3400 1035 5767
* 438 203
+ 5769 0
= 5770 178
spec 5760 203 1035
+ 3914 0
= 5773 1
+ 443 438
= 3757 1
+ 64 1
+ 64 178
= 5777 5778
= 1 655
subst 5347 6 438 1035 5369
refl 438
law 5782
subst 5780 438 6 5781 5783
+ 58 6
refl 5785
law 5786
subst 5779 6 438 5784 5787
subst 5776 5735 178 5749 5788
mulS 438 1
law 5790
add0 5769
law 5792
subst 5774 5769 5775 5791 5793
subst 5774 5775 178 5789 5794
mp 5771 5772 5795
intro 5796
mp 5762 5768 5797
intro 5798
mp 5765 5766 5799
intro 5800
mp 5699 1035 5801
intro 5802
mp 5701 5757 5803
intro 5804
dne 5805
mp 5699 1035 5806
intro 5807
gen 5808
mp 447 5687 5809
intro 5810
dne 5811
intro 5812
mp 442 1035 1035
intro 5814
intro 5815
mp 450 1035 5816
intro 5817
dne 5818
mp 442 5813 5819
mp 5681 1035 5820
intro 5821
gen 5822
mp 453 1035 5823
intro 5824
dne 5825
intro 5826
gen 5827
mp 5629 5670 5828
gen 5829
mp 456 5617 5830
intro 5831
gen 4147
mp 437 5832 5833
intro 5834
spec 208 1 1035
mp 202 5836 4121
intro 5837
gen 5838
mp 432 5835 5839
intro 5840
mp 102 1035 2107
spec 92 1 1035
mp 92 1035 5843
intro 1035
intro 5845
gen 5846
mp 418 5844 5847
intro 5848
mp 421 5842 5849
intro 5850
gen 5851
mp 425 5841 5852
intro 5853
imp 142 89
= 123 137
imp 5856 89
all 5857
imp 1350 89
= 8 310
imp 5860 89
all 5861
imp 5862 89
imp 5859 5863
spec 216 122 1035
spec 5864 17 5865
mp 5855 5866 1035
= 4210 2844
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 305
imp 305 5874
imp 5876 89
imp 5875 5877
= 138 310
+ 377 241
+ 973 243
= 5880 5881
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5888 282
imp 282 5888
imp 5890 89
imp 5889 5891
imp 5892 89
imp 5879 5893
+ 973 311
= 5895 324
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5902 365
imp 365 5902
imp 5904 89
imp 5903 5905
imp 5906 89
imp 1347 5907
all 5908
imp 4497 1516
imp 1516 4497
imp 5911 89
imp 5910 5912
imp 5913 89
imp 115 5914
all 5915
all 5916
spec 374 5 1035
spec 5917 122 5918
spec 5909 137 5919
spec 5894 1 5920
mp 5856 5921 1035
mp 5876 1035 1035
intro 5923
intro 5924
mp 5878 5922 5925
intro 5926
dne 5927
= 983 241
imp 5929 89
all 5930
imp 5931 89
imp 5932 282
spec 5933 1 1035
+ 1920 981
+ 1845 983
= 5935 5936
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5943 393
imp 393 5943
imp 5945 89
imp 5944 5946
+ 836 70
= 5948 831
+ 380 1
= 5950 376
+ 1986 1011
+ 1949 1013
= 5952 5953
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
= 983 5
imp 5961 89
all 5962
imp 5963 89
imp 5960 5964
imp 5964 5960
imp 5966 89
imp 5965 5967
imp 5968 89
imp 5951 5969
+ 1920 1
= 5971 5
* 377 973
+ 5973 1576
+ 122 1578
= 5974 5975
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
= 1013 5
imp 5983 89
all 5984
imp 5985 89
imp 5982 5986
imp 5986 5982
imp 5988 89
imp 5987 5989
imp 5990 89
imp 5972 5991
all 5992
* 3286 5
+ 137 5994
* 3286 1
+ 122 5996
= 5995 5997
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
= 1578 5
imp 6005 89
all 6006
imp 6007 89
imp 6004 6008
imp 6008 6004
imp 6010 89
imp 6009 6011
imp 6012 89
imp 115 6013
all 6014
all 6015
spec 374 310 1035
spec 6016 836 6017
spec 5993 831 6018
spec 5970 70 6019
+ 380 158
= 6021 1
* 17 123
* 122 5293
= 6024 270
refl 6023
law 6026
subst 6025 123 137 1035 6027
+ 1132 836
= 1 6024
= 6024 1
* 17 4933
+ 5 137
* 122 6033
= 6034 1
+ 70 836
+ 158 380
+ 1 380
= 6037 6038
refl 6036
law 6040
subst 6039 70 1132 1148 6041
* 122 8
+ 158 270
= 6043 6044
* 137 8
+ 241 243
= 6046 6047
all 6048
spec 74 17 1035
spec 6049 1 6050
spec 6045 122 6051
subst 6035 6036 6029 6042 6052
spec 4549 1 4550
subst 6025 123 4933 6054 6027
subst 6031 6032 6029 6053 6055
subst 6030 6023 6029 6056 6027
+ 836 1132
= 5950 6038
spec 15 836 1035
spec 6059 1132 6060
= 6021 5950
refl 5948
law 6063
subst 6062 70 1132 1148 6064
subst 6022 6058 6029 6061 6065
subst 6022 6029 6023 6057 6066
subst 6022 6023 831 6028 6067
mp 5949 6020 6068
mp 5944 1035 1035
intro 6070
intro 6071
mp 5947 6069 6072
intro 6073
dne 6074
+ 1845 981
+ 1920 983
= 6076 6077
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
+ 1949 1011
= 6085 4421
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
= 4453 5953
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6092 6099
+ 122 1576
+ 17 1578
= 6101 6102
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
+ 17 1576
= 6110 5975
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 6109 6117
all 6118
spec 263 310 1035
spec 6119 831 6120
spec 6100 836 6121
mp 6084 6122 1035
mp 5943 6075 6123
mp 393 5934 6124
mp 305 5928 6125
mp 5874 1035 6126
intro 6127
gen 6128
mp 5858 5867 6129
intro 6130
dne 6131
mp 4401 4402 6132
mp 404 1035 6133
intro 6134
imp 4364 305
imp 305 4364
imp 6137 89
imp 6136 6138
= 1342 137
+ 377 243
= 4374 6141
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 282
imp 282 6148
imp 6150 89
imp 6149 6151
imp 6152 89
imp 6140 6153
+ 1004 311
= 6155 324
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6162 365
imp 365 6162
imp 6164 89
imp 6163 6165
imp 6166 89
imp 3450 6167
all 6168
spec 5917 137 5918
spec 6169 122 6170
spec 6154 1 6171
mp 139 6172 1035
mp 6137 1035 1035
intro 6174
intro 6175
mp 6139 6173 6176
intro 6177
dne 6178
imp 6084 393
imp 393 6084
imp 6181 89
imp 6180 6182
+ 831 70
= 6184 836
+ 376 1
= 6186 380
+ 1986 1013
= 6085 6188
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 6195 5964
imp 5964 6195
imp 6197 89
imp 6196 6198
imp 6199 89
imp 6187 6200
+ 1845 1
= 6202 5
* 377 1004
+ 6204 1576
= 6205 5975
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 6212 5986
imp 5986 6212
imp 6214 89
imp 6213 6215
imp 6216 89
imp 6203 6217
all 6218
spec 6016 831 6017
spec 6219 836 6220
spec 6201 70 6221
+ 376 158
= 6223 1
* 17 138
+ 310 5
* 122 6226
= 6227 270
refl 6225
law 6229
subst 6228 138 122 1035 6230
+ 1132 831
= 1 6227
= 6227 1
* 17 3581
+ 5 310
* 122 6236
= 6237 1
+ 70 831
+ 158 376
+ 1 376
= 6240 6241
refl 6239
law 6243
subst 6242 70 1132 1148 6244
spec 6045 137 6051
subst 6238 6239 6232 6245 6246
spec 4672 1 4673
subst 6228 138 3581 6248 6230
subst 6234 6235 6232 6247 6249
subst 6233 6225 6232 6250 6230
+ 831 1132
= 6186 6241
spec 15 831 1035
spec 6253 1132 6254
= 6223 6186
refl 6184
law 6257
subst 6256 70 1132 1148 6258
subst 6224 6252 6232 6255 6259
subst 6224 6232 6225 6251 6260
subst 6224 6225 836 6231 6261
mp 6185 6222 6262
mp 6180 1035 1035
intro 6264
intro 6265
mp 6183 6263 6266
intro 6267
dne 6268
mp 6084 6269 1035
mp 393 5934 6270
mp 305 6179 6271
mp 4364 1035 6272
intro 6273
gen 6274
mp 141 1035 6275
intro 6276
dne 6277
mp 404 1035 6278
intro 6279
mp 5855 6135 6280
intro 6281
dne 6282
intro 6283
intro 6284
gen 6285
gen 6286
gen 6287
gen 6288
gen 6289
mp 411 5854 6290
intro 6291
+ 143 314
= 323 6293
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 6300 365
imp 365 6300
imp 6302 89
imp 6301 6303
+ 310 17
+ 6305 381
= 962 6306
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6313 1516
imp 1516 6313
imp 6315 89
imp 6314 6316
imp 6317 89
+ 345 983
= 4286 6319
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6326 1634
imp 1634 6326
imp 6328 89
imp 6327 6329
imp 6330 89
all 6331
spec 360 122 1035
spec 6332 17 6333
spec 6318 1 6334
mp 6301 1035 1035
intro 6336
intro 6337
mp 6304 6335 6338
intro 6339
dne 6340
= 1 145
refl 25
law 6343
subst 6342 25 5 1035 6344
subst 4279 5 25 6345 1035
mp 6300 6341 6346
intro 6347
mp 366 1035 6348
mp 6302 1035 1035
intro 6350
intro 6351
mp 6304 6335 6352
intro 6353
dne 6354
mp 365 6355 1035
subst 4279 25 5 1035 6356
intro 6357
mp 367 6349 6358
intro 6359
intro 6360
gen 6361
gen 6362
gen 6363
gen 6364
mp 375 6292 6365
intro 6366
+ 0 243
= 252 6368
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
+ 17 311
+ 0 314
= 6376 6377
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 6384 365
spec 307 17 1035
spec 6385 1 6386
+ 345 241
+ 2919 243
= 6388 6389
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
+ 313 311
+ 5353 314
= 6397 6398
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
= 560 6377
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6405 6412
+ 309 378
+ 313 381
= 6414 6415
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6422 4497
all 6423
+ 309 981
+ 313 983
= 6425 6426
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
+ 137 981
= 6434 993
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 6433 6441
all 6442
all 6443
spec 335 17 1035
spec 6444 1 6445
spec 6424 0 6446
spec 6413 5 6447
+ 137 122
+ 6449 311
= 6450 561
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
= 1 5353
refl 5351
law 6459
subst 6458 5351 5 5357 6460
= 6376 2756
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
refl 8
law 6469
imp 575 6468
+ 122 378
= 6472 1124
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
= 1136 4490
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 6479 6486
all 6487
spec 263 17 1035
spec 6488 5 6489
spec 6471 8 6490
mp 353 6491 1035
subst 6468 8 8 6470 6492
subst 6457 5 5351 6461 6493
mp 6396 6448 6494
mp 6375 6387 6495
intro 6496
mp 354 1035 6497
= 6388 253
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
+ 6449 314
= 6376 6506
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6457 6513
spec 6488 8 6489
spec 6514 5 6515
+ 137 0
+ 6517 314
= 6376 6518
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6412 6405
imp 4497 6422
all 6527
imp 6441 6433
all 6529
all 6530
spec 340 17 1035
spec 6531 1 6532
spec 6528 0 6533
spec 6526 5 6534
imp 365 6384
spec 343 17 1035
spec 6536 1 6537
mp 282 6538 1035
mp 6375 6535 6539
subst 6525 8 8 6470 6540
subst 6457 5351 5 5357 6541
mp 6505 6516 6542
intro 6543
mp 355 6498 6544
intro 6545
gen 6546
gen 6547
gen 6548
mp 361 6367 6549
intro 6550
= 242 6368
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
+ 17 2915
= 6559 294
imp 6560 89
all 6561
imp 6562 89
spec 6556 0 1035
+ 5 1387
= 6565 4176
spec 6561 1 1035
= 6559 1
+ 0 158
= 1 6569
= 6569 1
+ 0 1132
spec 3 1132 1035
= 6569 2
refl 4176
law 6575
subst 6574 70 1132 1148 6576
subst 6571 6572 1132 6573 6577
subst 6570 4176 1132 6578 6576
subst 1380 1132 4176 6579 1148
subst 698 70 4176 6580 1396
= 6559 25
refl 6565
law 6583
subst 6582 1387 0 1389 6584
subst 6568 5351 5 5357 6585
subst 6568 5 4176 6581 6586
mp 6566 6567 6587
intro 6588
mp 6563 6564 6589
intro 6590
mp 6558 1035 6591
intro 6592
gen 6593
mp 304 1035 6594
intro 6595
dne 6596
intro 6597
gen 6598
gen 6599
mp 344 6551 6600
intro 6601
+ 122 310
+ 6603 378
+ 122 137
+ 6605 381
= 6604 6606
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
+ 137 377
+ 6614 981
+ 137 310
+ 6616 983
= 6615 6617
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
+ 6603 1997
= 6625 6606
imp 6626 89
all 6627
imp 6628 89
spec 6622 5 1035
spec 6627 1 1035
= 6625 1
+ 17 323
+ 122 4535
= 6634 1
+ 17 324
+ 122 2764
= 6637 1
+ 2155 313
+ 6605 378
= 1 6640
= 6640 1
+ 313 2155
+ 6605 4680
= 6644 1
+ 2155 122
+ 17 6646
+ 4680 1
+ 122 6648
+ 4680 123
= 6649 6650
+ 137 8
+ 5 138
= 6652 6653
all 6654
spec 34 17 1035
spec 6655 2155 6656
spec 6651 122 6657
+ 122 2155
+ 17 6659
+ 137 4680
+ 122 6661
= 6662 123
spec 4549 2155 4550
refl 6660
law 6665
subst 6663 6659 6646 6664 6666
+ 6605 1
+ 122 138
= 6668 6669
= 5294 6652
all 6671
spec 23 17 1035
spec 6672 122 6673
spec 6670 2155 6674
subst 6645 6660 6647 6667 6675
subst 6645 6647 6639 6658 6676
= 6640 6668
= 381 4567
spec 66 310 1035
spec 6679 1 6680
refl 315
law 6682
subst 6678 314 2155 6681 6683
subst 6642 6643 6639 6677 6684
subst 6641 315 6639 6685 6683
= 6637 123
= 2764 138
subst 6688 314 2155 6681 4658
subst 4537 6659 6646 6664 6689
refl 6636
law 6691
subst 6687 324 6646 6690 6692
subst 6638 6647 6639 6658 6693
subst 6638 6639 315 6686 6694
= 6634 123
refl 6633
law 6697
subst 6696 323 324 1035 6698
subst 6635 6636 315 6695 6699
* 5 310
+ 6701 309
= 1 6634
+ 6701 137
+ 17 6704
+ 980 1
+ 122 6706
+ 980 123
= 6707 6708
spec 6655 6701 6656
spec 6709 137 6710
+ 137 6701
spec 4672 6701 4673
= 4535 1342
spec 6679 5 6680
refl 323
law 6716
subst 6714 311 6701 6715 6717
subst 4536 6712 6704 6713 6718
subst 6696 323 6704 6719 6698
subst 6635 6705 6702 6711 6720
subst 6703 6633 6702 6721 6698
+ 309 6701
+ 6603 980
= 6724 1
+ 17 6712
+ 310 980
+ 122 6727
= 6728 123
refl 6726
law 6730
subst 6729 6712 6704 6713 6731
+ 6603 1
+ 122 1342
= 6733 6734
spec 6672 137 6673
spec 6735 6701 6736
subst 6725 6726 6705 6732 6737
subst 6725 6705 6702 6711 6738
= 6625 6733
refl 312
law 6741
subst 6740 311 6701 6715 6742
subst 6632 6723 6702 6739 6743
subst 6632 6702 6633 6722 6744
subst 6632 6633 315 6700 6745
mp 316 6631 6746
intro 6747
mp 6629 6630 6748
intro 6749
mp 6624 1035 6750
intro 6751
gen 6752
mp 327 1035 6753
intro 6754
dne 6755
mp 6613 1035 6756
intro 6757
gen 6758
mp 330 1035 6759
intro 6760
dne 6761
intro 6762
gen 6763
gen 6764
gen 6765
gen 6766
mp 341 6602 6767
intro 6768
+ 310 983
= 992 6770
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
= 4535 963
imp 6778 89
all 6779
imp 6780 89
spec 6775 5 1035
spec 6779 1 1035
= 6633 6636
+ 1 4535
+ 1 2764
= 6785 6786
= 4535 2764
imp 6787 6788
+ 1 4841
= 6790 13
= 4841 5
imp 6791 6792
all 6793
spec 46 323 1035
spec 6794 324 6795
spec 6789 17 6796
= 1 6637
subst 6798 6636 6639 6694 6692
subst 6642 6639 6636 6799 6685
subst 6632 315 6636 6800 1035
= 1 6625
subst 6802 312 6702 6744 6742
subst 6635 6702 312 6803 6721
subst 6635 312 6636 6801 6804
mp 6784 6797 6805
mp 325 6783 6806
intro 6807
mp 6781 6782 6808
intro 6809
mp 6777 1035 6810
intro 6811
gen 6812
mp 318 1035 6813
intro 6814
dne 6815
mp 970 1035 6816
intro 6817
gen 6818
mp 321 1035 6819
intro 6820
dne 6821
intro 6822
gen 6823
gen 6824
gen 6825
gen 6826
mp 336 6769 6827
intro 6828
+ 122 156
= 243 6830
imp 6831 89
all 6832
imp 6833 89
= 243 156
imp 6835 89
all 6836
imp 6837 89
= 314 5293
imp 6839 89
all 6840
imp 6841 89
= 314 137
imp 6843 89
all 6844
imp 6845 89
imp 6842 6846
imp 1516 6847
= 381 18
imp 6849 89
all 6850
imp 6851 89
= 381 17
imp 6853 89
all 6854
imp 6855 89
imp 6852 6856
imp 1634 6857
all 6858
spec 291 122 1035
spec 6859 17 6860
spec 6848 158 6861
= 158 158
spec 6836 5 1035
refl 158
law 6865
mp 6863 6864 6866
intro 6867
mp 6838 6862 6868
= 270 293
spec 6832 1 1035
= 241 1
= 1 6830
refl 293
law 6874
subst 6873 293 294 1035 6875
+ 0 241
= 1 6877
= 6877 1
+ 0 1145
spec 3 1145 1035
= 6877 2
refl 294
law 6883
subst 6882 270 1145 2279 6884
subst 6879 6880 1145 6881 6885
subst 6878 294 1145 6886 6884
subst 6872 1145 294 6887 2279
subst 6872 294 293 6876 6888
mp 6870 6871 6889
intro 6890
mp 6834 6869 6891
mp 585 1035 6892
intro 6893
gen 6894
mp 297 1035 6895
intro 6896
dne 6897
mp 274 1035 6898
intro 6899
gen 6900
mp 300 1035 6901
intro 6902
dne 6903
intro 6904
gen 6905
gen 6906
mp 308 6829 6907
intro 6908
+ 5 17
= 270 6910
imp 6911 89
all 6912
imp 6913 89
= 243 18
imp 6915 89
all 6916
imp 6917 89
imp 6918 365
imp 2351 6919
= 314 18
imp 6921 89
all 6922
imp 6923 89
imp 6924 1516
imp 1934 6925
all 6926
spec 286 17 1035
spec 6927 1 6928
spec 6920 5 6929
mp 282 6930 1035
spec 3049 1 3050
subst 365 8 13 6932 1035
mp 6914 6931 6933
intro 6934
intro 6935
gen 6936
gen 6937
gen 6938
mp 292 6909 6939
intro 6940
= 243 345
imp 6942 89
all 6943
+ 6449 1
= 6945 137
imp 6946 89
all 6947
imp 6948 89
spec 102 137 1035
subst 1634 0 17 4156 6950
intro 6951
= 123 0
imp 6953 89
all 6954
imp 6955 89
spec 268 17 1035
+ 0 137
= 6668 6958
imp 6959 89
all 6960
imp 6961 89
+ 0 5
= 5294 6963
imp 6964 89
all 6965
imp 6966 89
= 138 0
imp 6968 89
all 6969
imp 6970 89
imp 6967 6971
+ 6226 1
= 6973 18
imp 6974 89
all 6975
imp 6976 89
imp 6977 1346
all 6978
spec 176 17 1035
spec 6979 0 6980
spec 6972 122 6981
= 6945 6958
imp 6983 89
all 6984
imp 6985 89
= 6668 6449
imp 6987 89
all 6988
imp 6989 89
+ 6616 1
+ 310 137
= 6991 6992
imp 6993 89
all 6994
imp 6995 89
+ 6992 1
= 6997 5
imp 6998 89
all 6999
imp 7000 89
= 6991 5
imp 7002 89
all 7003
imp 7004 89
imp 7001 7005
imp 6996 7006
+ 0 122
+ 310 377
+ 7009 1
= 7010 17
imp 7011 89
all 7012
imp 7013 89
= 7010 5
imp 7015 89
all 7016
imp 7017 89
imp 118 7018
imp 7014 7019
all 7020
spec 135 313 1035
spec 7021 345 7022
spec 7007 7008 7023
= 313 345
= 6605 1
imp 7026 7005
spec 120 313 1035
spec 7027 345 7028
= 1 6449
spec 4549 17 4550
refl 345
law 7032
subst 7030 345 313 7031 7033
mp 7025 7029 7034
mp 6990 7024 7035
= 138 6958
imp 7037 89
all 7038
imp 7039 89
= 6997 310
imp 7041 89
all 7042
imp 7043 89
imp 1350 7001
imp 7044 7045
+ 377 310
+ 7047 1
= 7048 17
imp 7049 89
all 7050
imp 7051 89
= 7048 5
imp 7053 89
all 7054
imp 7055 89
imp 118 7056
imp 7052 7057
all 7058
spec 135 345 1035
spec 7059 122 7060
spec 7046 7008 7061
mp 6949 7062 1035
= 122 7008
= 137 1
imp 7065 1350
spec 120 122 1035
spec 7066 7008 7067
= 1 6958
spec 3 122 1035
refl 7008
law 7071
subst 7069 7008 122 7070 7072
mp 7064 7068 7073
mp 7040 7063 7074
mp 6986 7036 7075
mp 6962 6982 7076
mp 6956 6957 7077
mp 475 6952 7078
intro 7079
= 3200 137
imp 7081 89
all 7082
imp 7083 89
= 6945 311
imp 7085 89
all 7086
imp 7087 89
= 6997 1997
imp 7089 89
all 7090
imp 7091 89
+ 1997 1
= 7093 5
imp 7094 89
all 7095
imp 7096 89
imp 7097 7001
imp 7092 7098
spec 7059 243 7060
spec 7099 122 7100
= 345 243
= 6449 1
imp 7103 7001
spec 120 345 1035
spec 7104 243 7105
= 1 311
refl 243
law 7108
subst 7107 243 345 1035 7109
mp 7102 7106 7110
mp 7088 7101 7111
= 1487 137
imp 7113 89
all 7114
imp 7115 89
= 3200 1486
imp 7117 89
all 7118
imp 7119 89
* 377 122
= 7093 7121
imp 7122 89
all 7123
imp 7124 89
+ 7121 1
= 7126 5
imp 7127 89
all 7128
imp 7129 89
imp 7130 7097
imp 7125 7131
+ 4531 1
= 7133 17
imp 7134 89
all 7135
imp 7136 89
= 7133 5
imp 7138 89
all 7139
imp 7140 89
imp 118 7141
imp 7137 7142
all 7143
spec 135 243 1035
spec 7144 241 7145
spec 7132 122 7146
= 1342 310
imp 7148 89
all 7149
imp 7150 89
= 3449 377
imp 7152 89
all 7153
imp 7154 89
= 7093 378
imp 7156 89
all 7157
imp 7158 89
imp 118 7159
imp 7155 7160
= 5134 973
imp 7162 89
all 7163
imp 7164 89
+ 4704 1
= 7166 981
imp 7167 89
all 7168
imp 7169 89
imp 118 7170
imp 7165 7171
all 7172
= 5189 122
imp 7174 89
all 7175
imp 7176 89
+ 4845 1
= 7178 158
imp 7179 89
all 7180
imp 7181 89
imp 118 7182
imp 7177 7183
all 7184
all 7185
spec 167 137 1035
spec 7186 137 7187
spec 7173 1 7188
spec 7161 5 7189
spec 107 137 1035
mp 7151 7190 7191
mp 214 7192 4031
mp 7120 7147 7193
= 241 122
= 1486 1
imp 7196 7130
spec 120 241 1035
spec 7197 122 7198
mp 7195 7199 1035
mp 7116 7194 7200
mp 7084 7112 7201
mp 6949 7080 7202
mp 2355 1035 7203
intro 7204
= 381 137
imp 7206 89
all 7207
imp 7208 89
spec 7207 1 1035
= 2756 6449
+ 1 378
= 7212 3581
= 378 137
imp 7213 7214
+ 1 4704
= 7216 13
= 4704 5
imp 7217 7218
all 7219
spec 46 314 1035
spec 7220 122 7221
spec 7215 137 7222
= 962 1
+ 1486 314
+ 7121 378
= 7226 1
* 310 25
* 377 145
= 7229 1
= 7229 381
refl 7228
law 7232
subst 7231 25 5 1035 7233
subst 7230 311 6449 1035 7234
= 1 7229
* 377 123
+ 7121 381
= 7237 7238
* 973 8
+ 981 983
= 7240 7241
all 7242
spec 74 310 1035
spec 7243 17 7244
spec 7239 1 7245
subst 7236 7228 7225 7246 7233
subst 7227 7228 6449 7235 7247
= 962 7212
= 1 7121
refl 1486
law 7251
subst 7250 1486 137 1035 7252
refl 2756
law 7254
subst 7249 137 1486 7253 7255
subst 7224 7225 6449 7248 7256
mp 7211 7223 7257
mp 2352 7210 7258
intro 7259
mp 7209 1035 7260
intro 7261
gen 7262
mp 117 1035 7263
intro 7264
dne 7265
mp 2355 1035 7266
intro 7267
mp 210 7205 7268
intro 7269
dne 7270
mp 2355 1035 7271
intro 7272
gen 7273
mp 6944 1035 7274
intro 7275
dne 7276
mp 2351 1035 7277
intro 7278
gen 7279
mp 273 1035 7280
intro 7281
dne 7282
intro 7283
intro 7284
gen 7285
gen 7286
gen 7287
mp 287 6941 7288
intro 7289
spec 224 1 1035
spec 223 0 7291
mp 267 7292 1035
mp 112 7293 1370
intro 7294
gen 7295
mp 269 7290 7296
intro 7297
spec 2770 1 1035
= 244 242
spec 2758 5 1035
+ 137 1486
= 1 7302
refl 242
law 7304
subst 7303 242 244 1035 7305
mp 7300 7301 7306
intro 7307
mp 2760 7299 7308
intro 7309
mp 2772 1035 7310
intro 7311
gen 7312
mp 247 1035 7313
intro 7314
dne 7315
mp 2763 1035 7316
intro 7317
gen 7318
mp 250 1035 7319
intro 7320
dne 7321
intro 7322
gen 7323
gen 7324
gen 7325
mp 264 7298 7326
intro 7327
imp 127 89
= 231 230
imp 5858 89
= 230 2134
imp 7332 2582
imp 7331 7333
= 2134 231
imp 7335 697
imp 1438 7336
all 7337
spec 236 5 1035
spec 7338 17 7339
spec 7334 1 7340
imp 1339 89
imp 7342 2500
spec 216 17 1035
spec 7343 5 7344
mp 7329 7345 1035
mp 775 7341 7346
* 122 6
= 1 7348
refl 230
law 7350
subst 7349 230 231 1035 7351
mp 7330 7347 7352
subst 500 5 17 7353 1262
mp 37 1035 7354
intro 7355
= 2134 230
= 122 17
imp 7357 7358
imp 142 7359
* 137 203
= 7361 231
imp 7362 3205
imp 1346 7363
all 7364
spec 236 17 1035
spec 7365 5 7366
spec 7360 1 7367
mp 127 7368 1035
mp 232 7369 1035
mp 37 1035 7370
intro 7371
mp 7329 7356 7372
intro 7373
dne 7374
intro 7375
gen 7376
gen 7377
gen 7378
mp 240 7328 7379
intro 7380
* 1 6
= 7382 0
= 137 138
= 1 6517
refl 2919
law 7386
subst 7385 2919 122 2921 7387
subst 7384 0 1 1284 7388
subst 7065 123 17 1035 7389
intro 7390
= 5777 0
+ 1604 1
= 7393 0
imp 7394 201
spec 228 64 1035
spec 7395 1 7396
+ 1604 5
= 7398 1
* 5 178
= 1 7400
mulS 1 5
law 7402
refl 7382
law 7404
subst 7401 7382 5777 7403 7405
subst 7399 7382 0 1035 7406
mp 7392 7397 7407
mp 201 7391 7408
intro 7409
+ 7348 7382
+ 7348 0
= 7411 7412
+ 1 7400
= 7414 5403
= 7400 0
imp 7415 7416
* 17 438
+ 1 7418
= 7419 13
= 7418 5
imp 7420 7421
all 7422
spec 46 7382 1035
spec 7423 0 7424
spec 7417 7348 7425
* 137 178
+ 7427 7400
= 7428 1
* 123 6
* 5293 178
= 7431 1
* 17 6
* 122 178
= 7434 1
+ 7427 0
= 1 7436
add0 7348
law 7438
refl 7412
law 7440
subst 7437 7412 7348 7439 7441
= 1 7427
refl 7348
law 7444
subst 7443 7348 7433 1035 7445
subst 7435 7348 7412 7442 7446
* 1 178
= 7431 7448
refl 7430
law 7450
subst 7449 123 17 1035 7451
subst 7432 7433 7412 7447 7452
+ 1877 122
+ 64 7454
+ 1 7455
= 1 7431
* 4933 5346
+ 51 17
* 6033 7459
= 7460 1
+ 1 64
+ 7462 7454
+ 5 1604
+ 7464 1
+ 5 7393
= 7465 7466
spec 23 1 1035
spec 22 64 7468
spec 7467 7454 7469
* 1 5346
* 122 5346
+ 7471 7472
* 5 7459
* 137 7459
+ 7474 7475
= 7476 1
+ 7462 7472
+ 7464 7475
= 7479 7465
= 7475 1
+ 122 1877
spec 4549 1877 4550
+ 1423 158
+ 1683 156
= 7485 1
+ 122 158
+ 137 156
= 7488 138
refl 7487
law 7490
subst 7489 158 1877 2184 7491
+ 1 156
= 7485 7493
spec 53 122 1035
refl 7484
law 7496
subst 7494 1423 122 7495 7497
subst 7486 7487 7482 7492 7498
* 137 426
+ 1683 243
= 7500 7501
* 310 8
+ 311 314
= 7503 7504
all 7505
spec 74 122 1035
spec 7506 51 7507
spec 7502 5 7508
subst 7481 7484 7482 7499 7509
subst 7481 7482 7454 7483 7510
refl 7478
law 7512
subst 7480 7472 7454 7511 7513
+ 1 7475
= 7476 7515
= 7474 1
+ 52 64
+ 1442 1604
+ 1 1604
= 7519 7520
spec 53 1 1035
refl 7518
law 7523
subst 7521 52 1 7522 7524
* 5 426
+ 1442 59
= 7526 7527
spec 74 1 1035
spec 73 51 7529
spec 7528 5 7530
subst 7517 7518 7462 7525 7531
refl 7473
law 7533
subst 7516 7471 7462 7532 7534
subst 7477 7478 7463 7514 7535
* 6033 1
+ 59 243
= 7537 7538
spec 80 1 1035
spec 79 122 7540
spec 7539 5346 7541
subst 7461 7473 7463 7536 7542
subst 7461 7463 7456 7470 7543
* 4933 6
* 6033 178
= 7546 7537
refl 7545
law 7548
subst 7547 6 5346 5367 7549
subst 7449 123 4933 6054 7451
subst 7432 7545 7458 7550 7551
subst 7432 7458 7456 7544 7552
subst 7457 7430 7456 7553 7451
+ 7454 7462
+ 831 137
+ 7556 7464
= 7557 1
+ 64 122
+ 1 7559
+ 1877 7560
+ 1604 137
+ 5 7562
+ 831 7563
= 7564 1
+ 1877 7559
+ 1 7566
+ 831 7562
+ 5 7568
= 7569 8
+ 831 7393
+ 831 1
+ 1604 7572
= 7571 7573
+ 376 8
+ 5 6186
= 7575 7576
all 7577
spec 34 1877 1035
spec 7578 64 7579
spec 7574 122 7580
refl 7567
law 7582
subst 7570 7566 7455 7581 7583
+ 831 8
+ 5 7572
= 7585 7586
spec 7578 1 7579
spec 7587 7559 7588
subst 7565 7567 7456 7584 7589
+ 122 7462
+ 1877 7591
+ 137 7464
+ 831 7593
= 7594 7572
= 7593 1
+ 122 64
+ 1 7597
+ 137 1604
+ 5 7599
= 7600 8
spec 4549 64 4550
refl 7598
law 7603
subst 7601 7597 7559 7602 7604
+ 310 8
+ 5 1342
= 7606 7607
all 7608
spec 34 122 1035
spec 7609 1 7610
spec 6654 64 7611
subst 7596 7598 7560 7605 7612
refl 7592
law 7614
subst 7595 7591 7560 7613 7615
+ 7556 1
+ 831 138
= 7617 7618
+ 376 5
+ 7620 1
= 7621 7575
all 7622
spec 23 1877 1035
spec 7623 122 7624
spec 7619 7462 7625
subst 7558 7592 7561 7616 7626
subst 7558 7561 7456 7590 7627
+ 7454 7382
+ 7556 7400
= 7630 7617
= 7400 1
= 7400 59
subst 7633 6 5346 5367 7405
subst 7632 7471 7462 7532 7634
refl 7629
law 7636
subst 7631 7382 7462 7635 7637
= 7428 7414
= 7427 1
= 7427 243
subst 7641 6 5346 5367 7445
subst 7640 7472 7454 7511 7642
refl 7411
law 7644
subst 7639 7348 7454 7643 7645
subst 7429 7629 7555 7638 7646
subst 7429 7555 7456 7628 7647
subst 7429 7456 7430 7554 7648
subst 7429 7430 7412 7453 7649
mp 7413 7426 7650
mp 7383 7410 7651
mp 7358 1035 7652
intro 7653
gen 7654
mp 126 1035 7655
intro 7656
dne 7657
intro 7658
intro 7659
gen 7660
gen 7661
gen 7662
mp 237 7381 7663
intro 7664
+ 5 203
= 7666 0
= 203 0
imp 7667 7668
imp 227 7669
all 7670
= 5403 0
imp 7672 4098
ind 227
mp 7673 7674 4114
= 9 0
nz 8
law 7677
s 18
= 7679 1
+ 17 6
= 1 7681
addS 5 1
law 7683
refl 7666
law 7685
subst 7682 7666 9 7684 7686
subst 7680 7666 0 1035 7687
mp 7676 7678 7688
intro 7689
dne 7690
intro 7691
intro 7692
gen 7693
mp 7671 7675 7694
gen 7695
mp 229 7665 7696
intro 7697
= 179 17
imp 7699 89
all 7700
imp 7701 89
spec 191 5 1035
spec 5386 1 5387
spec 2535 5 7704
imp 699 2533
imp 131 7706
spec 220 5 1035
spec 7707 1 7708
mp 118 7709 1035
mp 197 7710 1035
mp 196 7705 7711
mp 214 7712 1035
mp 7702 7703 7713
intro 7714
dne 7715
intro 7716
intro 7717
gen 7718
gen 7719
mp 225 7698 7720
intro 7721
mp 202 5836 1035
= 656 122
imp 7724 89
all 7725
imp 7726 89
spec 7725 1 1035
+ 655 5
= 7729 1
= 1 143
refl 145
law 7732
subst 7731 145 17 1035 7733
subst 476 17 145 7734 4155
= 7729 138
+ 51 4933
+ 122 203
+ 137 6
= 1 7739
= 7739 1
+ 122 426
+ 137 5346
= 7743 1
+ 51 123
+ 51 5293
= 7746 426
refl 7745
law 7748
subst 7747 123 4933 6054 7749
+ 137 426
+ 51 138
= 7751 7752
spec 7609 51 7610
spec 7753 1 7754
subst 7744 7745 7737 7750 7755
= 7739 138
refl 7738
law 7758
subst 7757 203 426 5415 7759
subst 7741 7742 7737 7756 7760
subst 7740 7738 7737 7761 7759
+ 51 122
+ 7763 1
+ 51 137
+ 7765 5
= 7766 1
+ 7765 1
= 7768 7752
+ 5346 1
+ 51 8
= 7770 7771
all 7772
spec 23 51 1035
spec 7773 122 7774
spec 7769 1 7775
subst 7767 7745 7737 7750 7776
= 7729 13
= 655 1
spec 4549 51 4550
= 1 5325
= 5325 1
s 2919
s 6517
= 7784 203
refl 7783
law 7786
subst 7785 2919 122 2921 7787
addS 122 0
law 7789
subst 7782 7783 438 7788 7790
refl 5312
law 7792
subst 7781 5312 438 7791 7793
subst 7779 5312 7763 7780 7794
refl 677
law 7796
subst 7778 438 7763 7795 7797
subst 7730 7764 7737 7777 7798
subst 7730 7737 7738 7762 7799
subst 7736 203 5 5518 7800
subst 7730 145 17 7735 7801
mp 2526 7728 7802
intro 7803
mp 7727 1035 7804
intro 7805
gen 7806
mp 206 7723 7807
intro 7808
dne 7809
mp 2529 1035 7810
intro 7811
= 122 123
= 1 2919
add0 17
law 7815
refl 5353
law 7817
subst 7814 5353 17 7816 7818
subst 7813 0 1 1284 7819
subst 3179 25 5 1035 7820
mp 37 1035 7821
intro 7822
dne 7823
mp 2529 1035 7824
intro 7825
mp 202 7812 7826
intro 7827
dne 7828
mp 2529 1035 7829
intro 7830
gen 7831
mp 117 1035 7832
intro 7833
dne 7834
intro 7835
intro 7836
gen 7837
gen 7838
mp 221 7722 7839
intro 7840
imp 196 89
= 8 178
imp 7843 89
all 7844
imp 7845 89
imp 7842 7846
all 7847
imp 216 7848
all 7849
imp 112 89
imp 7851 267
all 7852
ind 216
mp 112 1035 1370
intro 7855
dne 7856
intro 7857
gen 7858
mp 7853 7854 7859
= 8 655
imp 7861 89
all 7862
imp 7863 89
spec 185 1 1035
spec 184 17 7865
spec 7343 1 1035
imp 1339 3432
spec 185 17 1035
spec 7868 1 7869
mp 131 7870 1035
subst 3404 203 5 5518 7871
mp 2529 1035 7872
intro 7873
mp 4027 7867 7874
mp 1241 7866 7875
subst 7864 203 5 5518 7876
mp 2429 1035 7877
intro 7878
gen 7879
mp 206 7723 7880
intro 7881
dne 7882
mp 7846 1035 7883
intro 7884
= 8 438
imp 7886 89
all 7887
imp 7888 89
spec 112 6 1035
subst 7889 0 1 1284 7890
mp 7846 1035 7891
intro 7892
mp 202 7885 7893
intro 7894
dne 7895
intro 7896
gen 7897
intro 7898
gen 7899
mp 7850 7860 7900
mp 217 7841 7901
intro 7902
imp 7668 89
= 6 203
imp 7905 89
all 7906
imp 7907 89
imp 7904 7908
imp 208 7909
all 7910
imp 4098 89
= 0 203
imp 7913 89
all 7914
imp 7915 89
imp 7912 7916
ind 208
mp 4098 1035 1373
intro 7919
dne 7920
intro 7921
mp 7917 7918 7922
= 203 203
spec 7906 1 1035
refl 203
law 7926
mp 7924 7925 7927
intro 7928
intro 7929
intro 7930
gen 7931
mp 7911 7923 7932
mp 209 7903 7933
intro 7934
mp 196 7705 1035
spec 120 1 1035
spec 119 5 7937
subst 500 5 1 1035 1262
mp 1260 7938 7939
mp 214 7936 7940
mp 7702 7703 7941
intro 7942
intro 7943
gen 7944
gen 7945
mp 200 7935 7946
intro 7947
nz 1
law 7949
= 7666 5351
+ 1 6
= 7952 5403
= 6 0
imp 7953 7954
+ 1 178
= 7956 13
= 178 5
imp 7957 7958
all 7959
spec 46 203 1035
spec 7960 0 7961
spec 7955 5 7962
= 7681 1
+ 178 5
= 7965 1
subst 7966 5 5351 6461 1035
+ 51 13
= 1 7965
+ 7459 5
= 7970 1
+ 51 18
= 7972 426
refl 7771
law 7974
subst 7973 8 13 6932 7975
+ 7459 1
+ 51 25
= 7977 7978
spec 7773 5 7774
spec 7979 1 7980
subst 7971 7771 7968 7976 7981
= 7965 13
refl 7
law 7984
subst 7983 6 5346 5367 7985
subst 7966 7770 7968 7982 7986
subst 7969 7 7968 7987 7985
+ 5 426
+ 17 5346
= 7990 1
+ 17 426
= 7992 7978
+ 122 8
+ 5 123
= 7994 7995
all 7996
spec 34 5 1035
spec 7997 51 7998
spec 7993 1 7999
subst 7991 7771 7968 7976 8000
= 7681 25
subst 8002 203 426 5415 7686
subst 7964 7989 7968 8001 8003
subst 7964 7968 7 7988 8004
subst 7964 7 5351 7967 8005
mp 7951 7963 8006
mp 7668 7950 8007
mp 89 1035 8008
intro 8009
gen 8010
mp 189 1035 8011
intro 8012
dne 8013
intro 8014
gen 8015
mp 192 7948 8016
intro 8017
spec 3464 1 1035
+ 438 5
= 8020 203
subst 500 5 25 6345 1262
= 8020 1
+ 51 42
s 25
s 145
= 1 8026
= 8026 1
+ 42 51
+ 4898 51
= 8030 1
+ 1 7459
= 7989 7771
spec 34 1 1035
spec 33 51 8034
spec 8033 17 8035
+ 1 5286
+ 5 5312
= 8038 8
spec 4934 51 4935
refl 8037
law 8041
subst 8039 5286 7459 8040 8042
+ 4898 1
= 8044 7995
spec 22 17 7468
spec 8045 51 8046
subst 8031 8037 8032 8043 8047
subst 8031 8032 8024 8036 8048
s 42
= 1 8030
+ 42 0
s 8052
+ 4898 0
s 8054
= 8055 203
add0 42
law 8057
refl 8053
law 8059
subst 8056 8052 42 8058 8060
addS 42 0
law 8062
subst 8031 8053 8050 8061 8063
refl 8029
law 8065
subst 8051 8029 8050 8064 8066
= 8026 203
refl 8025
law 8069
subst 8068 25 42 4936 8070
subst 8028 8050 8029 8067 8071
subst 8028 8029 8024 8049 8072
subst 8027 8025 8024 8073 8070
+ 7763 5
= 8075 1
+ 51 145
= 8077 426
refl 7978
law 8079
subst 8078 25 42 4936 8080
= 7764 7745
spec 7773 17 7774
spec 8082 1 8083
subst 8076 7978 8024 8081 8084
= 8020 13
= 438 1
= 1 5312
= 5312 1
= 7783 203
refl 5354
law 8091
subst 8090 5353 17 7816 8092
addS 17 0
law 8094
subst 8089 5354 178 8093 8095
refl 5286
law 8097
subst 8088 5286 178 8096 8098
subst 8087 5286 7459 8040 8099
refl 179
law 8101
subst 8086 178 7459 8100 8102
subst 8023 7977 8024 8085 8103
subst 8023 8024 8025 8074 8104
subst 8021 25 5 8022 8105
mp 180 8019 8106
intro 8107
mp 3466 1035 8108
intro 8109
gen 8110
mp 117 1035 8111
intro 8112
dne 8113
intro 8114
gen 8115
gen 8116
mp 186 8018 8117
intro 8118
spec 140 1 1035
+ 123 5
= 8121 18
= 5294 123
= 5293 122
imp 8123 8124
+ 6305 1
= 8126 8
= 6305 5
imp 8127 8128
all 8129
spec 40 123 1035
spec 8130 17 8131
spec 8125 5 8132
+ 5293 17
= 8134 1
+ 1 4898
+ 143 5
= 1 8137
= 8137 1
+ 309 5
= 8140 1
+ 5 4933
spec 7997 1 7998
spec 32 122 8143
+ 17 5293
= 8145 25
refl 7995
law 8147
subst 8146 123 4933 6054 8148
+ 309 1
+ 17 138
= 8150 8151
= 169 7994
all 8153
spec 23 5 1035
spec 8154 122 8155
spec 8152 1 8156
subst 8141 7995 8142 8149 8157
subst 8141 8142 8136 8144 8158
= 8137 13
refl 169
law 8161
subst 8160 145 4898 5224 8162
subst 8139 8044 8136 8159 8163
subst 8138 169 8136 8164 8162
+ 4933 5
+ 6033 17
= 8167 1
+ 1 145
+ 5 143
= 8170 8
refl 8169
law 8172
subst 8171 145 4898 5224 8173
+ 6033 1
= 8175 6653
spec 22 122 7468
spec 8176 5 8177
subst 8168 8169 8136 8174 8178
= 8134 42
refl 8121
law 8181
subst 8180 123 4933 6054 8182
subst 8135 8166 8136 8179 8183
subst 8135 8136 169 8165 8184
subst 8135 169 18 1035 8185
mp 8122 8133 8186
mp 124 8120 8187
intro 8188
mp 142 1035 8189
intro 8190
gen 8191
mp 172 1035 8192
intro 8193
dne 8194
intro 8195
gen 8196
gen 8197
gen 8198
mp 177 8119 8199
intro 8200
+ 2138 1
= 8202 156
imp 8203 89
all 8204
imp 8205 89
* 377 137
+ 8207 1
= 8208 2138
imp 8209 89
all 8210
imp 8211 89
+ 1877 243
+ 2138 8213
= 8214 156
spec 8210 8213 1035
+ 831 64
+ 8207 8217
= 8218 1145
+ 377 17
= 1 8220
refl 6226
law 8222
subst 8221 6226 137 1035 8223
subst 2989 137 6226 8224 3595
* 8220 5
+ 831 8226
+ 8207 8227
* 8220 1
= 8228 8229
= 1 5293
refl 123
law 8232
subst 8231 123 17 1035 8233
subst 476 17 123 8234 4155
= 8228 1
+ 1877 376
+ 2155 8237
+ 64 8238
* 6226 123
* 8220 5293
= 1 8241
= 8241 1
* 6236 4933
+ 17 377
* 8245 6033
= 8246 1
+ 64 1877
+ 2155 376
+ 8248 8249
+ 1604 831
+ 4680 1845
+ 8251 8252
= 8253 1
+ 1877 8249
+ 64 8255
+ 831 8252
+ 1604 8257
= 8258 7393
+ 831 6648
+ 4680 7572
= 8260 8261
spec 7578 2155 7579
spec 8262 376 8263
refl 8256
law 8265
subst 8259 8255 8238 8264 8266
+ 8251 1
= 8268 7573
+ 836 5
+ 8270 1
+ 836 8
= 8271 8272
all 8273
spec 23 64 1035
spec 8274 1877 8275
spec 8269 8249 8276
subst 8254 8256 8239 8267 8277
* 5 4933
* 310 4933
+ 8279 8280
* 17 6033
* 377 6033
+ 8282 8283
= 8284 1
+ 8248 8280
+ 8251 8283
= 8287 8268
= 8283 1
+ 314 2138
+ 378 8207
= 8291 1
+ 2155 2138
+ 4680 8207
= 8294 6648
spec 6679 122 6680
refl 8293
law 8297
subst 8295 2138 376 8296 8298
+ 1 8207
= 8291 8300
refl 8290
law 8302
subst 8301 314 2155 6681 8303
subst 8292 8293 8249 8299 8304
* 377 8
+ 378 381
= 8306 8307
spec 7243 1 7244
spec 8308 122 8309
subst 8289 8290 8249 8305 8310
refl 8286
law 8312
subst 8288 8280 8249 8311 8313
+ 1 8283
= 8284 8315
= 8282 1
+ 59 1877
+ 69 831
+ 1 831
= 8319 8320
refl 8318
law 8322
subst 8321 59 64 1135 8323
all 6045
spec 74 5 1035
spec 8325 1 8326
spec 72 122 8327
subst 8317 8318 8248 8324 8328
refl 8281
law 8330
subst 8316 8279 8248 8329 8331
subst 8285 8286 8250 8314 8332
* 8245 1
+ 70 381
= 8334 8335
* 145 1
+ 270 59
= 8337 8338
all 8339
spec 80 5 1035
spec 8340 310 8341
spec 8336 4933 8342
subst 8247 8281 8250 8333 8343
subst 8247 8250 8239 8278 8344
* 6236 123
* 8245 5293
= 8347 8334
refl 8346
law 8349
subst 8348 123 4933 6054 8350
* 1 5293
= 8241 8352
spec 5005 5 5006
refl 8240
law 8355
subst 8353 6226 6236 8354 8356
subst 8243 8346 8244 8351 8357
subst 8243 8244 8239 8345 8358
subst 8242 8240 8239 8359 8356
+ 2155 1877
+ 64 8361
+ 376 8362
+ 4680 831
+ 1604 8364
+ 1845 8365
= 8366 1
+ 376 8361
+ 64 8368
+ 1845 8364
+ 1604 8370
= 8371 7393
= 8370 1
+ 376 1877
+ 2155 8374
+ 1845 831
+ 4680 8376
= 8377 6648
+ 1 1845
= 6202 8379
spec 15 376 1035
spec 8380 1877 8381
refl 8375
law 8383
subst 8378 8374 8237 8382 8384
+ 1845 6648
+ 4680 6202
= 8386 8387
+ 1949 8
+ 1949 1
+ 5 8390
= 8389 8391
all 8392
spec 34 376 1035
spec 8393 2155 8394
spec 8388 1877 8395
subst 8373 8375 8238 8385 8396
refl 8369
law 8398
subst 8372 8368 8238 8397 8399
+ 1845 7393
+ 1604 6202
= 8401 8402
spec 8393 64 8394
spec 8403 8361 8404
subst 8367 8369 8239 8400 8405
* 6226 1
+ 1877 8407
+ 376 8408
+ 1845 8227
= 8410 6202
= 8227 1
+ 64 2155
+ 1877 8413
+ 1604 4680
+ 831 8415
= 8416 1
+ 1877 2155
+ 64 8418
+ 831 4680
+ 1604 8420
= 8421 7393
= 7572 8320
spec 15 1877 1035
spec 8423 2155 8424
refl 8419
law 8426
subst 8422 8418 8361 8425 8427
spec 7574 2155 7580
subst 8417 8419 8362 8428 8429
= 8227 7572
= 8226 1
* 6236 1
* 8245 5
= 8434 1
+ 59 314
+ 69 378
= 8437 1
+ 64 314
+ 1604 378
= 8440 7393
refl 8439
law 8442
subst 8441 314 2155 6681 8443
= 8437 7212
refl 8436
law 8446
subst 8445 59 64 1135 8447
subst 8438 8439 8413 8444 8448
spec 8336 1 8342
subst 8435 8436 8413 8449 8450
= 8226 64
refl 8407
law 8453
subst 8452 6226 6236 8354 8454
subst 8432 8433 8413 8451 8455
refl 8408
law 8457
subst 8431 8407 8413 8456 8458
subst 8412 8414 8362 8430 8459
refl 8409
law 8461
subst 8411 8408 8362 8460 8462
+ 1 8227
= 8228 8464
+ 2138 8408
refl 8466
law 8467
subst 8465 2138 376 8296 8468
subst 8236 8409 8363 8463 8469
subst 8236 8363 8239 8406 8470
subst 8236 8239 8240 8360 8471
subst 8230 123 17 8235 8472
subst 8219 6226 137 8225 8473
mp 8215 8216 8474
intro 8475
mp 8212 1035 8476
intro 8477
gen 8478
mp 126 1035 8479
intro 8480
dne 8481
mp 8206 1035 8482
intro 8483
gen 8484
mp 141 1035 8485
intro 8486
dne 8487
intro 8488
intro 8489
gen 8490
gen 8491
gen 8492
gen 8493
mp 168 8201 8494
intro 8495
+ 310 122
+ 8497 1
= 8498 143
imp 8499 89
all 8500
imp 8501 89
+ 377 137
+ 8503 1
= 8504 8497
imp 8505 89
all 8506
imp 8507 89
+ 8497 8
= 8509 143
spec 8506 8 1035
+ 8503 18
= 8512 4933
+ 8220 1
= 8512 8514
= 8512 1
+ 5 6603
+ 1 8517
+ 6226 123
+ 8220 5293
= 1 8520
= 8520 1
+ 6236 4933
+ 8245 6033
= 8524 1
+ 1 6603
+ 5 8526
spec 32 6603 8143
+ 310 4933
+ 5 8529
+ 377 6033
+ 17 8531
= 8532 25
= 8531 1
+ 1 8497
+ 5 8503
= 8536 8
spec 5005 122 5006
refl 8535
law 8539
subst 8537 8497 6603 8538 8540
+ 973 8
+ 5 5134
= 8542 8543
all 8544
spec 34 310 1035
spec 8545 1 8546
spec 4889 122 8547
subst 8534 8535 8526 8541 8548
refl 8530
law 8550
subst 8533 8529 8526 8549 8551
+ 8245 1
+ 17 3449
= 8553 8554
spec 8154 310 8155
spec 8555 4933 8556
subst 8525 8530 8527 8552 8557
subst 8525 8527 8518 8528 8558
+ 6236 123
+ 8245 5293
= 8561 8553
refl 8560
law 8563
subst 8562 123 4933 6054 8564
+ 1 5293
= 8520 8566
refl 8519
law 8568
subst 8567 6226 6236 8354 8569
subst 8522 8560 8523 8565 8570
subst 8522 8523 8518 8559 8571
subst 8521 8519 8518 8572 8569
+ 6603 13
+ 6614 6910
= 8575 1
+ 1 6236
+ 122 8577
+ 5 8245
+ 137 8579
= 8580 1
+ 122 6236
+ 1 8582
+ 137 8245
+ 5 8584
= 8585 8
+ 137 25
= 8587 8151
spec 7609 5 7610
spec 8588 310 8589
refl 8583
law 8591
subst 8586 8582 8517 8590 8592
spec 6654 6236 7611
subst 8581 8583 8518 8593 8594
+ 310 13
+ 122 8596
+ 377 6910
+ 137 8598
= 8599 138
= 8598 1
+ 1 6226
+ 5 8220
= 8603 8
refl 8602
law 8605
subst 8604 6226 6236 8354 8606
spec 4889 5 8547
subst 8601 8602 8577 8607 8608
refl 8597
law 8610
subst 8600 8596 8577 8609 8611
+ 6614 1
+ 137 3449
= 8613 8614
= 6973 7606
all 8616
spec 23 122 1035
spec 8617 310 8618
spec 8615 13 8619
subst 8576 8597 8578 8612 8620
subst 8576 8578 8518 8595 8621
+ 6603 8
+ 6614 18
= 8624 8613
refl 8623
law 8626
subst 8625 8 13 6932 8627
+ 1 18
= 8512 8629
refl 8509
law 8631
subst 8630 8497 6603 8538 8632
subst 8516 8623 8574 8628 8633
subst 8516 8574 8518 8622 8634
subst 8516 8518 8519 8573 8635
subst 8515 123 17 8235 8636
subst 8513 6226 137 8225 8637
mp 8510 8511 8638
intro 8639
mp 8508 1035 8640
intro 8641
gen 8642
mp 126 1035 8643
intro 8644
dne 8645
mp 8502 1035 8646
intro 8647
gen 8648
mp 141 1035 8649
intro 8650
dne 8651
intro 8652
intro 8653
gen 8654
gen 8655
gen 8656
gen 8657
mp 155 8496 8658
intro 8659
= 6652 17
spec 1483 8 1035
+ 310 18
= 8663 1
= 8663 13
= 1 6305
refl 5293
law 8667
subst 8666 5293 122 1035 8668
refl 122
law 8670
subst 2831 122 5293 8669 8671
+ 1 6033
+ 6305 5
= 1 8674
= 8674 1
+ 17 310
+ 8677 5
= 8678 1
+ 5 3581
spec 32 137 8143
+ 17 6226
= 8682 25
refl 6653
law 8684
subst 8683 138 3581 6248 8685
+ 8677 1
+ 17 1342
= 8687 8688
spec 8154 137 8155
spec 8689 1 8690
subst 8679 6653 8680 8686 8691
subst 8679 8680 8673 8681 8692
= 8674 13
spec 4672 5 4673
refl 5294
law 8696
subst 8694 5293 6033 8695 8697
subst 8676 8175 8673 8693 8698
subst 8675 5294 8673 8699 8697
+ 137 13
+ 310 6910
= 8702 1
+ 5 6305
= 8704 8
refl 8566
law 8706
subst 8705 5293 6033 8695 8707
spec 4890 1 4891
spec 7608 5 8709
subst 8703 8566 8673 8708 8710
= 8663 1342
refl 6652
law 8713
subst 8712 8 13 6932 8714
subst 8664 8701 8673 8711 8715
subst 8664 8673 5294 8700 8716
subst 8665 5293 122 8672 8717
subst 8664 123 17 8235 8718
mp 8661 8662 8719
intro 8720
mp 1485 1035 8721
intro 8722
gen 8723
mp 126 1035 8724
intro 8725
dne 8726
mp 1438 1035 8727
intro 8728
gen 8729
mp 126 1035 8730
intro 8731
dne 8732
intro 8733
intro 8734
gen 8735
gen 8736
gen 8737
mp 136 8660 8738
intro 8739
= 5351 1
spec 116 0 1035
= 5353 1
subst 8743 5 1 1035 5357
mp 8741 8742 8744
intro 8745
intro 8746
gen 8747
gen 8748
mp 121 8740 8749
intro 8750
spec 110 1 1035
mp 3 8752 3127
intro 8753
gen 8754
mp 113 8751 8755
intro 8756
= 5403 1
spec 105 0 1035
mp 8758 8759 5407
intro 8760
gen 8761
mp 108 8757 8762
intro 8763
* 1 0
= 8765 0
spec 100 0 1035
mul0 1
law 8768
mp 8766 8767 8769
intro 8770
gen 8771
mp 103 8764 8772
intro 8773
spec 95 1 1035
spec 56 1 1035
mp 56 8775 8776
intro 8777
gen 8778
mp 98 8774 8779
intro 8780
spec 90 51 1035
mp 53 8782 7522
intro 8783
gen 8784
mp 93 8781 8785
intro 8786
* 69 203
* 17 231
= 8788 8789
imp 84 8790
all 8791
* 59 0
* 5 8765
= 8793 8794
ind 84
* 69 0
= 8797 1
= 1387 70
= 1 4100
refl 8765
law 8801
subst 8800 8765 0 8769 8802
refl 4100
law 8804
subst 8799 0 8765 8803 8805
= 1 1387
mul0 5
law 8808
subst 8807 4100 0 8809 8805
subst 1364 4100 8794 8806 8810
mul0 59
law 8812
subst 8798 0 8794 8811 8813
mp 8795 8796 8814
* 624 6
= 8816 1
+ 82 69
* 624 5
+ 8819 624
= 8820 1
+ 83 69
* 122 69
+ 8823 624
= 8824 1
+ 59 5
* 17 8826
+ 69 17
* 122 8828
= 8829 270
= 1 7433
mulS 5 1
law 8832
refl 231
law 8834
subst 8831 231 8826 8833 8835
refl 8827
law 8837
subst 8830 8826 231 8836 8838
= 1 8829
* 122 461
+ 8823 270
= 8841 8842
spec 6049 59 6050
spec 8843 5 8844
subst 8840 8827 8822 8845 8838
subst 8825 8827 8789 8839 8846
+ 1 624
= 8820 8848
refl 8818
law 8850
subst 8849 82 83 1035 8851
subst 8821 8822 8789 8847 8852
mulS 69 1
law 8854
subst 8817 8818 8789 8853 8855
intro 8856
gen 8857
mp 8792 8815 8858
gen 8859
gen 8860
mp 87 8787 8861
intro 8862
* 345 5
= 8864 1
* 1 18
* 5 345
= 8867 1
+ 1132 64
+ 1877 1604
= 8870 1
+ 70 64
+ 158 1604
= 8873 1319
spec 66 1 1035
spec 65 5 8875
refl 8872
law 8877
subst 8874 64 59 8876 8878
= 8870 7520
spec 65 17 8875
refl 8869
law 8882
subst 8880 1132 70 8881 8883
subst 8871 8872 77 8879 8884
* 5 123
+ 1877 59
= 8886 8887
spec 73 17 7529
spec 8888 5 8889
subst 8868 8869 77 8885 8890
* 345 1
* 1 345
= 8892 8893
spec 66 18 1035
spec 8894 1 8895
subst 8865 8866 77 8891 8896
gen 8897
gen 8898
gen 8899
mp 81 8863 8900
intro 8901
* 17 7666
+ 69 230
= 8903 8904
imp 72 8905
all 8906
* 5 5403
+ 59 4100
= 8908 8909
ind 72
* 17 5351
= 8912 1
= 69 1
+ 59 0
+ 69 0
= 8916 461
refl 8915
law 8918
subst 8917 0 4100 8810 8919
= 1 8916
add0 59
law 8922
subst 8921 8915 59 8923 8919
subst 8914 8915 8909 8920 8924
= 8912 70
refl 8908
law 8927
subst 8926 5403 1 5407 8928
subst 8913 59 8909 8925 8929
mp 8910 8911 8930
* 122 7681
= 8932 1
* 17 9
* 122 7679
= 8935 1
+ 68 17
* 122 18
+ 8938 122
= 8939 1
+ 71 17
+ 624 158
+ 8942 122
= 8943 1
+ 70 17
+ 69 8945
+ 158 122
+ 624 8947
= 8948 625
mulS 17 1
law 8950
subst 7349 230 8945 8951 7351
refl 8946
law 8953
subst 8949 8945 230 8952 8954
+ 8942 1
+ 624 1319
= 8956 8957
+ 3186 1
+ 682 8
= 8959 8960
all 8961
spec 23 69 1035
spec 8962 70 8963
spec 8958 17 8964
subst 8944 8946 8904 8955 8965
= 8939 4933
refl 8937
law 8968
subst 8967 68 71 1035 8969
subst 8940 8941 8904 8966 8970
mulS 17 8
law 8972
subst 8936 8937 8904 8971 8973
= 8932 270
refl 8903
law 8976
subst 8975 7666 9 7684 8977
subst 8933 8934 8904 8974 8978
intro 8979
gen 8980
mp 8907 8931 8981
gen 8982
gen 8983
mp 75 8902 8984
intro 8985
* 203 5
= 231 8987
imp 65 8988
all 8989
= 8765 48
ind 65
= 4100 1
subst 1304 48 0 1302 1306
subst 8993 0 48 8994 8769
mp 8991 8992 8995
= 7433 1
= 8828 1
+ 64 5
* 6 17
= 1 9000
spec 62 1 1035
spec 61 5 9002
refl 8987
law 9004
subst 9001 8987 8999 9003 9005
= 8828 42
refl 8826
law 9008
subst 9007 59 64 1035 9009
subst 8998 8999 8987 9006 9010
subst 8997 8826 8987 9011 8833
intro 9012
gen 9013
mp 8990 8996 9014
gen 9015
mp 67 8986 9016
intro 9017
* 6 203
+ 231 203
= 9019 9020
imp 61 9021
all 9022
+ 8765 0
= 5652 9024
ind 61
= 5656 1
+ 4100 0
= 1 9028
add0 8765
law 9030
refl 9024
law 9032
subst 9029 9024 8765 9031 9033
subst 1364 8765 9024 9034 8803
subst 9027 0 9024 9035 5660
mp 9025 9026 9036
* 178 6
= 9038 1
+ 3479 178
= 9040 1
+ 60 6
+ 69 5
+ 9043 178
= 9044 1
+ 60 5
s 9046
+ 9043 17
s 9048
= 9049 1
+ 8826 1
s 9051
+ 8828 5
s 9053
= 9054 1
+ 8826 203
+ 8828 6
= 9057 7952
refl 9056
law 9059
subst 9058 8826 231 8836 9060
= 1 9057
addS 8826 1
law 9063
subst 9062 9056 9052 9064 9060
subst 9055 9056 9020 9061 9065
= 9049 203
+ 9043 1
+ 461 5
= 9068 9069
+ 3118 1
+ 625 5
= 9071 9072
all 9073
spec 29 59 1035
spec 9074 1 9075
spec 9070 5 9076
refl 9047
law 9078
subst 9067 9046 9051 9077 9079
subst 9050 9052 9020 9066 9080
addS 60 5
law 9082
subst 9045 9047 9020 9081 9083
= 9040 7956
subst 9085 58 60 1035 5787
subst 9041 9042 9020 9084 9086
mulS 6 1
law 9088
subst 9039 5785 9020 9087 9089
intro 9090
gen 9091
mp 9023 9037 9092
gen 9093
mp 63 9018 9094
intro 9095
* 51 203
= 9097 203
imp 56 9098
all 9099
* 51 0
= 9101 0
ind 56
mul0 51
law 9104
mp 9102 9103 9105
* 51 6
= 9107 1
+ 55 51
* 51 5
+ 9110 51
= 9111 1
+ 55 0
s 9113
+ 9110 0
s 9115
= 9116 1
s 55
s 9110
= 9119 203
refl 9118
law 9121
subst 9120 55 1 1035 9122
= 9116 203
add0 55
law 9125
refl 9114
law 9127
subst 9124 9113 55 9126 9128
subst 9117 9118 203 9123 9129
addS 55 0
law 9131
subst 9112 9114 203 9130 9132
mulS 51 1
law 9134
subst 9108 9109 203 9133 9135
intro 9136
gen 9137
mp 9100 9106 9138
mp 57 9096 9139
intro 9140
= 1442 1
+ 8765 1
+ 4100 5
= 9144 1
= 9144 13
refl 9143
law 9147
subst 9146 8765 0 8769 9148
subst 9145 2 1 3127 9149
mulS 1 0
law 9151
subst 9142 9143 1 9150 9152
gen 9153
mp 54 9141 9154
intro 9155
* 0 203
= 9157 0
imp 49 9158
all 9159
* 0 0
= 9161 0
ind 49
mul0 0
law 9164
mp 9162 9163 9165
* 0 6
= 9167 1
+ 48 0
+ 1303 0
= 9170 1
add0 48
law 9172
subst 9171 48 0 1035 9173
mulS 0 1
law 9175
subst 9168 9169 0 9174 9176
intro 9177
gen 9178
mp 9160 9166 9179
mp 50 9156 9180
intro 9181
= 123 25
imp 9183 7358
= 138 8
imp 9185 3205
all 9186
spec 40 17 1035
spec 9187 5 9188
spec 9184 1 9189
= 145 1
= 4898 1
spec 14 5 5397
subst 9192 13 8 9193 1035
subst 9191 42 8 9194 4936
mp 36 9190 9195
intro 9196
gen 9197
gen 9198
gen 9199
mp 47 9182 9200
intro 9201
+ 17 203
= 9203 7666
imp 9204 37
imp 38 9205
all 9206
= 5351 5403
imp 9208 114
ind 38
subst 8743 5403 1 5407 1035
subst 698 5351 1 9211 6461
intro 9212
mp 9209 9210 9213
= 8025 9
inj 25 8
law 9216
+ 122 6
= 9218 1
subst 9219 7666 9 7684 1035
= 1 9218
addS 17 1
law 9222
refl 9203
law 9224
subst 9221 9203 8025 9223 9225
subst 8028 9203 9 9220 9226
mp 9215 9217 9227
mp 36 1035 9228
intro 9229
intro 9230
gen 9231
mp 9207 9214 9232
gen 9233
gen 9234
mp 41 9202 9235
intro 9236
+ 122 18
= 9238 1
+ 345 5
= 9240 1
+ 6910 1
+ 313 1
+ 17 123
= 9243 9244
spec 8154 17 8155
spec 9245 1 9246
= 9240 13
spec 4934 5 4935
refl 19
law 9250
subst 9248 18 6910 9249 9251
subst 9241 9242 31 9247 9252
= 1 9240
+ 345 1
+ 122 25
= 9255 9256
spec 6672 5 6673
spec 9257 1 9258
subst 9254 19 20 9259 9251
subst 9239 19 31 9253 9260
gen 9261
gen 9262
gen 9263
mp 35 9237 9264
intro 9265
+ 17 13
+ 145 17
= 1 9268
spec 6672 1 6673
spec 8153 5 9270
refl 26
law 9272
subst 9269 26 9267 9271 9273
= 9238 123
refl 20
law 9276
subst 9275 8 13 6932 9277
subst 9239 9267 26 9274 9278
subst 9241 20 26 9279 9259
gen 9280
gen 9281
gen 9282
mp 30 9266 9283
intro 9284
+ 18 203
+ 17 7666
= 9286 9287
imp 21 9288
all 9289
+ 8 0
+ 5 5403
= 9291 9292
ind 21
+ 18 0
= 9295 1
= 18 25
= 1 5351
refl 5403
law 9299
subst 9298 5403 1 5407 9300
subst 9297 1 5403 9301 6470
add0 8
law 9303
subst 9296 8 9292 9302 9304
mp 9293 9294 9305
+ 345 6
= 9307 1
s 19
s 9240
= 9310 1
s 20
s 9238
= 9313 1
+ 17 9
+ 122 7679
= 9316 123
refl 9315
law 9318
subst 9317 9 7666 7687 9319
= 1 9316
addS 17 8
law 9322
subst 9321 9315 9312 9323 9319
subst 9314 9315 9287 9320 9324
= 9310 203
refl 9309
law 9327
subst 9326 19 20 1035 9328
subst 9311 9312 9287 9325 9329
addS 18 1
law 9331
subst 9308 9309 9287 9330 9332
intro 9333
gen 9334
mp 9290 9306 9335
gen 9336
gen 9337
mp 24 9285 9338
intro 9339
+ 203 5
= 7666 9341
imp 14 9342
all 9343
= 5403 2
ind 14
= 1 6963
refl 2
law 9348
subst 9347 2 1 3127 9349
subst 8741 1 2 9350 5407
mp 9345 9346 9351
s 13
+ 6 17
= 1 9354
spec 11 1 1035
spec 10 5 9356
refl 9341
law 9358
subst 9355 9341 9353 9357 9359
= 7679 203
refl 9
law 9362
subst 9361 8 13 1035 9363
subst 7680 9353 9341 9360 9364
subst 7964 9 9341 9365 7684
intro 9366
gen 9367
mp 9344 9352 9368
gen 9369
mp 16 9340 9370
intro 9371
+ 6 203
s 7666
= 9373 9374
imp 10 9375
all 9376
+ 203 0
= 9378 5404
ind 10
+ 6 0
= 9381 1
subst 7905 1 5403 9301 7927
add0 203
law 9384
subst 9382 203 5404 9383 9385
mp 9379 9380 9386
+ 178 6
= 9388 1
s 7
s 7965
= 9391 1
s 9
s 7679
= 9394 203
refl 9393
law 9396
subst 9395 9 7666 7687 9397
= 9391 203
refl 9390
law 9400
subst 9399 7 9 1035 9401
subst 9392 9393 9374 9398 9402
addS 6 1
law 9404
subst 9389 9390 9374 9403 9405
intro 9406
gen 9407
mp 9377 9387 9408
gen 9409
mp 12 9372 9410
intro 9411
+ 0 203
= 9413 203
imp 3 9414
all 9415
+ 0 0
= 9417 0
ind 3
add0 0
law 9420
mp 9418 9419 9421
+ 0 6
= 9423 1
s 2
s 6963
= 9426 203
refl 9425
law 9428
subst 9427 2 1 1035 9429
addS 0 1
law 9431
subst 9424 9425 203 9430 9432
intro 9433
gen 9434
mp 9416 9422 9435
mp 4 9412 9436"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (n4 = (Nat.succ 0)))) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n1 * n3) + (n0 * n4)) = ((n2 * n3) + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∃ n5 : Nat, ((n4 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n4 * n5) = n3)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (∃ n6 : Nat, ((n5 * n6) = n4))))))) → (n4 = (Nat.succ 0)))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((n1 * n3) + (n0 * n4)) = ((n2 * n3) + (n0 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n2 + (n0 * n5))))))))))) :=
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
