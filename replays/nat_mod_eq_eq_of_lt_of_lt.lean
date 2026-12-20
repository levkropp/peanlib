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
= 18 0
imp 19 10
all 20
imp 21 10
s 2
+ 23 6
= 24 0
imp 25 10
all 26
imp 27 10
= 2 6
imp 28 29
imp 22 30
imp 16 31
all 32
all 33
all 34"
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
+ 277 1
= 350 5
imp 351 80
all 352
imp 353 80
imp 182 354
imp 311 355
all 356
all 357
all 358
= 7 17
imp 360 80
all 361
imp 362 80
imp 196 363
all 364
all 365
+ 5 108
= 165 367
imp 368 80
all 369
imp 370 80
imp 371 104
imp 311 372
all 373
all 374
all 375
= 8 108
imp 377 80
all 378
imp 379 80
= 17 1
imp 380 381
imp 117 382
hyp
spec 210 5 384
spec 383 1 385
+ 17 278
= 287 387
imp 388 80
all 389
imp 390 80
imp 391 80
all 392
imp 393 80
s 108
+ 395 1
+ 5 123
= 396 397
imp 398 80
all 399
imp 400 80
imp 401 117
imp 394 402
v n6
* 404 5
+ 108 405
* 404 1
+ 17 407
= 406 408
imp 409 80
all 410
imp 411 80
imp 412 80
all 413
imp 414 80
+ 5 274
= 165 416
imp 417 80
all 418
imp 419 80
imp 420 104
imp 415 421
all 422
spec 375 17 384
spec 423 5 424
spec 403 1 425
mp 311 426 384
= 109 367
imp 428 80
all 429
imp 430 80
= 165 108
imp 432 80
all 433
imp 434 80
= 396 123
imp 436 80
all 437
imp 438 80
= 124 5
imp 440 80
all 441
imp 442 80
= 396 5
imp 444 80
all 445
imp 446 80
imp 443 447
imp 439 448
s 123
+ 450 1
= 451 17
imp 452 80
all 453
imp 454 80
= 451 5
imp 456 80
all 457
imp 458 80
imp 104 459
imp 455 460
all 461
spec 121 6 384
spec 462 17 463
spec 449 42 464
mp 435 465 384
= 25 42
spec 429 1 384
+ 1 108
= 109 469
spec 15 17 384
spec 470 1 471
mp 467 468 472
intro 473
mp 431 466 474
mp 371 427 475
mp 104 386 476
= 7 277
imp 478 80
all 479
imp 480 80
+ 108 275
= 482 387
imp 483 80
all 484
imp 485 80
imp 486 80
all 487
imp 488 80
= 165 397
imp 490 80
all 491
imp 492 80
imp 493 104
imp 489 494
spec 423 1 424
spec 495 5 496
+ 17 275
+ 123 278
= 498 499
imp 500 80
all 501
imp 502 80
imp 503 80
all 504
imp 505 80
imp 394 506
+ 17 405
+ 108 407
= 508 509
imp 510 80
all 511
imp 512 80
imp 513 80
all 514
imp 515 80
imp 415 516
all 517
spec 323 17 384
spec 518 5 519
spec 507 1 520
mp 311 521 384
mp 320 497 522
= 109 277
imp 524 80
all 525
imp 526 80
= 7 108
imp 528 80
all 529
imp 530 80
= 165 123
imp 532 80
all 533
imp 534 80
imp 443 182
imp 535 536
+ 5 17
= 396 17
imp 539 80
all 540
imp 541 80
imp 104 447
imp 542 543
all 544
spec 121 189 384
spec 545 17 546
spec 537 538 547
mp 531 548 384
= 18 538
spec 525 5 384
spec 470 5 471
mp 550 551 552
intro 553
mp 527 549 554
mp 481 523 555
mp 200 477 556
intro 557
intro 558
intro 559
gen 560
gen 561
gen 562
intro 563
= 165 17
imp 565 80
all 566
imp 567 80
spec 177 5 384
+ 367 1
= 570 17
imp 571 80
all 572
imp 573 80
= 396 273
imp 575 80
all 576
imp 577 80
+ 273 1
= 579 5
imp 580 80
all 581
imp 582 80
imp 583 447
imp 578 584
spec 462 42 463
spec 585 5 586
mp 371 587 384
imp 182 583
imp 489 589
+ 17 274
+ 591 1
= 592 5
imp 593 80
all 594
imp 595 80
imp 182 596
imp 415 597
all 598
spec 358 17 384
spec 599 1 600
spec 590 5 601
mp 320 602 522
imp 117 80
imp 604 531
spec 365 5 384
spec 605 1 606
mp 196 607 384
mp 363 603 608
mp 574 588 609
mp 568 569 610
intro 611
dne 612
intro 613
intro 614
gen 615
gen 616
gen 617
mp 376 564 618
intro 619
= 1 5
imp 621 80
spec 206 1 384
spec 205 5 623
imp 604 380
spec 202 5 384
spec 625 1 626
mp 196 627 384
mp 200 624 628
imp 381 117
spec 106 5 384
spec 630 1 631
refl 1
law 633
subst 621 1 5 384 634
mp 100 632 635
mp 104 384 636
intro 637
mp 622 629 638
intro 639
gen 640
gen 641
mp 366 620 642
intro 643
= 25 164
imp 645 80
all 646
imp 647 80
= 109 395
imp 649 80
all 650
imp 651 80
imp 447 117
imp 652 653
= 124 17
imp 655 80
all 656
imp 657 80
imp 104 443
imp 658 659
all 660
spec 121 5 384
spec 661 6 662
spec 654 1 663
spec 98 5 384
mp 648 664 665
mp 182 666 384
+ 108 123
+ 668 1
= 669 17
imp 670 80
all 671
imp 672 80
= 155 17
imp 674 80
all 675
imp 676 80
= 669 131
imp 678 80
all 679
imp 680 80
+ 123 274
+ 682 1
= 683 129
imp 684 80
all 685
imp 686 80
= 130 5
imp 688 80
all 689
imp 690 80
= 683 5
imp 692 80
all 693
imp 694 80
imp 691 695
imp 687 696
+ 274 404
+ 698 1
= 699 17
imp 700 80
all 701
imp 702 80
= 699 5
imp 704 80
all 705
imp 706 80
imp 104 707
imp 703 708
all 709
spec 121 277 384
spec 710 25 711
spec 697 5 712
= 109 108
imp 714 80
all 715
imp 716 80
= 124 123
imp 718 80
all 719
imp 720 80
+ 274 1
= 722 5
imp 723 80
all 724
imp 725 80
+ 123 5
= 683 727
imp 728 80
all 729
imp 730 80
imp 726 731
imp 721 732
= 722 274
imp 734 80
all 735
imp 736 80
+ 274 17
+ 738 1
+ 274 5
= 739 740
imp 741 80
all 742
imp 743 80
imp 104 744
imp 737 745
all 746
+ 404 1
= 748 108
imp 749 80
all 750
imp 751 80
+ 404 17
+ 753 1
= 754 131
imp 755 80
all 756
imp 757 80
imp 104 758
imp 752 759
all 760
all 761
spec 140 17 384
spec 762 17 763
spec 747 108 764
spec 733 1 765
spec 88 17 384
mp 717 766 767
= 303 5
imp 769 80
all 770
imp 771 80
= 278 5
imp 773 80
all 774
imp 775 80
imp 188 726
imp 776 777
spec 230 108 384
spec 778 1 779
+ 129 278
= 287 781
imp 782 80
all 783
imp 784 80
imp 785 80
all 786
imp 787 80
imp 788 772
imp 772 788
imp 790 80
imp 789 791
+ 274 405
+ 738 407
= 793 794
imp 795 80
all 796
imp 797 80
imp 798 80
all 799
imp 800 80
imp 801 776
imp 776 801
imp 803 80
imp 802 804
imp 805 80
v n7
* 807 5
+ 108 808
* 807 1
+ 333 810
= 809 811
imp 812 80
all 813
imp 814 80
imp 815 80
all 816
imp 817 80
= 407 5
imp 819 80
all 820
imp 821 80
imp 818 822
imp 822 818
imp 824 80
imp 823 825
imp 826 80
all 827
spec 348 108 384
spec 828 17 829
spec 806 1 830
mp 789 384 384
intro 832
intro 833
mp 792 831 834
intro 835
dne 836
= 793 408
imp 838 80
all 839
imp 840 80
imp 841 80
all 842
imp 843 80
= 1 131
refl 25
law 846
subst 845 25 5 384 847
subst 844 5 25 848 384
mp 788 837 849
mp 772 780 850
mp 188 851 384
mp 443 768 852
mp 681 713 853
= 131 1
imp 855 691
spec 106 25 384
spec 856 5 857
mp 101 858 384
mp 677 854 859
intro 860
= 108 1
imp 862 80
imp 459 863
spec 185 17 384
spec 864 5 865
mp 542 866 384
+ 17 0
+ 108 0
= 869 1
= 869 109
subst 621 1 0 384 634
refl 868
law 873
subst 871 0 1 872 874
subst 870 25 5 384 875
= 1 869
add0 17
law 878
subst 877 868 17 879 874
subst 862 868 5 876 880
mp 37 867 881
intro 882
mp 188 861 883
mp 673 384 884
intro 885
gen 886
mp 103 667 887
intro 888
dne 889
intro 890
intro 891
gen 892
gen 893
gen 894
mp 359 644 895
intro 896
+ 0 303
= 312 898
imp 899 80
all 900
imp 901 80
imp 902 80
all 903
imp 904 80
+ 0 278
= 498 906
imp 907 80
all 908
imp 909 80
imp 910 80
all 911
imp 912 80
imp 913 772
spec 271 17 384
spec 914 1 915
+ 333 301
+ 869 303
= 917 918
imp 919 80
all 920
imp 921 80
imp 922 80
all 923
imp 924 80
+ 277 275
+ 868 278
= 926 927
imp 928 80
all 929
imp 930 80
imp 931 80
all 932
imp 933 80
= 482 906
imp 935 80
all 936
imp 937 80
imp 938 80
all 939
imp 940 80
imp 934 941
+ 273 405
+ 277 407
= 943 944
imp 945 80
all 946
imp 947 80
imp 948 80
all 949
imp 950 80
+ 123 405
= 952 509
imp 953 80
all 954
imp 955 80
imp 956 80
all 957
imp 958 80
imp 951 959
all 960
+ 273 808
+ 277 810
= 962 963
imp 964 80
all 965
imp 966 80
imp 967 80
all 968
imp 969 80
+ 123 808
+ 108 810
= 971 972
imp 973 80
all 974
imp 975 80
imp 976 80
all 977
imp 978 80
imp 970 979
all 980
all 981
spec 299 17 384
spec 982 1 983
spec 961 0 984
spec 942 5 985
+ 123 108
+ 987 275
= 988 387
imp 989 80
all 990
imp 991 80
imp 992 80
all 993
imp 994 80
+ 5 0
= 1 868
add0 5
law 998
refl 996
law 1000
subst 997 996 5 999 1001
refl 8
law 1003
spec 507 8 520
mp 341 1005 384
subst 506 8 8 1004 1006
subst 995 5 996 1002 1007
mp 925 986 1008
mp 905 916 1009
intro 1010
mp 342 384 1011
= 917 313
imp 1013 80
all 1014
imp 1015 80
imp 1016 80
all 1017
imp 1018 80
+ 987 278
= 498 1020
imp 1021 80
all 1022
imp 1023 80
imp 1024 80
all 1025
imp 1026 80
imp 995 1027
spec 518 8 519
spec 1028 5 1029
+ 123 0
+ 1031 278
= 498 1032
imp 1033 80
all 1034
imp 1035 80
imp 1036 80
all 1037
imp 1038 80
imp 941 934
imp 959 951
all 1041
imp 979 970
all 1043
all 1044
spec 328 17 384
spec 1045 1 1046
spec 1042 0 1047
spec 1040 5 1048
imp 772 913
spec 331 17 384
spec 1050 1 1051
mp 250 1052 384
mp 905 1049 1053
subst 1039 8 8 1004 1054
subst 995 996 5 999 1055
mp 1019 1030 1056
intro 1057
mp 343 1012 1058
intro 1059
gen 1060
gen 1061
gen 1062
mp 349 897 1063
intro 1064
= 302 898
imp 1066 80
all 1067
imp 1068 80
imp 1069 80
all 1070
imp 1071 80
* 108 0
+ 17 1073
= 1074 262
imp 1075 80
all 1076
imp 1077 80
spec 1070 0 384
* 17 0
+ 5 1080
+ 0 67
= 1081 1082
spec 1076 1 384
= 1074 1
= 144 1
* 1 17
+ 0 144
= 1 1088
= 1088 1
+ 0 1087
spec 3 1087 384
= 1088 2
* 1 108
= 238 1094
spec 63 17 384
spec 1095 1 1096
refl 1082
law 1098
subst 1093 67 1087 1097 1099
subst 1090 1091 1087 1092 1100
subst 1089 1082 1087 1101 1099
subst 1086 1087 1082 1102 1097
= 1 144
refl 67
law 1105
subst 1104 67 5 384 1106
subst 381 67 1082 1103 1107
= 1074 25
mul0 17
law 1110
refl 1081
law 1112
subst 1109 1080 0 1111 1113
subst 1085 996 5 999 1114
subst 1085 5 1082 1108 1115
mp 1083 1084 1116
intro 1117
mp 1078 1079 1118
intro 1119
mp 1072 384 1120
intro 1121
gen 1122
mp 226 384 1123
intro 1124
dne 1125
intro 1126
gen 1127
gen 1128
mp 332 1065 1129
intro 1130
+ 108 274
+ 1132 405
+ 668 407
= 1133 1134
imp 1135 80
all 1136
imp 1137 80
imp 1138 80
all 1139
imp 1140 80
+ 123 404
+ 1142 808
+ 682 810
= 1143 1144
imp 1145 80
all 1146
imp 1147 80
imp 1148 80
all 1149
imp 1150 80
* 404 17
+ 1132 1152
= 1153 1134
imp 1154 80
all 1155
imp 1156 80
spec 1149 5 384
spec 1155 1 384
= 1153 1
+ 17 287
+ 274 1152
+ 108 1162
= 1163 1
+ 17 288
+ 108 952
= 1166 1
* 1 274
+ 1168 277
+ 668 405
= 1 1170
= 1170 1
+ 277 1168
* 5 404
+ 668 1174
= 1175 1
+ 1168 108
+ 17 1177
+ 1174 1
+ 108 1179
+ 1174 109
= 1180 1181
+ 123 8
+ 5 124
= 1183 1184
all 1185
spec 34 17 384
spec 1186 1168 1187
spec 1182 108 1188
+ 108 1168
+ 17 1190
+ 123 1174
+ 108 1192
= 1193 109
+ 1 123
= 124 1195
spec 15 108 384
spec 1196 1168 1197
refl 1191
law 1199
subst 1194 1190 1177 1198 1200
+ 108 124
= 669 1202
+ 727 1
= 1204 1183
all 1205
spec 23 17 384
spec 1206 108 1207
spec 1203 1168 1208
subst 1176 1191 1178 1201 1209
subst 1176 1178 1169 1189 1210
= 1170 669
* 1 404
= 407 1213
spec 63 274 384
spec 1214 1 1215
refl 279
law 1217
subst 1212 278 1168 1216 1218
subst 1172 1173 1169 1211 1219
subst 1171 279 1169 1220 1218
= 1166 109
= 952 1
= 952 124
refl 288
law 1225
subst 1224 278 1168 1216 1226
subst 1223 1190 1177 1198 1227
refl 1165
law 1229
subst 1222 288 1177 1228 1230
subst 1167 1178 1169 1189 1231
subst 1167 1169 279 1221 1232
= 1163 109
refl 1161
law 1235
subst 1234 287 288 384 1236
subst 1164 1165 279 1233 1237
* 5 274
+ 1239 273
= 1 1163
+ 1239 123
+ 17 1242
* 17 404
+ 1244 1
+ 108 1245
+ 1244 109
= 1246 1247
spec 1186 1239 1187
spec 1248 123 1249
= 1162 1
+ 123 1239
+ 1 274
= 722 1253
spec 15 123 384
spec 1254 1239 1255
= 1162 722
spec 1214 5 1215
refl 287
law 1259
subst 1257 275 1239 1258 1260
subst 1251 1252 1242 1256 1261
subst 1234 287 1242 1262 1236
subst 1164 1243 1240 1250 1263
subst 1241 1161 1240 1264 1236
+ 273 1239
+ 1132 1244
= 1267 1
+ 17 1252
+ 274 1244
+ 108 1270
= 1271 109
refl 1269
law 1273
subst 1272 1252 1242 1256 1274
+ 1132 1
+ 108 722
= 1276 1277
spec 1206 123 1207
spec 1278 1239 1279
subst 1268 1269 1243 1275 1280
subst 1268 1243 1240 1250 1281
= 1153 1276
refl 276
law 1284
subst 1283 275 1239 1258 1285
subst 1160 1266 1240 1282 1286
subst 1160 1240 1161 1265 1287
subst 1160 1161 279 1238 1288
mp 280 1159 1289
intro 1290
mp 1157 1158 1291
intro 1292
mp 1151 384 1293
intro 1294
gen 1295
mp 291 384 1296
intro 1297
dne 1298
mp 1141 384 1299
intro 1300
gen 1301
mp 294 384 1302
intro 1303
dne 1304
intro 1305
gen 1306
gen 1307
gen 1308
gen 1309
mp 329 1131 1310
intro 1311
= 482 499
imp 1313 80
all 1314
imp 1315 80
imp 1316 80
all 1317
imp 1318 80
+ 274 407
= 952 1320
imp 1321 80
all 1322
imp 1323 80
imp 1324 80
all 1325
imp 1326 80
spec 1325 1 384
= 304 302
spec 1314 5 384
* 274 17
+ 123 1331
= 1 1332
refl 302
law 1334
subst 1333 302 304 384 1335
mp 1329 1330 1336
intro 1337
mp 1316 1328 1338
intro 1339
mp 1327 384 1340
intro 1341
gen 1342
mp 307 384 1343
intro 1344
dne 1345
mp 1319 384 1346
intro 1347
gen 1348
mp 310 384 1349
intro 1350
dne 1351
intro 1352
gen 1353
gen 1354
gen 1355
mp 324 1312 1356
intro 1357
+ 123 407
= 793 1359
imp 1360 80
all 1361
imp 1362 80
imp 1363 80
all 1364
imp 1365 80
+ 404 808
+ 274 810
= 1367 1368
imp 1369 80
all 1370
imp 1371 80
imp 1372 80
all 1373
imp 1374 80
= 1162 1359
imp 1376 80
all 1377
imp 1378 80
spec 1373 5 384
spec 1377 1 384
= 1161 1165
+ 1 1162
+ 1 952
= 1383 1384
= 1162 952
imp 1385 1386
* 807 108
+ 404 1388
+ 1 1389
= 1390 13
= 1389 5
imp 1391 1392
all 1393
spec 46 287 384
spec 1394 288 1395
spec 1387 17 1396
= 1 1166
subst 1398 1165 1169 1232 1230
subst 1172 1169 1165 1399 1220
subst 1160 279 1165 1400 384
= 1 1153
subst 1402 276 1240 1287 1285
subst 1164 1240 276 1403 1264
subst 1164 276 1165 1401 1404
mp 1382 1397 1405
mp 289 1381 1406
intro 1407
mp 1379 1380 1408
intro 1409
mp 1375 384 1410
intro 1411
gen 1412
mp 282 384 1413
intro 1414
dne 1415
mp 1366 384 1416
intro 1417
gen 1418
mp 285 384 1419
intro 1420
dne 1421
intro 1422
gen 1423
gen 1424
gen 1425
gen 1426
mp 300 1358 1427
intro 1428
= 303 108
imp 1430 80
all 1431
imp 1432 80
+ 108 142
= 303 1434
imp 1435 80
all 1436
imp 1437 80
= 303 142
imp 1439 80
all 1440
imp 1441 80
= 278 727
imp 1443 80
all 1444
imp 1445 80
= 278 123
imp 1447 80
all 1448
imp 1449 80
imp 1446 1450
imp 776 1451
= 407 18
imp 1453 80
all 1454
imp 1455 80
= 407 17
imp 1457 80
all 1458
imp 1459 80
imp 1456 1460
imp 822 1461
all 1462
spec 259 108 384
spec 1463 17 1464
spec 1452 144 1465
= 144 144
spec 1440 5 384
refl 144
law 1469
mp 1467 1468 1470
intro 1471
mp 1442 1466 1472
= 238 261
spec 1436 1 384
= 301 1
= 1 1434
refl 261
law 1478
subst 1477 261 262 384 1479
+ 0 301
= 1 1481
= 1481 1
+ 0 1094
spec 3 1094 384
= 1481 2
* 1 123
= 303 1487
spec 63 108 384
spec 1488 1 1489
refl 262
law 1491
subst 1486 238 1094 1490 1492
subst 1483 1484 1094 1485 1493
subst 1482 262 1094 1494 1492
subst 1476 1094 262 1495 1490
subst 1476 262 261 1480 1496
mp 1474 1475 1497
intro 1498
mp 1438 1473 1499
mp 1433 384 1500
intro 1501
gen 1502
mp 265 384 1503
intro 1504
dne 1505
mp 242 384 1506
intro 1507
gen 1508
mp 268 384 1509
intro 1510
dne 1511
intro 1512
gen 1513
gen 1514
mp 272 1429 1515
intro 1516
= 238 538
imp 1518 80
all 1519
imp 1520 80
= 303 17
imp 1522 80
all 1523
imp 1524 80
= 303 18
imp 1526 80
all 1527
imp 1528 80
imp 1529 772
imp 1525 1530
= 278 17
imp 1532 80
all 1533
imp 1534 80
= 278 18
imp 1536 80
all 1537
imp 1538 80
imp 1539 776
imp 1535 1540
all 1541
spec 254 17 384
spec 1542 1 1543
spec 1531 5 1544
mp 250 1545 384
spec 15 5 384
spec 467 1 1547
subst 772 8 13 1548 384
mp 1521 1546 1549
intro 1550
intro 1551
gen 1552
gen 1553
gen 1554
mp 260 1517 1555
intro 1556
= 303 333
imp 1558 80
all 1559
= 278 108
imp 1561 80
all 1562
imp 1563 80
+ 987 1
= 1565 123
imp 1566 80
all 1567
imp 1568 80
= 17 0
= 1 108
refl 17
law 1572
subst 1571 17 0 384 1573
spec 83 123 384
subst 822 0 17 1574 1575
intro 1576
= 109 0
imp 1578 80
all 1579
imp 1580 80
spec 236 17 384
+ 0 123
= 669 1583
imp 1584 80
all 1585
imp 1586 80
+ 0 5
= 1204 1588
imp 1589 80
all 1590
imp 1591 80
= 124 0
imp 1593 80
all 1594
imp 1595 80
imp 1592 1596
+ 740 1
= 1598 18
imp 1599 80
all 1600
imp 1601 80
= 722 17
imp 1603 80
all 1604
imp 1605 80
imp 1602 1606
all 1607
spec 162 17 384
spec 1608 0 1609
spec 1597 108 1610
= 1565 1583
imp 1612 80
all 1613
imp 1614 80
= 669 987
imp 1616 80
all 1617
imp 1618 80
+ 274 123
= 683 1620
imp 1621 80
all 1622
imp 1623 80
+ 1620 1
= 1625 5
imp 1626 80
all 1627
imp 1628 80
imp 1629 695
imp 1624 1630
+ 0 108
spec 710 333 711
spec 1631 1632 1633
= 277 333
= 668 1
imp 1636 695
spec 106 277 384
spec 1637 333 1638
= 1 987
spec 1196 17 1197
refl 333
law 1642
subst 1640 333 277 1641 1643
mp 1635 1639 1644
mp 1619 1634 1645
= 124 1583
imp 1647 80
all 1648
imp 1649 80
= 1625 274
imp 1651 80
all 1652
imp 1653 80
imp 726 1629
imp 1654 1655
+ 404 274
+ 1657 1
= 1658 17
imp 1659 80
all 1660
imp 1661 80
= 1658 5
imp 1663 80
all 1664
imp 1665 80
imp 104 1666
imp 1662 1667
all 1668
spec 121 333 384
spec 1669 108 1670
spec 1656 1632 1671
mp 1569 1672 384
= 108 1632
= 123 1
imp 1675 726
spec 106 108 384
spec 1676 1632 1677
= 1 1583
spec 3 108 384
refl 1632
law 1681
subst 1679 1632 108 1680 1682
mp 1674 1678 1683
mp 1650 1673 1684
mp 1615 1646 1685
mp 1587 1611 1686
mp 1581 1582 1687
mp 1570 1577 1688
intro 1689
+ 275 1
= 1691 123
imp 1692 80
all 1693
imp 1694 80
= 1565 275
imp 1696 80
all 1697
imp 1698 80
= 1625 1152
imp 1700 80
all 1701
imp 1702 80
+ 1152 1
= 1704 5
imp 1705 80
all 1706
imp 1707 80
imp 1708 1629
imp 1703 1709
spec 1669 303 1670
spec 1710 108 1711
= 333 303
= 987 1
imp 1714 1629
spec 106 333 384
spec 1715 303 1716
= 1 275
refl 303
law 1719
subst 1718 303 333 384 1720
mp 1713 1717 1721
mp 1699 1712 1722
+ 1331 1
= 1724 123
imp 1725 80
all 1726
imp 1727 80
= 1691 1331
imp 1729 80
all 1730
imp 1731 80
* 404 108
= 1704 1733
imp 1734 80
all 1735
imp 1736 80
+ 1733 1
= 1738 5
imp 1739 80
all 1740
imp 1741 80
imp 1742 1708
imp 1737 1743
+ 1388 1
= 1745 17
imp 1746 80
all 1747
imp 1748 80
= 1745 5
imp 1750 80
all 1751
imp 1752 80
imp 104 1753
imp 1749 1754
all 1755
spec 121 303 384
spec 1756 301 1757
spec 1744 108 1758
= 748 404
imp 1760 80
all 1761
imp 1762 80
= 1704 405
imp 1764 80
all 1765
imp 1766 80
imp 104 1767
imp 1763 1768
+ 807 1
= 1770 807
imp 1771 80
all 1772
imp 1773 80
* 807 17
+ 1775 1
= 1776 808
imp 1777 80
all 1778
imp 1779 80
imp 104 1780
imp 1774 1781
all 1782
v n8
+ 1784 1
= 1785 108
imp 1786 80
all 1787
imp 1788 80
* 1784 17
+ 1790 1
= 1791 144
imp 1792 80
all 1793
imp 1794 80
imp 104 1795
imp 1789 1796
all 1797
all 1798
spec 153 123 384
spec 1799 123 1800
spec 1783 1 1801
spec 1769 5 1802
spec 88 123 384
mp 737 1803 1804
mp 200 1805 628
mp 1732 1759 1806
= 301 108
= 1331 1
imp 1809 1742
spec 106 301 384
spec 1810 108 1811
mp 1808 1812 384
mp 1728 1807 1813
mp 1695 1723 1814
mp 1569 1690 1815
mp 1564 384 1816
intro 1817
= 407 123
imp 1819 80
all 1820
imp 1821 80
spec 1820 1 384
= 499 987
+ 1 405
= 1825 1195
= 405 123
imp 1826 1827
+ 1 1775
= 1829 13
= 1775 5
imp 1830 1831
all 1832
spec 46 278 384
spec 1833 108 1834
spec 1828 123 1835
= 793 1
+ 1331 278
+ 1733 405
= 1839 1
* 274 25
* 404 131
= 1842 1
= 1842 407
refl 1841
law 1845
subst 1844 25 5 384 1846
subst 1843 275 987 384 1847
= 1 1842
* 404 109
+ 1733 407
= 1850 1851
* 807 8
+ 808 810
= 1853 1854
all 1855
spec 71 274 384
spec 1856 17 1857
spec 1852 1 1858
subst 1849 1841 1838 1859 1846
subst 1840 1841 987 1848 1860
= 793 1825
= 1 1733
refl 1331
law 1864
subst 1863 1331 123 384 1865
refl 499
law 1867
subst 1862 123 1331 1866 1868
subst 1837 1838 987 1861 1869
mp 1824 1836 1870
mp 1561 1823 1871
intro 1872
mp 1822 384 1873
intro 1874
gen 1875
mp 103 384 1876
intro 1877
dne 1878
mp 1564 384 1879
intro 1880
mp 196 1818 1881
intro 1882
dne 1883
mp 1564 384 1884
intro 1885
gen 1886
mp 1560 384 1887
intro 1888
dne 1889
mp 1525 384 1890
intro 1891
gen 1892
mp 241 384 1893
intro 1894
dne 1895
intro 1896
intro 1897
gen 1898
gen 1899
gen 1900
mp 255 1557 1901
intro 1902
spec 210 1 384
spec 209 0 1904
mp 235 1905 384
spec 93 1 384
mp 93 1906 1907
intro 1908
gen 1909
mp 237 1903 1910
intro 1911
+ 144 1
= 1913 17
imp 1914 80
all 1915
imp 1916 80
= 109 144
imp 1918 80
all 1919
imp 1920 80
= 124 142
imp 1922 80
all 1923
imp 1924 80
= 143 5
imp 1926 80
all 1927
imp 1928 80
imp 1929 443
imp 1925 1930
imp 104 726
imp 1606 1932
all 1933
spec 121 17 384
spec 1934 67 1935
spec 1931 5 1936
= 124 301
imp 1938 80
all 1939
imp 1940 80
imp 216 1941
spec 222 17 384
spec 1942 1 1943
= 0 1
imp 1945 80
imp 1946 216
imp 93 1947
spec 206 0 384
spec 1948 1 1949
mp 93 1950 1907
refl 0
law 1952
subst 187 0 1 384 1953
mp 187 384 1954
intro 1955
mp 1946 1951 1956
mp 216 1944 1957
mp 1921 1937 1958
imp 1086 1929
spec 106 67 384
spec 1960 5 1961
mp 224 1962 384
mp 1917 1959 1963
intro 1964
= 5 0
= 144 238
subst 1967 1 0 384 1106
subst 1086 1080 0 1111 1968
subst 381 67 0 1969 1107
mp 1966 384 1970
intro 1971
mp 188 1965 1972
mp 113 384 1973
intro 1974
gen 1975
mp 226 384 1976
intro 1977
dne 1978
intro 1979
intro 1980
gen 1981
gen 1982
mp 231 1912 1983
intro 1984
* 17 51
+ 1986 1
= 1987 66
imp 1988 80
all 1989
imp 1990 80
= 25 1986
imp 1992 80
all 1993
imp 1994 80
* 108 51
= 109 1996
imp 1997 80
all 1998
imp 1999 80
+ 1996 1
= 2001 5
imp 2002 80
all 2003
imp 2004 80
imp 2005 117
imp 2000 2006
* 5 51
spec 661 2008 662
spec 2007 56 2009
= 5 2008
spec 630 2008 631
= 1 1986
spec 53 5 384
refl 2008
law 2015
subst 2013 2008 5 2014 2016
mp 2011 2012 2017
mp 1995 2010 2018
= 25 17
imp 2020 80
all 2021
imp 2022 80
= 2001 144
imp 2024 80
all 2025
imp 2026 80
imp 216 2027
imp 717 2028
= 143 301
imp 2030 80
all 2031
imp 2032 80
imp 104 2033
imp 721 2034
all 2035
= 722 108
imp 2037 80
all 2038
imp 2039 80
= 1724 144
imp 2041 80
all 2042
imp 2043 80
imp 104 2044
imp 2040 2045
all 2046
all 2047
spec 153 5 384
spec 2048 5 2049
spec 2036 51 2050
spec 2029 1 2051
spec 88 5 384
mp 2023 2052 2053
mp 216 2054 384
mp 1991 2019 2055
intro 2056
gen 2057
gen 2058
mp 223 1985 2059
intro 2060
spec 462 1 463
spec 544 5 2062
imp 381 80
imp 2064 447
imp 117 2065
spec 206 5 384
spec 2066 1 2067
mp 104 2068 384
mp 183 2069 384
mp 182 2063 2070
mp 200 2071 384
mp 568 569 2072
intro 2073
dne 2074
intro 2075
intro 2076
gen 2077
gen 2078
mp 211 2061 2079
intro 2080
spec 194 1 384
mp 188 2082 384
= 451 108
imp 2084 80
all 2085
imp 2086 80
spec 2085 1 384
+ 450 5
= 2089 1
= 1 129
refl 131
law 2092
subst 2091 131 17 384 2093
subst 1571 17 131 2094 1573
= 2089 124
= 1 17
refl 5
law 2098
subst 2097 5 189 384 2099
+ 51 469
+ 108 189
+ 123 6
= 1 2103
= 2103 1
+ 108 212
+ 51 5
+ 123 2107
= 2108 1
+ 51 109
+ 51 727
= 2111 212
spec 1196 1 1197
refl 2110
law 2114
subst 2112 109 469 2113 2115
+ 123 212
+ 51 124
= 2117 2118
+ 274 8
+ 5 722
= 2120 2121
all 2122
spec 34 108 384
spec 2123 51 2124
spec 2119 1 2125
subst 2109 2110 2101 2116 2126
= 2103 124
= 6 1
+ 1 51
spec 15 1 384
spec 14 51 2131
+ 5 51
= 1 2133
= 2133 1
+ 1 0
s 2136
s 996
= 2138 189
add0 1
law 2140
refl 2137
law 2142
subst 2139 2136 1 2141 2143
addS 1 0
law 2145
subst 2135 2137 189 2144 2146
refl 2130
law 2148
subst 2134 2130 189 2147 2149
subst 2129 2130 212 2132 2150
refl 2102
law 2152
subst 2128 189 212 2151 2153
subst 2105 2106 2101 2127 2154
subst 2104 2102 2101 2155 2153
+ 51 108
+ 2157 1
+ 51 123
+ 2159 5
= 2160 1
+ 2159 1
= 2162 2118
+ 2107 1
+ 51 8
= 2164 2165
all 2166
spec 23 51 384
spec 2167 108 2168
spec 2163 1 2169
subst 2161 2110 2101 2116 2170
= 2089 13
= 450 1
+ 108 51
spec 1196 51 1197
+ 123 51
= 1 2176
= 2176 1
s 869
s 1031
= 2180 189
add0 108
law 2182
refl 2179
law 2184
subst 2181 869 108 2183 2185
addS 108 0
law 2187
subst 2178 2179 395 2186 2188
refl 2174
law 2190
subst 2177 2174 395 2189 2191
subst 2173 2174 2157 2175 2192
refl 396
law 2194
subst 2172 395 2157 2193 2195
subst 2090 2158 2101 2171 2196
subst 2090 2101 2102 2156 2197
subst 2096 189 5 2100 2198
subst 2090 131 17 2095 2199
mp 539 2088 2200
intro 2201
mp 2087 384 2202
intro 2203
gen 2204
mp 192 2083 2205
intro 2206
dne 2207
mp 542 384 2208
intro 2209
= 108 109
subst 2211 0 1 872 880
subst 862 25 5 384 2212
mp 37 384 2213
intro 2214
dne 2215
mp 542 384 2216
intro 2217
mp 188 2210 2218
intro 2219
dne 2220
mp 542 384 2221
intro 2222
gen 2223
mp 103 384 2224
intro 2225
dne 2226
intro 2227
intro 2228
gen 2229
gen 2230
mp 207 2081 2231
intro 2232
imp 182 80
= 8 164
imp 2235 80
all 2236
imp 2237 80
imp 2234 2238
all 2239
imp 202 2240
all 2241
imp 93 80
imp 2243 235
all 2244
ind 202
mp 93 384 1907
intro 2247
dne 2248
intro 2249
gen 2250
mp 2245 2246 2251
= 25 395
imp 2253 80
all 2254
imp 2255 80
= 8 450
imp 2257 80
all 2258
imp 2259 80
spec 171 1 384
spec 170 17 2261
imp 443 80
= 8 123
imp 2264 80
all 2265
imp 2266 80
imp 2263 2267
spec 2268 1 384
= 451 6
imp 2270 80
all 2271
imp 2272 80
imp 443 2273
spec 171 17 384
spec 2274 1 2275
mp 117 2276 384
subst 459 189 5 2100 2277
mp 542 384 2278
intro 2279
mp 604 2269 2280
mp 380 2262 2281
subst 2260 189 5 2100 2282
mp 2256 384 2283
intro 2284
gen 2285
mp 192 2083 2286
intro 2287
dne 2288
mp 2238 384 2289
intro 2290
= 8 395
imp 2292 80
all 2293
imp 2294 80
spec 93 6 384
subst 2295 0 1 872 2296
mp 2238 384 2297
intro 2298
mp 188 2291 2299
intro 2300
dne 2301
intro 2302
gen 2303
intro 2304
gen 2305
mp 2242 2252 2306
mp 203 2233 2307
intro 2308
= 189 0
imp 2310 80
= 6 189
imp 2312 80
all 2313
imp 2314 80
imp 2311 2315
imp 194 2316
all 2317
= 0 0
imp 2319 80
= 0 189
imp 2321 80
all 2322
imp 2323 80
imp 2320 2324
ind 194
mp 2319 384 1953
intro 2327
dne 2328
intro 2329
mp 2325 2326 2330
= 189 189
spec 2313 1 384
refl 189
law 2334
mp 2332 2333 2335
intro 2336
intro 2337
intro 2338
gen 2339
mp 2318 2331 2340
mp 195 2309 2341
intro 2342
mp 182 2063 384
spec 106 1 384
spec 105 5 2345
subst 2097 5 1 384 2099
mp 621 2346 2347
mp 200 2344 2348
mp 568 569 2349
intro 2350
intro 2351
gen 2352
gen 2353
mp 186 2343 2354
intro 2355
nz 1
law 2357
+ 5 189
= 2359 996
+ 1 6
= 2361 2136
= 6 0
imp 2362 2363
+ 1 164
= 2365 13
= 164 5
imp 2366 2367
all 2368
spec 46 189 384
spec 2369 0 2370
spec 2364 5 2371
+ 17 6
= 2373 1
+ 164 5
= 2375 1
subst 2376 5 996 1002 384
+ 51 13
= 1 2375
+ 51 17
+ 2380 5
= 2381 1
+ 51 18
= 2383 212
refl 2165
law 2385
subst 2384 8 13 1548 2386
+ 2380 1
+ 51 25
= 2388 2389
spec 2167 5 2168
spec 2390 1 2391
subst 2382 2165 2378 2387 2392
= 2375 13
= 164 1
spec 467 51 1547
+ 17 51
= 1 2397
= 2397 1
s 868
= 2400 189
refl 2138
law 2402
subst 2401 996 5 999 2403
addS 5 0
law 2405
subst 2399 2138 6 2404 2406
refl 2133
law 2408
subst 2398 2133 6 2407 2409
subst 2395 2133 2107 2396 2410
refl 7
law 2412
subst 2394 6 2107 2411 2413
subst 2376 2164 2378 2393 2414
subst 2379 7 2378 2415 2413
+ 5 212
+ 17 2107
= 2418 1
+ 17 212
= 2420 2389
+ 108 8
+ 5 109
= 2422 2423
all 2424
spec 34 5 384
spec 2425 51 2426
spec 2421 1 2427
subst 2419 2165 2378 2387 2428
= 2373 25
refl 2359
law 2431
subst 2430 189 212 2151 2432
subst 2374 2417 2378 2429 2433
subst 2374 2378 7 2416 2434
subst 2374 7 996 2377 2435
mp 2360 2372 2436
mp 2310 2358 2437
mp 80 384 2438
intro 2439
gen 2440
mp 175 384 2441
intro 2442
dne 2443
intro 2444
gen 2445
mp 178 2356 2446
intro 2447
= 396 164
imp 2449 80
all 2450
imp 2451 80
spec 2450 1 384
+ 395 5
= 2454 189
subst 2097 5 25 848 2099
= 2454 1
+ 51 42
s 25
s 131
= 1 2460
= 2460 1
+ 42 51
+ 367 51
= 2464 1
+ 1 2380
= 2417 2165
spec 34 1 384
spec 33 51 2468
spec 2467 17 2469
+ 1 2397
+ 5 2174
= 2472 8
spec 470 51 471
refl 2471
law 2475
subst 2473 2397 2380 2474 2476
= 570 2423
spec 23 1 384
spec 22 17 2479
spec 2478 51 2480
subst 2465 2471 2466 2477 2481
subst 2465 2466 2458 2470 2482
s 42
= 1 2464
+ 42 0
s 2486
+ 367 0
s 2488
= 2489 189
add0 42
law 2491
refl 2487
law 2493
subst 2490 2486 42 2492 2494
addS 42 0
law 2496
subst 2465 2487 2484 2495 2497
refl 2463
law 2499
subst 2485 2463 2484 2498 2500
= 2460 189
refl 2459
law 2503
subst 2502 25 42 472 2504
subst 2462 2484 2463 2501 2505
subst 2462 2463 2458 2483 2506
subst 2461 2459 2458 2507 2504
+ 2157 5
= 2509 1
+ 51 131
= 2511 212
refl 2389
law 2513
subst 2512 25 42 472 2514
= 2158 2110
spec 2167 17 2168
spec 2516 1 2517
subst 2510 2389 2458 2515 2518
= 2454 13
= 395 1
= 1 2174
= 2174 1
= 2179 189
refl 2400
law 2525
subst 2524 868 17 879 2526
addS 17 0
law 2528
subst 2523 2400 164 2527 2529
refl 2397
law 2531
subst 2522 2397 164 2530 2532
subst 2521 2397 2380 2474 2533
refl 165
law 2535
subst 2520 164 2380 2534 2536
subst 2457 2388 2458 2519 2537
subst 2457 2458 2459 2508 2538
subst 2455 25 5 2456 2539
mp 166 2453 2540
intro 2541
mp 2452 384 2542
intro 2543
gen 2544
mp 103 384 2545
intro 2546
dne 2547
intro 2548
gen 2549
gen 2550
mp 172 2448 2551
intro 2552
spec 126 1 384
+ 109 5
= 2555 18
= 1204 109
= 727 108
imp 2557 2558
= 739 8
= 738 5
imp 2560 2561
all 2562
spec 40 109 384
spec 2563 17 2564
spec 2559 5 2565
+ 727 17
= 2567 1
+ 1 367
+ 129 5
= 1 2570
= 2570 1
+ 273 5
= 2573 1
+ 5 469
spec 2425 1 2426
spec 32 108 2576
+ 17 727
= 2578 25
refl 2423
law 2580
subst 2579 109 469 2113 2581
+ 17 124
= 579 2583
= 155 2422
all 2585
spec 23 5 384
spec 2586 108 2587
spec 2584 1 2588
subst 2574 2423 2575 2582 2589
subst 2574 2575 2569 2577 2590
= 2570 13
spec 1196 5 1197
refl 155
law 2594
subst 2592 131 367 2593 2595
subst 2572 570 2569 2591 2596
subst 2571 155 2569 2597 2595
+ 469 5
+ 397 17
= 2600 1
+ 1 131
+ 5 129
= 2603 8
refl 2602
law 2605
subst 2604 131 367 2593 2606
+ 397 1
= 2608 1184
spec 22 108 2479
spec 2609 5 2610
subst 2601 2602 2569 2607 2611
= 2567 42
refl 2555
law 2614
subst 2613 109 469 2113 2615
subst 2568 2599 2569 2612 2616
subst 2568 2569 155 2598 2617
subst 2568 155 18 384 2618
mp 2556 2566 2619
mp 110 2554 2620
intro 2621
mp 128 384 2622
intro 2623
gen 2624
mp 158 384 2625
intro 2626
dne 2627
intro 2628
gen 2629
gen 2630
gen 2631
mp 163 2553 2632
intro 2633
* 274 108
+ 2635 1
= 2636 142
imp 2637 80
all 2638
imp 2639 80
* 404 123
+ 2641 1
= 2642 2635
imp 2643 80
all 2644
imp 2645 80
* 5 108
+ 2647 303
+ 2635 2648
= 2649 142
spec 2644 2648 384
* 17 123
+ 2652 61
+ 2641 2653
= 2654 1094
= 1 274
= 1 753
refl 740
law 2658
subst 2657 740 123 384 2659
refl 123
law 2661
subst 2656 123 740 2660 2662
* 753 5
+ 2652 2664
+ 2641 2665
* 753 1
= 2666 2667
= 1 727
refl 109
law 2670
subst 2669 109 17 384 2671
subst 1571 17 109 2672 1573
= 2666 1
* 108 274
+ 2647 2675
+ 1168 2676
+ 61 2677
* 740 109
* 753 727
= 1 2680
= 2680 1
* 416 469
+ 17 404
* 2684 397
= 2685 1
+ 61 2647
+ 1168 2675
+ 2687 2688
* 5 17
+ 2690 2652
* 123 404
+ 1174 2692
+ 2691 2693
= 2694 1
+ 2647 2688
+ 61 2696
+ 2652 2693
+ 2690 2698
+ 2690 1
= 2699 2700
+ 2652 1179
+ 2652 1
+ 1174 2703
= 2702 2704
+ 2675 8
+ 2675 1
+ 5 2707
= 2706 2708
all 2709
spec 34 2647 384
spec 2710 1168 2711
spec 2705 2675 2712
refl 2697
law 2714
subst 2701 2696 2677 2713 2715
+ 2691 1
+ 2690 2703
= 2717 2718
* 17 108
+ 2720 5
+ 2721 1
+ 2720 8
= 2722 2723
all 2724
spec 23 61 384
spec 2725 2647 2726
spec 2719 2688 2727
subst 2695 2697 2678 2716 2728
* 5 469
* 274 469
+ 2730 2731
* 17 397
* 404 397
+ 2733 2734
= 2735 1
+ 2687 2731
+ 2691 2734
= 2738 2717
= 2734 1
+ 278 2635
+ 405 2641
= 2742 1
+ 1168 2635
+ 1174 2641
= 2745 1179
spec 1214 108 1215
refl 2744
law 2748
subst 2746 2635 2675 2747 2749
+ 1 2641
= 2742 2751
refl 2741
law 2753
subst 2752 278 1168 1216 2754
subst 2743 2744 2688 2750 2755
* 404 8
+ 405 407
= 2757 2758
spec 1856 1 1857
spec 2759 108 2760
subst 2740 2741 2688 2756 2761
refl 2737
law 2763
subst 2739 2731 2688 2762 2764
+ 1 2734
= 2735 2766
= 2733 1
+ 56 2647
+ 66 2652
+ 1 2652
= 2770 2771
= 67 1087
spec 63 5 384
spec 2773 1 2774
refl 2769
law 2776
subst 2772 56 61 2775 2777
* 108 8
+ 144 238
= 2779 2780
all 2781
spec 71 5 384
spec 2782 1 2783
spec 69 108 2784
subst 2768 2769 2687 2778 2785
refl 2732
law 2787
subst 2767 2730 2687 2786 2788
subst 2736 2737 2689 2765 2789
* 2684 1
+ 67 407
= 2791 2792
* 131 1
+ 238 56
= 2794 2795
all 2796
spec 77 5 384
spec 2797 274 2798
spec 2793 469 2799
subst 2686 2732 2689 2790 2800
subst 2686 2689 2678 2729 2801
* 416 109
* 2684 727
= 2804 2791
refl 2803
law 2806
subst 2805 109 469 2113 2807
* 1 727
= 2680 2809
+ 1 404
= 748 2811
spec 15 274 384
spec 2812 5 2813
refl 2679
law 2815
subst 2810 740 416 2814 2816
subst 2682 2803 2683 2808 2817
subst 2682 2683 2678 2802 2818
subst 2681 2679 2678 2819 2816
+ 1168 2647
+ 61 2821
+ 2675 2822
+ 1174 2652
+ 2690 2824
+ 2692 2825
= 2826 1
+ 2675 2821
+ 61 2828
+ 2692 2824
+ 2690 2830
= 2831 2700
= 2830 1
+ 2675 2647
+ 1168 2834
+ 2692 2652
+ 1174 2836
= 2837 1179
+ 2692 1
+ 1 2692
= 2839 2840
spec 15 2675 384
spec 2841 2647 2842
refl 2835
law 2844
subst 2838 2834 2676 2843 2845
+ 2692 1179
+ 1174 2839
= 2847 2848
* 274 807
+ 2850 8
+ 2850 1
+ 5 2852
= 2851 2853
all 2854
spec 34 2675 384
spec 2855 1168 2856
spec 2849 2647 2857
subst 2833 2835 2677 2846 2858
refl 2829
law 2860
subst 2832 2828 2677 2859 2861
+ 2692 2700
+ 2690 2839
= 2863 2864
spec 2855 61 2856
spec 2865 2821 2866
subst 2827 2829 2678 2862 2867
* 740 1
+ 2647 2869
+ 2675 2870
+ 2692 2665
= 2872 2839
= 2665 1
+ 61 1168
+ 2647 2875
+ 2690 1174
+ 2652 2877
= 2878 1
+ 2647 1168
+ 61 2880
+ 2652 1174
+ 2690 2882
= 2883 2700
= 2703 2771
spec 15 2647 384
spec 2885 1168 2886
refl 2881
law 2888
subst 2884 2880 2821 2887 2889
+ 2652 2700
= 2891 2718
spec 2710 61 2711
spec 2892 1168 2893
subst 2879 2881 2822 2890 2894
= 2665 2703
= 2664 1
* 416 1
* 2684 5
= 2899 1
+ 56 278
+ 66 405
= 2902 1
+ 61 278
+ 2690 405
= 2905 2700
refl 2904
law 2907
subst 2906 278 1168 1216 2908
= 2902 1825
refl 2901
law 2911
subst 2910 56 61 2775 2912
subst 2903 2904 2875 2909 2913
spec 2793 1 2799
subst 2900 2901 2875 2914 2915
= 2664 61
refl 2869
law 2918
subst 2917 740 416 2814 2919
subst 2897 2898 2875 2916 2920
refl 2870
law 2922
subst 2896 2869 2875 2921 2923
subst 2874 2876 2822 2895 2924
refl 2871
law 2926
subst 2873 2870 2822 2925 2927
+ 1 2665
= 2666 2929
+ 2635 2870
refl 2931
law 2932
subst 2930 2635 2675 2747 2933
subst 2674 2871 2823 2928 2934
subst 2674 2823 2678 2868 2935
subst 2674 2678 2679 2820 2936
subst 2668 109 17 2673 2937
subst 2655 740 123 2663 2938
mp 2650 2651 2939
intro 2940
mp 2646 384 2941
intro 2942
gen 2943
mp 112 384 2944
intro 2945
dne 2946
mp 2640 384 2947
intro 2948
gen 2949
mp 127 384 2950
intro 2951
dne 2952
intro 2953
intro 2954
gen 2955
gen 2956
gen 2957
gen 2958
mp 154 2634 2959
intro 2960
+ 274 108
+ 2962 1
= 2963 129
imp 2964 80
all 2965
imp 2966 80
+ 404 123
+ 2968 1
= 2969 2962
imp 2970 80
all 2971
imp 2972 80
+ 2962 8
= 2974 129
spec 2971 8 384
+ 2968 18
= 2977 469
= 2977 754
= 2977 1
+ 5 1132
+ 1 2981
+ 740 109
+ 753 727
= 1 2984
= 2984 1
+ 416 469
+ 2684 397
= 2988 1
+ 1 1132
+ 5 2990
spec 32 1132 2576
+ 274 469
+ 5 2993
+ 404 397
+ 17 2995
= 2996 25
= 2995 1
+ 1 2962
+ 5 2968
= 3000 8
spec 2812 108 2813
refl 2999
law 3003
subst 3001 2962 1132 3002 3004
+ 404 8
+ 5 748
= 3006 3007
+ 807 8
+ 5 1770
= 3009 3010
all 3011
spec 34 274 384
spec 3012 1 3013
spec 3008 108 3014
subst 2998 2999 2990 3005 3015
refl 2994
law 3017
subst 2997 2993 2990 3016 3018
+ 2684 1
+ 17 748
= 3020 3021
spec 2586 274 2587
spec 3022 469 3023
subst 2989 2994 2991 3019 3024
subst 2989 2991 2982 2992 3025
+ 416 109
+ 2684 727
= 3028 3020
refl 3027
law 3030
subst 3029 109 469 2113 3031
+ 1 727
= 2984 3033
refl 2983
law 3035
subst 3034 740 416 2814 3036
subst 2986 3027 2987 3032 3037
subst 2986 2987 2982 3026 3038
subst 2985 2983 2982 3039 3036
+ 1132 13
+ 1142 538
= 3042 1
+ 1 416
+ 108 3044
+ 5 2684
+ 123 3046
= 3047 1
+ 108 416
+ 1 3049
+ 123 2684
+ 5 3051
= 3052 8
+ 123 25
= 3054 2583
spec 2123 5 2124
spec 3055 274 3056
refl 3050
law 3058
subst 3053 3049 2981 3057 3059
spec 2123 1 2124
spec 1185 416 3061
subst 3048 3050 2982 3060 3062
+ 274 13
+ 108 3064
+ 404 538
+ 123 3066
= 3067 124
= 3066 1
+ 1 740
+ 5 753
= 3071 8
refl 3070
law 3073
subst 3072 740 416 2814 3074
spec 3008 5 3014
subst 3069 3070 3044 3075 3076
refl 3065
law 3078
subst 3068 3064 3044 3077 3079
+ 1142 1
+ 123 748
= 3081 3082
= 1598 2120
all 3084
spec 23 108 384
spec 3085 274 3086
spec 3083 13 3087
subst 3043 3065 3045 3080 3088
subst 3043 3045 2982 3063 3089
+ 1132 8
+ 1142 18
= 3092 3081
refl 3091
law 3094
subst 3093 8 13 1548 3095
+ 1 18
= 2977 3097
refl 2974
law 3099
subst 3098 2962 1132 3002 3100
subst 2980 3091 3041 3096 3101
subst 2980 3041 2982 3090 3102
subst 2980 2982 2983 3040 3103
subst 2979 109 17 2673 3104
subst 2978 740 123 2663 3105
mp 2975 2976 3106
intro 3107
mp 2973 384 3108
intro 3109
gen 3110
mp 112 384 3111
intro 3112
dne 3113
mp 2967 384 3114
intro 3115
gen 3116
mp 127 384 3117
intro 3118
dne 3119
intro 3120
intro 3121
gen 3122
gen 3123
gen 3124
gen 3125
mp 141 2961 3126
intro 3127
= 1183 17
spec 2038 8 384
+ 274 18
= 3131 1
= 3131 13
= 1 123
= 1 738
refl 727
law 3136
subst 3135 727 108 384 3137
refl 108
law 3139
subst 3134 108 727 3138 3140
+ 1 397
+ 738 5
= 1 3143
= 3143 1
+ 591 5
= 3146 1
+ 5 1195
spec 32 123 2576
+ 17 740
= 3150 25
spec 1254 1 1255
refl 1184
law 3153
subst 3151 124 1195 3152 3154
+ 17 722
= 592 3156
spec 2586 123 2587
spec 3157 1 3158
subst 3147 1184 3148 3155 3159
subst 3147 3148 3142 3149 3160
= 3143 13
spec 1254 5 1255
refl 1204
law 3164
subst 3162 727 397 3163 3165
subst 3145 2608 3142 3161 3166
subst 3144 1204 3142 3167 3165
+ 123 13
+ 274 538
= 3170 1
+ 5 738
= 3172 8
refl 3033
law 3174
subst 3173 727 397 3163 3175
all 3008
spec 34 123 384
spec 3177 1 3178
spec 2122 5 3179
subst 3171 3033 3142 3176 3180
= 3131 722
refl 1183
law 3183
subst 3182 8 13 1548 3184
subst 3132 3169 3142 3181 3185
subst 3132 3142 1204 3168 3186
subst 3133 727 108 3141 3187
subst 3132 109 17 2673 3188
mp 3129 3130 3189
intro 3190
mp 2040 384 3191
intro 3192
gen 3193
mp 112 384 3194
intro 3195
dne 3196
mp 658 384 3197
intro 3198
gen 3199
mp 112 384 3200
intro 3201
dne 3202
intro 3203
intro 3204
gen 3205
gen 3206
gen 3207
mp 122 3128 3208
intro 3209
= 996 1
spec 102 0 384
= 868 1
subst 3213 5 1 384 999
mp 3211 3212 3214
intro 3215
intro 3216
gen 3217
gen 3218
mp 107 3210 3219
intro 3220
= 2130 189
spec 96 51 384
= 1 6
subst 3224 189 212 2151 2335
subst 2135 212 189 3225 2132
mp 3222 3223 3226
intro 3227
gen 3228
mp 99 3221 3229
intro 3230
spec 91 1 384
spec 3 1 384
mp 3 3232 3233
intro 3234
gen 3235
mp 94 3231 3236
intro 3237
= 2136 1
spec 86 0 384
mp 3239 3240 2141
intro 3241
gen 3242
mp 89 3238 3243
intro 3244
* 1 0
= 3246 0
spec 81 0 384
mul0 1
law 3249
mp 3247 3248 3250
intro 3251
gen 3252
mp 84 3245 3253
intro 3254
* 333 5
= 3256 1
* 1 18
* 5 333
= 3259 1
+ 1087 61
+ 2647 2690
= 3262 1
+ 67 61
+ 144 2690
= 3265 1913
spec 63 1 384
spec 62 5 3267
refl 3264
law 3269
subst 3266 61 56 3268 3270
+ 1 2690
= 3262 3272
spec 62 17 3267
refl 3261
law 3275
subst 3273 1087 67 3274 3276
subst 3263 3264 74 3271 3277
* 5 109
+ 2647 56
= 3279 3280
spec 71 1 384
spec 70 17 3282
spec 3281 5 3283
subst 3260 3261 74 3278 3284
* 333 1
* 1 333
= 3286 3287
spec 63 18 384
spec 3288 1 3289
subst 3257 3258 74 3285 3290
gen 3291
gen 3292
gen 3293
mp 78 3255 3294
intro 3295
* 17 2359
* 17 189
+ 66 3298
= 3297 3299
imp 69 3300
all 3301
* 5 2136
* 5 0
+ 56 3304
= 3303 3305
ind 69
* 17 996
= 3308 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 3312 3313
= 1 1080
mul0 5
law 3316
refl 3304
law 3318
subst 3315 3304 0 3317 3319
refl 3311
law 3321
subst 3314 0 3304 3320 3322
= 1 3312
add0 56
law 3325
subst 3324 3311 56 3326 3322
subst 3310 3311 3305 3323 3327
= 3308 67
refl 3303
law 3330
subst 3329 2136 1 2141 3331
subst 3309 56 3305 3328 3332
mp 3306 3307 3333
* 108 2373
= 3335 1
* 17 9
s 18
* 108 3338
= 3339 1
+ 65 17
* 108 18
+ 3342 108
= 3343 1
+ 68 17
* 108 17
+ 3346 144
+ 3347 108
= 3348 1
+ 67 17
+ 66 3350
+ 144 108
+ 3346 3352
+ 3346 1
= 3353 3354
* 108 6
= 1 3356
mulS 17 1
law 3358
refl 3298
law 3360
subst 3357 3298 3350 3359 3361
refl 3351
law 3363
subst 3355 3350 3298 3362 3364
+ 3347 1
+ 3346 1913
= 3366 3367
* 123 108
+ 3369 5
+ 3370 1
+ 3369 8
= 3371 3372
all 3373
spec 23 66 384
spec 3374 67 3375
spec 3368 17 3376
subst 3349 3351 3299 3365 3377
= 3343 469
refl 3341
law 3380
subst 3379 65 68 384 3381
subst 3344 3345 3299 3378 3382
mulS 17 8
law 3384
subst 3340 3341 3299 3383 3385
= 3335 238
addS 5 1
law 3388
refl 3297
law 3390
subst 3387 2359 9 3389 3391
subst 3336 3337 3299 3386 3392
intro 3393
gen 3394
mp 3302 3334 3395
gen 3396
gen 3397
mp 72 3296 3398
intro 3399
* 5 189
* 189 5
= 3401 3402
imp 62 3403
all 3404
= 3246 48
ind 62
= 3304 1
* 0 5
= 1 3409
spec 49 1 384
refl 48
law 3412
subst 3410 48 0 3411 3413
subst 3408 0 48 3414 3250
mp 3406 3407 3415
* 17 6
= 3417 1
+ 56 5
+ 66 17
= 3420 1
+ 61 5
* 6 17
= 1 3423
spec 59 1 384
spec 58 5 3425
refl 3402
law 3427
subst 3424 3402 3422 3426 3428
= 3420 42
refl 3419
law 3431
subst 3430 56 61 384 3432
subst 3421 3422 3402 3429 3433
mulS 5 1
law 3435
subst 3418 3419 3402 3434 3436
intro 3437
gen 3438
mp 3405 3416 3439
gen 3440
mp 64 3400 3441
intro 3442
* 6 189
+ 3401 189
= 3444 3445
imp 58 3446
all 3447
* 189 0
+ 3246 0
= 3449 3450
ind 58
* 6 0
= 3453 1
+ 3304 0
= 1 3455
add0 3246
law 3457
refl 3450
law 3459
subst 3456 3450 3246 3458 3460
= 1 3304
refl 3246
law 3463
subst 3462 3246 0 3250 3464
subst 1945 3246 3450 3461 3465
mul0 189
law 3467
subst 3454 0 3450 3466 3468
mp 3451 3452 3469
* 164 6
= 3471 1
+ 55 6
* 164 5
+ 3474 164
= 3475 1
+ 57 6
+ 66 5
+ 3478 164
= 3479 1
+ 57 5
s 3481
+ 3478 17
s 3483
= 3484 1
+ 3419 1
s 3486
+ 3420 5
s 3488
= 3489 1
+ 3419 189
+ 3420 6
= 3492 2361
= 1 3417
refl 3401
law 3495
subst 3494 3401 3419 3436 3496
refl 3491
law 3498
subst 3493 3419 3401 3497 3499
= 1 3492
addS 3419 1
law 3502
subst 3501 3491 3487 3503 3499
subst 3490 3491 3445 3500 3504
= 3484 189
+ 3478 1
+ 3313 5
= 3507 3508
+ 3346 5
+ 3510 1
+ 3354 5
= 3511 3512
all 3513
spec 29 56 384
spec 3514 1 3515
spec 3509 5 3516
refl 3482
law 3518
subst 3506 3481 3486 3517 3519
subst 3485 3487 3445 3505 3520
addS 57 5
law 3522
subst 3480 3482 3445 3521 3523
= 3475 2365
refl 3473
law 3526
subst 3525 55 57 384 3527
subst 3476 3477 3445 3524 3528
mulS 6 1
law 3530
subst 3472 3473 3445 3529 3531
intro 3532
gen 3533
mp 3448 3470 3534
gen 3535
mp 60 3443 3536
intro 3537
= 2008 1
+ 3246 1
+ 3304 5
= 3541 1
= 3541 13
refl 3540
law 3544
subst 3543 3246 0 3250 3545
subst 3542 2 1 3233 3546
mulS 1 0
law 3548
subst 3539 3540 1 3547 3549
gen 3550
mp 54 3538 3551
intro 3552
* 0 189
= 3554 0
imp 49 3555
all 3556
* 0 0
= 3558 0
ind 49
mul0 0
law 3561
mp 3559 3560 3562
* 0 6
= 3564 1
+ 48 0
+ 3409 0
= 3567 1
add0 48
law 3569
subst 3568 48 0 384 3570
mulS 0 1
law 3572
subst 3565 3566 0 3571 3573
intro 3574
gen 3575
mp 3557 3563 3576
mp 50 3553 3577
intro 3578
= 109 25
= 108 17
imp 3580 3581
= 124 8
= 123 5
imp 3583 3584
all 3585
spec 40 17 384
spec 3586 5 3587
spec 3582 1 3588
= 367 1
spec 14 5 2131
subst 3590 13 8 3591 384
subst 855 42 8 3592 472
mp 36 3589 3593
intro 3594
gen 3595
gen 3596
gen 3597
mp 47 3579 3598
intro 3599
+ 17 189
= 3601 2359
imp 3602 37
imp 38 3603
all 3604
= 996 2136
imp 3606 100
ind 38
subst 3213 2136 1 2141 384
subst 381 996 1 3609 1002
intro 3610
mp 3607 3608 3611
= 2459 9
inj 25 8
law 3614
+ 108 6
= 3616 1
subst 3617 2359 9 3389 384
= 1 3616
addS 17 1
law 3620
refl 3601
law 3622
subst 3619 3601 2459 3621 3623
subst 2462 3601 9 3618 3624
mp 3613 3615 3625
mp 36 384 3626
intro 3627
intro 3628
gen 3629
mp 3605 3612 3630
gen 3631
gen 3632
mp 41 3600 3633
intro 3634
+ 108 18
= 3636 1
+ 333 5
= 3638 1
+ 538 1
+ 17 109
= 350 3641
spec 2586 17 2587
spec 3642 1 3643
= 3638 13
refl 19
law 3646
subst 3645 18 538 552 3647
subst 3639 3640 31 3644 3648
= 1 3638
+ 333 1
+ 108 25
= 3651 3652
spec 1206 5 1207
spec 3653 1 3654
subst 3650 19 20 3655 3647
subst 3637 19 31 3649 3656
gen 3657
gen 3658
gen 3659
mp 35 3635 3660
intro 3661
+ 17 13
+ 131 17
= 1 3664
spec 1206 1 1207
spec 2585 5 3666
refl 26
law 3668
subst 3665 26 3663 3667 3669
= 3636 109
refl 20
law 3672
subst 3671 8 13 1548 3673
subst 3637 3663 26 3670 3674
subst 3639 20 26 3675 3655
gen 3676
gen 3677
gen 3678
mp 30 3662 3679
intro 3680
+ 18 189
+ 17 2359
= 3682 3683
imp 21 3684
all 3685
+ 8 0
+ 5 2136
= 3687 3688
ind 21
+ 18 0
= 3691 1
= 18 25
= 1 996
refl 2136
law 3695
subst 3694 2136 1 2141 3696
subst 3693 1 2136 3697 1004
add0 8
law 3699
subst 3692 8 3688 3698 3700
mp 3689 3690 3701
+ 333 6
= 3703 1
s 19
s 3638
= 3706 1
s 20
s 3636
= 3709 1
+ 17 9
+ 108 3338
= 3712 109
= 1 2373
subst 3714 2359 9 3389 2432
refl 3711
law 3716
subst 3713 9 2359 3715 3717
= 1 3712
addS 17 8
law 3720
subst 3719 3711 3708 3721 3717
subst 3710 3711 3683 3718 3722
= 3706 189
refl 3705
law 3725
subst 3724 19 20 384 3726
subst 3707 3708 3683 3723 3727
addS 18 1
law 3729
subst 3704 3705 3683 3728 3730
intro 3731
gen 3732
mp 3686 3702 3733
gen 3734
gen 3735
mp 24 3681 3736
intro 3737
+ 189 5
= 2359 3739
imp 14 3740
all 3741
= 2136 2
ind 14
= 1 1588
refl 2
law 3746
subst 3745 2 1 3233 3747
subst 3211 1 2 3748 2141
mp 3743 3744 3749
= 3338 1
s 13
+ 6 17
= 1 3753
spec 11 1 384
spec 10 5 3755
refl 3739
law 3757
subst 3754 3739 3752 3756 3758
= 3338 189
refl 9
law 3761
subst 3760 8 13 384 3762
subst 3751 3752 3739 3759 3763
subst 2374 9 3739 3764 3389
intro 3765
gen 3766
mp 3742 3750 3767
gen 3768
mp 16 3738 3769
intro 3770
+ 6 189
s 2359
= 3772 3773
imp 10 3774
all 3775
+ 189 0
= 3777 2137
ind 10
+ 6 0
= 3780 1
subst 2312 1 2136 3697 2335
add0 189
law 3783
subst 3781 189 2137 3782 3784
mp 3778 3779 3785
+ 164 6
= 3787 1
s 7
s 2375
= 3790 1
s 9
s 3338
= 3793 189
refl 3792
law 3795
subst 3794 9 2359 3715 3796
= 3790 189
refl 3789
law 3799
subst 3798 7 9 384 3800
subst 3791 3792 3773 3797 3801
addS 6 1
law 3803
subst 3788 3789 3773 3802 3804
intro 3805
gen 3806
mp 3776 3786 3807
gen 3808
mp 12 3771 3809
intro 3810
+ 0 189
= 3812 189
imp 3 3813
all 3814
+ 0 0
= 3816 0
ind 3
add0 0
law 3819
mp 3817 3818 3820
+ 0 6
= 3822 1
s 2
s 1588
= 3825 189
refl 3824
law 3827
subst 3826 2 1 384 3828
addS 0 1
law 3830
subst 3823 3824 189 3829 3831
intro 3832
gen 3833
mp 3815 3821 3834
mp 4 3811 3835"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 8 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (n1 = n2))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4))))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → (n1 = n2))))))) :=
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
