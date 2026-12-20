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
  peanis_table% "v n4
z
= 0 1
v n1
= 3 1
imp 2 4
s 1
v n0
+ 6 7
v n5
= 8 9
bot
imp 10 11
all 12
imp 13 11
s 3
+ 15 7
v n6
= 16 17
imp 18 11
all 19
imp 20 11
v n2
* 9 22
+ 23 7
= 24 0
imp 25 11
imp 21 26
imp 27 11
imp 28 11
all 29
imp 30 11
imp 14 31
imp 32 11
imp 5 33
imp 34 11
= 7 1
imp 2 36
* 9 3
+ 38 7
v n3
= 39 40
imp 41 11
imp 21 42
imp 43 11
imp 44 11
all 45
imp 46 11
imp 14 47
imp 48 11
imp 37 49
imp 50 11
= 3 7
imp 51 52
imp 35 53
all 54
all 55
* 0 3
+ 40 57
* 0 7
+ 22 59
= 58 60
imp 61 11
all 62
imp 63 11
imp 64 11
all 65
imp 66 11
imp 67 52
imp 52 67
imp 69 11
imp 68 70
imp 71 11
imp 56 72
all 73
all 74
all 75"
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
imp 216 193
all 217
= 212 6
imp 219 80
all 220
imp 221 80
all 222
s 108
= 7 224
imp 225 80
all 226
imp 227 80
* 224 1
+ 229 5
= 230 17
imp 231 80
all 232
imp 233 80
imp 234 80
imp 228 235
imp 236 80
imp 237 80
all 238
imp 239 80
all 240
all 241
= 7 108
imp 243 80
all 244
imp 245 80
+ 66 1
= 247 108
imp 248 80
imp 246 249
imp 250 80
imp 251 80
all 252
imp 253 80
imp 254 80
all 255
imp 256 80
imp 216 257
all 258
all 259
= 17 0
= 5 0
imp 261 262
= 212 108
imp 264 80
all 265
imp 266 80
= 7 123
imp 268 80
all 269
imp 270 80
* 108 17
+ 272 1
= 273 123
imp 274 80
imp 271 275
imp 276 80
imp 277 80
all 278
imp 279 80
imp 267 280
imp 281 80
imp 263 282
imp 283 80
imp 251 284
all 285
all 286
all 287
all 288
imp 262 187
= 212 17
imp 291 80
all 292
imp 293 80
imp 294 254
imp 295 80
imp 290 296
imp 297 80
imp 298 80
all 299
imp 300 80
all 301
all 302
= 1 108
imp 261 304
* 108 1
+ 306 5
= 307 123
imp 308 80
all 309
imp 310 80
imp 311 80
imp 246 312
imp 313 80
imp 267 314
imp 315 80
imp 305 316
imp 317 80
imp 251 318
all 319
all 320
all 321
all 322
= 1 17
imp 262 324
= 7 17
imp 326 80
all 327
imp 328 80
+ 67 5
= 330 108
imp 331 80
all 332
imp 333 80
imp 334 80
imp 329 335
imp 336 80
imp 294 337
imp 338 80
imp 325 339
imp 340 80
imp 341 80
all 342
imp 343 80
all 344
all 345
imp 196 329
all 347
all 348
s 123
+ 350 1
v n5
s 352
= 351 353
imp 354 80
all 355
imp 356 80
* 350 5
+ 358 108
= 359 352
* 350 1
+ 361 17
= 362 352
imp 363 200
imp 360 364
imp 357 365
all 366
all 367
all 368
all 369
all 370
all 371
+ 224 1
= 373 352
imp 374 80
all 375
imp 376 80
* 123 108
+ 378 17
= 379 352
imp 380 80
imp 377 381
imp 382 80
= 7 352
imp 384 80
all 385
imp 386 80
* 123 5
+ 388 1
= 389 352
imp 390 80
imp 387 391
imp 392 80
= 108 5
= 17 1
imp 395 80
imp 394 396
imp 397 80
imp 393 398
imp 383 399
all 400
all 401
all 402
all 403
all 404
all 405
imp 318 251
imp 284 407
imp 267 408
all 409
all 410
all 411
all 412
imp 318 248
imp 284 414
all 415
all 416
all 417
all 418
= 25 66
imp 420 80
all 421
imp 422 80
imp 216 423
all 424
all 425
= 67 5
imp 427 80
all 428
imp 429 80
imp 188 104
imp 430 431
all 432
all 433
= 8 0
imp 435 80
all 436
imp 437 80
imp 438 187
all 439
= 306 17
imp 441 80
all 442
imp 443 80
= 306 18
imp 445 80
all 446
imp 447 80
= 306 5
imp 449 80
all 450
imp 451 80
imp 448 452
imp 444 453
all 454
all 455
all 456
imp 448 444
imp 452 458
all 459
all 460
all 461
+ 17 144
+ 0 306
= 463 464
imp 465 80
all 466
imp 467 80
imp 468 80
all 469
imp 470 80
imp 471 430
all 472
all 473
+ 17 123
* 352 5
+ 475 476
+ 17 108
* 352 1
+ 478 479
= 477 480
imp 481 80
all 482
imp 483 80
imp 484 80
all 485
imp 486 80
+ 123 476
+ 108 479
= 488 489
imp 490 80
all 491
imp 492 80
imp 493 80
all 494
imp 495 80
imp 487 496
all 497
all 498
all 499
all 500
+ 108 388
* 123 1
+ 17 503
= 502 504
imp 505 80
all 506
imp 507 80
imp 508 80
all 509
imp 510 80
+ 17 388
+ 108 503
= 512 513
imp 514 80
all 515
imp 516 80
imp 517 80
all 518
imp 519 80
imp 511 520
all 521
all 522
all 523
imp 496 487
all 525
all 526
all 527
all 528
imp 430 471
all 530
all 531
+ 108 17
+ 533 503
= 502 534
imp 535 80
all 536
imp 537 80
imp 538 80
all 539
imp 540 80
imp 541 452
imp 452 541
imp 543 80
imp 542 544
imp 545 80
all 546
all 547
all 548
+ 478 1
= 550 5
imp 551 80
all 552
imp 553 80
imp 182 554
imp 511 555
all 556
all 557
all 558
+ 5 108
= 165 560
imp 561 80
all 562
imp 563 80
imp 564 104
imp 511 565
all 566
all 567
all 568
= 165 108
imp 570 80
all 571
imp 572 80
imp 246 100
imp 573 574
imp 511 575
all 576
all 577
all 578
+ 108 476
+ 17 479
= 580 581
imp 582 80
all 583
imp 584 80
imp 585 80
all 586
imp 587 80
= 488 581
imp 589 80
all 590
imp 591 80
imp 592 80
all 593
imp 594 80
imp 588 595
imp 496 596
all 597
all 598
all 599
all 600
+ 123 306
= 463 602
imp 603 80
all 604
imp 605 80
imp 606 80
all 607
imp 608 80
imp 341 609
all 610
all 611
all 612
+ 17 306
= 463 614
imp 615 80
all 616
imp 617 80
imp 618 80
all 619
imp 620 80
all 621
all 622
* 0 5
+ 108 624
+ 17 48
= 625 626
imp 627 80
all 628
imp 629 80
imp 630 80
all 631
imp 632 80
imp 633 100
imp 100 633
imp 635 80
imp 634 636
imp 637 80
all 638
all 639
= 123 0
= 5 108
imp 641 642
= 212 352
imp 644 80
all 645
imp 646 80
= 165 352
imp 648 80
all 649
imp 650 80
+ 479 17
= 652 123
imp 653 80
all 654
imp 655 80
imp 656 80
imp 651 657
imp 658 80
imp 647 659
imp 660 80
imp 643 661
imp 662 80
imp 641 324
+ 479 5
= 665 108
imp 666 80
all 667
imp 668 80
imp 669 80
imp 387 670
imp 671 80
imp 647 672
imp 673 80
imp 664 674
imp 675 80
v n6
* 677 5
+ 352 678
* 677 1
+ 123 680
= 679 681
imp 682 80
all 683
imp 684 80
imp 685 80
all 686
imp 687 80
imp 688 100
imp 100 688
imp 690 80
imp 689 691
imp 692 80
imp 676 693
imp 663 694
all 695
all 696
all 697
all 698
all 699
imp 641 262
= 7 677
imp 702 80
all 703
imp 704 80
* 352 17
+ 706 1
= 707 123
imp 708 80
imp 705 709
imp 710 80
imp 711 80
all 712
imp 713 80
imp 647 714
imp 715 80
imp 701 716
imp 717 80
imp 641 187
+ 476 1
= 720 108
imp 721 80
imp 705 722
imp 723 80
imp 724 80
all 725
imp 726 80
imp 647 727
imp 728 80
imp 719 729
imp 730 80
imp 731 100
imp 718 732
all 733
all 734
imp 511 100
imp 735 736
all 737
all 738
all 739
imp 100 511
hyp
= 352 0
imp 743 262
= 212 677
imp 745 80
all 746
imp 747 80
v n7
= 7 749
imp 750 80
all 751
imp 752 80
* 677 17
+ 754 1
= 755 352
imp 756 80
imp 753 757
imp 758 80
imp 759 80
all 760
imp 761 80
imp 748 762
imp 763 80
imp 744 764
imp 765 80
imp 743 187
+ 678 1
= 768 108
imp 769 80
imp 753 770
imp 771 80
imp 772 80
all 773
imp 774 80
imp 748 775
imp 776 80
imp 767 777
imp 778 80
imp 779 100
imp 766 780
all 781
all 782
imp 595 395
imp 783 784
= 677 0
imp 786 262
= 212 749
imp 788 80
all 789
imp 790 80
v n8
= 7 792
imp 793 80
all 794
imp 795 80
* 749 17
+ 797 1
= 798 123
imp 799 80
imp 796 800
imp 801 80
imp 802 80
all 803
imp 804 80
imp 791 805
imp 806 80
imp 787 807
imp 808 80
imp 786 187
* 749 5
+ 811 1
= 812 108
imp 813 80
imp 796 814
imp 815 80
imp 816 80
all 817
imp 818 80
imp 791 819
imp 820 80
imp 810 821
imp 822 80
imp 823 100
imp 809 824
all 825
all 826
+ 108 678
+ 17 680
= 828 829
imp 830 80
all 831
imp 832 80
imp 833 80
all 834
imp 835 80
imp 836 100
imp 827 837
all 838
spec 739 17 742
spec 839 5 840
spec 785 1 841
mp 735 842 742
mp 511 843 742
intro 844
mp 736 742 845
+ 17 476
= 847 581
imp 848 80
all 849
imp 850 80
imp 851 80
all 852
imp 853 80
spec 622 17 742
spec 854 5 855
subst 595 5 1 742 856
intro 857
mp 741 846 858
intro 859
intro 860
gen 861
gen 862
gen 863
intro 864
= 108 0
imp 866 187
= 212 123
imp 868 80
all 869
imp 870 80
= 389 108
imp 872 80
imp 387 873
imp 874 80
imp 875 80
all 876
imp 877 80
imp 871 878
imp 879 80
imp 867 880
imp 881 80
imp 882 80
all 883
= 247 123
imp 885 80
imp 246 886
imp 887 80
imp 888 80
all 889
imp 890 80
imp 294 891
imp 892 80
imp 290 893
imp 894 80
imp 895 80
all 896
imp 897 80
spec 302 5 742
spec 898 17 899
imp 731 80
all 901
spec 898 108 899
= 108 17
= 1 123
imp 743 905
+ 680 5
= 907 352
imp 908 80
all 909
imp 910 80
imp 911 80
imp 705 912
imp 913 80
imp 748 914
imp 915 80
imp 906 916
imp 917 80
imp 918 80
all 919
= 1 352
imp 262 921
= 330 677
imp 923 80
all 924
imp 925 80
imp 926 80
imp 329 927
imp 928 80
imp 294 929
imp 930 80
imp 922 931
imp 932 80
imp 933 80
all 934
imp 935 80
spec 345 108 742
spec 936 123 937
= 123 108
imp 786 905
* 749 1
+ 941 5
= 942 352
imp 943 80
all 944
imp 945 80
imp 946 80
imp 753 947
imp 948 80
imp 791 949
imp 950 80
imp 940 951
imp 952 80
imp 953 80
all 954
spec 936 352 937
= 352 123
= 677 1
* 677 108
+ 959 5
* 749 123
+ 961 17
= 962 1
+ 754 5
* 749 108
+ 965 17
= 966 1
imp 786 261
+ 965 1
= 969 352
imp 970 80
imp 796 971
imp 972 80
imp 973 80
all 974
imp 975 80
imp 791 976
imp 977 80
imp 968 978
imp 979 80
= 749 0
imp 981 866
= 212 792
imp 983 80
all 984
imp 985 80
v n9
= 7 987
imp 988 80
all 989
imp 990 80
* 792 123
+ 992 1
= 993 677
imp 994 80
imp 991 995
imp 996 80
imp 997 80
all 998
imp 999 80
imp 986 1000
imp 1001 80
imp 982 1002
imp 1003 80
imp 981 921
* 792 1
+ 1006 5
= 1007 677
imp 1008 80
all 1009
imp 1010 80
imp 1011 80
imp 796 1012
imp 1013 80
imp 986 1014
imp 1015 80
imp 1005 1016
imp 1017 80
imp 1018 970
imp 1004 1019
= 792 0
imp 1021 262
= 212 987
imp 1023 80
all 1024
imp 1025 80
v n10
= 7 1027
imp 1028 80
all 1029
imp 1030 80
* 987 17
+ 1032 1
= 1033 749
imp 1034 80
imp 1031 1035
imp 1036 80
imp 1037 80
all 1038
imp 1039 80
imp 1026 1040
imp 1041 80
imp 1022 1042
imp 1043 80
= 1 677
imp 1021 1045
* 987 1
+ 1047 5
= 1048 749
imp 1049 80
all 1050
imp 1051 80
imp 1052 80
imp 991 1053
imp 1054 80
imp 1026 1055
imp 1056 80
imp 1046 1057
imp 1058 80
* 792 5
+ 1060 1
= 1061 677
imp 1059 1062
imp 1044 1063
all 1064
= 273 792
imp 1066 80
imp 271 1067
imp 1068 80
imp 1069 80
all 1070
imp 1071 80
imp 267 1072
imp 1073 80
imp 263 1074
imp 1075 80
= 1 749
imp 261 1077
= 307 792
imp 1079 80
all 1080
imp 1081 80
imp 1082 80
imp 246 1083
imp 1084 80
imp 267 1085
imp 1086 80
imp 1078 1087
imp 1088 80
= 247 749
imp 1089 1090
imp 1076 1091
all 1092
all 1093
spec 418 123 742
spec 1094 677 1095
spec 1065 17 1096
spec 1020 1 1097
mp 980 1098 742
mp 953 1099 742
= 966 969
+ 749 1060
+ 677 1006
= 1102 1103
imp 1104 80
all 1105
imp 1106 80
imp 1107 80
all 1108
imp 1109 80
imp 1110 100
imp 100 1110
imp 1112 80
imp 1111 1113
= 5 352
imp 786 1115
= 165 749
imp 1117 80
all 1118
imp 1119 80
+ 941 17
= 1121 677
imp 1122 80
all 1123
imp 1124 80
imp 1125 80
imp 1120 1126
imp 1127 80
imp 791 1128
imp 1129 80
imp 1116 1130
imp 1131 80
= 17 677
imp 981 1133
= 373 792
imp 1135 80
all 1136
imp 1137 80
+ 1006 108
= 1139 749
imp 1140 80
all 1141
imp 1142 80
imp 1143 80
imp 1138 1144
imp 1145 80
imp 986 1146
imp 1147 80
imp 1134 1148
imp 1149 80
* 987 5
+ 792 1151
+ 749 1047
= 1152 1153
imp 1154 80
all 1155
imp 1156 80
imp 1157 80
all 1158
imp 1159 80
imp 1160 395
imp 395 1160
imp 1162 80
imp 1161 1163
imp 1164 80
imp 1018 1165
imp 1150 1166
= 5 749
imp 1021 1168
= 165 987
imp 1170 80
all 1171
imp 1172 80
+ 1047 17
= 1174 792
imp 1175 80
all 1176
imp 1177 80
imp 1178 80
imp 1173 1179
imp 1180 80
imp 1026 1181
imp 1182 80
imp 1169 1183
imp 1184 80
* 1027 5
+ 987 1186
* 1027 1
+ 792 1188
= 1187 1189
imp 1190 80
all 1191
imp 1192 80
imp 1193 80
all 1194
imp 1195 80
imp 1196 100
imp 100 1196
imp 1198 80
imp 1197 1199
imp 1200 80
imp 1059 1201
imp 1185 1202
all 1203
= 987 0
= 5 792
imp 1205 1206
= 212 1027
imp 1208 80
all 1209
imp 1210 80
= 165 1027
imp 1212 80
all 1213
imp 1214 80
+ 1188 17
= 1216 987
imp 1217 80
all 1218
imp 1219 80
imp 1220 80
imp 1215 1221
imp 1222 80
imp 1211 1223
imp 1224 80
imp 1207 1225
imp 1226 80
imp 1205 324
+ 1188 5
= 1229 108
imp 1230 80
all 1231
imp 1232 80
imp 1233 80
imp 1031 1234
imp 1235 80
imp 1211 1236
imp 1237 80
imp 1228 1238
imp 1239 80
v n11
* 1241 5
+ 1027 1242
* 1241 1
+ 123 1244
= 1243 1245
imp 1246 80
all 1247
imp 1248 80
imp 1249 80
all 1250
imp 1251 80
imp 1252 100
imp 100 1252
imp 1254 80
imp 1253 1255
imp 1256 80
imp 1240 1257
imp 1227 1258
all 1259
all 1260
= 1027 0
imp 1262 642
= 212 1241
imp 1264 80
all 1265
imp 1266 80
= 165 1241
imp 1268 80
all 1269
imp 1270 80
+ 1244 17
= 1272 123
imp 1273 80
all 1274
imp 1275 80
imp 1276 80
imp 1271 1277
imp 1278 80
imp 1267 1279
imp 1280 80
imp 1263 1281
imp 1282 80
imp 1262 324
= 7 1241
imp 1285 80
all 1286
imp 1287 80
+ 1244 5
= 1289 108
imp 1290 80
all 1291
imp 1292 80
imp 1293 80
imp 1288 1294
imp 1295 80
imp 1267 1296
imp 1297 80
imp 1284 1298
imp 1299 80
v n12
* 1301 5
+ 352 1302
* 1301 1
+ 123 1304
= 1303 1305
imp 1306 80
all 1307
imp 1308 80
imp 1309 80
all 1310
imp 1311 80
imp 1312 100
imp 100 1312
imp 1314 80
imp 1313 1315
imp 1316 80
imp 1300 1317
imp 1283 1318
all 1319
all 1320
all 1321
spec 699 677 742
spec 1322 352 1323
spec 1261 123 1324
spec 1204 5 1325
spec 1167 1 1326
mp 1132 1327 742
mp 953 1328 742
mp 1111 742 742
intro 1330
intro 1331
mp 1114 1329 1332
intro 1333
dne 1334
mp 1110 1335 742
refl 964
law 1337
subst 1101 5 1 1336 1338
subst 967 755 123 1100 1339
= 962 1121
imp 786 866
+ 961 1
= 1343 677
imp 1344 80
imp 796 1345
imp 1346 80
imp 1347 80
all 1348
imp 1349 80
imp 791 1350
imp 1351 80
imp 1342 1352
imp 1353 80
imp 981 641
* 792 352
+ 1356 1
= 1357 749
imp 1358 80
imp 991 1359
imp 1360 80
imp 1361 80
all 1362
imp 1363 80
imp 986 1364
imp 1365 80
imp 1355 1366
imp 1367 80
imp 981 187
imp 1062 80
imp 991 1370
imp 1371 80
imp 1372 80
all 1373
imp 1374 80
imp 986 1375
imp 1376 80
imp 1369 1377
imp 1378 80
= 123 1
imp 1379 1380
imp 1368 1381
= 1033 792
imp 1383 80
imp 1031 1384
imp 1385 80
imp 1386 80
all 1387
imp 1388 80
imp 1026 1389
imp 1390 80
imp 1022 1391
imp 1392 80
imp 1021 187
+ 1151 1
= 1395 749
imp 1396 80
imp 1031 1397
imp 1398 80
imp 1399 80
all 1400
imp 1401 80
imp 1026 1402
imp 1403 80
imp 1394 1404
imp 1405 80
imp 1406 100
imp 1393 1407
all 1408
spec 1409 108 742
spec 1382 17 1410
mp 1354 1411 742
mp 980 1412 742
refl 960
law 1414
subst 1341 108 17 1413 1415
subst 963 964 123 1340 1416
= 1 962
imp 981 1045
= 1007 749
imp 1420 80
all 1421
imp 1422 80
imp 1423 80
imp 796 1424
imp 1425 80
imp 986 1426
imp 1427 80
imp 1419 1428
imp 1429 80
imp 1430 1344
imp 1368 1431
imp 1021 1077
= 1048 792
imp 1434 80
all 1435
imp 1436 80
imp 1437 80
imp 991 1438
imp 1439 80
imp 1026 1440
imp 1441 80
imp 1433 1442
imp 1443 80
= 1061 749
imp 1444 1445
imp 1393 1446
all 1447
= 273 987
imp 1449 80
imp 271 1450
imp 1451 80
imp 1452 80
all 1453
imp 1454 80
imp 267 1455
imp 1456 80
imp 263 1457
imp 1458 80
= 1 792
imp 261 1460
= 307 987
imp 1462 80
all 1463
imp 1464 80
imp 1465 80
imp 246 1466
imp 1467 80
imp 267 1468
imp 1469 80
imp 1461 1470
imp 1471 80
= 247 792
imp 1472 1473
imp 1459 1474
all 1475
all 1476
spec 418 352 742
spec 1477 677 1478
spec 1448 108 1479
spec 1432 5 1480
mp 1354 1481 742
mp 1132 1482 742
subst 1418 960 352 1483 1415
subst 958 960 123 1417 1484
mp 957 742 1485
intro 1486
gen 1487
mp 955 956 1488
intro 1489
dne 1490
mp 939 742 1491
intro 1492
gen 1493
mp 920 938 1494
intro 1495
dne 1496
mp 904 742 1497
intro 1498
gen 1499
mp 902 903 1500
intro 1501
dne 1502
mp 37 742 1503
intro 1504
gen 1505
mp 884 900 1506
intro 1507
dne 1508
intro 1509
intro 1510
gen 1511
gen 1512
gen 1513
mp 740 865 1514
intro 1515
imp 641 80
+ 123 811
+ 17 941
= 1518 1519
imp 1520 80
all 1521
imp 1522 80
imp 1523 80
all 1524
imp 1525 80
= 373 677
imp 1527 80
all 1528
imp 1529 80
imp 705 395
imp 1530 1531
imp 1526 1532
+ 108 1060
+ 17 1006
= 1534 1535
imp 1536 80
all 1537
imp 1538 80
imp 1539 80
all 1540
imp 1541 80
imp 753 100
imp 1120 1543
imp 1542 1544
all 1545
spec 578 123 742
spec 1546 5 1547
spec 1533 1 1548
= 679 829
imp 1550 80
all 1551
imp 1552 80
imp 1553 80
all 1554
imp 1555 80
+ 352 680
= 828 1557
imp 1558 80
all 1559
imp 1560 80
imp 1561 80
all 1562
imp 1563 80
+ 677 941
= 1518 1565
imp 1566 80
all 1567
imp 1568 80
imp 1569 80
all 1570
imp 1571 80
+ 677 811
= 1573 1519
imp 1574 80
all 1575
imp 1576 80
imp 1577 80
all 1578
imp 1579 80
imp 1580 1526
imp 1572 1581
+ 352 1060
+ 108 1006
= 1583 1584
imp 1585 80
all 1586
imp 1587 80
imp 1588 80
all 1589
imp 1590 80
= 1583 1535
imp 1592 80
all 1593
imp 1594 80
imp 1595 80
all 1596
imp 1597 80
imp 1542 1598
imp 1591 1599
all 1600
+ 123 1151
+ 108 1047
= 1602 1603
imp 1604 80
all 1605
imp 1606 80
imp 1607 80
all 1608
imp 1609 80
+ 108 1151
+ 17 1047
= 1611 1612
imp 1613 80
all 1614
imp 1615 80
imp 1616 80
all 1617
imp 1618 80
= 1602 1612
imp 1620 80
all 1621
imp 1622 80
imp 1623 80
all 1624
imp 1625 80
imp 1619 1626
imp 1610 1627
all 1628
all 1629
spec 600 123 742
spec 1630 5 1631
spec 1601 108 1632
spec 1582 1 1633
+ 17 811
= 1635 1565
imp 1636 80
all 1637
imp 1638 80
imp 1639 80
all 1640
imp 1641 80
imp 918 1642
+ 749 306
= 463 1644
imp 1645 80
all 1646
imp 1647 80
imp 1648 80
all 1649
imp 1650 80
imp 933 1651
all 1652
spec 612 108 742
spec 1653 123 1654
spec 1643 5 1655
mp 663 1656 742
mp 1564 1634 1657
+ 123 678
= 1659 829
imp 1660 80
all 1661
imp 1662 80
imp 1663 80
all 1664
imp 1665 80
+ 352 941
= 1573 1667
imp 1668 80
all 1669
imp 1670 80
imp 1671 80
all 1672
imp 1673 80
+ 352 811
= 1675 1519
imp 1676 80
all 1677
imp 1678 80
imp 1679 80
all 1680
imp 1681 80
imp 1682 1580
imp 1674 1683
= 1102 1584
imp 1685 80
all 1686
imp 1687 80
imp 1688 80
all 1689
imp 1690 80
= 1102 1535
imp 1692 80
all 1693
imp 1694 80
imp 1695 80
all 1696
imp 1697 80
imp 1542 1698
imp 1691 1699
all 1700
spec 1630 108 1631
spec 1701 17 1702
spec 1684 1 1703
mp 688 1704 742
+ 17 678
= 1706 681
imp 1707 80
all 1708
imp 1709 80
imp 1710 80
all 1711
imp 1712 80
+ 108 811
= 1714 1519
imp 1715 80
all 1716
imp 1717 80
imp 1718 80
all 1719
imp 1720 80
+ 108 941
= 1635 1722
imp 1723 80
all 1724
imp 1725 80
imp 1726 80
all 1727
imp 1728 80
imp 1721 1729
+ 17 1060
= 1731 1584
imp 1732 80
all 1733
imp 1734 80
imp 1735 80
all 1736
imp 1737 80
imp 1542 1738
all 1739
spec 523 123 742
spec 1740 1 1741
spec 1730 17 1742
imp 743 304
= 907 123
imp 1745 80
all 1746
imp 1747 80
imp 1748 80
imp 705 1749
imp 1750 80
imp 748 1751
imp 1752 80
imp 1744 1753
imp 1754 80
= 1635 1667
imp 1756 80
all 1757
imp 1758 80
imp 1759 80
all 1760
imp 1761 80
imp 1755 1762
imp 262 905
= 330 352
imp 1765 80
all 1766
imp 1767 80
imp 1768 80
imp 329 1769
imp 1770 80
imp 294 1771
imp 1772 80
imp 1764 1773
imp 1774 80
+ 677 306
= 463 1776
imp 1777 80
all 1778
imp 1779 80
imp 1780 80
all 1781
imp 1782 80
imp 1775 1783
all 1784
spec 612 17 742
spec 1785 123 1786
spec 1763 1 1787
mp 676 1788 742
mp 1713 1743 1789
mp 1666 1705 1790
mp 1556 1658 1791
mp 836 1549 1792
mp 660 742 742
intro 1794
intro 1795
mp 662 742 1796
intro 1797
dne 1798
= 0 123
imp 1800 80
= 2 352
imp 1802 80
all 1803
imp 1804 80
= 0 1
imp 1806 80
imp 1807 216
imp 93 1808
spec 206 0 742
spec 1809 123 1810
spec 93 123 742
mp 1805 1811 1812
refl 0
law 1814
subst 187 0 123 742 1815
mp 641 742 1816
intro 1817
mp 1801 1813 1818
mp 647 1799 1819
mp 651 742 742
intro 1821
intro 1822
mp 658 1820 1823
intro 1824
dne 1825
mp 651 1793 1826
mp 673 742 742
intro 1828
intro 1829
mp 675 742 1830
intro 1831
dne 1832
mp 647 1833 1819
mp 387 742 742
intro 1835
intro 1836
mp 671 1834 1837
intro 1838
dne 1839
mp 387 1827 1840
mp 100 742 1841
intro 1842
= 1 5
mp 664 742 742
intro 1845
intro 1846
mp 675 742 1847
intro 1848
dne 1849
mp 641 1850 742
refl 1
law 1852
subst 1844 1 17 1851 1853
+ 352 624
+ 123 48
= 1855 1856
imp 1857 80
all 1858
imp 1859 80
imp 1860 80
all 1861
imp 1862 80
imp 1863 904
imp 904 1863
imp 1865 80
imp 1864 1866
+ 677 624
= 1868 626
imp 1869 80
all 1870
imp 1871 80
imp 1872 80
all 1873
imp 1874 80
imp 1875 1380
imp 1380 1875
imp 1877 80
imp 1876 1878
imp 1879 80
spec 639 108 742
spec 1880 17 1881
mp 1864 742 742
intro 1883
intro 1884
mp 1867 1882 1885
intro 1886
dne 1887
+ 677 66
+ 352 67
= 1889 1890
imp 1891 80
all 1892
imp 1893 80
imp 1894 80
all 1895
imp 1896 80
subst 1897 123 0 742 742
mp 1863 1888 1898
subst 1380 17 1 1854 1899
mp 643 742 742
intro 1901
intro 1902
mp 662 742 1903
intro 1904
dne 1905
mp 641 1906 742
subst 395 108 1 1900 1907
mp 100 742 1908
intro 1909
mp 1517 1843 1910
intro 1911
dne 1912
intro 1913
mp 689 742 1914
= 828 681
imp 1916 80
all 1917
imp 1918 80
imp 1919 80
all 1920
imp 1921 80
+ 108 680
= 679 1923
imp 1924 80
all 1925
imp 1926 80
imp 1927 80
all 1928
imp 1929 80
+ 123 941
= 1573 1931
imp 1932 80
all 1933
imp 1934 80
imp 1935 80
all 1936
imp 1937 80
imp 1526 1580
imp 1938 1939
spec 1701 5 1702
spec 1940 17 1941
= 1635 1931
imp 1943 80
all 1944
imp 1945 80
imp 1946 80
all 1947
imp 1948 80
imp 1526 1949
spec 1740 5 1741
spec 1950 108 1951
mp 1564 1952 1657
mp 1930 1942 1953
refl 5
law 1955
subst 324 5 1 742 1956
subst 1762 1 5 1957 1789
mp 1922 1954 1958
intro 1959
mp 690 1915 1960
intro 1961
intro 1962
intro 1963
gen 1964
gen 1965
gen 1966
gen 1967
gen 1968
mp 700 1516 1969
intro 1970
* 0 17
+ 123 1972
= 1973 1
= 625 1
+ 17 0
add0 17
law 1977
= 625 109
spec 49 1 742
refl 626
law 1981
subst 1979 48 0 1980 1982
subst 1975 1976 17 1978 1983
subst 1974 626 17 1984 742
= 1 1973
+ 108 0
add0 108
law 1988
= 1973 124
spec 49 5 742
refl 625
law 1992
subst 1990 624 0 1991 1993
subst 1974 1987 108 1989 1994
subst 1986 625 108 1995 1993
subst 1380 625 17 1985 1996
mp 904 742 1997
intro 1998
gen 1999
mp 629 742 2000
intro 2001
dne 2002
mp 37 742 2003
intro 2004
gen 2005
mp 632 742 2006
intro 2007
dne 2008
intro 2009
mp 634 742 2010
+ 123 624
= 2012 626
imp 2013 80
all 2014
imp 2015 80
imp 2016 80
all 2017
imp 2018 80
+ 17 624
= 2020 626
imp 2021 80
all 2022
imp 2023 80
imp 2024 80
all 2025
imp 2026 80
spec 622 0 742
spec 2027 5 2028
subst 2019 5 1 742 2029
intro 2030
mp 635 2011 2031
intro 2032
gen 2033
gen 2034
mp 640 1971 2035
intro 2036
* 17 0
+ 5 2038
+ 5 67
= 2039 2040
imp 2041 80
all 2042
imp 2043 80
spec 619 0 742
* 5 0
+ 1 2046
= 2047 2047
spec 2042 0 742
refl 2047
law 2050
mp 2048 2049 2051
intro 2052
mp 2044 2045 2053
intro 2054
gen 2055
gen 2056
mp 623 2037 2057
intro 2058
imp 261 187
+ 144 1
= 2061 123
imp 2062 80
imp 271 2063
imp 2064 80
imp 2065 80
all 2066
imp 2067 80
imp 267 2068
imp 2069 80
imp 2060 2070
imp 2071 80
imp 2072 80
all 2073
= 247 352
imp 2075 80
imp 246 2076
imp 2077 80
imp 2078 80
all 2079
imp 2080 80
imp 294 2081
imp 2082 80
imp 290 2083
imp 2084 80
imp 2085 80
all 2086
imp 2087 80
spec 302 17 742
spec 2088 5 2089
+ 352 503
= 502 2091
imp 2092 80
all 2093
imp 2094 80
imp 2095 80
all 2096
imp 2097 80
spec 2096 1 742
+ 108 2038
= 2040 2100
spec 604 0 742
= 463 1
+ 144 17
= 2104 1
* 108 0
+ 123 2106
= 1 2107
= 2107 1
= 2107 124
mul0 17
law 2111
refl 2100
law 2113
subst 2110 2038 0 2112 2114
subst 2109 1987 108 1989 2115
subst 2108 2100 108 2116 2114
imp 261 642
+ 306 17
= 2119 123
imp 2120 80
all 2121
imp 2122 80
imp 2123 80
imp 573 2124
imp 2125 80
imp 267 2126
imp 2127 80
imp 2118 2128
imp 2129 80
imp 866 262
= 143 352
imp 2132 80
imp 387 2133
imp 2134 80
imp 2135 80
all 2136
imp 2137 80
imp 871 2138
imp 2139 80
imp 2131 2140
imp 2141 80
imp 866 905
+ 503 5
= 2144 352
imp 2145 80
all 2146
imp 2147 80
imp 2148 80
imp 271 2149
imp 2150 80
imp 871 2151
imp 2152 80
imp 2143 2153
imp 2154 80
imp 2155 2062
imp 2142 2156
= 707 677
imp 2158 80
imp 705 2159
imp 2160 80
imp 2161 80
all 2162
imp 2163 80
imp 647 2164
imp 2165 80
imp 701 2166
imp 2167 80
imp 641 921
= 665 677
imp 2170 80
all 2171
imp 2172 80
imp 2173 80
imp 387 2174
imp 2175 80
imp 647 2176
imp 2177 80
imp 2169 2178
imp 2179 80
imp 2180 390
imp 2168 2181
all 2182
= 273 749
imp 2184 80
imp 271 2185
imp 2186 80
imp 2187 80
all 2188
imp 2189 80
imp 267 2190
imp 2191 80
imp 263 2192
imp 2193 80
imp 261 1045
= 307 749
imp 2196 80
all 2197
imp 2198 80
imp 2199 80
imp 246 2200
imp 2201 80
imp 267 2202
imp 2203 80
imp 2195 2204
imp 2205 80
= 247 677
imp 2206 2207
imp 2194 2208
all 2209
all 2210
spec 418 108 742
spec 2211 17 2212
spec 2183 1 2213
spec 2157 5 2214
mp 2072 2215 742
mp 2130 2216 742
subst 2105 108 2100 2117 2217
* 1 17
+ 2219 5
= 1 2104
= 2104 42
* 1 108
= 306 2223
spec 63 17 742
spec 2224 1 2225
refl 330
law 2227
subst 2222 67 2219 2226 2228
subst 2221 330 2220 2229 2228
+ 5 2219
= 25 42
spec 15 5 742
spec 2232 2219 2233
= 463 25
refl 2040
law 2236
subst 2235 67 2219 2226 2237
subst 2103 2231 2220 2234 2238
subst 2103 2220 330 2230 2239
subst 2103 330 2100 2218 2240
mp 2101 2102 2241
intro 2242
mp 606 2099 2243
intro 2244
mp 2098 742 2245
intro 2246
gen 2247
mp 2074 2090 2248
intro 2249
dne 2250
intro 2251
gen 2252
gen 2253
gen 2254
mp 613 2059 2255
intro 2256
= 1675 1931
imp 2258 80
all 2259
imp 2260 80
imp 2261 80
all 2262
+ 352 1006
= 1102 2264
imp 2265 80
all 2266
imp 2267 80
imp 2268 80
all 2269
imp 2270 80
+ 677 1047
= 1152 2272
imp 2273 80
all 2274
imp 2275 80
imp 2276 80
all 2277
imp 2278 80
* 792 129
+ 749 2280
= 2281 2264
imp 2282 80
all 2283
imp 2284 80
spec 2277 131 742
* 749 131
+ 677 2287
* 749 25
+ 123 2289
= 2288 2290
spec 2283 25 742
= 2281 1
+ 677 965
+ 2294 811
+ 749 992
* 792 17
+ 2296 2297
= 2298 1
+ 352 797
+ 2300 811
* 792 108
+ 677 2302
+ 2303 2297
= 2304 1
+ 1675 797
+ 677 2297
+ 2307 2302
= 2308 1
+ 1931 797
+ 1583 2302
= 2311 1
* 1 749
* 17 749
+ 2314 123
+ 2313 2315
* 792 131
+ 352 2317
= 1 2318
= 2318 1
+ 2313 2314
+ 123 2321
* 5 792
* 108 792
+ 2323 2324
+ 352 2325
= 2326 1
+ 123 2314
+ 2313 2328
+ 352 2324
+ 2323 2330
+ 2323 1
= 2331 2332
+ 352 1
+ 1 352
= 2334 2335
spec 15 123 742
spec 2336 2314 2337
refl 2329
law 2339
subst 2333 2328 2315 2338 2340
+ 352 2332
+ 2323 2334
= 2342 2343
+ 677 8
+ 677 1
+ 5 2346
= 2345 2347
all 2348
spec 34 123 742
spec 2349 2313 2350
spec 2344 2314 2351
subst 2327 2329 2316 2341 2352
= 2318 2334
= 2317 1
* 749 42
* 792 560
= 2357 1
+ 941 797
+ 1060 2302
= 2360 1
+ 2313 797
+ 2323 2302
= 2363 2332
* 1 792
= 1006 2365
spec 63 749 742
spec 2366 17 2367
refl 2362
law 2369
subst 2364 797 2314 2368 2370
+ 1 2302
= 2360 2372
spec 2366 1 2367
refl 2359
law 2375
subst 2373 941 2313 2374 2376
subst 2361 2362 2321 2371 2377
* 792 8
+ 1060 1006
= 2379 2380
* 987 8
+ 1151 1047
= 2382 2383
all 2384
spec 71 749 742
spec 2385 1 2386
spec 2381 17 2387
subst 2358 2359 2321 2378 2388
= 2317 1006
+ 1 108
= 109 2391
spec 15 17 742
spec 2392 1 2393
refl 2289
law 2395
subst 2390 25 42 2394 2396
subst 2355 2356 2321 2389 2397
refl 2290
law 2399
subst 2354 2289 2321 2398 2400
subst 2320 2322 2316 2353 2401
subst 2319 2290 2316 2402 2400
+ 2313 123
+ 2404 2314
+ 2323 352
+ 2406 2324
= 2407 1
+ 2406 1
= 2409 2343
* 17 987
+ 2411 5
+ 2412 1
+ 2411 8
= 2413 2414
all 2415
spec 23 2313 742
spec 2416 123 2417
spec 2410 2314 2418
subst 2408 2329 2316 2341 2419
+ 2404 797
+ 2406 2302
= 2422 2409
refl 2421
law 2424
subst 2423 797 2314 2368 2425
= 2311 2372
= 1583 1
+ 123 2313
spec 2336 2313 2337
= 1583 2334
refl 1931
law 2432
subst 2431 941 2313 2374 2433
subst 2428 2429 2404 2430 2434
refl 2310
law 2436
subst 2427 1931 2404 2435 2437
subst 2312 2421 2405 2426 2438
subst 2312 2405 2316 2420 2439
subst 2312 2316 2290 2403 2440
= 2308 2372
refl 2306
law 2443
subst 2442 1675 1931 742 2444
subst 2309 2310 2290 2441 2445
* 5 749
+ 2314 352
+ 2447 2448
= 1 2308
+ 2447 352
+ 2451 2314
* 17 792
+ 2453 677
+ 2454 2324
= 2455 1
+ 352 2314
+ 2447 2457
+ 677 2324
+ 2453 2459
+ 2453 1
= 2460 2461
+ 1 677
= 2346 2463
spec 15 352 742
spec 2464 2314 2465
refl 2458
law 2467
subst 2462 2457 2448 2466 2468
+ 2454 1
+ 2453 2346
= 2470 2471
* 108 987
+ 2473 5
+ 2474 1
+ 2473 8
= 2475 2476
all 2477
spec 23 2447 742
spec 2478 352 2479
spec 2472 2314 2480
subst 2456 2458 2449 2469 2481
+ 2451 797
+ 2454 2302
= 2484 2470
refl 2483
law 2486
subst 2485 797 2314 2368 2487
= 2307 1
+ 352 2447
spec 2464 2447 2465
= 2307 2346
spec 2366 5 2367
refl 1675
law 2494
subst 2492 811 2447 2493 2495
subst 2489 2490 2451 2491 2496
subst 2442 1675 2451 2497 2444
subst 2309 2483 2452 2488 2498
subst 2309 2452 2449 2482 2499
subst 2450 2306 2449 2500 2444
+ 2448 2447
+ 2324 677
+ 2503 2453
= 2504 1
+ 2314 2451
+ 2324 2461
+ 2324 1
+ 2453 2508
= 2507 2509
* 123 987
+ 2511 8
+ 2511 1
+ 5 2513
= 2512 2514
all 2515
spec 34 2314 742
spec 2516 2447 2517
spec 2510 352 2518
+ 2314 2490
+ 677 2453
+ 2324 2521
= 2522 2508
refl 2520
law 2524
subst 2523 2490 2451 2491 2525
+ 2503 1
+ 2324 2346
= 2527 2528
+ 2511 5
+ 2530 1
= 2531 2512
all 2532
spec 23 2314 742
spec 2533 352 2534
spec 2529 2447 2535
subst 2505 2520 2506 2526 2536
subst 2505 2506 2449 2519 2537
+ 2448 811
+ 2503 2297
= 2540 2527
refl 2539
law 2542
subst 2541 811 2447 2493 2543
+ 1 2297
= 2304 2545
= 2303 1
= 2303 2346
refl 2300
law 2549
subst 2548 797 2314 2368 2550
subst 2547 2457 2448 2466 2551
refl 2301
law 2553
subst 2546 2300 2448 2552 2554
subst 2305 2539 2502 2544 2555
subst 2305 2502 2449 2538 2556
subst 2305 2449 2306 2501 2557
subst 2305 2306 2290 2446 2558
= 2298 2545
refl 2295
law 2561
subst 2560 2294 2300 742 2562
subst 2299 2301 2290 2559 2563
* 108 749
+ 2565 677
+ 2447 2566
= 1 2298
+ 2566 2447
* 123 792
+ 2570 749
+ 2571 2453
= 2572 1
+ 2447 677
+ 2565 2574
+ 2570 2461
+ 2570 1
+ 2453 2577
= 2576 2578
* 352 987
+ 2580 8
+ 2580 1
+ 5 2582
= 2581 2583
all 2584
spec 34 2565 742
spec 2585 2447 2586
spec 2579 677 2587
+ 677 2447
+ 2565 2589
+ 749 2453
+ 2570 2591
= 2592 2577
+ 749 1
+ 1 749
= 2594 2595
spec 15 677 742
spec 2596 2447 2597
refl 2590
law 2599
subst 2593 2589 2574 2598 2600
+ 2571 1
+ 2570 2594
= 2602 2603
+ 2580 5
+ 2605 1
= 2606 2581
all 2607
spec 23 2565 742
spec 2608 677 2609
spec 2604 2447 2610
subst 2573 2590 2575 2601 2611
subst 2573 2575 2567 2588 2612
+ 2566 811
+ 2571 2297
= 2615 2602
refl 2614
law 2617
subst 2616 811 2447 2493 2618
= 2296 1
+ 677 2565
spec 2596 2565 2597
= 2296 2594
spec 2366 108 2367
refl 2294
law 2625
subst 2623 965 2565 2624 2626
subst 2620 2621 2566 2622 2627
subst 2560 2294 2566 2628 2562
subst 2299 2614 2569 2619 2629
subst 2299 2569 2567 2613 2630
subst 2568 2295 2567 2631 2562
+ 2447 2565
+ 677 2633
+ 2453 2570
+ 749 2635
= 2636 1
+ 2447 2621
+ 749 2570
+ 2453 2639
= 2640 2461
refl 2638
law 2642
subst 2641 2621 2566 2622 2643
+ 749 2461
+ 2453 2594
= 2645 2646
+ 792 8
+ 792 1
+ 5 2649
= 2648 2650
all 2651
spec 34 677 742
spec 2652 2447 2653
spec 2647 2565 2654
subst 2637 2638 2567 2644 2655
= 2281 2594
= 2280 1
* 749 560
* 792 475
= 2660 1
+ 811 965
+ 2297 992
= 2663 1
+ 2447 965
+ 2453 992
= 2666 2461
refl 2665
law 2668
subst 2667 965 2565 2624 2669
+ 1 992
= 2663 2671
refl 2662
law 2673
subst 2672 811 2447 2493 2674
subst 2664 2665 2633 2670 2675
* 792 25
+ 2297 1006
= 2677 2678
spec 2385 5 2386
spec 2679 108 2680
subst 2661 2662 2633 2676 2681
= 2280 1006
+ 1 123
= 124 2684
spec 15 108 742
spec 2685 5 2686
refl 2287
law 2688
subst 2683 131 560 2687 2689
subst 2658 2659 2633 2682 2690
refl 2288
law 2692
subst 2657 2287 2633 2691 2693
subst 2293 2634 2567 2656 2694
subst 2293 2567 2295 2632 2695
subst 2293 2295 2290 2564 2696
mp 2291 2292 2697
intro 2698
mp 2285 2286 2699
intro 2700
mp 2279 742 2701
intro 2702
gen 2703
mp 2260 742 2704
intro 2705
dne 2706
mp 2271 742 2707
intro 2708
gen 2709
mp 2263 742 2710
intro 2711
dne 2712
mp 1938 742 2713
intro 2714
gen 2715
mp 492 742 2716
intro 2717
dne 2718
mp 1930 742 2719
intro 2720
gen 2721
mp 495 742 2722
intro 2723
dne 2724
intro 2725
intro 2726
gen 2727
gen 2728
gen 2729
gen 2730
mp 601 2257 2731
intro 2732
= 8 108
imp 2734 80
all 2735
imp 2736 80
imp 2737 395
imp 117 2738
spec 210 5 742
spec 2739 1 2740
+ 5 123
= 373 2742
imp 2743 80
all 2744
imp 2745 80
imp 2746 117
imp 595 2747
+ 5 352
= 165 2749
imp 2750 80
all 2751
imp 2752 80
imp 2753 104
imp 836 2754
all 2755
spec 568 17 742
spec 2756 5 2757
spec 2748 1 2758
mp 511 2759 742
= 109 560
imp 2761 80
all 2762
imp 2763 80
= 373 123
imp 2765 80
all 2766
imp 2767 80
= 124 5
imp 2769 80
all 2770
imp 2771 80
= 373 5
imp 2773 80
all 2774
imp 2775 80
imp 2772 2776
imp 2768 2777
= 351 17
imp 2779 80
all 2780
imp 2781 80
= 351 5
imp 2783 80
all 2784
imp 2785 80
imp 104 2786
imp 2782 2787
all 2788
spec 121 6 742
spec 2789 17 2790
spec 2778 42 2791
mp 573 2792 742
spec 2762 1 742
mp 2232 2794 2394
intro 2795
mp 2764 2793 2796
mp 564 2760 2797
mp 104 2741 2798
= 7 478
imp 2800 80
all 2801
imp 2802 80
= 165 2742
imp 2804 80
all 2805
imp 2806 80
imp 2807 104
imp 588 2808
spec 2756 1 2757
spec 2809 5 2810
+ 123 479
= 847 2812
imp 2813 80
all 2814
imp 2815 80
imp 2816 80
all 2817
imp 2818 80
imp 595 2819
= 1706 1923
imp 2821 80
all 2822
imp 2823 80
imp 2824 80
all 2825
imp 2826 80
imp 836 2827
all 2828
spec 523 17 742
spec 2829 5 2830
spec 2820 1 2831
mp 511 2832 742
mp 520 2811 2833
= 109 478
imp 2835 80
all 2836
imp 2837 80
= 165 123
imp 2839 80
all 2840
imp 2841 80
imp 2772 182
imp 2842 2843
+ 5 17
= 373 17
imp 2846 80
all 2847
imp 2848 80
imp 104 2776
imp 2849 2850
all 2851
spec 121 189 742
spec 2852 17 2853
spec 2844 2845 2854
mp 246 2855 742
= 18 2845
spec 2836 5 742
spec 2392 5 2393
mp 2857 2858 2859
intro 2860
mp 2838 2856 2861
mp 2803 2834 2862
mp 200 2799 2863
intro 2864
intro 2865
intro 2866
gen 2867
gen 2868
gen 2869
mp 579 2733 2870
intro 2871
= 165 17
imp 2873 80
all 2874
imp 2875 80
spec 177 5 742
+ 560 1
= 2878 17
imp 2879 80
all 2880
imp 2881 80
= 373 475
imp 2883 80
all 2884
imp 2885 80
+ 475 1
= 2887 5
imp 2888 80
all 2889
imp 2890 80
imp 2891 2776
imp 2886 2892
spec 2789 42 2790
spec 2893 5 2894
mp 564 2895 742
imp 182 2891
imp 588 2897
+ 17 352
+ 2899 1
= 2900 5
imp 2901 80
all 2902
imp 2903 80
imp 182 2904
imp 836 2905
all 2906
spec 558 17 742
spec 2907 1 2908
spec 2898 5 2909
mp 520 2910 2833
imp 117 80
imp 2912 246
spec 348 5 742
spec 2913 1 2914
mp 196 2915 742
mp 329 2911 2916
mp 2882 2896 2917
mp 2876 2877 2918
intro 2919
dne 2920
intro 2921
intro 2922
gen 2923
gen 2924
gen 2925
mp 569 2872 2926
intro 2927
= 25 164
imp 2929 80
all 2930
imp 2931 80
= 109 224
imp 2933 80
all 2934
imp 2935 80
imp 2776 117
imp 2936 2937
= 124 17
imp 2939 80
all 2940
imp 2941 80
imp 104 2772
imp 2942 2943
all 2944
spec 121 5 742
spec 2945 6 2946
spec 2938 1 2947
spec 98 5 742
mp 2932 2948 2949
mp 182 2950 742
+ 108 123
+ 2952 1
= 2953 17
imp 2954 80
all 2955
imp 2956 80
= 155 17
imp 2958 80
all 2959
imp 2960 80
= 2953 131
imp 2962 80
all 2963
imp 2964 80
+ 123 352
+ 2966 1
= 2967 129
imp 2968 80
all 2969
imp 2970 80
= 130 5
imp 2972 80
all 2973
imp 2974 80
= 2967 5
imp 2976 80
all 2977
imp 2978 80
imp 2975 2979
imp 2971 2980
+ 352 677
+ 2982 1
= 2983 17
imp 2984 80
all 2985
imp 2986 80
= 2983 5
imp 2988 80
all 2989
imp 2990 80
imp 104 2991
imp 2987 2992
all 2993
spec 121 478 742
spec 2994 25 2995
spec 2981 5 2996
= 109 108
imp 2998 80
all 2999
imp 3000 80
= 124 123
imp 3002 80
all 3003
imp 3004 80
= 2334 5
imp 3006 80
all 3007
imp 3008 80
+ 123 5
= 2967 3010
imp 3011 80
all 3012
imp 3013 80
imp 3009 3014
imp 3005 3015
= 2334 352
imp 3017 80
all 3018
imp 3019 80
+ 352 17
+ 3021 1
+ 352 5
= 3022 3023
imp 3024 80
all 3025
imp 3026 80
imp 104 3027
imp 3020 3028
all 3029
= 2346 108
imp 3031 80
all 3032
imp 3033 80
+ 677 17
+ 3035 1
= 3036 131
imp 3037 80
all 3038
imp 3039 80
imp 104 3040
imp 3034 3041
all 3042
all 3043
spec 140 17 742
spec 3044 17 3045
spec 3030 108 3046
spec 3016 1 3047
spec 88 17 742
mp 3001 3048 3049
= 503 5
imp 3051 80
all 3052
imp 3053 80
= 479 5
imp 3055 80
all 3056
imp 3057 80
imp 188 3009
imp 3058 3059
spec 433 108 742
spec 3060 1 3061
+ 129 479
= 488 3063
imp 3064 80
all 3065
imp 3066 80
imp 3067 80
all 3068
imp 3069 80
imp 3070 3054
imp 3054 3070
imp 3072 80
imp 3071 3073
+ 3021 680
= 679 3075
imp 3076 80
all 3077
imp 3078 80
imp 3079 80
all 3080
imp 3081 80
imp 3082 3058
imp 3058 3082
imp 3084 80
imp 3083 3085
imp 3086 80
+ 533 941
= 1714 3088
imp 3089 80
all 3090
imp 3091 80
imp 3092 80
all 3093
imp 3094 80
= 680 5
imp 3096 80
all 3097
imp 3098 80
imp 3095 3099
imp 3099 3095
imp 3101 80
imp 3100 3102
imp 3103 80
all 3104
spec 548 108 742
spec 3105 17 3106
spec 3087 1 3107
mp 3071 742 742
intro 3109
intro 3110
mp 3074 3108 3111
intro 3112
dne 3113
= 1 131
refl 25
law 3116
subst 3115 25 5 742 3117
subst 1556 5 25 3118 742
mp 3070 3114 3119
mp 3054 3062 3120
mp 188 3121 742
mp 2772 3050 3122
mp 2965 2997 3123
= 131 1
imp 3125 2975
spec 106 25 742
spec 3126 5 3127
mp 101 3128 742
mp 2961 3124 3129
intro 3130
= 108 1
imp 3132 80
imp 2786 3133
spec 185 17 742
spec 3134 5 3135
mp 2849 3136 742
= 1987 1
= 1987 109
subst 1844 1 0 742 1853
refl 1976
law 3141
subst 3139 0 1 3140 3142
subst 3138 25 5 742 3143
= 1 1987
subst 3145 1976 17 1978 3142
subst 3132 1976 5 3144 3146
mp 37 3137 3147
intro 3148
mp 188 3131 3149
mp 2957 742 3150
intro 3151
gen 3152
mp 103 2951 3153
intro 3154
dne 3155
intro 3156
intro 3157
gen 3158
gen 3159
gen 3160
mp 559 2928 3161
intro 3162
+ 0 503
= 512 3164
imp 3165 80
all 3166
imp 3167 80
imp 3168 80
all 3169
imp 3170 80
+ 0 479
= 847 3172
imp 3173 80
all 3174
imp 3175 80
imp 3176 80
all 3177
imp 3178 80
imp 3179 3054
spec 473 17 742
spec 3180 1 3181
+ 533 388
+ 1987 503
= 3183 3184
imp 3185 80
all 3186
imp 3187 80
imp 3188 80
all 3189
imp 3190 80
+ 478 476
+ 1976 479
= 3192 3193
imp 3194 80
all 3195
imp 3196 80
imp 3197 80
all 3198
imp 3199 80
= 580 3172
imp 3201 80
all 3202
imp 3203 80
imp 3204 80
all 3205
imp 3206 80
imp 3200 3207
+ 475 678
+ 478 680
= 3209 3210
imp 3211 80
all 3212
imp 3213 80
imp 3214 80
all 3215
imp 3216 80
= 1659 1923
imp 3218 80
all 3219
imp 3220 80
imp 3221 80
all 3222
imp 3223 80
imp 3217 3224
all 3225
+ 475 811
+ 478 941
= 3227 3228
imp 3229 80
all 3230
imp 3231 80
imp 3232 80
all 3233
imp 3234 80
= 1518 1722
imp 3236 80
all 3237
imp 3238 80
imp 3239 80
all 3240
imp 3241 80
imp 3235 3242
all 3243
all 3244
spec 500 17 742
spec 3245 1 3246
spec 3226 0 3247
spec 3208 5 3248
+ 123 108
+ 3250 476
= 3251 581
imp 3252 80
all 3253
imp 3254 80
imp 3255 80
all 3256
imp 3257 80
+ 5 0
= 1 1976
add0 5
law 3261
refl 3259
law 3263
subst 3260 3259 5 3262 3264
refl 8
law 3266
spec 2820 8 2831
mp 541 3268 742
subst 2819 8 8 3267 3269
subst 3258 5 3259 3265 3270
mp 3191 3249 3271
mp 3171 3182 3272
intro 3273
mp 542 742 3274
= 3183 513
imp 3276 80
all 3277
imp 3278 80
imp 3279 80
all 3280
imp 3281 80
+ 3250 479
= 847 3283
imp 3284 80
all 3285
imp 3286 80
imp 3287 80
all 3288
imp 3289 80
imp 3258 3290
spec 2829 8 2830
spec 3291 5 3292
+ 123 0
+ 3294 479
= 847 3295
imp 3296 80
all 3297
imp 3298 80
imp 3299 80
all 3300
imp 3301 80
imp 3207 3200
imp 3224 3217
all 3304
imp 3242 3235
all 3306
all 3307
spec 528 17 742
spec 3308 1 3309
spec 3305 0 3310
spec 3303 5 3311
imp 3054 3179
spec 531 17 742
spec 3313 1 3314
mp 452 3315 742
mp 3171 3312 3316
subst 3302 8 8 3267 3317
subst 3258 3259 5 3262 3318
mp 3282 3293 3319
intro 3320
mp 543 3275 3321
intro 3322
gen 3323
gen 3324
gen 3325
mp 549 3163 3326
intro 3327
= 502 3164
imp 3329 80
all 3330
imp 3331 80
imp 3332 80
all 3333
imp 3334 80
+ 17 2106
= 3336 464
imp 3337 80
all 3338
imp 3339 80
spec 3333 0 742
+ 0 67
= 2039 3342
spec 3338 1 742
= 3336 1
= 144 1
+ 0 144
= 1 3347
= 3347 1
+ 0 2219
spec 3 2219 742
= 3347 2
refl 3342
law 3353
subst 3352 67 2219 2226 3354
subst 3349 3350 2219 3351 3355
subst 3348 3342 2219 3356 3354
subst 3346 2219 3342 3357 2226
= 1 144
refl 67
law 3360
subst 3359 67 5 742 3361
subst 395 67 3342 3358 3362
= 3336 25
refl 2039
law 3365
subst 3364 2038 0 2112 3366
subst 3345 3259 5 3262 3367
subst 3345 5 3342 3363 3368
mp 3343 3344 3369
intro 3370
mp 3340 3341 3371
intro 3372
mp 3335 742 3373
intro 3374
gen 3375
mp 429 742 3376
intro 3377
dne 3378
intro 3379
gen 3380
gen 3381
mp 532 3328 3382
intro 3383
+ 108 352
+ 3385 678
+ 2952 680
= 3386 3387
imp 3388 80
all 3389
imp 3390 80
imp 3391 80
all 3392
imp 3393 80
+ 123 677
+ 3395 811
+ 2966 941
= 3396 3397
imp 3398 80
all 3399
imp 3400 80
imp 3401 80
all 3402
imp 3403 80
+ 3385 754
= 3405 3387
imp 3406 80
all 3407
imp 3408 80
spec 3402 5 742
spec 3407 1 742
= 3405 1
+ 17 488
+ 352 754
+ 108 3414
= 3415 1
+ 17 489
+ 108 1659
= 3418 1
* 1 352
+ 3420 478
+ 2952 678
= 1 3422
= 3422 1
+ 478 3420
* 5 677
+ 2952 3426
= 3427 1
+ 3420 108
+ 17 3429
+ 3426 1
+ 108 3431
+ 3426 109
= 3432 3433
+ 123 8
+ 5 124
= 3435 3436
all 3437
spec 34 17 742
spec 3438 3420 3439
spec 3434 108 3440
+ 108 3420
+ 17 3442
+ 123 3426
+ 108 3444
= 3445 109
spec 2685 3420 2686
refl 3443
law 3448
subst 3446 3442 3429 3447 3449
+ 108 124
= 2953 3451
+ 3010 1
= 3453 3435
all 3454
spec 23 17 742
spec 3455 108 3456
spec 3452 3420 3457
subst 3428 3443 3430 3450 3458
subst 3428 3430 3421 3441 3459
= 3422 2953
* 1 677
= 680 3462
spec 63 352 742
spec 3463 1 3464
refl 480
law 3466
subst 3461 479 3420 3465 3467
subst 3424 3425 3421 3460 3468
subst 3423 480 3421 3469 3467
= 3418 109
= 1659 1
= 1659 124
refl 489
law 3474
subst 3473 479 3420 3465 3475
subst 3472 3442 3429 3447 3476
refl 3417
law 3478
subst 3471 489 3429 3477 3479
subst 3419 3430 3421 3441 3480
subst 3419 3421 480 3470 3481
= 3415 109
refl 3413
law 3484
subst 3483 488 489 742 3485
subst 3416 3417 480 3482 3486
* 5 352
+ 3488 475
= 1 3415
+ 3488 123
+ 17 3491
* 17 677
+ 3493 1
+ 108 3494
+ 3493 109
= 3495 3496
spec 3438 3488 3439
spec 3497 123 3498
= 3414 1
+ 123 3488
spec 2336 3488 2337
= 3414 2334
spec 3463 5 3464
refl 488
law 3505
subst 3503 476 3488 3504 3506
subst 3500 3501 3491 3502 3507
subst 3483 488 3491 3508 3485
subst 3416 3492 3489 3499 3509
subst 3490 3413 3489 3510 3485
+ 475 3488
+ 3385 3493
= 3513 1
+ 17 3501
+ 352 3493
+ 108 3516
= 3517 109
refl 3515
law 3519
subst 3518 3501 3491 3502 3520
+ 3385 1
+ 108 2334
= 3522 3523
spec 3455 123 3456
spec 3524 3488 3525
subst 3514 3515 3492 3521 3526
subst 3514 3492 3489 3499 3527
= 3405 3522
refl 477
law 3530
subst 3529 476 3488 3504 3531
subst 3412 3512 3489 3528 3532
subst 3412 3489 3413 3511 3533
subst 3412 3413 480 3487 3534
mp 481 3411 3535
intro 3536
mp 3409 3410 3537
intro 3538
mp 3404 742 3539
intro 3540
gen 3541
mp 492 742 3542
intro 3543
dne 3544
mp 3394 742 3545
intro 3546
gen 3547
mp 495 742 3548
intro 3549
dne 3550
intro 3551
gen 3552
gen 3553
gen 3554
gen 3555
mp 529 3384 3556
intro 3557
= 580 2812
imp 3559 80
all 3560
imp 3561 80
imp 3562 80
all 3563
imp 3564 80
= 1659 1557
imp 3566 80
all 3567
imp 3568 80
imp 3569 80
all 3570
imp 3571 80
spec 3570 1 742
= 504 502
spec 3560 5 742
+ 123 706
= 1 3576
refl 502
law 3578
subst 3577 502 504 742 3579
mp 3574 3575 3580
intro 3581
mp 3562 3573 3582
intro 3583
mp 3572 742 3584
intro 3585
gen 3586
mp 507 742 3587
intro 3588
dne 3589
mp 3565 742 3590
intro 3591
gen 3592
mp 510 742 3593
intro 3594
dne 3595
intro 3596
gen 3597
gen 3598
gen 3599
mp 524 3558 3600
intro 3601
= 3414 681
imp 3603 80
all 3604
imp 3605 80
spec 1672 5 742
spec 3604 1 742
= 3413 3417
+ 1 3414
+ 1 1659
= 3610 3611
= 3414 1659
imp 3612 3613
+ 1 2294
= 3615 13
= 2294 5
imp 3616 3617
all 3618
spec 46 488 742
spec 3619 489 3620
spec 3614 17 3621
= 1 3418
subst 3623 3417 3421 3481 3479
subst 3424 3421 3417 3624 3469
subst 3412 480 3417 3625 742
= 1 3405
subst 3627 477 3489 3533 3531
subst 3416 3489 477 3628 3510
subst 3416 477 3417 3626 3629
mp 3609 3622 3630
mp 490 3608 3631
intro 3632
mp 3606 3607 3633
intro 3634
mp 1674 742 3635
intro 3636
gen 3637
mp 483 742 3638
intro 3639
dne 3640
mp 688 742 3641
intro 3642
gen 3643
mp 486 742 3644
intro 3645
dne 3646
intro 3647
gen 3648
gen 3649
gen 3650
gen 3651
mp 501 3602 3652
intro 3653
= 503 108
imp 3655 80
all 3656
imp 3657 80
+ 108 142
= 503 3659
imp 3660 80
all 3661
imp 3662 80
= 503 142
imp 3664 80
all 3665
imp 3666 80
= 479 3010
imp 3668 80
all 3669
imp 3670 80
= 479 123
imp 3672 80
all 3673
imp 3674 80
imp 3671 3675
imp 3058 3676
= 680 18
imp 3678 80
all 3679
imp 3680 80
= 680 17
imp 3682 80
all 3683
imp 3684 80
imp 3681 3685
imp 3099 3686
all 3687
spec 461 108 742
spec 3688 17 3689
spec 3677 144 3690
= 144 144
spec 3665 5 742
refl 144
law 3694
mp 3692 3693 3695
intro 3696
mp 3667 3691 3697
= 306 463
spec 3661 1 742
= 388 1
= 1 3659
refl 463
law 3703
subst 3702 463 464 742 3704
+ 0 388
= 1 3706
= 3706 1
+ 0 2223
spec 3 2223 742
= 3706 2
* 1 123
= 503 3712
spec 63 108 742
spec 3713 1 3714
refl 464
law 3716
subst 3711 306 2223 3715 3717
subst 3708 3709 2223 3710 3718
subst 3707 464 2223 3719 3717
subst 3701 2223 464 3720 3715
subst 3701 464 463 3705 3721
mp 3699 3700 3722
intro 3723
mp 3663 3698 3724
mp 3658 742 3725
intro 3726
gen 3727
mp 467 742 3728
intro 3729
dne 3730
mp 444 742 3731
intro 3732
gen 3733
mp 470 742 3734
intro 3735
dne 3736
intro 3737
gen 3738
gen 3739
mp 474 3654 3740
intro 3741
= 306 2845
imp 3743 80
all 3744
imp 3745 80
= 503 17
imp 3747 80
all 3748
imp 3749 80
= 503 18
imp 3751 80
all 3752
imp 3753 80
imp 3754 3054
imp 3750 3755
= 479 17
imp 3757 80
all 3758
imp 3759 80
= 479 18
imp 3761 80
all 3762
imp 3763 80
imp 3764 3058
imp 3760 3765
all 3766
spec 456 17 742
spec 3767 1 3768
spec 3756 5 3769
mp 452 3770 742
spec 2232 1 2233
subst 3054 8 13 3772 742
mp 3746 3771 3773
intro 3774
intro 3775
gen 3776
gen 3777
gen 3778
mp 462 3742 3779
intro 3780
= 503 533
imp 3782 80
all 3783
= 479 108
imp 3785 80
all 3786
imp 3787 80
+ 3250 1
= 3789 123
imp 3790 80
all 3791
imp 3792 80
refl 17
law 3794
subst 304 17 0 742 3795
spec 83 123 742
subst 3099 0 17 3796 3797
intro 3798
= 109 0
imp 3800 80
all 3801
imp 3802 80
spec 439 17 742
+ 0 123
= 2953 3805
imp 3806 80
all 3807
imp 3808 80
+ 0 5
= 3453 3810
imp 3811 80
all 3812
imp 3813 80
= 124 0
imp 3815 80
all 3816
imp 3817 80
imp 3814 3818
+ 3023 1
= 3820 18
imp 3821 80
all 3822
imp 3823 80
= 2334 17
imp 3825 80
all 3826
imp 3827 80
imp 3824 3828
all 3829
spec 162 17 742
spec 3830 0 3831
spec 3819 108 3832
= 3789 3805
imp 3834 80
all 3835
imp 3836 80
= 2953 3250
imp 3838 80
all 3839
imp 3840 80
+ 352 123
= 2967 3842
imp 3843 80
all 3844
imp 3845 80
+ 3842 1
= 3847 5
imp 3848 80
all 3849
imp 3850 80
imp 3851 2979
imp 3846 3852
+ 0 108
spec 2994 533 2995
spec 3853 3854 3855
= 478 533
= 2952 1
imp 3858 2979
spec 106 478 742
spec 3859 533 3860
= 1 3250
spec 2685 17 2686
refl 533
law 3864
subst 3862 533 478 3863 3865
mp 3857 3861 3866
mp 3841 3856 3867
= 124 3805
imp 3869 80
all 3870
imp 3871 80
= 3847 352
imp 3873 80
all 3874
imp 3875 80
imp 3009 3851
imp 3876 3877
+ 677 352
+ 3879 1
= 3880 17
imp 3881 80
all 3882
imp 3883 80
= 3880 5
imp 3885 80
all 3886
imp 3887 80
imp 104 3888
imp 3884 3889
all 3890
spec 121 533 742
spec 3891 108 3892
spec 3878 3854 3893
mp 3793 3894 742
= 108 3854
imp 1380 3009
spec 106 108 742
spec 3897 3854 3898
= 1 3805
spec 3 108 742
refl 3854
law 3902
subst 3900 3854 108 3901 3903
mp 3896 3899 3904
mp 3872 3895 3905
mp 3837 3868 3906
mp 3809 3833 3907
mp 3803 3804 3908
mp 261 3799 3909
intro 3910
= 720 123
imp 3912 80
all 3913
imp 3914 80
= 3789 476
imp 3916 80
all 3917
imp 3918 80
= 3847 754
imp 3920 80
all 3921
imp 3922 80
= 755 5
imp 3924 80
all 3925
imp 3926 80
imp 3927 3851
imp 3923 3928
spec 3891 503 3892
spec 3929 108 3930
= 533 503
= 3250 1
imp 3933 3851
spec 106 533 742
spec 3934 503 3935
= 1 476
refl 503
law 3938
subst 3937 503 533 742 3939
mp 3932 3936 3940
mp 3919 3931 3941
all 709
imp 3943 80
= 720 706
imp 3945 80
all 3946
imp 3947 80
= 755 959
imp 3949 80
all 3950
imp 3951 80
+ 959 1
= 3953 5
imp 3954 80
all 3955
imp 3956 80
imp 3957 3927
imp 3952 3958
= 969 17
imp 3960 80
all 3961
imp 3962 80
= 969 5
imp 3964 80
all 3965
imp 3966 80
imp 104 3967
imp 3963 3968
all 3969
spec 121 503 742
spec 3970 388 3971
spec 3959 108 3972
= 2346 677
imp 3974 80
all 3975
imp 3976 80
= 755 678
imp 3978 80
all 3979
imp 3980 80
imp 104 3981
imp 3977 3982
= 2594 749
imp 3984 80
all 3985
imp 3986 80
= 798 811
imp 3988 80
all 3989
imp 3990 80
imp 104 3991
imp 3987 3992
all 3993
= 2649 108
imp 3995 80
all 3996
imp 3997 80
+ 2297 1
= 3999 144
imp 4000 80
all 4001
imp 4002 80
imp 104 4003
imp 3998 4004
all 4005
all 4006
spec 153 123 742
spec 4007 123 4008
spec 3994 1 4009
spec 3983 5 4010
spec 88 123 742
mp 3020 4011 4012
imp 2912 2737
spec 202 5 742
spec 4014 1 4015
mp 196 4016 742
mp 200 4013 4017
mp 3948 3973 4018
= 388 108
= 706 1
imp 4021 3957
spec 106 388 742
spec 4022 108 4023
mp 4020 4024 742
mp 3944 4019 4025
mp 3915 3942 4026
mp 3793 3911 4027
mp 3788 742 4028
intro 4029
= 680 123
imp 4031 80
all 4032
imp 4033 80
spec 4032 1 742
= 2812 3250
+ 1 678
= 4037 2684
= 678 123
imp 4038 4039
+ 1 797
= 4041 13
= 797 5
imp 4042 4043
all 4044
spec 46 479 742
spec 4045 108 4046
spec 4040 123 4047
= 679 1
+ 706 479
+ 959 678
= 4051 1
* 352 25
* 677 131
= 4054 1
= 4054 680
refl 4053
law 4057
subst 4056 25 5 742 4058
subst 4055 476 3250 742 4059
= 1 4054
* 677 109
+ 959 680
= 4062 4063
* 749 8
+ 811 941
= 4065 4066
all 4067
spec 71 352 742
spec 4068 17 4069
spec 4064 1 4070
subst 4061 4053 4050 4071 4058
subst 4052 4053 3250 4060 4072
= 679 4037
= 1 959
refl 706
law 4076
subst 4075 706 123 742 4077
refl 2812
law 4079
subst 4074 123 706 4078 4080
subst 4049 4050 3250 4073 4081
mp 4036 4048 4082
mp 3785 4035 4083
intro 4084
mp 4034 742 4085
intro 4086
gen 4087
mp 103 742 4088
intro 4089
dne 4090
mp 3788 742 4091
intro 4092
mp 196 4030 4093
intro 4094
dne 4095
mp 3788 742 4096
intro 4097
gen 4098
mp 3784 742 4099
intro 4100
dne 4101
mp 3750 742 4102
intro 4103
gen 4104
mp 443 742 4105
intro 4106
dne 4107
intro 4108
intro 4109
gen 4110
gen 4111
gen 4112
mp 457 3781 4113
intro 4114
spec 210 1 742
spec 209 0 4116
mp 438 4117 742
spec 93 1 742
mp 93 4118 4119
intro 4120
gen 4121
mp 440 4115 4122
intro 4123
= 2061 17
imp 4125 80
all 4126
imp 4127 80
= 109 144
imp 4129 80
all 4130
imp 4131 80
= 124 142
imp 4133 80
all 4134
imp 4135 80
= 143 5
imp 4137 80
all 4138
imp 4139 80
imp 4140 2772
imp 4136 4141
imp 104 3009
imp 3828 4143
all 4144
spec 121 17 742
spec 4145 67 4146
spec 4142 5 4147
= 124 388
imp 4149 80
all 4150
imp 4151 80
imp 216 4152
spec 425 17 742
spec 4153 1 4154
spec 1809 1 1810
mp 93 4156 4119
subst 187 0 1 742 1815
mp 187 742 4158
intro 4159
mp 1807 4157 4160
mp 216 4155 4161
mp 4132 4148 4162
imp 3346 4140
spec 106 67 742
spec 4164 5 4165
mp 427 4166 742
mp 4128 4163 4167
intro 4168
= 144 306
subst 4170 1 0 742 3361
subst 3346 2038 0 2112 4171
subst 395 67 0 4172 3362
mp 262 742 4173
intro 4174
mp 188 4169 4175
mp 113 742 4176
intro 4177
gen 4178
mp 429 742 4179
intro 4180
dne 4181
intro 4182
intro 4183
gen 4184
gen 4185
mp 434 4124 4186
intro 4187
* 17 51
+ 4189 1
= 4190 66
imp 4191 80
all 4192
imp 4193 80
= 25 4189
imp 4195 80
all 4196
imp 4197 80
* 108 51
= 109 4199
imp 4200 80
all 4201
imp 4202 80
+ 4199 1
= 4204 5
imp 4205 80
all 4206
imp 4207 80
imp 4208 117
imp 4203 4209
* 5 51
spec 2945 4211 2946
spec 4210 56 4212
= 5 4211
imp 395 117
spec 106 5 742
spec 4215 4211 4216
= 1 4189
spec 53 5 742
refl 4211
law 4220
subst 4218 4211 5 4219 4221
mp 4214 4217 4222
mp 4198 4213 4223
= 25 17
imp 4225 80
all 4226
imp 4227 80
= 4204 144
imp 4229 80
all 4230
imp 4231 80
imp 216 4232
imp 3001 4233
= 143 388
imp 4235 80
all 4236
imp 4237 80
imp 104 4238
imp 3005 4239
all 4240
= 2334 108
imp 4242 80
all 4243
imp 4244 80
= 707 144
imp 4246 80
all 4247
imp 4248 80
imp 104 4249
imp 4245 4250
all 4251
all 4252
spec 153 5 742
spec 4253 5 4254
spec 4241 51 4255
spec 4234 1 4256
spec 88 5 742
mp 4228 4257 4258
mp 216 4259 742
mp 4194 4224 4260
intro 4261
gen 4262
gen 4263
mp 426 4188 4264
intro 4265
imp 261 80
imp 866 261
+ 378 1
= 4269 352
imp 4270 80
imp 387 4271
imp 4272 80
imp 4273 80
all 4274
imp 4275 80
imp 871 4276
imp 4277 80
imp 4268 4278
imp 4279 80
imp 2155 277
imp 4280 4281
imp 871 4282
imp 2180 393
imp 2168 4284
imp 647 4285
all 4286
imp 2207 80
imp 246 4288
imp 4289 80
imp 2206 4290
imp 2194 4291
imp 267 4292
all 4293
all 4294
spec 412 108 742
spec 4295 17 4296
spec 4287 5 4297
spec 4283 1 4298
= 0 17
imp 4300 80
= 2 108
imp 4302 80
all 4303
imp 4304 80
spec 1809 17 1810
spec 93 17 742
mp 4305 4306 4307
subst 187 0 17 742 1815
mp 261 742 4309
intro 4310
mp 4301 4308 4311
mp 267 4299 4312
mp 284 4313 742
mp 318 4314 742
mp 248 742 742
intro 4316
intro 4317
mp 250 4315 4318
intro 4319
dne 4320
mp 248 742 4321
intro 4322
+ 272 5
= 4324 1
mp 305 742 742
intro 4326
intro 4327
mp 317 742 4328
intro 4329
dne 4330
mp 261 4331 742
spec 3 1 742
= 4324 13
= 272 1
= 272 2219
refl 66
law 4337
subst 4336 17 0 742 4338
subst 4335 624 0 1991 4339
refl 247
law 4341
subst 4334 66 0 4340 4342
subst 4325 2 1 4333 4343
subst 4325 1 108 4332 4344
mp 248 742 4345
intro 4346
mp 4267 4323 4347
intro 4348
dne 4349
intro 4350
intro 4351
gen 4352
gen 4353
gen 4354
gen 4355
mp 419 4266 4356
intro 4357
mp 281 742 742
intro 4359
intro 4360
mp 283 742 4361
intro 4362
dne 4363
mp 267 4364 742
= 4324 123
imp 4366 80
imp 2842 4367
imp 4368 80
+ 503 17
= 4370 352
imp 4371 80
all 4372
imp 4373 80
imp 4374 80
imp 2842 4375
imp 4376 80
imp 377 4372
imp 4378 80
* 352 123
+ 4380 1
= 4381 677
imp 4382 80
imp 705 4383
imp 4384 80
= 5 17
imp 4386 80
imp 3132 4387
+ 378 5
= 4389 352
imp 4390 80
imp 651 4391
imp 4392 80
+ 4380 17
= 4394 677
imp 4395 80
imp 1530 4396
imp 4397 80
= 720 677
imp 4399 80
imp 705 4400
imp 4401 80
= 123 5
imp 4403 396
imp 4404 80
imp 4402 4405
imp 4398 4406
= 351 749
imp 4408 80
all 4409
imp 4410 80
* 677 352
+ 4412 108
= 4413 749
imp 4414 80
imp 4411 4415
imp 4416 80
= 768 749
imp 4418 80
imp 753 4419
imp 4420 80
= 352 5
imp 4422 3133
imp 4423 80
imp 4421 4424
imp 4417 4425
all 4426
* 749 677
+ 4428 17
= 4429 792
imp 4430 80
imp 1138 4431
imp 4432 80
= 812 792
imp 4434 80
imp 796 4435
imp 4436 80
= 677 5
imp 4438 396
imp 4439 80
imp 4437 4440
imp 4433 4441
all 4442
all 4443
= 373 987
imp 4445 80
all 4446
imp 4447 80
+ 2302 17
= 4449 987
imp 4450 80
imp 4448 4451
imp 4452 80
= 1061 987
imp 4454 80
imp 991 4455
imp 4456 80
imp 4457 398
imp 4453 4458
all 4459
all 4460
all 4461
= 379 1027
imp 4463 80
imp 377 4464
imp 4465 80
= 389 1027
imp 4467 80
imp 387 4468
imp 4469 80
imp 4470 398
imp 4466 4471
all 4472
all 4473
all 4474
all 4475
spec 405 352 742
spec 4476 123 4477
spec 4462 108 4478
spec 4444 5 4479
spec 4427 1 4480
spec 4407 17 4481
mp 4393 4482 742
mp 4379 4483 742
mp 4386 742 742
intro 4485
intro 4486
mp 4388 4484 4487
intro 4488
dne 4489
subst 4385 5 17 4490 742
intro 4491
mp 377 742 742
mp 4371 4493 742
intro 4494
mp 4379 4492 4495
mp 383 742 4496
intro 4497
gen 4498
mp 4373 742 4499
intro 4500
dne 4501
intro 4502
mp 4374 742 742
intro 4504
intro 4505
mp 4376 742 4506
intro 4507
dne 4508
mp 4374 4503 4509
intro 4510
mp 2842 742 742
intro 4512
intro 4513
mp 4376 742 4514
intro 4515
dne 4516
mp 2842 4511 4517
intro 4518
= 5 123
imp 866 4520
imp 871 4377
imp 4522 80
imp 4521 4523
mp 4522 742 742
intro 4525
intro 4526
mp 4524 742 4527
intro 4528
dne 4529
mp 871 4530 742
mp 4377 4519 4531
intro 4532
mp 274 742 742
intro 4534
intro 4535
mp 276 742 4536
intro 4537
dne 4538
mp 274 4533 4539
intro 4540
mp 271 742 742
intro 4542
intro 4543
mp 276 742 4544
intro 4545
dne 4546
mp 271 4541 4547
intro 4548
mp 277 4549 742
mp 4369 742 4550
intro 4551
gen 4552
mp 279 4365 4553
intro 4554
dne 4555
intro 4556
intro 4557
intro 4558
gen 4559
gen 4560
gen 4561
gen 4562
mp 413 4358 4563
intro 4564
= 352 189
imp 4566 80
all 4567
spec 217 123 742
= 212 224
imp 4570 80
all 4571
imp 4572 80
= 212 350
imp 4574 80
all 4575
imp 4576 80
imp 2786 216
imp 4577 4578
imp 104 216
imp 294 4580
all 4581
spec 121 51 742
spec 4582 164 4583
spec 4579 123 4584
imp 93 222
spec 171 0 742
spec 4586 17 4587
mp 4305 4588 4307
mp 4573 4585 4589
intro 4493
intro 4591
mp 382 742 4592
intro 4593
dne 4594
mp 377 4590 4595
mp 647 4569 4596
= 123 17
imp 394 80
imp 4598 4599
imp 4600 80
= 351 6
imp 4602 80
all 4603
imp 4604 80
* 189 123
+ 4606 108
= 4607 677
imp 4608 80
imp 4605 4609
imp 4610 80
* 189 17
+ 4612 5
= 4613 677
imp 4614 80
imp 169 4615
imp 4616 80
= 109 352
imp 4618 80
all 4619
imp 4620 80
= 2346 5
imp 4622 80
all 4623
imp 4624 80
= 8 677
imp 4626 80
all 4627
imp 4628 80
= 352 1
imp 4629 4630
imp 4625 4631
spec 210 123 742
spec 4632 17 4633
= 373 164
imp 4635 80
all 4636
imp 4637 80
* 6 108
+ 4639 17
= 4640 749
+ 55 123
= 4642 749
= 8 123
imp 4644 80
all 4645
imp 4646 80
imp 4643 4647
imp 4641 4648
imp 4638 4649
= 351 224
imp 4651 80
all 4652
imp 4653 80
* 164 5
+ 4655 108
= 4656 792
* 164 1
+ 4658 352
= 4659 792
imp 4660 200
imp 4657 4661
imp 4654 4662
all 4663
+ 353 1
= 4665 350
imp 4666 80
all 4667
imp 4668 80
* 224 5
+ 4670 123
= 4671 987
+ 229 17
= 4673 987
imp 4674 200
imp 4672 4675
imp 4669 4676
all 4677
all 4678
= 359 1027
= 362 1027
imp 4681 200
imp 4680 4682
imp 357 4683
all 4684
all 4685
all 4686
= 359 1241
= 362 1241
imp 4689 200
imp 4688 4690
imp 357 4691
all 4692
all 4693
all 4694
all 4695
spec 371 677 742
spec 4696 1 4697
spec 4687 5 4698
spec 4679 108 4699
spec 4664 17 4700
spec 4650 123 4701
mp 169 4702 742
mp 4614 4703 742
mp 4608 4704 742
mp 4245 4634 4705
= 4665 164
imp 4707 80
all 4708
imp 4709 80
* 6 352
+ 4711 123
= 4712 749
+ 55 17
= 4714 749
imp 4715 4629
imp 4713 4716
imp 4710 4717
s 677
+ 4719 1
= 4720 224
imp 4721 80
all 4722
imp 4723 80
+ 4655 352
= 4725 792
+ 4658 108
= 4727 792
imp 4728 200
imp 4726 4729
imp 4724 4730
all 4731
s 749
+ 4733 1
= 4734 350
imp 4735 80
all 4736
imp 4737 80
+ 4670 677
= 4739 987
imp 4740 4675
imp 4738 4741
all 4742
all 4743
spec 4687 108 4698
spec 4744 5 4745
spec 4732 123 4746
spec 4718 17 4747
mp 4605 4748 742
mp 4608 4749 742
mp 4614 4750 742
mp 4621 4706 4751
mp 4598 742 4752
+ 4606 5
= 4607 4754
= 2684 42
imp 4756 4598
= 2335 13
imp 4758 4422
all 4759
spec 46 108 742
spec 4760 5 4761
spec 4757 4606 4762
= 4712 1
= 749 1
= 4640 4714
refl 123
law 4767
subst 921 123 17 4752 4768
refl 4613
law 4770
subst 4766 17 123 4769 4771
= 1 4640
subst 4773 4613 677 742 4771
subst 4765 4613 4754 4772 4774
subst 4764 677 4754 4775 742
mp 4755 4763 4776
mp 394 4753 4777
intro 4778
intro 4779
mp 4614 742 742
intro 4781
intro 4782
mp 4616 742 4783
intro 4784
dne 4785
mp 4614 4780 4786
intro 4787
mp 169 742 742
intro 4789
intro 4790
mp 4616 742 4791
intro 4792
dne 4793
mp 169 4788 4794
intro 4795
+ 2223 17
= 4797 749
imp 4798 80
imp 2776 4799
imp 4800 80
subst 4801 352 189 742 742
mp 4617 4796 4802
intro 4803
mp 4608 742 742
intro 4805
intro 4806
mp 4610 742 4807
intro 4808
dne 4809
mp 4608 4804 4810
intro 4811
mp 4605 742 742
intro 4813
intro 4814
mp 4610 742 4815
intro 4816
dne 4817
mp 4605 4812 4818
intro 4819
= 4665 5
imp 4821 80
all 4822
imp 4823 80
+ 3420 123
= 4825 749
imp 4826 80
imp 4824 4827
imp 4828 80
subst 4829 352 189 742 742
mp 4611 4820 4830
mp 4601 742 4831
intro 4832
gen 4833
mp 4568 4597 4834
intro 4835
dne 4836
intro 4837
intro 4838
gen 4839
gen 4840
gen 4841
gen 4842
gen 4843
gen 4844
mp 406 4565 4845
intro 4846
* 353 17
+ 4848 123
s 4849
+ 4850 1
= 4851 4849
imp 4852 80
all 4853
imp 4854 80
spec 177 359 742
* 353 5
+ 4857 108
+ 4858 1
= 4859 4849
imp 4860 80
all 4861
imp 4862 80
= 4851 4858
imp 4864 80
all 4865
imp 4866 80
* 4719 108
+ 4868 352
s 4869
+ 4870 1
* 4719 17
+ 4872 123
= 4871 4873
imp 4874 80
all 4875
imp 4876 80
+ 4873 1
= 4878 5
imp 4879 80
all 4880
imp 4881 80
= 4871 5
imp 4883 80
all 4884
imp 4885 80
imp 4882 4886
imp 4877 4887
* 4733 123
+ 4889 677
s 4890
+ 4891 1
= 4892 17
imp 4893 80
all 4894
imp 4895 80
= 4892 5
imp 4897 80
all 4898
imp 4899 80
imp 104 4900
imp 4896 4901
all 4902
s 359
spec 121 4904 742
spec 4903 362 4905
spec 4888 359 4906
+ 4848 353
+ 4908 1
= 4909 4858
imp 4910 80
all 4911
imp 4912 80
= 4851 4908
imp 4914 80
all 4915
imp 4916 80
+ 4868 4719
= 4871 4918
imp 4919 80
all 4920
imp 4921 80
+ 4918 1
= 4923 5
imp 4924 80
all 4925
imp 4926 80
imp 4927 4886
imp 4922 4928
+ 358 350
spec 4903 4930 4905
spec 4929 362 4931
+ 4848 350
+ 4933 1
= 4934 4908
imp 4935 80
all 4936
imp 4937 80
= 4851 4933
imp 4939 80
all 4940
imp 4941 80
+ 4868 353
= 4871 4943
imp 4944 80
all 4945
imp 4946 80
+ 4943 1
= 4948 5
imp 4949 80
all 4950
imp 4951 80
imp 4952 4886
imp 4947 4953
+ 358 224
spec 4903 4955 4905
spec 4954 4930 4956
= 4904 4955
= 4850 1
imp 4959 4886
spec 106 4904 742
spec 4960 4955 4961
= 1 4933
addS 358 108
law 4964
refl 4955
law 4966
subst 4963 4955 4904 4965 4967
mp 4958 4962 4968
mp 4942 4957 4969
+ 4848 1
= 4971 4848
imp 4972 80
all 4973
imp 4974 80
+ 4868 1
= 4976 4868
imp 4977 80
all 4978
imp 4979 80
+ 4868 5
= 4948 4981
imp 4982 80
all 4983
imp 4984 80
imp 4824 4985
imp 4980 4986
+ 4889 1
= 4988 4889
imp 4989 80
all 4990
imp 4991 80
+ 4889 17
+ 4993 1
+ 4889 5
= 4994 4995
imp 4996 80
all 4997
imp 4998 80
imp 104 4999
imp 4992 5000
all 5001
s 792
* 5003 352
+ 5004 1
= 5005 108
imp 5006 80
all 5007
imp 5008 80
+ 5004 17
+ 5010 1
= 5011 131
imp 5012 80
all 5013
imp 5014 80
imp 104 5015
imp 5009 5016
all 5017
all 5018
spec 140 358 742
spec 5019 358 5020
spec 5002 224 5021
spec 4987 350 5022
spec 88 358 742
mp 4975 5023 5024
mp 357 5025 742
mp 4938 4970 5026
mp 4917 4932 5027
+ 4857 1
= 5029 4858
imp 5030 80
all 5031
imp 5032 80
= 4909 4857
imp 5034 80
all 5035
imp 5036 80
= 4923 4872
imp 5038 80
all 5039
imp 5040 80
+ 4872 1
= 5042 5
imp 5043 80
all 5044
imp 5045 80
imp 5046 4927
imp 5041 5047
+ 4889 4733
+ 5049 1
= 5050 17
imp 5051 80
all 5052
imp 5053 80
= 5050 5
imp 5055 80
all 5056
imp 5057 80
imp 104 5058
imp 5054 5059
all 5060
spec 121 4930 742
spec 5061 361 5062
spec 5048 362 5063
* 353 164
+ 5065 1
= 5066 4857
imp 5067 80
all 5068
imp 5069 80
= 4909 5065
imp 5071 80
all 5072
imp 5073 80
* 4719 224
= 4923 5075
imp 5076 80
all 5077
imp 5078 80
+ 5075 1
= 5080 5
imp 5081 80
all 5082
imp 5083 80
imp 5084 4927
imp 5079 5085
* 350 6
spec 5061 5087 5062
spec 5086 361 5088
= 4930 5087
= 4908 1
imp 5091 4927
spec 106 4930 742
spec 5092 5087 5093
= 1 5065
mulS 350 5
law 5096
refl 5087
law 5098
subst 5095 5087 4930 5097 5099
mp 5090 5094 5100
mp 5074 5089 5101
= 4665 353
imp 5103 80
all 5104
imp 5105 80
= 4720 4719
imp 5107 80
all 5108
imp 5109 80
* 4719 5
= 5080 5111
imp 5112 80
all 5113
imp 5114 80
imp 2776 5115
imp 5110 5116
= 4734 4733
imp 5118 80
all 5119
imp 5120 80
* 4733 17
+ 5122 1
* 4733 5
= 5123 5124
imp 5125 80
all 5126
imp 5127 80
imp 104 5128
imp 5121 5129
all 5130
+ 5003 1
= 5132 108
imp 5133 80
all 5134
imp 5135 80
* 5003 17
+ 5137 1
= 5138 144
imp 5139 80
all 5140
imp 5141 80
imp 104 5142
imp 5136 5143
all 5144
all 5145
spec 153 350 742
spec 5146 350 5147
spec 5131 6 5148
spec 5117 1 5149
spec 88 350 742
mp 5106 5150 5151
mp 182 5152 742
mp 5070 5102 5153
mp 5037 5064 5154
= 362 362
spec 5031 17 742
refl 362
law 5158
mp 5156 5157 5159
intro 5160
mp 5033 5155 5161
mp 4913 5028 5162
mp 4867 4907 5163
= 362 359
= 4858 1
imp 5166 4882
spec 106 362 742
spec 5167 359 5168
= 1 4849
refl 359
law 5171
subst 5170 359 352 742 5172
subst 5166 352 359 5173 742
mp 5165 5169 5174
mp 4863 5164 5175
mp 4855 4856 5176
intro 5177
imp 200 80
spec 348 1 742
spec 347 5 5180
mp 5179 5181 742
mp 182 5178 5182
intro 5183
dne 5184
intro 5185
intro 5186
intro 5187
gen 5188
gen 5189
gen 5190
gen 5191
gen 5192
gen 5193
mp 372 4847 5194
intro 5195
imp 1844 80
spec 206 1 742
spec 205 5 5198
mp 200 5199 4017
spec 4215 1 4216
subst 1844 1 5 742 1853
mp 100 5201 5202
mp 104 742 5203
intro 5204
mp 5197 5200 5205
intro 5206
gen 5207
gen 5208
mp 349 5196 5209
intro 5210
imp 891 80
all 5212
imp 5213 80
imp 216 5214
spec 259 5 742
spec 5215 1 5216
mp 216 5217 4161
imp 318 80
all 5219
imp 5220 80
imp 2155 80
all 5222
imp 5223 80
spec 5222 1 742
imp 277 2155
imp 393 2180
all 5227
imp 4290 2206
all 5229
all 5230
spec 322 108 742
spec 5231 17 5232
spec 5228 5 5233
spec 5226 1 5234
mp 251 5235 742
mp 318 5225 5236
intro 5237
mp 5224 742 5238
intro 5239
gen 5240
mp 253 742 5241
intro 5242
dne 5243
mp 5221 742 5244
intro 5245
gen 5246
mp 256 5218 5247
intro 5248
dne 5249
mp 344 742 5250
intro 5251
= 5 5
imp 187 5253
+ 56 17
= 5255 17
imp 5256 80
all 5257
imp 5258 80
imp 5259 80
imp 182 5260
imp 5261 80
imp 216 5262
imp 5263 80
imp 5254 5264
imp 5265 80
spec 342 5 742
intro 1956
mp 5254 742 5268
imp 216 1807
spec 185 0 742
spec 5270 1 5271
mp 216 5272 742
mp 1806 5273 3140
intro 5274
dne 5275
intro 5276
mp 5263 5269 5277
intro 5278
mp 5266 5267 5279
intro 5280
mp 344 742 5281
intro 5282
mp 188 5252 5283
intro 5284
dne 5285
gen 5286
gen 5287
mp 346 5211 5288
intro 5289
spec 5270 17 5271
= 212 164
imp 5292 80
all 5293
imp 5294 80
imp 182 216
imp 5295 5296
spec 4582 189 4583
spec 5297 17 5298
spec 4586 1 4587
mp 93 5300 4119
mp 222 5299 5301
mp 246 742 742
intro 5303
intro 5304
mp 250 742 5305
intro 5306
dne 5307
mp 246 5302 5308
mp 267 5291 5309
mp 4300 5310 3796
intro 5311
dne 5312
intro 5313
mp 305 742 5314
mp 246 742 5308
spec 309 5 742
mp 250 742 4318
intro 5318
dne 5319
mp 248 5317 5320
intro 5321
mp 311 5316 5322
intro 5323
intro 5324
mp 315 5315 5325
intro 5326
intro 5327
gen 5328
gen 5329
gen 5330
gen 5331
mp 323 5290 5332
intro 5333
imp 2074 80
imp 393 80
all 5336
imp 5337 80
imp 871 5338
imp 5339 80
imp 867 5340
imp 5341 80
imp 5342 80
all 5343
imp 5344 80
spec 5343 5 742
imp 277 4280
imp 393 2168
all 5348
imp 4290 2194
all 5350
all 5351
spec 288 108 742
spec 5352 17 5353
spec 5349 5 5354
spec 5347 1 5355
mp 251 5356 742
mp 284 5346 5357
intro 5358
mp 5345 742 5359
intro 5360
gen 5361
mp 253 742 5362
intro 5363
dne 5364
mp 5335 742 5365
intro 5366
gen 5367
mp 256 5218 5368
intro 5369
dne 5370
mp 301 742 5371
intro 5372
= 0 0
imp 187 5374
+ 2046 1
= 5376 17
imp 5377 80
imp 329 5378
imp 5379 80
imp 5380 80
all 5381
imp 5382 80
imp 216 5383
imp 5384 80
imp 5375 5385
imp 5386 80
spec 299 0 742
intro 1815
mp 5375 742 5389
mp 5384 5390 5277
intro 5391
mp 5387 5388 5392
intro 5393
mp 301 742 5394
intro 5395
mp 188 5373 5396
intro 5397
dne 5398
gen 5399
gen 5400
mp 303 5334 5401
intro 5402
mp 263 742 5314
spec 278 1 742
mp 251 5405 742
intro 5406
intro 5407
mp 281 5404 5408
intro 5409
intro 5410
gen 5411
gen 5412
gen 5413
gen 5414
mp 289 5403 5415
intro 5416
spec 217 1 742
mp 216 5418 742
imp 2068 80
all 5420
imp 5421 80
imp 2081 80
all 5423
imp 5424 80
subst 324 5 189 742 1956
= 7 164
imp 5427 80
all 5428
imp 5429 80
+ 4658 5
= 5431 123
imp 5432 80
all 5433
imp 5434 80
imp 5435 80
imp 5430 5436
imp 5437 80
imp 5438 80
all 5439
spec 241 1 742
spec 240 17 5441
= 7 350
imp 5443 80
all 5444
imp 5445 80
+ 4670 1
= 5447 352
imp 5448 80
imp 5446 5449
imp 5450 80
imp 5451 80
all 5452
imp 5453 80
imp 5454 80
all 5455
imp 5456 80
= 7 353
imp 5458 80
all 5459
imp 5460 80
+ 358 1
= 5462 677
imp 5463 80
imp 5461 5464
imp 5465 80
imp 5466 80
all 5467
imp 5468 80
imp 5469 80
all 5470
imp 5471 80
spec 5470 1 742
= 165 224
imp 5474 80
all 5475
imp 5476 80
imp 5477 5433
imp 5478 80
spec 5452 5 742
mp 5477 742 742
mp 5432 5481 742
intro 5482
mp 5479 5480 5483
intro 5484
mp 5454 5473 5485
intro 5486
mp 5472 742 5487
intro 5488
gen 5489
mp 5434 742 5490
intro 5491
dne 5492
intro 5493
mp 5435 742 742
intro 5495
intro 5496
mp 5437 742 5497
intro 5498
dne 5499
mp 5435 5494 5500
intro 5501
mp 5430 742 742
intro 5503
intro 5504
mp 5437 742 5505
intro 5506
dne 5507
mp 5430 5502 5508
intro 5509
mp 5438 5510 742
mp 5457 742 5511
intro 5512
gen 5513
mp 5440 5442 5514
intro 5515
dne 5516
subst 5425 189 5 5426 5517
mp 5422 742 5518
intro 5519
gen 5520
mp 192 5419 5521
intro 5522
dne 5523
intro 5524
gen 5525
gen 5526
mp 260 5417 5527
intro 5528
= 230 164
imp 5530 80
all 5531
imp 5532 80
imp 5533 80
imp 228 5534
imp 5535 80
imp 5536 80
all 5537
imp 5538 80
imp 240 5539
all 5540
= 5431 0
imp 5542 80
all 5543
imp 5544 80
imp 5545 80
imp 5430 5546
imp 5547 80
imp 5548 80
all 5549
imp 5550 80
ind 240
+ 55 0
= 5553 0
imp 5554 80
all 5555
imp 5556 80
imp 5557 80
imp 222 5558
imp 5559 80
spec 5549 0 742
spec 222 1 742
mp 222 742 5562
* 189 0
+ 5564 0
= 5565 0
spec 5555 0 742
* 6 0
+ 5568 0
= 5569 1
mul0 189
law 5571
add0 5564
law 5573
subst 5570 5564 0 5572 5574
mp 5566 5567 5575
intro 5576
mp 5557 5563 5577
intro 5578
mp 5560 5561 5579
intro 5580
mp 5551 5552 5581
+ 361 5
= 5583 224
imp 5584 80
all 5585
imp 5586 80
imp 5587 80
imp 5446 5588
imp 5589 80
imp 5590 80
all 5591
imp 5592 80
mp 234 742 742
intro 5594
intro 5595
mp 236 742 5596
intro 5597
dne 5598
* 353 1
+ 5600 5
= 5601 350
imp 5602 80
all 5603
imp 5604 80
imp 5605 80
imp 5461 5606
imp 5607 80
imp 5608 80
all 5609
imp 5610 80
= 6 224
imp 5612 80
s 164
+ 5614 1
= 5615 350
imp 5616 80
all 5617
imp 5618 80
+ 361 164
= 5620 224
imp 5621 80
all 5622
imp 5623 80
imp 5624 80
imp 5619 5625
imp 5626 80
spec 5609 6 742
= 165 350
imp 5629 80
all 5630
imp 5631 80
= 164 1
imp 5633 80
s 224
+ 5635 1
= 5636 5
imp 5637 80
all 5638
imp 5639 80
imp 5634 5640
imp 2776 5641
spec 206 6 742
spec 5642 224 5643
mp 5632 5644 742
mp 5613 5645 742
mp 5619 742 5646
+ 229 6
= 5648 164
spec 5622 1 742
+ 358 164
= 5651 1
s 230
+ 358 17
s 5654
= 5655 189
refl 5653
law 5657
subst 5656 230 17 742 5658
addS 229 5
law 5660
subst 5652 5653 164 5659 5661
mp 5649 5650 5662
intro 5663
mp 5624 5647 5664
intro 5665
mp 5627 5628 5666
intro 5667
mp 5611 742 5668
intro 5669
+ 361 0
= 5671 224
imp 5672 80
all 5673
imp 5674 80
imp 5675 80
imp 4577 5676
imp 5677 80
spec 5609 0 742
spec 222 108 742
mp 4577 742 5680
* 224 189
+ 5682 0
= 5683 164
spec 5673 189 742
+ 5087 0
= 5686 1
+ 229 224
= 4930 1
+ 61 1
+ 61 164
= 5690 5691
= 1 350
= 1 164
refl 6
law 5695
subst 5694 6 224 742 5696
refl 224
law 5698
subst 5693 224 6 5697 5699
+ 55 6
refl 5701
law 5702
subst 5692 6 224 5700 5703
subst 5689 5648 164 5662 5704
mulS 224 1
law 5706
add0 5682
law 5708
subst 5687 5682 5688 5707 5709
subst 5687 5688 164 5705 5710
mp 5684 5685 5711
intro 5712
mp 5675 5681 5713
intro 5714
mp 5678 5679 5715
intro 5716
mp 5611 742 5717
intro 5718
mp 5613 5670 5719
intro 5720
dne 5721
mp 5611 742 5722
intro 5723
gen 5724
mp 233 5599 5725
intro 5726
dne 5727
intro 5728
mp 228 742 742
intro 5730
intro 5731
mp 236 742 5732
intro 5733
dne 5734
mp 228 5729 5735
mp 5593 742 5736
intro 5737
gen 5738
mp 239 742 5739
intro 5740
dne 5741
intro 5742
gen 5743
mp 5541 5582 5744
gen 5745
mp 242 5529 5746
intro 5747
gen 5301
mp 223 5748 5749
intro 5750
spec 194 1 742
mp 188 5752 5275
intro 5753
gen 5754
mp 218 5751 5755
intro 5756
spec 2789 1 2790
spec 2851 5 5758
imp 396 2776
imp 117 5760
spec 206 5 742
spec 5761 1 5762
mp 104 5763 742
mp 183 5764 742
mp 182 5759 5765
mp 200 5766 742
mp 2876 2877 5767
intro 5768
dne 5769
intro 5770
intro 5771
gen 5772
gen 5773
mp 211 5757 5774
intro 5775
mp 188 5752 742
= 351 108
imp 5778 80
all 5779
imp 5780 80
spec 5779 1 742
+ 350 5
= 5783 1
= 1 129
refl 131
law 5786
subst 5785 131 17 742 5787
subst 304 17 131 5788 3795
= 5783 124
+ 51 2391
+ 108 189
+ 123 6
= 1 5793
= 5793 1
+ 108 212
+ 51 5
+ 123 5797
= 5798 1
+ 51 109
+ 51 3010
= 5801 212
spec 2685 1 2686
refl 5800
law 5804
subst 5802 109 2391 5803 5805
+ 123 212
+ 51 124
= 5807 5808
+ 352 8
+ 5 2334
= 5810 5811
all 5812
spec 34 108 742
spec 5813 51 5814
spec 5809 1 5815
subst 5799 5800 5791 5806 5816
= 5793 124
= 6 1
+ 1 51
spec 15 1 742
spec 14 51 5821
+ 5 51
= 1 5823
= 5823 1
+ 1 0
s 5826
s 3259
= 5828 189
add0 1
law 5830
refl 5827
law 5832
subst 5829 5826 1 5831 5833
addS 1 0
law 5835
subst 5825 5827 189 5834 5836
refl 5820
law 5838
subst 5824 5820 189 5837 5839
subst 5819 5820 212 5822 5840
refl 5792
law 5842
subst 5818 189 212 5841 5843
subst 5795 5796 5791 5817 5844
subst 5794 5792 5791 5845 5843
+ 51 108
+ 5847 1
+ 51 123
+ 5849 5
= 5850 1
+ 5849 1
= 5852 5808
+ 5797 1
+ 51 8
= 5854 5855
all 5856
spec 23 51 742
spec 5857 108 5858
spec 5853 1 5859
subst 5851 5800 5791 5806 5860
= 5783 13
= 350 1
+ 108 51
spec 2685 51 2686
+ 123 51
= 1 5866
= 5866 1
s 1987
s 3294
= 5870 189
refl 5869
law 5872
subst 5871 1987 108 1989 5873
addS 108 0
law 5875
subst 5868 5869 224 5874 5876
refl 5864
law 5878
subst 5867 5864 224 5877 5879
subst 5863 5864 5847 5865 5880
refl 373
law 5882
subst 5862 224 5847 5881 5883
subst 5784 5848 5791 5861 5884
subst 5784 5791 5792 5846 5885
subst 5790 189 5 5426 5886
subst 5784 131 17 5789 5887
mp 2846 5782 5888
intro 5889
mp 5781 742 5890
intro 5891
gen 5892
mp 192 5777 5893
intro 5894
dne 5895
mp 2849 742 5896
intro 5897
= 108 109
subst 5899 0 1 3140 3146
subst 3132 25 5 742 5900
mp 37 742 5901
intro 5902
dne 5903
mp 2849 742 5904
intro 5905
mp 188 5898 5906
intro 5907
dne 5908
mp 2849 742 5909
intro 5910
gen 5911
mp 103 742 5912
intro 5913
dne 5914
intro 5915
intro 5916
gen 5917
gen 5918
mp 207 5776 5919
intro 5920
imp 182 80
= 8 164
imp 5923 80
all 5924
imp 5925 80
imp 5922 5926
all 5927
imp 202 5928
all 5929
imp 93 80
imp 5931 438
all 5932
ind 202
mp 93 742 4119
intro 5935
dne 5936
intro 5937
gen 5938
mp 5933 5934 5939
= 25 224
imp 5941 80
all 5942
imp 5943 80
= 8 350
imp 5945 80
all 5946
imp 5947 80
spec 171 1 742
spec 170 17 5949
imp 2772 80
imp 5951 4647
spec 5952 1 742
imp 2772 4605
spec 171 17 742
spec 5954 1 5955
mp 117 5956 742
subst 2786 189 5 5426 5957
mp 2849 742 5958
intro 5959
mp 2912 5953 5960
mp 2737 5950 5961
subst 5948 189 5 5426 5962
mp 5944 742 5963
intro 5964
gen 5965
mp 192 5777 5966
intro 5967
dne 5968
mp 5926 742 5969
intro 5970
= 8 224
imp 5972 80
all 5973
imp 5974 80
spec 93 6 742
subst 5975 0 1 3140 5976
mp 5926 742 5977
intro 5978
mp 188 5971 5979
intro 5980
dne 5981
intro 5982
gen 5983
intro 5984
gen 5985
mp 5930 5940 5986
mp 203 5921 5987
intro 5988
= 189 0
imp 5990 80
= 6 189
imp 5992 80
all 5993
imp 5994 80
imp 5991 5995
imp 194 5996
all 5997
imp 5374 80
= 0 189
imp 6000 80
all 6001
imp 6002 80
imp 5999 6003
ind 194
mp 5374 742 1815
intro 6006
dne 6007
intro 6008
mp 6004 6005 6009
= 189 189
spec 5993 1 742
refl 189
law 6013
mp 6011 6012 6014
intro 6015
intro 6016
intro 6017
gen 6018
mp 5998 6010 6019
mp 195 5989 6020
intro 6021
mp 182 5759 742
spec 106 1 742
spec 105 5 6024
mp 1844 6025 1957
mp 200 6023 6026
mp 2876 2877 6027
intro 6028
intro 6029
gen 6030
gen 6031
mp 186 6022 6032
intro 6033
nz 1
law 6035
+ 5 189
= 6037 3259
+ 1 6
= 6039 5826
= 6 0
imp 6040 6041
+ 1 164
= 6043 13
= 164 5
imp 6044 6045
all 6046
spec 46 189 742
spec 6047 0 6048
spec 6042 5 6049
+ 17 6
= 6051 1
+ 164 5
= 6053 1
subst 6054 5 3259 3265 742
+ 51 13
= 1 6053
+ 51 17
+ 6058 5
= 6059 1
+ 51 18
= 6061 212
refl 5855
law 6063
subst 6062 8 13 3772 6064
+ 6058 1
+ 51 25
= 6066 6067
spec 5857 5 5858
spec 6068 1 6069
subst 6060 5855 6056 6065 6070
= 6053 13
spec 2232 51 2233
+ 17 51
= 1 6074
= 6074 1
s 1976
= 6077 189
refl 5828
law 6079
subst 6078 3259 5 3262 6080
addS 5 0
law 6082
subst 6076 5828 6 6081 6083
refl 5823
law 6085
subst 6075 5823 6 6084 6086
subst 5633 5823 5797 6073 6087
refl 7
law 6089
subst 6072 6 5797 6088 6090
subst 6054 5854 6056 6071 6091
subst 6057 7 6056 6092 6090
+ 5 212
+ 17 5797
= 6095 1
+ 17 212
= 6097 6067
+ 108 8
+ 5 109
= 6099 6100
all 6101
spec 34 5 742
spec 6102 51 6103
spec 6098 1 6104
subst 6096 5855 6056 6065 6105
= 6051 25
refl 6037
law 6108
subst 6107 189 212 5841 6109
subst 6052 6094 6056 6106 6110
subst 6052 6056 7 6093 6111
subst 6052 7 3259 6055 6112
mp 6038 6050 6113
mp 5990 6036 6114
mp 80 742 6115
intro 6116
gen 6117
mp 175 742 6118
intro 6119
dne 6120
intro 6121
gen 6122
mp 178 6034 6123
intro 6124
spec 4636 1 742
+ 224 5
= 6127 189
subst 324 5 25 3118 1956
= 6127 1
+ 51 42
s 25
s 131
= 1 6133
= 6133 1
+ 42 51
+ 560 51
= 6137 1
+ 1 6058
= 6094 5855
spec 34 1 742
spec 33 51 6141
spec 6140 17 6142
+ 1 6074
+ 5 5864
= 6145 8
spec 2392 51 2393
refl 6144
law 6148
subst 6146 6074 6058 6147 6149
= 2878 6100
spec 23 1 742
spec 22 17 6152
spec 6151 51 6153
subst 6138 6144 6139 6150 6154
subst 6138 6139 6131 6143 6155
s 42
= 1 6137
+ 42 0
s 6159
+ 560 0
s 6161
= 6162 189
add0 42
law 6164
refl 6160
law 6166
subst 6163 6159 42 6165 6167
addS 42 0
law 6169
subst 6138 6160 6157 6168 6170
refl 6136
law 6172
subst 6158 6136 6157 6171 6173
= 6133 189
refl 6132
law 6176
subst 6175 25 42 2394 6177
subst 6135 6157 6136 6174 6178
subst 6135 6136 6131 6156 6179
subst 6134 6132 6131 6180 6177
+ 5847 5
= 6182 1
+ 51 131
= 6184 212
refl 6067
law 6186
subst 6185 25 42 2394 6187
= 5848 5800
spec 5857 17 5858
spec 6189 1 6190
subst 6183 6067 6131 6188 6191
= 6127 13
= 224 1
= 1 5864
= 5864 1
= 5869 189
refl 6077
law 6198
subst 6197 1976 17 1978 6199
addS 17 0
law 6201
subst 6196 6077 164 6200 6202
refl 6074
law 6204
subst 6195 6074 164 6203 6205
subst 6194 6074 6058 6147 6206
refl 165
law 6208
subst 6193 164 6058 6207 6209
subst 6130 6066 6131 6192 6210
subst 6130 6131 6132 6181 6211
subst 6128 25 5 6129 6212
mp 166 6126 6213
intro 6214
mp 4638 742 6215
intro 6216
gen 6217
mp 103 742 6218
intro 6219
dne 6220
intro 6221
gen 6222
gen 6223
mp 172 6125 6224
intro 6225
spec 126 1 742
+ 109 5
= 6228 18
= 3453 109
= 3010 108
imp 6230 6231
= 3022 8
= 3021 5
imp 6233 6234
all 6235
spec 40 109 742
spec 6236 17 6237
spec 6232 5 6238
+ 3010 17
= 6240 1
+ 1 560
+ 129 5
= 1 6243
= 6243 1
+ 475 5
= 6246 1
+ 5 2391
spec 6102 1 6103
spec 32 108 6249
+ 17 3010
= 6251 25
refl 6100
law 6253
subst 6252 109 2391 5803 6254
+ 17 124
= 2887 6256
= 155 6099
all 6258
spec 23 5 742
spec 6259 108 6260
spec 6257 1 6261
subst 6247 6100 6248 6255 6262
subst 6247 6248 6242 6250 6263
= 6243 13
refl 155
law 6266
subst 6265 131 560 2687 6267
subst 6245 2878 6242 6264 6268
subst 6244 155 6242 6269 6267
+ 2391 5
+ 2742 17
= 6272 1
+ 1 131
+ 5 129
= 6275 8
refl 6274
law 6277
subst 6276 131 560 2687 6278
+ 2742 1
= 6280 3436
spec 22 108 6152
spec 6281 5 6282
subst 6273 6274 6242 6279 6283
= 6240 42
refl 6228
law 6286
subst 6285 109 2391 5803 6287
subst 6241 6271 6242 6284 6288
subst 6241 6242 155 6270 6289
subst 6241 155 18 742 6290
mp 6229 6239 6291
mp 110 6227 6292
intro 6293
mp 128 742 6294
intro 6295
gen 6296
mp 158 742 6297
intro 6298
dne 6299
intro 6300
gen 6301
gen 6302
gen 6303
mp 163 6226 6304
intro 6305
* 352 108
+ 6307 1
= 6308 142
imp 6309 80
all 6310
imp 6311 80
* 677 123
+ 6313 1
= 6314 6307
imp 6315 80
all 6316
imp 6317 80
* 5 108
+ 6319 503
+ 6307 6320
= 6321 142
spec 6316 6320 742
* 17 123
+ 6324 61
+ 6313 6325
= 6326 2223
= 1 3035
refl 3023
law 6329
subst 6328 3023 123 742 6330
subst 921 123 3023 6331 4768
* 3035 5
+ 6324 6333
+ 6313 6334
* 3035 1
= 6335 6336
= 1 3010
refl 109
law 6339
subst 6338 109 17 742 6340
subst 304 17 109 6341 3795
= 6335 1
* 108 352
+ 6319 6344
+ 3420 6345
+ 61 6346
* 3023 109
* 3035 3010
= 1 6349
= 6349 1
* 2749 2391
+ 17 677
* 6353 2742
= 6354 1
+ 61 6319
+ 3420 6344
+ 6356 6357
* 5 17
+ 6359 6324
* 123 677
+ 3426 6361
+ 6360 6362
= 6363 1
+ 6319 6357
+ 61 6365
+ 6324 6362
+ 6359 6367
+ 6359 1
= 6368 6369
+ 6324 3431
+ 6324 1
+ 3426 6372
= 6371 6373
+ 6344 8
+ 6344 1
+ 5 6376
= 6375 6377
all 6378
spec 34 6319 742
spec 6379 3420 6380
spec 6374 6344 6381
refl 6366
law 6383
subst 6370 6365 6346 6382 6384
+ 6360 1
+ 6359 6372
= 6386 6387
* 17 108
+ 6389 5
+ 6390 1
+ 6389 8
= 6391 6392
all 6393
spec 23 61 742
spec 6394 6319 6395
spec 6388 6357 6396
subst 6364 6366 6347 6385 6397
* 5 2391
* 352 2391
+ 6399 6400
* 17 2742
* 677 2742
+ 6402 6403
= 6404 1
+ 6356 6400
+ 6360 6403
= 6407 6386
= 6403 1
+ 479 6307
+ 678 6313
= 6411 1
+ 3420 6307
+ 3426 6313
= 6414 3431
spec 3463 108 3464
refl 6413
law 6417
subst 6415 6307 6344 6416 6418
+ 1 6313
= 6411 6420
refl 6410
law 6422
subst 6421 479 3420 3465 6423
subst 6412 6413 6357 6419 6424
* 677 8
+ 678 680
= 6426 6427
spec 4068 1 4069
spec 6428 108 6429
subst 6409 6410 6357 6425 6430
refl 6406
law 6432
subst 6408 6400 6357 6431 6433
+ 1 6403
= 6404 6435
= 6402 1
+ 56 6319
+ 66 6324
+ 1 6324
= 6439 6440
= 67 2219
spec 63 5 742
spec 6442 1 6443
refl 6438
law 6445
subst 6441 56 61 6444 6446
* 108 8
+ 144 306
= 6448 6449
all 6450
spec 71 5 742
spec 6451 1 6452
spec 69 108 6453
subst 6437 6438 6356 6447 6454
refl 6401
law 6456
subst 6436 6399 6356 6455 6457
subst 6405 6406 6358 6434 6458
* 6353 1
+ 67 680
= 6460 6461
* 131 1
+ 306 56
= 6463 6464
all 6465
spec 77 5 742
spec 6466 352 6467
spec 6462 2391 6468
subst 6355 6401 6358 6459 6469
subst 6355 6358 6347 6398 6470
* 2749 109
* 6353 3010
= 6473 6460
refl 6472
law 6475
subst 6474 109 2391 5803 6476
* 1 3010
= 6349 6478
spec 2464 5 2465
refl 6348
law 6481
subst 6479 3023 2749 6480 6482
subst 6351 6472 6352 6477 6483
subst 6351 6352 6347 6471 6484
subst 6350 6348 6347 6485 6482
+ 3420 6319
+ 61 6487
+ 6344 6488
+ 3426 6324
+ 6359 6490
+ 6361 6491
= 6492 1
+ 6344 6487
+ 61 6494
+ 6361 6490
+ 6359 6496
= 6497 6369
= 6496 1
+ 6344 6319
+ 3420 6500
+ 6361 6324
+ 3426 6502
= 6503 3431
+ 6361 1
+ 1 6361
= 6505 6506
spec 15 6344 742
spec 6507 6319 6508
refl 6501
law 6510
subst 6504 6500 6345 6509 6511
+ 6361 3431
+ 3426 6505
= 6513 6514
* 352 749
+ 6516 8
+ 6516 1
+ 5 6518
= 6517 6519
all 6520
spec 34 6344 742
spec 6521 3420 6522
spec 6515 6319 6523
subst 6499 6501 6346 6512 6524
refl 6495
law 6526
subst 6498 6494 6346 6525 6527
+ 6361 6369
+ 6359 6505
= 6529 6530
spec 6521 61 6522
spec 6531 6487 6532
subst 6493 6495 6347 6528 6533
* 3023 1
+ 6319 6535
+ 6344 6536
+ 6361 6334
= 6538 6505
= 6334 1
+ 61 3420
+ 6319 6541
+ 6359 3426
+ 6324 6543
= 6544 1
+ 6319 3420
+ 61 6546
+ 6324 3426
+ 6359 6548
= 6549 6369
= 6372 6440
spec 15 6319 742
spec 6551 3420 6552
refl 6547
law 6554
subst 6550 6546 6487 6553 6555
+ 6324 6369
= 6557 6387
spec 6379 61 6380
spec 6558 3420 6559
subst 6545 6547 6488 6556 6560
= 6334 6372
= 6333 1
* 2749 1
* 6353 5
= 6565 1
+ 56 479
+ 66 678
= 6568 1
+ 61 479
+ 6359 678
= 6571 6369
refl 6570
law 6573
subst 6572 479 3420 3465 6574
= 6568 4037
refl 6567
law 6577
subst 6576 56 61 6444 6578
subst 6569 6570 6541 6575 6579
spec 6462 1 6468
subst 6566 6567 6541 6580 6581
= 6333 61
refl 6535
law 6584
subst 6583 3023 2749 6480 6585
subst 6563 6564 6541 6582 6586
refl 6536
law 6588
subst 6562 6535 6541 6587 6589
subst 6540 6542 6488 6561 6590
refl 6537
law 6592
subst 6539 6536 6488 6591 6593
+ 1 6334
= 6335 6595
+ 6307 6536
refl 6597
law 6598
subst 6596 6307 6344 6416 6599
subst 6343 6537 6489 6594 6600
subst 6343 6489 6347 6534 6601
subst 6343 6347 6348 6486 6602
subst 6337 109 17 6342 6603
subst 6327 3023 123 6332 6604
mp 6322 6323 6605
intro 6606
mp 6318 742 6607
intro 6608
gen 6609
mp 112 742 6610
intro 6611
dne 6612
mp 6312 742 6613
intro 6614
gen 6615
mp 127 742 6616
intro 6617
dne 6618
intro 6619
intro 6620
gen 6621
gen 6622
gen 6623
gen 6624
mp 154 6306 6625
intro 6626
+ 352 108
+ 6628 1
= 6629 129
imp 6630 80
all 6631
imp 6632 80
+ 677 123
+ 6634 1
= 6635 6628
imp 6636 80
all 6637
imp 6638 80
+ 6628 8
= 6640 129
spec 6637 8 742
+ 6634 18
= 6643 2391
= 6643 3036
= 6643 1
+ 5 3385
+ 1 6647
+ 3023 109
+ 3035 3010
= 1 6650
= 6650 1
+ 2749 2391
+ 6353 2742
= 6654 1
+ 1 3385
+ 5 6656
spec 32 3385 6249
+ 352 2391
+ 5 6659
+ 677 2742
+ 17 6661
= 6662 25
= 6661 1
+ 1 6628
+ 5 6634
= 6666 8
spec 2464 108 2465
refl 6665
law 6669
subst 6667 6628 3385 6668 6670
+ 749 8
+ 5 2594
= 6672 6673
all 6674
spec 34 352 742
spec 6675 1 6676
spec 2348 108 6677
subst 6664 6665 6656 6671 6678
refl 6660
law 6680
subst 6663 6659 6656 6679 6681
+ 6353 1
+ 17 2346
= 6683 6684
spec 6259 352 6260
spec 6685 2391 6686
subst 6655 6660 6657 6682 6687
subst 6655 6657 6648 6658 6688
+ 2749 109
+ 6353 3010
= 6691 6683
refl 6690
law 6693
subst 6692 109 2391 5803 6694
+ 1 3010
= 6650 6696
refl 6649
law 6698
subst 6697 3023 2749 6480 6699
subst 6652 6690 6653 6695 6700
subst 6652 6653 6648 6689 6701
subst 6651 6649 6648 6702 6699
+ 3385 13
+ 3395 2845
= 6705 1
+ 1 2749
+ 108 6707
+ 5 6353
+ 123 6709
= 6710 1
+ 108 2749
+ 1 6712
+ 123 6353
+ 5 6714
= 6715 8
+ 123 25
= 6717 6256
spec 5813 5 5814
spec 6718 352 6719
refl 6713
law 6721
subst 6716 6712 6647 6720 6722
spec 5813 1 5814
spec 3437 2749 6724
subst 6711 6713 6648 6723 6725
+ 352 13
+ 108 6727
+ 677 2845
+ 123 6729
= 6730 124
= 6729 1
+ 1 3023
+ 5 3035
= 6734 8
refl 6733
law 6736
subst 6735 3023 2749 6480 6737
spec 2348 5 6677
subst 6732 6733 6707 6738 6739
refl 6728
law 6741
subst 6731 6727 6707 6740 6742
+ 3395 1
+ 123 2346
= 6744 6745
= 3820 5810
all 6747
spec 23 108 742
spec 6748 352 6749
spec 6746 13 6750
subst 6706 6728 6708 6743 6751
subst 6706 6708 6648 6726 6752
+ 3385 8
+ 3395 18
= 6755 6744
refl 6754
law 6757
subst 6756 8 13 3772 6758
+ 1 18
= 6643 6760
refl 6640
law 6762
subst 6761 6628 3385 6668 6763
subst 6646 6754 6704 6759 6764
subst 6646 6704 6648 6753 6765
subst 6646 6648 6649 6703 6766
subst 6645 109 17 6342 6767
subst 6644 3023 123 6332 6768
mp 6641 6642 6769
intro 6770
mp 6639 742 6771
intro 6772
gen 6773
mp 112 742 6774
intro 6775
dne 6776
mp 6633 742 6777
intro 6778
gen 6779
mp 127 742 6780
intro 6781
dne 6782
intro 6783
intro 6784
gen 6785
gen 6786
gen 6787
gen 6788
mp 141 6627 6789
intro 6790
= 3435 17
spec 4243 8 742
+ 352 18
= 6794 1
= 6794 13
= 1 3021
refl 3010
law 6798
subst 6797 3010 108 742 6799
refl 108
law 6801
subst 905 108 3010 6800 6802
+ 1 2742
+ 3021 5
= 1 6805
= 6805 1
+ 2899 5
= 6808 1
+ 5 2684
spec 32 123 6249
+ 17 3023
= 6812 25
spec 2336 1 2337
refl 3436
law 6815
subst 6813 124 2684 6814 6816
+ 17 2334
= 2900 6818
spec 6259 123 6260
spec 6819 1 6820
subst 6809 3436 6810 6817 6821
subst 6809 6810 6804 6811 6822
= 6805 13
spec 2336 5 2337
refl 3453
law 6826
subst 6824 3010 2742 6825 6827
subst 6807 6280 6804 6823 6828
subst 6806 3453 6804 6829 6827
+ 123 13
+ 352 2845
= 6832 1
+ 5 3021
= 6834 8
refl 6696
law 6836
subst 6835 3010 2742 6825 6837
spec 2349 1 2350
spec 5812 5 6839
subst 6833 6696 6804 6838 6840
= 6794 2334
refl 3435
law 6843
subst 6842 8 13 3772 6844
subst 6795 6831 6804 6841 6845
subst 6795 6804 3453 6830 6846
subst 6796 3010 108 6803 6847
subst 6795 109 17 6342 6848
mp 6792 6793 6849
intro 6850
mp 4245 742 6851
intro 6852
gen 6853
mp 112 742 6854
intro 6855
dne 6856
mp 2942 742 6857
intro 6858
gen 6859
mp 112 742 6860
intro 6861
dne 6862
intro 6863
intro 6864
gen 6865
gen 6866
gen 6867
mp 122 6791 6868
intro 6869
= 3259 1
spec 102 0 742
= 1976 1
subst 6873 5 1 742 3262
mp 6871 6872 6874
intro 6875
intro 6876
gen 6877
gen 6878
mp 107 6870 6879
intro 6880
= 5820 189
spec 96 51 742
= 1 6
subst 6884 189 212 5841 6014
subst 5825 212 189 6885 5822
mp 6882 6883 6886
intro 6887
gen 6888
mp 99 6881 6889
intro 6890
spec 91 1 742
mp 3 6892 4333
intro 6893
gen 6894
mp 94 6891 6895
intro 6896
= 5826 1
spec 86 0 742
mp 6898 6899 5831
intro 6900
gen 6901
mp 89 6897 6902
intro 6903
* 1 0
= 6905 0
spec 81 0 742
mul0 1
law 6908
mp 6906 6907 6909
intro 6910
gen 6911
mp 84 6904 6912
intro 6913
* 533 5
= 6915 1
* 1 18
* 5 533
= 6918 1
+ 2219 61
+ 6319 6359
= 6921 1
+ 67 61
+ 144 6359
= 6924 2061
spec 63 1 742
spec 62 5 6926
refl 6923
law 6928
subst 6925 61 56 6927 6929
+ 1 6359
= 6921 6931
spec 62 17 6926
refl 6920
law 6934
subst 6932 2219 67 6933 6935
subst 6922 6923 74 6930 6936
* 5 109
+ 6319 56
= 6938 6939
spec 71 1 742
spec 70 17 6941
spec 6940 5 6942
subst 6919 6920 74 6937 6943
* 533 1
* 1 533
= 6945 6946
spec 63 18 742
spec 6947 1 6948
subst 6916 6917 74 6944 6949
gen 6950
gen 6951
gen 6952
mp 78 6914 6953
intro 6954
* 17 6037
* 17 189
+ 66 6957
= 6956 6958
imp 69 6959
all 6960
* 5 5826
+ 56 2046
= 6962 6963
ind 69
* 17 3259
= 6966 1
= 66 1
+ 56 0
+ 66 0
= 6970 247
= 1 2038
mul0 5
law 6973
refl 2046
law 6975
subst 6972 2046 0 6974 6976
refl 6969
law 6978
subst 6971 0 2046 6977 6979
= 1 6970
add0 56
law 6982
subst 6981 6969 56 6983 6979
subst 6968 6969 6963 6980 6984
= 6966 67
refl 6962
law 6987
subst 6986 5826 1 5831 6988
subst 6967 56 6963 6985 6989
mp 6964 6965 6990
* 108 6051
= 6992 1
* 17 9
s 18
* 108 6995
= 6996 1
+ 65 17
* 108 18
+ 6999 108
= 7000 1
+ 68 17
+ 272 144
+ 7003 108
= 7004 1
+ 67 17
+ 66 7006
+ 144 108
+ 272 7008
= 7009 273
* 108 6
= 1 7011
mulS 17 1
law 7013
refl 6957
law 7015
subst 7012 6957 7006 7014 7016
refl 7007
law 7018
subst 7010 7006 6957 7017 7019
+ 7003 1
+ 272 2061
= 7021 7022
+ 4389 1
+ 378 8
= 7024 7025
all 7026
spec 23 66 742
spec 7027 67 7028
spec 7023 17 7029
subst 7005 7007 6958 7020 7030
= 7000 2391
refl 6998
law 7033
subst 7032 65 68 742 7034
subst 7001 7002 6958 7031 7035
mulS 17 8
law 7037
subst 6997 6998 6958 7036 7038
= 6992 306
addS 5 1
law 7041
refl 6956
law 7043
subst 7040 6037 9 7042 7044
subst 6993 6994 6958 7039 7045
intro 7046
gen 7047
mp 6961 6991 7048
gen 7049
gen 7050
mp 72 6955 7051
intro 7052
* 5 189
* 189 5
= 7054 7055
imp 62 7056
all 7057
= 6905 48
ind 62
= 2046 1
= 1 624
refl 48
law 7063
subst 7062 48 0 1980 7064
subst 7061 0 48 7065 6909
mp 7059 7060 7066
* 17 6
= 7068 1
+ 56 5
+ 66 17
= 7071 1
+ 61 5
* 6 17
= 1 7074
spec 59 1 742
spec 58 5 7076
refl 7055
law 7078
subst 7075 7055 7073 7077 7079
= 7071 42
refl 7070
law 7082
subst 7081 56 61 742 7083
subst 7072 7073 7055 7080 7084
mulS 5 1
law 7086
subst 7069 7070 7055 7085 7087
intro 7088
gen 7089
mp 7058 7067 7090
gen 7091
mp 64 7053 7092
intro 7093
* 6 189
+ 7054 189
= 7095 7096
imp 58 7097
all 7098
+ 6905 0
= 5564 7100
ind 58
= 5568 1
+ 2046 0
= 1 7104
add0 6905
law 7106
refl 7100
law 7108
subst 7105 7100 6905 7107 7109
= 1 2046
refl 6905
law 7112
subst 7111 6905 0 6909 7113
subst 1806 6905 7100 7110 7114
subst 7103 0 7100 7115 5572
mp 7101 7102 7116
* 164 6
= 7118 1
+ 4655 164
= 7120 1
+ 57 6
+ 66 5
+ 7123 164
= 7124 1
+ 57 5
s 7126
+ 7123 17
s 7128
= 7129 1
+ 7070 1
s 7131
+ 7071 5
s 7133
= 7134 1
+ 7070 189
+ 7071 6
= 7137 6039
= 1 7068
refl 7054
law 7140
subst 7139 7054 7070 7087 7141
refl 7136
law 7143
subst 7138 7070 7054 7142 7144
= 1 7137
addS 7070 1
law 7147
subst 7146 7136 7132 7148 7144
subst 7135 7136 7096 7145 7149
= 7129 189
+ 7123 1
+ 247 5
= 7152 7153
+ 4324 1
+ 273 5
= 7155 7156
all 7157
spec 29 56 742
spec 7158 1 7159
spec 7154 5 7160
refl 7127
law 7162
subst 7151 7126 7131 7161 7163
subst 7130 7132 7096 7150 7164
addS 57 5
law 7166
subst 7125 7127 7096 7165 7167
= 7120 6043
subst 7169 55 57 742 5703
subst 7121 7122 7096 7168 7170
mulS 6 1
law 7172
subst 7119 5701 7096 7171 7173
intro 7174
gen 7175
mp 7099 7117 7176
gen 7177
mp 60 7094 7178
intro 7179
= 4211 1
+ 6905 1
+ 2046 5
= 7183 1
= 7183 13
refl 7182
law 7186
subst 7185 6905 0 6909 7187
subst 7184 2 1 4333 7188
mulS 1 0
law 7190
subst 7181 7182 1 7189 7191
gen 7192
mp 54 7180 7193
intro 7194
* 0 189
= 7196 0
imp 49 7197
all 7198
* 0 0
= 7200 0
ind 49
mul0 0
law 7203
mp 7201 7202 7204
* 0 6
= 7206 1
+ 48 0
+ 624 0
= 7209 1
add0 48
law 7211
subst 7210 48 0 742 7212
mulS 0 1
law 7214
subst 7207 7208 0 7213 7215
intro 7216
gen 7217
mp 7199 7205 7218
mp 50 7195 7219
intro 7220
= 109 25
imp 7222 904
= 124 8
imp 7224 4403
all 7225
spec 40 17 742
spec 7226 5 7227
spec 7223 1 7228
= 560 1
spec 14 5 5821
subst 7230 13 8 7231 742
subst 3125 42 8 7232 2394
mp 36 7229 7233
intro 7234
gen 7235
gen 7236
gen 7237
mp 47 7221 7238
intro 7239
+ 17 189
= 7241 6037
imp 7242 37
imp 38 7243
all 7244
= 3259 5826
imp 7246 100
ind 38
subst 6873 5826 1 5831 742
subst 395 3259 1 7249 3265
intro 7250
mp 7247 7248 7251
= 6132 9
inj 25 8
law 7254
+ 108 6
= 7256 1
subst 7257 6037 9 7042 742
= 1 7256
addS 17 1
law 7260
refl 7241
law 7262
subst 7259 7241 6132 7261 7263
subst 6135 7241 9 7258 7264
mp 7253 7255 7265
mp 36 742 7266
intro 7267
intro 7268
gen 7269
mp 7245 7252 7270
gen 7271
gen 7272
mp 41 7240 7273
intro 7274
+ 108 18
= 7276 1
+ 533 5
= 7278 1
+ 2845 1
+ 17 109
= 550 7281
spec 6259 17 6260
spec 7282 1 7283
= 7278 13
refl 19
law 7286
subst 7285 18 2845 2859 7287
subst 7279 7280 31 7284 7288
= 1 7278
+ 533 1
+ 108 25
= 7291 7292
spec 3455 5 3456
spec 7293 1 7294
subst 7290 19 20 7295 7287
subst 7277 19 31 7289 7296
gen 7297
gen 7298
gen 7299
mp 35 7275 7300
intro 7301
+ 17 13
+ 131 17
= 1 7304
spec 3455 1 3456
spec 6258 5 7306
refl 26
law 7308
subst 7305 26 7303 7307 7309
= 7276 109
refl 20
law 7312
subst 7311 8 13 3772 7313
subst 7277 7303 26 7310 7314
subst 7279 20 26 7315 7295
gen 7316
gen 7317
gen 7318
mp 30 7302 7319
intro 7320
+ 18 189
+ 17 6037
= 7322 7323
imp 21 7324
all 7325
+ 8 0
+ 5 5826
= 7327 7328
ind 21
+ 18 0
= 7331 1
= 18 25
= 1 3259
refl 5826
law 7335
subst 7334 5826 1 5831 7336
subst 7333 1 5826 7337 3267
add0 8
law 7339
subst 7332 8 7328 7338 7340
mp 7329 7330 7341
+ 533 6
= 7343 1
s 19
s 7278
= 7346 1
s 20
s 7276
= 7349 1
+ 17 9
+ 108 6995
= 7352 109
= 1 6051
subst 7354 6037 9 7042 6109
refl 7351
law 7356
subst 7353 9 6037 7355 7357
= 1 7352
addS 17 8
law 7360
subst 7359 7351 7348 7361 7357
subst 7350 7351 7323 7358 7362
= 7346 189
refl 7345
law 7365
subst 7364 19 20 742 7366
subst 7347 7348 7323 7363 7367
addS 18 1
law 7369
subst 7344 7345 7323 7368 7370
intro 7371
gen 7372
mp 7326 7342 7373
gen 7374
gen 7375
mp 24 7321 7376
intro 7377
+ 189 5
= 6037 7379
imp 14 7380
all 7381
= 5826 2
ind 14
= 1 3810
refl 2
law 7386
subst 7385 2 1 4333 7387
subst 6871 1 2 7388 5831
mp 7383 7384 7389
= 6995 1
s 13
+ 6 17
= 1 7393
spec 11 1 742
spec 10 5 7395
refl 7379
law 7397
subst 7394 7379 7392 7396 7398
= 6995 189
refl 9
law 7401
subst 7400 8 13 742 7402
subst 7391 7392 7379 7399 7403
subst 6052 9 7379 7404 7042
intro 7405
gen 7406
mp 7382 7390 7407
gen 7408
mp 16 7378 7409
intro 7410
+ 6 189
s 6037
= 7412 7413
imp 10 7414
all 7415
+ 189 0
= 7417 5827
ind 10
+ 6 0
= 7420 1
subst 5992 1 5826 7337 6014
add0 189
law 7423
subst 7421 189 5827 7422 7424
mp 7418 7419 7425
+ 164 6
= 7427 1
s 7
s 6053
= 7430 1
s 9
s 6995
= 7433 189
refl 7432
law 7435
subst 7434 9 6037 7355 7436
= 7430 189
refl 7429
law 7439
subst 7438 7 9 742 7440
subst 7431 7432 7413 7437 7441
addS 6 1
law 7443
subst 7428 7429 7413 7442 7444
intro 7445
gen 7446
mp 7416 7426 7447
gen 7448
mp 12 7411 7449
intro 7450
+ 0 189
= 7452 189
imp 3 7453
all 7454
+ 0 0
= 7456 0
ind 3
add0 0
law 7459
mp 7457 7458 7460
+ 0 6
= 7462 1
s 2
s 3810
= 7465 189
refl 7464
law 7467
subst 7466 2 1 742 7468
addS 0 1
law 7470
subst 7463 7464 189 7469 7471
intro 7472
gen 7473
mp 7455 7461 7474
mp 4 7451 7475"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 6
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 6 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, (((((n0 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → ((((n0 * n3) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → ((((n0 * n4) + n5) = n2) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n4))))) → (((((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → (n1 = n2)) → (((n1 = n2) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, ((((n0 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (((n0 * n3) + n5) = n1))))) → ((((n0 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (((n0 * n4) + n5) = n2))))) → (n3 = n4))))) → (((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4))))) → (n1 = n2)) ∧ ((n1 = n2) → (∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4))))))))))) :=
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
