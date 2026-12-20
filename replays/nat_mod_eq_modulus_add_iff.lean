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
  peanis_table% "v n3
v n4
v n1
* 1 2
+ 0 3
v n2
+ 1 5
v n0
* 1 7
+ 6 8
= 4 9
bot
imp 10 11
all 12
imp 13 11
imp 14 11
all 15
imp 16 11
+ 5 8
= 4 18
imp 19 11
all 20
imp 21 11
imp 22 11
all 23
imp 24 11
imp 17 25
imp 25 17
imp 27 11
imp 26 28
imp 29 11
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
v n4
v n5
* 62 5
+ 61 63
v n3
* 62 1
+ 65 66
= 64 67
bot
imp 68 69
all 70
imp 71 69
imp 72 69
all 73
imp 74 69
+ 65 63
+ 17 66
= 76 77
imp 78 69
all 79
imp 80 69
imp 81 69
all 82
imp 83 69
= 64 77
imp 85 69
all 86
imp 87 69
imp 88 69
all 89
imp 90 69
imp 84 91
imp 75 92
all 93
all 94
all 95
all 96
* 61 5
+ 65 98
* 61 1
+ 17 100
= 99 101
imp 102 69
all 103
imp 104 69
imp 105 69
all 106
imp 107 69
+ 17 98
+ 65 100
= 109 110
imp 111 69
all 112
imp 113 69
imp 114 69
all 115
imp 116 69
imp 108 117
all 118
all 119
all 120
+ 61 17
+ 122 100
= 99 123
imp 124 69
all 125
imp 126 69
imp 127 69
all 128
imp 129 69
imp 108 130
imp 130 108
hyp
+ 122 98
= 134 101
imp 135 69
all 136
imp 137 69
imp 138 69
all 139
imp 140 69
+ 62 65
+ 142 66
= 64 143
imp 144 69
all 145
imp 146 69
imp 147 69
all 148
imp 149 69
+ 142 63
= 151 77
imp 152 69
all 153
imp 154 69
imp 155 69
all 156
imp 157 69
imp 158 91
imp 150 159
v n6
* 161 5
+ 62 162
* 161 1
+ 65 164
= 163 165
imp 166 69
all 167
imp 168 69
imp 169 69
all 170
imp 171 69
+ 65 162
+ 17 164
= 173 174
imp 175 69
all 176
imp 177 69
imp 178 69
all 179
imp 180 69
= 163 174
imp 182 69
all 183
imp 184 69
imp 185 69
all 186
imp 187 69
imp 181 188
imp 172 189
all 190
v n7
* 192 5
+ 61 193
* 192 1
+ 65 195
= 194 196
imp 197 69
all 198
imp 199 69
imp 200 69
all 201
imp 202 69
+ 65 193
+ 17 195
= 204 205
imp 206 69
all 207
imp 208 69
imp 209 69
all 210
imp 211 69
= 194 205
imp 213 69
all 214
imp 215 69
imp 216 69
all 217
imp 218 69
imp 212 219
imp 203 220
all 221
all 222
spec 96 17 133
spec 223 5 224
spec 191 25 225
spec 160 1 226
mp 130 227 133
+ 65 5
* 65 0
+ 229 230
* 65 1
+ 5 232
= 231 233
imp 234 69
all 235
imp 236 69
spec 139 0 133
* 17 0
+ 25 239
* 17 39
+ 1 241
= 240 242
spec 235 39 133
= 231 1
+ 1 17
* 65 39
+ 5 247
= 1 248
= 248 8
spec 41 17 133
refl 242
law 252
subst 250 241 17 251 253
subst 249 242 246 254 253
+ 246 0
add0 246
law 257
+ 246 239
+ 5 65
+ 260 230
+ 260 1
= 261 262
mul0 17
law 264
refl 259
law 266
subst 263 239 0 265 267
+ 1 230
= 231 269
+ 65 1
+ 1 65
= 271 272
spec 15 17 133
spec 273 1 274
refl 240
law 276
subst 270 25 246 275 277
subst 245 259 256 268 278
subst 245 256 246 258 279
subst 245 246 242 255 280
mp 243 244 281
intro 282
mp 237 238 283
intro 284
mp 141 228 285
intro 286
mp 132 133 287
= 109 123
imp 289 69
all 290
imp 291 69
imp 292 69
all 293
imp 294 69
spec 191 1 225
spec 93 25 296
mp 108 297 133
+ 17 63
= 299 143
imp 300 69
all 301
imp 302 69
imp 303 69
all 304
imp 305 69
imp 158 306
+ 17 162
= 308 165
imp 309 69
all 310
imp 311 69
imp 312 69
all 313
imp 314 69
imp 181 315
all 316
spec 120 17 133
spec 317 25 318
spec 307 1 319
mp 141 320 285
mp 295 298 321
intro 322
mp 131 288 323
intro 324
gen 325
gen 326
gen 327
intro 328
+ 61 66
= 76 330
imp 331 69
all 332
imp 333 69
imp 334 69
all 335
imp 336 69
+ 61 162
+ 62 164
= 338 339
imp 340 69
all 341
imp 342 69
imp 343 69
all 344
imp 345 69
spec 344 1 133
= 101 99
spec 332 5 133
* 62 17
+ 61 350
= 1 351
refl 99
law 353
subst 352 99 101 133 354
mp 348 349 355
intro 356
mp 334 347 357
intro 358
mp 346 133 359
intro 360
gen 361
mp 104 133 362
intro 363
dne 364
mp 337 133 365
intro 366
gen 367
mp 107 133 368
intro 369
dne 370
intro 371
gen 372
gen 373
gen 374
mp 121 329 375
intro 376
+ 161 193
+ 61 195
= 378 379
imp 380 69
all 381
imp 382 69
imp 383 69
all 384
imp 385 69
+ 62 193
= 387 379
imp 388 69
all 389
imp 390 69
imp 391 69
all 392
v n8
* 394 5
+ 192 395
* 394 1
+ 62 397
= 396 398
imp 399 69
all 400
imp 401 69
imp 402 69
all 403
imp 404 69
v n9
* 406 5
+ 394 407
* 406 1
+ 161 409
= 408 410
imp 411 69
all 412
imp 413 69
imp 414 69
all 415
imp 416 69
* 394 122
+ 192 418
= 419 398
imp 420 69
all 421
imp 422 69
spec 415 229 133
* 192 229
+ 161 425
* 192 25
+ 61 427
= 426 428
spec 421 25 133
= 419 1
* 192 65
+ 161 432
+ 433 193
* 394 61
+ 192 435
* 394 17
+ 436 437
= 438 1
* 192 17
+ 62 440
+ 441 193
* 394 65
+ 161 443
+ 444 437
= 445 1
+ 387 440
+ 161 437
+ 448 443
= 449 1
+ 379 440
+ 62 395
+ 452 443
= 453 1
* 1 192
* 17 192
+ 456 61
+ 455 457
* 394 229
+ 62 459
= 1 460
= 460 1
+ 455 456
+ 61 463
* 5 394
* 65 394
+ 465 466
+ 62 467
= 468 1
+ 61 456
+ 455 470
+ 62 466
+ 465 472
+ 465 1
= 473 474
+ 62 1
+ 1 62
= 476 477
spec 15 61 133
spec 478 456 479
refl 471
law 481
subst 475 470 457 480 482
+ 62 474
+ 465 476
= 484 485
+ 161 8
+ 161 1
+ 5 488
= 487 489
all 490
spec 34 61 133
spec 491 455 492
spec 486 456 493
subst 469 471 458 483 494
= 460 476
= 459 1
* 192 246
* 394 260
= 499 1
+ 195 440
+ 395 443
= 502 1
+ 455 440
+ 465 443
= 505 474
* 1 394
= 397 507
spec 51 192 133
spec 508 17 509
refl 504
law 511
subst 506 440 456 510 512
+ 1 443
= 502 514
spec 508 1 509
refl 501
law 517
subst 515 195 455 516 518
subst 503 504 463 513 519
* 394 8
+ 395 397
= 521 522
* 406 8
+ 407 409
= 524 525
all 526
spec 59 192 133
spec 527 1 528
spec 523 17 529
subst 500 501 463 520 530
= 459 397
refl 427
law 533
subst 532 25 246 275 534
subst 497 498 463 531 535
refl 428
law 537
subst 496 427 463 536 538
subst 462 464 458 495 539
subst 461 428 458 540 538
+ 455 61
+ 542 456
+ 465 62
+ 544 466
= 545 1
+ 544 1
= 547 485
* 17 406
+ 549 5
+ 550 1
+ 549 8
= 551 552
all 553
spec 23 455 133
spec 554 61 555
spec 548 456 556
subst 546 471 458 483 557
+ 542 440
+ 544 443
= 560 547
refl 559
law 562
subst 561 440 456 510 563
= 453 514
= 452 1
+ 61 455
spec 478 455 479
= 452 476
refl 379
law 570
subst 569 195 455 516 571
subst 566 567 542 568 572
refl 451
law 574
subst 565 379 542 573 575
subst 454 559 543 564 576
subst 454 543 458 558 577
subst 454 458 428 541 578
= 449 514
refl 447
law 581
subst 580 387 379 133 582
subst 450 451 428 579 583
* 5 192
+ 456 62
+ 585 586
= 1 449
+ 585 62
+ 589 456
* 17 394
+ 591 161
+ 592 466
= 593 1
+ 62 456
+ 585 595
+ 161 466
+ 591 597
+ 591 1
= 598 599
+ 1 161
= 488 601
spec 15 62 133
spec 602 456 603
refl 596
law 605
subst 600 595 586 604 606
+ 592 1
+ 591 488
= 608 609
* 65 406
+ 611 5
+ 612 1
+ 611 8
= 613 614
all 615
spec 23 585 133
spec 616 62 617
spec 610 456 618
subst 594 596 587 607 619
+ 589 440
+ 592 443
= 622 608
refl 621
law 624
subst 623 440 456 510 625
= 448 1
+ 62 585
spec 602 585 603
= 448 488
spec 508 5 509
refl 387
law 632
subst 630 193 585 631 633
subst 627 628 589 629 634
subst 580 387 589 635 582
subst 450 621 590 626 636
subst 450 590 587 620 637
subst 588 447 587 638 582
+ 586 585
+ 466 161
+ 641 591
= 642 1
+ 456 589
+ 466 599
+ 466 1
+ 591 646
= 645 647
* 61 406
+ 649 8
+ 649 1
+ 5 651
= 650 652
all 653
spec 34 456 133
spec 654 585 655
spec 648 62 656
+ 456 628
+ 161 591
+ 466 659
= 660 646
refl 658
law 662
subst 661 628 589 629 663
+ 641 1
+ 466 488
= 665 666
+ 649 5
+ 668 1
= 669 650
all 670
spec 23 456 133
spec 671 62 672
spec 667 585 673
subst 643 658 644 664 674
subst 643 644 587 657 675
+ 586 193
+ 641 437
= 678 665
refl 677
law 680
subst 679 193 585 631 681
+ 1 437
= 445 683
= 444 1
= 444 488
refl 441
law 687
subst 686 440 456 510 688
subst 685 595 586 604 689
refl 442
law 691
subst 684 441 586 690 692
subst 446 677 640 682 693
subst 446 640 587 676 694
subst 446 587 447 639 695
subst 446 447 428 584 696
= 438 683
refl 434
law 699
subst 698 433 441 133 700
subst 439 442 428 697 701
* 65 192
+ 703 161
+ 585 704
= 1 438
+ 704 585
* 61 394
+ 708 192
+ 709 591
= 710 1
+ 585 161
+ 703 712
+ 708 599
+ 708 1
+ 591 715
= 714 716
* 62 406
+ 718 8
+ 718 1
+ 5 720
= 719 721
all 722
spec 34 703 133
spec 723 585 724
spec 717 161 725
+ 161 585
+ 703 727
+ 192 591
+ 708 729
= 730 715
+ 192 1
+ 1 192
= 732 733
spec 15 161 133
spec 734 585 735
refl 728
law 737
subst 731 727 712 736 738
+ 709 1
+ 708 732
= 740 741
+ 718 5
+ 743 1
= 744 719
all 745
spec 23 703 133
spec 746 161 747
spec 742 585 748
subst 711 728 713 739 749
subst 711 713 705 726 750
+ 704 193
+ 709 437
= 753 740
refl 752
law 755
subst 754 193 585 631 756
= 436 1
+ 161 703
spec 734 703 735
= 436 732
spec 508 65 509
refl 433
law 763
subst 761 432 703 762 764
subst 758 759 704 760 765
subst 698 433 704 766 700
subst 439 752 707 757 767
subst 439 707 705 751 768
subst 706 434 705 769 700
+ 585 703
+ 161 771
+ 591 708
+ 192 773
= 774 1
+ 585 759
+ 192 708
+ 591 777
= 778 599
refl 776
law 780
subst 779 759 704 760 781
+ 192 599
+ 591 732
= 783 784
+ 394 8
+ 394 1
+ 5 787
= 786 788
all 789
spec 34 161 133
spec 790 585 791
spec 785 703 792
subst 775 776 705 782 793
= 419 732
= 418 1
* 192 260
+ 17 61
* 394 798
= 799 1
+ 193 432
+ 437 435
= 802 1
+ 585 432
+ 591 435
= 805 599
refl 804
law 807
subst 806 432 703 762 808
+ 1 435
= 802 810
refl 801
law 812
subst 811 193 585 631 813
subst 803 804 771 809 814
* 394 25
+ 437 397
= 816 817
spec 527 5 528
spec 818 65 819
subst 800 801 771 815 820
= 418 397
+ 61 1
+ 1 61
= 823 824
spec 15 65 133
spec 825 5 826
refl 425
law 828
subst 822 229 260 827 829
subst 796 797 771 821 830
refl 426
law 832
subst 795 425 771 831 833
subst 431 772 705 794 834
subst 431 705 434 770 835
subst 431 434 428 702 836
mp 429 430 837
intro 838
mp 423 424 839
intro 840
mp 417 133 841
intro 842
gen 843
mp 390 133 844
intro 845
dne 846
mp 405 133 847
intro 848
gen 849
mp 393 133 850
intro 851
dne 852
mp 386 133 853
intro 854
gen 855
mp 71 133 856
intro 857
dne 858
mp 172 133 859
intro 860
gen 861
mp 74 133 862
intro 863
dne 864
intro 865
intro 866
gen 867
gen 868
gen 869
gen 870
mp 97 377 871
intro 872
s 1
+ 5 874
* 17 875
* 17 874
+ 54 877
= 876 878
imp 57 879
all 880
+ 1 0
* 5 882
* 5 0
+ 44 884
= 883 885
ind 57
+ 5 0
* 17 888
= 889 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 893 894
= 1 239
mul0 5
law 897
refl 884
law 899
subst 896 884 0 898 900
refl 892
law 902
subst 895 0 884 901 903
= 1 893
add0 44
law 906
subst 905 892 44 907 903
subst 891 892 885 904 908
= 889 55
add0 1
law 911
refl 883
law 913
subst 910 882 1 912 914
subst 890 44 885 909 915
mp 886 887 916
+ 17 6
* 65 918
= 919 1
* 17 9
s 18
* 65 922
= 923 1
+ 53 17
* 65 18
+ 926 65
= 927 1
+ 56 17
* 65 17
* 65 5
+ 930 931
+ 932 65
= 933 1
+ 55 17
+ 54 935
+ 931 65
+ 930 937
+ 930 1
= 938 939
* 65 6
= 1 941
mulS 17 1
law 943
refl 877
law 945
subst 942 877 935 944 946
refl 936
law 948
subst 940 935 877 947 949
+ 932 1
+ 931 1
+ 930 952
= 951 953
* 61 65
+ 955 5
+ 956 1
+ 955 8
= 957 958
all 959
spec 23 54 133
spec 960 55 961
spec 954 17 962
subst 934 936 878 950 963
= 927 272
refl 925
law 966
subst 965 53 56 133 967
subst 928 929 878 964 968
mulS 17 8
law 970
subst 924 925 878 969 971
= 919 232
addS 5 1
law 974
refl 876
law 976
subst 973 875 9 975 977
subst 920 921 878 972 978
intro 979
gen 980
mp 881 917 981
gen 982
gen 983
mp 60 873 984
intro 985
* 5 874
* 874 5
= 987 988
imp 50 989
all 990
* 1 0
= 992 36
ind 50
= 884 1
* 0 5
= 1 996
spec 37 1 133
refl 36
law 999
subst 997 36 0 998 1000
mul0 1
law 1002
subst 995 0 36 1001 1003
mp 993 994 1004
* 17 6
= 1006 1
+ 44 5
+ 54 17
= 1009 1
+ 49 5
* 6 17
= 1 1012
spec 47 1 133
spec 46 5 1014
refl 988
law 1016
subst 1013 988 1011 1015 1017
= 1009 246
refl 1008
law 1020
subst 1019 44 49 133 1021
subst 1010 1011 988 1018 1022
mulS 5 1
law 1024
subst 1007 1008 988 1023 1025
intro 1026
gen 1027
mp 991 1005 1028
gen 1029
mp 52 986 1030
intro 1031
* 6 874
+ 987 874
= 1033 1034
imp 46 1035
all 1036
* 874 0
+ 992 0
= 1038 1039
ind 46
* 6 0
= 1042 1
= 0 1
+ 884 0
= 1 1045
add0 992
law 1047
refl 1039
law 1049
subst 1046 1039 992 1048 1050
= 1 884
refl 992
law 1053
subst 1052 992 0 1003 1054
subst 1044 992 1039 1051 1055
mul0 874
law 1057
subst 1043 0 1039 1056 1058
mp 1040 1041 1059
s 17
* 1061 6
= 1062 1
+ 43 6
* 1061 5
+ 1065 1061
= 1066 1
+ 45 6
+ 54 5
+ 1069 1061
= 1070 1
+ 45 5
s 1072
+ 1069 17
s 1074
= 1075 1
+ 1008 1
s 1077
+ 1009 5
s 1079
= 1080 1
+ 1008 874
+ 1009 6
+ 1 6
= 1083 1084
= 1 1006
refl 987
law 1087
subst 1086 987 1008 1025 1088
refl 1082
law 1090
subst 1085 1008 987 1089 1091
= 1 1083
addS 1008 1
law 1094
subst 1093 1082 1078 1095 1091
subst 1081 1082 1034 1092 1096
= 1075 874
+ 1069 1
+ 894 5
= 1099 1100
+ 930 5
+ 1102 1
+ 939 5
= 1103 1104
all 1105
spec 29 44 133
spec 1106 1 1107
spec 1101 5 1108
refl 1073
law 1110
subst 1098 1072 1077 1109 1111
subst 1076 1078 1034 1097 1112
addS 45 5
law 1114
subst 1071 1073 1034 1113 1115
+ 1 1061
= 1066 1117
refl 1064
law 1119
subst 1118 43 45 133 1120
subst 1067 1068 1034 1116 1121
mulS 6 1
law 1123
subst 1063 1064 1034 1122 1124
intro 1125
gen 1126
mp 1037 1060 1127
gen 1128
mp 48 1032 1129
intro 1130
* 5 39
= 1132 1
+ 992 1
+ 884 5
= 1135 1
spec 3 1 133
= 1135 13
refl 1134
law 1139
subst 1138 992 0 1003 1140
subst 1136 2 1 1137 1141
mulS 1 0
law 1143
subst 1133 1134 1 1142 1144
gen 1145
mp 42 1131 1146
intro 1147
* 0 874
= 1149 0
imp 37 1150
all 1151
* 0 0
= 1153 0
ind 37
mul0 0
law 1156
mp 1154 1155 1157
* 0 6
= 1159 1
+ 36 0
+ 996 0
= 1162 1
add0 36
law 1164
subst 1163 36 0 133 1165
mulS 0 1
law 1167
subst 1160 1161 0 1166 1168
intro 1169
gen 1170
mp 1152 1158 1171
mp 38 1148 1172
intro 1173
+ 65 18
= 1175 1
+ 65 17
+ 1177 5
= 1178 1
+ 5 17
+ 1180 1
+ 17 65
+ 1182 1
+ 17 271
= 1183 1184
+ 229 1
+ 65 8
= 1186 1187
all 1188
spec 23 5 133
spec 1189 17 1190
spec 1185 1 1191
= 1178 13
spec 273 5 274
refl 19
law 1195
subst 1193 18 1180 1194 1196
subst 1179 1181 31 1192 1197
= 1 1178
+ 1177 1
+ 65 25
= 1200 1201
+ 61 5
+ 1203 1
+ 61 8
= 1204 1205
all 1206
spec 23 17 133
spec 1207 5 1208
spec 1202 1 1209
subst 1199 19 20 1210 1196
subst 1176 19 31 1198 1211
gen 1212
gen 1213
gen 1214
mp 35 1174 1215
intro 1216
+ 17 13
+ 229 17
= 1 1219
spec 1207 1 1208
spec 1188 5 1221
refl 26
law 1223
subst 1220 26 1218 1222 1224
= 1175 271
= 25 246
spec 15 5 133
spec 1227 1 1228
refl 20
law 1230
subst 1226 8 13 1229 1231
subst 1176 1218 26 1225 1232
subst 1179 20 26 1233 1210
gen 1234
gen 1235
gen 1236
mp 30 1217 1237
intro 1238
+ 18 874
+ 17 875
= 1240 1241
imp 21 1242
all 1243
+ 8 0
+ 5 882
= 1245 1246
ind 21
+ 18 0
= 1249 1
= 18 25
= 1 888
refl 882
law 1253
subst 1252 882 1 912 1254
refl 8
law 1256
subst 1251 1 882 1255 1257
add0 8
law 1259
subst 1250 8 1246 1258 1260
mp 1247 1248 1261
+ 1177 6
= 1263 1
s 19
s 1178
= 1266 1
s 20
s 1175
= 1269 1
+ 17 9
+ 65 922
= 1272 271
= 1 918
refl 875
law 1275
subst 1274 875 9 975 1276
refl 1271
law 1278
subst 1273 9 875 1277 1279
= 1 1272
addS 17 8
law 1282
subst 1281 1271 1268 1283 1279
subst 1270 1271 1241 1280 1284
= 1266 874
refl 1265
law 1287
subst 1286 19 20 133 1288
subst 1267 1268 1241 1285 1289
addS 18 1
law 1291
subst 1264 1265 1241 1290 1292
intro 1293
gen 1294
mp 1244 1262 1295
gen 1296
gen 1297
mp 24 1239 1298
intro 1299
+ 874 5
= 875 1301
imp 14 1302
all 1303
= 882 2
ind 14
= 888 1
+ 0 5
= 1 1308
refl 2
law 1310
subst 1309 2 1 1137 1311
subst 1307 1 2 1312 912
mp 1305 1306 1313
= 918 1
= 922 1
s 13
+ 6 17
= 1 1318
spec 11 1 133
spec 10 5 1320
refl 1301
law 1322
subst 1319 1301 1317 1321 1323
= 922 874
refl 9
law 1326
subst 1325 8 13 133 1327
subst 1316 1317 1301 1324 1328
subst 1315 9 1301 1329 975
intro 1330
gen 1331
mp 1304 1314 1332
gen 1333
mp 16 1300 1334
intro 1335
+ 6 874
s 875
= 1337 1338
imp 10 1339
all 1340
+ 874 0
s 882
= 1342 1343
ind 10
+ 6 0
= 1346 1
= 6 874
refl 874
law 1349
subst 1348 1 882 1255 1350
add0 874
law 1352
subst 1347 874 1343 1351 1353
mp 1344 1345 1354
+ 1061 6
= 1356 1
s 7
+ 1061 5
s 1359
= 1360 1
s 9
s 922
= 1363 874
refl 1362
law 1365
subst 1364 9 875 1277 1366
= 1360 874
refl 1358
law 1369
subst 1368 7 9 133 1370
subst 1361 1362 1338 1367 1371
addS 6 1
law 1373
subst 1357 1358 1338 1372 1374
intro 1375
gen 1376
mp 1341 1355 1377
gen 1378
mp 12 1336 1379
intro 1380
+ 0 874
= 1382 874
imp 3 1383
all 1384
+ 0 0
= 1386 0
ind 3
add0 0
law 1389
mp 1387 1388 1390
+ 0 6
= 1392 1
s 2
s 1308
= 1395 874
refl 1394
law 1397
subst 1396 2 1 133 1398
addS 0 1
law 1400
subst 1393 1394 874 1399 1401
intro 1402
gen 1403
mp 1385 1391 1404
mp 4 1381 1405"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = ((n0 + n2) + (n0 * n4))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False)) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = ((n0 + n2) + (n0 * n4))) → False)) → False) → False)) → False)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = ((n0 + n2) + (n0 * n4))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4)))))) ∧ ((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = ((n0 + n2) + (n0 * n4)))))))))) :=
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
