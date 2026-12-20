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
v n2
* 17 0
+ 18 3
* 17 5
+ 20 7
= 19 21
imp 22 10
all 23
imp 24 10
imp 25 10
all 26
imp 27 10
imp 16 28
all 29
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
* 0 1
= 31 0
all 32
* 6 1
* 5 1
+ 35 1
= 34 36
all 37
all 38
* 1 5
= 35 40
all 41
all 42
* 17 8
* 17 5
* 17 1
+ 45 46
= 44 47
all 48
all 49
all 50
* 45 1
* 17 35
= 52 53
all 54
all 55
all 56
v n4
v n5
* 59 5
+ 58 60
v n3
* 59 1
+ 62 63
= 61 64
bot
imp 65 66
all 67
imp 68 66
imp 69 66
all 70
hyp
* 62 59
v n6
* 74 5
+ 73 75
* 62 58
* 74 1
+ 77 78
= 76 79
imp 80 66
all 81
imp 82 66
imp 83 66
all 84
imp 85 66
* 58 74
v n7
* 88 5
+ 87 89
* 58 59
* 88 1
+ 91 92
= 90 93
imp 94 66
all 95
imp 96 66
imp 97 66
all 98
imp 99 66
* 62 17
* 74 101
+ 73 102
= 103 79
imp 104 66
all 105
imp 106 66
spec 98 45 72
* 17 58
* 59 45
+ 109 110
* 17 62
* 59 46
+ 112 113
= 111 114
spec 105 46 72
= 103 1
* 17 61
* 74 17
+ 59 119
* 62 120
= 121 1
* 17 64
+ 58 75
* 62 124
= 125 1
* 17 59
* 1 127
+ 128 112
* 62 5
* 74 130
+ 77 131
= 1 132
= 132 1
+ 112 128
+ 77 1
+ 1 77
= 136 137
spec 15 112 72
spec 138 128 139
= 132 136
= 131 1
* 1 17
* 59 143
* 5 62
* 74 145
= 146 1
* 59 17
* 1 148
* 74 62
* 5 150
= 151 35
* 1 74
= 78 153
spec 42 59 72
spec 154 17 155
refl 149
law 157
subst 152 148 127 156 158
* 1 59
* 160 17
* 5 74
* 162 1
* 5 78
= 163 164
spec 56 1 72
spec 55 59 166
spec 165 17 167
* 63 17
* 75 62
* 1 62
= 170 171
spec 154 1 155
refl 169
law 174
subst 172 63 160 173 175
= 1 170
* 75 1
* 74 35
= 178 179
* 89 1
* 88 35
= 181 182
all 183
spec 56 59 72
spec 184 1 185
spec 180 17 186
subst 177 169 144 187 175
subst 147 169 161 176 188
subst 147 161 149 168 189
subst 147 149 128 159 190
= 131 78
* 62 1
= 193 171
spec 42 17 72
spec 194 1 195
refl 113
law 197
subst 192 46 143 196 198
subst 142 144 128 191 199
refl 114
law 201
subst 141 113 128 200 202
subst 134 135 129 140 203
subst 133 114 129 204 202
+ 160 62
* 17 206
+ 162 58
* 62 208
= 209 1
* 17 160
+ 211 112
* 62 162
+ 213 77
= 214 137
= 213 1
* 143 59
* 145 1
* 5 193
= 218 219
spec 55 17 166
spec 220 59 221
* 46 59
* 130 74
= 224 153
refl 223
law 226
subst 225 46 143 196 227
= 1 224
* 130 1
* 62 35
= 230 231
* 58 5
* 233 1
* 58 35
= 234 235
all 236
spec 56 17 72
spec 237 1 238
spec 232 59 239
subst 229 223 211 240 227
subst 216 223 217 228 241
subst 216 217 128 222 242
refl 212
law 244
subst 215 211 128 243 245
+ 162 1
* 62 247
+ 213 193
= 248 249
* 58 8
* 58 1
+ 233 252
= 251 253
all 254
spec 50 17 72
spec 255 160 256
spec 250 62 257
subst 210 212 129 246 258
= 125 193
= 124 1
+ 62 160
+ 58 1
+ 1 58
= 263 264
spec 15 62 72
spec 265 160 266
= 124 263
refl 64
law 269
subst 268 63 160 173 270
subst 261 262 206 267 271
refl 123
law 273
subst 260 64 206 272 274
subst 126 207 129 259 275
subst 126 129 114 205 276
= 121 193
refl 118
law 279
subst 278 61 64 72 280
subst 122 123 114 277 281
* 5 127
+ 283 109
= 1 121
* 5 59
+ 286 58
* 17 287
* 17 74
+ 289 59
* 62 290
= 291 1
* 17 286
+ 293 109
* 62 289
+ 295 73
+ 1 73
= 296 297
= 295 1
* 5 17
* 300 59
* 112 1
* 17 193
= 302 303
all 232
spec 56 5 72
spec 305 17 306
spec 304 59 307
* 45 59
* 101 74
= 310 153
spec 194 5 195
refl 309
law 313
subst 311 45 300 312 314
= 1 310
* 101 1
* 62 46
= 317 318
spec 237 5 238
spec 319 59 320
subst 316 309 293 321 314
subst 299 309 301 315 322
subst 299 301 283 308 323
refl 294
law 325
subst 298 293 283 324 326
+ 289 1
* 62 328
+ 295 193
= 329 330
spec 255 286 256
spec 331 58 332
subst 292 294 284 327 333
= 120 1
+ 58 286
+ 59 1
+ 1 59
= 337 338
spec 15 58 72
spec 339 286 340
= 120 337
spec 154 5 155
refl 61
law 344
subst 342 60 286 343 345
subst 335 336 287 341 346
subst 278 61 287 347 280
subst 122 288 284 334 348
subst 285 118 284 349 280
+ 109 283
+ 73 1
= 352 297
spec 15 109 72
spec 353 283 354
= 103 352
= 102 1
* 59 300
* 74 112
= 359 1
* 5 148
* 17 150
= 362 46
refl 361
law 364
subst 363 148 127 156 365
* 286 17
* 289 1
* 17 78
= 368 369
spec 305 59 306
spec 370 17 371
* 60 17
* 119 62
= 374 171
refl 373
law 376
subst 375 60 286 343 377
= 1 374
* 119 1
* 74 46
= 380 381
spec 184 5 185
spec 382 17 383
subst 379 373 358 384 377
subst 360 373 367 378 385
subst 360 367 361 372 386
subst 360 361 283 366 387
= 102 78
refl 110
law 390
subst 389 45 300 312 391
subst 357 358 283 388 392
refl 111
law 394
subst 356 110 283 393 395
subst 117 351 284 355 396
subst 117 284 118 350 397
subst 117 118 114 282 398
mp 115 116 399
intro 400
mp 107 108 401
intro 402
mp 100 72 403
intro 404
gen 405
mp 68 72 406
intro 407
dne 408
mp 86 72 409
intro 410
gen 411
mp 71 72 412
intro 413
dne 414
intro 415
gen 416
gen 417
gen 418
gen 419
intro 420
s 1
* 45 422
* 5 422
* 17 424
= 423 425
imp 54 426
all 427
* 35 0
* 1 0
* 5 430
= 429 431
ind 54
* 45 0
= 434 1
= 0 1
* 5 0
* 17 0
= 438 46
= 1 437
mul0 1
law 441
refl 430
law 443
subst 440 430 0 442 444
refl 437
law 446
subst 439 0 430 445 447
= 1 438
mul0 5
law 450
subst 449 437 0 451 447
subst 436 437 431 448 452
mul0 35
law 454
subst 435 0 431 453 455
mp 432 433 456
* 101 6
= 458 1
+ 52 45
* 101 5
+ 461 101
= 462 1
+ 53 45
* 62 45
+ 465 101
= 466 1
+ 35 5
* 17 468
+ 45 17
* 62 470
= 471 193
* 17 6
= 1 473
mulS 5 1
law 475
refl 424
law 477
subst 474 424 468 476 478
refl 469
law 480
subst 472 468 424 479 481
= 1 471
+ 45 1
* 62 484
+ 465 193
= 485 486
spec 255 35 256
spec 487 5 488
subst 483 469 464 489 481
subst 467 469 425 482 490
+ 1 101
= 462 492
refl 460
law 494
subst 493 52 53 72 495
subst 463 464 425 491 496
mulS 45 1
law 498
subst 459 460 425 497 499
intro 500
gen 501
mp 428 457 502
gen 503
gen 504
mp 57 421 505
intro 506
+ 5 422
* 17 508
* 17 422
+ 45 510
= 509 511
imp 48 512
all 513
+ 1 0
* 5 515
+ 35 437
= 516 517
ind 48
+ 5 0
* 17 520
= 521 1
= 45 1
+ 35 0
+ 45 0
= 525 484
refl 524
law 527
subst 526 0 437 452 528
= 1 525
add0 35
law 531
subst 530 524 35 532 528
subst 523 524 517 529 533
= 521 46
add0 1
law 536
refl 516
law 538
subst 535 515 1 537 539
subst 522 35 517 534 540
mp 518 519 541
+ 17 6
* 62 543
= 544 1
* 17 9
s 18
* 62 547
= 548 1
+ 44 17
* 62 18
+ 551 62
= 552 1
+ 47 17
+ 101 130
+ 555 62
= 556 1
+ 46 17
+ 45 558
+ 130 62
+ 101 560
+ 101 1
= 561 562
* 62 6
= 1 564
mulS 17 1
law 566
refl 510
law 568
subst 565 510 558 567 569
refl 559
law 571
subst 563 558 510 570 572
+ 555 1
+ 130 1
+ 101 575
= 574 576
* 58 62
+ 578 5
+ 579 1
+ 578 8
= 580 581
all 582
spec 23 45 72
spec 583 46 584
spec 577 17 585
subst 557 559 511 573 586
+ 1 62
= 552 588
refl 550
law 590
subst 589 44 47 72 591
subst 553 554 511 587 592
mulS 17 8
law 594
subst 549 550 511 593 595
= 544 193
addS 5 1
law 598
refl 509
law 600
subst 597 508 9 599 601
subst 545 546 511 596 602
intro 603
gen 604
mp 514 542 605
gen 606
gen 607
mp 51 507 608
intro 609
* 422 5
= 424 611
imp 41 612
all 613
= 430 31
ind 41
= 437 1
* 0 5
= 1 618
spec 32 1 72
refl 31
law 621
subst 619 31 0 620 622
subst 617 0 31 623 442
mp 615 616 624
= 473 1
= 470 1
+ 40 5
* 6 17
= 1 629
spec 38 1 72
spec 37 5 631
refl 611
law 633
subst 630 611 628 632 634
+ 1 17
= 470 636
refl 468
law 638
subst 637 35 40 72 639
subst 627 628 611 635 640
subst 626 468 611 641 476
intro 642
gen 643
mp 614 625 644
gen 645
mp 43 610 646
intro 647
* 6 422
+ 424 422
= 649 650
imp 37 651
all 652
* 422 0
+ 430 0
= 654 655
ind 37
* 6 0
= 658 1
+ 437 0
= 1 660
add0 430
law 662
refl 655
law 664
subst 661 655 430 663 665
subst 436 430 655 666 445
mul0 422
law 668
subst 659 0 655 667 669
mp 656 657 670
s 17
* 672 6
= 673 1
+ 34 6
* 672 5
+ 676 672
= 677 1
+ 36 6
+ 45 5
+ 680 672
= 681 1
+ 36 5
s 683
+ 680 17
s 685
= 686 1
+ 468 1
s 688
+ 470 5
s 690
= 691 1
+ 468 422
+ 470 6
+ 1 6
= 694 695
refl 693
law 697
subst 696 468 424 479 698
= 1 694
addS 468 1
law 701
subst 700 693 689 702 698
subst 692 693 650 699 703
= 686 422
+ 680 1
+ 484 5
= 706 707
+ 101 5
+ 709 1
+ 562 5
= 710 711
all 712
spec 29 35 72
spec 713 1 714
spec 708 5 715
refl 684
law 717
subst 705 683 688 716 718
subst 687 689 650 704 719
addS 36 5
law 721
subst 682 684 650 720 722
+ 1 672
= 677 724
refl 675
law 726
subst 725 34 36 72 727
subst 678 679 650 723 728
mulS 6 1
law 730
subst 674 675 650 729 731
intro 732
gen 733
mp 653 671 734
gen 735
mp 39 648 736
intro 737
* 0 422
= 739 0
imp 32 740
all 741
* 0 0
= 743 0
ind 32
mul0 0
law 746
mp 744 745 747
* 0 6
= 749 1
+ 31 0
+ 618 0
= 752 1
add0 31
law 754
subst 753 31 0 72 755
mulS 0 1
law 757
subst 750 751 0 756 758
intro 759
gen 760
mp 742 748 761
mp 33 738 762
intro 763
+ 62 17
+ 765 5
= 766 1
+ 62 18
= 768 1
+ 17 13
+ 62 5
+ 771 17
= 1 772
+ 771 1
+ 62 8
= 774 775
+ 58 5
+ 777 1
+ 58 8
= 778 779
all 780
spec 23 17 72
spec 781 1 782
spec 776 5 783
refl 26
law 785
subst 773 26 770 784 786
+ 62 1
= 768 788
= 25 636
spec 15 5 72
spec 790 1 791
refl 20
law 793
subst 789 8 13 792 794
subst 769 770 26 787 795
+ 765 1
+ 62 25
= 797 798
spec 781 5 782
spec 799 1 800
subst 767 20 26 796 801
gen 802
gen 803
gen 804
mp 30 764 805
intro 806
+ 18 422
+ 17 508
= 808 809
imp 21 810
all 811
+ 8 0
+ 5 515
= 813 814
ind 21
+ 18 0
= 817 1
= 18 25
= 1 520
refl 515
law 821
subst 820 515 1 537 822
refl 8
law 824
subst 819 1 515 823 825
add0 8
law 827
subst 818 8 814 826 828
mp 815 816 829
+ 765 6
= 831 1
s 19
s 766
= 834 1
s 20
s 768
= 837 1
+ 17 9
+ 62 547
= 840 788
= 1 543
refl 508
law 843
subst 842 508 9 599 844
refl 839
law 846
subst 841 9 508 845 847
= 1 840
addS 17 8
law 850
subst 849 839 836 851 847
subst 838 839 809 848 852
= 834 422
refl 833
law 855
subst 854 19 20 72 856
subst 835 836 809 853 857
addS 18 1
law 859
subst 832 833 809 858 860
intro 861
gen 862
mp 812 830 863
gen 864
gen 865
mp 24 807 866
intro 867
+ 422 5
= 508 869
imp 14 870
all 871
= 515 2
ind 14
= 520 1
+ 0 5
= 1 876
spec 3 1 72
refl 2
law 879
subst 877 2 1 878 880
subst 875 1 2 881 537
mp 873 874 882
= 543 1
= 547 1
s 13
+ 6 17
= 1 887
spec 11 1 72
spec 10 5 889
refl 869
law 891
subst 888 869 886 890 892
= 547 422
refl 9
law 895
subst 894 8 13 72 896
subst 885 886 869 893 897
subst 884 9 869 898 599
intro 899
gen 900
mp 872 883 901
gen 902
mp 16 868 903
intro 904
+ 6 422
s 508
= 906 907
imp 10 908
all 909
+ 422 0
s 515
= 911 912
ind 10
+ 6 0
= 915 1
= 6 422
refl 422
law 918
subst 917 1 515 823 919
add0 422
law 921
subst 916 422 912 920 922
mp 913 914 923
+ 672 6
= 925 1
s 7
+ 672 5
s 928
= 929 1
s 9
s 547
= 932 422
refl 931
law 934
subst 933 9 508 845 935
= 929 422
refl 927
law 938
subst 937 7 9 72 939
subst 930 931 907 936 940
addS 6 1
law 942
subst 926 927 907 941 943
intro 944
gen 945
mp 910 924 946
gen 947
mp 12 905 948
intro 949
+ 0 422
= 951 422
imp 3 952
all 953
+ 0 0
= 955 0
ind 3
add0 0
law 958
mp 956 957 959
+ 0 6
= 961 1
s 2
s 876
= 964 422
refl 963
law 966
subst 965 2 1 72 967
addS 0 1
law 969
subst 962 963 422 968 970
intro 971
gen 972
mp 954 960 973
mp 4 950 974"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((n3 * n1) + (n0 * n4)) = ((n3 * n2) + (n0 * n5))) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n2 + (n0 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, (((n3 * n1) + (n0 * n4)) = ((n3 * n2) + (n0 * n5)))))))))) :=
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
