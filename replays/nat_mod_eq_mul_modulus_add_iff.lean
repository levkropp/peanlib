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
* 5 1
v n2
+ 6 7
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
+ 7 10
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
* 61 58
+ 118 17
+ 119 62
= 60 120
imp 121 65
all 122
imp 123 65
imp 124 65
all 125
imp 126 65
imp 87 127
imp 127 87
hyp
+ 119 59
= 131 73
imp 132 65
all 133
imp 134 65
imp 135 65
all 136
imp 137 65
v n6
* 139 5
+ 58 140
* 57 139
+ 142 61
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
* 5 61
+ 202 1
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
spec 170 1 238
mp 127 239 130
* 17 57
+ 241 5
* 57 0
+ 242 243
+ 5 96
= 244 245
imp 246 65
all 247
imp 248 65
spec 136 0 130
* 61 0
+ 203 251
* 61 5
+ 1 253
= 252 254
spec 247 5 130
= 244 1
+ 1 202
* 57 17
+ 5 259
= 1 260
= 260 8
* 1 57
= 96 263
spec 47 61 130
spec 264 5 265
refl 254
law 267
subst 262 253 202 266 268
subst 261 254 258 269 268
+ 258 0
add0 258
law 272
+ 258 251
+ 5 241
+ 275 243
+ 275 1
= 276 277
mul0 61
law 279
refl 274
law 281
subst 278 251 0 280 282
+ 1 243
= 244 284
+ 241 1
+ 1 241
= 286 287
spec 15 202 130
spec 288 1 289
refl 252
law 291
subst 285 203 258 290 292
subst 257 274 271 283 293
subst 257 271 258 273 294
subst 257 258 254 270 295
mp 255 256 296
intro 297
mp 249 250 298
intro 299
mp 138 240 300
intro 301
mp 129 130 302
+ 17 59
= 304 120
imp 305 65
all 306
imp 307 65
imp 308 65
all 309
imp 310 65
+ 61 144
= 141 312
imp 313 65
all 314
imp 315 65
imp 316 65
all 317
imp 318 65
+ 61 140
= 320 154
imp 321 65
all 322
imp 323 65
imp 324 65
all 325
imp 326 65
imp 327 168
imp 319 328
spec 201 1 237
spec 329 203 330
mp 87 331 130
+ 17 140
= 333 145
imp 334 65
all 335
imp 336 65
imp 337 65
all 338
imp 339 65
imp 161 340
+ 17 172
= 342 175
imp 343 65
all 344
imp 345 65
imp 346 65
all 347
imp 348 65
imp 191 349
all 350
spec 116 61 130
spec 351 203 352
spec 341 1 353
mp 138 354 300
mp 311 332 355
intro 356
mp 128 303 357
intro 358
gen 359
gen 360
gen 361
gen 362
intro 363
+ 57 62
= 72 365
imp 366 65
all 367
imp 368 65
imp 369 65
all 370
imp 371 65
+ 57 140
+ 58 144
= 373 374
imp 375 65
all 376
imp 377 65
imp 378 65
all 379
imp 380 65
spec 379 1 130
= 97 95
spec 367 5 130
* 58 17
+ 57 385
= 1 386
refl 95
law 388
subst 387 95 97 130 389
mp 383 384 390
intro 391
mp 369 382 392
intro 393
mp 381 130 394
intro 395
gen 396
mp 100 130 397
intro 398
dne 399
mp 372 130 400
intro 401
gen 402
mp 103 130 403
intro 404
dne 405
intro 406
gen 407
gen 408
gen 409
mp 117 364 410
intro 411
+ 57 174
= 173 413
imp 414 65
all 415
imp 416 65
imp 417 65
all 418
imp 419 65
+ 58 172
= 421 413
imp 422 65
all 423
imp 424 65
imp 425 65
all 426
+ 171 205
+ 58 207
= 428 429
imp 430 65
all 431
imp 432 65
imp 433 65
all 434
imp 435 65
v n9
* 437 5
+ 204 438
* 437 1
+ 139 440
= 439 441
imp 442 65
all 443
imp 444 65
imp 445 65
all 446
imp 447 65
+ 57 17
* 204 449
+ 171 450
= 451 429
imp 452 65
all 453
imp 454 65
+ 61 5
spec 446 456 130
* 171 456
+ 139 458
* 171 25
+ 57 460
= 459 461
spec 453 25 130
= 451 1
* 171 61
+ 139 465
+ 466 172
* 204 57
+ 171 468
* 204 17
+ 469 470
= 471 1
* 171 17
+ 58 473
+ 474 172
* 204 61
+ 139 476
+ 477 470
= 478 1
+ 421 473
+ 139 470
+ 481 476
= 482 1
+ 413 473
+ 58 205
+ 485 476
= 486 1
* 1 171
* 17 171
+ 489 57
+ 488 490
* 204 456
+ 58 492
= 1 493
= 493 1
+ 488 489
+ 57 496
* 5 204
* 61 204
+ 498 499
+ 58 500
= 501 1
+ 57 489
+ 488 503
+ 58 499
+ 498 505
+ 498 1
= 506 507
+ 58 1
+ 1 58
= 509 510
spec 15 57 130
spec 511 489 512
refl 504
law 514
subst 508 503 490 513 515
+ 58 507
+ 498 509
= 517 518
+ 139 8
+ 139 1
+ 5 521
= 520 522
all 523
spec 34 57 130
spec 524 488 525
spec 519 489 526
subst 502 504 491 516 527
= 493 509
= 492 1
+ 1 17
* 171 531
+ 5 61
* 204 533
= 534 1
+ 174 473
+ 205 476
= 537 1
+ 488 473
+ 498 476
= 540 507
* 1 204
= 207 542
spec 47 171 130
spec 543 17 544
refl 539
law 546
subst 541 473 489 545 547
+ 1 476
= 537 549
spec 543 1 544
refl 536
law 552
subst 550 174 488 551 553
subst 538 539 496 548 554
* 204 8
+ 205 207
= 556 557
* 437 8
+ 438 440
= 559 560
all 561
spec 55 171 130
spec 562 1 563
spec 558 17 564
subst 535 536 496 555 565
= 492 207
+ 61 1
+ 1 61
= 568 569
spec 15 17 130
spec 570 1 571
refl 460
law 573
subst 567 25 531 572 574
subst 530 532 496 566 575
refl 461
law 577
subst 529 460 496 576 578
subst 495 497 491 528 579
subst 494 461 491 580 578
+ 488 57
+ 582 489
+ 498 58
+ 584 499
= 585 1
+ 584 1
= 587 518
* 17 437
+ 589 5
+ 590 1
+ 589 8
= 591 592
all 593
spec 23 488 130
spec 594 57 595
spec 588 489 596
subst 586 504 491 516 597
+ 582 473
+ 584 476
= 600 587
refl 599
law 602
subst 601 473 489 545 603
= 486 549
= 485 1
+ 57 488
spec 511 488 512
= 485 509
refl 413
law 610
subst 609 174 488 551 611
subst 606 607 582 608 612
refl 484
law 614
subst 605 413 582 613 615
subst 487 599 583 604 616
subst 487 583 491 598 617
subst 487 491 461 581 618
= 482 549
refl 480
law 621
subst 620 421 413 130 622
subst 483 484 461 619 623
* 5 171
+ 489 58
+ 625 626
= 1 482
+ 625 58
+ 629 489
* 17 204
+ 631 139
+ 632 499
= 633 1
+ 58 489
+ 625 635
+ 139 499
+ 631 637
+ 631 1
= 638 639
+ 1 139
= 521 641
spec 15 58 130
spec 642 489 643
refl 636
law 645
subst 640 635 626 644 646
+ 632 1
+ 631 521
= 648 649
* 61 437
+ 651 5
+ 652 1
+ 651 8
= 653 654
all 655
spec 23 625 130
spec 656 58 657
spec 650 489 658
subst 634 636 627 647 659
+ 629 473
+ 632 476
= 662 648
refl 661
law 664
subst 663 473 489 545 665
= 481 1
+ 58 625
spec 642 625 643
= 481 521
spec 543 5 544
refl 421
law 672
subst 670 172 625 671 673
subst 667 668 629 669 674
subst 620 421 629 675 622
subst 483 661 630 666 676
subst 483 630 627 660 677
subst 628 480 627 678 622
+ 626 625
+ 499 139
+ 681 631
= 682 1
+ 489 629
+ 499 639
+ 499 1
+ 631 686
= 685 687
* 57 437
+ 689 8
+ 689 1
+ 5 691
= 690 692
all 693
spec 34 489 130
spec 694 625 695
spec 688 58 696
+ 489 668
+ 139 631
+ 499 699
= 700 686
refl 698
law 702
subst 701 668 629 669 703
+ 681 1
+ 499 521
= 705 706
+ 689 5
+ 708 1
= 709 690
all 710
spec 23 489 130
spec 711 58 712
spec 707 625 713
subst 683 698 684 704 714
subst 683 684 627 697 715
+ 626 172
+ 681 470
= 718 705
refl 717
law 720
subst 719 172 625 671 721
+ 1 470
= 478 723
= 477 1
= 477 521
refl 474
law 727
subst 726 473 489 545 728
subst 725 635 626 644 729
refl 475
law 731
subst 724 474 626 730 732
subst 479 717 680 722 733
subst 479 680 627 716 734
subst 479 627 480 679 735
subst 479 480 461 624 736
= 471 723
refl 467
law 739
subst 738 466 474 130 740
subst 472 475 461 737 741
* 61 171
+ 743 139
+ 625 744
= 1 471
+ 744 625
* 57 204
+ 748 171
+ 749 631
= 750 1
+ 625 139
+ 743 752
+ 748 639
+ 748 1
+ 631 755
= 754 756
* 58 437
+ 758 8
+ 758 1
+ 5 760
= 759 761
all 762
spec 34 743 130
spec 763 625 764
spec 757 139 765
+ 139 625
+ 743 767
+ 171 631
+ 748 769
= 770 755
+ 171 1
+ 1 171
= 772 773
spec 15 139 130
spec 774 625 775
refl 768
law 777
subst 771 767 752 776 778
+ 749 1
+ 748 772
= 780 781
+ 758 5
+ 783 1
= 784 759
all 785
spec 23 743 130
spec 786 139 787
spec 782 625 788
subst 751 768 753 779 789
subst 751 753 745 766 790
+ 744 172
+ 749 470
= 793 780
refl 792
law 795
subst 794 172 625 671 796
= 469 1
+ 139 743
spec 774 743 775
= 469 772
spec 543 61 544
refl 466
law 803
subst 801 465 743 802 804
subst 798 799 744 800 805
subst 738 466 744 806 740
subst 472 792 747 797 807
subst 472 747 745 791 808
subst 746 467 745 809 740
+ 625 743
+ 139 811
+ 631 748
+ 171 813
= 814 1
+ 625 799
+ 171 748
+ 631 817
= 818 639
refl 816
law 820
subst 819 799 744 800 821
+ 171 639
+ 631 772
= 823 824
+ 204 8
+ 204 1
+ 5 827
= 826 828
all 829
spec 34 139 130
spec 830 625 831
spec 825 743 832
subst 815 816 745 822 833
= 451 772
= 450 1
* 171 533
+ 17 57
* 204 838
= 839 1
+ 172 465
+ 470 468
= 842 1
+ 625 465
+ 631 468
= 845 639
refl 844
law 847
subst 846 465 743 802 848
+ 1 468
= 842 850
refl 841
law 852
subst 851 172 625 671 853
subst 843 844 811 849 854
* 204 25
+ 470 207
= 856 857
spec 562 5 563
spec 858 61 859
subst 840 841 811 855 860
= 450 207
+ 57 1
+ 1 57
= 863 864
spec 15 61 130
spec 865 5 866
refl 458
law 868
subst 862 456 533 867 869
subst 836 837 811 861 870
refl 459
law 872
subst 835 458 811 871 873
subst 464 812 745 834 874
subst 464 745 467 810 875
subst 464 467 461 742 876
mp 462 463 877
intro 878
mp 455 457 879
intro 880
mp 448 130 881
intro 882
gen 883
mp 424 130 884
intro 885
dne 886
mp 436 130 887
intro 888
gen 889
mp 427 130 890
intro 891
dne 892
mp 420 130 893
intro 894
gen 895
mp 67 130 896
intro 897
dne 898
mp 319 130 899
intro 900
gen 901
mp 70 130 902
intro 903
dne 904
intro 905
intro 906
gen 907
gen 908
gen 909
gen 910
mp 93 412 911
intro 912
s 1
+ 5 914
* 17 915
* 17 914
+ 50 917
= 916 918
imp 53 919
all 920
+ 1 0
* 5 922
* 5 0
+ 40 924
= 923 925
ind 53
+ 5 0
* 17 928
= 929 1
= 50 1
+ 40 0
+ 50 0
+ 50 1
= 933 934
* 17 0
= 1 936
mul0 5
law 938
refl 924
law 940
subst 937 924 0 939 941
refl 932
law 943
subst 935 0 924 942 944
= 1 933
add0 40
law 947
subst 946 932 40 948 944
subst 931 932 925 945 949
= 929 51
add0 1
law 952
refl 923
law 954
subst 951 922 1 953 955
subst 930 40 925 950 956
mp 926 927 957
+ 17 6
* 61 959
= 960 1
* 17 9
s 18
* 61 963
= 964 1
+ 49 17
* 61 18
+ 967 61
= 968 1
+ 52 17
* 61 17
+ 971 253
+ 972 61
= 973 1
+ 51 17
+ 50 975
+ 253 61
+ 971 977
+ 971 1
= 978 979
* 61 6
= 1 981
mulS 17 1
law 983
refl 917
law 985
subst 982 917 975 984 986
refl 976
law 988
subst 980 975 917 987 989
+ 972 1
+ 253 1
+ 971 992
= 991 993
* 57 61
+ 995 5
+ 996 1
+ 995 8
= 997 998
all 999
spec 23 50 130
spec 1000 51 1001
spec 994 17 1002
subst 974 976 918 990 1003
= 968 569
refl 966
law 1006
subst 1005 49 52 130 1007
subst 969 970 918 1004 1008
mulS 17 8
law 1010
subst 965 966 918 1009 1011
* 61 1
= 960 1013
addS 5 1
law 1015
refl 916
law 1017
subst 1014 915 9 1016 1018
subst 961 962 918 1012 1019
intro 1020
gen 1021
mp 921 958 1022
gen 1023
gen 1024
mp 56 913 1025
intro 1026
* 5 914
* 914 5
= 1028 1029
imp 46 1030
all 1031
* 1 0
= 1033 36
ind 46
= 924 1
* 0 5
= 1 1037
spec 37 1 130
refl 36
law 1040
subst 1038 36 0 1039 1041
mul0 1
law 1043
subst 1036 0 36 1042 1044
mp 1034 1035 1045
* 17 6
= 1047 1
+ 40 5
+ 50 17
= 1050 1
+ 45 5
* 6 17
= 1 1053
spec 43 1 130
spec 42 5 1055
refl 1029
law 1057
subst 1054 1029 1052 1056 1058
= 1050 531
refl 1049
law 1061
subst 1060 40 45 130 1062
subst 1051 1052 1029 1059 1063
mulS 5 1
law 1065
subst 1048 1049 1029 1064 1066
intro 1067
gen 1068
mp 1032 1046 1069
gen 1070
mp 48 1027 1071
intro 1072
* 6 914
+ 1028 914
= 1074 1075
imp 42 1076
all 1077
* 914 0
+ 1033 0
= 1079 1080
ind 42
* 6 0
= 1083 1
= 0 1
+ 924 0
= 1 1086
add0 1033
law 1088
refl 1080
law 1090
subst 1087 1080 1033 1089 1091
= 1 924
refl 1033
law 1094
subst 1093 1033 0 1044 1095
subst 1085 1033 1080 1092 1096
mul0 914
law 1098
subst 1084 0 1080 1097 1099
mp 1081 1082 1100
s 17
* 1102 6
= 1103 1
+ 39 6
* 1102 5
+ 1106 1102
= 1107 1
+ 41 6
+ 50 5
+ 1110 1102
= 1111 1
+ 41 5
s 1113
+ 1110 17
s 1115
= 1116 1
+ 1049 1
s 1118
+ 1050 5
s 1120
= 1121 1
+ 1049 914
+ 1050 6
+ 1 6
= 1124 1125
= 1 1047
refl 1028
law 1128
subst 1127 1028 1049 1066 1129
refl 1123
law 1131
subst 1126 1049 1028 1130 1132
= 1 1124
addS 1049 1
law 1135
subst 1134 1123 1119 1136 1132
subst 1122 1123 1075 1133 1137
= 1116 914
+ 1110 1
+ 934 5
= 1140 1141
+ 971 5
+ 1143 1
+ 979 5
= 1144 1145
all 1146
spec 29 40 130
spec 1147 1 1148
spec 1142 5 1149
refl 1114
law 1151
subst 1139 1113 1118 1150 1152
subst 1117 1119 1075 1138 1153
addS 41 5
law 1155
subst 1112 1114 1075 1154 1156
+ 1 1102
= 1107 1158
refl 1105
law 1160
subst 1159 39 41 130 1161
subst 1108 1109 1075 1157 1162
mulS 6 1
law 1164
subst 1104 1105 1075 1163 1165
intro 1166
gen 1167
mp 1078 1101 1168
gen 1169
mp 44 1073 1170
intro 1171
* 0 914
= 1173 0
imp 37 1174
all 1175
* 0 0
= 1177 0
ind 37
mul0 0
law 1180
mp 1178 1179 1181
* 0 6
= 1183 1
+ 36 0
+ 1037 0
= 1186 1
add0 36
law 1188
subst 1187 36 0 130 1189
mulS 0 1
law 1191
subst 1184 1185 0 1190 1192
intro 1193
gen 1194
mp 1176 1182 1195
mp 38 1172 1196
intro 1197
+ 61 18
= 1199 1
+ 61 17
+ 1201 5
= 1202 1
+ 5 17
+ 1204 1
+ 17 61
+ 1206 1
+ 17 568
= 1207 1208
+ 456 1
+ 61 8
= 1210 1211
all 1212
spec 23 5 130
spec 1213 17 1214
spec 1209 1 1215
= 1202 13
spec 570 5 571
refl 19
law 1219
subst 1217 18 1204 1218 1220
subst 1203 1205 31 1216 1221
= 1 1202
+ 1201 1
+ 61 25
= 1224 1225
+ 57 5
+ 1227 1
+ 57 8
= 1228 1229
all 1230
spec 23 17 130
spec 1231 5 1232
spec 1226 1 1233
subst 1223 19 20 1234 1220
subst 1200 19 31 1222 1235
gen 1236
gen 1237
gen 1238
mp 35 1198 1239
intro 1240
+ 17 13
+ 456 17
= 1 1243
spec 1231 1 1232
spec 1212 5 1245
refl 26
law 1247
subst 1244 26 1242 1246 1248
= 1199 568
= 25 531
spec 15 5 130
spec 1251 1 1252
refl 20
law 1254
subst 1250 8 13 1253 1255
subst 1200 1242 26 1249 1256
subst 1203 20 26 1257 1234
gen 1258
gen 1259
gen 1260
mp 30 1241 1261
intro 1262
+ 18 914
+ 17 915
= 1264 1265
imp 21 1266
all 1267
+ 8 0
+ 5 922
= 1269 1270
ind 21
+ 18 0
= 1273 1
= 18 25
= 1 928
refl 922
law 1277
subst 1276 922 1 953 1278
refl 8
law 1280
subst 1275 1 922 1279 1281
add0 8
law 1283
subst 1274 8 1270 1282 1284
mp 1271 1272 1285
+ 1201 6
= 1287 1
s 19
s 1202
= 1290 1
s 20
s 1199
= 1293 1
+ 17 9
+ 61 963
= 1296 568
= 1 959
refl 915
law 1299
subst 1298 915 9 1016 1300
refl 1295
law 1302
subst 1297 9 915 1301 1303
= 1 1296
addS 17 8
law 1306
subst 1305 1295 1292 1307 1303
subst 1294 1295 1265 1304 1308
= 1290 914
refl 1289
law 1311
subst 1310 19 20 130 1312
subst 1291 1292 1265 1309 1313
addS 18 1
law 1315
subst 1288 1289 1265 1314 1316
intro 1317
gen 1318
mp 1268 1286 1319
gen 1320
gen 1321
mp 24 1263 1322
intro 1323
+ 914 5
= 915 1325
imp 14 1326
all 1327
= 922 2
ind 14
= 928 1
+ 0 5
= 1 1332
spec 3 1 130
refl 2
law 1335
subst 1333 2 1 1334 1336
subst 1331 1 2 1337 953
mp 1329 1330 1338
= 959 1
= 963 1
s 13
+ 6 17
= 1 1343
spec 11 1 130
spec 10 5 1345
refl 1325
law 1347
subst 1344 1325 1342 1346 1348
= 963 914
refl 9
law 1351
subst 1350 8 13 130 1352
subst 1341 1342 1325 1349 1353
subst 1340 9 1325 1354 1016
intro 1355
gen 1356
mp 1328 1339 1357
gen 1358
mp 16 1324 1359
intro 1360
+ 6 914
s 915
= 1362 1363
imp 10 1364
all 1365
+ 914 0
s 922
= 1367 1368
ind 10
+ 6 0
= 1371 1
= 6 914
refl 914
law 1374
subst 1373 1 922 1279 1375
add0 914
law 1377
subst 1372 914 1368 1376 1378
mp 1369 1370 1379
+ 1102 6
= 1381 1
s 7
+ 1102 5
s 1384
= 1385 1
s 9
s 963
= 1388 914
refl 1387
law 1390
subst 1389 9 915 1301 1391
= 1385 914
refl 1383
law 1394
subst 1393 7 9 130 1395
subst 1386 1387 1363 1392 1396
addS 6 1
law 1398
subst 1382 1383 1363 1397 1399
intro 1400
gen 1401
mp 1366 1380 1402
gen 1403
mp 12 1361 1404
intro 1405
+ 0 914
= 1407 914
imp 3 1408
all 1409
+ 0 0
= 1411 0
ind 3
add0 0
law 1414
mp 1412 1413 1415
+ 0 6
= 1417 1
s 2
s 1332
= 1420 914
refl 1419
law 1422
subst 1421 2 1 130 1423
addS 0 1
law 1425
subst 1418 1419 914 1424 1426
intro 1427
gen 1428
mp 1410 1416 1429
mp 4 1406 1430"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (((n2 * n0) + n3) + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (((n2 * n0) + n3) + (n0 * n5))) → False)) → False) → False)) → False)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (((n2 * n0) + n3) + (n0 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n3 + (n0 * n5)))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n3 + (n0 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (((n2 * n0) + n3) + (n0 * n5))))))))))) :=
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
