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
  peanis_table% "v n1
z
= 0 1
bot
imp 2 3
v n5
v n3
* 5 6
v n2
* 8 6
* 9 0
+ 7 10
v n4
* 12 6
v n0
* 9 14
+ 13 15
= 11 16
imp 17 3
all 18
imp 19 3
imp 20 3
all 21
imp 22 3
* 8 0
+ 5 24
* 8 14
+ 12 26
= 25 27
imp 28 3
all 29
imp 30 3
imp 31 3
all 32
imp 33 3
imp 23 34
imp 4 35
all 36
all 37
all 38
all 39"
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
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 2 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 25 5
imp 91 86
all 92
imp 93 86
s 17
+ 95 1
= 96 6
imp 97 86
all 98
imp 99 86
imp 94 100
all 101
all 102
= 1 0
imp 104 86
s 1
= 5 106
imp 107 86
all 108
imp 109 86
imp 105 110
all 111
imp 94 86
= 8 17
imp 114 86
all 115
imp 116 86
imp 113 117
all 118
all 119
= 8 0
imp 121 104
all 122
all 123
v n3
+ 125 1
= 126 17
imp 127 86
all 128
imp 129 86
* 17 106
* 5 106
= 131 132
imp 133 37
imp 130 134
all 135
all 136
all 137
all 134
all 139
all 140
v n5
* 142 125
* 17 125
* 144 5
+ 143 145
v n4
* 147 125
* 144 1
+ 148 149
= 146 150
imp 151 86
all 152
imp 153 86
imp 154 86
all 155
hyp
v n6
* 125 5
+ 158 159
* 125 1
+ 142 161
= 160 162
imp 163 86
all 164
imp 165 86
imp 166 86
all 167
imp 168 86
v n7
* 147 5
+ 170 171
* 147 1
+ 158 173
= 172 174
imp 175 86
all 176
imp 177 86
imp 178 86
all 179
imp 180 86
* 125 17
+ 158 182
= 183 162
imp 184 86
all 185
imp 186 86
spec 179 5 157
+ 142 66
+ 147 67
= 189 190
spec 185 1 157
= 147 106
imp 193 86
all 194
= 125 0
imp 196 86
spec 111 125 157
mp 197 198 157
+ 142 159
= 183 200
* 183 106
* 200 106
= 202 203
+ 170 148
* 205 106
* 147 17
+ 158 207
* 208 106
= 206 209
= 205 208
imp 210 211
v n8
* 142 147
+ 213 214
* 215 106
= 216 132
= 215 5
imp 217 218
all 219
spec 140 183 157
spec 220 200 221
spec 212 1 222
* 205 1
* 208 1
= 224 225
* 205 142
= 227 1
* 158 147
* 125 147
* 230 17
+ 229 231
* 200 147
* 170 142
* 147 142
* 235 125
+ 234 236
= 237 1
* 230 5
+ 214 239
* 158 142
* 235 17
+ 241 242
= 243 1
* 5 230
+ 245 235
* 208 142
= 1 247
= 247 1
* 5 125
+ 250 142
* 251 147
* 17 147
+ 253 158
* 254 142
= 255 1
* 250 147
+ 257 214
* 253 142
+ 259 241
= 260 1
+ 245 214
* 17 235
+ 263 241
+ 263 1
= 264 265
* 158 1
* 1 158
= 267 268
spec 63 142 157
spec 269 147 270
refl 262
law 272
subst 266 214 235 271 273
+ 1 241
= 260 275
* 253 1
* 17 173
= 277 278
* 159 1
* 125 56
= 280 281
all 282
spec 83 5 157
spec 283 125 284
spec 279 147 285
refl 258
law 287
subst 276 257 245 286 288
subst 261 262 246 274 289
* 254 1
+ 277 267
= 291 292
* 125 142
+ 294 5
* 295 1
* 294 1
+ 297 56
= 296 298
all 299
spec 77 250 157
spec 300 142 301
spec 293 147 302
subst 256 258 246 290 303
* 1 142
= 247 305
= 208 1
+ 142 250
+ 158 1
+ 1 158
= 309 310
spec 15 142 157
spec 311 250 312
= 208 309
* 1 147
= 173 315
spec 63 125 157
spec 316 5 317
refl 200
law 319
subst 314 159 250 318 320
subst 307 308 251 313 321
refl 233
law 323
subst 306 200 251 322 324
subst 249 252 246 304 325
subst 248 233 246 326 324
+ 235 245
* 142 158
+ 329 1
+ 1 329
= 330 331
spec 15 235 157
spec 332 245 333
+ 235 239
+ 329 242
= 336 330
= 242 1
* 5 147
* 125 339
* 17 142
* 147 341
= 342 1
* 159 147
* 207 142
= 345 305
refl 344
law 347
subst 346 159 250 318 348
= 1 345
* 207 1
* 147 67
= 351 352
* 142 5
* 354 1
* 142 56
= 355 356
all 357
spec 83 125 157
spec 358 5 359
spec 353 147 360
subst 350 344 340 361 348
subst 343 344 257 349 362
subst 343 257 245 286 363
* 125 171
* 142 17
* 147 366
= 367 173
* 142 1
= 369 305
spec 63 147 157
spec 370 5 371
refl 365
law 373
subst 368 171 339 372 374
* 235 1
* 147 369
= 376 377
spec 358 147 359
spec 378 5 379
subst 338 365 340 375 380
subst 338 340 245 364 381
refl 335
law 383
subst 337 239 245 382 384
+ 1 242
= 243 386
refl 240
law 388
subst 387 214 235 271 389
subst 244 335 328 385 390
subst 244 328 246 334 391
subst 244 246 233 327 392
subst 238 240 233 393 157
* 17 230
* 147 158
+ 395 396
= 1 237
+ 396 395
* 142 170
+ 400 1
+ 1 400
= 401 402
spec 15 396 157
spec 403 395 404
+ 396 231
+ 400 236
= 407 401
= 236 1
* 125 253
* 147 294
= 411 1
* 144 147
* 230 1
* 125 173
= 414 415
* 171 1
* 147 56
= 417 418
all 419
spec 83 17 157
spec 420 125 421
spec 416 147 422
* 182 147
* 148 142
= 425 305
spec 316 17 317
refl 424
law 428
subst 426 182 144 427 429
= 1 425
* 148 1
* 147 161
= 432 433
spec 358 17 359
spec 434 147 435
subst 431 424 410 436 429
subst 412 424 413 430 437
subst 412 413 395 423 438
* 125 207
* 147 143
= 441 173
spec 370 17 371
refl 440
law 444
subst 442 207 253 443 445
spec 378 17 379
subst 409 440 410 446 447
subst 409 410 395 439 448
refl 406
law 450
subst 408 231 395 449 451
+ 1 236
= 237 453
* 170 1
* 1 170
= 455 456
spec 63 158 157
spec 457 147 458
refl 232
law 460
subst 454 229 396 459 461
subst 238 406 399 452 462
subst 238 399 397 405 463
subst 398 232 397 464 461
+ 144 158
* 466 147
+ 230 170
* 468 142
= 469 1
+ 413 229
* 230 142
+ 472 234
= 473 1
+ 395 229
* 125 235
+ 476 234
+ 476 1
= 477 478
refl 475
law 480
subst 479 229 396 459 481
+ 1 234
= 473 483
refl 471
law 485
subst 484 413 395 423 486
subst 474 475 397 482 487
* 468 1
+ 414 455
= 489 490
+ 235 5
* 492 1
+ 376 56
= 493 494
all 495
spec 77 144 157
spec 496 158 497
spec 491 147 498
subst 470 471 397 488 499
= 227 305
= 205 1
+ 158 144
+ 170 1
+ 1 170
= 504 505
spec 15 158 157
spec 506 144 507
= 205 504
refl 183
law 510
subst 509 182 144 427 511
subst 502 503 466 508 512
* 183 147
refl 514
law 515
subst 501 183 466 513 516
subst 228 467 397 500 517
subst 228 397 232 465 518
subst 228 232 233 394 519
subst 226 147 106 157 520
mp 204 223 521
mp 201 157 522
intro 523
gen 524
mp 195 199 525
intro 526
dne 527
mp 191 192 528
intro 529
mp 187 188 530
intro 531
mp 181 157 532
intro 533
gen 534
mp 153 157 535
intro 536
dne 537
mp 169 157 538
intro 539
gen 540
mp 156 157 541
intro 542
dne 543
intro 544
intro 545
gen 546
gen 547
gen 548
gen 549
intro 550
imp 130 86
= 1 17
= 132 131
= 25 125
imp 555 86
all 556
imp 557 86
= 126 147
imp 559 86
all 560
imp 561 86
* 125 106
= 131 563
= 17 125
imp 564 565
imp 562 566
+ 147 1
= 568 17
imp 569 86
all 570
imp 571 86
= 563 132
= 125 5
imp 573 574
imp 572 575
all 576
spec 137 5 157
spec 577 17 578
spec 567 1 579
= 568 5
imp 581 86
all 582
imp 583 86
imp 584 86
= 8 147
imp 586 86
all 587
imp 588 86
imp 585 589
spec 119 17 157
spec 590 5 591
mp 552 592 157
mp 558 580 593
* 125 6
= 1 595
refl 131
law 597
subst 596 131 132 157 598
mp 554 594 599
refl 5
law 601
subst 553 5 17 600 602
mp 37 157 603
intro 604
= 568 125
imp 606 86
all 607
imp 608 86
= 563 131
= 125 17
imp 610 611
imp 609 612
+ 142 1
= 614 17
imp 615 86
all 616
imp 617 86
* 147 106
= 619 132
= 147 5
imp 620 621
imp 618 622
all 623
spec 137 17 157
spec 624 5 625
spec 613 1 626
mp 130 627 157
mp 133 628 157
mp 37 157 629
intro 630
mp 552 605 631
intro 632
dne 633
intro 634
gen 635
gen 636
gen 637
mp 141 551 638
intro 639
* 1 6
= 641 0
= 147 1
= 147 568
= 1 5
refl 1
law 646
subst 645 1 0 157 647
+ 147 0
= 1 649
+ 125 0
add0 125
law 652
refl 651
law 654
subst 650 651 125 653 655
subst 644 0 1 648 656
subst 643 126 17 157 657
intro 658
+ 61 1
= 660 0
* 5 17
+ 662 1
= 663 0
imp 664 104
spec 123 61 157
spec 665 1 666
+ 662 5
= 668 1
* 5 95
= 1 670
mulS 1 5
law 672
refl 641
law 674
subst 671 641 660 673 675
subst 669 641 0 157 676
mp 661 667 677
mp 104 659 678
intro 679
+ 595 641
+ 595 0
= 681 682
+ 1 670
+ 1 0
= 684 685
= 670 0
imp 686 687
s 125
* 17 689
+ 1 690
= 691 13
= 690 5
imp 692 693
all 694
spec 46 641 157
spec 695 0 696
spec 688 595 697
* 147 95
+ 699 670
= 700 1
* 126 6
+ 147 5
* 703 95
= 704 1
* 17 6
* 125 95
= 707 1
+ 699 0
= 1 709
add0 595
law 711
refl 682
law 713
subst 710 682 595 712 714
= 1 699
refl 595
law 717
subst 716 595 706 157 718
subst 708 595 682 715 719
* 1 95
= 704 721
refl 702
law 723
subst 722 126 17 157 724
subst 705 706 682 720 725
+ 250 125
+ 61 727
+ 1 728
= 1 704
+ 1 125
+ 51 5
* 731 732
+ 5 147
+ 51 17
* 734 735
= 736 1
+ 1 61
+ 738 727
+ 5 662
+ 740 1
+ 5 663
= 741 742
spec 23 1 157
spec 22 61 744
spec 743 727 745
* 1 732
* 125 732
+ 747 748
* 5 735
* 147 735
+ 750 751
= 752 1
+ 738 748
+ 740 751
= 755 741
= 751 1
+ 125 250
+ 1 147
= 568 759
spec 15 125 157
spec 760 250 761
* 125 51
+ 763 159
* 147 51
+ 765 207
= 766 1
+ 125 159
+ 147 207
= 769 568
refl 768
law 771
subst 770 159 250 318 772
+ 1 207
= 766 774
spec 53 125 157
refl 764
law 777
subst 775 763 125 776 778
subst 767 768 758 773 779
+ 51 1
* 147 781
+ 765 173
= 782 783
* 142 8
+ 354 369
= 785 786
all 787
spec 71 125 157
spec 788 51 789
spec 784 5 790
subst 757 764 758 780 791
subst 757 758 727 762 792
refl 754
law 794
subst 756 748 727 793 795
+ 1 751
= 752 797
= 750 1
+ 52 61
* 5 51
+ 801 662
+ 1 662
= 802 803
spec 53 1 157
refl 800
law 806
subst 804 52 1 805 807
* 5 781
+ 801 56
= 809 810
spec 71 1 157
spec 70 51 812
spec 811 5 813
subst 799 800 738 808 814
refl 749
law 816
subst 798 747 738 815 817
subst 753 754 739 796 818
* 734 1
+ 56 173
= 820 821
spec 77 1 157
spec 76 125 823
spec 822 732 824
subst 737 749 739 819 825
subst 737 739 729 746 826
* 731 6
* 734 95
= 829 820
= 95 1
+ 5 51
= 25 42
spec 15 5 157
spec 833 51 834
+ 17 51
= 1 836
= 836 1
+ 5 0
s 839
+ 17 0
s 841
= 842 106
add0 5
law 844
refl 840
law 846
subst 843 839 5 845 847
addS 5 0
law 849
subst 838 840 6 848 850
refl 832
law 852
subst 837 832 6 851 853
subst 831 832 732 835 854
refl 828
law 856
subst 830 6 732 855 857
spec 760 1 761
subst 722 126 731 859 724
subst 705 828 733 858 860
subst 705 733 729 827 861
subst 730 702 729 862 724
+ 727 738
+ 253 147
+ 865 740
= 866 1
+ 61 125
+ 1 868
+ 250 869
+ 662 147
+ 5 871
+ 253 872
= 873 1
+ 250 868
+ 1 875
+ 253 871
+ 5 877
= 878 8
+ 253 663
+ 253 1
+ 662 881
= 880 882
+ 294 8
+ 294 1
+ 5 885
= 884 886
all 887
spec 34 250 157
spec 888 61 889
spec 883 125 890
refl 876
law 892
subst 879 875 728 891 893
+ 253 8
+ 5 881
= 895 896
spec 888 1 889
spec 897 868 898
subst 874 876 729 894 899
+ 125 738
+ 250 901
+ 147 740
+ 253 903
= 904 881
= 903 1
+ 125 61
+ 1 907
+ 147 662
+ 5 909
= 910 8
spec 760 61 761
refl 908
law 913
subst 911 907 868 912 914
+ 147 8
+ 5 568
= 916 917
+ 142 8
+ 5 614
= 919 920
all 921
spec 34 125 157
spec 922 1 923
spec 918 61 924
subst 906 908 869 915 925
refl 902
law 927
subst 905 901 869 926 928
+ 865 1
+ 253 568
= 930 931
+ 295 1
= 933 884
all 934
spec 23 250 157
spec 935 125 936
spec 932 738 937
subst 867 902 870 929 938
subst 867 870 729 900 939
+ 727 641
+ 865 670
= 942 930
= 670 1
= 670 56
subst 945 6 732 855 675
subst 944 747 738 815 946
refl 941
law 948
subst 943 641 738 947 949
= 700 684
= 699 1
= 699 173
subst 953 6 732 855 718
subst 952 748 727 793 954
refl 681
law 956
subst 951 595 727 955 957
subst 701 941 864 950 958
subst 701 864 729 940 959
subst 701 729 702 863 960
subst 701 702 682 726 961
mp 683 698 962
mp 642 680 963
mp 611 157 964
intro 965
gen 966
mp 129 157 967
intro 968
dne 969
intro 970
intro 971
gen 972
gen 973
gen 974
mp 138 640 975
intro 976
+ 5 106
= 978 0
= 106 0
imp 979 980
imp 122 981
all 982
= 685 0
= 0 0
imp 984 985
ind 122
refl 0
law 988
intro 989
mp 986 987 990
= 9 0
nz 8
law 993
s 18
= 995 1
+ 17 6
= 1 997
addS 5 1
law 999
refl 978
law 1001
subst 998 978 9 1000 1002
subst 996 978 0 157 1003
mp 992 994 1004
intro 1005
dne 1006
intro 1007
intro 1008
gen 1009
mp 983 991 1010
gen 1011
mp 124 977 1012
intro 1013
= 96 5
imp 1015 86
all 1016
imp 1017 86
imp 1018 86
= 8 95
imp 1020 86
all 1021
imp 1022 86
imp 1019 1023
all 1024
imp 119 1025
all 1026
imp 89 86
imp 121 86
all 1029
imp 1030 86
imp 1028 1031
all 1032
ind 119
spec 89 1 157
mp 89 157 1035
intro 1036
dne 1037
intro 1038
gen 1039
mp 1033 1034 1040
spec 111 1 157
mp 105 1042 157
= 25 689
imp 1044 86
all 1045
imp 1046 86
s 147
= 8 1048
imp 1049 86
all 1050
imp 1051 86
subst 553 5 106 157 602
= 8 125
imp 1054 86
all 1055
imp 1056 86
spec 102 1 157
spec 101 17 1058
= 126 5
imp 1060 86
all 1061
imp 1062 86
imp 1063 86
spec 590 1 157
+ 689 1
= 1066 17
imp 1067 86
all 1068
imp 1069 86
+ 1048 1
= 1071 5
imp 1072 86
all 1073
imp 1074 86
= 1071 6
imp 1076 86
all 1077
imp 1078 86
imp 584 1079
spec 102 17 157
spec 1080 1 1081
mp 1063 1082 157
subst 1075 106 5 1053 1083
mp 1070 157 1084
intro 1085
mp 1064 1065 1086
mp 1057 1059 1087
subst 1052 106 5 1053 1088
mp 1047 157 1089
intro 1090
gen 1091
mp 109 1043 1092
intro 1093
dne 1094
mp 1023 157 1095
intro 1096
= 8 689
imp 1098 86
all 1099
imp 1100 86
spec 89 6 157
subst 1101 0 1 648 1102
mp 1023 157 1103
intro 1104
mp 105 1097 1105
intro 1106
dne 1107
intro 1108
gen 1109
intro 1110
gen 1111
mp 1027 1041 1112
mp 120 1014 1113
intro 1114
imp 980 86
= 6 106
imp 1117 86
all 1118
imp 1119 86
imp 1116 1120
imp 111 1121
all 1122
imp 985 86
= 0 106
imp 1125 86
all 1126
imp 1127 86
imp 1124 1128
ind 111
mp 985 157 989
intro 1131
dne 1132
intro 1133
mp 1129 1130 1134
= 106 106
spec 1118 1 157
refl 106
law 1138
mp 1136 1137 1139
intro 1140
intro 1141
intro 1142
gen 1143
mp 1123 1135 1144
mp 112 1115 1145
intro 1146
= 1066 95
imp 1148 86
all 1149
imp 1150 86
spec 1149 1 157
+ 689 5
= 1153 106
+ 125 5
= 1 1155
refl 25
law 1157
subst 1156 25 5 157 1158
subst 553 5 25 1159 602
= 1153 1
+ 51 42
s 25
s 1155
= 1 1164
= 1164 1
+ 42 51
+ 5 125
+ 1168 51
= 1169 1
+ 1 735
+ 5 781
+ 51 8
= 1172 1173
spec 34 1 157
spec 33 51 1175
spec 1174 17 1176
+ 1 836
+ 125 51
+ 5 1179
= 1180 8
= 126 731
spec 15 17 157
spec 1182 51 1183
refl 1178
law 1185
subst 1181 836 735 1184 1186
+ 1168 1
+ 5 126
= 1188 1189
spec 22 17 744
spec 1190 51 1191
subst 1170 1178 1171 1187 1192
subst 1170 1171 1162 1177 1193
s 42
= 1 1169
+ 42 0
s 1197
+ 1168 0
s 1199
= 1200 106
add0 42
law 1202
refl 1198
law 1204
subst 1201 1197 42 1203 1205
addS 42 0
law 1207
subst 1170 1198 1195 1206 1208
refl 1167
law 1210
subst 1196 1167 1195 1209 1211
= 1164 106
spec 1182 1 1183
refl 1163
law 1215
subst 1213 25 42 1214 1216
subst 1166 1195 1167 1212 1217
subst 1166 1167 1162 1194 1218
subst 1165 1163 1162 1219 1216
+ 735 1
+ 51 125
+ 1222 5
= 1223 1
+ 51 25
+ 51 1155
= 1226 781
refl 1225
law 1228
subst 1227 25 42 1214 1229
+ 1222 1
+ 51 126
= 1231 1232
+ 732 1
= 1234 1173
all 1235
spec 23 51 157
spec 1236 17 1237
spec 1233 1 1238
subst 1224 1225 1162 1230 1239
= 1153 13
= 689 1
= 1 1179
= 1179 1
s 651
= 1245 106
add0 17
law 1247
refl 842
law 1249
subst 1246 841 17 1248 1250
addS 17 0
law 1252
subst 1244 842 95 1251 1253
refl 836
law 1255
subst 1243 836 95 1254 1256
subst 1242 836 735 1184 1257
refl 96
law 1259
subst 1241 95 735 1258 1260
subst 1161 1221 1162 1240 1261
subst 1161 1162 1163 1220 1262
subst 1154 25 5 1160 1263
mp 97 1152 1264
intro 1265
mp 1151 157 1266
intro 1267
gen 1268
mp 93 157 1269
intro 1270
dne 1271
intro 1272
gen 1273
gen 1274
mp 103 1147 1275
intro 1276
spec 87 1 157
spec 3 1 157
mp 3 1278 1279
intro 1280
gen 1281
mp 90 1277 1282
intro 1283
* 66 106
* 17 132
= 1285 1286
imp 81 1287
all 1288
* 56 0
* 1 0
* 5 1291
= 1290 1292
ind 81
* 66 0
= 1295 1
= 0 1
* 5 0
* 17 0
= 1299 67
= 1 1298
mul0 1
law 1302
refl 1291
law 1304
subst 1301 1291 0 1303 1305
refl 1298
law 1307
subst 1300 0 1291 1306 1308
= 1 1299
mul0 5
law 1311
subst 1310 1298 0 1312 1308
subst 1297 1298 1292 1309 1313
mul0 56
law 1315
subst 1296 0 1292 1314 1316
mp 1293 1294 1317
* 182 6
= 1319 1
+ 79 66
* 182 5
+ 1322 182
= 1323 1
+ 80 66
* 125 66
+ 1326 182
= 1327 1
+ 56 5
* 17 1329
+ 66 17
* 125 1331
= 1332 161
= 1 706
mulS 5 1
law 1335
refl 132
law 1337
subst 1334 132 1329 1336 1338
refl 1330
law 1340
subst 1333 1329 132 1339 1341
= 1 1332
+ 66 1
* 125 1344
+ 1326 161
= 1345 1346
* 147 8
+ 171 173
= 1348 1349
all 1350
spec 71 17 157
spec 1351 56 1352
spec 1347 5 1353
subst 1343 1330 1325 1354 1341
subst 1328 1330 1286 1342 1355
+ 1 182
= 1323 1357
refl 1321
law 1359
subst 1358 79 80 157 1360
subst 1324 1325 1286 1356 1361
mulS 66 1
law 1363
subst 1320 1321 1286 1362 1364
intro 1365
gen 1366
mp 1289 1318 1367
gen 1368
gen 1369
mp 84 1284 1370
intro 1371
+ 125 17
* 1373 5
= 1374 1
* 1 18
* 5 1373
= 1377 1
* 1 17
+ 1379 61
+ 250 662
= 1381 1
+ 67 61
+ 159 662
+ 159 1
= 1384 1385
spec 63 1 157
spec 62 5 1387
refl 1383
law 1389
subst 1386 61 56 1388 1390
= 1381 803
spec 62 17 1387
refl 1380
law 1394
subst 1392 1379 67 1393 1395
subst 1382 1383 74 1391 1396
* 5 126
+ 250 56
= 1398 1399
spec 70 17 812
spec 1400 5 1401
subst 1378 1380 74 1397 1402
* 1373 1
* 1 1373
= 1404 1405
spec 63 18 157
spec 1406 1 1407
subst 1375 1376 74 1403 1408
gen 1409
gen 1410
gen 1411
mp 78 1372 1412
intro 1413
* 17 978
+ 66 131
= 1415 1416
imp 69 1417
all 1418
* 5 685
+ 56 1298
= 1420 1421
ind 69
* 17 839
= 1424 1
= 66 1
+ 56 0
+ 66 0
= 1428 1344
refl 1427
law 1430
subst 1429 0 1298 1313 1431
= 1 1428
add0 56
law 1434
subst 1433 1427 56 1435 1431
subst 1426 1427 1421 1432 1436
= 1424 67
add0 1
law 1439
refl 1420
law 1441
subst 1438 685 1 1440 1442
subst 1425 56 1421 1437 1443
mp 1422 1423 1444
* 125 997
= 1446 1
* 17 9
* 125 995
= 1449 1
+ 65 17
* 125 18
+ 1452 125
= 1453 1
+ 68 17
+ 182 159
+ 1456 125
= 1457 1
+ 67 17
+ 66 1459
+ 159 125
+ 182 1461
+ 182 1
= 1462 1463
mulS 17 1
law 1465
subst 596 131 1459 1466 598
refl 1460
law 1468
subst 1464 1459 131 1467 1469
+ 1456 1
+ 182 1385
= 1471 1472
+ 148 5
+ 1474 1
+ 148 8
= 1475 1476
all 1477
spec 23 66 157
spec 1478 67 1479
spec 1473 17 1480
subst 1458 1460 1416 1470 1481
= 1453 731
refl 1451
law 1484
subst 1483 65 68 157 1485
subst 1454 1455 1416 1482 1486
mulS 17 8
law 1488
subst 1450 1451 1416 1487 1489
= 1446 161
refl 1415
law 1492
subst 1491 978 9 1000 1493
subst 1447 1448 1416 1490 1494
intro 1495
gen 1496
mp 1419 1445 1497
gen 1498
gen 1499
mp 72 1414 1500
intro 1501
* 106 5
= 132 1503
imp 62 1504
all 1505
= 1291 48
ind 62
= 1298 1
* 0 5
= 1 1510
spec 49 1 157
refl 48
law 1513
subst 1511 48 0 1512 1514
subst 1509 0 48 1515 1303
mp 1507 1508 1516
= 706 1
= 1331 1
+ 61 5
* 6 17
= 1 1521
spec 59 1 157
spec 58 5 1523
refl 1503
law 1525
subst 1522 1503 1520 1524 1526
= 1331 42
refl 1329
law 1529
subst 1528 56 61 157 1530
subst 1519 1520 1503 1527 1531
subst 1518 1329 1503 1532 1336
intro 1533
gen 1534
mp 1506 1517 1535
gen 1536
mp 64 1502 1537
intro 1538
* 6 106
+ 132 106
= 1540 1541
imp 58 1542
all 1543
* 106 0
+ 1291 0
= 1545 1546
ind 58
* 6 0
= 1549 1
+ 1298 0
= 1 1551
add0 1291
law 1553
refl 1546
law 1555
subst 1552 1546 1291 1554 1556
subst 1297 1291 1546 1557 1306
mul0 106
law 1559
subst 1550 0 1546 1558 1560
mp 1547 1548 1561
* 95 6
= 1563 1
+ 55 6
* 95 5
+ 1566 95
= 1567 1
+ 57 6
+ 66 5
+ 1570 95
= 1571 1
+ 57 5
s 1573
+ 1570 17
s 1575
= 1576 1
+ 1329 1
s 1578
+ 1331 5
s 1580
= 1581 1
+ 1329 106
+ 1331 6
+ 1 6
= 1584 1585
refl 1583
law 1587
subst 1586 1329 132 1339 1588
= 1 1584
addS 1329 1
law 1591
subst 1590 1583 1579 1592 1588
subst 1582 1583 1541 1589 1593
= 1576 106
+ 1570 1
+ 1344 5
= 1596 1597
+ 182 5
+ 1599 1
+ 1463 5
= 1600 1601
all 1602
spec 29 56 157
spec 1603 1 1604
spec 1598 5 1605
refl 1574
law 1607
subst 1595 1573 1578 1606 1608
subst 1577 1579 1541 1594 1609
addS 57 5
law 1611
subst 1572 1574 1541 1610 1612
+ 1 95
= 1567 1614
refl 1565
law 1616
subst 1615 55 57 157 1617
subst 1568 1569 1541 1613 1618
mulS 6 1
law 1620
subst 1564 1565 1541 1619 1621
intro 1622
gen 1623
mp 1544 1562 1624
gen 1625
mp 60 1539 1626
intro 1627
= 801 1
+ 1291 1
+ 1298 5
= 1631 1
= 1631 13
refl 1630
law 1634
subst 1633 1291 0 1303 1635
subst 1632 2 1 1279 1636
mulS 1 0
law 1638
subst 1629 1630 1 1637 1639
gen 1640
mp 54 1628 1641
intro 1642
* 0 106
= 1644 0
imp 49 1645
all 1646
* 0 0
= 1648 0
ind 49
mul0 0
law 1651
mp 1649 1650 1652
* 0 6
= 1654 1
+ 48 0
+ 1510 0
= 1657 1
add0 48
law 1659
subst 1658 48 0 157 1660
mulS 0 1
law 1662
subst 1655 1656 0 1661 1663
intro 1664
gen 1665
mp 1647 1653 1666
mp 50 1643 1667
intro 1668
= 126 25
imp 1670 611
= 568 8
imp 1672 621
all 1673
spec 40 17 157
spec 1674 5 1675
spec 1671 1 1676
= 1155 1
= 1168 1
spec 15 1 157
spec 14 5 1680
subst 1679 13 8 1681 157
subst 1678 42 8 1682 1214
mp 36 1677 1683
intro 1684
gen 1685
gen 1686
gen 1687
mp 47 1669 1688
intro 1689
+ 17 106
= 1691 978
imp 1692 37
imp 38 1693
all 1694
= 839 685
= 5 1
imp 1696 1697
ind 38
= 17 1
= 841 1
subst 1701 685 1 1440 157
= 1 841
refl 839
law 1704
subst 1703 839 5 845 1705
subst 1700 839 1 1702 1706
intro 1707
mp 1698 1699 1708
= 1163 9
inj 25 8
law 1711
+ 125 6
= 1713 1
subst 1714 978 9 1000 157
= 1 1713
addS 17 1
law 1717
refl 1691
law 1719
subst 1716 1691 1163 1718 1720
subst 1166 1691 9 1715 1721
mp 1710 1712 1722
mp 36 157 1723
intro 1724
intro 1725
gen 1726
mp 1695 1709 1727
gen 1728
gen 1729
mp 41 1690 1730
intro 1731
+ 125 18
= 1733 1
+ 1373 5
= 1735 1
+ 5 17
+ 1737 1
+ 17 125
+ 1739 1
+ 17 126
= 1740 1741
+ 1155 1
+ 125 8
= 1743 1744
all 1745
spec 23 5 157
spec 1746 17 1747
spec 1742 1 1748
= 1735 13
spec 1182 5 1183
refl 19
law 1752
subst 1750 18 1737 1751 1753
subst 1736 1738 31 1749 1754
= 1 1735
+ 1373 1
+ 125 25
= 1757 1758
+ 703 1
= 1760 916
all 1761
spec 23 17 157
spec 1762 5 1763
spec 1759 1 1764
subst 1756 19 20 1765 1753
subst 1734 19 31 1755 1766
gen 1767
gen 1768
gen 1769
mp 35 1732 1770
intro 1771
+ 17 13
+ 1155 17
= 1 1774
spec 1762 1 1763
spec 1745 5 1776
refl 26
law 1778
subst 1775 26 1773 1777 1779
= 1733 126
spec 833 1 834
refl 20
law 1783
subst 1781 8 13 1782 1784
subst 1734 1773 26 1780 1785
subst 1736 20 26 1786 1765
gen 1787
gen 1788
gen 1789
mp 30 1772 1790
intro 1791
+ 18 106
+ 17 978
= 1793 1794
imp 21 1795
all 1796
+ 8 0
+ 5 685
= 1798 1799
ind 21
+ 18 0
= 1802 1
= 18 25
= 1 839
refl 685
law 1806
subst 1805 685 1 1440 1807
refl 8
law 1809
subst 1804 1 685 1808 1810
add0 8
law 1812
subst 1803 8 1799 1811 1813
mp 1800 1801 1814
+ 1373 6
= 1816 1
s 19
s 1735
= 1819 1
s 20
s 1733
= 1822 1
+ 17 9
+ 125 995
= 1825 126
refl 1824
law 1827
subst 1826 9 978 1003 1828
= 1 1825
addS 17 8
law 1831
subst 1830 1824 1821 1832 1828
subst 1823 1824 1794 1829 1833
= 1819 106
refl 1818
law 1836
subst 1835 19 20 157 1837
subst 1820 1821 1794 1834 1838
addS 18 1
law 1840
subst 1817 1818 1794 1839 1841
intro 1842
gen 1843
mp 1797 1815 1844
gen 1845
gen 1846
mp 24 1792 1847
intro 1848
+ 106 5
= 978 1850
imp 14 1851
all 1852
= 685 2
ind 14
= 839 1
+ 0 5
= 1 1857
refl 2
law 1859
subst 1858 2 1 1279 1860
subst 1856 1 2 1861 1440
mp 1854 1855 1862
= 997 1
s 13
+ 6 17
= 1 1866
spec 11 1 157
spec 10 5 1868
refl 1850
law 1870
subst 1867 1850 1865 1869 1871
= 995 106
refl 9
law 1874
subst 1873 8 13 157 1875
subst 996 1865 1850 1872 1876
subst 1864 9 1850 1877 1000
intro 1878
gen 1879
mp 1853 1863 1880
gen 1881
mp 16 1849 1882
intro 1883
+ 6 106
s 978
= 1885 1886
imp 10 1887
all 1888
+ 106 0
s 685
= 1890 1891
ind 10
+ 6 0
= 1894 1
subst 1117 1 685 1808 1139
add0 106
law 1897
subst 1895 106 1891 1896 1898
mp 1892 1893 1899
+ 95 6
= 1901 1
s 7
+ 95 5
s 1904
= 1905 1
s 9
s 995
= 1908 106
refl 1907
law 1910
subst 1909 9 978 1003 1911
= 1905 106
refl 1903
law 1914
subst 1913 7 9 157 1915
subst 1906 1907 1886 1912 1916
addS 6 1
law 1918
subst 1902 1903 1886 1917 1919
intro 1920
gen 1921
mp 1889 1900 1922
gen 1923
mp 12 1884 1924
intro 1925
+ 0 106
= 1927 106
imp 3 1928
all 1929
+ 0 0
= 1931 0
ind 3
add0 0
law 1934
mp 1932 1933 1935
+ 0 6
= 1937 1
s 2
s 1857
= 1940 106
refl 1939
law 1942
subst 1941 2 1 157 1943
addS 0 1
law 1945
subst 1938 1939 106 1944 1946
intro 1947
gen 1948
mp 1930 1936 1949
mp 4 1926 1950"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n2 = 0) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n0 * n2) + ((n3 * n2) * n4)) = ((n1 * n2) + ((n3 * n2) * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n3 * n4)) = (n1 + (n3 * n5))) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n2 = 0) → False) → ((∃ n4 : Nat, (∃ n5 : Nat, (((n0 * n2) + ((n3 * n2) * n4)) = ((n1 * n2) + ((n3 * n2) * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n3 * n4)) = (n1 + (n3 * n5))))))))))) :=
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
