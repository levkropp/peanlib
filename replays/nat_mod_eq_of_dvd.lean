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
v n0
* 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
* 0 9
+ 3 10
v n2
+ 12 2
= 11 13
imp 14 5
all 15
imp 16 5
imp 17 5
all 18
imp 19 5
v n5
* 21 9
+ 3 22
* 21 1
+ 12 24
= 23 25
imp 26 5
all 27
imp 28 5
imp 29 5
all 30
imp 31 5
imp 20 32
imp 8 33
all 34
all 35
all 36
all 37"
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
* 58 1
v n3
= 59 60
bot
imp 61 62
all 63
hyp
v n6
* 66 5
+ 58 67
* 66 1
+ 60 69
= 68 70
imp 71 62
all 72
imp 73 62
imp 74 62
all 75
imp 76 62
v n5
* 78 5
+ 58 79
* 78 1
+ 60 81
= 80 82
imp 83 62
all 84
imp 85 62
imp 86 62
all 87
v n7
* 89 5
+ 78 90
* 89 1
+ 58 92
= 91 93
imp 94 62
all 95
imp 96 62
imp 97 62
all 98
imp 99 62
v n8
* 101 5
+ 66 102
* 101 1
+ 78 104
= 103 105
imp 106 62
all 107
imp 108 62
imp 109 62
all 110
imp 111 62
* 60 17
* 89 113
+ 78 114
= 115 93
imp 116 62
all 117
imp 118 62
spec 110 45 65
* 66 45
+ 58 121
* 66 46
+ 60 123
= 122 124
spec 117 46 65
= 115 1
* 66 17
* 128 5
+ 58 129
* 89 60
* 131 17
+ 78 132
= 133 1
+ 78 128
= 135 1
= 68 1
* 128 1
+ 60 138
* 131 5
+ 58 140
= 141 1
* 17 66
* 1 143
+ 144 60
* 60 5
* 89 146
+ 58 147
= 1 148
= 148 1
+ 60 144
+ 58 1
+ 1 58
= 152 153
spec 15 60 65
spec 154 144 155
= 148 152
= 147 1
* 1 17
* 66 159
* 5 60
* 89 161
= 162 1
* 1 128
* 5 131
= 165 35
* 1 89
= 92 167
spec 42 66 65
spec 168 17 169
refl 164
law 171
subst 166 128 143 170 172
* 1 66
* 174 17
* 5 89
* 176 1
* 5 92
= 177 178
spec 56 1 65
spec 55 66 180
spec 179 17 181
* 69 17
* 90 60
* 1 60
= 184 185
spec 168 1 169
refl 183
law 188
subst 186 69 174 187 189
= 1 184
* 90 1
* 89 35
= 192 193
* 102 1
* 101 35
= 195 196
all 197
spec 56 66 65
spec 198 1 199
spec 194 17 200
subst 191 183 160 201 189
subst 163 183 175 190 202
subst 163 175 164 182 203
subst 163 164 144 173 204
= 147 92
* 60 1
= 207 185
spec 42 17 65
spec 208 1 209
refl 123
law 211
subst 206 46 159 210 212
subst 158 160 144 205 213
refl 124
law 215
subst 157 123 144 214 216
subst 150 151 145 156 217
subst 149 124 145 218 216
= 141 152
= 140 1
* 143 1
* 60 89
* 223 5
= 224 1
* 17 174
* 60 176
= 227 1
* 159 66
* 161 1
* 5 207
= 230 231
spec 55 17 180
spec 232 66 233
* 46 66
* 146 89
= 236 167
refl 235
law 238
subst 237 46 159 210 239
= 1 236
* 146 1
* 60 35
= 242 243
* 58 5
* 245 1
* 58 35
= 246 247
all 248
spec 56 17 65
spec 249 1 250
spec 244 66 251
subst 241 235 226 252 239
subst 228 235 229 240 253
subst 228 229 144 234 254
* 17 69
* 60 90
= 257 207
refl 256
law 259
subst 258 69 174 187 260
* 223 1
* 60 92
= 262 263
spec 249 66 250
spec 264 1 265
subst 225 256 226 261 266
subst 225 226 144 255 267
= 140 40
refl 138
law 270
subst 269 128 143 170 271
subst 221 222 144 268 272
refl 139
law 274
subst 220 138 144 273 275
subst 142 151 145 156 276
subst 142 145 124 219 277
+ 58 40
= 68 279
= 1 131
refl 128
law 282
subst 281 128 78 65 283
refl 82
law 285
subst 280 78 128 284 286
subst 137 139 124 278 287
subst 136 82 124 288 65
+ 78 159
= 133 290
refl 130
law 292
subst 291 128 78 65 293
subst 134 80 124 289 294
* 5 143
+ 296 58
= 1 133
+ 58 296
+ 78 1
+ 1 78
= 300 301
spec 15 58 65
spec 302 296 303
= 133 300
= 132 1
* 143 5
* 223 17
= 308 1
* 5 66
* 17 310
* 17 89
* 60 312
= 313 1
* 5 17
* 315 66
* 17 60
* 317 1
* 17 207
= 318 319
all 244
spec 56 5 65
spec 321 17 322
spec 320 66 323
* 45 66
* 113 89
= 326 167
spec 208 5 209
refl 325
law 329
subst 327 45 315 328 330
= 1 326
* 113 1
* 60 46
= 333 334
spec 249 5 250
spec 335 66 336
subst 332 325 311 337 330
subst 314 325 316 331 338
subst 314 316 296 324 339
* 17 67
* 89 17
* 60 342
= 343 207
spec 168 5 169
refl 341
law 346
subst 344 67 310 345 347
spec 264 5 265
subst 309 341 311 348 349
subst 309 311 296 340 350
= 132 159
refl 129
law 353
subst 352 128 143 170 354
subst 306 307 296 351 355
subst 305 129 296 356 293
subst 134 299 297 304 357
subst 298 130 297 358 293
= 115 300
= 114 1
* 66 315
* 89 317
= 363 1
* 5 128
* 17 131
= 366 46
refl 365
law 368
subst 367 128 143 170 369
* 310 17
* 312 1
* 17 92
= 372 373
spec 321 66 322
spec 374 17 375
* 67 17
* 342 60
= 378 185
refl 377
law 380
subst 379 67 310 345 381
= 1 378
* 342 1
* 89 46
= 384 385
spec 198 5 199
spec 386 17 387
subst 383 377 362 388 381
subst 364 377 371 382 389
subst 364 371 365 376 390
subst 364 365 296 370 391
= 114 92
refl 121
law 394
subst 393 45 315 328 395
subst 361 362 296 392 396
refl 122
law 398
subst 360 121 296 397 399
subst 127 299 297 304 400
subst 127 297 130 359 401
subst 127 130 124 295 402
mp 125 126 403
intro 404
mp 119 120 405
intro 406
mp 112 65 407
intro 408
gen 409
mp 85 65 410
intro 411
dne 412
mp 100 65 413
intro 414
gen 415
mp 88 65 416
intro 417
dne 418
mp 77 65 419
intro 420
gen 421
mp 64 65 422
intro 423
dne 424
intro 425
intro 426
gen 427
gen 428
gen 429
gen 430
intro 431
s 1
* 45 433
* 5 433
* 17 435
= 434 436
imp 54 437
all 438
* 35 0
* 1 0
* 5 441
= 440 442
ind 54
* 45 0
= 445 1
= 0 1
* 5 0
* 17 0
= 449 46
= 1 448
mul0 1
law 452
refl 441
law 454
subst 451 441 0 453 455
refl 448
law 457
subst 450 0 441 456 458
= 1 449
mul0 5
law 461
subst 460 448 0 462 458
subst 447 448 442 459 463
mul0 35
law 465
subst 446 0 442 464 466
mp 443 444 467
* 113 6
= 469 1
+ 52 45
* 113 5
+ 472 113
= 473 1
+ 53 45
* 60 45
+ 476 113
= 477 1
+ 35 5
* 17 479
+ 45 17
* 60 481
= 482 207
* 17 6
= 1 484
mulS 5 1
law 486
refl 435
law 488
subst 485 435 479 487 489
refl 480
law 491
subst 483 479 435 490 492
= 1 482
+ 45 1
* 60 495
+ 476 207
= 496 497
* 58 8
+ 245 59
= 499 500
all 501
spec 50 17 65
spec 502 35 503
spec 498 5 504
subst 494 480 475 505 492
subst 478 480 436 493 506
+ 1 113
= 473 508
refl 471
law 510
subst 509 52 53 65 511
subst 474 475 436 507 512
mulS 45 1
law 514
subst 470 471 436 513 515
intro 516
gen 517
mp 439 468 518
gen 519
gen 520
mp 57 432 521
intro 522
+ 5 433
* 17 524
* 17 433
+ 45 526
= 525 527
imp 48 528
all 529
+ 1 0
* 5 531
+ 35 448
= 532 533
ind 48
+ 5 0
* 17 536
= 537 1
= 45 1
+ 35 0
+ 45 0
= 541 495
refl 540
law 543
subst 542 0 448 463 544
= 1 541
add0 35
law 547
subst 546 540 35 548 544
subst 539 540 533 545 549
= 537 46
add0 1
law 552
refl 532
law 554
subst 551 531 1 553 555
subst 538 35 533 550 556
mp 534 535 557
+ 17 6
* 60 559
= 560 1
* 17 9
s 18
* 60 563
= 564 1
+ 44 17
* 60 18
+ 567 60
= 568 1
+ 47 17
+ 113 146
+ 571 60
= 572 1
+ 46 17
+ 45 574
+ 146 60
+ 113 576
+ 113 1
= 577 578
* 60 6
= 1 580
mulS 17 1
law 582
refl 526
law 584
subst 581 526 574 583 585
refl 575
law 587
subst 579 574 526 586 588
+ 571 1
+ 146 1
+ 113 591
= 590 592
* 58 60
+ 594 5
+ 595 1
+ 594 8
= 596 597
all 598
spec 23 45 65
spec 599 46 600
spec 593 17 601
subst 573 575 527 589 602
+ 1 60
= 568 604
refl 566
law 606
subst 605 44 47 65 607
subst 569 570 527 603 608
mulS 17 8
law 610
subst 565 566 527 609 611
= 560 207
addS 5 1
law 614
refl 525
law 616
subst 613 524 9 615 617
subst 561 562 527 612 618
intro 619
gen 620
mp 530 558 621
gen 622
gen 623
mp 51 523 624
intro 625
* 433 5
= 435 627
imp 41 628
all 629
= 441 31
ind 41
= 448 1
* 0 5
= 1 634
spec 32 1 65
refl 31
law 637
subst 635 31 0 636 638
subst 633 0 31 639 453
mp 631 632 640
= 484 1
= 481 1
+ 40 5
* 6 17
= 1 645
spec 38 1 65
spec 37 5 647
refl 627
law 649
subst 646 627 644 648 650
+ 1 17
= 481 652
refl 479
law 654
subst 653 35 40 65 655
subst 643 644 627 651 656
subst 642 479 627 657 487
intro 658
gen 659
mp 630 641 660
gen 661
mp 43 626 662
intro 663
* 6 433
+ 435 433
= 665 666
imp 37 667
all 668
* 433 0
+ 441 0
= 670 671
ind 37
* 6 0
= 674 1
+ 448 0
= 1 676
add0 441
law 678
refl 671
law 680
subst 677 671 441 679 681
subst 447 441 671 682 456
mul0 433
law 684
subst 675 0 671 683 685
mp 672 673 686
s 17
* 688 6
= 689 1
+ 34 6
* 688 5
+ 692 688
= 693 1
+ 36 6
+ 45 5
+ 696 688
= 697 1
+ 36 5
s 699
+ 696 17
s 701
= 702 1
+ 479 1
s 704
+ 481 5
s 706
= 707 1
+ 479 433
+ 481 6
+ 1 6
= 710 711
refl 709
law 713
subst 712 479 435 490 714
= 1 710
addS 479 1
law 717
subst 716 709 705 718 714
subst 708 709 666 715 719
= 702 433
+ 696 1
+ 495 5
= 722 723
+ 113 5
+ 725 1
+ 578 5
= 726 727
all 728
spec 29 35 65
spec 729 1 730
spec 724 5 731
refl 700
law 733
subst 721 699 704 732 734
subst 703 705 666 720 735
addS 36 5
law 737
subst 698 700 666 736 738
+ 1 688
= 693 740
refl 691
law 742
subst 741 34 36 65 743
subst 694 695 666 739 744
mulS 6 1
law 746
subst 690 691 666 745 747
intro 748
gen 749
mp 669 687 750
gen 751
mp 39 664 752
intro 753
* 0 433
= 755 0
imp 32 756
all 757
* 0 0
= 759 0
ind 32
mul0 0
law 762
mp 760 761 763
* 0 6
= 765 1
+ 31 0
+ 634 0
= 768 1
add0 31
law 770
subst 769 31 0 65 771
mulS 0 1
law 773
subst 766 767 0 772 774
intro 775
gen 776
mp 758 764 777
mp 33 754 778
intro 779
+ 60 17
+ 781 5
= 782 1
+ 60 18
= 784 1
+ 17 13
+ 60 5
+ 787 17
= 1 788
+ 787 1
+ 60 8
= 790 791
+ 58 5
+ 793 1
+ 58 8
= 794 795
all 796
spec 23 17 65
spec 797 1 798
spec 792 5 799
refl 26
law 801
subst 789 26 786 800 802
+ 60 1
= 784 804
= 25 652
spec 15 5 65
spec 806 1 807
refl 20
law 809
subst 805 8 13 808 810
subst 785 786 26 803 811
+ 781 1
+ 60 25
= 813 814
spec 797 5 798
spec 815 1 816
subst 783 20 26 812 817
gen 818
gen 819
gen 820
mp 30 780 821
intro 822
+ 18 433
+ 17 524
= 824 825
imp 21 826
all 827
+ 8 0
+ 5 531
= 829 830
ind 21
+ 18 0
= 833 1
= 18 25
= 1 536
refl 531
law 837
subst 836 531 1 553 838
refl 8
law 840
subst 835 1 531 839 841
add0 8
law 843
subst 834 8 830 842 844
mp 831 832 845
+ 781 6
= 847 1
s 19
s 782
= 850 1
s 20
s 784
= 853 1
+ 17 9
+ 60 563
= 856 804
= 1 559
refl 524
law 859
subst 858 524 9 615 860
refl 855
law 862
subst 857 9 524 861 863
= 1 856
addS 17 8
law 866
subst 865 855 852 867 863
subst 854 855 825 864 868
= 850 433
refl 849
law 871
subst 870 19 20 65 872
subst 851 852 825 869 873
addS 18 1
law 875
subst 848 849 825 874 876
intro 877
gen 878
mp 828 846 879
gen 880
gen 881
mp 24 823 882
intro 883
+ 433 5
= 524 885
imp 14 886
all 887
= 531 2
ind 14
= 536 1
+ 0 5
= 1 892
spec 3 1 65
refl 2
law 895
subst 893 2 1 894 896
subst 891 1 2 897 553
mp 889 890 898
= 559 1
= 563 1
s 13
+ 6 17
= 1 903
spec 11 1 65
spec 10 5 905
refl 885
law 907
subst 904 885 902 906 908
= 563 433
refl 9
law 911
subst 910 8 13 65 912
subst 901 902 885 909 913
subst 900 9 885 914 615
intro 915
gen 916
mp 888 899 917
gen 918
mp 16 884 919
intro 920
+ 6 433
s 524
= 922 923
imp 10 924
all 925
+ 433 0
s 531
= 927 928
ind 10
+ 6 0
= 931 1
= 6 433
refl 433
law 934
subst 933 1 531 839 935
add0 433
law 937
subst 932 433 928 936 938
mp 929 930 939
+ 688 6
= 941 1
s 7
+ 688 5
s 944
= 945 1
s 9
s 563
= 948 433
refl 947
law 950
subst 949 9 524 861 951
= 945 433
refl 943
law 954
subst 953 7 9 65 955
subst 946 947 923 952 956
addS 6 1
law 958
subst 942 943 923 957 959
intro 960
gen 961
mp 926 940 962
gen 963
mp 12 921 964
intro 965
+ 0 433
= 967 433
imp 3 968
all 969
+ 0 0
= 971 0
ind 3
add0 0
law 974
mp 972 973 975
+ 0 6
= 977 1
s 2
s 892
= 980 433
refl 979
law 982
subst 981 2 1 65 983
addS 0 1
law 985
subst 978 979 433 984 986
intro 987
gen 988
mp 970 976 989
mp 4 966 990"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n0 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + (n1 * n4)) = (n3 + (n1 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n0 * n4) = n1)) → ((∃ n4 : Nat, (∃ n5 : Nat, ((n2 + (n1 * n4)) = (n3 + (n1 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n2 + (n0 * n4)) = (n3 + (n0 * n5))))))))))) :=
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
