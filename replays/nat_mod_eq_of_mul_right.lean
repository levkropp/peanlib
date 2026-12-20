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
v n2
* 1 2
v n1
* 3 4
+ 0 5
v n3
v n0
* 3 8
+ 7 9
= 6 10
bot
imp 11 12
all 13
imp 14 12
imp 15 12
all 16
imp 17 12
* 1 4
+ 0 19
* 1 8
+ 7 21
= 20 22
imp 23 12
all 24
imp 25 12
imp 26 12
all 27
imp 28 12
imp 18 29
all 30
all 31
all 32
all 33"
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
imp 64 62
* 58 5
+ 60 66
+ 17 59
= 67 68
imp 69 62
all 70
imp 71 62
imp 72 62
all 73
imp 74 62
v n5
* 76 5
+ 60 77
* 76 1
+ 17 79
= 78 80
imp 81 62
all 82
imp 83 62
imp 84 62
all 85
imp 86 62
imp 75 87
imp 65 88
all 89
all 90
all 91
all 92
* 76 17
* 94 5
+ 58 95
* 94 1
+ 60 97
= 96 98
imp 99 62
all 100
imp 101 62
imp 102 62
all 103
imp 104 62
= 59 66
imp 106 62
all 107
imp 108 62
= 79 94
imp 110 62
all 111
imp 112 62
v n6
* 114 60
* 115 5
+ 76 116
* 115 1
+ 17 118
= 117 119
imp 120 62
all 121
imp 122 62
imp 123 62
all 124
imp 125 62
* 114 5
+ 76 127
* 114 1
+ 17 129
= 128 130
imp 131 62
all 132
imp 133 62
imp 134 62
all 135
imp 136 62
imp 126 137
imp 113 138
= 129 115
imp 140 62
all 141
imp 142 62
v n7
* 144 58
* 145 5
+ 60 146
* 145 1
+ 17 148
= 147 149
imp 150 62
all 151
imp 152 62
imp 153 62
all 154
imp 155 62
* 144 5
+ 60 157
* 144 1
+ 17 159
= 158 160
imp 161 62
all 162
imp 163 62
imp 164 62
all 165
imp 166 62
imp 156 167
imp 143 168
all 169
= 159 60
imp 171 62
all 172
imp 173 62
v n8
* 175 5
+ 60 176
* 175 1
+ 17 178
= 177 179
imp 180 62
all 181
imp 182 62
imp 183 62
all 184
imp 185 62
imp 75 186
imp 174 187
all 188
all 189
* 60 1
hyp
spec 92 60 192
spec 190 191 193
spec 170 17 194
spec 139 5 195
= 191 191
spec 107 1 192
refl 191
law 199
mp 197 198 200
intro 201
mp 109 196 202
mp 105 203 192
intro 204
gen 205
gen 206
gen 207
gen 208
intro 209
+ 58 127
+ 60 129
= 211 212
imp 213 62
all 214
imp 215 62
imp 216 62
all 217
imp 218 62
+ 58 77
+ 60 79
= 220 221
imp 222 62
all 223
imp 224 62
imp 225 62
all 226
+ 76 157
+ 58 159
= 228 229
imp 230 62
all 231
imp 232 62
imp 233 62
all 234
imp 235 62
+ 114 176
+ 76 178
= 237 238
imp 239 62
all 240
imp 241 62
imp 242 62
all 243
imp 244 62
* 60 17
* 144 246
+ 76 247
= 248 229
imp 249 62
all 250
imp 251 62
spec 243 45 192
* 114 45
+ 58 254
* 114 46
+ 60 256
= 255 257
spec 250 46 192
= 248 1
* 114 17
* 261 5
+ 58 262
* 144 60
* 264 17
+ 76 265
= 266 1
+ 76 261
= 268 1
= 211 1
* 261 1
+ 60 271
* 264 5
+ 58 273
= 274 1
* 17 114
* 1 276
+ 277 60
* 60 5
* 144 279
+ 58 280
= 1 281
= 281 1
+ 60 277
+ 58 1
+ 1 58
= 285 286
spec 15 60 192
spec 287 277 288
= 281 285
= 280 1
* 1 17
* 114 292
* 5 60
* 144 294
= 295 1
* 1 261
* 5 264
= 298 35
* 1 144
= 159 300
spec 42 114 192
spec 301 17 302
refl 297
law 304
subst 299 261 276 303 305
* 1 114
* 307 17
* 5 144
* 309 1
* 5 159
= 310 311
spec 56 1 192
spec 55 114 313
spec 312 17 314
* 129 17
* 157 60
* 1 60
= 317 318
spec 301 1 302
refl 316
law 321
subst 319 129 307 320 322
= 1 317
* 157 1
* 144 35
= 325 326
* 176 1
* 175 35
= 328 329
all 330
spec 56 114 192
spec 331 1 332
spec 327 17 333
subst 324 316 293 334 322
subst 296 316 308 323 335
subst 296 308 297 315 336
subst 296 297 277 306 337
= 280 159
= 191 318
spec 42 17 192
spec 340 1 341
refl 256
law 343
subst 339 46 292 342 344
subst 291 293 277 338 345
refl 257
law 347
subst 290 256 277 346 348
subst 283 284 278 289 349
subst 282 257 278 350 348
= 274 285
= 273 1
* 276 1
* 60 144
* 355 5
= 356 1
* 17 307
* 60 309
= 359 1
* 292 114
* 294 1
* 5 191
= 362 363
spec 55 17 313
spec 364 114 365
* 46 114
* 279 144
= 368 300
refl 367
law 370
subst 369 46 292 342 371
= 1 368
* 279 1
* 60 35
= 374 375
* 66 1
* 58 35
= 377 378
all 379
spec 56 17 192
spec 380 1 381
spec 376 114 382
subst 373 367 358 383 371
subst 360 367 361 372 384
subst 360 361 277 366 385
* 17 129
* 60 157
= 388 191
refl 387
law 390
subst 389 129 307 320 391
* 355 1
* 60 159
= 393 394
spec 380 114 381
spec 395 1 396
subst 357 387 358 392 397
subst 357 358 277 386 398
= 273 40
refl 271
law 401
subst 400 261 276 303 402
subst 353 354 277 399 403
refl 272
law 405
subst 352 271 277 404 406
subst 275 284 278 289 407
subst 275 278 257 351 408
+ 58 40
= 211 410
= 1 264
refl 261
law 413
subst 412 261 76 192 414
refl 221
law 416
subst 411 76 261 415 417
subst 270 272 257 409 418
subst 269 221 257 419 192
+ 76 292
= 266 421
refl 263
law 423
subst 422 261 76 192 424
subst 267 220 257 420 425
* 5 276
+ 427 58
= 1 266
+ 58 427
+ 76 1
+ 1 76
= 431 432
spec 15 58 192
spec 433 427 434
= 266 431
= 265 1
* 276 5
* 355 17
= 439 1
* 5 114
* 17 441
* 17 144
* 60 443
= 444 1
* 5 17
* 446 114
* 17 60
* 448 1
* 17 191
= 449 450
all 376
spec 56 5 192
spec 452 17 453
spec 451 114 454
* 45 114
* 246 144
= 457 300
spec 340 5 341
refl 456
law 460
subst 458 45 446 459 461
= 1 457
* 246 1
* 60 46
= 464 465
spec 380 5 381
spec 466 114 467
subst 463 456 442 468 461
subst 445 456 447 462 469
subst 445 447 427 455 470
* 17 127
* 144 17
* 60 473
= 474 191
spec 301 5 302
refl 472
law 477
subst 475 127 441 476 478
spec 395 5 396
subst 440 472 442 479 480
subst 440 442 427 471 481
= 265 292
refl 262
law 484
subst 483 261 276 303 485
subst 437 438 427 482 486
subst 436 262 427 487 424
subst 267 430 428 435 488
subst 429 263 428 489 424
= 248 431
= 247 1
* 114 446
* 144 448
= 494 1
* 5 261
* 17 264
= 497 46
refl 496
law 499
subst 498 261 276 303 500
* 441 17
* 443 1
* 17 159
= 503 504
spec 452 114 453
spec 505 17 506
* 127 17
* 473 60
= 509 318
refl 508
law 511
subst 510 127 441 476 512
= 1 509
* 473 1
* 144 46
= 515 516
spec 331 5 332
spec 517 17 518
subst 514 508 493 519 512
subst 495 508 502 513 520
subst 495 502 496 507 521
subst 495 496 427 501 522
= 247 159
refl 254
law 525
subst 524 45 446 459 526
subst 492 493 427 523 527
refl 255
law 529
subst 491 254 427 528 530
subst 260 430 428 435 531
subst 260 428 263 490 532
subst 260 263 257 426 533
mp 258 259 534
intro 535
mp 252 253 536
intro 537
mp 245 192 538
intro 539
gen 540
mp 224 192 541
intro 542
dne 543
mp 236 192 544
intro 545
gen 546
mp 227 192 547
intro 548
dne 549
mp 219 192 550
intro 551
gen 552
mp 64 192 553
intro 554
dne 555
intro 556
intro 557
gen 558
gen 559
gen 560
gen 561
mp 93 210 562
intro 563
s 1
* 45 565
* 5 565
* 17 567
= 566 568
imp 54 569
all 570
* 35 0
* 1 0
* 5 573
= 572 574
ind 54
* 45 0
= 577 1
= 0 1
* 5 0
* 17 0
= 581 46
= 1 580
mul0 1
law 584
refl 573
law 586
subst 583 573 0 585 587
refl 580
law 589
subst 582 0 573 588 590
= 1 581
mul0 5
law 593
subst 592 580 0 594 590
subst 579 580 574 591 595
mul0 35
law 597
subst 578 0 574 596 598
mp 575 576 599
* 246 6
= 601 1
+ 52 45
* 246 5
+ 604 246
= 605 1
+ 53 45
* 60 45
+ 608 246
= 609 1
+ 35 5
* 17 611
+ 45 17
* 60 613
= 614 191
* 17 6
= 1 616
mulS 5 1
law 618
refl 567
law 620
subst 617 567 611 619 621
refl 612
law 623
subst 615 611 567 622 624
= 1 614
+ 45 1
* 60 627
+ 608 191
= 628 629
* 58 8
+ 66 59
= 631 632
all 633
spec 50 17 192
spec 634 35 635
spec 630 5 636
subst 626 612 607 637 624
subst 610 612 568 625 638
+ 1 246
= 605 640
refl 603
law 642
subst 641 52 53 192 643
subst 606 607 568 639 644
mulS 45 1
law 646
subst 602 603 568 645 647
intro 648
gen 649
mp 571 600 650
gen 651
gen 652
mp 57 564 653
intro 654
+ 5 565
* 17 656
* 17 565
+ 45 658
= 657 659
imp 48 660
all 661
+ 1 0
* 5 663
+ 35 580
= 664 665
ind 48
+ 5 0
* 17 668
= 669 1
= 45 1
+ 35 0
+ 45 0
= 673 627
refl 672
law 675
subst 674 0 580 595 676
= 1 673
add0 35
law 679
subst 678 672 35 680 676
subst 671 672 665 677 681
= 669 46
add0 1
law 684
refl 664
law 686
subst 683 663 1 685 687
subst 670 35 665 682 688
mp 666 667 689
+ 17 6
* 60 691
= 692 1
* 17 9
s 18
* 60 695
= 696 1
+ 44 17
* 60 18
+ 699 60
= 700 1
+ 47 17
+ 246 279
+ 703 60
= 704 1
+ 46 17
+ 45 706
+ 279 60
+ 246 708
+ 246 1
= 709 710
* 60 6
= 1 712
mulS 17 1
law 714
refl 658
law 716
subst 713 658 706 715 717
refl 707
law 719
subst 711 706 658 718 720
+ 703 1
+ 279 1
+ 246 723
= 722 724
* 58 60
+ 726 5
+ 727 1
+ 726 8
= 728 729
all 730
spec 23 45 192
spec 731 46 732
spec 725 17 733
subst 705 707 659 721 734
+ 1 60
= 700 736
refl 698
law 738
subst 737 44 47 192 739
subst 701 702 659 735 740
mulS 17 8
law 742
subst 697 698 659 741 743
= 692 191
addS 5 1
law 746
refl 657
law 748
subst 745 656 9 747 749
subst 693 694 659 744 750
intro 751
gen 752
mp 662 690 753
gen 754
gen 755
mp 51 655 756
intro 757
* 565 5
= 567 759
imp 41 760
all 761
= 573 31
ind 41
= 580 1
* 0 5
= 1 766
spec 32 1 192
refl 31
law 769
subst 767 31 0 768 770
subst 765 0 31 771 585
mp 763 764 772
= 616 1
= 613 1
+ 40 5
* 6 17
= 1 777
spec 38 1 192
spec 37 5 779
refl 759
law 781
subst 778 759 776 780 782
+ 1 17
= 613 784
refl 611
law 786
subst 785 35 40 192 787
subst 775 776 759 783 788
subst 774 611 759 789 619
intro 790
gen 791
mp 762 773 792
gen 793
mp 43 758 794
intro 795
* 6 565
+ 567 565
= 797 798
imp 37 799
all 800
* 565 0
+ 573 0
= 802 803
ind 37
* 6 0
= 806 1
+ 580 0
= 1 808
add0 573
law 810
refl 803
law 812
subst 809 803 573 811 813
subst 579 573 803 814 588
mul0 565
law 816
subst 807 0 803 815 817
mp 804 805 818
s 17
* 820 6
= 821 1
+ 34 6
* 820 5
+ 824 820
= 825 1
+ 36 6
+ 45 5
+ 828 820
= 829 1
+ 36 5
s 831
+ 828 17
s 833
= 834 1
+ 611 1
s 836
+ 613 5
s 838
= 839 1
+ 611 565
+ 613 6
+ 1 6
= 842 843
refl 841
law 845
subst 844 611 567 622 846
= 1 842
addS 611 1
law 849
subst 848 841 837 850 846
subst 840 841 798 847 851
= 834 565
+ 828 1
+ 627 5
= 854 855
+ 246 5
+ 857 1
+ 710 5
= 858 859
all 860
spec 29 35 192
spec 861 1 862
spec 856 5 863
refl 832
law 865
subst 853 831 836 864 866
subst 835 837 798 852 867
addS 36 5
law 869
subst 830 832 798 868 870
+ 1 820
= 825 872
refl 823
law 874
subst 873 34 36 192 875
subst 826 827 798 871 876
mulS 6 1
law 878
subst 822 823 798 877 879
intro 880
gen 881
mp 801 819 882
gen 883
mp 39 796 884
intro 885
* 0 565
= 887 0
imp 32 888
all 889
* 0 0
= 891 0
ind 32
mul0 0
law 894
mp 892 893 895
* 0 6
= 897 1
+ 31 0
+ 766 0
= 900 1
add0 31
law 902
subst 901 31 0 192 903
mulS 0 1
law 905
subst 898 899 0 904 906
intro 907
gen 908
mp 890 896 909
mp 33 886 910
intro 911
+ 60 17
+ 913 5
= 914 1
+ 60 18
= 916 1
+ 17 13
+ 60 5
+ 919 17
= 1 920
+ 919 1
+ 60 8
= 922 923
+ 58 5
+ 925 1
+ 58 8
= 926 927
all 928
spec 23 17 192
spec 929 1 930
spec 924 5 931
refl 26
law 933
subst 921 26 918 932 934
+ 60 1
= 916 936
= 25 784
spec 15 5 192
spec 938 1 939
refl 20
law 941
subst 937 8 13 940 942
subst 917 918 26 935 943
+ 913 1
+ 60 25
= 945 946
spec 929 5 930
spec 947 1 948
subst 915 20 26 944 949
gen 950
gen 951
gen 952
mp 30 912 953
intro 954
+ 18 565
+ 17 656
= 956 957
imp 21 958
all 959
+ 8 0
+ 5 663
= 961 962
ind 21
+ 18 0
= 965 1
= 18 25
= 1 668
refl 663
law 969
subst 968 663 1 685 970
refl 8
law 972
subst 967 1 663 971 973
add0 8
law 975
subst 966 8 962 974 976
mp 963 964 977
+ 913 6
= 979 1
s 19
s 914
= 982 1
s 20
s 916
= 985 1
+ 17 9
+ 60 695
= 988 936
= 1 691
refl 656
law 991
subst 990 656 9 747 992
refl 987
law 994
subst 989 9 656 993 995
= 1 988
addS 17 8
law 998
subst 997 987 984 999 995
subst 986 987 957 996 1000
= 982 565
refl 981
law 1003
subst 1002 19 20 192 1004
subst 983 984 957 1001 1005
addS 18 1
law 1007
subst 980 981 957 1006 1008
intro 1009
gen 1010
mp 960 978 1011
gen 1012
gen 1013
mp 24 955 1014
intro 1015
+ 565 5
= 656 1017
imp 14 1018
all 1019
= 663 2
ind 14
= 668 1
+ 0 5
= 1 1024
spec 3 1 192
refl 2
law 1027
subst 1025 2 1 1026 1028
subst 1023 1 2 1029 685
mp 1021 1022 1030
= 691 1
= 695 1
s 13
+ 6 17
= 1 1035
spec 11 1 192
spec 10 5 1037
refl 1017
law 1039
subst 1036 1017 1034 1038 1040
= 695 565
refl 9
law 1043
subst 1042 8 13 192 1044
subst 1033 1034 1017 1041 1045
subst 1032 9 1017 1046 747
intro 1047
gen 1048
mp 1020 1031 1049
gen 1050
mp 16 1016 1051
intro 1052
+ 6 565
s 656
= 1054 1055
imp 10 1056
all 1057
+ 565 0
s 663
= 1059 1060
ind 10
+ 6 0
= 1063 1
= 6 565
refl 565
law 1066
subst 1065 1 663 971 1067
add0 565
law 1069
subst 1064 565 1060 1068 1070
mp 1061 1062 1071
+ 820 6
= 1073 1
s 7
+ 820 5
s 1076
= 1077 1
s 9
s 695
= 1080 565
refl 1079
law 1082
subst 1081 9 656 993 1083
= 1077 565
refl 1075
law 1086
subst 1085 7 9 192 1087
subst 1078 1079 1055 1084 1088
addS 6 1
law 1090
subst 1074 1075 1055 1089 1091
intro 1092
gen 1093
mp 1058 1072 1094
gen 1095
mp 12 1053 1096
intro 1097
+ 0 565
= 1099 565
imp 3 1100
all 1101
+ 0 0
= 1103 0
ind 3
add0 0
law 1106
mp 1104 1105 1107
+ 0 6
= 1109 1
s 2
s 1024
= 1112 565
refl 1111
law 1114
subst 1113 2 1 192 1115
addS 0 1
law 1117
subst 1110 1111 565 1116 1118
intro 1119
gen 1120
mp 1102 1108 1121
mp 4 1098 1122"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + ((n0 * n3) * n4)) = (n2 + ((n0 * n3) * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + ((n0 * n3) * n4)) = (n2 + ((n0 * n3) * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n2 + (n0 * n5)))))))))) :=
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
