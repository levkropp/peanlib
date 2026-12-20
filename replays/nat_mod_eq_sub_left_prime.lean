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
  peanis_table% "v n2
v n0
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
+ 9 1
= 10 3
imp 11 5
all 12
imp 13 5
imp 8 14
imp 14 8
imp 16 5
imp 15 17
imp 18 5
v n5
* 20 9
+ 3 21
* 20 1
+ 0 23
= 22 24
imp 25 5
all 26
imp 27 5
imp 28 5
all 29
imp 30 5
v n4
+ 32 1
= 33 20
imp 34 5
all 35
imp 36 5
+ 3 9
= 38 32
imp 37 39
+ 20 1
= 41 32
imp 42 5
all 43
imp 44 5
z
= 9 46
imp 45 47
imp 48 5
imp 40 49
imp 50 5
+ 3 1
= 52 20
imp 53 5
all 54
imp 55 5
= 2 32
imp 56 57
= 41 3
imp 59 5
all 60
imp 61 5
= 1 46
imp 62 63
imp 64 5
imp 58 65
imp 66 5
v n7
* 68 9
+ 3 69
* 68 1
+ 0 71
= 70 72
imp 73 5
all 74
imp 75 5
imp 76 5
all 77
imp 78 5
imp 67 79
imp 51 80
all 81
all 82
imp 31 83
imp 19 84
all 85
all 86
all 87
all 88"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
= 2 5
bot
imp 69 70
all 71
imp 72 70
all 73
= 25 5
imp 75 70
all 76
imp 77 70
s 17
+ 79 1
= 80 6
imp 81 70
all 82
imp 83 70
imp 78 84
all 85
all 86
= 1 0
imp 88 70
s 1
= 5 90
imp 91 70
all 92
imp 93 70
imp 89 94
all 95
imp 78 70
= 8 17
imp 98 70
all 99
imp 100 70
imp 97 101
all 102
all 103
v n3
* 105 5
+ 17 106
* 105 1
+ 17 108
= 107 109
imp 110 70
all 111
imp 112 70
imp 113 70
all 114
imp 115 70
all 116
all 117
v n4
+ 17 119
v n5
* 121 5
+ 120 122
+ 17 105
* 121 1
+ 124 125
= 123 126
imp 127 70
all 128
imp 129 70
imp 130 70
all 131
imp 132 70
+ 119 122
+ 105 125
= 134 135
imp 136 70
all 137
imp 138 70
imp 139 70
all 140
imp 141 70
imp 133 142
all 143
all 144
all 145
all 146
+ 105 122
+ 17 125
= 148 149
imp 150 70
all 151
imp 152 70
imp 153 70
all 154
imp 155 70
= 134 149
imp 157 70
all 158
imp 159 70
imp 160 70
all 161
imp 162 70
imp 156 163
imp 142 164
all 165
all 166
all 167
all 168
+ 119 17
+ 170 122
+ 105 17
+ 172 125
= 171 173
imp 174 70
all 175
imp 176 70
imp 177 70
all 178
imp 179 70
imp 142 180
all 181
all 182
all 183
all 184
* 119 5
+ 105 186
* 119 1
+ 17 188
= 187 189
imp 190 70
all 191
imp 192 70
imp 193 70
all 194
imp 195 70
+ 17 186
+ 105 188
= 197 198
imp 199 70
all 200
imp 201 70
imp 202 70
all 203
imp 204 70
imp 196 205
all 206
all 207
all 208
v n6
* 210 5
+ 121 211
* 210 1
+ 119 213
= 212 214
imp 215 70
all 216
imp 217 70
imp 218 70
all 219
imp 220 70
+ 121 105
+ 222 211
+ 170 213
= 223 224
imp 225 70
all 226
imp 227 70
imp 228 70
all 229
imp 230 70
+ 105 211
+ 17 213
= 232 233
imp 234 70
all 235
imp 236 70
imp 237 70
all 238
imp 239 70
imp 231 240
imp 221 241
all 242
all 243
all 244
all 245
all 246
+ 119 1
= 248 121
imp 249 70
all 250
imp 251 70
imp 252 70
v n7
* 254 5
+ 105 255
* 254 1
+ 17 257
= 256 258
imp 259 70
all 260
imp 261 70
imp 262 70
all 263
imp 264 70
hyp
v n8
* 267 5
+ 119 268
* 267 1
+ 17 270
= 269 271
imp 272 70
all 273
imp 274 70
imp 275 70
all 276
imp 277 70
= 17 1
= 1 5
+ 121 1
= 281 105
imp 282 70
all 283
imp 284 70
+ 105 1
= 286 121
imp 287 70
all 288
imp 289 70
= 25 119
imp 290 291
imp 285 88
imp 293 70
imp 292 294
mp 293 266 266
intro 296
intro 297
mp 295 266 298
intro 299
dne 300
imp 290 70
= 248 5
imp 303 70
all 304
imp 305 70
imp 306 70
= 8 119
imp 308 70
all 309
imp 310 70
imp 307 311
spec 103 17 266
spec 312 119 313
imp 252 290
imp 290 252
imp 316 70
imp 315 317
mp 316 266 266
intro 319
intro 320
mp 318 266 321
intro 322
dne 323
mp 290 324 266
mp 252 266 325
intro 326
mp 302 314 327
mp 285 301 328
refl 1
law 330
subst 280 1 0 329 331
= 281 119
imp 333 70
all 334
imp 335 70
+ 105 5
= 337 119
imp 252 338
= 5 0
imp 336 340
imp 341 70
imp 339 342
mp 341 266 266
intro 344
intro 345
mp 343 266 346
intro 347
dne 348
= 281 5
imp 350 70
all 351
imp 352 70
imp 353 70
= 8 121
imp 355 70
all 356
imp 357 70
imp 354 358
spec 103 105 266
spec 359 119 360
mp 253 361 266
mp 336 349 362
subst 279 0 1 332 363
+ 17 268
= 365 271
imp 366 70
all 367
imp 368 70
imp 369 70
all 370
imp 371 70
spec 117 121 266
spec 372 5 373
subst 278 5 1 364 374
mp 265 266 375
intro 376
+ 222 255
+ 170 257
= 378 379
imp 380 70
all 381
imp 382 70
imp 383 70
all 384
imp 385 70
+ 121 255
+ 119 257
= 387 388
imp 389 70
all 390
imp 391 70
imp 392 70
all 393
imp 394 70
+ 210 268
+ 121 270
= 396 397
imp 398 70
all 399
imp 400 70
imp 401 70
all 402
imp 403 70
+ 210 119
+ 405 268
+ 121 17
+ 407 270
= 406 408
imp 409 70
all 410
imp 411 70
imp 412 70
all 413
imp 414 70
imp 415 278
imp 404 416
v n9
* 418 5
+ 254 419
* 418 1
+ 210 421
= 420 422
imp 423 70
all 424
imp 425 70
imp 426 70
all 427
imp 428 70
+ 254 105
+ 430 419
+ 210 17
+ 432 421
= 431 433
imp 434 70
all 435
imp 436 70
imp 437 70
all 438
imp 439 70
+ 105 419
+ 17 421
= 441 442
imp 443 70
all 444
imp 445 70
imp 446 70
all 447
imp 448 70
imp 440 449
imp 429 450
all 451
v n10
* 453 5
+ 267 454
* 453 1
+ 119 456
= 455 457
imp 458 70
all 459
imp 460 70
imp 461 70
all 462
imp 463 70
+ 267 105
+ 465 454
+ 170 456
= 466 467
imp 468 70
all 469
imp 470 70
imp 471 70
all 472
imp 473 70
+ 105 454
+ 17 456
= 475 476
imp 477 70
all 478
imp 479 70
imp 480 70
all 481
imp 482 70
imp 474 483
imp 464 484
all 485
all 486
v n11
* 488 5
+ 121 489
* 488 1
+ 119 491
= 490 492
imp 493 70
all 494
imp 495 70
imp 496 70
all 497
imp 498 70
+ 222 489
+ 170 491
= 500 501
imp 502 70
all 503
imp 504 70
imp 505 70
all 506
imp 507 70
+ 105 489
+ 17 491
= 509 510
imp 511 70
all 512
imp 513 70
imp 514 70
all 515
imp 516 70
imp 508 517
imp 499 518
all 519
all 520
all 521
spec 246 121 266
spec 522 105 523
spec 487 17 524
spec 452 5 525
spec 417 1 526
mp 395 527 266
= 406 271
imp 529 70
all 530
imp 531 70
imp 532 70
all 533
imp 534 70
= 1 337
mp 292 266 266
intro 537
intro 538
mp 295 266 539
intro 540
dne 541
mp 315 266 266
intro 543
intro 544
mp 318 266 545
intro 546
dne 547
mp 252 548 266
mp 290 542 549
refl 25
law 551
subst 536 25 119 550 552
+ 254 270
= 365 554
imp 555 70
all 556
imp 557 70
imp 558 70
all 559
imp 560 70
= 1 170
mp 339 266 266
intro 563
intro 564
mp 343 266 565
intro 566
dne 567
mp 252 568 266
refl 337
law 570
subst 562 337 119 569 571
spec 372 119 373
subst 561 119 337 572 573
subst 535 119 25 553 574
mp 386 528 575
mp 265 266 576
intro 577
mp 253 377 578
intro 579
dne 580
intro 581
intro 582
gen 583
gen 584
intro 585
intro 586
gen 587
gen 588
gen 589
gen 590
intro 591
+ 119 105
+ 593 211
= 594 224
imp 595 70
all 596
imp 597 70
imp 598 70
all 599
imp 600 70
+ 120 255
+ 124 257
= 602 603
imp 604 70
all 605
imp 606 70
imp 607 70
all 608
imp 609 70
+ 119 255
+ 105 257
= 611 612
imp 613 70
all 614
imp 615 70
imp 616 70
all 617
imp 618 70
imp 610 619
+ 17 121
+ 621 268
+ 124 270
= 622 623
imp 624 70
all 625
imp 626 70
imp 627 70
all 628
imp 629 70
+ 121 268
+ 105 270
= 631 632
imp 633 70
all 634
imp 635 70
imp 636 70
all 637
imp 638 70
imp 630 639
all 640
+ 120 419
+ 124 421
= 642 643
imp 644 70
all 645
imp 646 70
imp 647 70
all 648
imp 649 70
+ 119 419
+ 105 421
= 651 652
imp 653 70
all 654
imp 655 70
imp 656 70
all 657
imp 658 70
imp 650 659
all 660
all 661
spec 146 119 266
spec 662 5 663
spec 641 1 664
spec 620 17 665
+ 222 213
= 594 667
imp 668 70
all 669
imp 670 70
imp 671 70
all 672
imp 673 70
+ 121 119
+ 675 255
+ 405 257
= 676 677
imp 678 70
all 679
imp 680 70
imp 681 70
all 682
imp 683 70
+ 405 255
= 685 258
imp 686 70
all 687
imp 688 70
imp 689 70
all 690
imp 691 70
= 676 258
imp 693 70
all 694
imp 695 70
imp 696 70
all 697
imp 698 70
imp 692 699
imp 684 700
+ 210 121
+ 702 268
= 703 632
imp 704 70
all 705
imp 706 70
imp 707 70
all 708
imp 709 70
+ 105 268
= 711 271
imp 712 70
all 713
imp 714 70
imp 715 70
all 716
imp 717 70
= 703 271
imp 719 70
all 720
imp 721 70
imp 722 70
all 723
imp 724 70
imp 718 725
imp 710 726
all 727
= 651 442
imp 729 70
all 730
imp 731 70
imp 732 70
all 733
imp 734 70
imp 449 735
imp 659 736
all 737
all 738
spec 168 119 266
spec 739 18 740
spec 728 337 741
spec 701 25 742
+ 119 211
+ 121 213
= 744 745
imp 746 70
all 747
imp 748 70
imp 749 70
all 750
imp 751 70
+ 210 257
= 387 753
imp 754 70
all 755
imp 756 70
imp 757 70
all 758
imp 759 70
+ 407 255
+ 432 257
= 761 762
imp 763 70
all 764
imp 765 70
imp 766 70
all 767
imp 768 70
imp 760 769
= 396 632
imp 771 70
all 772
imp 773 70
imp 774 70
all 775
imp 776 70
+ 432 268
+ 172 270
= 778 779
imp 780 70
all 781
imp 782 70
imp 783 70
all 784
imp 785 70
imp 777 786
all 787
+ 170 419
+ 172 421
= 789 790
imp 791 70
all 792
imp 793 70
imp 794 70
all 795
imp 796 70
imp 659 797
all 798
all 799
spec 184 119 266
spec 800 17 801
spec 788 105 802
spec 770 5 803
+ 210 255
= 805 258
imp 806 70
all 807
imp 808 70
imp 809 70
all 810
imp 811 70
+ 17 255
= 813 753
imp 814 70
all 815
imp 816 70
imp 817 70
all 818
imp 819 70
imp 812 820
= 365 632
imp 822 70
all 823
imp 824 70
imp 825 70
all 826
imp 827 70
imp 718 828
all 829
spec 208 119 266
spec 830 105 831
spec 821 17 832
mp 221 833 266
mp 752 804 834
mp 674 743 835
mp 231 836 266
mp 601 666 837
intro 838
intro 839
gen 840
gen 841
gen 842
gen 843
gen 844
mp 247 592 845
intro 846
+ 119 125
= 148 848
imp 849 70
all 850
imp 851 70
imp 852 70
all 853
imp 854 70
spec 750 1 266
= 189 187
spec 850 5 266
* 121 17
+ 119 859
= 1 860
refl 187
law 862
subst 861 187 189 266 863
mp 857 858 864
intro 865
mp 852 856 866
intro 867
mp 752 266 868
intro 869
gen 870
mp 192 266 871
intro 872
dne 873
mp 855 266 874
intro 875
gen 876
mp 195 266 877
intro 878
dne 879
intro 880
gen 881
gen 882
gen 883
mp 209 847 884
intro 885
+ 593 213
= 223 887
imp 888 70
all 889
imp 890 70
imp 891 70
all 892
imp 893 70
+ 675 257
= 685 895
imp 896 70
all 897
imp 898 70
imp 899 70
all 900
imp 901 70
* 210 17
+ 222 903
= 904 887
imp 905 70
all 906
imp 907 70
spec 900 5 266
spec 906 1 266
= 904 1
+ 134 17
+ 121 903
+ 913 105
= 914 1
+ 135 17
+ 744 105
= 917 1
* 1 121
+ 919 124
= 1 594
= 594 1
+ 124 919
+ 105 119
* 5 210
+ 924 925
= 926 1
+ 919 105
+ 17 928
+ 925 1
+ 105 930
+ 925 286
= 931 932
+ 119 8
+ 5 248
= 934 935
all 936
spec 34 17 266
spec 937 919 938
spec 933 105 939
+ 105 919
+ 17 941
+ 119 925
+ 105 943
= 944 286
+ 1 119
= 248 946
spec 15 105 266
spec 947 919 948
refl 942
law 950
subst 945 941 928 949 951
+ 924 1
+ 105 248
= 953 954
+ 119 5
+ 956 1
= 957 934
all 958
spec 23 17 266
spec 959 105 960
spec 955 919 961
subst 927 942 929 952 962
subst 927 929 920 940 963
+ 924 211
= 965 953
* 1 210
= 213 967
spec 59 121 266
spec 968 1 969
refl 126
law 971
subst 966 125 919 970 972
+ 1 211
= 594 974
spec 947 17 948
refl 173
law 977
subst 975 172 124 976 978
subst 922 126 923 973 979
subst 922 923 920 964 980
subst 921 173 920 981 978
+ 928 17
+ 925 119
+ 984 105
= 985 1
+ 919 172
+ 925 593
= 988 930
refl 987
law 990
subst 989 172 124 976 991
+ 984 1
+ 925 248
= 993 994
* 17 254
+ 996 5
+ 997 1
+ 996 8
= 998 999
all 1000
spec 23 919 266
spec 1001 105 1002
spec 995 17 1003
subst 986 987 920 992 1004
+ 1 105
= 917 1006
= 744 1
= 744 248
refl 135
law 1010
subst 1009 125 919 970 1011
subst 1008 941 928 949 1012
refl 916
law 1014
subst 1007 135 928 1013 1015
subst 918 983 920 1005 1016
subst 918 920 173 982 1017
= 914 1006
refl 912
law 1020
subst 1019 134 135 266 1021
subst 915 916 173 1018 1022
* 5 121
+ 1024 120
= 1 914
+ 1024 119
+ 1027 17
* 17 210
+ 1029 121
+ 1030 105
= 1031 1
+ 1024 170
+ 1029 222
+ 1029 1
= 1034 1035
+ 1 121
= 281 1037
spec 15 119 266
spec 1038 17 1039
refl 1033
law 1041
subst 1036 170 120 1040 1042
+ 1030 1
+ 1029 281
= 1044 1045
* 105 254
+ 1047 5
+ 1048 1
+ 1047 8
= 1049 1050
all 1051
spec 23 1024 266
spec 1052 119 1053
spec 1046 17 1054
subst 1032 1033 1025 1043 1055
= 913 1
+ 119 1024
spec 1038 1024 1039
= 913 281
spec 968 5 969
refl 134
law 1062
subst 1060 122 1024 1061 1063
subst 1057 1058 1027 1059 1064
subst 1019 134 1027 1065 1021
subst 915 1028 1025 1056 1066
subst 1026 912 1025 1067 1021
+ 120 1024
+ 105 121
+ 1070 1029
= 1071 1
+ 17 1027
+ 105 1035
+ 1029 286
= 1074 1075
spec 937 1024 938
spec 1076 119 1077
+ 17 1058
+ 121 1029
+ 105 1080
= 1081 286
refl 1079
law 1083
subst 1082 1058 1027 1059 1084
+ 1070 1
+ 105 281
= 1086 1087
spec 959 119 960
spec 1088 1024 1089
subst 1072 1079 1073 1085 1090
subst 1072 1073 1025 1078 1091
+ 1070 903
= 1093 1086
refl 123
law 1095
subst 1094 122 1024 1061 1096
+ 1 903
= 904 1098
refl 171
law 1100
subst 1099 170 120 1040 1101
subst 911 123 1069 1097 1102
subst 911 1069 1025 1092 1103
subst 911 1025 912 1068 1104
subst 911 912 173 1023 1105
mp 174 910 1106
intro 1107
mp 908 909 1108
intro 1109
mp 902 266 1110
intro 1111
gen 1112
mp 138 266 1113
intro 1114
dne 1115
mp 894 266 1116
intro 1117
gen 1118
mp 141 266 1119
intro 1120
dne 1121
intro 1122
gen 1123
gen 1124
gen 1125
gen 1126
mp 185 886 1127
intro 1128
+ 105 213
= 212 1130
imp 1131 70
all 1132
imp 1133 70
imp 1134 70
all 1135
imp 1136 70
= 805 388
imp 1138 70
all 1139
imp 1140 70
imp 1141 70
all 1142
imp 1143 70
+ 254 268
= 1145 397
imp 1146 70
all 1147
imp 1148 70
imp 1149 70
all 1150
imp 1151 70
+ 267 419
= 1153 422
imp 1154 70
all 1155
imp 1156 70
imp 1157 70
all 1158
imp 1159 70
* 267 170
+ 254 1161
= 1162 397
imp 1163 70
all 1164
imp 1165 70
spec 1158 337 266
* 254 337
+ 210 1168
* 254 25
+ 119 1170
= 1169 1171
spec 1164 25 266
= 1162 1
* 254 105
+ 210 1175
+ 1176 255
* 267 119
+ 254 1178
* 267 17
+ 1179 1180
= 1181 1
* 254 17
+ 121 1183
+ 1184 255
* 267 105
+ 210 1186
+ 1187 1180
= 1188 1
+ 387 1183
+ 210 1180
+ 1191 1186
= 1192 1
+ 388 1183
+ 631 1186
= 1195 1
* 1 254
+ 996 119
+ 1197 1198
* 267 337
+ 121 1200
= 1 1201
= 1201 1
+ 1197 996
+ 119 1204
* 5 267
* 105 267
+ 1206 1207
+ 121 1208
= 1209 1
+ 119 996
+ 1197 1211
+ 121 1207
+ 1206 1213
+ 1206 1
= 1214 1215
spec 1038 996 1039
refl 1212
law 1218
subst 1216 1211 1198 1217 1219
+ 121 1215
+ 1206 281
= 1221 1222
+ 210 8
+ 210 1
+ 5 1225
= 1224 1226
all 1227
spec 34 119 266
spec 1228 1197 1229
spec 1223 996 1230
subst 1210 1212 1199 1220 1231
= 1201 281
= 1200 1
* 254 42
+ 5 105
* 267 1236
= 1237 1
+ 257 1183
+ 268 1186
= 1240 1
+ 1197 1183
+ 1206 1186
= 1243 1215
* 1 267
= 270 1245
spec 59 254 266
spec 1246 17 1247
refl 1242
law 1249
subst 1244 1183 996 1248 1250
+ 1 1186
= 1240 1252
spec 1246 1 1247
refl 1239
law 1255
subst 1253 257 1197 1254 1256
subst 1241 1242 1204 1251 1257
* 267 8
+ 268 270
= 1259 1260
* 418 8
+ 419 421
= 1262 1263
all 1264
spec 67 254 266
spec 1265 1 1266
spec 1261 17 1267
subst 1238 1239 1204 1258 1268
= 1200 270
= 286 1006
spec 15 17 266
spec 1271 1 1272
refl 1170
law 1274
subst 1270 25 42 1273 1275
subst 1234 1235 1204 1269 1276
refl 1171
law 1278
subst 1233 1170 1204 1277 1279
subst 1203 1205 1199 1232 1280
subst 1202 1171 1199 1281 1279
+ 1197 119
+ 1283 996
+ 1206 121
+ 1285 1207
= 1286 1
+ 1285 1
= 1288 1222
* 17 418
+ 1290 5
+ 1291 1
+ 1290 8
= 1292 1293
all 1294
spec 23 1197 266
spec 1295 119 1296
spec 1289 996 1297
subst 1287 1212 1199 1220 1298
+ 1283 1183
+ 1285 1186
= 1301 1288
refl 1300
law 1303
subst 1302 1183 996 1248 1304
= 1195 1252
= 631 1
+ 119 1197
spec 1038 1197 1039
= 631 281
refl 388
law 1311
subst 1310 257 1197 1254 1312
subst 1307 1308 1283 1309 1313
refl 1194
law 1315
subst 1306 388 1283 1314 1316
subst 1196 1300 1284 1305 1317
subst 1196 1284 1199 1299 1318
subst 1196 1199 1171 1282 1319
= 1192 1252
refl 1190
law 1322
subst 1321 387 388 266 1323
subst 1193 1194 1171 1320 1324
* 5 254
+ 996 121
+ 1326 1327
= 1 1192
+ 1326 121
+ 1330 996
* 17 267
+ 1332 210
+ 1333 1207
= 1334 1
+ 121 996
+ 1326 1336
+ 210 1207
+ 1332 1338
+ 1332 1
= 1339 1340
+ 1 210
= 1225 1342
spec 15 121 266
spec 1343 996 1344
refl 1337
law 1346
subst 1341 1336 1327 1345 1347
+ 1333 1
+ 1332 1225
= 1349 1350
* 105 418
+ 1352 5
+ 1353 1
+ 1352 8
= 1354 1355
all 1356
spec 23 1326 266
spec 1357 121 1358
spec 1351 996 1359
subst 1335 1337 1328 1348 1360
+ 1330 1183
+ 1333 1186
= 1363 1349
refl 1362
law 1365
subst 1364 1183 996 1248 1366
= 1191 1
+ 121 1326
spec 1343 1326 1344
= 1191 1225
spec 1246 5 1247
refl 387
law 1373
subst 1371 255 1326 1372 1374
subst 1368 1369 1330 1370 1375
subst 1321 387 1330 1376 1323
subst 1193 1362 1331 1367 1377
subst 1193 1331 1328 1361 1378
subst 1329 1190 1328 1379 1323
+ 1327 1326
+ 1207 210
+ 1382 1332
= 1383 1
+ 996 1330
+ 1207 1340
+ 1207 1
+ 1332 1387
= 1386 1388
* 119 418
+ 1390 8
+ 1390 1
+ 5 1392
= 1391 1393
all 1394
spec 34 996 266
spec 1395 1326 1396
spec 1389 121 1397
+ 996 1369
+ 210 1332
+ 1207 1400
= 1401 1387
refl 1399
law 1403
subst 1402 1369 1330 1370 1404
+ 1382 1
+ 1207 1225
= 1406 1407
+ 1390 5
+ 1409 1
= 1410 1391
all 1411
spec 23 996 266
spec 1412 121 1413
spec 1408 1326 1414
subst 1384 1399 1385 1405 1415
subst 1384 1385 1328 1398 1416
+ 1327 255
+ 1382 1180
= 1419 1406
refl 1418
law 1421
subst 1420 255 1326 1372 1422
+ 1 1180
= 1188 1424
= 1187 1
= 1187 1225
refl 1184
law 1428
subst 1427 1183 996 1248 1429
subst 1426 1336 1327 1345 1430
refl 1185
law 1432
subst 1425 1184 1327 1431 1433
subst 1189 1418 1381 1423 1434
subst 1189 1381 1328 1417 1435
subst 1189 1328 1190 1380 1436
subst 1189 1190 1171 1325 1437
= 1181 1424
refl 1177
law 1440
subst 1439 1176 1184 266 1441
subst 1182 1185 1171 1438 1442
+ 1047 210
+ 1326 1444
= 1 1181
+ 1444 1326
* 119 267
+ 1448 254
+ 1449 1332
= 1450 1
+ 1326 210
+ 1047 1452
+ 1448 1340
+ 1448 1
+ 1332 1455
= 1454 1456
* 121 418
+ 1458 8
+ 1458 1
+ 5 1460
= 1459 1461
all 1462
spec 34 1047 266
spec 1463 1326 1464
spec 1457 210 1465
+ 210 1326
+ 1047 1467
+ 254 1332
+ 1448 1469
= 1470 1455
+ 254 1
+ 1 254
= 1472 1473
spec 15 210 266
spec 1474 1326 1475
refl 1468
law 1477
subst 1471 1467 1452 1476 1478
+ 1449 1
+ 1448 1472
= 1480 1481
+ 1458 5
+ 1483 1
= 1484 1459
all 1485
spec 23 1047 266
spec 1486 210 1487
spec 1482 1326 1488
subst 1451 1468 1453 1479 1489
subst 1451 1453 1445 1466 1490
+ 1444 255
+ 1449 1180
= 1493 1480
refl 1492
law 1495
subst 1494 255 1326 1372 1496
= 1179 1
+ 210 1047
spec 1474 1047 1475
= 1179 1472
spec 1246 105 1247
refl 1176
law 1503
subst 1501 1175 1047 1502 1504
subst 1498 1499 1444 1500 1505
subst 1439 1176 1444 1506 1441
subst 1182 1492 1447 1497 1507
subst 1182 1447 1445 1491 1508
subst 1446 1177 1445 1509 1441
+ 1326 1047
+ 210 1511
+ 1332 1448
+ 254 1513
= 1514 1
+ 1326 1499
+ 254 1448
+ 1332 1517
= 1518 1340
refl 1516
law 1520
subst 1519 1499 1444 1500 1521
+ 254 1340
+ 1332 1472
= 1523 1524
+ 267 8
+ 267 1
+ 5 1527
= 1526 1528
all 1529
spec 34 210 266
spec 1530 1326 1531
spec 1525 1047 1532
subst 1515 1516 1445 1522 1533
= 1162 1472
= 1161 1
* 254 1236
* 267 120
= 1538 1
+ 255 1175
+ 1180 1178
= 1541 1
+ 1326 1175
+ 1332 1178
= 1544 1340
refl 1543
law 1546
subst 1545 1175 1047 1502 1547
+ 1 1178
= 1541 1549
refl 1540
law 1551
subst 1550 255 1326 1372 1552
subst 1542 1543 1511 1548 1553
* 267 25
+ 1180 270
= 1555 1556
spec 1265 5 1266
spec 1557 105 1558
subst 1539 1540 1511 1554 1559
= 1161 270
spec 947 5 948
refl 1168
law 1563
subst 1561 337 1236 1562 1564
subst 1536 1537 1511 1560 1565
refl 1169
law 1567
subst 1535 1168 1511 1566 1568
subst 1174 1512 1445 1534 1569
subst 1174 1445 1177 1510 1570
subst 1174 1177 1171 1443 1571
mp 1172 1173 1572
intro 1573
mp 1166 1167 1574
intro 1575
mp 1160 266 1576
intro 1577
gen 1578
mp 391 266 1579
intro 1580
dne 1581
mp 1152 266 1582
intro 1583
gen 1584
mp 394 266 1585
intro 1586
dne 1587
mp 1144 266 1588
intro 1589
gen 1590
mp 138 266 1591
intro 1592
dne 1593
mp 1137 266 1594
intro 1595
gen 1596
mp 141 266 1597
intro 1598
dne 1599
intro 1600
intro 1601
gen 1602
gen 1603
gen 1604
gen 1605
mp 169 1129 1606
intro 1607
+ 121 257
= 805 1609
imp 1610 70
all 1611
imp 1612 70
imp 1613 70
all 1614
imp 1615 70
= 913 214
imp 1617 70
all 1618
imp 1619 70
spec 1614 5 266
spec 1618 1 266
+ 17 134
+ 17 135
= 1623 1624
+ 1 913
+ 1 744
= 1626 1627
= 913 744
imp 1628 1629
+ 1 1176
= 1631 13
= 1176 5
imp 1632 1633
all 1634
spec 46 134 266
spec 1635 135 1636
spec 1630 17 1637
+ 105 913
= 1639 1
= 1093 1
= 965 1
+ 105 744
= 1 1643
= 1643 1
= 1643 286
refl 1624
law 1647
subst 1646 135 928 1013 1648
subst 1645 929 920 940 1649
subst 1644 1624 920 1650 1648
subst 1642 923 920 964 973
subst 1642 920 1624 1651 1652
subst 1641 126 1624 1653 266
= 1 1093
subst 1641 1069 1025 1092 1097
subst 1655 123 1025 1656 1096
= 1639 286
refl 1623
law 1659
subst 1658 134 1027 1065 1660
subst 1640 1073 1025 1078 1661
subst 1640 1025 123 1657 1662
subst 1640 123 1624 1654 1663
mp 1625 1638 1664
mp 136 1622 1665
intro 1666
mp 1620 1621 1667
intro 1668
mp 1616 266 1669
intro 1670
gen 1671
mp 129 266 1672
intro 1673
dne 1674
mp 221 266 1675
intro 1676
gen 1677
mp 132 266 1678
intro 1679
dne 1680
intro 1681
gen 1682
gen 1683
gen 1684
gen 1685
mp 147 1608 1686
intro 1687
* 17 0
+ 5 1689
+ 5 63
= 1690 1691
imp 1692 70
all 1693
imp 1694 70
spec 114 0 266
* 5 0
+ 1 1697
= 1698 1698
spec 1693 0 266
refl 1698
law 1701
mp 1699 1700 1702
intro 1703
mp 1695 1696 1704
intro 1705
gen 1706
gen 1707
mp 118 1688 1708
intro 1709
= 80 5
imp 1711 70
all 1712
imp 1713 70
imp 1714 70
= 8 79
imp 1716 70
all 1717
imp 1718 70
imp 1715 1719
all 1720
imp 103 1721
all 1722
imp 73 70
= 8 0
imp 1725 70
all 1726
imp 1727 70
imp 1724 1728
all 1729
ind 103
spec 73 1 266
mp 73 266 1732
intro 1733
dne 1734
intro 1735
gen 1736
mp 1730 1731 1737
spec 95 1 266
mp 89 1739 266
s 105
= 25 1741
imp 1742 70
all 1743
imp 1744 70
s 119
= 8 1746
imp 1747 70
all 1748
imp 1749 70
= 1 17
refl 5
law 1752
subst 1751 5 90 266 1753
= 8 105
imp 1755 70
all 1756
imp 1757 70
spec 86 1 266
spec 85 17 1759
= 286 5
imp 1761 70
all 1762
imp 1763 70
imp 1764 70
spec 312 1 266
+ 1741 1
= 1767 17
imp 1768 70
all 1769
imp 1770 70
+ 1746 1
= 1772 5
imp 1773 70
all 1774
imp 1775 70
= 1772 6
imp 1777 70
all 1778
imp 1779 70
imp 306 1780
spec 86 17 266
spec 1781 1 1782
mp 1764 1783 266
subst 1776 90 5 1754 1784
mp 1771 266 1785
intro 1786
mp 1765 1766 1787
mp 1758 1760 1788
subst 1750 90 5 1754 1789
mp 1745 266 1790
intro 1791
gen 1792
mp 93 1740 1793
intro 1794
dne 1795
mp 1719 266 1796
intro 1797
= 8 1741
imp 1799 70
all 1800
imp 1801 70
subst 280 1 0 266 331
spec 73 6 266
subst 1802 0 1 1803 1804
mp 1719 266 1805
intro 1806
mp 89 1798 1807
intro 1808
dne 1809
intro 1810
gen 1811
intro 1812
gen 1813
mp 1723 1738 1814
mp 104 1710 1815
intro 1816
= 90 0
imp 1818 70
= 6 90
imp 1820 70
all 1821
imp 1822 70
imp 1819 1823
imp 95 1824
all 1825
= 0 0
imp 1827 70
= 0 90
imp 1829 70
all 1830
imp 1831 70
imp 1828 1832
ind 95
refl 0
law 1835
mp 1827 266 1836
intro 1837
dne 1838
intro 1839
mp 1833 1834 1840
= 90 90
spec 1821 1 266
refl 90
law 1844
mp 1842 1843 1845
intro 1846
intro 1847
intro 1848
gen 1849
mp 1826 1841 1850
mp 96 1817 1851
intro 1852
= 1767 79
imp 1854 70
all 1855
imp 1856 70
spec 1855 1 266
+ 1741 5
= 1859 90
subst 536 25 5 266 552
subst 1751 5 25 1861 1753
= 1859 1
s 0
+ 1864 42
s 25
s 337
= 1 1867
= 1867 1
+ 42 1864
+ 1236 1864
= 1871 1
+ 1864 17
+ 1 1873
+ 1864 1
+ 5 1875
+ 1864 8
= 1876 1877
spec 34 1 266
spec 33 1864 1879
spec 1878 17 1880
+ 17 1864
+ 1 1882
+ 105 1864
+ 5 1884
= 1885 8
spec 1271 1864 1272
refl 1883
law 1888
subst 1886 1882 1873 1887 1889
+ 1236 1
+ 5 286
= 1891 1892
spec 23 1 266
spec 22 17 1894
spec 1893 1864 1895
subst 1872 1883 1874 1890 1896
subst 1872 1874 1865 1881 1897
s 42
= 1 1871
+ 42 0
s 1901
+ 1236 0
s 1903
= 1904 90
add0 42
law 1906
refl 1902
law 1908
subst 1905 1901 42 1907 1909
addS 42 0
law 1911
subst 1872 1902 1899 1910 1912
refl 1870
law 1914
subst 1900 1870 1899 1913 1915
= 1867 90
refl 1866
law 1918
subst 1917 25 42 1273 1919
subst 1869 1899 1870 1916 1920
subst 1869 1870 1865 1898 1921
subst 1868 1866 1865 1922 1919
+ 1873 1
+ 1864 105
+ 1925 5
= 1926 1
+ 1864 25
+ 1864 337
= 1929 1875
refl 1928
law 1931
subst 1930 25 42 1273 1932
+ 1925 1
+ 1864 286
= 1934 1935
+ 1864 5
+ 1937 1
= 1938 1877
all 1939
spec 23 1864 266
spec 1940 17 1941
spec 1936 1 1942
subst 1927 1928 1865 1933 1943
= 1859 13
= 1741 1
= 1 1884
= 1884 1
+ 17 0
s 1949
+ 105 0
s 1951
= 1952 90
add0 17
law 1954
refl 1950
law 1956
subst 1953 1949 17 1955 1957
addS 17 0
law 1959
subst 1948 1950 79 1958 1960
refl 1882
law 1962
subst 1947 1882 79 1961 1963
subst 1946 1882 1873 1887 1964
refl 80
law 1966
subst 1945 79 1873 1965 1967
subst 1863 1924 1865 1944 1968
subst 1863 1865 1866 1923 1969
subst 1860 25 5 1862 1970
mp 81 1858 1971
intro 1972
mp 1857 266 1973
intro 1974
gen 1975
mp 77 266 1976
intro 1977
dne 1978
intro 1979
gen 1980
gen 1981
mp 87 1853 1982
intro 1983
spec 71 1 266
spec 3 1 266
mp 3 1985 1986
intro 1987
gen 1988
mp 74 1984 1989
intro 1990
+ 5 90
* 17 1992
* 17 90
+ 62 1994
= 1993 1995
imp 65 1996
all 1997
+ 1 0
* 5 1999
+ 52 1697
= 2000 2001
ind 65
+ 5 0
* 17 2004
= 2005 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 2009 2010
= 1 1689
mul0 5
law 2013
refl 1697
law 2015
subst 2012 1697 0 2014 2016
refl 2008
law 2018
subst 2011 0 1697 2017 2019
= 1 2009
add0 52
law 2022
subst 2021 2008 52 2023 2019
subst 2007 2008 2001 2020 2024
= 2005 63
add0 1
law 2027
refl 2000
law 2029
subst 2026 1999 1 2028 2030
subst 2006 52 2001 2025 2031
mp 2002 2003 2032
+ 17 6
* 105 2034
= 2035 1
* 17 9
s 18
* 105 2038
= 2039 1
+ 61 17
* 105 18
+ 2042 105
= 2043 1
+ 64 17
* 105 17
+ 2046 106
+ 2047 105
= 2048 1
+ 63 17
+ 62 2050
+ 106 105
+ 2046 2052
+ 2046 1
= 2053 2054
* 105 6
= 1 2056
mulS 17 1
law 2058
refl 1994
law 2060
subst 2057 1994 2050 2059 2061
refl 2051
law 2063
subst 2055 2050 1994 2062 2064
+ 2047 1
+ 106 1
+ 2046 2067
= 2066 2068
* 119 105
+ 2070 5
+ 2071 1
+ 2070 8
= 2072 2073
all 2074
spec 23 62 266
spec 2075 63 2076
spec 2069 17 2077
subst 2049 2051 1995 2065 2078
= 2043 1006
refl 2041
law 2081
subst 2080 61 64 266 2082
subst 2044 2045 1995 2079 2083
mulS 17 8
law 2085
subst 2040 2041 1995 2084 2086
= 2035 108
addS 5 1
law 2089
refl 1993
law 2091
subst 2088 1992 9 2090 2092
subst 2036 2037 1995 2087 2093
intro 2094
gen 2095
mp 1998 2033 2096
gen 2097
gen 2098
mp 68 1991 2099
intro 2100
* 5 90
* 90 5
= 2102 2103
imp 58 2104
all 2105
* 1 0
= 2107 48
ind 58
= 1697 1
* 0 5
= 1 2111
spec 49 1 266
refl 48
law 2114
subst 2112 48 0 2113 2115
mul0 1
law 2117
subst 2110 0 48 2116 2118
mp 2108 2109 2119
* 17 6
= 2121 1
+ 52 5
+ 62 17
= 2124 1
+ 57 5
* 6 17
= 1 2127
spec 55 1 266
spec 54 5 2129
refl 2103
law 2131
subst 2128 2103 2126 2130 2132
= 2124 42
refl 2123
law 2135
subst 2134 52 57 266 2136
subst 2125 2126 2103 2133 2137
mulS 5 1
law 2139
subst 2122 2123 2103 2138 2140
intro 2141
gen 2142
mp 2106 2120 2143
gen 2144
mp 60 2101 2145
intro 2146
* 6 90
+ 2102 90
= 2148 2149
imp 54 2150
all 2151
* 90 0
+ 2107 0
= 2153 2154
ind 54
* 6 0
= 2157 1
= 0 1
+ 1697 0
= 1 2160
add0 2107
law 2162
refl 2154
law 2164
subst 2161 2154 2107 2163 2165
= 1 1697
refl 2107
law 2168
subst 2167 2107 0 2118 2169
subst 2159 2107 2154 2166 2170
mul0 90
law 2172
subst 2158 0 2154 2171 2173
mp 2155 2156 2174
* 79 6
= 2176 1
+ 51 6
* 79 5
+ 2179 79
= 2180 1
+ 53 6
+ 62 5
+ 2183 79
= 2184 1
+ 53 5
s 2186
+ 2183 17
s 2188
= 2189 1
+ 2123 1
s 2191
+ 2124 5
s 2193
= 2194 1
+ 2123 90
+ 2124 6
+ 1 6
= 2197 2198
= 1 2121
refl 2102
law 2201
subst 2200 2102 2123 2140 2202
refl 2196
law 2204
subst 2199 2123 2102 2203 2205
= 1 2197
addS 2123 1
law 2208
subst 2207 2196 2192 2209 2205
subst 2195 2196 2149 2206 2210
= 2189 90
+ 2183 1
+ 2010 5
= 2213 2214
+ 2046 5
+ 2216 1
+ 2054 5
= 2217 2218
all 2219
spec 29 52 266
spec 2220 1 2221
spec 2215 5 2222
refl 2187
law 2224
subst 2212 2186 2191 2223 2225
subst 2190 2192 2149 2211 2226
addS 53 5
law 2228
subst 2185 2187 2149 2227 2229
+ 1 79
= 2180 2231
refl 2178
law 2233
subst 2232 51 53 266 2234
subst 2181 2182 2149 2230 2235
mulS 6 1
law 2237
subst 2177 2178 2149 2236 2238
intro 2239
gen 2240
mp 2152 2175 2241
gen 2242
mp 56 2147 2243
intro 2244
* 0 90
= 2246 0
imp 49 2247
all 2248
* 0 0
= 2250 0
ind 49
mul0 0
law 2253
mp 2251 2252 2254
* 0 6
= 2256 1
+ 48 0
+ 2111 0
= 2259 1
add0 48
law 2261
subst 2260 48 0 266 2262
mulS 0 1
law 2264
subst 2257 2258 0 2263 2265
intro 2266
gen 2267
mp 2249 2255 2268
mp 50 2245 2269
intro 2270
= 286 25
= 105 17
imp 2272 2273
= 248 8
= 119 5
imp 2275 2276
all 2277
spec 40 17 266
spec 2278 5 2279
spec 2274 1 2280
= 337 1
= 1236 1
spec 15 1 266
spec 14 5 2284
subst 2283 13 8 2285 266
subst 2282 42 8 2286 1273
mp 36 2281 2287
intro 2288
gen 2289
gen 2290
gen 2291
mp 47 2271 2292
intro 2293
+ 17 90
= 2295 1992
imp 2296 37
imp 38 2297
all 2298
= 2004 1999
= 5 1
imp 2300 2301
ind 38
= 1949 1
subst 2304 1999 1 2028 266
= 1 1949
add0 5
law 2307
refl 2004
law 2309
subst 2306 2004 5 2308 2310
subst 279 2004 1 2305 2311
intro 2312
mp 2302 2303 2313
= 1866 9
inj 25 8
law 2316
+ 105 6
= 2318 1
subst 2319 1992 9 2090 266
= 1 2318
addS 17 1
law 2322
refl 2295
law 2324
subst 2321 2295 1866 2323 2325
subst 1869 2295 9 2320 2326
mp 2315 2317 2327
mp 36 266 2328
intro 2329
intro 2330
gen 2331
mp 2299 2314 2332
gen 2333
gen 2334
mp 41 2294 2335
intro 2336
+ 105 18
= 2338 1
+ 172 5
= 2340 1
+ 5 17
+ 2342 1
+ 124 1
+ 17 286
= 2344 2345
+ 337 1
+ 105 8
= 2347 2348
all 2349
spec 23 5 266
spec 2350 17 2351
spec 2346 1 2352
= 2340 13
spec 1271 5 1272
refl 19
law 2356
subst 2354 18 2342 2355 2357
subst 2341 2343 31 2353 2358
= 1 2340
+ 172 1
+ 105 25
= 2361 2362
spec 959 5 960
spec 2363 1 2364
subst 2360 19 20 2365 2357
subst 2339 19 31 2359 2366
gen 2367
gen 2368
gen 2369
mp 35 2337 2370
intro 2371
+ 17 13
+ 337 17
= 1 2374
spec 959 1 960
spec 2349 5 2376
refl 26
law 2378
subst 2375 26 2373 2377 2379
= 2338 286
= 25 42
spec 15 5 266
spec 2382 1 2383
refl 20
law 2385
subst 2381 8 13 2384 2386
subst 2339 2373 26 2380 2387
subst 2341 20 26 2388 2365
gen 2389
gen 2390
gen 2391
mp 30 2372 2392
intro 2393
+ 18 90
+ 17 1992
= 2395 2396
imp 21 2397
all 2398
+ 8 0
+ 5 1999
= 2400 2401
ind 21
+ 18 0
= 2404 1
= 18 25
= 1 2004
refl 1999
law 2408
subst 2407 1999 1 2028 2409
refl 8
law 2411
subst 2406 1 1999 2410 2412
add0 8
law 2414
subst 2405 8 2401 2413 2415
mp 2402 2403 2416
+ 172 6
= 2418 1
s 19
s 2340
= 2421 1
s 20
s 2338
= 2424 1
+ 17 9
+ 105 2038
= 2427 286
= 1 2034
refl 1992
law 2430
subst 2429 1992 9 2090 2431
refl 2426
law 2433
subst 2428 9 1992 2432 2434
= 1 2427
addS 17 8
law 2437
subst 2436 2426 2423 2438 2434
subst 2425 2426 2396 2435 2439
= 2421 90
refl 2420
law 2442
subst 2441 19 20 266 2443
subst 2422 2423 2396 2440 2444
addS 18 1
law 2446
subst 2419 2420 2396 2445 2447
intro 2448
gen 2449
mp 2399 2417 2450
gen 2451
gen 2452
mp 24 2394 2453
intro 2454
+ 90 5
= 1992 2456
imp 14 2457
all 2458
= 1999 2
ind 14
= 2004 1
+ 0 5
= 1 2463
refl 2
law 2465
subst 2464 2 1 1986 2466
subst 2462 1 2 2467 2028
mp 2460 2461 2468
= 2034 1
= 2038 1
s 13
+ 6 17
= 1 2473
spec 11 1 266
spec 10 5 2475
refl 2456
law 2477
subst 2474 2456 2472 2476 2478
= 2038 90
refl 9
law 2481
subst 2480 8 13 266 2482
subst 2471 2472 2456 2479 2483
subst 2470 9 2456 2484 2090
intro 2485
gen 2486
mp 2459 2469 2487
gen 2488
mp 16 2455 2489
intro 2490
+ 6 90
s 1992
= 2492 2493
imp 10 2494
all 2495
+ 90 0
s 1999
= 2497 2498
ind 10
+ 6 0
= 2501 1
subst 1820 1 1999 2410 1845
add0 90
law 2504
subst 2502 90 2498 2503 2505
mp 2499 2500 2506
+ 79 6
= 2508 1
s 7
+ 79 5
s 2511
= 2512 1
s 9
s 2038
= 2515 90
refl 2514
law 2517
subst 2516 9 1992 2432 2518
= 2512 90
refl 2510
law 2521
subst 2520 7 9 266 2522
subst 2513 2514 2493 2519 2523
addS 6 1
law 2525
subst 2509 2510 2493 2524 2526
intro 2527
gen 2528
mp 2496 2507 2529
gen 2530
mp 12 2491 2531
intro 2532
+ 0 90
= 2534 90
imp 3 2535
all 2536
+ 0 0
= 2538 0
ind 3
add0 0
law 2541
mp 2539 2540 2542
+ 0 6
= 2544 1
s 2
s 2463
= 2547 90
refl 2546
law 2549
subst 2548 2 1 266 2550
addS 0 1
law 2552
subst 2545 2546 90 2551 2553
intro 2554
gen 2555
mp 2537 2543 2556
mp 4 2533 2557"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 18
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 4
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 18 result0
    (link Peanis.Theory.pa target part0.rest 4 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n2 + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False)) → ((((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n1) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False) → (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n2 + n6) = n1) → False)) → False) → ((n2 + n4) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = n2) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n6 : Nat, (((n3 + n6) = n1) → False)) → False) → ((n3 + n5) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = n3) → False)) → False) → (n5 = 0)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + (n0 * n6)) = (n5 + (n0 * n7))) → False)) → False) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n2 + n4) = n1)) → (∃ n4 : Nat, ((n3 + n4) = n1))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n1)) → (∃ n4 : Nat, ((n2 + n4) = n1)))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((n2 + (n0 * n4)) = (n3 + (n0 * n5))))) → (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n2 + n6) = n1)) → ((n2 + n4) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n2)) → (n4 = 0))) → ((((∃ n6 : Nat, ((n3 + n6) = n1)) → ((n3 + n5) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n3)) → (n5 = 0))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + (n0 * n6)) = (n5 + (n0 * n7))))))))))))))) :=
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
