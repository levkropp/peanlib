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
v n0
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
= 2 9
imp 10 5
all 11
imp 12 5
v n5
* 14 9
+ 0 15
* 14 1
+ 3 17
= 16 18
imp 19 5
all 20
imp 21 5
imp 22 5
all 23
imp 24 5
+ 14 1
v n4
= 26 27
imp 28 5
all 29
imp 30 5
+ 27 9
= 32 0
imp 31 33
+ 27 1
= 35 14
imp 36 5
all 37
imp 38 5
z
= 9 40
imp 39 41
imp 42 5
imp 34 43
imp 44 5
= 26 0
imp 46 5
all 47
imp 48 5
= 35 3
imp 49 50
= 2 14
imp 52 5
all 53
imp 54 5
= 1 40
imp 55 56
imp 57 5
imp 51 58
imp 59 5
v n7
* 61 9
+ 0 62
* 61 1
+ 3 64
= 63 65
imp 66 5
all 67
imp 68 5
imp 69 5
all 70
imp 71 5
imp 60 72
imp 45 73
all 74
all 75
imp 25 76
imp 13 77
imp 8 78
all 79
all 80
all 81
all 82"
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
v n4
+ 17 69
v n5
* 71 5
+ 70 72
v n3
+ 17 74
* 71 1
+ 75 76
= 73 77
bot
imp 78 79
all 80
imp 81 79
imp 82 79
all 83
imp 84 79
+ 69 72
+ 74 76
= 86 87
imp 88 79
all 89
imp 90 79
imp 91 79
all 92
imp 93 79
imp 85 94
all 95
all 96
all 97
all 98
+ 74 72
+ 17 76
= 100 101
imp 102 79
all 103
imp 104 79
imp 105 79
all 106
imp 107 79
= 86 101
imp 109 79
all 110
imp 111 79
imp 112 79
all 113
imp 114 79
imp 108 115
imp 94 116
all 117
all 118
all 119
all 120
+ 69 17
+ 122 72
+ 74 17
+ 124 76
= 123 125
imp 126 79
all 127
imp 128 79
imp 129 79
all 130
imp 131 79
imp 94 132
all 133
all 134
all 135
all 136
* 69 5
+ 74 138
* 69 1
+ 17 140
= 139 141
imp 142 79
all 143
imp 144 79
imp 145 79
all 146
imp 147 79
+ 17 138
+ 74 140
= 149 150
imp 151 79
all 152
imp 153 79
imp 154 79
all 155
imp 156 79
imp 148 157
all 158
all 159
all 160
v n6
* 162 5
+ 71 163
* 162 1
+ 69 165
= 164 166
imp 167 79
all 168
imp 169 79
imp 170 79
all 171
imp 172 79
+ 71 74
+ 174 163
+ 122 165
= 175 176
imp 177 79
all 178
imp 179 79
imp 180 79
all 181
imp 182 79
+ 74 163
+ 17 165
= 184 185
imp 186 79
all 187
imp 188 79
imp 189 79
all 190
imp 191 79
imp 183 192
imp 173 193
all 194
all 195
all 196
all 197
all 198
* 74 5
+ 17 200
* 74 1
+ 17 202
= 201 203
imp 204 79
all 205
imp 206 79
imp 207 79
all 208
imp 209 79
all 210
all 211
+ 162 74
v n7
* 214 5
+ 213 215
+ 162 17
* 214 1
+ 217 218
= 216 219
imp 220 79
all 221
imp 222 79
imp 223 79
all 224
imp 225 79
+ 162 215
+ 162 218
= 227 228
imp 229 79
all 230
imp 231 79
imp 232 79
all 233
imp 234 79
v n8
* 236 5
+ 214 237
* 236 1
+ 214 239
= 238 240
imp 241 79
all 242
imp 243 79
imp 244 79
all 245
imp 246 79
+ 214 69
+ 248 237
+ 214 17
+ 250 239
= 249 251
imp 252 79
all 253
imp 254 79
imp 255 79
all 256
imp 257 79
+ 69 237
+ 17 239
= 259 260
imp 261 79
all 262
imp 263 79
imp 264 79
all 265
imp 266 79
imp 258 267
imp 247 268
v n9
* 270 5
+ 236 271
* 270 1
+ 236 273
= 272 274
imp 275 79
all 276
imp 277 79
imp 278 79
all 279
imp 280 79
+ 236 74
+ 282 271
+ 236 17
+ 284 273
= 283 285
imp 286 79
all 287
imp 288 79
imp 289 79
all 290
imp 291 79
+ 74 271
+ 17 273
= 293 294
imp 295 79
all 296
imp 297 79
imp 298 79
all 299
imp 300 79
imp 292 301
imp 281 302
all 303
v n10
* 305 5
+ 270 306
* 305 1
+ 69 308
= 307 309
imp 310 79
all 311
imp 312 79
imp 313 79
all 314
imp 315 79
+ 270 74
+ 317 306
+ 122 308
= 318 319
imp 320 79
all 321
imp 322 79
imp 323 79
all 324
imp 325 79
+ 74 306
+ 17 308
= 327 328
imp 329 79
all 330
imp 331 79
imp 332 79
all 333
imp 334 79
imp 326 335
imp 316 336
all 337
all 338
v n11
* 340 5
+ 71 341
* 340 1
+ 69 343
= 342 344
imp 345 79
all 346
imp 347 79
imp 348 79
all 349
imp 350 79
+ 174 341
+ 122 343
= 352 353
imp 354 79
all 355
imp 356 79
imp 357 79
all 358
imp 359 79
+ 74 341
+ 17 343
= 361 362
imp 363 79
all 364
imp 365 79
imp 366 79
all 367
imp 368 79
imp 360 369
imp 351 370
all 371
all 372
all 373
hyp
spec 198 71 375
spec 374 69 376
spec 339 69 377
spec 304 5 378
spec 269 1 379
+ 17 237
= 381 260
imp 382 79
all 383
imp 384 79
imp 385 79
all 386
imp 387 79
spec 211 71 375
spec 388 69 389
mp 235 380 390
= 249 260
imp 392 79
all 393
imp 394 79
imp 395 79
all 396
imp 397 79
+ 69 1
+ 71 5
= 1 400
+ 71 1
= 402 74
imp 403 79
all 404
imp 405 79
= 399 17
imp 406 407
+ 74 1
= 409 71
imp 410 79
all 411
imp 412 79
= 1 0
imp 413 414
imp 415 79
imp 408 416
mp 408 375 375
intro 418
intro 419
mp 417 375 420
intro 421
dne 422
mp 406 423 375
refl 399
law 425
subst 401 399 17 424 426
+ 71 239
= 381 428
imp 429 79
all 430
imp 431 79
imp 432 79
all 433
imp 434 79
+ 69 5
+ 71 17
= 1 437
= 402 69
imp 439 79
all 440
imp 441 79
= 436 74
imp 442 443
= 399 71
imp 445 79
all 446
imp 447 79
= 5 0
imp 448 449
imp 450 79
imp 444 451
mp 444 375 375
intro 453
intro 454
mp 452 375 455
intro 456
dne 457
mp 442 458 375
refl 436
law 460
subst 438 436 74 459 461
subst 435 74 436 462 375
subst 398 17 399 427 463
mp 226 391 464
intro 465
intro 466
gen 467
gen 468
intro 469
intro 470
intro 471
gen 472
gen 473
gen 474
gen 475
intro 476
* 17 0
+ 5 478
+ 5 63
= 479 480
imp 481 79
all 482
imp 483 79
spec 208 0 375
* 5 0
+ 1 486
= 487 487
spec 482 0 375
refl 487
law 490
mp 488 489 491
intro 492
mp 484 485 493
intro 494
gen 495
gen 496
mp 212 477 497
intro 498
+ 69 74
+ 500 163
= 501 176
imp 502 79
all 503
imp 504 79
imp 505 79
all 506
imp 507 79
+ 70 215
+ 75 218
= 509 510
imp 511 79
all 512
imp 513 79
imp 514 79
all 515
imp 516 79
+ 69 215
+ 74 218
= 518 519
imp 520 79
all 521
imp 522 79
imp 523 79
all 524
imp 525 79
imp 517 526
+ 17 71
+ 528 237
+ 75 239
= 529 530
imp 531 79
all 532
imp 533 79
imp 534 79
all 535
imp 536 79
+ 71 237
+ 74 239
= 538 539
imp 540 79
all 541
imp 542 79
imp 543 79
all 544
imp 545 79
imp 537 546
all 547
+ 70 271
+ 75 273
= 549 550
imp 551 79
all 552
imp 553 79
imp 554 79
all 555
imp 556 79
+ 69 271
+ 74 273
= 558 559
imp 560 79
all 561
imp 562 79
imp 563 79
all 564
imp 565 79
imp 557 566
all 567
all 568
spec 98 69 375
spec 569 5 570
spec 548 1 571
spec 527 17 572
+ 174 165
= 501 574
imp 575 79
all 576
imp 577 79
imp 578 79
all 579
imp 580 79
+ 71 69
+ 582 215
+ 162 69
+ 584 218
= 583 585
imp 586 79
all 587
imp 588 79
imp 589 79
all 590
imp 591 79
+ 584 215
+ 17 218
= 593 594
imp 595 79
all 596
imp 597 79
imp 598 79
all 599
imp 600 79
= 583 594
imp 602 79
all 603
imp 604 79
imp 605 79
all 606
imp 607 79
imp 601 608
imp 592 609
+ 162 71
+ 611 237
= 612 539
imp 613 79
all 614
imp 615 79
imp 616 79
all 617
imp 618 79
+ 74 237
= 620 260
imp 621 79
all 622
imp 623 79
imp 624 79
all 625
imp 626 79
= 612 260
imp 628 79
all 629
imp 630 79
imp 631 79
all 632
imp 633 79
imp 627 634
imp 619 635
all 636
+ 74 5
= 558 294
imp 639 79
all 640
imp 641 79
imp 642 79
all 643
imp 644 79
imp 301 645
imp 566 646
all 647
all 648
spec 120 69 375
spec 649 18 650
spec 637 638 651
spec 610 25 652
+ 69 163
+ 71 165
= 654 655
imp 656 79
all 657
imp 658 79
imp 659 79
all 660
imp 661 79
+ 71 215
= 663 228
imp 664 79
all 665
imp 666 79
imp 667 79
all 668
imp 669 79
+ 437 215
= 671 219
imp 672 79
all 673
imp 674 79
imp 675 79
all 676
imp 677 79
imp 670 678
+ 162 237
= 680 539
imp 681 79
all 682
imp 683 79
imp 684 79
all 685
imp 686 79
+ 217 237
+ 124 239
= 688 689
imp 690 79
all 691
imp 692 79
imp 693 79
all 694
imp 695 79
imp 687 696
all 697
+ 122 271
+ 124 273
= 699 700
imp 701 79
all 702
imp 703 79
imp 704 79
all 705
imp 706 79
imp 566 707
all 708
all 709
spec 136 69 375
spec 710 17 711
spec 698 74 712
spec 679 5 713
= 227 594
imp 715 79
all 716
imp 717 79
imp 718 79
all 719
imp 720 79
+ 17 215
= 722 228
imp 723 79
all 724
imp 725 79
imp 726 79
all 727
imp 728 79
imp 721 729
= 381 539
imp 731 79
all 732
imp 733 79
imp 734 79
all 735
imp 736 79
imp 627 737
all 738
spec 160 69 375
spec 739 74 740
spec 730 17 741
mp 173 742 375
mp 662 714 743
mp 581 653 744
mp 183 745 375
mp 508 573 746
intro 747
intro 748
gen 749
gen 750
gen 751
gen 752
gen 753
mp 199 499 754
intro 755
+ 69 76
= 100 757
imp 758 79
all 759
imp 760 79
imp 761 79
all 762
imp 763 79
spec 660 1 375
= 141 139
spec 759 5 375
* 71 17
+ 69 768
= 1 769
refl 139
law 771
subst 770 139 141 375 772
mp 766 767 773
intro 774
mp 761 765 775
intro 776
mp 662 375 777
intro 778
gen 779
mp 144 375 780
intro 781
dne 782
mp 764 375 783
intro 784
gen 785
mp 147 375 786
intro 787
dne 788
intro 789
gen 790
gen 791
gen 792
mp 161 756 793
intro 794
+ 500 165
= 175 796
imp 797 79
all 798
imp 799 79
imp 800 79
all 801
imp 802 79
+ 582 218
= 593 804
imp 805 79
all 806
imp 807 79
imp 808 79
all 809
imp 810 79
* 162 17
+ 174 812
= 813 796
imp 814 79
all 815
imp 816 79
spec 809 5 375
spec 815 1 375
= 813 1
+ 86 17
+ 71 812
+ 822 74
= 823 1
+ 87 17
+ 654 74
= 826 1
* 1 71
+ 828 75
= 1 501
= 501 1
+ 75 828
+ 74 69
* 5 162
+ 833 834
= 835 1
+ 828 74
+ 17 837
+ 834 1
+ 74 839
+ 834 409
= 840 841
+ 69 8
+ 5 399
= 843 844
all 845
spec 34 17 375
spec 846 828 847
spec 842 74 848
+ 74 828
+ 17 850
+ 69 834
+ 74 852
= 853 409
+ 1 69
= 399 855
spec 15 74 375
spec 856 828 857
refl 851
law 859
subst 854 850 837 858 860
+ 833 1
+ 74 399
= 862 863
+ 436 1
= 865 843
all 866
spec 23 17 375
spec 867 74 868
spec 864 828 869
subst 836 851 838 861 870
subst 836 838 829 849 871
+ 833 163
= 873 862
* 1 162
= 165 875
spec 59 71 375
spec 876 1 877
refl 77
law 879
subst 874 76 828 878 880
+ 1 163
= 501 882
spec 856 17 857
refl 125
law 885
subst 883 124 75 884 886
subst 831 77 832 881 887
subst 831 832 829 872 888
subst 830 125 829 889 886
+ 837 17
+ 834 69
+ 892 74
= 893 1
+ 828 124
+ 834 500
= 896 839
refl 895
law 898
subst 897 124 75 884 899
+ 892 1
+ 834 399
= 901 902
* 17 214
+ 904 5
+ 905 1
+ 904 8
= 906 907
all 908
spec 23 828 375
spec 909 74 910
spec 903 17 911
subst 894 895 829 900 912
+ 1 74
= 826 914
= 654 1
= 654 399
refl 87
law 918
subst 917 76 828 878 919
subst 916 850 837 858 920
refl 825
law 922
subst 915 87 837 921 923
subst 827 891 829 913 924
subst 827 829 125 890 925
= 823 914
refl 821
law 928
subst 927 86 87 375 929
subst 824 825 125 926 930
* 5 71
+ 932 70
= 1 823
+ 932 69
+ 935 17
* 17 162
+ 937 71
+ 938 74
= 939 1
+ 932 122
+ 937 174
+ 937 1
= 942 943
+ 1 71
= 402 945
spec 15 69 375
spec 946 17 947
refl 941
law 949
subst 944 122 70 948 950
+ 938 1
+ 937 402
= 952 953
* 74 214
+ 955 5
+ 956 1
+ 955 8
= 957 958
all 959
spec 23 932 375
spec 960 69 961
spec 954 17 962
subst 940 941 933 951 963
= 822 1
+ 69 932
spec 946 932 947
= 822 402
spec 876 5 877
refl 86
law 970
subst 968 72 932 969 971
subst 965 966 935 967 972
subst 927 86 935 973 929
subst 824 936 933 964 974
subst 934 821 933 975 929
+ 70 932
+ 74 71
+ 978 937
= 979 1
+ 17 935
+ 74 943
+ 937 409
= 982 983
spec 846 932 847
spec 984 69 985
+ 17 966
+ 71 937
+ 74 988
= 989 409
refl 987
law 991
subst 990 966 935 967 992
+ 978 1
+ 74 402
= 994 995
spec 867 69 868
spec 996 932 997
subst 980 987 981 993 998
subst 980 981 933 986 999
+ 978 812
= 1001 994
refl 73
law 1003
subst 1002 72 932 969 1004
+ 1 812
= 813 1006
refl 123
law 1008
subst 1007 122 70 948 1009
subst 820 73 977 1005 1010
subst 820 977 933 1000 1011
subst 820 933 821 976 1012
subst 820 821 125 931 1013
mp 126 819 1014
intro 1015
mp 817 818 1016
intro 1017
mp 811 375 1018
intro 1019
gen 1020
mp 90 375 1021
intro 1022
dne 1023
mp 803 375 1024
intro 1025
gen 1026
mp 93 375 1027
intro 1028
dne 1029
intro 1030
gen 1031
gen 1032
gen 1033
gen 1034
mp 137 795 1035
intro 1036
+ 74 165
= 164 1038
imp 1039 79
all 1040
imp 1041 79
imp 1042 79
all 1043
imp 1044 79
+ 69 218
= 227 1046
imp 1047 79
all 1048
imp 1049 79
imp 1050 79
all 1051
imp 1052 79
= 663 1046
imp 1054 79
all 1055
imp 1056 79
imp 1057 79
all 1058
= 238 428
imp 1060 79
all 1061
imp 1062 79
imp 1063 79
all 1064
imp 1065 79
+ 162 273
= 272 1067
imp 1068 79
all 1069
imp 1070 79
imp 1071 79
all 1072
imp 1073 79
* 236 122
+ 214 1075
= 1076 428
imp 1077 79
all 1078
imp 1079 79
spec 1072 638 375
* 214 638
+ 162 1082
* 214 25
+ 69 1084
= 1083 1085
spec 1078 25 375
= 1076 1
* 214 74
+ 162 1089
+ 1090 215
* 236 69
+ 214 1092
* 236 17
+ 1093 1094
= 1095 1
* 214 17
+ 71 1097
+ 1098 215
* 236 74
+ 162 1100
+ 1101 1094
= 1102 1
+ 663 1097
+ 162 1094
+ 1105 1100
= 1106 1
+ 1046 1097
+ 538 1100
= 1109 1
* 1 214
+ 904 69
+ 1111 1112
* 236 638
+ 71 1114
= 1 1115
= 1115 1
+ 1111 904
+ 69 1118
* 5 236
* 74 236
+ 1120 1121
+ 71 1122
= 1123 1
+ 69 904
+ 1111 1125
+ 71 1121
+ 1120 1127
+ 1120 1
= 1128 1129
spec 946 904 947
refl 1126
law 1132
subst 1130 1125 1112 1131 1133
+ 71 1129
+ 1120 402
= 1135 1136
+ 162 8
+ 162 1
+ 5 1139
= 1138 1140
all 1141
spec 34 69 375
spec 1142 1111 1143
spec 1137 904 1144
subst 1124 1126 1113 1134 1145
= 1115 402
= 1114 1
* 214 42
+ 5 74
* 236 1150
= 1151 1
+ 218 1097
+ 237 1100
= 1154 1
+ 1111 1097
+ 1120 1100
= 1157 1129
* 1 236
= 239 1159
spec 59 214 375
spec 1160 17 1161
refl 1156
law 1163
subst 1158 1097 904 1162 1164
+ 1 1100
= 1154 1166
spec 1160 1 1161
refl 1153
law 1169
subst 1167 218 1111 1168 1170
subst 1155 1156 1118 1165 1171
* 236 8
+ 237 239
= 1173 1174
* 270 8
+ 271 273
= 1176 1177
all 1178
spec 67 214 375
spec 1179 1 1180
spec 1175 17 1181
subst 1152 1153 1118 1172 1182
= 1114 239
= 409 914
spec 15 17 375
spec 1185 1 1186
refl 1084
law 1188
subst 1184 25 42 1187 1189
subst 1148 1149 1118 1183 1190
refl 1085
law 1192
subst 1147 1084 1118 1191 1193
subst 1117 1119 1113 1146 1194
subst 1116 1085 1113 1195 1193
+ 1111 69
+ 1197 904
+ 1120 71
+ 1199 1121
= 1200 1
+ 1199 1
= 1202 1136
* 17 270
+ 1204 5
+ 1205 1
+ 1204 8
= 1206 1207
all 1208
spec 23 1111 375
spec 1209 69 1210
spec 1203 904 1211
subst 1201 1126 1113 1134 1212
+ 1197 1097
+ 1199 1100
= 1215 1202
refl 1214
law 1217
subst 1216 1097 904 1162 1218
= 1109 1166
= 538 1
+ 69 1111
spec 946 1111 947
= 538 402
refl 1046
law 1225
subst 1224 218 1111 1168 1226
subst 1221 1222 1197 1223 1227
refl 1108
law 1229
subst 1220 1046 1197 1228 1230
subst 1110 1214 1198 1219 1231
subst 1110 1198 1113 1213 1232
subst 1110 1113 1085 1196 1233
= 1106 1166
refl 1104
law 1236
subst 1235 663 1046 375 1237
subst 1107 1108 1085 1234 1238
* 5 214
+ 904 71
+ 1240 1241
= 1 1106
+ 1240 71
+ 1244 904
* 17 236
+ 1246 162
+ 1247 1121
= 1248 1
+ 71 904
+ 1240 1250
+ 162 1121
+ 1246 1252
+ 1246 1
= 1253 1254
+ 1 162
= 1139 1256
spec 15 71 375
spec 1257 904 1258
refl 1251
law 1260
subst 1255 1250 1241 1259 1261
+ 1247 1
+ 1246 1139
= 1263 1264
* 74 270
+ 1266 5
+ 1267 1
+ 1266 8
= 1268 1269
all 1270
spec 23 1240 375
spec 1271 71 1272
spec 1265 904 1273
subst 1249 1251 1242 1262 1274
+ 1244 1097
+ 1247 1100
= 1277 1263
refl 1276
law 1279
subst 1278 1097 904 1162 1280
= 1105 1
+ 71 1240
spec 1257 1240 1258
= 1105 1139
spec 1160 5 1161
refl 663
law 1287
subst 1285 215 1240 1286 1288
subst 1282 1283 1244 1284 1289
subst 1235 663 1244 1290 1237
subst 1107 1276 1245 1281 1291
subst 1107 1245 1242 1275 1292
subst 1243 1104 1242 1293 1237
+ 1241 1240
+ 1121 162
+ 1296 1246
= 1297 1
+ 904 1244
+ 1121 1254
+ 1121 1
+ 1246 1301
= 1300 1302
* 69 270
+ 1304 8
+ 1304 1
+ 5 1306
= 1305 1307
all 1308
spec 34 904 375
spec 1309 1240 1310
spec 1303 71 1311
+ 904 1283
+ 162 1246
+ 1121 1314
= 1315 1301
refl 1313
law 1317
subst 1316 1283 1244 1284 1318
+ 1296 1
+ 1121 1139
= 1320 1321
+ 1304 5
+ 1323 1
= 1324 1305
all 1325
spec 23 904 375
spec 1326 71 1327
spec 1322 1240 1328
subst 1298 1313 1299 1319 1329
subst 1298 1299 1242 1312 1330
+ 1241 215
+ 1296 1094
= 1333 1320
refl 1332
law 1335
subst 1334 215 1240 1286 1336
+ 1 1094
= 1102 1338
= 1101 1
= 1101 1139
refl 1098
law 1342
subst 1341 1097 904 1162 1343
subst 1340 1250 1241 1259 1344
refl 1099
law 1346
subst 1339 1098 1241 1345 1347
subst 1103 1332 1295 1337 1348
subst 1103 1295 1242 1331 1349
subst 1103 1242 1104 1294 1350
subst 1103 1104 1085 1239 1351
= 1095 1338
refl 1091
law 1354
subst 1353 1090 1098 375 1355
subst 1096 1099 1085 1352 1356
+ 955 162
+ 1240 1358
= 1 1095
+ 1358 1240
* 69 236
+ 1362 214
+ 1363 1246
= 1364 1
+ 1240 162
+ 955 1366
+ 1362 1254
+ 1362 1
+ 1246 1369
= 1368 1370
* 71 270
+ 1372 8
+ 1372 1
+ 5 1374
= 1373 1375
all 1376
spec 34 955 375
spec 1377 1240 1378
spec 1371 162 1379
+ 162 1240
+ 955 1381
+ 214 1246
+ 1362 1383
= 1384 1369
+ 214 1
+ 1 214
= 1386 1387
spec 15 162 375
spec 1388 1240 1389
refl 1382
law 1391
subst 1385 1381 1366 1390 1392
+ 1363 1
+ 1362 1386
= 1394 1395
+ 1372 5
+ 1397 1
= 1398 1373
all 1399
spec 23 955 375
spec 1400 162 1401
spec 1396 1240 1402
subst 1365 1382 1367 1393 1403
subst 1365 1367 1359 1380 1404
+ 1358 215
+ 1363 1094
= 1407 1394
refl 1406
law 1409
subst 1408 215 1240 1286 1410
= 1093 1
+ 162 955
spec 1388 955 1389
= 1093 1386
spec 1160 74 1161
refl 1090
law 1417
subst 1415 1089 955 1416 1418
subst 1412 1413 1358 1414 1419
subst 1353 1090 1358 1420 1355
subst 1096 1406 1361 1411 1421
subst 1096 1361 1359 1405 1422
subst 1360 1091 1359 1423 1355
+ 1240 955
+ 162 1425
+ 1246 1362
+ 214 1427
= 1428 1
+ 1240 1413
+ 214 1362
+ 1246 1431
= 1432 1254
refl 1430
law 1434
subst 1433 1413 1358 1414 1435
+ 214 1254
+ 1246 1386
= 1437 1438
+ 236 8
+ 236 1
+ 5 1441
= 1440 1442
all 1443
spec 34 162 375
spec 1444 1240 1445
spec 1439 955 1446
subst 1429 1430 1359 1436 1447
= 1076 1386
= 1075 1
* 214 1150
* 236 70
= 1452 1
+ 215 1089
+ 1094 1092
= 1455 1
+ 1240 1089
+ 1246 1092
= 1458 1254
refl 1457
law 1460
subst 1459 1089 955 1416 1461
+ 1 1092
= 1455 1463
refl 1454
law 1465
subst 1464 215 1240 1286 1466
subst 1456 1457 1425 1462 1467
* 236 25
+ 1094 239
= 1469 1470
spec 1179 5 1180
spec 1471 74 1472
subst 1453 1454 1425 1468 1473
= 1075 239
spec 856 5 857
refl 1082
law 1477
subst 1475 638 1150 1476 1478
subst 1450 1451 1425 1474 1479
refl 1083
law 1481
subst 1449 1082 1425 1480 1482
subst 1088 1426 1359 1448 1483
subst 1088 1359 1091 1424 1484
subst 1088 1091 1085 1357 1485
mp 1086 1087 1486
intro 1487
mp 1080 1081 1488
intro 1489
mp 1074 375 1490
intro 1491
gen 1492
mp 1056 375 1493
intro 1494
dne 1495
mp 1066 375 1496
intro 1497
gen 1498
mp 1059 375 1499
intro 1500
dne 1501
mp 1053 375 1502
intro 1503
gen 1504
mp 90 375 1505
intro 1506
dne 1507
mp 1045 375 1508
intro 1509
gen 1510
mp 93 375 1511
intro 1512
dne 1513
intro 1514
intro 1515
gen 1516
gen 1517
gen 1518
gen 1519
mp 121 1037 1520
intro 1521
+ 71 218
= 227 1523
imp 1524 79
all 1525
imp 1526 79
imp 1527 79
all 1528
imp 1529 79
= 822 166
imp 1531 79
all 1532
imp 1533 79
spec 1528 5 375
spec 1532 1 375
+ 17 86
+ 17 87
= 1537 1538
+ 1 822
+ 1 654
= 1540 1541
= 822 654
imp 1542 1543
+ 1 1090
= 1545 13
= 1090 5
imp 1546 1547
all 1548
spec 46 86 375
spec 1549 87 1550
spec 1544 17 1551
+ 74 822
= 1553 1
= 1001 1
= 873 1
+ 74 654
= 1 1557
= 1557 1
= 1557 409
refl 1538
law 1561
subst 1560 87 837 921 1562
subst 1559 838 829 849 1563
subst 1558 1538 829 1564 1562
subst 1556 832 829 872 881
subst 1556 829 1538 1565 1566
subst 1555 77 1538 1567 375
= 1 1001
subst 1555 977 933 1000 1005
subst 1569 73 933 1570 1004
= 1553 409
refl 1537
law 1573
subst 1572 86 935 973 1574
subst 1554 981 933 986 1575
subst 1554 933 73 1571 1576
subst 1554 73 1538 1568 1577
mp 1539 1552 1578
mp 88 1536 1579
intro 1580
mp 1534 1535 1581
intro 1582
mp 1530 375 1583
intro 1584
gen 1585
mp 81 375 1586
intro 1587
dne 1588
mp 173 375 1589
intro 1590
gen 1591
mp 84 375 1592
intro 1593
dne 1594
intro 1595
gen 1596
gen 1597
gen 1598
gen 1599
mp 99 1522 1600
intro 1601
s 1
+ 5 1603
* 17 1604
* 17 1603
+ 62 1606
= 1605 1607
imp 65 1608
all 1609
+ 1 0
* 5 1611
+ 52 486
= 1612 1613
ind 65
+ 5 0
* 17 1616
= 1617 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 1621 1622
= 1 478
mul0 5
law 1625
refl 486
law 1627
subst 1624 486 0 1626 1628
refl 1620
law 1630
subst 1623 0 486 1629 1631
= 1 1621
add0 52
law 1634
subst 1633 1620 52 1635 1631
subst 1619 1620 1613 1632 1636
= 1617 63
add0 1
law 1639
refl 1612
law 1641
subst 1638 1611 1 1640 1642
subst 1618 52 1613 1637 1643
mp 1614 1615 1644
+ 17 6
* 74 1646
= 1647 1
* 17 9
s 18
* 74 1650
= 1651 1
+ 61 17
* 74 18
+ 1654 74
= 1655 1
+ 64 17
* 74 17
+ 1658 200
+ 1659 74
= 1660 1
+ 63 17
+ 62 1662
+ 200 74
+ 1658 1664
+ 1658 1
= 1665 1666
* 74 6
= 1 1668
mulS 17 1
law 1670
refl 1606
law 1672
subst 1669 1606 1662 1671 1673
refl 1663
law 1675
subst 1667 1662 1606 1674 1676
+ 1659 1
+ 200 1
+ 1658 1679
= 1678 1680
* 69 74
+ 1682 5
+ 1683 1
+ 1682 8
= 1684 1685
all 1686
spec 23 62 375
spec 1687 63 1688
spec 1681 17 1689
subst 1661 1663 1607 1677 1690
= 1655 914
refl 1653
law 1693
subst 1692 61 64 375 1694
subst 1656 1657 1607 1691 1695
mulS 17 8
law 1697
subst 1652 1653 1607 1696 1698
= 1647 202
addS 5 1
law 1701
refl 1605
law 1703
subst 1700 1604 9 1702 1704
subst 1648 1649 1607 1699 1705
intro 1706
gen 1707
mp 1610 1645 1708
gen 1709
gen 1710
mp 68 1602 1711
intro 1712
* 5 1603
* 1603 5
= 1714 1715
imp 58 1716
all 1717
* 1 0
= 1719 48
ind 58
= 486 1
* 0 5
= 1 1723
spec 49 1 375
refl 48
law 1726
subst 1724 48 0 1725 1727
mul0 1
law 1729
subst 1722 0 48 1728 1730
mp 1720 1721 1731
* 17 6
= 1733 1
+ 52 5
+ 62 17
= 1736 1
+ 57 5
* 6 17
= 1 1739
spec 55 1 375
spec 54 5 1741
refl 1715
law 1743
subst 1740 1715 1738 1742 1744
= 1736 42
refl 1735
law 1747
subst 1746 52 57 375 1748
subst 1737 1738 1715 1745 1749
mulS 5 1
law 1751
subst 1734 1735 1715 1750 1752
intro 1753
gen 1754
mp 1718 1732 1755
gen 1756
mp 60 1713 1757
intro 1758
* 6 1603
+ 1714 1603
= 1760 1761
imp 54 1762
all 1763
* 1603 0
+ 1719 0
= 1765 1766
ind 54
* 6 0
= 1769 1
= 0 1
+ 486 0
= 1 1772
add0 1719
law 1774
refl 1766
law 1776
subst 1773 1766 1719 1775 1777
= 1 486
refl 1719
law 1780
subst 1779 1719 0 1730 1781
subst 1771 1719 1766 1778 1782
mul0 1603
law 1784
subst 1770 0 1766 1783 1785
mp 1767 1768 1786
s 17
* 1788 6
= 1789 1
+ 51 6
* 1788 5
+ 1792 1788
= 1793 1
+ 53 6
+ 62 5
+ 1796 1788
= 1797 1
+ 53 5
s 1799
+ 1796 17
s 1801
= 1802 1
+ 1735 1
s 1804
+ 1736 5
s 1806
= 1807 1
+ 1735 1603
+ 1736 6
+ 1 6
= 1810 1811
= 1 1733
refl 1714
law 1814
subst 1813 1714 1735 1752 1815
refl 1809
law 1817
subst 1812 1735 1714 1816 1818
= 1 1810
addS 1735 1
law 1821
subst 1820 1809 1805 1822 1818
subst 1808 1809 1761 1819 1823
= 1802 1603
+ 1796 1
+ 1622 5
= 1826 1827
+ 1658 5
+ 1829 1
+ 1666 5
= 1830 1831
all 1832
spec 29 52 375
spec 1833 1 1834
spec 1828 5 1835
refl 1800
law 1837
subst 1825 1799 1804 1836 1838
subst 1803 1805 1761 1824 1839
addS 53 5
law 1841
subst 1798 1800 1761 1840 1842
+ 1 1788
= 1793 1844
refl 1791
law 1846
subst 1845 51 53 375 1847
subst 1794 1795 1761 1843 1848
mulS 6 1
law 1850
subst 1790 1791 1761 1849 1851
intro 1852
gen 1853
mp 1764 1787 1854
gen 1855
mp 56 1759 1856
intro 1857
* 0 1603
= 1859 0
imp 49 1860
all 1861
* 0 0
= 1863 0
ind 49
mul0 0
law 1866
mp 1864 1865 1867
* 0 6
= 1869 1
+ 48 0
+ 1723 0
= 1872 1
add0 48
law 1874
subst 1873 48 0 375 1875
mulS 0 1
law 1877
subst 1870 1871 0 1876 1878
intro 1879
gen 1880
mp 1862 1868 1881
mp 50 1858 1882
intro 1883
= 409 25
= 74 17
imp 1885 1886
= 399 8
= 69 5
imp 1888 1889
all 1890
spec 40 17 375
spec 1891 5 1892
spec 1887 1 1893
= 638 1
= 1150 1
spec 15 1 375
spec 14 5 1897
subst 1896 13 8 1898 375
subst 1895 42 8 1899 1187
mp 36 1894 1900
intro 1901
gen 1902
gen 1903
gen 1904
mp 47 1884 1905
intro 1906
+ 17 1603
= 1908 1604
imp 1909 37
imp 38 1910
all 1911
= 1616 1611
= 5 1
imp 1913 1914
ind 38
= 17 1
+ 17 0
= 1918 1
subst 1919 1611 1 1640 375
= 1 1918
add0 5
law 1922
refl 1616
law 1924
subst 1921 1616 5 1923 1925
subst 1917 1616 1 1920 1926
intro 1927
mp 1915 1916 1928
s 25
= 1930 9
inj 25 8
law 1932
s 638
= 1934 1
+ 74 6
= 1936 1
subst 1937 1604 9 1702 375
= 1 1936
addS 17 1
law 1940
refl 1908
law 1942
subst 1939 1908 1930 1941 1943
subst 1935 1908 9 1938 1944
mp 1931 1933 1945
mp 36 375 1946
intro 1947
intro 1948
gen 1949
mp 1912 1929 1950
gen 1951
gen 1952
mp 41 1907 1953
intro 1954
+ 74 18
= 1956 1
+ 124 5
= 1958 1
+ 5 17
+ 1960 1
+ 75 1
+ 17 409
= 1962 1963
+ 638 1
+ 74 8
= 1965 1966
all 1967
spec 23 5 375
spec 1968 17 1969
spec 1964 1 1970
= 1958 13
spec 1185 5 1186
refl 19
law 1974
subst 1972 18 1960 1973 1975
subst 1959 1961 31 1971 1976
= 1 1958
+ 124 1
+ 74 25
= 1979 1980
spec 867 5 868
spec 1981 1 1982
subst 1978 19 20 1983 1975
subst 1957 19 31 1977 1984
gen 1985
gen 1986
gen 1987
mp 35 1955 1988
intro 1989
+ 17 13
+ 638 17
= 1 1992
spec 867 1 868
spec 1967 5 1994
refl 26
law 1996
subst 1993 26 1991 1995 1997
= 1956 409
= 25 42
spec 15 5 375
spec 2000 1 2001
refl 20
law 2003
subst 1999 8 13 2002 2004
subst 1957 1991 26 1998 2005
subst 1959 20 26 2006 1983
gen 2007
gen 2008
gen 2009
mp 30 1990 2010
intro 2011
+ 18 1603
+ 17 1604
= 2013 2014
imp 21 2015
all 2016
+ 8 0
+ 5 1611
= 2018 2019
ind 21
+ 18 0
= 2022 1
= 18 25
= 1 1616
refl 1611
law 2026
subst 2025 1611 1 1640 2027
refl 8
law 2029
subst 2024 1 1611 2028 2030
add0 8
law 2032
subst 2023 8 2019 2031 2033
mp 2020 2021 2034
+ 124 6
= 2036 1
s 19
s 1958
= 2039 1
s 20
s 1956
= 2042 1
+ 17 9
+ 74 1650
= 2045 409
= 1 1646
refl 1604
law 2048
subst 2047 1604 9 1702 2049
refl 2044
law 2051
subst 2046 9 1604 2050 2052
= 1 2045
addS 17 8
law 2055
subst 2054 2044 2041 2056 2052
subst 2043 2044 2014 2053 2057
= 2039 1603
refl 2038
law 2060
subst 2059 19 20 375 2061
subst 2040 2041 2014 2058 2062
addS 18 1
law 2064
subst 2037 2038 2014 2063 2065
intro 2066
gen 2067
mp 2017 2035 2068
gen 2069
gen 2070
mp 24 2012 2071
intro 2072
+ 1603 5
= 1604 2074
imp 14 2075
all 2076
= 1611 2
ind 14
= 1616 1
+ 0 5
= 1 2081
spec 3 1 375
refl 2
law 2084
subst 2082 2 1 2083 2085
subst 2080 1 2 2086 1640
mp 2078 2079 2087
= 1646 1
= 1650 1
s 13
+ 6 17
= 1 2092
spec 11 1 375
spec 10 5 2094
refl 2074
law 2096
subst 2093 2074 2091 2095 2097
= 1650 1603
refl 9
law 2100
subst 2099 8 13 375 2101
subst 2090 2091 2074 2098 2102
subst 2089 9 2074 2103 1702
intro 2104
gen 2105
mp 2077 2088 2106
gen 2107
mp 16 2073 2108
intro 2109
+ 6 1603
s 1604
= 2111 2112
imp 10 2113
all 2114
+ 1603 0
s 1611
= 2116 2117
ind 10
+ 6 0
= 2120 1
= 6 1603
refl 1603
law 2123
subst 2122 1 1611 2028 2124
add0 1603
law 2126
subst 2121 1603 2117 2125 2127
mp 2118 2119 2128
+ 1788 6
= 2130 1
s 7
+ 1788 5
s 2133
= 2134 1
s 9
s 1650
= 2137 1603
refl 2136
law 2139
subst 2138 9 1604 2050 2140
= 2134 1603
refl 2132
law 2143
subst 2142 7 9 375 2144
subst 2135 2136 2112 2141 2145
addS 6 1
law 2147
subst 2131 2132 2112 2146 2148
intro 2149
gen 2150
mp 2115 2129 2151
gen 2152
mp 12 2110 2153
intro 2154
+ 0 1603
= 2156 1603
imp 3 2157
all 2158
+ 0 0
= 2160 0
ind 3
add0 0
law 2163
mp 2161 2162 2164
+ 0 6
= 2166 1
s 2
s 2081
= 2169 1603
refl 2168
law 2171
subst 2170 2 1 375 2172
addS 0 1
law 2174
subst 2167 2168 1603 2173 2175
intro 2176
gen 2177
mp 2159 2165 2178
mp 4 2155 2179"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 15
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 3
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 15 result0
    (link Peanis.Theory.pa target part0.rest 3 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False) → (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n1 + n6) = n2) → False)) → False) → ((n1 + n4) = n2)) → ((((∀ n6 : Nat, (((n2 + n6) = n1) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n6 : Nat, (((n1 + n6) = n3) → False)) → False) → ((n1 + n5) = n3)) → ((((∀ n6 : Nat, (((n3 + n6) = n1) → False)) → False) → (n5 = 0)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + (n0 * n6)) = (n5 + (n0 * n7))) → False)) → False) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n1 + n4) = n2)) → ((∃ n4 : Nat, ((n1 + n4) = n3)) → ((∃ n4 : Nat, (∃ n5 : Nat, ((n2 + (n0 * n4)) = (n3 + (n0 * n5))))) → (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n1 + n6) = n2)) → ((n1 + n4) = n2)) ∧ ((∃ n6 : Nat, ((n2 + n6) = n1)) → (n4 = 0))) → ((((∃ n6 : Nat, ((n1 + n6) = n3)) → ((n1 + n5) = n3)) ∧ ((∃ n6 : Nat, ((n3 + n6) = n1)) → (n5 = 0))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + (n0 * n6)) = (n5 + (n0 * n7)))))))))))))))) :=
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
