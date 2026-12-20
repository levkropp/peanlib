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
v n5
* 17 2
+ 0 18
* 17 6
+ 5 20
= 19 21
imp 22 10
all 23
imp 24 10
imp 25 10
all 26
imp 27 10
= 7 2
imp 29 10
all 30
imp 31 10
= 20 2
imp 33 10
all 34
imp 35 10
v n6
* 37 6
= 38 2
imp 39 10
all 40
imp 41 10
* 5 6
= 43 2
imp 44 10
all 45
imp 46 10
imp 42 47
imp 36 48
all 49
imp 50 10
imp 36 51
imp 52 10
imp 53 10
imp 32 54
imp 55 10
* 5 2
+ 1 57
+ 0 43
= 58 59
imp 60 10
all 61
imp 62 10
imp 63 10
all 64
imp 65 10
imp 56 66
all 67
imp 28 68
imp 16 69
all 70
all 71
all 72
all 73"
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
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 52 0
bot
imp 75 76
all 77
imp 78 76
all 79
= 8 5
imp 81 76
all 82
imp 83 76
all 84
= 2 5
imp 86 76
all 87
imp 88 76
all 89
= 5 1
= 25 5
imp 92 76
all 93
imp 94 76
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 76
all 102
imp 103 76
= 100 5
imp 105 76
all 106
imp 107 76
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 76
all 117
imp 118 76
* 114 17
+ 120 1
* 99 5
= 121 122
imp 123 76
all 124
imp 125 76
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
+ 99 5
+ 133 1
= 134 18
imp 135 76
all 136
imp 137 76
imp 138 104
all 139
all 140
all 141
s 17
+ 143 1
= 144 6
imp 145 76
all 146
imp 147 76
imp 95 148
all 149
all 150
= 7 5
imp 152 76
all 153
imp 154 76
imp 155 76
all 156
= 1 0
imp 158 76
s 1
= 5 160
imp 161 76
all 162
imp 163 76
imp 159 164
all 165
imp 95 76
= 8 17
imp 168 76
all 169
imp 170 76
imp 167 171
all 172
all 173
imp 91 76
= 144 5
imp 176 76
all 177
imp 178 76
imp 175 179
imp 95 180
all 181
all 182
imp 171 91
imp 95 184
all 185
all 186
* 114 5
+ 99 188
* 114 1
+ 17 190
= 189 191
imp 192 76
all 193
imp 194 76
imp 195 76
all 196
imp 197 76
+ 17 188
+ 99 190
= 199 200
imp 201 76
all 202
imp 203 76
imp 204 76
all 205
imp 206 76
imp 198 207
all 208
all 209
all 210
= 8 0
imp 212 76
all 213
imp 214 76
imp 215 158
all 216
* 99 1
= 218 17
imp 219 76
all 220
imp 221 76
= 218 18
imp 223 76
all 224
imp 225 76
= 218 5
imp 227 76
all 228
imp 229 76
imp 226 230
imp 222 231
all 232
all 233
all 234
imp 226 222
imp 230 236
all 237
all 238
all 239
+ 17 122
+ 0 218
= 241 242
imp 243 76
all 244
imp 245 76
imp 246 76
all 247
imp 248 76
= 63 5
imp 250 76
all 251
imp 252 76
imp 249 253
all 254
all 255
+ 17 114
v n5
* 258 5
+ 257 259
+ 17 99
* 258 1
+ 261 262
= 260 263
imp 264 76
all 265
imp 266 76
imp 267 76
all 268
imp 269 76
+ 114 259
+ 99 262
= 271 272
imp 273 76
all 274
imp 275 76
imp 276 76
all 277
imp 278 76
imp 270 279
all 280
all 281
all 282
all 283
imp 279 270
all 285
all 286
all 287
all 288
imp 253 249
all 290
all 291
+ 99 17
+ 293 190
= 189 294
imp 295 76
all 296
imp 297 76
imp 298 76
all 299
imp 300 76
imp 301 230
imp 230 301
imp 303 76
imp 302 304
imp 305 76
all 306
all 307
all 308
= 190 5
imp 310 76
all 311
imp 312 76
imp 279 313
imp 313 279
imp 315 76
imp 314 316
imp 317 76
imp 92 318
all 319
all 320
all 321
all 322
v n6
* 324 5
+ 114 325
* 324 1
+ 99 327
= 326 328
imp 329 76
all 330
imp 331 76
imp 332 76
all 333
imp 334 76
= 262 5
imp 336 76
all 337
imp 338 76
= 327 5
imp 340 76
all 341
imp 342 76
imp 339 253
imp 343 344
all 345
imp 346 76
imp 313 347
imp 348 76
imp 349 76
imp 339 350
imp 351 76
+ 114 62
+ 99 63
= 353 354
imp 355 76
all 356
imp 357 76
imp 358 76
all 359
imp 360 76
imp 352 361
imp 279 362
imp 335 363
all 364
all 365
all 366
all 367
all 368
imp 343 253
imp 339 370
all 371
imp 372 76
imp 339 373
imp 374 76
imp 375 76
imp 313 376
imp 377 76
+ 258 325
+ 114 327
= 379 380
imp 381 76
all 382
imp 383 76
imp 384 76
all 385
imp 386 76
v n7
* 388 5
+ 258 389
* 388 1
+ 114 391
= 390 392
imp 393 76
all 394
imp 395 76
imp 396 76
all 397
imp 398 76
= 391 5
imp 400 76
all 401
imp 402 76
imp 403 253
imp 343 404
all 405
imp 406 76
imp 343 407
imp 408 76
imp 409 76
imp 339 410
imp 411 76
+ 258 62
+ 114 63
= 413 414
imp 415 76
all 416
imp 417 76
imp 418 76
all 419
imp 420 76
imp 412 421
imp 399 422
imp 387 423
+ 324 389
+ 99 391
= 425 426
imp 427 76
all 428
imp 429 76
imp 430 76
all 431
imp 432 76
v n8
* 434 5
+ 324 435
* 434 1
+ 99 437
= 436 438
imp 439 76
all 440
imp 441 76
imp 442 76
all 443
imp 444 76
= 437 5
imp 446 76
all 447
imp 448 76
imp 449 253
imp 403 450
all 451
imp 452 76
imp 403 453
imp 454 76
imp 455 76
imp 343 456
imp 457 76
+ 324 62
= 459 354
imp 460 76
all 461
imp 462 76
imp 463 76
all 464
imp 465 76
imp 458 466
imp 445 467
imp 433 468
all 469
+ 114 435
= 471 438
imp 472 76
all 473
imp 474 76
imp 475 76
all 476
imp 477 76
v n9
* 479 5
+ 114 480
* 479 1
+ 99 482
= 481 483
imp 484 76
all 485
imp 486 76
imp 487 76
all 488
imp 489 76
= 482 5
imp 491 76
all 492
imp 493 76
imp 494 253
imp 449 495
all 496
imp 497 76
imp 449 498
imp 499 76
imp 500 76
imp 403 501
imp 502 76
imp 503 361
imp 490 504
imp 478 505
all 506
all 507
imp 494 344
all 509
imp 510 76
imp 313 511
imp 512 76
imp 513 76
imp 449 514
imp 515 76
imp 516 361
imp 279 517
imp 490 518
all 519
all 520
all 521
hyp
spec 368 99 523
spec 522 114 524
spec 508 17 525
spec 470 5 526
spec 424 1 527
mp 279 528 523
mp 335 529 523
mp 378 530 523
intro 531
gen 532
intro 533
intro 534
gen 535
gen 536
gen 537
gen 538
intro 539
imp 104 76
+ 99 62
= 542 414
imp 543 76
all 544
imp 545 76
imp 546 76
all 547
imp 548 76
+ 114 122
+ 17 218
= 550 551
imp 552 76
all 553
imp 554 76
imp 555 76
all 556
imp 557 76
+ 114 218
= 241 559
imp 560 76
all 561
imp 562 76
imp 563 76
all 564
imp 565 76
imp 558 566
spec 210 1 523
spec 209 5 568
spec 567 17 569
= 25 99
imp 571 76
all 572
= 115 5
imp 574 76
all 575
imp 576 76
imp 577 76
= 8 114
imp 579 76
all 580
imp 581 76
imp 578 582
spec 173 17 523
spec 583 5 584
mp 541 585 523
+ 258 218
= 550 587
imp 588 76
all 589
imp 590 76
imp 591 76
all 592
imp 593 76
imp 594 253
imp 253 594
imp 596 76
imp 595 597
= 100 114
+ 258 188
+ 324 190
= 600 601
imp 602 76
all 603
imp 604 76
imp 605 76
all 606
imp 607 76
imp 608 230
imp 230 608
imp 610 76
imp 609 611
imp 612 76
imp 599 613
+ 324 259
= 615 272
imp 616 76
all 617
imp 618 76
imp 619 76
all 620
imp 621 76
imp 622 313
imp 313 622
imp 624 76
imp 623 625
imp 626 76
imp 574 627
all 628
imp 335 339
imp 339 335
imp 631 76
imp 630 632
imp 633 76
imp 92 634
all 635
all 636
spec 322 5 523
spec 637 17 638
spec 629 99 639
spec 614 1 640
mp 571 641 523
mp 596 523 523
intro 643
intro 644
mp 598 642 645
intro 646
dne 647
imp 343 230
imp 403 649
= 262 17
imp 651 76
all 652
imp 653 76
all 650
imp 655 76
imp 654 656
= 327 17
imp 658 76
all 659
imp 660 76
imp 657 76
imp 662 76
imp 661 663
mp 662 523 523
intro 665
intro 666
mp 664 523 667
intro 668
dne 669
mp 655 523 523
intro 671
intro 672
mp 657 670 673
intro 674
dne 675
spec 650 1 676
+ 114 389
+ 258 391
= 678 679
imp 680 76
all 681
imp 682 76
imp 683 76
all 684
imp 685 76
imp 686 343
imp 343 686
imp 688 76
imp 687 689
+ 258 435
+ 324 437
= 691 692
imp 693 76
all 694
imp 695 76
imp 696 76
all 697
imp 698 76
imp 699 403
imp 403 699
imp 701 76
imp 700 702
imp 703 76
imp 599 704
+ 324 480
= 706 483
imp 707 76
all 708
imp 709 76
imp 710 76
all 711
imp 712 76
imp 713 449
imp 449 713
imp 715 76
imp 714 716
imp 717 76
imp 574 718
all 719
v n10
* 721 5
+ 114 722
* 721 1
+ 99 724
= 723 725
imp 726 76
all 727
imp 728 76
imp 729 76
all 730
imp 731 76
imp 732 494
imp 494 732
imp 734 76
imp 733 735
imp 736 76
imp 92 737
all 738
all 739
spec 322 258 523
spec 740 17 741
spec 720 99 742
spec 705 1 743
mp 571 744 523
mp 687 523 523
intro 746
intro 747
mp 690 745 748
intro 749
dne 750
+ 17 437
= 436 752
imp 753 76
all 754
imp 755 76
imp 756 76
all 757
imp 758 76
+ 17 435
= 760 692
imp 761 76
all 762
imp 763 76
imp 764 76
all 765
imp 766 76
imp 759 767
+ 99 480
+ 17 482
= 769 770
imp 771 76
all 772
imp 773 76
imp 774 76
all 775
imp 776 76
+ 17 480
= 778 483
imp 779 76
all 780
imp 781 76
imp 782 76
all 783
imp 784 76
imp 777 785
all 786
spec 210 258 523
spec 787 99 788
spec 768 17 789
mp 399 790 523
mp 686 751 791
mp 343 677 792
+ 258 327
= 326 794
imp 795 76
all 796
imp 797 76
imp 798 76
all 799
imp 800 76
imp 801 339
imp 339 801
imp 803 76
imp 802 804
+ 324 391
= 390 806
imp 807 76
all 808
imp 809 76
imp 810 76
all 811
imp 812 76
imp 813 343
imp 343 813
imp 815 76
imp 814 816
imp 817 76
imp 599 818
imp 445 403
imp 403 445
imp 821 76
imp 820 822
imp 823 76
imp 574 824
all 825
imp 490 449
imp 449 490
imp 828 76
imp 827 829
imp 830 76
imp 92 831
all 832
all 833
spec 322 114 523
spec 834 17 835
spec 826 99 836
spec 819 1 837
mp 571 838 523
mp 802 523 523
intro 840
intro 841
mp 805 839 842
intro 843
dne 844
+ 17 391
= 425 846
imp 847 76
all 848
imp 849 76
imp 850 76
all 851
imp 852 76
+ 17 389
= 854 806
imp 855 76
all 856
imp 857 76
imp 858 76
all 859
imp 860 76
imp 853 861
+ 99 435
= 863 752
imp 864 76
all 865
imp 866 76
imp 867 76
all 868
imp 869 76
= 760 438
imp 871 76
all 872
imp 873 76
imp 874 76
all 875
imp 876 76
imp 870 877
all 878
spec 210 114 523
spec 879 99 880
spec 862 17 881
mp 387 882 523
mp 801 845 883
mp 339 793 884
mp 253 648 885
mp 594 523 886
intro 887
gen 888
mp 573 586 889
intro 890
dne 891
mp 549 570 892
mp 361 523 893
intro 894
+ 258 122
= 896 559
imp 897 76
all 898
imp 899 76
imp 900 76
all 901
imp 902 76
imp 903 253
imp 253 903
imp 905 76
imp 904 906
+ 324 188
+ 258 190
= 908 909
imp 910 76
all 911
imp 912 76
imp 913 76
all 914
imp 915 76
imp 916 230
imp 230 916
imp 918 76
imp 917 919
imp 920 76
imp 116 921
+ 258 1
= 923 5
+ 388 259
= 925 272
imp 926 76
all 927
imp 928 76
imp 929 76
all 930
imp 931 76
imp 932 313
imp 313 932
imp 934 76
imp 933 935
imp 936 76
imp 924 937
all 938
spec 637 99 638
spec 939 17 940
spec 922 1 941
mp 101 942 523
mp 905 523 523
intro 944
intro 945
mp 907 943 946
intro 947
dne 948
imp 399 343
imp 343 399
imp 951 76
imp 950 952
+ 258 437
= 436 954
imp 955 76
all 956
imp 957 76
imp 958 76
all 959
imp 960 76
imp 961 403
imp 403 961
imp 963 76
imp 962 964
imp 965 76
imp 116 966
+ 388 480
= 968 483
imp 969 76
all 970
imp 971 76
imp 972 76
all 973
imp 974 76
imp 975 449
imp 449 975
imp 977 76
imp 976 978
imp 979 76
imp 924 980
all 981
spec 740 99 741
spec 982 17 983
spec 967 1 984
mp 101 985 523
mp 950 523 523
intro 987
intro 988
mp 953 986 989
intro 990
dne 991
mp 399 992 523
mp 343 677 993
imp 387 339
imp 339 387
imp 996 76
imp 995 997
= 425 679
imp 999 76
all 1000
imp 1001 76
imp 1002 76
all 1003
imp 1004 76
imp 1005 343
imp 343 1005
imp 1007 76
imp 1006 1008
imp 1009 76
imp 116 1010
+ 388 435
= 1012 438
imp 1013 76
all 1014
imp 1015 76
imp 1016 76
all 1017
imp 1018 76
imp 1019 403
imp 403 1019
imp 1021 76
imp 1020 1022
imp 1023 76
imp 924 1024
all 1025
spec 834 99 835
spec 1026 17 1027
spec 1011 1 1028
mp 101 1029 523
mp 995 523 523
intro 1031
intro 1032
mp 998 1030 1033
intro 1034
dne 1035
mp 387 1036 523
mp 339 994 1037
mp 253 949 1038
mp 903 523 1039
intro 1040
gen 1041
mp 103 523 1042
intro 1043
dne 1044
mp 361 523 1045
intro 1046
mp 541 895 1047
intro 1048
dne 1049
intro 1050
intro 1051
intro 1052
gen 1053
gen 1054
gen 1055
gen 1056
gen 1057
mp 369 540 1058
intro 1059
+ 114 17
+ 1061 262
= 271 1062
imp 1063 76
all 1064
imp 1065 76
imp 1066 76
all 1067
imp 1068 76
imp 1069 313
imp 313 1069
imp 1071 76
imp 1070 1072
+ 258 17
+ 1074 327
= 379 1075
imp 1076 76
all 1077
imp 1078 76
imp 1079 76
all 1080
imp 1081 76
imp 1082 339
imp 339 1082
imp 1084 76
imp 1083 1085
imp 1086 76
+ 99 389
+ 293 391
= 1088 1089
imp 1090 76
all 1091
imp 1092 76
imp 1093 76
all 1094
imp 1095 76
imp 1096 343
imp 343 1096
imp 1098 76
imp 1097 1099
imp 1100 76
all 1101
spec 308 99 523
spec 1102 17 1103
spec 1087 1 1104
mp 1070 523 523
intro 1106
intro 1107
mp 1073 1105 1108
intro 1109
dne 1110
+ 17 327
= 379 1112
imp 1113 76
all 1114
imp 1115 76
imp 1116 76
all 1117
imp 1118 76
= 1 133
refl 25
law 1121
subst 1120 25 5 523 1122
subst 1119 5 25 1123 523
mp 1069 1111 1124
intro 1125
mp 314 523 1126
mp 1071 523 523
intro 1128
intro 1129
mp 1073 1105 1130
intro 1131
dne 1132
mp 313 1133 523
subst 1119 25 5 523 1134
intro 1135
mp 315 1127 1136
intro 1137
intro 1138
gen 1139
gen 1140
gen 1141
gen 1142
mp 323 1060 1143
intro 1144
+ 0 190
= 199 1146
imp 1147 76
all 1148
imp 1149 76
imp 1150 76
all 1151
imp 1152 76
+ 17 259
+ 0 262
= 1154 1155
imp 1156 76
all 1157
imp 1158 76
imp 1159 76
all 1160
imp 1161 76
imp 1162 313
spec 255 17 523
spec 1163 1 1164
+ 293 188
+ 99 0
+ 1167 190
= 1166 1168
imp 1169 76
all 1170
imp 1171 76
imp 1172 76
all 1173
imp 1174 76
+ 261 259
+ 17 0
+ 1177 262
= 1176 1178
imp 1179 76
all 1180
imp 1181 76
imp 1182 76
all 1183
imp 1184 76
+ 99 259
= 1186 1155
imp 1187 76
all 1188
imp 1189 76
imp 1190 76
all 1191
imp 1192 76
imp 1185 1193
+ 257 325
+ 261 327
= 1195 1196
imp 1197 76
all 1198
imp 1199 76
imp 1200 76
all 1201
imp 1202 76
imp 1203 335
all 1204
+ 257 389
+ 261 391
= 1206 1207
imp 1208 76
all 1209
imp 1210 76
imp 1211 76
all 1212
imp 1213 76
= 678 426
imp 1215 76
all 1216
imp 1217 76
imp 1218 76
all 1219
imp 1220 76
imp 1214 1221
all 1222
all 1223
spec 283 17 523
spec 1224 1 1225
spec 1205 0 1226
spec 1194 5 1227
+ 114 99
+ 1229 259
+ 17 262
= 1230 1231
imp 1232 76
all 1233
imp 1234 76
imp 1235 76
all 1236
imp 1237 76
+ 5 0
= 1 1177
add0 5
law 1241
refl 1239
law 1243
subst 1240 1239 5 1242 1244
+ 114 262
= 1154 1246
imp 1247 76
all 1248
imp 1249 76
imp 1250 76
all 1251
imp 1252 76
refl 8
law 1254
= 271 1231
imp 1256 76
all 1257
imp 1258 76
imp 1259 76
all 1260
imp 1261 76
imp 1262 1253
+ 99 325
= 1264 1112
imp 1265 76
all 1266
imp 1267 76
imp 1268 76
all 1269
imp 1270 76
+ 17 325
= 1272 328
imp 1273 76
all 1274
imp 1275 76
imp 1276 76
all 1277
imp 1278 76
imp 1271 1279
all 1280
spec 210 17 523
spec 1281 5 1282
spec 1263 8 1283
mp 301 1284 523
subst 1253 8 8 1255 1285
subst 1238 5 1239 1245 1286
mp 1175 1228 1287
mp 1153 1165 1288
intro 1289
mp 302 523 1290
= 1166 200
imp 1292 76
all 1293
imp 1294 76
imp 1295 76
all 1296
imp 1297 76
+ 1229 262
= 1154 1299
imp 1300 76
all 1301
imp 1302 76
imp 1303 76
all 1304
imp 1305 76
imp 1238 1306
spec 1281 8 1282
spec 1307 5 1308
+ 114 0
+ 1310 262
= 1154 1311
imp 1312 76
all 1313
imp 1314 76
imp 1315 76
all 1316
imp 1317 76
imp 1193 1185
imp 335 1203
all 1320
imp 1221 1214
all 1322
all 1323
spec 288 17 523
spec 1324 1 1325
spec 1321 0 1326
spec 1319 5 1327
imp 313 1162
spec 291 17 523
spec 1329 1 1330
mp 230 1331 523
mp 1153 1328 1332
subst 1318 8 8 1255 1333
subst 1238 1239 5 1242 1334
mp 1298 1309 1335
intro 1336
mp 303 1291 1337
intro 1338
gen 1339
gen 1340
gen 1341
mp 309 1145 1342
intro 1343
= 189 1146
imp 1345 76
all 1346
imp 1347 76
imp 1348 76
all 1349
imp 1350 76
* 99 0
+ 17 1352
= 1353 242
imp 1354 76
all 1355
imp 1356 76
spec 1349 0 523
* 17 0
+ 5 1359
+ 0 63
= 1360 1361
spec 1355 1 523
= 1353 1
= 17 1
= 122 1
* 1 17
+ 0 122
= 1 1368
= 1368 1
+ 0 1367
spec 3 1367 523
= 1368 2
* 1 99
= 218 1374
spec 59 17 523
spec 1375 1 1376
refl 1361
law 1378
subst 1373 63 1367 1377 1379
subst 1370 1371 1367 1372 1380
subst 1369 1361 1367 1381 1379
subst 1366 1367 1361 1382 1377
= 1 122
refl 63
law 1385
subst 1384 63 5 523 1386
subst 1365 63 1361 1383 1387
= 1353 25
mul0 17
law 1390
refl 1360
law 1392
subst 1389 1359 0 1391 1393
subst 1364 1239 5 1242 1394
subst 1364 5 1361 1388 1395
mp 1362 1363 1396
intro 1397
mp 1357 1358 1398
intro 1399
mp 1351 523 1400
intro 1401
gen 1402
mp 252 523 1403
intro 1404
dne 1405
intro 1406
gen 1407
gen 1408
mp 292 1344 1409
intro 1410
+ 99 258
+ 1412 325
+ 99 114
+ 1414 327
= 1413 1415
imp 1416 76
all 1417
imp 1418 76
imp 1419 76
all 1420
imp 1421 76
+ 114 324
+ 1423 389
+ 114 258
+ 1425 391
= 1424 1426
imp 1427 76
all 1428
imp 1429 76
imp 1430 76
all 1431
imp 1432 76
* 324 17
+ 1412 1434
= 1435 1415
imp 1436 76
all 1437
imp 1438 76
spec 1431 5 523
spec 1437 1 523
= 1435 1
+ 17 271
+ 258 1434
+ 99 1444
= 1445 1
+ 17 272
+ 99 326
= 1448 1
* 1 258
+ 1450 261
+ 1414 325
= 1 1452
= 1452 1
+ 261 1450
* 5 324
+ 1414 1456
= 1457 1
+ 1450 99
+ 17 1459
+ 1456 1
+ 99 1461
+ 1456 100
= 1462 1463
+ 114 8
+ 5 115
= 1465 1466
all 1467
spec 34 17 523
spec 1468 1450 1469
spec 1464 99 1470
+ 99 1450
+ 17 1472
+ 114 1456
+ 99 1474
= 1475 100
+ 1 114
= 115 1477
spec 15 99 523
spec 1478 1450 1479
refl 1473
law 1481
subst 1476 1472 1459 1480 1482
+ 1414 1
+ 99 115
= 1484 1485
+ 114 5
+ 1487 1
= 1488 1465
all 1489
spec 23 17 523
spec 1490 99 1491
spec 1486 1450 1492
subst 1458 1473 1460 1483 1493
subst 1458 1460 1451 1471 1494
= 1452 1484
* 1 324
= 327 1497
spec 59 258 523
spec 1498 1 1499
refl 263
law 1501
subst 1496 262 1450 1500 1502
subst 1454 1455 1451 1495 1503
subst 1453 263 1451 1504 1502
= 1448 100
= 326 1
= 326 115
refl 272
law 1509
subst 1508 262 1450 1500 1510
subst 1507 1472 1459 1480 1511
refl 1447
law 1513
subst 1506 272 1459 1512 1514
subst 1449 1460 1451 1471 1515
subst 1449 1451 263 1505 1516
= 1445 100
refl 1443
law 1519
subst 1518 271 272 523 1520
subst 1446 1447 263 1517 1521
* 5 258
+ 1523 257
= 1 1445
+ 1523 114
+ 17 1526
* 17 324
+ 1528 1
+ 99 1529
+ 1528 100
= 1530 1531
spec 1468 1523 1469
spec 1532 114 1533
= 1444 1
+ 114 1523
+ 1 258
= 923 1537
spec 15 114 523
spec 1538 1523 1539
= 1444 923
spec 1498 5 1499
refl 271
law 1543
subst 1541 259 1523 1542 1544
subst 1535 1536 1526 1540 1545
subst 1518 271 1526 1546 1520
subst 1446 1527 1524 1534 1547
subst 1525 1443 1524 1548 1520
+ 257 1523
+ 1412 1528
= 1551 1
+ 17 1536
+ 258 1528
+ 99 1554
= 1555 100
refl 1553
law 1557
subst 1556 1536 1526 1540 1558
+ 1412 1
+ 99 923
= 1560 1561
spec 1490 114 1491
spec 1562 1523 1563
subst 1552 1553 1527 1559 1564
subst 1552 1527 1524 1534 1565
= 1435 1560
refl 260
law 1568
subst 1567 259 1523 1542 1569
subst 1442 1550 1524 1566 1570
subst 1442 1524 1443 1549 1571
subst 1442 1443 263 1522 1572
mp 264 1441 1573
intro 1574
mp 1439 1440 1575
intro 1576
mp 1433 523 1577
intro 1578
gen 1579
mp 275 523 1580
intro 1581
dne 1582
mp 1422 523 1583
intro 1584
gen 1585
mp 278 523 1586
intro 1587
dne 1588
intro 1589
gen 1590
gen 1591
gen 1592
gen 1593
mp 289 1411 1594
intro 1595
= 1444 380
imp 1597 76
all 1598
imp 1599 76
spec 1003 5 523
spec 1598 1 523
= 1443 1447
+ 1 1444
+ 1 326
= 1604 1605
= 1444 326
imp 1606 1607
* 388 99
+ 324 1609
+ 1 1610
= 1611 13
= 1610 5
imp 1612 1613
all 1614
spec 46 271 523
spec 1615 272 1616
spec 1608 17 1617
= 1 1448
subst 1619 1447 1451 1516 1514
subst 1454 1451 1447 1620 1504
subst 1442 263 1447 1621 523
= 1 1435
subst 1623 260 1524 1571 1569
subst 1446 1524 260 1624 1548
subst 1446 260 1447 1622 1625
mp 1603 1618 1626
mp 273 1602 1627
intro 1628
mp 1600 1601 1629
intro 1630
mp 1005 523 1631
intro 1632
gen 1633
mp 266 523 1634
intro 1635
dne 1636
mp 387 523 1637
intro 1638
gen 1639
mp 269 523 1640
intro 1641
dne 1642
intro 1643
gen 1644
gen 1645
gen 1646
gen 1647
mp 284 1596 1648
intro 1649
= 190 99
imp 1651 76
all 1652
imp 1653 76
+ 99 120
= 190 1655
imp 1656 76
all 1657
imp 1658 76
= 190 120
imp 1660 76
all 1661
imp 1662 76
= 262 1487
imp 1664 76
all 1665
imp 1666 76
= 262 114
imp 1668 76
all 1669
imp 1670 76
imp 1667 1671
imp 339 1672
= 327 18
imp 1674 76
all 1675
imp 1676 76
imp 1677 661
imp 343 1678
all 1679
spec 239 99 523
spec 1680 17 1681
spec 1673 122 1682
= 122 122
spec 1661 5 523
refl 122
law 1686
mp 1684 1685 1687
intro 1688
mp 1663 1683 1689
= 218 241
spec 1657 1 523
= 188 1
= 1 1655
refl 241
law 1695
subst 1694 241 242 523 1696
+ 0 188
= 1 1698
= 1698 1
+ 0 1374
spec 3 1374 523
= 1698 2
* 1 114
= 190 1704
spec 59 99 523
spec 1705 1 1706
refl 242
law 1708
subst 1703 218 1374 1707 1709
subst 1700 1701 1374 1702 1710
subst 1699 242 1374 1711 1709
subst 1693 1374 242 1712 1707
subst 1693 242 241 1697 1713
mp 1691 1692 1714
intro 1715
mp 1659 1690 1716
mp 1654 523 1717
intro 1718
gen 1719
mp 245 523 1720
intro 1721
dne 1722
mp 222 523 1723
intro 1724
gen 1725
mp 248 523 1726
intro 1727
dne 1728
intro 1729
gen 1730
gen 1731
mp 256 1650 1732
intro 1733
+ 5 17
= 218 1735
imp 1736 76
all 1737
imp 1738 76
= 190 17
imp 1740 76
all 1741
imp 1742 76
= 190 18
imp 1744 76
all 1745
imp 1746 76
imp 1747 313
imp 1743 1748
= 262 18
imp 1750 76
all 1751
imp 1752 76
imp 1753 339
imp 654 1754
all 1755
spec 234 17 523
spec 1756 1 1757
spec 1749 5 1758
mp 230 1759 523
= 25 42
spec 15 5 523
spec 1761 1 1762
subst 313 8 13 1763 523
mp 1739 1760 1764
intro 1765
intro 1766
gen 1767
gen 1768
gen 1769
mp 240 1734 1770
intro 1771
= 190 293
imp 1773 76
all 1774
= 262 99
imp 1776 76
all 1777
imp 1778 76
+ 1229 1
= 1780 114
imp 1781 76
all 1782
imp 1783 76
= 17 0
= 1 99
refl 17
law 1787
subst 1786 17 0 523 1788
spec 79 114 523
subst 343 0 17 1789 1790
intro 1791
= 100 0
imp 1793 76
all 1794
imp 1795 76
spec 216 17 523
+ 0 114
= 1484 1798
imp 1799 76
all 1800
imp 1801 76
+ 0 5
= 1488 1803
imp 1804 76
all 1805
imp 1806 76
= 115 0
imp 1808 76
all 1809
imp 1810 76
imp 1807 1811
+ 258 5
+ 1813 1
= 1814 18
imp 1815 76
all 1816
imp 1817 76
= 923 17
imp 1819 76
all 1820
imp 1821 76
imp 1818 1822
all 1823
spec 141 17 523
spec 1824 0 1825
spec 1812 99 1826
= 1780 1798
imp 1828 76
all 1829
imp 1830 76
= 1484 1229
imp 1832 76
all 1833
imp 1834 76
+ 1425 1
+ 258 114
= 1836 1837
imp 1838 76
all 1839
imp 1840 76
+ 1837 1
= 1842 5
imp 1843 76
all 1844
imp 1845 76
= 1836 5
imp 1847 76
all 1848
imp 1849 76
imp 1846 1850
imp 1841 1851
+ 0 99
+ 258 324
+ 1854 1
= 1855 17
imp 1856 76
all 1857
imp 1858 76
= 1855 5
imp 1860 76
all 1861
imp 1862 76
imp 95 1863
imp 1859 1864
all 1865
spec 112 261 523
spec 1866 293 1867
spec 1852 1853 1868
= 261 293
= 1414 1
imp 1871 1850
spec 97 261 523
spec 1872 293 1873
= 1 1229
spec 1478 17 1479
refl 293
law 1877
subst 1875 293 261 1876 1878
mp 1870 1874 1879
mp 1835 1869 1880
= 115 1798
imp 1882 76
all 1883
imp 1884 76
= 1842 258
imp 1886 76
all 1887
imp 1888 76
imp 924 76
all 1890
imp 1891 76
imp 1892 1846
imp 1889 1893
+ 324 258
+ 1895 1
= 1896 17
imp 1897 76
all 1898
imp 1899 76
= 1896 5
imp 1901 76
all 1902
imp 1903 76
imp 95 1904
imp 1900 1905
all 1906
spec 112 293 523
spec 1907 99 1908
spec 1894 1853 1909
mp 1784 1910 523
= 99 1853
= 114 1
imp 1913 1892
spec 97 99 523
spec 1914 1853 1915
= 1 1798
spec 3 99 523
refl 1853
law 1919
subst 1917 1853 99 1918 1920
mp 1912 1916 1921
mp 1885 1911 1922
mp 1831 1881 1923
mp 1802 1827 1924
mp 1796 1797 1925
mp 1785 1792 1926
intro 1927
+ 259 1
= 1929 114
imp 1930 76
all 1931
imp 1932 76
= 1780 259
imp 1934 76
all 1935
imp 1936 76
= 1842 1434
imp 1938 76
all 1939
imp 1940 76
+ 1434 1
= 1942 5
imp 1943 76
all 1944
imp 1945 76
imp 1946 1846
imp 1941 1947
spec 1907 190 1908
spec 1948 99 1949
= 293 190
= 1229 1
imp 1952 1846
spec 97 293 523
spec 1953 190 1954
= 1 259
refl 190
law 1957
subst 1956 190 293 523 1958
mp 1951 1955 1959
mp 1937 1950 1960
* 258 17
+ 1962 1
= 1963 114
imp 1964 76
all 1965
imp 1966 76
= 1929 1962
imp 1968 76
all 1969
imp 1970 76
* 324 99
= 1942 1972
imp 1973 76
all 1974
imp 1975 76
+ 1972 1
= 1977 5
imp 1978 76
all 1979
imp 1980 76
imp 1981 1946
imp 1976 1982
+ 1609 1
= 1984 17
imp 1985 76
all 1986
imp 1987 76
= 1984 5
imp 1989 76
all 1990
imp 1991 76
imp 95 1992
imp 1988 1993
all 1994
spec 112 190 523
spec 1995 188 1996
spec 1983 99 1997
= 923 258
imp 1999 76
all 2000
imp 2001 76
+ 324 1
= 2003 324
imp 2004 76
all 2005
imp 2006 76
= 1942 325
imp 2008 76
all 2009
imp 2010 76
imp 95 2011
imp 2007 2012
+ 388 1
= 2014 388
imp 2015 76
all 2016
imp 2017 76
* 388 17
+ 2019 1
= 2020 389
imp 2021 76
all 2022
imp 2023 76
imp 95 2024
imp 2018 2025
all 2026
+ 434 1
= 2028 99
imp 2029 76
all 2030
imp 2031 76
* 434 17
+ 2033 1
= 2034 122
imp 2035 76
all 2036
imp 2037 76
imp 95 2038
imp 2032 2039
all 2040
all 2041
spec 131 114 523
spec 2042 114 2043
spec 2027 1 2044
spec 2013 5 2045
spec 84 114 523
mp 2002 2046 2047
imp 108 76
= 8 99
imp 2050 76
all 2051
imp 2052 76
imp 2049 2053
spec 173 5 523
spec 2054 1 2055
mp 167 2056 523
mp 171 2048 2057
mp 1971 1998 2058
= 188 99
= 1962 1
imp 2061 1981
spec 97 188 523
spec 2062 99 2063
mp 2060 2064 523
mp 1967 2059 2065
mp 1933 1961 2066
mp 1784 1928 2067
mp 1779 523 2068
intro 2069
= 327 114
imp 2071 76
all 2072
imp 2073 76
spec 2072 1 523
= 1246 1229
+ 1 325
= 2077 1477
= 325 114
imp 2078 2079
+ 1 2019
= 2081 13
= 2019 5
imp 2082 2083
all 2084
spec 46 262 523
spec 2085 99 2086
spec 2080 114 2087
= 379 1
+ 1962 262
+ 1972 325
= 2091 1
* 258 25
* 324 133
= 2094 1
= 2094 327
refl 2093
law 2097
subst 2096 25 5 523 2098
subst 2095 259 1229 523 2099
= 1 2094
* 324 100
+ 1972 327
= 2102 2103
* 388 8
+ 389 391
= 2105 2106
all 2107
spec 67 258 523
spec 2108 17 2109
spec 2104 1 2110
subst 2101 2093 2090 2111 2098
subst 2092 2093 1229 2100 2112
= 379 2077
= 1 1972
refl 1962
law 2116
subst 2115 1962 114 523 2117
refl 1246
law 2119
subst 2114 114 1962 2118 2120
subst 2089 2090 1229 2113 2121
mp 2076 2088 2122
mp 1776 2075 2123
intro 2124
mp 2074 523 2125
intro 2126
gen 2127
mp 94 523 2128
intro 2129
dne 2130
mp 1779 523 2131
intro 2132
mp 167 2070 2133
intro 2134
dne 2135
mp 1779 523 2136
intro 2137
gen 2138
mp 1775 523 2139
intro 2140
dne 2141
mp 1743 523 2142
intro 2143
gen 2144
mp 221 523 2145
intro 2146
dne 2147
intro 2148
intro 2149
gen 2150
gen 2151
gen 2152
mp 235 1772 2153
intro 2154
spec 186 1 523
spec 185 0 2156
mp 215 2157 523
spec 89 1 523
mp 89 2158 2159
intro 2160
gen 2161
mp 217 2155 2162
intro 2163
= 1186 1246
imp 2165 76
all 2166
imp 2167 76
imp 2168 76
all 2169
imp 2170 76
spec 799 1 523
= 191 189
spec 2166 5 523
+ 114 1962
= 1 2175
refl 189
law 2177
subst 2176 189 191 523 2178
mp 2173 2174 2179
intro 2180
mp 2168 2172 2181
intro 2182
mp 801 523 2183
intro 2184
gen 2185
mp 194 523 2186
intro 2187
dne 2188
mp 2171 523 2189
intro 2190
gen 2191
mp 197 523 2192
intro 2193
dne 2194
intro 2195
gen 2196
gen 2197
gen 2198
mp 211 2164 2199
intro 2200
= 144 17
imp 2202 76
all 2203
imp 2204 76
spec 156 5 523
s 99
+ 2207 1
= 2208 17
imp 2209 76
all 2210
imp 2211 76
= 2208 5
imp 2213 76
all 2214
imp 2215 76
imp 95 2216
imp 2212 2217
s 114
+ 2219 1
= 2220 17
imp 2221 76
all 2222
imp 2223 76
= 2220 5
imp 2225 76
all 2226
imp 2227 76
imp 95 2228
imp 2224 2229
all 2230
spec 112 6 523
spec 2231 1 2232
spec 2218 5 2233
imp 1365 76
imp 2235 2216
imp 108 2236
spec 182 5 523
spec 2237 1 2238
mp 95 2239 523
mp 175 2240 523
mp 179 2234 2241
mp 171 2242 523
mp 2205 2206 2243
intro 2244
dne 2245
intro 2246
intro 2247
gen 2248
gen 2249
mp 187 2201 2250
intro 2251
spec 165 1 523
mp 159 2253 523
= 2220 99
imp 2255 76
all 2256
imp 2257 76
spec 2256 1 523
+ 2219 5
= 2260 1
= 1 1061
refl 133
law 2263
subst 2262 133 17 523 2264
subst 1786 17 133 2265 1788
= 2260 115
= 1 17
refl 5
law 2269
subst 2268 5 160 523 2270
s 0
+ 1 99
+ 2272 2273
+ 99 160
+ 114 6
= 1 2276
= 2276 1
+ 2272 1
+ 99 2279
+ 2272 5
+ 114 2281
= 2282 1
+ 2272 100
+ 2272 1487
= 2285 2279
spec 1478 1 1479
refl 2284
law 2288
subst 2286 100 2273 2287 2289
+ 114 2279
+ 2272 115
= 2291 2292
+ 258 8
+ 5 923
= 2294 2295
all 2296
spec 34 99 523
spec 2297 2272 2298
spec 2293 1 2299
subst 2283 2284 2274 2290 2300
= 2276 115
= 6 1
+ 1 2272
spec 15 1 523
spec 14 2272 2305
+ 5 2272
= 1 2307
= 2307 1
+ 1 0
s 2310
s 1239
= 2312 160
add0 1
law 2314
refl 2311
law 2316
subst 2313 2310 1 2315 2317
addS 1 0
law 2319
subst 2309 2311 160 2318 2320
refl 2304
law 2322
subst 2308 2304 160 2321 2323
subst 2303 2304 2279 2306 2324
refl 2275
law 2326
subst 2302 160 2279 2325 2327
subst 2278 2280 2274 2301 2328
subst 2277 2275 2274 2329 2327
+ 2272 99
+ 2331 1
+ 2272 114
+ 2333 5
= 2334 1
+ 2333 1
= 2336 2292
+ 2281 1
+ 2272 8
= 2338 2339
all 2340
spec 23 2272 523
spec 2341 99 2342
spec 2337 1 2343
subst 2335 2284 2274 2290 2344
= 2260 13
= 2219 1
+ 99 2272
spec 1478 2272 1479
+ 114 2272
= 1 2350
= 2350 1
s 1167
s 1310
= 2354 160
add0 99
law 2356
refl 2353
law 2358
subst 2355 1167 99 2357 2359
addS 99 0
law 2361
subst 2352 2353 2207 2360 2362
refl 2348
law 2364
subst 2351 2348 2207 2363 2365
subst 2347 2348 2331 2349 2366
refl 2208
law 2368
subst 2346 2207 2331 2367 2369
subst 2261 2332 2274 2345 2370
subst 2261 2274 2275 2330 2371
subst 2267 160 5 2271 2372
subst 2261 133 17 2266 2373
mp 2209 2259 2374
intro 2375
mp 2258 523 2376
intro 2377
gen 2378
mp 163 2254 2379
intro 2380
dne 2381
mp 2212 523 2382
intro 2383
= 99 1
= 99 100
= 1 5
refl 1
law 2388
subst 2387 1 0 523 2389
= 1 1167
add0 17
law 2392
refl 1177
law 2394
subst 2391 1177 17 2393 2395
subst 2386 0 1 2390 2396
subst 2385 25 5 523 2397
mp 37 523 2398
intro 2399
dne 2400
mp 2212 523 2401
intro 2402
mp 159 2384 2403
intro 2404
dne 2405
mp 2212 523 2406
intro 2407
gen 2408
mp 94 523 2409
intro 2410
dne 2411
intro 2412
intro 2413
gen 2414
gen 2415
mp 183 2252 2416
intro 2417
imp 179 76
= 8 143
imp 2420 76
all 2421
imp 2422 76
imp 2419 2423
all 2424
imp 173 2425
all 2426
imp 89 76
imp 2428 215
all 2429
ind 173
mp 89 523 2159
intro 2432
dne 2433
intro 2434
gen 2435
mp 2430 2431 2436
= 25 2207
imp 2438 76
all 2439
imp 2440 76
= 8 2219
imp 2442 76
all 2443
imp 2444 76
spec 150 1 523
spec 149 17 2446
spec 583 1 523
= 2220 6
imp 2449 76
all 2450
imp 2451 76
imp 577 2452
spec 150 17 523
spec 2453 1 2454
mp 108 2455 523
subst 2228 160 5 2271 2456
mp 2212 523 2457
intro 2458
mp 2049 2448 2459
mp 2053 2447 2460
subst 2445 160 5 2271 2461
mp 2441 523 2462
intro 2463
gen 2464
mp 163 2254 2465
intro 2466
dne 2467
mp 2423 523 2468
intro 2469
= 8 2207
imp 2471 76
all 2472
imp 2473 76
spec 89 6 523
subst 2474 0 1 2390 2475
mp 2423 523 2476
intro 2477
mp 159 2470 2478
intro 2479
dne 2480
intro 2481
gen 2482
intro 2483
gen 2484
mp 2427 2437 2485
mp 174 2418 2486
intro 2487
= 160 0
imp 2489 76
= 6 160
imp 2491 76
all 2492
imp 2493 76
imp 2490 2494
imp 165 2495
all 2496
= 0 0
imp 2498 76
= 0 160
imp 2500 76
all 2501
imp 2502 76
imp 2499 2503
ind 165
refl 0
law 2506
mp 2498 523 2507
intro 2508
dne 2509
intro 2510
mp 2504 2505 2511
= 160 160
spec 2492 1 523
refl 160
law 2515
mp 2513 2514 2516
intro 2517
intro 2518
intro 2519
gen 2520
mp 2497 2512 2521
mp 166 2488 2522
intro 2523
nz 1
law 2525
+ 5 160
= 2527 1239
+ 1 6
= 2529 2310
= 6 0
imp 2530 2531
+ 1 143
= 2533 13
= 143 5
imp 2534 2535
all 2536
spec 46 160 523
spec 2537 0 2538
spec 2532 5 2539
+ 17 6
= 2541 1
+ 143 5
= 2543 1
subst 2544 5 1239 1245 523
+ 2272 13
= 1 2543
+ 2272 17
+ 2548 5
= 2549 1
+ 2272 18
= 2551 2279
refl 2339
law 2553
subst 2552 8 13 1763 2554
+ 2548 1
+ 2272 25
= 2556 2557
spec 2341 5 2342
spec 2558 1 2559
subst 2550 2339 2546 2555 2560
= 2543 13
= 143 1
spec 1761 2272 1762
+ 17 2272
= 1 2565
= 2565 1
s 1177
= 2568 160
refl 2312
law 2570
subst 2569 1239 5 1242 2571
addS 5 0
law 2573
subst 2567 2312 6 2572 2574
refl 2307
law 2576
subst 2566 2307 6 2575 2577
subst 2563 2307 2281 2564 2578
refl 7
law 2580
subst 2562 6 2281 2579 2581
subst 2544 2338 2546 2561 2582
subst 2547 7 2546 2583 2581
+ 5 2279
+ 17 2281
= 2586 1
+ 17 2279
= 2588 2557
+ 99 8
+ 5 100
= 2590 2591
all 2592
spec 34 5 523
spec 2593 2272 2594
spec 2589 1 2595
subst 2587 2339 2546 2555 2596
= 2541 25
refl 2527
law 2599
subst 2598 160 2279 2325 2600
subst 2542 2585 2546 2597 2601
subst 2542 2546 7 2584 2602
subst 2542 7 1239 2545 2603
mp 2528 2540 2604
mp 2489 2526 2605
mp 76 523 2606
intro 2607
gen 2608
mp 154 523 2609
intro 2610
dne 2611
intro 2612
gen 2613
mp 157 2524 2614
intro 2615
= 2208 143
imp 2617 76
all 2618
imp 2619 76
spec 2618 1 523
+ 2207 5
= 2622 160
subst 2268 5 25 1123 2270
= 2622 1
+ 2272 42
s 25
s 133
= 1 2628
= 2628 1
+ 42 2272
+ 5 99
+ 2632 2272
= 2633 1
+ 1 2548
= 2585 2339
spec 34 1 523
spec 33 2272 2637
spec 2636 17 2638
+ 1 2565
+ 5 2348
= 2641 8
= 100 2273
spec 15 17 523
spec 2643 2272 2644
refl 2640
law 2646
subst 2642 2565 2548 2645 2647
+ 2632 1
= 2649 2591
spec 23 1 523
spec 22 17 2651
spec 2650 2272 2652
subst 2634 2640 2635 2648 2653
subst 2634 2635 2626 2639 2654
s 42
= 1 2633
+ 42 0
s 2658
+ 2632 0
s 2660
= 2661 160
add0 42
law 2663
refl 2659
law 2665
subst 2662 2658 42 2664 2666
addS 42 0
law 2668
subst 2634 2659 2656 2667 2669
refl 2631
law 2671
subst 2657 2631 2656 2670 2672
= 2628 160
spec 2643 1 2644
refl 2627
law 2676
subst 2674 25 42 2675 2677
subst 2630 2656 2631 2673 2678
subst 2630 2631 2626 2655 2679
subst 2629 2627 2626 2680 2677
+ 2331 5
= 2682 1
+ 2272 133
= 2684 2279
refl 2557
law 2686
subst 2685 25 42 2675 2687
= 2332 2284
spec 2341 17 2342
spec 2689 1 2690
subst 2683 2557 2626 2688 2691
= 2622 13
= 2207 1
= 1 2348
= 2348 1
= 2353 160
refl 2568
law 2698
subst 2697 1177 17 2393 2699
addS 17 0
law 2701
subst 2696 2568 143 2700 2702
refl 2565
law 2704
subst 2695 2565 143 2703 2705
subst 2694 2565 2548 2645 2706
refl 144
law 2708
subst 2693 143 2548 2707 2709
subst 2625 2556 2626 2692 2710
subst 2625 2626 2627 2681 2711
subst 2623 25 5 2624 2712
mp 145 2621 2713
intro 2714
mp 2620 523 2715
intro 2716
gen 2717
mp 94 523 2718
intro 2719
dne 2720
intro 2721
gen 2722
gen 2723
mp 151 2616 2724
intro 2725
spec 117 1 523
+ 100 5
= 2728 18
= 1488 100
= 1487 99
imp 2730 2731
+ 1074 1
= 2733 8
= 1074 5
imp 2734 2735
all 2736
spec 40 100 523
spec 2737 17 2738
spec 2732 5 2739
+ 1487 17
= 2741 1
+ 1 2632
+ 1061 5
= 1 2744
= 2744 1
+ 257 5
= 2747 1
+ 5 2273
spec 2593 1 2594
spec 32 99 2750
+ 17 1487
= 2752 25
refl 2591
law 2754
subst 2753 100 2273 2287 2755
+ 257 1
+ 17 115
= 2757 2758
= 134 2590
all 2760
spec 23 5 523
spec 2761 99 2762
spec 2759 1 2763
subst 2748 2591 2749 2756 2764
subst 2748 2749 2743 2751 2765
= 2744 13
spec 1478 5 1479
refl 134
law 2769
subst 2767 133 2632 2768 2770
subst 2746 2649 2743 2766 2771
subst 2745 134 2743 2772 2770
+ 2273 5
+ 5 114
+ 2775 17
= 2776 1
+ 1 133
+ 5 1061
= 2779 8
refl 2778
law 2781
subst 2780 133 2632 2768 2782
+ 2775 1
= 2784 1466
spec 22 99 2651
spec 2785 5 2786
subst 2777 2778 2743 2783 2787
= 2741 42
refl 2728
law 2790
subst 2789 100 2273 2287 2791
subst 2742 2774 2743 2788 2792
subst 2742 2743 134 2773 2793
subst 2742 134 18 523 2794
mp 2729 2740 2795
mp 101 2727 2796
intro 2797
mp 119 523 2798
intro 2799
gen 2800
mp 137 523 2801
intro 2802
dne 2803
intro 2804
gen 2805
gen 2806
gen 2807
mp 142 2726 2808
intro 2809
* 258 99
+ 2811 1
= 2812 120
imp 2813 76
all 2814
imp 2815 76
* 324 114
+ 2817 1
= 2818 2811
imp 2819 76
all 2820
imp 2821 76
* 5 99
+ 2823 190
+ 2811 2824
= 2825 120
spec 2820 2824 523
* 17 114
+ 2828 57
+ 2817 2829
= 2830 1374
= 1 258
+ 324 17
= 1 2833
refl 1813
law 2835
subst 2834 1813 114 523 2836
refl 114
law 2838
subst 2832 114 1813 2837 2839
* 2833 5
+ 2828 2841
+ 2817 2842
* 2833 1
= 2843 2844
= 1 1487
refl 100
law 2847
subst 2846 100 17 523 2848
subst 1786 17 100 2849 1788
= 2843 1
* 99 258
+ 2823 2852
+ 1450 2853
+ 57 2854
* 1813 100
* 2833 1487
= 1 2857
= 2857 1
+ 5 258
* 2860 2273
+ 17 324
* 2862 2775
= 2863 1
+ 57 2823
+ 1450 2852
+ 2865 2866
* 5 17
+ 2868 2828
* 114 324
+ 1456 2870
+ 2869 2871
= 2872 1
+ 2823 2866
+ 57 2874
+ 2828 2871
+ 2868 2876
+ 2868 1
= 2877 2878
+ 2828 1461
+ 2828 1
+ 1456 2881
= 2880 2882
+ 2852 8
+ 2852 1
+ 5 2885
= 2884 2886
all 2887
spec 34 2823 523
spec 2888 1450 2889
spec 2883 2852 2890
refl 2875
law 2892
subst 2879 2874 2854 2891 2893
+ 2869 1
+ 2868 2881
= 2895 2896
* 17 99
+ 2898 5
+ 2899 1
+ 2898 8
= 2900 2901
all 2902
spec 23 57 523
spec 2903 2823 2904
spec 2897 2866 2905
subst 2873 2875 2855 2894 2906
* 5 2273
* 258 2273
+ 2908 2909
* 17 2775
* 324 2775
+ 2911 2912
= 2913 1
+ 2865 2909
+ 2869 2912
= 2916 2895
= 2912 1
+ 262 2811
+ 325 2817
= 2920 1
+ 1450 2811
+ 1456 2817
= 2923 1461
spec 1498 99 1499
refl 2922
law 2926
subst 2924 2811 2852 2925 2927
+ 1 2817
= 2920 2929
refl 2919
law 2931
subst 2930 262 1450 1500 2932
subst 2921 2922 2866 2928 2933
* 324 8
+ 325 327
= 2935 2936
spec 2108 1 2109
spec 2937 99 2938
subst 2918 2919 2866 2934 2939
refl 2915
law 2941
subst 2917 2909 2866 2940 2942
+ 1 2912
= 2913 2944
= 2911 1
+ 52 2823
+ 62 2828
+ 1 2828
= 2948 2949
= 63 1367
spec 59 5 523
spec 2951 1 2952
refl 2947
law 2954
subst 2950 52 57 2953 2955
* 99 8
+ 122 218
= 2957 2958
all 2959
spec 67 5 523
spec 2960 1 2961
spec 65 99 2962
subst 2946 2947 2865 2956 2963
refl 2910
law 2965
subst 2945 2908 2865 2964 2966
subst 2914 2915 2867 2943 2967
* 2862 1
+ 63 327
= 2969 2970
* 133 1
+ 218 52
= 2972 2973
all 2974
spec 73 5 523
spec 2975 258 2976
spec 2971 2273 2977
subst 2864 2910 2867 2968 2978
subst 2864 2867 2855 2907 2979
* 2860 100
* 2862 1487
= 2982 2969
refl 2981
law 2984
subst 2983 100 2273 2287 2985
* 1 1487
= 2857 2987
+ 1 324
= 2003 2989
spec 15 258 523
spec 2990 5 2991
refl 2856
law 2993
subst 2988 1813 2860 2992 2994
subst 2859 2981 2861 2986 2995
subst 2859 2861 2855 2980 2996
subst 2858 2856 2855 2997 2994
+ 1450 2823
+ 57 2999
+ 2852 3000
+ 1456 2828
+ 2868 3002
+ 2870 3003
= 3004 1
+ 2852 2999
+ 57 3006
+ 2870 3002
+ 2868 3008
= 3009 2878
= 3008 1
+ 2852 2823
+ 1450 3012
+ 2870 2828
+ 1456 3014
= 3015 1461
+ 2870 1
+ 1 2870
= 3017 3018
spec 15 2852 523
spec 3019 2823 3020
refl 3013
law 3022
subst 3016 3012 2853 3021 3023
+ 2870 1461
+ 1456 3017
= 3025 3026
* 258 388
+ 3028 8
+ 3028 1
+ 5 3030
= 3029 3031
all 3032
spec 34 2852 523
spec 3033 1450 3034
spec 3027 2823 3035
subst 3011 3013 2854 3024 3036
refl 3007
law 3038
subst 3010 3006 2854 3037 3039
+ 2870 2878
+ 2868 3017
= 3041 3042
spec 3033 57 3034
spec 3043 2999 3044
subst 3005 3007 2855 3040 3045
* 1813 1
+ 2823 3047
+ 2852 3048
+ 2870 2842
= 3050 3017
= 2842 1
+ 57 1450
+ 2823 3053
+ 2868 1456
+ 2828 3055
= 3056 1
+ 2823 1450
+ 57 3058
+ 2828 1456
+ 2868 3060
= 3061 2878
= 2881 2949
spec 15 2823 523
spec 3063 1450 3064
refl 3059
law 3066
subst 3062 3058 2999 3065 3067
+ 2828 2878
= 3069 2896
spec 2888 57 2889
spec 3070 1450 3071
subst 3057 3059 3000 3068 3072
= 2842 2881
= 2841 1
* 2860 1
* 2862 5
= 3077 1
+ 52 262
+ 62 325
= 3080 1
+ 57 262
+ 2868 325
= 3083 2878
refl 3082
law 3085
subst 3084 262 1450 1500 3086
= 3080 2077
refl 3079
law 3089
subst 3088 52 57 2953 3090
subst 3081 3082 3053 3087 3091
spec 2971 1 2977
subst 3078 3079 3053 3092 3093
= 2841 57
refl 3047
law 3096
subst 3095 1813 2860 2992 3097
subst 3075 3076 3053 3094 3098
refl 3048
law 3100
subst 3074 3047 3053 3099 3101
subst 3052 3054 3000 3073 3102
refl 3049
law 3104
subst 3051 3048 3000 3103 3105
+ 1 2842
= 2843 3107
+ 2811 3048
refl 3109
law 3110
subst 3108 2811 2852 2925 3111
subst 2851 3049 3001 3106 3112
subst 2851 3001 2855 3046 3113
subst 2851 2855 2856 2998 3114
subst 2845 100 17 2850 3115
subst 2831 1813 114 2840 3116
mp 2826 2827 3117
intro 3118
mp 2822 523 3119
intro 3120
gen 3121
mp 103 523 3122
intro 3123
dne 3124
mp 2816 523 3125
intro 3126
gen 3127
mp 118 523 3128
intro 3129
dne 3130
intro 3131
intro 3132
gen 3133
gen 3134
gen 3135
gen 3136
mp 132 2810 3137
intro 3138
= 115 17
imp 3140 76
all 3141
imp 3142 76
= 923 99
imp 3144 76
all 3145
imp 3146 76
= 1465 17
spec 3145 8 523
+ 258 18
= 3150 1
= 3150 13
= 1 114
= 1 1074
refl 1487
law 3155
subst 3154 1487 99 523 3156
refl 99
law 3158
subst 3153 99 1487 3157 3159
+ 1 2775
+ 1074 5
= 1 3162
= 3162 1
+ 17 258
+ 3165 5
= 3166 1
+ 5 1477
spec 32 114 2750
+ 17 1813
= 3170 25
spec 1538 1 1539
refl 1466
law 3173
subst 3171 115 1477 3172 3174
+ 3165 1
+ 17 923
= 3176 3177
spec 2761 114 2762
spec 3178 1 3179
subst 3167 1466 3168 3175 3180
subst 3167 3168 3161 3169 3181
= 3162 13
spec 1538 5 1539
refl 1488
law 3185
subst 3183 1487 2775 3184 3186
subst 3164 2784 3161 3182 3187
subst 3163 1488 3161 3188 3186
+ 114 13
+ 258 1735
= 3191 1
+ 1 1487
+ 5 1074
= 3194 8
refl 3193
law 3196
subst 3195 1487 2775 3184 3197
+ 324 8
+ 5 2003
= 3199 3200
all 3201
spec 34 114 523
spec 3202 1 3203
spec 2296 5 3204
subst 3192 3193 3161 3198 3205
= 3150 923
refl 1465
law 3208
subst 3207 8 13 1763 3209
subst 3151 3190 3161 3206 3210
subst 3151 3161 1488 3189 3211
subst 3152 1487 99 3160 3212
subst 3151 100 17 2850 3213
mp 3148 3149 3214
intro 3215
mp 3147 523 3216
intro 3217
gen 3218
mp 103 523 3219
intro 3220
dne 3221
mp 3143 523 3222
intro 3223
gen 3224
mp 103 523 3225
intro 3226
dne 3227
intro 3228
intro 3229
gen 3230
gen 3231
gen 3232
mp 113 3139 3233
intro 3234
= 1239 1
spec 93 0 523
= 1177 1
subst 3238 5 1 523 1242
mp 3236 3237 3239
intro 3240
intro 3241
gen 3242
gen 3243
mp 98 3235 3244
intro 3245
spec 87 1 523
spec 3 1 523
mp 3 3247 3248
intro 3249
gen 3250
mp 90 3246 3251
intro 3252
= 2310 1
spec 82 0 523
mp 3254 3255 2315
intro 3256
gen 3257
mp 85 3253 3258
intro 3259
* 1 0
= 3261 0
spec 77 0 523
mul0 1
law 3264
mp 3262 3263 3265
intro 3266
gen 3267
mp 80 3260 3268
intro 3269
* 293 5
= 3271 1
* 1 18
* 5 293
= 3274 1
+ 1367 57
+ 2823 2868
= 3277 1
+ 63 57
+ 122 2868
+ 122 1
= 3280 3281
spec 59 1 523
spec 58 5 3283
refl 3279
law 3285
subst 3282 57 52 3284 3286
+ 1 2868
= 3277 3288
spec 58 17 3283
refl 3276
law 3291
subst 3289 1367 63 3290 3292
subst 3278 3279 70 3287 3293
* 5 100
+ 2823 52
= 3295 3296
spec 67 1 523
spec 66 17 3298
spec 3297 5 3299
subst 3275 3276 70 3294 3300
* 293 1
* 1 293
= 3302 3303
spec 59 18 523
spec 3304 1 3305
subst 3272 3273 70 3301 3306
gen 3307
gen 3308
gen 3309
mp 74 3270 3310
intro 3311
* 17 2527
* 17 160
+ 62 3314
= 3313 3315
imp 65 3316
all 3317
* 5 2310
* 5 0
+ 52 3320
= 3319 3321
ind 65
* 17 1239
= 3324 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 3328 3329
= 1 1359
mul0 5
law 3332
refl 3320
law 3334
subst 3331 3320 0 3333 3335
refl 3327
law 3337
subst 3330 0 3320 3336 3338
= 1 3328
add0 52
law 3341
subst 3340 3327 52 3342 3338
subst 3326 3327 3321 3339 3343
= 3324 63
refl 3319
law 3346
subst 3345 2310 1 2315 3347
subst 3325 52 3321 3344 3348
mp 3322 3323 3349
* 99 2541
= 3351 1
* 17 9
s 18
* 99 3354
= 3355 1
+ 61 17
* 99 18
+ 3358 99
= 3359 1
+ 64 17
* 99 17
+ 3362 122
+ 3363 99
= 3364 1
+ 63 17
+ 62 3366
+ 122 99
+ 3362 3368
+ 3362 1
= 3369 3370
* 99 6
= 1 3372
mulS 17 1
law 3374
refl 3314
law 3376
subst 3373 3314 3366 3375 3377
refl 3367
law 3379
subst 3371 3366 3314 3378 3380
+ 3363 1
+ 3362 3281
= 3382 3383
* 114 99
+ 3385 5
+ 3386 1
+ 3385 8
= 3387 3388
all 3389
spec 23 62 523
spec 3390 63 3391
spec 3384 17 3392
subst 3365 3367 3315 3381 3393
= 3359 2273
refl 3357
law 3396
subst 3395 61 64 523 3397
subst 3360 3361 3315 3394 3398
mulS 17 8
law 3400
subst 3356 3357 3315 3399 3401
= 3351 218
addS 5 1
law 3404
refl 3313
law 3406
subst 3403 2527 9 3405 3407
subst 3352 3353 3315 3402 3408
intro 3409
gen 3410
mp 3318 3350 3411
gen 3412
gen 3413
mp 68 3312 3414
intro 3415
* 5 160
* 160 5
= 3417 3418
imp 58 3419
all 3420
= 3261 48
ind 58
= 3320 1
* 0 5
= 1 3425
spec 49 1 523
refl 48
law 3428
subst 3426 48 0 3427 3429
subst 3424 0 48 3430 3265
mp 3422 3423 3431
* 17 6
= 3433 1
+ 52 5
+ 62 17
= 3436 1
+ 57 5
* 6 17
= 1 3439
spec 55 1 523
spec 54 5 3441
refl 3418
law 3443
subst 3440 3418 3438 3442 3444
= 3436 42
refl 3435
law 3447
subst 3446 52 57 523 3448
subst 3437 3438 3418 3445 3449
mulS 5 1
law 3451
subst 3434 3435 3418 3450 3452
intro 3453
gen 3454
mp 3421 3432 3455
gen 3456
mp 60 3416 3457
intro 3458
* 6 160
+ 3417 160
= 3460 3461
imp 54 3462
all 3463
* 160 0
+ 3261 0
= 3465 3466
ind 54
* 6 0
= 3469 1
= 0 1
+ 3320 0
= 1 3472
add0 3261
law 3474
refl 3466
law 3476
subst 3473 3466 3261 3475 3477
= 1 3320
refl 3261
law 3480
subst 3479 3261 0 3265 3481
subst 3471 3261 3466 3478 3482
mul0 160
law 3484
subst 3470 0 3466 3483 3485
mp 3467 3468 3486
* 143 6
= 3488 1
+ 51 6
* 143 5
+ 3491 143
= 3492 1
+ 53 6
+ 62 5
+ 3495 143
= 3496 1
+ 53 5
s 3498
+ 3495 17
s 3500
= 3501 1
+ 3435 1
s 3503
+ 3436 5
s 3505
= 3506 1
+ 3435 160
+ 3436 6
= 3509 2529
= 1 3433
refl 3417
law 3512
subst 3511 3417 3435 3452 3513
refl 3508
law 3515
subst 3510 3435 3417 3514 3516
= 1 3509
addS 3435 1
law 3519
subst 3518 3508 3504 3520 3516
subst 3507 3508 3461 3517 3521
= 3501 160
+ 3495 1
+ 3329 5
= 3524 3525
+ 3362 5
+ 3527 1
+ 3370 5
= 3528 3529
all 3530
spec 29 52 523
spec 3531 1 3532
spec 3526 5 3533
refl 3499
law 3535
subst 3523 3498 3503 3534 3536
subst 3502 3504 3461 3522 3537
addS 53 5
law 3539
subst 3497 3499 3461 3538 3540
= 3492 2533
refl 3490
law 3543
subst 3542 51 53 523 3544
subst 3493 3494 3461 3541 3545
mulS 6 1
law 3547
subst 3489 3490 3461 3546 3548
intro 3549
gen 3550
mp 3464 3487 3551
gen 3552
mp 56 3459 3553
intro 3554
* 0 160
= 3556 0
imp 49 3557
all 3558
* 0 0
= 3560 0
ind 49
mul0 0
law 3563
mp 3561 3562 3564
* 0 6
= 3566 1
+ 48 0
+ 3425 0
= 3569 1
add0 48
law 3571
subst 3570 48 0 523 3572
mulS 0 1
law 3574
subst 3567 3568 0 3573 3575
intro 3576
gen 3577
mp 3559 3565 3578
mp 50 3555 3579
intro 3580
= 100 25
= 99 17
imp 3582 3583
= 115 8
= 114 5
imp 3585 3586
all 3587
spec 40 17 523
spec 3588 5 3589
spec 3584 1 3590
= 133 1
= 2632 1
spec 14 5 2305
subst 3593 13 8 3594 523
subst 3592 42 8 3595 2675
mp 36 3591 3596
intro 3597
gen 3598
gen 3599
gen 3600
mp 47 3581 3601
intro 3602
+ 17 160
= 3604 2527
imp 3605 37
imp 38 3606
all 3607
= 1239 2310
imp 3609 91
ind 38
subst 3238 2310 1 2315 523
subst 1365 1239 1 3612 1245
intro 3613
mp 3610 3611 3614
= 2627 9
inj 25 8
law 3617
+ 99 6
= 3619 1
subst 3620 2527 9 3405 523
= 1 3619
addS 17 1
law 3623
refl 3604
law 3625
subst 3622 3604 2627 3624 3626
subst 2630 3604 9 3621 3627
mp 3616 3618 3628
mp 36 523 3629
intro 3630
intro 3631
gen 3632
mp 3608 3615 3633
gen 3634
gen 3635
mp 41 3603 3636
intro 3637
+ 99 18
= 3639 1
+ 293 5
= 3641 1
+ 1735 1
+ 261 1
+ 17 100
= 3644 3645
spec 2761 17 2762
spec 3646 1 3647
= 3641 13
spec 2643 5 2644
refl 19
law 3651
subst 3649 18 1735 3650 3652
subst 3642 3643 31 3648 3653
= 1 3641
+ 293 1
+ 99 25
= 3656 3657
spec 1490 5 1491
spec 3658 1 3659
subst 3655 19 20 3660 3652
subst 3640 19 31 3654 3661
gen 3662
gen 3663
gen 3664
mp 35 3638 3665
intro 3666
+ 17 13
+ 133 17
= 1 3669
spec 1490 1 1491
spec 2760 5 3671
refl 26
law 3673
subst 3670 26 3668 3672 3674
= 3639 100
refl 20
law 3677
subst 3676 8 13 1763 3678
subst 3640 3668 26 3675 3679
subst 3642 20 26 3680 3660
gen 3681
gen 3682
gen 3683
mp 30 3667 3684
intro 3685
+ 18 160
+ 17 2527
= 3687 3688
imp 21 3689
all 3690
+ 8 0
+ 5 2310
= 3692 3693
ind 21
+ 18 0
= 3696 1
= 18 25
= 1 1239
refl 2310
law 3700
subst 3699 2310 1 2315 3701
subst 3698 1 2310 3702 1255
add0 8
law 3704
subst 3697 8 3693 3703 3705
mp 3694 3695 3706
+ 293 6
= 3708 1
s 19
s 3641
= 3711 1
s 20
s 3639
= 3714 1
+ 17 9
+ 99 3354
= 3717 100
= 1 2541
subst 3719 2527 9 3405 2600
refl 3716
law 3721
subst 3718 9 2527 3720 3722
= 1 3717
addS 17 8
law 3725
subst 3724 3716 3713 3726 3722
subst 3715 3716 3688 3723 3727
= 3711 160
refl 3710
law 3730
subst 3729 19 20 523 3731
subst 3712 3713 3688 3728 3732
addS 18 1
law 3734
subst 3709 3710 3688 3733 3735
intro 3736
gen 3737
mp 3691 3707 3738
gen 3739
gen 3740
mp 24 3686 3741
intro 3742
+ 160 5
= 2527 3744
imp 14 3745
all 3746
= 2310 2
ind 14
= 1 1803
refl 2
law 3751
subst 3750 2 1 3248 3752
subst 3236 1 2 3753 2315
mp 3748 3749 3754
= 3354 1
s 13
+ 6 17
= 1 3758
spec 11 1 523
spec 10 5 3760
refl 3744
law 3762
subst 3759 3744 3757 3761 3763
= 3354 160
refl 9
law 3766
subst 3765 8 13 523 3767
subst 3756 3757 3744 3764 3768
subst 2542 9 3744 3769 3405
intro 3770
gen 3771
mp 3747 3755 3772
gen 3773
mp 16 3743 3774
intro 3775
+ 6 160
s 2527
= 3777 3778
imp 10 3779
all 3780
+ 160 0
= 3782 2311
ind 10
+ 6 0
= 3785 1
subst 2491 1 2310 3702 2516
add0 160
law 3788
subst 3786 160 2311 3787 3789
mp 3783 3784 3790
+ 143 6
= 3792 1
s 7
s 2543
= 3795 1
s 9
s 3354
= 3798 160
refl 3797
law 3800
subst 3799 9 2527 3720 3801
= 3795 160
refl 3794
law 3804
subst 3803 7 9 523 3805
subst 3796 3797 3778 3802 3806
addS 6 1
law 3808
subst 3793 3794 3778 3807 3809
intro 3810
gen 3811
mp 3781 3791 3812
gen 3813
mp 12 3776 3814
intro 3815
+ 0 160
= 3817 160
imp 3 3818
all 3819
+ 0 0
= 3821 0
ind 3
add0 0
law 3824
mp 3822 3823 3825
+ 0 6
= 3827 1
s 2
s 1803
= 3830 160
refl 3829
law 3832
subst 3831 2 1 523 3833
addS 0 1
law 3835
subst 3828 3829 160 3834 3836
intro 3837
gen 3838
mp 3820 3826 3839
mp 4 3816 3840"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 2 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + (n1 * n4)) = (n3 + (n1 * n5))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False) → (∀ n4 : Nat, (((((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → (((((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 * n6) = n5) → False)) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((n4 * n6) = n5) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n2 + (n4 * n5)) = (n3 + (n4 * n6))) → False)) → False) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((n2 + (n1 * n4)) = (n3 + (n1 * n5))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((n2 + (n0 * n4)) = (n3 + (n0 * n5))))) → (∀ n4 : Nat, (((∃ n5 : Nat, ((n1 * n5) = n4)) ∧ ((∃ n5 : Nat, ((n0 * n5) = n4)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n1 * n6) = n5)) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → (∃ n6 : Nat, ((n4 * n6) = n5))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n2 + (n4 * n5)) = (n3 + (n4 * n6))))))))))))) :=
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
