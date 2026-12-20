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
  peanis_table% "v n1
z
s 1
s 2
v n0
* 3 4
+ 5 2
= 0 6
bot
imp 7 8
all 9
imp 10 8
= 3 1
v n3
= 0 13
imp 12 14
+ 2 4
= 16 3
imp 17 8
all 18
imp 19 8
v n2
s 21
+ 22 4
= 23 3
imp 24 8
all 25
imp 26 8
+ 5 21
v n4
= 28 29
imp 30 8
all 31
imp 32 8
imp 33 8
imp 27 34
imp 35 8
imp 20 36
imp 37 8
imp 15 38
imp 39 8
+ 13 21
= 4 41
imp 12 42
s 0
+ 44 4
= 45 3
imp 46 8
all 47
imp 48 8
+ 5 0
+ 29 13
= 50 51
imp 52 8
all 53
imp 54 8
imp 55 8
imp 49 56
imp 57 8
imp 20 58
imp 59 8
imp 43 60
imp 61 8
+ 0 4
= 63 2
imp 62 64
imp 40 65
all 66
all 67
imp 11 68
all 69
all 70"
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
* 51 1
= 55 1
all 56
* 6 1
* 5 1
+ 59 1
= 58 60
all 61
all 62
* 1 5
= 59 64
all 65
all 66
* 17 8
* 17 5
* 17 1
+ 69 70
= 68 71
all 72
all 73
all 74
* 18 1
+ 70 59
= 76 77
all 78
all 79
all 80
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
+ 51 1
= 215 5
imp 216 83
all 217
imp 218 83
imp 219 196
all 220
= 215 6
imp 222 83
all 223
imp 224 83
all 225
s 111
= 7 227
imp 228 83
all 229
imp 230 83
* 227 1
+ 232 5
= 233 17
imp 234 83
all 235
imp 236 83
imp 237 83
imp 231 238
imp 239 83
imp 240 83
all 241
imp 242 83
all 243
all 244
= 7 111
imp 246 83
all 247
imp 248 83
+ 69 1
= 250 111
imp 251 83
imp 249 252
imp 253 83
imp 254 83
all 255
imp 256 83
imp 257 83
all 258
imp 259 83
imp 219 260
all 261
all 262
= 17 0
= 1 111
imp 264 265
= 215 111
imp 267 83
all 268
imp 269 83
* 111 1
+ 271 5
= 272 126
imp 273 83
all 274
imp 275 83
imp 276 83
imp 249 277
imp 278 83
imp 270 279
imp 280 83
imp 266 281
imp 282 83
imp 254 283
all 284
all 285
all 286
all 287
= 5 0
= 1 17
imp 289 290
= 215 17
imp 292 83
all 293
imp 294 83
= 7 17
imp 296 83
all 297
imp 298 83
+ 70 5
= 300 111
imp 301 83
all 302
imp 303 83
imp 304 83
imp 299 305
imp 306 83
imp 295 307
imp 308 83
imp 291 309
imp 310 83
imp 311 83
all 312
imp 313 83
all 314
all 315
= 25 69
imp 317 83
all 318
imp 319 83
imp 219 320
all 321
all 322
= 70 5
imp 324 83
all 325
imp 326 83
imp 191 107
imp 327 328
all 329
all 330
= 8 0
imp 332 83
all 333
imp 334 83
imp 335 190
all 336
= 271 17
imp 338 83
all 339
imp 340 83
= 271 18
imp 342 83
all 343
imp 344 83
= 271 5
imp 346 83
all 347
imp 348 83
imp 345 349
imp 341 350
all 351
all 352
all 353
imp 345 341
imp 349 355
all 356
all 357
all 358
+ 17 147
+ 0 271
= 360 361
imp 362 83
all 363
imp 364 83
imp 365 83
all 366
imp 367 83
imp 368 327
all 369
all 370
+ 17 126
v n5
* 373 5
+ 372 374
+ 17 111
* 373 1
+ 376 377
= 375 378
imp 379 83
all 380
imp 381 83
imp 382 83
all 383
imp 384 83
+ 126 374
+ 111 377
= 386 387
imp 388 83
all 389
imp 390 83
imp 391 83
all 392
imp 393 83
imp 385 394
all 395
all 396
all 397
all 398
* 126 5
+ 111 400
* 126 1
+ 17 402
= 401 403
imp 404 83
all 405
imp 406 83
imp 407 83
all 408
imp 409 83
+ 17 400
+ 111 402
= 411 412
imp 413 83
all 414
imp 415 83
imp 416 83
all 417
imp 418 83
imp 410 419
all 420
all 421
all 422
imp 394 385
all 424
all 425
all 426
all 427
imp 327 368
all 429
all 430
+ 111 17
+ 432 402
= 401 433
imp 434 83
all 435
imp 436 83
imp 437 83
all 438
imp 439 83
imp 440 349
imp 349 440
imp 442 83
imp 441 443
imp 444 83
all 445
all 446
all 447
+ 376 1
= 449 5
imp 450 83
all 451
imp 452 83
imp 185 453
imp 410 454
all 455
all 456
all 457
imp 199 299
all 459
all 460
+ 5 111
= 168 462
imp 463 83
all 464
imp 465 83
imp 466 107
imp 410 467
all 468
all 469
all 470
= 168 111
imp 472 83
all 473
imp 474 83
imp 249 103
imp 475 476
imp 410 477
all 478
all 479
all 480
+ 111 374
+ 17 377
= 482 483
imp 484 83
all 485
imp 486 83
imp 487 83
all 488
imp 489 83
= 386 483
imp 491 83
all 492
imp 493 83
imp 494 83
all 495
imp 496 83
imp 490 497
imp 394 498
all 499
all 500
all 501
all 502
imp 264 289
= 7 126
imp 505 83
all 506
imp 507 83
* 111 17
+ 509 1
= 510 126
imp 511 83
imp 508 512
imp 513 83
imp 514 83
all 515
imp 516 83
imp 270 517
imp 518 83
imp 504 519
imp 520 83
imp 254 521
all 522
all 523
all 524
all 525
imp 289 190
imp 295 257
imp 528 83
imp 527 529
imp 530 83
imp 531 83
all 532
imp 533 83
all 534
all 535
s 126
+ 537 1
s 373
= 538 539
imp 540 83
all 541
imp 542 83
* 537 5
+ 544 111
= 545 373
* 537 1
+ 547 17
= 548 373
imp 549 203
imp 546 550
imp 543 551
all 552
all 553
all 554
all 555
all 556
all 557
+ 227 1
= 559 373
imp 560 83
all 561
imp 562 83
* 126 111
+ 564 17
= 565 373
imp 566 83
imp 563 567
imp 568 83
= 7 373
imp 570 83
all 571
imp 572 83
+ 400 1
= 574 373
imp 575 83
imp 573 576
imp 577 83
= 111 5
= 17 1
imp 580 83
imp 579 581
imp 582 83
imp 578 583
imp 569 584
all 585
all 586
all 587
all 588
all 589
all 590
imp 283 254
imp 521 592
imp 270 593
all 594
all 595
all 596
all 597
imp 283 251
imp 521 599
all 600
all 601
all 602
all 603
+ 126 271
= 360 605
imp 606 83
all 607
imp 608 83
imp 609 83
all 610
imp 611 83
imp 311 612
all 613
all 614
all 615
+ 17 271
= 360 617
imp 618 83
all 619
imp 620 83
imp 621 83
all 622
imp 623 83
all 624
all 625
* 0 5
+ 111 627
+ 17 48
= 628 629
imp 630 83
all 631
imp 632 83
imp 633 83
all 634
imp 635 83
imp 636 103
imp 103 636
imp 638 83
imp 637 639
imp 640 83
all 641
all 642
= 126 0
= 5 111
imp 644 645
= 215 373
imp 647 83
all 648
imp 649 83
= 168 373
imp 651 83
all 652
imp 653 83
+ 377 17
= 655 126
imp 656 83
all 657
imp 658 83
imp 659 83
imp 654 660
imp 661 83
imp 650 662
imp 663 83
imp 646 664
imp 665 83
imp 644 290
+ 377 5
= 668 111
imp 669 83
all 670
imp 671 83
imp 672 83
imp 573 673
imp 674 83
imp 650 675
imp 676 83
imp 667 677
imp 678 83
v n6
* 680 5
+ 373 681
* 680 1
+ 126 683
= 682 684
imp 685 83
all 686
imp 687 83
imp 688 83
all 689
imp 690 83
imp 691 103
imp 103 691
imp 693 83
imp 692 694
imp 695 83
imp 679 696
imp 666 697
all 698
all 699
all 700
all 701
all 702
imp 172 107
all 704
all 705
s 51
= 707 0
= 1 5
imp 708 709
= 215 707
imp 711 83
all 712
imp 713 83
= 7 707
imp 715 83
all 716
imp 717 83
* 707 1
+ 719 5
= 720 17
imp 721 83
all 722
imp 723 83
imp 724 83
imp 718 725
imp 726 83
imp 714 727
imp 728 83
imp 710 729
imp 730 83
= 1 51
imp 191 732
imp 731 733
all 734
all 735
+ 1 1
= 5 737
imp 738 83
all 739
imp 740 83
= 719 5
imp 742 83
all 743
imp 744 83
imp 741 745
imp 745 741
imp 747 83
imp 746 748
imp 749 83
all 750
imp 264 645
+ 271 17
= 753 126
imp 754 83
all 755
imp 756 83
imp 757 83
imp 475 758
imp 759 83
imp 270 760
imp 761 83
imp 752 762
imp 763 83
imp 283 103
imp 764 765
all 766
all 767
all 768
all 769
= 300 0
imp 771 83
all 772
imp 773 83
imp 774 83
imp 299 775
imp 776 83
imp 295 777
imp 778 83
imp 527 779
imp 780 83
imp 781 190
all 782
all 783
= 70 111
imp 785 83
all 786
imp 787 83
imp 190 788
imp 788 190
imp 790 83
imp 789 791
imp 792 83
imp 311 793
all 794
all 795
all 796
+ 126 69
+ 111 70
= 798 799
imp 800 83
all 801
imp 802 83
imp 803 83
all 804
imp 805 83
imp 289 265
= 300 126
imp 808 83
all 809
imp 810 83
imp 811 83
imp 299 812
imp 813 83
imp 295 814
imp 815 83
imp 807 816
imp 817 83
imp 818 290
all 819
imp 185 820
imp 806 821
all 822
all 823
all 824
imp 731 190
all 826
imp 741 827
imp 827 741
imp 829 83
imp 828 830
imp 831 83
all 832
imp 741 83
imp 731 732
all 835
imp 834 836
imp 836 834
imp 838 83
imp 837 839
imp 840 83
all 841
* 707 5
+ 843 51
= 719 844
imp 845 83
all 846
all 847
imp 847 83
imp 849 83
all 850
= 844 737
imp 852 83
all 853
imp 854 83
imp 855 83
all 856
+ 719 51
= 5 858
imp 859 83
all 860
imp 861 83
imp 834 862
imp 862 834
imp 864 83
imp 863 865
imp 866 83
all 867
= 432 8
imp 580 869
imp 579 870
all 871
all 872
all 873
all 874
= 51 737
imp 876 83
all 877
imp 878 83
imp 879 83
+ 111 843
+ 17 719
= 881 882
imp 883 83
all 884
imp 885 83
imp 886 83
all 887
imp 888 83
= 17 737
imp 890 83
all 891
imp 892 83
imp 893 741
imp 741 893
imp 895 83
imp 894 896
imp 897 83
imp 889 898
imp 898 889
imp 900 83
imp 899 901
imp 902 83
all 903
all 904
+ 132 374
+ 432 377
= 906 907
imp 908 83
all 909
imp 910 83
imp 911 83
all 912
imp 913 83
imp 914 394
all 915
all 916
all 917
all 918
imp 394 914
all 920
all 921
all 922
all 923
= 18 737
imp 925 83
all 926
imp 927 83
imp 928 898
imp 898 928
imp 930 83
imp 929 931
imp 932 83
all 933
all 934
+ 5 51
= 936 737
imp 937 83
all 938
imp 939 83
imp 940 834
imp 834 940
imp 942 83
imp 941 943
imp 944 83
all 945
= 5 17
imp 708 947
= 168 707
imp 949 83
all 950
imp 951 83
+ 719 17
= 953 111
imp 954 83
all 955
imp 956 83
imp 957 83
imp 952 958
imp 959 83
imp 714 960
imp 961 83
imp 948 962
imp 963 83
+ 17 51
= 1 965
imp 708 966
+ 111 51
= 720 968
imp 969 83
all 970
imp 971 83
imp 972 83
imp 718 973
imp 974 83
imp 714 975
imp 976 83
imp 967 977
imp 978 83
= 8 51
imp 979 980
imp 964 981
all 982
all 983
all 984
+ 126 51
= 1 986
imp 708 987
+ 373 51
= 720 989
imp 990 83
all 991
imp 992 83
imp 993 83
imp 718 994
imp 995 83
imp 714 996
imp 997 83
imp 988 998
imp 999 83
imp 1000 83
all 1001
= 1 989
imp 289 1003
+ 680 51
= 300 1005
imp 1006 83
all 1007
imp 1008 83
imp 1009 83
imp 299 1010
imp 1011 83
imp 295 1012
imp 1013 83
imp 1004 1014
imp 1015 83
imp 1016 83
all 1017
imp 1018 83
hyp
spec 315 968 1020
spec 1019 707 1021
= 18 51
= 432 1
= 17 126
imp 708 1025
= 559 707
imp 1027 83
all 1028
imp 1029 83
+ 719 111
= 1031 373
imp 1032 83
all 1033
imp 1034 83
imp 1035 83
imp 1030 1036
imp 1037 83
imp 714 1038
imp 1039 83
imp 1026 1040
imp 1041 83
= 111 373
imp 708 1043
= 538 707
imp 1045 83
all 1046
imp 1047 83
+ 719 126
= 1049 680
imp 1050 83
all 1051
imp 1052 83
imp 1053 83
imp 1048 1054
imp 1055 83
imp 714 1056
imp 1057 83
imp 1044 1058
imp 1059 83
imp 708 1003
= 720 1005
imp 1062 83
all 1063
imp 1064 83
imp 1065 83
imp 718 1066
imp 1067 83
imp 714 1068
imp 1069 83
imp 1061 1070
imp 1071 83
= 112 51
imp 1072 1073
imp 1060 1074
= 5 680
imp 708 1076
v n7
= 953 1078
imp 1079 83
all 1080
imp 1081 83
imp 1082 83
imp 952 1083
imp 1084 83
imp 714 1085
imp 1086 83
imp 1077 1087
imp 1088 83
= 1 1005
imp 708 1090
+ 1078 51
= 720 1092
imp 1093 83
all 1094
imp 1095 83
imp 1096 83
imp 718 1097
imp 1098 83
imp 714 1099
imp 1100 83
imp 1091 1101
imp 1102 83
imp 1103 980
imp 1089 1104
all 1105
spec 984 126 1020
spec 1106 17 1107
spec 1075 1 1108
mp 1042 1109 1020
mp 1000 1110 1020
= 432 112
+ 680 373
+ 1113 843
+ 1005 719
= 1114 1115
imp 1116 83
all 1117
imp 1118 83
imp 1119 83
all 1120
imp 1121 83
imp 1122 103
imp 103 1122
imp 1124 83
imp 1123 1125
+ 126 111
= 5 1127
imp 708 1128
+ 373 126
= 953 1130
imp 1131 83
all 1132
imp 1133 83
imp 1134 83
imp 952 1135
imp 1136 83
imp 714 1137
imp 1138 83
imp 1129 1139
imp 1140 83
= 17 1130
imp 708 1142
= 1031 1113
imp 1144 83
all 1145
imp 1146 83
imp 1147 83
imp 1030 1148
imp 1149 83
imp 714 1150
imp 1151 83
imp 1143 1152
imp 1153 83
+ 1078 680
+ 1155 843
+ 1092 719
= 1156 1157
imp 1158 83
all 1159
imp 1160 83
imp 1161 83
all 1162
imp 1163 83
imp 1164 580
imp 580 1164
imp 1166 83
imp 1165 1167
imp 1168 83
imp 1072 1169
imp 1154 1170
= 5 1113
imp 708 1172
= 953 1155
imp 1174 83
all 1175
imp 1176 83
imp 1177 83
imp 952 1178
imp 1179 83
imp 714 1180
imp 1181 83
imp 1173 1182
imp 1183 83
v n8
+ 1185 1078
+ 1186 843
+ 1185 51
+ 1188 719
= 1187 1189
imp 1190 83
all 1191
imp 1192 83
imp 1193 83
all 1194
imp 1195 83
imp 1196 103
imp 103 1196
imp 1198 83
imp 1197 1199
imp 1200 83
imp 1103 1201
imp 1184 1202
all 1203
= 5 1155
imp 708 1205
= 953 1186
imp 1207 83
all 1208
imp 1209 83
imp 1210 83
imp 952 1211
imp 1212 83
imp 714 1213
imp 1214 83
imp 1206 1215
imp 1216 83
imp 708 290
= 720 111
imp 1219 83
all 1220
imp 1221 83
imp 1222 83
imp 718 1223
imp 1224 83
imp 714 1225
imp 1226 83
imp 1218 1227
imp 1228 83
v n9
+ 1230 1185
+ 1231 843
+ 126 719
= 1232 1233
imp 1234 83
all 1235
imp 1236 83
imp 1237 83
all 1238
imp 1239 83
imp 1240 103
imp 103 1240
imp 1242 83
imp 1241 1243
imp 1244 83
imp 1229 1245
imp 1217 1246
all 1247
all 1248
imp 708 645
= 953 126
imp 1251 83
all 1252
imp 1253 83
imp 1254 83
imp 952 1255
imp 1256 83
imp 714 1257
imp 1258 83
imp 1250 1259
imp 1260 83
+ 373 843
= 1262 1233
imp 1263 83
all 1264
imp 1265 83
imp 1266 83
all 1267
imp 1268 83
imp 1269 103
imp 103 1269
imp 1271 83
imp 1270 1272
imp 1273 83
imp 1229 1274
imp 1261 1275
all 1276
all 1277
all 1278
spec 702 707 1020
spec 1279 1127 1280
spec 1249 986 1281
spec 1204 5 1282
spec 1171 1 1283
mp 1141 1284 1020
mp 1000 1285 1020
mp 1123 1020 1020
intro 1287
intro 1288
mp 1126 1286 1289
intro 1290
dne 1291
+ 51 719
= 1262 1293
imp 1294 83
all 1295
imp 1296 83
imp 1297 83
all 1298
imp 1299 83
+ 680 843
= 1301 1293
imp 1302 83
all 1303
imp 1304 83
imp 1305 83
all 1306
imp 1307 83
+ 17 680
+ 1309 843
+ 965 719
= 1310 1311
imp 1312 83
all 1313
imp 1314 83
imp 1315 83
all 1316
imp 1317 83
imp 1308 1318
+ 1078 843
+ 111 719
= 1320 1321
imp 1322 83
all 1323
imp 1324 83
imp 1325 83
all 1326
imp 1327 83
+ 17 1078
+ 1329 843
+ 376 719
= 1330 1331
imp 1332 83
all 1333
imp 1334 83
imp 1335 83
all 1336
imp 1337 83
imp 1328 1338
all 1339
+ 126 843
= 1341 1321
imp 1342 83
all 1343
imp 1344 83
imp 1345 83
all 1346
imp 1347 83
+ 372 843
= 1349 1331
imp 1350 83
all 1351
imp 1352 83
imp 1353 83
all 1354
imp 1355 83
imp 1348 1356
all 1357
all 1358
spec 427 707 1020
spec 1359 111 1360
spec 1340 51 1361
spec 1319 126 1362
= 1 126
imp 708 1364
= 720 373
imp 1366 83
all 1367
imp 1368 83
imp 1369 83
imp 718 1370
imp 1371 83
imp 714 1372
imp 1373 83
imp 1365 1374
imp 1375 83
imp 1376 83
all 1377
= 1 373
imp 289 1379
= 300 680
imp 1381 83
all 1382
imp 1383 83
imp 1384 83
imp 299 1385
imp 1386 83
imp 295 1387
imp 1388 83
imp 1380 1389
imp 1390 83
imp 1391 83
all 1392
imp 1393 83
spec 315 111 1020
spec 1394 707 1395
= 1320 882
imp 1397 83
all 1398
imp 1399 83
imp 1400 83
all 1401
imp 1402 83
imp 708 1379
= 720 680
imp 1405 83
all 1406
imp 1407 83
imp 1408 83
imp 718 1409
imp 1410 83
imp 714 1411
imp 1412 83
imp 1404 1413
imp 1414 83
imp 1415 732
= 373 737
imp 1417 83
all 1418
imp 1419 83
imp 1420 83
all 1416
imp 1421 1422
imp 1422 1421
imp 1424 83
imp 1423 1425
spec 841 126 1020
mp 1423 1020 1020
intro 1428
intro 1429
mp 1426 1427 1430
intro 1431
dne 1432
= 373 858
imp 1434 83
all 1435
imp 1436 83
imp 1421 1437
imp 1437 1421
imp 1439 83
imp 1438 1440
spec 867 126 1020
mp 1439 1020 1020
intro 1443
intro 1444
mp 1441 1442 1445
intro 1446
dne 1447
mp 1437 1448 1020
mp 1421 1433 1449
spec 1416 1 1450
mp 1376 1451 1020
+ 17 843
+ 680 719
= 1453 1454
imp 1455 83
all 1456
imp 1457 83
imp 1458 83
all 1459
imp 1460 83
= 1453 1321
imp 1462 83
all 1463
imp 1464 83
imp 1465 83
all 1466
imp 1467 83
imp 889 1468
all 1469
spec 422 707 1020
spec 1470 1 1471
spec 1469 126 1472
+ 1078 719
= 1453 1474
imp 1475 83
all 1476
imp 1477 83
imp 1478 83
all 1479
imp 1480 83
imp 1415 1481
= 1 680
imp 289 1483
= 300 1078
imp 1485 83
all 1486
imp 1487 83
imp 1488 83
imp 299 1489
imp 1490 83
imp 295 1491
imp 1492 83
imp 1484 1493
imp 1494 83
+ 1185 271
= 360 1496
imp 1497 83
all 1498
imp 1499 83
imp 1500 83
all 1501
imp 1502 83
imp 1495 1503
all 1504
spec 615 126 1020
spec 1505 707 1506
spec 1482 1 1507
mp 1376 1508 1020
mp 1461 1473 1509
subst 1403 1 51 1452 1510
mp 1308 1020 1511
intro 1512
gen 1513
mp 1378 1396 1514
intro 1515
dne 1516
mp 1300 1363 1517
mp 1122 1292 1518
refl 18
law 1520
subst 1112 5 1 1519 1521
subst 1024 25 51 1111 1522
mp 1023 1020 1523
intro 1524
gen 1525
mp 1002 1022 1526
intro 1527
dne 1528
intro 1529
intro 1530
gen 1531
gen 1532
intro 1533
gen 1534
gen 1535
intro 1536
= 111 737
imp 1538 83
all 1539
imp 1540 83
imp 1541 83
= 18 1
+ 51 0
add0 51
law 1545
= 5 51
= 17 51
= 18 215
imp 103 1549
imp 1548 1550
= 126 5
= 132 8
imp 580 1553
imp 1552 1554
all 1555
all 1556
spec 874 5 1020
spec 1557 1 1558
spec 872 51 1559
spec 1551 0 1560
imp 708 265
= 720 126
imp 1563 83
all 1564
imp 1565 83
imp 1566 83
imp 718 1567
imp 1568 83
imp 714 1569
imp 1570 83
imp 1562 1571
imp 1572 83
imp 1573 732
all 1574
imp 1542 1575
imp 1575 1542
imp 1577 83
imp 1576 1578
spec 841 17 1020
mp 1576 1020 1020
intro 1581
intro 1582
mp 1579 1580 1583
intro 1584
dne 1585
mp 1542 1586 1020
spec 1574 5 1587
mp 964 1588 1020
mp 1547 1561 1589
= 1 968
imp 708 1591
= 720 986
imp 1593 83
all 1594
imp 1595 83
imp 1596 83
imp 718 1597
imp 1598 83
imp 714 1599
imp 1600 83
imp 1592 1601
imp 1602 83
imp 1603 190
= 968 737
imp 1605 83
all 1606
imp 1607 83
all 1604
imp 1608 1609
imp 1609 1608
imp 1611 83
imp 1610 1612
spec 832 965 1020
mp 1610 1020 1020
intro 1615
intro 1616
mp 1613 1614 1617
intro 1618
dne 1619
imp 1608 1542
imp 1542 1608
imp 1622 83
imp 1621 1623
spec 945 17 1020
mp 1622 1020 1020
intro 1626
intro 1627
mp 1624 1625 1628
intro 1629
dne 1630
mp 1542 1631 1020
mp 1608 1620 1632
spec 1604 1 1633
mp 979 1634 1020
mp 190 1590 1635
subst 1543 1544 51 1546 1636
mp 980 1020 1637
intro 1638
+ 0 51
spec 3 51 1020
= 18 2
imp 103 1642
imp 264 1643
spec 872 0 1559
spec 1644 51 1645
imp 1573 190
all 1647
imp 1541 1648
imp 1648 1541
imp 1650 83
imp 1649 1651
spec 832 17 1020
mp 1649 1020 1020
intro 1654
intro 1655
mp 1652 1653 1656
intro 1657
dne 1658
mp 1541 1659 1020
spec 1647 5 1660
mp 964 1661 1020
mp 289 1646 1662
imp 1603 732
imp 1608 83
all 1664
imp 1665 1666
imp 1666 1665
imp 1668 83
imp 1667 1669
spec 841 965 1020
mp 1667 1020 1020
intro 1672
intro 1673
mp 1670 1671 1674
intro 1675
dne 1676
mp 1621 1020 1020
intro 1678
intro 1679
mp 1624 1625 1680
intro 1681
dne 1682
mp 1608 1683 1020
mp 1541 1684 1020
intro 1685
mp 1665 1677 1686
spec 1664 1 1687
mp 979 1688 1020
mp 732 1663 1689
subst 1543 1640 51 1641 1690
mp 980 1020 1691
intro 1692
mp 1542 1639 1693
intro 1694
dne 1695
intro 1696
intro 1697
gen 1698
gen 1699
gen 1700
mp 985 1537 1701
intro 1702
imp 741 879
imp 879 741
imp 1705 83
imp 1704 1706
imp 1707 83
imp 940 1708
imp 1708 940
imp 1710 83
imp 1709 1711
spec 934 1 1020
spec 933 51 1713
mp 1709 1020 1020
intro 1715
intro 1716
mp 1712 1714 1717
intro 1718
dne 1719
mp 940 1720 1020
mp 1704 1020 1020
intro 1722
intro 1723
mp 1707 1721 1724
intro 1725
dne 1726
mp 741 1727 1020
mp 879 1020 1728
intro 1729
intro 1730
mp 941 1020 1731
mp 1710 1020 1020
intro 1733
intro 1734
mp 1712 1714 1735
intro 1736
dne 1737
mp 741 1020 1020
intro 1739
dne 1740
intro 1741
mp 1704 1020 1742
mp 879 1020 1020
intro 1744
dne 1745
intro 1746
mp 1705 1743 1747
intro 1748
mp 1708 1738 1749
intro 1750
mp 942 1732 1751
intro 1752
gen 1753
mp 946 1703 1754
intro 1755
= 1341 882
imp 1757 83
all 1758
imp 1759 83
imp 1760 83
all 1761
imp 1762 83
imp 1541 741
imp 741 1541
imp 1765 83
imp 1764 1766
imp 1767 83
imp 1763 1768
imp 1768 1763
imp 1770 83
imp 1769 1771
imp 1772 83
spec 904 5 1020
spec 1773 1 1774
mp 899 1020 1020
intro 1776
intro 1777
mp 902 1775 1778
intro 1779
dne 1780
+ 432 843
+ 17 17
+ 1783 719
= 1782 1784
imp 1785 83
all 1786
imp 1787 83
imp 1788 83
all 1789
imp 1790 83
+ 132 843
+ 432 719
= 1792 1793
imp 1794 83
all 1795
imp 1796 83
imp 1797 83
all 1798
imp 1799 83
imp 1800 1348
+ 373 17
+ 1802 843
= 1803 1793
imp 1804 83
all 1805
imp 1806 83
imp 1807 83
all 1808
imp 1809 83
= 1262 1321
imp 1811 83
all 1812
imp 1813 83
imp 1814 83
all 1815
imp 1816 83
imp 1810 1817
all 1818
all 1801
all 1820
spec 918 707 1020
spec 1821 5 1822
spec 1819 1 1823
spec 1801 1 1824
+ 0 843
= 1826 1784
imp 1827 83
all 1828
imp 1829 83
imp 1830 83
all 1831
imp 1832 83
+ 0 719
= 1782 1834
imp 1835 83
all 1836
imp 1837 83
imp 1838 83
all 1839
imp 1840 83
+ 1127 843
= 1842 1834
imp 1843 83
all 1844
imp 1845 83
imp 1846 83
all 1847
imp 1848 83
= 1826 882
imp 1850 83
all 1851
imp 1852 83
imp 1853 83
all 1854
imp 1855 83
= 1842 882
imp 1857 83
all 1858
imp 1859 83
imp 1860 83
all 1861
imp 1862 83
imp 1856 1863
imp 1849 1864
+ 1130 843
= 1866 1321
imp 1867 83
all 1868
imp 1869 83
imp 1870 83
all 1871
imp 1872 83
= 1866 882
imp 1874 83
all 1875
imp 1876 83
imp 1877 83
all 1878
imp 1879 83
imp 889 1880
imp 1873 1881
all 1882
imp 889 1763
imp 1348 1884
all 1885
all 1886
spec 502 707 1020
spec 1887 8 1888
spec 1883 0 1889
spec 1865 737 1890
= 719 18
imp 1892 83
all 1893
imp 1894 83
= 1453 1834
imp 1896 83
all 1897
imp 1898 83
imp 1899 83
all 1900
imp 1901 83
imp 745 1902
spec 430 707 1020
spec 1903 8 1904
imp 928 1895
imp 1895 928
imp 1907 83
imp 1906 1908
spec 750 8 1020
mp 1906 1020 1020
intro 1911
intro 1912
mp 1909 1910 1913
intro 1914
dne 1915
mp 928 1916 1020
mp 1895 1905 1917
mp 1841 1891 1918
+ 1783 843
= 1920 1834
imp 1921 83
all 1922
imp 1923 83
imp 1924 83
all 1925
imp 1926 83
+ 111 111
+ 1928 843
= 1929 882
imp 1930 83
all 1931
imp 1932 83
imp 1933 83
all 1934
imp 1935 83
+ 1928 719
= 1453 1937
imp 1938 83
all 1939
imp 1940 83
imp 1941 83
all 1942
imp 1943 83
imp 1936 1944
spec 1470 737 1471
spec 1945 0 1946
+ 5 5
= 719 1948
imp 1949 83
all 1950
imp 1951 83
spec 1903 737 1904
= 1948 737
imp 1954 83
all 1955
imp 1956 83
imp 1957 1952
imp 1952 1957
imp 1959 83
imp 1958 1960
spec 750 737 1020
mp 1958 1020 1020
intro 1963
intro 1964
mp 1961 1962 1965
intro 1966
dne 1967
= 737 737
spec 1955 1 1020
refl 737
law 1971
mp 1969 1970 1972
intro 1973
mp 1957 1968 1974
mp 1952 1953 1975
mp 1927 1947 1976
mp 1833 1919 1977
mp 1791 1825 1978
mp 889 1781 1979
intro 1980
mp 929 1020 1981
mp 1907 1020 1020
intro 1983
intro 1984
mp 1909 1910 1985
intro 1986
dne 1987
imp 1902 745
spec 370 707 1020
spec 1989 8 1990
= 1842 1937
imp 1992 83
all 1993
imp 1994 83
imp 1995 83
all 1996
imp 1997 83
imp 1936 1863
imp 1998 1999
spec 1883 737 1889
spec 2000 0 2001
imp 1348 1800
imp 1817 1810
all 2004
all 2003
all 2006
spec 923 707 1020
spec 2007 5 2008
spec 2005 1 2009
spec 2003 1 2010
mp 900 1020 1020
intro 2012
intro 2013
mp 902 1775 2014
intro 2015
dne 2016
mp 898 2017 1020
mp 889 2011 2018
mp 1791 2002 2019
mp 1927 2020 1976
mp 1841 1991 2021
mp 1895 1988 2022
intro 2023
mp 930 1982 2024
intro 2025
gen 2026
gen 2027
mp 935 1756 2028
intro 2029
+ 373 111
+ 2031 681
+ 1127 683
= 2032 2033
imp 2034 83
all 2035
imp 2036 83
imp 2037 83
all 2038
imp 2039 83
+ 680 126
* 1078 5
+ 2041 2042
* 1078 1
+ 1130 2044
= 2043 2045
imp 2046 83
all 2047
imp 2048 83
imp 2049 83
all 2050
imp 2051 83
* 680 17
+ 2031 2053
= 2054 2033
imp 2055 83
all 2056
imp 2057 83
spec 2050 5 1020
spec 2056 1 1020
= 2054 1
+ 386 17
+ 373 2053
+ 2063 111
= 2064 1
+ 387 17
+ 126 681
+ 2067 111
= 2068 1
* 1 373
+ 2070 376
+ 1127 681
= 1 2072
= 2072 1
+ 376 2070
+ 111 126
* 5 680
+ 2076 2077
= 2078 1
+ 2070 111
+ 17 2080
+ 2077 1
+ 111 2082
+ 2077 112
= 2083 2084
+ 126 8
+ 5 127
= 2086 2087
all 2088
spec 34 17 1020
spec 2089 2070 2090
spec 2085 111 2091
+ 111 2070
+ 17 2093
+ 126 2077
+ 111 2095
= 2096 112
+ 1 126
= 127 2098
spec 15 111 1020
spec 2099 2070 2100
refl 2094
law 2102
subst 2097 2093 2080 2101 2103
+ 2076 1
+ 111 127
= 2105 2106
+ 126 5
+ 2108 1
= 2109 2086
all 2110
spec 23 17 1020
spec 2111 111 2112
spec 2107 2070 2113
subst 2079 2094 2081 2104 2114
subst 2079 2081 2071 2092 2115
+ 2076 681
= 2117 2105
* 1 680
= 683 2119
spec 66 373 1020
spec 2120 1 2121
refl 378
law 2123
subst 2118 377 2070 2122 2124
+ 1 681
= 2072 2126
spec 2099 17 2100
refl 907
law 2129
subst 2127 432 376 2128 2130
subst 2074 378 2075 2125 2131
subst 2074 2075 2071 2116 2132
subst 2073 907 2071 2133 2130
+ 2080 17
+ 2077 126
+ 2136 111
= 2137 1
+ 2070 432
+ 2077 1127
= 2140 2082
refl 2139
law 2142
subst 2141 432 376 2128 2143
+ 2136 1
+ 2077 127
= 2145 2146
* 17 1078
+ 2148 5
+ 2149 1
+ 2148 8
= 2150 2151
all 2152
spec 23 2070 1020
spec 2153 111 2154
spec 2147 17 2155
subst 2138 2139 2071 2144 2156
+ 1 111
= 2068 2158
= 2067 1
= 2067 127
refl 387
law 2162
subst 2161 377 2070 2122 2163
subst 2160 2093 2080 2101 2164
refl 2066
law 2166
subst 2159 387 2080 2165 2167
subst 2069 2135 2071 2157 2168
subst 2069 2071 907 2134 2169
= 2064 2158
refl 2062
law 2172
subst 2171 386 387 1020 2173
subst 2065 2066 907 2170 2174
* 5 373
+ 2176 372
= 1 2064
+ 2176 126
+ 2179 17
* 17 680
+ 2181 373
+ 2182 111
= 2183 1
+ 2176 132
+ 2181 2031
+ 2181 1
= 2186 2187
+ 373 1
+ 1 373
= 2189 2190
spec 15 126 1020
spec 2191 17 2192
refl 2185
law 2194
subst 2188 132 372 2193 2195
+ 2182 1
+ 2181 2189
= 2197 2198
* 111 1078
+ 2200 5
+ 2201 1
+ 2200 8
= 2202 2203
all 2204
spec 23 2176 1020
spec 2205 126 2206
spec 2199 17 2207
subst 2184 2185 2177 2196 2208
= 2063 1
+ 126 2176
spec 2191 2176 2192
= 2063 2189
spec 2120 5 2121
refl 386
law 2215
subst 2213 374 2176 2214 2216
subst 2210 2211 2179 2212 2217
subst 2171 386 2179 2218 2173
subst 2065 2180 2177 2209 2219
subst 2178 2062 2177 2220 2173
+ 372 2176
+ 111 373
+ 2223 2181
= 2224 1
+ 17 2179
+ 111 2187
+ 2181 112
= 2227 2228
spec 2089 2176 2090
spec 2229 126 2230
+ 17 2211
+ 373 2181
+ 111 2233
= 2234 112
refl 2232
law 2236
subst 2235 2211 2179 2212 2237
+ 2223 1
+ 111 2189
= 2239 2240
spec 2111 126 2112
spec 2241 2176 2242
subst 2225 2232 2226 2238 2243
subst 2225 2226 2177 2231 2244
+ 2223 2053
= 2246 2239
refl 375
law 2248
subst 2247 374 2176 2214 2249
+ 1 2053
= 2054 2251
refl 906
law 2253
subst 2252 132 372 2193 2254
subst 2061 375 2222 2250 2255
subst 2061 2222 2177 2245 2256
subst 2061 2177 2062 2221 2257
subst 2061 2062 907 2175 2258
mp 908 2060 2259
intro 2260
mp 2058 2059 2261
intro 2262
mp 2052 1020 2263
intro 2264
gen 2265
mp 390 1020 2266
intro 2267
dne 2268
mp 2040 1020 2269
intro 2270
gen 2271
mp 393 1020 2272
intro 2273
dne 2274
intro 2275
gen 2276
gen 2277
gen 2278
gen 2279
mp 924 2030 2280
intro 2281
+ 680 2042
+ 373 2044
= 2283 2284
imp 2285 83
all 2286
imp 2287 83
imp 2288 83
all 2289
imp 2290 83
= 2063 684
imp 2292 83
all 2293
imp 2294 83
spec 2289 5 1020
spec 2293 1 1020
+ 17 386
+ 17 387
= 2298 2299
+ 1 2063
+ 1 2067
= 2301 2302
= 2063 2067
imp 2303 2304
* 1078 111
+ 680 2306
+ 1 2307
= 2308 13
= 2307 5
imp 2309 2310
all 2311
spec 46 386 1020
spec 2312 387 2313
spec 2305 17 2314
+ 111 2063
= 2316 1
+ 111 2067
= 1 2318
= 2318 1
= 2318 112
refl 2299
law 2322
subst 2321 387 2080 2165 2323
subst 2320 2081 2071 2092 2324
subst 2319 2299 2071 2325 2323
subst 2074 2071 2299 2326 2133
subst 2061 907 2299 2327 1020
= 1 2054
subst 2329 906 2177 2257 2254
= 2316 112
refl 2298
law 2332
subst 2331 386 2179 2218 2333
subst 2317 2226 2177 2231 2334
subst 2317 2177 906 2330 2335
subst 2317 906 2299 2328 2336
mp 2300 2315 2337
mp 388 2297 2338
intro 2339
mp 2295 2296 2340
intro 2341
mp 2291 1020 2342
intro 2343
gen 2344
mp 910 1020 2345
intro 2346
dne 2347
mp 691 1020 2348
intro 2349
gen 2350
mp 913 1020 2351
intro 2352
dne 2353
intro 2354
gen 2355
gen 2356
gen 2357
gen 2358
mp 919 2282 2359
intro 2360
spec 750 1 1020
mp 747 1020 1020
intro 2363
intro 2364
mp 749 2362 2365
intro 2366
dne 2367
spec 1989 1 1990
= 881 1834
imp 2370 83
all 2371
imp 2372 83
imp 2373 83
all 2374
imp 2375 83
= 881 1233
imp 2377 83
all 2378
imp 2379 83
imp 2380 83
all 2381
imp 2382 83
imp 1763 889
imp 2383 2384
spec 1887 1 1888
spec 1886 5 2386
spec 2385 0 2387
= 1453 1233
imp 2389 83
all 2390
imp 2391 83
imp 2392 83
all 2393
imp 2394 83
imp 1763 2395
spec 1470 5 1471
spec 2396 1 2397
mp 889 2398 1020
mp 1468 2388 2399
= 719 17
imp 2401 83
all 2402
imp 2403 83
spec 1903 5 1904
imp 893 2404
imp 2404 893
imp 2407 83
imp 2406 2408
spec 750 5 1020
mp 2406 1020 1020
intro 2411
intro 2412
mp 2409 2410 2413
intro 2414
dne 2415
mp 893 2416 1020
mp 2404 2405 2417
mp 2376 2400 2418
mp 1902 2369 2419
mp 745 2368 2420
intro 2421
mp 894 1020 2422
mp 2407 1020 1020
intro 2424
intro 2425
mp 2409 2410 2426
intro 2427
dne 2428
spec 1989 5 1990
= 1262 882
imp 2431 83
all 2432
imp 2433 83
imp 2434 83
all 2435
imp 2436 83
imp 889 2437
imp 1817 2438
all 2439
spec 1887 5 1888
spec 2440 1 2441
spec 1885 0 2442
spec 1469 5 1472
mp 1468 2444 2399
mp 889 2443 2445
spec 1903 1 1904
mp 746 1020 1020
intro 2448
intro 2449
mp 749 2362 2450
intro 2451
dne 2452
mp 741 2453 1020
mp 745 2447 2454
mp 1902 2446 2455
mp 2376 2430 2456
mp 2404 2429 2457
intro 2458
mp 895 2423 2459
intro 2460
intro 2461
mp 899 1020 2462
imp 893 83
+ 51 843
= 2465 882
imp 2466 83
all 2467
imp 2468 83
imp 2469 83
all 2470
imp 2471 83
= 881 1293
imp 2473 83
all 2474
imp 2475 83
imp 2476 83
all 2477
imp 2478 83
= 1341 1293
imp 2480 83
all 2481
imp 2482 83
imp 2483 83
all 2484
imp 2485 83
imp 2472 1763
imp 2486 2487
spec 2440 51 2441
spec 2488 1 2489
imp 1229 83
all 2491
imp 818 83
all 2493
imp 2494 83
spec 315 5 1020
spec 2495 707 2496
spec 1574 1 1587
mp 1229 2498 1020
spec 1469 17 1472
+ 373 719
= 1453 2501
imp 2502 83
all 2503
imp 2504 83
imp 2505 83
all 2506
imp 2507 83
imp 1573 2508
imp 289 1364
= 300 373
imp 2511 83
all 2512
imp 2513 83
imp 2514 83
imp 299 2515
imp 2516 83
imp 295 2517
imp 2518 83
imp 2510 2519
imp 2520 83
+ 680 271
= 360 2522
imp 2523 83
all 2524
imp 2525 83
imp 2526 83
all 2527
imp 2528 83
imp 2521 2529
all 2530
spec 615 17 1020
spec 2531 707 2532
spec 2509 1 2533
mp 1229 2534 1020
mp 2395 2500 2535
subst 2437 1 51 2499 2536
mp 2486 1020 2537
intro 2538
gen 2539
mp 2492 2497 2540
intro 2541
dne 2542
mp 2479 2490 2543
= 1453 1293
imp 2545 83
all 2546
imp 2547 83
imp 2548 83
all 2549
imp 2550 83
spec 1469 51 1472
imp 731 83
all 2553
spec 315 1 1020
spec 314 707 2555
imp 1229 732
all 2557
imp 2464 2558
imp 2558 2464
imp 2560 83
imp 2559 2561
spec 841 5 1020
mp 2559 1020 1020
intro 2564
intro 2565
mp 2562 2563 2566
intro 2567
dne 2568
imp 1541 893
imp 893 1541
imp 2571 83
imp 2570 2572
mp 2571 1020 1020
intro 2574
intro 2575
mp 2573 1020 2576
intro 2577
dne 2578
mp 893 2579 1020
mp 1541 1020 2580
intro 2581
mp 2464 2569 2582
spec 2557 1 2583
mp 731 2584 1020
imp 1229 2395
+ 373 271
= 360 2587
imp 2588 83
all 2589
imp 2590 83
imp 2591 83
all 2592
imp 2593 83
imp 818 2594
all 2595
spec 615 5 1020
spec 2596 707 2597
spec 2586 1 2598
mp 731 2599 1020
mp 1468 2444 2600
subst 1763 1 51 2585 2601
mp 2479 1020 2602
intro 2603
gen 2604
mp 2554 2556 2605
intro 2606
dne 2607
mp 2551 2552 2608
mp 2472 2544 2609
mp 889 1020 2610
intro 2611
= 1341 1834
imp 2613 83
all 2614
imp 2615 83
imp 2616 83
all 2617
imp 2618 83
imp 1856 1763
imp 2619 2620
spec 2440 0 2441
spec 2621 1 2622
mp 2376 2623 2418
spec 1469 0 1472
mp 894 1020 1020
intro 2626
intro 2627
mp 897 1020 2628
intro 2629
dne 2630
mp 893 2631 1020
mp 741 2453 2632
mp 745 2447 2633
mp 1902 2625 2634
mp 1856 2624 2635
mp 889 1020 2636
intro 2637
mp 2464 2612 2638
intro 2639
dne 2640
intro 2641
mp 900 2463 2642
intro 2643
gen 2644
gen 2645
mp 905 2361 2646
intro 2647
imp 708 732
= 720 51
imp 2650 83
all 2651
imp 2652 83
imp 2653 83
imp 718 2654
imp 2655 83
imp 714 2656
imp 2657 83
imp 2649 2658
imp 2659 83
imp 2660 732
all 2661
imp 880 2662
imp 2662 880
imp 2664 83
imp 2663 2665
spec 841 51 1020
mp 2664 1020 1020
intro 2668
intro 2669
mp 2666 2667 2670
intro 2671
dne 2672
+ 707 1
= 2674 707
imp 2675 83
all 2676
imp 2677 83
= 2465 1293
imp 2679 83
all 2680
imp 2681 83
imp 2682 83
all 2683
imp 2684 83
+ 51 69
+ 51 70
= 2686 2687
imp 2688 83
all 2689
imp 2690 83
imp 2691 83
all 2692
imp 2693 83
= 2674 5
imp 2695 83
all 2696
imp 2697 83
imp 289 732
= 300 51
imp 2700 83
all 2701
imp 2702 83
imp 2703 83
imp 299 2704
imp 2705 83
imp 295 2706
imp 2707 83
imp 2699 2708
imp 2709 83
imp 2710 732
all 2711
imp 2698 2712
imp 2694 2713
= 2686 799
imp 2715 83
all 2716
imp 2717 83
imp 2718 83
all 2719
imp 2720 83
imp 2710 290
all 2722
imp 185 2723
imp 2721 2724
all 2725
spec 824 51 1020
spec 2726 51 2727
spec 2714 707 2728
= 1453 882
imp 2730 83
all 2731
imp 2732 83
imp 2733 83
all 2734
imp 2735 83
spec 625 707 1020
spec 2736 51 2737
mp 2685 2729 2738
+ 707 0
= 2740 707
spec 2676 0 1020
= 2740 1
+ 51 51
= 1 707
= 1 2744
= 2744 1
s 1544
= 2748 192
refl 2748
law 2750
subst 2749 1544 51 1546 2751
addS 51 0
law 2753
subst 2747 2748 707 2752 2754
refl 2744
law 2756
subst 2746 2744 707 2755 2757
refl 707
law 2759
subst 2745 707 2744 2758 2760
+ 2744 0
add0 2744
law 2763
+ 1 0
= 2740 2765
refl 2740
law 2767
subst 2766 707 2744 2758 2768
subst 2743 2762 2744 2764 2769
subst 2743 2744 707 2761 2770
mp 2741 2742 2771
intro 2772
mp 2678 2739 2773
mp 2662 2673 2774
mp 880 2648 2775
intro 2776
= 1127 1
+ 5 17
= 376 25
refl 2779
law 2781
subst 2780 17 1 1020 2782
= 1127 2158
refl 432
law 2785
subst 2784 111 5 1020 2786
subst 2778 2779 8 2783 2787
intro 2788
intro 2789
gen 2790
gen 2791
gen 2792
gen 2793
mp 875 2777 2794
intro 2795
imp 708 190
+ 843 1
= 2798 17
imp 2799 83
imp 718 2800
imp 2801 83
imp 2802 83
all 2803
imp 2804 83
imp 714 2805
imp 2806 83
imp 2797 2807
imp 2808 83
imp 2809 83
all 2810
spec 535 1 1020
spec 534 707 2812
= 17 858
imp 2814 83
all 2815
imp 2816 83
= 111 858
imp 2818 83
all 2819
imp 2820 83
= 17 844
spec 2819 5 1020
* 707 17
+ 2824 51
= 1 2825
= 2825 1
imp 708 289
+ 2824 1
= 2829 111
imp 2830 83
imp 718 2831
imp 2832 83
imp 2833 83
all 2834
imp 2835 83
imp 714 2836
imp 2837 83
imp 2828 2838
imp 2839 83
imp 708 264
* 707 111
+ 2842 1
= 2843 126
imp 2844 83
imp 718 2845
imp 2846 83
imp 2847 83
all 2848
imp 2849 83
imp 714 2850
imp 2851 83
imp 2841 2852
imp 2853 83
imp 1573 2830
imp 2854 2855
= 2829 373
imp 2857 83
imp 718 2858
imp 2859 83
imp 2860 83
all 2861
imp 2862 83
imp 714 2863
imp 2864 83
imp 2828 2865
imp 2866 83
= 2798 126
imp 1376 2868
imp 2867 2869
all 2870
= 510 680
imp 2872 83
imp 508 2873
imp 2874 83
imp 2875 83
all 2876
imp 2877 83
imp 270 2878
imp 2879 83
imp 504 2880
imp 2881 83
imp 264 1379
= 272 680
imp 2884 83
all 2885
imp 2886 83
imp 2887 83
imp 249 2888
imp 2889 83
imp 270 2890
imp 2891 83
imp 2883 2892
imp 2893 83
= 250 373
imp 2894 2895
imp 2882 2896
all 2897
all 2898
spec 603 17 1020
spec 2899 707 2900
spec 2871 5 2901
spec 2856 1 2902
mp 2840 2903 1020
mp 1229 2904 1020
= 2825 2829
refl 1
law 2907
subst 709 1 51 2499 2908
refl 844
law 2910
subst 2906 51 1 2909 2911
subst 2827 2798 17 2905 2912
subst 2826 844 17 2913 2911
mp 2822 2823 2914
intro 2915
mp 2821 1020 2916
intro 2917
gen 2918
mp 2492 2497 2919
intro 2920
dne 2921
mp 2817 1020 2922
intro 2923
gen 2924
mp 2811 2813 2925
intro 2926
dne 2927
intro 2928
mp 863 1020 2929
refl 5
law 2931
subst 290 5 858 1020 2932
spec 856 1 1020
subst 834 858 5 2933 2934
mp 2464 1020 2935
intro 2936
gen 2937
mp 861 1020 2938
intro 2939
dne 2940
intro 2941
mp 864 2930 2942
intro 2943
gen 2944
mp 868 2796 2945
intro 2946
spec 850 1 1020
imp 855 849
imp 849 855
imp 2950 83
imp 2949 2951
spec 750 858 1020
mp 2949 1020 1020
intro 2954
intro 2955
mp 2952 2953 2956
intro 2957
dne 2958
mp 855 2959 1020
mp 849 2948 2960
intro 2961
gen 2962
mp 857 2947 2963
intro 2964
= 719 2825
imp 2966 83
spec 847 5 1020
spec 2967 1 2968
mp 845 2969 1020
mp 83 1020 2970
intro 2971
gen 2972
mp 847 1020 2973
intro 2974
dne 2975
intro 2976
gen 2977
mp 851 2965 2978
intro 2979
imp 203 83
s 2825
+ 2982 1
= 2983 2825
imp 2984 83
all 2985
imp 2986 83
spec 180 844 1020
+ 2825 1
= 2989 2825
imp 2990 83
all 2991
imp 2992 83
+ 2842 51
s 2994
+ 2995 1
= 2996 2994
imp 2997 83
all 2998
imp 2999 83
+ 2994 1
= 3001 5
imp 3002 83
all 3003
imp 3004 83
= 2996 5
imp 3006 83
all 3007
imp 3008 83
imp 3005 3009
imp 3000 3010
* 707 126
+ 3012 51
s 3013
+ 3014 1
= 3015 17
imp 3016 83
all 3017
imp 3018 83
= 3015 5
imp 3020 83
all 3021
imp 3022 83
imp 107 3023
imp 3019 3024
all 3025
s 844
spec 124 3027 1020
spec 3026 844 3028
spec 3011 844 3029
* 707 167
+ 3031 1
= 3032 2825
imp 3033 83
all 3034
imp 3035 83
= 2983 3031
imp 3037 83
all 3038
imp 3039 83
* 707 227
= 2996 3041
imp 3042 83
all 3043
imp 3044 83
+ 3041 1
= 3046 5
imp 3047 83
all 3048
imp 3049 83
imp 3050 3009
imp 3045 3051
* 707 6
spec 3026 3053 3028
spec 3052 844 3054
= 3027 3053
= 2982 1
imp 3057 3009
spec 109 3027 1020
spec 3058 3053 3059
+ 51 1948
+ 51 3061
= 1 3031
= 3031 1
+ 51 5
* 2744 3065
+ 51 17
* 2744 3067
= 3068 1
+ 3065 3065
+ 3067 3067
= 3071 1
+ 5 3065
+ 51 3073
+ 17 3067
+ 51 3075
= 3076 215
+ 17 215
+ 51 25
= 3078 3079
+ 111 8
+ 5 112
= 3081 3082
all 3083
spec 34 5 1020
spec 3084 51 3085
spec 3080 5 3086
refl 3074
law 3088
subst 3077 3073 3061 3087 3089
+ 3067 1
= 3091 3079
+ 3065 1
+ 51 8
= 3093 3094
all 3095
spec 23 51 1020
spec 3096 5 3097
spec 3092 3065 3098
subst 3072 3074 3062 3090 3099
* 51 3065
+ 3101 3101
* 51 3067
+ 3103 3103
= 3104 1
+ 3065 3101
+ 3067 3103
= 3107 3091
= 3103 1
* 51 51
* 51 5
+ 3110 3111
* 51 17
+ 3110 3113
= 3114 1
+ 51 3111
+ 51 3113
= 3117 215
spec 56 5 1020
refl 3116
law 3120
subst 3118 3111 5 3119 3121
+ 1 3113
= 3114 3123
spec 56 51 1020
refl 3112
law 3126
subst 3124 3110 51 3125 3127
subst 3115 3116 3065 3122 3128
* 51 215
+ 3110 55
= 3130 3131
* 51 8
+ 3111 55
= 3133 3134
all 3135
spec 74 51 1020
spec 3136 51 3137
spec 3132 5 3138
subst 3109 3112 3065 3129 3139
refl 3106
law 3141
subst 3108 3101 3065 3140 3142
+ 1 3103
= 3104 3144
refl 3102
law 3146
subst 3145 3101 3065 3140 3147
subst 3105 3106 3070 3143 3148
* 2744 1
+ 55 55
= 3150 3151
* 3065 1
+ 55 59
= 3153 3154
all 3155
spec 80 51 1020
spec 3156 51 3157
spec 3152 3065 3158
subst 3069 3102 3070 3149 3159
subst 3069 3070 3062 3100 3160
* 2744 6
* 2744 167
= 3163 3150
= 167 1
= 25 42
spec 15 5 1020
spec 3166 51 3167
= 965 1
+ 5 0
s 3170
+ 17 0
s 3172
= 3173 192
add0 5
law 3175
refl 3171
law 3177
subst 3174 3170 5 3176 3178
addS 5 0
law 3180
subst 3169 3171 6 3179 3181
refl 936
law 3183
subst 966 936 6 3182 3184
subst 3165 936 3065 3168 3185
refl 3162
law 3187
subst 3164 6 3065 3186 3188
* 1 167
= 3031 3190
refl 3053
law 3192
subst 3191 707 2744 2758 3193
subst 3064 3162 3066 3189 3194
subst 3064 3066 3062 3161 3195
subst 3063 3053 3062 3196 3193
+ 3061 51
+ 51 1783
+ 3199 51
= 3200 1
+ 1948 51
+ 51 3202
+ 1783 51
+ 51 3204
= 3205 215
= 3204 1
+ 5 936
+ 17 965
= 3209 25
refl 3208
law 3211
subst 3210 936 3065 3168 3212
+ 1783 1
+ 17 25
= 3214 3215
= 158 3081
all 3217
spec 23 5 1020
spec 3218 5 3219
spec 3216 51 3220
subst 3207 3208 3073 3213 3221
subst 3207 3073 3061 3087 3222
refl 3203
law 3224
subst 3206 3202 3061 3223 3225
+ 3199 1
+ 51 3214
= 3227 3228
spec 3096 1948 3097
spec 3229 51 3230
subst 3201 3203 3062 3226 3231
s 3061
= 1 3200
+ 3061 0
s 3235
+ 3199 0
s 3237
= 3238 192
add0 3061
law 3240
refl 3236
law 3242
subst 3239 3235 3061 3241 3243
addS 3061 0
law 3245
subst 3201 3236 3233 3244 3246
refl 3198
law 3248
subst 3234 3198 3233 3247 3249
= 2982 192
+ 1 51
= 2825 3252
= 2824 1
* 2744 5
* 2744 17
= 3256 1
+ 3111 3111
+ 3113 3113
= 3259 1
+ 5 3111
+ 17 3113
= 3262 25
refl 3261
law 3264
subst 3263 3111 5 3119 3265
= 3259 3123
refl 3258
law 3268
subst 3267 3111 5 3119 3269
subst 3260 3261 1948 3266 3270
spec 3152 5 3158
subst 3257 3258 1948 3271 3272
* 1 17
= 2824 3274
refl 843
law 3276
subst 3275 707 2744 2758 3277
subst 3254 3255 1948 3273 3278
subst 3253 843 1948 3279 2911
subst 2827 3202 3061 3223 3280
refl 3027
law 3282
subst 3251 844 3061 3281 3283
subst 3057 3233 3198 3250 3284
subst 3057 3198 3062 3232 3285
subst 3057 3062 3053 3197 3286
mp 3056 3060 3287
mp 3040 3055 3288
= 2798 2825
imp 3290 83
all 3291
imp 3292 83
= 3032 843
imp 3294 83
all 3295
imp 3296 83
= 3046 2824
imp 3298 83
all 3299
imp 3300 83
= 2829 5
imp 3302 83
all 3303
imp 3304 83
imp 3305 3050
imp 3301 3306
* 707 537
+ 3308 1
= 3309 17
imp 3310 83
all 3311
imp 3312 83
= 3309 5
imp 3314 83
all 3315
imp 3316 83
imp 107 3317
imp 3313 3318
all 3319
spec 124 3053 1020
spec 3320 719 3321
spec 3307 844 3322
= 559 5
imp 3324 83
all 3325
imp 3326 83
= 3046 843
imp 3328 83
all 3329
imp 3330 83
imp 3327 3331
imp 2678 3332
= 2829 843
imp 3334 83
all 3335
imp 3336 83
imp 107 3337
imp 2678 3338
all 3339
= 2674 111
imp 3341 83
all 3342
imp 3343 83
= 2829 147
imp 3345 83
all 3346
imp 3347 83
imp 107 3348
imp 3344 3349
all 3350
all 3351
spec 156 707 1020
spec 3352 707 3353
spec 3340 6 3354
spec 3333 1 3355
spec 91 707 1020
mp 2678 3356 3357
spec 460 1 1020
spec 459 5 3359
mp 2981 3360 1020
mp 185 3358 3361
mp 3297 3323 3362
= 843 1
imp 3364 3305
spec 109 719 1020
spec 3365 844 3366
mp 845 3367 1020
mp 3293 3363 3368
mp 3036 3289 3369
mp 2987 3030 3370
spec 91 844 1020
mp 2993 3371 3372
mp 2987 2988 3373
mp 83 1020 3374
intro 3375
s 2824
+ 3377 1
= 3378 2824
imp 3379 83
all 3380
imp 3381 83
spec 180 843 1020
= 2829 2824
imp 3384 83
all 3385
imp 3386 83
s 2842
+ 3388 1
= 3389 2842
imp 3390 83
all 3391
imp 3392 83
= 2843 5
imp 3394 83
all 3395
imp 3396 83
= 3389 5
imp 3398 83
all 3399
imp 3400 83
imp 3397 3401
imp 3393 3402
s 3012
+ 3404 1
= 3405 17
imp 3406 83
all 3407
imp 3408 83
= 3405 5
imp 3410 83
all 3411
imp 3412 83
imp 107 3413
imp 3409 3414
all 3415
s 843
spec 124 3417 1020
spec 3416 843 3418
spec 3403 843 3419
= 2798 2824
imp 3421 83
all 3422
imp 3423 83
= 3378 843
imp 3425 83
all 3426
imp 3427 83
= 3389 2824
imp 3429 83
all 3430
imp 3431 83
imp 3305 3401
imp 3432 3433
spec 3416 719 3418
spec 3434 843 3435
= 3417 719
= 3377 1
imp 3438 3401
spec 109 3417 1020
spec 3439 719 3440
= 1 843
refl 719
law 3443
subst 3442 719 844 1020 3444
subst 2826 844 3061 3281 2911
s 1948
= 1 3204
+ 1948 0
s 3449
+ 1783 0
s 3451
= 3452 192
add0 1948
law 3454
refl 3450
law 3456
subst 3453 3449 1948 3455 3457
addS 1948 0
law 3459
subst 3207 3450 3447 3458 3460
refl 3202
law 3462
subst 3448 3202 3447 3461 3463
= 3377 192
refl 3417
law 3466
subst 3465 843 1948 3279 3467
subst 3438 3447 3202 3464 3468
subst 3438 3202 3061 3223 3469
subst 3438 3061 844 3446 3470
subst 3438 844 719 3445 3471
mp 3437 3441 3472
mp 3428 3436 3473
spec 3340 1 3354
spec 3339 5 3475
mp 2678 3476 3357
mp 203 3477 1020
mp 3424 3474 3478
mp 3382 3420 3479
spec 91 843 1020
mp 3387 3480 3481
mp 3382 3383 3482
mp 83 1020 3483
intro 3484
mp 2981 3376 3485
intro 3486
dne 3487
intro 3488
gen 3489
gen 3490
mp 848 2980 3491
intro 3492
imp 1229 733
spec 735 5 1020
spec 3494 1 3495
mp 731 3496 1020
imp 190 2404
imp 2404 190
imp 3499 83
imp 3498 3500
= 719 111
imp 3502 83
all 3503
imp 3504 83
imp 190 3505
imp 3505 190
imp 3507 83
imp 3506 3508
imp 3509 83
imp 1229 3510
= 70 126
imp 3512 83
all 3513
imp 3514 83
imp 190 3515
imp 3515 190
imp 3517 83
imp 3516 3518
imp 3519 83
imp 818 3520
all 3521
spec 796 5 1020
spec 3522 707 3523
spec 3511 1 3524
mp 731 3525 1020
mp 3498 1020 1020
intro 3527
intro 3528
mp 3501 3526 3529
intro 3530
dne 3531
mp 190 3532 1020
mp 2404 2429 3533
mp 893 1020 3534
intro 3535
mp 191 3497 3536
intro 3537
gen 3538
intro 3539
mp 837 1020 3540
= 0 51
= 215 51
imp 3543 83
all 3544
imp 3545 83
= 0 1
imp 3547 83
imp 219 3548
spec 188 0 1020
spec 3549 51 3550
spec 225 0 1020
mp 3546 3551 3552
spec 2557 1 1020
mp 731 3554 1020
imp 1229 190
all 3556
imp 893 3557
imp 3557 893
imp 3559 83
imp 3558 3560
spec 832 5 1020
mp 3558 1020 1020
intro 3563
intro 3564
mp 3561 3562 3565
intro 3566
dne 3567
mp 893 3568 1020
spec 3556 1 3569
mp 731 3570 1020
subst 709 1 0 3571 2908
subst 3547 1 51 3555 3572
mp 3542 3553 3573
mp 83 1020 3574
intro 3575
gen 3576
mp 2554 2556 3577
intro 3578
dne 3579
intro 3580
intro 3581
mp 838 3541 3582
intro 3583
gen 3584
mp 842 3493 3585
intro 3586
+ 111 69
+ 0 70
= 3588 3589
imp 3590 83
all 3591
imp 3592 83
imp 3593 83
all 3594
imp 3595 83
imp 311 190
all 3597
imp 219 3598
imp 3596 3599
spec 824 1 1020
spec 823 0 3601
spec 3600 707 3602
mp 1902 3603 2455
= 2744 707
spec 712 51 1020
mp 3605 3606 2761
intro 3607
mp 714 3604 3608
intro 3609
mp 828 1020 3610
spec 3556 1 1020
mp 731 3612 1020
subst 1763 1 0 3613 2601
mp 2376 1020 3614
intro 3615
gen 3616
mp 2554 2556 3617
intro 3618
dne 3619
mp 1902 2369 3620
mp 745 2368 3621
intro 3622
mp 829 3611 3623
intro 3624
gen 3625
mp 833 3587 3626
intro 3627
= 559 17
imp 3629 83
all 3630
imp 3631 83
= 168 126
imp 3633 83
all 3634
imp 3635 83
imp 508 103
imp 3636 3637
imp 490 3638
all 3639
spec 480 5 1020
spec 3640 1 3641
spec 478 17 3642
+ 373 147
= 3644 605
imp 3645 83
all 3646
imp 3647 83
imp 3648 83
all 3649
imp 3650 83
+ 680 402
= 401 3652
imp 3653 83
all 3654
imp 3655 83
imp 3656 83
all 3657
imp 3658 83
+ 680 400
= 3660 403
imp 3661 83
all 3662
imp 3663 83
imp 3664 83
all 3665
imp 3666 83
imp 3667 410
imp 3659 3668
+ 111 683
= 2067 3670
imp 3671 83
all 3672
imp 3673 83
imp 3674 83
all 3675
imp 3676 83
+ 111 681
+ 17 683
= 3678 3679
imp 3680 83
all 3681
imp 3682 83
imp 3683 83
all 3684
imp 3685 83
= 2067 3679
imp 3687 83
all 3688
imp 3689 83
imp 3690 83
all 3691
imp 3692 83
imp 3686 3693
imp 3677 3694
all 3695
all 3696
spec 502 5 1020
spec 3697 1 3698
spec 500 111 3699
spec 3669 17 3700
imp 264 1364
= 272 373
imp 3703 83
all 3704
imp 3705 83
imp 3706 83
imp 249 3707
imp 3708 83
imp 270 3709
imp 3710 83
imp 3702 3711
imp 3712 83
= 411 3652
imp 3714 83
all 3715
imp 3716 83
imp 3717 83
all 3718
imp 3719 83
imp 3713 3720
+ 1078 271
= 360 3722
imp 3723 83
all 3724
imp 3725 83
imp 3726 83
all 3727
imp 3728 83
imp 1391 3729
all 3730
spec 615 111 1020
spec 3731 5 3732
spec 3721 1 3733
mp 818 3734 1020
mp 2594 3701 3735
mp 3651 3736 1020
mp 612 3643 3737
mp 815 1020 1020
intro 3739
intro 3740
mp 817 1020 3741
intro 3742
dne 3743
= 215 227
imp 3745 83
all 3746
imp 3747 83
= 215 537
imp 3749 83
all 3750
imp 3751 83
= 538 5
imp 3753 83
all 3754
imp 3755 83
imp 3756 219
imp 3752 3757
imp 107 219
imp 295 3759
all 3760
spec 124 51 1020
spec 3761 167 3762
spec 3758 5 3763
= 2 111
imp 3765 83
all 3766
imp 3767 83
imp 96 225
spec 174 0 1020
spec 3769 17 3770
spec 96 17 1020
mp 3768 3771 3772
mp 3748 3764 3773
mp 3632 3774 1020
mp 295 3744 3775
mp 299 1020 1020
intro 3777
intro 3778
mp 813 3776 3779
intro 3780
dne 3781
mp 299 3738 3782
mp 3632 3783 1020
intro 3784
gen 3785
intro 3786
intro 3787
gen 3788
gen 3789
gen 3790
mp 825 3628 3791
intro 3792
+ 126 147
= 3794 361
imp 3795 83
all 3796
imp 3797 83
imp 3798 83
all 3799
imp 3800 83
+ 0 402
= 411 3802
imp 3803 83
all 3804
imp 3805 83
imp 3806 83
all 3807
imp 3808 83
imp 3809 349
spec 370 5 1020
spec 3810 17 3811
+ 373 400
= 3813 403
imp 3814 83
all 3815
imp 3816 83
imp 3817 83
all 3818
imp 3819 83
+ 17 374
= 3821 387
imp 3822 83
all 3823
imp 3824 83
imp 3825 83
all 3826
imp 3827 83
imp 490 3828
all 3829
spec 422 5 1020
spec 3830 1 3831
spec 420 17 3832
+ 373 402
= 411 3834
imp 3835 83
all 3836
imp 3837 83
imp 3838 83
all 3839
imp 3840 83
imp 283 3841
spec 2531 5 2532
spec 3842 1 3843
mp 311 3844 1020
mp 612 3833 3845
subst 3820 1 0 1020 3846
mp 3801 3812 3847
intro 3848
mp 789 1020 3849
imp 264 190
= 272 0
imp 3852 83
all 3853
imp 3854 83
imp 3855 83
imp 249 3856
imp 3857 83
imp 270 3858
imp 3859 83
imp 3851 3860
imp 3861 83
imp 3862 83
all 3863
imp 781 83
all 3865
imp 3866 83
spec 315 0 1020
spec 3867 5 3868
= 111 0
imp 3870 190
= 215 126
imp 3872 83
all 3873
imp 3874 83
+ 402 5
= 3876 0
imp 3877 83
all 3878
imp 3879 83
imp 3880 83
imp 508 3881
imp 3882 83
imp 3875 3883
imp 3884 83
imp 3871 3885
imp 3886 83
imp 3887 190
spec 783 17 1020
spec 3888 1 3889
mp 3862 3890 1020
= 3813 3802
imp 3892 83
all 3893
imp 3894 83
imp 3895 83
all 3896
imp 3897 83
imp 3898 103
imp 103 3898
imp 3900 83
imp 3899 3901
imp 3870 1025
= 559 126
imp 3904 83
all 3905
imp 3906 83
+ 402 111
= 3908 373
imp 3909 83
all 3910
imp 3911 83
imp 3912 83
imp 3907 3913
imp 3914 83
imp 3875 3915
imp 3916 83
imp 3903 3917
imp 3918 83
+ 680 374
+ 0 377
= 3920 3921
imp 3922 83
all 3923
imp 3924 83
imp 3925 83
all 3926
imp 3927 83
imp 3928 580
imp 580 3928
imp 3930 83
imp 3929 3931
imp 3932 83
imp 3887 3933
imp 3919 3934
= 5 373
imp 644 3936
= 655 680
imp 3938 83
all 3939
imp 3940 83
imp 3941 83
imp 654 3942
imp 3943 83
imp 650 3944
imp 3945 83
imp 3937 3946
imp 3947 83
imp 644 190
= 668 0
imp 3950 83
all 3951
imp 3952 83
imp 3953 83
imp 573 3954
imp 3955 83
imp 650 3956
imp 3957 83
imp 3949 3958
imp 3959 83
+ 1078 681
+ 0 683
= 3961 3962
imp 3963 83
all 3964
imp 3965 83
imp 3966 83
all 3967
imp 3968 83
imp 3969 103
imp 103 3969
imp 3971 83
imp 3970 3972
imp 3973 83
imp 3960 3974
imp 3948 3975
all 3976
= 373 0
imp 3978 1076
= 215 680
imp 3980 83
all 3981
imp 3982 83
= 168 680
imp 3984 83
all 3985
imp 3986 83
+ 683 17
= 3988 1078
imp 3989 83
all 3990
imp 3991 83
imp 3992 83
imp 3987 3993
imp 3994 83
imp 3983 3995
imp 3996 83
imp 3979 3997
imp 3998 83
imp 3978 290
= 7 680
imp 4001 83
all 4002
imp 4003 83
+ 683 5
= 4005 111
imp 4006 83
all 4007
imp 4008 83
imp 4009 83
imp 4004 4010
imp 4011 83
imp 3983 4012
imp 4013 83
imp 4000 4014
imp 4015 83
+ 1185 2042
+ 126 2044
= 4017 4018
imp 4019 83
all 4020
imp 4021 83
imp 4022 83
all 4023
imp 4024 83
imp 4025 103
imp 103 4025
imp 4027 83
imp 4026 4028
imp 4029 83
imp 4016 4030
imp 3999 4031
all 4032
all 4033
= 680 0
imp 4035 645
= 215 1078
imp 4037 83
all 4038
imp 4039 83
= 168 1078
imp 4041 83
all 4042
imp 4043 83
+ 2044 17
= 4045 126
imp 4046 83
all 4047
imp 4048 83
imp 4049 83
imp 4044 4050
imp 4051 83
imp 4040 4052
imp 4053 83
imp 4036 4054
imp 4055 83
imp 4035 290
= 7 1078
imp 4058 83
all 4059
imp 4060 83
+ 2044 5
= 4062 111
imp 4063 83
all 4064
imp 4065 83
imp 4066 83
imp 4061 4067
imp 4068 83
imp 4040 4069
imp 4070 83
imp 4057 4071
imp 4072 83
* 1185 5
+ 373 4074
* 1185 1
+ 126 4076
= 4075 4077
imp 4078 83
all 4079
imp 4080 83
imp 4081 83
all 4082
imp 4083 83
imp 4084 103
imp 103 4084
imp 4086 83
imp 4085 4087
imp 4088 83
imp 4073 4089
imp 4056 4090
all 4091
all 4092
all 4093
spec 702 17 1020
spec 4094 111 4095
spec 4034 0 4096
spec 3977 5 4097
spec 3935 1 4098
mp 764 4099 1020
mp 3862 4100 1020
mp 3899 1020 1020
intro 4102
intro 4103
mp 3902 4101 4104
intro 4105
dne 4106
= 271 126
imp 4108 83
all 4109
imp 4110 83
= 402 5
imp 4112 83
all 4113
imp 4114 83
= 3821 3921
imp 4116 83
all 4117
imp 4118 83
imp 4119 83
all 4120
imp 4121 83
imp 4115 4122
spec 430 17 1020
spec 4123 111 4124
mp 4111 4125 1020
mp 3898 4107 4126
subst 580 1 0 3891 4127
mp 289 1020 4128
intro 4129
gen 4130
mp 3864 3869 4131
intro 4132
dne 4133
intro 4134
mp 790 3850 4135
intro 4136
intro 4137
gen 4138
gen 4139
gen 4140
mp 797 3793 4141
intro 4142
= 0 0
imp 289 4144
+ 70 0
= 4146 0
imp 4147 83
all 4148
imp 4149 83
imp 4150 83
imp 295 4151
imp 4152 83
imp 295 4153
imp 4154 83
imp 4145 4155
imp 4156 83
= 753 0
imp 4158 83
all 4159
imp 4160 83
imp 4161 83
imp 475 4162
imp 4163 83
imp 270 4164
imp 4165 83
imp 504 4166
imp 4167 83
imp 3862 103
imp 4168 4169
imp 3870 289
+ 402 17
= 4172 0
imp 4173 83
all 4174
imp 4175 83
imp 4176 83
imp 3636 4177
imp 4178 83
imp 3875 4179
imp 4180 83
imp 4171 4181
imp 4182 83
imp 3887 103
imp 4183 4184
all 4185
all 4170
all 4187
spec 769 0 1020
spec 4188 5 4189
spec 4186 1 4190
spec 4170 0 4191
mp 781 4192 1020
refl 0
law 4194
intro 4195
mp 4145 1020 4196
mp 295 1020 1020
* 5 0
+ 4199 0
= 4200 0
spec 4148 0 1020
* 17 0
+ 4203 0
= 4204 1
+ 0 0
add0 0
law 4207
= 4204 2765
mul0 5
law 4210
refl 4200
law 4212
subst 4209 4199 0 4211 4213
subst 4205 4206 0 4208 4214
mp 4201 4202 4215
intro 4216
mp 4150 4198 4217
intro 4218
intro 4219
mp 4154 4197 4220
intro 4221
mp 4157 4193 4222
intro 4223
gen 4224
gen 4225
mp 784 4143 4226
intro 4227
imp 264 83
imp 3907 755
imp 4230 83
= 4172 373
imp 4232 83
all 4233
imp 4234 83
imp 4235 83
imp 3636 4236
imp 4237 83
= 111 17
imp 563 4233
imp 4240 83
imp 4239 83
imp 103 4242
= 538 373
imp 4244 83
all 4245
imp 4246 83
+ 400 111
= 4248 373
imp 4249 83
imp 4247 4250
imp 4251 83
+ 539 1
= 4253 680
imp 4254 83
all 4255
imp 4256 83
* 373 17
+ 4258 126
= 4259 680
imp 4260 83
imp 4257 4261
imp 4262 83
+ 374 1
= 4264 680
imp 4265 83
imp 4004 4266
imp 4267 83
= 126 1
imp 4269 83
imp 37 4270
imp 4271 83
imp 4268 4272
imp 4263 4273
s 680
+ 4275 1
= 4276 1078
imp 4277 83
all 4278
imp 4279 83
* 680 111
+ 4281 373
= 4282 1078
imp 4283 83
imp 4280 4284
imp 4285 83
+ 681 1
= 4287 1078
imp 4288 83
imp 4061 4289
imp 4290 83
= 373 1
imp 4292 83
imp 579 4293
imp 4294 83
imp 4291 4295
imp 4286 4296
all 4297
= 559 1185
imp 4299 83
all 4300
imp 4301 83
* 1078 126
+ 4303 17
= 4304 1185
imp 4305 83
imp 4302 4306
imp 4307 83
= 7 1185
imp 4309 83
all 4310
imp 4311 83
+ 2042 1
= 4313 1185
imp 4314 83
imp 4312 4315
imp 4316 83
imp 1552 581
imp 4318 83
imp 4317 4319
imp 4308 4320
all 4321
all 4322
= 559 1230
imp 4324 83
all 4325
imp 4326 83
* 1185 111
+ 4328 17
= 4329 1230
imp 4330 83
imp 4327 4331
imp 4332 83
= 7 1230
imp 4334 83
all 4335
imp 4336 83
+ 4074 1
= 4338 1230
imp 4339 83
imp 4337 4340
imp 4341 83
imp 4342 583
imp 4333 4343
all 4344
all 4345
all 4346
v n10
= 565 4348
imp 4349 83
imp 563 4350
imp 4351 83
= 574 4348
imp 4353 83
imp 573 4354
imp 4355 83
imp 4356 583
imp 4352 4357
all 4358
all 4359
all 4360
all 4361
spec 590 373 1020
spec 4362 126 4363
spec 4347 5 4364
spec 4323 111 4365
spec 4298 1 4366
spec 4274 17 4367
mp 4252 4368 1020
mp 4241 4369 1020
mp 4239 1020 1020
intro 4371
intro 4372
mp 4243 4370 4373
intro 4374
dne 4375
intro 4376
mp 563 1020 1020
mp 4232 4378 1020
intro 4379
mp 4241 4377 4380
mp 4239 1020 4381
intro 4382
gen 4383
mp 4234 1020 4384
intro 4385
dne 4386
intro 4387
mp 4235 1020 1020
intro 4389
intro 4390
mp 4237 1020 4391
intro 4392
dne 4393
mp 4235 4388 4394
intro 4395
mp 3636 1020 1020
intro 4397
intro 4398
mp 4237 1020 4399
intro 4400
dne 4401
mp 3636 4396 4402
intro 4403
= 5 126
imp 3870 4405
imp 3875 4238
imp 4407 83
imp 4406 4408
mp 4407 1020 1020
intro 4410
intro 4411
mp 4409 1020 4412
intro 4413
dne 4414
= 0 111
imp 4416 83
= 2 126
imp 4418 83
all 4419
imp 4420 83
imp 3548 219
imp 96 4422
spec 209 0 1020
spec 4423 111 4424
spec 96 111 1020
mp 4421 4425 4426
subst 190 0 111 1020 4195
mp 3870 1020 4428
intro 4429
mp 4417 4427 4430
mp 3875 4415 4431
mp 4238 4404 4432
intro 4433
mp 3907 1020 1020
mp 754 4435 1020
intro 4436
mp 4231 4434 4437
mp 37 1020 4438
intro 4439
gen 4440
mp 756 1020 4441
intro 4442
dne 4443
intro 4444
mp 757 1020 1020
intro 4446
intro 4447
mp 759 1020 4448
intro 4449
dne 4450
mp 757 4445 4451
intro 4452
mp 475 1020 1020
intro 4454
intro 4455
mp 759 1020 4456
intro 4457
dne 4458
mp 475 4453 4459
intro 4460
mp 761 1020 1020
intro 4462
intro 4463
mp 763 1020 4464
intro 4465
dne 4466
= 0 17
imp 4468 83
spec 4423 17 4424
mp 3768 4470 3772
subst 190 0 17 1020 4195
mp 264 1020 4472
intro 4473
mp 4469 4471 4474
mp 270 4467 4475
mp 760 4461 4476
mp 103 1020 4477
intro 4478
mp 266 1020 1020
intro 4480
intro 4481
mp 282 1020 4482
intro 4483
dne 4484
mp 264 4485 1020
subst 709 1 111 4486 2908
mp 752 1020 1020
intro 4488
intro 4489
mp 763 1020 4490
intro 4491
dne 4492
mp 264 4493 1020
subst 580 111 1 4487 4494
mp 103 1020 4495
intro 4496
mp 4229 4479 4497
intro 4498
dne 4499
intro 4500
intro 4501
gen 4502
gen 4503
gen 4504
gen 4505
mp 770 4228 4506
intro 4507
spec 2402 1 1020
subst 290 5 737 1020 2932
= 3255 1
= 3258 1
+ 1 55
= 3261 8
spec 56 1 1020
refl 4513
law 4516
subst 4514 55 1 4515 4517
+ 1 3111
= 3258 4519
refl 3151
law 4521
subst 4520 55 1 4515 4522
subst 4512 4513 737 4518 4523
spec 3152 1 3158
subst 4511 3151 737 4524 4525
= 843 64
subst 4527 707 2744 2758 3444
subst 3364 3150 737 4526 4528
subst 3364 737 5 4510 4529
mp 742 4509 4530
intro 4531
mp 2404 1020 4532
intro 4533
gen 4534
mp 740 1020 4535
intro 4536
dne 4537
intro 4538
mp 746 1020 4539
spec 891 1 1020
subst 3442 719 5 1020 3444
subst 580 719 737 4529 4542
mp 738 4541 4543
intro 4544
mp 893 1020 4545
intro 4546
gen 4547
mp 744 1020 4548
intro 4549
dne 4550
intro 4551
mp 747 4540 4552
intro 4553
gen 4554
mp 751 4508 4555
intro 4556
imp 980 83
all 4558
imp 4559 83
spec 213 1 1020
spec 212 51 4561
spec 705 1 1020
spec 704 51 4563
mp 728 1020 1020
intro 4565
intro 4566
mp 730 1020 4567
intro 4568
dne 4569
spec 225 51 1020
mp 714 4570 4571
mp 718 1020 1020
intro 4573
intro 4574
mp 726 4572 4575
intro 4576
dne 4577
mp 718 4564 4578
mp 4560 4562 4579
spec 4423 1 4424
spec 96 1 1020
mp 96 4581 4582
subst 190 0 1 1020 4195
mp 190 1020 4584
intro 4585
mp 3548 4583 4586
mp 219 4580 4587
intro 4588
intro 4589
gen 4590
gen 4591
mp 736 4557 4592
intro 4593
+ 965 1
= 4595 936
imp 4596 83
all 4597
imp 4598 83
= 2109 18
imp 4600 83
all 4601
imp 4602 83
= 127 17
imp 4604 83
all 4605
imp 4606 83
imp 4603 4607
all 4608
spec 165 5 1020
spec 4609 1 4610
spec 163 51 4611
= 168 936
imp 4613 83
all 4614
imp 4615 83
= 4595 167
imp 4617 83
all 4618
imp 4619 83
+ 968 1
= 4621 227
imp 4622 83
all 4623
imp 4624 83
= 4621 5
imp 4626 83
all 4627
imp 4628 83
imp 3327 4629
imp 4625 4630
+ 986 1
= 4632 17
imp 4633 83
all 4634
imp 4635 83
= 4632 5
imp 4637 83
all 4638
imp 4639 83
imp 107 4640
imp 4636 4641
all 4642
spec 124 936 1020
spec 4643 6 4644
spec 4631 3252 4645
= 936 6
imp 3169 4629
spec 109 936 1020
spec 4648 6 4649
= 1 167
refl 6
law 4652
subst 4651 6 3065 3186 4653
subst 3169 3065 6 4654 3168
mp 4647 4650 4655
mp 4620 4646 4656
= 7 936
imp 4658 83
all 4659
imp 4660 83
= 559 167
imp 4662 83
all 4663
imp 4664 83
imp 185 3327
imp 4665 4666
= 538 17
imp 4668 83
all 4669
imp 4670 83
imp 107 3756
imp 4671 4672
all 4673
spec 124 6 1020
spec 4674 192 4675
spec 4667 3252 4676
mp 172 4677 1020
= 192 3252
= 6 1
imp 4680 185
spec 109 192 1020
spec 4681 3252 4682
= 1 936
spec 15 1 1020
spec 14 51 4685
refl 3252
law 4687
subst 4684 3252 215 4686 4688
= 936 1
s 2765
= 3171 192
add0 1
law 4693
refl 4691
law 4695
subst 4692 2765 1 4694 4696
addS 1 0
law 4698
subst 4690 4691 192 4697 4699
subst 4684 3252 192 4700 4688
subst 4680 3252 215 4686 4701
subst 4680 215 3252 4689 4702
mp 4679 4683 4703
mp 4661 4678 4704
mp 4616 4657 4705
mp 4599 4612 4706
intro 4707
gen 4708
gen 4709
mp 706 4594 4710
intro 4711
imp 644 83
+ 126 2042
+ 17 2044
= 4714 4715
imp 4716 83
all 4717
imp 4718 83
imp 4719 83
all 4720
imp 4721 83
= 559 680
imp 4723 83
all 4724
imp 4725 83
imp 4004 580
imp 4726 4727
imp 4722 4728
+ 111 4074
+ 17 4076
= 4730 4731
imp 4732 83
all 4733
imp 4734 83
imp 4735 83
all 4736
imp 4737 83
imp 4061 103
imp 4044 4739
imp 4738 4740
all 4741
spec 480 126 1020
spec 4742 5 4743
spec 4729 1 4744
= 682 3679
imp 4746 83
all 4747
imp 4748 83
imp 4749 83
all 4750
imp 4751 83
+ 373 683
= 3678 4753
imp 4754 83
all 4755
imp 4756 83
imp 4757 83
all 4758
imp 4759 83
+ 680 2044
= 4714 4761
imp 4762 83
all 4763
imp 4764 83
imp 4765 83
all 4766
imp 4767 83
= 2283 4715
imp 4769 83
all 4770
imp 4771 83
imp 4772 83
all 4773
imp 4774 83
imp 4775 4722
imp 4768 4776
+ 111 4076
= 4075 4778
imp 4779 83
all 4780
imp 4781 83
imp 4782 83
all 4783
imp 4784 83
= 4075 4731
imp 4786 83
all 4787
imp 4788 83
imp 4789 83
all 4790
imp 4791 83
imp 4738 4792
imp 4785 4793
all 4794
* 1230 5
+ 126 4796
* 1230 1
+ 111 4798
= 4797 4799
imp 4800 83
all 4801
imp 4802 83
imp 4803 83
all 4804
imp 4805 83
+ 111 4796
+ 17 4798
= 4807 4808
imp 4809 83
all 4810
imp 4811 83
imp 4812 83
all 4813
imp 4814 83
= 4797 4808
imp 4816 83
all 4817
imp 4818 83
imp 4819 83
all 4820
imp 4821 83
imp 4815 4822
imp 4806 4823
all 4824
all 4825
spec 502 126 1020
spec 4826 5 4827
spec 4795 111 4828
spec 4777 1 4829
imp 3978 1364
= 4005 373
imp 4832 83
all 4833
imp 4834 83
imp 4835 83
imp 4004 4836
imp 4837 83
imp 3983 4838
imp 4839 83
imp 4831 4840
imp 4841 83
+ 17 2042
= 4843 4761
imp 4844 83
all 4845
imp 4846 83
imp 4847 83
all 4848
imp 4849 83
imp 4842 4850
spec 3731 126 3732
spec 4851 5 4852
mp 666 4853 1020
mp 4760 4830 4854
+ 373 2042
= 4856 4715
imp 4857 83
all 4858
imp 4859 83
imp 4860 83
all 4861
imp 4862 83
imp 4863 4775
imp 2291 4864
+ 1078 4074
= 4866 4778
imp 4867 83
all 4868
imp 4869 83
imp 4870 83
all 4871
imp 4872 83
= 4866 4731
imp 4874 83
all 4875
imp 4876 83
imp 4877 83
all 4878
imp 4879 83
imp 4738 4880
imp 4873 4881
all 4882
spec 4826 111 4827
spec 4883 17 4884
spec 4865 1 4885
mp 691 4886 1020
+ 17 681
= 4888 684
imp 4889 83
all 4890
imp 4891 83
imp 4892 83
all 4893
imp 4894 83
+ 111 2042
= 4896 4715
imp 4897 83
all 4898
imp 4899 83
imp 4900 83
all 4901
imp 4902 83
+ 111 2044
= 4843 4904
imp 4905 83
all 4906
imp 4907 83
imp 4908 83
all 4909
imp 4910 83
imp 4903 4911
+ 17 4074
= 4913 4778
imp 4914 83
all 4915
imp 4916 83
imp 4917 83
all 4918
imp 4919 83
imp 4738 4920
all 4921
spec 422 126 1020
spec 4922 1 4923
spec 4912 17 4924
imp 3978 265
= 4005 126
imp 4927 83
all 4928
imp 4929 83
imp 4930 83
imp 4004 4931
imp 4932 83
imp 3983 4933
imp 4934 83
imp 4926 4935
imp 4936 83
= 4843 2284
imp 4938 83
all 4939
imp 4940 83
imp 4941 83
all 4942
imp 4943 83
imp 4937 4944
spec 2531 126 2532
spec 4945 1 4946
mp 679 4947 1020
mp 4895 4925 4948
mp 3693 4887 4949
mp 4752 4855 4950
mp 3686 4745 4951
mp 663 1020 1020
intro 4953
intro 4954
mp 665 1020 4955
intro 4956
dne 4957
= 0 126
imp 4959 83
= 2 373
imp 4961 83
all 4962
imp 4963 83
spec 4423 126 4424
spec 96 126 1020
mp 4964 4965 4966
subst 190 0 126 1020 4195
mp 644 1020 4968
intro 4969
mp 4960 4967 4970
mp 650 4958 4971
mp 654 1020 1020
intro 4973
intro 4974
mp 661 4972 4975
intro 4976
dne 4977
mp 654 4952 4978
mp 676 1020 1020
intro 4980
intro 4981
mp 678 1020 4982
intro 4983
dne 4984
mp 650 4985 4971
mp 573 1020 1020
intro 4987
intro 4988
mp 674 4986 4989
intro 4990
dne 4991
mp 573 4979 4992
mp 103 1020 4993
intro 4994
mp 667 1020 1020
intro 4996
intro 4997
mp 678 1020 4998
intro 4999
dne 5000
mp 644 5001 1020
subst 709 1 17 5002 2908
+ 373 627
+ 126 48
= 5004 5005
imp 5006 83
all 5007
imp 5008 83
imp 5009 83
all 5010
imp 5011 83
imp 5012 4239
imp 4239 5012
imp 5014 83
imp 5013 5015
+ 680 627
= 5017 629
imp 5018 83
all 5019
imp 5020 83
imp 5021 83
all 5022
imp 5023 83
imp 5024 4269
imp 4269 5024
imp 5026 83
imp 5025 5027
imp 5028 83
spec 642 111 1020
spec 5029 17 5030
mp 5013 1020 1020
intro 5032
intro 5033
mp 5016 5031 5034
intro 5035
dne 5036
+ 680 69
+ 373 70
= 5038 5039
imp 5040 83
all 5041
imp 5042 83
imp 5043 83
all 5044
imp 5045 83
subst 5046 126 0 1020 1020
mp 5012 5037 5047
subst 4269 17 1 5003 5048
mp 646 1020 1020
intro 5050
intro 5051
mp 665 1020 5052
intro 5053
dne 5054
mp 644 5055 1020
subst 580 111 1 5049 5056
mp 103 1020 5057
intro 5058
mp 4713 4995 5059
intro 5060
dne 5061
intro 5062
mp 692 1020 5063
= 3678 684
imp 5065 83
all 5066
imp 5067 83
imp 5068 83
all 5069
imp 5070 83
= 682 3670
imp 5072 83
all 5073
imp 5074 83
imp 5075 83
all 5076
imp 5077 83
= 2283 4018
imp 5079 83
all 5080
imp 5081 83
imp 5082 83
all 5083
imp 5084 83
imp 4722 4775
imp 5085 5086
spec 4883 5 4884
spec 5087 17 5088
= 4843 4018
imp 5090 83
all 5091
imp 5092 83
imp 5093 83
all 5094
imp 5095 83
imp 4722 5096
spec 4922 5 4923
spec 5097 111 5098
mp 4760 5099 4854
mp 5078 5089 5100
subst 290 5 1 1020 2932
subst 4944 1 5 5102 4948
mp 5071 5101 5103
intro 5104
mp 693 5064 5105
intro 5106
intro 5107
intro 5108
gen 5109
gen 5110
gen 5111
gen 5112
gen 5113
mp 703 4712 5114
intro 5115
* 0 17
+ 126 5117
= 5118 1
= 628 1
add0 17
law 5121
= 628 112
spec 49 1 1020
refl 629
law 5125
subst 5123 48 0 5124 5126
subst 5120 3172 17 5122 5127
subst 5119 629 17 5128 1020
= 1 5118
+ 111 0
add0 111
law 5132
= 5118 127
spec 49 5 1020
refl 628
law 5136
subst 5134 627 0 5135 5137
subst 5119 5131 111 5133 5138
subst 5130 628 111 5139 5137
subst 4269 628 17 5129 5140
mp 4239 1020 5141
intro 5142
gen 5143
mp 632 1020 5144
intro 5145
dne 5146
mp 37 1020 5147
intro 5148
gen 5149
mp 635 1020 5150
intro 5151
dne 5152
intro 5153
mp 637 1020 5154
+ 126 627
= 5156 629
imp 5157 83
all 5158
imp 5159 83
imp 5160 83
all 5161
imp 5162 83
+ 17 627
= 5164 629
imp 5165 83
all 5166
imp 5167 83
imp 5168 83
all 5169
imp 5170 83
spec 625 0 1020
spec 5171 5 5172
subst 5163 5 1 1020 5173
intro 5174
mp 638 5155 5175
intro 5176
gen 5177
gen 5178
mp 643 5116 5179
intro 5180
+ 5 4203
+ 5 70
= 5182 5183
imp 5184 83
all 5185
imp 5186 83
spec 622 0 1020
+ 1 4199
= 5189 5189
spec 5185 0 1020
refl 5189
law 5192
mp 5190 5191 5193
intro 5194
mp 5187 5188 5195
intro 5196
gen 5197
gen 5198
mp 626 5181 5199
intro 5200
+ 147 1
= 5202 126
imp 5203 83
imp 508 5204
imp 5205 83
imp 5206 83
all 5207
imp 5208 83
imp 270 5209
imp 5210 83
imp 3851 5211
imp 5212 83
imp 5213 83
all 5214
imp 2895 83
imp 249 5216
imp 5217 83
imp 5218 83
all 5219
imp 5220 83
imp 295 5221
imp 5222 83
imp 527 5223
imp 5224 83
imp 5225 83
all 5226
imp 5227 83
spec 535 17 1020
spec 5228 5 5229
= 401 3834
imp 5231 83
all 5232
imp 5233 83
imp 5234 83
all 5235
imp 5236 83
spec 5235 1 1020
+ 111 4203
= 5183 5239
spec 607 0 1020
= 360 1
+ 147 17
= 5243 1
* 111 0
+ 126 5245
= 1 5246
= 5246 1
= 5246 127
mul0 17
law 5250
refl 5239
law 5252
subst 5249 4203 0 5251 5253
subst 5248 5131 111 5133 5254
subst 5247 5239 111 5255 5253
= 146 373
imp 5257 83
imp 573 5258
imp 5259 83
imp 5260 83
all 5261
imp 5262 83
imp 3875 5263
imp 5264 83
imp 4171 5265
imp 5266 83
imp 3870 1364
= 3876 373
imp 5269 83
all 5270
imp 5271 83
imp 5272 83
imp 508 5273
imp 5274 83
imp 3875 5275
imp 5276 83
imp 5268 5277
imp 5278 83
imp 5279 5203
imp 5267 5280
imp 644 289
+ 4258 1
= 5283 680
imp 5284 83
imp 4004 5285
imp 5286 83
imp 5287 83
all 5288
imp 5289 83
imp 650 5290
imp 5291 83
imp 5282 5292
imp 5293 83
imp 644 1379
= 668 680
imp 5296 83
all 5297
imp 5298 83
imp 5299 83
imp 573 5300
imp 5301 83
imp 650 5302
imp 5303 83
imp 5295 5304
imp 5305 83
imp 5306 575
imp 5294 5307
all 5308
= 510 1078
imp 5310 83
imp 508 5311
imp 5312 83
imp 5313 83
all 5314
imp 5315 83
imp 270 5316
imp 5317 83
imp 504 5318
imp 5319 83
imp 264 1483
= 272 1078
imp 5322 83
all 5323
imp 5324 83
imp 5325 83
imp 249 5326
imp 5327 83
imp 270 5328
imp 5329 83
imp 5321 5330
imp 5331 83
= 250 680
imp 5332 5333
imp 5320 5334
all 5335
all 5336
spec 603 111 1020
spec 5337 17 5338
spec 5309 1 5339
spec 5281 5 5340
mp 5213 5341 1020
mp 764 5342 1020
subst 5244 111 5239 5256 5343
+ 3274 5
= 1 5243
= 5243 42
* 1 111
= 271 5348
spec 66 17 1020
spec 5349 1 5350
refl 300
law 5352
subst 5347 70 3274 5351 5353
subst 5346 300 5345 5354 5353
+ 5 3274
spec 3166 3274 3167
= 360 25
refl 5183
law 5359
subst 5358 70 3274 5351 5360
subst 5242 5356 5345 5357 5361
subst 5242 5345 300 5355 5362
subst 5242 300 5239 5344 5363
mp 5240 5241 5364
intro 5365
mp 609 5238 5366
intro 5367
mp 5237 1020 5368
intro 5369
gen 5370
mp 5215 5230 5371
intro 5372
dne 5373
intro 5374
gen 5375
gen 5376
gen 5377
mp 616 5201 5378
intro 5379
imp 3870 264
+ 564 1
= 5382 373
imp 5383 83
imp 573 5384
imp 5385 83
imp 5386 83
all 5387
imp 5388 83
imp 3875 5389
imp 5390 83
imp 5381 5391
imp 5392 83
imp 5279 514
imp 5393 5394
imp 3875 5395
imp 5306 578
imp 5294 5397
imp 650 5398
all 5399
imp 5333 83
imp 249 5401
imp 5402 83
imp 5332 5403
imp 5320 5404
imp 270 5405
all 5406
all 5407
spec 597 111 1020
spec 5408 17 5409
spec 5400 5 5410
spec 5396 1 5411
mp 270 5412 4475
mp 521 5413 1020
mp 283 5414 1020
mp 251 1020 1020
intro 5416
intro 5417
mp 253 5415 5418
intro 5419
dne 5420
mp 251 1020 5421
intro 5422
+ 509 5
= 5424 1
spec 3 1 1020
= 5424 13
= 509 1
= 509 3274
refl 69
law 5430
subst 5429 17 0 1020 5431
subst 5428 627 0 5135 5432
refl 250
law 5434
subst 5427 69 0 5433 5435
subst 5425 2 1 5426 5436
subst 5425 1 111 4486 5437
mp 251 1020 5438
intro 5439
mp 4229 5423 5440
intro 5441
dne 5442
intro 5443
intro 5444
gen 5445
gen 5446
gen 5447
gen 5448
mp 604 5380 5449
intro 5450
mp 518 1020 1020
intro 5452
intro 5453
mp 520 1020 5454
intro 5455
dne 5456
mp 270 5457 1020
= 5424 126
imp 5459 83
imp 3636 5460
imp 5461 83
* 373 126
+ 5463 1
= 5464 680
imp 5465 83
imp 4004 5466
imp 5467 83
= 111 1
imp 947 83
imp 5469 5470
+ 564 5
= 5472 373
imp 5473 83
imp 654 5474
imp 5475 83
+ 5463 17
= 5477 680
imp 5478 83
imp 4726 5479
imp 5480 83
imp 4268 4319
imp 5481 5482
= 538 1078
imp 5484 83
all 5485
imp 5486 83
* 680 373
+ 5488 111
= 5489 1078
imp 5490 83
imp 5487 5491
imp 5492 83
= 373 5
imp 5469 83
imp 5494 5495
imp 5496 83
imp 4291 5497
imp 5493 5498
all 5499
* 1078 680
+ 5501 17
= 5502 1185
imp 5503 83
imp 4302 5504
imp 5505 83
= 680 5
imp 5507 581
imp 5508 83
imp 4317 5509
imp 5506 5510
all 5511
all 5512
spec 4347 111 4364
spec 5513 5 5514
spec 5500 1 5515
spec 5483 17 5516
mp 5476 5517 1020
mp 4241 5518 1020
mp 947 1020 1020
intro 5520
intro 5521
mp 5471 5519 5522
intro 5523
dne 5524
subst 5468 5 17 5525 1020
intro 5526
mp 4241 5527 4380
mp 569 1020 5528
intro 5529
gen 5530
mp 4234 1020 5531
intro 5532
dne 5533
intro 5534
mp 4235 5535 4394
intro 5536
mp 3636 5537 4402
intro 5538
mp 3875 4415 1020
mp 4238 5539 5540
intro 5541
mp 511 1020 1020
intro 5543
intro 5544
mp 513 1020 5545
intro 5546
dne 5547
mp 511 5542 5548
intro 5549
mp 508 1020 1020
intro 5551
intro 5552
mp 513 1020 5553
intro 5554
dne 5555
mp 508 5550 5556
intro 5557
mp 514 5558 1020
mp 5462 1020 5559
intro 5560
gen 5561
mp 516 5458 5562
intro 5563
dne 5564
intro 5565
intro 5566
intro 5567
gen 5568
gen 5569
gen 5570
gen 5571
mp 598 5451 5572
intro 5573
= 373 192
imp 5575 83
all 5576
spec 220 126 1020
spec 3758 126 3763
mp 3748 5579 3773
intro 4378
intro 5581
mp 568 1020 5582
intro 5583
dne 5584
mp 563 5580 5585
mp 650 5578 5586
= 126 17
imp 579 83
imp 5588 5589
imp 5590 83
= 538 6
imp 5592 83
all 5593
imp 5594 83
* 192 126
+ 5596 111
= 5597 680
imp 5598 83
imp 5595 5599
imp 5600 83
* 192 17
+ 5602 5
= 5603 680
imp 5604 83
imp 172 5605
imp 5606 83
= 112 373
imp 5608 83
all 5609
imp 5610 83
= 2189 111
imp 5612 83
all 5613
imp 5614 83
+ 680 1
= 5616 5
imp 5617 83
all 5618
imp 5619 83
= 8 680
imp 5621 83
all 5622
imp 5623 83
imp 5624 4292
imp 5620 5625
spec 213 126 1020
spec 5626 17 5627
* 6 111
+ 5629 17
= 5630 1078
+ 58 126
= 5632 1078
= 8 126
imp 5634 83
all 5635
imp 5636 83
imp 5633 5637
imp 5631 5638
imp 4665 5639
= 538 227
imp 5641 83
all 5642
imp 5643 83
* 167 5
+ 5645 111
= 5646 1185
* 167 1
+ 5648 373
= 5649 1185
imp 5650 203
imp 5647 5651
imp 5644 5652
all 5653
= 4253 537
imp 5655 83
all 5656
imp 5657 83
* 227 5
+ 5659 126
= 5660 1230
+ 232 17
= 5662 1230
imp 5663 203
imp 5661 5664
imp 5658 5665
all 5666
all 5667
= 545 4348
= 548 4348
imp 5670 203
imp 5669 5671
imp 543 5672
all 5673
all 5674
all 5675
v n11
= 545 5677
= 548 5677
imp 5679 203
imp 5678 5680
imp 543 5681
all 5682
all 5683
all 5684
all 5685
spec 557 680 1020
spec 5686 1 5687
spec 5676 5 5688
spec 5668 111 5689
spec 5654 17 5690
spec 5640 126 5691
mp 172 5692 1020
mp 5604 5693 1020
mp 5598 5694 1020
mp 5615 5628 5695
= 4253 167
imp 5697 83
all 5698
imp 5699 83
* 6 373
+ 5701 126
= 5702 1078
+ 58 17
= 5704 1078
imp 5705 5624
imp 5703 5706
imp 5700 5707
= 4276 227
imp 5709 83
all 5710
imp 5711 83
+ 5645 373
= 5713 1185
+ 5648 111
= 5715 1185
imp 5716 203
imp 5714 5717
imp 5712 5718
all 5719
s 1078
+ 5721 1
= 5722 537
imp 5723 83
all 5724
imp 5725 83
+ 5659 680
= 5727 1230
imp 5728 5664
imp 5726 5729
all 5730
all 5731
spec 5676 111 5688
spec 5732 5 5733
spec 5720 126 5734
spec 5708 17 5735
mp 5595 5736 1020
mp 5598 5737 1020
mp 5604 5738 1020
mp 5611 5696 5739
mp 5588 1020 5740
+ 5596 5
= 5597 5742
= 2098 42
imp 5744 5588
= 2190 13
imp 5746 5494
all 5747
spec 46 111 1020
spec 5748 5 5749
spec 5745 5596 5750
= 5702 1
= 1078 1
= 5630 5704
refl 126
law 5755
subst 1379 126 17 5740 5756
refl 5603
law 5758
subst 5754 17 126 5757 5759
= 1 5630
subst 5761 5603 680 1020 5759
subst 5753 5603 5742 5760 5762
subst 5752 680 5742 5763 1020
mp 5743 5751 5764
mp 579 5741 5765
intro 5766
intro 5767
mp 5604 1020 1020
intro 5769
intro 5770
mp 5606 1020 5771
intro 5772
dne 5773
mp 5604 5768 5774
intro 5775
mp 172 1020 1020
intro 5777
intro 5778
mp 5606 1020 5779
intro 5780
dne 5781
mp 172 5776 5782
intro 5783
+ 5348 17
= 5785 1078
imp 5786 83
imp 3327 5787
imp 5788 83
subst 5789 373 192 1020 1020
mp 5607 5784 5790
intro 5791
mp 5598 1020 1020
intro 5793
intro 5794
mp 5600 1020 5795
intro 5796
dne 5797
mp 5598 5792 5798
intro 5799
mp 5595 1020 1020
intro 5801
intro 5802
mp 5600 1020 5803
intro 5804
dne 5805
mp 5595 5800 5806
intro 5807
= 4253 5
imp 5809 83
all 5810
imp 5811 83
+ 2070 126
= 5813 1078
imp 5814 83
imp 5812 5815
imp 5816 83
subst 5817 373 192 1020 1020
mp 5601 5808 5818
mp 5591 1020 5819
intro 5820
gen 5821
mp 5577 5587 5822
intro 5823
dne 5824
intro 5825
intro 5826
gen 5827
gen 5828
gen 5829
gen 5830
gen 5831
gen 5832
mp 591 5574 5833
intro 5834
* 539 17
+ 5836 126
s 5837
+ 5838 1
= 5839 5837
imp 5840 83
all 5841
imp 5842 83
spec 180 545 1020
* 539 5
+ 5845 111
+ 5846 1
= 5847 5837
imp 5848 83
all 5849
imp 5850 83
= 5839 5846
imp 5852 83
all 5853
imp 5854 83
* 4275 111
+ 5856 373
s 5857
+ 5858 1
* 4275 17
+ 5860 126
= 5859 5861
imp 5862 83
all 5863
imp 5864 83
+ 5861 1
= 5866 5
imp 5867 83
all 5868
imp 5869 83
= 5859 5
imp 5871 83
all 5872
imp 5873 83
imp 5870 5874
imp 5865 5875
* 5721 126
+ 5877 680
s 5878
+ 5879 1
= 5880 17
imp 5881 83
all 5882
imp 5883 83
= 5880 5
imp 5885 83
all 5886
imp 5887 83
imp 107 5888
imp 5884 5889
all 5890
s 545
spec 124 5892 1020
spec 5891 548 5893
spec 5876 545 5894
+ 5836 539
+ 5896 1
= 5897 5846
imp 5898 83
all 5899
imp 5900 83
= 5839 5896
imp 5902 83
all 5903
imp 5904 83
+ 5856 4275
= 5859 5906
imp 5907 83
all 5908
imp 5909 83
+ 5906 1
= 5911 5
imp 5912 83
all 5913
imp 5914 83
imp 5915 5874
imp 5910 5916
+ 544 537
spec 5891 5918 5893
spec 5917 548 5919
+ 5836 537
+ 5921 1
= 5922 5896
imp 5923 83
all 5924
imp 5925 83
= 5839 5921
imp 5927 83
all 5928
imp 5929 83
+ 5856 539
= 5859 5931
imp 5932 83
all 5933
imp 5934 83
+ 5931 1
= 5936 5
imp 5937 83
all 5938
imp 5939 83
imp 5940 5874
imp 5935 5941
+ 544 227
spec 5891 5943 5893
spec 5942 5918 5944
= 5892 5943
= 5838 1
imp 5947 5874
spec 109 5892 1020
spec 5948 5943 5949
= 1 5921
addS 544 111
law 5952
refl 5943
law 5954
subst 5951 5943 5892 5953 5955
mp 5946 5950 5956
mp 5930 5945 5957
+ 5836 1
= 5959 5836
imp 5960 83
all 5961
imp 5962 83
+ 5856 1
= 5964 5856
imp 5965 83
all 5966
imp 5967 83
+ 5856 5
= 5936 5969
imp 5970 83
all 5971
imp 5972 83
imp 5812 5973
imp 5968 5974
+ 5877 1
= 5976 5877
imp 5977 83
all 5978
imp 5979 83
+ 5877 17
+ 5981 1
+ 5877 5
= 5982 5983
imp 5984 83
all 5985
imp 5986 83
imp 107 5987
imp 5980 5988
all 5989
s 1185
* 5991 373
+ 5992 1
= 5993 111
imp 5994 83
all 5995
imp 5996 83
+ 5992 17
+ 5998 1
= 5999 134
imp 6000 83
all 6001
imp 6002 83
imp 107 6003
imp 5997 6004
all 6005
all 6006
spec 143 544 1020
spec 6007 544 6008
spec 5990 227 6009
spec 5975 537 6010
spec 91 544 1020
mp 5963 6011 6012
mp 543 6013 1020
mp 5926 5958 6014
mp 5905 5920 6015
+ 5845 1
= 6017 5846
imp 6018 83
all 6019
imp 6020 83
= 5897 5845
imp 6022 83
all 6023
imp 6024 83
= 5911 5860
imp 6026 83
all 6027
imp 6028 83
+ 5860 1
= 6030 5
imp 6031 83
all 6032
imp 6033 83
imp 6034 5915
imp 6029 6035
+ 5877 5721
+ 6037 1
= 6038 17
imp 6039 83
all 6040
imp 6041 83
= 6038 5
imp 6043 83
all 6044
imp 6045 83
imp 107 6046
imp 6042 6047
all 6048
spec 124 5918 1020
spec 6049 547 6050
spec 6036 548 6051
* 539 167
+ 6053 1
= 6054 5845
imp 6055 83
all 6056
imp 6057 83
= 5897 6053
imp 6059 83
all 6060
imp 6061 83
* 4275 227
= 5911 6063
imp 6064 83
all 6065
imp 6066 83
+ 6063 1
= 6068 5
imp 6069 83
all 6070
imp 6071 83
imp 6072 5915
imp 6067 6073
* 537 6
spec 6049 6075 6050
spec 6074 547 6076
= 5918 6075
= 5896 1
imp 6079 5915
spec 109 5918 1020
spec 6080 6075 6081
= 1 6053
mulS 537 5
law 6084
refl 6075
law 6086
subst 6083 6075 5918 6085 6087
mp 6078 6082 6088
mp 6062 6077 6089
= 4253 539
imp 6091 83
all 6092
imp 6093 83
= 4276 4275
imp 6095 83
all 6096
imp 6097 83
* 4275 5
= 6068 6099
imp 6100 83
all 6101
imp 6102 83
imp 3327 6103
imp 6098 6104
= 5722 5721
imp 6106 83
all 6107
imp 6108 83
* 5721 17
+ 6110 1
* 5721 5
= 6111 6112
imp 6113 83
all 6114
imp 6115 83
imp 107 6116
imp 6109 6117
all 6118
+ 5991 1
= 6120 111
imp 6121 83
all 6122
imp 6123 83
* 5991 17
+ 6125 1
= 6126 147
imp 6127 83
all 6128
imp 6129 83
imp 107 6130
imp 6124 6131
all 6132
all 6133
spec 156 537 1020
spec 6134 537 6135
spec 6119 6 6136
spec 6105 1 6137
spec 91 537 1020
mp 6094 6138 6139
mp 185 6140 1020
mp 6058 6090 6141
mp 6025 6052 6142
= 548 548
spec 6019 17 1020
refl 548
law 6146
mp 6144 6145 6147
intro 6148
mp 6021 6143 6149
mp 5901 6016 6150
mp 5855 5895 6151
= 548 545
= 5846 1
imp 6154 5870
spec 109 548 1020
spec 6155 545 6156
= 1 5837
refl 545
law 6159
subst 6158 545 373 1020 6160
subst 6154 373 545 6161 1020
mp 6153 6157 6162
mp 5851 6152 6163
mp 5843 5844 6164
intro 6165
mp 185 6166 3361
intro 6167
dne 6168
intro 6169
intro 6170
intro 6171
gen 6172
gen 6173
gen 6174
gen 6175
gen 6176
gen 6177
mp 558 5835 6178
intro 6179
= 250 126
imp 6181 83
imp 249 6182
imp 6183 83
imp 6184 83
all 6185
imp 6186 83
imp 6187 83
all 6188
imp 6189 83
imp 219 6190
spec 262 5 1020
spec 6191 1 6192
mp 219 6193 4587
imp 5215 83
imp 578 83
all 6196
imp 6197 83
imp 3875 6198
imp 6199 83
imp 3871 6200
imp 6201 83
imp 6202 83
all 6203
imp 6204 83
spec 6203 5 1020
imp 514 5393
imp 578 5294
all 6208
imp 5403 5320
all 6210
all 6211
spec 525 111 1020
spec 6212 17 6213
spec 6209 5 6214
spec 6207 1 6215
mp 254 6216 1020
mp 521 6206 6217
intro 6218
mp 6205 1020 6219
intro 6220
gen 6221
mp 256 1020 6222
intro 6223
dne 6224
mp 6195 1020 6225
intro 6226
gen 6227
mp 259 6194 6228
intro 6229
dne 6230
mp 534 1020 6231
intro 6232
imp 190 4144
+ 4199 1
= 6235 17
imp 6236 83
imp 299 6237
imp 6238 83
imp 6239 83
all 6240
imp 6241 83
imp 219 6242
imp 6243 83
imp 6234 6244
imp 6245 83
spec 532 0 1020
mp 6234 1020 4196
spec 3549 1 3550
mp 219 6249 1020
subst 709 1 0 1020 2908
mp 3547 6250 6251
intro 6252
dne 6253
intro 6254
mp 6243 6248 6255
intro 6256
mp 6246 6247 6257
intro 6258
mp 534 1020 6259
intro 6260
mp 191 6233 6261
intro 6262
dne 6263
gen 6264
gen 6265
mp 536 6180 6266
intro 6267
spec 3549 17 3550
= 215 167
imp 6270 83
all 6271
imp 6272 83
imp 185 219
imp 6273 6274
spec 3761 192 3762
spec 6275 17 6276
spec 3769 1 3770
mp 96 6278 4582
mp 225 6277 6279
mp 249 1020 1020
intro 6281
intro 6282
mp 253 1020 6283
intro 6284
dne 6285
mp 249 6280 6286
mp 270 6269 6287
refl 17
law 6289
subst 265 17 0 1020 6290
mp 4468 6288 6291
intro 6292
dne 6293
intro 6294
mp 504 1020 6295
spec 515 1 1020
mp 254 6297 1020
intro 6298
intro 6299
mp 518 6296 6300
intro 6301
intro 6302
gen 6303
gen 6304
gen 6305
gen 6306
mp 526 6268 6307
intro 6308
= 4856 4018
imp 6310 83
all 6311
imp 6312 83
imp 6313 83
all 6314
+ 373 4076
= 4866 6316
imp 6317 83
all 6318
imp 6319 83
imp 6320 83
all 6321
imp 6322 83
+ 1185 4796
+ 680 4798
= 6324 6325
imp 6326 83
all 6327
imp 6328 83
imp 6329 83
all 6330
imp 6331 83
* 1185 132
+ 1078 6333
= 6334 6316
imp 6335 83
all 6336
imp 6337 83
spec 6330 134 1020
* 1078 134
+ 680 6340
* 1078 25
+ 126 6342
= 6341 6343
spec 6336 25 1020
= 6334 1
+ 2307 2042
* 1185 126
+ 1078 6348
* 1185 17
+ 6349 6350
= 6351 1
* 1078 17
+ 373 6353
+ 6354 2042
+ 680 4328
+ 6356 6350
= 6357 1
+ 4856 6353
+ 680 6350
+ 6360 4328
= 6361 1
+ 4018 6353
+ 4075 4328
= 6364 1
* 1 1078
+ 2148 126
+ 6366 6367
* 1185 134
+ 373 6369
= 1 6370
= 6370 1
+ 6366 2148
+ 126 6373
* 5 1185
* 111 1185
+ 6375 6376
+ 373 6377
= 6378 1
+ 126 2148
+ 6366 6380
+ 373 6376
+ 6375 6382
+ 6375 1
= 6383 6384
spec 2191 2148 2192
refl 6381
law 6387
subst 6385 6380 6367 6386 6388
+ 373 6384
+ 6375 2189
= 6390 6391
+ 680 8
+ 5 5616
= 6393 6394
all 6395
spec 34 126 1020
spec 6396 6366 6397
spec 6392 2148 6398
subst 6379 6381 6368 6389 6399
= 6370 2189
= 6369 1
* 1078 42
* 1185 462
= 6404 1
+ 2044 6353
+ 4074 4328
= 6407 1
+ 6366 6353
+ 6375 4328
= 6410 6384
* 1 1185
= 4076 6412
spec 66 1078 1020
spec 6413 17 6414
refl 6409
law 6416
subst 6411 6353 2148 6415 6417
+ 1 4328
= 6407 6419
spec 6413 1 6414
refl 6406
law 6422
subst 6420 2044 6366 6421 6423
subst 6408 6409 6373 6418 6424
* 1185 8
+ 4074 4076
= 6426 6427
* 1230 8
+ 4796 4798
= 6429 6430
all 6431
spec 74 1078 1020
spec 6432 1 6433
spec 6428 17 6434
subst 6405 6406 6373 6425 6435
= 6369 4076
= 112 2158
spec 15 17 1020
spec 6438 1 6439
refl 6342
law 6441
subst 6437 25 42 6440 6442
subst 6402 6403 6373 6436 6443
refl 6343
law 6445
subst 6401 6342 6373 6444 6446
subst 6372 6374 6368 6400 6447
subst 6371 6343 6368 6448 6446
+ 6366 126
+ 6450 2148
+ 6375 373
+ 6452 6376
= 6453 1
+ 6452 1
= 6455 6391
* 17 1230
+ 6457 5
+ 6458 1
+ 6457 8
= 6459 6460
all 6461
spec 23 6366 1020
spec 6462 126 6463
spec 6456 2148 6464
subst 6454 6381 6368 6389 6465
+ 6450 6353
+ 6452 4328
= 6468 6455
refl 6467
law 6470
subst 6469 6353 2148 6415 6471
= 6364 6419
= 4075 1
+ 126 6366
spec 2191 6366 2192
= 4075 2189
refl 4018
law 6478
subst 6477 2044 6366 6421 6479
subst 6474 6475 6450 6476 6480
refl 6363
law 6482
subst 6473 4018 6450 6481 6483
subst 6365 6467 6451 6472 6484
subst 6365 6451 6368 6466 6485
subst 6365 6368 6343 6449 6486
= 6361 6419
refl 6359
law 6489
subst 6488 4856 4018 1020 6490
subst 6362 6363 6343 6487 6491
* 5 1078
+ 2148 373
+ 6493 6494
= 1 6361
+ 6493 373
+ 6497 2148
* 17 1185
+ 6499 680
+ 6500 6376
= 6501 1
+ 373 2148
+ 6493 6503
+ 680 6376
+ 6499 6505
+ 6499 1
= 6506 6507
+ 1 680
= 5616 6509
spec 15 373 1020
spec 6510 2148 6511
refl 6504
law 6513
subst 6508 6503 6494 6512 6514
+ 6500 1
+ 6499 5616
= 6516 6517
* 111 1230
+ 6519 5
+ 6520 1
+ 6519 8
= 6521 6522
all 6523
spec 23 6493 1020
spec 6524 373 6525
spec 6518 2148 6526
subst 6502 6504 6495 6515 6527
+ 6497 6353
+ 6500 4328
= 6530 6516
refl 6529
law 6532
subst 6531 6353 2148 6415 6533
= 6360 1
+ 373 6493
spec 6510 6493 6511
= 6360 5616
spec 6413 5 6414
refl 4856
law 6540
subst 6538 2042 6493 6539 6541
subst 6535 6536 6497 6537 6542
subst 6488 4856 6497 6543 6490
subst 6362 6529 6498 6534 6544
subst 6362 6498 6495 6528 6545
subst 6496 6359 6495 6546 6490
+ 6494 6493
+ 6376 680
+ 6549 6499
= 6550 1
+ 2148 6497
+ 6376 6507
+ 6376 1
+ 6499 6554
= 6553 6555
* 126 1230
+ 6557 8
+ 6557 1
+ 5 6559
= 6558 6560
all 6561
spec 34 2148 1020
spec 6562 6493 6563
spec 6556 373 6564
+ 2148 6536
+ 680 6499
+ 6376 6567
= 6568 6554
refl 6566
law 6570
subst 6569 6536 6497 6537 6571
+ 6549 1
+ 6376 5616
= 6573 6574
+ 6557 5
+ 6576 1
= 6577 6558
all 6578
spec 23 2148 1020
spec 6579 373 6580
spec 6575 6493 6581
subst 6551 6566 6552 6572 6582
subst 6551 6552 6495 6565 6583
+ 6494 2042
+ 6549 6350
= 6586 6573
refl 6585
law 6588
subst 6587 2042 6493 6539 6589
+ 1 6350
= 6357 6591
= 6356 1
= 6356 5616
refl 6354
law 6595
subst 6594 6353 2148 6415 6596
subst 6593 6503 6494 6512 6597
refl 6355
law 6599
subst 6592 6354 6494 6598 6600
subst 6358 6585 6548 6590 6601
subst 6358 6548 6495 6584 6602
subst 6358 6495 6359 6547 6603
subst 6358 6359 6343 6492 6604
= 6351 6591
refl 6347
law 6607
subst 6606 2307 6354 1020 6608
subst 6352 6355 6343 6605 6609
+ 2200 680
+ 6493 6611
= 1 6351
+ 6611 6493
* 126 1185
+ 6615 1078
+ 6616 6499
= 6617 1
+ 6493 680
+ 2200 6619
+ 6615 6507
+ 6615 1
+ 6499 6622
= 6621 6623
* 373 1230
+ 6625 8
+ 6625 1
+ 5 6627
= 6626 6628
all 6629
spec 34 2200 1020
spec 6630 6493 6631
spec 6624 680 6632
+ 680 6493
+ 2200 6634
+ 1078 6499
+ 6615 6636
= 6637 6622
+ 1078 1
+ 1 1078
= 6639 6640
spec 15 680 1020
spec 6641 6493 6642
refl 6635
law 6644
subst 6638 6634 6619 6643 6645
+ 6616 1
+ 6615 6639
= 6647 6648
+ 6625 5
+ 6650 1
= 6651 6626
all 6652
spec 23 2200 1020
spec 6653 680 6654
spec 6649 6493 6655
subst 6618 6635 6620 6646 6656
subst 6618 6620 6612 6633 6657
+ 6611 2042
+ 6616 6350
= 6660 6647
refl 6659
law 6662
subst 6661 2042 6493 6539 6663
= 6349 1
+ 680 2200
spec 6641 2200 6642
= 6349 6639
spec 6413 111 6414
refl 2307
law 6670
subst 6668 2306 2200 6669 6671
subst 6665 6666 6611 6667 6672
subst 6606 2307 6611 6673 6608
subst 6352 6659 6614 6664 6674
subst 6352 6614 6612 6658 6675
subst 6613 6347 6612 6676 6608
+ 6493 2200
+ 680 6678
+ 6499 6615
+ 1078 6680
= 6681 1
+ 6493 6666
+ 1078 6615
+ 6499 6684
= 6685 6507
refl 6683
law 6687
subst 6686 6666 6611 6667 6688
+ 1078 6507
+ 6499 6639
= 6690 6691
+ 1185 8
+ 1185 1
+ 5 6694
= 6693 6695
all 6696
spec 34 680 1020
spec 6697 6493 6698
spec 6692 2200 6699
subst 6682 6683 6612 6689 6700
= 6334 6639
= 6333 1
* 1078 462
* 1185 372
= 6705 1
+ 2042 2306
+ 6350 6348
= 6708 1
+ 6493 2306
+ 6499 6348
= 6711 6507
refl 6710
law 6713
subst 6712 2306 2200 6669 6714
+ 1 6348
= 6708 6716
refl 6707
law 6718
subst 6717 2042 6493 6539 6719
subst 6709 6710 6678 6715 6720
* 1185 25
+ 6350 4076
= 6722 6723
spec 6432 5 6433
spec 6724 111 6725
subst 6706 6707 6678 6721 6726
= 6333 4076
spec 2099 5 2100
refl 6340
law 6730
subst 6728 134 462 6729 6731
subst 6703 6704 6678 6727 6732
refl 6341
law 6734
subst 6702 6340 6678 6733 6735
subst 6346 6679 6612 6701 6736
subst 6346 6612 6347 6677 6737
subst 6346 6347 6343 6610 6738
mp 6344 6345 6739
intro 6740
mp 6338 6339 6741
intro 6742
mp 6332 1020 6743
intro 6744
gen 6745
mp 6312 1020 6746
intro 6747
dne 6748
mp 6323 1020 6749
intro 6750
gen 6751
mp 6315 1020 6752
intro 6753
dne 6754
mp 5085 1020 6755
intro 6756
gen 6757
mp 390 1020 6758
intro 6759
dne 6760
mp 5078 1020 6761
intro 6762
gen 6763
mp 393 1020 6764
intro 6765
dne 6766
intro 6767
intro 6768
gen 6769
gen 6770
gen 6771
gen 6772
mp 503 6309 6773
intro 6774
= 8 111
imp 6776 83
all 6777
imp 6778 83
imp 6779 580
imp 120 6780
spec 213 5 1020
spec 6781 1 6782
+ 5 126
= 559 6784
imp 6785 83
all 6786
imp 6787 83
imp 6788 120
imp 497 6789
+ 5 373
= 168 6791
imp 6792 83
all 6793
imp 6794 83
imp 6795 107
imp 3686 6796
all 6797
spec 470 17 1020
spec 6798 5 6799
spec 6790 1 6800
mp 410 6801 1020
= 112 462
imp 6803 83
all 6804
imp 6805 83
= 127 5
imp 6807 83
all 6808
imp 6809 83
imp 6810 3327
imp 3907 6811
spec 4674 17 4675
spec 6812 42 6813
mp 475 6814 1020
spec 6804 1 1020
mp 3166 6816 6440
intro 6817
mp 6806 6815 6818
mp 466 6802 6819
mp 107 6783 6820
= 7 376
imp 6822 83
all 6823
imp 6824 83
= 168 6784
imp 6826 83
all 6827
imp 6828 83
imp 6829 107
imp 490 6830
spec 6798 1 6799
spec 6831 5 6832
+ 126 377
= 3821 6834
imp 6835 83
all 6836
imp 6837 83
imp 6838 83
all 6839
imp 6840 83
imp 497 6841
= 4888 3670
imp 6843 83
all 6844
imp 6845 83
imp 6846 83
all 6847
imp 6848 83
imp 3686 6849
all 6850
spec 422 17 1020
spec 6851 5 6852
spec 6842 1 6853
mp 410 6854 1020
mp 419 6833 6855
= 112 376
imp 6857 83
all 6858
imp 6859 83
imp 6810 185
imp 3636 6861
imp 107 3327
imp 3632 6863
all 6864
spec 124 192 1020
spec 6865 17 6866
spec 6862 2779 6867
mp 249 6868 1020
= 18 2779
spec 6858 5 1020
spec 6438 5 6439
mp 6870 6871 6872
intro 6873
mp 6860 6869 6874
mp 6825 6856 6875
mp 203 6821 6876
intro 6877
intro 6878
intro 6879
gen 6880
gen 6881
gen 6882
mp 481 6775 6883
intro 6884
= 168 17
imp 6886 83
all 6887
imp 6888 83
spec 180 5 1020
+ 462 1
= 6891 17
imp 6892 83
all 6893
imp 6894 83
= 559 372
imp 6896 83
all 6897
imp 6898 83
+ 372 1
= 6900 5
imp 6901 83
all 6902
imp 6903 83
imp 6904 3327
imp 6899 6905
spec 4674 42 4675
spec 6906 5 6907
mp 466 6908 1020
imp 185 6904
imp 490 6910
+ 17 373
+ 6912 1
= 6913 5
imp 6914 83
all 6915
imp 6916 83
imp 185 6917
imp 3686 6918
all 6919
spec 457 17 1020
spec 6920 1 6921
spec 6911 5 6922
mp 419 6923 6855
imp 120 83
imp 6925 249
spec 460 5 1020
spec 6926 1 6927
mp 199 6928 1020
mp 299 6924 6929
mp 6895 6909 6930
mp 6889 6890 6931
intro 6932
dne 6933
intro 6934
intro 6935
gen 6936
gen 6937
gen 6938
mp 471 6885 6939
intro 6940
imp 709 83
spec 209 1 1020
spec 208 5 6943
imp 6925 6779
spec 205 5 1020
spec 6945 1 6946
mp 199 6947 1020
mp 203 6944 6948
imp 580 120
spec 109 5 1020
spec 6950 1 6951
subst 709 1 5 1020 2908
mp 103 6952 6953
mp 107 1020 6954
intro 6955
mp 6942 6949 6956
intro 6957
gen 6958
gen 6959
mp 461 6941 6960
intro 6961
= 25 167
imp 6963 83
all 6964
imp 6965 83
= 112 227
imp 6967 83
all 6968
imp 6969 83
imp 3327 120
imp 6970 6971
imp 107 6810
imp 4607 6973
all 6974
spec 124 5 1020
spec 6975 6 6976
spec 6972 1 6977
spec 101 5 1020
mp 6966 6978 6979
mp 185 6980 1020
= 2105 17
imp 6982 83
all 6983
imp 6984 83
= 158 17
imp 6986 83
all 6987
imp 6988 83
= 2105 134
imp 6990 83
all 6991
imp 6992 83
+ 126 373
+ 6994 1
= 6995 132
imp 6996 83
all 6997
imp 6998 83
= 133 5
imp 7000 83
all 7001
imp 7002 83
= 6995 5
imp 7004 83
all 7005
imp 7006 83
imp 7003 7007
imp 6999 7008
+ 373 680
+ 7010 1
= 7011 17
imp 7012 83
all 7013
imp 7014 83
= 7011 5
imp 7016 83
all 7017
imp 7018 83
imp 107 7019
imp 7015 7020
all 7021
spec 124 376 1020
spec 7022 25 7023
spec 7009 5 7024
= 112 111
imp 7026 83
all 7027
imp 7028 83
= 127 126
imp 7030 83
all 7031
imp 7032 83
= 2189 5
imp 7034 83
all 7035
imp 7036 83
= 6995 2108
imp 7038 83
all 7039
imp 7040 83
imp 7037 7041
imp 7033 7042
= 2189 373
imp 7044 83
all 7045
imp 7046 83
+ 1802 1
+ 373 5
= 7048 7049
imp 7050 83
all 7051
imp 7052 83
imp 107 7053
imp 7047 7054
all 7055
= 5616 111
imp 7057 83
all 7058
imp 7059 83
+ 680 17
+ 7061 1
= 7062 134
imp 7063 83
all 7064
imp 7065 83
imp 107 7066
imp 7060 7067
all 7068
all 7069
spec 143 17 1020
spec 7070 17 7071
spec 7056 111 7072
spec 7043 1 7073
spec 91 17 1020
mp 7029 7074 7075
= 377 5
imp 7077 83
all 7078
imp 7079 83
imp 191 7037
imp 7080 7081
spec 330 111 1020
spec 7082 1 7083
+ 132 377
= 386 7085
imp 7086 83
all 7087
imp 7088 83
imp 7089 83
all 7090
imp 7091 83
imp 7092 4115
imp 4115 7092
imp 7094 83
imp 7093 7095
+ 1802 683
= 682 7097
imp 7098 83
all 7099
imp 7100 83
imp 7101 83
all 7102
imp 7103 83
imp 7104 7080
imp 7080 7104
imp 7106 83
imp 7105 7107
imp 7108 83
+ 432 2044
= 4896 7110
imp 7111 83
all 7112
imp 7113 83
imp 7114 83
all 7115
imp 7116 83
= 683 5
imp 7118 83
all 7119
imp 7120 83
imp 7117 7121
imp 7121 7117
imp 7123 83
imp 7122 7124
imp 7125 83
all 7126
spec 447 111 1020
spec 7127 17 7128
spec 7109 1 7129
mp 7093 1020 1020
intro 7131
intro 7132
mp 7096 7130 7133
intro 7134
dne 7135
= 1 134
refl 25
law 7138
subst 7137 25 5 1020 7139
subst 4752 5 25 7140 1020
mp 7092 7136 7141
mp 4115 7084 7142
mp 191 7143 1020
mp 6810 7076 7144
mp 6993 7025 7145
= 134 1
imp 7147 7003
spec 109 25 1020
spec 7148 5 7149
mp 104 7150 1020
mp 6989 7146 7151
intro 7152
imp 3756 5495
spec 188 17 1020
spec 7154 5 7155
mp 3632 7156 1020
= 5131 1
= 5131 112
refl 3172
law 7160
subst 7159 0 1 6251 7161
subst 7158 25 5 1020 7162
= 1 5131
subst 7164 3172 17 5122 7161
subst 5469 3172 5 7163 7165
mp 37 7157 7166
intro 7167
mp 191 7153 7168
mp 6985 1020 7169
intro 7170
gen 7171
mp 106 6981 7172
intro 7173
dne 7174
intro 7175
intro 7176
gen 7177
gen 7178
gen 7179
mp 458 6962 7180
intro 7181
imp 4122 4115
spec 370 17 1020
spec 7183 1 7184
+ 432 400
+ 5131 402
= 7186 7187
imp 7188 83
all 7189
imp 7190 83
imp 7191 83
all 7192
imp 7193 83
+ 376 374
+ 3172 377
= 7195 7196
imp 7197 83
all 7198
imp 7199 83
imp 7200 83
all 7201
imp 7202 83
= 482 3921
imp 7204 83
all 7205
imp 7206 83
imp 7207 83
all 7208
imp 7209 83
imp 7203 7210
+ 372 681
+ 376 683
= 7212 7213
imp 7214 83
all 7215
imp 7216 83
imp 7217 83
all 7218
imp 7219 83
imp 7220 3677
all 7221
+ 372 2042
+ 376 2044
= 7223 7224
imp 7225 83
all 7226
imp 7227 83
imp 7228 83
all 7229
imp 7230 83
= 4714 4904
imp 7232 83
all 7233
imp 7234 83
imp 7235 83
all 7236
imp 7237 83
imp 7231 7238
all 7239
all 7240
spec 398 17 1020
spec 7241 1 7242
spec 7222 0 7243
spec 7211 5 7244
+ 1127 374
= 7246 483
imp 7247 83
all 7248
imp 7249 83
imp 7250 83
all 7251
imp 7252 83
= 1 3172
refl 3170
law 7255
subst 7254 3170 5 3176 7256
refl 8
law 7258
spec 6842 8 6853
mp 440 7260 1020
subst 6841 8 8 7259 7261
subst 7253 5 3170 7257 7262
mp 7194 7245 7263
mp 3809 7185 7264
intro 7265
mp 441 1020 7266
= 7186 412
imp 7268 83
all 7269
imp 7270 83
imp 7271 83
all 7272
imp 7273 83
+ 1127 377
= 3821 7275
imp 7276 83
all 7277
imp 7278 83
imp 7279 83
all 7280
imp 7281 83
imp 7253 7282
spec 6851 8 6852
spec 7283 5 7284
+ 126 0
+ 7286 377
= 3821 7287
imp 7288 83
all 7289
imp 7290 83
imp 7291 83
all 7292
imp 7293 83
imp 7210 7203
imp 3677 7220
all 7296
imp 7238 7231
all 7298
all 7299
spec 427 17 1020
spec 7300 1 7301
spec 7297 0 7302
spec 7295 5 7303
spec 4123 1 4124
mp 349 7305 1020
mp 3809 7304 7306
subst 7294 8 8 7259 7307
subst 7253 3170 5 3176 7308
mp 7274 7285 7309
intro 7310
mp 442 7267 7311
intro 7312
gen 7313
gen 7314
gen 7315
mp 448 7182 7316
intro 7317
= 401 3802
imp 7319 83
all 7320
imp 7321 83
imp 7322 83
all 7323
imp 7324 83
+ 17 5245
= 7326 361
imp 7327 83
all 7328
imp 7329 83
spec 7323 0 1020
= 5182 3589
spec 7328 1 1020
= 7326 1
= 147 1
+ 0 147
= 1 7336
= 7336 1
+ 0 3274
spec 3 3274 1020
= 7336 2
refl 3589
law 7342
subst 7341 70 3274 5351 7343
subst 7338 7339 3274 7340 7344
subst 7337 3589 3274 7345 7343
subst 7335 3274 3589 7346 5351
= 1 147
refl 70
law 7349
subst 7348 70 5 1020 7350
subst 580 70 3589 7347 7351
= 7326 25
refl 5182
law 7354
subst 7353 4203 0 5251 7355
subst 7334 3170 5 3176 7356
subst 7334 5 3589 7352 7357
mp 7332 7333 7358
intro 7359
mp 7330 7331 7360
intro 7361
mp 7325 1020 7362
intro 7363
gen 7364
mp 326 1020 7365
intro 7366
dne 7367
intro 7368
gen 7369
gen 7370
mp 431 7318 7371
intro 7372
+ 2223 681
+ 2076 683
= 7374 7375
imp 7376 83
all 7377
imp 7378 83
imp 7379 83
all 7380
imp 7381 83
+ 126 680
+ 7383 2042
+ 6994 2044
= 7384 7385
imp 7386 83
all 7387
imp 7388 83
imp 7389 83
all 7390
imp 7391 83
= 2246 7375
imp 7393 83
all 7394
imp 7395 83
spec 7390 5 1020
spec 7394 1 1020
= 2246 1
= 1 2117
= 2117 1
subst 7401 2075 2071 2116 2125
subst 7400 378 2071 7402 2124
subst 2320 2071 378 7403 2325
subst 2331 386 387 1020 2333
subst 2317 2299 378 7404 7405
= 1 2316
subst 7407 2298 2177 2335 2333
subst 7399 2222 2177 2245 2250
subst 7399 2177 2298 7408 7409
subst 7399 2298 378 7406 7410
mp 379 7398 7411
intro 7412
mp 7396 7397 7413
intro 7414
mp 7392 1020 7415
intro 7416
gen 7417
mp 390 1020 7418
intro 7419
dne 7420
mp 7382 1020 7421
intro 7422
gen 7423
mp 393 1020 7424
intro 7425
dne 7426
intro 7427
gen 7428
gen 7429
gen 7430
gen 7431
mp 428 7373 7432
intro 7433
= 482 6834
imp 7435 83
all 7436
imp 7437 83
imp 7438 83
all 7439
imp 7440 83
= 2067 4753
imp 7442 83
all 7443
imp 7444 83
imp 7445 83
all 7446
imp 7447 83
spec 7446 1 1020
= 403 401
spec 7436 5 1020
+ 126 4258
= 1 7452
refl 401
law 7454
subst 7453 401 403 1020 7455
mp 7450 7451 7456
intro 7457
mp 7438 7449 7458
intro 7459
mp 7448 1020 7460
intro 7461
gen 7462
mp 406 1020 7463
intro 7464
dne 7465
mp 7441 1020 7466
intro 7467
gen 7468
mp 409 1020 7469
intro 7470
dne 7471
intro 7472
gen 7473
gen 7474
gen 7475
mp 423 7434 7476
intro 7477
subst 7401 2071 2299 2326 7402
subst 7399 378 2299 7479 1020
= 1 2246
subst 7481 375 2177 7409 2249
subst 2317 2177 375 7482 2335
subst 2317 375 2299 7480 7483
mp 2300 2315 7484
mp 388 2297 7485
intro 7486
mp 2295 2296 7487
intro 7488
mp 2291 1020 7489
intro 7490
gen 7491
mp 381 1020 7492
intro 7493
dne 7494
mp 691 1020 7495
intro 7496
gen 7497
mp 384 1020 7498
intro 7499
dne 7500
intro 7501
gen 7502
gen 7503
gen 7504
gen 7505
mp 399 7478 7506
intro 7507
= 402 111
imp 7509 83
all 7510
imp 7511 83
+ 111 145
= 402 7513
imp 7514 83
all 7515
imp 7516 83
= 402 145
imp 7518 83
all 7519
imp 7520 83
= 377 2108
imp 7522 83
all 7523
imp 7524 83
= 377 126
imp 7526 83
all 7527
imp 7528 83
imp 7525 7529
imp 7080 7530
= 683 18
imp 7532 83
all 7533
imp 7534 83
= 683 17
imp 7536 83
all 7537
imp 7538 83
imp 7535 7539
imp 7121 7540
all 7541
spec 358 111 1020
spec 7542 17 7543
spec 7531 147 7544
= 147 147
spec 7519 5 1020
refl 147
law 7548
mp 7546 7547 7549
intro 7550
mp 7521 7545 7551
= 271 360
spec 7515 1 1020
= 400 1
= 1 7513
refl 360
law 7557
subst 7556 360 361 1020 7558
+ 0 400
= 1 7560
= 7560 1
+ 0 5348
spec 3 5348 1020
= 7560 2
* 1 126
= 402 7566
spec 66 111 1020
spec 7567 1 7568
refl 361
law 7570
subst 7565 271 5348 7569 7571
subst 7562 7563 5348 7564 7572
subst 7561 361 5348 7573 7571
subst 7555 5348 361 7574 7569
subst 7555 361 360 7559 7575
mp 7553 7554 7576
intro 7577
mp 7517 7552 7578
mp 7512 1020 7579
intro 7580
gen 7581
mp 364 1020 7582
intro 7583
dne 7584
mp 341 1020 7585
intro 7586
gen 7587
mp 367 1020 7588
intro 7589
dne 7590
intro 7591
gen 7592
gen 7593
mp 371 7508 7594
intro 7595
= 271 2779
imp 7597 83
all 7598
imp 7599 83
= 402 17
imp 7601 83
all 7602
imp 7603 83
= 402 18
imp 7605 83
all 7606
imp 7607 83
imp 7608 4115
imp 7604 7609
= 377 17
imp 7611 83
all 7612
imp 7613 83
= 377 18
imp 7615 83
all 7616
imp 7617 83
imp 7618 7080
imp 7614 7619
all 7620
spec 353 17 1020
spec 7621 1 7622
spec 7610 5 7623
mp 349 7624 1020
spec 3166 1 3167
subst 4115 8 13 7626 1020
mp 7600 7625 7627
intro 7628
intro 7629
gen 7630
gen 7631
gen 7632
mp 359 7596 7633
intro 7634
= 402 432
imp 7636 83
all 7637
= 377 111
imp 7639 83
all 7640
imp 7641 83
+ 1127 1
= 7643 126
imp 7644 83
all 7645
imp 7646 83
spec 86 126 1020
subst 7121 0 17 6291 7648
intro 7649
= 112 0
imp 7651 83
all 7652
imp 7653 83
spec 336 17 1020
+ 0 126
= 2105 7656
imp 7657 83
all 7658
imp 7659 83
+ 0 5
= 2109 7661
imp 7662 83
all 7663
imp 7664 83
= 127 0
imp 7666 83
all 7667
imp 7668 83
imp 7665 7669
+ 7049 1
= 7671 18
imp 7672 83
all 7673
imp 7674 83
= 2189 17
imp 7676 83
all 7677
imp 7678 83
imp 7675 7679
all 7680
spec 165 17 1020
spec 7681 0 7682
spec 7670 111 7683
= 7643 7656
imp 7685 83
all 7686
imp 7687 83
= 2105 1127
imp 7689 83
all 7690
imp 7691 83
= 6995 1130
imp 7693 83
all 7694
imp 7695 83
+ 1130 1
= 7697 5
imp 7698 83
all 7699
imp 7700 83
imp 7701 7007
imp 7696 7702
+ 0 111
spec 7022 432 7023
spec 7703 7704 7705
= 376 432
= 2076 1
imp 7708 7007
spec 109 376 1020
spec 7709 432 7710
= 1 1127
subst 7712 432 376 2128 2786
mp 7707 7711 7713
mp 7692 7706 7714
= 127 7656
imp 7716 83
all 7717
imp 7718 83
= 7697 373
imp 7720 83
all 7721
imp 7722 83
imp 7037 7701
imp 7723 7724
+ 1113 1
= 7726 17
imp 7727 83
all 7728
imp 7729 83
= 7726 5
imp 7731 83
all 7732
imp 7733 83
imp 107 7734
imp 7730 7735
all 7736
spec 124 432 1020
spec 7737 111 7738
spec 7725 7704 7739
mp 7647 7740 1020
= 111 7704
imp 4269 7037
spec 109 111 1020
spec 7743 7704 7744
= 1 7656
spec 3 111 1020
refl 7704
law 7748
subst 7746 7704 111 7747 7749
mp 7742 7745 7750
mp 7719 7741 7751
mp 7688 7715 7752
mp 7660 7684 7753
mp 7654 7655 7754
mp 264 7650 7755
intro 7756
= 4264 126
imp 7758 83
all 7759
imp 7760 83
= 7643 374
imp 7762 83
all 7763
imp 7764 83
= 7697 2053
imp 7766 83
all 7767
imp 7768 83
+ 2053 1
= 7770 5
imp 7771 83
all 7772
imp 7773 83
imp 7774 7701
imp 7769 7775
spec 7737 402 7738
spec 7776 111 7777
= 432 402
imp 2778 7701
spec 109 432 1020
spec 7780 402 7781
= 1 374
refl 402
law 7784
subst 7783 402 432 1020 7785
mp 7779 7782 7786
mp 7765 7778 7787
= 5283 126
imp 7789 83
all 7790
imp 7791 83
= 4264 4258
imp 7793 83
all 7794
imp 7795 83
= 7770 4281
imp 7797 83
all 7798
imp 7799 83
+ 4281 1
= 7801 5
imp 7802 83
all 7803
imp 7804 83
imp 7805 7774
imp 7800 7806
+ 2306 1
= 7808 17
imp 7809 83
all 7810
imp 7811 83
= 7808 5
imp 7813 83
all 7814
imp 7815 83
imp 107 7816
imp 7812 7817
all 7818
spec 124 402 1020
spec 7819 400 7820
spec 7807 111 7821
= 5616 680
imp 7823 83
all 7824
imp 7825 83
= 7770 681
imp 7827 83
all 7828
imp 7829 83
imp 107 7830
imp 7826 7831
= 6639 1078
imp 7833 83
all 7834
imp 7835 83
+ 6353 1
= 7837 2042
imp 7838 83
all 7839
imp 7840 83
imp 107 7841
imp 7836 7842
all 7843
= 6694 111
imp 7845 83
all 7846
imp 7847 83
+ 6350 1
= 7849 147
imp 7850 83
all 7851
imp 7852 83
imp 107 7853
imp 7848 7854
all 7855
all 7856
spec 156 126 1020
spec 7857 126 7858
spec 7844 1 7859
spec 7832 5 7860
spec 91 126 1020
mp 7047 7861 7862
mp 203 7863 6948
mp 7796 7822 7864
= 400 111
= 4258 1
imp 7867 7805
spec 109 400 1020
spec 7868 111 7869
mp 7866 7870 1020
mp 7792 7865 7871
mp 7761 7788 7872
mp 7647 7757 7873
mp 7642 1020 7874
intro 7875
= 683 126
imp 7877 83
all 7878
imp 7879 83
spec 7878 1 1020
= 6834 1127
= 2126 2098
= 681 126
imp 7883 7884
+ 1 6353
= 7886 13
= 6353 5
imp 7887 7888
all 7889
spec 46 377 1020
spec 7890 111 7891
spec 7885 126 7892
= 682 1
+ 4258 377
+ 4281 681
= 7896 1
* 373 25
* 680 134
= 7899 1
= 7899 683
refl 7898
law 7902
subst 7901 25 5 1020 7903
subst 7900 374 1127 1020 7904
= 1 7899
* 680 112
+ 4281 683
= 7907 7908
* 1078 8
+ 2042 2044
= 7910 7911
all 7912
spec 74 373 1020
spec 7913 17 7914
spec 7909 1 7915
subst 7906 7898 7895 7916 7903
subst 7897 7898 1127 7905 7917
= 682 2126
= 1 4281
refl 4258
law 7921
subst 7920 4258 126 1020 7922
refl 6834
law 7924
subst 7919 126 4258 7923 7925
subst 7894 7895 1127 7918 7926
mp 7882 7893 7927
mp 7639 7881 7928
intro 7929
mp 7880 1020 7930
intro 7931
gen 7932
mp 106 1020 7933
intro 7934
dne 7935
mp 7642 1020 7936
intro 7937
mp 199 7876 7938
intro 7939
dne 7940
mp 7642 1020 7941
intro 7942
gen 7943
mp 7638 1020 7944
intro 7945
dne 7946
mp 7604 1020 7947
intro 7948
gen 7949
mp 340 1020 7950
intro 7951
dne 7952
intro 7953
intro 7954
gen 7955
gen 7956
gen 7957
mp 354 7635 7958
intro 7959
spec 212 0 4561
mp 335 7961 1020
mp 96 7962 4582
intro 7963
gen 7964
mp 337 7960 7965
intro 7966
= 5202 17
imp 7968 83
all 7969
imp 7970 83
= 112 147
imp 7972 83
all 7973
imp 7974 83
= 127 145
imp 7976 83
all 7977
imp 7978 83
= 146 5
imp 7980 83
all 7981
imp 7982 83
imp 7983 6810
imp 7979 7984
imp 107 7037
imp 7679 7986
all 7987
spec 124 17 1020
spec 7988 70 7989
spec 7985 5 7990
= 127 400
imp 7992 83
all 7993
imp 7994 83
imp 219 7995
spec 322 17 1020
spec 7996 1 7997
mp 219 7998 4587
mp 7975 7991 7999
imp 7335 7983
spec 109 70 1020
spec 8001 5 8002
mp 324 8003 1020
mp 7971 8000 8004
intro 8005
= 147 271
subst 8007 1 0 1020 7350
subst 7335 4203 0 5251 8008
subst 580 70 0 8009 7351
mp 289 1020 8010
intro 8011
mp 191 8006 8012
mp 116 1020 8013
intro 8014
gen 8015
mp 326 1020 8016
intro 8017
dne 8018
intro 8019
intro 8020
gen 8021
gen 8022
mp 331 7967 8023
intro 8024
* 17 51
+ 8026 1
= 8027 69
imp 8028 83
all 8029
imp 8030 83
= 25 8026
imp 8032 83
all 8033
imp 8034 83
* 111 51
= 112 8036
imp 8037 83
all 8038
imp 8039 83
+ 8036 1
= 8041 5
imp 8042 83
all 8043
imp 8044 83
imp 8045 120
imp 8040 8046
* 5 51
spec 6975 8048 6976
spec 8047 59 8049
= 5 8048
spec 6950 8048 6951
= 1 8026
spec 53 5 1020
refl 8048
law 8055
subst 8053 8048 5 8054 8056
mp 8051 8052 8057
mp 8035 8050 8058
= 25 17
imp 8060 83
all 8061
imp 8062 83
= 8041 147
imp 8064 83
all 8065
imp 8066 83
imp 219 8067
imp 7029 8068
= 146 400
imp 8070 83
all 8071
imp 8072 83
imp 107 8073
imp 7033 8074
all 8075
= 5283 147
imp 8077 83
all 8078
imp 8079 83
imp 107 8080
imp 5615 8081
all 8082
all 8083
spec 156 5 1020
spec 8084 5 8085
spec 8076 51 8086
spec 8069 1 8087
spec 91 5 1020
mp 8063 8088 8089
mp 219 8090 1020
mp 8031 8059 8091
intro 8092
gen 8093
gen 8094
mp 323 8025 8095
intro 8096
imp 283 83
all 8098
imp 8099 83
imp 5279 83
all 8101
imp 8102 83
spec 8101 1 1020
imp 514 5279
imp 578 5306
all 8106
imp 5403 5332
all 8108
all 8109
spec 287 111 1020
spec 8110 17 8111
spec 8107 5 8112
spec 8105 1 8113
mp 254 8114 1020
mp 283 8104 8115
intro 8116
mp 8103 1020 8117
intro 8118
gen 8119
mp 256 1020 8120
intro 8121
dne 8122
mp 8100 1020 8123
intro 8124
gen 8125
mp 259 6194 8126
intro 8127
dne 8128
mp 314 1020 8129
intro 8130
= 5 5
imp 190 8132
+ 59 17
= 8134 17
imp 8135 83
all 8136
imp 8137 83
imp 8138 83
imp 185 8139
imp 8140 83
imp 219 8141
imp 8142 83
imp 8133 8143
imp 8144 83
spec 312 5 1020
intro 2932
mp 8133 1020 8147
mp 8142 8148 6255
intro 8149
mp 8145 8146 8150
intro 8151
mp 314 1020 8152
intro 8153
mp 191 8131 8154
intro 8155
dne 8156
gen 8157
gen 8158
mp 316 8097 8159
intro 8160
mp 266 1020 6295
mp 249 1020 6286
spec 274 5 1020
mp 253 1020 5418
intro 8165
dne 8166
mp 251 8164 8167
intro 8168
mp 276 8163 8169
intro 8170
intro 8171
mp 280 8162 8172
intro 8173
intro 8174
gen 8175
gen 8176
gen 8177
gen 8178
mp 288 8161 8179
intro 8180
spec 220 1 1020
mp 219 8182 1020
imp 5209 83
all 8184
imp 8185 83
imp 5221 83
all 8187
imp 8188 83
subst 290 5 192 1020 2932
= 7 167
imp 8191 83
all 8192
imp 8193 83
+ 5648 5
= 8195 126
imp 8196 83
all 8197
imp 8198 83
imp 8199 83
imp 8194 8200
imp 8201 83
imp 8202 83
all 8203
spec 244 1 1020
spec 243 17 8205
= 7 537
imp 8207 83
all 8208
imp 8209 83
+ 5659 1
= 8211 373
imp 8212 83
imp 8210 8213
imp 8214 83
imp 8215 83
all 8216
imp 8217 83
imp 8218 83
all 8219
imp 8220 83
= 7 539
imp 8222 83
all 8223
imp 8224 83
+ 544 1
= 8226 680
imp 8227 83
imp 8225 8228
imp 8229 83
imp 8230 83
all 8231
imp 8232 83
imp 8233 83
all 8234
imp 8235 83
spec 8234 1 1020
= 168 227
imp 8238 83
all 8239
imp 8240 83
imp 8241 8197
imp 8242 83
spec 8216 5 1020
mp 8241 1020 1020
mp 8196 8245 1020
intro 8246
mp 8243 8244 8247
intro 8248
mp 8218 8237 8249
intro 8250
mp 8236 1020 8251
intro 8252
gen 8253
mp 8198 1020 8254
intro 8255
dne 8256
intro 8257
mp 8199 1020 1020
intro 8259
intro 8260
mp 8201 1020 8261
intro 8262
dne 8263
mp 8199 8258 8264
intro 8265
mp 8194 1020 1020
intro 8267
intro 8268
mp 8201 1020 8269
intro 8270
dne 8271
mp 8194 8266 8272
intro 8273
mp 8202 8274 1020
mp 8221 1020 8275
intro 8276
gen 8277
mp 8204 8206 8278
intro 8279
dne 8280
subst 8189 192 5 8190 8281
mp 8186 1020 8282
intro 8283
gen 8284
mp 195 8183 8285
intro 8286
dne 8287
intro 8288
gen 8289
gen 8290
mp 263 8181 8291
intro 8292
= 233 167
imp 8294 83
all 8295
imp 8296 83
imp 8297 83
imp 231 8298
imp 8299 83
imp 8300 83
all 8301
imp 8302 83
imp 243 8303
all 8304
= 8195 0
imp 8306 83
all 8307
imp 8308 83
imp 8309 83
imp 8194 8310
imp 8311 83
imp 8312 83
all 8313
imp 8314 83
ind 243
+ 58 0
= 8317 0
imp 8318 83
all 8319
imp 8320 83
imp 8321 83
imp 225 8322
imp 8323 83
spec 8313 0 1020
spec 225 1 1020
mp 225 1020 8326
* 192 0
+ 8328 0
= 8329 0
spec 8319 0 1020
* 6 0
+ 8332 0
= 8333 1
mul0 192
law 8335
add0 8328
law 8337
subst 8334 8328 0 8336 8338
mp 8330 8331 8339
intro 8340
mp 8321 8327 8341
intro 8342
mp 8324 8325 8343
intro 8344
mp 8315 8316 8345
+ 547 5
= 8347 227
imp 8348 83
all 8349
imp 8350 83
imp 8351 83
imp 8210 8352
imp 8353 83
imp 8354 83
all 8355
imp 8356 83
mp 237 1020 1020
intro 8358
intro 8359
mp 239 1020 8360
intro 8361
dne 8362
* 539 1
+ 8364 5
= 8365 537
imp 8366 83
all 8367
imp 8368 83
imp 8369 83
imp 8225 8370
imp 8371 83
imp 8372 83
all 8373
imp 8374 83
= 6 227
imp 8376 83
s 167
+ 8378 1
= 8379 537
imp 8380 83
all 8381
imp 8382 83
+ 547 167
= 8384 227
imp 8385 83
all 8386
imp 8387 83
imp 8388 83
imp 8383 8389
imp 8390 83
spec 8373 6 1020
= 168 537
imp 8393 83
all 8394
imp 8395 83
imp 3165 83
s 227
+ 8398 1
= 8399 5
imp 8400 83
all 8401
imp 8402 83
imp 8397 8403
imp 3327 8404
spec 209 6 1020
spec 8405 227 8406
mp 8396 8407 1020
mp 8377 8408 1020
mp 8383 1020 8409
+ 232 6
= 8411 167
spec 8386 1 1020
+ 544 167
= 8414 1
s 233
+ 544 17
s 8417
= 8418 192
refl 8416
law 8420
subst 8419 233 17 1020 8421
addS 232 5
law 8423
subst 8415 8416 167 8422 8424
mp 8412 8413 8425
intro 8426
mp 8388 8410 8427
intro 8428
mp 8391 8392 8429
intro 8430
mp 8375 1020 8431
intro 8432
+ 547 0
= 8434 227
imp 8435 83
all 8436
imp 8437 83
imp 8438 83
imp 3752 8439
imp 8440 83
spec 8373 0 1020
spec 225 111 1020
mp 3752 1020 8443
* 227 192
+ 8445 0
= 8446 167
spec 8436 192 1020
+ 6075 0
= 8449 1
+ 232 227
= 5918 1
+ 64 1
+ 64 167
= 8453 8454
= 1 537
subst 4651 6 227 1020 4653
refl 227
law 8458
subst 8456 227 6 8457 8459
+ 58 6
refl 8461
law 8462
subst 8455 6 227 8460 8463
subst 8452 8411 167 8425 8464
mulS 227 1
law 8466
add0 8445
law 8468
subst 8450 8445 8451 8467 8469
subst 8450 8451 167 8465 8470
mp 8447 8448 8471
intro 8472
mp 8438 8444 8473
intro 8474
mp 8441 8442 8475
intro 8476
mp 8375 1020 8477
intro 8478
mp 8377 8433 8479
intro 8480
dne 8481
mp 8375 1020 8482
intro 8483
gen 8484
mp 236 8363 8485
intro 8486
dne 8487
intro 8488
mp 231 1020 1020
intro 8490
intro 8491
mp 239 1020 8492
intro 8493
dne 8494
mp 231 8489 8495
mp 8357 1020 8496
intro 8497
gen 8498
mp 242 1020 8499
intro 8500
dne 8501
intro 8502
gen 8503
mp 8305 8346 8504
gen 8505
mp 245 8293 8506
intro 8507
gen 6279
mp 226 8508 8509
intro 8510
spec 197 1 1020
mp 191 8512 6253
intro 8513
gen 8514
mp 221 8511 8515
intro 8516
spec 4674 1 4675
spec 6864 5 8518
imp 581 3327
imp 120 8520
spec 209 5 1020
spec 8521 1 8522
mp 107 8523 1020
mp 186 8524 1020
mp 185 8519 8525
mp 203 8526 1020
mp 6889 6890 8527
intro 8528
dne 8529
intro 8530
intro 8531
gen 8532
gen 8533
mp 214 8517 8534
intro 8535
mp 191 8512 1020
= 538 111
imp 8538 83
all 8539
imp 8540 83
spec 8539 1 1020
+ 537 5
= 8543 1
= 1 132
refl 134
law 8546
subst 8545 134 17 1020 8547
subst 265 17 134 8548 6290
= 8543 127
+ 51 2158
+ 111 192
+ 126 6
= 1 8553
= 8553 1
+ 111 215
+ 126 3065
= 8557 1
+ 51 112
+ 51 2108
= 8560 215
spec 2099 1 2100
refl 8559
law 8563
subst 8561 112 2158 8562 8564
+ 126 215
+ 51 127
= 8566 8567
+ 373 8
+ 5 2189
= 8569 8570
all 8571
spec 34 111 1020
spec 8572 51 8573
spec 8568 1 8574
subst 8558 8559 8551 8565 8575
= 8553 127
refl 8552
law 8578
subst 8577 192 215 4702 8579
subst 8555 8556 8551 8576 8580
subst 8554 8552 8551 8581 8579
+ 51 111
+ 8583 1
+ 51 126
+ 8585 5
= 8586 1
+ 8585 1
= 8588 8567
spec 3096 111 3097
spec 8589 1 8590
subst 8587 8559 8551 8565 8591
= 8543 13
= 537 1
spec 2099 51 2100
= 986 1
s 5131
s 7286
= 8598 192
refl 8597
law 8600
subst 8599 5131 111 5133 8601
addS 111 0
law 8603
subst 8596 8597 227 8602 8604
refl 968
law 8606
subst 987 968 227 8605 8607
subst 8594 968 8583 8595 8608
refl 559
law 8610
subst 8593 227 8583 8609 8611
subst 8544 8584 8551 8592 8612
subst 8544 8551 8552 8582 8613
subst 8550 192 5 8190 8614
subst 8544 134 17 8549 8615
mp 3629 8542 8616
intro 8617
mp 8541 1020 8618
intro 8619
gen 8620
mp 195 8537 8621
intro 8622
dne 8623
mp 3632 1020 8624
intro 8625
= 111 112
subst 8627 0 1 6251 7165
subst 5469 25 5 1020 8628
mp 37 1020 8629
intro 8630
dne 8631
mp 3632 1020 8632
intro 8633
mp 191 8626 8634
intro 8635
dne 8636
mp 3632 1020 8637
intro 8638
gen 8639
mp 106 1020 8640
intro 8641
dne 8642
intro 8643
intro 8644
gen 8645
gen 8646
mp 210 8536 8647
intro 8648
imp 185 83
= 8 167
imp 8651 83
all 8652
imp 8653 83
imp 8650 8654
all 8655
imp 205 8656
all 8657
imp 96 83
imp 8659 335
all 8660
ind 205
mp 96 1020 4582
intro 8663
dne 8664
intro 8665
gen 8666
mp 8661 8662 8667
= 25 227
imp 8669 83
all 8670
imp 8671 83
= 8 537
imp 8673 83
all 8674
imp 8675 83
spec 174 1 1020
spec 173 17 8677
imp 6810 83
imp 8679 5637
spec 8680 1 1020
imp 6810 5595
spec 174 17 1020
spec 8682 1 8683
mp 120 8684 1020
subst 3756 192 5 8190 8685
mp 3632 1020 8686
intro 8687
mp 6925 8681 8688
mp 6779 8678 8689
subst 8676 192 5 8190 8690
mp 8672 1020 8691
intro 8692
gen 8693
mp 195 8537 8694
intro 8695
dne 8696
mp 8654 1020 8697
intro 8698
= 8 227
imp 8700 83
all 8701
imp 8702 83
spec 96 6 1020
subst 8703 0 1 6251 8704
mp 8654 1020 8705
intro 8706
mp 191 8699 8707
intro 8708
dne 8709
intro 8710
gen 8711
intro 8712
gen 8713
mp 8658 8668 8714
mp 206 8649 8715
intro 8716
= 192 0
imp 8718 83
= 6 192
imp 8720 83
all 8721
imp 8722 83
imp 8719 8723
imp 197 8724
all 8725
imp 4144 83
= 0 192
imp 8728 83
all 8729
imp 8730 83
imp 8727 8731
ind 197
mp 4144 1020 4195
intro 8734
dne 8735
intro 8736
mp 8732 8733 8737
= 192 192
spec 8721 1 1020
refl 192
law 8741
mp 8739 8740 8742
intro 8743
intro 8744
intro 8745
gen 8746
mp 8726 8738 8747
mp 198 8717 8748
intro 8749
mp 185 8519 1020
spec 109 1 1020
spec 108 5 8752
mp 709 8753 5102
mp 203 8751 8754
mp 6889 6890 8755
intro 8756
intro 8757
gen 8758
gen 8759
mp 189 8750 8760
intro 8761
nz 1
law 8763
+ 5 192
= 8765 3170
+ 1 6
= 8767 2765
= 6 0
imp 8768 8769
+ 1 167
= 8771 13
= 167 5
imp 8772 8773
all 8774
spec 46 192 1020
spec 8775 0 8776
spec 8770 5 8777
+ 17 6
= 8779 1
+ 167 5
= 8781 1
subst 8782 5 3170 7257 1020
+ 51 13
= 1 8781
+ 3067 5
= 8786 1
+ 51 18
= 8788 215
refl 3094
law 8790
subst 8789 8 13 7626 8791
spec 3092 1 3098
subst 8787 3094 8784 8792 8793
= 8781 13
refl 7
law 8796
subst 8795 6 3065 3186 8797
subst 8782 3093 8784 8794 8798
subst 8785 7 8784 8799 8797
+ 5 215
+ 17 3065
= 8802 1
spec 3080 1 3086
subst 8803 3094 8784 8792 8804
= 8779 25
refl 8765
law 8807
subst 8806 192 215 4702 8808
subst 8780 8801 8784 8805 8809
subst 8780 8784 7 8800 8810
subst 8780 7 3170 8783 8811
mp 8766 8778 8812
mp 8718 8764 8813
mp 83 1020 8814
intro 8815
gen 8816
mp 178 1020 8817
intro 8818
dne 8819
intro 8820
gen 8821
mp 181 8762 8822
intro 8823
spec 4663 1 1020
+ 227 5
= 8826 192
subst 290 5 25 7140 2932
= 8826 1
+ 51 42
s 25
s 134
= 1 8832
= 8832 1
+ 42 51
+ 462 51
= 8836 1
+ 1 3067
= 8801 3094
spec 34 1 1020
spec 33 51 8840
spec 8839 17 8841
+ 1 965
+ 5 968
= 8844 8
spec 6438 51 6439
refl 8843
law 8847
subst 8845 965 3067 8846 8848
= 6891 3082
spec 23 1 1020
spec 22 17 8851
spec 8850 51 8852
subst 8837 8843 8838 8849 8853
subst 8837 8838 8830 8842 8854
s 42
= 1 8836
+ 42 0
s 8858
+ 462 0
s 8860
= 8861 192
add0 42
law 8863
refl 8859
law 8865
subst 8862 8858 42 8864 8866
addS 42 0
law 8868
subst 8837 8859 8856 8867 8869
refl 8835
law 8871
subst 8857 8835 8856 8870 8872
= 8832 192
refl 8831
law 8875
subst 8874 25 42 6440 8876
subst 8834 8856 8835 8873 8877
subst 8834 8835 8830 8855 8878
subst 8833 8831 8830 8879 8876
+ 8583 5
= 8881 1
+ 51 134
= 8883 215
refl 3079
law 8885
subst 8884 25 42 6440 8886
= 8584 8559
spec 3096 17 3097
spec 8888 1 8889
subst 8882 3079 8830 8887 8890
= 8826 13
= 227 1
= 968 1
= 8597 192
refl 3173
law 8896
subst 8895 3172 17 5122 8897
addS 17 0
law 8899
subst 8894 3173 167 8898 8900
refl 965
law 8902
subst 1591 965 167 8901 8903
subst 8893 965 3067 8846 8904
refl 168
law 8906
subst 8892 167 3067 8905 8907
subst 8829 3091 8830 8891 8908
subst 8829 8830 8831 8880 8909
subst 8827 25 5 8828 8910
mp 169 8825 8911
intro 8912
mp 4665 1020 8913
intro 8914
gen 8915
mp 106 1020 8916
intro 8917
dne 8918
intro 8919
gen 8920
gen 8921
mp 175 8824 8922
intro 8923
spec 129 1 1020
+ 112 5
= 8926 18
= 2109 112
= 2108 111
imp 8928 8929
= 7048 8
= 1802 5
imp 8931 8932
all 8933
spec 40 112 1020
spec 8934 17 8935
spec 8930 5 8936
+ 2108 17
= 8938 1
+ 1 462
+ 132 5
= 1 8941
= 8941 1
+ 372 5
= 8944 1
+ 5 2158
spec 3084 1 3085
spec 32 111 8947
+ 17 2108
= 8949 25
refl 3082
law 8951
subst 8950 112 2158 8562 8952
+ 17 127
= 6900 8954
spec 3218 111 3219
spec 8955 1 8956
subst 8945 3082 8946 8953 8957
subst 8945 8946 8940 8948 8958
= 8941 13
refl 158
law 8961
subst 8960 134 462 6729 8962
subst 8943 6891 8940 8959 8963
subst 8942 158 8940 8964 8962
+ 2158 5
+ 6784 17
= 8967 1
+ 1 134
+ 5 132
= 8970 8
refl 8969
law 8972
subst 8971 134 462 6729 8973
+ 6784 1
= 8975 2087
spec 22 111 8851
spec 8976 5 8977
subst 8968 8969 8940 8974 8978
= 8938 42
refl 8926
law 8981
subst 8980 112 2158 8562 8982
subst 8939 8966 8940 8979 8983
subst 8939 8940 158 8965 8984
subst 8939 158 18 1020 8985
mp 8927 8937 8986
mp 113 8925 8987
intro 8988
mp 131 1020 8989
intro 8990
gen 8991
mp 161 1020 8992
intro 8993
dne 8994
intro 8995
gen 8996
gen 8997
gen 8998
mp 166 8924 8999
intro 9000
* 373 111
+ 9002 1
= 9003 145
imp 9004 83
all 9005
imp 9006 83
* 680 126
+ 9008 1
= 9009 9002
imp 9010 83
all 9011
imp 9012 83
* 5 111
+ 9014 402
+ 9002 9015
= 9016 145
spec 9011 9015 1020
* 17 126
+ 9019 64
+ 9008 9020
= 9021 5348
= 1 7061
refl 7049
law 9024
subst 9023 7049 126 1020 9025
subst 1379 126 7049 9026 5756
* 7061 5
+ 9019 9028
+ 9008 9029
* 7061 1
= 9030 9031
= 1 2108
refl 112
law 9034
subst 9033 112 17 1020 9035
subst 265 17 112 9036 6290
= 9030 1
* 111 373
+ 9014 9039
+ 2070 9040
+ 64 9041
* 7049 112
* 7061 2108
= 1 9044
= 9044 1
* 6791 2158
* 1309 6784
= 9048 1
+ 64 9014
+ 2070 9039
+ 9050 9051
* 5 17
+ 9053 9019
* 126 680
+ 2077 9055
+ 9054 9056
= 9057 1
+ 9014 9051
+ 64 9059
+ 9019 9056
+ 9053 9061
+ 9053 1
= 9062 9063
+ 9019 2082
+ 9019 1
+ 2077 9066
= 9065 9067
+ 9039 8
+ 9039 1
+ 5 9070
= 9069 9071
all 9072
spec 34 9014 1020
spec 9073 2070 9074
spec 9068 9039 9075
refl 9060
law 9077
subst 9064 9059 9041 9076 9078
+ 9054 1
+ 9053 9066
= 9080 9081
* 17 111
+ 9083 5
+ 9084 1
+ 9083 8
= 9085 9086
all 9087
spec 23 64 1020
spec 9088 9014 9089
spec 9082 9051 9090
subst 9058 9060 9042 9079 9091
* 5 2158
* 373 2158
+ 9093 9094
* 17 6784
* 680 6784
+ 9096 9097
= 9098 1
+ 9050 9094
+ 9054 9097
= 9101 9080
= 9097 1
+ 377 9002
+ 681 9008
= 9105 1
+ 2070 9002
+ 2077 9008
= 9108 2082
spec 2120 111 2121
refl 9107
law 9111
subst 9109 9002 9039 9110 9112
+ 1 9008
= 9105 9114
refl 9104
law 9116
subst 9115 377 2070 2122 9117
subst 9106 9107 9051 9113 9118
* 680 8
+ 681 683
= 9120 9121
spec 7913 1 7914
spec 9122 111 9123
subst 9103 9104 9051 9119 9124
refl 9100
law 9126
subst 9102 9094 9051 9125 9127
+ 1 9097
= 9098 9129
= 9096 1
+ 59 9014
+ 69 9019
+ 1 9019
= 9133 9134
= 70 3274
spec 66 5 1020
spec 9136 1 9137
refl 9132
law 9139
subst 9135 59 64 9138 9140
* 111 8
+ 147 271
= 9142 9143
all 9144
spec 74 5 1020
spec 9145 1 9146
spec 72 111 9147
subst 9131 9132 9050 9141 9148
refl 9095
law 9150
subst 9130 9093 9050 9149 9151
subst 9099 9100 9052 9128 9152
* 1309 1
+ 70 683
= 9154 9155
* 134 1
+ 271 59
= 9157 9158
all 9159
spec 80 5 1020
spec 9160 373 9161
spec 9156 2158 9162
subst 9049 9095 9052 9153 9163
subst 9049 9052 9042 9092 9164
* 6791 112
* 1309 2108
= 9167 9154
refl 9166
law 9169
subst 9168 112 2158 8562 9170
* 1 2108
= 9044 9172
spec 6510 5 6511
refl 9043
law 9175
subst 9173 7049 6791 9174 9176
subst 9046 9166 9047 9171 9177
subst 9046 9047 9042 9165 9178
subst 9045 9043 9042 9179 9176
+ 2070 9014
+ 64 9181
+ 9039 9182
+ 2077 9019
+ 9053 9184
+ 9055 9185
= 9186 1
+ 9039 9181
+ 64 9188
+ 9055 9184
+ 9053 9190
= 9191 9063
= 9190 1
+ 9039 9014
+ 2070 9194
+ 9055 9019
+ 2077 9196
= 9197 2082
+ 9055 1
+ 1 9055
= 9199 9200
spec 15 9039 1020
spec 9201 9014 9202
refl 9195
law 9204
subst 9198 9194 9040 9203 9205
+ 9055 2082
+ 2077 9199
= 9207 9208
* 373 1078
+ 9210 8
+ 9210 1
+ 5 9212
= 9211 9213
all 9214
spec 34 9039 1020
spec 9215 2070 9216
spec 9209 9014 9217
subst 9193 9195 9041 9206 9218
refl 9189
law 9220
subst 9192 9188 9041 9219 9221
+ 9055 9063
+ 9053 9199
= 9223 9224
spec 9215 64 9216
spec 9225 9181 9226
subst 9187 9189 9042 9222 9227
* 7049 1
+ 9014 9229
+ 9039 9230
+ 9055 9029
= 9232 9199
= 9029 1
+ 64 2070
+ 9014 9235
+ 9053 2077
+ 9019 9237
= 9238 1
+ 9014 2070
+ 64 9240
+ 9019 2077
+ 9053 9242
= 9243 9063
= 9066 9134
spec 15 9014 1020
spec 9245 2070 9246
refl 9241
law 9248
subst 9244 9240 9181 9247 9249
+ 9019 9063
= 9251 9081
spec 9073 64 9074
spec 9252 2070 9253
subst 9239 9241 9182 9250 9254
= 9029 9066
= 9028 1
* 6791 1
* 1309 5
= 9259 1
+ 59 377
+ 69 681
= 9262 1
+ 64 377
+ 9053 681
= 9265 9063
refl 9264
law 9267
subst 9266 377 2070 2122 9268
= 9262 2126
refl 9261
law 9271
subst 9270 59 64 9138 9272
subst 9263 9264 9235 9269 9273
spec 9156 1 9162
subst 9260 9261 9235 9274 9275
= 9028 64
refl 9229
law 9278
subst 9277 7049 6791 9174 9279
subst 9257 9258 9235 9276 9280
refl 9230
law 9282
subst 9256 9229 9235 9281 9283
subst 9234 9236 9182 9255 9284
refl 9231
law 9286
subst 9233 9230 9182 9285 9287
+ 1 9029
= 9030 9289
+ 9002 9230
refl 9291
law 9292
subst 9290 9002 9039 9110 9293
subst 9038 9231 9183 9288 9294
subst 9038 9183 9042 9228 9295
subst 9038 9042 9043 9180 9296
subst 9032 112 17 9037 9297
subst 9022 7049 126 9027 9298
mp 9017 9018 9299
intro 9300
mp 9013 1020 9301
intro 9302
gen 9303
mp 115 1020 9304
intro 9305
dne 9306
mp 9007 1020 9307
intro 9308
gen 9309
mp 130 1020 9310
intro 9311
dne 9312
intro 9313
intro 9314
gen 9315
gen 9316
gen 9317
gen 9318
mp 157 9001 9319
intro 9320
+ 2031 1
= 9322 132
imp 9323 83
all 9324
imp 9325 83
+ 2041 1
= 9327 2031
imp 9328 83
all 9329
imp 9330 83
+ 2031 8
= 9332 132
spec 9329 8 1020
+ 2041 18
= 9335 2158
= 9335 7062
= 9335 1
+ 5 2223
+ 1 9339
+ 7049 112
+ 7061 2108
= 1 9342
= 9342 1
+ 6791 2158
+ 1309 6784
= 9346 1
+ 1 2223
+ 5 9348
spec 32 2223 8947
+ 373 2158
+ 5 9351
+ 680 6784
+ 17 9353
= 9354 25
= 9353 1
+ 1 2031
+ 5 2041
= 9358 8
spec 6510 111 6511
refl 9357
law 9361
subst 9359 2031 2223 9360 9362
+ 1078 8
+ 5 6639
= 9364 9365
all 9366
spec 34 373 1020
spec 9367 1 9368
spec 6395 111 9369
subst 9356 9357 9348 9363 9370
refl 9352
law 9372
subst 9355 9351 9348 9371 9373
+ 1309 1
+ 17 5616
= 9375 9376
spec 3218 373 3219
spec 9377 2158 9378
subst 9347 9352 9349 9374 9379
subst 9347 9349 9340 9350 9380
+ 6791 112
+ 1309 2108
= 9383 9375
refl 9382
law 9385
subst 9384 112 2158 8562 9386
+ 1 2108
= 9342 9388
refl 9341
law 9390
subst 9389 7049 6791 9174 9391
subst 9344 9382 9345 9387 9392
subst 9344 9345 9340 9381 9393
subst 9343 9341 9340 9394 9391
+ 2223 13
+ 7383 2779
= 9397 1
+ 1 6791
+ 111 9399
+ 5 1309
+ 126 9401
= 9402 1
+ 111 6791
+ 1 9404
+ 126 1309
+ 5 9406
= 9407 8
+ 126 25
= 9409 8954
spec 8572 5 8573
spec 9410 373 9411
refl 9405
law 9413
subst 9408 9404 9339 9412 9414
spec 8572 1 8573
spec 2088 6791 9416
subst 9403 9405 9340 9415 9417
+ 373 13
+ 111 9419
+ 680 2779
+ 126 9421
= 9422 127
= 9421 1
+ 1 7049
+ 5 7061
= 9426 8
refl 9425
law 9428
subst 9427 7049 6791 9174 9429
spec 6395 5 9369
subst 9424 9425 9399 9430 9431
refl 9420
law 9433
subst 9423 9419 9399 9432 9434
+ 7383 1
+ 126 5616
= 9436 9437
= 7671 8569
all 9439
spec 23 111 1020
spec 9440 373 9441
spec 9438 13 9442
subst 9398 9420 9400 9435 9443
subst 9398 9400 9340 9418 9444
+ 2223 8
+ 7383 18
= 9447 9436
refl 9446
law 9449
subst 9448 8 13 7626 9450
+ 1 18
= 9335 9452
refl 9332
law 9454
subst 9453 2031 2223 9360 9455
subst 9338 9446 9396 9451 9456
subst 9338 9396 9340 9445 9457
subst 9338 9340 9341 9395 9458
subst 9337 112 17 9037 9459
subst 9336 7049 126 9027 9460
mp 9333 9334 9461
intro 9462
mp 9331 1020 9463
intro 9464
gen 9465
mp 115 1020 9466
intro 9467
dne 9468
mp 9326 1020 9469
intro 9470
gen 9471
mp 130 1020 9472
intro 9473
dne 9474
intro 9475
intro 9476
gen 9477
gen 9478
gen 9479
gen 9480
mp 144 9321 9481
intro 9482
= 2086 17
spec 5613 8 1020
+ 373 18
= 9486 1
= 9486 13
= 1 1802
refl 2108
law 9490
subst 9489 2108 111 1020 9491
refl 111
law 9493
subst 1364 111 2108 9492 9494
+ 1 6784
+ 1802 5
= 1 9497
= 9497 1
+ 6912 5
= 9500 1
+ 5 2098
spec 32 126 8947
+ 17 7049
= 9504 25
spec 2191 1 2192
refl 2087
law 9507
subst 9505 127 2098 9506 9508
+ 17 2189
= 6913 9510
spec 3218 126 3219
spec 9511 1 9512
subst 9501 2087 9502 9509 9513
subst 9501 9502 9496 9503 9514
= 9497 13
spec 2191 5 2192
refl 2109
law 9518
subst 9516 2108 6784 9517 9519
subst 9499 8975 9496 9515 9520
subst 9498 2109 9496 9521 9519
+ 126 13
+ 373 2779
= 9524 1
+ 5 1802
= 9526 8
refl 9388
law 9528
subst 9527 2108 6784 9517 9529
spec 6396 1 6397
spec 8571 5 9531
subst 9525 9388 9496 9530 9532
= 9486 2189
refl 2086
law 9535
subst 9534 8 13 7626 9536
subst 9487 9523 9496 9533 9537
subst 9487 9496 2109 9522 9538
subst 9488 2108 111 9495 9539
subst 9487 112 17 9037 9540
mp 9484 9485 9541
intro 9542
mp 5615 1020 9543
intro 9544
gen 9545
mp 115 1020 9546
intro 9547
dne 9548
mp 4607 1020 9549
intro 9550
gen 9551
mp 115 1020 9552
intro 9553
dne 9554
intro 9555
intro 9556
gen 9557
gen 9558
gen 9559
mp 125 9483 9560
intro 9561
= 3170 1
spec 105 0 1020
= 3172 1
subst 9565 5 1 1020 3176
mp 9563 9564 9566
intro 9567
intro 9568
gen 9569
gen 9570
mp 110 9562 9571
intro 9572
= 3252 192
spec 99 51 1020
= 1 6
subst 9576 192 215 4702 8742
subst 4690 215 192 9577 4686
mp 9574 9575 9578
intro 9579
gen 9580
mp 102 9573 9581
intro 9582
spec 94 1 1020
mp 3 9584 5426
intro 9585
gen 9586
mp 97 9583 9587
intro 9588
= 2765 1
spec 89 0 1020
mp 9590 9591 4694
intro 9592
gen 9593
mp 92 9589 9594
intro 9595
* 1 0
= 9597 0
spec 84 0 1020
mul0 1
law 9600
mp 9598 9599 9601
intro 9602
gen 9603
mp 87 9596 9604
intro 9605
* 432 5
= 9607 1
* 1 18
* 5 432
= 9610 1
+ 3274 64
+ 9014 9053
= 9613 1
+ 70 64
+ 147 9053
= 9616 5202
spec 66 1 1020
spec 65 5 9618
refl 9615
law 9620
subst 9617 64 59 9619 9621
+ 1 9053
= 9613 9623
spec 65 17 9618
refl 9612
law 9626
subst 9624 3274 70 9625 9627
subst 9614 9615 77 9622 9628
* 5 112
+ 9014 59
= 9630 9631
spec 74 1 1020
spec 73 17 9633
spec 9632 5 9634
subst 9611 9612 77 9629 9635
* 432 1
* 1 432
= 9637 9638
spec 66 18 1020
spec 9639 1 9640
subst 9608 9609 77 9636 9641
gen 9642
gen 9643
gen 9644
mp 81 9606 9645
intro 9646
* 17 8765
* 17 192
+ 69 9649
= 9648 9650
imp 72 9651
all 9652
* 5 2765
+ 59 4199
= 9654 9655
ind 72
* 17 3170
= 9658 1
= 69 1
+ 59 0
+ 69 0
= 9662 250
= 1 4203
refl 4199
law 9665
subst 9664 4199 0 4211 9666
refl 9661
law 9668
subst 9663 0 4199 9667 9669
= 1 9662
add0 59
law 9672
subst 9671 9661 59 9673 9669
subst 9660 9661 9655 9670 9674
= 9658 70
refl 9654
law 9677
subst 9676 2765 1 4694 9678
subst 9659 59 9655 9675 9679
mp 9656 9657 9680
* 111 8779
= 9682 1
* 17 9
s 18
* 111 9685
= 9686 1
+ 68 17
* 111 18
+ 9689 111
= 9690 1
+ 71 17
+ 509 147
+ 9693 111
= 9694 1
+ 70 17
+ 69 9696
+ 147 111
+ 509 9698
= 9699 510
* 111 6
= 1 9701
mulS 17 1
law 9703
refl 9649
law 9705
subst 9702 9649 9696 9704 9706
refl 9697
law 9708
subst 9700 9696 9649 9707 9709
+ 9693 1
+ 509 5202
= 9711 9712
+ 5472 1
+ 564 8
= 9714 9715
all 9716
spec 23 69 1020
spec 9717 70 9718
spec 9713 17 9719
subst 9695 9697 9650 9710 9720
= 9690 2158
refl 9688
law 9723
subst 9722 68 71 1020 9724
subst 9691 9692 9650 9721 9725
mulS 17 8
law 9727
subst 9687 9688 9650 9726 9728
= 9682 271
addS 5 1
law 9731
refl 9648
law 9733
subst 9730 8765 9 9732 9734
subst 9683 9684 9650 9729 9735
intro 9736
gen 9737
mp 9653 9681 9738
gen 9739
gen 9740
mp 75 9647 9741
intro 9742
* 5 192
* 192 5
= 9744 9745
imp 65 9746
all 9747
= 9597 48
ind 65
= 4199 1
= 1 627
refl 48
law 9753
subst 9752 48 0 5124 9754
subst 9751 0 48 9755 9601
mp 9749 9750 9756
* 17 6
= 9758 1
+ 59 5
+ 69 17
= 9761 1
+ 64 5
* 6 17
= 1 9764
spec 62 1 1020
spec 61 5 9766
refl 9745
law 9768
subst 9765 9745 9763 9767 9769
= 9761 42
refl 9760
law 9772
subst 9771 59 64 1020 9773
subst 9762 9763 9745 9770 9774
mulS 5 1
law 9776
subst 9759 9760 9745 9775 9777
intro 9778
gen 9779
mp 9748 9757 9780
gen 9781
mp 67 9743 9782
intro 9783
* 6 192
+ 9744 192
= 9785 9786
imp 61 9787
all 9788
+ 9597 0
= 8328 9790
ind 61
= 8332 1
= 1 4200
add0 9597
law 9795
refl 9790
law 9797
subst 9794 9790 9597 9796 9798
= 1 4199
refl 9597
law 9801
subst 9800 9597 0 9601 9802
subst 3547 9597 9790 9799 9803
subst 9793 0 9790 9804 8336
mp 9791 9792 9805
* 167 6
= 9807 1
+ 5645 167
= 9809 1
+ 60 6
+ 69 5
+ 9812 167
= 9813 1
+ 60 5
s 9815
+ 9812 17
s 9817
= 9818 1
+ 9760 1
s 9820
+ 9761 5
s 9822
= 9823 1
+ 9760 192
+ 9761 6
= 9826 8767
= 1 9758
refl 9744
law 9829
subst 9828 9744 9760 9777 9830
refl 9825
law 9832
subst 9827 9760 9744 9831 9833
= 1 9826
addS 9760 1
law 9836
subst 9835 9825 9821 9837 9833
subst 9824 9825 9786 9834 9838
= 9818 192
+ 9812 1
+ 250 5
= 9841 9842
+ 5424 1
+ 510 5
= 9844 9845
all 9846
spec 29 59 1020
spec 9847 1 9848
spec 9843 5 9849
refl 9816
law 9851
subst 9840 9815 9820 9850 9852
subst 9819 9821 9786 9839 9853
addS 60 5
law 9855
subst 9814 9816 9786 9854 9856
= 9809 8771
subst 9858 58 60 1020 8463
subst 9810 9811 9786 9857 9859
mulS 6 1
law 9861
subst 9808 8461 9786 9860 9862
intro 9863
gen 9864
mp 9789 9806 9865
gen 9866
mp 63 9784 9867
intro 9868
* 51 192
= 9870 192
imp 56 9871
all 9872
* 51 0
= 9874 0
ind 56
mul0 51
law 9877
mp 9875 9876 9878
* 51 6
= 9880 1
+ 55 51
+ 3111 51
= 9883 1
+ 55 0
s 9885
+ 3111 0
s 9887
= 9888 1
s 55
s 3111
= 9891 192
refl 9890
law 9893
subst 9892 55 1 1020 9894
= 9888 192
add0 55
law 9897
refl 9886
law 9899
subst 9896 9885 55 9898 9900
subst 9889 9890 192 9895 9901
addS 55 0
law 9903
subst 9884 9886 192 9902 9904
mulS 51 1
law 9906
subst 9881 9882 192 9905 9907
intro 9908
gen 9909
mp 9873 9879 9910
mp 57 9869 9911
intro 9912
= 8048 1
+ 9597 1
+ 4199 5
= 9916 1
= 9916 13
refl 9915
law 9919
subst 9918 9597 0 9601 9920
subst 9917 2 1 5426 9921
mulS 1 0
law 9923
subst 9914 9915 1 9922 9924
gen 9925
mp 54 9913 9926
intro 9927
* 0 192
= 9929 0
imp 49 9930
all 9931
* 0 0
= 9933 0
ind 49
mul0 0
law 9936
mp 9934 9935 9937
* 0 6
= 9939 1
+ 48 0
+ 627 0
= 9942 1
add0 48
law 9944
subst 9943 48 0 1020 9945
mulS 0 1
law 9947
subst 9940 9941 0 9946 9948
intro 9949
gen 9950
mp 9932 9938 9951
mp 50 9928 9952
intro 9953
= 112 25
imp 9955 4239
= 127 8
imp 9957 1552
all 9958
spec 40 17 1020
spec 9959 5 9960
spec 9956 1 9961
= 462 1
spec 14 5 4685
subst 9963 13 8 9964 1020
subst 7147 42 8 9965 6440
mp 36 9962 9966
intro 9967
gen 9968
gen 9969
gen 9970
mp 47 9954 9971
intro 9972
+ 17 192
= 9974 8765
imp 9975 37
imp 38 9976
all 9977
= 3170 2765
imp 9979 103
ind 38
subst 9565 2765 1 4694 1020
subst 580 3170 1 9982 7257
intro 9983
mp 9980 9981 9984
= 8831 9
inj 25 8
law 9987
+ 111 6
= 9989 1
subst 9990 8765 9 9732 1020
= 1 9989
addS 17 1
law 9993
refl 9974
law 9995
subst 9992 9974 8831 9994 9996
subst 8834 9974 9 9991 9997
mp 9986 9988 9998
mp 36 1020 9999
intro 10000
intro 10001
gen 10002
mp 9978 9985 10003
gen 10004
gen 10005
mp 41 9973 10006
intro 10007
+ 111 18
= 10009 1
+ 432 5
= 10011 1
+ 2779 1
+ 17 112
= 449 10014
spec 3218 17 3219
spec 10015 1 10016
= 10011 13
refl 19
law 10019
subst 10018 18 2779 6872 10020
subst 10012 10013 31 10017 10021
= 1 10011
+ 432 1
+ 111 25
= 10024 10025
spec 2111 5 2112
spec 10026 1 10027
subst 10023 19 20 10028 10020
subst 10010 19 31 10022 10029
gen 10030
gen 10031
gen 10032
mp 35 10008 10033
intro 10034
+ 17 13
+ 134 17
= 1 10037
spec 2111 1 2112
spec 3217 5 10039
refl 26
law 10041
subst 10038 26 10036 10040 10042
= 10009 112
refl 20
law 10045
subst 10044 8 13 7626 10046
subst 10010 10036 26 10043 10047
subst 10012 20 26 10048 10028
gen 10049
gen 10050
gen 10051
mp 30 10035 10052
intro 10053
+ 18 192
+ 17 8765
= 10055 10056
imp 21 10057
all 10058
+ 8 0
+ 5 2765
= 10060 10061
ind 21
+ 18 0
= 10064 1
= 18 25
= 1 3170
refl 2765
law 10068
subst 10067 2765 1 4694 10069
subst 10066 1 2765 10070 7259
add0 8
law 10072
subst 10065 8 10061 10071 10073
mp 10062 10063 10074
+ 432 6
= 10076 1
s 19
s 10011
= 10079 1
s 20
s 10009
= 10082 1
+ 17 9
+ 111 9685
= 10085 112
= 1 8779
subst 10087 8765 9 9732 8808
refl 10084
law 10089
subst 10086 9 8765 10088 10090
= 1 10085
addS 17 8
law 10093
subst 10092 10084 10081 10094 10090
subst 10083 10084 10056 10091 10095
= 10079 192
refl 10078
law 10098
subst 10097 19 20 1020 10099
subst 10080 10081 10056 10096 10100
addS 18 1
law 10102
subst 10077 10078 10056 10101 10103
intro 10104
gen 10105
mp 10059 10075 10106
gen 10107
gen 10108
mp 24 10054 10109
intro 10110
+ 192 5
= 8765 10112
imp 14 10113
all 10114
= 2765 2
ind 14
= 1 7661
refl 2
law 10119
subst 10118 2 1 5426 10120
subst 9563 1 2 10121 4694
mp 10116 10117 10122
= 9685 1
s 13
+ 6 17
= 1 10126
spec 11 1 1020
spec 10 5 10128
refl 10112
law 10130
subst 10127 10112 10125 10129 10131
= 9685 192
refl 9
law 10134
subst 10133 8 13 1020 10135
subst 10124 10125 10112 10132 10136
subst 8780 9 10112 10137 9732
intro 10138
gen 10139
mp 10115 10123 10140
gen 10141
mp 16 10111 10142
intro 10143
+ 6 192
s 8765
= 10145 10146
imp 10 10147
all 10148
+ 192 0
= 10150 4691
ind 10
+ 6 0
= 10153 1
subst 8720 1 2765 10070 8742
add0 192
law 10156
subst 10154 192 4691 10155 10157
mp 10151 10152 10158
+ 167 6
= 10160 1
s 7
s 8781
= 10163 1
s 9
s 9685
= 10166 192
refl 10165
law 10168
subst 10167 9 8765 10088 10169
= 10163 192
refl 10162
law 10172
subst 10171 7 9 1020 10173
subst 10164 10165 10146 10170 10174
addS 6 1
law 10176
subst 10161 10162 10146 10175 10177
intro 10178
gen 10179
mp 10149 10159 10180
gen 10181
mp 12 10144 10182
intro 10183
+ 0 192
= 10185 192
imp 3 10186
all 10187
= 4206 0
ind 3
mp 10189 10190 4208
+ 0 6
= 10192 1
s 2
s 7661
= 10195 192
refl 10194
law 10197
subst 10196 2 1 1020 10198
addS 0 1
law 10200
subst 10193 10194 192 10199 10201
intro 10202
gen 10203
mp 10188 10191 10204
mp 4 10184 10205"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 7
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 7
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 7 result5
    (link Peanis.Theory.pa target part5.rest 7 result6
    (link Peanis.Theory.pa target part6.rest 5 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = (n0 + n1))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + n3) = (n0 + n1)) → False)) → False) → False)) → False)) → False)) → False) → ((n2 + n3) = (Nat.succ 0))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∀ n2 : Nat, (∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + n2) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = (n0 + n1))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + n3) = (n0 + n1)))))) → ((n2 + n3) = (Nat.succ 0))))))))) :=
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
