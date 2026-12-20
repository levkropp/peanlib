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
  peanis_table% "v n5
v n3
* 0 1
v n4
+ 2 3
v n1
* 0 5
+ 4 6
v n2
v n0
* 0 9
+ 8 10
= 7 11
bot
imp 12 13
all 14
imp 15 13
imp 16 13
all 17
imp 18 13
+ 3 6
= 20 11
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
* 58 61
+ 118 57
+ 119 59
= 120 73
imp 121 65
all 122
imp 123 65
imp 124 65
all 125
imp 126 65
imp 87 127
imp 127 87
hyp
+ 119 62
= 60 131
imp 132 65
all 133
imp 134 65
imp 135 65
all 136
imp 137 65
v n6
* 139 5
+ 58 140
* 139 57
+ 142 58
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
* 61 5
+ 202 17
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
+ 57 62
= 120 240
imp 241 65
all 242
imp 243 65
imp 244 65
all 245
imp 246 65
+ 17 140
= 248 145
imp 249 65
all 250
imp 251 65
imp 252 65
all 253
imp 254 65
imp 161 255
+ 17 172
= 257 175
imp 258 65
all 259
imp 260 65
imp 261 65
all 262
imp 263 65
imp 191 264
all 265
spec 116 61 130
spec 266 203 267
spec 256 17 268
* 57 17
+ 270 61
* 57 0
+ 271 272
= 273 106
imp 274 65
all 275
imp 276 65
spec 245 0 130
* 61 0
+ 203 279
+ 17 202
= 280 281
spec 275 5 130
= 273 1
* 5 61
+ 285 17
+ 61 270
= 1 287
= 287 1
+ 17 285
+ 61 1
+ 1 61
= 291 292
spec 15 17 130
spec 293 285 294
= 287 291
* 1 57
= 96 297
spec 47 61 130
spec 298 5 299
refl 281
law 301
subst 296 202 285 300 302
subst 289 290 286 295 303
subst 288 281 286 304 302
+ 286 0
add0 286
law 307
+ 286 279
* 17 57
+ 310 61
+ 311 272
+ 311 1
= 312 313
mul0 61
law 315
refl 309
law 317
subst 314 279 0 316 318
+ 1 272
= 273 320
= 271 292
refl 203
law 323
subst 322 202 285 300 324
refl 280
law 326
subst 321 203 286 325 327
subst 284 309 306 319 328
subst 284 306 286 308 329
subst 284 286 281 305 330
mp 282 283 331
intro 332
mp 277 278 333
intro 334
mp 247 269 335
mp 138 239 336
mp 127 337 130
intro 338
mp 129 130 339
+ 58 144
= 153 341
imp 342 65
all 343
imp 344 65
imp 345 65
all 346
imp 347 65
imp 168 161
imp 348 349
* 171 58
+ 351 139
+ 352 172
= 353 175
imp 354 65
all 355
imp 356 65
imp 357 65
all 358
imp 359 65
= 353 184
imp 361 65
all 362
imp 363 65
imp 364 65
all 365
imp 366 65
imp 191 367
imp 360 368
all 369
spec 235 203 236
spec 370 17 371
spec 350 1 372
mp 247 373 335
mp 87 374 130
intro 375
mp 128 340 376
intro 377
gen 378
gen 379
gen 380
gen 381
intro 382
= 72 240
imp 384 65
all 385
imp 386 65
imp 387 65
all 388
imp 389 65
+ 57 140
= 391 341
imp 392 65
all 393
imp 394 65
imp 395 65
all 396
imp 397 65
spec 396 1 130
= 97 95
spec 385 5 130
* 58 17
+ 57 402
= 1 403
refl 95
law 405
subst 404 95 97 130 406
mp 400 401 407
intro 408
mp 387 399 409
intro 410
mp 398 130 411
intro 412
gen 413
mp 100 130 414
intro 415
dne 416
mp 390 130 417
intro 418
gen 419
mp 103 130 420
intro 421
dne 422
intro 423
gen 424
gen 425
gen 426
mp 117 383 427
intro 428
+ 61 144
= 141 430
imp 431 65
all 432
imp 433 65
imp 434 65
all 435
imp 436 65
+ 57 174
= 173 438
imp 439 65
all 440
imp 441 65
imp 442 65
all 443
imp 444 65
+ 58 172
= 446 438
imp 447 65
all 448
imp 449 65
imp 450 65
all 451
+ 171 205
+ 58 207
= 453 454
imp 455 65
all 456
imp 457 65
imp 458 65
all 459
imp 460 65
v n9
* 462 5
+ 204 463
* 462 1
+ 139 465
= 464 466
imp 467 65
all 468
imp 469 65
imp 470 65
all 471
imp 472 65
+ 57 17
* 204 474
+ 171 475
= 476 454
imp 477 65
all 478
imp 479 65
+ 61 5
spec 471 481 130
* 171 481
+ 139 483
* 171 25
+ 57 485
= 484 486
spec 478 25 130
= 476 1
* 171 61
+ 139 490
+ 491 172
* 204 57
+ 171 493
* 204 17
+ 494 495
= 496 1
* 171 17
+ 58 498
+ 499 172
* 204 61
+ 139 501
+ 502 495
= 503 1
+ 446 498
+ 139 495
+ 506 501
= 507 1
+ 438 498
+ 58 205
+ 510 501
= 511 1
* 1 171
* 17 171
+ 514 57
+ 513 515
* 204 481
+ 58 517
= 1 518
= 518 1
+ 513 514
+ 57 521
* 5 204
* 61 204
+ 523 524
+ 58 525
= 526 1
+ 57 514
+ 513 528
+ 58 524
+ 523 530
+ 523 1
= 531 532
+ 58 1
+ 1 58
= 534 535
spec 15 57 130
spec 536 514 537
refl 529
law 539
subst 533 528 515 538 540
+ 58 532
+ 523 534
= 542 543
+ 139 8
+ 139 1
+ 5 546
= 545 547
all 548
spec 34 57 130
spec 549 513 550
spec 544 514 551
subst 527 529 516 541 552
= 518 534
= 517 1
+ 1 17
* 171 556
+ 5 61
* 204 558
= 559 1
+ 174 498
+ 205 501
= 562 1
+ 513 498
+ 523 501
= 565 532
* 1 204
= 207 567
spec 47 171 130
spec 568 17 569
refl 564
law 571
subst 566 498 514 570 572
+ 1 501
= 562 574
spec 568 1 569
refl 561
law 577
subst 575 174 513 576 578
subst 563 564 521 573 579
* 204 8
+ 205 207
= 581 582
* 462 8
+ 463 465
= 584 585
all 586
spec 55 171 130
spec 587 1 588
spec 583 17 589
subst 560 561 521 580 590
= 517 207
spec 293 1 294
refl 485
law 594
subst 592 25 556 593 595
subst 555 557 521 591 596
refl 486
law 598
subst 554 485 521 597 599
subst 520 522 516 553 600
subst 519 486 516 601 599
+ 513 57
+ 603 514
+ 523 58
+ 605 524
= 606 1
+ 605 1
= 608 543
* 17 462
+ 610 5
+ 611 1
+ 610 8
= 612 613
all 614
spec 23 513 130
spec 615 57 616
spec 609 514 617
subst 607 529 516 541 618
+ 603 498
+ 605 501
= 621 608
refl 620
law 623
subst 622 498 514 570 624
= 511 574
= 510 1
+ 57 513
spec 536 513 537
= 510 534
refl 438
law 631
subst 630 174 513 576 632
subst 627 628 603 629 633
refl 509
law 635
subst 626 438 603 634 636
subst 512 620 604 625 637
subst 512 604 516 619 638
subst 512 516 486 602 639
= 507 574
refl 505
law 642
subst 641 446 438 130 643
subst 508 509 486 640 644
* 5 171
+ 514 58
+ 646 647
= 1 507
+ 646 58
+ 650 514
* 17 204
+ 652 139
+ 653 524
= 654 1
+ 58 514
+ 646 656
+ 139 524
+ 652 658
+ 652 1
= 659 660
+ 1 139
= 546 662
spec 15 58 130
spec 663 514 664
refl 657
law 666
subst 661 656 647 665 667
+ 653 1
+ 652 546
= 669 670
* 61 462
+ 672 5
+ 673 1
+ 672 8
= 674 675
all 676
spec 23 646 130
spec 677 58 678
spec 671 514 679
subst 655 657 648 668 680
+ 650 498
+ 653 501
= 683 669
refl 682
law 685
subst 684 498 514 570 686
= 506 1
+ 58 646
spec 663 646 664
= 506 546
spec 568 5 569
refl 446
law 693
subst 691 172 646 692 694
subst 688 689 650 690 695
subst 641 446 650 696 643
subst 508 682 651 687 697
subst 508 651 648 681 698
subst 649 505 648 699 643
+ 647 646
+ 524 139
+ 702 652
= 703 1
+ 514 650
+ 524 660
+ 524 1
+ 652 707
= 706 708
* 57 462
+ 710 8
+ 710 1
+ 5 712
= 711 713
all 714
spec 34 514 130
spec 715 646 716
spec 709 58 717
+ 514 689
+ 139 652
+ 524 720
= 721 707
refl 719
law 723
subst 722 689 650 690 724
+ 702 1
+ 524 546
= 726 727
+ 710 5
+ 729 1
= 730 711
all 731
spec 23 514 130
spec 732 58 733
spec 728 646 734
subst 704 719 705 725 735
subst 704 705 648 718 736
+ 647 172
+ 702 495
= 739 726
refl 738
law 741
subst 740 172 646 692 742
+ 1 495
= 503 744
= 502 1
= 502 546
refl 499
law 748
subst 747 498 514 570 749
subst 746 656 647 665 750
refl 500
law 752
subst 745 499 647 751 753
subst 504 738 701 743 754
subst 504 701 648 737 755
subst 504 648 505 700 756
subst 504 505 486 645 757
= 496 744
refl 492
law 760
subst 759 491 499 130 761
subst 497 500 486 758 762
* 61 171
+ 764 139
+ 646 765
= 1 496
+ 765 646
* 57 204
+ 769 171
+ 770 652
= 771 1
+ 646 139
+ 764 773
+ 769 660
+ 769 1
+ 652 776
= 775 777
* 58 462
+ 779 8
+ 779 1
+ 5 781
= 780 782
all 783
spec 34 764 130
spec 784 646 785
spec 778 139 786
+ 139 646
+ 764 788
+ 171 652
+ 769 790
= 791 776
+ 171 1
+ 1 171
= 793 794
spec 15 139 130
spec 795 646 796
refl 789
law 798
subst 792 788 773 797 799
+ 770 1
+ 769 793
= 801 802
+ 779 5
+ 804 1
= 805 780
all 806
spec 23 764 130
spec 807 139 808
spec 803 646 809
subst 772 789 774 800 810
subst 772 774 766 787 811
+ 765 172
+ 770 495
= 814 801
refl 813
law 816
subst 815 172 646 692 817
= 494 1
+ 139 764
spec 795 764 796
= 494 793
spec 568 61 569
refl 491
law 824
subst 822 490 764 823 825
subst 819 820 765 821 826
subst 759 491 765 827 761
subst 497 813 768 818 828
subst 497 768 766 812 829
subst 767 492 766 830 761
+ 646 764
+ 139 832
+ 652 769
+ 171 834
= 835 1
+ 646 820
+ 171 769
+ 652 838
= 839 660
refl 837
law 841
subst 840 820 765 821 842
+ 171 660
+ 652 793
= 844 845
+ 204 8
+ 204 1
+ 5 848
= 847 849
all 850
spec 34 139 130
spec 851 646 852
spec 846 764 853
subst 836 837 766 843 854
= 476 793
= 475 1
* 171 558
+ 17 57
* 204 859
= 860 1
+ 172 490
+ 495 493
= 863 1
+ 646 490
+ 652 493
= 866 660
refl 865
law 868
subst 867 490 764 823 869
+ 1 493
= 863 871
refl 862
law 873
subst 872 172 646 692 874
subst 864 865 832 870 875
* 204 25
+ 495 207
= 877 878
spec 587 5 588
spec 879 61 880
subst 861 862 832 876 881
= 475 207
+ 57 1
+ 1 57
= 884 885
spec 15 61 130
spec 886 5 887
refl 483
law 889
subst 883 481 558 888 890
subst 857 858 832 882 891
refl 484
law 893
subst 856 483 832 892 894
subst 489 833 766 855 895
subst 489 766 492 831 896
subst 489 492 486 763 897
mp 487 488 898
intro 899
mp 480 482 900
intro 901
mp 473 130 902
intro 903
gen 904
mp 449 130 905
intro 906
dne 907
mp 461 130 908
intro 909
gen 910
mp 452 130 911
intro 912
dne 913
mp 445 130 914
intro 915
gen 916
mp 67 130 917
intro 918
dne 919
mp 437 130 920
intro 921
gen 922
mp 70 130 923
intro 924
dne 925
intro 926
intro 927
gen 928
gen 929
gen 930
gen 931
mp 93 429 932
intro 933
s 1
+ 5 935
* 17 936
* 17 935
+ 50 938
= 937 939
imp 53 940
all 941
+ 1 0
* 5 943
* 5 0
+ 40 945
= 944 946
ind 53
+ 5 0
* 17 949
= 950 1
= 50 1
+ 40 0
+ 50 0
+ 50 1
= 954 955
* 17 0
= 1 957
mul0 5
law 959
refl 945
law 961
subst 958 945 0 960 962
refl 953
law 964
subst 956 0 945 963 965
= 1 954
add0 40
law 968
subst 967 953 40 969 965
subst 952 953 946 966 970
= 950 51
add0 1
law 973
refl 944
law 975
subst 972 943 1 974 976
subst 951 40 946 971 977
mp 947 948 978
+ 17 6
* 61 980
= 981 1
* 17 9
s 18
* 61 984
= 985 1
+ 49 17
* 61 18
+ 988 61
= 989 1
+ 52 17
* 61 17
+ 992 202
+ 993 61
= 994 1
+ 51 17
+ 50 996
+ 202 61
+ 992 998
+ 992 1
= 999 1000
* 61 6
= 1 1002
mulS 17 1
law 1004
refl 938
law 1006
subst 1003 938 996 1005 1007
refl 997
law 1009
subst 1001 996 938 1008 1010
+ 993 1
+ 202 1
+ 992 1013
= 1012 1014
* 57 61
+ 1016 5
+ 1017 1
+ 1016 8
= 1018 1019
all 1020
spec 23 50 130
spec 1021 51 1022
spec 1015 17 1023
subst 995 997 939 1011 1024
= 989 292
refl 987
law 1027
subst 1026 49 52 130 1028
subst 990 991 939 1025 1029
mulS 17 8
law 1031
subst 986 987 939 1030 1032
* 61 1
= 981 1034
addS 5 1
law 1036
refl 937
law 1038
subst 1035 936 9 1037 1039
subst 982 983 939 1033 1040
intro 1041
gen 1042
mp 942 979 1043
gen 1044
gen 1045
mp 56 934 1046
intro 1047
* 5 935
* 935 5
= 1049 1050
imp 46 1051
all 1052
* 1 0
= 1054 36
ind 46
= 945 1
* 0 5
= 1 1058
spec 37 1 130
refl 36
law 1061
subst 1059 36 0 1060 1062
mul0 1
law 1064
subst 1057 0 36 1063 1065
mp 1055 1056 1066
* 17 6
= 1068 1
+ 40 5
+ 50 17
= 1071 1
+ 45 5
* 6 17
= 1 1074
spec 43 1 130
spec 42 5 1076
refl 1050
law 1078
subst 1075 1050 1073 1077 1079
= 1071 556
refl 1070
law 1082
subst 1081 40 45 130 1083
subst 1072 1073 1050 1080 1084
mulS 5 1
law 1086
subst 1069 1070 1050 1085 1087
intro 1088
gen 1089
mp 1053 1067 1090
gen 1091
mp 48 1048 1092
intro 1093
* 6 935
+ 1049 935
= 1095 1096
imp 42 1097
all 1098
* 935 0
+ 1054 0
= 1100 1101
ind 42
* 6 0
= 1104 1
= 0 1
+ 945 0
= 1 1107
add0 1054
law 1109
refl 1101
law 1111
subst 1108 1101 1054 1110 1112
= 1 945
refl 1054
law 1115
subst 1114 1054 0 1065 1116
subst 1106 1054 1101 1113 1117
mul0 935
law 1119
subst 1105 0 1101 1118 1120
mp 1102 1103 1121
s 17
* 1123 6
= 1124 1
+ 39 6
* 1123 5
+ 1127 1123
= 1128 1
+ 41 6
+ 50 5
+ 1131 1123
= 1132 1
+ 41 5
s 1134
+ 1131 17
s 1136
= 1137 1
+ 1070 1
s 1139
+ 1071 5
s 1141
= 1142 1
+ 1070 935
+ 1071 6
+ 1 6
= 1145 1146
= 1 1068
refl 1049
law 1149
subst 1148 1049 1070 1087 1150
refl 1144
law 1152
subst 1147 1070 1049 1151 1153
= 1 1145
addS 1070 1
law 1156
subst 1155 1144 1140 1157 1153
subst 1143 1144 1096 1154 1158
= 1137 935
+ 1131 1
+ 955 5
= 1161 1162
+ 992 5
+ 1164 1
+ 1000 5
= 1165 1166
all 1167
spec 29 40 130
spec 1168 1 1169
spec 1163 5 1170
refl 1135
law 1172
subst 1160 1134 1139 1171 1173
subst 1138 1140 1096 1159 1174
addS 41 5
law 1176
subst 1133 1135 1096 1175 1177
+ 1 1123
= 1128 1179
refl 1126
law 1181
subst 1180 39 41 130 1182
subst 1129 1130 1096 1178 1183
mulS 6 1
law 1185
subst 1125 1126 1096 1184 1186
intro 1187
gen 1188
mp 1099 1122 1189
gen 1190
mp 44 1094 1191
intro 1192
* 0 935
= 1194 0
imp 37 1195
all 1196
* 0 0
= 1198 0
ind 37
mul0 0
law 1201
mp 1199 1200 1202
* 0 6
= 1204 1
+ 36 0
+ 1058 0
= 1207 1
add0 36
law 1209
subst 1208 36 0 130 1210
mulS 0 1
law 1212
subst 1205 1206 0 1211 1213
intro 1214
gen 1215
mp 1197 1203 1216
mp 38 1193 1217
intro 1218
+ 61 18
= 1220 1
+ 61 17
+ 1222 5
= 1223 1
+ 5 17
+ 1225 1
+ 17 61
+ 1227 1
+ 17 291
= 1228 1229
+ 481 1
+ 61 8
= 1231 1232
all 1233
spec 23 5 130
spec 1234 17 1235
spec 1230 1 1236
= 1223 13
spec 293 5 294
refl 19
law 1240
subst 1238 18 1225 1239 1241
subst 1224 1226 31 1237 1242
= 1 1223
+ 1222 1
+ 61 25
= 1245 1246
+ 57 5
+ 1248 1
+ 57 8
= 1249 1250
all 1251
spec 23 17 130
spec 1252 5 1253
spec 1247 1 1254
subst 1244 19 20 1255 1241
subst 1221 19 31 1243 1256
gen 1257
gen 1258
gen 1259
mp 35 1219 1260
intro 1261
+ 17 13
+ 481 17
= 1 1264
spec 1252 1 1253
spec 1233 5 1266
refl 26
law 1268
subst 1265 26 1263 1267 1269
= 1220 291
= 25 556
spec 15 5 130
spec 1272 1 1273
refl 20
law 1275
subst 1271 8 13 1274 1276
subst 1221 1263 26 1270 1277
subst 1224 20 26 1278 1255
gen 1279
gen 1280
gen 1281
mp 30 1262 1282
intro 1283
+ 18 935
+ 17 936
= 1285 1286
imp 21 1287
all 1288
+ 8 0
+ 5 943
= 1290 1291
ind 21
+ 18 0
= 1294 1
= 18 25
= 1 949
refl 943
law 1298
subst 1297 943 1 974 1299
refl 8
law 1301
subst 1296 1 943 1300 1302
add0 8
law 1304
subst 1295 8 1291 1303 1305
mp 1292 1293 1306
+ 1222 6
= 1308 1
s 19
s 1223
= 1311 1
s 20
s 1220
= 1314 1
+ 17 9
+ 61 984
= 1317 291
= 1 980
refl 936
law 1320
subst 1319 936 9 1037 1321
refl 1316
law 1323
subst 1318 9 936 1322 1324
= 1 1317
addS 17 8
law 1327
subst 1326 1316 1313 1328 1324
subst 1315 1316 1286 1325 1329
= 1311 935
refl 1310
law 1332
subst 1331 19 20 130 1333
subst 1312 1313 1286 1330 1334
addS 18 1
law 1336
subst 1309 1310 1286 1335 1337
intro 1338
gen 1339
mp 1289 1307 1340
gen 1341
gen 1342
mp 24 1284 1343
intro 1344
+ 935 5
= 936 1346
imp 14 1347
all 1348
= 943 2
ind 14
= 949 1
+ 0 5
= 1 1353
spec 3 1 130
refl 2
law 1356
subst 1354 2 1 1355 1357
subst 1352 1 2 1358 974
mp 1350 1351 1359
= 980 1
= 984 1
s 13
+ 6 17
= 1 1364
spec 11 1 130
spec 10 5 1366
refl 1346
law 1368
subst 1365 1346 1363 1367 1369
= 984 935
refl 9
law 1372
subst 1371 8 13 130 1373
subst 1362 1363 1346 1370 1374
subst 1361 9 1346 1375 1037
intro 1376
gen 1377
mp 1349 1360 1378
gen 1379
mp 16 1345 1380
intro 1381
+ 6 935
s 936
= 1383 1384
imp 10 1385
all 1386
+ 935 0
s 943
= 1388 1389
ind 10
+ 6 0
= 1392 1
= 6 935
refl 935
law 1395
subst 1394 1 943 1300 1396
add0 935
law 1398
subst 1393 935 1389 1397 1399
mp 1390 1391 1400
+ 1123 6
= 1402 1
s 7
+ 1123 5
s 1405
= 1406 1
s 9
s 984
= 1409 935
refl 1408
law 1411
subst 1410 9 936 1322 1412
= 1406 935
refl 1404
law 1415
subst 1414 7 9 130 1416
subst 1407 1408 1384 1413 1417
addS 6 1
law 1419
subst 1403 1404 1384 1418 1420
intro 1421
gen 1422
mp 1387 1401 1423
gen 1424
mp 12 1382 1425
intro 1426
+ 0 935
= 1428 935
imp 3 1429
all 1430
+ 0 0
= 1432 0
ind 3
add0 0
law 1435
mp 1433 1434 1436
+ 0 6
= 1438 1
s 2
s 1353
= 1441 935
refl 1440
law 1443
subst 1442 2 1 130 1444
addS 0 1
law 1446
subst 1439 1440 935 1445 1447
intro 1448
gen 1449
mp 1431 1437 1450
mp 4 1427 1451"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((n0 * n2) + n1) + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((n0 * n2) + n1) + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (∃ n5 : Nat, ((((n0 * n2) + n1) + (n0 * n4)) = (n3 + (n0 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n3 + (n0 * n5)))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n3 + (n0 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((((n0 * n2) + n1) + (n0 * n4)) = (n3 + (n0 * n5))))))))))) :=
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
