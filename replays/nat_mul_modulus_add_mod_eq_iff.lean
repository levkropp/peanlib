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
  peanis_table% "v n3
v n5
* 0 1
v n4
+ 2 3
v n1
* 1 5
+ 4 6
v n2
v n0
* 1 9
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
* 61 58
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
* 57 139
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
* 5 61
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
* 17 57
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
* 61 5
+ 17 281
= 280 282
spec 275 5 130
= 273 1
* 57 17
+ 61 286
= 1 287
= 287 1
+ 17 202
+ 61 1
+ 1 61
= 291 292
spec 15 17 130
spec 293 202 294
= 287 291
* 1 57
= 96 297
spec 47 61 130
spec 298 5 299
refl 282
law 301
subst 296 281 202 300 302
subst 289 290 203 295 303
subst 288 282 203 304 302
+ 203 0
add0 203
law 307
+ 271 1
= 273 309
mul0 61
law 311
refl 280
law 313
subst 310 279 0 312 314
subst 285 306 203 308 315
subst 285 203 282 305 316
mp 283 284 317
intro 318
mp 277 278 319
intro 320
mp 247 269 321
mp 138 239 322
mp 127 323 130
intro 324
mp 129 130 325
+ 58 144
= 153 327
imp 328 65
all 329
imp 330 65
imp 331 65
all 332
imp 333 65
imp 168 161
imp 334 335
* 58 171
+ 337 139
+ 338 172
= 339 175
imp 340 65
all 341
imp 342 65
imp 343 65
all 344
imp 345 65
= 339 184
imp 347 65
all 348
imp 349 65
imp 350 65
all 351
imp 352 65
imp 191 353
imp 346 354
all 355
spec 235 203 236
spec 356 17 357
spec 336 1 358
mp 247 359 321
mp 87 360 130
intro 361
mp 128 326 362
intro 363
gen 364
gen 365
gen 366
gen 367
intro 368
= 72 240
imp 370 65
all 371
imp 372 65
imp 373 65
all 374
imp 375 65
+ 57 140
= 377 327
imp 378 65
all 379
imp 380 65
imp 381 65
all 382
imp 383 65
spec 382 1 130
= 97 95
spec 371 5 130
* 58 17
+ 57 388
= 1 389
refl 95
law 391
subst 390 95 97 130 392
mp 386 387 393
intro 394
mp 373 385 395
intro 396
mp 384 130 397
intro 398
gen 399
mp 100 130 400
intro 401
dne 402
mp 376 130 403
intro 404
gen 405
mp 103 130 406
intro 407
dne 408
intro 409
gen 410
gen 411
gen 412
mp 117 369 413
intro 414
+ 61 144
= 141 416
imp 417 65
all 418
imp 419 65
imp 420 65
all 421
imp 422 65
+ 57 174
= 173 424
imp 425 65
all 426
imp 427 65
imp 428 65
all 429
imp 430 65
+ 58 172
= 432 424
imp 433 65
all 434
imp 435 65
imp 436 65
all 437
+ 171 205
+ 58 207
= 439 440
imp 441 65
all 442
imp 443 65
imp 444 65
all 445
imp 446 65
v n9
* 448 5
+ 204 449
* 448 1
+ 139 451
= 450 452
imp 453 65
all 454
imp 455 65
imp 456 65
all 457
imp 458 65
+ 57 17
* 204 460
+ 171 461
= 462 440
imp 463 65
all 464
imp 465 65
+ 61 5
spec 457 467 130
* 171 467
+ 139 469
* 171 25
+ 57 471
= 470 472
spec 464 25 130
= 462 1
* 171 61
+ 139 476
+ 477 172
* 204 57
+ 171 479
* 204 17
+ 480 481
= 482 1
* 171 17
+ 58 484
+ 485 172
* 204 61
+ 139 487
+ 488 481
= 489 1
+ 432 484
+ 139 481
+ 492 487
= 493 1
+ 424 484
+ 58 205
+ 496 487
= 497 1
* 1 171
* 17 171
+ 500 57
+ 499 501
* 204 467
+ 58 503
= 1 504
= 504 1
+ 499 500
+ 57 507
* 5 204
* 61 204
+ 509 510
+ 58 511
= 512 1
+ 57 500
+ 499 514
+ 58 510
+ 509 516
+ 509 1
= 517 518
+ 58 1
+ 1 58
= 520 521
spec 15 57 130
spec 522 500 523
refl 515
law 525
subst 519 514 501 524 526
+ 58 518
+ 509 520
= 528 529
+ 139 8
+ 139 1
+ 5 532
= 531 533
all 534
spec 34 57 130
spec 535 499 536
spec 530 500 537
subst 513 515 502 527 538
= 504 520
= 503 1
+ 1 17
* 171 542
+ 5 61
* 204 544
= 545 1
+ 174 484
+ 205 487
= 548 1
+ 499 484
+ 509 487
= 551 518
* 1 204
= 207 553
spec 47 171 130
spec 554 17 555
refl 550
law 557
subst 552 484 500 556 558
+ 1 487
= 548 560
spec 554 1 555
refl 547
law 563
subst 561 174 499 562 564
subst 549 550 507 559 565
* 204 8
+ 205 207
= 567 568
* 448 8
+ 449 451
= 570 571
all 572
spec 55 171 130
spec 573 1 574
spec 569 17 575
subst 546 547 507 566 576
= 503 207
spec 293 1 294
refl 471
law 580
subst 578 25 542 579 581
subst 541 543 507 577 582
refl 472
law 584
subst 540 471 507 583 585
subst 506 508 502 539 586
subst 505 472 502 587 585
+ 499 57
+ 589 500
+ 509 58
+ 591 510
= 592 1
+ 591 1
= 594 529
* 17 448
+ 596 5
+ 597 1
+ 596 8
= 598 599
all 600
spec 23 499 130
spec 601 57 602
spec 595 500 603
subst 593 515 502 527 604
+ 589 484
+ 591 487
= 607 594
refl 606
law 609
subst 608 484 500 556 610
= 497 560
= 496 1
+ 57 499
spec 522 499 523
= 496 520
refl 424
law 617
subst 616 174 499 562 618
subst 613 614 589 615 619
refl 495
law 621
subst 612 424 589 620 622
subst 498 606 590 611 623
subst 498 590 502 605 624
subst 498 502 472 588 625
= 493 560
refl 491
law 628
subst 627 432 424 130 629
subst 494 495 472 626 630
* 5 171
+ 500 58
+ 632 633
= 1 493
+ 632 58
+ 636 500
* 17 204
+ 638 139
+ 639 510
= 640 1
+ 58 500
+ 632 642
+ 139 510
+ 638 644
+ 638 1
= 645 646
+ 1 139
= 532 648
spec 15 58 130
spec 649 500 650
refl 643
law 652
subst 647 642 633 651 653
+ 639 1
+ 638 532
= 655 656
* 61 448
+ 658 5
+ 659 1
+ 658 8
= 660 661
all 662
spec 23 632 130
spec 663 58 664
spec 657 500 665
subst 641 643 634 654 666
+ 636 484
+ 639 487
= 669 655
refl 668
law 671
subst 670 484 500 556 672
= 492 1
+ 58 632
spec 649 632 650
= 492 532
spec 554 5 555
refl 432
law 679
subst 677 172 632 678 680
subst 674 675 636 676 681
subst 627 432 636 682 629
subst 494 668 637 673 683
subst 494 637 634 667 684
subst 635 491 634 685 629
+ 633 632
+ 510 139
+ 688 638
= 689 1
+ 500 636
+ 510 646
+ 510 1
+ 638 693
= 692 694
* 57 448
+ 696 8
+ 696 1
+ 5 698
= 697 699
all 700
spec 34 500 130
spec 701 632 702
spec 695 58 703
+ 500 675
+ 139 638
+ 510 706
= 707 693
refl 705
law 709
subst 708 675 636 676 710
+ 688 1
+ 510 532
= 712 713
+ 696 5
+ 715 1
= 716 697
all 717
spec 23 500 130
spec 718 58 719
spec 714 632 720
subst 690 705 691 711 721
subst 690 691 634 704 722
+ 633 172
+ 688 481
= 725 712
refl 724
law 727
subst 726 172 632 678 728
+ 1 481
= 489 730
= 488 1
= 488 532
refl 485
law 734
subst 733 484 500 556 735
subst 732 642 633 651 736
refl 486
law 738
subst 731 485 633 737 739
subst 490 724 687 729 740
subst 490 687 634 723 741
subst 490 634 491 686 742
subst 490 491 472 631 743
= 482 730
refl 478
law 746
subst 745 477 485 130 747
subst 483 486 472 744 748
* 61 171
+ 750 139
+ 632 751
= 1 482
+ 751 632
* 57 204
+ 755 171
+ 756 638
= 757 1
+ 632 139
+ 750 759
+ 755 646
+ 755 1
+ 638 762
= 761 763
* 58 448
+ 765 8
+ 765 1
+ 5 767
= 766 768
all 769
spec 34 750 130
spec 770 632 771
spec 764 139 772
+ 139 632
+ 750 774
+ 171 638
+ 755 776
= 777 762
+ 171 1
+ 1 171
= 779 780
spec 15 139 130
spec 781 632 782
refl 775
law 784
subst 778 774 759 783 785
+ 756 1
+ 755 779
= 787 788
+ 765 5
+ 790 1
= 791 766
all 792
spec 23 750 130
spec 793 139 794
spec 789 632 795
subst 758 775 760 786 796
subst 758 760 752 773 797
+ 751 172
+ 756 481
= 800 787
refl 799
law 802
subst 801 172 632 678 803
= 480 1
+ 139 750
spec 781 750 782
= 480 779
spec 554 61 555
refl 477
law 810
subst 808 476 750 809 811
subst 805 806 751 807 812
subst 745 477 751 813 747
subst 483 799 754 804 814
subst 483 754 752 798 815
subst 753 478 752 816 747
+ 632 750
+ 139 818
+ 638 755
+ 171 820
= 821 1
+ 632 806
+ 171 755
+ 638 824
= 825 646
refl 823
law 827
subst 826 806 751 807 828
+ 171 646
+ 638 779
= 830 831
+ 204 8
+ 204 1
+ 5 834
= 833 835
all 836
spec 34 139 130
spec 837 632 838
spec 832 750 839
subst 822 823 752 829 840
= 462 779
= 461 1
* 171 544
+ 17 57
* 204 845
= 846 1
+ 172 476
+ 481 479
= 849 1
+ 632 476
+ 638 479
= 852 646
refl 851
law 854
subst 853 476 750 809 855
+ 1 479
= 849 857
refl 848
law 859
subst 858 172 632 678 860
subst 850 851 818 856 861
* 204 25
+ 481 207
= 863 864
spec 573 5 574
spec 865 61 866
subst 847 848 818 862 867
= 461 207
+ 57 1
+ 1 57
= 870 871
spec 15 61 130
spec 872 5 873
refl 469
law 875
subst 869 467 544 874 876
subst 843 844 818 868 877
refl 470
law 879
subst 842 469 818 878 880
subst 475 819 752 841 881
subst 475 752 478 817 882
subst 475 478 472 749 883
mp 473 474 884
intro 885
mp 466 468 886
intro 887
mp 459 130 888
intro 889
gen 890
mp 435 130 891
intro 892
dne 893
mp 447 130 894
intro 895
gen 896
mp 438 130 897
intro 898
dne 899
mp 431 130 900
intro 901
gen 902
mp 67 130 903
intro 904
dne 905
mp 423 130 906
intro 907
gen 908
mp 70 130 909
intro 910
dne 911
intro 912
intro 913
gen 914
gen 915
gen 916
gen 917
mp 93 415 918
intro 919
s 1
+ 5 921
* 17 922
* 17 921
+ 50 924
= 923 925
imp 53 926
all 927
+ 1 0
* 5 929
* 5 0
+ 40 931
= 930 932
ind 53
+ 5 0
* 17 935
= 936 1
= 50 1
+ 40 0
+ 50 0
+ 50 1
= 940 941
* 17 0
= 1 943
mul0 5
law 945
refl 931
law 947
subst 944 931 0 946 948
refl 939
law 950
subst 942 0 931 949 951
= 1 940
add0 40
law 954
subst 953 939 40 955 951
subst 938 939 932 952 956
= 936 51
add0 1
law 959
refl 930
law 961
subst 958 929 1 960 962
subst 937 40 932 957 963
mp 933 934 964
+ 17 6
* 61 966
= 967 1
* 17 9
s 18
* 61 970
= 971 1
+ 49 17
* 61 18
+ 974 61
= 975 1
+ 52 17
* 61 17
+ 978 281
+ 979 61
= 980 1
+ 51 17
+ 50 982
+ 281 61
+ 978 984
+ 978 1
= 985 986
* 61 6
= 1 988
mulS 17 1
law 990
refl 924
law 992
subst 989 924 982 991 993
refl 983
law 995
subst 987 982 924 994 996
+ 979 1
+ 281 1
+ 978 999
= 998 1000
* 57 61
+ 1002 5
+ 1003 1
+ 1002 8
= 1004 1005
all 1006
spec 23 50 130
spec 1007 51 1008
spec 1001 17 1009
subst 981 983 925 997 1010
= 975 292
refl 973
law 1013
subst 1012 49 52 130 1014
subst 976 977 925 1011 1015
mulS 17 8
law 1017
subst 972 973 925 1016 1018
* 61 1
= 967 1020
addS 5 1
law 1022
refl 923
law 1024
subst 1021 922 9 1023 1025
subst 968 969 925 1019 1026
intro 1027
gen 1028
mp 928 965 1029
gen 1030
gen 1031
mp 56 920 1032
intro 1033
* 5 921
* 921 5
= 1035 1036
imp 46 1037
all 1038
* 1 0
= 1040 36
ind 46
= 931 1
* 0 5
= 1 1044
spec 37 1 130
refl 36
law 1047
subst 1045 36 0 1046 1048
mul0 1
law 1050
subst 1043 0 36 1049 1051
mp 1041 1042 1052
* 17 6
= 1054 1
+ 40 5
+ 50 17
= 1057 1
+ 45 5
* 6 17
= 1 1060
spec 43 1 130
spec 42 5 1062
refl 1036
law 1064
subst 1061 1036 1059 1063 1065
= 1057 542
refl 1056
law 1068
subst 1067 40 45 130 1069
subst 1058 1059 1036 1066 1070
mulS 5 1
law 1072
subst 1055 1056 1036 1071 1073
intro 1074
gen 1075
mp 1039 1053 1076
gen 1077
mp 48 1034 1078
intro 1079
* 6 921
+ 1035 921
= 1081 1082
imp 42 1083
all 1084
* 921 0
+ 1040 0
= 1086 1087
ind 42
* 6 0
= 1090 1
= 0 1
+ 931 0
= 1 1093
add0 1040
law 1095
refl 1087
law 1097
subst 1094 1087 1040 1096 1098
= 1 931
refl 1040
law 1101
subst 1100 1040 0 1051 1102
subst 1092 1040 1087 1099 1103
mul0 921
law 1105
subst 1091 0 1087 1104 1106
mp 1088 1089 1107
s 17
* 1109 6
= 1110 1
+ 39 6
* 1109 5
+ 1113 1109
= 1114 1
+ 41 6
+ 50 5
+ 1117 1109
= 1118 1
+ 41 5
s 1120
+ 1117 17
s 1122
= 1123 1
+ 1056 1
s 1125
+ 1057 5
s 1127
= 1128 1
+ 1056 921
+ 1057 6
+ 1 6
= 1131 1132
= 1 1054
refl 1035
law 1135
subst 1134 1035 1056 1073 1136
refl 1130
law 1138
subst 1133 1056 1035 1137 1139
= 1 1131
addS 1056 1
law 1142
subst 1141 1130 1126 1143 1139
subst 1129 1130 1082 1140 1144
= 1123 921
+ 1117 1
+ 941 5
= 1147 1148
+ 978 5
+ 1150 1
+ 986 5
= 1151 1152
all 1153
spec 29 40 130
spec 1154 1 1155
spec 1149 5 1156
refl 1121
law 1158
subst 1146 1120 1125 1157 1159
subst 1124 1126 1082 1145 1160
addS 41 5
law 1162
subst 1119 1121 1082 1161 1163
+ 1 1109
= 1114 1165
refl 1112
law 1167
subst 1166 39 41 130 1168
subst 1115 1116 1082 1164 1169
mulS 6 1
law 1171
subst 1111 1112 1082 1170 1172
intro 1173
gen 1174
mp 1085 1108 1175
gen 1176
mp 44 1080 1177
intro 1178
* 0 921
= 1180 0
imp 37 1181
all 1182
* 0 0
= 1184 0
ind 37
mul0 0
law 1187
mp 1185 1186 1188
* 0 6
= 1190 1
+ 36 0
+ 1044 0
= 1193 1
add0 36
law 1195
subst 1194 36 0 130 1196
mulS 0 1
law 1198
subst 1191 1192 0 1197 1199
intro 1200
gen 1201
mp 1183 1189 1202
mp 38 1179 1203
intro 1204
+ 61 18
= 1206 1
+ 61 17
+ 1208 5
= 1209 1
+ 5 17
+ 1211 1
+ 17 61
+ 1213 1
+ 17 291
= 1214 1215
+ 467 1
+ 61 8
= 1217 1218
all 1219
spec 23 5 130
spec 1220 17 1221
spec 1216 1 1222
= 1209 13
spec 293 5 294
refl 19
law 1226
subst 1224 18 1211 1225 1227
subst 1210 1212 31 1223 1228
= 1 1209
+ 1208 1
+ 61 25
= 1231 1232
+ 57 5
+ 1234 1
+ 57 8
= 1235 1236
all 1237
spec 23 17 130
spec 1238 5 1239
spec 1233 1 1240
subst 1230 19 20 1241 1227
subst 1207 19 31 1229 1242
gen 1243
gen 1244
gen 1245
mp 35 1205 1246
intro 1247
+ 17 13
+ 467 17
= 1 1250
spec 1238 1 1239
spec 1219 5 1252
refl 26
law 1254
subst 1251 26 1249 1253 1255
= 1206 291
= 25 542
spec 15 5 130
spec 1258 1 1259
refl 20
law 1261
subst 1257 8 13 1260 1262
subst 1207 1249 26 1256 1263
subst 1210 20 26 1264 1241
gen 1265
gen 1266
gen 1267
mp 30 1248 1268
intro 1269
+ 18 921
+ 17 922
= 1271 1272
imp 21 1273
all 1274
+ 8 0
+ 5 929
= 1276 1277
ind 21
+ 18 0
= 1280 1
= 18 25
= 1 935
refl 929
law 1284
subst 1283 929 1 960 1285
refl 8
law 1287
subst 1282 1 929 1286 1288
add0 8
law 1290
subst 1281 8 1277 1289 1291
mp 1278 1279 1292
+ 1208 6
= 1294 1
s 19
s 1209
= 1297 1
s 20
s 1206
= 1300 1
+ 17 9
+ 61 970
= 1303 291
= 1 966
refl 922
law 1306
subst 1305 922 9 1023 1307
refl 1302
law 1309
subst 1304 9 922 1308 1310
= 1 1303
addS 17 8
law 1313
subst 1312 1302 1299 1314 1310
subst 1301 1302 1272 1311 1315
= 1297 921
refl 1296
law 1318
subst 1317 19 20 130 1319
subst 1298 1299 1272 1316 1320
addS 18 1
law 1322
subst 1295 1296 1272 1321 1323
intro 1324
gen 1325
mp 1275 1293 1326
gen 1327
gen 1328
mp 24 1270 1329
intro 1330
+ 921 5
= 922 1332
imp 14 1333
all 1334
= 929 2
ind 14
= 935 1
+ 0 5
= 1 1339
spec 3 1 130
refl 2
law 1342
subst 1340 2 1 1341 1343
subst 1338 1 2 1344 960
mp 1336 1337 1345
= 966 1
= 970 1
s 13
+ 6 17
= 1 1350
spec 11 1 130
spec 10 5 1352
refl 1332
law 1354
subst 1351 1332 1349 1353 1355
= 970 921
refl 9
law 1358
subst 1357 8 13 130 1359
subst 1348 1349 1332 1356 1360
subst 1347 9 1332 1361 1023
intro 1362
gen 1363
mp 1335 1346 1364
gen 1365
mp 16 1331 1366
intro 1367
+ 6 921
s 922
= 1369 1370
imp 10 1371
all 1372
+ 921 0
s 929
= 1374 1375
ind 10
+ 6 0
= 1378 1
= 6 921
refl 921
law 1381
subst 1380 1 929 1286 1382
add0 921
law 1384
subst 1379 921 1375 1383 1385
mp 1376 1377 1386
+ 1109 6
= 1388 1
s 7
+ 1109 5
s 1391
= 1392 1
s 9
s 970
= 1395 921
refl 1394
law 1397
subst 1396 9 922 1308 1398
= 1392 921
refl 1390
law 1401
subst 1400 7 9 130 1402
subst 1393 1394 1370 1399 1403
addS 6 1
law 1405
subst 1389 1390 1370 1404 1406
intro 1407
gen 1408
mp 1373 1387 1409
gen 1410
mp 12 1368 1411
intro 1412
+ 0 921
= 1414 921
imp 3 1415
all 1416
+ 0 0
= 1418 0
ind 3
add0 0
law 1421
mp 1419 1420 1422
+ 0 6
= 1424 1
s 2
s 1339
= 1427 921
refl 1426
law 1429
subst 1428 2 1 130 1430
addS 0 1
law 1432
subst 1425 1426 921 1431 1433
intro 1434
gen 1435
mp 1417 1423 1436
mp 4 1413 1437"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((n2 * n0) + n1) + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((n2 * n0) + n1) + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (∃ n5 : Nat, ((((n2 * n0) + n1) + (n0 * n4)) = (n3 + (n0 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n3 + (n0 * n5)))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n3 + (n0 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((((n2 * n0) + n1) + (n0 * n4)) = (n3 + (n0 * n5))))))))))) :=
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
