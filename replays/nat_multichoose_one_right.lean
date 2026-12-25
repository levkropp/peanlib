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
  peanis_table% "z
s 0
v n0
+ 1 2
v n3
+ 4 1
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n2
+ 11 1
= 3 12
imp 10 13
+ 5 2
= 15 1
imp 16 7
all 17
imp 18 7
= 2 0
imp 19 20
imp 21 7
imp 14 22
imp 23 7
v n1
s 25
+ 26 2
= 27 1
imp 28 7
all 29
imp 30 7
= 25 0
imp 31 32
= 3 25
imp 34 7
all 35
imp 36 7
+ 1 4
v n4
= 38 39
s 1
+ 41 2
* 1 25
s 43
= 42 44
imp 45 7
all 46
imp 47 7
* 2 44
+ 49 1
= 11 50
imp 51 7
all 52
imp 53 7
imp 54 7
imp 48 55
imp 56 7
s 11
+ 58 2
v n9
= 59 60
imp 61 7
all 62
imp 63 7
* 58 4
s 65
= 27 66
imp 67 7
all 68
imp 69 7
* 2 66
+ 71 25
= 39 72
imp 73 7
all 74
imp 75 7
imp 76 7
imp 70 77
imp 78 7
* 58 25
s 80
+ 81 2
s 58
* 83 4
s 84
= 82 85
imp 86 7
all 87
imp 88 7
* 2 85
+ 90 80
= 39 91
imp 92 7
all 93
imp 94 7
imp 95 7
imp 89 96
imp 97 7
imp 79 98
imp 64 99
all 100
all 101
v n5
s 103
+ 104 2
v n7
s 106
* 107 25
s 108
= 105 109
imp 110 7
all 111
imp 112 7
* 2 109
+ 114 103
= 11 115
imp 116 7
all 117
imp 118 7
imp 119 7
imp 113 120
imp 121 7
imp 122 7
imp 102 123
imp 124 7
imp 125 7
imp 57 126
imp 127 7
imp 128 7
all 129
imp 130 7
imp 131 7
all 132
imp 133 7
= 59 1
imp 135 7
all 136
imp 137 7
imp 138 99
all 139
all 140
s 39
+ 142 2
* 41 25
s 144
= 143 145
imp 146 7
all 147
imp 148 7
* 2 145
+ 150 39
= 11 151
imp 152 7
all 153
imp 154 7
imp 155 7
imp 149 156
imp 157 7
imp 158 7
imp 141 159
imp 160 7
imp 161 7
imp 57 162
imp 163 7
imp 164 7
all 165
imp 166 7
imp 167 7
all 168
imp 169 7
v n8
= 59 171
imp 172 7
all 173
imp 174 7
imp 175 99
all 176
all 177
s 4
+ 179 2
v n6
s 181
* 182 25
s 183
= 180 184
imp 185 7
all 186
imp 187 7
* 2 184
+ 189 4
= 11 190
imp 191 7
all 192
imp 193 7
imp 194 7
imp 188 195
imp 196 7
imp 197 7
imp 178 198
imp 199 7
imp 200 7
imp 57 201
imp 202 7
imp 203 7
all 204
imp 205 7
imp 206 7
all 207
imp 208 7
* 25 2
* 210 103
= 211 11
imp 212 7
imp 209 213
imp 214 7
imp 215 7
imp 170 216
imp 217 7
imp 218 7
imp 134 219
imp 220 7
imp 221 7
imp 40 222
imp 223 7
imp 224 7
all 225
imp 226 7
imp 227 7
all 228
imp 229 7
imp 230 7
all 231
imp 232 7
imp 233 7
all 234
imp 235 7
imp 37 236
imp 237 7
imp 33 238
imp 239 7
imp 240 7
imp 24 241
imp 242 7
imp 243 7
all 244
imp 245 7
= 2 25
imp 246 247
all 248
all 249"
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
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
imp 186 89
imp 238 204
all 239
all 240
s 51
+ 242 1
* 51 5
s 244
= 243 245
imp 246 89
all 247
imp 248 89
* 1 245
+ 250 51
= 17 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 249 256
imp 257 89
= 169 0
imp 259 89
all 260
imp 261 89
* 168 112
s 263
= 7 264
imp 265 89
all 266
imp 267 89
* 1 264
+ 269 5
= 127 270
imp 271 89
all 272
imp 273 89
imp 274 89
imp 268 275
imp 276 89
* 168 5
s 278
+ 279 1
s 168
* 281 112
s 282
= 280 283
imp 284 89
all 285
imp 286 89
* 1 283
+ 288 278
= 127 289
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 277 296
imp 262 297
all 298
all 299
imp 258 89
imp 300 301
imp 302 89
imp 303 89
imp 258 304
imp 305 89
imp 306 89
all 307
imp 308 89
imp 309 89
all 310
imp 311 89
+ 51 1
= 313 6
imp 314 89
all 315
imp 316 89
all 317
= 313 17
imp 319 89
all 320
imp 321 89
= 313 5
imp 323 89
all 324
imp 325 89
= 313 69
imp 327 89
all 328
imp 329 89
imp 326 330
imp 322 331
all 332
all 333
* 112 1
= 335 17
imp 336 89
all 337
imp 338 89
= 335 69
imp 340 89
all 341
imp 342 89
imp 339 343
all 344
all 345
all 346
imp 173 108
all 348
all 349
= 25 69
imp 351 89
all 352
imp 353 89
imp 326 354
all 355
all 356
= 8 112
imp 358 89
all 359
imp 360 89
= 59 17
imp 362 89
all 363
imp 364 89
imp 361 365
imp 326 366
all 367
imp 121 89
imp 368 369
imp 370 89
imp 371 89
imp 326 372
imp 373 89
imp 374 89
all 375
imp 376 89
all 377
all 378
s 112
= 7 380
imp 381 89
all 382
imp 383 89
* 380 1
+ 385 5
= 386 17
imp 387 89
all 388
imp 389 89
imp 390 89
imp 384 391
imp 392 89
imp 393 89
all 394
imp 395 89
all 396
all 397
* 264 1
+ 399 5
= 400 127
imp 401 89
all 402
imp 403 89
imp 404 89
imp 268 405
imp 406 89
imp 407 277
all 408
all 409
all 410
all 411
imp 277 89
all 413
imp 414 89
all 415
all 416
all 417
imp 326 197
all 419
* 5 5
* 5 421
s 422
= 58 423
imp 424 89
all 425
imp 426 89
imp 326 427
all 428
* 112 17
* 430 59
* 148 70
= 431 432
all 433
all 434
all 435
all 436
= 313 127
imp 438 89
all 439
imp 440 89
= 8 127
imp 442 89
all 443
imp 444 89
v n5
= 59 446
imp 447 89
all 448
imp 449 89
imp 445 450
imp 326 451
all 452
= 25 112
imp 454 89
all 455
imp 456 89
* 168 446
s 458
* 459 5
* 380 446
s 461
* 462 1
s 463
= 460 464
imp 465 89
all 466
imp 467 89
imp 468 89
all 469
imp 470 89
imp 234 471
imp 457 472
imp 453 473
imp 441 474
all 475
all 476
all 477
all 478
s 70
* 5 480
+ 481 1
* 17 482
s 483
s 69
* 485 480
= 484 486
all 487
all 488
all 489
= 59 112
imp 491 89
all 492
imp 493 89
imp 204 494
imp 326 495
all 496
= 7 112
imp 498 89
all 499
imp 500 89
* 6 127
s 502
* 503 1
* 380 127
s 505
* 506 17
s 507
= 504 508
imp 509 89
all 510
imp 511 89
imp 501 512
all 513
imp 514 89
all 515
imp 516 89
imp 497 517
imp 322 518
all 519
all 520
s 385
+ 430 5
* 522 523
+ 17 524
* 1 523
+ 526 17
* 527 380
+ 528 5
= 525 529
all 530
all 531
all 532
all 533
= 169 506
imp 535 89
all 536
imp 537 89
* 1 506
+ 539 17
= 446 540
imp 541 89
all 542
imp 543 89
imp 544 89
imp 538 545
imp 546 89
* 506 1
= 548 5
imp 549 89
all 550
imp 551 89
+ 446 5
= 553 540
imp 554 89
all 555
imp 556 89
imp 557 89
imp 538 558
imp 559 89
imp 552 560
imp 547 561
all 562
all 563
all 564
all 565
all 566
= 313 112
imp 568 89
all 569
imp 570 89
= 59 127
imp 572 89
all 573
imp 574 89
imp 361 575
imp 326 576
all 577
= 5 540
imp 579 89
all 580
imp 581 89
imp 582 89
imp 538 583
imp 584 89
= 169 446
imp 586 89
all 587
imp 588 89
v n6
* 168 590
s 591
= 7 592
imp 593 89
all 594
imp 595 89
v n7
* 1 592
+ 598 5
= 597 599
imp 600 89
all 601
imp 602 89
imp 603 89
imp 596 604
imp 605 89
= 112 599
imp 607 89
all 608
imp 609 89
imp 610 89
imp 596 611
imp 612 89
imp 606 613
imp 589 614
all 615
all 616
imp 617 89
imp 585 618
imp 619 89
imp 620 89
all 621
imp 622 89
imp 361 623
imp 578 624
imp 571 625
all 626
all 627
all 628
all 629
imp 277 445
all 631
all 632
all 633
all 634
s 127
+ 636 1
s 446
= 637 638
imp 639 89
all 640
imp 641 89
* 636 5
+ 643 112
= 644 446
* 636 1
+ 646 17
= 647 446
imp 648 204
imp 645 649
imp 642 650
all 651
all 652
all 653
all 654
all 655
all 656
= 169 380
imp 658 89
all 659
imp 660 89
+ 385 17
= 662 127
imp 663 89
all 664
imp 665 89
imp 666 89
imp 661 667
imp 668 89
= 386 127
imp 670 89
all 671
imp 672 89
imp 673 89
imp 384 674
imp 675 89
imp 676 104
imp 669 677
all 678
all 679
all 680
all 681
imp 277 407
all 683
all 684
all 685
all 686
= 7 506
imp 688 89
all 689
imp 690 89
+ 539 5
= 446 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 691 697
imp 698 89
imp 699 104
imp 547 700
all 701
all 702
all 703
all 704
all 705
= 128 5
imp 707 89
all 708
imp 709 89
* 168 127
s 711
= 7 712
imp 713 89
all 714
imp 715 89
* 1 712
+ 717 5
= 112 718
imp 719 89
all 720
imp 721 89
imp 722 89
imp 716 723
imp 724 89
imp 606 725
imp 589 726
all 727
all 728
imp 729 89
all 730
imp 731 89
imp 710 732
imp 368 733
imp 326 734
all 735
all 736
all 737
all 738
+ 380 1
s 643
= 740 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 112
= 17 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
= 169 590
imp 755 89
all 756
imp 757 89
* 168 597
s 759
= 7 760
imp 761 89
all 762
imp 763 89
v n8
* 1 760
+ 766 5
= 765 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 764 772
imp 773 89
imp 774 277
imp 758 775
all 776
all 777
imp 778 89
imp 754 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
all 787
all 788
all 789
all 790
* 168 765
s 792
= 7 793
imp 794 89
all 795
imp 796 89
v n9
* 1 793
+ 799 5
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 797 805
imp 806 89
imp 807 606
imp 589 808
all 809
all 810
= 169 112
imp 812 89
all 813
imp 814 89
= 446 718
imp 816 89
all 817
imp 818 89
imp 819 89
imp 716 820
imp 821 89
imp 822 606
imp 815 823
imp 811 824
all 825
all 826
all 827
all 828
all 829
all 830
all 831
imp 758 297
all 833
all 834
imp 754 89
imp 835 836
imp 837 89
imp 838 89
imp 258 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
s 590
= 169 848
imp 849 89
all 850
imp 851 89
imp 852 297
all 853
all 854
* 636 112
s 856
+ 857 1
s 636
* 859 5
s 860
= 858 861
imp 862 89
all 863
imp 864 89
* 1 861
+ 866 856
= 17 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 865 872
imp 873 89
imp 874 89
imp 855 875
imp 876 89
imp 877 89
imp 258 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 847 886
all 887
all 888
imp 847 89
all 890
imp 891 89
all 892
= 740 245
imp 894 89
all 895
imp 896 89
+ 250 112
= 17 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 897 903
imp 904 89
imp 905 89
imp 300 906
imp 907 89
imp 908 89
imp 258 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 89
all 915
imp 916 89
= 1 51
imp 917 918
all 919
= 740 861
imp 921 89
all 922
imp 923 89
+ 866 112
= 17 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 932 89
imp 855 933
imp 934 89
imp 935 89
imp 258 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
= 169 597
imp 945 89
all 946
imp 947 89
imp 948 297
all 949
all 950
* 638 5
s 952
= 740 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 112
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 951 967
imp 968 89
imp 969 89
imp 258 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
* 168 1
= 5 979
imp 980 89
imp 978 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 944 986
all 987
all 988
imp 847 326
all 990
all 991
= 637 953
imp 993 89
all 994
imp 995 89
+ 958 127
= 17 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 996 1002
imp 1003 89
imp 1004 89
imp 951 1005
imp 1006 89
imp 1007 89
imp 258 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 978 104
imp 1016 1017
all 1018
all 1019
all 1020
s 597
+ 1022 1
= 1023 590
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 590 1
= 1030 597
imp 1031 89
all 1032
imp 1033 89
+ 798 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 297
all 1043
all 1044
+ 638 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 446
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1045 1064
imp 1065 89
imp 1066 89
imp 258 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
v n14
= 169 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 297
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 637 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 127
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1083 1101
imp 1102 89
imp 1103 89
imp 258 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 765
imp 1113 89
all 1114
imp 1115 89
imp 1116 297
all 1117
all 1118
* 848 5
s 1120
= 740 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 112
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1119 1135
imp 1136 89
imp 1137 89
imp 258 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 765
= 1147 17
imp 1148 89
imp 1146 1149
imp 1150 89
imp 1151 89
imp 1112 1152
imp 1153 89
imp 1154 89
imp 1075 1155
imp 1156 89
imp 1157 89
imp 1037 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1034 1172
imp 1173 89
imp 1029 1174
imp 1175 89
+ 446 112
= 1177 590
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 297
all 1184
all 1185
s 798
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 446
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 258 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
= 169 1036
imp 1215 89
all 1216
imp 1217 89
imp 1218 297
all 1219
all 1220
s 765
* 1222 5
s 1223
= 637 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1221 1238
imp 1239 89
imp 1240 89
imp 258 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
* 59 127
= 1250 17
imp 1146 1251
imp 1249 1252
imp 1214 1253
imp 1178 1254
imp 1176 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
= 740 17
imp 1264 89
all 1265
imp 1266 89
imp 1267 191
imp 1251 89
imp 1146 1269
imp 1270 89
imp 1271 89
imp 1249 1272
imp 1273 89
imp 1274 89
imp 1214 1275
imp 1276 89
imp 1277 89
imp 1178 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 457 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 637 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 590 112
= 1312 597
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 297
all 1318
all 1319
s 1036
* 1321 5
s 1322
= 1046 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 446
= 17 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
imp 1320 1337
imp 1338 89
imp 1339 89
imp 258 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 637 1189
imp 1349 89
all 1350
imp 1351 89
+ 1194 127
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1186 1361
imp 1362 89
imp 1363 89
imp 258 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 446
= 1373 17
imp 1374 89
imp 1146 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 1348 1381
imp 1382 89
imp 1383 89
imp 1313 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1311 1398
imp 1399 89
imp 1307 1400
imp 1401 89
imp 1305 191
imp 1372 1272
imp 1404 89
imp 1405 89
imp 1348 1406
imp 1407 89
imp 1408 89
imp 1313 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1311 1423
imp 1424 89
imp 1403 1425
imp 1426 89
imp 1427 104
imp 1402 1428
all 1429
all 1430
all 1431
all 1432
= 0 0
imp 186 1434
+ 127 112
= 1436 446
= 1046 1224
imp 1438 89
all 1439
imp 1440 89
+ 1229 446
= 17 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1441 1447
imp 1448 89
imp 1449 89
imp 1221 1450
imp 1451 89
imp 1452 89
imp 258 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
= 169 798
imp 1462 89
all 1463
imp 1464 89
imp 1465 297
all 1466
all 1467
* 1022 5
s 1469
= 637 1470
imp 1471 89
all 1472
imp 1473 89
* 1 1470
+ 1475 127
= 17 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1474 1481
imp 1482 89
imp 1483 89
imp 1468 1484
imp 1485 89
imp 1486 89
imp 258 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
* 59 0
= 1496 17
imp 1497 89
imp 1146 1498
imp 1499 89
imp 1500 89
imp 1495 1501
imp 1502 89
imp 1503 89
imp 1461 1504
imp 1505 89
imp 1506 89
imp 1437 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 204 1521
imp 1522 89
imp 1435 1523
imp 1524 89
imp 186 1525
all 1526
all 1527
imp 1251 1176
imp 1146 1529
imp 1249 1530
imp 1214 1531
imp 1178 1532
all 1533
all 1534
all 1535
all 1536
all 1537
all 1538
all 1539
+ 380 17
= 1541 127
= 1046 127
imp 1543 89
all 1544
imp 1545 89
imp 1546 1306
= 128 446
imp 1548 89
all 1549
imp 1550 89
+ 597 112
= 1552 765
= 169 1047
imp 1554 89
all 1555
imp 1556 89
imp 1557 297
all 1558
all 1559
s 1179
* 1561 5
s 1562
= 1046 1563
imp 1564 89
all 1565
imp 1566 89
* 1 1563
+ 1568 446
= 17 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1567 1574
imp 1575 89
imp 1576 89
imp 1560 1577
imp 1578 89
imp 1579 89
imp 258 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
= 637 1323
imp 1589 89
all 1590
imp 1591 89
+ 1328 127
= 17 1593
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1592 1598
imp 1599 89
imp 1600 89
imp 1320 1601
imp 1602 89
imp 1603 89
imp 258 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1612 1378
imp 1613 89
imp 1614 89
imp 1588 1615
imp 1616 89
imp 1617 89
imp 1553 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1551 1632
imp 1633 89
imp 1547 1634
imp 1635 89
= 1046 636
imp 1637 89
all 1638
imp 1639 89
imp 1640 191
= 637 446
imp 1642 89
all 1643
imp 1644 89
+ 1022 112
= 1646 765
= 169 1085
imp 1648 89
all 1649
imp 1650 89
imp 1651 297
all 1652
all 1653
s 1321
* 1655 5
s 1656
= 637 1657
imp 1658 89
all 1659
imp 1660 89
* 1 1657
+ 1662 127
= 17 1663
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
imp 1661 1668
imp 1669 89
imp 1670 89
imp 1654 1671
imp 1672 89
imp 1673 89
imp 258 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 1272
imp 1683 89
imp 1684 89
imp 1588 1685
imp 1686 89
imp 1687 89
imp 1647 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1645 1702
imp 1703 89
imp 1641 1704
imp 1705 89
s 638
+ 1707 1
= 1708 636
imp 1709 89
all 1710
imp 1711 89
imp 1712 216
= 1646 1222
= 169 1048
imp 1715 89
all 1716
imp 1717 89
imp 1718 297
all 1719
all 1720
s 1561
* 1722 5
s 1723
= 1046 1724
imp 1725 89
all 1726
imp 1727 89
* 1 1724
+ 1729 446
= 17 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1728 1735
imp 1736 89
imp 1737 89
imp 1721 1738
imp 1739 89
imp 1740 89
imp 258 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
+ 446 127
* 59 1750
= 1751 17
imp 1752 89
imp 1146 1753
imp 1754 89
imp 1755 89
imp 1682 1756
imp 1757 89
imp 1758 89
imp 1749 1759
imp 1760 89
imp 1761 89
imp 1714 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 642 1776
imp 1777 89
imp 1713 1778
imp 1779 89
imp 1706 1780
imp 1636 1781
imp 1542 1782
all 1783
all 1784
all 1785
all 1786
all 1787
= 51 0
imp 180 1789
= 1436 127
= 1046 1470
imp 1792 89
all 1793
imp 1794 89
+ 1475 446
= 17 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 1795 1801
imp 1802 89
imp 1803 89
imp 1468 1804
imp 1805 89
imp 1806 89
imp 258 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
* 59 51
= 1816 17
imp 1817 89
imp 1146 1818
imp 1819 89
imp 1820 89
imp 1495 1821
imp 1822 89
imp 1823 89
imp 1815 1824
imp 1825 89
imp 1826 89
imp 1791 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 92 1841
imp 1842 89
imp 1790 1843
imp 1844 89
all 1845
= 637 380
imp 1847 89
all 1848
imp 1849 89
imp 1850 191
= 740 127
imp 1852 89
all 1853
imp 1854 89
+ 848 112
= 1856 597
= 169 1561
imp 1858 89
all 1859
imp 1860 89
imp 1861 297
all 1862
all 1863
s 1187
* 1865 5
s 1866
= 637 1867
imp 1868 89
all 1869
imp 1870 89
* 1 1867
+ 1872 127
= 17 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 1871 1878
imp 1879 89
imp 1880 89
imp 1864 1881
imp 1882 89
imp 1883 89
imp 258 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 1272
imp 1893 89
imp 1894 89
imp 1348 1895
imp 1896 89
imp 1897 89
imp 1857 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1855 1912
imp 1913 89
imp 1851 1914
imp 1915 89
+ 859 1
= 1917 380
imp 1918 89
all 1919
imp 1920 89
imp 1921 216
= 740 636
imp 1923 89
all 1924
imp 1925 89
= 1856 1022
= 1046 1657
imp 1928 89
all 1929
imp 1930 89
+ 1662 446
= 17 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1931 1937
imp 1938 89
imp 1939 89
imp 1654 1940
imp 1941 89
imp 1942 89
imp 258 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1892 1756
imp 1952 89
imp 1953 89
imp 1951 1954
imp 1955 89
imp 1956 89
imp 1927 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1926 1971
imp 1972 89
imp 1922 1973
imp 1974 89
imp 1916 1975
imp 1402 1976
all 1977
all 1978
all 1979
all 1980
= 7 0
imp 1982 89
all 1983
imp 1984 89
imp 1985 1789
+ 0 112
= 1987 127
= 637 245
imp 1989 89
all 1990
imp 1991 89
+ 250 127
= 17 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1992 1998
imp 1999 89
imp 2000 89
imp 300 2001
imp 2002 89
imp 2003 89
imp 258 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 1821
imp 2013 89
imp 2014 89
imp 1815 2015
imp 2016 89
imp 2017 89
imp 1988 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 97 2032
imp 2033 89
imp 1986 2034
imp 2035 89
all 2036
= 7 51
imp 2038 89
all 2039
imp 2040 89
imp 2041 191
+ 51 112
= 2043 127
= 169 51
imp 2045 89
all 2046
imp 2047 89
imp 2048 297
all 2049
all 2050
* 242 5
s 2052
= 637 2053
imp 2054 89
all 2055
imp 2056 89
* 1 2053
+ 2058 127
= 17 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 2057 2064
imp 2065 89
imp 2066 89
imp 2051 2067
imp 2068 89
imp 2069 89
imp 258 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 1272
imp 2079 89
imp 2080 89
imp 1815 2081
imp 2082 89
imp 2083 89
imp 2044 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 326 2098
imp 2099 89
imp 2042 2100
imp 2101 89
all 2102
imp 2048 191
= 2043 446
imp 1461 2081
imp 2106 89
imp 2107 89
imp 2105 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 322 2122
imp 2123 89
imp 2104 2124
imp 2125 89
= 1 5
imp 2126 2127
all 2128
all 2129
= 18 112
imp 1311 2131
imp 132 1306
imp 2133 89
imp 2132 2134
imp 2135 89
imp 1311 454
imp 132 191
imp 2138 89
imp 2137 2139
imp 2140 89
imp 2141 104
imp 2136 2142
all 2143
all 2144
all 2145
all 2146
= 313 1750
imp 2148 89
all 2149
imp 2150 89
= 313 1436
imp 2151 2152
+ 1750 1
= 2154 51
imp 2155 89
all 2156
imp 2157 89
imp 2158 191
imp 2159 89
imp 2153 2160
imp 2161 89
= 7 127
imp 2163 89
all 2164
imp 2165 89
= 17 0
imp 2166 2167
= 1552 127
* 59 590
= 2170 17
imp 2171 89
imp 1146 2172
imp 2173 89
imp 2174 89
imp 1612 2175
imp 2176 89
imp 2177 89
imp 1815 2178
imp 2179 89
imp 2180 89
imp 2169 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 710 2195
imp 2196 89
imp 2168 2197
imp 2198 89
imp 2199 89
imp 2162 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2152 89
all 2206
imp 2207 89
+ 112 17
= 313 2209
imp 2208 2210
+ 1436 1
= 2212 51
imp 2213 89
all 2214
imp 2215 89
imp 2216 191
imp 2217 89
imp 2211 2218
imp 2219 89
imp 501 1306
= 1312 127
imp 1815 1381
imp 2223 89
imp 2224 89
imp 2222 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 121 2239
imp 2240 89
imp 2221 2241
imp 2242 89
imp 2220 2243
imp 2205 2244
all 2245
all 2246
all 2247
all 2248
imp 457 201
imp 117 191
imp 2251 89
imp 2250 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
all 2257
all 2258
imp 201 2254
all 2260
all 2261
all 2262
= 740 51
imp 2264 89
all 2265
imp 2266 89
imp 2267 191
= 2043 590
imp 1214 2081
imp 2270 89
imp 2271 89
imp 2269 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 571 2286
imp 2287 89
imp 2268 2288
imp 2289 89
= 1 17
imp 2290 2291
hyp
spec 2129 5 2293
spec 2292 1 2294
+ 17 51
= 313 2296
imp 2297 89
all 2298
imp 2299 89
+ 51 5
+ 5 51
= 2301 2302
imp 2300 2303
+ 2296 1
= 2305 51
imp 2306 89
all 2307
imp 2308 89
imp 2309 1306
imp 2310 89
imp 2304 2311
imp 2312 89
+ 112 51
= 313 2314
imp 2315 89
all 2316
imp 2317 89
imp 2318 2297
+ 2314 1
= 2320 51
imp 2321 89
all 2322
imp 2323 89
imp 2324 191
imp 2325 89
imp 2319 2326
imp 2327 89
imp 2041 1306
imp 2078 1378
imp 2330 89
imp 2331 89
imp 1815 2332
imp 2333 89
imp 2334 89
imp 2044 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 326 2349
imp 2350 89
imp 2329 2351
imp 2352 89
imp 2353 89
imp 2328 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
+ 127 51
= 313 2360
imp 2361 89
all 2362
imp 2363 89
imp 2364 2315
+ 2360 1
= 2366 51
imp 2367 89
all 2368
imp 2369 89
imp 2370 191
imp 2371 89
imp 2365 2372
imp 2373 89
imp 2041 2167
imp 2078 2175
imp 2376 89
imp 2377 89
imp 1815 2378
imp 2379 89
imp 2380 89
imp 2044 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 326 2395
imp 2396 89
imp 2375 2397
imp 2398 89
imp 2399 89
imp 2374 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2328 2353
imp 2405 2406
+ 446 51
= 313 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 2361
+ 2408 1
= 2414 51
imp 2415 89
all 2416
imp 2417 89
imp 2418 191
imp 2419 89
imp 2413 2420
imp 2421 89
imp 2422 2400
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2374 2353
imp 2427 2428
all 2429
+ 590 127
= 313 2431
imp 2432 89
all 2433
imp 2434 89
= 313 1177
imp 2435 2436
+ 2431 1
= 2438 51
imp 2439 89
all 2440
imp 2441 89
imp 2442 191
imp 2443 89
imp 2437 2444
imp 2445 89
imp 2446 2200
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2436 89
all 2452
imp 2453 89
= 313 133
imp 2454 2455
+ 1177 1
= 2457 51
imp 2458 89
all 2459
imp 2460 89
imp 2461 191
imp 2462 89
imp 2456 2463
imp 2464 89
imp 2465 2243
imp 2451 2466
all 2467
all 2468
spec 2248 5 2293
spec 2469 51 2470
spec 2430 1 2471
spec 2407 5 2472
mp 2359 2473 2293
imp 2297 2328
= 8 2314
= 25 2360
imp 2477 89
all 2478
imp 2479 89
imp 2480 2476
= 2366 17
imp 2482 89
all 2483
imp 2484 89
imp 2485 191
imp 2486 89
imp 2481 2487
imp 2488 89
imp 2476 2489
all 2490
spec 2262 2302 2293
spec 2491 51 2492
spec 2475 5 2493
= 1 2296
= 25 42
spec 15 5 2293
spec 2496 51 2497
refl 2302
law 2499
subst 2495 2302 2301 2498 2500
mp 2303 2494 2501
mp 2313 2474 2502
mp 2126 2295 2503
intro 2504
gen 2505
gen 2506
intro 2507
imp 2141 89
all 2509
= 25 446
imp 2511 89
all 2512
imp 2513 89
imp 2514 442
+ 446 1
= 2516 17
imp 2517 89
all 2518
imp 2519 89
imp 2520 191
imp 2521 89
imp 2515 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
spec 2258 17 2293
spec 2527 5 2528
imp 1551 1308
= 2516 127
imp 2531 89
all 2532
imp 2533 89
imp 2534 191
imp 2535 89
imp 2530 2536
imp 2537 89
= 25 18
= 13 42
= 5 17
imp 2540 2541
spec 46 1 2293
spec 45 5 2543
spec 2542 17 2544
= 135 1
= 1 2209
refl 18
law 2548
subst 2547 18 112 2293 2549
mp 2137 2293 2293
intro 2551
intro 2552
mp 2140 2293 2553
intro 2554
dne 2555
spec 1309 5 2293
mp 2131 2557 2293
intro 2558
mp 1311 2556 2559
subst 2546 112 18 2550 2560
mp 2539 2545 2561
subst 2538 1 5 2562 2293
mp 2136 2293 2563
intro 2564
gen 2565
mp 2510 2529 2566
intro 2567
dne 2568
intro 2569
gen 2570
gen 2571
gen 2572
mp 2263 2508 2573
intro 2574
imp 369 361
spec 206 5 2293
spec 2576 1 2577
mp 200 2578 2293
imp 2510 89
spec 2509 1 2293
intro 2293
mp 2250 2293 2582
mp 117 2293 2293
intro 2584
dne 2585
intro 2586
mp 2251 2583 2587
intro 2588
mp 2254 2581 2589
intro 2590
mp 2580 2293 2591
intro 2592
gen 2593
mp 203 2579 2594
intro 2595
dne 2596
mp 2257 2293 2597
intro 2598
+ 1 0
= 2600 5
imp 204 2601
imp 108 1434
imp 2603 89
imp 2602 2604
imp 2605 89
spec 2255 0 2293
+ 5 0
= 2608 1
spec 214 1 2293
spec 213 5 2610
mp 204 2611 2293
mp 108 2612 2293
add0 1
law 2614
subst 2609 1 5 2613 2615
intro 2616
mp 2602 2293 2617
refl 0
law 2619
intro 2620
mp 2603 2618 2621
intro 2622
mp 2606 2607 2623
intro 2624
mp 2257 2293 2625
intro 2626
mp 200 2599 2627
intro 2628
dne 2629
gen 2630
gen 2631
mp 2259 2575 2632
intro 2633
= 169 127
imp 2635 89
all 2636
imp 2637 89
imp 2638 2167
= 128 17
imp 2640 89
all 2641
imp 2642 89
= 1552 446
imp 1461 2178
imp 2645 89
imp 2646 89
imp 2644 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2643 2661
imp 2662 89
imp 2639 2663
imp 2664 89
= 7 446
imp 2666 89
all 2667
imp 2668 89
= 112 0
imp 2669 2670
= 2516 5
imp 2672 89
all 2673
imp 2674 89
+ 765 112
= 2676 127
= 637 1563
imp 2678 89
all 2679
imp 2680 89
+ 1568 127
= 17 2682
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
imp 2681 2687
imp 2688 89
imp 2689 89
imp 1560 2690
imp 2691 89
imp 2692 89
imp 258 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
* 59 597
= 2702 17
imp 2703 89
imp 1146 2704
imp 2705 89
imp 2706 89
imp 2701 2707
imp 2708 89
imp 2709 89
imp 1815 2710
imp 2711 89
imp 2712 89
imp 2677 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2675 2727
imp 2728 89
imp 2671 2729
imp 2730 89
= 2301 1436
imp 2151 2732
imp 2158 1306
imp 2734 89
imp 2733 2735
imp 2736 89
+ 590 446
= 313 2738
imp 2739 89
all 2740
imp 2741 89
= 2301 1750
imp 2742 2743
+ 2738 1
= 2745 51
imp 2746 89
all 2747
imp 2748 89
imp 2749 1306
imp 2750 89
imp 2744 2751
imp 2752 89
imp 2742 2148
imp 2749 191
imp 2755 89
imp 2754 2756
imp 2757 89
imp 2758 104
imp 2753 2759
+ 597 590
= 313 2761
imp 2762 89
all 2763
imp 2764 89
= 2301 2738
imp 2765 2766
+ 2761 1
= 2768 51
imp 2769 89
all 2770
imp 2771 89
imp 2772 1306
imp 2773 89
imp 2767 2774
imp 2775 89
imp 2765 2739
imp 2772 191
imp 2778 89
imp 2777 2779
imp 2780 89
imp 2781 104
imp 2776 2782
all 2783
+ 765 597
= 113 2785
imp 2786 89
all 2787
imp 2788 89
= 18 2761
imp 2789 2790
+ 2785 1
= 2792 112
imp 2793 89
all 2794
imp 2795 89
imp 2796 1306
imp 2797 89
imp 2791 2798
imp 2799 89
= 25 2761
imp 2789 2801
imp 2796 191
imp 2803 89
imp 2802 2804
imp 2805 89
imp 2806 104
imp 2800 2807
all 2808
all 2809
spec 2146 1436 2293
spec 2810 51 2811
spec 2784 1 2812
spec 2760 5 2813
mp 2162 2814 2293
mp 2737 2815 2293
subst 2731 1 5 2816 2293
intro 2817
mp 2199 2293 2293
intro 2819
intro 2820
mp 2201 2293 2821
intro 2822
dne 2823
mp 2199 2818 2824
intro 2825
mp 2162 2293 2293
intro 2827
intro 2828
mp 2201 2293 2829
intro 2830
dne 2831
mp 2162 2826 2832
intro 2833
mp 2202 2834 2293
mp 2665 2293 2835
intro 2836
gen 2837
mp 2204 2293 2838
intro 2839
dne 2840
intro 2841
intro 2842
gen 2843
gen 2844
gen 2845
gen 2846
mp 2249 2634 2847
intro 2848
imp 132 89
= 18 25
+ 1 112
= 2852 13
= 112 5
imp 2853 2854
all 2855
spec 46 5 2293
spec 2856 1 2857
spec 44 17 2858
= 2209 1
= 1 135
imp 2675 89
= 8 446
imp 2863 89
all 2864
imp 2865 89
imp 2862 2866
spec 206 112 2293
spec 2867 17 2868
mp 2850 2869 2293
mp 1311 2556 2870
refl 25
law 2872
subst 2861 25 112 2871 2873
mp 2132 2293 2293
intro 2875
intro 2876
mp 2135 2293 2877
intro 2878
dne 2879
mp 1311 2880 2870
subst 2860 112 25 2874 2881
mp 2851 2859 2882
mp 104 2293 2883
intro 2884
= 17 1
mp 2138 2293 2293
intro 2887
intro 2888
mp 2140 2293 2889
intro 2890
dne 2891
mp 132 2892 2293
refl 1
law 2894
subst 2127 1 0 2893 2895
mp 2133 2293 2293
intro 2897
intro 2898
mp 2135 2293 2899
intro 2900
dne 2901
mp 132 2902 2293
subst 2886 0 1 2896 2903
mp 104 2293 2904
intro 2905
mp 2850 2885 2906
intro 2907
dne 2908
intro 2909
intro 2910
gen 2911
gen 2912
gen 2913
gen 2914
mp 2147 2849 2915
intro 2916
imp 2048 1306
imp 1461 2332
imp 2919 89
imp 2920 89
imp 2105 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 322 2935
imp 2936 89
imp 2918 2937
imp 2938 89
imp 2267 1306
imp 1214 2332
imp 2941 89
imp 2942 89
imp 2269 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 571 2957
imp 2958 89
imp 2940 2959
imp 2960 89
imp 2290 104
imp 2961 2962
= 637 51
imp 2964 89
all 2965
imp 2966 89
imp 2967 1306
= 2043 597
imp 1348 2332
imp 2970 89
imp 2971 89
imp 2969 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 441 2986
imp 2987 89
imp 2968 2988
imp 2989 89
imp 2967 191
imp 1348 2081
imp 2992 89
imp 2993 89
imp 2969 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 441 3008
imp 3009 89
imp 2991 3010
imp 3011 89
imp 3012 104
imp 2990 3013
all 3014
= 1046 112
imp 3016 89
all 3017
imp 3018 89
imp 3019 1306
= 113 446
imp 3021 89
all 3022
imp 3023 89
= 1312 765
imp 1588 1381
imp 3026 89
imp 3027 89
imp 3025 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3024 3042
imp 3043 89
imp 3020 3044
imp 3045 89
imp 3019 191
imp 1588 1406
imp 3048 89
imp 3049 89
imp 3025 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3024 3064
imp 3065 89
imp 3047 3066
imp 3067 89
imp 3068 104
imp 3046 3069
all 3070
all 3071
spec 1432 5 2293
spec 3072 51 3073
spec 3015 1 3074
spec 2963 5 3075
mp 2126 3076 2293
spec 2102 5 2293
mp 2939 3077 3078
intro 3079
gen 3080
gen 3081
mp 2130 2917 3082
intro 3083
s 6
+ 3085 1
= 3086 51
imp 3087 89
all 3088
imp 3089 89
= 193 0
imp 3090 3091
= 2043 636
= 169 1187
imp 3094 89
all 3095
imp 3096 89
imp 3097 297
all 3098
all 3099
s 1022
* 3101 5
s 3102
= 1046 3103
imp 3104 89
all 3105
imp 3106 89
* 1 3103
+ 3108 446
= 17 3109
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
imp 3107 3114
imp 3115 89
imp 3116 89
imp 3100 3117
imp 3118 89
imp 3119 89
imp 258 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
* 59 636
= 3129 17
imp 3130 89
imp 1146 3131
imp 3132 89
imp 3133 89
imp 2078 3134
imp 3135 89
imp 3136 89
imp 3128 3137
imp 3138 89
imp 3139 89
imp 3093 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 317 3154
imp 3155 89
imp 3092 3156
imp 3157 89
imp 2102 3158
all 3159
= 313 51
imp 3161 89
all 3162
imp 3163 89
imp 3164 1434
= 313 0
imp 3166 89
all 3167
imp 3168 89
= 2043 0
= 1046 245
imp 3171 89
all 3172
imp 3173 89
+ 250 446
= 17 3175
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 3174 3180
imp 3181 89
imp 3182 89
imp 300 3183
imp 3184 89
imp 3185 89
imp 258 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 2078 1501
imp 3195 89
imp 3196 89
imp 3194 3197
imp 3198 89
imp 3199 89
imp 3170 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3169 3214
imp 3215 89
imp 3165 3216
imp 3217 89
ind 2102
imp 326 1434
imp 216 89
all 3221
imp 3222 89
= 1436 0
imp 3194 1504
imp 3225 89
imp 3226 89
imp 3224 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3223 3241
imp 3242 89
imp 3220 3243
imp 3244 89
imp 326 3245
spec 1527 0 2293
spec 3246 51 3247
spec 92 51 2293
mp 3164 3248 3249
mp 3218 3219 3250
+ 281 1
= 3252 51
imp 3253 89
all 3254
imp 3255 89
imp 3256 191
= 313 168
imp 3258 89
all 3259
imp 3260 89
= 2043 638
= 169 1321
imp 3263 89
all 3264
imp 3265 89
imp 3266 297
all 3267
all 3268
s 1222
* 3270 5
s 3271
= 1046 3272
imp 3273 89
all 3274
imp 3275 89
* 1 3272
+ 3277 446
= 17 3278
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
imp 3276 3283
imp 3284 89
imp 3285 89
imp 3269 3286
imp 3287 89
imp 3288 89
imp 258 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 2081
imp 3298 89
imp 3299 89
imp 3262 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3261 3314
imp 3315 89
imp 3257 3316
imp 3317 89
= 1 6
= 6 1
+ 1 51
spec 15 1 2293
spec 14 51 3322
= 1 2302
= 2302 1
s 2600
s 2608
= 3327 193
refl 3326
law 3329
subst 3328 2600 1 2615 3330
addS 1 0
law 3332
subst 3325 3326 193 3331 3333
refl 3321
law 3335
subst 3324 3321 193 3334 3336
subst 3320 3321 313 3323 3337
refl 193
law 3339
subst 3319 193 313 3338 3340
imp 262 1789
= 2 17
imp 3343 89
all 3344
imp 3345 89
= 1987 446
imp 1461 2015
imp 3348 89
imp 3349 89
imp 3347 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3346 3364
imp 3365 89
imp 3342 3366
imp 3367 89
imp 3256 3166
+ 51 127
* 59 3370
= 3371 17
imp 3372 89
imp 1146 3373
imp 3374 89
imp 3375 89
imp 2078 3376
imp 3377 89
imp 3378 89
imp 3297 3379
imp 3380 89
imp 3381 89
imp 3262 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3261 3396
imp 3397 89
imp 3369 3398
imp 3399 89
imp 2126 3400
imp 3368 3401
= 740 0
imp 3403 89
all 3404
imp 3405 89
imp 3406 1306
= 2 112
imp 3408 89
all 3409
imp 3410 89
= 1987 590
imp 2012 1378
imp 3413 89
imp 3414 89
imp 1214 3415
imp 3416 89
imp 3417 89
imp 3412 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3411 3432
imp 3433 89
imp 3407 3434
imp 3435 89
s 380
+ 3437 1
= 3438 51
imp 3439 89
all 3440
imp 3441 89
imp 3442 216
= 313 380
imp 3444 89
all 3445
imp 3446 89
= 2043 848
= 1046 1867
imp 3449 89
all 3450
imp 3451 89
+ 1872 446
= 17 3453
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
imp 3452 3458
imp 3459 89
imp 3460 89
imp 1864 3461
imp 3462 89
imp 3463 89
imp 258 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 2078 1756
imp 3473 89
imp 3474 89
imp 3472 3475
imp 3476 89
imp 3477 89
imp 3448 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3447 3492
imp 3493 89
imp 3443 3494
imp 3495 89
imp 2290 3496
imp 3436 3497
all 3498
spec 1980 1 2293
spec 1979 0 3500
spec 3499 51 3501
spec 3402 1 3502
spec 2036 1 2293
mp 2036 3503 3504
mp 2102 3505 2293
subst 3318 313 193 3341 3506
intro 3507
gen 3508
mp 3160 3251 3509
mp 2103 3084 3510
intro 3511
spec 892 1 2293
* 55 51
= 3514 1
+ 0 5
= 3516 5
+ 0 17
= 3518 17
= 3514 5
imp 3406 1789
imp 1214 2015
imp 3522 89
imp 3523 89
imp 3412 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3411 3538
imp 3539 89
imp 3521 3540
imp 3541 89
imp 3520 3542
imp 978 3543
imp 312 3544
imp 1016 3545
imp 3519 3546
= 1987 112
= 1046 1121
imp 3549 89
all 3550
imp 3551 89
+ 1126 446
= 17 3553
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 3552 3558
imp 3559 89
imp 3560 89
imp 1119 3561
imp 3562 89
imp 3563 89
imp 258 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
= 637 0
imp 3573 89
all 3574
imp 3575 89
imp 3576 1789
= 2 127
imp 3578 89
all 3579
imp 3580 89
= 1987 597
imp 1348 2015
imp 3583 89
imp 3584 89
imp 3582 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3581 3599
imp 3600 89
imp 3577 3601
imp 3602 89
imp 1817 3603
imp 1146 3604
imp 2012 3605
imp 3572 3606
imp 3548 3607
all 3608
+ 0 127
= 3610 127
= 740 1470
imp 3612 89
all 3613
imp 3614 89
+ 1475 112
= 17 3616
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
imp 3615 3621
imp 3622 89
imp 3623 89
imp 1468 3624
imp 3625 89
imp 3626 89
imp 258 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
= 1046 0
imp 3636 89
all 3637
imp 3638 89
imp 3639 1789
= 2 446
imp 3641 89
all 3642
imp 3643 89
= 1987 765
imp 1588 2015
imp 3646 89
imp 3647 89
imp 3645 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3644 3662
imp 3663 89
imp 3640 3664
imp 3665 89
imp 1817 3666
imp 3635 3667
imp 2012 3668
imp 1815 3669
imp 3611 3670
all 3671
all 3672
+ 848 1
= 3674 0
imp 3675 89
all 3676
imp 3677 89
imp 3678 1789
= 2 590
imp 3680 89
all 3681
imp 3682 89
= 1987 798
= 1046 1087
imp 3685 89
all 3686
imp 3687 89
+ 1092 446
= 17 3689
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 3688 3694
imp 3695 89
imp 3696 89
imp 1083 3697
imp 3698 89
imp 3699 89
imp 258 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 2015
imp 3709 89
imp 3710 89
imp 3684 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3683 3725
imp 3726 89
imp 3679 3727
imp 3728 89
imp 1817 3729
imp 1146 3730
imp 2012 3731
imp 1461 3732
imp 3347 3733
all 3734
all 3735
all 3736
= 1023 0
imp 3738 89
all 3739
imp 3740 89
imp 3741 1028
= 2 597
imp 3743 89
all 3744
imp 3745 89
= 1987 1036
imp 2012 1152
imp 3748 89
imp 3749 89
imp 1075 3750
imp 3751 89
imp 3752 89
imp 3747 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3746 3767
imp 3768 89
imp 3742 3769
imp 3770 89
imp 1251 3771
imp 1146 3772
imp 2012 3773
imp 1214 3774
imp 3412 3775
all 3776
all 3777
all 3778
all 3779
= 1177 597
+ 1222 1
= 3782 590
imp 3783 89
all 3784
imp 3785 89
imp 3786 1028
= 1030 765
imp 3788 89
all 3789
imp 3790 89
= 1035 1179
v n16
= 169 3793
imp 3794 89
all 3795
imp 3796 89
imp 3797 297
all 3798
all 3799
s 1076
* 3801 5
s 3802
= 1046 3803
imp 3804 89
all 3805
imp 3806 89
* 1 3803
+ 3808 446
= 17 3809
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
imp 3807 3814
imp 3815 89
imp 3816 89
imp 3800 3817
imp 3818 89
imp 3819 89
imp 258 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 1155
imp 3829 89
imp 3830 89
imp 3792 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3791 3845
imp 3846 89
imp 3787 3847
imp 3848 89
imp 1251 3849
imp 1146 3850
imp 1249 3851
imp 1348 3852
imp 3781 3853
all 3854
all 3855
all 3856
all 3857
all 3858
spec 1539 5 2293
spec 3859 0 3860
spec 3780 51 3861
spec 3737 5 3862
spec 3673 1 3863
spec 3609 51 3864
spec 3547 1 3865
spec 3 5 2293
mp 3517 3866 3867
mp 847 3868 2293
mp 312 3869 2293
mp 847 3870 2293
* 244 51
= 3872 1
spec 53 1 2293
= 3872 52
spec 56 1 2293
refl 3514
law 3877
subst 3875 55 1 3876 3878
subst 3873 52 1 3874 3879
mp 3515 3871 3880
mp 3368 2293 3881
intro 3882
gen 3883
mp 891 3513 3884
intro 3885
dne 3886
gen 3887
mp 2037 3512 3888
intro 3889
imp 1305 89
= 112 17
imp 3892 89
= 17 112
imp 3894 89
= 112 1
imp 3896 89
= 637 5
imp 3898 89
all 3899
imp 3900 89
imp 3897 3901
imp 710 3902
spec 210 17 2293
spec 3903 112 3904
= 1046 5
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
imp 3910 2866
spec 240 112 2293
spec 3911 17 3912
mp 3891 3913 2293
mp 1311 3905 3914
= 1 112
refl 17
law 3917
subst 3916 17 112 2293 3918
mp 3892 2293 3919
intro 3920
mp 3895 3915 3921
= 18 0
imp 1712 3923
* 59 2738
= 3925 17
imp 3926 89
imp 1146 3927
imp 3928 89
imp 3929 89
imp 1682 3930
imp 3931 89
imp 3932 89
imp 1749 3933
imp 3934 89
imp 3935 89
imp 1714 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 642 3950
imp 3951 89
imp 3924 3952
imp 3953 89
imp 1640 1306
imp 1682 1378
imp 3956 89
imp 3957 89
imp 1588 3958
imp 3959 89
imp 3960 89
imp 1647 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 1645 3975
imp 3976 89
imp 3955 3977
imp 3978 89
imp 1546 2167
imp 1588 2178
imp 3981 89
imp 3982 89
imp 1553 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 1551 3997
imp 3998 89
imp 3980 3999
imp 4000 89
+ 636 5
= 4002 446
= 3674 446
imp 4004 89
all 4005
imp 4006 89
imp 4007 2670
= 2516 590
imp 4009 89
all 4010
imp 4011 89
= 2676 798
imp 3708 2710
imp 4014 89
imp 4015 89
imp 4013 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4012 4030
imp 4031 89
imp 4008 4032
imp 4033 89
= 3674 638
imp 4035 89
all 4036
imp 4037 89
imp 4038 191
= 1046 590
imp 4040 89
all 4041
imp 4042 89
+ 1222 112
= 4044 798
= 637 1724
imp 4046 89
all 4047
imp 4048 89
+ 1729 127
= 17 4050
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
imp 4049 4055
imp 4056 89
imp 4057 89
imp 1721 4058
imp 4059 89
imp 4060 89
imp 258 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 1272
imp 4070 89
imp 4071 89
imp 3708 4072
imp 4073 89
imp 4074 89
imp 4045 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4043 4089
imp 4090 89
imp 4039 4091
imp 4092 89
s 848
+ 4094 1
= 4095 638
imp 4096 89
all 4097
imp 4098 89
= 113 0
imp 4099 4100
= 1046 848
imp 4102 89
all 4103
imp 4104 89
= 4044 1187
= 169 3801
imp 4107 89
all 4108
imp 4109 89
imp 4110 297
all 4111
all 4112
s 1085
* 4114 5
s 4115
= 1046 4116
imp 4117 89
all 4118
imp 4119 89
* 1 4116
+ 4121 446
= 17 4122
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 4120 4127
imp 4128 89
imp 4129 89
imp 4113 4130
imp 4131 89
imp 4132 89
imp 258 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
+ 597 127
* 59 4142
= 4143 17
imp 4144 89
imp 1146 4145
imp 4146 89
imp 4147 89
imp 4069 4148
imp 4149 89
imp 4150 89
imp 4141 4151
imp 4152 89
imp 4153 89
imp 4106 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4105 4168
imp 4169 89
imp 4101 4170
imp 4171 89
imp 4093 4172
imp 4034 4173
imp 4003 4174
+ 638 17
= 4176 590
imp 1027 1306
imp 1112 1378
imp 4179 89
imp 4180 89
imp 1075 4181
imp 4182 89
imp 4183 89
imp 1037 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 1034 4198
imp 4199 89
imp 4178 4200
imp 4201 89
= 1023 848
imp 4203 89
all 4204
imp 4205 89
imp 4206 191
= 3674 597
imp 4208 89
all 4209
imp 4210 89
+ 1187 112
= 4212 1036
= 637 4116
imp 4214 89
all 4215
imp 4216 89
+ 4121 127
= 17 4218
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 4217 4223
imp 4224 89
imp 4225 89
imp 4113 4226
imp 4227 89
imp 4228 89
imp 258 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4237 1272
imp 4238 89
imp 4239 89
imp 1075 4240
imp 4241 89
imp 4242 89
imp 4213 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4211 4257
imp 4258 89
imp 4207 4259
imp 4260 89
+ 3101 1
= 4262 848
imp 4263 89
all 4264
imp 4265 89
imp 4266 216
= 3674 1022
imp 4268 89
all 4269
imp 4270 89
= 4212 1321
s 1038
= 169 4273
imp 4274 89
all 4275
imp 4276 89
imp 4277 297
all 4278
all 4279
s 1048
* 4281 5
s 4282
= 1046 4283
imp 4284 89
all 4285
imp 4286 89
* 1 4283
+ 4288 446
= 17 4289
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
imp 4287 4294
imp 4295 89
imp 4296 89
imp 4280 4297
imp 4298 89
imp 4299 89
imp 258 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4237 1756
imp 4309 89
imp 4310 89
imp 4308 4311
imp 4312 89
imp 4313 89
imp 4272 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4271 4328
imp 4329 89
imp 4267 4330
imp 4331 89
imp 4261 4332
imp 4202 4333
imp 4177 4334
all 4335
+ 848 17
= 4337 597
= 3782 597
imp 4339 89
all 4340
imp 4341 89
imp 4342 1306
+ 597 1
= 4344 765
imp 4345 89
all 4346
imp 4347 89
+ 1036 112
= 4349 1179
= 637 1050
imp 4351 89
all 4352
imp 4353 89
+ 1055 127
= 17 4355
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 4354 4360
imp 4361 89
imp 4362 89
imp 1045 4363
imp 4364 89
imp 4365 89
imp 258 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 1378
imp 4375 89
imp 4376 89
imp 3828 4377
imp 4378 89
imp 4379 89
imp 4350 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 4348 4394
imp 4395 89
imp 4343 4396
imp 4397 89
= 3782 1022
imp 4399 89
all 4400
imp 4401 89
imp 4402 191
= 1023 765
imp 4404 89
all 4405
imp 4406 89
+ 1321 112
= 4408 1179
= 637 4283
imp 4410 89
all 4411
imp 4412 89
+ 4288 127
= 17 4414
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
imp 4413 4419
imp 4420 89
imp 4421 89
imp 4280 4422
imp 4423 89
imp 4424 89
imp 258 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 4433 1272
imp 4434 89
imp 4435 89
imp 3828 4436
imp 4437 89
imp 4438 89
imp 4409 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4407 4453
imp 4454 89
imp 4403 4455
imp 4456 89
+ 3270 1
= 4458 1022
imp 4459 89
all 4460
imp 4461 89
imp 4462 216
= 1023 1222
imp 4464 89
all 4465
imp 4466 89
= 4408 1561
s 3793
= 169 4469
imp 4470 89
all 4471
imp 4472 89
imp 4473 297
all 4474
all 4475
s 3801
* 4477 5
s 4478
= 1046 4479
imp 4480 89
all 4481
imp 4482 89
* 1 4479
+ 4484 446
= 17 4485
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 4483 4490
imp 4491 89
imp 4492 89
imp 4476 4493
imp 4494 89
imp 4495 89
imp 258 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 4433 1756
imp 4505 89
imp 4506 89
imp 4504 4507
imp 4508 89
imp 4509 89
imp 4468 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4467 4524
imp 4525 89
imp 4463 4526
imp 4527 89
imp 4457 4528
imp 4398 4529
imp 4338 4530
all 4531
all 4532
= 1541 765
+ 1187 1
= 4535 127
imp 4536 89
all 4537
imp 4538 89
imp 4539 1306
= 128 798
imp 4541 89
all 4542
imp 4543 89
= 1552 1084
v n17
= 169 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 297
all 4551
all 4552
* 4273 5
s 4554
= 1046 4555
imp 4556 89
all 4557
imp 4558 89
* 1 4555
+ 4560 446
= 17 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 4559 4566
imp 4567 89
imp 4568 89
imp 4553 4569
imp 4570 89
imp 4571 89
imp 258 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 1615
imp 4581 89
imp 4582 89
imp 4545 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4544 4597
imp 4598 89
imp 4540 4599
imp 4600 89
= 4535 636
imp 4602 89
all 4603
imp 4604 89
imp 4605 191
= 637 798
imp 4607 89
all 4608
imp 4609 89
= 1646 1084
imp 4580 1685
imp 4612 89
imp 4613 89
imp 4611 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4610 4628
imp 4629 89
imp 4606 4630
imp 4631 89
+ 1865 1
= 4633 636
imp 4634 89
all 4635
imp 4636 89
imp 4637 216
= 637 1187
imp 4639 89
all 4640
imp 4641 89
= 1646 1085
s 4546
= 169 4644
imp 4645 89
all 4646
imp 4647 89
imp 4648 297
all 4649
all 4650
s 4273
* 4652 5
s 4653
= 1046 4654
imp 4655 89
all 4656
imp 4657 89
* 1 4654
+ 4659 446
= 17 4660
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
imp 4658 4665
imp 4666 89
imp 4667 89
imp 4651 4668
imp 4669 89
imp 4670 89
imp 258 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4679 1759
imp 4680 89
imp 4681 89
imp 4643 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4642 4696
imp 4697 89
imp 4638 4698
imp 4699 89
imp 4632 4700
imp 4601 4701
imp 4534 4702
all 4703
all 4704
all 4705
spec 1787 127 2293
spec 4706 112 4707
spec 4533 1 4708
spec 4336 17 4709
spec 4175 5 4710
mp 1852 4711 2293
mp 4001 4712 2293
mp 3979 4713 2293
mp 3954 2293 4714
intro 4715
gen 4716
mp 1854 3922 4717
intro 4718
dne 4719
mp 1975 2293 4720
intro 4721
imp 1712 191
imp 1749 1685
imp 4724 89
imp 4725 89
imp 1714 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 642 4740
imp 4741 89
imp 4723 4742
imp 4743 89
= 1 18
= 13 51
= 740 112
imp 4747 89
all 4748
imp 4749 89
imp 4750 1789
= 113 112
imp 4752 89
all 4753
imp 4754 89
= 1312 590
imp 1372 1821
imp 4757 89
imp 4758 89
imp 1214 4759
imp 4760 89
imp 4761 89
imp 4756 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4755 4776
imp 4777 89
imp 4751 4778
imp 4779 89
imp 4750 1306
imp 1214 1381
imp 4782 89
imp 4783 89
imp 4756 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4755 4798
imp 4799 89
imp 4781 4800
imp 4801 89
= 637 127
imp 4803 89
all 4804
imp 4805 89
imp 4806 2167
= 128 127
imp 4808 89
all 4809
imp 4810 89
= 1552 597
imp 1348 2178
imp 4813 89
imp 4814 89
imp 4812 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4811 4829
imp 4830 89
imp 4807 4831
imp 4832 89
imp 4806 191
imp 1612 1272
imp 4835 89
imp 4836 89
imp 1348 4837
imp 4838 89
imp 4839 89
imp 4812 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4811 4854
imp 4855 89
imp 4834 4856
imp 4857 89
imp 4858 2886
imp 4833 4859
= 1046 446
imp 4861 89
all 4862
imp 4863 89
imp 4864 1306
= 2516 446
imp 4866 89
all 4867
imp 4868 89
= 2676 765
imp 2701 1378
imp 4871 89
imp 4872 89
imp 1588 4873
imp 4874 89
imp 4875 89
imp 4870 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4869 4890
imp 4891 89
imp 4865 4892
imp 4893 89
imp 4864 191
imp 2701 1272
imp 4896 89
imp 4897 89
imp 1588 4898
imp 4899 89
imp 4900 89
imp 4870 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4869 4915
imp 4916 89
imp 4895 4917
imp 4918 89
imp 4919 104
imp 4894 4920
all 4921
= 3674 112
imp 4923 89
all 4924
imp 4925 89
imp 4926 1306
= 113 590
imp 4928 89
all 4929
imp 4930 89
= 1312 798
imp 3708 1381
imp 4933 89
imp 4934 89
imp 4932 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 4931 4949
imp 4950 89
imp 4927 4951
imp 4952 89
imp 4926 191
imp 3708 1406
imp 4955 89
imp 4956 89
imp 4932 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4931 4971
imp 4972 89
imp 4954 4973
imp 4974 89
imp 4975 104
imp 4953 4976
all 4977
all 4978
spec 1432 17 2293
spec 4979 17 4980
spec 4922 5 4981
spec 4860 51 4982
subst 2199 112 17 2293 2293
mp 4802 4983 4984
spec 1845 17 2293
mp 4780 4985 4986
refl 5
law 4988
subst 2291 5 51 4987 4989
imp 1706 191
imp 1640 4991
= 3674 17
imp 4993 89
all 4994
imp 4995 89
imp 4996 191
= 25 590
imp 4998 89
all 4999
imp 5000 89
= 1177 798
imp 3708 1275
imp 5003 89
imp 5004 89
imp 5002 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5001 5019
imp 5020 89
imp 4997 5021
imp 5022 89
imp 5023 191
imp 4996 5024
all 5025
spec 1300 112 2293
spec 5026 168 5027
spec 4992 1 5028
= 7 636
imp 5030 89
all 5031
imp 5032 89
= 1 127
refl 112
law 5035
subst 5034 112 17 2293 5036
spec 92 168 2293
subst 5033 17 112 5037 5038
mp 1850 5029 5039
mp 1916 5040 2293
subst 2127 1 0 5041 2895
add0 51
law 5043
subst 3161 0 1 5042 5044
subst 4746 51 5 4990 5045
refl 8
law 5047
subst 4745 8 51 5046 5048
imp 5033 1789
= 1646 127
imp 1682 1821
imp 5052 89
imp 5053 89
imp 1815 5054
imp 5055 89
imp 5056 89
imp 5051 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 3901 5071
imp 5072 89
imp 5050 5073
imp 5074 89
= 380 193
refl 168
law 5077
subst 5076 17 112 5037 5078
spec 1845 168 2293
subst 5075 168 380 5079 5080
subst 4744 51 8 5049 5081
mp 1975 2293 5082
intro 5083
mp 3893 4722 5084
intro 5085
dne 5086
mp 1975 2293 5087
intro 5088
= 13 0
imp 1546 191
imp 1588 4837
imp 5092 89
imp 5093 89
imp 1553 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
imp 1551 5108
imp 5109 89
imp 5091 5110
imp 5111 89
imp 5112 191
imp 1546 5113
spec 5026 17 5027
spec 5114 5 5115
mp 1305 5116 2293
mp 1402 5117 2293
subst 2291 5 0 5118 4989
= 2 0
= 113 380
imp 5121 89
all 5122
imp 5123 89
imp 710 3909
imp 1546 5125
= 3674 5
imp 5127 89
all 5128
imp 5129 89
imp 108 5130
imp 4996 5131
all 5132
spec 125 380 2293
spec 5133 17 5134
spec 5126 168 5135
mp 1305 5136 2293
spec 102 17 2293
mp 5124 5137 5138
mp 1850 5029 5139
mp 1916 5140 2293
subst 2127 1 0 5141 2895
add0 0
law 5143
subst 5120 0 1 5142 5144
subst 5090 0 5 5119 5145
subst 4745 8 0 5146 5048
= 1708 5
imp 5148 89
all 5149
imp 5150 89
imp 5151 1434
= 8 638
imp 5153 89
all 5154
imp 5155 89
= 1436 1222
imp 1749 1504
imp 5158 89
imp 5159 89
imp 5157 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5156 5174
imp 5175 89
imp 5152 5176
imp 5177 89
imp 5151 5178
spec 1527 380 2293
spec 5179 168 5180
= 1708 6
imp 5182 89
all 5183
imp 5184 89
imp 3909 5185
spec 175 380 2293
spec 5186 17 5187
mp 1305 5188 2293
mp 1921 5181 5189
subst 4744 0 8 5147 5190
mp 1975 2293 5191
intro 5192
mp 3891 5089 5193
intro 5194
dne 5195
intro 5196
intro 5197
gen 5198
gen 5199
gen 5200
gen 5201
mp 1981 3890 5202
intro 5203
= 169 17
imp 5205 89
all 5206
imp 5207 89
imp 5208 1789
= 25 17
imp 5210 89
all 5211
imp 5212 89
= 1177 446
imp 1249 1821
imp 5215 89
imp 5216 89
imp 1461 5217
imp 5218 89
imp 5219 89
imp 5214 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5213 5234
imp 5235 89
imp 5209 5236
imp 5237 89
* 52 51
= 5239 1
= 2608 5
+ 17 0
= 5242 17
= 1816 5
imp 5244 4780
imp 917 5245
imp 1016 5246
imp 1016 5247
imp 5243 5248
+ 112 0
= 5250 112
= 637 1121
imp 5252 89
all 5253
imp 5254 89
+ 1126 127
= 17 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5255 5261
imp 5262 89
imp 5263 89
imp 1119 5264
imp 5265 89
imp 5266 89
imp 258 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 4806 1789
imp 1612 1821
imp 5277 89
imp 5278 89
imp 1348 5279
imp 5280 89
imp 5281 89
imp 4812 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 4811 5296
imp 5297 89
imp 5276 5298
imp 5299 89
imp 1817 5300
imp 917 5301
imp 5275 5302
imp 3572 5303
imp 5251 5304
all 5305
+ 127 0
= 5307 127
imp 4864 1789
imp 2701 1821
imp 5310 89
imp 5311 89
imp 1588 5312
imp 5313 89
imp 5314 89
imp 4870 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 4869 5329
imp 5330 89
imp 5309 5331
imp 5332 89
imp 1817 5333
imp 917 5334
imp 1495 5335
imp 1815 5336
imp 5308 5337
all 5338
all 5339
= 3674 590
imp 5341 89
all 5342
imp 5343 89
imp 5344 1789
= 1030 590
imp 5346 89
all 5347
imp 5348 89
= 1035 798
imp 1112 1821
imp 5351 89
imp 5352 89
imp 3708 5353
imp 5354 89
imp 5355 89
imp 5350 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5349 5370
imp 5371 89
imp 5345 5372
imp 5373 89
imp 1817 5374
imp 1146 5375
imp 1249 5376
imp 1461 5377
imp 5214 5378
all 5379
all 5380
all 5381
= 1023 597
imp 5383 89
all 5384
imp 5385 89
imp 5386 1028
= 4344 597
imp 5388 89
all 5389
imp 5390 89
= 4349 1036
imp 4374 1152
imp 5393 89
imp 5394 89
imp 1075 5395
imp 5396 89
imp 5397 89
imp 5392 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5391 5412
imp 5413 89
imp 5387 5414
imp 5415 89
imp 1251 5416
imp 1146 5417
imp 1372 5418
imp 1214 5419
imp 4756 5420
all 5421
all 5422
all 5423
all 5424
spec 3859 5 3860
spec 5425 51 5426
spec 5382 0 5427
spec 5340 1 5428
spec 5306 1 5429
spec 5249 51 5430
add0 5
law 5432
mp 5241 5431 5433
mp 847 5434 2293
mp 847 5435 2293
mp 312 5436 2293
* 5 51
* 5438 51
= 5439 1
= 5439 52
refl 5239
law 5442
subst 5441 52 1 3874 5443
subst 5440 52 1 3874 5444
mp 5240 5437 5445
mp 5238 2293 5446
intro 5447
gen 5448
mp 891 3513 5449
intro 5450
dne 5451
gen 5452
mp 1846 5204 5453
intro 5454
= 740 1224
imp 5456 89
all 5457
imp 5458 89
+ 1229 112
= 17 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 5459 5465
imp 5466 89
imp 5467 89
imp 1221 5468
imp 5469 89
imp 5470 89
imp 258 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
all 5480
spec 892 127 2293
imp 4099 3923
imp 4069 3930
imp 5484 89
imp 5485 89
imp 4141 5486
imp 5487 89
imp 5488 89
imp 4106 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 4105 5503
imp 5504 89
imp 5483 5505
imp 5506 89
= 2209 0
imp 4266 5508
* 59 2761
= 5510 17
imp 5511 89
imp 1146 5512
imp 5513 89
imp 5514 89
imp 4237 5515
imp 5516 89
imp 5517 89
imp 4308 5518
imp 5519 89
imp 5520 89
imp 4272 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 4271 5535
imp 5536 89
imp 5509 5537
imp 5538 89
imp 4462 3224
* 59 2785
= 5541 17
imp 5542 89
imp 1146 5543
imp 5544 89
imp 5545 89
imp 4433 5546
imp 5547 89
imp 5548 89
imp 4504 5549
imp 5550 89
imp 5551 89
imp 4468 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
imp 4467 5566
imp 5567 89
imp 5540 5568
imp 5569 89
* 638 1
* 1120 5571
* 5572 1436
* 1022 17
= 5573 5574
* 1222 112
s 5576
+ 5577 1
= 5578 3272
imp 5579 89
all 5580
imp 5581 89
+ 3277 5576
= 17 5583
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
imp 5582 5588
imp 5589 89
imp 5590 89
imp 3269 5591
imp 5592 89
imp 5593 89
imp 258 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
* 1187 127
s 5603
+ 5604 1
= 5605 1867
imp 5606 89
all 5607
imp 5608 89
+ 1872 5603
= 17 5610
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
imp 5609 5615
imp 5616 89
imp 5617 89
imp 1864 5618
imp 5619 89
imp 5620 89
imp 258 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
* 1321 446
s 5630
+ 5631 1
= 5632 1657
imp 5633 89
all 5634
imp 5635 89
+ 1662 5630
= 17 5637
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
imp 5636 5642
imp 5643 89
imp 5644 89
imp 1654 5645
imp 5646 89
imp 5647 89
imp 258 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
+ 848 638
= 5657 1022
+ 1022 848
= 5659 1222
* 1561 590
s 5661
+ 5662 1
= 5663 1724
imp 5664 89
all 5665
imp 5666 89
+ 1729 5661
= 17 5668
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
imp 5667 5673
imp 5674 89
imp 5675 89
imp 1721 5676
imp 5677 89
imp 5678 89
imp 258 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
= 740 1867
imp 5688 89
all 5689
imp 5690 89
+ 1872 112
= 17 5692
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 5691 5697
imp 5698 89
imp 5699 89
imp 1864 5700
imp 5701 89
imp 5702 89
imp 258 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
* 5574 1
* 5712 1750
= 5713 5576
= 4633 1222
imp 5715 89
all 5716
imp 5717 89
= 1750 0
imp 5718 5719
= 3782 1187
imp 5721 89
all 5722
imp 5723 89
+ 1561 112
= 5725 1085
= 637 4479
imp 5727 89
all 5728
imp 5729 89
+ 4484 127
= 17 5731
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
imp 5730 5736
imp 5737 89
imp 5738 89
imp 4476 5739
imp 5740 89
imp 5741 89
imp 258 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
+ 798 765
* 59 5751
= 5752 17
imp 5753 89
imp 1146 5754
imp 5755 89
imp 5756 89
imp 5750 5757
imp 5758 89
imp 5759 89
imp 4679 5760
imp 5761 89
imp 5762 89
imp 5726 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5724 5777
imp 5778 89
imp 5720 5779
imp 5780 89
imp 5714 5781
imp 5711 5782
imp 5656 5783
imp 5687 5784
imp 5660 5785
+ 1222 1022
= 5787 1187
* 1085 597
s 5789
+ 5790 1
= 5791 4116
imp 5792 89
all 5793
imp 5794 89
+ 4121 5789
= 17 5796
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
imp 5795 5801
imp 5802 89
imp 5803 89
imp 4113 5804
imp 5805 89
imp 5806 89
imp 258 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
= 740 1657
imp 5816 89
all 5817
imp 5818 89
+ 1662 112
= 17 5820
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
imp 5819 5825
imp 5826 89
imp 5827 89
imp 1654 5828
imp 5829 89
imp 5830 89
imp 258 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
= 3925 5603
+ 1655 1
= 5841 1187
imp 5842 89
all 5843
imp 5844 89
= 2738 0
imp 5845 5846
= 4535 1321
imp 5848 89
all 5849
imp 5850 89
+ 1085 112
= 5852 1048
v n18
s 5854
= 169 5855
imp 5856 89
all 5857
imp 5858 89
imp 5859 297
all 5860
all 5861
s 4469
* 5863 5
s 5864
= 1046 5865
imp 5866 89
all 5867
imp 5868 89
* 1 5865
+ 5870 446
= 17 5871
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
imp 5869 5876
imp 5877 89
imp 5878 89
imp 5862 5879
imp 5880 89
imp 5881 89
imp 258 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
= 637 4654
imp 5891 89
all 5892
imp 5893 89
+ 4659 127
= 17 5895
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 5894 5900
imp 5901 89
imp 5902 89
imp 4651 5903
imp 5904 89
imp 5905 89
imp 258 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
+ 1036 798
* 59 5915
= 5916 17
imp 5917 89
imp 1146 5918
imp 5919 89
imp 5920 89
imp 5914 5921
imp 5922 89
imp 5923 89
imp 5890 5924
imp 5925 89
imp 5926 89
imp 5853 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5851 5941
imp 5942 89
imp 5847 5943
imp 5944 89
imp 5840 5945
imp 5839 5946
imp 4069 5947
imp 5815 5948
imp 5788 5949
all 5950
+ 1187 1222
= 5952 1321
= 740 1724
imp 5954 89
all 5955
imp 5956 89
+ 1729 112
= 17 5958
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 5957 5963
imp 5964 89
imp 5965 89
imp 1721 5966
imp 5967 89
imp 5968 89
imp 258 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
+ 1722 1
= 5978 1321
imp 5979 89
all 5980
imp 5981 89
= 2761 0
imp 5982 5983
+ 1321 1
= 5985 1561
imp 5986 89
all 5987
imp 5988 89
+ 1048 112
= 5990 3801
v n19
s 5992
= 169 5993
imp 5994 89
all 5995
imp 5996 89
imp 5997 297
all 5998
all 5999
s 4644
* 6001 5
s 6002
= 1046 6003
imp 6004 89
all 6005
imp 6006 89
* 1 6003
+ 6008 446
= 17 6009
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
imp 6007 6014
imp 6015 89
imp 6016 89
imp 6000 6017
imp 6018 89
imp 6019 89
imp 258 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
= 637 5865
imp 6029 89
all 6030
imp 6031 89
+ 5870 127
= 17 6033
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
imp 6032 6038
imp 6039 89
imp 6040 89
imp 5862 6041
imp 6042 89
imp 6043 89
imp 258 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
+ 1179 1036
* 59 6053
= 6054 17
imp 6055 89
imp 1146 6056
imp 6057 89
imp 6058 89
imp 6052 6059
imp 6060 89
imp 6061 89
imp 6028 6062
imp 6063 89
imp 6064 89
imp 5991 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
imp 5989 6079
imp 6080 89
imp 5984 6081
imp 6082 89
imp 5511 6083
imp 5977 6084
imp 4237 6085
imp 4308 6086
imp 5953 6087
all 6088
all 6089
+ 4114 1
= 6091 1561
imp 6092 89
all 6093
imp 6094 89
= 2785 0
imp 6095 6096
+ 1561 1
= 6098 1085
imp 6099 89
all 6100
imp 6101 89
+ 3801 112
= 6103 4273
v n20
s 6105
= 169 6106
imp 6107 89
all 6108
imp 6109 89
imp 6110 297
all 6111
all 6112
s 5855
* 6114 5
s 6115
= 1046 6116
imp 6117 89
all 6118
imp 6119 89
* 1 6116
+ 6121 446
= 17 6122
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
imp 6120 6127
imp 6128 89
imp 6129 89
imp 6113 6130
imp 6131 89
imp 6132 89
imp 258 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
= 637 6003
imp 6142 89
all 6143
imp 6144 89
+ 6008 127
= 17 6146
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
imp 6145 6151
imp 6152 89
imp 6153 89
imp 6000 6154
imp 6155 89
imp 6156 89
imp 258 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
+ 1084 1179
* 59 6166
= 6167 17
imp 6168 89
imp 1146 6169
imp 6170 89
imp 6171 89
imp 6165 6172
imp 6173 89
imp 6174 89
imp 6141 6175
imp 6176 89
imp 6177 89
imp 6104 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6102 6192
imp 6193 89
imp 6097 6194
imp 6195 89
imp 5542 6196
imp 1146 6197
imp 4433 6198
imp 4504 6199
imp 4468 6200
all 6201
all 6202
all 6203
+ 4281 1
= 6205 1085
imp 6206 89
all 6207
imp 6208 89
imp 6209 1028
+ 1085 1
= 6211 1048
imp 6212 89
all 6213
imp 6214 89
+ 4273 112
= 6216 4469
v n21
s 6218
= 169 6219
imp 6220 89
all 6221
imp 6222 89
imp 6223 297
all 6224
all 6225
s 5993
* 6227 5
s 6228
= 1046 6229
imp 6230 89
all 6231
imp 6232 89
* 1 6229
+ 6234 446
= 17 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 6233 6240
imp 6241 89
imp 6242 89
imp 6226 6243
imp 6244 89
imp 6245 89
imp 258 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
= 637 6116
imp 6255 89
all 6256
imp 6257 89
+ 6121 127
= 17 6259
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
imp 6258 6264
imp 6265 89
imp 6266 89
imp 6113 6267
imp 6268 89
imp 6269 89
imp 258 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6278 1152
imp 6279 89
imp 6280 89
imp 6254 6281
imp 6282 89
imp 6283 89
imp 6217 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 6215 6298
imp 6299 89
imp 6210 6300
imp 6301 89
imp 1251 6302
imp 1146 6303
imp 5750 6304
imp 4679 6305
imp 5726 6306
all 6307
all 6308
all 6309
all 6310
= 1177 1048
+ 4477 1
= 6313 590
imp 6314 89
all 6315
imp 6316 89
imp 6317 1028
= 1030 3801
imp 6319 89
all 6320
imp 6321 89
= 1035 4644
v n22
s 6324
= 169 6325
imp 6326 89
all 6327
imp 6328 89
imp 6329 297
all 6330
all 6331
s 6106
* 6333 5
s 6334
= 1046 6335
imp 6336 89
all 6337
imp 6338 89
* 1 6335
+ 6340 446
= 17 6341
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
imp 6339 6346
imp 6347 89
imp 6348 89
imp 6332 6349
imp 6350 89
imp 6351 89
imp 258 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 6360 1155
imp 6361 89
imp 6362 89
imp 6323 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6322 6377
imp 6378 89
imp 6318 6379
imp 6380 89
imp 1251 6381
imp 1146 6382
imp 1249 6383
imp 5890 6384
imp 6312 6385
all 6386
all 6387
all 6388
all 6389
all 6390
spec 1539 1022 2293
spec 6391 848 6392
spec 6311 1436 6393
spec 6204 638 6394
spec 6090 5574 6395
spec 5951 1120 6396
spec 5786 5571 6397
= 5659 1
+ 848 446
s 6400
+ 1022 590
s 6402
= 6403 193
refl 6401
law 6405
subst 6404 6400 597 2293 6406
+ 446 590
+ 51 6408
+ 51 6409
= 1 6403
= 6403 1
+ 6409 51
+ 590 597
+ 51 6414
+ 6415 51
= 6416 1
+ 6408 51
+ 51 6418
+ 6414 51
+ 51 6420
= 6421 313
= 6420 1
+ 51 590
+ 446 6424
+ 590 313
+ 51 1030
= 6426 6427
+ 597 8
+ 5 4344
= 6429 6430
all 6431
spec 34 446 2293
spec 6432 51 6433
spec 6428 590 6434
+ 590 51
+ 446 6436
+ 597 51
+ 590 6438
= 6439 1030
+ 1 597
= 4344 6441
spec 15 590 2293
spec 6442 51 6443
refl 6437
law 6445
subst 6440 6436 6424 6444 6446
+ 6414 1
+ 590 4344
= 6448 6449
+ 597 5
+ 6451 1
= 6452 6429
all 6453
spec 23 446 2293
spec 6454 590 6455
spec 6450 51 6456
subst 6423 6437 6425 6447 6457
subst 6423 6425 6409 6435 6458
refl 6419
law 6460
subst 6422 6418 6409 6459 6461
+ 6415 1
+ 51 6448
= 6463 6464
+ 2301 1
+ 51 8
= 6466 6467
all 6468
spec 23 51 2293
spec 6469 6408 6470
spec 6465 51 6471
subst 6417 6419 6410 6462 6472
s 6409
= 1 6416
+ 6409 0
s 6476
+ 6415 0
s 6478
= 6479 193
add0 6409
law 6481
refl 6477
law 6483
subst 6480 6476 6409 6482 6484
addS 6409 0
law 6486
subst 6417 6477 6474 6485 6487
refl 6413
law 6489
subst 6475 6413 6474 6488 6490
= 6402 1
+ 6424 446
+ 51 597
+ 6494 590
= 6495 1
+ 51 2738
+ 51 2761
= 6498 313
spec 6442 446 6443
refl 6497
law 6501
subst 6499 2738 6408 6500 6502
+ 6494 1
+ 51 4344
= 6504 6505
spec 6469 590 6470
spec 6506 446 6507
subst 6496 6497 6409 6503 6508
+ 1 590
= 6402 6510
= 1022 1
= 1 6438
= 6438 1
+ 590 0
s 6515
+ 597 0
s 6517
= 6518 193
add0 590
law 6520
refl 6516
law 6522
subst 6519 6515 590 6521 6523
addS 590 0
law 6525
subst 6514 6516 848 6524 6526
refl 6436
law 6528
subst 6513 6436 848 6527 6529
subst 6512 6436 6424 6444 6530
refl 6400
law 6532
subst 6511 848 6424 6531 6533
subst 6492 6493 6409 6509 6534
subst 6404 6400 6409 6535 6406
subst 6412 6474 6413 6491 6536
subst 6412 6413 6410 6473 6537
subst 6411 6401 6410 6538 6406
+ 51 446
+ 6424 6540
+ 6494 6424
= 6542 1
+ 590 6540
+ 51 6544
+ 597 6424
+ 51 6546
= 6547 313
= 6546 1
+ 597 313
= 6550 6505
+ 765 8
+ 765 1
+ 5 6553
= 6552 6554
all 6555
spec 34 590 2293
spec 6556 51 6557
spec 6551 446 6558
subst 6549 6497 6409 6503 6559
refl 6545
law 6561
subst 6548 6544 6409 6560 6562
spec 6506 6540 6507
subst 6543 6545 6410 6563 6564
+ 6424 638
+ 6494 848
= 6567 6504
= 848 1
= 1030 6510
spec 15 446 2293
spec 6570 51 6571
= 1 6436
= 6436 1
+ 446 0
s 6575
= 6516 193
add0 446
law 6578
refl 6576
law 6580
subst 6577 6575 446 6579 6581
addS 446 0
law 6583
subst 6574 6576 638 6582 6584
refl 2408
law 6586
subst 6573 2408 638 6585 6587
subst 6569 2408 6540 6572 6588
refl 6566
law 6590
subst 6568 638 6540 6589 6591
+ 1 848
= 5659 6593
refl 5657
law 6595
subst 6594 848 6424 6531 6596
subst 6399 6566 6541 6592 6597
subst 6399 6541 6410 6565 6598
subst 6399 6410 6401 6539 6599
subst 6399 6401 1022 6407 6600
mp 5658 6398 6601
= 740 1563
imp 6603 89
all 6604
imp 6605 89
+ 1568 112
= 17 6607
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
imp 6606 6612
imp 6613 89
imp 6614 89
imp 1560 6615
imp 6616 89
imp 6617 89
imp 258 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
* 1561 112
s 6627
+ 6628 1
= 6629 1724
imp 6630 89
all 6631
imp 6632 89
+ 1729 6627
= 17 6634
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
imp 6633 6639
imp 6640 89
imp 6641 89
imp 1721 6642
imp 6643 89
imp 6644 89
imp 258 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 6626 6653
spec 888 597 2293
spec 6654 17 6655
mp 1348 6656 2293
mp 5656 6602 6657
= 740 1323
imp 6659 89
all 6660
imp 6661 89
+ 1328 112
= 17 6663
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
imp 6662 6668
imp 6669 89
imp 6670 89
imp 1320 6671
imp 6672 89
imp 6673 89
imp 258 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
* 1321 112
s 6683
+ 6684 1
= 6685 1657
imp 6686 89
all 6687
imp 6688 89
+ 1662 6683
= 17 6690
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
imp 6689 6695
imp 6696 89
imp 6697 89
imp 1654 6698
imp 6699 89
imp 6700 89
imp 258 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 6682 6709
spec 888 590 2293
spec 6710 5 6711
mp 1372 6712 2293
mp 5629 6658 6713
= 740 1189
imp 6715 89
all 6716
imp 6717 89
+ 1194 112
= 17 6719
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 6718 6724
imp 6725 89
imp 6726 89
imp 1186 6727
imp 6728 89
imp 6729 89
imp 258 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
* 1187 112
s 6739
+ 6740 1
= 6741 1867
imp 6742 89
all 6743
imp 6744 89
+ 1872 6739
= 17 6746
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
imp 6745 6751
imp 6752 89
imp 6753 89
imp 1864 6754
imp 6755 89
imp 6756 89
imp 258 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
all 6763
imp 6764 89
imp 6738 6765
spec 888 446 2293
spec 6766 1 6767
mp 5479 6768 2293
mp 5602 6714 6769
* 5574 1120
* 6771 1750
= 6772 1
* 5 5571
* 6774 127
* 848 6775
* 1120 1
* 6777 112
* 638 6778
+ 6776 6779
* 17 1120
* 6781 446
* 1022 6782
* 5574 5
* 6784 127
* 848 6785
+ 6783 6786
= 6787 1
* 848 17
* 638 17
+ 6789 6790
* 1022 112
* 848 112
+ 6792 6793
* 193 112
= 6794 6795
= 1 765
= 1 6402
subst 6798 6400 597 2293 6533
refl 597
law 6800
subst 6797 597 6400 6799 6801
= 6794 1
* 17 446
* 17 590
+ 6804 6805
+ 17 6806
+ 17 6807
* 6401 17
* 6403 112
= 1 6810
= 6810 1
* 6410 17
+ 51 6415
* 6814 112
= 6815 1
* 51 17
* 6409 17
+ 6817 6818
* 51 112
* 6415 112
+ 6820 6821
= 6822 1
+ 17 6818
+ 112 6821
= 6825 113
= 6821 1
* 6408 17
+ 6817 6828
* 6414 112
+ 6820 6830
= 6831 1
+ 17 6828
+ 112 6830
= 6834 113
= 6830 1
* 446 17
* 590 17
+ 6837 6838
* 590 112
* 597 112
+ 6840 6841
= 6842 1
+ 6804 6838
* 112 590
+ 6845 6841
+ 6845 1
= 6846 6847
* 597 1
* 1 597
= 6849 6850
spec 66 590 2293
spec 6851 17 6852
refl 6844
law 6854
subst 6848 6838 6805 6853 6855
+ 1 6841
= 6842 6857
* 590 1
* 1 590
= 6859 6860
spec 66 446 2293
spec 6861 17 6862
refl 6839
law 6864
subst 6858 6837 6804 6863 6865
subst 6843 6844 6806 6856 6866
* 6414 1
+ 6859 6849
= 6868 6869
* 6451 1
+ 6849 59
= 6871 6872
all 6873
spec 80 446 2293
spec 6874 590 6875
spec 6870 17 6876
subst 6836 6839 6806 6867 6877
refl 6833
law 6879
subst 6835 6828 6806 6878 6880
+ 1 6830
= 6831 6882
spec 56 17 2293
refl 6829
law 6885
subst 6883 6817 17 6884 6886
subst 6832 6833 6807 6881 6887
* 6415 1
+ 55 6868
= 6889 6890
* 2301 1
+ 55 59
= 6892 6893
all 6894
spec 80 51 2293
spec 6895 6408 6896
spec 6891 17 6897
subst 6827 6829 6807 6888 6898
refl 6824
law 6900
subst 6826 6818 6807 6899 6901
+ 1 6821
= 6822 6903
refl 6819
law 6905
subst 6904 6817 17 6884 6906
subst 6823 6824 6808 6902 6907
* 6814 1
+ 55 6889
= 6909 6910
spec 6895 6409 6896
spec 6911 17 6912
subst 6816 6819 6808 6908 6913
* 1 112
= 6810 6915
refl 6809
law 6917
subst 6916 6401 6410 6538 6918
subst 6812 6813 6808 6914 6919
subst 6811 6809 6808 6920 6918
+ 17 6805
+ 17 6804
+ 6922 6923
* 112 597
+ 112 6925
+ 112 6845
+ 6926 6927
= 6928 1
+ 6805 6923
+ 17 6930
+ 6925 6927
+ 112 6932
= 6933 113
= 6932 1
+ 6805 6804
+ 17 6936
+ 6925 6845
+ 112 6938
= 6939 113
+ 6925 1
+ 1 6925
= 6941 6942
spec 15 6805 2293
spec 6943 6804 6944
refl 6937
law 6946
subst 6940 6936 6806 6945 6947
+ 6925 113
+ 112 6941
= 6949 6950
* 127 765
+ 6952 8
+ 6952 1
+ 5 6954
= 6953 6955
all 6956
spec 34 6805 2293
spec 6957 17 6958
spec 6951 6804 6959
subst 6935 6937 6807 6948 6960
refl 6931
law 6962
subst 6934 6930 6807 6961 6963
+ 6926 1
= 6965 6950
+ 127 5
+ 6967 1
+ 127 8
= 6968 6969
all 6970
spec 23 17 2293
spec 6971 6805 6972
spec 6966 6923 6973
subst 6929 6931 6808 6964 6974
+ 6922 6790
+ 6926 6793
= 6977 6965
= 6793 1
* 6540 17
* 6424 112
= 6981 1
+ 6817 6837
+ 6820 6840
= 6984 1
+ 17 6837
+ 112 6840
= 6987 113
refl 6986
law 6989
subst 6988 6837 6804 6863 6990
+ 1 6840
= 6984 6992
refl 6983
law 6994
subst 6993 6817 17 6884 6995
subst 6985 6986 6923 6991 6996
* 6424 1
+ 55 6859
= 6998 6999
spec 6895 446 6896
spec 7000 17 7001
subst 6982 6983 6923 6997 7002
= 6793 6915
refl 6790
law 7005
subst 7004 638 6540 6589 7006
subst 6979 6980 6923 7003 7007
refl 6976
law 7009
subst 6978 6790 6923 7008 7010
+ 1 6793
= 6794 7012
= 6792 1
* 6424 17
* 6494 112
= 7016 1
+ 6817 6838
+ 6820 6841
= 7019 1
+ 17 6838
+ 112 6841
= 7022 113
refl 7021
law 7024
subst 7023 6838 6805 6853 7025
= 7019 6857
refl 7018
law 7028
subst 7027 6817 17 6884 7029
subst 7020 7021 6922 7026 7030
* 6494 1
+ 55 6849
= 7032 7033
spec 6895 590 6896
spec 7034 17 7035
subst 7017 7018 6922 7031 7036
= 6792 6915
refl 6789
law 7039
subst 7038 848 6424 6531 7040
subst 7014 7015 6922 7037 7041
refl 6791
law 7043
subst 7013 6789 6922 7042 7044
subst 6803 6976 6924 7011 7045
subst 6803 6924 6808 6975 7046
subst 6803 6808 6809 6921 7047
subst 6796 6400 597 6802 7048
* 1022 1
+ 7050 6786
= 7051 6794
= 1 6782
+ 590 638
= 7054 597
imp 4342 1028
imp 3828 5395
imp 7057 89
imp 7058 89
imp 4350 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
imp 4348 7073
imp 7074 89
imp 7056 7075
imp 7076 89
= 4535 765
imp 7078 89
all 7079
imp 7080 89
= 446 0
imp 7081 7082
= 6553 798
imp 7084 89
all 7085
imp 7086 89
+ 1179 112
= 7088 1084
= 637 3803
imp 7090 89
all 7091
imp 7092 89
+ 3808 127
= 17 7094
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 7093 7099
imp 7100 89
imp 7101 89
imp 3800 7102
imp 7103 89
imp 7104 89
imp 258 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
* 59 798
= 7114 17
imp 7115 89
imp 1146 7116
imp 7117 89
imp 7118 89
imp 7113 7119
imp 7120 89
imp 7121 89
imp 4580 7122
imp 7123 89
imp 7124 89
imp 7089 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
imp 7087 7139
imp 7140 89
imp 7083 7141
imp 7142 89
+ 597 848
= 7144 765
= 3674 1563
imp 7146 89
all 7147
imp 7148 89
+ 1568 590
= 17 7150
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
imp 7149 7155
imp 7156 89
imp 7157 89
imp 1560 7158
imp 7159 89
imp 7160 89
imp 258 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
* 70 446
= 7170 112
imp 5711 7171
imp 1348 7172
imp 7169 7173
imp 7145 7174
imp 7143 7175
= 5985 798
imp 7177 89
all 7178
imp 7179 89
= 590 0
imp 7180 7181
+ 798 1
= 7183 1036
imp 7184 89
all 7185
imp 7186 89
+ 1084 112
= 7188 1047
= 169 5854
imp 7190 89
all 7191
imp 7192 89
imp 7193 297
all 7194
all 7195
* 4469 5
s 7197
= 1046 7198
imp 7199 89
all 7200
imp 7201 89
* 1 7198
+ 7203 446
= 17 7204
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 7202 7209
imp 7210 89
imp 7211 89
imp 7196 7212
imp 7213 89
imp 7214 89
imp 258 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
= 637 4555
imp 7224 89
all 7225
imp 7226 89
+ 4560 127
= 17 7228
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
imp 7227 7233
imp 7234 89
imp 7235 89
imp 4553 7236
imp 7237 89
imp 7238 89
imp 258 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
* 59 1036
= 7248 17
imp 7249 89
imp 1146 7250
imp 7251 89
imp 7252 89
imp 7247 7253
imp 7254 89
imp 7255 89
imp 7223 7256
imp 7257 89
imp 7258 89
imp 7189 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
imp 7187 7273
imp 7274 89
imp 7182 7275
imp 7276 89
+ 765 1022
= 7278 798
= 1023 1087
imp 7280 89
all 7281
imp 7282 89
+ 1092 597
= 17 7284
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
imp 7283 7289
imp 7290 89
imp 7291 89
imp 1083 7292
imp 7293 89
imp 7294 89
imp 258 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
= 2170 127
imp 5839 7304
imp 2701 7305
imp 7303 7306
imp 7279 7307
imp 7277 7308
all 7309
= 6098 1036
imp 7311 89
all 7312
imp 7313 89
= 597 0
imp 7314 7315
+ 1036 1
= 7317 1179
imp 7318 89
all 7319
imp 7320 89
+ 1047 112
= 7322 1076
= 169 5992
imp 7324 89
all 7325
imp 7326 89
imp 7327 297
all 7328
all 7329
* 4644 5
s 7331
= 1046 7332
imp 7333 89
all 7334
imp 7335 89
* 1 7332
+ 7337 446
= 17 7338
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
imp 7336 7343
imp 7344 89
imp 7345 89
imp 7330 7346
imp 7347 89
imp 7348 89
imp 258 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
= 637 7198
imp 7358 89
all 7359
imp 7360 89
+ 7203 127
= 17 7362
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
imp 7361 7367
imp 7368 89
imp 7369 89
imp 7196 7370
imp 7371 89
imp 7372 89
imp 258 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
* 59 1179
= 7382 17
imp 7383 89
imp 1146 7384
imp 7385 89
imp 7386 89
imp 7381 7387
imp 7388 89
imp 7389 89
imp 7357 7390
imp 7391 89
imp 7392 89
imp 7323 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 7321 7407
imp 7408 89
imp 7316 7409
imp 7410 89
+ 798 1222
= 7412 1036
imp 5977 2703
imp 1112 7414
imp 1075 7415
imp 7413 7416
imp 7411 7417
all 7418
all 7419
= 6211 1179
imp 7421 89
all 7422
imp 7423 89
= 765 0
imp 7424 7425
+ 1179 1
= 7427 1084
imp 7428 89
all 7429
imp 7430 89
+ 1076 112
= 7432 1038
= 169 6105
imp 7434 89
all 7435
imp 7436 89
imp 7437 297
all 7438
all 7439
* 5855 5
s 7441
= 1046 7442
imp 7443 89
all 7444
imp 7445 89
* 1 7442
+ 7447 446
= 17 7448
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
imp 7446 7453
imp 7454 89
imp 7455 89
imp 7440 7456
imp 7457 89
imp 7458 89
imp 258 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
= 637 7332
imp 7468 89
all 7469
imp 7470 89
+ 7337 127
= 17 7472
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
imp 7471 7477
imp 7478 89
imp 7479 89
imp 7330 7480
imp 7481 89
imp 7482 89
imp 258 7483
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
* 59 1084
= 7492 17
imp 7493 89
imp 1146 7494
imp 7495 89
imp 7496 89
imp 7491 7497
imp 7498 89
imp 7499 89
imp 7467 7500
imp 7501 89
imp 7502 89
imp 7433 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
all 7515
imp 7516 89
imp 7431 7517
imp 7518 89
imp 7426 7519
imp 7520 89
imp 1146 1148
imp 4374 7522
imp 3828 7523
imp 4350 7524
imp 7521 7525
all 7526
all 7527
all 7528
+ 1048 1
= 7530 1084
imp 7531 89
all 7532
imp 7533 89
imp 7534 1028
+ 1084 1
= 7536 1047
imp 7537 89
all 7538
imp 7539 89
+ 1038 112
= 7541 3793
= 169 6218
imp 7543 89
all 7544
imp 7545 89
imp 7546 297
all 7547
all 7548
* 5993 5
s 7550
= 1046 7551
imp 7552 89
all 7553
imp 7554 89
* 1 7551
+ 7556 446
= 17 7557
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
imp 7555 7562
imp 7563 89
imp 7564 89
imp 7549 7565
imp 7566 89
imp 7567 89
imp 258 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
= 637 7442
imp 7577 89
all 7578
imp 7579 89
+ 7447 127
= 17 7581
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 7580 7586
imp 7587 89
imp 7588 89
imp 7440 7589
imp 7590 89
imp 7591 89
imp 258 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 7600 1152
imp 7601 89
imp 7602 89
imp 7576 7603
imp 7604 89
imp 7605 89
imp 7542 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 7540 7620
imp 7621 89
imp 7535 7622
imp 7623 89
imp 7113 1252
imp 4580 7625
imp 7089 7626
imp 7624 7627
all 7628
all 7629
all 7630
all 7631
+ 3801 1
= 7633 590
imp 7634 89
all 7635
imp 7636 89
imp 7637 1028
= 1030 1076
imp 7639 89
all 7640
imp 7641 89
= 1035 4546
= 169 6324
imp 7644 89
all 7645
imp 7646 89
imp 7647 297
all 7648
all 7649
* 6106 5
s 7651
= 1046 7652
imp 7653 89
all 7654
imp 7655 89
* 1 7652
+ 7657 446
= 17 7658
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
imp 7656 7663
imp 7664 89
imp 7665 89
imp 7650 7666
imp 7667 89
imp 7668 89
imp 258 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 7677 1155
imp 7678 89
imp 7679 89
imp 7643 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
imp 7642 7694
imp 7695 89
imp 7638 7696
imp 7697 89
= 1177 1047
imp 7223 1253
imp 7699 7700
imp 7698 7701
all 7702
all 7703
all 7704
all 7705
all 7706
spec 1262 597 2293
spec 7707 590 7708
spec 7632 127 7709
spec 7529 638 7710
spec 7420 17 7711
spec 7310 5 7712
spec 7176 5571 7713
mp 7077 7714 2293
= 7144 1
subst 6798 6400 6409 6535 6533
= 7144 4344
refl 7054
law 7719
subst 7718 638 6540 6589 7720
subst 7716 6544 6409 6560 7721
subst 7716 6409 6400 7717 7722
subst 7716 6400 597 2293 7723
mp 7055 7715 7724
mp 1348 7725 2293
mp 1372 7726 2293
mp 5602 7727 6769
refl 6775
law 7729
subst 7053 6775 17 7728 7730
* 848 1
+ 6792 7732
= 7733 6794
= 1 6785
= 6400 597
imp 4402 2670
imp 4433 2707
imp 7738 89
imp 7739 89
imp 3828 7740
imp 7741 89
imp 7742 89
imp 4409 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 4407 7757
imp 7758 89
imp 7737 7759
imp 7760 89
= 4535 1222
imp 7762 89
all 7763
imp 7764 89
imp 7765 1028
= 3782 798
imp 7767 89
all 7768
imp 7769 89
= 5725 1084
imp 5750 1152
imp 7772 89
imp 7773 89
imp 4580 7774
imp 7775 89
imp 7776 89
imp 7771 7777
imp 7778 89
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 7770 7791
imp 7792 89
imp 7766 7793
imp 7794 89
= 6402 765
* 5712 127
= 7797 112
imp 6738 7798
imp 5656 7799
imp 7169 7800
imp 7796 7801
imp 7795 7802
= 5985 1187
imp 7804 89
all 7805
imp 7806 89
imp 7807 7082
= 4535 1036
imp 7809 89
all 7810
imp 7811 89
= 5852 1047
imp 5914 7119
imp 7814 89
imp 7815 89
imp 7223 7816
imp 7817 89
imp 7818 89
imp 7813 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
all 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
imp 7812 7833
imp 7834 89
imp 7808 7835
imp 7836 89
+ 1222 597
= 7838 798
= 1373 127
imp 6682 7840
imp 4069 7841
imp 7303 7842
imp 7839 7843
imp 7837 7844
all 7845
= 6098 1321
imp 7847 89
all 7848
imp 7849 89
imp 7850 7181
= 5985 1179
imp 7852 89
all 7853
imp 7854 89
= 5990 1076
imp 6052 7253
imp 7857 89
imp 7858 89
imp 7357 7859
imp 7860 89
imp 7861 89
imp 7856 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
all 7874
imp 7875 89
imp 7855 7876
imp 7877 89
imp 7851 7878
imp 7879 89
+ 1187 765
= 7881 1036
imp 6626 2171
imp 4237 7883
imp 1075 7884
imp 7882 7885
imp 7880 7886
all 7887
all 7888
= 6211 1561
imp 7890 89
all 7891
imp 7892 89
imp 7893 7315
= 6098 1084
imp 7895 89
all 7896
imp 7897 89
= 6103 1038
imp 6165 7387
imp 7900 89
imp 7901 89
imp 7467 7902
imp 7903 89
imp 7904 89
imp 7899 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 7898 7919
imp 7920 89
imp 7894 7921
imp 7922 89
imp 1146 2703
imp 4433 7924
imp 3828 7925
imp 4409 7926
imp 7923 7927
all 7928
all 7929
all 7930
= 7530 1085
imp 7932 89
all 7933
imp 7934 89
imp 7935 1028
= 6211 1047
imp 7937 89
all 7938
imp 7939 89
= 6216 3793
imp 7576 6281
imp 7942 89
imp 7943 89
imp 7941 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 7940 7958
imp 7959 89
imp 7936 7960
imp 7961 89
imp 5750 1252
imp 4580 7963
imp 7771 7964
imp 7962 7965
all 7966
all 7967
all 7968
all 7969
spec 7707 848 7708
spec 7970 112 7971
spec 7931 446 7972
spec 7889 17 7973
spec 7846 1120 7974
spec 7803 1 7975
mp 7761 7976 2293
mp 7736 7977 2293
mp 1348 7978 2293
mp 5629 7979 6713
mp 5479 7980 2293
refl 6778
law 7982
subst 7735 6778 17 7981 7983
subst 7734 17 6778 7984 7044
subst 7052 17 6775 7731 7985
subst 6788 6791 5574 7049 7986
* 5 112
* 1 7988
* 112 446
* 5 7990
* 1 7991
* 446 590
* 112 7993
* 5 7994
* 1 7995
* 5 6845
* 1 7997
* 5 127
* 1 7999
* 127 446
* 5 8001
* 1 8002
* 127 7993
* 5 8004
* 1 8005
* 127 590
* 5 8007
* 1 8008
+ 8006 8009
+ 8003 8010
+ 8000 8011
+ 7998 8012
+ 7996 8013
+ 7992 8014
+ 7989 8015
= 1 6787
+ 7996 7998
+ 7992 8018
+ 7989 8019
+ 8012 8020
* 5 6804
* 17 7993
* 5 8023
* 590 597
* 446 8025
* 17 8026
* 5 8027
* 446 597
* 17 8029
* 5 8030
+ 8028 8031
+ 8024 8032
+ 8022 8033
* 17 127
* 5 8035
* 17 8007
* 5 8037
* 127 8025
* 17 8039
* 5 8040
* 127 597
* 17 8042
* 5 8043
+ 8041 8044
+ 8038 8045
+ 8036 8046
+ 8034 8047
= 8048 1
+ 7998 8011
+ 7996 8050
+ 7992 8051
+ 7989 8052
+ 8000 8053
+ 8044 8033
+ 8041 8055
+ 8038 8056
+ 8036 8057
+ 8022 8058
= 8059 1
+ 8000 8052
+ 7989 8061
+ 8022 8057
+ 8036 8063
+ 8036 1
= 8064 8065
= 8063 1
+ 8000 8051
+ 7992 8068
+ 8022 8056
+ 8038 8070
+ 8038 1
= 8071 8072
= 8070 1
+ 8000 8050
+ 7996 8075
+ 8022 8055
+ 8041 8077
+ 8041 1
= 8078 8079
+ 8044 1
+ 8022 8081
+ 8022 1
+ 8044 8083
= 8082 8084
* 17 6845
+ 8086 8
+ 8086 1
+ 5 8088
= 8087 8089
all 8090
spec 34 8000 2293
spec 8091 7998 8092
spec 8085 8011 8093
refl 8076
law 8095
subst 8080 8075 8013 8094 8096
+ 8022 8079
+ 8041 8083
= 8098 8099
spec 8091 7996 8092
spec 8100 8050 8101
subst 8074 8076 8014 8097 8102
refl 8069
law 8104
subst 8073 8068 8014 8103 8105
+ 8022 8072
+ 8038 8083
= 8107 8108
spec 8091 7992 8092
spec 8109 8051 8110
subst 8067 8069 8015 8106 8111
refl 8062
law 8113
subst 8066 8061 8015 8112 8114
+ 8022 8065
+ 8036 8083
= 8116 8117
spec 8091 7989 8092
spec 8118 8052 8119
subst 8060 8062 8016 8115 8120
+ 8011 8020
+ 8000 8122
+ 8033 8047
+ 8022 8124
= 8125 8083
= 8124 1
+ 7998 8010
+ 7996 8128
+ 7992 8129
+ 7989 8130
+ 8003 8131
+ 8044 8032
+ 8041 8133
+ 8038 8134
+ 8036 8135
+ 8024 8136
= 8137 1
+ 8003 8130
+ 7989 8139
+ 8024 8135
+ 8036 8141
= 8142 8065
= 8141 1
+ 8003 8129
+ 7992 8145
+ 8024 8134
+ 8038 8147
= 8148 8072
= 8147 1
+ 8003 8128
+ 7996 8151
+ 8024 8133
+ 8041 8153
= 8154 8079
+ 8024 8081
+ 8024 1
+ 8044 8157
= 8156 8158
* 112 8025
* 17 8160
+ 8161 8
+ 8161 1
+ 5 8163
= 8162 8164
all 8165
spec 34 8003 2293
spec 8166 7998 8167
spec 8159 8010 8168
refl 8152
law 8170
subst 8155 8151 8050 8169 8171
+ 8024 8079
+ 8041 8157
= 8173 8174
spec 8166 7996 8167
spec 8175 8128 8176
subst 8150 8152 8051 8172 8177
refl 8146
law 8179
subst 8149 8145 8051 8178 8180
+ 8024 8072
+ 8038 8157
= 8182 8183
spec 8166 7992 8167
spec 8184 8129 8185
subst 8144 8146 8052 8181 8186
refl 8140
law 8188
subst 8143 8139 8052 8187 8189
+ 8024 8065
+ 8036 8157
= 8191 8192
spec 8166 7989 8167
spec 8193 8130 8194
subst 8138 8140 8053 8190 8195
+ 8010 8020
+ 8003 8197
+ 8032 8047
+ 8024 8199
= 8200 8157
= 8199 1
+ 7998 8009
+ 7996 8203
+ 7992 8204
+ 7989 8205
+ 8006 8206
+ 8044 8031
+ 8041 8208
+ 8038 8209
+ 8036 8210
+ 8028 8211
= 8212 1
+ 8006 8205
+ 7989 8214
+ 8028 8210
+ 8036 8216
= 8217 8065
= 8216 1
+ 8006 8204
+ 7992 8220
+ 8028 8209
+ 8038 8222
= 8223 8072
= 8222 1
+ 8006 8203
+ 7996 8226
+ 8028 8208
+ 8041 8228
= 8229 8079
+ 8028 8081
+ 8028 1
+ 8044 8232
= 8231 8233
* 597 765
* 590 8235
* 112 8236
* 17 8237
+ 8238 8
+ 8238 1
+ 5 8240
= 8239 8241
all 8242
spec 34 8006 2293
spec 8243 7998 8244
spec 8234 8009 8245
refl 8227
law 8247
subst 8230 8226 8128 8246 8248
+ 8028 8079
+ 8041 8232
= 8250 8251
spec 8243 7996 8244
spec 8252 8203 8253
subst 8225 8227 8129 8249 8254
refl 8221
law 8256
subst 8224 8220 8129 8255 8257
+ 8028 8072
+ 8038 8232
= 8259 8260
spec 8243 7992 8244
spec 8261 8204 8262
subst 8219 8221 8130 8258 8263
refl 8215
law 8265
subst 8218 8214 8130 8264 8266
+ 8028 8065
+ 8036 8232
= 8268 8269
spec 8243 7989 8244
spec 8270 8205 8271
subst 8213 8215 8131 8267 8272
+ 8009 8020
+ 8006 8274
+ 8031 8047
+ 8028 8276
= 8277 8232
= 8276 1
+ 8009 8019
+ 7989 8280
+ 8031 8046
+ 8036 8282
= 8283 8065
= 8282 1
+ 8009 8018
+ 7992 8286
+ 8031 8045
+ 8038 8288
= 8289 8072
= 8288 1
+ 8009 7998
+ 7996 8292
+ 8031 8044
+ 8041 8294
= 8295 8079
+ 8031 1
+ 1 8031
= 8297 8298
spec 15 8009 2293
spec 8299 7998 8300
refl 8293
law 8302
subst 8296 8292 8203 8301 8303
+ 8031 8079
+ 8041 8297
= 8305 8306
* 590 765
* 112 8308
* 17 8309
+ 8310 8
+ 8310 1
+ 5 8312
= 8311 8313
all 8314
spec 34 8009 2293
spec 8315 7996 8316
spec 8307 7998 8317
subst 8291 8293 8204 8304 8318
refl 8287
law 8320
subst 8290 8286 8204 8319 8321
+ 8031 8072
+ 8038 8297
= 8323 8324
spec 8315 7992 8316
spec 8325 8018 8326
subst 8285 8287 8205 8322 8327
refl 8281
law 8329
subst 8284 8280 8205 8328 8330
+ 8031 8065
+ 8036 8297
= 8332 8333
spec 8315 7989 8316
spec 8334 8019 8335
subst 8279 8281 8206 8331 8336
refl 8275
law 8338
subst 8278 8274 8206 8337 8339
+ 8032 1
+ 8028 8297
= 8341 8342
+ 8238 5
+ 8344 1
= 8345 8239
all 8346
spec 23 8006 2293
spec 8347 8009 8348
spec 8343 8020 8349
subst 8202 8275 8207 8340 8350
subst 8202 8207 8131 8273 8351
refl 8198
law 8353
subst 8201 8197 8131 8352 8354
+ 8033 1
+ 8024 8341
= 8356 8357
+ 8161 5
+ 8359 1
= 8360 8162
all 8361
spec 23 8003 2293
spec 8362 8010 8363
spec 8358 8020 8364
subst 8127 8198 8132 8355 8365
subst 8127 8132 8053 8196 8366
refl 8123
law 8368
subst 8126 8122 8053 8367 8369
+ 8034 1
+ 8022 8356
= 8371 8372
+ 8086 5
+ 8374 1
= 8375 8087
all 8376
spec 23 8000 2293
spec 8377 8011 8378
spec 8373 8020 8379
subst 8049 8123 8054 8370 8380
subst 8049 8054 8016 8121 8381
+ 8012 6779
+ 8034 6786
= 8384 8371
= 6786 1
+ 7989 7998
* 6540 8387
+ 8036 8044
* 6424 8389
= 8390 1
+ 7992 7996
+ 8387 8392
+ 8038 8041
+ 8389 8394
= 8395 1
+ 7998 8392
+ 7989 8397
+ 8044 8394
+ 8036 8399
= 8400 8065
= 8399 1
+ 7998 7996
+ 7992 8403
+ 8044 8041
+ 8038 8405
= 8406 8072
+ 1 8044
= 8081 8408
spec 15 7998 2293
spec 8409 7996 8410
refl 8404
law 8412
subst 8407 8403 8018 8411 8413
+ 8044 8072
+ 8038 8081
= 8415 8416
* 446 765
* 112 8418
* 17 8419
+ 8420 8
+ 8420 1
+ 5 8422
= 8421 8423
all 8424
spec 34 7998 2293
spec 8425 7992 8426
spec 8417 7996 8427
subst 8402 8404 8019 8414 8428
refl 8398
law 8430
subst 8401 8397 8019 8429 8431
+ 8389 1
+ 8036 8081
= 8433 8434
* 17 7990
+ 8436 5
+ 8437 1
+ 8436 8
= 8438 8439
all 8440
spec 23 7989 2293
spec 8441 7998 8442
spec 8435 8392 8443
subst 8396 8398 8020 8432 8444
* 51 8387
* 446 8387
+ 8446 8447
* 51 8389
* 590 8389
+ 8449 8450
= 8451 1
+ 8387 8447
+ 8389 8450
= 8454 8433
= 8450 1
* 446 7989
* 446 7998
+ 8457 8458
* 590 8036
* 590 8044
+ 8460 8461
= 8462 1
+ 7992 8458
+ 8038 8461
= 8465 8072
= 8461 1
* 446 7997
* 1 8468
* 590 8043
* 5 8470
= 8471 59
= 8470 1
* 446 6845
* 5 8474
* 590 8042
* 17 8476
= 8477 70
= 8476 1
* 7990 590
* 8007 1
* 127 6859
= 8481 8482
* 446 5
* 8484 1
* 446 59
= 8485 8486
all 8487
spec 86 112 2293
spec 8488 446 8489
spec 8483 590 8490
* 446 112
* 8492 590
* 590 127
* 8494 597
= 8495 6850
spec 6861 112 6862
refl 8493
law 8498
subst 8496 8492 7990 8497 8499
= 1 8495
* 8494 1
* 127 1
* 590 8503
= 8502 8504
* 597 5
* 8506 1
* 597 59
= 8507 8508
all 8509
spec 86 446 2293
spec 8510 112 8511
spec 8505 590 8512
subst 8501 8493 8474 8513 8499
subst 8479 8493 8480 8500 8514
subst 8479 8480 7994 8491 8515
refl 8475
law 8517
subst 8478 8474 7994 8516 8518
* 5 446
* 8520 6845
* 6805 1
* 17 6859
= 8522 8523
* 148 1
* 112 59
= 8525 8526
all 8527
spec 86 5 2293
spec 8528 446 8529
spec 8524 6845 8530
* 8484 6845
* 6838 8042
* 1 8042
= 8533 8534
spec 6861 5 6862
refl 8532
law 8537
subst 8535 8484 8520 8536 8538
= 1 8533
* 6838 1
* 590 70
= 8541 8542
spec 8510 5 8511
spec 8543 6845 8544
subst 8540 8532 8468 8545 8538
subst 8473 8532 8521 8539 8546
subst 8473 8521 8475 8531 8547
subst 8473 8475 7995 8519 8548
refl 8469
law 8550
subst 8472 8468 7995 8549 8551
* 1 446
* 8553 7997
* 5 590
* 8555 1
* 5 6859
= 8556 8557
spec 86 1 2293
spec 85 446 8559
spec 8558 7997 8560
* 446 1
* 8562 7997
* 590 5
* 8564 8043
* 1 8043
= 8565 8566
spec 6861 1 6862
refl 8563
law 8569
subst 8567 8562 8553 8568 8570
= 1 8565
* 8564 1
* 590 59
= 8573 8574
spec 8510 1 8511
spec 8575 7997 8576
subst 8572 8563 8458 8577 8570
subst 8467 8563 8554 8571 8578
subst 8467 8554 8469 8561 8579
subst 8467 8469 7996 8552 8580
refl 8464
law 8582
subst 8466 8458 7996 8581 8583
+ 1 8461
= 8462 8585
= 8460 1
* 446 7988
* 1 8588
* 590 8035
* 5 8590
= 8591 59
= 8590 1
* 5 8492
* 17 8494
= 8595 70
refl 8594
law 8597
subst 8596 8492 7990 8497 8598
* 8520 112
spec 8524 112 8530
* 8484 112
* 6838 127
* 1 127
= 8603 8604
refl 8602
law 8606
subst 8605 8484 8520 8536 8607
= 1 8603
spec 8543 112 8544
subst 8609 8602 8588 8610 8607
subst 8593 8602 8600 8608 8611
subst 8593 8600 8594 8601 8612
subst 8593 8594 7991 8599 8613
refl 8589
law 8615
subst 8592 8588 7991 8614 8616
* 8553 7988
spec 8558 7988 8560
* 8562 7988
* 8564 8035
* 1 8035
= 8621 8622
refl 8620
law 8624
subst 8623 8562 8553 8568 8625
= 1 8621
spec 8575 7988 8576
subst 8627 8620 8457 8628 8625
subst 8587 8620 8618 8626 8629
subst 8587 8618 8589 8619 8630
subst 8587 8589 7992 8617 8631
refl 8459
law 8633
subst 8586 8457 7992 8632 8634
subst 8463 8464 8392 8584 8635
* 590 8065
+ 8460 6859
= 8637 8638
* 597 8
+ 8506 6849
= 8640 8641
all 8642
spec 74 446 2293
spec 8643 7989 8644
spec 8639 7998 8645
subst 8456 8459 8392 8636 8646
refl 8453
law 8648
subst 8455 8447 8392 8647 8649
+ 1 8450
= 8451 8651
= 8449 1
* 51 7989
* 51 7998
+ 8654 8655
* 51 8036
* 51 8044
+ 8657 8658
= 8659 1
+ 7989 8655
+ 8036 8658
= 8662 8065
spec 56 7998 2293
refl 8661
law 8665
subst 8663 8655 7998 8664 8666
+ 1 8658
= 8659 8668
spec 56 7989 2293
refl 8656
law 8671
subst 8669 8654 7989 8670 8672
subst 8660 8661 8387 8667 8673
* 51 8065
+ 8657 55
= 8675 8676
* 51 8
+ 244 55
= 8678 8679
all 8680
spec 74 51 2293
spec 8681 7989 8682
spec 8677 7998 8683
subst 8653 8656 8387 8674 8684
refl 8448
law 8686
subst 8652 8446 8387 8685 8687
subst 8452 8453 8393 8650 8688
spec 7000 8387 7001
subst 8391 8448 8393 8689 8690
subst 8391 8393 8020 8445 8691
* 6540 6778
* 6424 6785
= 8694 6998
= 6785 1
* 1 8555
+ 64 8697
* 8698 112
* 5 17
* 17 597
* 5 8701
+ 8700 8702
* 8703 127
= 8704 1
* 64 112
* 8697 112
+ 8706 8707
* 8700 127
* 8702 127
+ 8709 8710
= 8711 1
+ 7989 8707
+ 8036 8710
= 8714 8065
= 8710 1
* 8555 112
* 1 8717
* 8701 127
* 5 8719
= 8720 59
= 8719 1
* 5 6840
* 597 127
* 17 8724
= 8725 70
spec 6851 112 6852
refl 8723
law 8728
subst 8726 6840 6845 8727 8729
* 8701 1
* 17 6849
= 8731 8732
spec 8528 590 8529
spec 8733 112 8734
subst 8722 8723 7997 8730 8735
refl 8718
law 8737
subst 8721 8717 7997 8736 8738
* 8702 1
* 5 8731
= 8740 8741
spec 85 8555 8559
spec 8742 112 8743
subst 8716 8718 7998 8739 8744
refl 8713
law 8746
subst 8715 8707 7998 8745 8747
+ 1 8710
= 8711 8749
* 8700 1
* 5 70
= 8751 8752
spec 85 5 8559
spec 8753 112 8754
refl 8708
law 8756
subst 8750 8706 7989 8755 8757
subst 8712 8713 8387 8748 8758
* 8703 1
+ 8751 8740
= 8760 8761
* 17 112
+ 8763 5
* 8764 1
* 8763 1
+ 8766 59
= 8765 8767
all 8768
spec 80 64 2293
spec 8769 8697 8770
spec 8762 112 8771
subst 8705 8708 8387 8759 8772
= 6785 8604
= 6784 1
+ 5 8555
* 8776 1
+ 17 8701
* 8778 5
= 8779 1
+ 59 8556
* 8701 5
+ 69 8782
= 8783 1
+ 64 8556
+ 8700 8782
+ 8700 1
= 8786 8787
= 8782 1
* 5 6860
* 5 597
* 17 8791
= 8792 1
* 64 590
spec 8753 590 8754
* 69 597
= 8796 6850
* 1 17
= 70 8798
spec 66 5 2293
spec 8799 1 8800
refl 2170
law 8802
subst 8797 59 64 8801 8803
= 1 8796
spec 8528 1 8529
spec 84 590 8806
subst 8805 2170 8790 8807 8803
subst 8793 2170 8794 8804 8808
subst 8793 8794 8697 8795 8809
* 17 8506
= 8811 70
spec 6851 1 6852
refl 8557
law 8814
subst 8812 6859 6860 8813 8815
spec 8733 1 8734
subst 8789 8557 8790 8816 8817
subst 8789 8790 8697 8810 8818
refl 8785
law 8820
subst 8788 8556 8697 8819 8821
+ 1 8782
= 8783 8823
refl 8781
law 8825
subst 8824 59 64 8801 8826
subst 8784 8785 8698 8822 8827
* 8778 1
+ 70 8731
= 8829 8830
* 135 1
+ 335 59
= 8832 8833
all 8834
spec 80 5 2293
spec 8835 8555 8836
spec 8831 1 8837
subst 8780 8781 8698 8828 8838
= 6784 64
= 5574 1
* 6424 5
* 6494 17
= 8843 1
+ 244 8564
* 597 17
+ 6817 8846
= 8847 1
+ 5 8564
+ 17 8846
= 8850 25
spec 6851 5 6852
refl 8849
law 8853
subst 8851 8564 8555 8852 8854
+ 1 8846
= 8847 8856
spec 56 5 2293
refl 8845
law 8859
subst 8857 244 5 8858 8860
subst 8848 8849 8776 8855 8861
spec 7034 5 7035
subst 8844 8845 8776 8862 8863
= 5574 8798
refl 1120
law 8866
subst 8865 848 6424 6531 8867
subst 8841 8842 8776 8864 8868
refl 6777
law 8870
subst 8840 1120 8776 8869 8871
subst 8775 8777 8698 8839 8872
subst 8774 6777 8698 8873 7983
subst 8696 8699 8387 8773 8874
refl 8693
law 8876
subst 8695 6778 8387 8875 8877
* 1 6785
= 6786 8879
refl 6779
law 8881
subst 8880 638 6540 6589 8882
subst 8386 8693 8388 8878 8883
subst 8386 8388 8020 8692 8884
refl 8383
law 8886
subst 8385 6779 8020 8885 8887
+ 1 6786
= 6787 8889
= 6783 1
+ 8000 8003
* 6424 8892
+ 8022 8024
* 6494 8894
= 8895 1
+ 8892 8010
+ 8894 1
+ 8022 8157
= 8898 8899
spec 8377 8003 8378
spec 8900 8010 8901
* 51 8892
* 590 8892
+ 8903 8904
* 51 8894
* 597 8894
+ 8906 8907
= 8908 1
+ 8892 8904
+ 8894 8907
= 8911 8898
= 8907 1
+ 8009 8006
spec 8299 8006 8300
* 590 8000
* 590 8003
+ 8916 8917
* 597 8022
* 597 8024
+ 8919 8920
= 8921 1
+ 8009 8917
+ 8031 8920
= 8924 8297
= 8920 1
* 590 8002
* 1 8927
* 597 8023
* 5 8929
= 8930 59
= 8929 1
* 590 8001
* 5 8933
* 597 7993
* 17 8935
= 8936 70
= 8935 1
* 590 446
* 127 8939
* 597 590
* 446 8941
= 8942 8562
spec 6851 446 6852
refl 8940
law 8945
subst 8943 8939 7993 8944 8946
* 8007 446
* 8029 1
* 446 6849
= 8949 8950
all 8575
spec 86 127 2293
spec 8952 590 8953
spec 8951 446 8954
* 8494 446
* 597 446
* 8957 590
= 8958 6860
spec 6851 127 6852
refl 8956
law 8961
subst 8959 8494 8007 8960 8962
= 1 8958
* 8957 1
* 597 8562
= 8965 8966
* 765 5
* 8968 1
* 765 59
= 8969 8970
all 8971
spec 86 590 2293
spec 8972 127 8973
spec 8967 446 8974
subst 8964 8956 8933 8975 8962
subst 8938 8956 8948 8963 8976
subst 8938 8948 8940 8955 8977
subst 8938 8940 8004 8947 8978
refl 8934
law 8980
subst 8937 8933 8004 8979 8981
* 8555 8001
spec 8733 8001 8734
* 8564 8001
* 8846 7993
* 1 7993
= 8986 8987
refl 8985
law 8989
subst 8988 8564 8555 8852 8990
= 1 8986
* 8846 1
* 597 70
= 8993 8994
spec 8972 5 8973
spec 8995 8001 8996
subst 8992 8985 8927 8997 8990
subst 8932 8985 8983 8991 8998
subst 8932 8983 8934 8984 8999
subst 8932 8934 8005 8982 9000
refl 8928
law 9002
subst 8931 8927 8005 9001 9003
* 6860 8002
* 8791 1
* 5 6849
= 9006 9007
spec 85 590 8559
spec 9008 8002 9009
* 6859 8002
* 8506 8023
* 1 8023
= 9012 9013
refl 9011
law 9015
subst 9014 6859 6860 8813 9016
= 1 9012
spec 8972 1 8973
spec 8509 8002 9019
subst 9018 9011 8917 9020 9016
subst 8926 9011 9005 9017 9021
subst 8926 9005 8928 9010 9022
subst 8926 8928 8006 9004 9023
refl 8923
law 9025
subst 8925 8917 8006 9024 9026
+ 1 8920
= 8921 9028
= 8919 1
* 590 7999
* 1 9031
* 597 6804
* 5 9033
= 9034 59
= 9033 1
* 5 8494
* 17 8957
= 9038 70
refl 9037
law 9040
subst 9039 8494 8007 8960 9041
* 8555 127
spec 8733 127 8734
* 8564 127
* 8846 446
= 9046 8553
refl 9045
law 9048
subst 9047 8564 8555 8852 9049
= 1 9046
spec 8995 127 8996
subst 9051 9045 9031 9052 9049
subst 9036 9045 9043 9050 9053
subst 9036 9043 9037 9044 9054
subst 9036 9037 8008 9042 9055
refl 9032
law 9057
subst 9035 9031 8008 9056 9058
* 6860 7999
spec 9008 7999 9009
* 6859 7999
* 8506 6804
* 1 6804
= 9063 9064
refl 9062
law 9066
subst 9065 6859 6860 8813 9067
= 1 9063
spec 8509 7999 9019
subst 9069 9062 8916 9070 9067
subst 9030 9062 9060 9068 9071
subst 9030 9060 9032 9061 9072
subst 9030 9032 8009 9059 9073
refl 8918
law 9075
subst 9029 8916 8009 9074 9076
subst 8922 8923 8914 9027 9077
* 597 8083
+ 8919 6849
= 9079 9080
* 765 8
* 765 1
+ 8968 9083
= 9082 9084
all 9085
spec 74 590 2293
spec 9086 8000 9087
spec 9081 8003 9088
subst 8913 8918 8914 9078 9089
subst 8913 8914 8010 8915 9090
refl 8910
law 9092
subst 8912 8904 8010 9091 9093
+ 1 8907
= 8908 9095
= 8906 1
* 51 8000
* 51 8003
+ 9098 9099
* 51 8022
* 51 8024
+ 9101 9102
= 9103 1
+ 8000 9099
+ 8022 9102
= 9106 8083
spec 56 8003 2293
refl 9105
law 9109
subst 9107 9099 8003 9108 9110
+ 1 9102
= 9103 9112
spec 56 8000 2293
refl 9100
law 9115
subst 9113 9098 8000 9114 9116
subst 9104 9105 8892 9111 9117
* 51 8083
+ 9101 55
= 9119 9120
spec 8681 8000 8682
spec 9121 8003 9122
subst 9097 9100 8892 9118 9123
refl 8905
law 9125
subst 9096 8903 8892 9124 9126
subst 8909 8910 8897 9094 9127
spec 7034 8892 7035
subst 8896 8905 8897 9128 9129
subst 8896 8897 8012 8902 9130
* 6424 6775
* 6494 6782
= 9133 7032
= 6782 1
* 1 8520
+ 64 9136
* 9137 127
* 5 6805
+ 8700 9139
* 9140 446
= 9141 1
* 64 127
* 9136 127
+ 9143 9144
* 8700 446
* 9139 446
+ 9146 9147
= 9148 1
+ 8000 9144
+ 8022 9147
= 9151 8083
= 9147 1
* 8520 127
* 1 9154
* 6805 446
* 5 9156
= 9157 59
= 9156 1
* 446 127
* 5 9160
* 17 8939
= 9162 70
spec 6861 127 6862
refl 9161
law 9165
subst 9163 9160 8001 9164 9166
spec 8524 127 8530
subst 9159 9161 8002 9167 9168
refl 9155
law 9170
subst 9158 9154 8002 9169 9171
* 9139 1
* 5 8522
= 9173 9174
spec 85 8520 8559
spec 9175 127 9176
subst 9153 9155 8003 9172 9177
refl 9150
law 9179
subst 9152 9144 8003 9178 9180
+ 1 9147
= 9148 9182
spec 8753 127 8754
refl 9145
law 9185
subst 9183 9143 8000 9184 9186
subst 9149 9150 8892 9181 9187
* 9140 1
+ 8751 9173
= 9189 9190
spec 8769 9136 8770
spec 9191 127 9192
subst 9142 9145 8892 9188 9193
= 6782 8553
= 6781 1
+ 1 8553
* 5 9197
* 17 8776
= 9199 1
* 5 8553
+ 59 9201
* 17 8555
+ 69 9203
= 9204 1
+ 64 9201
+ 8700 9203
= 9207 8787
= 9203 1
* 64 446
spec 8753 446 8754
* 69 590
= 9212 6860
refl 1373
law 9214
subst 9213 59 64 8801 9215
= 1 9212
spec 84 446 8806
subst 9217 1373 9201 9218 9215
subst 9209 1373 9210 9216 9219
subst 9209 9210 9136 9211 9220
refl 9206
law 9222
subst 9208 9201 9136 9221 9223
+ 1 9203
= 9204 9225
refl 9202
law 9227
subst 9226 59 64 8801 9228
subst 9205 9206 9137 9224 9229
* 112 8
+ 148 335
= 9231 9232
all 9233
spec 74 5 2293
spec 9234 1 9235
spec 72 8553 9236
subst 9200 9202 9137 9230 9237
= 6781 70
= 1120 1
* 6540 1
= 8842 1
+ 55 8562
= 8845 1
+ 1 8562
= 8849 8
refl 9245
law 9247
subst 9246 8562 8553 8568 9248
+ 1 8564
= 8845 9250
refl 9243
law 9252
subst 9251 55 1 3876 9253
subst 9244 9245 9197 9249 9254
spec 7000 1 7001
subst 9242 9243 9197 9255 9256
= 1120 64
refl 5571
law 9259
subst 9258 638 6540 6589 9260
subst 9240 9241 9197 9257 9261
refl 6774
law 9263
subst 9239 5571 9197 9262 9264
subst 9196 9198 9137 9238 9265
subst 9195 6774 9137 9266 7730
subst 9135 9138 8892 9194 9267
refl 9132
law 9269
subst 9134 6775 8892 9268 9270
* 1 6782
= 6783 9272
refl 6776
law 9274
subst 9273 848 6424 6531 9275
subst 8891 9132 8893 9271 9276
subst 8891 8893 8012 9131 9277
refl 6780
law 9279
subst 8890 6776 8012 9278 9280
subst 6788 8383 8021 8888 9281
subst 6788 8021 8016 8382 9282
subst 8017 6780 8016 9283 9280
* 5 7993
* 1 9285
+ 9286 8697
+ 9136 9287
+ 64 9288
+ 112 127
* 9289 9290
* 17 8025
* 5 9292
+ 9293 8702
+ 9139 9294
+ 8700 9295
+ 127 446
* 9296 9297
= 9298 1
+ 7989 8000
+ 9300 8052
+ 8036 8022
+ 9302 8057
= 9303 1
+ 9302 1
= 9305 8117
spec 8441 8000 8442
spec 9306 8052 9307
subst 9304 8062 8016 8115 9308
* 64 9290
* 9288 9290
+ 9310 9311
* 8700 9297
* 9295 9297
+ 9313 9314
= 9315 1
+ 9300 9311
+ 9302 9314
= 9318 9305
= 9314 1
+ 7992 8003
+ 9321 8129
+ 8038 8024
+ 9323 8134
= 9324 1
+ 9323 1
= 9326 8183
* 112 8029
* 17 9328
+ 9329 5
+ 9330 1
+ 9329 8
= 9331 9332
all 9333
spec 23 7992 2293
spec 9334 8003 9335
spec 9327 8129 9336
subst 9325 8146 8052 8181 9337
* 9136 9290
* 9287 9290
+ 9339 9340
* 9139 9297
* 9294 9297
+ 9342 9343
= 9344 1
+ 9321 9340
+ 9323 9343
= 9347 9326
= 9343 1
+ 7996 8006
+ 9350 8203
+ 8041 8028
+ 9352 8208
= 9353 1
+ 9352 1
= 9355 8251
* 446 8235
* 112 9357
* 17 9358
+ 9359 5
+ 9360 1
+ 9359 8
= 9361 9362
all 9363
spec 23 7996 2293
spec 9364 8006 9365
spec 9356 8203 9366
subst 9354 8227 8129 8249 9367
* 9286 9290
* 8697 9290
+ 9369 9370
* 9293 9297
* 8702 9297
+ 9372 9373
= 9374 1
+ 9350 9370
+ 9352 9373
= 9377 9355
= 9373 1
* 8697 127
+ 8707 9380
* 8702 446
+ 8710 9382
= 9383 1
+ 7998 9380
+ 8044 9382
= 9386 8081
= 9382 1
* 1 9043
* 8701 446
* 5 9390
= 9391 59
= 9390 1
subst 9393 9037 8008 9042 9044
refl 9389
law 9395
subst 9392 9043 8008 9394 9396
spec 8742 127 8743
subst 9388 9389 8009 9397 9398
refl 9385
law 9400
subst 9387 9380 8009 9399 9401
+ 1 9382
= 9383 9403
refl 9381
law 9405
subst 9404 8707 7998 8745 9406
subst 9384 9385 8203 9402 9407
* 8702 128
+ 8710 8740
= 9409 9410
* 112 765
* 17 9412
* 9413 8
* 9413 5
* 9413 1
+ 9415 9416
= 9414 9417
all 9418
spec 74 8697 2293
spec 9419 112 9420
spec 9411 127 9421
subst 9379 9381 8203 9408 9422
refl 9376
law 9424
subst 9378 9370 8203 9423 9425
+ 1 9373
= 9374 9427
= 9372 1
* 9286 112
* 9286 127
+ 9430 9431
* 9293 127
* 9293 446
+ 9433 9434
= 9435 1
+ 7996 9431
+ 8041 9434
= 9438 8079
= 9434 1
* 9285 127
* 1 9441
* 9292 446
* 5 9443
= 9444 59
= 9443 1
* 7993 127
* 5 9447
* 8025 446
* 17 9449
= 9450 70
= 9449 1
* 446 8007
* 590 8029
= 9454 1
* 8001 590
* 7993 1
* 446 6859
= 9457 9458
spec 8952 446 8953
spec 9459 590 9460
* 9160 590
* 8939 597
= 9463 6850
refl 9462
law 9465
subst 9464 9160 8001 9164 9466
= 1 9463
* 8939 1
* 590 8562
= 9469 9470
spec 8510 127 8511
spec 9471 590 9472
subst 9468 9462 9453 9473 9466
subst 9455 9462 9456 9467 9474
subst 9455 9456 8004 9461 9475
* 446 8494
* 590 8957
= 9478 6859
refl 9477
law 9480
subst 9479 8494 8007 8960 9481
* 8025 1
* 590 6849
= 9483 9484
spec 8510 590 8511
spec 9485 127 9486
subst 9452 9477 9453 9482 9487
subst 9452 9453 8004 9476 9488
refl 9448
law 9490
subst 9451 9447 8004 9489 9491
* 9292 1
* 17 9483
= 9493 9494
spec 8528 7993 8529
spec 9495 127 9496
subst 9446 9448 8005 9492 9497
refl 9442
law 9499
subst 9445 9441 8005 9498 9500
* 9293 1
* 5 9493
= 9502 9503
spec 85 9285 8559
spec 9504 127 9505
subst 9440 9442 8006 9501 9506
refl 9437
law 9508
subst 9439 9431 8006 9507 9509
+ 1 9434
= 9435 9511
= 9433 1
* 9285 112
* 1 9514
* 9292 127
* 5 9516
= 9517 59
= 9516 1
* 7993 112
* 5 9520
* 8025 127
* 17 9522
= 9523 70
= 9522 1
* 446 6840
* 590 8724
= 9527 6859
refl 9526
law 9529
subst 9528 6840 6845 8727 9530
spec 9485 112 9486
subst 9525 9526 8474 9531 9532
subst 9525 8474 7994 8516 9533
refl 9521
law 9535
subst 9524 9520 7994 9534 9536
spec 9495 112 9496
subst 9519 9521 7995 9537 9538
refl 9515
law 9540
subst 9518 9514 7995 9539 9541
spec 9504 112 9505
subst 9513 9515 7996 9542 9543
refl 9432
law 9545
subst 9512 9430 7996 9544 9546
subst 9436 9437 9350 9510 9547
* 9293 128
+ 9433 9502
= 9549 9550
* 112 8235
* 17 9552
* 9553 8
* 9553 5
* 9553 1
+ 9555 9556
= 9554 9557
all 9558
spec 74 9286 2293
spec 9559 112 9560
spec 9551 127 9561
subst 9429 9432 9350 9548 9562
refl 9371
law 9564
subst 9428 9369 9350 9563 9565
subst 9375 9376 9351 9426 9566
* 9294 1
+ 9502 8740
= 9568 9569
+ 9553 5
* 9571 1
+ 9556 59
= 9572 9573
all 9574
spec 80 9286 2293
spec 9575 8697 9576
spec 9570 9290 9577
subst 9349 9371 9351 9567 9578
subst 9349 9351 8129 9368 9579
refl 9346
law 9581
subst 9348 9340 8129 9580 9582
+ 1 9343
= 9344 9584
= 9342 1
* 9136 112
+ 9587 9144
* 9139 127
+ 9589 9147
= 9590 1
+ 7992 9144
+ 8038 9147
= 9593 8072
refl 9592
law 9595
subst 9594 9144 8003 9178 9596
= 9590 9182
= 9589 1
* 1 8600
* 6805 127
* 5 9601
= 9602 59
= 9601 1
subst 9604 8594 7991 8599 8601
refl 9600
law 9606
subst 9603 8600 7991 9605 9607
spec 9175 112 9176
subst 9599 9600 7992 9608 9609
refl 9588
law 9611
subst 9598 9587 7992 9610 9612
subst 9591 9592 9321 9597 9613
* 9139 128
+ 9589 9173
= 9615 9616
* 17 6925
* 9618 8
* 9618 5
* 9618 1
+ 9620 9621
= 9619 9622
all 9623
spec 74 9136 2293
spec 9624 112 9625
spec 9617 127 9626
subst 9586 9588 9321 9614 9627
refl 9341
law 9629
subst 9585 9339 9321 9628 9630
subst 9345 9346 9322 9583 9631
* 9295 1
+ 9173 9568
= 9633 9634
+ 9618 5
* 9636 1
+ 9621 59
= 9637 9638
all 9639
spec 80 9136 2293
spec 9640 9287 9641
spec 9635 9290 9642
subst 9320 9341 9322 9632 9643
subst 9320 9322 8052 9338 9644
refl 9317
law 9646
subst 9319 9311 8052 9645 9647
+ 1 9314
= 9315 9649
= 9313 1
+ 8706 9143
+ 8709 9146
= 9653 1
+ 7989 9143
+ 8036 9146
= 9656 8065
refl 9655
law 9658
subst 9657 9143 8000 9184 9659
+ 1 9146
= 9653 9661
refl 9652
law 9663
subst 9662 8706 7989 8755 9664
subst 9654 9655 9300 9660 9665
* 8700 128
+ 8709 8751
= 9667 9668
* 8763 8
* 8763 5
+ 9671 8766
= 9670 9672
all 9673
spec 74 64 2293
spec 9674 112 9675
spec 9669 127 9676
subst 9651 9652 9300 9666 9677
refl 9312
law 9679
subst 9650 9310 9300 9678 9680
subst 9316 9317 9301 9648 9681
* 9296 1
+ 8751 9633
= 9683 9684
spec 8769 9288 8770
spec 9685 9290 9686
subst 9299 9312 9301 9682 9687
subst 9299 9301 8016 9309 9688
* 9289 1436
* 9296 1750
= 9691 9683
+ 1 446
= 2516 9693
spec 15 127 2293
spec 9694 112 9695
refl 9690
law 9697
subst 9692 1436 9290 9696 9698
* 1 1750
= 6772 9700
= 6771 1
* 8776 9197
* 8778 8776
= 9704 1
+ 9137 9287
+ 9140 1
+ 9139 1
+ 8700 9708
= 9707 9709
+ 8764 1
+ 8763 8
= 9711 9712
all 9713
spec 23 64 2293
spec 9714 9136 9715
spec 9710 9287 9716
* 8555 9197
+ 9198 9718
* 8701 8776
+ 9199 9720
= 9721 1
+ 9137 9718
+ 9140 9720
= 9724 9707
= 9720 1
+ 8697 9286
+ 8702 1
+ 1 8702
= 9728 9729
spec 15 8697 2293
spec 9730 9286 9731
* 8555 8553
+ 8556 9733
* 8701 8555
+ 8782 9735
= 9736 1
+ 8697 9733
+ 8702 9735
= 9739 9728
= 9735 1
* 5 8987
* 5 8025
* 17 9743
= 9744 1
* 64 7993
spec 8753 7993 8754
* 59 7993
* 69 8025
* 1 8025
= 9749 9750
refl 9748
law 9752
subst 9751 59 64 8801 9753
= 1 9749
spec 84 7993 8806
subst 9755 9748 9742 9756 9753
subst 9745 9748 9746 9754 9757
subst 9745 9746 9286 9747 9758
* 590 8553
* 5 9760
* 597 8555
* 17 9762
= 9763 70
= 9762 1
* 1 8939
* 5 8941
= 9767 59
refl 9766
law 9769
subst 9768 8939 7993 8944 9770
* 6860 446
spec 9008 446 9009
* 6859 446
* 8506 590
= 9775 6860
refl 9774
law 9777
subst 9776 6859 6860 8813 9778
= 1 9775
spec 8509 446 9019
subst 9780 9774 9760 9781 9778
subst 9765 9774 9772 9779 9782
subst 9765 9772 9766 9773 9783
subst 9765 9766 8987 9771 9784
refl 9761
law 9786
subst 9764 9760 8987 9785 9787
spec 8733 8553 8734
subst 9741 9761 9742 9788 9789
subst 9741 9742 9286 9759 9790
refl 9738
law 9792
subst 9740 9733 9286 9791 9793
+ 1 9735
= 9736 9795
refl 9734
law 9797
subst 9796 8556 8697 8819 9798
subst 9737 9738 9727 9794 9799
* 8701 8
+ 8782 8731
= 9801 9802
* 9412 8
* 9412 5
* 9412 1
+ 9805 9806
= 9804 9807
all 9808
spec 74 8555 2293
spec 9809 1 9810
spec 9803 8553 9811
subst 9726 9734 9727 9800 9812
subst 9726 9727 9287 9732 9813
refl 9723
law 9815
subst 9725 9718 9287 9814 9816
+ 1 9720
= 9721 9818
refl 9719
law 9820
subst 9819 9198 9137 9238 9821
subst 9722 9723 9706 9817 9822
spec 8831 9197 8837
subst 9705 9719 9706 9823 9824
subst 9705 9706 9289 9717 9825
* 8776 5571
* 8778 1120
= 9828 8829
refl 9827
law 9830
subst 9829 5571 9197 9262 9831
* 1 1120
= 6771 9833
refl 5572
law 9835
subst 9834 1120 8776 8869 9836
subst 9702 9827 9703 9832 9837
subst 9702 9703 9289 9826 9838
refl 5573
law 9840
subst 9701 5572 9289 9839 9841
subst 6773 9690 9291 9699 9842
subst 6773 9291 8016 9689 9843
subst 6773 8016 6780 9284 9844
subst 6773 6780 5574 7987 9845
mp 5575 6770 9846
mp 5570 2293 9847
intro 9848
gen 9849
mp 5481 5482 9850
intro 9851
dne 9852
mp 5539 2293 9853
intro 9854
gen 9855
mp 5481 5482 9856
intro 9857
dne 9858
mp 5507 2293 9859
intro 9860
gen 9861
mp 5481 5482 9862
intro 9863
dne 9864
intro 9865
intro 9866
intro 9867
gen 9868
gen 9869
gen 9870
gen 9871
gen 9872
mp 1788 5455 9873
intro 9874
spec 181 590 2293
= 4344 5
imp 9877 89
all 9878
imp 9879 89
= 3782 5
imp 9881 89
all 9882
imp 9883 89
imp 9880 9884
imp 4342 9885
= 4535 17
imp 9887 89
all 9888
imp 9889 89
= 4535 5
imp 9891 89
all 9892
imp 9893 89
imp 108 9894
imp 9890 9895
all 9896
spec 125 848 2293
spec 9897 446 9898
spec 9886 590 9899
mp 1027 9900 2293
spec 1032 112 2293
mp 1178 9902 2293
intro 9903
mp 1034 9901 9904
mp 5386 9876 9905
intro 9906
dne 9907
intro 9908
mp 1029 2293 9909
+ 765 590
= 9911 798
imp 6738 2704
imp 9913 89
imp 9914 89
imp 2701 9915
imp 9916 89
imp 9917 89
imp 3708 9918
imp 9919 89
imp 9920 89
imp 9912 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
all 9927
imp 9928 89
imp 9929 89
all 9930
imp 9931 89
spec 1170 112 2293
+ 597 446
= 9934 765
= 1023 1563
imp 9936 89
all 9937
imp 9938 89
+ 1568 597
= 17 9940
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
imp 9939 9945
imp 9946 89
imp 9947 89
imp 1560 9948
imp 9949 89
imp 9950 89
imp 258 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 7304 89
imp 5479 9960
imp 9961 89
imp 9962 89
imp 1612 9963
imp 9964 89
imp 9965 89
imp 9959 9966
imp 9967 89
imp 9968 89
imp 9935 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
spec 9930 17 2293
= 2431 597
= 3674 1323
imp 9980 89
all 9981
imp 9982 89
+ 1328 590
= 17 9984
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
imp 9983 9989
imp 9990 89
imp 9991 89
imp 1320 9992
imp 9993 89
imp 9994 89
imp 258 9995
imp 9996 89
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
all 10001
imp 10002 89
imp 7171 89
imp 3635 10004
imp 10005 89
imp 10006 89
imp 1214 10007
imp 10008 89
imp 10009 89
imp 10003 10010
imp 10011 89
imp 10012 89
imp 9979 10013
imp 10014 89
imp 10015 89
all 10016
imp 10017 89
spec 9975 5 2293
spec 10016 1 2293
mp 1178 2293 2293
mp 1214 2293 2293
mp 1249 2293 2293
mp 1146 2293 2293
mp 1251 10024 2293
intro 10025
mp 1271 10023 10026
intro 10027
mp 1274 10022 10028
intro 10029
mp 1277 10021 10030
intro 10031
mp 1280 10020 10032
intro 10033
mp 10018 10019 10034
intro 10035
mp 9977 9978 10036
intro 10037
mp 9932 9933 10038
intro 10039
intro 10040
mp 1173 9910 10041
intro 10042
intro 10043
intro 10044
intro 10045
intro 10046
intro 10047
gen 10048
gen 10049
gen 10050
gen 10051
gen 10052
gen 10053
gen 10054
mp 1540 9875 10055
intro 10056
mp 1435 2293 2621
spec 181 5 2293
= 740 5
imp 10060 89
all 10061
imp 10062 89
imp 108 10063
imp 1267 10064
= 637 17
imp 10066 89
all 10067
imp 10068 89
imp 108 3901
imp 10069 10070
all 10071
spec 125 6 2293
spec 10072 1 10073
spec 10065 5 10074
mp 186 10075 2293
mp 204 10076 2293
mp 5208 10059 10077
intro 10078
dne 10079
intro 10080
mp 1522 10058 10081
intro 10082
intro 10083
gen 10084
gen 10085
mp 1528 10057 10086
intro 10087
= 127 112
imp 1146 89
all 10090
spec 892 17 2293
= 446 127
= 69 193
imp 10094 89
all 10095
= 59 0
imp 10097 89
spec 198 59 2293
= 0 59
= 0 1
imp 10101 89
imp 326 10102
spec 189 0 2293
spec 10103 59 10104
= 313 148
imp 10106 89
all 10107
imp 10108 89
imp 326 10109
imp 571 10110
spec 333 5 2293
spec 10111 1 10112
imp 6682 326
spec 991 590 2293
spec 10114 5 10115
mp 1372 10116 2293
mp 322 10113 10117
imp 3635 326
spec 991 112 2293
spec 10119 1 10120
mp 1146 10121 2293
mp 326 10118 10122
mp 330 10105 10123
= 1 69
refl 59
law 10126
subst 10125 59 0 2293 10127
mp 10100 10124 10128
intro 10129
mp 10098 10099 10130
= 590 446
* 590 193
* 446 193
= 10133 10134
* 597 193
= 10136 10133
= 597 590
imp 10137 10138
* 765 193
= 10140 221
= 765 5
imp 10141 10142
all 10143
spec 229 590 2293
spec 10144 446 10145
spec 10139 1 10146
= 6849 6859
* 597 430
= 10149 1
* 446 69
* 430 597
= 10152 1
= 127 1
* 69 446
* 430 590
= 10156 1
* 590 430
= 1 10158
= 10158 1
* 446 8700
* 590 8763
= 10162 1
* 5 6837
* 17 6840
= 10165 70
refl 10164
law 10167
subst 10166 6837 6804 6863 10168
* 8520 17
spec 8524 17 8530
* 8484 17
* 6838 112
= 10173 6915
refl 10172
law 10175
subst 10174 8484 8520 8536 10176
= 1 10173
spec 8543 17 8544
subst 10178 10172 10161 10179 10176
subst 10163 10172 10170 10177 10180
subst 10163 10170 10164 10171 10181
subst 10163 10164 8022 10169 10182
= 10158 6859
= 335 6915
spec 66 17 2293
spec 10185 5 10186
refl 10151
law 10188
subst 10184 69 8700 10187 10189
subst 10160 10161 8022 10183 10190
subst 10159 10151 8022 10191 10189
* 17 335
= 8766 10193
spec 8528 17 8529
spec 10194 446 10195
= 10156 6860
refl 10155
law 10198
subst 10197 69 8700 10187 10199
subst 10157 9146 8022 10196 10200
subst 10157 8022 10151 10192 10201
= 1 10156
= 4142 765
+ 765 446
= 10205 798
* 335 590
= 10207 127
imp 5479 10208
imp 7169 10209
imp 7303 10210
imp 10206 10211
imp 7277 10212
+ 798 590
= 10214 1036
= 3782 1050
imp 10216 89
all 10217
imp 10218 89
+ 1055 765
= 17 10220
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
imp 10219 10225
imp 10226 89
imp 10227 89
imp 1045 10228
imp 10229 89
imp 10230 89
imp 258 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
all 10237
imp 10238 89
= 2702 446
imp 6738 10240
imp 1112 10241
imp 10239 10242
imp 10215 10243
imp 7411 10244
all 10245
+ 1036 597
= 10247 1179
imp 6682 1148
imp 4374 10249
imp 3828 10250
imp 10248 10251
imp 7521 10252
all 10253
all 10254
= 798 0
imp 7534 10256
* 59 1047
= 10258 17
imp 10259 89
imp 1146 10260
imp 10261 89
imp 10262 89
imp 7600 10263
imp 10264 89
imp 10265 89
imp 7576 10266
imp 10267 89
imp 10268 89
imp 7542 10269
imp 10270 89
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
imp 7540 10283
imp 10284 89
imp 10257 10285
imp 10286 89
imp 1146 7115
imp 7113 10288
imp 4580 10289
imp 7089 10290
imp 10287 10291
all 10292
all 10293
all 10294
= 7633 1047
imp 10296 89
all 10297
imp 10298 89
imp 10299 1028
+ 1047 1
= 10301 1076
imp 10302 89
all 10303
imp 10304 89
+ 3793 112
= 10306 4546
= 637 7551
imp 10308 89
all 10309
imp 10310 89
+ 7556 127
= 17 10312
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
imp 10311 10317
imp 10318 89
imp 10319 89
imp 7549 10320
imp 10321 89
imp 10322 89
imp 258 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
imp 10328 89
all 10329
imp 10330 89
imp 10331 1152
imp 10332 89
imp 10333 89
imp 7677 10334
imp 10335 89
imp 10336 89
imp 10307 10337
imp 10338 89
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
all 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 10305 10351
imp 10352 89
imp 10300 10353
imp 10354 89
imp 7247 1252
imp 7223 10356
imp 7189 10357
imp 10355 10358
all 10359
all 10360
all 10361
all 10362
+ 4273 1
= 10364 590
imp 10365 89
all 10366
imp 10367 89
imp 10368 1028
= 1030 1038
imp 10370 89
all 10371
imp 10372 89
= 1035 5854
v n23
= 169 10375
imp 10376 89
all 10377
imp 10378 89
imp 10379 297
all 10380
all 10381
* 6219 5
s 10383
= 1046 10384
imp 10385 89
all 10386
imp 10387 89
* 1 10384
+ 10389 446
= 17 10390
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
imp 10388 10395
imp 10396 89
imp 10397 89
imp 10382 10398
imp 10399 89
imp 10400 89
imp 258 10401
imp 10402 89
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
imp 10409 1155
imp 10410 89
imp 10411 89
imp 10374 10412
imp 10413 89
imp 10414 89
all 10415
imp 10416 89
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
all 10421
imp 10422 89
imp 10423 89
all 10424
imp 10425 89
imp 10373 10426
imp 10427 89
imp 10369 10428
imp 10429 89
= 1177 1076
imp 7357 1253
imp 10431 10432
imp 10430 10433
all 10434
all 10435
all 10436
all 10437
all 10438
spec 1262 765 2293
spec 10439 597 10440
spec 10363 446 10441
spec 10295 127 10442
spec 10255 112 10443
spec 10246 17 10444
spec 10213 5 10445
mp 7143 10446 2293
mp 10204 10447 2293
mp 7169 10448 2293
mp 1348 10449 2293
mp 1495 10450 2293
subst 10203 10155 112 10451 10199
subst 10154 10155 10151 10202 10452
imp 7081 7181
imp 7113 7253
imp 10455 89
imp 10456 89
imp 4580 10457
imp 10458 89
imp 10459 89
imp 7089 10460
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
imp 10465 89
all 10466
imp 10467 89
imp 10468 89
all 10469
imp 10470 89
imp 10471 89
all 10472
imp 10473 89
imp 7087 10474
imp 10475 89
imp 10454 10476
imp 10477 89
imp 7180 7315
imp 7247 7387
imp 10480 89
imp 10481 89
imp 7223 10482
imp 10483 89
imp 10484 89
imp 7189 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 7187 10499
imp 10500 89
imp 10479 10501
imp 10502 89
* 335 597
= 10504 127
imp 5479 10505
imp 7169 10506
imp 7303 10507
imp 10206 10508
imp 10503 10509
imp 7314 7425
imp 7381 7497
imp 10512 89
imp 10513 89
imp 7357 10514
imp 10515 89
imp 10516 89
imp 7323 10517
imp 10518 89
imp 10519 89
all 10520
imp 10521 89
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
all 10526
imp 10527 89
imp 10528 89
all 10529
imp 10530 89
imp 7321 10531
imp 10532 89
imp 10511 10533
imp 10534 89
= 1147 446
imp 6738 10536
imp 1112 10537
imp 10239 10538
imp 10215 10539
imp 10535 10540
all 10541
imp 7424 10256
imp 7491 10263
imp 10544 89
imp 10545 89
imp 7467 10546
imp 10547 89
imp 10548 89
imp 7433 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
imp 10557 89
all 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
imp 7431 10563
imp 10564 89
imp 10543 10565
imp 10566 89
imp 6682 7115
imp 4374 10568
imp 3828 10569
imp 10248 10570
imp 10567 10571
all 10572
all 10573
= 1036 0
imp 7534 10575
* 59 1076
= 10577 17
imp 10578 89
imp 1146 10579
imp 10580 89
imp 10581 89
imp 7600 10582
imp 10583 89
imp 10584 89
imp 7576 10585
imp 10586 89
imp 10587 89
imp 7542 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
imp 10596 89
all 10597
imp 10598 89
imp 10599 89
all 10600
imp 10601 89
imp 7540 10602
imp 10603 89
imp 10576 10604
imp 10605 89
imp 1146 7249
imp 7113 10607
imp 4580 10608
imp 7089 10609
imp 10606 10610
all 10611
all 10612
all 10613
spec 10363 590 10441
spec 10614 127 10615
spec 10574 112 10616
spec 10542 17 10617
spec 10510 5 10618
mp 10478 10619 2293
mp 10204 10620 2293
mp 7169 10621 2293
mp 1348 10622 2293
mp 1495 10623 2293
subst 10153 112 10151 10453 10624
= 1 10152
* 8700 590
spec 10194 590 10195
= 10152 6850
refl 9212
law 10630
subst 10629 69 8700 10187 10631
subst 10153 10627 9139 10628 10632
subst 10626 9212 9139 10633 10631
* 590 8700
* 597 8763
= 10636 1
* 5 6838
* 17 6841
= 10639 70
refl 10638
law 10641
subst 10640 6838 6805 6853 10642
* 8555 17
spec 8733 17 8734
* 8564 17
* 8846 112
= 10647 6915
refl 10646
law 10649
subst 10648 8564 8555 8852 10650
= 1 10647
spec 8995 17 8996
subst 10652 10646 10635 10653 10650
subst 10637 10646 10644 10651 10654
subst 10637 10644 10638 10645 10655
subst 10637 10638 9139 10643 10656
= 10149 6849
* 590 69
refl 10659
law 10660
subst 10658 69 8700 10187 10661
subst 10150 10635 9139 10657 10662
subst 10150 9139 9212 10634 10663
subst 10150 9212 10151 10625 10664
subst 10148 69 193 2293 10665
mp 10135 10147 10666
mp 10132 2293 10667
intro 10668
gen 10669
mp 10096 10131 10670
intro 10671
dne 10672
mp 10093 2293 10673
intro 10674
gen 10675
mp 10091 10092 10676
intro 10677
dne 10678
mp 10089 2293 10679
intro 10680
gen 10681
mp 5481 5482 10682
intro 10683
dne 10684
mp 3892 2293 10685
intro 10686
gen 10687
mp 5481 5482 10688
intro 10689
dne 10690
mp 37 2293 10691
intro 10692
gen 10693
mp 1310 3914 10694
intro 10695
dne 10696
mp 104 2293 10697
intro 10698
spec 5114 1 5115
mp 1305 10700 2293
mp 1427 10701 2293
subst 2127 1 0 10702 2895
subst 2886 0 1 10703 5118
mp 104 2293 10704
intro 10705
mp 3891 10699 10706
intro 10707
dne 10708
intro 10709
intro 10710
gen 10711
gen 10712
gen 10713
gen 10714
mp 1433 10088 10715
intro 10716
mp 1268 2293 2293
intro 10718
intro 10719
mp 1295 2293 10720
intro 10721
dne 10722
mp 1267 10723 2293
intro 10724
intro 10725
gen 10726
gen 10727
gen 10728
mp 1301 10717 10729
intro 10730
mp 1173 2293 2293
intro 10732
intro 10733
mp 1175 2293 10734
intro 10735
dne 10736
mp 1034 10737 9904
= 10155 112
= 10156 127
* 127 112
* 10741 597
= 10742 446
* 9160 765
= 10744 590
* 8939 798
= 10746 1
= 1 597
= 4535 1050
imp 10749 89
all 10750
imp 10751 89
+ 1055 798
= 17 10753
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
imp 10752 10758
imp 10759 89
imp 10760 89
imp 1045 10761
imp 10762 89
imp 10763 89
imp 258 10764
imp 10765 89
imp 10766 89
all 10767
imp 10768 89
imp 10769 89
all 10770
imp 10771 89
= 5985 3803
imp 10773 89
all 10774
imp 10775 89
+ 3808 1036
= 17 10777
imp 10778 89
all 10779
imp 10780 89
imp 10781 89
imp 10776 10782
imp 10783 89
imp 10784 89
imp 3800 10785
imp 10786 89
imp 10787 89
imp 258 10788
imp 10789 89
imp 10790 89
all 10791
imp 10792 89
imp 10793 89
all 10794
imp 10795 89
= 740 3803
imp 10797 89
all 10798
imp 10799 89
+ 3808 112
= 17 10801
imp 10802 89
all 10803
imp 10804 89
imp 10805 89
imp 10800 10806
imp 10807 89
imp 10808 89
imp 3800 10809
imp 10810 89
imp 10811 89
imp 258 10812
imp 10813 89
imp 10814 89
all 10815
imp 10816 89
imp 10817 89
all 10818
imp 10819 89
= 597 1
imp 10820 10821
imp 10796 10822
= 740 4555
imp 10824 89
all 10825
imp 10826 89
+ 4560 112
= 17 10828
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
imp 10827 10833
imp 10834 89
imp 10835 89
imp 4553 10836
imp 10837 89
imp 10838 89
imp 258 10839
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
all 10845
imp 10846 89
imp 10847 104
imp 7247 10848
all 10849
spec 1020 1036 2293
spec 10850 590 10851
spec 10823 17 10852
mp 10772 10853 2293
mp 1075 10854 2293
refl 590
law 10856
subst 10748 590 17 10855 10857
* 8553 798
= 10859 112
= 1 590
= 3782 1087
imp 10862 89
all 10863
imp 10864 89
+ 1092 765
= 17 10866
imp 10867 89
all 10868
imp 10869 89
imp 10870 89
imp 10865 10871
imp 10872 89
imp 10873 89
imp 1083 10874
imp 10875 89
imp 10876 89
imp 258 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
imp 10882 89
all 10883
imp 10884 89
= 740 1050
imp 10886 89
all 10887
imp 10888 89
+ 1055 112
= 17 10890
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
imp 10889 10895
imp 10896 89
imp 10897 89
imp 1045 10898
imp 10899 89
imp 10900 89
imp 258 10901
imp 10902 89
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
all 10907
imp 10908 89
= 590 1
imp 10909 10910
imp 10772 10911
imp 10820 104
imp 7113 10913
all 10914
spec 1020 798 2293
spec 10915 446 10916
spec 10912 5 10917
mp 10885 10918 2293
mp 1112 10919 2293
refl 446
law 10921
subst 10861 446 5 10920 10922
* 70 798
= 10924 112
= 1 446
= 1023 1323
imp 10927 89
all 10928
imp 10929 89
+ 1328 597
= 17 10931
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
imp 10930 10936
imp 10937 89
imp 10938 89
imp 1320 10939
imp 10940 89
imp 10941 89
imp 258 10942
imp 10943 89
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
all 10948
imp 10949 89
= 3782 1563
imp 10951 89
all 10952
imp 10953 89
+ 1568 765
= 17 10955
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
imp 10954 10960
imp 10961 89
imp 10962 89
imp 1560 10963
imp 10964 89
imp 10965 89
imp 258 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
= 446 1
imp 6626 10975
imp 10974 10976
= 740 1087
imp 10978 89
all 10979
imp 10980 89
+ 1092 112
= 17 10982
imp 10983 89
all 10984
imp 10985 89
imp 10986 89
imp 10981 10987
imp 10988 89
imp 10989 89
imp 1083 10990
imp 10991 89
imp 10992 89
imp 258 10993
imp 10994 89
imp 10995 89
all 10996
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
imp 11001 104
imp 1112 11002
all 11003
spec 1020 597 2293
spec 11004 127 11005
spec 10977 1 11006
mp 10950 11007 2293
imp 589 297
all 11009
all 11010
* 380 5
s 11012
= 637 11013
imp 11014 89
all 11015
imp 11016 89
* 1 11013
+ 11018 127
= 17 11019
imp 11020 89
all 11021
imp 11022 89
imp 11023 89
imp 11017 11024
imp 11025 89
imp 11026 89
imp 11011 11027
imp 11028 89
imp 11029 89
imp 258 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
imp 11035 89
all 11036
imp 11037 89
+ 798 597
= 1035 11039
+ 1 127
+ 1 765
= 11041 11042
= 127 765
imp 11043 11044
= 9693 13
= 446 5
imp 11046 11047
all 11048
spec 46 112 2293
spec 11049 597 11050
spec 11045 798 11051
+ 1036 127
= 11053 1
+ 1036 765
= 1 11055
refl 11039
law 11057
subst 11056 11039 1036 2293 11058
subst 11054 1036 11039 11059 2293
mp 11040 11052 11060
subst 11038 112 597 11061 2293
mp 6682 11008 11062
refl 127
law 11064
subst 10926 127 1 11063 11065
subst 10925 1 127 11066 2293
subst 10860 5 446 10923 11067
subst 10747 17 590 10858 11068
intro 11069
mp 1148 2293 2293
intro 11071
intro 11072
mp 1150 2293 11073
intro 11074
dne 11075
mp 1148 11070 11076
intro 11077
intro 10024
intro 11079
mp 1150 2293 11080
intro 11081
dne 11082
mp 1146 11078 11083
intro 11084
mp 1151 2293 2293
intro 11086
intro 11087
mp 1153 2293 11088
intro 11089
dne 11090
mp 1151 11085 11091
intro 11092
mp 1112 2293 2293
intro 11094
intro 11095
mp 1153 2293 11096
intro 11097
dne 11098
mp 1112 11093 11099
intro 11100
mp 1154 2293 2293
intro 11102
intro 11103
mp 1156 2293 11104
intro 11105
dne 11106
mp 1154 11101 11107
intro 11108
mp 1075 2293 2293
intro 11110
intro 11111
mp 1156 2293 11112
intro 11113
dne 11114
mp 1075 11109 11115
intro 11116
mp 1157 2293 2293
intro 11118
intro 11119
mp 1159 2293 11120
intro 11121
dne 11122
mp 1157 11117 11123
intro 11124
mp 1037 2293 2293
intro 11126
intro 11127
mp 1159 2293 11128
intro 11129
dne 11130
mp 1037 11125 11131
intro 11132
mp 1160 11133 2293
mp 10745 2293 11134
intro 11135
gen 11136
mp 1162 2293 11137
intro 11138
dne 11139
mp 10743 2293 11140
intro 11141
gen 11142
mp 1165 2293 11143
intro 11144
dne 11145
mp 10740 2293 11146
intro 11147
gen 11148
mp 1168 2293 11149
intro 11150
dne 11151
mp 10739 2293 11152
intro 11153
gen 11154
mp 1171 10738 11155
intro 11156
dne 11157
intro 11158
intro 11159
intro 11160
intro 11161
intro 11162
gen 11163
gen 11164
gen 11165
gen 11166
gen 11167
gen 11168
gen 11169
mp 1263 10731 11170
intro 11171
= 169 1022
imp 11173 89
all 11174
imp 11175 89
imp 11176 297
all 11177
all 11178
* 1707 5
s 11180
= 637 11181
imp 11182 89
all 11183
imp 11184 89
* 1 11181
+ 11186 127
= 17 11187
imp 11188 89
all 11189
imp 11190 89
imp 11191 89
imp 11185 11192
imp 11193 89
imp 11194 89
imp 11179 11195
imp 11196 89
imp 11197 89
imp 258 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
all 11204
imp 11205 89
= 740 11181
imp 11207 89
all 11208
imp 11209 89
+ 11186 112
= 17 11211
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
imp 11210 11216
imp 11217 89
imp 11218 89
imp 11179 11219
imp 11220 89
imp 11221 89
imp 258 11222
imp 11223 89
imp 11224 89
all 11225
imp 11226 89
imp 11227 89
all 11228
imp 11229 89
imp 11230 104
imp 11206 11231
all 11232
all 11233
imp 1020 11234
all 11235
imp 917 104
imp 2012 11237
all 11238
all 11239
ind 1020
spec 919 1 2293
mp 917 11242 2293
subst 2127 1 51 11243 2895
spec 919 5 2293
mp 2012 11245 2293
subst 2886 51 1 11244 11246
intro 11247
intro 11248
gen 11249
gen 11250
mp 11240 11241 11251
= 17 385
imp 11253 89
imp 1146 11254
imp 11255 89
imp 11256 89
all 11257
= 169 1222
imp 11259 89
all 11260
imp 11261 89
imp 11262 297
all 11263
all 11264
* 4094 5
s 11266
= 740 11267
imp 11268 89
all 11269
imp 11270 89
* 1 11267
+ 11272 112
= 17 11273
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
imp 11271 11278
imp 11279 89
imp 11280 89
imp 11265 11281
imp 11282 89
imp 11283 89
imp 258 11284
imp 11285 89
imp 11286 89
all 11287
imp 11288 89
imp 11289 89
all 11290
imp 11291 89
= 5 646
imp 11293 89
imp 3635 11294
imp 11295 89
imp 11296 89
all 11297
imp 11298 89
imp 11292 11299
spec 988 17 2293
spec 11300 5 11301
mp 11206 11302 2293
= 17 646
imp 11304 89
imp 3635 11305
imp 11306 89
imp 11307 89
all 11308
= 637 11267
imp 11310 89
all 11311
imp 11312 89
+ 11272 127
= 17 11314
imp 11315 89
all 11316
imp 11317 89
imp 11318 89
imp 11313 11319
imp 11320 89
imp 11321 89
imp 11265 11322
imp 11323 89
imp 11324 89
imp 258 11325
imp 11326 89
imp 11327 89
all 11328
imp 11329 89
imp 11330 89
all 11331
imp 11332 89
= 740 3103
imp 11334 89
all 11335
imp 11336 89
+ 3108 112
= 17 11338
imp 11339 89
all 11340
imp 11341 89
imp 11342 89
imp 11337 11343
imp 11344 89
imp 11345 89
imp 3100 11346
imp 11347 89
imp 11348 89
imp 258 11349
imp 11350 89
imp 11351 89
all 11352
imp 11353 89
imp 11354 89
all 11355
imp 11356 89
= 5 5571
imp 11358 89
imp 5479 11359
imp 11360 89
imp 11361 89
all 11362
imp 11363 89
imp 11357 11364
spec 988 112 2293
spec 11365 5 11366
mp 11333 11367 2293
= 6790 1
mp 11304 2293 2293
intro 11370
intro 11371
mp 11306 2293 11372
intro 11373
dne 11374
subst 3916 17 646 11375 3918
= 6790 5571
imp 5479 2886
imp 1461 11378
imp 6738 104
imp 1372 11380
all 11381
spec 11382 5 2293
spec 11379 1 11383
= 112 643
imp 11385 89
imp 1495 11386
mp 1495 2293 2293
intro 11388
intro 11389
mp 11387 2293 11390
intro 11391
dne 11392
mp 1495 11384 11393
mp 3635 2293 2293
intro 11395
intro 11396
mp 11306 2293 11397
intro 11398
dne 11399
mp 3635 11394 11400
refl 643
law 11402
subst 11377 5 1 11401 11403
subst 11369 646 17 11376 11404
mp 11385 2293 2293
intro 11406
intro 11407
mp 11387 2293 11408
intro 11409
dne 11410
subst 10154 643 17 11405 11411
mp 3892 2293 11412
intro 11413
gen 11414
mp 11309 11368 11415
intro 11416
dne 11417
mp 37 2293 11418
intro 11419
gen 11420
mp 11258 11303 11421
intro 11422
dne 11423
intro 11424
intro 11425
gen 11426
gen 11427
intro 11428
gen 11429
mp 11236 11252 11430
mp 1021 11172 11431
intro 11432
imp 944 326
all 11434
imp 991 11435
all 11436
imp 917 326
all 11438
ind 991
spec 317 0 2293
subst 326 51 1 11244 11441
intro 11442
gen 11443
mp 11439 11440 11444
= 5 385
imp 11446 89
imp 1146 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
imp 11230 11452
spec 988 5 2293
spec 11453 1 11454
mp 944 11455 2293
subst 2291 5 979 2293 4989
= 313 636
imp 11458 89
all 11459
imp 11460 89
= 313 643
imp 11462 89
all 11463
imp 11464 89
imp 326 11465
imp 11461 11466
spec 333 168 2293
spec 11467 1 11468
spec 317 17 2293
mp 3447 11469 11470
imp 1146 326
spec 11472 1 2293
mp 978 11473 2293
mp 326 11471 11474
subst 326 979 5 11457 11475
intro 11476
mp 980 2293 2293
intro 11478
intro 11479
mp 982 2293 11480
intro 11481
dne 11482
mp 980 11477 11483
intro 11484
mp 978 2293 2293
intro 11486
intro 11487
mp 982 2293 11488
intro 11489
dne 11490
mp 978 11485 11491
intro 11492
mp 983 11493 2293
mp 322 2293 11494
intro 11495
gen 11496
mp 985 11456 11497
intro 11498
dne 11499
intro 11500
gen 11501
intro 11502
gen 11503
mp 11437 11445 11504
mp 992 11433 11505
intro 11506
imp 11258 89
= 112 646
imp 11509 89
imp 3635 11510
imp 11511 89
imp 11512 89
all 11513
imp 11514 89
s 6790
= 7 11516
imp 11517 89
all 11518
imp 11519 89
* 1 11516
+ 11521 5
= 112 11522
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
imp 11520 11527
imp 11528 89
imp 11529 89
all 11530
= 446 270
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
imp 268 11536
imp 11537 89
imp 11538 89
all 11539
imp 11540 89
all 11541
spec 417 5 2293
spec 11542 1 11543
spec 415 112 11544
= 127 5571
imp 11546 89
imp 5479 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
spec 11550 1 2293
= 127 251
imp 11554 89
all 11555
imp 11556 89
imp 11557 89
imp 249 11558
imp 11559 89
= 590 270
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
imp 268 11565
imp 11566 89
= 590 289
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
imp 287 11572
imp 11573 89
imp 11567 11574
imp 1116 11575
all 11576
all 11577
= 169 1121
imp 11579 89
all 11580
imp 11581 89
+ 1126 17
= 127 11583
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
imp 11582 11588
imp 11589 89
imp 11590 89
imp 11578 11591
imp 11592 89
imp 11593 89
imp 11560 11594
imp 11595 89
imp 11596 89
all 11597
imp 11598 89
spec 3633 17 2293
s 6817
= 243 11601
imp 11602 89
all 11603
imp 11604 89
* 1 11601
+ 11606 51
= 112 11607
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
imp 11605 11612
imp 11613 89
* 281 127
s 11615
= 280 11616
imp 11617 89
all 11618
imp 11619 89
* 1 11616
+ 11621 278
= 446 11622
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
imp 11620 11627
imp 11628 89
imp 822 11629
imp 948 11630
all 11631
all 11632
imp 11633 11530
imp 11634 89
imp 11635 89
imp 11614 11636
imp 11637 89
spec 11597 5 2293
mp 11614 2293 2293
= 740 1222
imp 11641 89
all 11642
imp 11643 89
= 7 462
imp 11645 89
all 11646
imp 11647 89
* 1 462
+ 11649 5
= 590 11650
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
imp 11648 11655
imp 11656 89
+ 11013 1
* 3437 446
s 11659
= 11658 11660
imp 11661 89
all 11662
imp 11663 89
* 1 11660
+ 11665 11012
= 590 11666
imp 11667 89
all 11668
imp 11669 89
imp 11670 89
imp 11664 11671
imp 11672 89
imp 11657 11673
imp 11644 11674
* 281 590
s 11676
= 280 11677
imp 11678 89
all 11679
imp 11680 89
* 1 11677
+ 11682 278
= 597 11683
imp 11684 89
all 11685
imp 11686 89
imp 11687 89
imp 11681 11688
imp 11689 89
imp 606 11690
imp 3097 11691
all 11692
spec 11693 5 2293
spec 11675 1 11694
= 4344 1022
imp 11696 89
all 11697
imp 11698 89
= 740 765
imp 11700 89
all 11701
imp 11702 89
= 6553 5
imp 11704 89
all 11705
imp 11706 89
imp 11707 10063
imp 11703 11708
spec 10072 590 10073
spec 11709 848 11710
mp 948 11711 2293
spec 102 590 2293
mp 11699 11712 11713
mp 11176 11695 11714
mp 822 11715 2293
intro 11716
intro 11717
gen 11718
gen 11719
mp 11633 2293 11720
mp 11529 11721 2293
intro 11722
mp 11635 11640 11723
intro 11724
mp 11638 11639 11725
intro 11726
mp 11599 11600 11727
intro 11728
mp 3635 2293 11729
+ 953 1
* 1707 17
s 11732
= 11731 11733
imp 11734 89
all 11735
imp 11736 89
* 1 11733
+ 11738 952
= 112 11739
imp 11740 89
all 11741
imp 11742 89
imp 11743 89
imp 11737 11744
imp 11745 89
= 637 11733
imp 11747 89
all 11748
imp 11749 89
+ 11738 127
= 112 11751
imp 11752 89
all 11753
imp 11754 89
imp 11755 89
imp 11750 11756
imp 11757 89
* 4094 112
s 11759
= 1046 11760
imp 11761 89
all 11762
imp 11763 89
* 1 11760
+ 11765 446
= 127 11766
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
imp 11764 11771
imp 11772 89
= 7 11760
imp 11774 89
all 11775
imp 11776 89
+ 11765 5
= 127 11778
imp 11779 89
all 11780
imp 11781 89
imp 11782 89
imp 11777 11783
imp 11784 89
imp 11785 10154
imp 11773 11786
* 3101 127
s 11788
= 169 11789
imp 11790 89
all 11791
imp 11792 89
* 1 11789
+ 11794 17
= 446 11795
imp 11796 89
all 11797
imp 11798 89
imp 11799 89
imp 11793 11800
imp 11801 89
= 7 11789
imp 11803 89
all 11804
imp 11805 89
+ 11794 5
= 446 11807
imp 11808 89
all 11809
imp 11810 89
imp 11811 89
imp 11806 11812
imp 11813 89
imp 11814 104
imp 11802 11815
all 11816
= 169 462
imp 11818 89
all 11819
imp 11820 89
+ 11649 17
= 590 11822
imp 11823 89
all 11824
imp 11825 89
imp 11826 89
imp 11821 11827
imp 11828 89
imp 11657 104
imp 11829 11830
all 11831
all 11832
= 597 540
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
imp 538 11838
imp 11839 89
= 597 692
imp 11841 89
all 11842
imp 11843 89
imp 11844 89
imp 691 11845
imp 11846 89
imp 11847 104
imp 11840 11848
all 11849
all 11850
all 11851
spec 705 17 2293
spec 11852 5 11853
spec 11833 636 11854
spec 11817 112 11855
spec 11787 646 11856
mp 11758 11857 2293
= 1046 638
imp 11859 89
all 11860
imp 11861 89
= 3674 848
imp 11863 89
all 11864
imp 11865 89
s 6793
= 7 11867
imp 11868 89
all 11869
imp 11870 89
* 1 11867
+ 11872 5
= 127 11873
imp 11874 89
all 11875
imp 11876 89
imp 11877 89
imp 11871 11878
imp 11879 89
+ 1121 1
= 11881 11760
imp 11882 89
all 11883
imp 11884 89
+ 11765 1120
= 127 11886
imp 11887 89
all 11888
imp 11889 89
imp 11890 89
imp 11885 11891
imp 11892 89
imp 11880 11893
imp 11866 11894
imp 11176 11630
all 11896
spec 11897 127 2293
spec 11895 1 11898
spec 92 636 2293
mp 11862 11899 11900
mp 11529 11901 2293
mp 11746 11858 11902
mp 11509 11730 11903
intro 11904
mp 11512 11553 11905
intro 11906
mp 11552 2293 11907
intro 11908
gen 11909
mp 11531 11545 11910
intro 11911
dne 11912
intro 11913
mp 932 2293 2293
intro 11915
intro 11916
mp 934 2293 11917
intro 11918
dne 11919
mp 932 11914 11920
intro 11921
mp 855 2293 2293
intro 11923
intro 11924
mp 934 2293 11925
intro 11926
dne 11927
mp 855 11922 11928
intro 11929
mp 935 2293 2293
intro 11931
intro 11932
mp 937 2293 11933
intro 11934
dne 11935
mp 935 11930 11936
intro 11937
mp 258 2293 2293
intro 11939
intro 11940
mp 937 2293 11941
intro 11942
dne 11943
mp 258 11938 11944
intro 11945
mp 938 11946 2293
mp 11515 2293 11947
intro 11948
gen 11949
mp 940 2293 11950
intro 11951
dne 11952
mp 11508 2293 11953
intro 11954
gen 11955
mp 943 2293 11956
intro 11957
dne 11958
intro 11959
gen 11960
gen 11961
mp 989 11507 11962
intro 11963
= 5 51
= 17 51
= 637 11601
imp 11967 89
all 11968
imp 11969 89
+ 11606 127
= 112 11971
imp 11972 89
all 11973
imp 11974 89
imp 11975 89
imp 11970 11976
imp 11977 89
= 7 11601
imp 11979 89
all 11980
imp 11981 89
+ 11606 5
= 112 11983
imp 11984 89
all 11985
imp 11986 89
imp 11987 89
imp 11982 11988
imp 11989 89
imp 11990 3896
imp 11978 11991
s 6820
= 169 11993
imp 11994 89
all 11995
imp 11996 89
* 1 11993
+ 11998 17
= 127 11999
imp 12000 89
all 12001
imp 12002 89
imp 12003 89
imp 11997 12004
imp 12005 89
= 7 11993
imp 12007 89
all 12008
imp 12009 89
+ 11998 5
= 127 12011
imp 12012 89
all 12013
imp 12014 89
imp 12015 89
imp 12010 12016
imp 12017 89
imp 12018 104
imp 12006 12019
all 12020
= 590 540
imp 12022 89
all 12023
imp 12024 89
imp 12025 89
imp 538 12026
imp 12027 89
= 590 692
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
imp 691 12033
imp 12034 89
imp 12035 104
imp 12028 12036
all 12037
all 12038
all 12039
spec 705 5 2293
spec 12040 1 12041
spec 703 0 12042
spec 12021 17 12043
spec 11992 51 12044
mp 905 12045 2293
mp 258 12046 2293
intro 12047
mp 905 2293 2293
intro 12049
intro 12050
mp 907 2293 12051
intro 12052
dne 12053
mp 905 12048 12054
intro 12055
mp 300 2293 2293
intro 12057
intro 12058
mp 907 2293 12059
intro 12060
dne 12061
mp 300 12056 12062
intro 12063
mp 908 2293 2293
intro 12065
intro 12066
mp 910 2293 12067
intro 12068
dne 12069
mp 908 12064 12070
intro 12071
mp 910 2293 11941
intro 12073
dne 12074
mp 258 12072 12075
intro 12076
mp 911 12077 2293
mp 11966 2293 12078
intro 12079
gen 12080
mp 913 2293 12081
intro 12082
dne 12083
mp 11965 2293 12084
intro 12085
gen 12086
mp 916 2293 12087
intro 12088
dne 12089
intro 12090
gen 12091
mp 920 11964 12092
intro 12093
imp 944 89
all 12095
imp 12096 89
imp 892 12097
all 12098
imp 917 89
all 12100
imp 12101 89
ind 892
spec 12100 51 2293
mp 312 12104 2293
intro 12105
mp 12102 12103 12106
imp 11230 89
all 12108
imp 12109 89
spec 12108 58 2293
* 638 112
s 12112
+ 12113 1
= 12114 11181
imp 12115 89
all 12116
imp 12117 89
+ 11186 12112
= 17 12119
imp 12120 89
all 12121
imp 12122 89
imp 12123 89
imp 12118 12124
imp 12125 89
imp 12126 89
imp 11179 12127
imp 12128 89
imp 12129 89
imp 258 12130
imp 12131 89
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
imp 978 12138
spec 888 5 2293
spec 12139 1 12140
mp 847 12141 2293
mp 886 12111 12142
intro 12143
mp 12110 2293 12144
intro 12145
gen 12146
mp 891 2293 12147
intro 12148
dne 12149
intro 12150
gen 12151
mp 12099 12107 12152
mp 893 12094 12153
intro 12154
* 638 127
s 12156
+ 12157 1
= 12158 11181
imp 12159 89
all 12160
imp 12161 89
+ 11186 12156
= 17 12163
imp 12164 89
all 12165
imp 12166 89
imp 12167 89
imp 12162 12168
imp 12169 89
imp 12170 89
imp 11179 12171
imp 12172 89
imp 12173 89
imp 258 12174
imp 12175 89
imp 12176 89
all 12177
imp 12178 89
imp 12179 89
all 12180
imp 12181 89
* 848 446
s 12183
+ 12184 1
= 12185 11267
imp 12186 89
all 12187
imp 12188 89
+ 11272 12183
= 17 12190
imp 12191 89
all 12192
imp 12193 89
imp 12194 89
imp 12189 12195
imp 12196 89
imp 12197 89
imp 11265 12198
imp 12199 89
imp 12200 89
imp 258 12201
imp 12202 89
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
all 12207
imp 12208 89
= 7 459
imp 12210 89
all 12211
imp 12212 89
* 1 459
+ 12214 5
= 590 12215
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
imp 12213 12220
imp 12221 89
imp 12222 277
imp 11262 12223
all 12224
all 12225
imp 12226 89
imp 12197 12227
imp 12228 89
imp 12229 89
all 12230
imp 12231 89
imp 12232 89
all 12233
imp 606 277
imp 3097 12235
all 12236
all 12237
imp 12238 89
imp 11345 12239
imp 12240 89
imp 12241 89
all 12242
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
* 380 17
= 798 767
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
imp 764 12253
imp 12254 89
imp 12255 277
imp 758 12256
all 12257
all 12258
imp 12259 89
imp 754 12260
imp 12261 89
imp 12262 89
all 12263
imp 12264 89
imp 12265 89
all 12266
imp 12267 89
all 12268
all 12269
spec 790 5 2293
spec 12270 1 12271
spec 788 380 12272
spec 12247 12248 12273
* 1022 590
s 12275
+ 12276 1
= 12277 3103
imp 12278 89
all 12279
imp 12280 89
+ 3108 12275
= 17 12282
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
imp 12281 12287
imp 12288 89
imp 12289 89
imp 3100 12290
imp 12291 89
imp 12292 89
imp 258 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
* 1222 597
s 12302
+ 12303 1
= 12304 3272
imp 12305 89
all 12306
imp 12307 89
+ 3277 12302
= 17 12309
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
imp 12308 12314
imp 12315 89
imp 12316 89
imp 3269 12317
imp 12318 89
imp 12319 89
imp 258 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
= 112 251
imp 12329 89
all 12330
imp 12331 89
imp 12332 89
imp 249 12333
imp 12334 89
= 446 289
imp 12336 89
all 12337
imp 12338 89
imp 12339 89
imp 287 12340
imp 12341 89
imp 11538 12342
imp 3097 12343
all 12344
all 12345
= 112 12282
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
imp 12281 12351
imp 12352 89
imp 12353 89
imp 12346 12354
imp 12355 89
imp 12356 89
imp 12335 12357
imp 12358 89
imp 12359 89
all 12360
imp 12361 89
spec 12326 5 2293
spec 12360 1 2293
= 243 11993
imp 12365 89
all 12366
imp 12367 89
+ 11998 51
= 127 12369
imp 12370 89
all 12371
imp 12372 89
imp 12373 89
imp 12368 12374
imp 12375 89
= 313 848
imp 12377 89
all 12378
imp 12379 89
= 313 1022
imp 12381 89
all 12382
imp 12383 89
* 51 127
s 12385
= 7 12386
imp 12387 89
all 12388
imp 12389 89
* 1 12386
+ 12391 5
= 446 12392
imp 12393 89
all 12394
imp 12395 89
imp 12396 89
imp 12390 12397
imp 12398 89
imp 12399 11990
imp 12384 12400
spec 12225 0 2293
spec 12401 51 12402
spec 317 446 2293
mp 12380 12403 12404
mp 12376 12405 2293
mp 258 2293 12406
= 5 597
imp 12408 89
* 281 446
s 12410
= 280 12411
imp 12412 89
all 12413
imp 12414 89
* 1 12411
+ 12416 278
= 590 12417
imp 12418 89
all 12419
imp 12420 89
imp 12421 89
imp 12415 12422
imp 12423 89
= 3252 1222
imp 12425 89
all 12426
imp 12427 89
= 3438 1187
imp 12429 89
all 12430
imp 12431 89
* 3437 590
s 12433
= 7 12434
imp 12435 89
all 12436
imp 12437 89
* 1 12434
+ 12439 5
= 597 12440
imp 12441 89
all 12442
imp 12443 89
imp 12444 89
imp 12438 12445
imp 12446 89
* 3437 127
s 12448
= 7 12449
imp 12450 89
all 12451
imp 12452 89
* 1 12449
+ 12454 5
= 446 12455
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
imp 12453 12460
imp 12461 89
imp 12447 12462
imp 12432 12463
imp 774 12222
imp 3266 12465
all 12466
spec 12467 6 2293
spec 12464 58 12468
= 3438 6
imp 12470 89
all 12471
imp 12472 89
imp 10063 12473
spec 175 6 2293
spec 12474 597 12475
mp 1116 12476 2293
mp 12428 12469 12477
= 740 798
imp 12479 89
all 12480
imp 12481 89
* 380 590
s 12483
= 7 12484
imp 12485 89
all 12486
imp 12487 89
* 1 12484
+ 12489 5
= 597 12490
imp 12491 89
all 12492
imp 12493 89
imp 12494 89
imp 12488 12495
imp 12496 89
= 11658 12434
imp 12498 89
all 12499
imp 12500 89
+ 12439 11012
= 597 12502
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
imp 12501 12507
imp 12508 89
imp 12497 12509
imp 12482 12510
* 281 597
s 12512
= 280 12513
imp 12514 89
all 12515
imp 12516 89
* 1 12513
+ 12518 278
= 765 12519
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
imp 12517 12524
imp 12525 89
imp 774 12526
imp 1218 12527
all 12528
spec 12529 5 2293
spec 12511 1 12530
mp 1116 12531 2293
all 12467
imp 1861 808
all 12534
all 12535
= 740 1187
imp 12537 89
all 12538
imp 12539 89
imp 699 12497
imp 12540 12541
imp 12536 12542
* 168 798
s 12544
= 7 12545
imp 12546 89
all 12547
imp 12548 89
* 1 12545
+ 12550 5
= 1036 12551
imp 12552 89
all 12553
imp 12554 89
imp 12555 89
imp 12549 12556
imp 12557 89
imp 12558 774
imp 1651 12559
all 12560
all 12561
imp 12222 774
imp 3266 12563
imp 12562 12564
all 12565
* 168 1036
s 12567
= 7 12568
imp 12569 89
all 12570
imp 12571 89
* 1 12568
+ 12573 5
= 1179 12574
imp 12575 89
all 12576
imp 12577 89
imp 12578 89
imp 12572 12579
imp 12580 89
imp 12581 807
imp 589 12582
all 12583
all 12584
imp 606 807
imp 815 12586
imp 12585 12587
all 12588
all 12589
* 168 1179
s 12591
= 7 12592
imp 12593 89
all 12594
imp 12595 89
* 1 12592
+ 12597 5
= 1084 12598
imp 12599 89
all 12600
imp 12601 89
imp 12602 89
imp 12596 12603
imp 12604 89
= 1036 599
imp 12606 89
all 12607
imp 12608 89
imp 12609 89
imp 596 12610
imp 12611 89
imp 12605 12612
imp 589 12613
all 12614
all 12615
= 765 718
imp 12617 89
all 12618
imp 12619 89
imp 12620 89
imp 716 12621
imp 12622 89
imp 12623 12558
imp 815 12624
imp 12616 12625
all 12626
all 12627
all 12628
* 168 1084
s 12630
= 7 12631
imp 12632 89
all 12633
imp 12634 89
* 1 12631
+ 12636 5
= 1047 12637
imp 12638 89
all 12639
imp 12640 89
imp 12641 89
imp 12635 12642
imp 12643 89
imp 12644 606
imp 589 12645
all 12646
all 12647
imp 822 12581
imp 815 12649
imp 12648 12650
all 12651
all 12652
all 12653
all 12654
= 1076 800
imp 12656 89
all 12657
imp 12658 89
imp 12659 89
imp 797 12660
imp 12661 89
imp 12662 606
imp 589 12663
all 12664
all 12665
= 1084 599
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
imp 596 12671
imp 12672 89
imp 822 12673
imp 815 12674
imp 12666 12675
all 12676
all 12677
all 12678
all 12679
all 12680
spec 831 446 2293
spec 12681 127 12682
spec 12655 112 12683
spec 12629 17 12684
spec 12590 1022 12685
spec 12566 5 12686
spec 12543 1 12687
mp 12533 12688 2293
mp 11262 12689 2293
mp 277 12690 2293
mp 12222 12532 12691
mp 12424 12478 12692
intro 12693
= 25 765
imp 12695 89
all 12696
imp 12697 89
imp 2886 89
imp 12699 10063
imp 121 12700
spec 210 5 2293
spec 12701 597 12702
= 740 6
imp 12704 89
all 12705
imp 12706 89
imp 12707 121
spec 349 5 2293
spec 12708 597 12709
mp 11262 12710 2293
mp 12698 12703 12711
mp 12409 12712 2293
mp 1116 12694 12713
mp 296 2293 12714
intro 12715
* 6 17
s 12717
+ 12718 1
* 3085 127
s 12720
= 12719 12721
imp 12722 89
all 12723
imp 12724 89
* 1 12721
+ 12726 12717
= 446 12727
imp 12728 89
all 12729
imp 12730 89
imp 12731 89
imp 12725 12732
imp 12733 89
subst 2291 5 597 2293 4989
+ 1189 1
* 1865 127
s 12737
= 12736 12738
imp 12739 89
all 12740
imp 12741 89
* 1 12738
+ 12743 1188
= 446 12744
imp 12745 89
all 12746
imp 12747 89
imp 12748 89
imp 12742 12749
imp 12750 89
= 7 5577
imp 12752 89
all 12753
imp 12754 89
* 1 5577
+ 12756 5
= 127 12757
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
imp 12755 12762
imp 12763 89
= 1023 5577
imp 12765 89
all 12766
imp 12767 89
+ 12756 597
= 127 12769
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
imp 12768 12774
imp 12775 89
= 3782 5604
imp 12777 89
all 12778
imp 12779 89
* 1 5604
+ 12781 765
= 446 12782
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
imp 12780 12787
imp 12788 89
= 7 5604
imp 12790 89
all 12791
imp 12792 89
+ 12781 5
= 446 12794
imp 12795 89
all 12796
imp 12797 89
imp 12798 89
imp 12793 12799
imp 12800 89
imp 12801 10821
imp 12789 12802
= 169 5631
imp 12804 89
all 12805
imp 12806 89
* 1 5631
+ 12808 17
= 590 12809
imp 12810 89
all 12811
imp 12812 89
imp 12813 89
imp 12807 12814
imp 12815 89
= 7 5631
imp 12817 89
all 12818
imp 12819 89
+ 12808 5
= 590 12821
imp 12822 89
all 12823
imp 12824 89
imp 12825 89
imp 12820 12826
imp 12827 89
imp 12828 104
imp 12816 12829
all 12830
= 169 12484
imp 12832 89
all 12833
imp 12834 89
+ 12489 17
= 597 12836
imp 12837 89
all 12838
imp 12839 89
imp 12840 89
imp 12835 12841
imp 12842 89
imp 12497 104
imp 12843 12844
all 12845
all 12846
= 765 540
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
imp 538 12852
imp 12853 89
= 765 692
imp 12855 89
all 12856
imp 12857 89
imp 12858 89
imp 691 12859
imp 12860 89
imp 12861 104
imp 12854 12862
all 12863
all 12864
all 12865
spec 705 112 2293
spec 12866 17 12867
spec 12847 597 12868
spec 12831 590 12869
spec 12803 1 12870
* 1222 446
s 12872
= 1023 12873
imp 12874 89
all 12875
imp 12876 89
* 1 12873
+ 12878 597
= 590 12879
imp 12880 89
all 12881
imp 12882 89
imp 12883 89
imp 12877 12884
imp 12885 89
= 3782 1222
imp 12887 89
all 12888
imp 12889 89
= 4535 1187
imp 12891 89
all 12892
imp 12893 89
* 1187 590
s 12895
= 7 12896
imp 12897 89
all 12898
imp 12899 89
* 1 12896
+ 12901 5
= 597 12902
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
imp 12900 12907
imp 12908 89
imp 12909 12801
imp 12894 12910
spec 12467 597 2293
spec 12911 590 12912
spec 92 1022 2293
mp 12890 12913 12914
mp 12886 12915 2293
mp 12776 12871 12916
= 169 503
imp 12918 89
all 12919
imp 12920 89
* 1 503
+ 12922 17
= 446 12923
imp 12924 89
all 12925
imp 12926 89
imp 12927 89
imp 12921 12928
imp 12929 89
subst 12930 5 597 2293 2293
mp 12764 12917 12931
subst 12751 590 1 12932 2293
subst 12734 597 5 12735 12933
mp 296 2293 12934
intro 12935
mp 12409 12716 12936
intro 12937
dne 12938
intro 12939
intro 12940
gen 12941
gen 12942
mp 11265 2293 12943
mp 12197 12944 2293
intro 12945
mp 12200 12407 12946
intro 12947
mp 12203 12364 12948
intro 12949
mp 12362 12363 12950
intro 12951
intro 12952
mp 12226 2293 2293
intro 12954
intro 12955
mp 12228 2293 12956
intro 12957
dne 12958
mp 12226 12953 12959
intro 12960
mp 12197 2293 2293
intro 12962
intro 12963
mp 12228 2293 12964
intro 12965
dne 12966
mp 12197 12961 12967
intro 12968
mp 12229 12969 2293
mp 12328 2293 12970
intro 12971
gen 12972
mp 12231 2293 12973
intro 12974
dne 12975
mp 12301 2293 12976
intro 12977
gen 12978
mp 12234 12274 12979
intro 12980
dne 12981
intro 12982
mp 754 2293 2293
intro 12984
intro 12985
mp 837 2293 12986
intro 12987
dne 12988
mp 754 12983 12989
intro 12990
mp 835 2293 2293
intro 12992
intro 12993
mp 837 2293 12994
intro 12995
dne 12996
mp 835 12991 12997
intro 12998
mp 838 2293 2293
intro 13000
intro 13001
mp 840 2293 13002
intro 13003
dne 13004
mp 838 12999 13005
intro 13006
mp 840 2293 11941
intro 13008
dne 13009
mp 258 13007 13010
intro 13011
mp 841 13012 2293
mp 12209 2293 13013
intro 13014
gen 13015
mp 843 2293 13016
intro 13017
dne 13018
mp 12182 2293 13019
intro 13020
gen 13021
mp 846 2293 13022
intro 13023
dne 13024
intro 13025
gen 13026
gen 13027
mp 889 12155 13028
intro 13029
* 380 597
s 13031
= 7 13032
imp 13033 89
all 13034
imp 13035 89
* 1 13032
+ 13037 5
= 765 13038
imp 13039 89
all 13040
imp 13041 89
imp 13042 89
imp 13036 13043
imp 13044 89
imp 13045 89
all 13046
imp 807 89
all 13048
imp 13049 89
= 1036 270
imp 13051 89
all 13052
imp 13053 89
imp 13054 89
imp 268 13055
imp 13056 89
imp 13057 89
all 13058
imp 13059 89
all 13060
spec 417 590 2293
spec 13061 446 13062
spec 13050 5 13063
= 169 13032
imp 13065 89
all 13066
imp 13067 89
+ 13037 17
= 765 13069
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
imp 13068 13074
imp 13075 89
* 636 765
s 13077
= 7 13078
imp 13079 89
all 13080
imp 13081 89
* 1 13078
+ 13083 5
= 798 13084
imp 13085 89
all 13086
imp 13087 89
imp 13088 89
imp 13082 13089
imp 13090 89
* 636 590
s 13092
= 169 13093
imp 13094 89
all 13095
imp 13096 89
* 1 13093
+ 13098 17
= 597 13099
imp 13100 89
all 13101
imp 13102 89
imp 13103 89
imp 13097 13104
imp 13105 89
= 7 13093
imp 13107 89
all 13108
imp 13109 89
+ 13098 5
= 597 13111
imp 13112 89
all 13113
imp 13114 89
imp 13115 89
imp 13110 13116
imp 13117 89
imp 13118 104
imp 13106 13119
* 638 597
s 13121
= 169 13122
imp 13123 89
all 13124
imp 13125 89
* 1 13122
+ 13127 17
= 765 13128
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
imp 13126 13133
imp 13134 89
= 7 13122
imp 13136 89
all 13137
imp 13138 89
+ 13127 5
= 765 13140
imp 13141 89
all 13142
imp 13143 89
imp 13144 89
imp 13139 13145
imp 13146 89
imp 13147 104
imp 13135 13148
all 13149
* 380 765
s 13151
= 169 13152
imp 13153 89
all 13154
imp 13155 89
* 1 13152
+ 13157 17
= 798 13158
imp 13159 89
all 13160
imp 13161 89
imp 13162 89
imp 13156 13163
imp 13164 89
= 7 13152
imp 13166 89
all 13167
imp 13168 89
+ 13157 5
= 798 13170
imp 13171 89
all 13172
imp 13173 89
imp 13174 89
imp 13169 13175
imp 13176 89
imp 13177 104
imp 13165 13178
all 13179
all 13180
= 1036 540
imp 13182 89
all 13183
imp 13184 89
imp 13185 89
imp 538 13186
imp 13187 89
= 1036 692
imp 13189 89
all 13190
imp 13191 89
imp 13192 89
imp 691 13193
imp 13194 89
imp 13195 104
imp 13188 13196
all 13197
all 13198
all 13199
spec 705 446 2293
spec 13200 127 13201
spec 13181 17 13202
spec 13150 1 13203
spec 13120 5 13204
imp 13091 13118
imp 1645 13206
imp 758 12559
all 13208
spec 13209 17 2293
spec 13207 1 13210
mp 1855 13211 2293
mp 13045 13212 2293
mp 11657 13205 13213
mp 11829 13214 2293
subst 13091 1 5 13215 2293
mp 13076 2293 13216
intro 13217
gen 13218
mp 13047 13064 13219
intro 13220
dne 13221
intro 13222
intro 13223
intro 13224
gen 13225
gen 13226
gen 13227
gen 13228
gen 13229
gen 13230
gen 13231
mp 832 13030 13232
intro 13233
imp 445 365
imp 326 13235
all 13236
+ 446 17
+ 13238 1
= 13239 5
imp 13240 89
all 13241
imp 13242 89
imp 13243 89
imp 13237 13244
imp 13245 89
imp 13246 89
imp 326 13247
imp 13248 89
imp 13249 89
all 13250
+ 1312 1
= 13252 5
imp 13253 89
all 13254
imp 13255 89
imp 13256 89
imp 368 13257
imp 13258 89
imp 13259 89
imp 326 13260
imp 13261 89
imp 13262 89
all 13263
imp 13264 89
spec 378 113 2293
spec 13265 5 13266
imp 807 277
imp 948 13268
all 13269
all 13270
imp 13271 89
imp 1004 13272
imp 13273 89
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
all 13278
imp 13279 89
imp 774 725
imp 758 13281
all 13282
all 13283
imp 13284 89
all 13285
imp 2866 365
imp 326 13287
all 13288
= 1030 5
imp 13290 89
all 13291
imp 13292 89
imp 807 725
imp 948 13294
all 13295
all 13296
imp 13297 89
all 13298
imp 13299 89
imp 13293 13300
imp 13289 13301
imp 326 13302
imp 12558 725
imp 589 13304
all 13305
all 13306
imp 13307 89
all 13308
imp 13309 89
imp 9880 13310
imp 368 13311
imp 326 13312
all 13313
= 1179 599
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
imp 596 13319
imp 13320 89
imp 13321 725
imp 589 13322
all 13323
all 13324
imp 13325 89
all 13326
imp 13327 89
imp 11707 13328
imp 368 13329
imp 326 13330
all 13331
all 13332
spec 738 127 2293
spec 13333 112 13334
spec 13314 17 13335
spec 13303 1 13336
mp 326 13337 2293
mp 13237 13338 2293
= 2516 13238
imp 13340 89
all 13341
imp 13342 89
= 1030 1312
imp 13344 89
all 13345
imp 13346 89
imp 13256 13293
imp 13347 13348
= 4344 17
imp 13350 89
all 13351
imp 13352 89
imp 108 9880
imp 13353 13354
all 13355
spec 125 127 2293
spec 13356 6967 13357
spec 13349 1 13358
= 6967 6967
spec 13341 5 2293
refl 6967
law 13362
mp 13360 13361 13363
intro 13364
mp 13343 13359 13365
mp 13243 13366 2293
mp 2675 13339 13367
imp 12558 277
imp 1116 13369
all 13370
all 13371
imp 13372 89
imp 3560 13373
imp 13374 89
imp 13375 89
all 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
= 637 12113
imp 13382 89
all 13383
imp 13384 89
* 1 12113
+ 13386 127
= 5 13387
imp 13388 89
all 13389
imp 13390 89
imp 13391 89
imp 13385 13392
imp 13393 89
= 127 12215
imp 13395 89
all 13396
imp 13397 89
imp 13398 89
imp 12213 13399
imp 13400 89
= 112 12215
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
imp 12213 13406
imp 13407 89
imp 13401 13408
imp 948 13409
all 13410
all 13411
imp 13412 89
imp 13394 13413
imp 13414 89
imp 13415 89
all 13416
imp 2866 494
imp 326 13418
all 13419
= 8 590
imp 13421 89
all 13422
imp 13423 89
imp 13424 575
imp 326 13425
all 13426
* 848 127
s 13428
= 169 13429
imp 13430 89
all 13431
imp 13432 89
* 1 13429
+ 13434 17
= 5 13435
imp 13436 89
all 13437
imp 13438 89
imp 13439 89
imp 13433 13440
imp 13441 89
= 446 599
imp 13443 89
all 13444
imp 13445 89
imp 13446 89
imp 596 13447
imp 13448 89
imp 13449 613
imp 1116 13450
all 13451
all 13452
imp 13453 89
imp 13442 13454
imp 13455 89
imp 13456 89
all 13457
imp 13458 89
imp 361 13459
imp 13427 13460
imp 571 13461
imp 361 450
imp 326 13463
all 13464
= 5 11822
imp 13466 89
all 13467
imp 13468 89
imp 13469 89
imp 11821 13470
imp 13471 89
= 590 767
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
imp 764 13477
imp 13478 89
= 112 767
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
imp 764 13484
imp 13485 89
imp 13479 13486
imp 589 13487
all 13488
all 13489
imp 13490 89
imp 13472 13491
imp 13492 89
imp 13493 89
all 13494
imp 13495 89
imp 445 13496
imp 13465 13497
imp 441 13498
all 13499
spec 629 1 2293
spec 628 5 13501
spec 13500 112 13502
spec 13462 17 13503
mp 322 13504 2293
mp 13420 13505 2293
= 13252 17
imp 13507 89
all 13508
imp 13509 89
= 113 1312
imp 13511 89
all 13512
imp 13513 89
= 128 4142
imp 13515 89
all 13516
imp 13517 89
+ 4142 1
= 13519 5
imp 13520 89
all 13521
imp 13522 89
imp 13523 710
imp 13518 13524
imp 108 2675
imp 2520 13526
all 13527
spec 125 17 2293
spec 13528 13238 13529
spec 13525 5 13530
+ 17 446
= 13532 13238
spec 13512 446 2293
= 113 2852
spec 15 17 2293
spec 13535 446 13536
mp 13533 13534 13537
intro 13538
mp 13514 13531 13539
mp 13510 13540 2293
mp 117 13506 13541
= 3674 1470
imp 13543 89
all 13544
imp 13545 89
+ 1475 590
= 17 13547
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
imp 13546 13552
imp 13553 89
imp 12581 277
imp 1465 13555
all 13556
all 13557
imp 13558 89
imp 13554 13559
imp 13560 89
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
all 13565
imp 13566 89
spec 13565 1 2293
imp 807 13408
imp 948 13569
all 13570
all 13571
imp 13572 89
imp 13394 13573
imp 13574 89
spec 13376 17 2293
mp 13394 2293 2293
= 446 12490
imp 13578 89
all 13579
imp 13580 89
imp 13581 89
imp 12488 13582
imp 13583 89
= 127 12490
imp 13585 89
all 13586
imp 13587 89
imp 13588 89
imp 12488 13589
imp 13590 89
imp 13584 13591
imp 11703 13592
= 446 767
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
imp 764 13598
imp 13599 89
imp 13479 13600
imp 1465 13601
all 13602
spec 13603 5 2293
spec 13593 1 13604
mp 948 13605 2293
* 380 798
s 13607
= 7 13608
imp 13609 89
all 13610
imp 13611 89
* 1 13608
+ 13613 5
= 1036 13614
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
imp 13612 13619
imp 13620 89
imp 13621 13584
imp 11703 13622
imp 12581 13479
imp 1465 13624
all 13625
spec 13626 5 2293
spec 13623 1 13627
mp 948 13628 2293
mp 807 13629 2293
mp 13401 13606 13630
intro 13631
intro 13632
gen 13633
gen 13634
mp 13572 13577 13635
intro 13636
mp 13575 13576 13637
intro 13638
mp 13378 13568 13639
intro 13640
intro 13641
mp 13412 2293 2293
intro 13643
intro 13644
mp 13414 2293 13645
intro 13646
dne 13647
mp 13412 13642 13648
intro 13649
intro 13577
intro 13651
mp 13414 2293 13652
intro 13653
dne 13654
mp 13394 13650 13655
intro 13656
mp 13415 13657 2293
mp 13567 2293 13658
intro 13659
gen 13660
mp 13417 13542 13661
intro 13662
dne 13663
mp 13381 2293 13664
intro 13665
gen 13666
mp 13286 13368 13667
intro 13668
dne 13669
intro 13670
mp 13243 2293 2293
intro 13672
intro 13673
mp 13245 2293 13674
intro 13675
dne 13676
mp 13243 13671 13677
intro 13678
mp 13237 2293 2293
intro 13680
intro 13681
mp 13245 2293 13682
intro 13683
dne 13684
mp 13237 13679 13685
intro 13686
mp 13246 2293 2293
intro 13688
intro 13689
mp 13248 2293 13690
intro 13691
dne 13692
mp 13246 13687 13693
intro 13694
mp 326 2293 2293
intro 13696
intro 13697
mp 13248 2293 13698
intro 13699
dne 13700
mp 326 13695 13701
intro 13702
mp 13249 13703 2293
mp 13280 2293 13704
intro 13705
gen 13706
mp 13251 13267 13707
intro 13708
dne 13709
gen 13710
gen 13711
gen 13712
gen 13713
mp 791 13234 13714
intro 13715
imp 774 13408
imp 2638 13717
all 13718
all 13719
imp 13720 89
all 13721
imp 13722 89
imp 361 13723
all 13724
spec 13724 5 2293
spec 92 5 2293
mp 5213 13726 13727
intro 13728
= 169 636
imp 13730 89
all 13731
imp 13732 89
imp 13733 13717
all 13734
all 13735
imp 13736 89
all 13737
imp 13738 89
imp 501 13739
imp 13724 13740
all 13741
imp 262 726
all 13743
all 13744
imp 13745 89
all 13746
imp 13747 89
imp 3346 13748
ind 13724
= 0 270
imp 13751 89
all 13752
imp 13753 89
imp 13754 89
imp 268 13755
imp 13756 89
imp 12222 13757
imp 262 13758
all 13759
all 13760
spec 13746 0 2293
imp 97 10063
imp 3406 13763
spec 10072 0 10073
spec 13764 5 13765
mp 262 13766 2293
spec 97 5 2293
mp 3346 13767 13768
mp 5208 10059 13769
intro 13770
dne 13771
intro 13772
intro 13773
gen 13774
gen 13775
mp 13761 13762 13776
intro 13777
intro 13778
mp 13749 13750 13779
mp 361 2293 2293
= 169 638
imp 13782 89
all 13783
imp 13784 89
imp 807 613
imp 13785 13786
all 13787
all 13788
imp 13789 89
all 13790
imp 13791 89
imp 12497 89
all 13793
imp 774 89
all 13795
imp 13796 89
= 798 270
imp 13798 89
all 13799
imp 13800 89
imp 13801 89
imp 268 13802
imp 13803 89
imp 13804 89
all 13805
imp 13806 89
all 13807
spec 417 446 2293
spec 13808 127 13809
spec 13797 5 13810
imp 12558 13486
imp 852 13812
all 13813
all 13814
imp 13815 89
all 13816
imp 13817 89
* 636 446
s 13819
= 169 13820
imp 13821 89
all 13822
imp 13823 89
* 1 13820
+ 13825 17
= 5 13826
imp 13827 89
all 13828
imp 13829 89
imp 13830 89
imp 13824 13831
imp 13832 89
imp 13600 13486
imp 758 13834
all 13835
all 13836
imp 13837 89
imp 13833 13838
imp 13839 89
imp 13840 89
all 13841
= 313 446
imp 13843 89
all 13844
imp 13845 89
= 59 590
imp 13847 89
all 13848
imp 13849 89
imp 2866 13850
imp 326 13851
all 13852
* 638 590
s 13854
= 169 13855
imp 13856 89
all 13857
imp 13858 89
* 1 13855
+ 13860 17
= 5 13861
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
imp 13859 13866
imp 13867 89
= 590 800
imp 13869 89
all 13870
imp 13871 89
imp 13872 89
imp 797 13873
imp 13874 89
= 112 800
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
imp 797 13880
imp 13881 89
imp 13875 13882
imp 948 13883
all 13884
all 13885
imp 13886 89
imp 13868 13887
imp 13888 89
imp 13889 89
all 13890
imp 13891 89
imp 2866 13892
imp 13853 13893
imp 13846 13894
= 313 590
imp 13896 89
all 13897
imp 13898 89
= 59 597
imp 13900 89
all 13901
imp 13902 89
imp 361 13903
imp 326 13904
all 13905
= 5 13069
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
imp 13068 13911
imp 13912 89
= 597 12551
imp 13914 89
all 13915
imp 13916 89
imp 13917 89
imp 12549 13918
imp 13919 89
= 112 12551
imp 13921 89
all 13922
imp 13923 89
imp 13924 89
imp 12549 13925
imp 13926 89
imp 13920 13927
imp 589 13928
all 13929
all 13930
imp 13931 89
imp 13913 13932
imp 13933 89
imp 13934 89
all 13935
imp 13936 89
imp 13424 13937
imp 13906 13938
imp 13899 13939
all 13940
= 765 599
imp 13942 89
all 13943
imp 13944 89
imp 13945 89
imp 596 13946
imp 13947 89
imp 13948 613
imp 589 13949
all 13950
all 13951
imp 13952 89
imp 585 13953
imp 13954 89
imp 13955 89
all 13956
imp 13957 89
imp 361 13958
imp 578 13959
imp 571 13960
all 13961
all 13962
spec 629 5 2293
spec 13963 112 13964
spec 13941 17 13965
spec 13895 1 13966
mp 441 13967 2293
= 8 597
imp 13969 89
all 13970
imp 13971 89
imp 13972 13850
imp 326 13973
spec 13974 1 2293
mp 326 13975 2293
= 128 590
imp 13977 89
all 13978
imp 13979 89
imp 2675 108
imp 2514 13981
spec 125 1 2293
spec 124 112 13983
spec 13982 446 13984
mp 445 13985 2293
mp 13980 13986 2293
mp 13424 13976 13987
intro 13988
intro 13989
gen 13990
mp 453 13968 13991
= 4344 127
imp 13993 89
all 13994
imp 13995 89
imp 11707 108
imp 12698 13997
spec 124 590 13983
spec 13998 112 13999
* 636 597
s 14001
= 7 14002
imp 14003 89
all 14004
imp 14005 89
* 1 14002
+ 14007 5
= 765 14008
imp 14009 89
all 14010
imp 14011 89
imp 14012 89
imp 14006 14013
imp 14014 89
= 8 765
imp 14016 89
all 14017
imp 14018 89
imp 14015 14019
= 8 798
imp 14021 89
all 14022
imp 14023 89
imp 807 14024
all 14025
= 8 1036
imp 14027 89
all 14028
imp 14029 89
imp 13057 14030
all 14031
all 14032
spec 634 590 2293
spec 14033 446 14034
spec 14026 17 14035
spec 14020 1 14036
mp 12497 14037 2293
mp 13972 14000 14038
mp 13996 14039 2293
mp 445 13992 14040
imp 12581 13882
imp 11176 14042
all 14043
all 14044
imp 14045 89
all 14046
imp 14047 89
spec 14046 1 2293
= 5 446
imp 14050 89
= 740 597
imp 14052 89
all 14053
imp 14054 89
= 590 13170
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
imp 13169 14060
imp 14061 89
= 127 13170
imp 14063 89
all 14064
imp 14065 89
imp 14066 89
imp 13169 14067
imp 14068 89
imp 14062 14069
imp 14055 14070
= 446 12551
imp 14072 89
all 14073
imp 14074 89
imp 14075 89
imp 12549 14076
imp 14077 89
imp 13920 14078
imp 1116 14079
all 14080
spec 14081 5 2293
spec 14071 1 14082
mp 758 14083 2293
* 380 1036
s 14085
= 7 14086
imp 14087 89
all 14088
imp 14089 89
* 1 14086
+ 14091 5
= 1179 14092
imp 14093 89
all 14094
imp 14095 89
imp 14096 89
imp 14090 14097
imp 14098 89
imp 14099 14062
imp 14055 14100
imp 12605 13920
imp 1116 14102
all 14103
spec 14104 5 2293
spec 14101 1 14105
mp 758 14106 2293
mp 12558 14107 2293
mp 13600 14084 14108
intro 14109
spec 12701 446 12702
spec 12708 446 12709
mp 852 14112 2293
mp 5001 14111 14113
mp 14051 14114 2293
mp 758 14110 14115
mp 13486 2293 14116
intro 14117
* 6 765
s 14119
= 169 14120
imp 14121 89
all 14122
imp 14123 89
* 1 14120
+ 14125 17
= 127 14126
imp 14127 89
all 14128
imp 14129 89
imp 14130 89
imp 14124 14131
imp 14132 89
subst 2291 5 446 2293 4989
* 848 798
s 14135
= 7 14136
imp 14137 89
all 14138
imp 14139 89
* 1 14136
+ 14141 5
= 1036 14142
imp 14143 89
all 14144
imp 14145 89
imp 14146 89
imp 14140 14147
imp 14148 89
* 1022 765
s 14150
= 7 14151
imp 14152 89
all 14153
imp 14154 89
* 1 14151
+ 14156 5
= 127 14157
imp 14158 89
all 14159
imp 14160 89
imp 14161 89
imp 14155 14162
imp 14163 89
= 637 14136
imp 14165 89
all 14166
imp 14167 89
+ 14141 127
= 1036 14169
imp 14170 89
all 14171
imp 14172 89
imp 14173 89
imp 14168 14174
imp 14175 89
* 1022 1036
s 14177
= 1046 14178
imp 14179 89
all 14180
imp 14181 89
* 1 14178
+ 14183 446
= 1179 14184
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
imp 14182 14189
imp 14190 89
= 7 14178
imp 14192 89
all 14193
imp 14194 89
+ 14183 5
= 1179 14196
imp 14197 89
all 14198
imp 14199 89
imp 14200 89
imp 14195 14201
imp 14202 89
imp 14203 10154
imp 14191 14204
* 1222 1179
s 14206
= 169 14207
imp 14208 89
all 14209
imp 14210 89
* 1 14207
+ 14212 17
= 1084 14213
imp 14214 89
all 14215
imp 14216 89
imp 14217 89
imp 14211 14218
imp 14219 89
= 7 14207
imp 14221 89
all 14222
imp 14223 89
+ 14212 5
= 1084 14225
imp 14226 89
all 14227
imp 14228 89
imp 14229 89
imp 14224 14230
imp 14231 89
imp 14232 104
imp 14220 14233
all 14234
* 380 1084
s 14236
= 169 14237
imp 14238 89
all 14239
imp 14240 89
* 1 14237
+ 14242 17
= 1047 14243
imp 14244 89
all 14245
imp 14246 89
imp 14247 89
imp 14241 14248
imp 14249 89
= 7 14237
imp 14251 89
all 14252
imp 14253 89
+ 14242 5
= 1047 14255
imp 14256 89
all 14257
imp 14258 89
imp 14259 89
imp 14254 14260
imp 14261 89
imp 14262 104
imp 14250 14263
all 14264
all 14265
= 1076 540
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
imp 538 14271
imp 14272 89
= 1076 692
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
imp 691 14278
imp 14279 89
imp 14280 104
imp 14273 14281
all 14282
all 14283
all 14284
spec 705 798 2293
spec 14285 765 14286
spec 14266 446 14287
spec 14235 112 14288
spec 14205 1 14289
mp 14176 14290 2293
mp 14149 14291 2293
subst 14164 112 1 14292 2293
intro 14293
* 6 1036
s 14295
= 169 14296
imp 14297 89
all 14298
imp 14299 89
* 1 14296
+ 14301 17
= 1179 14302
imp 14303 89
all 14304
imp 14305 89
imp 14306 89
imp 14300 14307
imp 14308 89
subst 10861 446 5 14134 10922
subst 14309 5 446 14310 2293
mp 14149 14294 14311
subst 14133 446 5 14134 14312
mp 13486 2293 14313
intro 14314
mp 14051 14118 14315
intro 14316
dne 14317
intro 14318
intro 14319
gen 14320
gen 14321
mp 13815 14049 14322
intro 14323
intro 14324
mp 13837 2293 2293
intro 14326
intro 14327
mp 13839 2293 14328
intro 14329
dne 14330
mp 13837 14325 14331
intro 14332
mp 13833 2293 2293
intro 14334
intro 14335
mp 13839 2293 14336
intro 14337
dne 14338
mp 13833 14333 14339
intro 14340
mp 13840 14341 2293
mp 14048 2293 14342
intro 14343
gen 14344
mp 13842 14041 14345
intro 14346
dne 14347
mp 13818 2293 14348
intro 14349
gen 14350
mp 13794 13811 14351
intro 14352
dne 14353
mp 13792 2293 14354
intro 14355
gen 14356
mp 13722 13781 14357
intro 14358
dne 14359
intro 14360
= 25 168
imp 14362 89
all 14363
imp 14364 89
imp 186 108
imp 14365 14366
spec 124 193 13983
spec 14367 17 14368
spec 102 1 2293
mp 102 14369 14370
mp 501 14371 2293
mp 361 14361 14372
intro 14373
intro 14374
gen 14375
mp 13742 13780 14376
mp 13725 13729 14377
intro 14378
intro 14379
intro 14380
gen 14381
gen 14382
gen 14383
gen 14384
mp 739 13716 14385
intro 14386
+ 548 5
= 14388 446
imp 14389 89
all 14390
imp 14391 89
imp 14392 89
imp 691 14393
imp 14394 89
+ 548 17
= 14396 446
imp 14397 89
all 14398
imp 14399 89
imp 14400 89
imp 538 14401
imp 14402 89
= 740 13820
imp 14404 89
all 14405
imp 14406 89
* 13820 1
+ 14408 112
= 14409 590
imp 14410 89
all 14411
imp 14412 89
imp 14413 89
imp 14407 14414
imp 14415 89
= 7 13820
imp 14417 89
all 14418
imp 14419 89
+ 14408 5
= 14421 590
imp 14422 89
all 14423
imp 14424 89
imp 14425 89
imp 14420 14426
imp 14427 89
imp 14428 2886
imp 14416 14429
* 13855 1
+ 14431 17
= 14432 597
imp 14433 89
all 14434
imp 14435 89
imp 14436 89
imp 13859 14437
imp 14438 89
= 7 13855
imp 14440 89
all 14441
imp 14442 89
+ 14431 5
= 14444 597
imp 14445 89
all 14446
imp 14447 89
imp 14448 89
imp 14443 14449
imp 14450 89
imp 14451 104
imp 14439 14452
all 14453
= 662 765
imp 14455 89
all 14456
imp 14457 89
imp 14458 89
imp 661 14459
imp 14460 89
= 386 765
imp 14462 89
all 14463
imp 14464 89
imp 14465 89
imp 384 14466
imp 14467 89
imp 14468 104
imp 14461 14469
all 14470
all 14471
spec 681 127 2293
spec 14472 263 14473
spec 14454 5 14474
spec 14430 1 14475
+ 13825 5
= 590 14477
imp 14478 89
all 14479
imp 14480 89
imp 14481 89
imp 14420 14482
imp 14483 89
imp 14484 14428
* 592 1
+ 14486 5
= 14487 597
imp 14488 89
all 14489
imp 14490 89
imp 14491 89
imp 596 14492
imp 14493 89
imp 606 14494
all 14495
= 765 270
imp 14497 89
all 14498
imp 14499 89
imp 14500 89
imp 268 14501
imp 14502 89
= 400 765
imp 14504 89
all 14505
imp 14506 89
imp 14507 89
imp 268 14508
imp 14509 89
imp 14503 14510
all 14511
all 14512
spec 686 127 2293
spec 14513 112 14514
spec 14496 17 14515
spec 14485 5 14516
mp 547 14517 2293
mp 14403 14476 14518
spec 14485 1 14516
mp 699 14520 2293
mp 14395 14519 14521
intro 14522
intro 14523
gen 14524
gen 14525
gen 14526
gen 14527
gen 14528
mp 706 14387 14529
intro 14530
mp 268 2293 2293
intro 14532
intro 14533
mp 276 2293 14534
intro 14535
dne 14536
mp 268 2293 14537
mp 274 2293 2293
intro 14539
intro 14540
mp 276 2293 14541
intro 14542
dne 14543
spec 14398 1 2293
* 506 5
+ 14546 17
= 14547 1
subst 10926 127 270 2293 11065
= 14547 42
= 548 539
spec 66 264 2293
spec 14551 1 14552
refl 400
law 14554
subst 14550 399 269 14553 14555
subst 14548 270 127 14549 14556
mp 401 14545 14557
intro 14558
mp 14400 2293 14559
intro 14560
gen 14561
mp 273 14544 14562
intro 14563
dne 14564
mp 404 14538 14565
intro 14566
intro 14567
gen 14568
gen 14569
gen 14570
gen 14571
mp 687 14531 14572
intro 14573
imp 648 89
all 14575
+ 643 17
= 644 14577
= 11041 2852
imp 14579 10089
spec 11049 17 11050
spec 14580 643 14581
+ 6790 127
= 14583 1
+ 5571 112
+ 6790 112
= 14585 14586
imp 361 2886
imp 121 14588
spec 214 5 2293
spec 14589 1 14590
= 740 638
imp 14592 89
all 14593
imp 14594 89
= 637 848
imp 14596 89
all 14597
imp 14598 89
+ 952 112
= 14600 590
+ 5571 127
= 14602 590
imp 14603 204
imp 14601 14604
imp 14599 14605
= 1046 1022
imp 14607 89
all 14608
imp 14609 89
+ 1120 127
= 14611 597
+ 7732 446
= 14613 597
imp 14614 204
imp 14612 14615
imp 14610 14616
all 14617
= 3674 1222
imp 14619 89
all 14620
imp 14621 89
+ 1469 446
= 14623 765
+ 7050 17
= 14625 765
imp 14626 204
imp 14624 14627
imp 14622 14628
all 14629
all 14630
+ 1223 112
= 14632 798
* 1222 1
+ 14634 17
= 14635 798
imp 14636 204
imp 14633 14637
imp 4642 14638
all 14639
all 14640
all 14641
= 644 1036
= 647 1036
imp 14644 204
imp 14643 14645
imp 642 14646
all 14647
all 14648
all 14649
all 14650
spec 656 446 2293
spec 14651 127 14652
spec 14642 17 14653
spec 14631 112 14654
spec 14618 1 14655
spec 14606 5 14656
mp 14595 14657 2293
mp 648 14658 2293
mp 645 14659 2293
mp 108 14591 14660
= 14583 590
= 14585 590
imp 14663 361
imp 14662 14664
imp 4105 14665
+ 1120 446
= 14667 597
+ 7732 127
= 14669 597
imp 14670 204
imp 14668 14671
imp 4271 14672
all 14673
+ 1469 590
= 14675 765
imp 14676 14627
imp 4467 14677
all 14678
all 14679
spec 14642 112 14653
spec 14680 17 14681
spec 14674 5 14682
spec 14666 1 14683
mp 642 14684 2293
mp 645 14685 2293
mp 648 14686 2293
mp 204 14661 14687
subst 2291 5 1 14688 4989
subst 2127 1 5 14689 2895
refl 14577
law 14691
subst 14587 5 1 14690 14692
= 1 14600
refl 647
law 14695
subst 14694 647 446 2293 14696
subst 10910 647 14577 14693 14697
subst 14584 446 14577 14698 2293
mp 14578 14582 14699
mp 3892 2293 14700
intro 14701
gen 14702
mp 14576 2293 14703
intro 14704
dne 14705
mp 37 2293 14706
intro 14707
gen 14708
mp 665 2293 14709
intro 14710
dne 14711
intro 14712
mp 673 2293 2293
intro 14714
intro 14715
mp 675 2293 14716
intro 14717
dne 14718
mp 673 14713 14719
intro 14720
mp 384 2293 2293
intro 14722
intro 14723
mp 675 2293 14724
intro 14725
dne 14726
mp 384 14721 14727
intro 14728
mp 676 14729 2293
intro 14730
mp 666 2293 2293
intro 14732
intro 14733
mp 668 2293 14734
intro 14735
dne 14736
mp 666 14731 14737
intro 14738
mp 661 2293 2293
intro 14740
intro 14741
mp 668 2293 14742
intro 14743
dne 14744
mp 661 14739 14745
intro 14746
mp 669 14747 2293
intro 14748
intro 14749
gen 14750
gen 14751
gen 14752
gen 14753
mp 682 14574 14754
intro 14755
s 14583
+ 14757 1
= 14758 14583
imp 14759 89
all 14760
imp 14761 89
spec 181 644 2293
+ 14600 1
= 14764 14583
imp 14765 89
all 14766
imp 14767 89
= 14758 14600
imp 14769 89
all 14770
imp 14771 89
+ 6793 446
s 14773
+ 14774 1
+ 6789 127
= 14775 14776
imp 14777 89
all 14778
imp 14779 89
+ 14776 1
= 14781 5
imp 14782 89
all 14783
imp 14784 89
= 14775 5
imp 14786 89
all 14787
imp 14788 89
imp 14785 14789
imp 14780 14790
* 1022 127
+ 14792 590
s 14793
+ 14794 1
= 14795 17
imp 14796 89
all 14797
imp 14798 89
= 14795 5
imp 14800 89
all 14801
imp 14802 89
imp 108 14803
imp 14799 14804
all 14805
s 644
spec 125 14807 2293
spec 14806 647 14808
spec 14791 644 14809
+ 6790 638
+ 14811 1
= 14812 14600
imp 14813 89
all 14814
imp 14815 89
= 14758 14811
imp 14817 89
all 14818
imp 14819 89
+ 6793 848
= 14775 14821
imp 14822 89
all 14823
imp 14824 89
+ 14821 1
= 14826 5
imp 14827 89
all 14828
imp 14829 89
imp 14830 14789
imp 14825 14831
+ 643 636
spec 14806 14833 14808
spec 14832 647 14834
+ 6790 636
+ 14836 1
= 14837 14811
imp 14838 89
all 14839
imp 14840 89
= 14758 14836
imp 14842 89
all 14843
imp 14844 89
+ 6793 638
= 14775 14846
imp 14847 89
all 14848
imp 14849 89
+ 14846 1
= 14851 5
imp 14852 89
all 14853
imp 14854 89
imp 14855 14789
imp 14850 14856
+ 643 380
spec 14806 14858 14808
spec 14857 14833 14859
= 14807 14858
= 14757 1
imp 14862 14789
spec 110 14807 2293
spec 14863 14858 14864
= 1 14836
addS 643 112
law 14867
refl 14858
law 14869
subst 14866 14858 14807 14868 14870
mp 14861 14865 14871
mp 14845 14860 14872
+ 6790 1
= 14874 6790
imp 14875 89
all 14876
imp 14877 89
+ 6793 1
= 14879 6793
imp 14880 89
all 14881
imp 14882 89
+ 6793 5
= 14851 14884
imp 14885 89
all 14886
imp 14887 89
imp 3909 14888
imp 14883 14889
+ 14792 1
= 14891 14792
imp 14892 89
all 14893
imp 14894 89
+ 14792 17
+ 14896 1
+ 14792 5
= 14897 14898
imp 14899 89
all 14900
imp 14901 89
imp 108 14902
imp 14895 14903
all 14904
+ 12872 1
= 14906 112
imp 14907 89
all 14908
imp 14909 89
+ 12872 17
+ 14911 1
= 14912 135
imp 14913 89
all 14914
imp 14915 89
imp 108 14916
imp 14910 14917
all 14918
all 14919
spec 144 643 2293
spec 14920 643 14921
spec 14905 380 14922
spec 14890 636 14923
spec 92 643 2293
mp 14878 14924 14925
mp 642 14926 2293
mp 14841 14873 14927
mp 14820 14835 14928
+ 952 1
= 14930 14600
imp 14931 89
all 14932
imp 14933 89
= 14812 952
imp 14935 89
all 14936
imp 14937 89
= 14826 6789
imp 14939 89
all 14940
imp 14941 89
+ 6789 1
= 14943 5
imp 14944 89
all 14945
imp 14946 89
imp 14947 14830
imp 14942 14948
+ 14792 1022
+ 14950 1
= 14951 17
imp 14952 89
all 14953
imp 14954 89
= 14951 5
imp 14956 89
all 14957
imp 14958 89
imp 108 14959
imp 14955 14960
all 14961
spec 125 14833 2293
spec 14962 646 14963
spec 14949 647 14964
* 638 168
+ 14966 1
= 14967 952
imp 14968 89
all 14969
imp 14970 89
= 14812 14966
imp 14972 89
all 14973
imp 14974 89
* 848 380
= 14826 14976
imp 14977 89
all 14978
imp 14979 89
+ 14976 1
= 14981 5
imp 14982 89
all 14983
imp 14984 89
imp 14985 14830
imp 14980 14986
* 636 6
spec 14962 14988 14963
spec 14987 646 14989
= 14833 14988
= 14811 1
imp 14992 14830
spec 110 14833 2293
spec 14993 14988 14994
= 1 14966
mulS 636 5
law 14997
refl 14988
law 14999
subst 14996 14988 14833 14998 15000
mp 14991 14995 15001
mp 14975 14990 15002
= 14981 1120
imp 15004 89
all 15005
imp 15006 89
imp 10063 15007
imp 11866 15008
= 1023 1022
imp 15010 89
all 15011
imp 15012 89
+ 5574 1
= 15014 1469
imp 15015 89
all 15016
imp 15017 89
imp 108 15018
imp 15013 15019
all 15020
= 3782 112
imp 15022 89
all 15023
imp 15024 89
* 1222 17
+ 15026 1
= 15027 148
imp 15028 89
all 15029
imp 15030 89
imp 108 15031
imp 15025 15032
all 15033
all 15034
spec 157 636 2293
spec 15035 636 15036
spec 15021 6 15037
spec 15009 1 15038
mp 11862 15039 11900
mp 186 15040 2293
mp 14971 15003 15041
mp 14938 14965 15042
= 647 647
spec 14932 17 2293
mp 15044 15045 14696
intro 15046
mp 14934 15043 15047
mp 14816 14929 15048
mp 14772 14810 15049
= 647 644
= 14600 1
imp 15052 14785
spec 110 647 2293
spec 15053 644 15054
= 1 14583
refl 644
law 15057
subst 15056 644 446 2293 15058
subst 15052 446 644 15059 2293
mp 15051 15055 15060
mp 14768 15050 15061
mp 14762 14763 15062
intro 15063
imp 204 89
spec 236 1 2293
spec 235 5 15066
mp 15065 15067 2293
mp 186 15064 15068
intro 15069
dne 15070
intro 15071
intro 15072
intro 15073
gen 15074
gen 15075
gen 15076
gen 15077
gen 15078
gen 15079
mp 657 14756 15080
intro 15081
+ 5 269
= 15083 127
spec 2512 269 2293
* 5 506
+ 17 15086
= 15087 1
spec 2496 269 2497
subst 15088 270 127 14549 15089
mp 15084 15085 15090
intro 15091
mp 2514 2293 15092
intro 15093
gen 15094
mp 273 14544 15095
intro 15096
dne 15097
intro 15098
gen 15099
gen 15100
gen 15101
gen 15102
mp 635 15082 15103
intro 15104
* 6 446
s 15106
* 15107 1
* 13820 17
s 15109
= 15108 15110
imp 15111 89
all 15112
imp 15113 89
imp 2166 15114
all 15115
imp 15116 89
all 15117
imp 204 450
imp 326 15119
all 15120
* 6 590
s 15122
* 15123 1
* 12484 17
s 15125
= 15124 15126
imp 15127 89
all 15128
imp 15129 89
imp 501 15130
all 15131
imp 15132 89
all 15133
imp 15134 89
imp 15121 15135
imp 441 15136
spec 520 17 2293
spec 15137 5 15138
mp 571 15139 2293
mp 578 15140 2293
+ 13825 112
= 5 15142
imp 15143 89
all 15144
imp 15145 89
imp 15146 89
imp 14407 15147
imp 15148 89
imp 774 13486
imp 758 15150
all 15151
all 15152
imp 15153 89
imp 15149 15154
imp 15155 89
imp 15156 89
all 15157
imp 15158 89
s 14546
* 505 446
+ 15161 17
* 15160 15162
+ 446 15163
= 15164 540
imp 15165 89
all 15166
imp 15167 89
imp 15168 89
imp 538 15169
imp 15170 89
* 13855 112
s 15172
* 13854 597
+ 15174 127
* 15173 15175
+ 597 15176
= 15177 599
imp 15178 89
all 15179
imp 15180 89
imp 15181 89
imp 596 15182
imp 15183 89
imp 606 15184
imp 589 15185
all 15186
all 15187
imp 15188 89
imp 15171 15189
imp 15190 89
s 399
* 263 127
+ 15193 5
* 15192 15194
+ 127 15195
spec 15157 15196 2293
= 25 505
imp 15198 89
all 15199
imp 15200 89
imp 121 12707
spec 175 5 2293
spec 15202 263 15203
= 128 505
imp 15205 89
all 15206
imp 15207 89
= 25 127
imp 15209 89
all 15210
imp 15211 89
imp 2675 121
imp 3024 15213
imp 108 710
imp 2643 15215
all 15216
spec 125 5 2293
spec 15217 112 15218
spec 15214 263 15219
mp 15212 15220 2293
+ 12385 1
= 15222 505
imp 15223 89
all 15224
imp 15225 89
= 128 12385
imp 15227 89
all 15228
imp 15229 89
* 51 446
= 2516 15231
imp 15232 89
all 15233
imp 15234 89
+ 15231 1
= 15236 5
imp 15237 89
all 15238
imp 15239 89
imp 15240 2675
imp 15235 15241
= 1030 17
imp 15243 89
all 15244
imp 15245 89
imp 108 13293
imp 15246 15247
all 15248
spec 125 112 2293
spec 15249 6820 15250
spec 15242 263 15251
= 112 6820
imp 10154 2675
spec 110 112 2293
spec 15254 6820 15255
= 1 12385
spec 56 112 2293
refl 6820
law 15259
subst 15257 6820 112 15258 15260
mp 15253 15256 15261
mp 15230 15252 15262
= 15236 643
imp 15264 89
all 15265
imp 15266 89
imp 2675 15267
imp 11461 15268
= 313 638
imp 15270 89
all 15271
imp 15272 89
+ 6817 1
= 15274 952
imp 15275 89
all 15276
imp 15277 89
imp 108 15278
imp 15273 15279
all 15280
= 15274 148
imp 15282 89
all 15283
imp 15284 89
imp 108 15285
imp 571 15286
all 15287
all 15288
spec 157 51 2293
spec 15289 168 15290
spec 15281 112 15291
spec 15269 112 15292
mp 3447 15293 11470
spec 92 112 2293
mp 4811 15294 15295
mp 15226 15263 15296
mp 15208 15221 15297
mp 15201 15204 15298
mp 538 2293 15299
* 1 15194
+ 15301 127
* 15302 264
+ 15303 5
= 15196 15304
spec 15166 15302 2293
s 548
* 15307 15162
+ 446 15308
* 1 15162
+ 15310 446
* 15311 506
+ 15312 17
= 15309 15313
s 14408
* 13819 590
+ 15316 5
* 15315 15317
+ 590 15318
* 1 15317
+ 15320 590
* 15321 13820
+ 15322 5
= 15319 15323
all 15324
s 14431
* 13854 17
+ 15327 5
* 15326 15328
+ 17 15329
* 1 15328
+ 15331 17
* 15332 13855
+ 15333 5
= 15330 15334
all 15335
all 15336
spec 533 263 2293
spec 15337 127 15338
spec 15325 5 15339
spec 15314 1 15340
mp 15305 15306 15341
intro 15342
mp 15168 15300 15343
intro 15344
mp 15171 2293 15345
= 14486 15176
imp 15347 89
all 15348
imp 15349 89
* 13032 1
= 15351 5
imp 15352 89
all 15353
imp 15354 89
+ 765 5
= 15356 13069
imp 15357 89
all 15358
imp 15359 89
imp 15360 89
imp 13068 15361
imp 15362 89
imp 15355 15363
imp 13076 15364
+ 15316 112
* 15110 15366
= 169 13078
imp 15368 89
all 15369
imp 15370 89
+ 13083 17
= 798 15372
imp 15373 89
all 15374
imp 15375 89
imp 15376 89
imp 15371 15377
imp 15378 89
* 13078 1
= 15380 5
imp 15381 89
all 15382
imp 15383 89
+ 798 5
= 15385 15372
imp 15386 89
all 15387
imp 15388 89
imp 15389 89
imp 15371 15390
imp 15391 89
imp 15384 15392
imp 15379 15393
all 15394
= 169 13608
imp 15396 89
all 15397
imp 15398 89
+ 13613 17
= 1036 15400
imp 15401 89
all 15402
imp 15403 89
imp 15404 89
imp 15399 15405
imp 15406 89
* 13608 1
= 15408 5
imp 15409 89
all 15410
imp 15411 89
+ 1036 5
= 15413 15400
imp 15414 89
all 15415
imp 15416 89
imp 15417 89
imp 15399 15418
imp 15419 89
imp 15412 15420
imp 15407 15421
all 15422
all 15423
= 1179 540
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
imp 538 15429
imp 15430 89
+ 1179 5
= 15432 540
imp 15433 89
all 15434
imp 15435 89
imp 15436 89
imp 538 15437
imp 15438 89
imp 552 15439
imp 15431 15440
all 15441
all 15442
all 15443
spec 566 590 2293
spec 15444 446 15445
spec 15424 5 15446
spec 15395 1 15447
spec 15365 15367 15448
mp 606 15449 2293
= 14486 15173
imp 15451 89
all 15452
imp 15453 89
* 848 597
s 15455
* 15456 127
s 15457
= 15351 15458
imp 15459 89
all 15460
imp 15461 89
* 15458 5
= 15351 15463
imp 15464 89
all 15465
imp 15466 89
imp 15462 15467
= 15380 17
imp 15469 89
all 15470
imp 15471 89
= 15380 69
imp 15473 89
all 15474
imp 15475 89
imp 15472 15476
all 15477
spec 346 15107 2293
spec 15478 15110 15479
spec 15468 15366 15480
= 7 590
imp 15482 89
all 15483
imp 15484 89
* 6 597
s 15486
* 15487 1
= 15488 15458
imp 15489 89
all 15490
imp 15491 89
imp 15485 15492
spec 15493 5 2293
mp 589 15494 2293
mp 15454 15481 15495
mp 15350 15450 15496
intro 15497
intro 15498
gen 15499
gen 15500
mp 15188 15346 15501
intro 15502
mp 15191 15197 15503
intro 15504
mp 15159 2293 15505
intro 15506
gen 15507
mp 15118 15141 15508
intro 15509
dne 15510
intro 15511
intro 15512
intro 15513
gen 15514
gen 15515
gen 15516
gen 15517
mp 630 15105 15518
intro 15519
mp 538 2293 2293
intro 15521
intro 15522
mp 546 2293 15523
intro 15524
dne 15525
mp 538 2293 15526
mp 544 2293 2293
intro 15528
intro 15529
mp 546 2293 15530
intro 15531
dne 15532
+ 590 17
= 15534 15142
imp 15535 89
all 15536
imp 15537 89
= 14408 17
imp 15539 89
all 15540
+ 13860 127
= 1552 15542
imp 15543 89
all 15544
imp 15545 89
* 8 13820
+ 15547 112
= 15534 15548
spec 15544 8 2293
* 18 13855
+ 15551 127
= 2852 15552
* 5 13820
+ 15554 112
subst 10748 590 15555 2293 10857
* 17 13855
+ 15557 127
+ 15558 1
= 15559 15552
* 13855 5
= 1 15561
refl 14408
law 15563
subst 15562 14408 17 2293 15564
subst 3916 17 14408 15565 3918
+ 15558 15561
= 15567 1
* 1 8001
+ 8520 112
+ 8002 15570
+ 5 15571
+ 8553 15572
+ 15569 15573
+ 1 15574
= 1 15552
= 15552 1
+ 8002 8520
+ 5 15578
+ 8553 15579
+ 15569 15580
+ 1 15581
+ 15582 112
+ 8023 6805
+ 17 15584
+ 8555 15585
+ 9285 15586
+ 5 15587
+ 15588 127
= 15589 1
+ 15581 112
+ 1 15591
+ 15587 127
+ 5 15593
= 15594 8
= 15593 1
+ 15580 112
+ 15569 15597
+ 15586 127
+ 9285 15599
+ 9285 1
= 15600 15601
= 15599 1
+ 15579 112
+ 8553 15604
+ 15585 127
+ 8555 15606
+ 8555 1
= 15607 15608
= 15606 1
+ 15578 112
+ 5 15611
+ 15584 127
+ 17 15613
= 15614 25
+ 15584 1
+ 6805 1
+ 8023 15617
= 15616 15618
+ 8160 5
+ 15620 1
+ 8160 8
= 15621 15622
all 15623
spec 23 8002 2293
spec 15624 8520 15625
spec 15619 112 15626
refl 15612
law 15628
subst 15615 15611 15571 15627 15629
+ 15585 1
+ 17 15616
= 15631 15632
+ 112 8
= 159 15634
all 15635
spec 23 5 2293
spec 15636 15578 15637
spec 15633 112 15638
subst 15610 15612 15572 15630 15639
refl 15605
law 15641
subst 15609 15604 15572 15640 15642
+ 15586 1
+ 8555 15631
= 15644 15645
+ 8701 5
+ 15647 1
+ 8701 8
= 15648 15649
all 15650
spec 23 8553 2293
spec 15651 15579 15652
spec 15646 112 15653
subst 15603 15605 15573 15643 15654
refl 15598
law 15656
subst 15602 15597 15573 15655 15657
+ 15587 1
+ 9285 15644
= 15659 15660
+ 9292 5
+ 15662 1
+ 9292 8
= 15663 15664
all 15665
spec 23 15569 2293
spec 15666 15580 15667
spec 15661 112 15668
subst 15596 15598 15574 15658 15669
refl 15592
law 15671
subst 15595 15591 15574 15670 15672
+ 15588 1
+ 5 15659
= 15674 15675
spec 23 1 2293
spec 22 15581 15677
spec 15676 112 15678
subst 15590 15592 15575 15673 15679
= 15552 11041
= 15551 1
+ 8001 446
+ 51 15683
* 13 15684
+ 5 17
+ 7993 590
+ 51 15687
* 15686 15688
= 15689 1
+ 15569 8553
+ 1 15691
+ 15692 15579
+ 9285 8555
+ 5 15694
+ 15695 15585
= 15696 1
+ 15691 15579
+ 1 15698
+ 15694 15585
+ 5 15700
= 15701 8
+ 15694 1
+ 9285 15608
= 15703 15704
spec 15666 8553 15667
spec 15705 15579 15706
refl 15699
law 15708
subst 15702 15698 15581 15707 15709
+ 15695 1
+ 5 15703
= 15711 15712
spec 22 15691 15677
spec 15713 15579 15714
subst 15697 15699 15582 15710 15715
* 1 15684
* 5 15684
+ 15717 15718
* 5 15688
* 17 15688
+ 15720 15721
= 15722 1
+ 15692 15718
+ 15695 15721
= 15725 15711
= 15721 1
* 5 15683
+ 5438 15728
* 17 51
* 17 15687
+ 15730 15731
= 15732 1
+ 5 15728
+ 17 15731
= 15735 25
+ 7993 1
* 17 15737
+ 8023 70
= 15738 15739
spec 9234 8001 9235
spec 15740 446 15741
refl 15734
law 15743
subst 15736 15728 15578 15742 15744
+ 1 15731
= 15732 15746
spec 53 5 2293
refl 15729
law 15749
subst 15747 5438 5 15748 15750
subst 15733 15734 15579 15745 15751
* 17 313
+ 15730 70
= 15753 15754
spec 9234 51 9235
spec 15755 15683 15756
subst 15727 15729 15579 15752 15757
refl 15724
law 15759
subst 15726 15718 15579 15758 15760
+ 1 15721
= 15722 15762
= 15720 1
* 1 15683
+ 52 15765
* 5 15687
+ 5438 15767
= 15768 1
+ 1 15765
+ 5 15767
= 15771 8
* 5 15737
+ 9285 59
= 15773 15774
spec 74 1 2293
spec 73 8001 15776
spec 15775 446 15777
refl 15770
law 15779
subst 15772 15765 15691 15778 15780
+ 1 15767
= 15768 15782
refl 15766
law 15784
subst 15783 52 1 3874 15785
subst 15769 15770 15692 15781 15786
* 5 313
+ 5438 59
= 15788 15789
spec 73 51 15776
spec 15790 15683 15791
subst 15764 15766 15692 15787 15792
refl 15719
law 15794
subst 15763 15717 15692 15793 15795
subst 15723 15724 15693 15761 15796
* 15686 1
+ 59 70
= 15798 15799
spec 80 1 2293
spec 79 5 15801
spec 15800 15684 15802
subst 15690 15719 15693 15797 15803
subst 15690 15693 15582 15716 15804
* 13 13820
* 15686 13855
= 15807 15798
= 13855 1
+ 15683 51
+ 15687 51
= 15811 1
+ 8001 6540
+ 7993 313
+ 51 15737
= 15814 15815
+ 8025 8
+ 8025 1
+ 5 15818
= 15817 15819
all 15820
spec 34 8001 2293
spec 15821 51 15822
spec 15816 446 15823
+ 8001 2408
+ 7993 6436
= 15826 15737
refl 15825
law 15828
subst 15827 2408 6540 6572 15829
+ 15687 1
+ 7993 1030
= 15831 15832
+ 8025 5
+ 15834 1
= 15835 15817
all 15836
spec 23 8001 2293
spec 15837 446 15838
spec 15833 51 15839
subst 15812 15825 15813 15830 15840
subst 15812 15813 15684 15824 15841
s 15683
= 1 15811
+ 15683 0
s 15845
+ 15687 0
s 15847
= 15848 193
add0 15683
law 15850
refl 15846
law 15852
subst 15849 15845 15683 15851 15853
addS 15683 0
law 15855
subst 15812 15846 15843 15854 15856
refl 15810
law 15858
subst 15844 15810 15843 15857 15859
= 13855 193
= 13854 1
* 3370 446
* 6540 590
= 15864 1
+ 446 8001
spec 6570 8001 6571
+ 15231 8001
* 51 590
+ 15869 7993
+ 1 7993
= 15870 15871
spec 56 446 2293
refl 15868
law 15874
subst 15872 15231 446 15873 15875
= 9241 9243
spec 6895 127 6896
spec 15877 446 15878
subst 15865 15868 15866 15876 15879
subst 15865 15866 15683 15867 15880
= 13854 6860
= 638 1
spec 9694 51 9695
= 1 2408
= 2408 1
s 5307
= 6576 193
add0 127
law 15889
refl 15887
law 15891
subst 15888 5307 127 15890 15892
addS 127 0
law 15894
subst 15886 15887 636 15893 15895
refl 2360
law 15897
subst 15885 2360 636 15896 15898
subst 15883 2360 3370 15884 15899
refl 13819
law 15901
subst 15882 636 3370 15900 15902
subst 15862 15863 15683 15881 15903
refl 13820
law 15905
subst 15861 13819 15683 15904 15906
subst 15809 15843 15810 15860 15907
subst 15809 15810 15684 15842 15908
refl 15806
law 15910
subst 15808 13820 15684 15909 15911
= 15551 13860
spec 2496 1 2497
refl 15547
law 15915
subst 15913 8 13 15914 15916
subst 15682 15806 15685 15912 15917
subst 15682 15685 15582 15805 15918
refl 15548
law 15920
subst 15681 15547 15582 15919 15921
subst 15577 15583 15575 15680 15922
subst 15576 15548 15575 15923 15921
+ 15572 15692
+ 6805 127
+ 8023 15926
+ 17 15927
+ 15928 15695
= 15929 1
+ 8553 15571
+ 15569 15931
+ 1 15932
+ 5 15933
+ 8555 15927
+ 9285 15935
+ 5 15936
+ 17 15937
= 15938 1
+ 5 15932
+ 1 15940
+ 17 15936
+ 5 15942
= 15943 8
= 15942 1
+ 5 15931
+ 15569 15946
+ 17 15935
+ 9285 15948
= 15949 15601
+ 17 15608
+ 8555 25
= 15951 15952
+ 5 113
= 15634 15954
all 15955
spec 34 5 2293
spec 15956 8553 15957
spec 15953 15571 15958
refl 15947
law 15960
subst 15950 15946 15573 15959 15961
+ 17 15601
+ 9285 25
= 15963 15964
spec 15956 15569 15957
spec 15965 15931 15966
subst 15945 15947 15574 15962 15967
refl 15941
law 15969
subst 15944 15940 15574 15968 15970
spec 15956 1 15957
spec 32 15932 15972
subst 15939 15941 15575 15971 15973
+ 15571 15692
+ 5 15975
+ 15927 15695
+ 17 15977
= 15978 25
= 15977 1
+ 8553 15570
+ 15569 15981
+ 1 15982
+ 8002 15983
+ 8555 15926
+ 9285 15985
+ 5 15986
+ 8023 15987
= 15988 1
+ 8002 15982
+ 1 15990
+ 8023 15986
+ 5 15992
= 15993 8
= 15992 1
+ 8002 15981
+ 15569 15996
+ 8023 15985
+ 9285 15998
= 15999 15601
+ 8023 15608
+ 8023 1
+ 8555 16002
= 16001 16003
+ 8160 1
+ 5 16005
= 15622 16006
all 16007
spec 34 8002 2293
spec 16008 8553 16009
spec 16004 15570 16010
refl 15997
law 16012
subst 16000 15996 15931 16011 16013
+ 8023 15601
+ 9285 16002
= 16015 16016
spec 16008 15569 16009
spec 16017 15981 16018
subst 15995 15997 15932 16014 16019
refl 15991
law 16021
subst 15994 15990 15932 16020 16022
+ 8023 8
+ 5 16002
= 16024 16025
spec 16008 1 16009
spec 16026 15982 16027
subst 15989 15991 15933 16023 16028
+ 15570 15692
+ 8002 16030
+ 15926 15695
+ 8023 16032
= 16033 16002
= 16032 1
+ 8553 112
+ 15569 16036
+ 1 16037
+ 8520 16038
+ 8555 127
+ 9285 16040
+ 5 16041
+ 6805 16042
= 16043 1
+ 8520 16037
+ 1 16045
+ 6805 16041
+ 5 16047
= 16048 8
= 16047 1
+ 8520 16036
+ 15569 16051
+ 6805 16040
+ 9285 16053
= 16054 15601
+ 6805 15608
+ 8555 15617
= 16056 16057
+ 6925 8
+ 5 6941
= 16059 16060
all 16061
spec 34 8520 2293
spec 16062 8553 16063
spec 16058 112 16064
refl 16052
law 16066
subst 16055 16051 15981 16065 16067
+ 6805 15601
+ 9285 15617
= 16069 16070
spec 16062 15569 16063
spec 16071 16036 16072
subst 16050 16052 15982 16068 16073
refl 16046
law 16075
subst 16049 16045 15982 16074 16076
+ 6805 8
+ 5 15617
= 16078 16079
spec 16062 1 16063
spec 16080 16037 16081
subst 16044 16046 15983 16077 16082
+ 112 15692
+ 8520 16084
+ 127 15695
+ 6805 16086
= 16087 15617
= 16086 1
+ 112 15691
+ 1 16090
+ 127 15694
+ 5 16092
= 16093 8
= 16092 1
+ 112 8553
+ 15569 16096
+ 127 8555
+ 9285 16098
= 16099 15601
= 128 11041
spec 15 112 2293
spec 16101 8553 16102
refl 16097
law 16104
subst 16100 16096 16036 16103 16105
+ 127 15601
+ 9285 128
= 16107 16108
+ 446 8
+ 5 2516
= 16110 16111
all 16112
spec 34 112 2293
spec 16113 15569 16114
spec 16109 8553 16115
subst 16095 16097 16037 16106 16116
refl 16091
law 16118
subst 16094 16090 16037 16117 16119
+ 5 128
= 6969 16121
spec 16113 1 16114
spec 16122 15691 16123
subst 16089 16091 16038 16120 16124
refl 16085
law 16126
subst 16088 16084 16038 16125 16127
+ 15926 1
+ 6805 128
= 16129 16130
+ 6925 5
+ 16132 1
= 16133 16059
all 16134
spec 23 8520 2293
spec 16135 112 16136
spec 16131 15692 16137
subst 16035 16085 16039 16128 16138
subst 16035 16039 15983 16083 16139
refl 16031
law 16141
subst 16034 16030 15983 16140 16142
+ 15927 1
+ 8023 16129
= 16144 16145
spec 15624 15570 15625
spec 16146 15692 16147
subst 15980 16031 15984 16143 16148
subst 15980 15984 15933 16029 16149
refl 15976
law 16151
subst 15979 15975 15933 16150 16152
+ 15928 1
+ 17 16144
= 16154 16155
spec 15636 15571 15637
spec 16156 15692 16157
subst 15930 15976 15934 16153 16158
subst 15930 15934 15575 15974 16159
+ 15572 14408
+ 15928 15561
= 16162 16154
= 15561 1
* 15684 1
* 15688 5
= 16166 1
* 15683 1
+ 55 16168
* 15687 5
+ 244 16170
= 16171 1
+ 1 16168
+ 5 16170
= 16174 8
= 16170 1
* 8001 1
+ 16177 8562
* 7993 5
+ 16179 8564
= 16180 1
+ 15569 8562
+ 9285 8564
= 16183 15601
refl 16182
law 16185
subst 16184 8562 8553 8568 16186
= 16180 9250
= 16179 1
* 127 8553
* 446 8555
= 16191 1
* 8604 446
* 8520 1
* 5 8562
= 16194 16195
spec 85 127 8559
spec 16196 446 16197
* 8503 446
* 8484 590
= 16200 6860
= 8562 8553
spec 66 127 2293
spec 16202 1 16203
refl 16199
law 16205
subst 16201 8503 8604 16204 16206
= 1 16200
spec 8952 1 8953
spec 8487 446 16209
subst 16208 16199 16190 16210 16206
subst 16192 16199 16193 16207 16211
subst 16192 16193 15569 16198 16212
* 127 8562
* 446 8564
= 16215 8562
refl 16214
law 16217
subst 16216 8562 8553 8568 16218
spec 9459 1 9460
subst 16189 16214 16190 16219 16220
subst 16189 16190 15569 16213 16221
refl 16178
law 16223
subst 16188 16177 15569 16222 16224
subst 16181 16182 15691 16187 16225
* 15687 1
+ 9457 6859
= 16227 16228
* 15834 1
+ 9483 59
= 16230 16231
all 16232
spec 80 8001 2293
spec 16233 446 16234
spec 16229 1 16235
subst 16176 16178 15691 16226 16236
refl 16173
law 16238
subst 16175 16168 15691 16237 16239
+ 1 16170
= 16171 16241
refl 16169
law 16243
subst 16242 55 1 3876 16244
subst 16172 16173 15692 16240 16245
* 15688 1
+ 55 16227
= 16247 16248
spec 6895 15683 6896
spec 16249 1 16250
subst 16167 16169 15692 16246 16251
= 15561 64
subst 16253 13820 15684 15909 15564
subst 16164 16165 15692 16252 16254
refl 16161
law 16256
subst 16163 14408 15692 16255 16257
+ 1 15561
= 15567 16259
= 15558 1
= 15558 11041
= 15557 1
= 15557 70
refl 15554
law 16265
subst 16264 13820 15684 15909 16266
subst 16263 15718 15579 15758 16267
refl 15555
law 16269
subst 16262 15554 15579 16268 16270
subst 16261 15604 15572 15640 16271
+ 15555 14408
refl 16273
law 16274
subst 16260 15555 15572 16272 16275
subst 15568 16161 15925 16258 16276
subst 15568 15925 15575 16160 16277
subst 15568 15575 15548 15924 16278
subst 15560 14408 17 15566 16279
subst 15553 15555 590 15556 16280
mp 15549 15550 16281
intro 16282
mp 15546 2293 16283
intro 16284
gen 16285
mp 15541 2293 16286
intro 16287
dne 16288
mp 15538 2293 16289
intro 16290
gen 16291
mp 543 15533 16292
intro 16293
dne 16294
mp 557 15527 16295
intro 16296
intro 16297
intro 16298
gen 16299
gen 16300
gen 16301
gen 16302
gen 16303
mp 567 15520 16304
intro 16305
+ 10741 17
* 741 16307
+ 112 16308
= 16309 1
* 1 8763
* 112 112
* 17 16312
* 1 16313
+ 17 8763
+ 5 16315
+ 16314 16316
+ 16311 16317
+ 7989 16318
+ 64 16319
* 5 16307
+ 16321 112
* 16322 636
+ 16323 17
= 1 16324
= 16324 1
+ 16314 16315
+ 16311 16327
+ 7989 16328
+ 64 16329
+ 16330 5
* 112 127
* 5 16332
* 127 127
* 112 16334
* 5 16335
+ 112 16332
+ 16336 16337
+ 16333 16338
+ 8036 16339
+ 8700 16340
+ 16341 17
= 16342 1
+ 16329 5
+ 64 16344
+ 16340 17
+ 8700 16346
= 16347 8787
= 16346 1
+ 16328 5
+ 7989 16350
+ 16339 17
+ 8036 16352
= 16353 8065
= 16352 1
+ 16327 5
+ 16311 16356
+ 16338 17
+ 16333 16358
+ 16333 1
= 16359 16360
= 16358 1
+ 16315 5
+ 16314 16363
+ 16337 17
+ 16336 16365
+ 16336 1
= 16366 16367
= 16365 1
+ 5 8763
+ 17 16370
+ 112 25
+ 17 113
= 16372 16373
all 16122
spec 34 17 2293
spec 16375 5 16376
spec 16374 8763 16377
+ 17 8764
+ 16332 17
+ 112 16380
= 16381 113
+ 16332 1
+ 1 16332
= 16383 16384
spec 15 8763 2293
spec 16385 5 16386
refl 16379
law 16388
subst 16382 8764 16370 16387 16389
+ 16337 1
+ 112 16383
= 16391 16392
spec 6971 8763 6972
spec 16393 5 16394
subst 16369 16379 16371 16390 16395
subst 16369 16371 16316 16378 16396
refl 16364
law 16398
subst 16368 16363 16316 16397 16399
+ 16338 1
+ 16336 16391
= 16401 16402
* 446 446
* 127 16404
* 17 16405
+ 16406 5
+ 16407 1
+ 16406 8
= 16408 16409
all 16410
spec 23 16314 2293
spec 16411 16315 16412
spec 16403 5 16413
subst 16362 16364 16317 16400 16414
refl 16357
law 16416
subst 16361 16356 16317 16415 16417
+ 16339 1
+ 16333 16401
= 16419 16420
* 17 8001
+ 16422 5
+ 16423 1
+ 16422 8
= 16424 16425
all 16426
spec 23 16311 2293
spec 16427 16327 16428
spec 16421 5 16429
subst 16355 16357 16318 16418 16430
refl 16351
law 16432
subst 16354 16350 16318 16431 16433
+ 16340 1
+ 8036 16419
= 16435 16436
spec 8441 16328 8442
spec 16437 5 16438
subst 16349 16351 16319 16434 16439
refl 16345
law 16441
subst 16348 16344 16319 16440 16442
+ 16341 1
+ 8700 16435
= 16444 16445
spec 9714 16329 9715
spec 16446 5 16447
subst 16343 16345 16320 16443 16448
= 16324 42
= 16323 1
+ 16311 17
+ 64 16452
* 16453 2043
+ 16333 112
+ 8700 16455
* 16456 3370
= 16457 1
+ 64 7989
+ 16459 16328
+ 8700 8036
+ 16461 1
+ 8700 8065
= 16462 16463
spec 9714 7989 9715
spec 16464 16328 16465
* 64 2043
* 16452 2043
+ 16467 16468
* 8700 3370
* 16455 3370
+ 16470 16471
= 16472 1
+ 16459 16468
+ 16461 16471
= 16475 16462
= 16471 1
+ 16311 16314
+ 16478 16315
+ 16333 16336
+ 16480 1
+ 16333 16367
= 16481 16482
spec 16427 16314 16428
spec 16483 16315 16484
* 16311 2043
* 17 2043
+ 16486 16487
* 16333 3370
* 112 3370
+ 16489 16490
= 16491 1
+ 16478 16487
+ 16480 16490
= 16494 16481
= 16490 1
+ 15730 8763
* 112 51
+ 16498 16332
= 16499 16384
spec 53 17 2293
refl 16497
law 16502
subst 16500 15730 17 16501 16503
* 112 313
+ 16498 335
= 16505 16506
* 127 8
* 127 5
+ 16509 8503
= 16508 16510
all 16511
spec 74 17 2293
spec 16512 51 16513
spec 16507 112 16514
subst 16496 16497 16315 16504 16515
refl 16493
law 16517
subst 16495 16487 16315 16516 16518
+ 1 16490
= 16491 16520
= 16489 1
* 16311 51
* 16311 112
+ 16523 16524
* 16333 51
* 16333 127
+ 16526 16527
= 16528 1
+ 16311 16524
+ 16333 16527
= 16531 16360
= 16527 1
* 8763 112
* 1 16534
* 16332 127
* 5 16536
= 16537 59
* 16332 1
* 112 8503
= 16539 16540
* 16509 1
* 127 59
= 16542 16543
all 16544
spec 86 17 2293
spec 16545 112 16546
spec 16541 112 16547
refl 16535
law 16549
subst 16538 16534 16313 16548 16550
* 16333 1
* 5 16539
= 16552 16553
spec 85 8763 8559
spec 16554 112 16555
subst 16533 16535 16314 16551 16556
refl 16530
law 16558
subst 16532 16524 16314 16557 16559
+ 1 16527
= 16528 16561
spec 53 16311 2293
refl 16525
law 16564
subst 16562 16523 16311 16563 16565
subst 16529 16530 16478 16560 16566
* 16333 313
+ 16526 16552
= 16568 16569
* 16422 8
* 16422 5
* 16422 1
+ 16572 16573
= 16571 16574
all 16575
spec 74 16311 2293
spec 16576 51 16577
spec 16570 112 16578
subst 16522 16525 16478 16567 16579
refl 16488
law 16581
subst 16521 16486 16478 16580 16582
subst 16492 16493 16479 16519 16583
* 16455 1
+ 16552 335
= 16585 16586
* 16423 1
+ 16573 59
= 16588 16589
all 16590
spec 80 16311 2293
spec 16591 17 16592
spec 16587 2043 16593
subst 16477 16488 16479 16584 16594
subst 16477 16479 16328 16485 16595
refl 16474
law 16597
subst 16476 16468 16328 16596 16598
+ 1 16471
= 16472 16600
= 16470 1
* 64 51
+ 16603 8706
* 8700 51
+ 16605 8709
= 16606 1
+ 64 8706
+ 8700 8709
= 16609 8787
refl 16608
law 16611
subst 16610 8706 7989 8755 16612
+ 1 8709
= 16606 16614
spec 53 64 2293
refl 16604
law 16617
subst 16615 16603 64 16616 16618
subst 16607 16608 16459 16613 16619
* 8700 313
+ 16605 8751
= 16621 16622
spec 9674 51 9675
spec 16623 112 16624
subst 16602 16604 16459 16620 16625
refl 16469
law 16627
subst 16601 16467 16459 16626 16628
subst 16473 16474 16460 16599 16629
* 16456 1
+ 8751 16585
= 16631 16632
spec 8769 16452 8770
spec 16633 2043 16634
subst 16458 16469 16460 16630 16635
subst 16458 16460 16330 16466 16636
* 16453 380
* 16456 636
= 16639 16631
= 636 1
spec 16101 51 16102
= 1 2360
= 2360 1
s 5250
= 15887 193
add0 112
law 16647
refl 16645
law 16649
subst 16646 5250 112 16648 16650
addS 112 0
law 16652
subst 16644 16645 380 16651 16653
refl 2314
law 16655
subst 16643 2314 380 16654 16656
subst 16641 2314 2043 16642 16657
refl 16638
law 16659
subst 16640 380 2043 16658 16660
* 1 636
= 16323 16662
= 16322 1
+ 64 16311
+ 16665 17
+ 8700 16333
+ 16667 1
+ 8700 16360
= 16668 16669
spec 9714 16311 9715
spec 16670 17 16671
= 16322 2852
= 16321 1
* 1 16370
* 5 25
+ 8700 59
= 16676 16677
spec 73 5 15776
spec 16678 8763 16679
= 16321 59
= 16307 1
= 16307 42
= 8503 8604
spec 66 112 2293
spec 16684 17 16685
refl 523
law 16687
subst 16683 430 8763 16686 16688
subst 16682 8764 16370 16387 16689
refl 526
law 16691
subst 16681 523 16370 16690 16692
subst 16674 16675 16665 16680 16693
refl 527
law 16695
subst 16673 526 16665 16694 16696
subst 16664 16666 16453 16672 16697
refl 528
law 16699
subst 16663 527 16453 16698 16700
subst 16451 16638 16454 16661 16701
subst 16451 16454 16330 16637 16702
refl 529
law 16704
subst 16450 528 16330 16703 16705
subst 16326 16331 16320 16449 16706
subst 16325 529 16320 16707 16705
+ 16314 16370
+ 16311 16709
+ 7989 16710
+ 64 16711
+ 17 16712
+ 17 16332
+ 16336 16714
+ 16333 16715
+ 8036 16716
+ 8700 16717
+ 112 16718
= 16719 1
+ 17 16711
+ 64 16721
+ 112 16717
+ 8700 16723
= 16724 8787
= 16723 1
+ 17 16710
+ 7989 16727
+ 112 16716
+ 8036 16729
= 16730 8065
= 16729 1
+ 17 16709
+ 16311 16733
+ 112 16715
+ 16333 16735
= 16736 16360
= 16735 1
+ 16314 16371
+ 112 16714
+ 16336 16740
= 16741 16367
refl 16739
law 16743
subst 16742 16371 16316 16378 16744
+ 112 16367
+ 16336 113
= 16746 16747
spec 16375 16314 16376
spec 16748 16370 16749
subst 16738 16739 16317 16745 16750
refl 16734
law 16752
subst 16737 16733 16317 16751 16753
+ 112 16360
+ 16333 113
= 16755 16756
spec 16375 16311 16376
spec 16757 16709 16758
subst 16732 16734 16318 16754 16759
refl 16728
law 16761
subst 16731 16727 16318 16760 16762
+ 112 8065
+ 8036 113
= 16764 16765
spec 16375 7989 16376
spec 16766 16710 16767
subst 16726 16728 16319 16763 16768
refl 16722
law 16770
subst 16725 16721 16319 16769 16771
+ 112 8787
+ 8700 113
= 16773 16774
spec 16375 64 16376
spec 16775 16711 16776
subst 16720 16722 16320 16772 16777
= 16309 113
= 16308 1
+ 1 6915
+ 51 16781
* 16782 16370
+ 5 7999
+ 51 16784
* 16785 16714
= 16786 1
+ 7989 16478
+ 64 16788
+ 16370 16789
+ 8036 16480
+ 8700 16791
+ 16714 16792
= 16793 1
+ 16314 8763
+ 16311 16795
+ 7989 16796
+ 64 16797
+ 5 16798
+ 16336 16332
+ 16333 16800
+ 8036 16801
+ 8700 16802
+ 17 16803
= 16804 1
+ 5 16797
+ 64 16806
+ 17 16802
+ 8700 16808
= 16809 8787
= 16808 1
+ 5 16796
+ 7989 16812
+ 17 16801
+ 8036 16814
= 16815 8065
= 16814 1
+ 5 16795
+ 16311 16818
+ 17 16800
+ 16333 16820
= 16821 16360
+ 17 16367
+ 16336 25
= 16823 16824
spec 15956 16314 15957
spec 16825 8763 16826
refl 16819
law 16828
subst 16822 16818 16709 16827 16829
+ 17 16360
+ 16333 25
= 16831 16832
spec 15956 16311 15957
spec 16833 16795 16834
subst 16817 16819 16710 16830 16835
refl 16813
law 16837
subst 16816 16812 16710 16836 16838
+ 17 8065
+ 8036 25
= 16840 16841
spec 15956 7989 15957
spec 16842 16796 16843
subst 16811 16813 16711 16839 16844
refl 16807
law 16846
subst 16810 16806 16711 16845 16847
+ 17 8787
+ 8700 25
= 16849 16850
spec 15956 64 15957
spec 16851 16797 16852
subst 16805 16807 16712 16848 16853
+ 8763 16789
+ 5 16855
+ 16332 16792
+ 17 16857
= 16858 25
= 16857 1
+ 8763 16788
+ 64 16861
+ 16332 16791
+ 8700 16863
= 16864 8787
= 16863 1
+ 8763 16478
+ 7989 16867
+ 16332 16480
+ 8036 16869
= 16870 8065
= 16869 1
+ 8763 16314
+ 16311 16873
+ 16332 16336
+ 16333 16875
= 16876 16360
spec 16385 16314 16386
refl 16874
law 16879
subst 16877 16873 16795 16878 16880
+ 16332 16360
+ 16333 16383
= 16882 16883
+ 8001 8
+ 8001 1
+ 5 16886
= 16885 16887
all 16888
spec 34 8763 2293
spec 16889 16311 16890
spec 16884 16314 16891
subst 16872 16874 16796 16881 16892
refl 16868
law 16894
subst 16871 16867 16796 16893 16895
+ 16332 8065
+ 8036 16383
= 16897 16898
spec 16889 7989 16890
spec 16899 16478 16900
subst 16866 16868 16797 16896 16901
refl 16862
law 16903
subst 16865 16861 16797 16902 16904
+ 16332 8787
+ 8700 16383
= 16906 16907
spec 16889 64 16890
spec 16908 16788 16909
subst 16860 16862 16798 16905 16910
refl 16856
law 16912
subst 16859 16855 16798 16911 16913
+ 16714 1
+ 17 16383
= 16915 16916
spec 15636 8763 15637
spec 16917 16789 16918
subst 16794 16856 16799 16914 16919
subst 16794 16799 16712 16854 16920
* 51 16370
* 16781 16370
+ 16922 16923
* 51 16714
* 16784 16714
+ 16925 16926
= 16927 1
+ 16370 16923
+ 16714 16926
= 16930 16915
= 16926 1
+ 7989 16314
+ 16665 16933
+ 8036 16336
+ 16667 16935
= 16936 1
+ 16311 16933
+ 64 16938
+ 16333 16935
+ 8700 16940
= 16941 8787
+ 16333 8065
+ 8036 16360
= 16943 16944
+ 16422 1
+ 5 16946
= 16425 16947
all 16948
spec 34 16311 2293
spec 16949 7989 16950
spec 16945 16314 16951
refl 16939
law 16953
subst 16942 16938 16788 16952 16954
spec 16670 16933 16671
subst 16937 16939 16789 16955 16956
* 6915 16370
+ 16675 16958
* 5 16714
* 7999 16714
+ 16960 16961
= 16962 1
+ 16665 16958
+ 16667 16961
= 16965 16668
= 16961 1
* 6915 5
* 6915 8763
+ 16968 16969
* 7999 17
* 7999 16332
+ 16971 16972
= 16973 1
+ 7989 16969
+ 8036 16972
= 16976 8065
= 16972 1
* 112 8763
* 1 16979
* 127 16332
* 5 16981
= 16982 59
= 16981 1
* 430 112
* 10741 127
= 16986 8604
refl 16985
law 16988
subst 16987 430 8763 16686 16989
= 1 16986
* 10741 1
* 127 335
= 16992 16993
spec 8488 17 8489
spec 16994 112 16995
subst 16991 16985 16979 16996 16989
subst 16984 16985 16534 16990 16997
subst 16984 16534 16313 16548 16998
refl 16980
law 17000
subst 16983 16979 16313 16999 17001
* 7999 1
* 5 8503
= 17003 17004
spec 85 112 8559
spec 17005 8763 17006
subst 16978 16980 16314 17002 17007
refl 16975
law 17009
subst 16977 16969 16314 17008 17010
+ 1 16972
= 16973 17012
= 16971 1
* 1 148
* 5 146
= 17016 59
spec 16684 5 16685
refl 17015
law 17019
subst 17017 148 7988 17018 17020
spec 17005 5 17006
subst 17014 17015 7989 17021 17022
refl 16970
law 17024
subst 17013 16968 7989 17023 17025
subst 16974 16975 16933 17011 17026
* 7999 25
+ 16971 17003
= 17028 17029
* 6804 8
* 6804 5
* 6804 1
+ 17032 17033
= 17031 17034
all 17035
spec 74 6915 2293
spec 17036 5 17037
spec 17030 8763 17038
subst 16967 16970 16933 17027 17039
refl 16964
law 17041
subst 16966 16958 16933 17040 17042
+ 1 16961
= 16962 17044
refl 16959
law 17046
subst 17045 16675 16665 16680 17047
subst 16963 16964 16934 17043 17048
* 16784 1
+ 59 17003
= 17050 17051
spec 79 6915 15801
spec 17052 16370 17053
subst 16932 16959 16934 17049 17054
subst 16932 16934 16789 16957 17055
refl 16929
law 17057
subst 16931 16923 16789 17056 17058
+ 1 16926
= 16927 17060
= 16925 1
* 51 8763
+ 244 17063
* 51 16332
+ 6817 17065
= 17066 1
+ 5 17063
+ 17 17065
= 17069 25
spec 56 8763 2293
refl 17068
law 17072
subst 17070 17063 8763 17071 17073
+ 1 17065
= 17066 17075
refl 17064
law 17077
subst 17076 244 5 8858 17078
subst 17067 17068 16370 17074 17079
* 51 25
+ 6817 55
= 17081 17082
spec 8681 5 8682
spec 17083 8763 17084
subst 17062 17064 16370 17080 17085
refl 16924
law 17087
subst 17061 16922 16370 17086 17088
subst 16928 16929 16790 17059 17089
* 16785 1
+ 55 17050
= 17091 17092
spec 6895 16781 6896
spec 17093 16370 17094
subst 16787 16924 16790 17090 17095
subst 16787 16790 16712 16921 17096
* 16782 523
* 16785 16307
= 17099 17091
refl 17098
law 17101
subst 17100 523 16370 16690 17102
* 1 16307
= 16308 17104
= 741 1
+ 16781 51
+ 16784 51
= 17108 1
+ 51 6915
+ 1 17110
+ 5 313
= 17112 6467
spec 34 1 2293
spec 33 51 17114
spec 17113 6915 17115
+ 6915 51
+ 1 17117
+ 7999 51
+ 5 17119
= 17120 8
+ 7999 1
+ 1 7999
= 17122 17123
spec 15 6915 2293
spec 17124 51 17125
refl 17118
law 17127
subst 17121 17117 17110 17126 17128
+ 16784 1
+ 5 17122
= 17130 17131
spec 22 6915 15677
spec 17132 51 17133
subst 17109 17118 17111 17129 17134
subst 17109 17111 16782 17116 17135
s 16781
= 1 17108
+ 16781 0
s 17139
+ 16784 0
s 17141
= 17142 193
add0 16781
law 17144
refl 17140
law 17146
subst 17143 17139 16781 17145 17147
addS 16781 0
law 17149
subst 17109 17140 17137 17148 17150
refl 17107
law 17152
subst 17138 17107 17137 17151 17153
= 741 193
= 643 1
* 2043 1
* 3370 5
= 17158 1
+ 55 335
+ 244 16509
= 17161 1
+ 1 335
+ 5 16509
= 17164 8
spec 16684 1 16685
refl 17163
law 17167
subst 17165 335 6915 17166 17168
+ 1 16509
= 17161 17170
refl 17160
law 17172
subst 17171 55 1 3876 17173
subst 17162 17163 16781 17169 17174
* 3370 1
+ 55 8503
= 17176 17177
spec 6895 112 6896
spec 17178 1 17179
subst 17159 17160 16781 17175 17180
= 643 64
refl 385
law 17183
subst 17182 380 2043 16658 17184
subst 17156 17157 16781 17181 17185
refl 522
law 17187
subst 17155 385 16781 17186 17188
subst 17106 17137 17107 17154 17189
subst 17106 17107 16782 17136 17190
refl 524
law 17192
subst 17105 522 16782 17191 17193
subst 16780 17098 16783 17103 17194
subst 16780 16783 16712 17097 17195
refl 525
law 17197
subst 16779 524 16712 17196 17198
subst 16310 16713 16320 16778 17199
subst 16310 16320 529 16708 17200
gen 17201
gen 17202
gen 17203
gen 17204
mp 534 16306 17205
intro 17206
imp 501 15114
all 17208
imp 17209 89
all 17210
imp 17211 89
imp 204 17212
all 17213
spec 17213 1 2293
spec 92 1 2293
mp 92 17215 17216
intro 17217
imp 384 15114
all 17219
imp 17220 89
all 17221
imp 17222 89
imp 234 17223
imp 17213 17224
all 17225
imp 1985 512
all 17227
imp 17228 89
all 17229
imp 17230 89
imp 97 17231
ind 17213
* 6 112
s 17234
* 17235 1
* 264 0
s 17237
= 17236 17238
imp 17239 89
all 17240
imp 17241 89
imp 1985 17242
all 17243
spec 17229 0 2293
spec 181 1 2293
imp 97 186
imp 262 17247
all 10065
spec 125 193 2293
spec 17249 0 17250
spec 17248 1 17251
mp 1985 17252 2293
spec 97 1 2293
mp 97 17253 17254
mp 180 17246 17255
intro 17256
dne 17257
intro 17258
gen 17259
mp 17244 17245 17260
intro 17261
intro 17262
mp 17232 17233 17263
spec 14367 5 14368
mp 102 17265 14370
mp 234 17266 2293
mp 204 2293 17267
* 13855 17
s 17269
= 15124 17270
imp 17271 89
all 17272
imp 17273 89
imp 5033 17274
all 17275
imp 17276 89
all 17277
imp 17278 89
* 462 5
= 17280 15315
imp 17281 89
all 17282
imp 17283 89
imp 17284 89
all 17285
* 592 5
= 17287 15326
imp 17288 89
all 17289
imp 17290 89
imp 17291 89
all 17292
imp 17293 89
imp 2166 17294
imp 4811 17295
imp 13853 17296
imp 13846 17297
imp 13424 13903
imp 326 17299
all 17300
* 760 5
s 15351
= 17302 17303
imp 17304 89
all 17305
imp 17306 89
imp 17307 89
all 17308
imp 17309 89
imp 234 17310
imp 2514 17311
imp 17301 17312
imp 13899 17313
all 17314
= 313 597
imp 17316 89
all 17317
imp 17318 89
= 59 765
imp 17320 89
all 17321
imp 17322 89
imp 445 17323
imp 326 17324
all 17325
* 793 5
* 13152 1
s 17328
= 17327 17329
imp 17330 89
all 17331
imp 17332 89
imp 17333 89
all 17334
imp 17335 89
imp 234 17336
imp 457 17337
imp 17326 17338
imp 17319 17339
all 17340
all 17341
spec 478 112 2293
spec 17342 17 17343
spec 17315 17 17344
spec 17298 5 17345
mp 441 17346 2293
mp 453 17347 2293
spec 92 17 2293
mp 4755 17348 17349
mp 815 17350 2293
= 7 638
imp 17352 89
all 17353
imp 17354 89
* 15456 17
s 17356
= 15488 17357
imp 17358 89
all 17359
imp 17360 89
imp 17355 17361
all 17362
imp 17363 89
all 17364
imp 17365 89
= 7 848
imp 17367 89
all 17368
imp 17369 89
* 14120 1
* 14151 17
s 17372
= 17371 17373
imp 17374 89
all 17375
imp 17376 89
imp 17370 17377
all 17378
imp 17379 89
all 17380
imp 17381 89
* 127 17357
+ 17383 17
* 15456 17384
s 17385
= 15488 17386
imp 17387 89
all 17388
imp 17389 89
imp 17355 17390
all 17391
* 17 15315
+ 17393 1
spec 17380 17394 2293
* 793 1
= 17396 5
imp 17397 89
all 17398
imp 17399 89
s 15561
* 15173 17401
* 112 17401
+ 17403 5
* 13855 17404
s 17405
= 1 17386
* 15456 1
s 17408
* 127 17409
+ 17410 1
* 15456 17411
s 17412
* 15458 17409
= 17413 17414
* 14151 1
s 17416
* 5 17417
+ 17418 1
* 14151 17419
s 17420
* 14151 5
s 17422
* 17423 17417
= 17421 17424
all 17425
spec 489 13855 2293
spec 17426 112 17427
spec 17415 5 17428
refl 17406
law 17430
subst 17407 17406 17402 17429 17431
imp 5034 89
* 15458 17357
= 15488 17434
imp 17435 89
all 17436
imp 17437 89
* 14151 446
s 17439
= 17396 17440
imp 17441 89
all 17442
imp 17443 89
* 17440 5
= 17396 17445
imp 17446 89
all 17447
imp 17448 89
imp 17444 17449
= 15408 17
imp 17451 89
all 17452
imp 17453 89
= 15408 69
imp 17455 89
all 17456
imp 17457 89
imp 17454 17458
all 17459
* 193 590
s 17461
spec 346 17462 2293
spec 17460 15173 17463
spec 17450 17401 17464
= 17371 17440
imp 17466 89
all 17467
imp 17468 89
imp 15485 17469
spec 17470 1 2293
spec 210 1 2293
spec 209 127 17472
spec 349 1 2293
spec 348 127 17474
mp 17355 17475 2293
mp 2866 17473 17476
mp 17433 17477 2293
mp 2669 17471 17478
mp 15492 17465 17479
mp 17438 2293 17480
intro 17481
* 14151 112
s 17483
* 17440 17484
= 17371 17485
imp 17486 89
all 17487
imp 17488 89
subst 2127 1 127 2293 2895
* 848 765
s 17491
* 17492 1
= 17493 5
imp 17494 89
all 17495
imp 17496 89
* 17401 15173
= 1 17434
* 15458 1
* 1 15458
= 17500 17501
spec 66 15173 2293
spec 17502 17401 17503
refl 17402
law 17505
subst 17499 17402 17498 17504 17506
* 13122 1
= 17508 17357
imp 17509 89
all 17510
imp 17511 89
= 17493 17484
imp 17513 89
all 17514
imp 17515 89
* 17484 5
= 17493 17517
imp 17518 89
all 17519
imp 17520 89
imp 17516 17521
* 1022 798
s 17523
* 17524 1
= 17525 17
imp 17526 89
all 17527
imp 17528 89
= 17525 69
imp 17530 89
all 17531
imp 17532 89
imp 17529 17533
all 17534
spec 346 13093 2293
spec 17535 17401 17536
spec 17522 15173 17537
* 13093 17
= 17539 17401
spec 17510 17 2293
mp 17540 17541 2293
intro 17542
mp 17512 17538 17543
subst 17497 17498 17402 17507 17544
subst 17489 127 1 17490 17545
mp 17438 2293 17546
intro 17547
mp 17433 17482 17548
intro 17549
dne 17550
subst 17400 17402 17406 17432 17551
intro 17552
gen 17553
mp 17392 17395 17554
intro 17555
mp 17382 2293 17556
intro 17557
gen 17558
mp 17283 2293 17559
intro 17560
dne 17561
mp 17366 2293 17562
intro 17563
gen 17564
mp 17286 17351 17565
intro 17566
dne 17567
mp 17279 2293 17568
intro 17569
gen 17570
mp 17211 17268 17571
intro 17572
dne 17573
intro 17574
intro 17575
gen 17576
mp 17226 17264 17577
mp 17214 17218 17578
intro 17579
intro 17580
gen 17581
gen 17582
mp 521 17207 17583
intro 17584
s 148
* 17 17586
+ 17587 5
* 112 17588
s 17589
= 17590 1
* 17 17
* 5 17592
* 1 17593
+ 8798 8700
+ 17594 17595
+ 51 17596
s 430
* 17598 17586
= 1 17599
= 17599 1
+ 51 8700
+ 51 8798
* 17602 17603
+ 51 8763
+ 51 7988
* 17605 17606
= 17607 1
+ 17594 8700
+ 17603 17609
* 5 16313
+ 17611 8763
+ 17606 17612
= 17613 1
+ 8798 17609
+ 51 17615
+ 7988 17612
+ 51 17617
= 17618 313
+ 17611 1
+ 7988 17620
+ 7988 1
+ 17611 17622
= 17621 17623
+ 8035 8
+ 8035 1
+ 5 17626
= 17625 17627
all 17628
spec 34 8798 2293
spec 17629 17594 17630
spec 17624 8700 17631
refl 17616
law 17633
subst 17619 17615 17596 17632 17634
+ 17606 1
+ 51 17622
= 17636 17637
spec 6469 8798 6470
spec 17638 17609 17639
subst 17614 17616 17597 17635 17640
* 51 17603
* 8700 17603
+ 17642 17643
* 51 17606
* 8763 17606
+ 17645 17646
= 17647 1
+ 17603 17643
+ 17606 17646
= 17650 17636
= 17646 1
+ 8700 17594
+ 8763 1
+ 1 8763
= 17654 17655
spec 15 8700 2293
spec 17656 17594 17657
* 8700 8798
+ 16605 17659
* 8763 51
* 8763 7988
+ 17661 17662
= 17663 1
+ 8700 17659
+ 8763 17662
= 17666 17654
= 17662 1
* 1 17592
* 5 17669
* 5 16312
* 17 17671
= 17672 1
* 64 17592
spec 8753 17592 8754
* 59 17592
* 69 16312
* 1 16312
= 17677 17678
refl 17676
law 17680
subst 17679 59 64 8801 17681
= 1 17677
spec 84 17592 8806
subst 17683 17676 17670 17684 17681
subst 17673 17676 17674 17682 17685
subst 17673 17674 17594 17675 17686
* 17 8798
* 5 17688
* 112 7988
* 17 17690
= 17691 70
= 17690 1
* 8798 17
* 7988 1
* 5 335
= 17695 17696
spec 85 17 8559
spec 17697 17 17698
* 70 17
* 148 112
= 17701 6915
spec 10185 1 10186
refl 17700
law 17704
subst 17702 70 8798 17703 17705
= 1 17701
spec 16545 1 16546
spec 8527 17 17708
subst 17707 17700 17688 17709 17705
subst 17693 17700 17694 17706 17710
subst 17693 17694 17669 17699 17711
refl 17689
law 17713
subst 17692 17688 17669 17712 17714
spec 10194 8798 10195
subst 17668 17689 17670 17715 17716
subst 17668 17670 17594 17687 17717
refl 17665
law 17719
subst 17667 17659 17594 17718 17720
+ 1 17662
= 17663 17722
spec 53 8700 2293
refl 17660
law 17725
subst 17723 16605 8700 17724 17726
subst 17664 17665 17653 17721 17727
* 8763 313
+ 17661 8766
= 17729 17730
* 16332 8
* 16332 5
+ 17733 16539
= 17732 17734
all 17735
spec 74 8700 2293
spec 17736 51 17737
spec 17731 8798 17738
subst 17652 17660 17653 17728 17739
subst 17652 17653 17609 17658 17740
refl 17649
law 17742
subst 17651 17643 17609 17741 17743
+ 1 17646
= 17647 17745
= 17645 1
* 51 51
* 51 8798
+ 17748 17749
* 51 7988
+ 17748 17751
= 17752 1
+ 51 17749
+ 51 17751
= 17755 313
spec 56 8798 2293
refl 17754
law 17758
subst 17756 17749 8798 17757 17759
+ 1 17751
= 17752 17761
spec 56 51 2293
refl 17750
law 17764
subst 17762 17748 51 17763 17765
subst 17753 17754 17603 17760 17766
* 51 313
+ 17748 55
= 17768 17769
spec 8681 51 8682
spec 17770 8798 17771
subst 17747 17750 17603 17767 17772
refl 17644
law 17774
subst 17746 17642 17603 17773 17775
subst 17648 17649 17610 17744 17776
* 17605 1
+ 55 8766
= 17778 17779
spec 6895 8700 6896
spec 17780 17603 17781
subst 17608 17644 17610 17777 17782
subst 17608 17610 17597 17641 17783
* 17602 480
* 17605 17586
= 17786 17778
= 17586 1
+ 8798 51
+ 1 7988
= 17622 17790
spec 15 8798 2293
spec 17791 51 17792
s 8798
+ 7988 51
= 1 17795
= 17795 1
+ 8798 0
s 17798
+ 7988 0
s 17800
= 17801 193
add0 8798
law 17803
refl 17799
law 17805
subst 17802 17798 8798 17804 17806
addS 8798 0
law 17808
subst 17797 17799 17794 17807 17809
refl 17789
law 17811
subst 17796 17789 17794 17810 17812
= 17586 193
refl 480
law 17815
subst 17814 70 8798 17703 17816
subst 17788 17794 17789 17813 17817
subst 17788 17789 17603 17793 17818
refl 17785
law 17820
subst 17787 480 17603 17819 17821
* 1 17586
= 17599 17823
= 17598 1
+ 8700 51
spec 17656 51 17657
s 8700
+ 8763 51
= 1 17829
= 17829 1
+ 8700 0
s 17832
+ 8763 0
s 17834
= 17835 193
add0 8700
law 17837
refl 17833
law 17839
subst 17836 17832 8700 17838 17840
addS 8700 0
law 17842
subst 17831 17833 17828 17841 17843
refl 17826
law 17845
subst 17830 17826 17828 17844 17846
= 17598 193
refl 485
law 17849
subst 17848 69 8700 10187 17850
subst 17825 17828 17826 17847 17851
subst 17825 17826 17602 17827 17852
refl 486
law 17854
subst 17824 485 17602 17853 17855
subst 17601 17785 17604 17822 17856
subst 17601 17604 17597 17784 17857
subst 17600 486 17597 17858 17855
+ 17596 51
+ 7988 8763
+ 17611 17861
+ 17862 51
= 17863 1
+ 51 17595
+ 17594 17865
+ 17611 313
+ 51 17620
= 17867 17868
* 17 16335
+ 17870 8
+ 17870 1
+ 5 17872
= 17871 17873
all 17874
spec 34 17594 2293
spec 17875 51 17876
spec 17869 17595 17877
+ 17595 51
+ 17594 17879
+ 17861 51
+ 17611 17881
= 17882 17620
= 17881 1
+ 8798 17602
+ 7988 313
= 17886 17637
spec 17629 51 17630
spec 17887 8700 17888
+ 8798 17826
+ 7988 17829
= 17891 17622
refl 17890
law 17893
subst 17892 17826 17602 17827 17894
+ 17861 1
+ 7988 17654
= 17896 17897
+ 8035 5
+ 17899 1
= 17900 17625
all 17901
spec 23 8798 2293
spec 17902 8700 17903
spec 17898 51 17904
subst 17884 17890 17885 17895 17905
subst 17884 17885 17865 17889 17906
refl 17880
law 17908
subst 17883 17879 17865 17907 17909
+ 17862 1
+ 17611 17896
= 17911 17912
+ 17870 5
+ 17914 1
= 17915 17871
all 17916
spec 23 17594 2293
spec 17917 17595 17918
spec 17913 51 17919
subst 17864 17880 17866 17910 17920
subst 17864 17866 17597 17878 17921
s 17596
= 1 17863
+ 17596 0
s 17925
+ 17862 0
s 17927
= 17928 193
add0 17596
law 17930
refl 17926
law 17932
subst 17929 17925 17596 17931 17933
addS 17596 0
law 17935
subst 17864 17926 17923 17934 17936
refl 17860
law 17938
subst 17924 17860 17923 17937 17939
= 17590 193
= 17589 1
* 1 8700
+ 17943 5
+ 1 17944
* 17 17945
* 5 8763
+ 17947 17
+ 5 17948
* 112 17949
= 17950 1
* 17 17944
+ 70 17952
* 112 17948
+ 148 17954
= 17955 1
+ 8798 17952
+ 7988 17954
= 17958 17622
= 17954 1
* 17 17943
+ 17961 69
* 112 17947
+ 17963 430
= 17964 1
+ 17594 69
+ 17611 430
= 17967 17620
refl 17966
law 17969
subst 17968 69 8700 10187 17970
+ 1 430
= 17964 17972
= 17963 1
* 17 8700
* 1 17975
* 5 16979
= 17977 59
= 16979 1
* 8700 17
spec 10194 17 10195
* 69 17
= 16985 6915
refl 17982
law 17984
subst 17983 69 8700 10187 17985
= 1 16985
* 430 1
* 112 70
= 17988 17989
spec 16545 5 16546
spec 17990 17 17991
subst 17987 17982 17975 17992 17985
subst 17979 17982 17980 17986 17993
subst 17979 17980 17593 17981 17994
refl 17976
law 17996
subst 17978 17975 17593 17995 17997
* 8798 8700
spec 17697 8700 17698
* 70 8700
* 148 8763
= 18002 16311
refl 18001
law 18004
subst 18003 70 8798 17703 18005
= 1 18002
spec 8527 8700 17708
subst 18007 18001 17961 18008 18005
subst 17974 18001 17999 18006 18009
subst 17974 17999 17976 18000 18010
subst 17974 17976 17594 17998 18011
refl 17962
law 18013
subst 17973 17961 17594 18012 18014
subst 17965 17966 17609 17971 18015
+ 17947 1
* 112 18017
+ 17963 335
= 18018 18019
spec 16512 17943 16513
spec 18020 5 18021
subst 17960 17962 17609 18016 18022
refl 17957
law 18024
subst 17959 17952 17609 18023 18025
+ 1 17954
= 17955 18027
refl 17953
law 18029
subst 18028 70 8798 17703 18030
subst 17956 17957 17615 18026 18031
spec 16512 1 16513
spec 9233 17944 18033
subst 17951 17953 17615 18032 18034
subst 17951 17615 17596 17632 18035
= 17589 335
= 17588 1
+ 17944 1
+ 17948 5
= 18040 1
+ 17943 13
+ 17947 8
+ 5 18017
= 18043 18044
* 17 16332
+ 18046 8
+ 18046 1
+ 5 18048
= 18047 18049
all 18050
spec 34 17943 2293
spec 18051 1 18052
spec 18045 5 18053
+ 17943 8
+ 17947 18
= 18056 18017
refl 18055
law 18058
subst 18057 8 13 15914 18059
+ 17948 1
+ 17947 25
= 18061 18062
+ 18046 5
+ 18064 1
= 18065 18047
all 18066
spec 23 17943 2293
spec 18067 5 18068
spec 18063 1 18069
subst 18041 18055 18042 18060 18070
subst 18041 18042 17945 18054 18071
= 17588 13
= 17587 1
* 5 17603
* 17 17606
= 18076 1
+ 5 17943
spec 2496 17943 2497
* 5 8798
+ 5438 18080
* 17 7988
+ 15730 18082
= 18083 1
+ 5 18080
+ 17 18082
= 18086 25
= 18082 1
* 64 17
spec 8753 17 8754
* 59 17
* 69 112
= 18092 6915
refl 18091
law 18094
subst 18093 59 64 8801 18095
= 1 18092
spec 84 17 8806
subst 18097 18091 18080 18098 18095
subst 18088 18091 18089 18096 18099
subst 18088 18089 17943 18090 18100
refl 18085
law 18102
subst 18087 18080 17943 18101 18103
+ 1 18082
= 18083 18105
refl 18081
law 18107
subst 18106 5438 5 15748 18108
subst 18084 18085 18078 18104 18109
spec 15755 8798 15756
subst 18077 18081 18078 18110 18111
subst 18077 18078 17944 18079 18112
= 17587 70
refl 481
law 18115
subst 18114 480 17603 17819 18116
subst 18074 18075 17944 18113 18117
refl 482
law 18119
subst 18073 481 17944 18118 18120
subst 18038 18039 17945 18072 18121
refl 483
law 18123
subst 18037 482 17945 18122 18124
subst 17942 17946 17596 18036 18125
refl 484
law 18127
subst 17941 483 17596 18126 18128
subst 17591 17923 17860 17940 18129
subst 17591 17860 17597 17922 18130
subst 17591 17597 486 17859 18131
gen 18132
gen 18133
gen 18134
mp 490 17585 18135
intro 18136
* 12484 5
* 13093 1
s 18139
= 18138 18140
imp 18141 89
all 18142
imp 18143 89
imp 18144 89
all 18145
imp 18146 89
= 58 446
imp 18148 89
all 18149
spec 13852 193 2293
spec 317 1 2293
mp 317 18151 18152
imp 710 186
imp 2638 18154
spec 17249 17 17250
spec 18155 112 18156
+ 193 5
= 18158 17
spec 499 5 2293
+ 6 17
= 18161 1
+ 51 13
+ 168 5
= 1 18164
= 18164 1
+ 51 17
+ 18167 5
= 18168 1
+ 51 18
= 18170 313
refl 6467
law 18172
subst 18171 8 13 15914 18173
+ 18167 1
+ 51 25
= 18175 18176
spec 6469 5 6470
spec 18177 1 18178
subst 18169 6467 18163 18174 18179
= 18164 13
= 168 1
= 2296 1
s 5242
= 18184 193
refl 3327
law 18186
subst 18185 2608 5 5433 18187
addS 5 0
law 18189
subst 18183 3327 6 18188 18190
subst 2495 2302 6 18191 2500
subst 18182 2302 2301 2498 18192
refl 7
law 18194
subst 18181 6 2301 18193 18195
subst 18166 6466 18163 18180 18196
subst 18165 7 18163 18197 18195
+ 313 5
spec 6469 1 6470
spec 6468 5 18200
= 18161 42
refl 18158
law 18203
subst 18202 193 313 3338 18204
subst 18162 18199 18163 18201 18205
subst 18162 18163 7 18198 18206
subst 18162 7 17 2293 18207
mp 18159 18160 18208
intro 18209
mp 501 18157 18210
mp 1311 18211 2293
mp 2166 18153 18212
* 14002 5
s 17508
= 18214 18215
imp 18216 89
all 18217
imp 18218 89
imp 18219 89
all 18220
imp 18221 89
* 12484 1
* 12483 12483
* 12483 18224
s 18225
= 18223 18226
imp 18227 89
all 18228
= 313 12483
imp 18230 89
all 18231
imp 18232 89
spec 428 458 2293
spec 11467 446 11468
mp 3447 18235 11470
mp 13899 18236 2293
mp 18233 18234 18237
* 638 765
s 18239
* 18240 5
s 17493
= 18241 18242
imp 18243 89
all 18244
imp 18245 89
imp 18246 89
all 18247
imp 18248 89
* 636 17
* 636 14001
* 18250 18251
+ 18252 5
* 14002 18253
= 18254 18215
imp 18255 89
all 18256
imp 18257 89
* 380 12483
* 11012 18259
+ 18260 1
spec 18247 18261 2293
* 12484 18261
* 13093 18260
s 18264
= 18263 18265
spec 18256 18260 2293
= 18254 1
* 12484 18260
+ 18269 18223
* 14002 18252
+ 18271 18214
= 18272 1
+ 18269 18226
* 14001 14001
* 14001 18275
s 18276
+ 18271 18277
= 18278 1
* 591 18260
s 18280
+ 18269 18281
* 13031 18252
s 18283
+ 18271 18284
= 18285 1
+ 12484 591
* 18287 18260
s 18288
+ 14002 13031
* 18290 18252
s 18291
* 1 18252
s 18293
= 18292 18294
= 1 13122
= 13122 1
+ 380 168
* 18298 590
s 18299
+ 636 380
* 18301 597
s 18302
= 18303 1
+ 12483 591
s 18305
= 1 18290
+ 14002 1
+ 14001 1
s 18309
= 18308 18310
spec 11 12483 2293
spec 18311 591 18312
refl 18287
law 18314
subst 18307 18287 18306 18313 18315
= 18303 193
* 18301 1
+ 646 385
= 18318 18319
+ 638 5
* 18321 1
+ 5571 59
= 18322 18323
all 18324
spec 80 380 2293
spec 18325 168 18326
spec 18320 590 18327
refl 18300
law 18329
subst 18317 18299 18305 18328 18330
subst 18304 18306 18287 18316 18331
s 6850
= 13122 18333
s 1541
= 1 18301
addS 380 17
law 18337
refl 18298
law 18339
subst 18336 18298 18335 18338 18340
= 638 193
+ 636 112
= 1 18343
refl 1541
law 18345
subst 18344 1541 127 2293 18346
refl 636
law 18348
subst 18342 127 1541 18347 18349
subst 15883 18335 18298 18341 18350
refl 13093
law 18352
subst 18334 636 18298 18351 18353
subst 18297 18300 18287 18332 18354
subst 18296 13093 18287 18355 18353
refl 18289
law 18357
subst 18295 18287 13093 18356 18358
+ 18269 18280
s 18360
+ 18271 18283
s 18362
= 18363 193
= 1 18291
* 18290 1
* 14002 1
* 13031 1
+ 18367 18368
= 18366 18369
+ 18240 5
* 18371 1
* 18240 1
+ 18373 59
= 18372 18374
all 18375
spec 80 12484 2293
spec 18376 591 18377
spec 18370 18260 18378
refl 18288
law 18380
subst 18365 18288 18360 18379 18381
refl 18361
law 18383
subst 18364 18360 18288 18382 18384
addS 18269 18280
law 18386
subst 18286 18361 18289 18385 18387
subst 18286 18289 18265 18359 18388
+ 18271 193
= 18278 18390
= 1 18283
= 18283 1
* 168 11012
* 590 18259
* 18394 18395
* 597 18251
* 1 18397
= 18398 18276
* 380 18250
= 1 18400
= 18400 1
* 380 278
* 636 12248
= 18404 646
refl 18403
law 18406
subst 18405 278 590 2293 18407
+ 17947 7988
+ 8700 18409
+ 5 18410
= 1 18404
= 18404 1
+ 5 8700
* 2043 18414
* 3370 16315
= 18416 1
+ 18414 18409
+ 16315 1
+ 17 17654
= 18419 18420
spec 15636 8700 15637
spec 18421 18409 18422
* 51 18414
* 112 18414
+ 18424 18425
* 51 16315
* 127 16315
+ 18427 18428
= 18429 1
+ 18414 18425
+ 16315 18428
= 18432 18419
= 18428 1
+ 7988 17947
+ 1 8035
= 17626 18436
spec 15 7988 2293
spec 18437 17947 18438
* 112 8700
+ 148 18440
* 127 8763
+ 146 18442
= 18443 1
+ 7988 18440
+ 8035 18442
= 18446 17626
= 18442 1
* 5 430
* 17 10741
= 18450 70
refl 18449
law 18452
subst 18451 430 8763 16686 18453
* 7988 17
* 8035 1
* 17 8503
= 18456 18457
spec 8528 112 8529
spec 18458 17 18459
* 148 17
* 146 112
= 18462 6915
refl 18461
law 18464
subst 18463 148 7988 17018 18465
= 1 18462
* 146 1
* 127 70
= 18468 18469
spec 8488 5 8489
spec 18470 17 18471
subst 18467 18461 18440 18472 18465
subst 18448 18461 18455 18466 18473
subst 18448 18455 18449 18460 18474
subst 18448 18449 17947 18454 18475
refl 18445
law 18477
subst 18447 18440 17947 18476 18478
+ 1 18442
= 18443 18480
refl 18441
law 18482
subst 18481 148 7988 17018 18483
subst 18444 18445 18435 18479 18484
* 127 25
+ 146 8503
= 18486 18487
* 446 8
+ 8484 8562
= 18489 18490
all 18491
spec 74 112 2293
spec 18492 5 18493
spec 18488 8700 18494
subst 18434 18441 18435 18485 18495
subst 18434 18435 18409 18439 18496
refl 18431
law 18498
subst 18433 18425 18409 18497 18499
+ 1 18428
= 18429 18501
= 18427 1
* 51 8700
+ 244 18504
+ 6817 17063
= 18506 1
+ 5 18504
+ 17 17063
= 18509 25
spec 56 8700 2293
refl 18508
law 18512
subst 18510 18504 8700 18511 18513
+ 1 17063
= 18506 18515
refl 18505
law 18517
subst 18516 244 5 8858 18518
subst 18507 18508 18414 18514 18519
spec 17083 8700 17084
subst 18503 18505 18414 18520 18521
refl 18426
law 18523
subst 18502 18424 18414 18522 18524
subst 18430 18431 18418 18500 18525
spec 17178 18414 17179
subst 18417 18426 18418 18526 18527
subst 18417 18418 18411 18423 18528
* 2043 278
* 3370 12248
= 18531 17176
= 12248 1
* 18167 5
* 2043 17
= 18535 1
+ 244 69
+ 6817 430
= 18538 1
+ 5 69
+ 17 430
= 18541 25
refl 18540
law 18543
subst 18542 69 8700 10187 18544
= 18538 17972
refl 18537
law 18547
subst 18546 244 5 8858 18548
subst 18539 18540 18414 18545 18549
= 17157 17160
spec 6895 17 6896
spec 18551 5 18552
subst 18536 18537 18414 18550 18553
= 12248 8798
= 380 1
spec 13535 51 13536
= 1 2314
= 2314 1
= 16645 193
add0 17
law 18561
refl 18184
law 18563
subst 18560 5242 17 18562 18564
addS 17 0
law 18566
subst 18559 18184 168 18565 18567
refl 2296
law 18569
subst 18558 2296 168 18568 18570
subst 18556 2296 18167 18557 18571
refl 278
law 18573
subst 18555 168 18167 18572 18574
subst 18533 18534 18414 18554 18575
refl 18530
law 18577
subst 18532 278 18414 18576 18578
* 1 12248
= 18404 18580
subst 18581 380 2043 16658 18407
subst 18413 18530 18415 18579 18582
subst 18413 18415 18411 18529 18583
subst 18412 18403 18411 18584 18407
+ 5 7988
* 18167 18586
+ 17 8035
* 2043 18588
= 18589 1
+ 8700 17947
+ 18586 18591
+ 8763 18046
+ 18588 18593
= 18594 1
+ 7988 18591
+ 5 18596
+ 8035 18593
+ 17 18598
= 18599 25
= 18598 1
+ 8700 18435
+ 8035 18046
+ 8763 18603
= 18604 17654
refl 18602
law 18606
subst 18605 18435 18409 18439 18607
+ 8035 17654
+ 8763 17626
= 18609 18610
+ 7990 8
+ 7990 1
+ 5 18613
= 18612 18614
all 18615
spec 34 7988 2293
spec 18616 8700 18617
spec 18611 17947 18618
subst 18601 18602 18410 18608 18619
refl 18597
law 18621
subst 18600 18596 18410 18620 18622
+ 18588 1
+ 17 17626
= 18624 18625
spec 15636 7988 15637
spec 18626 18591 18627
subst 18595 18597 18411 18623 18628
* 51 18586
* 17 18586
+ 18630 18631
* 51 18588
* 112 18588
+ 18633 18634
= 18635 1
+ 18586 18631
+ 18588 18634
= 18638 18624
= 18634 1
+ 69 18082
* 112 8035
+ 430 18642
= 18643 1
+ 8700 18082
+ 8763 18642
= 18646 17654
= 18642 1
* 8700 112
spec 10194 112 10195
* 430 127
= 18651 8604
refl 18092
law 18653
subst 18652 69 8700 10187 18654
= 1 18651
spec 17990 112 17991
subst 18656 18092 18082 18657 18654
subst 18648 18092 18649 18655 18658
subst 18648 18649 17947 18650 18659
refl 18645
law 18661
subst 18647 18082 17947 18660 18662
+ 1 18642
= 18643 18664
refl 18641
law 18666
subst 18665 69 8700 10187 18667
subst 18644 18645 18591 18663 18668
* 112 25
+ 430 335
= 18670 18671
spec 16512 5 16513
spec 18672 7988 18673
subst 18640 18641 18591 18669 18674
refl 18637
law 18676
subst 18639 18631 18591 18675 18677
+ 1 18634
= 18635 18679
= 18633 1
+ 244 17751
* 51 8035
+ 6817 18683
= 18684 1
+ 5 17751
+ 17 18683
= 18687 25
spec 56 7988 2293
refl 18686
law 18690
subst 18688 17751 7988 18689 18691
+ 1 18683
= 18684 18693
refl 18682
law 18695
subst 18694 244 5 8858 18696
subst 18685 18686 18586 18692 18697
spec 17083 7988 17084
subst 18681 18682 18586 18698 18699
refl 18632
law 18701
subst 18680 18630 18586 18700 18702
subst 18636 18637 18592 18678 18703
spec 18551 18586 18552
subst 18590 18632 18592 18704 18705
subst 18590 18592 18411 18629 18706
* 18167 11012
* 2043 18250
= 18709 17157
= 18250 1
* 2043 5
* 3370 17
= 18713 1
+ 244 148
+ 6817 146
= 18716 1
+ 5 148
+ 17 146
= 18719 25
refl 18718
law 18721
subst 18720 148 7988 17018 18722
+ 1 146
= 18716 18724
refl 18715
law 18726
subst 18725 244 5 8858 18727
subst 18717 18718 18586 18723 18728
spec 17178 5 17179
subst 18714 18715 18586 18729 18730
= 18250 8798
refl 11012
law 18733
subst 18732 380 2043 16658 18734
subst 18711 18712 18586 18731 18735
refl 18708
law 18737
subst 18710 11012 18586 18736 18738
* 1 18250
= 18400 18740
refl 18394
law 18742
subst 18741 168 18167 18572 18743
subst 18402 18708 18587 18739 18744
subst 18402 18587 18411 18707 18745
subst 18402 18411 18403 18585 18746
subst 18402 18403 12483 18408 18747
subst 18401 18394 12483 18748 18743
* 14001 1
= 18750 18276
= 1 18397
= 18397 1
* 590 380
* 18754 12483
* 597 636
* 18756 14001
* 1 14001
= 18757 18758
spec 6851 380 6852
refl 18755
law 18761
subst 18759 18754 12483 18760 18762
= 1 18757
* 18756 1
* 597 646
= 18765 18766
spec 8972 380 8973
spec 18767 12483 18768
subst 18764 18755 18395 18769 18762
subst 18753 18755 18224 18763 18770
refl 18395
law 18772
subst 18752 18395 18224 18771 18773
refl 18225
law 18775
subst 18751 18224 18395 18774 18776
subst 18399 12483 18394 18749 18777
* 18250 1
* 13031 18779
* 18400 6849
= 18780 18781
* 13077 59
* 643 9083
= 18783 18784
all 18785
* 6790 59
* 952 70
= 18787 18788
all 18789
all 18790
spec 436 168 2293
spec 18791 590 18792
spec 18786 11012 18793
spec 18782 18259 18794
subst 18393 18396 18225 18778 18795
refl 18280
law 18797
subst 18392 18280 18225 18796 18798
refl 18274
law 18800
subst 18391 18225 18280 18799 18801
subst 18279 18282 18265 18389 18802
+ 18271 1
= 18272 18804
refl 18270
law 18806
subst 18805 18223 18226 2293 18807
subst 18273 18274 18265 18803 18808
+ 18252 1
* 14002 18810
+ 18271 18367
= 18811 18812
* 18240 8
+ 18241 18373
= 18814 18815
all 18816
spec 74 12484 2293
spec 18817 18260 18818
spec 18813 1 18819
subst 18268 18270 18265 18809 18820
mp 18266 18267 18821
intro 18822
mp 18258 18262 18823
intro 18824
mp 18249 2293 18825
intro 18826
gen 18827
mp 18229 18238 18828
intro 18829
dne 18830
mp 18222 2293 18831
intro 18832
gen 18833
mp 18150 18213 18834
intro 18835
dne 18836
mp 18147 2293 18837
intro 18838
gen 18839
mp 233 2293 18840
intro 18841
dne 18842
intro 18843
intro 18844
intro 18845
intro 18846
gen 18847
gen 18848
gen 18849
gen 18850
mp 479 18137 18851
intro 18852
* 10741 69
= 18854 1
* 112 83
* 112 69
* 127 18857
= 18858 1
* 112 8752
* 146 148
= 1 18861
spec 18470 70 18471
refl 432
law 18864
subst 18862 432 18860 18863 18865
= 18858 8503
= 18857 1
* 17 148
= 1 18869
= 18869 1
= 18869 70
refl 8752
law 18873
subst 18872 70 8798 17703 18874
subst 18871 18080 17943 18101 18875
subst 18870 8752 17943 18876 18874
* 17 64
= 18440 1
* 1 69
= 18449 59
refl 18880
law 18882
subst 18881 69 8700 10187 18883
* 8798 5
spec 17697 5 17698
* 70 5
= 18461 8798
refl 18887
law 18889
subst 18888 70 8798 17703 18890
= 1 18461
spec 8527 5 17708
subst 18892 18887 18878 18893 18890
subst 18879 18887 18885 18891 18894
subst 18879 18885 18880 18886 18895
subst 18879 18880 17943 18884 18896
= 18857 335
refl 83
law 18899
subst 18898 59 64 8801 18900
subst 18868 18878 17943 18897 18901
subst 18868 17943 8752 18877 18902
refl 18856
law 18904
subst 18867 83 8752 18903 18905
subst 18859 18860 432 18866 18906
spec 16994 59 16995
subst 18855 18856 432 18907 18908
gen 18909
gen 18910
gen 18911
gen 18912
mp 437 18853 18913
intro 18914
spec 419 1 2293
mp 326 18916 2293
* 17 17592
s 18918
= 979 18919
imp 18920 89
all 18921
imp 18922 89
s 59
* 6 18924
= 18925 423
spec 18921 18924 2293
s 64
* 193 18928
* 1 1
* 1 18930
s 18931
= 18929 18932
subst 2291 5 193 2293 4989
* 6 5
s 18935
* 3085 18936
= 18937 1
+ 18930 18931
+ 18930 18939
+ 18930 18940
+ 1 18941
+ 1 18942
+ 1 18943
+ 51 18944
+ 51 18945
* 193 193
* 193 18947
s 18948
* 6 6
* 6 18950
s 18951
= 1 18952
= 18952 1
+ 18945 51
+ 421 422
+ 421 18956
+ 421 18957
+ 5 18958
+ 5 18959
+ 5 18960
+ 51 18961
+ 18962 51
= 18963 1
+ 18944 51
+ 51 18965
+ 18961 51
+ 51 18967
= 18968 313
= 18967 1
+ 51 18943
+ 1 18971
spec 17113 18943 17115
+ 18943 51
+ 1 18974
+ 18960 51
+ 5 18976
= 18977 8
= 18976 1
+ 51 18942
+ 1 18980
spec 17113 18942 17115
+ 18942 51
+ 1 18983
+ 18959 51
+ 5 18985
= 18986 8
= 18985 1
+ 51 18941
+ 1 18989
spec 17113 18941 17115
+ 18941 51
+ 1 18992
+ 18958 51
+ 5 18994
= 18995 8
= 18994 1
+ 51 18940
+ 18930 18998
+ 421 313
+ 421 1
+ 51 19001
= 19000 19002
+ 17592 8
+ 17592 1
+ 5 19005
= 19004 19006
all 19007
spec 34 18930 2293
spec 19008 51 19009
spec 19003 18940 19010
+ 18940 51
+ 18930 19012
+ 18957 51
+ 421 19014
= 19015 19001
= 19014 1
+ 51 18939
+ 18930 19018
spec 19003 18939 19010
+ 18939 51
+ 18930 19021
+ 18956 51
+ 421 19023
= 19024 19001
= 19023 1
+ 51 18931
+ 18930 19027
spec 19003 18931 19010
+ 18931 51
+ 18930 19030
+ 422 51
+ 421 19032
= 19033 19001
+ 422 1
+ 1 422
= 19035 19036
spec 15 18931 2293
spec 19037 51 19038
refl 19031
law 19040
subst 19034 19030 19027 19039 19041
+ 18956 1
+ 421 19035
= 19043 19044
+ 17592 5
+ 19046 1
= 19047 19004
all 19048
spec 23 18930 2293
spec 19049 18931 19050
spec 19045 51 19051
subst 19026 19031 19028 19042 19052
subst 19026 19028 19018 19029 19053
refl 19022
law 19055
subst 19025 19021 19018 19054 19056
+ 18957 1
+ 421 19043
= 19058 19059
spec 19049 18939 19050
spec 19060 51 19061
subst 19017 19022 19019 19057 19062
subst 19017 19019 18998 19020 19063
refl 19013
law 19065
subst 19016 19012 18998 19064 19066
+ 18958 1
+ 421 19058
= 19068 19069
spec 19049 18940 19050
spec 19070 51 19071
subst 18997 19013 18999 19067 19072
subst 18997 18999 18989 19011 19073
refl 18993
law 19075
subst 18996 18992 18989 19074 19076
+ 18959 1
+ 5 19068
= 19078 19079
spec 22 18941 15677
spec 19080 51 19081
subst 18988 18993 18990 19077 19082
subst 18988 18990 18980 18991 19083
refl 18984
law 19085
subst 18987 18983 18980 19084 19086
+ 18960 1
+ 5 19078
= 19088 19089
spec 22 18942 15677
spec 19090 51 19091
subst 18979 18984 18981 19087 19092
subst 18979 18981 18971 18982 19093
refl 18975
law 19095
subst 18978 18974 18971 19094 19096
+ 18961 1
+ 5 19088
= 19098 19099
spec 22 18943 15677
spec 19100 51 19101
subst 18970 18975 18972 19097 19102
subst 18970 18972 18945 18973 19103
refl 18966
law 19105
subst 18969 18965 18945 19104 19106
+ 18962 1
+ 51 19098
= 19108 19109
spec 6469 18944 6470
spec 19110 51 19111
subst 18964 18966 18946 19107 19112
s 18945
= 1 18963
+ 18945 0
s 19116
+ 18962 0
s 19118
= 19119 193
add0 18945
law 19121
refl 19117
law 19123
subst 19120 19116 18945 19122 19124
addS 18945 0
law 19126
subst 18964 19117 19114 19125 19127
refl 18955
law 19129
subst 19115 18955 19114 19128 19130
= 18952 193
= 18951 1
+ 1 18930
+ 1 19134
+ 51 19135
* 313 19136
+ 5 421
+ 5 19138
+ 51 19139
* 2301 19140
= 19141 1
+ 1 18940
+ 19136 19143
+ 5 18957
+ 19140 19145
= 19146 1
+ 19135 19143
+ 51 19148
+ 19139 19145
+ 51 19150
= 19151 313
= 19150 1
+ 19134 19143
+ 1 19154
+ 19138 19145
+ 5 19156
= 19157 8
= 19156 1
+ 18930 19143
+ 1 19160
+ 421 19145
+ 5 19162
= 19163 8
+ 421 8
+ 5 19001
= 19165 19166
spec 19008 1 19009
spec 19167 18940 19168
refl 19161
law 19170
subst 19164 19160 18942 19169 19171
+ 19138 1
= 19173 19166
spec 22 18930 15677
spec 19174 19143 19175
subst 19159 19161 18943 19172 19176
refl 19155
law 19178
subst 19158 19154 18943 19177 19179
+ 19139 1
+ 5 19173
= 19181 19182
spec 22 19134 15677
spec 19183 19143 19184
subst 19153 19155 18944 19180 19185
refl 19149
law 19187
subst 19152 19148 18944 19186 19188
+ 19140 1
+ 51 19181
= 19190 19191
spec 6469 19135 6470
spec 19192 19143 19193
subst 19147 19149 18945 19189 19194
* 51 19136
* 1 19136
+ 19196 19197
* 51 19140
* 5 19140
+ 19199 19200
= 19201 1
+ 19136 19197
+ 19140 19200
= 19204 19190
= 19200 1
* 1 19135
+ 52 19207
* 5 19139
+ 5438 19209
= 19210 1
+ 1 19207
+ 5 19209
= 19213 8
= 19209 1
* 1 19134
+ 18930 19216
* 5 19138
+ 421 19218
= 19219 19001
* 5 8
+ 421 59
= 19221 19222
spec 73 1 15776
spec 19223 18930 19224
refl 19217
law 19226
subst 19220 19216 18939 19225 19227
spec 19223 19134 19224
subst 19215 19217 18940 19228 19229
refl 19212
law 19231
subst 19214 19207 18940 19230 19232
+ 1 19209
= 19210 19234
refl 19208
law 19236
subst 19235 52 1 3874 19237
subst 19211 19212 19143 19233 19238
spec 15790 19135 15791
subst 19206 19208 19143 19239 19240
refl 19203
law 19242
subst 19205 19197 19143 19241 19243
+ 1 19200
= 19201 19245
= 19199 1
* 51 19135
+ 17748 19248
* 51 19139
+ 17748 19250
= 19251 1
+ 51 19248
+ 51 19250
= 19254 313
= 19250 1
* 51 19134
+ 55 19257
* 51 19138
+ 244 19259
= 19260 1
+ 1 19257
+ 5 19259
= 19263 8
= 19259 1
* 51 18930
+ 55 19266
* 51 421
+ 244 19268
= 19269 1
+ 1 19266
+ 5 19268
= 19272 8
spec 56 18930 2293
refl 19271
law 19275
subst 19273 19266 18930 19274 19276
+ 1 19268
= 19269 19278
refl 19267
law 19280
subst 19279 55 1 3876 19281
subst 19270 19271 19134 19277 19282
spec 8681 1 8682
spec 8680 18930 19284
subst 19265 19267 19134 19283 19285
refl 19262
law 19287
subst 19264 19257 19134 19286 19288
+ 1 19259
= 19260 19290
refl 19258
law 19292
subst 19291 55 1 3876 19293
subst 19261 19262 19135 19289 19294
spec 8680 19134 19284
subst 19256 19258 19135 19295 19296
refl 19253
law 19298
subst 19255 19248 19135 19297 19299
+ 1 19250
= 19251 19301
refl 19249
law 19303
subst 19302 17748 51 17763 19304
subst 19252 19253 19136 19300 19305
spec 17770 19135 17771
subst 19247 19249 19136 19306 19307
refl 19198
law 19309
subst 19246 19196 19136 19308 19310
subst 19202 19203 19144 19244 19311
spec 6895 1 6896
spec 6894 19136 19313
subst 19142 19198 19144 19312 19314
subst 19142 19144 18945 19195 19315
* 313 18947
* 2301 18950
= 19318 6892
= 18950 1
* 313 313
* 2301 2301
= 19322 1
+ 313 19134
spec 6468 19134 18200
* 1 313
+ 17768 19326
* 51 2301
* 5 2301
+ 19328 19329
= 19330 1
+ 313 19326
+ 2301 19329
= 19333 6466
= 19329 1
+ 52 18930
+ 5438 421
+ 1 421
= 19337 19338
refl 19336
law 19340
subst 19339 52 1 3874 19341
spec 15790 1 15791
subst 19335 19336 19134 19342 19343
refl 19332
law 19345
subst 19334 19326 19134 19344 19346
+ 1 19329
= 19330 19348
= 19328 1
+ 17748 244
= 19351 1
+ 51 55
+ 51 244
= 19354 313
refl 19353
law 19356
subst 19355 55 1 3876 19357
+ 1 244
= 19351 19359
refl 17769
law 19361
subst 19360 17748 51 17763 19362
subst 19352 19353 313 19358 19363
spec 17770 1 17771
subst 19350 17769 313 19364 19365
refl 19327
law 19367
subst 19349 17768 313 19366 19368
subst 19331 19332 19324 19347 19369
spec 6894 313 19313
subst 19323 19327 19324 19370 19371
subst 19323 19324 19136 19325 19372
* 313 193
* 2301 6
= 19375 6892
refl 19374
law 19377
subst 19376 193 313 3338 19378
* 1 6
= 18950 19380
refl 18947
law 19382
subst 19381 193 313 3338 19383
subst 19320 19374 19321 19379 19384
subst 19320 19321 19136 19373 19385
refl 19317
law 19387
subst 19319 18947 19136 19386 19388
* 1 18950
= 18951 19390
refl 18948
law 19392
subst 19391 193 313 3338 19393
subst 19133 19317 19137 19389 19394
subst 19133 19137 18945 19316 19395
refl 18949
law 19397
subst 19132 18948 18945 19396 19398
subst 18954 19114 18955 19131 19399
subst 18954 18955 18946 19113 19400
subst 18953 18949 18946 19401 19398
+ 51 313
+ 51 19134
* 19403 19404
+ 51 2301
+ 51 19138
* 19406 19407
= 19408 1
+ 1 19143
+ 51 19410
+ 19404 19411
+ 5 19145
+ 51 19413
+ 19407 19414
= 19415 1
+ 19134 19411
+ 51 19417
+ 19138 19414
+ 51 19419
= 19420 313
= 19419 1
+ 18930 19411
+ 1 19423
+ 421 19414
+ 5 19425
= 19426 8
= 19425 1
+ 18930 19410
+ 51 19429
+ 421 19413
+ 51 19431
= 19432 313
= 19431 1
spec 19167 19143 19168
subst 19434 19161 18943 19172 19435
refl 19430
law 19437
subst 19433 19429 18943 19436 19438
spec 19003 19410 19010
subst 19428 19430 18971 19439 19440
refl 19424
law 19442
subst 19427 19423 18971 19441 19443
spec 19174 19411 19175
subst 19422 19424 18972 19444 19445
subst 19422 18972 18945 18973 19446
refl 19418
law 19448
subst 19421 19417 18945 19447 19449
+ 19407 1
+ 51 19173
= 19451 19452
spec 6469 19134 6470
spec 19453 19411 19454
subst 19416 19418 18946 19450 19455
* 51 19404
* 313 19404
+ 19457 19458
* 51 19407
* 2301 19407
+ 19460 19461
= 19462 1
+ 19404 19458
+ 19407 19461
= 19465 19451
= 19461 1
+ 1 18939
+ 19404 19468
+ 5 18956
+ 19407 19470
= 19471 1
+ 19134 19468
+ 51 19473
+ 19138 19470
+ 51 19475
= 19476 313
= 19475 1
+ 18930 19468
+ 1 19479
+ 421 19470
+ 5 19481
= 19482 8
spec 19167 18939 19168
refl 19480
law 19485
subst 19483 19479 19143 19484 19486
spec 19174 19468 19175
subst 19478 19480 19410 19487 19488
refl 19474
law 19490
subst 19477 19473 19410 19489 19491
spec 19453 19468 19454
subst 19472 19474 19411 19492 19493
* 1 19404
+ 19457 19495
* 5 19407
+ 19460 19497
= 19498 1
+ 19404 19495
+ 19407 19497
= 19501 19451
= 19497 1
+ 52 19216
+ 5438 19218
= 19505 1
+ 1 19216
+ 5 19218
= 19508 8
refl 19507
law 19510
subst 19509 19216 18939 19225 19511
+ 1 19218
= 19505 19513
refl 19504
law 19515
subst 19514 52 1 3874 19516
subst 19506 19507 19468 19512 19517
spec 15790 19134 15791
subst 19503 19504 19468 19518 19519
refl 19500
law 19521
subst 19502 19495 19468 19520 19522
+ 1 19497
= 19498 19524
= 19460 1
+ 17748 19257
+ 17748 19259
= 19528 1
+ 51 19257
+ 51 19259
= 19531 313
refl 19530
law 19533
subst 19532 19257 19134 19286 19534
= 19528 19290
refl 19527
law 19537
subst 19536 17748 51 17763 19538
subst 19529 19530 19404 19535 19539
spec 17770 19134 17771
subst 19526 19527 19404 19540 19541
refl 19496
law 19543
subst 19525 19457 19404 19542 19544
subst 19499 19500 19469 19523 19545
spec 6894 19404 19313
subst 19467 19496 19469 19546 19547
subst 19467 19469 19411 19494 19548
refl 19464
law 19550
subst 19466 19458 19411 19549 19551
+ 1 19461
= 19462 19553
refl 19459
law 19555
subst 19554 19457 19404 19542 19556
subst 19463 19464 19412 19552 19557
* 19406 1
+ 55 6892
= 19559 19560
spec 6895 313 6896
spec 19561 19404 19562
subst 19409 19459 19412 19558 19563
subst 19409 19412 18946 19456 19564
* 193 1
s 19566
* 19403 19567
* 19406 18936
= 19569 19559
= 18936 1
+ 19134 51
+ 19138 51
= 19573 1
+ 51 18930
+ 1 19575
spec 17113 18930 17115
+ 18930 51
+ 1 19578
+ 421 51
+ 5 19580
= 19581 8
= 19001 19338
spec 15 18930 2293
spec 19583 51 19584
refl 19579
law 19586
subst 19582 19578 19575 19585 19587
spec 19174 51 19175
subst 19574 19579 19576 19588 19589
subst 19574 19576 19404 19577 19590
s 19134
= 1 19573
+ 19134 0
s 19594
+ 19138 0
s 19596
= 19597 193
add0 19134
law 19599
refl 19595
law 19601
subst 19598 19594 19134 19600 19602
addS 19134 0
law 19604
subst 19574 19595 19592 19603 19605
refl 19572
law 19607
subst 19593 19572 19592 19606 19608
= 18936 193
= 18935 1
* 313 1
* 2301 5
= 19613 1
+ 55 18930
+ 244 421
= 19616 19338
refl 19615
law 19618
subst 19617 55 1 3876 19619
spec 6894 1 19313
subst 19614 19615 19134 19620 19621
= 18935 64
refl 19566
law 19624
subst 19623 193 313 3338 19625
subst 19611 19612 19134 19622 19626
refl 19567
law 19628
subst 19610 19566 19134 19627 19629
subst 19571 19592 19572 19609 19630
subst 19571 19572 19404 19591 19631
refl 19568
law 19633
subst 19570 19567 19404 19632 19634
* 1 18936
= 18937 19636
s 193
= 3085 1
+ 313 51
+ 2301 51
= 19641 1
+ 51 3321
+ 51 2302
= 19644 313
refl 19643
law 19646
subst 19645 3321 313 3323 19647
spec 6468 51 18200
subst 19642 19643 19403 19648 19649
s 313
= 1 19641
+ 313 0
s 19653
+ 2301 0
s 19655
= 19656 193
add0 313
law 19658
refl 19654
law 19660
subst 19657 19653 313 19659 19661
addS 313 0
law 19663
subst 19642 19654 19651 19662 19664
refl 19640
law 19666
subst 19652 19640 19651 19665 19667
= 3085 193
refl 19638
law 19670
subst 19669 193 313 3338 19671
subst 19639 19651 19640 19668 19672
subst 19639 19640 19403 19650 19673
* 19638 19567
refl 19675
law 19676
subst 19637 19638 19403 19674 19677
subst 18938 19568 19405 19635 19678
subst 18938 19405 18946 19565 19679
subst 18938 18946 18949 19402 19680
subst 18933 193 5 18934 19681
mp 18926 18927 19682
intro 19683
mp 18923 2293 19684
intro 19685
gen 19686
mp 196 18917 19687
intro 19688
dne 19689
intro 19690
gen 19691
mp 429 18915 19692
intro 19693
spec 198 1 2293
spec 10103 1 10104
mp 326 19696 2293
subst 2127 1 0 2293 2895
mp 10101 19697 19698
intro 19699
mp 192 19695 19700
intro 19701
gen 19702
mp 420 19694 19703
intro 19704
imp 407 89
all 19706
= 14388 17
imp 19708 89
all 19709
imp 19710 89
imp 19711 89
imp 691 19712
imp 19713 89
imp 19714 89
all 19715
imp 19716 89
* 193 5
spec 397 19718 2293
spec 19717 17 19719
imp 699 89
all 19721
imp 19722 89
spec 19721 1 2293
imp 14395 699
* 459 1
+ 19726 5
= 19727 590
imp 19728 89
all 19729
imp 19730 89
imp 19731 89
imp 12213 19732
imp 19733 89
imp 19734 12222
all 19735
= 400 597
imp 19737 89
all 19738
imp 19739 89
imp 19740 89
imp 268 19741
imp 19742 89
= 597 270
imp 19744 89
all 19745
imp 19746 89
imp 19747 89
imp 268 19748
imp 19749 89
imp 19743 19750
all 19751
all 19752
spec 411 112 2293
spec 19753 17 19754
spec 19736 5 19755
spec 19725 1 19756
mp 407 19757 2293
mp 277 19724 19758
intro 19759
mp 19723 2293 19760
intro 19761
gen 19762
mp 19707 19720 19763
intro 19764
dne 19765
gen 19766
gen 19767
gen 19768
mp 418 19705 19769
intro 19770
mp 406 2293 14534
intro 19772
dne 19773
mp 268 2293 19774
mp 404 2293 2293
intro 19776
intro 19777
mp 406 2293 19778
intro 19779
dne 19780
spec 542 1 2293
= 1 14547
subst 19783 400 127 2293 14555
subst 10975 400 270 14556 19784
mp 271 19782 19785
intro 19786
mp 544 2293 19787
intro 19788
gen 19789
mp 403 19781 19790
intro 19791
dne 19792
mp 274 19775 19793
intro 19794
intro 19795
gen 19796
gen 19797
gen 19798
gen 19799
mp 412 19771 19800
intro 19801
= 386 168
imp 19803 89
all 19804
imp 19805 89
imp 19806 89
imp 384 19807
imp 19808 89
imp 19809 89
all 19810
imp 19811 89
imp 396 19812
all 19813
= 7 168
imp 19815 89
all 19816
imp 19817 89
+ 979 5
= 19819 0
imp 19820 89
all 19821
imp 19822 89
imp 19823 89
imp 19818 19824
imp 19825 89
imp 19826 89
all 19827
imp 19828 89
ind 396
+ 58 0
= 19831 0
imp 19832 89
all 19833
imp 19834 89
imp 19835 89
imp 317 19836
imp 19837 89
spec 19827 0 2293
mp 317 2293 18152
* 193 0
+ 19841 0
= 19842 0
spec 19833 0 2293
* 6 0
+ 19845 0
= 19846 1
mul0 193
law 19848
add0 19841
law 19850
subst 19847 19841 0 19849 19851
mp 19843 19844 19852
intro 19853
mp 19835 19840 19854
intro 19855
mp 19838 19839 19856
intro 19857
mp 19829 19830 19858
+ 646 5
= 19860 380
imp 19861 89
all 19862
imp 19863 89
imp 19864 89
imp 5033 19865
imp 19866 89
imp 19867 89
all 19868
imp 19869 89
mp 390 2293 2293
intro 19871
intro 19872
mp 392 2293 19873
intro 19874
dne 19875
+ 5571 5
= 19877 636
imp 19878 89
all 19879
imp 19880 89
imp 19881 89
imp 17355 19882
imp 19883 89
imp 19884 89
all 19885
imp 19886 89
= 6 380
imp 19888 89
= 3252 636
imp 19890 89
all 19891
imp 19892 89
+ 646 168
= 19894 380
imp 19895 89
all 19896
imp 19897 89
imp 19898 89
imp 19893 19899
imp 19900 89
spec 19885 6 2293
imp 18182 89
= 3438 5
imp 19904 89
all 19905
imp 19906 89
imp 19903 19907
imp 10063 19908
spec 210 6 2293
spec 19909 380 19910
mp 13733 19911 2293
mp 19889 19912 2293
mp 19893 2293 19913
+ 385 6
= 19915 168
spec 19896 1 2293
+ 643 168
= 19918 1
s 386
s 14577
= 19921 193
refl 19920
law 19923
subst 19922 386 17 2293 19924
addS 385 5
law 19926
subst 19919 19920 168 19925 19927
mp 19916 19917 19928
intro 19929
mp 19898 19914 19930
intro 19931
mp 19901 19902 19932
intro 19933
mp 19887 2293 19934
intro 19935
+ 646 0
= 19937 380
imp 19938 89
all 19939
imp 19940 89
imp 19941 89
imp 11461 19942
imp 19943 89
spec 19885 0 2293
spec 317 112 2293
mp 11461 2293 19946
* 380 193
+ 19948 0
= 19949 168
spec 19939 193 2293
+ 14988 0
= 19952 1
+ 385 380
= 14833 1
+ 64 1
+ 64 168
= 19956 19957
= 1 636
= 1 168
refl 6
law 19961
subst 19960 6 380 2293 19962
refl 380
law 19964
subst 19959 380 6 19963 19965
+ 58 6
refl 19967
law 19968
subst 19958 6 380 19966 19969
subst 19955 19915 168 19928 19970
mulS 380 1
law 19972
add0 19948
law 19974
subst 19953 19948 19954 19973 19975
subst 19953 19954 168 19971 19976
mp 19950 19951 19977
intro 19978
mp 19941 19947 19979
intro 19980
mp 19944 19945 19981
intro 19982
mp 19887 2293 19983
intro 19984
mp 19889 19936 19985
intro 19986
dne 19987
mp 19887 2293 19988
intro 19989
gen 19990
mp 389 19876 19991
intro 19992
dne 19993
intro 19994
mp 392 2293 14724
intro 19996
dne 19997
mp 384 19995 19998
mp 19870 2293 19999
intro 20000
gen 20001
mp 395 2293 20002
intro 20003
dne 20004
intro 20005
gen 20006
mp 19814 19859 20007
gen 20008
mp 398 19802 20009
intro 20010
= 8 380
imp 20012 89
all 20013
imp 20014 89
imp 20015 365
imp 326 20016
all 20017
imp 20018 369
imp 20019 89
imp 20020 89
imp 326 20021
imp 20022 89
imp 20023 89
all 20024
imp 20025 89
imp 377 20026
all 20027
imp 3223 365
imp 326 20029
all 20030
imp 20031 200
imp 20032 89
imp 20033 89
imp 326 20034
imp 20035 89
imp 20036 89
all 20037
imp 20038 89
ind 377
= 59 168
imp 20041 89
all 20042
imp 20043 89
imp 3223 20044
imp 326 20045
all 20046
imp 102 89
imp 20047 20048
imp 20049 89
imp 20050 89
imp 317 20051
imp 20052 89
spec 20037 193 2293
spec 181 0 2293
imp 108 326
imp 322 20056
all 20057
spec 125 51 2293
spec 20058 1 20059
spec 20057 0 20060
mp 326 20061 2293
mp 3223 20062 2293
mp 3169 20055 20063
intro 20064
dne 20065
intro 20066
intro 20067
gen 20068
mp 20047 2293 20069
mp 102 20070 14370
intro 20071
mp 20050 19840 20072
intro 20073
mp 20053 20054 20074
intro 20075
mp 20039 20040 20076
= 8 636
imp 20078 89
all 20079
imp 20080 89
imp 20081 365
imp 326 20082
all 20083
imp 710 89
imp 20084 20085
imp 20086 89
imp 20087 89
imp 326 20088
imp 20089 89
imp 20090 89
all 20091
imp 20092 89
* 5 168
= 313 20094
imp 20095 89
all 20096
imp 20097 89
* 17 380
= 59 20099
imp 20100 89
all 20101
imp 20102 89
imp 20015 20103
imp 326 20104
all 20105
= 113 20094
imp 20107 89
all 20108
imp 20109 89
imp 20110 89
imp 20106 20111
imp 20112 89
imp 20113 89
imp 20098 20114
imp 20115 89
spec 20091 19380 2293
spec 333 1 2293
spec 332 6 20118
mp 326 20119 2293
spec 317 5 2293
mp 3261 20120 20121
mp 20098 2293 20122
imp 19960 89
= 70 112
imp 20125 89
all 20126
imp 20127 89
= 70 148
imp 20129 89
all 20130
imp 20131 89
imp 20128 20132
spec 346 1 2293
spec 345 5 20134
spec 20133 168 20135
imp 445 494
imp 326 20137
spec 20138 1 2293
mp 326 20139 2293
spec 348 17 17474
spec 209 168 17472
mp 20015 20142 2293
mp 20124 20143 2293
mp 384 20141 20144
mp 361 20140 20145
mp 365 20136 20146
mp 20103 2293 20147
intro 20148
= 64 20094
spec 20101 5 2293
= 8798 20099
subst 2127 1 168 2293 2895
* 1 380
= 385 20154
spec 66 168 2293
spec 20155 5 20156
subst 20152 168 1 20153 20157
mp 20150 20151 20158
intro 20159
mp 20103 2293 20160
intro 20161
mp 20124 20149 20162
intro 20163
dne 20164
intro 20165
intro 20166
gen 20167
mp 20106 2293 20168
= 8 20094
imp 20170 89
all 20171
imp 20172 89
spec 13528 1 13529
spec 15216 19380 20174
mp 121 20175 2293
spec 356 1 2293
spec 355 6 20177
mp 3261 20178 20121
mp 20173 20176 20179
mp 20110 20169 20180
intro 20181
mp 20113 20123 20182
intro 20183
mp 20116 20117 20184
intro 20185
intro 20186
mp 121 2293 2293
intro 20188
intro 20189
mp 370 2293 20190
intro 20191
dne 20192
mp 121 20187 20193
intro 20194
mp 368 2293 2293
intro 20196
intro 20197
mp 370 2293 20198
intro 20199
dne 20200
mp 368 20195 20201
intro 20202
mp 371 2293 2293
intro 20204
intro 20205
mp 373 2293 20206
intro 20207
dne 20208
mp 371 20203 20209
intro 20210
mp 373 2293 13698
intro 20212
dne 20213
mp 326 20211 20214
intro 20215
mp 374 20216 2293
mp 20093 2293 20217
intro 20218
gen 20219
mp 376 2293 20220
intro 20221
dne 20222
intro 20223
gen 20224
mp 20028 20077 20225
gen 20226
mp 379 20011 20227
intro 20228
+ 15730 1
= 20230 69
imp 20231 89
all 20232
imp 20233 89
= 25 15730
imp 20235 89
all 20236
imp 20237 89
= 113 16498
imp 20239 89
all 20240
imp 20241 89
+ 16498 1
= 20243 5
imp 20244 89
all 20245
imp 20246 89
imp 20247 121
imp 20242 20248
spec 15217 5438 15218
spec 20249 59 20250
= 5 5438
imp 2886 121
spec 110 5 2293
spec 20253 5438 20254
= 1 15730
refl 5438
law 20257
subst 20256 5438 5 15748 20258
mp 20252 20255 20259
mp 20238 20251 20260
= 20243 148
imp 20262 89
all 20263
imp 20264 89
imp 326 20265
imp 4755 20266
= 147 16509
imp 20268 89
all 20269
imp 20270 89
imp 108 20271
imp 4811 20272
all 20273
= 2516 112
imp 20275 89
all 20276
imp 20277 89
+ 6837 1
= 20279 148
imp 20280 89
all 20281
imp 20282 89
imp 108 20283
imp 20278 20284
all 20285
all 20286
spec 157 5 2293
spec 20287 5 20288
spec 20274 51 20289
spec 20267 1 20290
mp 5213 20291 13727
mp 326 20292 2293
mp 20234 20261 20293
intro 20294
gen 20295
gen 20296
mp 357 20229 20297
intro 20298
= 2305 2302
imp 20300 89
all 20301
imp 20302 89
= 6968 18
imp 20304 89
all 20305
imp 20306 89
imp 20307 2643
all 20308
spec 166 5 2293
spec 20309 1 20310
spec 164 51 20311
= 169 2302
imp 20313 89
all 20314
imp 20315 89
= 2305 168
imp 20317 89
all 20318
imp 20319 89
= 2320 380
imp 20321 89
all 20322
imp 20323 89
= 2320 5
imp 20325 89
all 20326
imp 20327 89
imp 10063 20328
imp 20324 20329
= 2366 5
imp 20331 89
all 20332
imp 20333 89
imp 108 20334
imp 2485 20335
all 20336
spec 125 2302 2293
spec 20337 6 20338
spec 20330 3321 20339
= 2302 6
imp 18183 20328
spec 110 2302 2293
spec 20342 6 20343
subst 19960 6 2301 18193 19962
subst 18183 2301 6 20345 2498
mp 20341 20344 20346
mp 20320 20340 20347
= 7 2302
imp 20349 89
all 20350
imp 20351 89
= 740 168
imp 20353 89
all 20354
imp 20355 89
imp 186 10063
imp 20356 20357
spec 10072 193 10073
spec 20358 3321 20359
mp 173 20360 2293
= 193 3321
imp 3320 186
spec 110 193 2293
spec 20363 3321 20364
subst 3324 3321 313 3323 3336
subst 3320 313 3321 20366 3338
mp 20362 20365 20367
mp 20352 20361 20368
mp 20316 20348 20369
mp 20303 20312 20370
intro 20371
gen 20372
gen 20373
mp 350 20299 20374
intro 20375
= 8503 430
imp 20377 89
all 20378
imp 20379 89
* 112 64
= 20381 69
spec 20378 64 2293
* 127 8700
= 20384 1
* 335 5
* 16509 17
= 20387 8798
refl 20386
law 20389
subst 20388 335 17 2293 20390
= 1 20387
spec 8488 1 8489
spec 16544 5 20393
subst 20392 20386 20381 20394 20390
subst 20385 20386 69 20391 20395
mp 20382 20383 20396
intro 20397
mp 20380 2293 20398
intro 20399
gen 20400
mp 338 2293 20401
intro 20402
dne 20403
intro 20404
gen 20405
gen 20406
gen 20407
mp 347 20376 20408
intro 20409
+ 17748 1
= 20411 69
imp 20412 89
all 20413
imp 20414 89
= 313 17748
imp 20416 89
all 20417
imp 20418 89
= 20411 5
imp 20420 89
all 20421
imp 20422 89
imp 20423 326
imp 20419 20424
spec 20058 17748 20059
spec 20425 59 20426
= 51 17748
= 51 1
imp 20429 326
spec 110 51 2293
spec 20430 17748 20431
= 1 17748
refl 17748
law 20434
subst 20433 17748 51 17763 20435
mp 20428 20432 20436
mp 20419 20427 20437
= 20411 148
imp 20439 89
all 20440
imp 20441 89
imp 326 20442
imp 571 20443
= 15274 16509
imp 20445 89
all 20446
imp 20447 89
imp 108 20448
imp 441 20449
all 20450
spec 15289 5 15290
spec 20451 51 20452
spec 20444 1 20453
mp 322 20454 2293
mp 326 20455 2293
mp 20415 20438 20456
intro 20457
intro 20458
gen 20459
gen 20460
mp 334 20410 20461
intro 20462
imp 97 317
spec 175 0 2293
spec 20464 1 20465
mp 97 20466 17254
gen 20467
mp 318 20463 20468
intro 20469
= 51 251
imp 20471 89
all 20472
imp 20473 89
imp 20474 89
imp 249 20475
imp 20476 89
= 51 270
imp 20478 89
all 20479
imp 20480 89
imp 20481 89
imp 268 20482
imp 20483 89
= 51 289
imp 20485 89
all 20486
imp 20487 89
imp 20488 89
imp 287 20489
imp 20490 89
imp 20484 20491
imp 262 20492
all 20493
all 20494
imp 20477 89
imp 20495 20496
imp 20497 89
imp 20498 89
imp 20477 20499
imp 20500 89
imp 20501 89
all 20502
imp 20503 89
spec 310 51 2293
s 17748
= 243 20506
imp 20507 89
all 20508
imp 20509 89
* 1 20506
+ 20511 51
= 51 20512
imp 20513 89
all 20514
imp 20515 89
imp 20516 89
imp 20510 20517
imp 20518 89
* 168 51
s 20520
= 7 20521
imp 20522 89
all 20523
imp 20524 89
* 1 20521
+ 20526 5
= 51 20527
imp 20528 89
all 20529
imp 20530 89
imp 20531 89
imp 20525 20532
imp 20533 89
* 281 51
s 20535
= 280 20536
imp 20537 89
all 20538
imp 20539 89
* 1 20536
+ 20541 278
= 51 20542
imp 20543 89
all 20544
imp 20545 89
imp 20546 89
imp 20540 20547
imp 20548 89
imp 20534 20549
imp 262 20550
all 20551
all 20552
imp 20519 89
imp 20553 20554
imp 20555 89
imp 20556 89
imp 20519 20557
imp 20558 89
spec 20502 51 2293
+ 242 0
= 20561 20506
spec 20508 0 2293
= 20561 1
+ 51 51
= 1 20506
= 20506 1
= 1 20565
= 20565 1
+ 51 0
s 20570
= 20571 193
refl 20571
law 20573
subst 20572 20570 51 5044 20574
addS 51 0
law 20576
subst 20569 20571 242 20575 20577
refl 20565
law 20579
subst 20568 20565 242 20578 20580
= 20506 193
refl 20506
law 20583
subst 20582 17748 51 17763 20584
subst 20567 242 20565 20581 20585
subst 20566 20506 20565 20586 20584
+ 20565 0
add0 20565
law 20589
= 20561 2600
refl 20561
law 20592
subst 20591 242 20565 20581 20593
subst 20564 20588 20565 20590 20594
subst 20564 20565 20506 20587 20595
mp 20562 20563 20596
intro 20597
mp 20510 2293 20598
* 0 20506
+ 20600 51
= 51 20601
spec 20514 0 2293
= 1 20601
= 20601 1
+ 0 51
spec 3 51 2293
= 20601 3321
= 20600 1
* 0 20565
spec 49 20565 2293
= 20600 48
refl 20600
law 20613
subst 20612 20506 20565 20586 20614
subst 20609 20610 0 20611 20615
refl 20601
law 20617
subst 20608 20600 0 20616 20618
subst 20605 20606 51 20607 20619
subst 20604 20601 51 20620 20618
mp 20602 20603 20621
intro 20622
mp 20516 20599 20623
intro 20624
mp 20519 2293 20625
mp 20553 2293 13776
mp 20519 20627 20625
intro 20628
mp 20556 20626 20629
intro 20630
mp 20559 20560 20631
intro 20632
mp 20504 20505 20633
intro 20634
mp 312 20470 20635
intro 20636
mp 186 2293 15068
intro 20638
dne 20639
intro 20640
gen 20641
gen 20642
mp 241 20637 20643
intro 20644
imp 2127 89
spec 209 5 17472
mp 204 20647 2579
spec 20253 1 20254
subst 2127 1 5 2293 2895
mp 104 20649 20650
mp 108 2293 20651
intro 20652
mp 20646 20648 20653
intro 20654
gen 20655
gen 20656
mp 237 20645 20657
intro 20658
imp 117 89
= 221 220
* 112 193
= 220 20662
imp 20663 3894
imp 1311 20664
= 20662 221
imp 20666 2854
imp 2643 20667
all 20668
spec 226 5 2293
spec 20669 17 20670
spec 20665 1 20671
imp 20085 445
spec 206 17 2293
spec 20673 5 20674
mp 20660 20675 2293
mp 457 20672 20676
* 112 6
= 1 20678
refl 220
law 20680
subst 20679 220 221 2293 20681
mp 20661 20677 20682
subst 2291 5 17 20683 4989
mp 37 2293 20684
intro 20685
= 20662 220
imp 20687 3892
imp 132 20688
* 127 193
= 20690 221
= 127 5
imp 20691 20692
imp 2520 20693
all 20694
spec 226 17 2293
spec 20695 5 20696
spec 20689 1 20697
mp 117 20698 2293
mp 222 20699 2293
mp 37 2293 20700
intro 20701
mp 20660 20686 20702
intro 20703
dne 20704
intro 20705
gen 20706
gen 20707
gen 20708
mp 230 20659 20709
intro 20710
= 19380 0
= 127 128
= 1 5307
refl 5250
law 20715
subst 20714 5250 112 16648 20716
subst 20713 0 1 19698 20717
subst 10154 113 17 2293 20718
intro 20719
= 19956 0
= 8787 0
imp 20722 191
spec 218 64 2293
spec 20723 1 20724
+ 8700 5
= 20726 1
= 1 20094
mulS 1 5
law 20729
refl 19380
law 20731
subst 20728 19380 19956 20730 20732
subst 20727 19380 0 2293 20733
mp 20721 20725 20734
mp 191 20720 20735
intro 20736
+ 20678 19380
+ 20678 0
= 20738 20739
+ 1 20094
= 20741 2600
= 20094 0
imp 20742 20743
+ 1 20099
= 20745 13
= 20099 5
imp 20746 20747
all 20748
spec 46 19380 2293
spec 20749 0 20750
spec 20744 20678 20751
* 127 168
+ 20753 20094
= 20754 1
* 113 6
* 6967 168
= 20757 1
* 17 6
* 112 168
= 20760 1
+ 20753 0
= 1 20762
add0 20678
law 20764
refl 20739
law 20766
subst 20763 20739 20678 20765 20767
= 1 20753
refl 20678
law 20770
subst 20769 20678 20759 2293 20771
subst 20761 20678 20739 20768 20772
* 1 168
= 20757 20774
refl 20756
law 20776
subst 20775 113 17 2293 20777
subst 20758 20759 20739 20773 20778
+ 7988 112
+ 64 20780
+ 1 20781
= 1 20757
* 2852 2301
+ 5 127
* 20785 18167
= 20786 1
+ 1 64
+ 20788 20780
+ 18414 1
+ 5 8787
= 20790 20791
spec 22 64 15677
spec 20792 20780 20793
* 1 2301
* 112 2301
+ 20795 20796
* 5 18167
* 127 18167
+ 20798 20799
= 20800 1
+ 20788 20796
+ 18414 20799
= 20803 20790
= 20799 1
+ 112 7988
spec 16101 7988 16102
+ 16498 148
* 127 51
+ 20809 146
= 20810 1
+ 112 148
+ 127 146
= 20813 128
refl 20812
law 20815
subst 20814 148 7988 17018 20816
= 20810 18724
spec 53 112 2293
refl 20808
law 20820
subst 20818 16498 112 20819 20821
subst 20811 20812 20806 20817 20822
* 127 313
+ 20809 8503
= 20824 20825
spec 18492 51 18493
spec 20826 5 20827
subst 20805 20808 20806 20823 20828
subst 20805 20806 20780 20807 20829
refl 20802
law 20831
subst 20804 20796 20780 20830 20832
+ 1 20799
= 20800 20834
= 20798 1
+ 52 64
+ 5438 8700
+ 1 8700
= 20838 20839
refl 20837
law 20841
subst 20840 52 1 3874 20842
spec 15790 5 15791
subst 20836 20837 20788 20843 20844
refl 20797
law 20846
subst 20835 20795 20788 20845 20847
subst 20801 20802 20789 20833 20848
* 20785 1
+ 59 8503
= 20850 20851
spec 79 112 15801
spec 20852 2301 20853
subst 20787 20797 20789 20849 20854
subst 20787 20789 20782 20794 20855
* 2852 6
* 20785 168
= 20858 20850
refl 20857
law 20860
subst 20859 6 2301 18193 20861
spec 16101 1 16102
subst 20775 113 2852 20863 20777
subst 20758 20857 20784 20862 20864
subst 20758 20784 20782 20856 20865
subst 20783 20756 20782 20866 20777
+ 20780 20788
+ 8035 127
+ 20869 18414
= 20870 1
+ 64 112
+ 1 20872
+ 7988 20873
+ 8700 127
+ 5 20875
+ 8035 20876
= 20877 1
+ 7988 20872
+ 1 20879
+ 8035 20875
+ 5 20881
= 20882 8
+ 8035 8787
+ 8700 17626
= 20884 20885
spec 18616 64 18617
spec 20886 112 20887
refl 20880
law 20889
subst 20883 20879 20781 20888 20890
spec 18616 1 18617
spec 17628 20872 20892
subst 20878 20880 20782 20891 20893
+ 112 20788
+ 7988 20895
+ 127 18414
+ 8035 20897
= 20898 17626
= 20897 1
+ 112 64
+ 1 20901
+ 127 8700
+ 5 20903
= 20904 8
spec 16101 64 16102
refl 20902
law 20907
subst 20905 20901 20872 20906 20908
spec 16122 64 16123
subst 20900 20902 20873 20909 20910
refl 20896
law 20912
subst 20899 20895 20873 20911 20913
+ 20869 1
+ 8035 128
= 20915 20916
+ 7990 5
+ 20918 1
= 20919 18612
all 20920
spec 23 7988 2293
spec 20921 112 20922
spec 20917 20788 20923
subst 20871 20896 20874 20914 20924
subst 20871 20874 20782 20894 20925
+ 20780 19380
+ 20869 20094
= 20928 20915
= 20094 1
= 20094 59
subst 20931 6 2301 18193 20732
subst 20930 20795 20788 20845 20932
refl 20927
law 20934
subst 20929 19380 20788 20933 20935
= 20754 20741
= 20753 1
= 20753 8503
subst 20939 6 2301 18193 20771
subst 20938 20796 20780 20830 20940
refl 20738
law 20942
subst 20937 20678 20780 20941 20943
subst 20755 20927 20868 20936 20944
subst 20755 20868 20782 20926 20945
subst 20755 20782 20756 20867 20946
subst 20755 20756 20739 20779 20947
mp 20740 20752 20948
mp 20712 20737 20949
mp 3892 2293 20950
intro 20951
gen 20952
mp 116 2293 20953
intro 20954
dne 20955
intro 20956
intro 20957
gen 20958
gen 20959
gen 20960
mp 227 20711 20961
intro 20962
+ 5 193
= 20964 0
imp 20965 3091
imp 217 20966
all 20967
= 2600 0
imp 20969 1434
ind 217
mp 20970 20971 2621
= 9 0
nz 8
law 20974
s 18
= 20976 1
+ 17 6
= 1 20978
addS 5 1
law 20980
refl 20964
law 20982
subst 20979 20964 9 20981 20983
subst 20977 20964 0 2293 20984
mp 20973 20975 20985
intro 20986
dne 20987
intro 20988
intro 20989
gen 20990
mp 20968 20972 20991
gen 20992
mp 219 20963 20993
intro 20994
spec 12701 1 12702
mp 108 20996 2293
mp 187 20997 2293
mp 186 10075 20998
mp 204 20999 2293
mp 5208 10059 21000
intro 21001
dne 21002
intro 21003
intro 21004
gen 21005
gen 21006
mp 215 20995 21007
intro 21008
mp 192 19695 2293
spec 1303 1 2293
= 4002 1
= 1 133
refl 135
law 21014
subst 21013 135 17 2293 21015
subst 3916 17 135 21016 3918
= 4002 128
+ 51 2852
+ 112 193
+ 127 6
= 1 21021
= 21021 1
+ 112 313
+ 127 2301
= 21025 1
+ 51 113
+ 51 6967
= 21028 313
refl 21027
law 21030
subst 21029 113 2852 20863 21031
+ 127 313
+ 51 128
= 21033 21034
spec 16113 51 16114
spec 21035 1 21036
subst 21026 21027 21019 21032 21037
= 21021 128
refl 21020
law 21040
subst 21039 193 313 3338 21041
subst 21023 21024 21019 21038 21042
subst 21022 21020 21019 21043 21041
+ 2043 1
+ 3370 5
= 21046 1
+ 3370 1
= 21048 21034
spec 6469 112 6470
spec 21049 1 21050
subst 21047 21027 21019 21032 21051
= 4002 13
refl 740
law 21054
subst 21053 380 2043 16658 21055
subst 21012 21045 21019 21052 21056
subst 21012 21019 21020 21044 21057
subst 21018 193 5 18934 21058
subst 21012 135 17 21017 21059
mp 1264 21011 21060
intro 21061
mp 1305 2293 21062
intro 21063
gen 21064
mp 196 21010 21065
intro 21066
dne 21067
mp 1267 2293 21068
intro 21069
= 112 113
= 1 5250
refl 5242
law 21073
subst 21072 5242 17 18562 21074
subst 21071 0 1 19698 21075
subst 3896 25 5 2293 21076
mp 37 2293 21077
intro 21078
dne 21079
mp 1267 2293 21080
intro 21081
mp 192 21070 21082
intro 21083
dne 21084
mp 1267 2293 21085
intro 21086
gen 21087
mp 107 2293 21088
intro 21089
dne 21090
intro 21091
intro 21092
gen 21093
gen 21094
mp 211 21009 21095
intro 21096
= 8 168
imp 21098 89
all 21099
imp 21100 89
imp 238 21101
all 21102
imp 206 21103
all 21104
imp 97 89
imp 21106 3223
all 21107
ind 206
mp 97 2293 17254
intro 21110
dne 21111
intro 21112
gen 21113
mp 21108 21109 21114
= 25 380
imp 21116 89
all 21117
imp 21118 89
spec 175 1 2293
spec 174 17 21120
spec 20673 1 2293
= 637 6
imp 21123 89
all 21124
imp 21125 89
imp 710 21126
spec 175 17 2293
spec 21127 1 21128
mp 121 21129 2293
subst 3901 193 5 18934 21130
mp 1267 2293 21131
intro 21132
mp 369 21122 21133
mp 361 21121 21134
subst 20081 193 5 18934 21135
mp 21119 2293 21136
intro 21137
gen 21138
mp 196 21010 21139
intro 21140
dne 21141
mp 21101 2293 21142
intro 21143
spec 97 6 2293
subst 20015 0 1 19698 21145
mp 21101 2293 21146
intro 21147
mp 192 21144 21148
intro 21149
dne 21150
intro 21151
gen 21152
intro 21153
gen 21154
mp 21105 21115 21155
mp 207 21097 21156
intro 21157
imp 3091 89
= 6 193
imp 21160 89
all 21161
imp 21162 89
imp 21159 21163
imp 198 21164
all 21165
imp 1434 89
= 0 193
imp 21168 89
all 21169
imp 21170 89
imp 21167 21171
ind 198
mp 1434 2293 2620
intro 21174
dne 21175
intro 21176
mp 21172 21173 21177
= 193 193
spec 21161 1 2293
mp 21179 21180 3340
intro 21181
intro 21182
intro 21183
gen 21184
mp 21166 21178 21185
mp 199 21158 21186
intro 21187
spec 110 1 2293
spec 109 5 21189
subst 2291 5 1 2293 4989
mp 2127 21190 21191
mp 204 10076 21192
mp 5208 10059 21193
intro 21194
intro 21195
gen 21196
gen 21197
mp 190 21188 21198
intro 21199
nz 1
law 21201
= 20964 2608
+ 1 6
= 21204 2600
= 6 0
imp 21205 21206
+ 1 168
= 21208 13
= 168 5
imp 21209 21210
all 21211
spec 46 193 2293
spec 21212 0 21213
spec 21207 5 21214
= 20978 1
= 1 5242
refl 2608
law 21218
subst 21217 2608 5 5433 21219
subst 18166 5 2608 21220 2293
+ 17 2301
= 21222 1
+ 17 313
= 21224 18176
spec 15956 51 15957
spec 21225 1 21226
subst 21223 6467 18163 18174 21227
= 20978 25
subst 21229 193 313 3338 20983
subst 21216 17112 18163 21228 21230
subst 21216 18163 7 18198 21231
subst 21216 7 2608 21221 21232
mp 21203 21215 21233
mp 3091 21202 21234
mp 89 2293 21235
intro 21236
gen 21237
mp 179 2293 21238
intro 21239
dne 21240
intro 21241
gen 21242
mp 182 21200 21243
intro 21244
spec 20354 1 2293
+ 380 5
= 21247 193
subst 2861 25 5 2293 2873
subst 2291 5 25 21249 4989
= 21247 1
+ 51 42
s 25
s 135
= 1 21254
= 21254 1
+ 42 51
+ 5 112
+ 21258 51
= 21259 1
+ 1 18167
spec 17113 17 17115
+ 1 2296
+ 5 2314
= 21264 8
refl 21263
law 21266
subst 21265 2296 18167 18557 21267
+ 21258 1
= 21269 15954
spec 22 17 15677
spec 21270 51 21271
subst 21260 21263 21261 21268 21272
subst 21260 21261 21252 21262 21273
s 42
= 1 21259
+ 42 0
s 21277
+ 21258 0
s 21279
= 21280 193
add0 42
law 21282
refl 21278
law 21284
subst 21281 21277 42 21283 21285
addS 42 0
law 21287
subst 21260 21278 21275 21286 21288
refl 21257
law 21290
subst 21276 21257 21275 21289 21291
= 21254 193
spec 13535 1 13536
refl 21253
law 21295
subst 21293 25 42 21294 21296
subst 21256 21275 21257 21292 21297
subst 21256 21257 21252 21274 21298
subst 21255 21253 21252 21299 21296
+ 2043 5
= 21301 1
+ 51 135
= 21303 313
refl 18176
law 21305
subst 21304 25 42 21294 21306
= 21045 21027
spec 6469 17 6470
spec 21308 1 21309
subst 21302 18176 21252 21307 21310
= 21247 13
refl 169
law 21313
subst 21312 168 18167 18572 21314
subst 21251 18175 21252 21311 21315
subst 21251 21252 21253 21300 21316
subst 21248 25 5 21250 21317
mp 170 21246 21318
intro 21319
mp 20356 2293 21320
intro 21321
gen 21322
mp 107 2293 21323
intro 21324
dne 21325
intro 21326
gen 21327
gen 21328
mp 176 21245 21329
intro 21330
spec 130 1 2293
+ 113 5
= 21333 18
= 6968 113
= 6967 112
imp 21335 21336
= 13239 8
= 13238 5
imp 21338 21339
all 21340
spec 40 113 2293
spec 21341 17 21342
spec 21337 5 21343
+ 6967 17
= 21345 1
+ 1 21258
+ 133 5
= 1 21348
= 21348 1
+ 17 127
+ 21351 5
= 21352 1
+ 5 2852
spec 32 112 15972
+ 17 6967
= 21356 25
refl 15954
law 21358
subst 21357 113 2852 20863 21359
+ 21351 1
+ 17 128
= 21361 21362
spec 15636 112 15637
spec 21363 1 21364
subst 21353 15954 21354 21360 21365
subst 21353 21354 21347 21355 21366
= 21348 13
spec 16101 5 16102
refl 159
law 21370
subst 21368 135 21258 21369 21371
subst 21350 21269 21347 21367 21372
subst 21349 159 21347 21373 21371
+ 2852 5
+ 20785 17
= 21376 1
+ 1 135
+ 5 133
= 21379 8
refl 21378
law 21381
subst 21380 135 21258 21369 21382
+ 20785 1
= 21384 16121
spec 22 112 15677
spec 21385 5 21386
subst 21377 21378 21347 21383 21387
= 21345 42
refl 21333
law 21390
subst 21389 113 2852 20863 21391
subst 21346 21375 21347 21388 21392
subst 21346 21347 159 21374 21393
subst 21346 159 18 2293 21394
mp 21334 21344 21395
mp 114 21332 21396
intro 21397
mp 132 2293 21398
intro 21399
gen 21400
mp 162 2293 21401
intro 21402
dne 21403
intro 21404
gen 21405
gen 21406
gen 21407
mp 167 21331 21408
intro 21409
+ 8492 1
= 21411 146
imp 21412 89
all 21413
imp 21414 89
+ 8494 1
= 21416 8492
imp 21417 89
all 21418
imp 21419 89
+ 7988 8503
+ 8492 21421
= 21422 146
spec 21418 21421 2293
+ 8035 64
+ 8494 21425
= 21426 6915
= 1 15534
refl 553
law 21429
subst 21428 553 127 2293 21430
subst 10926 127 553 21431 11065
* 15534 5
+ 8035 21433
+ 8494 21434
* 15534 1
= 21435 21436
= 1 6967
refl 113
law 21439
subst 21438 113 17 2293 21440
subst 3916 17 113 21441 3918
= 21435 1
+ 7988 7990
+ 8553 21444
+ 64 21445
* 553 113
* 15534 6967
= 1 21448
= 21448 1
+ 5 446
* 21451 2852
+ 17 590
* 21453 20785
= 21454 1
+ 64 7988
+ 8553 7990
+ 21456 21457
+ 8700 8035
+ 8555 8007
+ 21459 21460
= 21461 1
+ 7988 21457
+ 64 21463
+ 8035 21460
+ 8700 21465
= 21466 8787
+ 8035 15608
+ 8555 17626
= 21468 21469
spec 18616 8553 18617
spec 21470 7990 21471
refl 21464
law 21473
subst 21467 21463 21445 21472 21474
+ 21459 1
= 21476 20885
spec 9714 7988 9715
spec 21477 21457 21478
subst 21462 21464 21446 21475 21479
* 5 2852
* 446 2852
+ 21481 21482
* 17 20785
* 590 20785
+ 21484 21485
= 21486 1
+ 21456 21482
+ 21459 21485
= 21489 21476
= 21485 1
+ 8562 8492
+ 8564 8494
= 21493 1
+ 8553 8492
+ 8555 8494
= 21496 15608
refl 21495
law 21498
subst 21497 8492 7990 8497 21499
+ 1 8494
= 21493 21501
refl 21492
law 21503
subst 21502 8562 8553 8568 21504
subst 21494 21495 21457 21500 21505
* 590 8
+ 8564 6859
= 21507 21508
spec 8643 1 8644
spec 21509 112 21510
subst 21491 21492 21457 21506 21511
refl 21488
law 21513
subst 21490 21482 21457 21512 21514
+ 1 21485
= 21486 21516
= 21484 1
+ 59 7988
+ 69 8035
= 21520 18436
refl 21519
law 21522
subst 21521 59 64 8801 21523
spec 72 112 9236
subst 21518 21519 21456 21524 21525
refl 21483
law 21527
subst 21517 21481 21456 21526 21528
subst 21487 21488 21458 21515 21529
* 21453 1
+ 70 6859
= 21531 21532
spec 8835 446 8836
spec 21533 2852 21534
subst 21455 21483 21458 21530 21535
subst 21455 21458 21446 21480 21536
* 21451 113
* 21453 6967
= 21539 21531
refl 21538
law 21541
subst 21540 113 2852 20863 21542
* 1 6967
= 21448 21544
spec 6570 5 6571
refl 21447
law 21547
subst 21545 553 21451 21546 21548
subst 21450 21538 21452 21543 21549
subst 21450 21452 21446 21537 21550
subst 21449 21447 21446 21551 21548
+ 8553 7988
+ 64 21553
+ 7990 21554
+ 8555 8035
+ 8700 21556
+ 8007 21557
= 21558 1
+ 7990 21553
+ 64 21560
+ 8007 21556
+ 8700 21562
= 21563 8787
= 21562 1
+ 7990 7988
+ 8553 21566
+ 8007 8035
+ 8555 21568
= 21569 15608
+ 8007 1
+ 1 8007
= 21571 21572
spec 15 7990 2293
spec 21573 7988 21574
refl 21567
law 21576
subst 21570 21566 21444 21575 21577
+ 8007 15608
+ 8555 21571
= 21579 21580
+ 8029 8
+ 8029 1
+ 5 21583
= 21582 21584
all 21585
spec 34 7990 2293
spec 21586 8553 21587
spec 21581 7988 21588
subst 21565 21567 21445 21578 21589
refl 21561
law 21591
subst 21564 21560 21445 21590 21592
+ 8007 8787
+ 8700 21571
= 21594 21595
spec 21586 64 21587
spec 21596 21553 21597
subst 21559 21561 21446 21593 21598
* 553 1
+ 7988 21600
+ 7990 21601
+ 8007 21434
= 21603 21571
= 21434 1
+ 64 8553
+ 7988 21606
+ 8700 8555
+ 8035 21608
= 21609 1
+ 7988 8553
+ 64 21611
+ 8035 8555
+ 8700 21613
= 21614 8787
spec 18437 8553 18438
refl 21612
law 21617
subst 21615 21611 21553 21616 21618
spec 20886 8553 20887
subst 21610 21612 21554 21619 21620
= 21434 17626
= 21433 1
* 21451 1
* 21453 5
= 21625 1
+ 59 8562
+ 69 8564
= 21628 1
+ 64 8562
+ 8700 8564
= 21631 8787
refl 21630
law 21633
subst 21632 8562 8553 8568 21634
= 21628 9250
refl 21627
law 21637
subst 21636 59 64 8801 21638
subst 21629 21630 21606 21635 21639
spec 21533 1 21534
subst 21626 21627 21606 21640 21641
= 21433 64
refl 21600
law 21644
subst 21643 553 21451 21546 21645
subst 21623 21624 21606 21642 21646
refl 21601
law 21648
subst 21622 21600 21606 21647 21649
subst 21605 21607 21554 21621 21650
refl 21602
law 21652
subst 21604 21601 21554 21651 21653
+ 1 21434
= 21435 21655
+ 8492 21601
refl 21657
law 21658
subst 21656 8492 7990 8497 21659
subst 21443 21602 21555 21654 21660
subst 21443 21555 21446 21599 21661
subst 21443 21446 21447 21552 21662
subst 21437 113 17 21442 21663
subst 21427 553 127 21432 21664
mp 21423 21424 21665
intro 21666
mp 21420 2293 21667
intro 21668
gen 21669
mp 116 2293 21670
intro 21671
dne 21672
mp 21415 2293 21673
intro 21674
gen 21675
mp 131 2293 21676
intro 21677
dne 21678
intro 21679
intro 21680
gen 21681
gen 21682
gen 21683
gen 21684
mp 158 21410 21685
intro 21686
= 2457 133
imp 21688 89
all 21689
imp 21690 89
= 2438 1177
imp 21692 89
all 21693
imp 21694 89
+ 1177 8
= 21696 133
spec 21693 8 2293
+ 2431 18
= 21699 2852
+ 15534 1
= 21699 21701
= 21699 1
+ 112 446
+ 5 21704
+ 1 21705
+ 553 113
+ 15534 6967
= 1 21708
= 21708 1
+ 21451 2852
+ 21453 20785
= 21712 1
+ 1 21704
+ 5 21714
spec 32 21704 15972
+ 446 2852
+ 5 21717
+ 590 20785
+ 17 21719
= 21720 25
= 21719 1
+ 1 1177
+ 5 2431
= 21724 8
spec 6570 112 6571
refl 21723
law 21727
subst 21725 1177 21704 21726 21728
+ 590 8
+ 5 1030
= 21730 21731
spec 6432 1 6433
spec 21732 112 21733
subst 21722 21723 21714 21729 21734
refl 21718
law 21736
subst 21721 21717 21714 21735 21737
+ 21453 1
+ 17 1030
= 21739 21740
spec 15636 446 15637
spec 21741 2852 21742
subst 21713 21718 21715 21738 21743
subst 21713 21715 21706 21716 21744
+ 21451 113
+ 21453 6967
= 21747 21739
refl 21746
law 21749
subst 21748 113 2852 20863 21750
+ 1 6967
= 21708 21752
refl 21707
law 21754
subst 21753 553 21451 21546 21755
subst 21710 21746 21711 21751 21756
subst 21710 21711 21706 21745 21757
subst 21709 21707 21706 21758 21755
+ 21704 13
+ 127 590
+ 21761 15686
= 21762 1
+ 1 21451
+ 112 21764
+ 5 21453
+ 127 21766
= 21767 1
+ 112 21451
+ 1 21769
+ 127 21453
+ 5 21771
= 21772 8
+ 127 25
= 21774 21362
spec 16113 5 16114
spec 21775 446 21776
refl 21770
law 21778
subst 21773 21769 21705 21777 21779
spec 16122 21451 16123
subst 21768 21770 21706 21780 21781
+ 446 13
+ 112 21783
+ 590 15686
+ 127 21785
= 21786 128
= 21785 1
+ 1 553
+ 5 15534
= 21790 8
refl 21789
law 21792
subst 21791 553 21451 21546 21793
spec 21732 5 21733
subst 21788 21789 21764 21794 21795
refl 21784
law 21797
subst 21787 21783 21764 21796 21798
+ 21761 1
+ 127 1030
= 21800 21801
+ 553 1
= 21803 16110
all 21804
spec 23 112 2293
spec 21805 446 21806
spec 21802 13 21807
subst 21763 21784 21765 21799 21808
subst 21763 21765 21706 21782 21809
+ 21704 8
+ 21761 18
= 21812 21800
refl 21811
law 21814
subst 21813 8 13 15914 21815
+ 1 18
= 21699 21817
refl 21696
law 21819
subst 21818 1177 21704 21726 21820
subst 21703 21811 21760 21816 21821
subst 21703 21760 21706 21810 21822
subst 21703 21706 21707 21759 21823
subst 21702 113 17 21442 21824
subst 21700 553 127 21432 21825
mp 21697 21698 21826
intro 21827
mp 21695 2293 21828
intro 21829
gen 21830
mp 116 2293 21831
intro 21832
dne 21833
mp 21691 2293 21834
intro 21835
gen 21836
mp 131 2293 21837
intro 21838
dne 21839
intro 21840
intro 21841
gen 21842
gen 21843
gen 21844
gen 21845
mp 145 21687 21846
intro 21847
= 6969 17
spec 20276 8 2293
+ 446 18
= 21851 1
= 21851 13
= 1 13238
subst 21854 6967 112 2293 13363
subst 5034 112 6967 21855 5036
+ 1 20785
+ 13238 5
= 1 21858
= 21858 1
+ 13532 5
= 21861 1
+ 5 11041
spec 32 127 15972
+ 17 553
= 21865 25
spec 9694 1 9695
refl 16121
law 21868
subst 21866 128 11041 21867 21869
+ 13532 1
+ 17 2516
= 21871 21872
spec 15636 127 15637
spec 21873 1 21874
subst 21862 16121 21863 21870 21875
subst 21862 21863 21857 21864 21876
= 21858 13
spec 9694 5 9695
refl 6968
law 21880
subst 21878 6967 20785 21879 21881
subst 21860 21384 21857 21877 21882
subst 21859 6968 21857 21883 21881
+ 127 13
+ 446 15686
= 21886 1
+ 5 13238
= 21888 8
refl 21752
law 21890
subst 21889 6967 20785 21879 21891
all 21732
spec 34 127 2293
spec 21893 1 21894
spec 16112 5 21895
subst 21887 21752 21857 21892 21896
= 21851 2516
refl 6969
law 21899
subst 21898 8 13 15914 21900
subst 21852 21885 21857 21897 21901
subst 21852 21857 6968 21884 21902
subst 21853 6967 112 21856 21903
subst 21852 113 17 21442 21904
mp 21849 21850 21905
intro 21906
mp 20278 2293 21907
intro 21908
gen 21909
mp 116 2293 21910
intro 21911
dne 21912
mp 2643 2293 21913
intro 21914
gen 21915
mp 116 2293 21916
intro 21917
dne 21918
intro 21919
intro 21920
gen 21921
gen 21922
gen 21923
mp 126 21848 21924
intro 21925
spec 106 0 2293
= 5242 1
subst 21928 5 1 2293 5433
mp 2609 21927 21929
intro 21930
intro 21931
gen 21932
gen 21933
mp 111 21926 21934
intro 21935
= 3321 193
spec 100 51 2293
subst 3325 313 193 3341 3323
mp 21937 21938 21939
intro 21940
gen 21941
mp 103 21936 21942
intro 21943
spec 95 1 2293
spec 3 1 2293
mp 3 21945 21946
intro 21947
gen 21948
mp 98 21944 21949
intro 21950
= 2600 1
spec 90 0 2293
mp 21952 21953 2615
intro 21954
gen 21955
mp 93 21951 21956
intro 21957
* 69 193
* 17 221
= 21959 21960
imp 84 21961
all 21962
* 1 0
* 5 21964
= 1496 21965
ind 84
* 69 0
= 21968 1
* 5 0
* 17 0
= 21971 70
= 1 21970
mul0 1
law 21974
refl 21964
law 21976
subst 21973 21964 0 21975 21977
refl 21970
law 21979
subst 21972 0 21964 21978 21980
= 1 21971
mul0 5
law 21983
subst 21982 21970 0 21984 21980
subst 10101 21970 21965 21981 21985
mul0 59
law 21987
subst 21969 0 21965 21986 21988
mp 21966 21967 21989
* 430 6
= 21991 1
+ 82 69
* 430 5
+ 21994 430
= 21995 1
+ 83 69
+ 18857 430
= 21998 1
+ 59 5
* 17 22000
+ 69 17
* 112 22002
= 22003 335
= 1 20759
mulS 5 1
law 22006
refl 221
law 22008
subst 22005 221 22000 22007 22009
refl 22001
law 22011
subst 22004 22000 221 22010 22012
= 1 22003
+ 69 1
* 112 22015
+ 18857 335
= 22016 22017
spec 16512 59 16513
spec 22018 5 22019
subst 22014 22001 21997 22020 22012
subst 21999 22001 21960 22013 22021
= 21995 17972
refl 21993
law 22024
subst 22023 82 83 2293 22025
subst 21996 21997 21960 22022 22026
mulS 69 1
law 22028
subst 21992 21993 21960 22027 22029
intro 22030
gen 22031
mp 21963 21990 22032
gen 22033
gen 22034
mp 87 21958 22035
intro 22036
* 2209 5
= 22038 1
* 1 18
* 5 2209
= 22041 1
+ 8798 64
+ 7988 8700
= 22044 1
+ 70 64
+ 148 8700
+ 148 1
= 22047 22048
spec 66 1 2293
spec 65 5 22050
refl 22046
law 22052
subst 22049 64 59 22051 22053
= 22044 20839
spec 65 17 22050
refl 22043
law 22057
subst 22055 8798 70 22056 22058
subst 22045 22046 77 22054 22059
* 5 113
+ 7988 59
= 22061 22062
spec 73 17 15776
spec 22063 5 22064
subst 22042 22043 77 22060 22065
* 2209 1
* 1 2209
= 22067 22068
spec 66 18 2293
spec 22069 1 22070
subst 22039 22040 77 22066 22071
gen 22072
gen 22073
gen 22074
mp 81 22037 22075
intro 22076
* 17 20964
+ 69 220
= 22078 22079
imp 72 22080
all 22081
* 5 2600
+ 59 21970
= 22083 22084
ind 72
* 17 2608
= 22087 1
= 69 1
+ 59 0
+ 69 0
= 22091 22015
refl 22090
law 22093
subst 22092 0 21970 21985 22094
= 1 22091
add0 59
law 22097
subst 22096 22090 59 22098 22094
subst 22089 22090 22084 22095 22099
= 22087 70
refl 22083
law 22102
subst 22101 2600 1 2615 22103
subst 22088 59 22084 22100 22104
mp 22085 22086 22105
* 112 20978
= 22107 1
* 17 9
* 112 20976
= 22110 1
+ 68 17
* 112 18
+ 22113 112
= 22114 1
+ 71 17
+ 430 148
+ 22117 112
= 22118 1
+ 70 17
+ 69 22120
+ 148 112
+ 430 22122
+ 430 1
= 22123 22124
mulS 17 1
law 22126
subst 20679 220 22120 22127 20681
refl 22121
law 22129
subst 22125 22120 220 22128 22130
+ 22117 1
+ 430 22048
= 22132 22133
+ 10741 5
+ 22135 1
+ 10741 8
= 22136 22137
all 22138
spec 23 69 2293
spec 22139 70 22140
spec 22134 17 22141
subst 22119 22121 22079 22131 22142
= 22114 2852
refl 22112
law 22145
subst 22144 68 71 2293 22146
subst 22115 22116 22079 22143 22147
mulS 17 8
law 22149
subst 22111 22112 22079 22148 22150
= 22107 335
refl 22078
law 22153
subst 22152 20964 9 20981 22154
subst 22108 22109 22079 22151 22155
intro 22156
gen 22157
mp 22082 22106 22158
gen 22159
gen 22160
mp 75 22077 22161
intro 22162
= 221 19718
imp 65 22164
all 22165
= 21964 48
ind 65
= 21970 1
* 0 5
= 1 22170
spec 49 1 2293
refl 48
law 22173
subst 22171 48 0 22172 22174
subst 22169 0 48 22175 21975
mp 22167 22168 22176
= 20759 1
= 22002 1
+ 64 5
= 1 12717
spec 62 1 2293
spec 61 5 22182
refl 19718
law 22184
subst 22181 19718 22180 22183 22185
= 22002 42
refl 22000
law 22188
subst 22187 59 64 2293 22189
subst 22179 22180 19718 22186 22190
subst 22178 22000 19718 22191 22007
intro 22192
gen 22193
mp 22166 22177 22194
gen 22195
mp 67 22163 22196
intro 22197
* 6 193
+ 221 193
= 22199 22200
imp 61 22201
all 22202
+ 21964 0
= 19841 22204
ind 61
= 19845 1
+ 21970 0
= 1 22208
add0 21964
law 22210
refl 22204
law 22212
subst 22209 22204 21964 22211 22213
subst 10101 21964 22204 22214 21978
subst 22207 0 22204 22215 19849
mp 22205 22206 22216
* 168 6
= 22218 1
+ 278 168
= 22220 1
+ 60 6
+ 69 5
+ 22223 168
= 22224 1
+ 60 5
s 22226
+ 22223 17
s 22228
= 22229 1
+ 22000 1
s 22231
+ 22002 5
s 22233
= 22234 1
+ 22000 193
+ 22002 6
= 22237 21204
refl 22236
law 22239
subst 22238 22000 221 22010 22240
= 1 22237
addS 22000 1
law 22243
subst 22242 22236 22232 22244 22240
subst 22235 22236 22200 22241 22245
= 22229 193
+ 22223 1
+ 22015 5
= 22248 22249
+ 523 1
+ 22124 5
= 22251 22252
all 22253
spec 29 59 2293
spec 22254 1 22255
spec 22250 5 22256
refl 22227
law 22258
subst 22247 22226 22231 22257 22259
subst 22230 22232 22200 22246 22260
addS 60 5
law 22262
subst 22225 22227 22200 22261 22263
= 22220 21208
subst 22265 58 60 2293 19969
subst 22221 22222 22200 22264 22266
mulS 6 1
law 22268
subst 22219 19967 22200 22267 22269
intro 22270
gen 22271
mp 22203 22217 22272
gen 22273
mp 63 22198 22274
intro 22275
* 51 193
= 22277 193
imp 56 22278
all 22279
* 51 0
= 22281 0
ind 56
mul0 51
law 22284
mp 22282 22283 22285
* 51 6
= 22287 1
+ 55 51
+ 244 51
= 22290 1
+ 55 0
s 22292
+ 244 0
s 22294
= 22295 1
s 55
= 245 193
refl 22297
law 22299
subst 22298 55 1 2293 22300
= 22295 193
add0 55
law 22303
refl 22293
law 22305
subst 22302 22292 55 22304 22306
subst 22296 22297 193 22301 22307
addS 55 0
law 22309
subst 22291 22293 193 22308 22310
mulS 51 1
law 22312
subst 22288 22289 193 22311 22313
intro 22314
gen 22315
mp 22280 22286 22316
mp 57 22276 22317
intro 22318
= 5438 1
+ 21964 1
+ 21970 5
= 22322 1
= 22322 13
refl 22321
law 22325
subst 22324 21964 0 21975 22326
subst 22323 2 1 21946 22327
mulS 1 0
law 22329
subst 22320 22321 1 22328 22330
gen 22331
mp 54 22319 22332
intro 22333
* 0 193
= 22335 0
imp 49 22336
all 22337
* 0 0
= 22339 0
ind 49
mul0 0
law 22342
mp 22340 22341 22343
* 0 6
= 22345 1
+ 48 0
+ 22170 0
= 22348 1
add0 48
law 22350
subst 22349 48 0 2293 22351
mulS 0 1
law 22353
subst 22346 22347 0 22352 22354
intro 22355
gen 22356
mp 22338 22344 22357
mp 50 22334 22358
intro 22359
= 113 25
imp 22361 3892
= 128 8
imp 22363 20692
all 22364
spec 40 17 2293
spec 22365 5 22366
spec 22362 1 22367
= 21258 1
spec 14 5 3322
subst 22369 13 8 22370 2293
subst 2546 42 8 22371 21294
mp 36 22368 22372
intro 22373
gen 22374
gen 22375
gen 22376
mp 47 22360 22377
intro 22378
+ 17 193
= 22380 20964
imp 22381 37
imp 38 22382
all 22383
= 2608 2600
imp 22385 104
ind 38
subst 21928 2600 1 2615 2293
subst 2886 2608 1 22388 21220
intro 22389
mp 22386 22387 22390
= 21253 9
inj 25 8
law 22393
+ 112 6
= 22395 1
subst 22396 20964 9 20981 2293
= 1 22395
addS 17 1
law 22399
refl 22380
law 22401
subst 22398 22380 21253 22400 22402
subst 21256 22380 9 22397 22403
mp 22392 22394 22404
mp 36 2293 22405
intro 22406
intro 22407
gen 22408
mp 22384 22391 22409
gen 22410
gen 22411
mp 41 22379 22412
intro 22413
+ 112 18
= 22415 1
+ 2209 5
= 22417 1
+ 15686 1
+ 17 112
+ 22420 1
= 22421 16373
spec 15636 17 15637
spec 22422 1 22423
= 22417 13
spec 13535 5 13536
refl 19
law 22427
subst 22425 18 15686 22426 22428
subst 22418 22419 31 22424 22429
= 1 22417
+ 2209 1
= 22432 16372
spec 6971 5 6972
spec 22433 1 22434
subst 22431 19 20 22435 22428
subst 22416 19 31 22430 22436
gen 22437
gen 22438
gen 22439
mp 35 22414 22440
intro 22441
+ 17 13
+ 135 17
= 1 22444
spec 6971 1 6972
spec 15635 5 22446
refl 26
law 22448
subst 22445 26 22443 22447 22449
= 22415 113
refl 20
law 22452
subst 22451 8 13 15914 22453
subst 22416 22443 26 22450 22454
subst 22418 20 26 22455 22435
gen 22456
gen 22457
gen 22458
mp 30 22442 22459
intro 22460
+ 18 193
+ 17 20964
= 22462 22463
imp 21 22464
all 22465
+ 8 0
+ 5 2600
= 22467 22468
ind 21
+ 18 0
= 22471 1
= 1 2608
refl 2600
law 22474
subst 22473 2600 1 2615 22475
subst 2851 1 2600 22476 5048
add0 8
law 22478
subst 22472 8 22468 22477 22479
mp 22469 22470 22480
+ 2209 6
= 22482 1
s 19
s 22417
= 22485 1
s 20
s 22415
= 22488 1
+ 17 9
+ 112 20976
= 22491 113
refl 22490
law 22493
subst 22492 9 20964 20984 22494
= 1 22491
addS 17 8
law 22497
subst 22496 22490 22487 22498 22494
subst 22489 22490 22463 22495 22499
= 22485 193
refl 22484
law 22502
subst 22501 19 20 2293 22503
subst 22486 22487 22463 22500 22504
addS 18 1
law 22506
subst 22483 22484 22463 22505 22507
intro 22508
gen 22509
mp 22466 22481 22510
gen 22511
gen 22512
mp 24 22461 22513
intro 22514
= 20964 18158
imp 14 22516
all 22517
= 2600 2
ind 14
= 1 3516
refl 2
law 22522
subst 22521 2 1 21946 22523
subst 2609 1 2 22524 2615
mp 22519 22520 22525
s 13
= 1 18161
spec 11 1 2293
spec 10 5 22529
subst 22528 18158 22527 22530 18204
= 20976 193
refl 9
law 22533
subst 22532 8 13 2293 22534
subst 20977 22527 18158 22531 22535
subst 21216 9 18158 22536 20981
intro 22537
gen 22538
mp 22518 22526 22539
gen 22540
mp 16 22515 22541
intro 22542
+ 6 193
s 20964
= 22544 22545
imp 10 22546
all 22547
+ 193 0
= 22549 3326
ind 10
+ 6 0
= 22552 1
subst 21160 1 2600 22476 3340
add0 193
law 22555
subst 22553 193 3326 22554 22556
mp 22550 22551 22557
+ 168 6
= 22559 1
s 7
s 18164
= 22562 1
s 9
s 20976
= 22565 193
refl 22564
law 22567
subst 22566 9 20964 20984 22568
= 22562 193
refl 22561
law 22571
subst 22570 7 9 2293 22572
subst 22563 22564 22545 22569 22573
addS 6 1
law 22575
subst 22560 22561 22545 22574 22576
intro 22577
gen 22578
mp 22548 22558 22579
gen 22580
mp 12 22543 22581
intro 22582
+ 0 193
= 22584 193
imp 3 22585
all 22586
+ 0 0
= 22588 0
ind 3
mp 22589 22590 5144
+ 0 6
= 22592 1
s 2
s 3516
= 22595 193
refl 22594
law 22597
subst 22596 2 1 2293 22598
addS 0 1
law 22600
subst 22593 22594 193 22599 22601
intro 22602
gen 22603
mp 22587 22591 22604
mp 4 22583 22605"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 9 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → (((Nat.succ 0) + n2) = (n0 + (Nat.succ 0)))) → ((((∀ n3 : Nat, ((((n0 + (Nat.succ 0)) + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((((Nat.succ 0) + n3) = n2) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ 0)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n1) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (n1 = n0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ 0) + n3) = (n0 + (Nat.succ 0)))) → (((Nat.succ 0) + n2) = (n0 + (Nat.succ 0)))) ∧ ((∃ n3 : Nat, (((n0 + (Nat.succ 0)) + n3) = (Nat.succ 0))) → (n2 = 0))) ∧ (((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ 0))) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, ((((Nat.succ 0) + n3) = n2) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ 0))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n1) = n4))))))))))))) → (n1 = n0)))) :=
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
