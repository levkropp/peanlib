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
+ 4 0
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n2
+ 11 0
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
= 27 0
imp 28 7
all 29
imp 30 7
= 25 0
imp 31 32
+ 0 2
= 34 25
imp 35 7
all 36
imp 37 7
+ 0 4
v n4
= 39 40
s 1
+ 42 2
* 1 25
s 44
= 43 45
imp 46 7
all 47
imp 48 7
* 2 45
+ 50 1
= 11 51
imp 52 7
all 53
imp 54 7
imp 55 7
imp 49 56
imp 57 7
s 11
+ 59 2
v n9
= 60 61
imp 62 7
all 63
imp 64 7
* 59 4
s 66
= 27 67
imp 68 7
all 69
imp 70 7
* 2 67
+ 72 25
= 40 73
imp 74 7
all 75
imp 76 7
imp 77 7
imp 71 78
imp 79 7
* 59 25
s 81
+ 82 2
s 59
* 84 4
s 85
= 83 86
imp 87 7
all 88
imp 89 7
* 2 86
+ 91 81
= 40 92
imp 93 7
all 94
imp 95 7
imp 96 7
imp 90 97
imp 98 7
imp 80 99
imp 65 100
all 101
all 102
v n5
s 104
+ 105 2
v n7
s 107
* 108 25
s 109
= 106 110
imp 111 7
all 112
imp 113 7
* 2 110
+ 115 104
= 11 116
imp 117 7
all 118
imp 119 7
imp 120 7
imp 114 121
imp 122 7
imp 123 7
imp 103 124
imp 125 7
imp 126 7
imp 58 127
imp 128 7
imp 129 7
all 130
imp 131 7
imp 132 7
all 133
imp 134 7
= 60 0
imp 136 7
all 137
imp 138 7
imp 139 100
all 140
all 141
s 40
+ 143 2
= 144 45
imp 145 7
all 146
imp 147 7
+ 50 40
= 11 149
imp 150 7
all 151
imp 152 7
imp 153 7
imp 148 154
imp 155 7
imp 156 7
imp 142 157
imp 158 7
imp 159 7
imp 58 160
imp 161 7
imp 162 7
all 163
imp 164 7
imp 165 7
all 166
imp 167 7
v n8
= 60 169
imp 170 7
all 171
imp 172 7
imp 173 100
all 174
all 175
s 4
+ 177 2
v n6
s 179
* 180 25
s 181
= 178 182
imp 183 7
all 184
imp 185 7
* 2 182
+ 187 4
= 11 188
imp 189 7
all 190
imp 191 7
imp 192 7
imp 186 193
imp 194 7
imp 195 7
imp 176 196
imp 197 7
imp 198 7
imp 58 199
imp 200 7
imp 201 7
all 202
imp 203 7
imp 204 7
all 205
imp 206 7
* 25 2
* 208 104
= 209 11
imp 210 7
imp 207 211
imp 212 7
imp 213 7
imp 168 214
imp 215 7
imp 216 7
imp 135 217
imp 218 7
imp 219 7
imp 41 220
imp 221 7
imp 222 7
all 223
imp 224 7
imp 225 7
all 226
imp 227 7
imp 228 7
all 229
imp 230 7
imp 231 7
all 232
imp 233 7
imp 38 234
imp 235 7
imp 33 236
imp 237 7
imp 238 7
imp 24 239
imp 240 7
imp 241 7
all 242
imp 243 7
= 2 1
imp 244 245
all 246
all 247"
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
imp 1251 1176
imp 1146 1434
imp 1249 1435
imp 1214 1436
imp 1178 1437
all 1438
all 1439
all 1440
all 1441
all 1442
all 1443
all 1444
= 7 0
imp 1446 89
all 1447
imp 1448 89
= 51 0
imp 1449 1450
+ 0 112
= 1452 127
= 169 798
imp 1454 89
all 1455
imp 1456 89
imp 1457 297
all 1458
all 1459
* 1022 5
s 1461
= 1046 1462
imp 1463 89
all 1464
imp 1465 89
* 1 1462
+ 1467 446
= 17 1468
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
imp 1466 1473
imp 1474 89
imp 1475 89
imp 1460 1476
imp 1477 89
imp 1478 89
imp 258 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
= 637 245
imp 1488 89
all 1489
imp 1490 89
+ 250 127
= 17 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 1491 1497
imp 1498 89
imp 1499 89
imp 300 1500
imp 1501 89
imp 1502 89
imp 258 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
* 59 51
= 1512 17
imp 1513 89
imp 1146 1514
imp 1515 89
imp 1516 89
imp 1511 1517
imp 1518 89
imp 1519 89
imp 1487 1520
imp 1521 89
imp 1522 89
imp 1453 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 97 1537
imp 1538 89
imp 1451 1539
imp 1540 89
all 1541
+ 112 0
= 313 1543
imp 1544 89
all 1545
imp 1546 89
+ 17 0
= 313 1548
imp 1547 1549
+ 1543 1
= 1551 51
imp 1552 89
all 1553
imp 1554 89
imp 1555 191
imp 1556 89
imp 1550 1557
imp 1558 89
imp 1449 1306
imp 1511 1378
imp 1561 89
imp 1562 89
imp 1487 1563
imp 1564 89
imp 1565 89
imp 1453 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 97 1580
imp 1581 89
imp 1560 1582
imp 1583 89
imp 1584 89
imp 1559 1585
imp 1586 89
imp 1587 89
all 1588
hyp
= 5 51
= 17 0
imp 262 1592
= 2 17
imp 1594 89
all 1595
imp 1596 89
= 1452 446
= 1046 1224
imp 1599 89
all 1600
imp 1601 89
+ 1229 446
= 17 1603
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
imp 1602 1608
imp 1609 89
imp 1610 89
imp 1221 1611
imp 1612 89
imp 1613 89
imp 258 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
* 59 590
= 1623 17
imp 1624 89
imp 1146 1625
imp 1626 89
imp 1627 89
imp 1511 1628
imp 1629 89
imp 1630 89
imp 1622 1631
imp 1632 89
imp 1633 89
imp 1598 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1597 1648
imp 1649 89
imp 1593 1650
imp 1651 89
imp 262 191
imp 1511 1272
imp 1654 89
imp 1655 89
imp 1622 1656
imp 1657 89
imp 1658 89
imp 1598 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1597 1673
imp 1674 89
imp 1653 1675
imp 1676 89
= 17 1
imp 1677 1678
imp 1652 1679
= 740 0
imp 1681 89
all 1682
imp 1683 89
imp 1684 1306
= 2 112
imp 1686 89
all 1687
imp 1688 89
= 1452 590
imp 1214 1563
imp 1691 89
imp 1692 89
imp 1690 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1689 1707
imp 1708 89
imp 1685 1709
imp 1710 89
imp 1684 191
imp 1214 1656
imp 1713 89
imp 1714 89
imp 1690 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1689 1729
imp 1730 89
imp 1712 1731
imp 1732 89
imp 1733 104
imp 1711 1734
all 1735
spec 1432 1 1590
spec 1431 0 1737
spec 1736 5 1738
spec 1680 51 1739
mp 1584 1740 1590
spec 1541 1 1590
mp 1541 1741 1742
intro 1743
mp 1584 1590 1590
intro 1745
intro 1746
mp 1586 1590 1747
intro 1748
dne 1749
mp 1584 1744 1750
intro 1751
mp 1559 1590 1590
intro 1753
intro 1754
mp 1586 1590 1755
intro 1756
dne 1757
mp 1559 1752 1758
intro 1759
mp 1587 1760 1590
mp 1591 1590 1761
intro 1762
gen 1763
mp 1589 1590 1764
intro 1765
dne 1766
intro 1767
gen 1768
gen 1769
intro 1770
spec 892 1 1590
imp 262 1450
imp 1622 1520
imp 1774 89
imp 1775 89
imp 1598 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1597 1790
imp 1791 89
imp 1773 1792
imp 1793 89
* 55 51
= 1795 1
+ 0 5
= 1797 5
+ 0 17
= 1799 17
= 1795 5
imp 1684 1450
imp 1214 1520
imp 1803 89
imp 1804 89
imp 1690 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1689 1819
imp 1820 89
imp 1802 1821
imp 1822 89
imp 1801 1823
imp 978 1824
imp 312 1825
imp 1016 1826
imp 1800 1827
= 1452 112
= 1046 1121
imp 1830 89
all 1831
imp 1832 89
+ 1126 446
= 17 1834
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
imp 1833 1839
imp 1840 89
imp 1841 89
imp 1119 1842
imp 1843 89
imp 1844 89
imp 258 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
= 637 0
imp 1854 89
all 1855
imp 1856 89
imp 1857 1450
= 2 127
imp 1859 89
all 1860
imp 1861 89
= 1452 597
imp 1348 1520
imp 1864 89
imp 1865 89
imp 1863 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1862 1880
imp 1881 89
imp 1858 1882
imp 1883 89
imp 1513 1884
imp 1146 1885
imp 1511 1886
imp 1853 1887
imp 1829 1888
all 1889
+ 0 127
= 1891 127
= 740 1462
imp 1893 89
all 1894
imp 1895 89
+ 1467 112
= 17 1897
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
imp 1896 1902
imp 1903 89
imp 1904 89
imp 1460 1905
imp 1906 89
imp 1907 89
imp 258 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
= 1046 0
imp 1917 89
all 1918
imp 1919 89
imp 1920 1450
= 2 446
imp 1922 89
all 1923
imp 1924 89
= 1452 765
= 169 1047
imp 1927 89
all 1928
imp 1929 89
imp 1930 297
all 1931
all 1932
s 1179
* 1934 5
s 1935
= 1046 1936
imp 1937 89
all 1938
imp 1939 89
* 1 1936
+ 1941 446
= 17 1942
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
imp 1940 1947
imp 1948 89
imp 1949 89
imp 1933 1950
imp 1951 89
imp 1952 89
imp 258 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 1961 1520
imp 1962 89
imp 1963 89
imp 1926 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1925 1978
imp 1979 89
imp 1921 1980
imp 1981 89
imp 1513 1982
imp 1916 1983
imp 1511 1984
imp 1487 1985
imp 1892 1986
all 1987
all 1988
+ 848 1
= 1990 0
imp 1991 89
all 1992
imp 1993 89
imp 1994 1450
= 2 590
imp 1996 89
all 1997
imp 1998 89
= 1452 798
= 1046 1087
imp 2001 89
all 2002
imp 2003 89
+ 1092 446
= 17 2005
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
imp 2004 2010
imp 2011 89
imp 2012 89
imp 1083 2013
imp 2014 89
imp 2015 89
imp 258 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 1520
imp 2025 89
imp 2026 89
imp 2000 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 1999 2041
imp 2042 89
imp 1995 2043
imp 2044 89
imp 1513 2045
imp 1146 2046
imp 1511 2047
imp 1622 2048
imp 1598 2049
all 2050
all 2051
all 2052
= 1023 0
imp 2054 89
all 2055
imp 2056 89
imp 2057 1028
= 2 597
imp 2059 89
all 2060
imp 2061 89
= 1452 1036
imp 1511 1152
imp 2064 89
imp 2065 89
imp 1075 2066
imp 2067 89
imp 2068 89
imp 2063 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2062 2083
imp 2084 89
imp 2058 2085
imp 2086 89
imp 1251 2087
imp 1146 2088
imp 1511 2089
imp 1214 2090
imp 1690 2091
all 2092
all 2093
all 2094
all 2095
= 1177 597
+ 1222 1
= 2098 590
imp 2099 89
all 2100
imp 2101 89
imp 2102 1028
= 1030 765
imp 2104 89
all 2105
imp 2106 89
= 1035 1179
v n16
= 169 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 297
all 2114
all 2115
s 1076
* 2117 5
s 2118
= 1046 2119
imp 2120 89
all 2121
imp 2122 89
* 1 2119
+ 2124 446
= 17 2125
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
imp 2123 2130
imp 2131 89
imp 2132 89
imp 2116 2133
imp 2134 89
imp 2135 89
imp 258 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 1155
imp 2145 89
imp 2146 89
imp 2108 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2107 2161
imp 2162 89
imp 2103 2163
imp 2164 89
imp 1251 2165
imp 1146 2166
imp 1249 2167
imp 1348 2168
imp 2097 2169
all 2170
all 2171
all 2172
all 2173
all 2174
spec 1444 5 1590
spec 2175 0 2176
spec 2096 51 2177
spec 2053 5 2178
spec 1989 1 2179
spec 1890 51 2180
spec 1828 1 2181
spec 3 5 1590
mp 1798 2182 2183
mp 847 2184 1590
mp 312 2185 1590
mp 847 2186 1590
* 244 51
= 2188 1
spec 53 1 1590
= 2188 52
spec 56 1 1590
refl 1795
law 2193
subst 2191 55 1 2192 2194
subst 2189 52 1 2190 2195
mp 1796 2187 2196
mp 1794 1590 2197
intro 2198
gen 2199
mp 891 1772 2200
intro 2201
dne 2202
gen 2203
mp 1542 1771 2204
intro 2205
= 1023 597
imp 2207 89
all 2208
imp 2209 89
spec 181 590 1590
= 2098 597
imp 2212 89
all 2213
imp 2214 89
+ 597 1
= 2216 5
imp 2217 89
all 2218
imp 2219 89
= 2098 5
imp 2221 89
all 2222
imp 2223 89
imp 2220 2224
imp 2215 2225
+ 1187 1
= 2227 17
imp 2228 89
all 2229
imp 2230 89
= 2227 5
imp 2232 89
all 2233
imp 2234 89
imp 108 2235
imp 2231 2236
all 2237
spec 125 848 1590
spec 2238 446 2239
spec 2226 590 2240
mp 1027 2241 1590
spec 1032 112 1590
mp 1178 2243 1590
intro 2244
mp 1034 2242 2245
mp 2210 2211 2246
intro 2247
dne 2248
intro 2249
mp 1029 1590 2250
+ 765 590
= 2252 798
= 637 1936
imp 2254 89
all 2255
imp 2256 89
+ 1941 127
= 17 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2257 2263
imp 2264 89
imp 2265 89
imp 1933 2266
imp 2267 89
imp 2268 89
imp 258 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
= 740 1189
imp 2278 89
all 2279
imp 2280 89
+ 1194 112
= 17 2282
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 2281 2287
imp 2288 89
imp 2289 89
imp 1186 2290
imp 2291 89
imp 2292 89
imp 258 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
* 59 597
= 2302 17
imp 2303 89
imp 2301 2304
imp 2305 89
imp 2306 89
imp 2277 2307
imp 2308 89
imp 2309 89
imp 2024 2310
imp 2311 89
imp 2312 89
imp 2253 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
spec 1170 112 1590
+ 597 446
= 2326 765
= 1023 1936
imp 2328 89
all 2329
imp 2330 89
+ 1941 597
= 17 2332
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 2331 2337
imp 2338 89
imp 2339 89
imp 1933 2340
imp 2341 89
imp 2342 89
imp 258 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
= 637 1323
imp 2352 89
all 2353
imp 2354 89
+ 1328 127
= 17 2356
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
imp 2355 2361
imp 2362 89
imp 2363 89
imp 1320 2364
imp 2365 89
imp 2366 89
imp 258 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
= 740 1224
imp 2376 89
all 2377
imp 2378 89
+ 1229 112
= 17 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 2379 2385
imp 2386 89
imp 2387 89
imp 1221 2388
imp 2389 89
imp 2390 89
imp 258 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
= 1623 127
imp 2400 89
imp 2399 2401
imp 2402 89
imp 2403 89
imp 2375 2404
imp 2405 89
imp 2406 89
imp 2351 2407
imp 2408 89
imp 2409 89
imp 2327 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
spec 2322 17 1590
+ 590 127
= 2420 597
= 1990 1323
imp 2422 89
all 2423
imp 2424 89
+ 1328 590
= 17 2426
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
imp 2425 2431
imp 2432 89
imp 2433 89
imp 1320 2434
imp 2435 89
imp 2436 89
imp 258 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
* 70 446
= 2446 112
imp 2447 89
imp 1916 2448
imp 2449 89
imp 2450 89
imp 1214 2451
imp 2452 89
imp 2453 89
imp 2445 2454
imp 2455 89
imp 2456 89
imp 2421 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
spec 2416 5 1590
spec 2460 1 1590
mp 1178 1590 1590
mp 1214 1590 1590
mp 1249 1590 1590
mp 1146 1590 1590
mp 1251 2468 1590
intro 2469
mp 1271 2467 2470
intro 2471
mp 1274 2466 2472
intro 2473
mp 1277 2465 2474
intro 2475
mp 1280 2464 2476
intro 2477
mp 2462 2463 2478
intro 2479
mp 2418 2419 2480
intro 2481
mp 2324 2325 2482
intro 2483
intro 2484
mp 1173 2251 2485
intro 2486
intro 2487
intro 2488
intro 2489
intro 2490
intro 2491
gen 2492
gen 2493
gen 2494
gen 2495
gen 2496
gen 2497
gen 2498
mp 1445 2206 2499
intro 2500
imp 1305 89
= 1046 5
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
= 8 446
imp 2508 89
all 2509
imp 2510 89
imp 2507 2511
spec 240 112 1590
spec 2512 17 2513
mp 2502 2514 1590
imp 2399 89
all 2516
spec 892 127 1590
= 112 17
= 127 112
imp 1146 89
all 2521
spec 892 17 1590
= 446 127
= 69 193
imp 2525 89
all 2526
= 59 0
imp 2528 89
spec 198 59 1590
= 0 59
= 0 1
imp 2532 89
imp 326 2533
spec 189 0 1590
spec 2534 59 2535
= 313 148
imp 2537 89
all 2538
imp 2539 89
imp 326 2540
imp 571 2541
spec 333 5 1590
spec 2542 1 2543
= 740 1323
imp 2545 89
all 2546
imp 2547 89
+ 1328 112
= 17 2549
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
imp 2548 2554
imp 2555 89
imp 2556 89
imp 1320 2557
imp 2558 89
imp 2559 89
imp 258 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 326
spec 991 590 1590
spec 2569 5 2570
mp 1372 2571 1590
mp 322 2544 2572
imp 1916 326
spec 991 112 1590
spec 2574 1 2575
mp 1146 2576 1590
mp 326 2573 2577
mp 330 2536 2578
= 1 69
refl 59
law 2581
subst 2580 59 0 1590 2582
mp 2531 2579 2583
intro 2584
mp 2529 2530 2585
= 590 446
* 590 193
* 446 193
= 2588 2589
* 597 193
= 2591 2588
= 597 590
imp 2592 2593
* 765 193
= 2595 221
= 765 5
imp 2596 2597
all 2598
spec 229 590 1590
spec 2599 446 2600
spec 2594 1 2601
* 597 1
* 590 1
= 2603 2604
* 597 430
= 2606 1
* 69 590
* 446 69
* 430 597
= 2610 1
= 127 1
* 69 446
* 430 590
= 2614 1
* 17 446
* 5 2616
* 590 430
= 1 2618
= 2618 1
* 5 17
* 446 2621
* 17 112
* 590 2623
= 2624 1
* 446 17
* 5 2626
* 590 112
* 17 2628
= 2629 70
* 1 590
= 2604 2631
spec 66 446 1590
spec 2632 17 2633
refl 2627
law 2635
subst 2630 2626 2616 2634 2636
* 5 446
* 2638 17
* 17 590
* 2640 1
* 17 2604
= 2641 2642
* 148 1
* 112 59
= 2644 2645
all 2646
spec 86 5 1590
spec 2647 446 2648
spec 2643 17 2649
* 446 5
* 2651 17
* 590 17
* 2653 112
* 1 112
= 2654 2655
spec 2632 5 2633
refl 2652
law 2658
subst 2656 2651 2638 2657 2659
= 1 2654
* 2653 1
* 590 70
= 2662 2663
* 597 5
* 2665 1
* 597 59
= 2666 2667
all 2668
spec 86 446 1590
spec 2669 5 2670
spec 2664 17 2671
subst 2661 2652 2622 2672 2659
subst 2625 2652 2639 2660 2673
subst 2625 2639 2627 2650 2674
subst 2625 2627 2617 2637 2675
= 2618 2604
= 335 2655
spec 66 17 1590
spec 2678 5 2679
refl 2609
law 2681
subst 2677 69 2621 2680 2682
subst 2620 2622 2617 2676 2683
subst 2619 2609 2617 2684 2682
* 2621 446
* 2623 1
* 17 335
= 2687 2688
spec 2647 17 2648
spec 2689 446 2690
= 2614 2631
refl 2613
law 2693
subst 2692 69 2621 2680 2694
subst 2615 2686 2617 2691 2695
subst 2615 2617 2609 2685 2696
= 1 2614
= 637 1462
imp 2699 89
all 2700
imp 2701 89
+ 1467 127
= 17 2703
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
imp 2702 2708
imp 2709 89
imp 2710 89
imp 1460 2711
imp 2712 89
imp 2713 89
imp 258 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
= 1990 1936
imp 2723 89
all 2724
imp 2725 89
+ 1941 590
= 17 2727
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
imp 2726 2732
imp 2733 89
imp 2734 89
imp 1933 2735
imp 2736 89
imp 2737 89
imp 258 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
+ 597 127
= 2747 765
= 2227 765
imp 2749 89
all 2750
imp 2751 89
= 446 0
imp 2752 2753
+ 765 1
= 2755 798
imp 2756 89
all 2757
imp 2758 89
+ 1179 112
= 2760 1084
v n17
= 169 2762
imp 2763 89
all 2764
imp 2765 89
imp 2766 297
all 2767
all 2768
s 1038
* 2770 5
s 2771
= 1046 2772
imp 2773 89
all 2774
imp 2775 89
* 1 2772
+ 2777 446
= 17 2778
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 2776 2783
imp 2784 89
imp 2785 89
imp 2769 2786
imp 2787 89
imp 2788 89
imp 258 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
= 637 2119
imp 2798 89
all 2799
imp 2800 89
+ 2124 127
= 17 2802
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 2801 2807
imp 2808 89
imp 2809 89
imp 2116 2810
imp 2811 89
imp 2812 89
imp 258 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
* 59 798
= 2822 17
imp 2823 89
imp 1146 2824
imp 2825 89
imp 2826 89
imp 2821 2827
imp 2828 89
imp 2829 89
imp 2797 2830
imp 2831 89
imp 2832 89
imp 2761 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2759 2847
imp 2848 89
imp 2754 2849
imp 2850 89
+ 1321 1
= 2852 798
imp 2853 89
all 2854
imp 2855 89
= 590 0
imp 2856 2857
+ 798 1
= 2859 1036
imp 2860 89
all 2861
imp 2862 89
+ 1084 112
= 2864 1047
v n18
= 169 2866
imp 2867 89
all 2868
imp 2869 89
imp 2870 297
all 2871
all 2872
s 2109
* 2874 5
s 2875
= 1046 2876
imp 2877 89
all 2878
imp 2879 89
* 1 2876
+ 2881 446
= 17 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2880 2887
imp 2888 89
imp 2889 89
imp 2873 2890
imp 2891 89
imp 2892 89
imp 258 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
= 637 2772
imp 2902 89
all 2903
imp 2904 89
+ 2777 127
= 17 2906
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 2905 2911
imp 2912 89
imp 2913 89
imp 2769 2914
imp 2915 89
imp 2916 89
imp 258 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
* 59 1036
= 2926 17
imp 2927 89
imp 1146 2928
imp 2929 89
imp 2930 89
imp 2925 2931
imp 2932 89
imp 2933 89
imp 2901 2934
imp 2935 89
imp 2936 89
imp 2865 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2863 2951
imp 2952 89
imp 2858 2953
imp 2954 89
+ 765 446
= 2956 798
= 1023 1087
imp 2958 89
all 2959
imp 2960 89
+ 1092 597
= 17 2962
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
imp 2961 2967
imp 2968 89
imp 2969 89
imp 1083 2970
imp 2971 89
imp 2972 89
imp 258 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
* 335 590
= 2982 127
imp 2399 2983
imp 2746 2984
imp 2981 2985
imp 2957 2986
imp 2955 2987
+ 1934 1
= 2989 1036
imp 2990 89
all 2991
imp 2992 89
= 597 0
imp 2993 2994
+ 1036 1
= 2996 1179
imp 2997 89
all 2998
imp 2999 89
+ 1047 112
= 3001 1076
v n19
= 169 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 297
all 3008
all 3009
s 2762
* 3011 5
s 3012
= 1046 3013
imp 3014 89
all 3015
imp 3016 89
* 1 3013
+ 3018 446
= 17 3019
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
imp 3017 3024
imp 3025 89
imp 3026 89
imp 3010 3027
imp 3028 89
imp 3029 89
imp 258 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
= 637 2876
imp 3039 89
all 3040
imp 3041 89
+ 2881 127
= 17 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3042 3048
imp 3049 89
imp 3050 89
imp 2873 3051
imp 3052 89
imp 3053 89
imp 258 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
* 59 1179
= 3063 17
imp 3064 89
imp 1146 3065
imp 3066 89
imp 3067 89
imp 3062 3068
imp 3069 89
imp 3070 89
imp 3038 3071
imp 3072 89
imp 3073 89
imp 3002 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3000 3088
imp 3089 89
imp 2995 3090
imp 3091 89
+ 798 590
= 3093 1036
= 2098 1050
imp 3095 89
all 3096
imp 3097 89
+ 1055 765
= 17 3099
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
imp 3098 3104
imp 3105 89
imp 3106 89
imp 1045 3107
imp 3108 89
imp 3109 89
imp 258 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
= 2302 446
imp 2301 3119
imp 1112 3120
imp 3118 3121
imp 3094 3122
imp 3092 3123
all 3124
+ 1085 1
= 3126 1179
imp 3127 89
all 3128
imp 3129 89
= 765 0
imp 3130 3131
+ 1179 1
= 3133 1084
imp 3134 89
all 3135
imp 3136 89
+ 1076 112
= 3138 1038
v n20
= 169 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 297
all 3145
all 3146
s 2866
* 3148 5
s 3149
= 1046 3150
imp 3151 89
all 3152
imp 3153 89
* 1 3150
+ 3155 446
= 17 3156
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
imp 3154 3161
imp 3162 89
imp 3163 89
imp 3147 3164
imp 3165 89
imp 3166 89
imp 258 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
= 637 3013
imp 3176 89
all 3177
imp 3178 89
+ 3018 127
= 17 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 3179 3185
imp 3186 89
imp 3187 89
imp 3010 3188
imp 3189 89
imp 3190 89
imp 258 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
* 59 1084
= 3200 17
imp 3201 89
imp 1146 3202
imp 3203 89
imp 3204 89
imp 3199 3205
imp 3206 89
imp 3207 89
imp 3175 3208
imp 3209 89
imp 3210 89
imp 3139 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3137 3225
imp 3226 89
imp 3132 3227
imp 3228 89
+ 1036 597
= 3230 1179
= 637 1050
imp 3232 89
all 3233
imp 3234 89
+ 1055 127
= 17 3236
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 3235 3241
imp 3242 89
imp 3243 89
imp 1045 3244
imp 3245 89
imp 3246 89
imp 258 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 2568 1148
imp 3255 3256
imp 2144 3257
imp 3231 3258
imp 3229 3259
all 3260
all 3261
+ 1048 1
= 3263 1084
imp 3264 89
all 3265
imp 3266 89
= 798 0
imp 3267 3268
+ 1084 1
= 3270 1047
imp 3271 89
all 3272
imp 3273 89
+ 1038 112
= 3275 2109
v n21
= 169 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 297
all 3282
all 3283
s 3003
* 3285 5
s 3286
= 1046 3287
imp 3288 89
all 3289
imp 3290 89
* 1 3287
+ 3292 446
= 17 3293
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
imp 3291 3298
imp 3299 89
imp 3300 89
imp 3284 3301
imp 3302 89
imp 3303 89
imp 258 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
= 637 3150
imp 3313 89
all 3314
imp 3315 89
+ 3155 127
= 17 3317
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
imp 3316 3322
imp 3323 89
imp 3324 89
imp 3147 3325
imp 3326 89
imp 3327 89
imp 258 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
* 59 1047
= 3337 17
imp 3338 89
imp 1146 3339
imp 3340 89
imp 3341 89
imp 3336 3342
imp 3343 89
imp 3344 89
imp 3312 3345
imp 3346 89
imp 3347 89
imp 3276 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3274 3362
imp 3363 89
imp 3269 3364
imp 3365 89
imp 1146 2823
imp 2821 3367
imp 2797 3368
imp 2761 3369
imp 3366 3370
all 3371
all 3372
all 3373
+ 2117 1
= 3375 1047
imp 3376 89
all 3377
imp 3378 89
imp 3379 1028
+ 1047 1
= 3381 1076
imp 3382 89
all 3383
imp 3384 89
+ 2109 112
= 3386 2762
v n22
= 169 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 297
all 3393
all 3394
s 3140
* 3396 5
s 3397
= 1046 3398
imp 3399 89
all 3400
imp 3401 89
* 1 3398
+ 3403 446
= 17 3404
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
imp 3402 3409
imp 3410 89
imp 3411 89
imp 3395 3412
imp 3413 89
imp 3414 89
imp 258 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
= 637 3287
imp 3424 89
all 3425
imp 3426 89
+ 3292 127
= 17 3428
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
imp 3427 3433
imp 3434 89
imp 3435 89
imp 3284 3436
imp 3437 89
imp 3438 89
imp 258 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 1152
imp 3448 89
imp 3449 89
imp 3423 3450
imp 3451 89
imp 3452 89
imp 3387 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3385 3467
imp 3468 89
imp 3380 3469
imp 3470 89
imp 2925 1252
imp 2901 3472
imp 2865 3473
imp 3471 3474
all 3475
all 3476
all 3477
all 3478
+ 2770 1
= 3480 590
imp 3481 89
all 3482
imp 3483 89
imp 3484 1028
= 1030 1038
imp 3486 89
all 3487
imp 3488 89
= 1035 2866
v n23
= 169 3491
imp 3492 89
all 3493
imp 3494 89
imp 3495 297
all 3496
all 3497
s 3277
* 3499 5
s 3500
= 1046 3501
imp 3502 89
all 3503
imp 3504 89
* 1 3501
+ 3506 446
= 17 3507
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
imp 3505 3512
imp 3513 89
imp 3514 89
imp 3498 3515
imp 3516 89
imp 3517 89
imp 258 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 1155
imp 3527 89
imp 3528 89
imp 3490 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3489 3543
imp 3544 89
imp 3485 3545
imp 3546 89
= 1177 1076
imp 3038 1253
imp 3548 3549
imp 3547 3550
all 3551
all 3552
all 3553
all 3554
all 3555
spec 1262 765 1590
spec 3556 597 3557
spec 3479 446 3558
spec 3374 127 3559
spec 3262 112 3560
spec 3125 17 3561
spec 2988 5 3562
mp 2851 3563 1590
mp 2748 3564 1590
mp 2746 3565 1590
mp 1348 3566 1590
mp 2722 3567 1590
subst 2698 2613 112 3568 2694
subst 2612 2613 2609 2697 3569
imp 2752 2857
imp 2821 2931
imp 3572 89
imp 3573 89
imp 2797 3574
imp 3575 89
imp 3576 89
imp 2761 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
imp 2759 3591
imp 3592 89
imp 3571 3593
imp 3594 89
imp 2856 2994
imp 2925 3068
imp 3597 89
imp 3598 89
imp 2901 3599
imp 3600 89
imp 3601 89
imp 2865 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 2863 3616
imp 3617 89
imp 3596 3618
imp 3619 89
* 335 597
= 3621 127
imp 2399 3622
imp 2746 3623
imp 2981 3624
imp 2957 3625
imp 3620 3626
imp 2993 3131
imp 3062 3205
imp 3629 89
imp 3630 89
imp 3038 3631
imp 3632 89
imp 3633 89
imp 3002 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3000 3648
imp 3649 89
imp 3628 3650
imp 3651 89
= 1147 446
imp 2301 3653
imp 1112 3654
imp 3118 3655
imp 3094 3656
imp 3652 3657
all 3658
imp 3130 3268
imp 3199 3342
imp 3661 89
imp 3662 89
imp 3175 3663
imp 3664 89
imp 3665 89
imp 3139 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3137 3680
imp 3681 89
imp 3660 3682
imp 3683 89
imp 2568 2823
imp 3255 3685
imp 2144 3686
imp 3231 3687
imp 3684 3688
all 3689
all 3690
= 1036 0
imp 3267 3692
* 59 1076
= 3694 17
imp 3695 89
imp 1146 3696
imp 3697 89
imp 3698 89
imp 3336 3699
imp 3700 89
imp 3701 89
imp 3312 3702
imp 3703 89
imp 3704 89
imp 3276 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3274 3719
imp 3720 89
imp 3693 3721
imp 3722 89
imp 1146 2927
imp 2821 3724
imp 2797 3725
imp 2761 3726
imp 3723 3727
all 3728
all 3729
all 3730
spec 3479 590 3558
spec 3731 127 3732
spec 3691 112 3733
spec 3659 17 3734
spec 3627 5 3735
mp 3595 3736 1590
mp 2748 3737 1590
mp 2746 3738 1590
mp 1348 3739 1590
mp 2722 3740 1590
subst 2611 112 2609 3570 3741
* 5 2640
= 1 2610
* 2621 590
spec 2689 590 2690
* 1 597
= 2610 3747
refl 2608
law 3749
subst 3748 69 2621 2680 3750
subst 2611 3745 3743 3746 3751
subst 3744 2608 3743 3752 3750
* 590 2621
* 597 2623
= 3755 1
* 5 2653
* 597 112
* 17 3758
= 3759 70
= 2603 3747
spec 66 590 1590
spec 3761 17 3762
refl 3757
law 3764
subst 3760 2653 2640 3763 3765
* 5 590
* 3767 17
* 17 597
* 3769 1
* 17 2603
= 3770 3771
spec 2647 590 2648
spec 3772 17 3773
* 590 5
* 3775 17
* 597 17
* 3777 112
= 3778 2655
spec 3761 5 3762
refl 3776
law 3781
subst 3779 3775 3767 3780 3782
= 1 3778
* 3777 1
* 597 70
= 3785 3786
* 765 5
* 3788 1
* 765 59
= 3789 3790
all 3791
spec 86 590 1590
spec 3792 5 3793
spec 3787 17 3794
subst 3784 3776 3754 3795 3782
subst 3756 3776 3768 3783 3796
subst 3756 3768 3757 3774 3797
subst 3756 3757 3743 3766 3798
= 2606 2603
* 590 69
refl 3801
law 3802
subst 3800 69 2621 2680 3803
subst 2607 3754 3743 3799 3804
subst 2607 3743 2608 3753 3805
subst 2607 2608 2609 3742 3806
subst 2605 69 193 1590 3807
mp 2590 2602 3808
mp 2587 1590 3809
intro 3810
gen 3811
mp 2527 2586 3812
intro 3813
dne 3814
mp 2524 1590 3815
intro 3816
gen 3817
mp 2522 2523 3818
intro 3819
dne 3820
mp 2520 1590 3821
intro 3822
gen 3823
mp 2517 2518 3824
intro 3825
dne 3826
mp 2519 1590 3827
intro 3828
gen 3829
mp 2517 2518 3830
intro 3831
dne 3832
mp 37 1590 3833
intro 3834
gen 3835
mp 1310 2515 3836
intro 3837
dne 3838
mp 104 1590 3839
intro 3840
= 1 5
= 1046 127
imp 3843 89
all 3844
imp 3845 89
imp 3846 191
= 128 446
imp 3848 89
all 3849
imp 3850 89
+ 597 112
= 3852 765
imp 2375 1272
imp 3854 89
imp 3855 89
imp 1961 3856
imp 3857 89
imp 3858 89
imp 3853 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3851 3873
imp 3874 89
imp 3847 3875
imp 3876 89
imp 3877 191
imp 3846 3878
= 1990 17
imp 3880 89
all 3881
imp 3882 89
imp 3883 191
= 25 590
imp 3885 89
all 3886
imp 3887 89
= 1177 798
imp 2024 1275
imp 3890 89
imp 3891 89
imp 3889 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3888 3906
imp 3907 89
imp 3884 3908
imp 3909 89
imp 3910 191
imp 3883 3911
all 3912
spec 1300 112 1590
spec 3913 17 3914
spec 3879 1 3915
mp 1305 3916 1590
mp 1427 3917 1590
refl 1
law 3919
subst 3842 1 0 3918 3920
spec 3879 5 3915
mp 1305 3922 1590
mp 1402 3923 1590
subst 1678 0 1 3921 3924
mp 104 1590 3925
intro 3926
mp 2502 3841 3927
intro 3928
dne 3929
intro 3930
intro 3931
gen 3932
gen 3933
gen 3934
gen 3935
mp 1433 2501 3936
intro 3937
mp 1268 1590 1590
intro 3939
intro 3940
mp 1295 1590 3941
intro 3942
dne 3943
mp 1267 3944 1590
intro 3945
intro 3946
gen 3947
gen 3948
gen 3949
mp 1301 3938 3950
intro 3951
mp 1173 1590 1590
intro 3953
intro 3954
mp 1175 1590 3955
intro 3956
dne 3957
mp 1034 3958 2245
= 2613 112
= 2614 127
* 127 112
* 3962 597
= 3963 446
* 446 127
* 3965 765
= 3966 590
* 590 446
* 3968 798
= 3969 1
= 1 597
= 2227 1050
imp 3972 89
all 3973
imp 3974 89
+ 1055 798
= 17 3976
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 3975 3981
imp 3982 89
imp 3983 89
imp 1045 3984
imp 3985 89
imp 3986 89
imp 258 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
= 2852 2119
imp 3996 89
all 3997
imp 3998 89
+ 2124 1036
= 17 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
imp 3999 4005
imp 4006 89
imp 4007 89
imp 2116 4008
imp 4009 89
imp 4010 89
imp 258 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
= 740 2119
imp 4020 89
all 4021
imp 4022 89
+ 2124 112
= 17 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 4023 4029
imp 4030 89
imp 4031 89
imp 2116 4032
imp 4033 89
imp 4034 89
imp 258 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
= 597 1
imp 4043 4044
imp 4019 4045
= 740 2772
imp 4047 89
all 4048
imp 4049 89
+ 2777 112
= 17 4051
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
imp 4050 4056
imp 4057 89
imp 4058 89
imp 2769 4059
imp 4060 89
imp 4061 89
imp 258 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 104
imp 2925 4071
all 4072
spec 1020 1036 1590
spec 4073 590 4074
spec 4046 17 4075
mp 3995 4076 1590
mp 1075 4077 1590
refl 590
law 4079
subst 3971 590 17 4078 4080
* 1 446
* 4082 798
= 4083 112
= 1 590
= 2098 1087
imp 4086 89
all 4087
imp 4088 89
+ 1092 765
= 17 4090
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
imp 4089 4095
imp 4096 89
imp 4097 89
imp 1083 4098
imp 4099 89
imp 4100 89
imp 258 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
= 740 1050
imp 4110 89
all 4111
imp 4112 89
+ 1055 112
= 17 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 4113 4119
imp 4120 89
imp 4121 89
imp 1045 4122
imp 4123 89
imp 4124 89
imp 258 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
= 590 1
imp 4133 4134
imp 3995 4135
imp 4043 104
imp 2821 4137
all 4138
spec 1020 798 1590
spec 4139 446 4140
spec 4136 5 4141
mp 4109 4142 1590
mp 1112 4143 1590
refl 446
law 4145
subst 4085 446 5 4144 4146
* 70 798
= 4148 112
= 1 446
= 1023 1323
imp 4151 89
all 4152
imp 4153 89
+ 1328 597
= 17 4155
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
imp 4154 4160
imp 4161 89
imp 4162 89
imp 1320 4163
imp 4164 89
imp 4165 89
imp 258 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
= 2098 1936
imp 4175 89
all 4176
imp 4177 89
+ 1941 765
= 17 4179
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
imp 4178 4184
imp 4185 89
imp 4186 89
imp 1933 4187
imp 4188 89
imp 4189 89
imp 258 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
= 740 1936
imp 4199 89
all 4200
imp 4201 89
+ 1941 112
= 17 4203
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
imp 4202 4208
imp 4209 89
imp 4210 89
imp 1933 4211
imp 4212 89
imp 4213 89
imp 258 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
= 446 1
imp 4222 4223
imp 4198 4224
= 740 1087
imp 4226 89
all 4227
imp 4228 89
+ 1092 112
= 17 4230
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
imp 4229 4235
imp 4236 89
imp 4237 89
imp 1083 4238
imp 4239 89
imp 4240 89
imp 258 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 104
imp 1112 4250
all 4251
spec 1020 597 1590
spec 4252 127 4253
spec 4225 1 4254
mp 4174 4255 1590
imp 589 297
all 4257
all 4258
* 380 5
s 4260
= 637 4261
imp 4262 89
all 4263
imp 4264 89
* 1 4261
+ 4266 127
= 17 4267
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
imp 4265 4272
imp 4273 89
imp 4274 89
imp 4259 4275
imp 4276 89
imp 4277 89
imp 258 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
+ 798 597
= 1035 4287
+ 1 127
+ 1 765
= 4289 4290
= 127 765
imp 4291 4292
+ 1 446
= 4294 13
= 446 5
imp 4295 4296
all 4297
spec 46 112 1590
spec 4298 597 4299
spec 4293 798 4300
+ 1036 127
= 4302 1
+ 1036 765
= 1 4304
refl 4287
law 4306
subst 4305 4287 1036 1590 4307
subst 4303 1036 4287 4308 1590
mp 4288 4301 4309
subst 4286 112 597 4310 1590
mp 2568 4256 4311
refl 127
law 4313
subst 4150 127 1 4312 4314
subst 4149 1 127 4315 1590
subst 4084 5 446 4147 4316
subst 3970 17 590 4081 4317
intro 4318
mp 1148 1590 1590
intro 4320
intro 4321
mp 1150 1590 4322
intro 4323
dne 4324
mp 1148 4319 4325
intro 4326
intro 2468
intro 4328
mp 1150 1590 4329
intro 4330
dne 4331
mp 1146 4327 4332
intro 4333
mp 1151 1590 1590
intro 4335
intro 4336
mp 1153 1590 4337
intro 4338
dne 4339
mp 1151 4334 4340
intro 4341
mp 1112 1590 1590
intro 4343
intro 4344
mp 1153 1590 4345
intro 4346
dne 4347
mp 1112 4342 4348
intro 4349
mp 1154 1590 1590
intro 4351
intro 4352
mp 1156 1590 4353
intro 4354
dne 4355
mp 1154 4350 4356
intro 4357
mp 1075 1590 1590
intro 4359
intro 4360
mp 1156 1590 4361
intro 4362
dne 4363
mp 1075 4358 4364
intro 4365
mp 1157 1590 1590
intro 4367
intro 4368
mp 1159 1590 4369
intro 4370
dne 4371
mp 1157 4366 4372
intro 4373
mp 1037 1590 1590
intro 4375
intro 4376
mp 1159 1590 4377
intro 4378
dne 4379
mp 1037 4374 4380
intro 4381
mp 1160 4382 1590
mp 3967 1590 4383
intro 4384
gen 4385
mp 1162 1590 4386
intro 4387
dne 4388
mp 3964 1590 4389
intro 4390
gen 4391
mp 1165 1590 4392
intro 4393
dne 4394
mp 3961 1590 4395
intro 4396
gen 4397
mp 1168 1590 4398
intro 4399
dne 4400
mp 3960 1590 4401
intro 4402
gen 4403
mp 1171 3959 4404
intro 4405
dne 4406
intro 4407
intro 4408
intro 4409
intro 4410
intro 4411
gen 4412
gen 4413
gen 4414
gen 4415
gen 4416
gen 4417
gen 4418
mp 1263 3952 4419
intro 4420
= 169 1022
imp 4422 89
all 4423
imp 4424 89
imp 4425 297
all 4426
all 4427
s 638
* 4429 5
s 4430
= 637 4431
imp 4432 89
all 4433
imp 4434 89
* 1 4431
+ 4436 127
= 17 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 4435 4442
imp 4443 89
imp 4444 89
imp 4428 4445
imp 4446 89
imp 4447 89
imp 258 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
= 740 4431
imp 4457 89
all 4458
imp 4459 89
+ 4436 112
= 17 4461
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 4460 4466
imp 4467 89
imp 4468 89
imp 4428 4469
imp 4470 89
imp 4471 89
imp 258 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4480 104
imp 4456 4481
all 4482
all 4483
imp 1020 4484
all 4485
imp 917 104
imp 1511 4487
all 4488
all 4489
ind 1020
spec 919 1 1590
mp 917 4492 1590
subst 3842 1 51 4493 3920
spec 919 5 1590
mp 1511 4495 1590
subst 1678 51 1 4494 4496
intro 4497
intro 4498
gen 4499
gen 4500
mp 4490 4491 4501
= 17 385
imp 4503 89
imp 1146 4504
imp 4505 89
imp 4506 89
all 4507
= 169 1222
imp 4509 89
all 4510
imp 4511 89
imp 4512 297
all 4513
all 4514
s 848
* 4516 5
s 4517
= 740 4518
imp 4519 89
all 4520
imp 4521 89
* 1 4518
+ 4523 112
= 17 4524
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
imp 4522 4529
imp 4530 89
imp 4531 89
imp 4515 4532
imp 4533 89
imp 4534 89
imp 258 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
= 5 646
imp 4544 89
imp 1916 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
imp 4543 4550
spec 988 17 1590
spec 4551 5 4552
mp 4456 4553 1590
= 17 646
imp 4555 89
imp 1916 4556
imp 4557 89
imp 4558 89
all 4559
= 637 4518
imp 4561 89
all 4562
imp 4563 89
+ 4523 127
= 17 4565
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
imp 4564 4570
imp 4571 89
imp 4572 89
imp 4515 4573
imp 4574 89
imp 4575 89
imp 258 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
= 169 1187
imp 4585 89
all 4586
imp 4587 89
imp 4588 297
all 4589
all 4590
s 1022
* 4592 5
s 4593
= 740 4594
imp 4595 89
all 4596
imp 4597 89
* 1 4594
+ 4599 112
= 17 4600
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
imp 4598 4605
imp 4606 89
imp 4607 89
imp 4591 4608
imp 4609 89
imp 4610 89
imp 258 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
* 638 1
= 5 4620
imp 4621 89
imp 2399 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4619 4627
spec 988 112 1590
spec 4628 5 4629
mp 4584 4630 1590
* 638 17
= 4632 1
= 1 112
mp 4555 1590 1590
intro 4635
intro 4636
mp 4557 1590 4637
intro 4638
dne 4639
refl 17
law 4641
subst 4634 17 646 4640 4642
= 4632 4620
imp 2399 1678
imp 1622 4645
imp 2301 104
imp 1372 4647
all 4648
spec 4649 5 1590
spec 4646 1 4650
= 112 643
imp 4652 89
imp 2722 4653
mp 2722 1590 1590
intro 4655
intro 4656
mp 4654 1590 4657
intro 4658
dne 4659
mp 2722 4651 4660
mp 1916 1590 1590
intro 4662
intro 4663
mp 4557 1590 4664
intro 4665
dne 4666
mp 1916 4661 4667
refl 643
law 4669
subst 4644 5 1 4668 4670
subst 4633 646 17 4643 4671
mp 4652 1590 1590
intro 4673
intro 4674
mp 4654 1590 4675
intro 4676
dne 4677
subst 2612 643 17 4672 4678
mp 2519 1590 4679
intro 4680
gen 4681
mp 4560 4631 4682
intro 4683
dne 4684
mp 37 1590 4685
intro 4686
gen 4687
mp 4508 4554 4688
intro 4689
dne 4690
intro 4691
intro 4692
gen 4693
gen 4694
intro 4695
gen 4696
mp 4486 4502 4697
mp 1021 4421 4698
intro 4699
imp 944 326
all 4701
imp 991 4702
all 4703
imp 917 326
all 4705
ind 991
spec 317 0 1590
subst 326 51 1 4494 4708
intro 4709
gen 4710
mp 4706 4707 4711
= 5 385
imp 4713 89
imp 1146 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 4480 4719
spec 988 5 1590
spec 4720 1 4721
mp 944 4722 1590
= 1 17
refl 5
law 4725
subst 4724 5 979 1590 4726
= 313 380
imp 4728 89
all 4729
imp 4730 89
= 313 636
imp 4732 89
all 4733
imp 4734 89
= 313 643
imp 4736 89
all 4737
imp 4738 89
imp 326 4739
imp 4735 4740
spec 333 168 1590
spec 4741 1 4742
spec 317 17 1590
mp 4731 4743 4744
imp 1146 326
spec 4746 1 1590
mp 978 4747 1590
mp 326 4745 4748
subst 326 979 5 4727 4749
intro 4750
mp 980 1590 1590
intro 4752
intro 4753
mp 982 1590 4754
intro 4755
dne 4756
mp 980 4751 4757
intro 4758
mp 978 1590 1590
intro 4760
intro 4761
mp 982 1590 4762
intro 4763
dne 4764
mp 978 4759 4765
intro 4766
mp 983 4767 1590
mp 322 1590 4768
intro 4769
gen 4770
mp 985 4723 4771
intro 4772
dne 4773
intro 4774
gen 4775
intro 4776
gen 4777
mp 4704 4712 4778
mp 992 4700 4779
intro 4780
imp 4508 89
= 112 646
imp 4783 89
imp 1916 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
s 4632
= 7 4790
imp 4791 89
all 4792
imp 4793 89
* 1 4790
+ 4795 5
= 112 4796
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
imp 4794 4801
imp 4802 89
imp 4803 89
all 4804
= 446 270
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
imp 268 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
all 4815
spec 417 5 1590
spec 4816 1 4817
spec 415 112 4818
= 127 4620
imp 4820 89
imp 2399 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
spec 4824 1 1590
= 127 251
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
imp 249 4832
imp 4833 89
= 590 270
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
imp 268 4839
imp 4840 89
= 590 289
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
imp 287 4846
imp 4847 89
imp 4841 4848
imp 1116 4849
all 4850
all 4851
= 169 1121
imp 4853 89
all 4854
imp 4855 89
+ 1126 17
= 127 4857
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
imp 4856 4862
imp 4863 89
imp 4864 89
imp 4852 4865
imp 4866 89
imp 4867 89
imp 4834 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
spec 1914 17 1590
* 51 17
s 4875
= 243 4876
imp 4877 89
all 4878
imp 4879 89
* 1 4876
+ 4881 51
= 112 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 4880 4887
imp 4888 89
* 281 127
s 4890
= 280 4891
imp 4892 89
all 4893
imp 4894 89
* 1 4891
+ 4896 278
= 446 4897
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
imp 4895 4902
imp 4903 89
imp 822 4904
imp 948 4905
all 4906
all 4907
imp 4908 4804
imp 4909 89
imp 4910 89
imp 4889 4911
imp 4912 89
spec 4871 5 1590
mp 4889 1590 1590
= 740 1222
imp 4916 89
all 4917
imp 4918 89
= 7 462
imp 4920 89
all 4921
imp 4922 89
* 1 462
+ 4924 5
= 590 4925
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
imp 4923 4930
imp 4931 89
+ 4261 1
s 380
* 4934 446
s 4935
= 4933 4936
imp 4937 89
all 4938
imp 4939 89
* 1 4936
+ 4941 4260
= 590 4942
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
imp 4940 4947
imp 4948 89
imp 4932 4949
imp 4919 4950
* 281 590
s 4952
= 280 4953
imp 4954 89
all 4955
imp 4956 89
* 1 4953
+ 4958 278
= 597 4959
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 4957 4964
imp 4965 89
imp 606 4966
imp 4588 4967
all 4968
spec 4969 5 1590
spec 4951 1 4970
= 2216 1022
imp 4972 89
all 4973
imp 4974 89
= 740 765
imp 4976 89
all 4977
imp 4978 89
= 2755 5
imp 4980 89
all 4981
imp 4982 89
= 740 5
imp 4984 89
all 4985
imp 4986 89
imp 4983 4987
imp 4979 4988
= 637 17
imp 4990 89
all 4991
imp 4992 89
= 637 5
imp 4994 89
all 4995
imp 4996 89
imp 108 4997
imp 4993 4998
all 4999
spec 125 6 1590
spec 5000 590 5001
spec 4989 848 5002
mp 948 5003 1590
spec 102 590 1590
mp 4975 5004 5005
mp 4425 4971 5006
mp 822 5007 1590
intro 5008
intro 5009
gen 5010
gen 5011
mp 4908 1590 5012
mp 4803 5013 1590
intro 5014
mp 4910 4915 5015
intro 5016
mp 4913 4914 5017
intro 5018
mp 4873 4874 5019
intro 5020
mp 1916 1590 5021
+ 953 1
* 4429 17
s 5024
= 5023 5025
imp 5026 89
all 5027
imp 5028 89
* 1 5025
+ 5030 952
= 112 5031
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 5029 5036
imp 5037 89
= 637 5025
imp 5039 89
all 5040
imp 5041 89
+ 5030 127
= 112 5043
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
imp 5042 5048
imp 5049 89
* 4516 112
s 5051
= 1046 5052
imp 5053 89
all 5054
imp 5055 89
* 1 5052
+ 5057 446
= 127 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 5056 5063
imp 5064 89
= 7 5052
imp 5066 89
all 5067
imp 5068 89
+ 5057 5
= 127 5070
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
imp 5069 5075
imp 5076 89
imp 5077 2612
imp 5065 5078
* 4592 127
s 5080
= 169 5081
imp 5082 89
all 5083
imp 5084 89
* 1 5081
+ 5086 17
= 446 5087
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
imp 5085 5092
imp 5093 89
= 7 5081
imp 5095 89
all 5096
imp 5097 89
+ 5086 5
= 446 5099
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 5098 5104
imp 5105 89
imp 5106 104
imp 5094 5107
all 5108
= 169 462
imp 5110 89
all 5111
imp 5112 89
+ 4924 17
= 590 5114
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
imp 5113 5119
imp 5120 89
imp 4932 104
imp 5121 5122
all 5123
all 5124
= 597 540
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
imp 538 5130
imp 5131 89
= 597 692
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 691 5137
imp 5138 89
imp 5139 104
imp 5132 5140
all 5141
all 5142
all 5143
spec 705 17 1590
spec 5144 5 5145
spec 5125 636 5146
spec 5109 112 5147
spec 5079 646 5148
mp 5050 5149 1590
= 1046 638
imp 5151 89
all 5152
imp 5153 89
= 1990 848
imp 5155 89
all 5156
imp 5157 89
* 848 112
s 5159
= 7 5160
imp 5161 89
all 5162
imp 5163 89
* 1 5160
+ 5165 5
= 127 5166
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
imp 5164 5171
imp 5172 89
+ 1121 1
= 5174 5052
imp 5175 89
all 5176
imp 5177 89
+ 5057 1120
= 127 5179
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 5178 5184
imp 5185 89
imp 5173 5186
imp 5158 5187
imp 4425 4905
all 5189
spec 5190 127 1590
spec 5188 1 5191
spec 92 636 1590
mp 5154 5192 5193
mp 4803 5194 1590
mp 5038 5150 5195
mp 4783 5022 5196
intro 5197
mp 4786 4827 5198
intro 5199
mp 4826 1590 5200
intro 5201
gen 5202
mp 4805 4819 5203
intro 5204
dne 5205
intro 5206
mp 932 1590 1590
intro 5208
intro 5209
mp 934 1590 5210
intro 5211
dne 5212
mp 932 5207 5213
intro 5214
mp 855 1590 1590
intro 5216
intro 5217
mp 934 1590 5218
intro 5219
dne 5220
mp 855 5215 5221
intro 5222
mp 935 1590 1590
intro 5224
intro 5225
mp 937 1590 5226
intro 5227
dne 5228
mp 935 5223 5229
intro 5230
mp 258 1590 1590
intro 5232
intro 5233
mp 937 1590 5234
intro 5235
dne 5236
mp 258 5231 5237
intro 5238
mp 938 5239 1590
mp 4789 1590 5240
intro 5241
gen 5242
mp 940 1590 5243
intro 5244
dne 5245
mp 4782 1590 5246
intro 5247
gen 5248
mp 943 1590 5249
intro 5250
dne 5251
intro 5252
gen 5253
gen 5254
mp 989 4781 5255
intro 5256
= 17 51
= 637 4876
imp 5259 89
all 5260
imp 5261 89
+ 4881 127
= 112 5263
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
imp 5262 5268
imp 5269 89
= 7 4876
imp 5271 89
all 5272
imp 5273 89
+ 4881 5
= 112 5275
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
imp 5274 5280
imp 5281 89
= 112 1
imp 5282 5283
imp 5270 5284
* 51 112
s 5286
= 169 5287
imp 5288 89
all 5289
imp 5290 89
* 1 5287
+ 5292 17
= 127 5293
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
imp 5291 5298
imp 5299 89
= 7 5287
imp 5301 89
all 5302
imp 5303 89
+ 5292 5
= 127 5305
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
imp 5304 5310
imp 5311 89
imp 5312 104
imp 5300 5313
all 5314
= 590 540
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
imp 538 5320
imp 5321 89
= 590 692
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
imp 691 5327
imp 5328 89
imp 5329 104
imp 5322 5330
all 5331
all 5332
all 5333
spec 705 5 1590
spec 5334 1 5335
spec 703 0 5336
spec 5315 17 5337
spec 5285 51 5338
mp 905 5339 1590
mp 258 5340 1590
intro 5341
mp 905 1590 1590
intro 5343
intro 5344
mp 907 1590 5345
intro 5346
dne 5347
mp 905 5342 5348
intro 5349
mp 300 1590 1590
intro 5351
intro 5352
mp 907 1590 5353
intro 5354
dne 5355
mp 300 5350 5356
intro 5357
mp 908 1590 1590
intro 5359
intro 5360
mp 910 1590 5361
intro 5362
dne 5363
mp 908 5358 5364
intro 5365
mp 910 1590 5234
intro 5367
dne 5368
mp 258 5366 5369
intro 5370
mp 911 5371 1590
mp 5258 1590 5372
intro 5373
gen 5374
mp 913 1590 5375
intro 5376
dne 5377
mp 1591 1590 5378
intro 5379
gen 5380
mp 916 1590 5381
intro 5382
dne 5383
intro 5384
gen 5385
mp 920 5257 5386
intro 5387
imp 944 89
all 5389
imp 5390 89
imp 892 5391
all 5392
imp 917 89
all 5394
imp 5395 89
ind 892
spec 5394 51 1590
mp 312 5398 1590
intro 5399
mp 5396 5397 5400
imp 4480 89
all 5402
imp 5403 89
spec 5402 58 1590
* 638 112
s 5406
+ 5407 1
= 5408 4431
imp 5409 89
all 5410
imp 5411 89
+ 4436 5406
= 17 5413
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
imp 5412 5418
imp 5419 89
imp 5420 89
imp 4428 5421
imp 5422 89
imp 5423 89
imp 258 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 978 5432
spec 888 5 1590
spec 5433 1 5434
mp 847 5435 1590
mp 886 5405 5436
intro 5437
mp 5404 1590 5438
intro 5439
gen 5440
mp 891 1590 5441
intro 5442
dne 5443
intro 5444
gen 5445
mp 5393 5401 5446
mp 893 5388 5447
intro 5448
* 638 127
s 5450
+ 5451 1
= 5452 4431
imp 5453 89
all 5454
imp 5455 89
+ 4436 5450
= 17 5457
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 5456 5462
imp 5463 89
imp 5464 89
imp 4428 5465
imp 5466 89
imp 5467 89
imp 258 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
* 848 446
s 5477
+ 5478 1
= 5479 4518
imp 5480 89
all 5481
imp 5482 89
+ 4523 5477
= 17 5484
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
imp 5483 5489
imp 5490 89
imp 5491 89
imp 4515 5492
imp 5493 89
imp 5494 89
imp 258 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
= 7 459
imp 5504 89
all 5505
imp 5506 89
* 1 459
+ 5508 5
= 590 5509
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
imp 5507 5514
imp 5515 89
imp 5516 277
imp 4512 5517
all 5518
all 5519
imp 5520 89
imp 5491 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
all 5527
imp 606 277
imp 4588 5529
all 5530
all 5531
imp 5532 89
imp 4607 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
* 380 17
= 798 767
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 764 5547
imp 5548 89
imp 5549 277
imp 758 5550
all 5551
all 5552
imp 5553 89
imp 754 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
all 5562
all 5563
spec 790 5 1590
spec 5564 1 5565
spec 788 380 5566
spec 5541 5542 5567
* 1022 590
s 5569
+ 5570 1
= 5571 4594
imp 5572 89
all 5573
imp 5574 89
+ 4599 5569
= 17 5576
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
imp 5575 5581
imp 5582 89
imp 5583 89
imp 4591 5584
imp 5585 89
imp 5586 89
imp 258 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
= 169 1321
imp 5596 89
all 5597
imp 5598 89
imp 5599 297
all 5600
all 5601
* 1222 597
s 5603
+ 5604 1
s 1222
* 5606 5
s 5607
= 5605 5608
imp 5609 89
all 5610
imp 5611 89
* 1 5608
+ 5613 5603
= 17 5614
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 5612 5619
imp 5620 89
imp 5621 89
imp 5602 5622
imp 5623 89
imp 5624 89
imp 258 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
= 112 251
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 249 5638
imp 5639 89
= 446 289
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
imp 287 5645
imp 5646 89
imp 4812 5647
imp 4588 5648
all 5649
all 5650
= 112 5576
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
imp 5575 5656
imp 5657 89
imp 5658 89
imp 5651 5659
imp 5660 89
imp 5661 89
imp 5640 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
spec 5631 5 1590
spec 5665 1 1590
= 243 5287
imp 5670 89
all 5671
imp 5672 89
+ 5292 51
= 127 5674
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 5673 5679
imp 5680 89
= 313 848
imp 5682 89
all 5683
imp 5684 89
= 313 1022
imp 5686 89
all 5687
imp 5688 89
* 51 127
s 5690
= 7 5691
imp 5692 89
all 5693
imp 5694 89
* 1 5691
+ 5696 5
= 446 5697
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 5695 5702
imp 5703 89
imp 5704 5282
imp 5689 5705
spec 5519 0 1590
spec 5706 51 5707
spec 317 446 1590
mp 5685 5708 5709
mp 5681 5710 1590
mp 258 1590 5711
= 5 597
imp 5713 89
* 281 446
s 5715
= 280 5716
imp 5717 89
all 5718
imp 5719 89
* 1 5716
+ 5721 278
= 590 5722
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 5720 5727
imp 5728 89
+ 281 1
= 5730 1222
imp 5731 89
all 5732
imp 5733 89
+ 4934 1
= 5735 1187
imp 5736 89
all 5737
imp 5738 89
* 4934 590
s 5740
= 7 5741
imp 5742 89
all 5743
imp 5744 89
* 1 5741
+ 5746 5
= 597 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5745 5752
imp 5753 89
* 4934 127
s 5755
= 7 5756
imp 5757 89
all 5758
imp 5759 89
* 1 5756
+ 5761 5
= 446 5762
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
imp 5760 5767
imp 5768 89
imp 5754 5769
imp 5739 5770
imp 774 5516
imp 5599 5772
all 5773
spec 5774 6 1590
spec 5771 58 5775
= 5735 6
imp 5777 89
all 5778
imp 5779 89
imp 4987 5780
spec 175 6 1590
spec 5781 597 5782
mp 1116 5783 1590
mp 5734 5776 5784
= 740 798
imp 5786 89
all 5787
imp 5788 89
* 380 590
s 5790
= 7 5791
imp 5792 89
all 5793
imp 5794 89
* 1 5791
+ 5796 5
= 597 5797
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
imp 5795 5802
imp 5803 89
= 4933 5741
imp 5805 89
all 5806
imp 5807 89
+ 5746 4260
= 597 5809
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
imp 5808 5814
imp 5815 89
imp 5804 5816
imp 5789 5817
* 281 597
s 5819
= 280 5820
imp 5821 89
all 5822
imp 5823 89
* 1 5820
+ 5825 278
= 765 5826
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
imp 5824 5831
imp 5832 89
imp 774 5833
imp 1218 5834
all 5835
spec 5836 5 1590
spec 5818 1 5837
mp 1116 5838 1590
all 5774
= 169 1934
imp 5841 89
all 5842
imp 5843 89
imp 5844 808
all 5845
all 5846
= 740 1187
imp 5848 89
all 5849
imp 5850 89
imp 699 5804
imp 5851 5852
imp 5847 5853
= 169 1085
imp 5855 89
all 5856
imp 5857 89
* 168 798
s 5859
= 7 5860
imp 5861 89
all 5862
imp 5863 89
* 1 5860
+ 5865 5
= 1036 5866
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
imp 5864 5871
imp 5872 89
imp 5873 774
imp 5858 5874
all 5875
all 5876
imp 5516 774
imp 5599 5878
imp 5877 5879
all 5880
* 168 1036
s 5882
= 7 5883
imp 5884 89
all 5885
imp 5886 89
* 1 5883
+ 5888 5
= 1179 5889
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
imp 5887 5894
imp 5895 89
imp 5896 807
imp 589 5897
all 5898
all 5899
imp 606 807
imp 815 5901
imp 5900 5902
all 5903
all 5904
* 168 1179
s 5906
= 7 5907
imp 5908 89
all 5909
imp 5910 89
* 1 5907
+ 5912 5
= 1084 5913
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
imp 5911 5918
imp 5919 89
= 1036 599
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
imp 596 5925
imp 5926 89
imp 5920 5927
imp 589 5928
all 5929
all 5930
= 765 718
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
imp 716 5936
imp 5937 89
imp 5938 5873
imp 815 5939
imp 5931 5940
all 5941
all 5942
all 5943
* 168 1084
s 5945
= 7 5946
imp 5947 89
all 5948
imp 5949 89
* 1 5946
+ 5951 5
= 1047 5952
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
imp 5950 5957
imp 5958 89
imp 5959 606
imp 589 5960
all 5961
all 5962
imp 822 5896
imp 815 5964
imp 5963 5965
all 5966
all 5967
all 5968
all 5969
= 1076 800
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
imp 797 5975
imp 5976 89
imp 5977 606
imp 589 5978
all 5979
all 5980
= 1084 599
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
imp 596 5986
imp 5987 89
imp 822 5988
imp 815 5989
imp 5981 5990
all 5991
all 5992
all 5993
all 5994
all 5995
spec 831 446 1590
spec 5996 127 5997
spec 5970 112 5998
spec 5944 17 5999
spec 5905 1022 6000
spec 5881 5 6001
spec 5854 1 6002
mp 5840 6003 1590
mp 4512 6004 1590
mp 277 6005 1590
mp 5516 5839 6006
mp 5729 5785 6007
intro 6008
= 25 765
imp 6010 89
all 6011
imp 6012 89
imp 1678 89
imp 6014 4987
imp 121 6015
spec 210 5 1590
spec 6016 597 6017
= 740 6
imp 6019 89
all 6020
imp 6021 89
imp 6022 121
spec 349 5 1590
spec 6023 597 6024
mp 4512 6025 1590
mp 6013 6018 6026
mp 5714 6027 1590
mp 1116 6009 6028
mp 296 1590 6029
intro 6030
* 6 17
s 6032
+ 6033 1
s 6
* 6035 127
s 6036
= 6034 6037
imp 6038 89
all 6039
imp 6040 89
* 1 6037
+ 6042 6032
= 446 6043
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 6041 6048
imp 6049 89
subst 4724 5 597 1590 4726
+ 1189 1
s 1187
* 6053 127
s 6054
= 6052 6055
imp 6056 89
all 6057
imp 6058 89
* 1 6055
+ 6060 1188
= 446 6061
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
imp 6059 6066
imp 6067 89
* 1222 112
s 6069
= 7 6070
imp 6071 89
all 6072
imp 6073 89
* 1 6070
+ 6075 5
= 127 6076
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 6074 6081
imp 6082 89
= 1023 6070
imp 6084 89
all 6085
imp 6086 89
+ 6075 597
= 127 6088
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 6087 6093
imp 6094 89
* 1187 127
s 6096
= 2098 6097
imp 6098 89
all 6099
imp 6100 89
* 1 6097
+ 6102 765
= 446 6103
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
imp 6101 6108
imp 6109 89
= 7 6097
imp 6111 89
all 6112
imp 6113 89
+ 6102 5
= 446 6115
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
imp 6114 6120
imp 6121 89
imp 6122 4044
imp 6110 6123
* 1321 446
s 6125
= 169 6126
imp 6127 89
all 6128
imp 6129 89
* 1 6126
+ 6131 17
= 590 6132
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
imp 6130 6137
imp 6138 89
= 7 6126
imp 6140 89
all 6141
imp 6142 89
+ 6131 5
= 590 6144
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
imp 6143 6149
imp 6150 89
imp 6151 104
imp 6139 6152
all 6153
= 169 5791
imp 6155 89
all 6156
imp 6157 89
+ 5796 17
= 597 6159
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
imp 6158 6164
imp 6165 89
imp 5804 104
imp 6166 6167
all 6168
all 6169
= 765 540
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
imp 538 6175
imp 6176 89
= 765 692
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
imp 691 6182
imp 6183 89
imp 6184 104
imp 6177 6185
all 6186
all 6187
all 6188
spec 705 112 1590
spec 6189 17 6190
spec 6170 597 6191
spec 6154 590 6192
spec 6124 1 6193
* 1222 446
s 6195
= 1023 6196
imp 6197 89
all 6198
imp 6199 89
* 1 6196
+ 6201 597
= 590 6202
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
imp 6200 6207
imp 6208 89
= 2098 1222
imp 6210 89
all 6211
imp 6212 89
= 2227 1187
imp 6214 89
all 6215
imp 6216 89
* 1187 590
s 6218
= 7 6219
imp 6220 89
all 6221
imp 6222 89
* 1 6219
+ 6224 5
= 597 6225
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
imp 6223 6230
imp 6231 89
imp 6232 6122
imp 6217 6233
spec 5774 597 1590
spec 6234 590 6235
spec 92 1022 1590
mp 6213 6236 6237
mp 6209 6238 1590
mp 6095 6194 6239
= 169 503
imp 6241 89
all 6242
imp 6243 89
* 1 503
+ 6245 17
= 446 6246
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
imp 6244 6251
imp 6252 89
subst 6253 5 597 1590 1590
mp 6083 6240 6254
subst 6068 590 1 6255 1590
subst 6050 597 5 6051 6256
mp 296 1590 6257
intro 6258
mp 5714 6031 6259
intro 6260
dne 6261
intro 6262
intro 6263
gen 6264
gen 6265
mp 4515 1590 6266
mp 5491 6267 1590
intro 6268
mp 5494 5712 6269
intro 6270
mp 5497 5669 6271
intro 6272
mp 5667 5668 6273
intro 6274
intro 6275
mp 5520 1590 1590
intro 6277
intro 6278
mp 5522 1590 6279
intro 6280
dne 6281
mp 5520 6276 6282
intro 6283
mp 5491 1590 1590
intro 6285
intro 6286
mp 5522 1590 6287
intro 6288
dne 6289
mp 5491 6284 6290
intro 6291
mp 5523 6292 1590
mp 5633 1590 6293
intro 6294
gen 6295
mp 5525 1590 6296
intro 6297
dne 6298
mp 5595 1590 6299
intro 6300
gen 6301
mp 5528 5568 6302
intro 6303
dne 6304
intro 6305
mp 754 1590 1590
intro 6307
intro 6308
mp 837 1590 6309
intro 6310
dne 6311
mp 754 6306 6312
intro 6313
mp 835 1590 1590
intro 6315
intro 6316
mp 837 1590 6317
intro 6318
dne 6319
mp 835 6314 6320
intro 6321
mp 838 1590 1590
intro 6323
intro 6324
mp 840 1590 6325
intro 6326
dne 6327
mp 838 6322 6328
intro 6329
mp 840 1590 5234
intro 6331
dne 6332
mp 258 6330 6333
intro 6334
mp 841 6335 1590
mp 5503 1590 6336
intro 6337
gen 6338
mp 843 1590 6339
intro 6340
dne 6341
mp 5476 1590 6342
intro 6343
gen 6344
mp 846 1590 6345
intro 6346
dne 6347
intro 6348
gen 6349
gen 6350
mp 889 5449 6351
intro 6352
* 380 597
s 6354
= 7 6355
imp 6356 89
all 6357
imp 6358 89
* 1 6355
+ 6360 5
= 765 6361
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
imp 6359 6366
imp 6367 89
imp 6368 89
all 6369
imp 807 89
all 6371
imp 6372 89
= 1036 270
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
imp 268 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
all 6383
spec 417 590 1590
spec 6384 446 6385
spec 6373 5 6386
= 169 6355
imp 6388 89
all 6389
imp 6390 89
+ 6360 17
= 765 6392
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
imp 6391 6397
imp 6398 89
* 636 765
s 6400
= 7 6401
imp 6402 89
all 6403
imp 6404 89
* 1 6401
+ 6406 5
= 798 6407
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
imp 6405 6412
imp 6413 89
* 636 590
s 6415
= 169 6416
imp 6417 89
all 6418
imp 6419 89
* 1 6416
+ 6421 17
= 597 6422
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 6420 6427
imp 6428 89
= 7 6416
imp 6430 89
all 6431
imp 6432 89
+ 6421 5
= 597 6434
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
imp 6433 6439
imp 6440 89
imp 6441 104
imp 6429 6442
* 638 597
s 6444
= 169 6445
imp 6446 89
all 6447
imp 6448 89
* 1 6445
+ 6450 17
= 765 6451
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
imp 6449 6456
imp 6457 89
= 7 6445
imp 6459 89
all 6460
imp 6461 89
+ 6450 5
= 765 6463
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
imp 6462 6468
imp 6469 89
imp 6470 104
imp 6458 6471
all 6472
* 380 765
s 6474
= 169 6475
imp 6476 89
all 6477
imp 6478 89
* 1 6475
+ 6480 17
= 798 6481
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
imp 6479 6486
imp 6487 89
= 7 6475
imp 6489 89
all 6490
imp 6491 89
+ 6480 5
= 798 6493
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 6492 6498
imp 6499 89
imp 6500 104
imp 6488 6501
all 6502
all 6503
= 1036 540
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 538 6509
imp 6510 89
= 1036 692
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
imp 691 6516
imp 6517 89
imp 6518 104
imp 6511 6519
all 6520
all 6521
all 6522
spec 705 446 1590
spec 6523 127 6524
spec 6504 17 6525
spec 6473 1 6526
spec 6443 5 6527
= 740 127
imp 6529 89
all 6530
imp 6531 89
= 637 446
imp 6533 89
all 6534
imp 6535 89
imp 6414 6441
imp 6536 6537
imp 758 5874
all 6539
spec 6540 17 1590
spec 6538 1 6541
mp 6532 6542 1590
mp 6368 6543 1590
mp 4932 6528 6544
mp 5121 6545 1590
subst 6414 1 5 6546 1590
mp 6399 1590 6547
intro 6548
gen 6549
mp 6370 6387 6550
intro 6551
dne 6552
intro 6553
intro 6554
intro 6555
gen 6556
gen 6557
gen 6558
gen 6559
gen 6560
gen 6561
gen 6562
mp 832 6353 6563
intro 6564
imp 445 365
imp 326 6566
all 6567
+ 446 17
+ 6569 1
= 6570 5
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
imp 6568 6575
imp 6576 89
imp 6577 89
imp 326 6578
imp 6579 89
imp 6580 89
all 6581
+ 1312 1
= 6583 5
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
imp 368 6588
imp 6589 89
imp 6590 89
imp 326 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
spec 378 113 1590
spec 6596 5 6597
imp 807 277
imp 948 6599
all 6600
all 6601
imp 6602 89
imp 1004 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
imp 774 725
imp 758 6612
all 6613
all 6614
imp 6615 89
all 6616
+ 446 1
= 6618 5
imp 6619 89
all 6620
imp 6621 89
imp 2511 365
imp 326 6623
all 6624
= 1030 5
imp 6626 89
all 6627
imp 6628 89
imp 807 725
imp 948 6630
all 6631
all 6632
imp 6633 89
all 6634
imp 6635 89
imp 6629 6636
imp 6625 6637
imp 326 6638
imp 5873 725
imp 589 6640
all 6641
all 6642
imp 6643 89
all 6644
imp 6645 89
imp 2220 6646
imp 368 6647
imp 326 6648
all 6649
= 1179 599
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
imp 596 6655
imp 6656 89
imp 6657 725
imp 589 6658
all 6659
all 6660
imp 6661 89
all 6662
imp 6663 89
imp 4983 6664
imp 368 6665
imp 326 6666
all 6667
all 6668
spec 738 127 1590
spec 6669 112 6670
spec 6650 17 6671
spec 6639 1 6672
mp 326 6673 1590
mp 6568 6674 1590
= 6618 6569
imp 6676 89
all 6677
imp 6678 89
= 1030 1312
imp 6680 89
all 6681
imp 6682 89
imp 6587 6629
imp 6683 6684
= 2216 17
imp 6686 89
all 6687
imp 6688 89
imp 108 2220
imp 6689 6690
all 6691
+ 127 5
spec 125 127 1590
spec 6692 6693 6694
spec 6685 1 6695
= 6693 6693
spec 6677 5 1590
refl 6693
law 6699
mp 6697 6698 6700
intro 6701
mp 6679 6696 6702
mp 6574 6703 1590
mp 6622 6675 6704
imp 5873 277
imp 1116 6706
all 6707
all 6708
imp 6709 89
imp 1841 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
= 637 5407
imp 6719 89
all 6720
imp 6721 89
* 1 5407
+ 6723 127
= 5 6724
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
imp 6722 6729
imp 6730 89
= 127 5509
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 5507 6736
imp 6737 89
= 112 5509
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
imp 5507 6743
imp 6744 89
imp 6738 6745
imp 948 6746
all 6747
all 6748
imp 6749 89
imp 6731 6750
imp 6751 89
imp 6752 89
all 6753
imp 2511 494
imp 326 6755
all 6756
= 8 590
imp 6758 89
all 6759
imp 6760 89
imp 6761 575
imp 326 6762
all 6763
* 848 127
s 6765
= 169 6766
imp 6767 89
all 6768
imp 6769 89
* 1 6766
+ 6771 17
= 5 6772
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
imp 6770 6777
imp 6778 89
= 446 599
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
imp 596 6784
imp 6785 89
imp 6786 613
imp 1116 6787
all 6788
all 6789
imp 6790 89
imp 6779 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
imp 361 6796
imp 6764 6797
imp 571 6798
imp 361 450
imp 326 6800
all 6801
= 5 5114
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 5113 6807
imp 6808 89
= 590 767
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
imp 764 6814
imp 6815 89
= 112 767
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
imp 764 6821
imp 6822 89
imp 6816 6823
imp 589 6824
all 6825
all 6826
imp 6827 89
imp 6809 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 445 6833
imp 6802 6834
imp 441 6835
all 6836
spec 629 1 1590
spec 628 5 6838
spec 6837 112 6839
spec 6799 17 6840
mp 322 6841 1590
mp 6757 6842 1590
= 6583 17
imp 6844 89
all 6845
imp 6846 89
= 113 1312
imp 6848 89
all 6849
imp 6850 89
= 128 2747
imp 6852 89
all 6853
imp 6854 89
+ 2747 1
= 6856 5
imp 6857 89
all 6858
imp 6859 89
imp 6860 710
imp 6855 6861
= 6618 17
imp 6863 89
all 6864
imp 6865 89
imp 108 6622
imp 6866 6867
all 6868
spec 125 17 1590
spec 6869 6569 6870
spec 6862 5 6871
+ 17 446
= 6873 6569
spec 6849 446 1590
+ 1 112
= 113 6876
spec 15 17 1590
spec 6877 446 6878
mp 6874 6875 6879
intro 6880
mp 6851 6872 6881
mp 6847 6882 1590
mp 117 6843 6883
= 1990 1462
imp 6885 89
all 6886
imp 6887 89
+ 1467 590
= 17 6889
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
imp 6888 6894
imp 6895 89
imp 5896 277
imp 1457 6897
all 6898
all 6899
imp 6900 89
imp 6896 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
spec 6907 1 1590
imp 807 6745
imp 948 6911
all 6912
all 6913
imp 6914 89
imp 6731 6915
imp 6916 89
spec 6713 17 1590
mp 6731 1590 1590
= 446 5797
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
imp 5795 6924
imp 6925 89
= 127 5797
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 5795 6931
imp 6932 89
imp 6926 6933
imp 4979 6934
= 446 767
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
imp 764 6940
imp 6941 89
imp 6816 6942
imp 1457 6943
all 6944
spec 6945 5 1590
spec 6935 1 6946
mp 948 6947 1590
* 380 798
s 6949
= 7 6950
imp 6951 89
all 6952
imp 6953 89
* 1 6950
+ 6955 5
= 1036 6956
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
imp 6954 6961
imp 6962 89
imp 6963 6926
imp 4979 6964
imp 5896 6816
imp 1457 6966
all 6967
spec 6968 5 1590
spec 6965 1 6969
mp 948 6970 1590
mp 807 6971 1590
mp 6738 6948 6972
intro 6973
intro 6974
gen 6975
gen 6976
mp 6914 6919 6977
intro 6978
mp 6917 6918 6979
intro 6980
mp 6715 6910 6981
intro 6982
intro 6983
mp 6749 1590 1590
intro 6985
intro 6986
mp 6751 1590 6987
intro 6988
dne 6989
mp 6749 6984 6990
intro 6991
intro 6919
intro 6993
mp 6751 1590 6994
intro 6995
dne 6996
mp 6731 6992 6997
intro 6998
mp 6752 6999 1590
mp 6909 1590 7000
intro 7001
gen 7002
mp 6754 6884 7003
intro 7004
dne 7005
mp 6718 1590 7006
intro 7007
gen 7008
mp 6617 6705 7009
intro 7010
dne 7011
intro 7012
mp 6574 1590 1590
intro 7014
intro 7015
mp 6576 1590 7016
intro 7017
dne 7018
mp 6574 7013 7019
intro 7020
mp 6568 1590 1590
intro 7022
intro 7023
mp 6576 1590 7024
intro 7025
dne 7026
mp 6568 7021 7027
intro 7028
mp 6577 1590 1590
intro 7030
intro 7031
mp 6579 1590 7032
intro 7033
dne 7034
mp 6577 7029 7035
intro 7036
mp 326 1590 1590
intro 7038
intro 7039
mp 6579 1590 7040
intro 7041
dne 7042
mp 326 7037 7043
intro 7044
mp 6580 7045 1590
mp 6611 1590 7046
intro 7047
gen 7048
mp 6582 6598 7049
intro 7050
dne 7051
gen 7052
gen 7053
gen 7054
gen 7055
mp 791 6565 7056
intro 7057
= 169 127
imp 7059 89
all 7060
imp 7061 89
imp 774 6745
imp 7062 7063
all 7064
all 7065
imp 7066 89
all 7067
imp 7068 89
imp 361 7069
all 7070
= 25 17
imp 7072 89
all 7073
imp 7074 89
spec 7070 5 1590
spec 92 5 1590
mp 7075 7076 7077
intro 7078
= 169 636
imp 7080 89
all 7081
imp 7082 89
imp 7083 7063
all 7084
all 7085
imp 7086 89
all 7087
imp 7088 89
imp 501 7089
imp 7070 7090
all 7091
imp 262 726
all 7093
all 7094
imp 7095 89
all 7096
imp 7097 89
imp 1597 7098
ind 7070
= 0 270
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 268 7105
imp 7106 89
imp 5516 7107
imp 262 7108
all 7109
all 7110
spec 7096 0 1590
= 169 17
imp 7113 89
all 7114
imp 7115 89
spec 181 5 1590
imp 97 4987
imp 1684 7118
spec 5000 0 5001
spec 7119 5 7120
mp 262 7121 1590
spec 97 5 1590
mp 1597 7122 7123
mp 7116 7117 7124
intro 7125
dne 7126
intro 7127
intro 7128
gen 7129
gen 7130
mp 7111 7112 7131
intro 7132
intro 7133
mp 7099 7100 7134
mp 361 1590 1590
= 169 638
imp 7137 89
all 7138
imp 7139 89
imp 807 613
imp 7140 7141
all 7142
all 7143
imp 7144 89
all 7145
imp 7146 89
imp 5804 89
all 7148
imp 774 89
all 7150
imp 7151 89
= 798 270
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
imp 268 7157
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
all 7162
spec 417 446 1590
spec 7163 127 7164
spec 7152 5 7165
imp 5873 6823
imp 852 7167
all 7168
all 7169
imp 7170 89
all 7171
imp 7172 89
* 636 446
s 7174
= 169 7175
imp 7176 89
all 7177
imp 7178 89
* 1 7175
+ 7180 17
= 5 7181
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
imp 7179 7186
imp 7187 89
imp 6942 6823
imp 758 7189
all 7190
all 7191
imp 7192 89
imp 7188 7193
imp 7194 89
imp 7195 89
all 7196
= 313 446
imp 7198 89
all 7199
imp 7200 89
= 59 590
imp 7202 89
all 7203
imp 7204 89
imp 2511 7205
imp 326 7206
all 7207
* 638 590
s 7209
= 169 7210
imp 7211 89
all 7212
imp 7213 89
* 1 7210
+ 7215 17
= 5 7216
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
imp 7214 7221
imp 7222 89
= 590 800
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
imp 797 7228
imp 7229 89
= 112 800
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
imp 797 7235
imp 7236 89
imp 7230 7237
imp 948 7238
all 7239
all 7240
imp 7241 89
imp 7223 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 2511 7247
imp 7208 7248
imp 7201 7249
= 313 590
imp 7251 89
all 7252
imp 7253 89
= 59 597
imp 7255 89
all 7256
imp 7257 89
imp 361 7258
imp 326 7259
all 7260
= 5 6392
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
imp 6391 7266
imp 7267 89
= 597 5866
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
imp 5864 7273
imp 7274 89
= 112 5866
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 5864 7280
imp 7281 89
imp 7275 7282
imp 589 7283
all 7284
all 7285
imp 7286 89
imp 7268 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 6761 7292
imp 7261 7293
imp 7254 7294
all 7295
= 765 599
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
imp 596 7301
imp 7302 89
imp 7303 613
imp 589 7304
all 7305
all 7306
imp 7307 89
imp 585 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
imp 361 7313
imp 578 7314
imp 571 7315
all 7316
all 7317
spec 629 5 1590
spec 7318 112 7319
spec 7296 17 7320
spec 7250 1 7321
mp 441 7322 1590
= 8 597
imp 7324 89
all 7325
imp 7326 89
imp 7327 7205
imp 326 7328
spec 7329 1 1590
mp 326 7330 1590
= 128 590
imp 7332 89
all 7333
imp 7334 89
= 25 446
imp 7336 89
all 7337
imp 7338 89
imp 6622 108
imp 7339 7340
spec 125 1 1590
spec 124 112 7342
spec 7341 446 7343
mp 445 7344 1590
mp 7335 7345 1590
mp 6761 7331 7346
intro 7347
intro 7348
gen 7349
mp 453 7323 7350
= 2216 127
imp 7352 89
all 7353
imp 7354 89
imp 4983 108
imp 6013 7356
spec 124 590 7342
spec 7357 112 7358
* 636 597
s 7360
= 7 7361
imp 7362 89
all 7363
imp 7364 89
* 1 7361
+ 7366 5
= 765 7367
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
imp 7365 7372
imp 7373 89
= 8 765
imp 7375 89
all 7376
imp 7377 89
imp 7374 7378
= 8 798
imp 7380 89
all 7381
imp 7382 89
imp 807 7383
all 7384
= 8 1036
imp 7386 89
all 7387
imp 7388 89
imp 6380 7389
all 7390
all 7391
spec 634 590 1590
spec 7392 446 7393
spec 7385 17 7394
spec 7379 1 7395
mp 5804 7396 1590
mp 7327 7359 7397
mp 7355 7398 1590
mp 445 7351 7399
imp 5896 7237
imp 4425 7401
all 7402
all 7403
imp 7404 89
all 7405
imp 7406 89
spec 7405 1 1590
= 5 446
imp 7409 89
= 740 597
imp 7411 89
all 7412
imp 7413 89
= 590 6493
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
imp 6492 7419
imp 7420 89
= 127 6493
imp 7422 89
all 7423
imp 7424 89
imp 7425 89
imp 6492 7426
imp 7427 89
imp 7421 7428
imp 7414 7429
= 446 5866
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
imp 5864 7435
imp 7436 89
imp 7275 7437
imp 1116 7438
all 7439
spec 7440 5 1590
spec 7430 1 7441
mp 758 7442 1590
* 380 1036
s 7444
= 7 7445
imp 7446 89
all 7447
imp 7448 89
* 1 7445
+ 7450 5
= 1179 7451
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
imp 7449 7456
imp 7457 89
imp 7458 7421
imp 7414 7459
imp 5920 7275
imp 1116 7461
all 7462
spec 7463 5 1590
spec 7460 1 7464
mp 758 7465 1590
mp 5873 7466 1590
mp 6942 7443 7467
intro 7468
spec 6016 446 6017
spec 6023 446 6024
mp 852 7471 1590
mp 3888 7470 7472
mp 7410 7473 1590
mp 758 7469 7474
mp 6823 1590 7475
intro 7476
* 6 765
s 7478
= 169 7479
imp 7480 89
all 7481
imp 7482 89
* 1 7479
+ 7484 17
= 127 7485
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
imp 7483 7490
imp 7491 89
subst 4724 5 446 1590 4726
* 848 798
s 7494
= 7 7495
imp 7496 89
all 7497
imp 7498 89
* 1 7495
+ 7500 5
= 1036 7501
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
imp 7499 7506
imp 7507 89
* 1022 765
s 7509
= 7 7510
imp 7511 89
all 7512
imp 7513 89
* 1 7510
+ 7515 5
= 127 7516
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
imp 7514 7521
imp 7522 89
= 637 7495
imp 7524 89
all 7525
imp 7526 89
+ 7500 127
= 1036 7528
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
imp 7527 7533
imp 7534 89
* 1022 1036
s 7536
= 1046 7537
imp 7538 89
all 7539
imp 7540 89
* 1 7537
+ 7542 446
= 1179 7543
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
imp 7541 7548
imp 7549 89
= 7 7537
imp 7551 89
all 7552
imp 7553 89
+ 7542 5
= 1179 7555
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
imp 7554 7560
imp 7561 89
imp 7562 2612
imp 7550 7563
* 1222 1179
s 7565
= 169 7566
imp 7567 89
all 7568
imp 7569 89
* 1 7566
+ 7571 17
= 1084 7572
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
imp 7570 7577
imp 7578 89
= 7 7566
imp 7580 89
all 7581
imp 7582 89
+ 7571 5
= 1084 7584
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
imp 7583 7589
imp 7590 89
imp 7591 104
imp 7579 7592
all 7593
* 380 1084
s 7595
= 169 7596
imp 7597 89
all 7598
imp 7599 89
* 1 7596
+ 7601 17
= 1047 7602
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
imp 7600 7607
imp 7608 89
= 7 7596
imp 7610 89
all 7611
imp 7612 89
+ 7601 5
= 1047 7614
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 7613 7619
imp 7620 89
imp 7621 104
imp 7609 7622
all 7623
all 7624
= 1076 540
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
imp 538 7630
imp 7631 89
= 1076 692
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
imp 691 7637
imp 7638 89
imp 7639 104
imp 7632 7640
all 7641
all 7642
all 7643
spec 705 798 1590
spec 7644 765 7645
spec 7625 446 7646
spec 7594 112 7647
spec 7564 1 7648
mp 7535 7649 1590
mp 7508 7650 1590
subst 7523 112 1 7651 1590
intro 7652
* 6 1036
s 7654
= 169 7655
imp 7656 89
all 7657
imp 7658 89
* 1 7655
+ 7660 17
= 1179 7661
imp 7662 89
all 7663
imp 7664 89
imp 7665 89
imp 7659 7666
imp 7667 89
subst 4085 446 5 7493 4146
subst 7668 5 446 7669 1590
mp 7508 7653 7670
subst 7492 446 5 7493 7671
mp 6823 1590 7672
intro 7673
mp 7410 7477 7674
intro 7675
dne 7676
intro 7677
intro 7678
gen 7679
gen 7680
mp 7170 7408 7681
intro 7682
intro 7683
mp 7192 1590 1590
intro 7685
intro 7686
mp 7194 1590 7687
intro 7688
dne 7689
mp 7192 7684 7690
intro 7691
mp 7188 1590 1590
intro 7693
intro 7694
mp 7194 1590 7695
intro 7696
dne 7697
mp 7188 7692 7698
intro 7699
mp 7195 7700 1590
mp 7407 1590 7701
intro 7702
gen 7703
mp 7197 7400 7704
intro 7705
dne 7706
mp 7173 1590 7707
intro 7708
gen 7709
mp 7149 7166 7710
intro 7711
dne 7712
mp 7147 1590 7713
intro 7714
gen 7715
mp 7068 7136 7716
intro 7717
dne 7718
intro 7719
= 25 168
imp 7721 89
all 7722
imp 7723 89
imp 186 108
imp 7724 7725
spec 124 193 7342
spec 7726 17 7727
spec 102 1 1590
mp 102 7728 7729
mp 501 7730 1590
mp 361 7720 7731
intro 7732
intro 7733
gen 7734
mp 7092 7135 7735
mp 7071 7079 7736
intro 7737
intro 7738
intro 7739
gen 7740
gen 7741
gen 7742
gen 7743
mp 739 7058 7744
intro 7745
+ 548 5
= 7747 446
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
imp 691 7752
imp 7753 89
+ 548 17
= 7755 446
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
imp 538 7760
imp 7761 89
= 740 7175
imp 7763 89
all 7764
imp 7765 89
* 7175 1
+ 7767 112
= 7768 590
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
imp 7766 7773
imp 7774 89
= 7 7175
imp 7776 89
all 7777
imp 7778 89
+ 7767 5
= 7780 590
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
imp 7779 7785
imp 7786 89
imp 7787 1678
imp 7775 7788
* 7210 1
+ 7790 17
= 7791 597
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
imp 7214 7796
imp 7797 89
= 7 7210
imp 7799 89
all 7800
imp 7801 89
+ 7790 5
= 7803 597
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
imp 7802 7808
imp 7809 89
imp 7810 104
imp 7798 7811
all 7812
= 662 765
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
imp 661 7818
imp 7819 89
= 386 765
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
imp 384 7825
imp 7826 89
imp 7827 104
imp 7820 7828
all 7829
all 7830
spec 681 127 1590
spec 7831 263 7832
spec 7813 5 7833
spec 7789 1 7834
+ 7180 5
= 590 7836
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
imp 7779 7841
imp 7842 89
imp 7843 7787
* 592 1
+ 7845 5
= 7846 597
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 596 7851
imp 7852 89
imp 606 7853
all 7854
= 765 270
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
imp 268 7860
imp 7861 89
= 400 765
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
imp 268 7867
imp 7868 89
imp 7862 7869
all 7870
all 7871
spec 686 127 1590
spec 7872 112 7873
spec 7855 17 7874
spec 7844 5 7875
mp 547 7876 1590
mp 7762 7835 7877
spec 7844 1 7875
mp 699 7879 1590
mp 7754 7878 7880
intro 7881
intro 7882
gen 7883
gen 7884
gen 7885
gen 7886
gen 7887
mp 706 7746 7888
intro 7889
mp 268 1590 1590
intro 7891
intro 7892
mp 276 1590 7893
intro 7894
dne 7895
mp 268 1590 7896
mp 274 1590 1590
intro 7898
intro 7899
mp 276 1590 7900
intro 7901
dne 7902
spec 7757 1 1590
* 506 5
+ 7905 17
= 7906 1
subst 4150 127 270 1590 4314
= 7906 42
= 548 539
spec 66 264 1590
spec 7910 1 7911
refl 400
law 7913
subst 7909 399 269 7912 7914
subst 7907 270 127 7908 7915
mp 401 7904 7916
intro 7917
mp 7759 1590 7918
intro 7919
gen 7920
mp 273 7903 7921
intro 7922
dne 7923
mp 404 7897 7924
intro 7925
intro 7926
gen 7927
gen 7928
gen 7929
gen 7930
mp 687 7890 7931
intro 7932
imp 648 89
all 7934
+ 643 17
= 644 7936
= 4289 6876
imp 7938 2520
spec 4298 17 4299
spec 7939 643 7940
+ 4632 127
= 7942 1
+ 4620 112
+ 4632 112
= 7944 7945
imp 361 1678
imp 121 7947
spec 214 5 1590
spec 7948 1 7949
= 740 638
imp 7951 89
all 7952
imp 7953 89
= 637 848
imp 7955 89
all 7956
imp 7957 89
+ 952 112
= 7959 590
+ 4620 127
= 7961 590
imp 7962 204
imp 7960 7963
imp 7958 7964
= 1046 1022
imp 7966 89
all 7967
imp 7968 89
+ 1120 127
= 7970 597
* 848 1
+ 7972 446
= 7973 597
imp 7974 204
imp 7971 7975
imp 7969 7976
all 7977
= 1990 1222
imp 7979 89
all 7980
imp 7981 89
+ 1461 446
= 7983 765
* 1022 1
+ 7985 17
= 7986 765
imp 7987 204
imp 7984 7988
imp 7982 7989
all 7990
all 7991
= 637 1187
imp 7993 89
all 7994
imp 7995 89
+ 1223 112
= 7997 798
* 1222 1
+ 7999 17
= 8000 798
imp 8001 204
imp 7998 8002
imp 7996 8003
all 8004
all 8005
all 8006
= 644 1036
= 647 1036
imp 8009 204
imp 8008 8010
imp 642 8011
all 8012
all 8013
all 8014
all 8015
spec 656 446 1590
spec 8016 127 8017
spec 8007 17 8018
spec 7992 112 8019
spec 7978 1 8020
spec 7965 5 8021
mp 7954 8022 1590
mp 648 8023 1590
mp 645 8024 1590
mp 108 7950 8025
= 1046 848
imp 8027 89
all 8028
imp 8029 89
= 7942 590
= 7944 590
imp 8032 361
imp 8031 8033
imp 8030 8034
= 1990 1022
imp 8036 89
all 8037
imp 8038 89
+ 1120 446
= 8040 597
+ 7972 127
= 8042 597
imp 8043 204
imp 8041 8044
imp 8039 8045
all 8046
= 1023 1222
imp 8048 89
all 8049
imp 8050 89
+ 1461 590
= 8052 765
imp 8053 7988
imp 8051 8054
all 8055
all 8056
spec 8007 112 8018
spec 8057 17 8058
spec 8047 5 8059
spec 8035 1 8060
mp 642 8061 1590
mp 645 8062 1590
mp 648 8063 1590
mp 204 8026 8064
subst 4724 5 1 8065 4726
subst 3842 1 5 8066 3920
refl 7936
law 8068
subst 7946 5 1 8067 8069
= 1 7959
refl 647
law 8072
subst 8071 647 446 1590 8073
subst 4134 647 7936 8070 8074
subst 7943 446 7936 8075 1590
mp 7937 7941 8076
mp 2519 1590 8077
intro 8078
gen 8079
mp 7935 1590 8080
intro 8081
dne 8082
mp 37 1590 8083
intro 8084
gen 8085
mp 665 1590 8086
intro 8087
dne 8088
intro 8089
mp 673 1590 1590
intro 8091
intro 8092
mp 675 1590 8093
intro 8094
dne 8095
mp 673 8090 8096
intro 8097
mp 384 1590 1590
intro 8099
intro 8100
mp 675 1590 8101
intro 8102
dne 8103
mp 384 8098 8104
intro 8105
mp 676 8106 1590
intro 8107
mp 666 1590 1590
intro 8109
intro 8110
mp 668 1590 8111
intro 8112
dne 8113
mp 666 8108 8114
intro 8115
mp 661 1590 1590
intro 8117
intro 8118
mp 668 1590 8119
intro 8120
dne 8121
mp 661 8116 8122
intro 8123
mp 669 8124 1590
intro 8125
intro 8126
gen 8127
gen 8128
gen 8129
gen 8130
mp 682 7933 8131
intro 8132
s 7942
+ 8134 1
= 8135 7942
imp 8136 89
all 8137
imp 8138 89
spec 181 644 1590
+ 7959 1
= 8141 7942
imp 8142 89
all 8143
imp 8144 89
= 8135 7959
imp 8146 89
all 8147
imp 8148 89
+ 5159 446
s 8150
+ 8151 1
* 848 17
+ 8153 127
= 8152 8154
imp 8155 89
all 8156
imp 8157 89
+ 8154 1
= 8159 5
imp 8160 89
all 8161
imp 8162 89
= 8152 5
imp 8164 89
all 8165
imp 8166 89
imp 8163 8167
imp 8158 8168
* 1022 127
+ 8170 590
s 8171
+ 8172 1
= 8173 17
imp 8174 89
all 8175
imp 8176 89
= 8173 5
imp 8178 89
all 8179
imp 8180 89
imp 108 8181
imp 8177 8182
all 8183
s 644
spec 125 8185 1590
spec 8184 647 8186
spec 8169 644 8187
+ 4632 638
+ 8189 1
= 8190 7959
imp 8191 89
all 8192
imp 8193 89
= 8135 8189
imp 8195 89
all 8196
imp 8197 89
+ 5159 848
= 8152 8199
imp 8200 89
all 8201
imp 8202 89
+ 8199 1
= 8204 5
imp 8205 89
all 8206
imp 8207 89
imp 8208 8167
imp 8203 8209
+ 643 636
spec 8184 8211 8186
spec 8210 647 8212
+ 4632 636
+ 8214 1
= 8215 8189
imp 8216 89
all 8217
imp 8218 89
= 8135 8214
imp 8220 89
all 8221
imp 8222 89
+ 5159 638
= 8152 8224
imp 8225 89
all 8226
imp 8227 89
+ 8224 1
= 8229 5
imp 8230 89
all 8231
imp 8232 89
imp 8233 8167
imp 8228 8234
+ 643 380
spec 8184 8236 8186
spec 8235 8211 8237
= 8185 8236
= 8134 1
imp 8240 8167
spec 110 8185 1590
spec 8241 8236 8242
= 1 8214
addS 643 112
law 8245
refl 8236
law 8247
subst 8244 8236 8185 8246 8248
mp 8239 8243 8249
mp 8223 8238 8250
+ 4632 1
= 8252 4632
imp 8253 89
all 8254
imp 8255 89
+ 5159 1
= 8257 5159
imp 8258 89
all 8259
imp 8260 89
+ 5159 5
= 8229 8262
imp 8263 89
all 8264
imp 8265 89
imp 2506 8266
imp 8261 8267
+ 8170 1
= 8269 8170
imp 8270 89
all 8271
imp 8272 89
+ 8170 17
+ 8274 1
+ 8170 5
= 8275 8276
imp 8277 89
all 8278
imp 8279 89
imp 108 8280
imp 8273 8281
all 8282
+ 6195 1
= 8284 112
imp 8285 89
all 8286
imp 8287 89
+ 6195 17
+ 8289 1
= 8290 135
imp 8291 89
all 8292
imp 8293 89
imp 108 8294
imp 8288 8295
all 8296
all 8297
spec 144 643 1590
spec 8298 643 8299
spec 8283 380 8300
spec 8268 636 8301
spec 92 643 1590
mp 8256 8302 8303
mp 642 8304 1590
mp 8219 8251 8305
mp 8198 8213 8306
+ 952 1
= 8308 7959
imp 8309 89
all 8310
imp 8311 89
= 8190 952
imp 8313 89
all 8314
imp 8315 89
= 8204 8153
imp 8317 89
all 8318
imp 8319 89
+ 8153 1
= 8321 5
imp 8322 89
all 8323
imp 8324 89
imp 8325 8208
imp 8320 8326
+ 8170 1022
+ 8328 1
= 8329 17
imp 8330 89
all 8331
imp 8332 89
= 8329 5
imp 8334 89
all 8335
imp 8336 89
imp 108 8337
imp 8333 8338
all 8339
spec 125 8211 1590
spec 8340 646 8341
spec 8327 647 8342
* 638 168
+ 8344 1
= 8345 952
imp 8346 89
all 8347
imp 8348 89
= 8190 8344
imp 8350 89
all 8351
imp 8352 89
* 848 380
= 8204 8354
imp 8355 89
all 8356
imp 8357 89
+ 8354 1
= 8359 5
imp 8360 89
all 8361
imp 8362 89
imp 8363 8208
imp 8358 8364
* 636 6
spec 8340 8366 8341
spec 8365 646 8367
= 8211 8366
= 8189 1
imp 8370 8208
spec 110 8211 1590
spec 8371 8366 8372
= 1 8344
mulS 636 5
law 8375
refl 8366
law 8377
subst 8374 8366 8211 8376 8378
mp 8369 8373 8379
mp 8353 8368 8380
= 8359 1120
imp 8382 89
all 8383
imp 8384 89
imp 4987 8385
imp 5158 8386
= 1023 1022
imp 8388 89
all 8389
imp 8390 89
* 1022 17
+ 8392 1
= 8393 1461
imp 8394 89
all 8395
imp 8396 89
imp 108 8397
imp 8391 8398
all 8399
= 2098 112
imp 8401 89
all 8402
imp 8403 89
* 1222 17
+ 8405 1
= 8406 148
imp 8407 89
all 8408
imp 8409 89
imp 108 8410
imp 8404 8411
all 8412
all 8413
spec 157 636 1590
spec 8414 636 8415
spec 8400 6 8416
spec 8387 1 8417
mp 5154 8418 5193
mp 186 8419 1590
mp 8349 8381 8420
mp 8316 8343 8421
= 647 647
spec 8310 17 1590
mp 8423 8424 8073
intro 8425
mp 8312 8422 8426
mp 8194 8307 8427
mp 8149 8188 8428
= 647 644
= 7959 1
imp 8431 8163
spec 110 647 1590
spec 8432 644 8433
= 1 7942
refl 644
law 8436
subst 8435 644 446 1590 8437
subst 8431 446 644 8438 1590
mp 8430 8434 8439
mp 8145 8429 8440
mp 8139 8140 8441
intro 8442
imp 204 89
spec 236 1 1590
spec 235 5 8445
mp 8444 8446 1590
mp 186 8443 8447
intro 8448
dne 8449
intro 8450
intro 8451
intro 8452
gen 8453
gen 8454
gen 8455
gen 8456
gen 8457
gen 8458
mp 657 8133 8459
intro 8460
+ 5 269
= 8462 127
spec 7337 269 1590
* 5 506
+ 17 8465
= 8466 1
= 25 42
spec 15 5 1590
spec 8468 269 8469
subst 8467 270 127 7908 8470
mp 8463 8464 8471
intro 8472
mp 7339 1590 8473
intro 8474
gen 8475
mp 273 7903 8476
intro 8477
dne 8478
intro 8479
gen 8480
gen 8481
gen 8482
gen 8483
mp 635 8461 8484
intro 8485
= 7 127
imp 8487 89
all 8488
imp 8489 89
* 6 446
s 8491
* 8492 1
* 7175 17
s 8494
= 8493 8495
imp 8496 89
all 8497
imp 8498 89
imp 8490 8499
all 8500
imp 8501 89
all 8502
imp 204 450
imp 326 8504
all 8505
* 6 590
s 8507
* 8508 1
* 5791 17
s 8510
= 8509 8511
imp 8512 89
all 8513
imp 8514 89
imp 501 8515
all 8516
imp 8517 89
all 8518
imp 8519 89
imp 8506 8520
imp 441 8521
spec 520 17 1590
spec 8522 5 8523
mp 571 8524 1590
mp 578 8525 1590
+ 7180 112
= 5 8527
imp 8528 89
all 8529
imp 8530 89
imp 8531 89
imp 7766 8532
imp 8533 89
imp 774 6823
imp 758 8535
all 8536
all 8537
imp 8538 89
imp 8534 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
s 7905
* 505 446
+ 8546 17
* 8545 8547
+ 446 8548
= 8549 540
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
imp 538 8554
imp 8555 89
* 7210 112
s 8557
* 7209 597
+ 8559 127
* 8558 8560
+ 597 8561
= 8562 599
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
imp 596 8567
imp 8568 89
imp 606 8569
imp 589 8570
all 8571
all 8572
imp 8573 89
imp 8556 8574
imp 8575 89
s 399
* 263 127
+ 8578 5
* 8577 8579
+ 127 8580
spec 8542 8581 1590
= 25 505
imp 8583 89
all 8584
imp 8585 89
imp 121 6022
spec 175 5 1590
spec 8587 263 8588
= 128 505
imp 8590 89
all 8591
imp 8592 89
= 25 127
imp 8594 89
all 8595
imp 8596 89
= 113 446
imp 8598 89
all 8599
imp 8600 89
imp 6622 121
imp 8601 8602
= 128 17
imp 8604 89
all 8605
imp 8606 89
imp 108 710
imp 8607 8608
all 8609
spec 125 5 1590
spec 8610 112 8611
spec 8603 263 8612
mp 8597 8613 1590
+ 5690 1
= 8615 505
imp 8616 89
all 8617
imp 8618 89
= 128 5690
imp 8620 89
all 8621
imp 8622 89
* 51 446
= 6618 8624
imp 8625 89
all 8626
imp 8627 89
+ 8624 1
= 8629 5
imp 8630 89
all 8631
imp 8632 89
imp 8633 6622
imp 8628 8634
= 1030 17
imp 8636 89
all 8637
imp 8638 89
imp 108 6629
imp 8639 8640
all 8641
spec 125 112 1590
spec 8642 5286 8643
spec 8635 263 8644
= 112 5286
imp 2612 6622
spec 110 112 1590
spec 8647 5286 8648
= 1 5690
spec 56 112 1590
refl 5286
law 8652
subst 8650 5286 112 8651 8653
mp 8646 8649 8654
mp 8623 8645 8655
= 128 127
imp 8657 89
all 8658
imp 8659 89
= 8629 643
imp 8661 89
all 8662
imp 8663 89
imp 6622 8664
imp 4735 8665
= 313 638
imp 8667 89
all 8668
imp 8669 89
+ 4875 1
= 8671 952
imp 8672 89
all 8673
imp 8674 89
imp 108 8675
imp 8670 8676
all 8677
= 8671 148
imp 8679 89
all 8680
imp 8681 89
imp 108 8682
imp 571 8683
all 8684
all 8685
spec 157 51 1590
spec 8686 168 8687
spec 8678 112 8688
spec 8666 112 8689
mp 4731 8690 4744
spec 92 112 1590
mp 8660 8691 8692
mp 8619 8656 8693
mp 8593 8614 8694
mp 8586 8589 8695
mp 538 1590 8696
* 1 8579
+ 8698 127
* 8699 264
+ 8700 5
= 8581 8701
spec 8551 8699 1590
s 548
* 8704 8547
+ 446 8705
* 1 8547
+ 8707 446
* 8708 506
+ 8709 17
= 8706 8710
s 7767
* 7174 590
+ 8713 5
* 8712 8714
+ 590 8715
* 1 8714
+ 8717 590
* 8718 7175
+ 8719 5
= 8716 8720
all 8721
s 7790
* 7209 17
+ 8724 5
* 8723 8725
+ 17 8726
* 1 8725
+ 8728 17
* 8729 7210
+ 8730 5
= 8727 8731
all 8732
all 8733
spec 533 263 1590
spec 8734 127 8735
spec 8722 5 8736
spec 8711 1 8737
mp 8702 8703 8738
intro 8739
mp 8553 8697 8740
intro 8741
mp 8556 1590 8742
= 7845 8561
imp 8744 89
all 8745
imp 8746 89
* 6355 1
= 8748 5
imp 8749 89
all 8750
imp 8751 89
+ 765 5
= 8753 6392
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
imp 6391 8758
imp 8759 89
imp 8752 8760
imp 6399 8761
+ 8713 112
* 8495 8763
= 169 6401
imp 8765 89
all 8766
imp 8767 89
+ 6406 17
= 798 8769
imp 8770 89
all 8771
imp 8772 89
imp 8773 89
imp 8768 8774
imp 8775 89
* 6401 1
= 8777 5
imp 8778 89
all 8779
imp 8780 89
+ 798 5
= 8782 8769
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
imp 8768 8787
imp 8788 89
imp 8781 8789
imp 8776 8790
all 8791
= 169 6950
imp 8793 89
all 8794
imp 8795 89
+ 6955 17
= 1036 8797
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
imp 8796 8802
imp 8803 89
* 6950 1
= 8805 5
imp 8806 89
all 8807
imp 8808 89
+ 1036 5
= 8810 8797
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
imp 8796 8815
imp 8816 89
imp 8809 8817
imp 8804 8818
all 8819
all 8820
= 1179 540
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
imp 538 8826
imp 8827 89
+ 1179 5
= 8829 540
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
imp 538 8834
imp 8835 89
imp 552 8836
imp 8828 8837
all 8838
all 8839
all 8840
spec 566 590 1590
spec 8841 446 8842
spec 8821 5 8843
spec 8792 1 8844
spec 8762 8764 8845
mp 606 8846 1590
= 7845 8558
imp 8848 89
all 8849
imp 8850 89
* 848 597
s 8852
* 8853 127
s 8854
= 8748 8855
imp 8856 89
all 8857
imp 8858 89
* 8855 5
= 8748 8860
imp 8861 89
all 8862
imp 8863 89
imp 8859 8864
= 8777 17
imp 8866 89
all 8867
imp 8868 89
= 8777 69
imp 8870 89
all 8871
imp 8872 89
imp 8869 8873
all 8874
spec 346 8492 1590
spec 8875 8495 8876
spec 8865 8763 8877
= 7 590
imp 8879 89
all 8880
imp 8881 89
* 6 597
s 8883
* 8884 1
= 8885 8855
imp 8886 89
all 8887
imp 8888 89
imp 8882 8889
spec 8890 5 1590
mp 589 8891 1590
mp 8851 8878 8892
mp 8747 8847 8893
intro 8894
intro 8895
gen 8896
gen 8897
mp 8573 8743 8898
intro 8899
mp 8576 8582 8900
intro 8901
mp 8544 1590 8902
intro 8903
gen 8904
mp 8503 8526 8905
intro 8906
dne 8907
intro 8908
intro 8909
intro 8910
gen 8911
gen 8912
gen 8913
gen 8914
mp 630 8486 8915
intro 8916
mp 538 1590 1590
intro 8918
intro 8919
mp 546 1590 8920
intro 8921
dne 8922
mp 538 1590 8923
mp 544 1590 1590
intro 8925
intro 8926
mp 546 1590 8927
intro 8928
dne 8929
+ 590 17
= 8931 8527
imp 8932 89
all 8933
imp 8934 89
= 7767 17
imp 8936 89
all 8937
+ 7215 127
= 3852 8939
imp 8940 89
all 8941
imp 8942 89
* 8 7175
+ 8944 112
= 8931 8945
spec 8941 8 1590
* 18 7210
+ 8948 127
= 6876 8949
* 5 7175
+ 8951 112
subst 3971 590 8952 1590 4080
* 17 7210
+ 8954 127
+ 8955 1
= 8956 8949
* 7210 5
= 1 8958
refl 7767
law 8960
subst 8959 7767 17 1590 8961
subst 4634 17 7767 8962 4642
+ 8955 8958
= 8964 1
* 127 446
* 1 8966
* 5 8966
+ 2638 112
+ 8968 8969
+ 5 8970
+ 4082 8971
+ 8967 8972
+ 1 8973
= 1 8949
= 8949 1
+ 8968 2638
+ 5 8977
+ 4082 8978
+ 8967 8979
+ 1 8980
+ 8981 112
* 446 590
* 5 8983
* 17 8983
+ 8985 2640
+ 17 8986
+ 3767 8987
+ 8984 8988
+ 5 8989
+ 8990 127
= 8991 1
+ 8980 112
+ 1 8993
+ 8989 127
+ 5 8995
= 8996 8
= 8995 1
+ 8979 112
+ 8967 8999
+ 8988 127
+ 8984 9001
+ 8984 1
= 9002 9003
= 9001 1
+ 8978 112
+ 4082 9006
+ 8987 127
+ 3767 9008
+ 3767 1
= 9009 9010
= 9008 1
+ 8977 112
+ 5 9013
+ 8986 127
+ 17 9015
= 9016 25
+ 8986 1
+ 2640 1
+ 8985 9019
= 9018 9020
* 590 597
* 112 9022
+ 9023 5
+ 9024 1
+ 9023 8
= 9025 9026
all 9027
spec 23 8968 1590
spec 9028 2638 9029
spec 9021 112 9030
refl 9014
law 9032
subst 9017 9013 8970 9031 9033
+ 8987 1
+ 17 9018
= 9035 9036
+ 112 8
= 159 9038
all 9039
spec 23 5 1590
spec 9040 8977 9041
spec 9037 112 9042
subst 9012 9014 8971 9034 9043
refl 9007
law 9045
subst 9011 9006 8971 9044 9046
+ 8988 1
+ 3767 9035
= 9048 9049
+ 3769 5
+ 9051 1
+ 3769 8
= 9052 9053
all 9054
spec 23 4082 1590
spec 9055 8978 9056
spec 9050 112 9057
subst 9005 9007 8972 9047 9058
refl 9000
law 9060
subst 9004 8999 8972 9059 9061
+ 8989 1
+ 8984 9048
= 9063 9064
* 17 9022
+ 9066 5
+ 9067 1
+ 9066 8
= 9068 9069
all 9070
spec 23 8967 1590
spec 9071 8979 9072
spec 9065 112 9073
subst 8998 9000 8973 9062 9074
refl 8994
law 9076
subst 8997 8993 8973 9075 9077
+ 8990 1
+ 5 9063
= 9079 9080
spec 23 1 1590
spec 22 8980 9082
spec 9081 112 9083
subst 8992 8994 8974 9078 9084
= 8949 4289
= 8948 1
+ 8966 446
+ 51 9088
* 13 9089
+ 5 17
+ 8983 590
+ 51 9092
* 9091 9093
= 9094 1
+ 8967 4082
+ 1 9096
+ 9097 8978
+ 8984 3767
+ 5 9099
+ 9100 8987
= 9101 1
+ 9096 8978
+ 1 9103
+ 9099 8987
+ 5 9105
= 9106 8
+ 9099 1
+ 8984 9010
= 9108 9109
spec 9071 4082 9072
spec 9110 8978 9111
refl 9104
law 9113
subst 9107 9103 8980 9112 9114
+ 9100 1
+ 5 9108
= 9116 9117
spec 22 9096 9082
spec 9118 8978 9119
subst 9102 9104 8981 9115 9120
* 1 9089
* 5 9089
+ 9122 9123
* 5 9093
* 17 9093
+ 9125 9126
= 9127 1
+ 9097 9123
+ 9100 9126
= 9130 9116
= 9126 1
* 5 51
* 5 9088
+ 9133 9134
* 17 51
* 17 9092
+ 9136 9137
= 9138 1
+ 5 9134
+ 17 9137
= 9141 25
+ 8983 1
* 17 9143
+ 8985 70
= 9144 9145
* 112 8
+ 148 335
= 9147 9148
all 9149
spec 74 5 1590
spec 9150 8966 9151
spec 9146 446 9152
refl 9140
law 9154
subst 9142 9134 8977 9153 9155
+ 1 9137
= 9138 9157
spec 53 5 1590
refl 9135
law 9160
subst 9158 9133 5 9159 9161
subst 9139 9140 8978 9156 9162
* 17 313
+ 9136 70
= 9164 9165
spec 9150 51 9151
spec 9166 9088 9167
subst 9132 9135 8978 9163 9168
refl 9129
law 9170
subst 9131 9123 8978 9169 9171
+ 1 9126
= 9127 9173
= 9125 1
* 1 9088
+ 52 9176
* 5 9092
+ 9133 9178
= 9179 1
+ 1 9176
+ 5 9178
= 9182 8
* 5 9143
+ 8984 59
= 9184 9185
spec 74 1 1590
spec 73 8966 9187
spec 9186 446 9188
refl 9181
law 9190
subst 9183 9176 9096 9189 9191
+ 1 9178
= 9179 9193
refl 9177
law 9195
subst 9194 52 1 2190 9196
subst 9180 9181 9097 9192 9197
* 5 313
+ 9133 59
= 9199 9200
spec 73 51 9187
spec 9201 9088 9202
subst 9175 9177 9097 9198 9203
refl 9124
law 9205
subst 9174 9122 9097 9204 9206
subst 9128 9129 9098 9172 9207
* 9091 1
+ 59 70
= 9209 9210
spec 80 1 1590
spec 79 5 9212
spec 9211 9089 9213
subst 9095 9124 9098 9208 9214
subst 9095 9098 8981 9121 9215
* 13 7175
* 9091 7210
= 9218 9209
= 7210 1
+ 9088 51
+ 9092 51
= 9222 1
+ 51 446
+ 8966 9224
+ 8983 313
+ 51 9143
= 9226 9227
+ 9022 8
+ 9022 1
+ 5 9230
= 9229 9231
all 9232
spec 34 8966 1590
spec 9233 51 9234
spec 9228 446 9235
+ 446 51
+ 8966 9237
+ 590 51
+ 8983 9239
= 9240 9143
+ 1 590
= 1030 9242
spec 15 446 1590
spec 9243 51 9244
refl 9238
law 9246
subst 9241 9237 9224 9245 9247
+ 9092 1
+ 8983 1030
= 9249 9250
+ 9022 5
+ 9252 1
= 9253 9229
all 9254
spec 23 8966 1590
spec 9255 446 9256
spec 9251 51 9257
subst 9223 9238 9225 9248 9258
subst 9223 9225 9089 9236 9259
s 9088
= 1 9222
+ 9088 0
s 9263
+ 9092 0
s 9265
= 9266 193
add0 9088
law 9268
refl 9264
law 9270
subst 9267 9263 9088 9269 9271
addS 9088 0
law 9273
subst 9223 9264 9261 9272 9274
refl 9221
law 9276
subst 9262 9221 9261 9275 9277
= 7210 193
= 7209 1
+ 51 127
* 9281 446
* 9224 590
= 9283 1
+ 446 8966
spec 9243 8966 9244
+ 8624 8966
* 51 590
+ 9288 8983
+ 1 8983
= 9289 9290
spec 56 446 1590
refl 9287
law 9293
subst 9291 8624 446 9292 9294
* 9224 1
* 446 1
+ 55 9297
= 9296 9298
+ 51 5
* 9300 1
+ 55 59
= 9301 9302
all 9303
spec 80 51 1590
spec 9304 127 9305
spec 9299 446 9306
subst 9284 9287 9285 9295 9307
subst 9284 9285 9088 9286 9308
= 7209 2631
= 638 1
+ 127 51
= 6618 4294
spec 15 127 1590
spec 9313 51 9314
= 1 9237
= 9237 1
+ 127 0
s 9318
+ 446 0
s 9320
= 9321 193
add0 127
law 9323
refl 9319
law 9325
subst 9322 9318 127 9324 9326
addS 127 0
law 9328
subst 9317 9319 636 9327 9329
refl 9312
law 9331
subst 9316 9312 636 9330 9332
subst 9311 9312 9281 9315 9333
refl 7174
law 9335
subst 9310 636 9281 9334 9336
subst 9280 9282 9088 9309 9337
refl 7175
law 9339
subst 9279 7174 9088 9338 9340
subst 9220 9261 9221 9278 9341
subst 9220 9221 9089 9260 9342
refl 9217
law 9344
subst 9219 7175 9089 9343 9345
= 8948 7215
spec 8468 1 8469
refl 8944
law 9349
subst 9347 8 13 9348 9350
subst 9087 9217 9090 9346 9351
subst 9087 9090 8981 9216 9352
refl 8945
law 9354
subst 9086 8944 8981 9353 9355
subst 8976 8982 8974 9085 9356
subst 8975 8945 8974 9357 9355
+ 8971 9097
+ 2640 127
+ 8985 9360
+ 17 9361
+ 9362 9100
= 9363 1
+ 4082 8970
+ 8967 9365
+ 1 9366
+ 5 9367
+ 3767 9361
+ 8984 9369
+ 5 9370
+ 17 9371
= 9372 1
+ 5 9366
+ 1 9374
+ 17 9370
+ 5 9376
= 9377 8
= 9376 1
+ 5 9365
+ 8967 9380
+ 17 9369
+ 8984 9382
= 9383 9003
+ 17 9010
+ 3767 25
= 9385 9386
+ 5 113
= 9038 9388
all 9389
spec 34 5 1590
spec 9390 4082 9391
spec 9387 8970 9392
refl 9381
law 9394
subst 9384 9380 8972 9393 9395
+ 17 9003
+ 8984 25
= 9397 9398
spec 9390 8967 9391
spec 9399 9365 9400
subst 9379 9381 8973 9396 9401
refl 9375
law 9403
subst 9378 9374 8973 9402 9404
spec 9390 1 9391
spec 32 9366 9406
subst 9373 9375 8974 9405 9407
+ 8970 9097
+ 5 9409
+ 9361 9100
+ 17 9411
= 9412 25
= 9411 1
+ 4082 8969
+ 8967 9415
+ 1 9416
+ 8968 9417
+ 3767 9360
+ 8984 9419
+ 5 9420
+ 8985 9421
= 9422 1
+ 8968 9416
+ 1 9424
+ 8985 9420
+ 5 9426
= 9427 8
= 9426 1
+ 8968 9415
+ 8967 9430
+ 8985 9419
+ 8984 9432
= 9433 9003
+ 8985 9010
+ 8985 1
+ 3767 9436
= 9435 9437
+ 9023 1
+ 5 9439
= 9026 9440
all 9441
spec 34 8968 1590
spec 9442 4082 9443
spec 9438 8969 9444
refl 9431
law 9446
subst 9434 9430 9365 9445 9447
+ 8985 9003
+ 8984 9436
= 9449 9450
spec 9442 8967 9443
spec 9451 9415 9452
subst 9429 9431 9366 9448 9453
refl 9425
law 9455
subst 9428 9424 9366 9454 9456
+ 8985 8
+ 5 9436
= 9458 9459
spec 9442 1 9443
spec 9460 9416 9461
subst 9423 9425 9367 9457 9462
+ 8969 9097
+ 8968 9464
+ 9360 9100
+ 8985 9466
= 9467 9436
= 9466 1
+ 4082 112
+ 8967 9470
+ 1 9471
+ 2638 9472
+ 3767 127
+ 8984 9474
+ 5 9475
+ 2640 9476
= 9477 1
+ 2638 9471
+ 1 9479
+ 2640 9475
+ 5 9481
= 9482 8
= 9481 1
+ 2638 9470
+ 8967 9485
+ 2640 9474
+ 8984 9487
= 9488 9003
+ 2640 9010
+ 3767 9019
= 9490 9491
* 112 597
+ 9493 8
+ 9493 1
+ 5 9495
= 9494 9496
all 9497
spec 34 2638 1590
spec 9498 4082 9499
spec 9492 112 9500
refl 9486
law 9502
subst 9489 9485 9415 9501 9503
+ 2640 9003
+ 8984 9019
= 9505 9506
spec 9498 8967 9499
spec 9507 9470 9508
subst 9484 9486 9416 9504 9509
refl 9480
law 9511
subst 9483 9479 9416 9510 9512
+ 2640 8
+ 5 9019
= 9514 9515
spec 9498 1 9499
spec 9516 9471 9517
subst 9478 9480 9417 9513 9518
+ 112 9097
+ 2638 9520
+ 127 9100
+ 2640 9522
= 9523 9019
= 9522 1
+ 112 9096
+ 1 9526
+ 127 9099
+ 5 9528
= 9529 8
= 9528 1
+ 112 4082
+ 8967 9532
+ 127 3767
+ 8984 9534
= 9535 9003
= 128 4289
spec 15 112 1590
spec 9537 4082 9538
refl 9533
law 9540
subst 9536 9532 9470 9539 9541
+ 127 9003
+ 8984 128
= 9543 9544
+ 446 8
+ 5 6618
= 9546 9547
all 9548
spec 34 112 1590
spec 9549 8967 9550
spec 9545 4082 9551
subst 9531 9533 9471 9542 9552
refl 9527
law 9554
subst 9530 9526 9471 9553 9555
+ 127 8
+ 5 128
= 9557 9558
spec 9549 1 9550
spec 9559 9096 9560
subst 9525 9527 9472 9556 9561
refl 9521
law 9563
subst 9524 9520 9472 9562 9564
+ 9360 1
+ 2640 128
= 9566 9567
+ 9493 5
+ 9569 1
= 9570 9494
all 9571
spec 23 2638 1590
spec 9572 112 9573
spec 9568 9097 9574
subst 9469 9521 9473 9565 9575
subst 9469 9473 9417 9519 9576
refl 9465
law 9578
subst 9468 9464 9417 9577 9579
+ 9361 1
+ 8985 9566
= 9581 9582
spec 9028 8969 9029
spec 9583 9097 9584
subst 9414 9465 9418 9580 9585
subst 9414 9418 9367 9463 9586
refl 9410
law 9588
subst 9413 9409 9367 9587 9589
+ 9362 1
+ 17 9581
= 9591 9592
spec 9040 8970 9041
spec 9593 9097 9594
subst 9364 9410 9368 9590 9595
subst 9364 9368 8974 9408 9596
+ 8971 7767
+ 9362 8958
= 9599 9591
= 8958 1
* 9089 1
* 9093 5
= 9603 1
* 9088 1
+ 55 9605
* 9092 5
+ 244 9607
= 9608 1
+ 1 9605
+ 5 9607
= 9611 8
= 9607 1
* 8966 1
+ 9614 9297
* 8983 5
+ 9616 3775
= 9617 1
+ 8967 9297
+ 8984 3775
= 9620 9003
spec 2632 1 2633
refl 9619
law 9623
subst 9621 9297 4082 9622 9624
+ 1 3775
= 9617 9626
= 9616 1
* 127 4082
* 446 3767
= 9630 1
* 1 127
* 9632 446
* 2638 1
* 5 9297
= 9634 9635
spec 86 1 1590
spec 85 127 9637
spec 9636 446 9638
* 127 1
* 9640 446
* 2651 590
= 9642 2631
= 9297 4082
spec 66 127 1590
spec 9644 1 9645
refl 9641
law 9647
subst 9643 9640 9632 9646 9648
= 1 9642
* 2651 1
* 446 59
= 9651 9652
* 3775 1
* 590 59
= 9654 9655
all 9656
spec 86 127 1590
spec 9657 1 9658
spec 9653 446 9659
subst 9650 9641 9629 9660 9648
subst 9631 9641 9633 9649 9661
subst 9631 9633 8967 9639 9662
* 127 9297
* 446 3775
= 9665 9297
refl 9664
law 9667
subst 9666 9297 4082 9622 9668
* 8983 1
* 446 2604
= 9670 9671
spec 9657 446 9658
spec 9672 1 9673
subst 9628 9664 9629 9669 9674
subst 9628 9629 8967 9663 9675
refl 9615
law 9677
subst 9627 9614 8967 9676 9678
subst 9618 9619 9096 9625 9679
* 9092 1
+ 9670 2604
= 9681 9682
* 9252 1
* 9022 1
+ 9685 59
= 9684 9686
all 9687
spec 80 8966 1590
spec 9688 446 9689
spec 9683 1 9690
subst 9613 9615 9096 9680 9691
refl 9610
law 9693
subst 9612 9605 9096 9692 9694
+ 1 9607
= 9608 9696
refl 9606
law 9698
subst 9697 55 1 2192 9699
subst 9609 9610 9097 9695 9700
* 9093 1
+ 55 9681
= 9702 9703
spec 9304 9088 9305
spec 9704 1 9705
subst 9604 9606 9097 9701 9706
= 8958 64
subst 9708 7175 9089 9343 8961
subst 9601 9602 9097 9707 9709
refl 9598
law 9711
subst 9600 7767 9097 9710 9712
+ 1 8958
= 8964 9714
= 8955 1
= 8955 4289
= 8954 1
= 8954 70
refl 8951
law 9720
subst 9719 7175 9089 9343 9721
subst 9718 9123 8978 9169 9722
refl 8952
law 9724
subst 9717 8951 8978 9723 9725
subst 9716 9006 8971 9044 9726
+ 8952 7767
refl 9728
law 9729
subst 9715 8952 8971 9727 9730
subst 8965 9598 9359 9713 9731
subst 8965 9359 8974 9597 9732
subst 8965 8974 8945 9358 9733
subst 8957 7767 17 8963 9734
subst 8950 8952 590 8953 9735
mp 8946 8947 9736
intro 9737
mp 8943 1590 9738
intro 9739
gen 9740
mp 8938 1590 9741
intro 9742
dne 9743
mp 8935 1590 9744
intro 9745
gen 9746
mp 543 8930 9747
intro 9748
dne 9749
mp 557 8924 9750
intro 9751
intro 9752
intro 9753
gen 9754
gen 9755
gen 9756
gen 9757
gen 9758
mp 567 8917 9759
intro 9760
+ 3962 17
* 741 9762
+ 112 9763
= 9764 1
* 5 112
* 1 9766
* 1 2623
* 112 112
* 17 9769
* 1 9770
+ 17 2623
+ 5 9772
+ 9771 9773
+ 9768 9774
+ 9767 9775
+ 64 9776
* 5 9762
+ 9778 112
* 9779 636
+ 9780 17
= 1 9781
= 9781 1
+ 9771 9772
+ 9768 9784
+ 9767 9785
+ 64 9786
+ 9787 5
* 17 127
* 5 9789
* 112 127
* 5 9791
* 127 127
* 112 9793
* 5 9794
+ 112 9791
+ 9795 9796
+ 9792 9797
+ 9790 9798
+ 2621 9799
+ 9800 17
= 9801 1
+ 9786 5
+ 64 9803
+ 9799 17
+ 2621 9805
+ 2621 1
= 9806 9807
= 9805 1
+ 9785 5
+ 9767 9810
+ 9798 17
+ 9790 9812
+ 9790 1
= 9813 9814
= 9812 1
+ 9784 5
+ 9768 9817
+ 9797 17
+ 9792 9819
+ 9792 1
= 9820 9821
= 9819 1
+ 9772 5
+ 9771 9824
+ 9796 17
+ 9795 9826
+ 9795 1
= 9827 9828
= 9826 1
+ 5 2623
+ 17 9831
+ 112 25
+ 17 113
= 9833 9834
all 9559
spec 34 17 1590
spec 9836 5 9837
spec 9835 2623 9838
+ 2623 5
+ 17 9840
+ 9791 17
+ 112 9842
= 9843 113
+ 9791 1
+ 1 9791
= 9845 9846
spec 15 2623 1590
spec 9847 5 9848
refl 9841
law 9850
subst 9844 9840 9831 9849 9851
+ 9796 1
+ 112 9845
= 9853 9854
+ 6693 1
= 9856 9557
all 9857
spec 23 17 1590
spec 9858 2623 9859
spec 9855 5 9860
subst 9830 9841 9832 9852 9861
subst 9830 9832 9773 9839 9862
refl 9825
law 9864
subst 9829 9824 9773 9863 9865
+ 9797 1
+ 9795 9853
= 9867 9868
* 446 446
* 127 9870
* 17 9871
+ 9872 5
+ 9873 1
+ 9872 8
= 9874 9875
all 9876
spec 23 9771 1590
spec 9877 9772 9878
spec 9869 5 9879
subst 9823 9825 9774 9866 9880
refl 9818
law 9882
subst 9822 9817 9774 9881 9883
+ 9798 1
+ 9792 9867
= 9885 9886
* 17 8966
+ 9888 5
+ 9889 1
+ 9888 8
= 9890 9891
all 9892
spec 23 9768 1590
spec 9893 9784 9894
spec 9887 5 9895
subst 9816 9818 9775 9884 9896
refl 9811
law 9898
subst 9815 9810 9775 9897 9899
+ 9799 1
+ 9790 9885
= 9901 9902
* 112 446
* 17 9904
+ 9905 5
+ 9906 1
+ 9905 8
= 9907 9908
all 9909
spec 23 9767 1590
spec 9910 9785 9911
spec 9903 5 9912
subst 9809 9811 9776 9900 9913
refl 9804
law 9915
subst 9808 9803 9776 9914 9916
+ 9800 1
+ 2621 9901
= 9918 9919
+ 9840 1
+ 2623 8
= 9921 9922
all 9923
spec 23 64 1590
spec 9924 9786 9925
spec 9920 5 9926
subst 9802 9804 9777 9917 9927
= 9781 42
= 9780 1
+ 9768 17
+ 64 9931
+ 51 112
* 9932 9933
+ 9792 112
+ 2621 9935
* 9936 9281
= 9937 1
+ 64 9767
+ 9939 9785
+ 2621 9790
+ 9941 1
+ 2621 9814
= 9942 9943
spec 9924 9767 9925
spec 9944 9785 9945
* 64 9933
* 9931 9933
+ 9947 9948
* 2621 9281
* 9935 9281
+ 9950 9951
= 9952 1
+ 9939 9948
+ 9941 9951
= 9955 9942
= 9951 1
+ 9768 9771
+ 9958 9772
+ 9792 9795
+ 9960 1
+ 9792 9828
= 9961 9962
spec 9893 9771 9894
spec 9963 9772 9964
* 9768 9933
* 17 9933
+ 9966 9967
* 9792 9281
* 112 9281
+ 9969 9970
= 9971 1
+ 9958 9967
+ 9960 9970
= 9974 9961
= 9970 1
+ 9136 2623
* 112 51
+ 9978 9791
= 9979 9846
spec 53 17 1590
refl 9977
law 9982
subst 9980 9136 17 9981 9983
* 112 313
+ 9978 335
= 9985 9986
* 127 8
* 127 5
+ 9989 9640
= 9988 9990
all 9991
spec 74 17 1590
spec 9992 51 9993
spec 9987 112 9994
subst 9976 9977 9772 9984 9995
refl 9973
law 9997
subst 9975 9967 9772 9996 9998
+ 1 9970
= 9971 10000
= 9969 1
* 9768 51
* 9768 112
+ 10003 10004
* 9792 51
* 9792 127
+ 10006 10007
= 10008 1
+ 9768 10004
+ 9792 10007
= 10011 9821
= 10007 1
* 2623 112
* 1 10014
* 9791 127
* 5 10016
= 10017 59
* 9791 1
* 112 9640
= 10019 10020
* 9989 1
* 127 59
= 10022 10023
all 10024
spec 86 17 1590
spec 10025 112 10026
spec 10021 112 10027
refl 10015
law 10029
subst 10018 10014 9770 10028 10030
* 9792 1
* 5 10019
= 10032 10033
spec 85 2623 9637
spec 10034 112 10035
subst 10013 10015 9771 10031 10036
refl 10010
law 10038
subst 10012 10004 9771 10037 10039
+ 1 10007
= 10008 10041
spec 53 9768 1590
refl 10005
law 10044
subst 10042 10003 9768 10043 10045
subst 10009 10010 9958 10040 10046
* 9792 313
+ 10006 10032
= 10048 10049
* 9888 8
* 9888 5
* 9888 1
+ 10052 10053
= 10051 10054
all 10055
spec 74 9768 1590
spec 10056 51 10057
spec 10050 112 10058
subst 10002 10005 9958 10047 10059
refl 9968
law 10061
subst 10001 9966 9958 10060 10062
subst 9972 9973 9959 9999 10063
* 9935 1
+ 10032 335
= 10065 10066
* 9889 1
+ 10053 59
= 10068 10069
all 10070
spec 80 9768 1590
spec 10071 17 10072
spec 10067 9933 10073
subst 9957 9968 9959 10064 10074
subst 9957 9959 9785 9965 10075
refl 9954
law 10077
subst 9956 9948 9785 10076 10078
+ 1 9951
= 9952 10080
= 9950 1
* 64 51
* 64 112
+ 10083 10084
* 2621 51
* 2621 127
+ 10086 10087
= 10088 1
+ 64 10084
+ 2621 10087
= 10091 9807
* 2621 1
* 5 70
= 10093 10094
spec 85 5 9637
spec 10095 112 10096
refl 10090
law 10098
subst 10092 10084 9767 10097 10099
+ 1 10087
= 10088 10101
spec 53 64 1590
refl 10085
law 10104
subst 10102 10083 64 10103 10105
subst 10089 10090 9939 10100 10106
* 2621 313
+ 10086 10093
= 10108 10109
* 2623 8
* 2623 5
+ 10112 2687
= 10111 10113
all 10114
spec 74 64 1590
spec 10115 51 10116
spec 10110 112 10117
subst 10082 10085 9939 10107 10118
refl 9949
law 10120
subst 10081 9947 9939 10119 10121
subst 9953 9954 9940 10079 10122
* 9936 1
+ 10093 10065
= 10124 10125
* 9840 1
+ 2687 59
= 10127 10128
all 10129
spec 80 64 1590
spec 10130 9931 10131
spec 10126 9933 10132
subst 9938 9949 9940 10123 10133
subst 9938 9940 9787 9946 10134
* 9932 380
* 9936 636
= 10137 10124
= 636 1
+ 112 51
spec 9537 51 9538
= 1 9312
= 9312 1
s 1543
= 9319 193
add0 112
law 10146
refl 10144
law 10148
subst 10145 1543 112 10147 10149
addS 112 0
law 10151
subst 10143 10144 380 10150 10152
refl 10140
law 10154
subst 10142 10140 380 10153 10155
subst 10139 10140 9933 10141 10156
refl 10136
law 10158
subst 10138 380 9933 10157 10159
* 1 636
= 9780 10161
= 9779 1
+ 64 9768
+ 10164 17
+ 2621 9792
+ 10166 1
+ 2621 9821
= 10167 10168
spec 9924 9768 9925
spec 10169 17 10170
= 9779 6876
= 9778 1
* 1 9831
* 5 25
+ 2621 59
= 10175 10176
spec 73 5 9187
spec 10177 2623 10178
= 9778 59
= 9762 1
= 9762 42
= 9640 9632
spec 66 112 1590
spec 10183 17 10184
refl 523
law 10186
subst 10182 430 2623 10185 10187
subst 10181 9840 9831 9849 10188
refl 526
law 10190
subst 10180 523 9831 10189 10191
subst 10173 10174 10164 10179 10192
refl 527
law 10194
subst 10172 526 10164 10193 10195
subst 10163 10165 9932 10171 10196
refl 528
law 10198
subst 10162 527 9932 10197 10199
subst 9930 10136 9934 10160 10200
subst 9930 9934 9787 10135 10201
refl 529
law 10203
subst 9929 528 9787 10202 10204
subst 9783 9788 9777 9928 10205
subst 9782 529 9777 10206 10204
+ 9771 9831
+ 9768 10208
+ 9767 10209
+ 64 10210
+ 17 10211
+ 17 9791
+ 9795 10213
+ 9792 10214
+ 9790 10215
+ 2621 10216
+ 112 10217
= 10218 1
+ 17 10210
+ 64 10220
+ 112 10216
+ 2621 10222
= 10223 9807
= 10222 1
+ 17 10209
+ 9767 10226
+ 112 10215
+ 9790 10228
= 10229 9814
= 10228 1
+ 17 10208
+ 9768 10232
+ 112 10214
+ 9792 10234
= 10235 9821
= 10234 1
+ 9771 9832
+ 112 10213
+ 9795 10239
= 10240 9828
refl 10238
law 10242
subst 10241 9832 9773 9839 10243
+ 112 9828
+ 9795 113
= 10245 10246
spec 9836 9771 9837
spec 10247 9831 10248
subst 10237 10238 9774 10244 10249
refl 10233
law 10251
subst 10236 10232 9774 10250 10252
+ 112 9821
+ 9792 113
= 10254 10255
spec 9836 9768 9837
spec 10256 10208 10257
subst 10231 10233 9775 10253 10258
refl 10227
law 10260
subst 10230 10226 9775 10259 10261
+ 112 9814
+ 9790 113
= 10263 10264
spec 9836 9767 9837
spec 10265 10209 10266
subst 10225 10227 9776 10262 10267
refl 10221
law 10269
subst 10224 10220 9776 10268 10270
+ 112 9807
+ 2621 113
= 10272 10273
spec 9836 64 9837
spec 10274 10210 10275
subst 10219 10221 9777 10271 10276
= 9764 113
= 9763 1
+ 1 2655
+ 51 10280
* 10281 9831
* 5 127
+ 5 10283
+ 51 10284
* 10285 10213
= 10286 1
+ 9767 9958
+ 64 10288
+ 9831 10289
+ 9790 9960
+ 2621 10291
+ 10213 10292
= 10293 1
+ 9771 2623
+ 9768 10295
+ 9767 10296
+ 64 10297
+ 5 10298
+ 9795 9791
+ 9792 10300
+ 9790 10301
+ 2621 10302
+ 17 10303
= 10304 1
+ 5 10297
+ 64 10306
+ 17 10302
+ 2621 10308
= 10309 9807
= 10308 1
+ 5 10296
+ 9767 10312
+ 17 10301
+ 9790 10314
= 10315 9814
= 10314 1
+ 5 10295
+ 9768 10318
+ 17 10300
+ 9792 10320
= 10321 9821
+ 17 9828
+ 9795 25
= 10323 10324
spec 9390 9771 9391
spec 10325 2623 10326
refl 10319
law 10328
subst 10322 10318 10208 10327 10329
+ 17 9821
+ 9792 25
= 10331 10332
spec 9390 9768 9391
spec 10333 10295 10334
subst 10317 10319 10209 10330 10335
refl 10313
law 10337
subst 10316 10312 10209 10336 10338
+ 17 9814
+ 9790 25
= 10340 10341
spec 9390 9767 9391
spec 10342 10296 10343
subst 10311 10313 10210 10339 10344
refl 10307
law 10346
subst 10310 10306 10210 10345 10347
+ 17 9807
+ 2621 25
= 10349 10350
spec 9390 64 9391
spec 10351 10297 10352
subst 10305 10307 10211 10348 10353
+ 2623 10289
+ 5 10355
+ 9791 10292
+ 17 10357
= 10358 25
= 10357 1
+ 2623 10288
+ 64 10361
+ 9791 10291
+ 2621 10363
= 10364 9807
= 10363 1
+ 2623 9958
+ 9767 10367
+ 9791 9960
+ 9790 10369
= 10370 9814
= 10369 1
+ 2623 9771
+ 9768 10373
+ 9791 9795
+ 9792 10375
= 10376 9821
spec 9847 9771 9848
refl 10374
law 10379
subst 10377 10373 10295 10378 10380
+ 9791 9821
+ 9792 9845
= 10382 10383
+ 8966 8
+ 8966 1
+ 5 10386
= 10385 10387
all 10388
spec 34 2623 1590
spec 10389 9768 10390
spec 10384 9771 10391
subst 10372 10374 10296 10381 10392
refl 10368
law 10394
subst 10371 10367 10296 10393 10395
+ 9791 9814
+ 9790 9845
= 10397 10398
spec 10389 9767 10390
spec 10399 9958 10400
subst 10366 10368 10297 10396 10401
refl 10362
law 10403
subst 10365 10361 10297 10402 10404
+ 9791 9807
+ 2621 9845
= 10406 10407
spec 10389 64 10390
spec 10408 10288 10409
subst 10360 10362 10298 10405 10410
refl 10356
law 10412
subst 10359 10355 10298 10411 10413
+ 10213 1
+ 17 9845
= 10415 10416
spec 9040 2623 9041
spec 10417 10289 10418
subst 10294 10356 10299 10414 10419
subst 10294 10299 10211 10354 10420
* 51 9831
* 10280 9831
+ 10422 10423
* 51 10213
* 10284 10213
+ 10425 10426
= 10427 1
+ 9831 10423
+ 10213 10426
= 10430 10415
= 10426 1
+ 9767 9771
+ 10164 10433
+ 9790 9795
+ 10166 10435
= 10436 1
+ 9768 10433
+ 64 10438
+ 9792 10435
+ 2621 10440
= 10441 9807
+ 9792 9814
+ 9790 9821
= 10443 10444
+ 9888 1
+ 5 10446
= 9891 10447
all 10448
spec 34 9768 1590
spec 10449 9767 10450
spec 10445 9771 10451
refl 10439
law 10453
subst 10442 10438 10288 10452 10454
spec 10169 10433 10170
subst 10437 10439 10289 10455 10456
* 2655 9831
+ 10174 10458
* 5 10213
* 10283 10213
+ 10460 10461
= 10462 1
+ 10164 10458
+ 10166 10461
= 10465 10167
= 10461 1
* 2655 5
* 2655 2623
+ 10468 10469
* 10283 17
* 10283 9791
+ 10471 10472
= 10473 1
+ 9767 10469
+ 9790 10472
= 10476 9814
= 10472 1
* 112 2623
* 1 10479
* 127 9791
* 5 10481
= 10482 59
= 10481 1
* 430 112
* 3962 127
= 10486 9632
refl 10485
law 10488
subst 10487 430 2623 10185 10489
= 1 10486
* 3962 1
* 127 335
= 10492 10493
all 9653
spec 86 112 1590
spec 10495 17 10496
spec 10494 112 10497
subst 10491 10485 10479 10498 10489
subst 10484 10485 10014 10490 10499
subst 10484 10014 9770 10028 10500
refl 10480
law 10502
subst 10483 10479 9770 10501 10503
* 10283 1
* 5 9640
= 10505 10506
spec 85 112 9637
spec 10507 2623 10508
subst 10478 10480 9771 10504 10509
refl 10475
law 10511
subst 10477 10469 9771 10510 10512
+ 1 10472
= 10473 10514
= 10471 1
* 1 148
* 5 146
= 10518 59
spec 10183 5 10184
refl 10517
law 10521
subst 10519 148 9766 10520 10522
spec 10507 5 10508
subst 10516 10517 9767 10523 10524
refl 10470
law 10526
subst 10515 10468 9767 10525 10527
subst 10474 10475 10433 10513 10528
* 10283 25
+ 10471 10505
= 10530 10531
* 2616 8
* 2616 5
* 2616 1
+ 10534 10535
= 10533 10536
all 10537
spec 74 2655 1590
spec 10538 5 10539
spec 10532 2623 10540
subst 10467 10470 10433 10529 10541
refl 10464
law 10543
subst 10466 10458 10433 10542 10544
+ 1 10461
= 10462 10546
refl 10459
law 10548
subst 10547 10174 10164 10179 10549
subst 10463 10464 10434 10545 10550
* 10284 1
+ 59 10505
= 10552 10553
spec 79 2655 9212
spec 10554 9831 10555
subst 10432 10459 10434 10551 10556
subst 10432 10434 10289 10457 10557
refl 10429
law 10559
subst 10431 10423 10289 10558 10560
+ 1 10426
= 10427 10562
= 10425 1
* 51 2623
+ 244 10565
* 51 9791
+ 4875 10567
= 10568 1
+ 5 10565
+ 17 10567
= 10571 25
spec 56 2623 1590
refl 10570
law 10574
subst 10572 10565 2623 10573 10575
+ 1 10567
= 10568 10577
spec 56 5 1590
refl 10566
law 10580
subst 10578 244 5 10579 10581
subst 10569 10570 9831 10576 10582
* 51 25
+ 4875 55
= 10584 10585
* 51 8
+ 244 55
= 10587 10588
all 10589
spec 74 51 1590
spec 10590 5 10591
spec 10586 2623 10592
subst 10564 10566 9831 10583 10593
refl 10424
law 10595
subst 10563 10422 9831 10594 10596
subst 10428 10429 10290 10561 10597
* 10285 1
+ 55 10552
= 10599 10600
spec 9304 10280 9305
spec 10601 9831 10602
subst 10287 10424 10290 10598 10603
subst 10287 10290 10211 10421 10604
* 10281 523
* 10285 9762
= 10607 10599
refl 10606
law 10609
subst 10608 523 9831 10189 10610
* 1 9762
= 9763 10612
= 741 1
+ 10280 51
+ 10284 51
= 10616 1
+ 51 2655
+ 1 10618
+ 5 313
+ 51 8
= 10620 10621
spec 34 1 1590
spec 33 51 10623
spec 10622 2655 10624
+ 2655 51
+ 1 10626
+ 10283 51
+ 5 10628
= 10629 8
+ 10283 1
+ 1 10283
= 10631 10632
spec 15 2655 1590
spec 10633 51 10634
refl 10627
law 10636
subst 10630 10626 10618 10635 10637
+ 10284 1
+ 5 10631
= 10639 10640
spec 22 2655 9082
spec 10641 51 10642
subst 10617 10627 10619 10638 10643
subst 10617 10619 10281 10625 10644
s 10280
= 1 10616
+ 10280 0
s 10648
+ 10284 0
s 10650
= 10651 193
add0 10280
law 10653
refl 10649
law 10655
subst 10652 10648 10280 10654 10656
addS 10280 0
law 10658
subst 10617 10649 10646 10657 10659
refl 10615
law 10661
subst 10647 10615 10646 10660 10662
= 741 193
= 643 1
* 9933 1
* 9281 5
= 10667 1
+ 55 335
+ 244 9989
= 10670 1
+ 1 335
+ 5 9989
= 10673 8
spec 10183 1 10184
refl 10672
law 10676
subst 10674 335 2655 10675 10677
+ 1 9989
= 10670 10679
refl 10669
law 10681
subst 10680 55 1 2192 10682
subst 10671 10672 10280 10678 10683
* 9281 1
+ 55 9640
= 10685 10686
spec 9304 112 9305
spec 10687 1 10688
subst 10668 10669 10280 10684 10689
= 643 64
refl 385
law 10692
subst 10691 380 9933 10157 10693
subst 10665 10666 10280 10690 10694
refl 522
law 10696
subst 10664 385 10280 10695 10697
subst 10614 10646 10615 10663 10698
subst 10614 10615 10281 10645 10699
refl 524
law 10701
subst 10613 522 10281 10700 10702
subst 10279 10606 10282 10611 10703
subst 10279 10282 10211 10605 10704
refl 525
law 10706
subst 10278 524 10211 10705 10707
subst 9765 10212 9777 10277 10708
subst 9765 9777 529 10207 10709
gen 10710
gen 10711
gen 10712
gen 10713
mp 534 9761 10714
intro 10715
imp 501 8499
all 10717
imp 10718 89
all 10719
imp 10720 89
imp 204 10721
all 10722
spec 10722 1 1590
spec 92 1 1590
mp 92 10724 10725
intro 10726
imp 384 8499
all 10728
imp 10729 89
all 10730
imp 10731 89
imp 234 10732
imp 10722 10733
all 10734
imp 1449 512
all 10736
imp 10737 89
all 10738
imp 10739 89
imp 97 10740
ind 10722
* 6 112
s 10743
* 10744 1
* 264 0
s 10746
= 10745 10747
imp 10748 89
all 10749
imp 10750 89
imp 1449 10751
all 10752
spec 10738 0 1590
spec 181 1 1590
imp 97 186
imp 262 10756
imp 108 4987
imp 1267 10758
all 10759
spec 125 193 1590
spec 10760 0 10761
spec 10757 1 10762
mp 1449 10763 1590
spec 97 1 1590
mp 97 10764 10765
mp 180 10755 10766
intro 10767
dne 10768
intro 10769
gen 10770
mp 10753 10754 10771
intro 10772
intro 10773
mp 10741 10742 10774
spec 7726 5 7727
mp 102 10776 7729
mp 234 10777 1590
mp 204 1590 10778
= 7 636
imp 10780 89
all 10781
imp 10782 89
* 7210 17
s 10784
= 8509 10785
imp 10786 89
all 10787
imp 10788 89
imp 10783 10789
all 10790
imp 10791 89
all 10792
imp 10793 89
* 462 5
= 10795 8712
imp 10796 89
all 10797
imp 10798 89
imp 10799 89
all 10800
= 113 112
imp 10802 89
all 10803
imp 10804 89
* 592 5
= 10806 8723
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
all 10811
imp 10812 89
imp 8490 10813
imp 8660 10814
imp 7208 10815
imp 7201 10816
imp 6761 7258
imp 326 10818
all 10819
* 760 5
s 8748
= 10821 10822
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
imp 234 10829
imp 7339 10830
imp 10820 10831
imp 7254 10832
all 10833
= 313 597
imp 10835 89
all 10836
imp 10837 89
= 59 765
imp 10839 89
all 10840
imp 10841 89
imp 445 10842
imp 326 10843
all 10844
* 793 5
* 6475 1
s 10847
= 10846 10848
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
imp 234 10855
imp 457 10856
imp 10845 10857
imp 10838 10858
all 10859
all 10860
spec 478 112 1590
spec 10861 17 10862
spec 10834 17 10863
spec 10817 5 10864
mp 441 10865 1590
mp 453 10866 1590
spec 92 17 1590
mp 10805 10867 10868
mp 815 10869 1590
= 7 638
imp 10871 89
all 10872
imp 10873 89
* 8853 17
s 10875
= 8885 10876
imp 10877 89
all 10878
imp 10879 89
imp 10874 10880
all 10881
imp 10882 89
all 10883
imp 10884 89
= 7 848
imp 10886 89
all 10887
imp 10888 89
* 7479 1
* 7510 17
s 10891
= 10890 10892
imp 10893 89
all 10894
imp 10895 89
imp 10889 10896
all 10897
imp 10898 89
all 10899
imp 10900 89
* 127 10876
+ 10902 17
* 8853 10903
s 10904
= 8885 10905
imp 10906 89
all 10907
imp 10908 89
imp 10874 10909
all 10910
* 17 8712
+ 10912 1
spec 10899 10913 1590
* 793 1
= 10915 5
imp 10916 89
all 10917
imp 10918 89
s 8958
* 8558 10920
* 112 10920
+ 10922 5
* 7210 10923
s 10924
= 1 10905
* 8853 1
s 10927
* 127 10928
+ 10929 1
* 8853 10930
s 10931
* 8855 10928
= 10932 10933
* 7510 1
s 10935
* 5 10936
+ 10937 1
* 7510 10938
s 10939
* 7510 5
s 10941
* 10942 10936
= 10940 10943
all 10944
spec 489 7210 1590
spec 10945 112 10946
spec 10934 5 10947
refl 10925
law 10949
subst 10926 10925 10921 10948 10950
= 1 127
imp 10952 89
* 8855 10876
= 8885 10954
imp 10955 89
all 10956
imp 10957 89
* 7510 446
s 10959
= 10915 10960
imp 10961 89
all 10962
imp 10963 89
* 10960 5
= 10915 10965
imp 10966 89
all 10967
imp 10968 89
imp 10964 10969
= 8805 17
imp 10971 89
all 10972
imp 10973 89
= 8805 69
imp 10975 89
all 10976
imp 10977 89
imp 10974 10978
all 10979
* 193 590
s 10981
spec 346 10982 1590
spec 10980 8558 10983
spec 10970 10920 10984
= 7 446
imp 10986 89
all 10987
imp 10988 89
= 10890 10960
imp 10990 89
all 10991
imp 10992 89
imp 8882 10993
spec 10994 1 1590
spec 210 1 1590
spec 209 127 10996
spec 349 1 1590
spec 348 127 10998
mp 10874 10999 1590
mp 2511 10997 11000
mp 10953 11001 1590
mp 10989 10995 11002
mp 8889 10985 11003
mp 10958 1590 11004
intro 11005
* 7510 112
s 11007
* 10960 11008
= 10890 11009
imp 11010 89
all 11011
imp 11012 89
subst 3842 1 127 1590 3920
* 848 765
s 11015
* 11016 1
= 11017 5
imp 11018 89
all 11019
imp 11020 89
* 10920 8558
= 1 10954
* 8855 1
* 1 8855
= 11024 11025
spec 66 8558 1590
spec 11026 10920 11027
refl 10921
law 11029
subst 11023 10921 11022 11028 11030
* 6445 1
= 11032 10876
imp 11033 89
all 11034
imp 11035 89
= 11017 11008
imp 11037 89
all 11038
imp 11039 89
* 11008 5
= 11017 11041
imp 11042 89
all 11043
imp 11044 89
imp 11040 11045
* 1022 798
s 11047
* 11048 1
= 11049 17
imp 11050 89
all 11051
imp 11052 89
= 11049 69
imp 11054 89
all 11055
imp 11056 89
imp 11053 11057
all 11058
spec 346 6416 1590
spec 11059 10920 11060
spec 11046 8558 11061
* 6416 17
= 11063 10920
spec 11034 17 1590
mp 11064 11065 1590
intro 11066
mp 11036 11062 11067
subst 11021 11022 10921 11031 11068
subst 11013 127 1 11014 11069
mp 10958 1590 11070
intro 11071
mp 10953 11006 11072
intro 11073
dne 11074
subst 10919 10921 10925 10951 11075
intro 11076
gen 11077
mp 10911 10914 11078
intro 11079
mp 10901 1590 11080
intro 11081
gen 11082
mp 10798 1590 11083
intro 11084
dne 11085
mp 10885 1590 11086
intro 11087
gen 11088
mp 10801 10870 11089
intro 11090
dne 11091
mp 10794 1590 11092
intro 11093
gen 11094
mp 10720 10779 11095
intro 11096
dne 11097
intro 11098
intro 11099
gen 11100
mp 10735 10775 11101
mp 10723 10727 11102
intro 11103
intro 11104
gen 11105
gen 11106
mp 521 10716 11107
intro 11108
s 148
* 17 11110
+ 11111 5
* 112 11112
s 11113
= 11114 1
* 17 17
* 5 11116
* 1 11117
* 1 17
+ 11119 2621
+ 11118 11120
+ 51 11121
s 430
* 11123 11110
= 1 11124
= 11124 1
+ 51 2621
+ 51 11119
* 11127 11128
+ 51 2623
+ 51 9766
* 11130 11131
= 11132 1
+ 11118 2621
+ 11128 11134
* 5 9770
+ 11136 2623
+ 11131 11137
= 11138 1
+ 11119 11134
+ 51 11140
+ 9766 11137
+ 51 11142
= 11143 313
+ 11136 1
+ 9766 11145
+ 9766 1
+ 11136 11147
= 11146 11148
+ 9789 8
+ 9789 1
+ 5 11151
= 11150 11152
all 11153
spec 34 11119 1590
spec 11154 11118 11155
spec 11149 2621 11156
refl 11141
law 11158
subst 11144 11140 11121 11157 11159
+ 11131 1
+ 51 11147
= 11161 11162
+ 9300 1
= 11164 10621
all 11165
spec 23 51 1590
spec 11166 11119 11167
spec 11163 11134 11168
subst 11139 11141 11122 11160 11169
* 51 11128
* 2621 11128
+ 11171 11172
* 51 11131
* 2623 11131
+ 11174 11175
= 11176 1
+ 11128 11172
+ 11131 11175
= 11179 11161
= 11175 1
+ 2621 11118
+ 2623 1
+ 1 2623
= 11183 11184
spec 15 2621 1590
spec 11185 11118 11186
* 2621 11119
+ 10086 11188
* 2623 51
* 2623 9766
+ 11190 11191
= 11192 1
+ 2621 11188
+ 2623 11191
= 11195 11183
= 11191 1
* 1 11116
* 5 11198
* 5 9769
* 17 11200
= 11201 1
* 64 11116
spec 10095 11116 10096
* 59 11116
* 69 9769
* 1 9769
= 11206 11207
= 70 11119
spec 66 5 1590
spec 11209 1 11210
refl 11205
law 11212
subst 11208 59 64 11211 11213
= 1 11206
spec 2647 1 2648
spec 84 11116 11216
subst 11215 11205 11199 11217 11213
subst 11202 11205 11203 11214 11218
subst 11202 11203 11118 11204 11219
* 17 11119
* 5 11221
* 112 9766
* 17 11223
= 11224 70
= 11223 1
* 11119 17
* 9766 1
* 5 335
= 11228 11229
spec 85 17 9637
spec 11230 17 11231
* 70 17
* 148 112
= 11234 2655
spec 2678 1 2679
refl 11233
law 11237
subst 11235 70 11119 11236 11238
= 1 11234
spec 10025 1 10026
spec 2646 17 11241
subst 11240 11233 11221 11242 11238
subst 11226 11233 11227 11239 11243
subst 11226 11227 11198 11232 11244
refl 11222
law 11246
subst 11225 11221 11198 11245 11247
spec 2689 11119 2690
subst 11197 11222 11199 11248 11249
subst 11197 11199 11118 11220 11250
refl 11194
law 11252
subst 11196 11188 11118 11251 11253
+ 1 11191
= 11192 11255
spec 53 2621 1590
refl 11189
law 11258
subst 11256 10086 2621 11257 11259
subst 11193 11194 11182 11254 11260
* 2623 313
+ 11190 2687
= 11262 11263
* 9791 8
* 9791 5
+ 11266 10019
= 11265 11267
all 11268
spec 74 2621 1590
spec 11269 51 11270
spec 11264 11119 11271
subst 11181 11189 11182 11261 11272
subst 11181 11182 11134 11187 11273
refl 11178
law 11275
subst 11180 11172 11134 11274 11276
+ 1 11175
= 11176 11278
= 11174 1
* 51 51
* 51 11119
+ 11281 11282
* 51 9766
+ 11281 11284
= 11285 1
+ 51 11282
+ 51 11284
= 11288 313
spec 56 11119 1590
refl 11287
law 11291
subst 11289 11282 11119 11290 11292
+ 1 11284
= 11285 11294
spec 56 51 1590
refl 11283
law 11297
subst 11295 11281 51 11296 11298
subst 11286 11287 11128 11293 11299
* 51 313
+ 11281 55
= 11301 11302
spec 10590 51 10591
spec 11303 11119 11304
subst 11280 11283 11128 11300 11305
refl 11173
law 11307
subst 11279 11171 11128 11306 11308
subst 11177 11178 11135 11277 11309
* 11130 1
+ 55 2687
= 11311 11312
spec 9304 2621 9305
spec 11313 11128 11314
subst 11133 11173 11135 11310 11315
subst 11133 11135 11122 11170 11316
* 11127 480
* 11130 11110
= 11319 11311
= 11110 1
+ 11119 51
+ 1 9766
= 11147 11323
spec 15 11119 1590
spec 11324 51 11325
s 11119
+ 9766 51
= 1 11328
= 11328 1
+ 11119 0
s 11331
+ 9766 0
s 11333
= 11334 193
add0 11119
law 11336
refl 11332
law 11338
subst 11335 11331 11119 11337 11339
addS 11119 0
law 11341
subst 11330 11332 11327 11340 11342
refl 11322
law 11344
subst 11329 11322 11327 11343 11345
= 11110 193
refl 480
law 11348
subst 11347 70 11119 11236 11349
subst 11321 11327 11322 11346 11350
subst 11321 11322 11128 11326 11351
refl 11318
law 11353
subst 11320 480 11128 11352 11354
* 1 11110
= 11124 11356
= 11123 1
+ 2621 51
spec 11185 51 11186
s 2621
+ 2623 51
= 1 11362
= 11362 1
+ 2621 0
s 11365
+ 2623 0
s 11367
= 11368 193
add0 2621
law 11370
refl 11366
law 11372
subst 11369 11365 2621 11371 11373
addS 2621 0
law 11375
subst 11364 11366 11361 11374 11376
refl 11359
law 11378
subst 11363 11359 11361 11377 11379
= 11123 193
refl 485
law 11382
subst 11381 69 2621 2680 11383
subst 11358 11361 11359 11380 11384
subst 11358 11359 11127 11360 11385
refl 486
law 11387
subst 11357 485 11127 11386 11388
subst 11126 11318 11129 11355 11389
subst 11126 11129 11122 11317 11390
subst 11125 486 11122 11391 11388
+ 11121 51
+ 9766 2623
+ 11136 11394
+ 11395 51
= 11396 1
+ 51 11120
+ 11118 11398
+ 11136 313
+ 51 11145
= 11400 11401
* 17 9794
+ 11403 8
+ 11403 1
+ 5 11405
= 11404 11406
all 11407
spec 34 11118 1590
spec 11408 51 11409
spec 11402 11120 11410
+ 11120 51
+ 11118 11412
+ 11394 51
+ 11136 11414
= 11415 11145
= 11414 1
+ 11119 11127
+ 9766 313
= 11419 11162
spec 11154 51 11155
spec 11420 2621 11421
+ 11119 11359
+ 9766 11362
= 11424 11147
refl 11423
law 11426
subst 11425 11359 11127 11360 11427
+ 11394 1
+ 9766 11183
= 11429 11430
+ 9789 5
+ 11432 1
= 11433 11150
all 11434
spec 23 11119 1590
spec 11435 2621 11436
spec 11431 51 11437
subst 11417 11423 11418 11428 11438
subst 11417 11418 11398 11422 11439
refl 11413
law 11441
subst 11416 11412 11398 11440 11442
+ 11395 1
+ 11136 11429
= 11444 11445
+ 11403 5
+ 11447 1
= 11448 11404
all 11449
spec 23 11118 1590
spec 11450 11120 11451
spec 11446 51 11452
subst 11397 11413 11399 11443 11453
subst 11397 11399 11122 11411 11454
s 11121
= 1 11396
+ 11121 0
s 11458
+ 11395 0
s 11460
= 11461 193
add0 11121
law 11463
refl 11459
law 11465
subst 11462 11458 11121 11464 11466
addS 11121 0
law 11468
subst 11397 11459 11456 11467 11469
refl 11393
law 11471
subst 11457 11393 11456 11470 11472
= 11114 193
= 11113 1
* 1 2621
+ 11476 5
+ 1 11477
* 17 11478
* 5 2623
+ 11480 17
+ 5 11481
* 112 11482
= 11483 1
* 17 11477
+ 70 11485
* 112 11481
+ 148 11487
= 11488 1
+ 11119 11485
+ 9766 11487
= 11491 11147
= 11487 1
* 17 11476
+ 11494 69
* 112 11480
+ 11496 430
= 11497 1
+ 11118 69
+ 11136 430
= 11500 11145
refl 11499
law 11502
subst 11501 69 2621 2680 11503
+ 1 430
= 11497 11505
= 11496 1
* 17 2621
* 1 11508
* 5 10479
= 11510 59
= 10479 1
* 2621 17
spec 2689 17 2690
* 69 17
= 10485 2655
refl 11515
law 11517
subst 11516 69 2621 2680 11518
= 1 10485
* 430 1
* 112 70
= 11521 11522
spec 10025 5 10026
spec 11523 17 11524
subst 11520 11515 11508 11525 11518
subst 11512 11515 11513 11519 11526
subst 11512 11513 11117 11514 11527
refl 11509
law 11529
subst 11511 11508 11117 11528 11530
* 11119 2621
spec 11230 2621 11231
* 70 2621
* 148 2623
= 11535 9768
refl 11534
law 11537
subst 11536 70 11119 11236 11538
= 1 11535
spec 2646 2621 11241
subst 11540 11534 11494 11541 11538
subst 11507 11534 11532 11539 11542
subst 11507 11532 11509 11533 11543
subst 11507 11509 11118 11531 11544
refl 11495
law 11546
subst 11506 11494 11118 11545 11547
subst 11498 11499 11134 11504 11548
+ 11480 1
* 112 11550
+ 11496 335
= 11551 11552
spec 9992 11476 9993
spec 11553 5 11554
subst 11493 11495 11134 11549 11555
refl 11490
law 11557
subst 11492 11485 11134 11556 11558
+ 1 11487
= 11488 11560
refl 11486
law 11562
subst 11561 70 11119 11236 11563
subst 11489 11490 11140 11559 11564
spec 9992 1 9993
spec 9149 11477 11566
subst 11484 11486 11140 11565 11567
subst 11484 11140 11121 11157 11568
= 11113 335
= 11112 1
+ 11477 1
+ 11481 5
= 11573 1
+ 11476 13
+ 11480 8
+ 5 11550
= 11576 11577
* 17 9791
+ 11579 8
+ 11579 1
+ 5 11581
= 11580 11582
all 11583
spec 34 11476 1590
spec 11584 1 11585
spec 11578 5 11586
+ 11476 8
+ 11480 18
= 11589 11550
refl 11588
law 11591
subst 11590 8 13 9348 11592
+ 11481 1
+ 11480 25
= 11594 11595
+ 11579 5
+ 11597 1
= 11598 11580
all 11599
spec 23 11476 1590
spec 11600 5 11601
spec 11596 1 11602
subst 11574 11588 11575 11593 11603
subst 11574 11575 11478 11587 11604
= 11112 13
= 11111 1
* 5 11128
* 17 11131
= 11609 1
+ 5 11476
spec 8468 11476 8469
* 5 11119
+ 9133 11613
* 17 9766
+ 9136 11615
= 11616 1
+ 5 11613
+ 17 11615
= 11619 25
= 11615 1
* 64 17
spec 10095 17 10096
* 59 17
* 69 112
= 11625 2655
refl 11624
law 11627
subst 11626 59 64 11211 11628
= 1 11625
spec 84 17 11216
subst 11630 11624 11613 11631 11628
subst 11621 11624 11622 11629 11632
subst 11621 11622 11476 11623 11633
refl 11618
law 11635
subst 11620 11613 11476 11634 11636
+ 1 11615
= 11616 11638
refl 11614
law 11640
subst 11639 9133 5 9159 11641
subst 11617 11618 11611 11637 11642
spec 9166 11119 9167
subst 11610 11614 11611 11643 11644
subst 11610 11611 11477 11612 11645
= 11111 70
refl 481
law 11648
subst 11647 480 11128 11352 11649
subst 11607 11608 11477 11646 11650
refl 482
law 11652
subst 11606 481 11477 11651 11653
subst 11571 11572 11478 11605 11654
refl 483
law 11656
subst 11570 482 11478 11655 11657
subst 11475 11479 11121 11569 11658
refl 484
law 11660
subst 11474 483 11121 11659 11661
subst 11115 11456 11393 11473 11662
subst 11115 11393 11122 11455 11663
subst 11115 11122 486 11392 11664
gen 11665
gen 11666
gen 11667
mp 490 11109 11668
intro 11669
* 5791 5
* 6416 1
s 11672
= 11671 11673
imp 11674 89
all 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
= 58 446
imp 11681 89
all 11682
spec 7207 193 1590
spec 317 1 1590
mp 317 11684 11685
imp 710 186
imp 7062 11687
spec 10760 17 10761
spec 11688 112 11689
+ 193 5
= 11691 17
spec 499 5 1590
+ 6 17
= 11694 1
+ 51 13
+ 168 5
= 1 11697
= 11697 1
+ 51 17
+ 11700 5
= 11701 1
+ 51 18
= 11703 313
refl 10621
law 11705
subst 11704 8 13 9348 11706
+ 11700 1
+ 51 25
= 11708 11709
spec 11166 5 11167
spec 11710 1 11711
subst 11702 10621 11696 11707 11712
= 11697 13
= 168 1
+ 5 51
spec 8468 51 8469
+ 17 51
= 1 11718
= 11718 1
+ 5 0
s 11721
s 1548
= 11723 193
add0 5
law 11725
refl 11722
law 11727
subst 11724 11721 5 11726 11728
addS 5 0
law 11730
subst 11720 11722 6 11729 11731
refl 11716
law 11733
subst 11719 11716 6 11732 11734
subst 11715 11716 9300 11717 11735
refl 7
law 11737
subst 11714 6 9300 11736 11738
subst 11699 11164 11696 11713 11739
subst 11698 7 11696 11740 11738
+ 313 5
spec 11166 1 11167
spec 11165 5 11743
= 11694 42
= 6 1
+ 1 51
spec 15 1 1590
spec 14 51 11748
= 1 11716
= 11716 1
+ 1 0
s 11752
= 11722 193
add0 1
law 11755
refl 11753
law 11757
subst 11754 11752 1 11756 11758
addS 1 0
law 11760
subst 11751 11753 193 11759 11761
refl 11747
law 11763
subst 11750 11747 193 11762 11764
subst 11746 11747 313 11749 11765
refl 11691
law 11767
subst 11745 193 313 11766 11768
subst 11695 11742 11696 11744 11769
subst 11695 11696 7 11741 11770
subst 11695 7 17 1590 11771
mp 11692 11693 11772
intro 11773
mp 501 11690 11774
mp 1311 11775 1590
mp 8490 11686 11776
* 7361 5
s 11032
= 11778 11779
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
all 11784
imp 11785 89
* 5791 1
* 5790 5790
* 5790 11788
s 11789
= 11787 11790
imp 11791 89
all 11792
= 313 5790
imp 11794 89
all 11795
imp 11796 89
spec 428 458 1590
spec 4741 446 4742
mp 4731 11799 4744
mp 7254 11800 1590
mp 11797 11798 11801
* 638 765
s 11803
* 11804 5
s 11017
= 11805 11806
imp 11807 89
all 11808
imp 11809 89
imp 11810 89
all 11811
imp 11812 89
* 636 17
* 636 7360
* 11814 11815
+ 11816 5
* 7361 11817
= 11818 11779
imp 11819 89
all 11820
imp 11821 89
* 380 5790
* 4260 11823
+ 11824 1
spec 11811 11825 1590
* 5791 11825
* 6416 11824
s 11828
= 11827 11829
spec 11820 11824 1590
= 11818 1
* 5791 11824
+ 11833 11787
* 7361 11816
+ 11835 11778
= 11836 1
+ 11833 11790
* 7360 7360
* 7360 11839
s 11840
+ 11835 11841
= 11842 1
* 591 11824
s 11844
+ 11833 11845
* 6354 11816
s 11847
+ 11835 11848
= 11849 1
+ 5791 591
* 11851 11824
s 11852
+ 7361 6354
* 11854 11816
s 11855
* 1 11816
s 11857
= 11856 11858
= 1 6445
= 6445 1
+ 380 168
* 11862 590
s 11863
+ 636 380
* 11865 597
s 11866
= 11867 1
+ 5790 591
s 11869
= 1 11854
+ 7361 1
+ 7360 1
s 11873
= 11872 11874
spec 11 5790 1590
spec 11875 591 11876
refl 11851
law 11878
subst 11871 11851 11870 11877 11879
= 11867 193
* 11865 1
+ 646 385
= 11882 11883
+ 638 5
* 11885 1
+ 4620 59
= 11886 11887
all 11888
spec 80 380 1590
spec 11889 168 11890
spec 11884 590 11891
refl 11864
law 11893
subst 11881 11863 11869 11892 11894
subst 11868 11870 11851 11880 11895
s 3747
= 6445 11897
+ 380 17
s 11899
= 1 11865
addS 380 17
law 11902
refl 11862
law 11904
subst 11901 11862 11900 11903 11905
= 638 193
+ 636 112
= 1 11908
refl 11899
law 11910
subst 11909 11899 127 1590 11911
refl 636
law 11913
subst 11907 127 11899 11912 11914
subst 9311 11900 11862 11906 11915
refl 6416
law 11917
subst 11898 636 11862 11916 11918
subst 11861 11864 11851 11896 11919
subst 11860 6416 11851 11920 11918
refl 11853
law 11922
subst 11859 11851 6416 11921 11923
+ 11833 11844
s 11925
+ 11835 11847
s 11927
= 11928 193
= 1 11855
* 11854 1
* 7361 1
* 6354 1
+ 11932 11933
= 11931 11934
+ 11804 5
* 11936 1
* 11804 1
+ 11938 59
= 11937 11939
all 11940
spec 80 5791 1590
spec 11941 591 11942
spec 11935 11824 11943
refl 11852
law 11945
subst 11930 11852 11925 11944 11946
refl 11926
law 11948
subst 11929 11925 11852 11947 11949
addS 11833 11844
law 11951
subst 11850 11926 11853 11950 11952
subst 11850 11853 11829 11924 11953
+ 11835 193
= 11842 11955
= 1 11847
= 11847 1
* 168 4260
* 590 11823
* 11959 11960
* 597 11815
* 1 11962
= 11963 11840
* 380 11814
= 1 11965
= 11965 1
* 380 278
* 636 5542
= 11969 646
refl 11968
law 11971
subst 11970 278 590 1590 11972
+ 11480 9766
+ 2621 11974
+ 5 11975
= 1 11969
= 11969 1
+ 5 2621
* 9933 11979
* 9281 9772
= 11981 1
+ 11979 11974
+ 9772 1
+ 17 11183
= 11984 11985
spec 9040 2621 9041
spec 11986 11974 11987
* 51 11979
* 112 11979
+ 11989 11990
* 51 9772
* 127 9772
+ 11992 11993
= 11994 1
+ 11979 11990
+ 9772 11993
= 11997 11984
= 11993 1
+ 9766 11480
+ 1 9789
= 11151 12001
spec 15 9766 1590
spec 12002 11480 12003
* 112 2621
+ 148 12005
* 127 2623
+ 146 12007
= 12008 1
+ 9766 12005
+ 9789 12007
= 12011 11151
= 12007 1
* 5 430
* 17 3962
= 12015 70
refl 12014
law 12017
subst 12016 430 2623 10185 12018
* 9766 17
* 9789 1
* 17 9640
= 12021 12022
spec 2647 112 2648
spec 12023 17 12024
* 148 17
* 146 112
= 12027 2655
refl 12026
law 12029
subst 12028 148 9766 10520 12030
= 1 12027
* 146 1
* 127 70
= 12033 12034
spec 10495 5 10496
spec 12035 17 12036
subst 12032 12026 12005 12037 12030
subst 12013 12026 12020 12031 12038
subst 12013 12020 12014 12025 12039
subst 12013 12014 11480 12019 12040
refl 12010
law 12042
subst 12012 12005 11480 12041 12043
+ 1 12007
= 12008 12045
refl 12006
law 12047
subst 12046 148 9766 10520 12048
subst 12009 12010 12000 12044 12049
* 127 25
+ 146 9640
= 12051 12052
* 446 8
+ 2651 9297
= 12054 12055
all 12056
spec 74 112 1590
spec 12057 5 12058
spec 12053 2621 12059
subst 11999 12006 12000 12050 12060
subst 11999 12000 11974 12004 12061
refl 11996
law 12063
subst 11998 11990 11974 12062 12064
+ 1 11993
= 11994 12066
= 11992 1
* 51 2621
+ 244 12069
+ 4875 10565
= 12071 1
+ 5 12069
+ 17 10565
= 12074 25
spec 56 2621 1590
refl 12073
law 12077
subst 12075 12069 2621 12076 12078
+ 1 10565
= 12071 12080
refl 12070
law 12082
subst 12081 244 5 10579 12083
subst 12072 12073 11979 12079 12084
spec 10586 2621 10592
subst 12068 12070 11979 12085 12086
refl 11991
law 12088
subst 12067 11989 11979 12087 12089
subst 11995 11996 11983 12065 12090
spec 10687 11979 10688
subst 11982 11991 11983 12091 12092
subst 11982 11983 11976 11988 12093
* 9933 278
* 9281 5542
= 12096 10685
= 5542 1
* 11700 5
* 9933 17
= 12100 1
+ 244 69
+ 4875 430
= 12103 1
+ 5 69
+ 17 430
= 12106 25
refl 12105
law 12108
subst 12107 69 2621 2680 12109
= 12103 11505
refl 12102
law 12112
subst 12111 244 5 10579 12113
subst 12104 12105 11979 12110 12114
= 10666 10669
spec 9304 17 9305
spec 12116 5 12117
subst 12101 12102 11979 12115 12118
= 5542 11119
= 380 1
spec 6877 51 6878
= 1 10140
= 10140 1
= 10144 193
add0 17
law 12126
refl 11723
law 12128
subst 12125 1548 17 12127 12129
addS 17 0
law 12131
subst 12124 11723 168 12130 12132
refl 11718
law 12134
subst 12123 11718 168 12133 12135
subst 12121 11718 11700 12122 12136
refl 278
law 12138
subst 12120 168 11700 12137 12139
subst 12098 12099 11979 12119 12140
refl 12095
law 12142
subst 12097 278 11979 12141 12143
* 1 5542
= 11969 12145
subst 12146 380 9933 10157 11972
subst 11978 12095 11980 12144 12147
subst 11978 11980 11976 12094 12148
subst 11977 11968 11976 12149 11972
+ 5 9766
* 11700 12151
+ 17 9789
* 9933 12153
= 12154 1
+ 2621 11480
+ 12151 12156
+ 2623 11579
+ 12153 12158
= 12159 1
+ 9766 12156
+ 5 12161
+ 9789 12158
+ 17 12163
= 12164 25
= 12163 1
+ 2621 12000
+ 9789 11579
+ 2623 12168
= 12169 11183
refl 12167
law 12171
subst 12170 12000 11974 12004 12172
+ 9789 11183
+ 2623 11151
= 12174 12175
+ 9904 8
+ 9904 1
+ 5 12178
= 12177 12179
all 12180
spec 34 9766 1590
spec 12181 2621 12182
spec 12176 11480 12183
subst 12166 12167 11975 12173 12184
refl 12162
law 12186
subst 12165 12161 11975 12185 12187
+ 12153 1
+ 17 11151
= 12189 12190
spec 9040 9766 9041
spec 12191 12156 12192
subst 12160 12162 11976 12188 12193
* 51 12151
* 17 12151
+ 12195 12196
* 51 12153
* 112 12153
+ 12198 12199
= 12200 1
+ 12151 12196
+ 12153 12199
= 12203 12189
= 12199 1
+ 69 11615
* 112 9789
+ 430 12207
= 12208 1
+ 2621 11615
+ 2623 12207
= 12211 11183
= 12207 1
* 2621 112
spec 2689 112 2690
* 430 127
= 12216 9632
refl 11625
law 12218
subst 12217 69 2621 2680 12219
= 1 12216
spec 11523 112 11524
subst 12221 11625 11615 12222 12219
subst 12213 11625 12214 12220 12223
subst 12213 12214 11480 12215 12224
refl 12210
law 12226
subst 12212 11615 11480 12225 12227
+ 1 12207
= 12208 12229
refl 12206
law 12231
subst 12230 69 2621 2680 12232
subst 12209 12210 12156 12228 12233
* 112 25
+ 430 335
= 12235 12236
spec 9992 5 9993
spec 12237 9766 12238
subst 12205 12206 12156 12234 12239
refl 12202
law 12241
subst 12204 12196 12156 12240 12242
+ 1 12199
= 12200 12244
= 12198 1
+ 244 11284
* 51 9789
+ 4875 12248
= 12249 1
+ 5 11284
+ 17 12248
= 12252 25
spec 56 9766 1590
refl 12251
law 12255
subst 12253 11284 9766 12254 12256
+ 1 12248
= 12249 12258
refl 12247
law 12260
subst 12259 244 5 10579 12261
subst 12250 12251 12151 12257 12262
spec 10586 9766 10592
subst 12246 12247 12151 12263 12264
refl 12197
law 12266
subst 12245 12195 12151 12265 12267
subst 12201 12202 12157 12243 12268
spec 12116 12151 12117
subst 12155 12197 12157 12269 12270
subst 12155 12157 11976 12194 12271
* 11700 4260
* 9933 11814
= 12274 10666
= 11814 1
* 9933 5
* 9281 17
= 12278 1
+ 244 148
+ 4875 146
= 12281 1
+ 5 148
+ 17 146
= 12284 25
refl 12283
law 12286
subst 12285 148 9766 10520 12287
+ 1 146
= 12281 12289
refl 12280
law 12291
subst 12290 244 5 10579 12292
subst 12282 12283 12151 12288 12293
spec 10687 5 10688
subst 12279 12280 12151 12294 12295
= 11814 11119
refl 4260
law 12298
subst 12297 380 9933 10157 12299
subst 12276 12277 12151 12296 12300
refl 12273
law 12302
subst 12275 4260 12151 12301 12303
* 1 11814
= 11965 12305
refl 11959
law 12307
subst 12306 168 11700 12137 12308
subst 11967 12273 12152 12304 12309
subst 11967 12152 11976 12272 12310
subst 11967 11976 11968 12150 12311
subst 11967 11968 5790 11973 12312
subst 11966 11959 5790 12313 12308
* 7360 1
= 12315 11840
= 1 11962
= 11962 1
* 590 380
* 12319 5790
* 597 636
* 12321 7360
* 1 7360
= 12322 12323
spec 3761 380 3762
refl 12320
law 12326
subst 12324 12319 5790 12325 12327
= 1 12322
* 12321 1
* 597 646
= 12330 12331
spec 3792 380 3793
spec 12332 5790 12333
subst 12329 12320 11960 12334 12327
subst 12318 12320 11788 12328 12335
refl 11960
law 12337
subst 12317 11960 11788 12336 12338
refl 11789
law 12340
subst 12316 11788 11960 12339 12341
subst 11964 5790 11959 12314 12342
* 11814 1
* 6354 12344
* 11965 2603
= 12345 12346
* 6400 59
* 765 1
* 643 12349
= 12348 12350
all 12351
* 4632 59
* 952 70
= 12353 12354
all 12355
all 12356
spec 436 168 1590
spec 12357 590 12358
spec 12352 4260 12359
spec 12347 11823 12360
subst 11958 11961 11789 12343 12361
refl 11844
law 12363
subst 11957 11844 11789 12362 12364
refl 11838
law 12366
subst 11956 11789 11844 12365 12367
subst 11843 11846 11829 11954 12368
+ 11835 1
= 11836 12370
refl 11834
law 12372
subst 12371 11787 11790 1590 12373
subst 11837 11838 11829 12369 12374
+ 11816 1
* 7361 12376
+ 11835 11932
= 12377 12378
* 11804 8
+ 11805 11938
= 12380 12381
all 12382
spec 74 5791 1590
spec 12383 11824 12384
spec 12379 1 12385
subst 11832 11834 11829 12375 12386
mp 11830 11831 12387
intro 12388
mp 11822 11826 12389
intro 12390
mp 11813 1590 12391
intro 12392
gen 12393
mp 11793 11802 12394
intro 12395
dne 12396
mp 11786 1590 12397
intro 12398
gen 12399
mp 11683 11777 12400
intro 12401
dne 12402
mp 11680 1590 12403
intro 12404
gen 12405
mp 233 1590 12406
intro 12407
dne 12408
intro 12409
intro 12410
intro 12411
intro 12412
gen 12413
gen 12414
gen 12415
gen 12416
mp 479 11670 12417
intro 12418
* 3962 69
= 12420 1
* 112 83
* 112 69
* 127 12423
= 12424 1
* 112 10094
* 146 148
= 1 12427
spec 12035 70 12036
refl 432
law 12430
subst 12428 432 12426 12429 12431
= 12424 9640
= 12423 1
* 17 148
= 1 12435
= 12435 1
= 12435 70
refl 10094
law 12439
subst 12438 70 11119 11236 12440
subst 12437 11613 11476 11634 12441
subst 12436 10094 11476 12442 12440
* 17 64
= 12005 1
* 1 69
= 12014 59
refl 12446
law 12448
subst 12447 69 2621 2680 12449
* 11119 5
spec 11230 5 11231
* 70 5
= 12026 11119
refl 12453
law 12455
subst 12454 70 11119 11236 12456
= 1 12026
spec 2646 5 11241
subst 12458 12453 12444 12459 12456
subst 12445 12453 12451 12457 12460
subst 12445 12451 12446 12452 12461
subst 12445 12446 11476 12450 12462
= 12423 335
refl 83
law 12465
subst 12464 59 64 11211 12466
subst 12434 12444 11476 12463 12467
subst 12434 11476 10094 12443 12468
refl 12422
law 12470
subst 12433 83 10094 12469 12471
subst 12425 12426 432 12432 12472
spec 10494 59 10497
subst 12421 12422 432 12473 12474
gen 12475
gen 12476
gen 12477
gen 12478
mp 437 12419 12479
intro 12480
spec 419 1 1590
mp 326 12482 1590
* 17 11116
s 12484
= 979 12485
imp 12486 89
all 12487
imp 12488 89
s 59
* 6 12490
= 12491 423
spec 12487 12490 1590
s 64
* 193 12494
* 1 1
* 1 12496
s 12497
= 12495 12498
subst 4724 5 193 1590 4726
* 6 5
s 12501
* 6035 12502
= 12503 1
+ 12496 12497
+ 12496 12505
+ 12496 12506
+ 1 12507
+ 1 12508
+ 1 12509
+ 51 12510
+ 51 12511
* 193 193
* 193 12513
s 12514
* 6 6
* 6 12516
s 12517
= 1 12518
= 12518 1
+ 12511 51
+ 421 422
+ 421 12522
+ 421 12523
+ 5 12524
+ 5 12525
+ 5 12526
+ 51 12527
+ 12528 51
= 12529 1
+ 12510 51
+ 51 12531
+ 12527 51
+ 51 12533
= 12534 313
= 12533 1
+ 51 12509
+ 1 12537
spec 10622 12509 10624
+ 12509 51
+ 1 12540
+ 12526 51
+ 5 12542
= 12543 8
= 12542 1
+ 51 12508
+ 1 12546
spec 10622 12508 10624
+ 12508 51
+ 1 12549
+ 12525 51
+ 5 12551
= 12552 8
= 12551 1
+ 51 12507
+ 1 12555
spec 10622 12507 10624
+ 12507 51
+ 1 12558
+ 12524 51
+ 5 12560
= 12561 8
= 12560 1
+ 51 12506
+ 12496 12564
+ 421 313
+ 421 1
+ 51 12567
= 12566 12568
+ 11116 8
+ 11116 1
+ 5 12571
= 12570 12572
all 12573
spec 34 12496 1590
spec 12574 51 12575
spec 12569 12506 12576
+ 12506 51
+ 12496 12578
+ 12523 51
+ 421 12580
= 12581 12567
= 12580 1
+ 51 12505
+ 12496 12584
spec 12569 12505 12576
+ 12505 51
+ 12496 12587
+ 12522 51
+ 421 12589
= 12590 12567
= 12589 1
+ 51 12497
+ 12496 12593
spec 12569 12497 12576
+ 12497 51
+ 12496 12596
+ 422 51
+ 421 12598
= 12599 12567
+ 422 1
+ 1 422
= 12601 12602
spec 15 12497 1590
spec 12603 51 12604
refl 12597
law 12606
subst 12600 12596 12593 12605 12607
+ 12522 1
+ 421 12601
= 12609 12610
+ 11116 5
+ 12612 1
= 12613 12570
all 12614
spec 23 12496 1590
spec 12615 12497 12616
spec 12611 51 12617
subst 12592 12597 12594 12608 12618
subst 12592 12594 12584 12595 12619
refl 12588
law 12621
subst 12591 12587 12584 12620 12622
+ 12523 1
+ 421 12609
= 12624 12625
spec 12615 12505 12616
spec 12626 51 12627
subst 12583 12588 12585 12623 12628
subst 12583 12585 12564 12586 12629
refl 12579
law 12631
subst 12582 12578 12564 12630 12632
+ 12524 1
+ 421 12624
= 12634 12635
spec 12615 12506 12616
spec 12636 51 12637
subst 12563 12579 12565 12633 12638
subst 12563 12565 12555 12577 12639
refl 12559
law 12641
subst 12562 12558 12555 12640 12642
+ 12525 1
+ 5 12634
= 12644 12645
spec 22 12507 9082
spec 12646 51 12647
subst 12554 12559 12556 12643 12648
subst 12554 12556 12546 12557 12649
refl 12550
law 12651
subst 12553 12549 12546 12650 12652
+ 12526 1
+ 5 12644
= 12654 12655
spec 22 12508 9082
spec 12656 51 12657
subst 12545 12550 12547 12653 12658
subst 12545 12547 12537 12548 12659
refl 12541
law 12661
subst 12544 12540 12537 12660 12662
+ 12527 1
+ 5 12654
= 12664 12665
spec 22 12509 9082
spec 12666 51 12667
subst 12536 12541 12538 12663 12668
subst 12536 12538 12511 12539 12669
refl 12532
law 12671
subst 12535 12531 12511 12670 12672
+ 12528 1
+ 51 12664
= 12674 12675
spec 11166 12510 11167
spec 12676 51 12677
subst 12530 12532 12512 12673 12678
s 12511
= 1 12529
+ 12511 0
s 12682
+ 12528 0
s 12684
= 12685 193
add0 12511
law 12687
refl 12683
law 12689
subst 12686 12682 12511 12688 12690
addS 12511 0
law 12692
subst 12530 12683 12680 12691 12693
refl 12521
law 12695
subst 12681 12521 12680 12694 12696
= 12518 193
= 12517 1
+ 1 12496
+ 1 12700
+ 51 12701
* 313 12702
+ 5 421
+ 5 12704
+ 51 12705
* 9300 12706
= 12707 1
+ 1 12506
+ 12702 12709
+ 5 12523
+ 12706 12711
= 12712 1
+ 12701 12709
+ 51 12714
+ 12705 12711
+ 51 12716
= 12717 313
= 12716 1
+ 12700 12709
+ 1 12720
+ 12704 12711
+ 5 12722
= 12723 8
= 12722 1
+ 12496 12709
+ 1 12726
+ 421 12711
+ 5 12728
= 12729 8
+ 421 8
+ 5 12567
= 12731 12732
spec 12574 1 12575
spec 12733 12506 12734
refl 12727
law 12736
subst 12730 12726 12508 12735 12737
+ 12704 1
= 12739 12732
spec 22 12496 9082
spec 12740 12709 12741
subst 12725 12727 12509 12738 12742
refl 12721
law 12744
subst 12724 12720 12509 12743 12745
+ 12705 1
+ 5 12739
= 12747 12748
spec 22 12700 9082
spec 12749 12709 12750
subst 12719 12721 12510 12746 12751
refl 12715
law 12753
subst 12718 12714 12510 12752 12754
+ 12706 1
+ 51 12747
= 12756 12757
spec 11166 12701 11167
spec 12758 12709 12759
subst 12713 12715 12511 12755 12760
* 51 12702
* 1 12702
+ 12762 12763
* 51 12706
* 5 12706
+ 12765 12766
= 12767 1
+ 12702 12763
+ 12706 12766
= 12770 12756
= 12766 1
* 1 12701
+ 52 12773
* 5 12705
+ 9133 12775
= 12776 1
+ 1 12773
+ 5 12775
= 12779 8
= 12775 1
* 1 12700
+ 12496 12782
* 5 12704
+ 421 12784
= 12785 12567
* 5 8
+ 421 59
= 12787 12788
spec 73 1 9187
spec 12789 12496 12790
refl 12783
law 12792
subst 12786 12782 12505 12791 12793
spec 12789 12700 12790
subst 12781 12783 12506 12794 12795
refl 12778
law 12797
subst 12780 12773 12506 12796 12798
+ 1 12775
= 12776 12800
refl 12774
law 12802
subst 12801 52 1 2190 12803
subst 12777 12778 12709 12799 12804
spec 9201 12701 9202
subst 12772 12774 12709 12805 12806
refl 12769
law 12808
subst 12771 12763 12709 12807 12809
+ 1 12766
= 12767 12811
= 12765 1
* 51 12701
+ 11281 12814
* 51 12705
+ 11281 12816
= 12817 1
+ 51 12814
+ 51 12816
= 12820 313
= 12816 1
* 51 12700
+ 55 12823
* 51 12704
+ 244 12825
= 12826 1
+ 1 12823
+ 5 12825
= 12829 8
= 12825 1
* 51 12496
+ 55 12832
* 51 421
+ 244 12834
= 12835 1
+ 1 12832
+ 5 12834
= 12838 8
spec 56 12496 1590
refl 12837
law 12841
subst 12839 12832 12496 12840 12842
+ 1 12834
= 12835 12844
refl 12833
law 12846
subst 12845 55 1 2192 12847
subst 12836 12837 12700 12843 12848
spec 10590 1 10591
spec 10589 12496 12850
subst 12831 12833 12700 12849 12851
refl 12828
law 12853
subst 12830 12823 12700 12852 12854
+ 1 12825
= 12826 12856
refl 12824
law 12858
subst 12857 55 1 2192 12859
subst 12827 12828 12701 12855 12860
spec 10589 12700 12850
subst 12822 12824 12701 12861 12862
refl 12819
law 12864
subst 12821 12814 12701 12863 12865
+ 1 12816
= 12817 12867
refl 12815
law 12869
subst 12868 11281 51 11296 12870
subst 12818 12819 12702 12866 12871
spec 11303 12701 11304
subst 12813 12815 12702 12872 12873
refl 12764
law 12875
subst 12812 12762 12702 12874 12876
subst 12768 12769 12710 12810 12877
spec 9304 1 9305
spec 9303 12702 12879
subst 12708 12764 12710 12878 12880
subst 12708 12710 12511 12761 12881
* 313 12513
* 9300 12516
= 12884 9301
= 12516 1
* 313 313
* 9300 9300
= 12888 1
+ 313 12700
spec 11165 12700 11743
* 1 313
+ 11301 12892
* 51 9300
* 5 9300
+ 12894 12895
= 12896 1
+ 313 12892
+ 9300 12895
= 12899 11164
= 12895 1
+ 52 12496
+ 9133 421
+ 1 421
= 12903 12904
refl 12902
law 12906
subst 12905 52 1 2190 12907
spec 9201 1 9202
subst 12901 12902 12700 12908 12909
refl 12898
law 12911
subst 12900 12892 12700 12910 12912
+ 1 12895
= 12896 12914
= 12894 1
+ 11281 244
= 12917 1
+ 51 55
+ 51 244
= 12920 313
refl 12919
law 12922
subst 12921 55 1 2192 12923
+ 1 244
= 12917 12925
refl 11302
law 12927
subst 12926 11281 51 11296 12928
subst 12918 12919 313 12924 12929
spec 11303 1 11304
subst 12916 11302 313 12930 12931
refl 12893
law 12933
subst 12915 11301 313 12932 12934
subst 12897 12898 12890 12913 12935
spec 9303 313 12879
subst 12889 12893 12890 12936 12937
subst 12889 12890 12702 12891 12938
* 313 193
* 9300 6
= 12941 9301
refl 12940
law 12943
subst 12942 193 313 11766 12944
* 1 6
= 12516 12946
refl 12513
law 12948
subst 12947 193 313 11766 12949
subst 12886 12940 12887 12945 12950
subst 12886 12887 12702 12939 12951
refl 12883
law 12953
subst 12885 12513 12702 12952 12954
* 1 12516
= 12517 12956
refl 12514
law 12958
subst 12957 193 313 11766 12959
subst 12699 12883 12703 12955 12960
subst 12699 12703 12511 12882 12961
refl 12515
law 12963
subst 12698 12514 12511 12962 12964
subst 12520 12680 12521 12697 12965
subst 12520 12521 12512 12679 12966
subst 12519 12515 12512 12967 12964
+ 51 313
+ 51 12700
* 12969 12970
+ 51 9300
+ 51 12704
* 12972 12973
= 12974 1
+ 1 12709
+ 51 12976
+ 12970 12977
+ 5 12711
+ 51 12979
+ 12973 12980
= 12981 1
+ 12700 12977
+ 51 12983
+ 12704 12980
+ 51 12985
= 12986 313
= 12985 1
+ 12496 12977
+ 1 12989
+ 421 12980
+ 5 12991
= 12992 8
= 12991 1
+ 12496 12976
+ 51 12995
+ 421 12979
+ 51 12997
= 12998 313
= 12997 1
spec 12733 12709 12734
subst 13000 12727 12509 12738 13001
refl 12996
law 13003
subst 12999 12995 12509 13002 13004
spec 12569 12976 12576
subst 12994 12996 12537 13005 13006
refl 12990
law 13008
subst 12993 12989 12537 13007 13009
spec 12740 12977 12741
subst 12988 12990 12538 13010 13011
subst 12988 12538 12511 12539 13012
refl 12984
law 13014
subst 12987 12983 12511 13013 13015
+ 12973 1
+ 51 12739
= 13017 13018
spec 11166 12700 11167
spec 13019 12977 13020
subst 12982 12984 12512 13016 13021
* 51 12970
* 313 12970
+ 13023 13024
* 51 12973
* 9300 12973
+ 13026 13027
= 13028 1
+ 12970 13024
+ 12973 13027
= 13031 13017
= 13027 1
+ 1 12505
+ 12970 13034
+ 5 12522
+ 12973 13036
= 13037 1
+ 12700 13034
+ 51 13039
+ 12704 13036
+ 51 13041
= 13042 313
= 13041 1
+ 12496 13034
+ 1 13045
+ 421 13036
+ 5 13047
= 13048 8
spec 12733 12505 12734
refl 13046
law 13051
subst 13049 13045 12709 13050 13052
spec 12740 13034 12741
subst 13044 13046 12976 13053 13054
refl 13040
law 13056
subst 13043 13039 12976 13055 13057
spec 13019 13034 13020
subst 13038 13040 12977 13058 13059
* 1 12970
+ 13023 13061
* 5 12973
+ 13026 13063
= 13064 1
+ 12970 13061
+ 12973 13063
= 13067 13017
= 13063 1
+ 52 12782
+ 9133 12784
= 13071 1
+ 1 12782
+ 5 12784
= 13074 8
refl 13073
law 13076
subst 13075 12782 12505 12791 13077
+ 1 12784
= 13071 13079
refl 13070
law 13081
subst 13080 52 1 2190 13082
subst 13072 13073 13034 13078 13083
spec 9201 12700 9202
subst 13069 13070 13034 13084 13085
refl 13066
law 13087
subst 13068 13061 13034 13086 13088
+ 1 13063
= 13064 13090
= 13026 1
+ 11281 12823
+ 11281 12825
= 13094 1
+ 51 12823
+ 51 12825
= 13097 313
refl 13096
law 13099
subst 13098 12823 12700 12852 13100
= 13094 12856
refl 13093
law 13103
subst 13102 11281 51 11296 13104
subst 13095 13096 12970 13101 13105
spec 11303 12700 11304
subst 13092 13093 12970 13106 13107
refl 13062
law 13109
subst 13091 13023 12970 13108 13110
subst 13065 13066 13035 13089 13111
spec 9303 12970 12879
subst 13033 13062 13035 13112 13113
subst 13033 13035 12977 13060 13114
refl 13030
law 13116
subst 13032 13024 12977 13115 13117
+ 1 13027
= 13028 13119
refl 13025
law 13121
subst 13120 13023 12970 13108 13122
subst 13029 13030 12978 13118 13123
* 12972 1
+ 55 9301
= 13125 13126
spec 9304 313 9305
spec 13127 12970 13128
subst 12975 13025 12978 13124 13129
subst 12975 12978 12512 13022 13130
* 193 1
s 13132
* 12969 13133
* 12972 12502
= 13135 13125
= 12502 1
+ 12700 51
+ 12704 51
= 13139 1
+ 51 12496
+ 1 13141
spec 10622 12496 10624
+ 12496 51
+ 1 13144
+ 421 51
+ 5 13146
= 13147 8
= 12567 12904
spec 15 12496 1590
spec 13149 51 13150
refl 13145
law 13152
subst 13148 13144 13141 13151 13153
spec 12740 51 12741
subst 13140 13145 13142 13154 13155
subst 13140 13142 12970 13143 13156
s 12700
= 1 13139
+ 12700 0
s 13160
+ 12704 0
s 13162
= 13163 193
add0 12700
law 13165
refl 13161
law 13167
subst 13164 13160 12700 13166 13168
addS 12700 0
law 13170
subst 13140 13161 13158 13169 13171
refl 13138
law 13173
subst 13159 13138 13158 13172 13174
= 12502 193
= 12501 1
* 313 1
* 9300 5
= 13179 1
+ 55 12496
+ 244 421
= 13182 12904
refl 13181
law 13184
subst 13183 55 1 2192 13185
spec 9303 1 12879
subst 13180 13181 12700 13186 13187
= 12501 64
refl 13132
law 13190
subst 13189 193 313 11766 13191
subst 13177 13178 12700 13188 13192
refl 13133
law 13194
subst 13176 13132 12700 13193 13195
subst 13137 13158 13138 13175 13196
subst 13137 13138 12970 13157 13197
refl 13134
law 13199
subst 13136 13133 12970 13198 13200
* 1 12502
= 12503 13202
s 193
= 6035 1
+ 313 51
+ 9300 51
= 13207 1
+ 51 11747
+ 51 11716
= 13210 313
refl 13209
law 13212
subst 13211 11747 313 11749 13213
spec 11165 51 11743
subst 13208 13209 12969 13214 13215
s 313
= 1 13207
+ 313 0
s 13219
+ 9300 0
s 13221
= 13222 193
add0 313
law 13224
refl 13220
law 13226
subst 13223 13219 313 13225 13227
addS 313 0
law 13229
subst 13208 13220 13217 13228 13230
refl 13206
law 13232
subst 13218 13206 13217 13231 13233
= 6035 193
refl 13204
law 13236
subst 13235 193 313 11766 13237
subst 13205 13217 13206 13234 13238
subst 13205 13206 12969 13216 13239
* 13204 13133
refl 13241
law 13242
subst 13203 13204 12969 13240 13243
subst 12504 13134 12971 13201 13244
subst 12504 12971 12512 13131 13245
subst 12504 12512 12515 12968 13246
subst 12499 193 5 12500 13247
mp 12492 12493 13248
intro 13249
mp 12489 1590 13250
intro 13251
gen 13252
mp 196 12483 13253
intro 13254
dne 13255
intro 13256
gen 13257
mp 429 12481 13258
intro 13259
spec 198 1 1590
spec 2534 1 2535
mp 326 13262 1590
subst 3842 1 0 1590 3920
mp 2532 13263 13264
intro 13265
mp 192 13261 13266
intro 13267
gen 13268
mp 420 13260 13269
intro 13270
imp 407 89
all 13272
= 7747 17
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
imp 691 13278
imp 13279 89
imp 13280 89
all 13281
imp 13282 89
* 193 5
spec 397 13284 1590
spec 13283 17 13285
imp 699 89
all 13287
imp 13288 89
spec 13287 1 1590
imp 7754 699
* 459 1
+ 13292 5
= 13293 590
imp 13294 89
all 13295
imp 13296 89
imp 13297 89
imp 5507 13298
imp 13299 89
imp 13300 5516
all 13301
= 400 597
imp 13303 89
all 13304
imp 13305 89
imp 13306 89
imp 268 13307
imp 13308 89
= 597 270
imp 13310 89
all 13311
imp 13312 89
imp 13313 89
imp 268 13314
imp 13315 89
imp 13309 13316
all 13317
all 13318
spec 411 112 1590
spec 13319 17 13320
spec 13302 5 13321
spec 13291 1 13322
mp 407 13323 1590
mp 277 13290 13324
intro 13325
mp 13289 1590 13326
intro 13327
gen 13328
mp 13273 13286 13329
intro 13330
dne 13331
gen 13332
gen 13333
gen 13334
mp 418 13271 13335
intro 13336
mp 406 1590 7893
intro 13338
dne 13339
mp 268 1590 13340
mp 404 1590 1590
intro 13342
intro 13343
mp 406 1590 13344
intro 13345
dne 13346
spec 542 1 1590
= 1 7906
subst 13349 400 127 1590 7914
subst 4223 400 270 7915 13350
mp 271 13348 13351
intro 13352
mp 544 1590 13353
intro 13354
gen 13355
mp 403 13347 13356
intro 13357
dne 13358
mp 274 13341 13359
intro 13360
intro 13361
gen 13362
gen 13363
gen 13364
gen 13365
mp 412 13337 13366
intro 13367
= 386 168
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
imp 384 13373
imp 13374 89
imp 13375 89
all 13376
imp 13377 89
imp 396 13378
all 13379
= 7 168
imp 13381 89
all 13382
imp 13383 89
+ 979 5
= 13385 0
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
imp 13384 13390
imp 13391 89
imp 13392 89
all 13393
imp 13394 89
ind 396
+ 58 0
= 13397 0
imp 13398 89
all 13399
imp 13400 89
imp 13401 89
imp 317 13402
imp 13403 89
spec 13393 0 1590
mp 317 1590 11685
* 193 0
+ 13407 0
= 13408 0
spec 13399 0 1590
* 6 0
+ 13411 0
= 13412 1
mul0 193
law 13414
add0 13407
law 13416
subst 13413 13407 0 13415 13417
mp 13409 13410 13418
intro 13419
mp 13401 13406 13420
intro 13421
mp 13404 13405 13422
intro 13423
mp 13395 13396 13424
+ 646 5
= 13426 380
imp 13427 89
all 13428
imp 13429 89
imp 13430 89
imp 10783 13431
imp 13432 89
imp 13433 89
all 13434
imp 13435 89
mp 390 1590 1590
intro 13437
intro 13438
mp 392 1590 13439
intro 13440
dne 13441
+ 4620 5
= 13443 636
imp 13444 89
all 13445
imp 13446 89
imp 13447 89
imp 10874 13448
imp 13449 89
imp 13450 89
all 13451
imp 13452 89
= 6 380
imp 13454 89
= 5730 636
imp 13456 89
all 13457
imp 13458 89
+ 646 168
= 13460 380
imp 13461 89
all 13462
imp 13463 89
imp 13464 89
imp 13459 13465
imp 13466 89
spec 13451 6 1590
imp 11715 89
= 5735 5
imp 13470 89
all 13471
imp 13472 89
imp 13469 13473
imp 4987 13474
spec 210 6 1590
spec 13475 380 13476
mp 7083 13477 1590
mp 13455 13478 1590
mp 13459 1590 13479
+ 385 6
= 13481 168
spec 13462 1 1590
+ 643 168
= 13484 1
s 386
s 7936
= 13487 193
refl 13486
law 13489
subst 13488 386 17 1590 13490
addS 385 5
law 13492
subst 13485 13486 168 13491 13493
mp 13482 13483 13494
intro 13495
mp 13464 13480 13496
intro 13497
mp 13467 13468 13498
intro 13499
mp 13453 1590 13500
intro 13501
+ 646 0
= 13503 380
imp 13504 89
all 13505
imp 13506 89
imp 13507 89
imp 4735 13508
imp 13509 89
spec 13451 0 1590
spec 317 112 1590
mp 4735 1590 13512
* 380 193
+ 13514 0
= 13515 168
spec 13505 193 1590
+ 8366 0
= 13518 1
+ 385 380
= 8211 1
+ 64 1
+ 64 168
= 13522 13523
= 1 636
= 1 168
refl 6
law 13527
subst 13526 6 380 1590 13528
refl 380
law 13530
subst 13525 380 6 13529 13531
+ 58 6
refl 13533
law 13534
subst 13524 6 380 13532 13535
subst 13521 13481 168 13494 13536
mulS 380 1
law 13538
add0 13514
law 13540
subst 13519 13514 13520 13539 13541
subst 13519 13520 168 13537 13542
mp 13516 13517 13543
intro 13544
mp 13507 13513 13545
intro 13546
mp 13510 13511 13547
intro 13548
mp 13453 1590 13549
intro 13550
mp 13455 13502 13551
intro 13552
dne 13553
mp 13453 1590 13554
intro 13555
gen 13556
mp 389 13442 13557
intro 13558
dne 13559
intro 13560
mp 392 1590 8101
intro 13562
dne 13563
mp 384 13561 13564
mp 13436 1590 13565
intro 13566
gen 13567
mp 395 1590 13568
intro 13569
dne 13570
intro 13571
gen 13572
mp 13380 13425 13573
gen 13574
mp 398 13368 13575
intro 13576
= 8 380
imp 13578 89
all 13579
imp 13580 89
imp 13581 365
imp 326 13582
all 13583
imp 13584 369
imp 13585 89
imp 13586 89
imp 326 13587
imp 13588 89
imp 13589 89
all 13590
imp 13591 89
imp 377 13592
all 13593
imp 216 89
all 13595
imp 13596 89
imp 13597 365
imp 326 13598
all 13599
imp 13600 200
imp 13601 89
imp 13602 89
imp 326 13603
imp 13604 89
imp 13605 89
all 13606
imp 13607 89
ind 377
= 59 168
imp 13610 89
all 13611
imp 13612 89
imp 13597 13613
imp 326 13614
all 13615
imp 102 89
imp 13616 13617
imp 13618 89
imp 13619 89
imp 317 13620
imp 13621 89
spec 13606 193 1590
= 313 0
imp 13624 89
all 13625
imp 13626 89
spec 181 0 1590
imp 108 326
imp 322 13629
all 13630
spec 125 51 1590
spec 13631 1 13632
spec 13630 0 13633
mp 326 13634 1590
mp 13597 13635 1590
mp 13627 13628 13636
intro 13637
dne 13638
intro 13639
intro 13640
gen 13641
mp 13616 1590 13642
mp 102 13643 7729
intro 13644
mp 13619 13406 13645
intro 13646
mp 13622 13623 13647
intro 13648
mp 13608 13609 13649
= 8 636
imp 13651 89
all 13652
imp 13653 89
imp 13654 365
imp 326 13655
all 13656
imp 710 89
imp 13657 13658
imp 13659 89
imp 13660 89
imp 326 13661
imp 13662 89
imp 13663 89
all 13664
imp 13665 89
* 5 168
= 313 13667
imp 13668 89
all 13669
imp 13670 89
* 17 380
= 59 13672
imp 13673 89
all 13674
imp 13675 89
imp 13581 13676
imp 326 13677
all 13678
= 113 13667
imp 13680 89
all 13681
imp 13682 89
imp 13683 89
imp 13679 13684
imp 13685 89
imp 13686 89
imp 13671 13687
imp 13688 89
spec 13664 12946 1590
= 313 168
imp 13691 89
all 13692
imp 13693 89
spec 333 1 1590
spec 332 6 13695
mp 326 13696 1590
spec 317 5 1590
mp 13694 13697 13698
mp 13671 1590 13699
imp 13526 89
= 70 112
imp 13702 89
all 13703
imp 13704 89
= 70 148
imp 13706 89
all 13707
imp 13708 89
imp 13705 13709
spec 346 1 1590
spec 345 5 13711
spec 13710 168 13712
imp 445 494
imp 326 13714
spec 13715 1 1590
mp 326 13716 1590
spec 348 17 10998
spec 209 168 10996
mp 13581 13719 1590
mp 13701 13720 1590
mp 384 13718 13721
mp 361 13717 13722
mp 365 13713 13723
mp 13676 1590 13724
intro 13725
= 64 13667
spec 13674 5 1590
= 11119 13672
subst 3842 1 168 1590 3920
* 1 380
= 385 13731
spec 66 168 1590
spec 13732 5 13733
subst 13729 168 1 13730 13734
mp 13727 13728 13735
intro 13736
mp 13676 1590 13737
intro 13738
mp 13701 13726 13739
intro 13740
dne 13741
intro 13742
intro 13743
gen 13744
mp 13679 1590 13745
= 8 13667
imp 13747 89
all 13748
imp 13749 89
spec 6869 1 6870
spec 8609 12946 13751
mp 121 13752 1590
spec 356 1 1590
spec 355 6 13754
mp 13694 13755 13698
mp 13750 13753 13756
mp 13683 13746 13757
intro 13758
mp 13686 13700 13759
intro 13760
mp 13689 13690 13761
intro 13762
intro 13763
mp 121 1590 1590
intro 13765
intro 13766
mp 370 1590 13767
intro 13768
dne 13769
mp 121 13764 13770
intro 13771
mp 368 1590 1590
intro 13773
intro 13774
mp 370 1590 13775
intro 13776
dne 13777
mp 368 13772 13778
intro 13779
mp 371 1590 1590
intro 13781
intro 13782
mp 373 1590 13783
intro 13784
dne 13785
mp 371 13780 13786
intro 13787
mp 373 1590 7040
intro 13789
dne 13790
mp 326 13788 13791
intro 13792
mp 374 13793 1590
mp 13666 1590 13794
intro 13795
gen 13796
mp 376 1590 13797
intro 13798
dne 13799
intro 13800
gen 13801
mp 13594 13650 13802
gen 13803
mp 379 13577 13804
intro 13805
+ 9136 1
= 13807 69
imp 13808 89
all 13809
imp 13810 89
= 25 9136
imp 13812 89
all 13813
imp 13814 89
= 113 9978
imp 13816 89
all 13817
imp 13818 89
+ 9978 1
= 13820 5
imp 13821 89
all 13822
imp 13823 89
imp 13824 121
imp 13819 13825
spec 8610 9133 8611
spec 13826 59 13827
= 5 9133
imp 1678 121
spec 110 5 1590
spec 13830 9133 13831
= 1 9136
refl 9133
law 13834
subst 13833 9133 5 9159 13835
mp 13829 13832 13836
mp 13815 13828 13837
= 13820 148
imp 13839 89
all 13840
imp 13841 89
imp 326 13842
imp 10805 13843
= 147 9989
imp 13845 89
all 13846
imp 13847 89
imp 108 13848
imp 8660 13849
all 13850
= 6618 112
imp 13852 89
all 13853
imp 13854 89
+ 2626 1
= 13856 148
imp 13857 89
all 13858
imp 13859 89
imp 108 13860
imp 13855 13861
all 13862
all 13863
spec 157 5 1590
spec 13864 5 13865
spec 13851 51 13866
spec 13844 1 13867
mp 7075 13868 7077
mp 326 13869 1590
mp 13811 13838 13870
intro 13871
gen 13872
gen 13873
mp 357 13806 13874
intro 13875
+ 11718 1
= 13877 11716
imp 13878 89
all 13879
imp 13880 89
= 9856 18
imp 13882 89
all 13883
imp 13884 89
imp 13885 8607
all 13886
spec 166 5 1590
spec 13887 1 13888
spec 164 51 13889
= 169 11716
imp 13891 89
all 13892
imp 13893 89
= 13877 168
imp 13895 89
all 13896
imp 13897 89
+ 10140 1
= 13899 380
imp 13900 89
all 13901
imp 13902 89
= 13899 5
imp 13904 89
all 13905
imp 13906 89
imp 4987 13907
imp 13903 13908
+ 9312 1
= 13910 17
imp 13911 89
all 13912
imp 13913 89
= 13910 5
imp 13915 89
all 13916
imp 13917 89
imp 108 13918
imp 13914 13919
all 13920
spec 125 11716 1590
spec 13921 6 13922
spec 13909 11747 13923
= 11716 6
imp 11720 13907
spec 110 11716 1590
spec 13926 6 13927
subst 13526 6 9300 11736 13528
subst 11720 9300 6 13929 11717
mp 13925 13928 13930
mp 13898 13924 13931
= 7 11716
imp 13933 89
all 13934
imp 13935 89
= 740 168
imp 13937 89
all 13938
imp 13939 89
imp 186 4987
imp 13940 13941
spec 5000 193 5001
spec 13942 11747 13943
mp 173 13944 1590
= 193 11747
imp 11746 186
spec 110 193 1590
spec 13947 11747 13948
subst 11750 11747 313 11749 11764
subst 11746 313 11747 13950 11766
mp 13946 13949 13951
mp 13936 13945 13952
mp 13894 13932 13953
mp 13881 13890 13954
intro 13955
gen 13956
gen 13957
mp 350 13876 13958
intro 13959
= 9640 430
imp 13961 89
all 13962
imp 13963 89
* 112 64
= 13965 69
spec 13962 64 1590
* 127 2621
= 13968 1
* 335 5
* 9989 17
= 13971 11119
refl 13970
law 13973
subst 13972 335 17 1590 13974
= 1 13971
spec 10495 1 10496
spec 10024 5 13977
subst 13976 13970 13965 13978 13974
subst 13969 13970 69 13975 13979
mp 13966 13967 13980
intro 13981
mp 13964 1590 13982
intro 13983
gen 13984
mp 338 1590 13985
intro 13986
dne 13987
intro 13988
gen 13989
gen 13990
gen 13991
mp 347 13960 13992
intro 13993
+ 11281 1
= 13995 69
imp 13996 89
all 13997
imp 13998 89
= 313 11281
imp 14000 89
all 14001
imp 14002 89
= 13995 5
imp 14004 89
all 14005
imp 14006 89
imp 14007 326
imp 14003 14008
spec 13631 11281 13632
spec 14009 59 14010
= 51 11281
= 51 1
imp 14013 326
spec 110 51 1590
spec 14014 11281 14015
= 1 11281
refl 11281
law 14018
subst 14017 11281 51 11296 14019
mp 14012 14016 14020
mp 14003 14011 14021
= 13995 148
imp 14023 89
all 14024
imp 14025 89
imp 326 14026
imp 571 14027
= 8671 9989
imp 14029 89
all 14030
imp 14031 89
imp 108 14032
imp 441 14033
all 14034
spec 8686 5 8687
spec 14035 51 14036
spec 14028 1 14037
mp 322 14038 1590
mp 326 14039 1590
mp 13999 14022 14040
intro 14041
intro 14042
gen 14043
gen 14044
mp 334 13994 14045
intro 14046
imp 97 317
spec 175 0 1590
spec 14048 1 14049
mp 97 14050 10765
gen 14051
mp 318 14047 14052
intro 14053
= 51 251
imp 14055 89
all 14056
imp 14057 89
imp 14058 89
imp 249 14059
imp 14060 89
= 51 270
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
imp 268 14066
imp 14067 89
= 51 289
imp 14069 89
all 14070
imp 14071 89
imp 14072 89
imp 287 14073
imp 14074 89
imp 14068 14075
imp 262 14076
all 14077
all 14078
imp 14061 89
imp 14079 14080
imp 14081 89
imp 14082 89
imp 14061 14083
imp 14084 89
imp 14085 89
all 14086
imp 14087 89
spec 310 51 1590
s 11281
= 243 14090
imp 14091 89
all 14092
imp 14093 89
* 1 14090
+ 14095 51
= 51 14096
imp 14097 89
all 14098
imp 14099 89
imp 14100 89
imp 14094 14101
imp 14102 89
* 168 51
s 14104
= 7 14105
imp 14106 89
all 14107
imp 14108 89
* 1 14105
+ 14110 5
= 51 14111
imp 14112 89
all 14113
imp 14114 89
imp 14115 89
imp 14109 14116
imp 14117 89
* 281 51
s 14119
= 280 14120
imp 14121 89
all 14122
imp 14123 89
* 1 14120
+ 14125 278
= 51 14126
imp 14127 89
all 14128
imp 14129 89
imp 14130 89
imp 14124 14131
imp 14132 89
imp 14118 14133
imp 262 14134
all 14135
all 14136
imp 14103 89
imp 14137 14138
imp 14139 89
imp 14140 89
imp 14103 14141
imp 14142 89
spec 14086 51 1590
+ 242 0
= 14145 14090
spec 14092 0 1590
= 14145 1
+ 51 51
= 1 14090
= 14090 1
= 1 14149
= 14149 1
+ 51 0
s 14154
= 14155 193
add0 51
law 14157
refl 14155
law 14159
subst 14156 14154 51 14158 14160
addS 51 0
law 14162
subst 14153 14155 242 14161 14163
refl 14149
law 14165
subst 14152 14149 242 14164 14166
= 14090 193
refl 14090
law 14169
subst 14168 11281 51 11296 14170
subst 14151 242 14149 14167 14171
subst 14150 14090 14149 14172 14170
+ 14149 0
add0 14149
law 14175
= 14145 11752
refl 14145
law 14178
subst 14177 242 14149 14167 14179
subst 14148 14174 14149 14176 14180
subst 14148 14149 14090 14173 14181
mp 14146 14147 14182
intro 14183
mp 14094 1590 14184
* 0 14090
+ 14186 51
= 51 14187
spec 14098 0 1590
= 1 14187
= 14187 1
+ 0 51
spec 3 51 1590
= 14187 11747
= 14186 1
* 0 14149
spec 49 14149 1590
= 14186 48
refl 14186
law 14199
subst 14198 14090 14149 14172 14200
subst 14195 14196 0 14197 14201
refl 14187
law 14203
subst 14194 14186 0 14202 14204
subst 14191 14192 51 14193 14205
subst 14190 14187 51 14206 14204
mp 14188 14189 14207
intro 14208
mp 14100 14185 14209
intro 14210
mp 14103 1590 14211
mp 14137 1590 7131
mp 14103 14213 14211
intro 14214
mp 14140 14212 14215
intro 14216
mp 14143 14144 14217
intro 14218
mp 14088 14089 14219
intro 14220
mp 312 14054 14221
intro 14222
mp 186 1590 8447
intro 14224
dne 14225
intro 14226
gen 14227
gen 14228
mp 241 14223 14229
intro 14230
imp 3842 89
spec 209 5 10996
imp 369 361
spec 206 5 1590
spec 14234 1 14235
mp 200 14236 1590
mp 204 14233 14237
spec 13830 1 13831
subst 3842 1 5 1590 3920
mp 104 14239 14240
mp 108 1590 14241
intro 14242
mp 14232 14238 14243
intro 14244
gen 14245
gen 14246
mp 237 14231 14247
intro 14248
imp 117 89
= 221 220
* 112 193
= 220 14252
= 17 112
imp 14253 14254
imp 1311 14255
= 14252 221
= 112 5
imp 14257 14258
imp 8607 14259
all 14260
spec 226 5 1590
spec 14261 17 14262
spec 14256 1 14263
imp 13658 445
spec 206 17 1590
spec 14265 5 14266
mp 14250 14267 1590
mp 457 14264 14268
* 112 6
= 1 14270
refl 220
law 14272
subst 14271 220 221 1590 14273
mp 14251 14269 14274
subst 4724 5 17 14275 4726
mp 37 1590 14276
intro 14277
= 14252 220
imp 14279 2519
imp 132 14280
* 127 193
= 14282 221
= 127 5
imp 14283 14284
imp 6866 14285
all 14286
spec 226 17 1590
spec 14287 5 14288
spec 14281 1 14289
mp 117 14290 1590
mp 222 14291 1590
mp 37 1590 14292
intro 14293
mp 14250 14278 14294
intro 14295
dne 14296
intro 14297
gen 14298
gen 14299
gen 14300
mp 230 14249 14301
intro 14302
= 12946 0
= 127 128
= 1 9318
refl 1543
law 14307
subst 14306 1543 112 10147 14308
subst 14305 0 1 13264 14309
subst 2612 113 17 1590 14310
intro 14311
= 13522 0
= 9807 0
imp 14314 191
spec 218 64 1590
spec 14315 1 14316
+ 2621 5
= 14318 1
= 1 13667
mulS 1 5
law 14321
refl 12946
law 14323
subst 14320 12946 13522 14322 14324
subst 14319 12946 0 1590 14325
mp 14313 14317 14326
mp 191 14312 14327
intro 14328
+ 14270 12946
+ 14270 0
= 14330 14331
+ 1 13667
= 14333 11752
= 13667 0
imp 14334 14335
+ 1 13672
= 14337 13
= 13672 5
imp 14338 14339
all 14340
spec 46 12946 1590
spec 14341 0 14342
spec 14336 14270 14343
* 127 168
+ 14345 13667
= 14346 1
* 113 6
* 6693 168
= 14349 1
* 17 6
* 112 168
= 14352 1
+ 14345 0
= 1 14354
add0 14270
law 14356
refl 14331
law 14358
subst 14355 14331 14270 14357 14359
= 1 14345
refl 14270
law 14362
subst 14361 14270 14351 1590 14363
subst 14353 14270 14331 14360 14364
* 1 168
= 14349 14366
refl 14348
law 14368
subst 14367 113 17 1590 14369
subst 14350 14351 14331 14365 14370
+ 9766 112
+ 64 14372
+ 1 14373
= 1 14349
* 6876 9300
+ 5 127
* 14377 11700
= 14378 1
+ 1 64
+ 14380 14372
+ 11979 1
+ 5 9807
= 14382 14383
spec 22 64 9082
spec 14384 14372 14385
* 1 9300
* 112 9300
+ 14387 14388
* 5 11700
* 127 11700
+ 14390 14391
= 14392 1
+ 14380 14388
+ 11979 14391
= 14395 14382
= 14391 1
+ 112 9766
spec 9537 9766 9538
+ 9978 148
* 127 51
+ 14401 146
= 14402 1
+ 112 148
+ 127 146
= 14405 128
refl 14404
law 14407
subst 14406 148 9766 10520 14408
= 14402 12289
spec 53 112 1590
refl 14400
law 14412
subst 14410 9978 112 14411 14413
subst 14403 14404 14398 14409 14414
* 127 313
+ 14401 9640
= 14416 14417
spec 12057 51 12058
spec 14418 5 14419
subst 14397 14400 14398 14415 14420
subst 14397 14398 14372 14399 14421
refl 14394
law 14423
subst 14396 14388 14372 14422 14424
+ 1 14391
= 14392 14426
= 14390 1
+ 52 64
+ 9133 2621
+ 1 2621
= 14430 14431
refl 14429
law 14433
subst 14432 52 1 2190 14434
spec 9201 5 9202
subst 14428 14429 14380 14435 14436
refl 14389
law 14438
subst 14427 14387 14380 14437 14439
subst 14393 14394 14381 14425 14440
* 14377 1
+ 59 9640
= 14442 14443
spec 79 112 9212
spec 14444 9300 14445
subst 14379 14389 14381 14441 14446
subst 14379 14381 14374 14386 14447
* 6876 6
* 14377 168
= 14450 14442
refl 14449
law 14452
subst 14451 6 9300 11736 14453
spec 9537 1 9538
subst 14367 113 6876 14455 14369
subst 14350 14449 14376 14454 14456
subst 14350 14376 14374 14448 14457
subst 14375 14348 14374 14458 14369
+ 14372 14380
+ 9789 127
+ 14461 11979
= 14462 1
+ 64 112
+ 1 14464
+ 9766 14465
+ 2621 127
+ 5 14467
+ 9789 14468
= 14469 1
+ 9766 14464
+ 1 14471
+ 9789 14467
+ 5 14473
= 14474 8
+ 9789 9807
+ 2621 11151
= 14476 14477
spec 12181 64 12182
spec 14478 112 14479
refl 14472
law 14481
subst 14475 14471 14373 14480 14482
spec 12181 1 12182
spec 11153 14464 14484
subst 14470 14472 14374 14483 14485
+ 112 14380
+ 9766 14487
+ 127 11979
+ 9789 14489
= 14490 11151
= 14489 1
+ 112 64
+ 1 14493
+ 127 2621
+ 5 14495
= 14496 8
spec 9537 64 9538
refl 14494
law 14499
subst 14497 14493 14464 14498 14500
spec 9559 64 9560
subst 14492 14494 14465 14501 14502
refl 14488
law 14504
subst 14491 14487 14465 14503 14505
+ 14461 1
+ 9789 128
= 14507 14508
+ 9904 5
+ 14510 1
= 14511 12177
all 14512
spec 23 9766 1590
spec 14513 112 14514
spec 14509 14380 14515
subst 14463 14488 14466 14506 14516
subst 14463 14466 14374 14486 14517
+ 14372 12946
+ 14461 13667
= 14520 14507
= 13667 1
= 13667 59
subst 14523 6 9300 11736 14324
subst 14522 14387 14380 14437 14524
refl 14519
law 14526
subst 14521 12946 14380 14525 14527
= 14346 14333
= 14345 1
= 14345 9640
subst 14531 6 9300 11736 14363
subst 14530 14388 14372 14422 14532
refl 14330
law 14534
subst 14529 14270 14372 14533 14535
subst 14347 14519 14460 14528 14536
subst 14347 14460 14374 14518 14537
subst 14347 14374 14348 14459 14538
subst 14347 14348 14331 14371 14539
mp 14332 14344 14540
mp 14304 14329 14541
mp 2519 1590 14542
intro 14543
gen 14544
mp 116 1590 14545
intro 14546
dne 14547
intro 14548
intro 14549
gen 14550
gen 14551
gen 14552
mp 227 14303 14553
intro 14554
+ 5 193
= 14556 0
= 193 0
imp 14557 14558
imp 217 14559
all 14560
= 11752 0
= 0 0
imp 14562 14563
ind 217
refl 0
law 14566
intro 14567
mp 14564 14565 14568
= 9 0
nz 8
law 14571
s 18
= 14573 1
+ 17 6
= 1 14575
addS 5 1
law 14577
refl 14556
law 14579
subst 14576 14556 9 14578 14580
subst 14574 14556 0 1590 14581
mp 14570 14572 14582
intro 14583
dne 14584
intro 14585
intro 14586
gen 14587
mp 14561 14569 14588
gen 14589
mp 219 14555 14590
intro 14591
spec 5000 1 5001
spec 10759 5 14593
spec 6016 1 6017
mp 108 14595 1590
mp 187 14596 1590
mp 186 14594 14597
mp 204 14598 1590
mp 7116 7117 14599
intro 14600
dne 14601
intro 14602
intro 14603
gen 14604
gen 14605
mp 215 14592 14606
intro 14607
mp 192 13261 1590
spec 1303 1 1590
+ 636 5
= 14611 1
= 1 133
refl 135
law 14614
subst 14613 135 17 1590 14615
subst 4634 17 135 14616 4642
= 14611 128
+ 51 6876
+ 112 193
+ 127 6
= 1 14621
= 14621 1
+ 112 313
+ 127 9300
= 14625 1
+ 51 113
+ 51 6693
= 14628 313
refl 14627
law 14630
subst 14629 113 6876 14455 14631
+ 127 313
+ 51 128
= 14633 14634
spec 9549 51 9550
spec 14635 1 14636
subst 14626 14627 14619 14632 14637
= 14621 128
refl 14620
law 14640
subst 14639 193 313 11766 14641
subst 14623 14624 14619 14638 14642
subst 14622 14620 14619 14643 14641
+ 9933 1
+ 9281 5
= 14646 1
+ 9281 1
= 14648 14634
spec 11166 112 11167
spec 14649 1 14650
subst 14647 14627 14619 14632 14651
= 14611 13
refl 740
law 14654
subst 14653 380 9933 10157 14655
subst 14612 14645 14619 14652 14656
subst 14612 14619 14620 14644 14657
subst 14618 193 5 12500 14658
subst 14612 135 17 14617 14659
mp 1264 14610 14660
intro 14661
mp 1305 1590 14662
intro 14663
gen 14664
mp 196 14609 14665
intro 14666
dne 14667
mp 1267 1590 14668
intro 14669
= 112 113
= 1 1543
refl 1548
law 14673
subst 14672 1548 17 12127 14674
subst 14671 0 1 13264 14675
subst 5283 25 5 1590 14676
mp 37 1590 14677
intro 14678
dne 14679
mp 1267 1590 14680
intro 14681
mp 192 14670 14682
intro 14683
dne 14684
mp 1267 1590 14685
intro 14686
gen 14687
mp 107 1590 14688
intro 14689
dne 14690
intro 14691
intro 14692
gen 14693
gen 14694
mp 211 14608 14695
intro 14696
= 8 168
imp 14698 89
all 14699
imp 14700 89
imp 238 14701
all 14702
imp 206 14703
all 14704
imp 97 89
imp 14706 13597
all 14707
ind 206
mp 97 1590 10765
intro 14710
dne 14711
intro 14712
gen 14713
mp 14708 14709 14714
= 25 380
imp 14716 89
all 14717
imp 14718 89
spec 175 1 1590
spec 174 17 14720
spec 14265 1 1590
= 637 6
imp 14723 89
all 14724
imp 14725 89
imp 710 14726
spec 175 17 1590
spec 14727 1 14728
mp 121 14729 1590
subst 4997 193 5 12500 14730
mp 1267 1590 14731
intro 14732
mp 369 14722 14733
mp 361 14721 14734
subst 13654 193 5 12500 14735
mp 14719 1590 14736
intro 14737
gen 14738
mp 196 14609 14739
intro 14740
dne 14741
mp 14701 1590 14742
intro 14743
spec 97 6 1590
subst 13581 0 1 13264 14745
mp 14701 1590 14746
intro 14747
mp 192 14744 14748
intro 14749
dne 14750
intro 14751
gen 14752
intro 14753
gen 14754
mp 14705 14715 14755
mp 207 14697 14756
intro 14757
imp 14558 89
= 6 193
imp 14760 89
all 14761
imp 14762 89
imp 14759 14763
imp 198 14764
all 14765
imp 14563 89
= 0 193
imp 14768 89
all 14769
imp 14770 89
imp 14767 14771
ind 198
mp 14563 1590 14567
intro 14774
dne 14775
intro 14776
mp 14772 14773 14777
= 193 193
spec 14761 1 1590
refl 193
law 14781
mp 14779 14780 14782
intro 14783
intro 14784
intro 14785
gen 14786
mp 14766 14778 14787
mp 199 14758 14788
intro 14789
mp 186 14594 1590
spec 110 1 1590
spec 109 5 14792
subst 4724 5 1 1590 4726
mp 3842 14793 14794
mp 204 14791 14795
mp 7116 7117 14796
intro 14797
intro 14798
gen 14799
gen 14800
mp 190 14790 14801
intro 14802
nz 1
law 14804
= 14556 11721
+ 1 6
= 14807 11752
= 6 0
imp 14808 14809
+ 1 168
= 14811 13
= 168 5
imp 14812 14813
all 14814
spec 46 193 1590
spec 14815 0 14816
spec 14810 5 14817
= 14575 1
= 1 1548
refl 11721
law 14821
subst 14820 11721 5 11726 14822
subst 11699 5 11721 14823 1590
+ 17 9300
= 14825 1
+ 17 313
= 14827 11709
spec 9390 51 9391
spec 14828 1 14829
subst 14826 10621 11696 11707 14830
= 14575 25
subst 14832 193 313 11766 14580
subst 14819 10620 11696 14831 14833
subst 14819 11696 7 11741 14834
subst 14819 7 11721 14824 14835
mp 14806 14818 14836
mp 14558 14805 14837
mp 89 1590 14838
intro 14839
gen 14840
mp 179 1590 14841
intro 14842
dne 14843
intro 14844
gen 14845
mp 182 14803 14846
intro 14847
spec 13938 1 1590
+ 380 5
= 14850 193
= 1 135
refl 25
law 14853
subst 14852 25 5 1590 14854
subst 4724 5 25 14855 4726
= 14850 1
+ 51 42
s 25
s 135
= 1 14860
= 14860 1
+ 42 51
+ 5 112
+ 14864 51
= 14865 1
+ 1 11700
spec 10622 17 10624
+ 1 11718
+ 5 10140
= 14870 8
refl 14869
law 14872
subst 14871 11718 11700 12122 14873
+ 14864 1
= 14875 9388
spec 22 17 9082
spec 14876 51 14877
subst 14866 14869 14867 14874 14878
subst 14866 14867 14858 14868 14879
s 42
= 1 14865
+ 42 0
s 14883
+ 14864 0
s 14885
= 14886 193
add0 42
law 14888
refl 14884
law 14890
subst 14887 14883 42 14889 14891
addS 42 0
law 14893
subst 14866 14884 14881 14892 14894
refl 14863
law 14896
subst 14882 14863 14881 14895 14897
= 14860 193
spec 6877 1 6878
refl 14859
law 14901
subst 14899 25 42 14900 14902
subst 14862 14881 14863 14898 14903
subst 14862 14863 14858 14880 14904
subst 14861 14859 14858 14905 14902
+ 9933 5
= 14907 1
+ 51 135
= 14909 313
refl 11709
law 14911
subst 14910 25 42 14900 14912
= 14645 14627
spec 11166 17 11167
spec 14914 1 14915
subst 14908 11709 14858 14913 14916
= 14850 13
refl 169
law 14919
subst 14918 168 11700 12137 14920
subst 14857 11708 14858 14917 14921
subst 14857 14858 14859 14906 14922
subst 14851 25 5 14856 14923
mp 170 14849 14924
intro 14925
mp 13940 1590 14926
intro 14927
gen 14928
mp 107 1590 14929
intro 14930
dne 14931
intro 14932
gen 14933
gen 14934
mp 176 14848 14935
intro 14936
spec 130 1 1590
+ 113 5
= 14939 18
= 9856 113
= 6693 112
imp 14941 14942
= 6570 8
= 6569 5
imp 14944 14945
all 14946
spec 40 113 1590
spec 14947 17 14948
spec 14943 5 14949
+ 6693 17
= 14951 1
+ 1 14864
+ 133 5
= 1 14954
= 14954 1
+ 17 127
+ 14957 5
= 14958 1
+ 5 6876
spec 32 112 9406
+ 17 6693
= 14962 25
refl 9388
law 14964
subst 14963 113 6876 14455 14965
+ 14957 1
+ 17 128
= 14967 14968
spec 9040 112 9041
spec 14969 1 14970
subst 14959 9388 14960 14966 14971
subst 14959 14960 14953 14961 14972
= 14954 13
spec 9537 5 9538
refl 159
law 14976
subst 14974 135 14864 14975 14977
subst 14956 14875 14953 14973 14978
subst 14955 159 14953 14979 14977
+ 6876 5
+ 14377 17
= 14982 1
+ 1 135
+ 5 133
= 14985 8
refl 14984
law 14987
subst 14986 135 14864 14975 14988
+ 14377 1
= 14990 9558
spec 22 112 9082
spec 14991 5 14992
subst 14983 14984 14953 14989 14993
= 14951 42
refl 14939
law 14996
subst 14995 113 6876 14455 14997
subst 14952 14981 14953 14994 14998
subst 14952 14953 159 14980 14999
subst 14952 159 18 1590 15000
mp 14940 14950 15001
mp 114 14938 15002
intro 15003
mp 132 1590 15004
intro 15005
gen 15006
mp 162 1590 15007
intro 15008
dne 15009
intro 15010
gen 15011
gen 15012
gen 15013
mp 167 14937 15014
intro 15015
* 446 112
+ 15017 1
= 15018 146
imp 15019 89
all 15020
imp 15021 89
* 590 127
+ 15023 1
= 15024 15017
imp 15025 89
all 15026
imp 15027 89
+ 9766 9640
+ 15017 15029
= 15030 146
spec 15026 15029 1590
+ 9789 64
+ 15023 15033
= 15034 2655
= 1 8931
refl 553
law 15037
subst 15036 553 127 1590 15038
subst 4150 127 553 15039 4314
* 8931 5
+ 9789 15041
+ 15023 15042
* 8931 1
= 15043 15044
= 1 6693
refl 113
law 15047
subst 15046 113 17 1590 15048
subst 4634 17 113 15049 4642
= 15043 1
+ 9766 9904
+ 4082 15052
+ 64 15053
* 553 113
* 8931 6693
= 1 15056
= 15056 1
+ 5 446
* 15059 6876
+ 17 590
* 15061 14377
= 15062 1
+ 64 9766
+ 4082 9904
+ 15064 15065
+ 2621 9789
* 127 590
+ 3767 15068
+ 15067 15069
= 15070 1
+ 9766 15065
+ 64 15072
+ 9789 15069
+ 2621 15074
= 15075 9807
+ 9789 9010
+ 3767 11151
= 15077 15078
spec 12181 4082 12182
spec 15079 9904 15080
refl 15073
law 15082
subst 15076 15072 15053 15081 15083
+ 15067 1
= 15085 14477
spec 9924 9766 9925
spec 15086 15065 15087
subst 15071 15073 15054 15084 15088
* 5 6876
* 446 6876
+ 15090 15091
* 17 14377
* 590 14377
+ 15093 15094
= 15095 1
+ 15064 15091
+ 15067 15094
= 15098 15085
= 15094 1
+ 9297 15017
+ 3775 15023
= 15102 1
+ 4082 15017
+ 3767 15023
= 15105 9010
spec 2632 112 2633
refl 15104
law 15108
subst 15106 15017 9904 15107 15109
+ 1 15023
= 15102 15111
refl 15101
law 15113
subst 15112 9297 4082 9622 15114
subst 15103 15104 15065 15110 15115
* 590 8
+ 3775 2604
= 15117 15118
* 597 8
+ 2665 2603
= 15120 15121
all 15122
spec 74 446 1590
spec 15123 1 15124
spec 15119 112 15125
subst 15100 15101 15065 15116 15126
refl 15097
law 15128
subst 15099 15091 15065 15127 15129
+ 1 15094
= 15095 15131
= 15093 1
+ 59 9766
+ 69 9789
= 15135 12001
refl 15134
law 15137
subst 15136 59 64 11211 15138
spec 9150 1 9151
spec 72 112 15140
subst 15133 15134 15064 15139 15141
refl 15092
law 15143
subst 15132 15090 15064 15142 15144
subst 15096 15097 15066 15130 15145
* 15061 1
+ 70 2604
= 15147 15148
* 135 1
+ 335 59
= 15150 15151
all 15152
spec 80 5 1590
spec 15153 446 15154
spec 15149 6876 15155
subst 15063 15092 15066 15146 15156
subst 15063 15066 15054 15089 15157
* 15059 113
* 15061 6693
= 15160 15147
refl 15159
law 15162
subst 15161 113 6876 14455 15163
* 1 6693
= 15056 15165
spec 9243 5 9244
refl 15055
law 15168
subst 15166 553 15059 15167 15169
subst 15058 15159 15060 15164 15170
subst 15058 15060 15054 15158 15171
subst 15057 15055 15054 15172 15169
+ 4082 9766
+ 64 15174
+ 9904 15175
+ 3767 9789
+ 2621 15177
+ 15068 15178
= 15179 1
+ 9904 15174
+ 64 15181
+ 15068 15177
+ 2621 15183
= 15184 9807
= 15183 1
+ 9904 9766
+ 4082 15187
+ 15068 9789
+ 3767 15189
= 15190 9010
+ 15068 1
+ 1 15068
= 15192 15193
spec 15 9904 1590
spec 15194 9766 15195
refl 15188
law 15197
subst 15191 15187 15052 15196 15198
+ 15068 9010
+ 3767 15192
= 15200 15201
* 446 597
+ 15203 8
+ 15203 1
+ 5 15205
= 15204 15206
all 15207
spec 34 9904 1590
spec 15208 4082 15209
spec 15202 9766 15210
subst 15186 15188 15053 15199 15211
refl 15182
law 15213
subst 15185 15181 15053 15212 15214
+ 15068 9807
+ 2621 15192
= 15216 15217
spec 15208 64 15209
spec 15218 15174 15219
subst 15180 15182 15054 15215 15220
* 553 1
+ 9766 15222
+ 9904 15223
+ 15068 15042
= 15225 15192
= 15042 1
+ 64 4082
+ 9766 15228
+ 2621 3767
+ 9789 15230
= 15231 1
+ 9766 4082
+ 64 15233
+ 9789 3767
+ 2621 15235
= 15236 9807
spec 12002 4082 12003
refl 15234
law 15239
subst 15237 15233 15174 15238 15240
spec 14478 4082 14479
subst 15232 15234 15175 15241 15242
= 15042 11151
= 15041 1
* 15059 1
* 15061 5
= 15247 1
+ 59 9297
+ 69 3775
= 15250 1
+ 64 9297
+ 2621 3775
= 15253 9807
refl 15252
law 15255
subst 15254 9297 4082 9622 15256
= 15250 9626
refl 15249
law 15259
subst 15258 59 64 11211 15260
subst 15251 15252 15228 15257 15261
spec 15149 1 15155
subst 15248 15249 15228 15262 15263
= 15041 64
refl 15222
law 15266
subst 15265 553 15059 15167 15267
subst 15245 15246 15228 15264 15268
refl 15223
law 15270
subst 15244 15222 15228 15269 15271
subst 15227 15229 15175 15243 15272
refl 15224
law 15274
subst 15226 15223 15175 15273 15275
+ 1 15042
= 15043 15277
+ 15017 15223
refl 15279
law 15280
subst 15278 15017 9904 15107 15281
subst 15051 15224 15176 15276 15282
subst 15051 15176 15054 15221 15283
subst 15051 15054 15055 15173 15284
subst 15045 113 17 15050 15285
subst 15035 553 127 15040 15286
mp 15031 15032 15287
intro 15288
mp 15028 1590 15289
intro 15290
gen 15291
mp 116 1590 15292
intro 15293
dne 15294
mp 15022 1590 15295
intro 15296
gen 15297
mp 131 1590 15298
intro 15299
dne 15300
intro 15301
intro 15302
gen 15303
gen 15304
gen 15305
gen 15306
mp 158 15016 15307
intro 15308
+ 1177 1
= 15310 133
imp 15311 89
all 15312
imp 15313 89
+ 2420 1
= 15315 1177
imp 15316 89
all 15317
imp 15318 89
+ 1177 8
= 15320 133
spec 15317 8 1590
+ 2420 18
= 15323 6876
+ 8931 1
= 15323 15325
= 15323 1
+ 112 446
+ 5 15328
+ 1 15329
+ 553 113
+ 8931 6693
= 1 15332
= 15332 1
+ 15059 6876
+ 15061 14377
= 15336 1
+ 1 15328
+ 5 15338
spec 32 15328 9406
+ 446 6876
+ 5 15341
+ 590 14377
+ 17 15343
= 15344 25
= 15343 1
+ 1 1177
+ 5 2420
= 15348 8
spec 9243 112 9244
refl 15347
law 15351
subst 15349 1177 15328 15350 15352
+ 590 8
+ 5 1030
= 15354 15355
+ 597 8
+ 5 2216
= 15357 15358
all 15359
spec 34 446 1590
spec 15360 1 15361
spec 15356 112 15362
subst 15346 15347 15338 15353 15363
refl 15342
law 15365
subst 15345 15341 15338 15364 15366
+ 15061 1
+ 17 1030
= 15368 15369
spec 9040 446 9041
spec 15370 6876 15371
subst 15337 15342 15339 15367 15372
subst 15337 15339 15330 15340 15373
+ 15059 113
+ 15061 6693
= 15376 15368
refl 15375
law 15378
subst 15377 113 6876 14455 15379
+ 1 6693
= 15332 15381
refl 15331
law 15383
subst 15382 553 15059 15167 15384
subst 15334 15375 15335 15380 15385
subst 15334 15335 15330 15374 15386
subst 15333 15331 15330 15387 15384
+ 15328 13
+ 127 590
+ 15390 9091
= 15391 1
+ 1 15059
+ 112 15393
+ 5 15061
+ 127 15395
= 15396 1
+ 112 15059
+ 1 15398
+ 127 15061
+ 5 15400
= 15401 8
+ 127 25
= 15403 14968
spec 9549 5 9550
spec 15404 446 15405
refl 15399
law 15407
subst 15402 15398 15329 15406 15408
spec 9559 15059 9560
subst 15397 15399 15330 15409 15410
+ 446 13
+ 112 15412
+ 590 9091
+ 127 15414
= 15415 128
= 15414 1
+ 1 553
+ 5 8931
= 15419 8
refl 15418
law 15421
subst 15420 553 15059 15167 15422
spec 15356 5 15362
subst 15417 15418 15393 15423 15424
refl 15413
law 15426
subst 15416 15412 15393 15425 15427
+ 15390 1
+ 127 1030
= 15429 15430
+ 553 1
= 15432 9546
all 15433
spec 23 112 1590
spec 15434 446 15435
spec 15431 13 15436
subst 15392 15413 15394 15428 15437
subst 15392 15394 15330 15411 15438
+ 15328 8
+ 15390 18
= 15441 15429
refl 15440
law 15443
subst 15442 8 13 9348 15444
+ 1 18
= 15323 15446
refl 15320
law 15448
subst 15447 1177 15328 15350 15449
subst 15327 15440 15389 15445 15450
subst 15327 15389 15330 15439 15451
subst 15327 15330 15331 15388 15452
subst 15326 113 17 15050 15453
subst 15324 553 127 15040 15454
mp 15321 15322 15455
intro 15456
mp 15319 1590 15457
intro 15458
gen 15459
mp 116 1590 15460
intro 15461
dne 15462
mp 15314 1590 15463
intro 15464
gen 15465
mp 131 1590 15466
intro 15467
dne 15468
intro 15469
intro 15470
gen 15471
gen 15472
gen 15473
gen 15474
mp 145 15309 15475
intro 15476
= 9557 17
spec 13853 8 1590
+ 446 18
= 15480 1
= 15480 13
= 1 6569
subst 15483 6693 112 1590 6700
refl 112
law 15485
subst 10952 112 6693 15484 15486
+ 1 14377
+ 6569 5
= 1 15489
= 15489 1
+ 6873 5
= 15492 1
+ 5 4289
spec 32 127 9406
+ 17 553
= 15496 25
spec 9313 1 9314
refl 9558
law 15499
subst 15497 128 4289 15498 15500
+ 6873 1
+ 17 6618
= 15502 15503
spec 9040 127 9041
spec 15504 1 15505
subst 15493 9558 15494 15501 15506
subst 15493 15494 15488 15495 15507
= 15489 13
spec 9313 5 9314
refl 9856
law 15511
subst 15509 6693 14377 15510 15512
subst 15491 14990 15488 15508 15513
subst 15490 9856 15488 15514 15512
+ 127 13
+ 446 9091
= 15517 1
+ 5 6569
= 15519 8
refl 15381
law 15521
subst 15520 6693 14377 15510 15522
all 15356
spec 34 127 1590
spec 15524 1 15525
spec 9548 5 15526
subst 15518 15381 15488 15523 15527
= 15480 6618
refl 9557
law 15530
subst 15529 8 13 9348 15531
subst 15481 15516 15488 15528 15532
subst 15481 15488 9856 15515 15533
subst 15482 6693 112 15487 15534
subst 15481 113 17 15050 15535
mp 15478 15479 15536
intro 15537
mp 13855 1590 15538
intro 15539
gen 15540
mp 116 1590 15541
intro 15542
dne 15543
mp 8607 1590 15544
intro 15545
gen 15546
mp 116 1590 15547
intro 15548
dne 15549
intro 15550
intro 15551
gen 15552
gen 15553
gen 15554
mp 126 15477 15555
intro 15556
= 11721 1
spec 106 0 1590
= 1548 1
subst 15560 5 1 1590 11726
mp 15558 15559 15561
intro 15562
intro 15563
gen 15564
gen 15565
mp 111 15557 15566
intro 15567
= 11747 193
spec 100 51 1590
= 1 6
subst 15571 193 313 11766 14782
subst 11751 313 193 15572 11749
mp 15569 15570 15573
intro 15574
gen 15575
mp 103 15568 15576
intro 15577
spec 95 1 1590
spec 3 1 1590
mp 3 15579 15580
intro 15581
gen 15582
mp 98 15578 15583
intro 15584
= 11752 1
spec 90 0 1590
mp 15586 15587 11756
intro 15588
gen 15589
mp 93 15585 15590
intro 15591
* 69 193
* 17 221
= 15593 15594
imp 84 15595
all 15596
* 59 0
* 1 0
* 5 15599
= 15598 15600
ind 84
* 69 0
= 15603 1
* 5 0
* 17 0
= 15606 70
= 1 15605
mul0 1
law 15609
refl 15599
law 15611
subst 15608 15599 0 15610 15612
refl 15605
law 15614
subst 15607 0 15599 15613 15615
= 1 15606
mul0 5
law 15618
subst 15617 15605 0 15619 15615
subst 2532 15605 15600 15616 15620
mul0 59
law 15622
subst 15604 0 15600 15621 15623
mp 15601 15602 15624
* 430 6
= 15626 1
+ 82 69
* 430 5
+ 15629 430
= 15630 1
+ 83 69
+ 12423 430
= 15633 1
+ 59 5
* 17 15635
+ 69 17
* 112 15637
= 15638 335
= 1 14351
mulS 5 1
law 15641
refl 221
law 15643
subst 15640 221 15635 15642 15644
refl 15636
law 15646
subst 15639 15635 221 15645 15647
= 1 15638
+ 69 1
* 112 15650
+ 12423 335
= 15651 15652
spec 9992 59 9993
spec 15653 5 15654
subst 15649 15636 15632 15655 15647
subst 15634 15636 15594 15648 15656
= 15630 11505
refl 15628
law 15659
subst 15658 82 83 1590 15660
subst 15631 15632 15594 15657 15661
mulS 69 1
law 15663
subst 15627 15628 15594 15662 15664
intro 15665
gen 15666
mp 15597 15625 15667
gen 15668
gen 15669
mp 87 15592 15670
intro 15671
+ 112 17
* 15673 5
= 15674 1
* 1 18
* 5 15673
= 15677 1
+ 11119 64
+ 9766 2621
= 15680 1
+ 70 64
+ 148 2621
+ 148 1
= 15683 15684
spec 66 1 1590
spec 65 5 15686
refl 15682
law 15688
subst 15685 64 59 15687 15689
= 15680 14431
spec 65 17 15686
refl 15679
law 15693
subst 15691 11119 70 15692 15694
subst 15681 15682 77 15690 15695
* 5 113
+ 9766 59
= 15697 15698
spec 73 17 9187
spec 15699 5 15700
subst 15678 15679 77 15696 15701
* 15673 1
* 1 15673
= 15703 15704
spec 66 18 1590
spec 15705 1 15706
subst 15675 15676 77 15702 15707
gen 15708
gen 15709
gen 15710
mp 81 15672 15711
intro 15712
* 17 14556
+ 69 220
= 15714 15715
imp 72 15716
all 15717
* 5 11752
+ 59 15605
= 15719 15720
ind 72
* 17 11721
= 15723 1
= 69 1
+ 59 0
+ 69 0
= 15727 15650
refl 15726
law 15729
subst 15728 0 15605 15620 15730
= 1 15727
add0 59
law 15733
subst 15732 15726 59 15734 15730
subst 15725 15726 15720 15731 15735
= 15723 70
refl 15719
law 15738
subst 15737 11752 1 11756 15739
subst 15724 59 15720 15736 15740
mp 15721 15722 15741
* 112 14575
= 15743 1
* 17 9
* 112 14573
= 15746 1
+ 68 17
* 112 18
+ 15749 112
= 15750 1
+ 71 17
+ 430 148
+ 15753 112
= 15754 1
+ 70 17
+ 69 15756
+ 148 112
+ 430 15758
+ 430 1
= 15759 15760
mulS 17 1
law 15762
subst 14271 220 15756 15763 14273
refl 15757
law 15765
subst 15761 15756 220 15764 15766
+ 15753 1
+ 430 15684
= 15768 15769
+ 3962 5
+ 15771 1
+ 3962 8
= 15772 15773
all 15774
spec 23 69 1590
spec 15775 70 15776
spec 15770 17 15777
subst 15755 15757 15715 15767 15778
= 15750 6876
refl 15748
law 15781
subst 15780 68 71 1590 15782
subst 15751 15752 15715 15779 15783
mulS 17 8
law 15785
subst 15747 15748 15715 15784 15786
= 15743 335
refl 15714
law 15789
subst 15788 14556 9 14578 15790
subst 15744 15745 15715 15787 15791
intro 15792
gen 15793
mp 15718 15742 15794
gen 15795
gen 15796
mp 75 15713 15797
intro 15798
= 221 13284
imp 65 15800
all 15801
= 15599 48
ind 65
= 15605 1
* 0 5
= 1 15806
spec 49 1 1590
refl 48
law 15809
subst 15807 48 0 15808 15810
subst 15805 0 48 15811 15610
mp 15803 15804 15812
= 14351 1
= 15637 1
+ 64 5
= 1 6032
spec 62 1 1590
spec 61 5 15818
refl 13284
law 15820
subst 15817 13284 15816 15819 15821
= 15637 42
refl 15635
law 15824
subst 15823 59 64 1590 15825
subst 15815 15816 13284 15822 15826
subst 15814 15635 13284 15827 15642
intro 15828
gen 15829
mp 15802 15813 15830
gen 15831
mp 67 15799 15832
intro 15833
* 6 193
+ 221 193
= 15835 15836
imp 61 15837
all 15838
+ 15599 0
= 13407 15840
ind 61
= 13411 1
+ 15605 0
= 1 15844
add0 15599
law 15846
refl 15840
law 15848
subst 15845 15840 15599 15847 15849
subst 2532 15599 15840 15850 15613
subst 15843 0 15840 15851 13415
mp 15841 15842 15852
* 168 6
= 15854 1
+ 278 168
= 15856 1
+ 60 6
+ 69 5
+ 15859 168
= 15860 1
+ 60 5
s 15862
+ 15859 17
s 15864
= 15865 1
+ 15635 1
s 15867
+ 15637 5
s 15869
= 15870 1
+ 15635 193
+ 15637 6
= 15873 14807
refl 15872
law 15875
subst 15874 15635 221 15645 15876
= 1 15873
addS 15635 1
law 15879
subst 15878 15872 15868 15880 15876
subst 15871 15872 15836 15877 15881
= 15865 193
+ 15859 1
+ 15650 5
= 15884 15885
+ 523 1
+ 15760 5
= 15887 15888
all 15889
spec 29 59 1590
spec 15890 1 15891
spec 15886 5 15892
refl 15863
law 15894
subst 15883 15862 15867 15893 15895
subst 15866 15868 15836 15882 15896
addS 60 5
law 15898
subst 15861 15863 15836 15897 15899
= 15856 14811
subst 15901 58 60 1590 13535
subst 15857 15858 15836 15900 15902
mulS 6 1
law 15904
subst 15855 13533 15836 15903 15905
intro 15906
gen 15907
mp 15839 15853 15908
gen 15909
mp 63 15834 15910
intro 15911
* 51 193
= 15913 193
imp 56 15914
all 15915
* 51 0
= 15917 0
ind 56
mul0 51
law 15920
mp 15918 15919 15921
* 51 6
= 15923 1
+ 55 51
+ 244 51
= 15926 1
+ 55 0
s 15928
+ 244 0
s 15930
= 15931 1
s 55
= 245 193
refl 15933
law 15935
subst 15934 55 1 1590 15936
= 15931 193
add0 55
law 15939
refl 15929
law 15941
subst 15938 15928 55 15940 15942
subst 15932 15933 193 15937 15943
addS 55 0
law 15945
subst 15927 15929 193 15944 15946
mulS 51 1
law 15948
subst 15924 15925 193 15947 15949
intro 15950
gen 15951
mp 15916 15922 15952
mp 57 15912 15953
intro 15954
= 9133 1
+ 15599 1
+ 15605 5
= 15958 1
= 15958 13
refl 15957
law 15961
subst 15960 15599 0 15610 15962
subst 15959 2 1 15580 15963
mulS 1 0
law 15965
subst 15956 15957 1 15964 15966
gen 15967
mp 54 15955 15968
intro 15969
* 0 193
= 15971 0
imp 49 15972
all 15973
* 0 0
= 15975 0
ind 49
mul0 0
law 15978
mp 15976 15977 15979
* 0 6
= 15981 1
+ 48 0
+ 15806 0
= 15984 1
add0 48
law 15986
subst 15985 48 0 1590 15987
mulS 0 1
law 15989
subst 15982 15983 0 15988 15990
intro 15991
gen 15992
mp 15974 15980 15993
mp 50 15970 15994
intro 15995
= 113 25
imp 15997 2519
= 128 8
imp 15999 14284
all 16000
spec 40 17 1590
spec 16001 5 16002
spec 15998 1 16003
= 135 1
= 14864 1
spec 14 5 11748
subst 16006 13 8 16007 1590
subst 16005 42 8 16008 14900
mp 36 16004 16009
intro 16010
gen 16011
gen 16012
gen 16013
mp 47 15996 16014
intro 16015
+ 17 193
= 16017 14556
imp 16018 37
imp 38 16019
all 16020
= 11721 11752
imp 16022 104
ind 38
subst 15560 11752 1 11756 1590
subst 1678 11721 1 16025 14823
intro 16026
mp 16023 16024 16027
= 14859 9
inj 25 8
law 16030
+ 112 6
= 16032 1
subst 16033 14556 9 14578 1590
= 1 16032
addS 17 1
law 16036
refl 16017
law 16038
subst 16035 16017 14859 16037 16039
subst 14862 16017 9 16034 16040
mp 16029 16031 16041
mp 36 1590 16042
intro 16043
intro 16044
gen 16045
mp 16021 16028 16046
gen 16047
gen 16048
mp 41 16016 16049
intro 16050
+ 112 18
= 16052 1
+ 15673 5
= 16054 1
+ 9091 1
+ 17 112
+ 16057 1
= 16058 9834
spec 9040 17 9041
spec 16059 1 16060
= 16054 13
spec 6877 5 6878
refl 19
law 16064
subst 16062 18 9091 16063 16065
subst 16055 16056 31 16061 16066
= 1 16054
+ 15673 1
= 16069 9833
spec 9858 5 9859
spec 16070 1 16071
subst 16068 19 20 16072 16065
subst 16053 19 31 16067 16073
gen 16074
gen 16075
gen 16076
mp 35 16051 16077
intro 16078
+ 17 13
+ 135 17
= 1 16081
spec 9858 1 9859
spec 9039 5 16083
refl 26
law 16085
subst 16082 26 16080 16084 16086
= 16052 113
refl 20
law 16089
subst 16088 8 13 9348 16090
subst 16053 16080 26 16087 16091
subst 16055 20 26 16092 16072
gen 16093
gen 16094
gen 16095
mp 30 16079 16096
intro 16097
+ 18 193
+ 17 14556
= 16099 16100
imp 21 16101
all 16102
+ 8 0
+ 5 11752
= 16104 16105
ind 21
+ 18 0
= 16108 1
= 18 25
= 1 11721
refl 11752
law 16112
subst 16111 11752 1 11756 16113
refl 8
law 16115
subst 16110 1 11752 16114 16116
add0 8
law 16118
subst 16109 8 16105 16117 16119
mp 16106 16107 16120
+ 15673 6
= 16122 1
s 19
s 16054
= 16125 1
s 20
s 16052
= 16128 1
+ 17 9
+ 112 14573
= 16131 113
refl 16130
law 16133
subst 16132 9 14556 14581 16134
= 1 16131
addS 17 8
law 16137
subst 16136 16130 16127 16138 16134
subst 16129 16130 16100 16135 16139
= 16125 193
refl 16124
law 16142
subst 16141 19 20 1590 16143
subst 16126 16127 16100 16140 16144
addS 18 1
law 16146
subst 16123 16124 16100 16145 16147
intro 16148
gen 16149
mp 16103 16121 16150
gen 16151
gen 16152
mp 24 16098 16153
intro 16154
= 14556 11691
imp 14 16156
all 16157
= 11752 2
ind 14
= 1 1797
refl 2
law 16162
subst 16161 2 1 15580 16163
subst 15558 1 2 16164 11756
mp 16159 16160 16165
s 13
= 1 11694
spec 11 1 1590
spec 10 5 16169
subst 16168 11691 16167 16170 11768
= 14573 193
refl 9
law 16173
subst 16172 8 13 1590 16174
subst 14574 16167 11691 16171 16175
subst 14819 9 11691 16176 14578
intro 16177
gen 16178
mp 16158 16166 16179
gen 16180
mp 16 16155 16181
intro 16182
+ 6 193
s 14556
= 16184 16185
imp 10 16186
all 16187
+ 193 0
= 16189 11753
ind 10
+ 6 0
= 16192 1
subst 14760 1 11752 16114 14782
add0 193
law 16195
subst 16193 193 11753 16194 16196
mp 16190 16191 16197
+ 168 6
= 16199 1
s 7
s 11697
= 16202 1
s 9
s 14573
= 16205 193
refl 16204
law 16207
subst 16206 9 14556 14581 16208
= 16202 193
refl 16201
law 16211
subst 16210 7 9 1590 16212
subst 16203 16204 16185 16209 16213
addS 6 1
law 16215
subst 16200 16201 16185 16214 16216
intro 16217
gen 16218
mp 16188 16198 16219
gen 16220
mp 12 16183 16221
intro 16222
+ 0 193
= 16224 193
imp 3 16225
all 16226
+ 0 0
= 16228 0
ind 3
add0 0
law 16231
mp 16229 16230 16232
+ 0 6
= 16234 1
s 2
s 1797
= 16237 193
refl 16236
law 16239
subst 16238 2 1 1590 16240
addS 0 1
law 16242
subst 16235 16236 193 16241 16243
intro 16244
gen 16245
mp 16227 16233 16246
mp 4 16223 16247"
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
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 5 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (n0 + 0)) → False)) → False) → (((Nat.succ 0) + n2) = (n0 + 0))) → ((((∀ n3 : Nat, ((((n0 + 0) + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = 0) → False)) → False) → (n1 = 0)) → ((((∀ n3 : Nat, (((0 + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((0 + n3) = n2) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = 0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n1) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ 0) + n3) = (n0 + 0))) → (((Nat.succ 0) + n2) = (n0 + 0))) ∧ ((∃ n3 : Nat, (((n0 + 0) + n3) = (Nat.succ 0))) → (n2 = 0))) ∧ (((∃ n3 : Nat, (((Nat.succ n2) + n3) = 0)) → (n1 = 0)) ∧ ((∃ n3 : Nat, ((0 + n3) = n2)) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((0 + n3) = n2) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = 0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n1) = n4))))))))))))) → (n1 = (Nat.succ 0))))) :=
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
