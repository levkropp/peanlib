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
  peanis_table% "v n0
z
s 1
= 0 2
bot
imp 3 4
s 2
+ 6 0
v n1
= 7 8
imp 9 4
all 10
imp 11 4
* 8 0
v n2
= 13 14
imp 15 4
all 16
imp 17 4
= 0 8
imp 5 19
imp 18 20
all 21
imp 22 4
imp 12 23
imp 24 4
imp 18 4
imp 25 26
imp 27 4
imp 28 4
all 29
imp 30 4
imp 5 31
imp 31 5
imp 33 4
imp 32 34
imp 35 4
all 36"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
imp 188 123
all 231
all 232
s 51
+ 234 1
= 235 5
imp 236 89
all 237
imp 238 89
= 59 17
imp 240 89
all 241
imp 242 89
= 1 51
imp 244 89
= 1 5
imp 245 246
imp 243 247
all 248
imp 249 89
imp 239 250
imp 251 89
imp 252 89
imp 246 89
imp 254 89
imp 245 255
imp 256 89
imp 257 89
imp 243 258
imp 259 89
imp 260 89
all 261
imp 262 89
imp 253 263
imp 239 264
all 265
= 48 5
imp 267 89
all 268
imp 269 89
imp 270 206
all 271
= 70 5
imp 273 89
all 274
imp 275 89
= 5 0
imp 277 89
imp 207 278
imp 276 279
all 280
all 281
+ 51 1
= 283 5
imp 284 89
all 285
imp 286 89
= 25 69
imp 288 89
all 289
imp 290 89
imp 287 291
all 292
all 293
imp 207 123
imp 276 295
all 296
all 297
= 7 17
imp 299 89
all 300
imp 301 89
imp 302 89
imp 239 303
imp 304 89
imp 305 89
imp 243 306
imp 307 89
imp 308 89
all 309
imp 310 89
imp 253 311
imp 239 312
all 313
* 127 1
= 315 17
imp 316 89
all 317
imp 318 89
= 315 5
imp 320 89
all 321
imp 322 89
imp 276 323
imp 319 324
all 325
all 326
all 327
* 0 0
+ 329 1
= 330 0
imp 331 89
all 332
imp 333 89
* 51 51
= 283 335
imp 336 89
all 337
imp 338 89
imp 339 89
imp 334 340
imp 341 89
imp 215 302
all 343
all 344
imp 201 89
imp 346 219
all 347
all 348
* 5 5
s 350
+ 351 1
* 6 6
= 352 353
imp 354 89
all 355
imp 356 89
all 357
+ 350 1
= 359 350
imp 360 89
all 361
imp 362 89
imp 357 89
imp 363 364
imp 365 89
all 366
= 359 17
imp 368 89
all 369
imp 370 89
= 184 353
imp 372 89
all 373
imp 374 89
imp 375 89
imp 371 376
imp 377 89
s 127
= 359 379
imp 380 89
all 381
imp 382 89
s 379
+ 384 1
= 385 353
imp 386 89
all 387
imp 388 89
imp 389 89
imp 383 390
imp 391 89
imp 392 89
all 393
imp 394 89
imp 378 395
all 396
all 397
imp 378 89
all 399
imp 400 89
all 401
= 5 51
imp 403 89
imp 202 253
imp 404 405
imp 276 406
all 407
all 408
= 235 17
imp 410 89
all 411
imp 412 89
imp 201 253
imp 413 414
imp 276 415
all 416
all 417
s 142
+ 419 1
= 420 127
imp 421 89
all 422
imp 423 89
= 283 17
imp 425 89
all 426
imp 427 89
s 161
+ 429 1
= 430 163
imp 431 89
all 432
imp 433 89
imp 123 434
imp 428 435
imp 424 436
all 437
all 438
all 439
all 440
= 7 350
imp 442 89
all 443
imp 444 89
imp 239 445
all 446
imp 378 302
imp 413 448
all 449
all 450
all 448
imp 239 452
all 453
* 17 17
+ 455 1
= 456 127
imp 457 89
all 458
imp 459 89
= 359 127
imp 461 89
all 462
imp 463 89
+ 379 1
= 465 353
imp 466 89
all 467
imp 468 89
imp 469 89
imp 464 470
imp 471 89
imp 472 123
imp 460 473
all 474
all 475
all 476
all 473
imp 243 89
imp 478 479
imp 239 480
all 481
imp 482 89
imp 239 483
imp 484 89
imp 252 485
imp 485 252
imp 487 89
imp 486 488
imp 489 89
all 490
= 59 127
imp 492 89
all 493
imp 494 89
imp 495 89
imp 219 496
imp 239 497
all 498
= 1 17
imp 245 500
imp 495 501
all 502
imp 503 89
imp 413 504
imp 505 89
imp 499 506
imp 375 507
imp 413 508
all 509
all 510
= 235 234
imp 512 89
all 513
imp 514 89
= 59 234
imp 516 89
all 517
imp 518 89
= 1 234
imp 245 520
imp 519 521
all 522
imp 523 89
imp 515 524
imp 525 89
imp 252 479
imp 527 89
imp 528 89
all 529
imp 530 89
imp 245 531
all 532
imp 243 119
imp 276 534
all 535
all 536
= 59 51
imp 538 89
all 539
imp 540 89
imp 541 244
all 542
imp 541 89
imp 252 544
all 545
imp 531 245
hyp
spec 532 1 548
mp 245 549 548
intro 550
mp 532 548 551
all 527
imp 252 496
spec 554 1 548
mp 252 555 548
mp 243 556 548
intro 557
mp 243 548 548
intro 559
intro 560
mp 527 548 561
intro 562
dne 563
mp 243 558 564
intro 565
mp 252 548 548
intro 567
intro 568
mp 527 548 569
intro 570
dne 571
mp 252 566 572
intro 573
mp 528 574 548
mp 89 548 575
intro 576
gen 577
mp 530 548 578
intro 579
dne 580
intro 581
spec 545 1 548
mp 252 583 548
subst 276 5 51 548 548
mp 541 584 585
intro 586
intro 587
gen 588
mp 553 582 589
intro 590
intro 591
mp 547 552 592
intro 593
gen 594
intro 595
= 51 1
imp 597 89
imp 239 598
spec 204 51 548
spec 599 1 600
mp 239 548 548
intro 602
intro 603
mp 251 548 604
intro 605
dne 606
mp 239 601 607
refl 1
law 609
subst 246 1 51 548 610
mp 597 608 611
intro 612
spec 542 1 548
mp 541 614 548
mp 244 613 615
intro 616
intro 617
gen 618
mp 546 596 619
intro 620
spec 536 1 548
spec 535 51 622
mp 541 623 548
spec 97 1 548
mp 97 624 625
intro 626
gen 627
mp 543 621 628
intro 629
= 8 127
imp 631 89
all 632
imp 633 89
= 17 1
imp 634 635
imp 136 636
spec 229 5 548
spec 637 1 638
imp 207 136
imp 323 640
spec 297 5 548
spec 641 1 642
mp 276 643 548
mp 207 644 548
mp 123 639 645
spec 297 1 548
spec 296 5 647
mp 243 648 548
mp 278 649 548
mp 219 646 650
mp 119 548 651
intro 652
refl 5
law 654
subst 500 5 0 548 655
subst 119 0 5 656 548
intro 657
= 48 17
imp 659 89
all 660
imp 661 89
spec 271 5 548
subst 495 1 0 548 548
mp 662 663 664
mp 277 658 665
subst 246 1 5 666 610
mp 119 548 667
intro 668
mp 207 653 669
intro 670
dne 671
mp 119 548 672
intro 673
subst 246 1 0 548 610
subst 635 0 1 675 548
intro 676
spec 271 1 548
subst 243 5 0 548 548
mp 270 678 679
mp 206 677 680
mp 119 548 681
intro 682
mp 278 674 683
intro 684
dne 685
intro 686
intro 687
gen 688
gen 689
mp 537 630 690
intro 691
imp 302 532
all 693
all 694
= 7 6
imp 696 89
all 697
imp 698 89
= 7 183
imp 700 89
all 701
imp 702 89
imp 703 532
spec 694 208 548
spec 704 1 705
spec 107 208 548
mp 699 706 707
gen 708
intro 709
all 704
imp 694 711
all 712
= 7 0
imp 714 89
all 715
imp 716 89
imp 717 532
all 718
ind 694
spec 196 1 548
= 184 0
imp 722 89
all 723
imp 724 89
imp 112 201
imp 725 726
= 465 17
imp 728 89
all 729
imp 730 89
= 465 5
imp 732 89
all 733
imp 734 89
imp 123 735
imp 731 736
all 737
spec 140 208 548
spec 738 0 739
spec 727 1 740
mp 717 741 548
spec 112 1 548
mp 112 742 743
mp 195 721 744
intro 745
dne 746
intro 747
gen 748
mp 719 720 749
spec 313 1 548
imp 598 239
imp 287 752
spec 225 51 548
spec 753 1 754
= 0 1
imp 756 89
imp 757 287
imp 112 758
spec 225 0 548
spec 759 1 760
mp 112 761 743
refl 0
law 763
subst 206 0 1 548 764
mp 206 548 765
intro 766
mp 757 762 767
mp 287 755 768
refl 51
law 770
subst 244 51 1 548 771
mp 244 548 772
intro 773
mp 598 769 774
mp 239 751 775
mp 253 776 548
imp 554 89
imp 778 89
all 779
imp 780 89
= 7 127
imp 782 89
all 783
imp 784 89
imp 785 532
spec 786 1 548
mp 302 787 548
mp 239 601 548
mp 597 789 611
intro 790
mp 245 788 791
= 59 142
imp 793 89
all 794
imp 795 89
imp 796 89
imp 252 797
imp 798 89
imp 799 89
all 800
imp 801 89
spec 800 1 548
= 70 127
imp 804 89
all 805
imp 806 89
imp 323 276
imp 807 808
spec 327 1 548
spec 326 5 810
spec 809 17 811
mp 243 812 548
mp 807 813 548
mp 495 567 814
intro 815
mp 778 803 816
intro 817
intro 818
mp 243 819 564
intro 820
mp 252 821 572
intro 822
mp 528 823 548
mp 802 548 824
intro 825
gen 826
mp 530 792 827
intro 828
dne 829
intro 830
mp 302 548 548
intro 832
intro 833
mp 304 548 834
intro 835
dne 836
mp 302 831 837
intro 838
mp 304 548 604
intro 840
dne 841
mp 239 839 842
intro 843
mp 305 548 548
intro 845
intro 846
mp 307 548 847
intro 848
dne 849
mp 305 844 850
intro 851
mp 307 548 561
intro 853
dne 854
mp 243 852 855
intro 856
mp 308 857 548
mp 781 548 858
intro 859
gen 860
mp 310 777 861
intro 862
dne 863
mp 531 548 864
intro 865
imp 92 89
imp 252 867
imp 868 89
spec 529 1 548
spec 92 1 548
mp 92 567 871
intro 872
mp 869 870 873
intro 874
mp 531 548 875
intro 876
mp 253 866 877
intro 878
dne 879
mp 531 548 880
intro 881
* 234 1
= 883 5
imp 884 89
all 885
imp 886 89
imp 887 89
imp 526 888
imp 889 89
spec 529 234 548
mp 526 548 548
spec 102 234 548
subst 887 0 1 675 893
mp 887 892 894
intro 895
mp 890 891 896
intro 897
mp 531 548 898
intro 899
mp 207 882 900
intro 901
dne 902
intro 903
intro 904
= 7 142
imp 906 89
all 907
imp 908 89
imp 909 532
spec 910 1 548
= 25 127
imp 912 89
all 913
imp 914 89
= 184 127
imp 916 89
all 917
imp 918 89
imp 136 201
imp 919 920
spec 738 5 739
spec 921 17 922
mp 302 923 548
= 184 379
imp 925 89
all 926
imp 927 89
= 465 6
imp 929 89
all 930
imp 931 89
imp 932 136
spec 232 5 548
spec 933 17 934
mp 928 935 548
mp 915 924 936
mp 785 911 937
intro 938
gen 939
mp 694 905 940
intro 941
gen 942
intro 943
gen 944
mp 713 750 945
mp 695 710 946
mp 533 692 947
intro 948
= 8 51
imp 950 89
all 951
imp 952 89
imp 519 89
imp 953 954
imp 239 955
all 956
s 234
+ 958 1
* 234 234
= 959 960
imp 961 89
all 962
imp 963 89
= 959 353
imp 965 89
all 966
imp 967 89
imp 219 954
imp 239 969
all 970
imp 971 526
imp 968 972
imp 515 973
spec 510 234 548
spec 974 51 975
+ 234 0
= 977 234
spec 513 0 548
= 977 1
+ 51 51
= 1 981
= 981 1
+ 51 0
s 984
= 985 208
add0 51
law 987
refl 985
law 989
subst 986 984 51 988 990
addS 51 0
law 992
subst 983 985 234 991 993
refl 981
law 995
subst 982 981 234 994 996
refl 234
law 998
subst 520 234 981 997 999
+ 981 0
add0 981
law 1002
+ 1 0
= 977 1004
refl 977
law 1006
subst 1005 234 981 997 1007
subst 980 1001 981 1003 1008
subst 980 981 234 1000 1009
mp 978 979 1010
intro 1011
mp 515 976 1012
+ 958 51
= 1014 960
spec 962 51 548
= 1014 1
+ 51 981
+ 51 1018
= 1 960
= 960 1
* 981 981
= 1022 1
+ 981 981
+ 981 1
+ 51 283
= 1025 1026
+ 51 5
+ 1028 1
+ 51 8
= 1029 1030
all 1031
spec 23 51 548
spec 1032 51 1033
spec 1027 981 1034
* 51 981
+ 1036 1036
= 1037 1
+ 981 1036
= 1039 1025
= 1036 1
+ 335 335
= 1042 1
+ 51 335
= 1044 283
spec 56 51 548
refl 1044
law 1047
subst 1045 335 51 1046 1048
+ 1 335
= 1042 1050
refl 1042
law 1052
subst 1051 335 51 1046 1053
subst 1043 1044 981 1049 1054
* 51 283
+ 335 55
= 1056 1057
* 51 8
* 51 5
+ 1060 55
= 1059 1061
all 1062
spec 74 51 548
spec 1063 51 1064
spec 1058 51 1065
subst 1041 1042 981 1055 1066
refl 1039
law 1068
subst 1040 1036 981 1067 1069
+ 1 1036
= 1037 1071
refl 1037
law 1073
subst 1072 1036 981 1067 1074
subst 1038 1039 1024 1070 1075
* 981 1
+ 55 55
= 1077 1078
* 1028 1
+ 55 59
= 1080 1081
all 1082
spec 80 51 548
spec 1083 51 1084
spec 1079 981 1085
subst 1023 1037 1024 1076 1086
subst 1023 1024 1019 1035 1087
* 981 234
= 1089 1077
refl 1089
law 1091
subst 1090 234 981 997 1092
* 1 234
= 960 1094
refl 960
law 1096
subst 1095 234 981 997 1097
subst 1021 1089 1022 1093 1098
subst 1021 1022 1019 1088 1099
subst 1020 960 1019 1100 1097
+ 1018 51
= 1102 1
+ 981 51
+ 51 1104
= 1105 283
spec 1027 51 1034
refl 1105
law 1108
subst 1106 1104 1018 1107 1109
+ 1018 1
+ 51 1025
= 1111 1112
spec 1032 981 1033
spec 1113 51 1114
subst 1103 1105 1019 1110 1115
+ 1 51
= 1014 1117
= 958 1
s 981
= 1 1104
= 1104 1
s 1001
= 1123 208
refl 1123
law 1125
subst 1124 1001 981 1003 1126
addS 981 0
law 1128
subst 1122 1123 1120 1127 1129
refl 1104
law 1131
subst 1121 1104 1120 1130 1132
= 958 208
refl 958
law 1135
subst 1134 234 981 997 1136
subst 1119 1120 1104 1133 1137
subst 1119 1104 1018 1107 1138
refl 1014
law 1140
subst 1118 958 1018 1139 1141
subst 1017 1102 1019 1116 1142
subst 1017 1019 960 1101 1143
mp 1015 1016 1144
intro 1145
mp 964 1013 1146
= 235 51
imp 1148 89
all 1149
imp 1150 89
spec 196 51 548
imp 123 239
imp 413 1153
all 1154
spec 140 234 548
spec 1155 1 1156
spec 1154 51 1157
mp 239 1158 548
mp 953 1159 548
mp 1151 1152 1160
intro 1161
intro 1162
intro 1163
gen 1164
mp 957 1147 1165
mp 526 949 1166
intro 1167
= 359 142
imp 1169 89
all 1170
imp 1171 89
= 420 353
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1172 1177
imp 1178 89
imp 1179 123
all 1180
imp 1181 496
imp 239 1182
all 1183
imp 1184 89
imp 413 1185
imp 1186 89
imp 506 1187
imp 1187 506
imp 1189 89
imp 1188 1190
spec 490 5 548
mp 1189 548 548
intro 1193
intro 1194
mp 1191 1192 1195
intro 1196
dne 1197
mp 413 548 548
imp 634 797
imp 239 1200
spec 1201 1 548
mp 239 1202 548
imp 735 89
imp 1204 634
spec 348 5 548
spec 1205 1 1206
imp 1179 89
all 1208
spec 401 17 548
= 420 142
imp 1211 89
all 1212
imp 1213 89
spec 196 127 548
* 379 379
+ 1216 1
= 1217 142
imp 1218 89
all 1219
imp 1220 89
= 420 1216
imp 1222 89
all 1223
imp 1224 89
v n5
s 1226
+ 1227 1
* 419 419
= 1228 1229
imp 1230 89
all 1231
imp 1232 89
+ 1229 1
= 1234 5
imp 1235 89
all 1236
imp 1237 89
= 1228 5
imp 1239 89
all 1240
imp 1241 89
imp 1238 1242
imp 1233 1243
v n6
s 1245
+ 1246 1
= 1247 17
imp 1248 89
all 1249
imp 1250 89
= 1247 5
imp 1252 89
all 1253
imp 1254 89
imp 123 1255
imp 1251 1256
all 1257
* 183 183
spec 140 379 548
spec 1258 1259 1260
spec 1244 127 1261
mp 1225 1262 548
= 1217 350
imp 1264 89
all 1265
imp 1266 89
= 1234 455
imp 1268 89
all 1269
imp 1270 89
= 456 5
imp 1272 89
all 1273
imp 1274 89
imp 1275 1238
imp 1271 1276
* 1227 1227
+ 1278 1
= 1279 17
imp 1280 89
all 1281
imp 1282 89
= 1279 5
imp 1284 89
all 1285
imp 1286 89
imp 123 1287
imp 1283 1288
all 1289
* 1 1
spec 140 1259 548
spec 1290 1291 1292
spec 1277 127 1293
= 420 17
imp 1295 89
all 1296
imp 1297 89
= 420 5
imp 1299 89
all 1300
imp 1301 89
= 1234 69
imp 1303 89
all 1304
imp 1305 89
imp 1302 1306
imp 1298 1307
= 1228 127
imp 1309 89
all 1310
imp 1311 89
* 1227 17
+ 1313 1
= 1314 163
imp 1315 89
all 1316
imp 1317 89
imp 123 1318
imp 1312 1319
all 1320
= 1247 127
imp 1322 89
all 1323
imp 1324 89
* 1246 17
+ 1326 1
= 1327 163
imp 1328 89
all 1329
imp 1330 89
imp 123 1331
imp 1325 1332
all 1333
all 1334
spec 172 183 548
spec 1335 1 1336
spec 1321 183 1337
spec 1308 1 1338
imp 136 1302
imp 424 1340
= 1228 17
imp 1342 89
all 1343
imp 1344 89
imp 123 1242
imp 1345 1346
all 1347
spec 140 183 548
spec 1348 5 1349
spec 1341 1 1350
mp 731 1351 548
= 359 1226
imp 1353 89
all 1354
imp 1355 89
= 1228 353
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 1356 1361
imp 1362 89
imp 1363 136
spec 1364 1 548
mp 1179 1365 548
mp 123 1352 1366
mp 735 1339 1367
mp 735 1368 1367
mp 1267 1294 1369
mp 1172 548 548
intro 1371
intro 1372
mp 1178 548 1373
intro 1374
dne 1375
mp 1172 1370 1376
mp 1221 1263 1377
mp 1214 1215 1378
mp 89 548 1379
intro 1380
gen 1381
mp 1209 1210 1382
intro 1383
dne 1384
intro 1385
mp 346 1207 1386
mp 219 1203 1387
mp 495 1388 548
intro 1389
intro 1390
intro 1391
gen 1392
mp 1184 1199 1393
intro 1394
mp 1187 1198 1395
intro 1396
intro 1397
intro 1398
gen 1399
gen 1400
mp 511 1168 1401
intro 1402
mp 239 548 607
imp 472 89
all 1405
spec 401 5 548
= 235 127
imp 1408 89
all 1409
imp 1410 89
= 1 127
imp 245 1412
imp 796 1413
all 1414
imp 1415 89
imp 1411 1416
imp 1417 89
imp 735 253
imp 1411 1419
imp 323 1420
spec 417 5 548
spec 1421 17 1422
mp 807 1423 548
mp 413 1424 548
= 465 183
imp 1426 89
all 1427
imp 1428 89
imp 201 735
imp 1429 1430
imp 123 1302
imp 1298 1432
all 1433
spec 140 6 548
spec 1434 208 1435
spec 1431 17 1436
imp 136 932
spec 190 5 548
spec 1438 1 1439
imp 1179 136
spec 1441 1 548
mp 472 1442 548
mp 123 1440 1443
mp 188 1437 1444
imp 1179 909
spec 453 17 548
mp 1411 548 548
intro 1448
intro 1449
mp 1417 548 1450
intro 1451
dne 1452
mp 1411 1447 1453
spec 1446 1 1454
mp 472 1455 548
mp 785 1445 1456
mp 919 1425 1457
mp 1418 1458 548
mp 89 548 1459
intro 1460
gen 1461
mp 1406 1407 1462
intro 1463
dne 1464
intro 1465
intro 1466
intro 1467
gen 1468
mp 482 1404 1469
intro 1470
intro 1471
mp 486 548 1472
mp 239 751 548
mp 253 1474 548
imp 1363 123
all 1476
imp 1477 797
imp 239 1478
spec 1479 1 548
= 17 0
imp 1481 89
spec 281 1 548
spec 280 17 1483
= 64 17
spec 493 5 548
* 5 17
= 1487 1
= 1 69
* 1 17
= 70 1490
spec 66 5 548
spec 1491 1 1492
refl 59
law 1494
subst 1489 59 64 1493 1495
subst 1488 59 17 548 1496
mp 1485 1486 1497
intro 1498
mp 495 1484 1499
= 0 17
= 283 127
imp 1502 89
all 1503
imp 1504 89
imp 287 757
spec 204 0 548
spec 1506 17 1507
= 283 234
imp 1509 89
all 1510
imp 1511 89
imp 239 287
imp 1512 1513
imp 123 287
imp 428 1515
all 1516
spec 140 51 548
spec 1517 234 1518
spec 1514 17 1519
spec 117 51 548
mp 1512 1520 1521
mp 1411 1522 548
mp 1505 1508 1523
refl 17
law 1525
subst 1412 17 0 548 1526
mp 1501 1524 1527
intro 1528
mp 1482 1500 1529
mp 206 1530 765
intro 1531
mp 757 762 1532
mp 287 755 1533
= 5 17
imp 635 89
imp 735 1536
spec 204 5 548
spec 1537 17 1538
mp 919 1539 548
= 70 17
spec 53 5 548
subst 1541 51 1 611 1542
subst 1489 59 5 1543 1495
subst 635 59 17 548 1544
mp 1535 1540 1545
intro 1546
mp 244 1547 772
intro 1548
mp 598 1534 1549
mp 239 1480 1550
= 456 142
imp 1552 89
all 1553
imp 1554 89
* 127 127
+ 1556 1
= 1557 1226
imp 1558 89
all 1559
imp 1560 89
imp 1561 1364
= 456 1245
imp 1563 89
all 1564
imp 1565 89
= 359 1245
imp 1567 89
all 1568
imp 1569 89
= 1247 353
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
imp 1570 1575
imp 1576 89
imp 1577 123
imp 1566 1578
all 1579
spec 476 127 548
spec 1580 5 1581
spec 1562 1 1582
* 127 17
+ 1584 1
= 1585 142
imp 1586 89
all 1587
imp 1588 89
= 456 1584
imp 1590 89
all 1591
imp 1592 89
* 142 127
= 1557 1594
imp 1595 89
all 1596
imp 1597 89
+ 1594 1
= 1599 5
imp 1600 89
all 1601
imp 1602 89
= 1557 5
imp 1604 89
all 1605
imp 1606 89
imp 1603 1607
imp 1598 1608
* 142 142
+ 1610 1
= 1611 17
imp 1612 89
all 1613
imp 1614 89
= 1611 5
imp 1616 89
all 1617
imp 1618 89
imp 123 1619
imp 1615 1620
all 1621
spec 140 350 548
spec 1622 69 1623
spec 1609 127 1624
= 25 17
imp 1626 89
all 1627
imp 1628 89
= 128 142
imp 1630 89
all 1631
imp 1632 89
* 142 5
= 1557 1634
imp 1635 89
all 1636
imp 1637 89
imp 136 1638
imp 1633 1639
= 143 1226
imp 1641 89
all 1642
imp 1643 89
* 1226 5
= 162 1645
imp 1646 89
all 1647
imp 1648 89
imp 123 1649
imp 1644 1650
all 1651
+ 1226 1
= 1653 127
imp 1654 89
all 1655
imp 1656 89
* 1226 17
+ 1658 1
= 1659 163
imp 1660 89
all 1661
imp 1662 89
imp 123 1663
imp 1657 1664
all 1665
all 1666
spec 172 5 548
spec 1667 17 1668
spec 1652 5 1669
spec 1640 5 1670
imp 132 89
= 143 5
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
= 8 142
imp 1678 89
all 1679
imp 1680 89
imp 1677 1681
spec 221 17 548
spec 1682 5 1683
mp 1672 1684 548
mp 915 1671 1685
spec 107 5 548
mp 1629 1686 1687
mp 1593 1625 1688
= 69 127
= 1584 1
imp 1691 1603
spec 125 69 548
spec 1692 127 1693
mp 1690 1694 548
mp 1589 1689 1695
mp 1555 1583 1696
mp 1179 1697 548
intro 1698
gen 1699
mp 1181 1551 1700
mp 495 1701 1499
mp 89 548 1702
intro 1703
all 1441
spec 1479 5 548
mp 413 1706 548
= 1557 142
imp 1708 89
all 1709
imp 1710 89
= 1611 1226
imp 1712 89
all 1713
imp 1714 89
imp 1363 1676
imp 1715 1716
spec 1580 17 1581
spec 1717 1 1718
= 1557 1584
imp 1720 89
all 1721
imp 1722 89
= 1611 1594
imp 1724 89
all 1725
imp 1726 89
imp 1603 1619
imp 1727 1728
* 1226 1226
+ 1730 1
= 1731 17
imp 1732 89
all 1733
imp 1734 89
= 1731 5
imp 1736 89
all 1737
imp 1738 89
imp 123 1739
imp 1735 1740
all 1741
spec 140 455 548
spec 1742 69 1743
spec 1729 127 1744
= 128 127
imp 1746 89
all 1747
imp 1748 89
= 143 142
imp 1750 89
all 1751
imp 1752 89
= 1611 1634
imp 1754 89
all 1755
imp 1756 89
imp 1676 1757
imp 1753 1758
= 1653 1226
imp 1760 89
all 1761
imp 1762 89
= 1659 1645
imp 1764 89
all 1765
imp 1766 89
imp 123 1767
imp 1763 1768
all 1769
+ 1245 1
= 1771 127
imp 1772 89
all 1773
imp 1774 89
* 1245 17
+ 1776 1
= 1777 163
imp 1778 89
all 1779
imp 1780 89
imp 123 1781
imp 1775 1782
all 1783
all 1784
spec 172 17 548
spec 1785 17 1786
spec 1770 17 1787
spec 1759 5 1788
spec 107 17 548
mp 1749 1789 1790
mp 132 1791 548
mp 1723 1745 1792
mp 1589 1793 1695
mp 1711 1719 1794
mp 1179 1795 548
intro 1796
gen 1797
mp 1705 1707 1798
mp 807 1799 548
mp 89 548 1800
intro 1801
mp 215 1704 1802
intro 1803
dne 1804
mp 89 548 1805
intro 1806
gen 1807
mp 242 548 1808
intro 1809
dne 1810
intro 1811
mp 302 1812 837
intro 1813
mp 239 1814 842
intro 1815
mp 305 1816 850
intro 1817
mp 243 1818 855
intro 1819
mp 308 1820 548
mp 89 548 1821
intro 1822
gen 1823
mp 310 1475 1824
intro 1825
dne 1826
intro 1827
dne 1828
intro 1829
mp 482 548 548
intro 1831
intro 1832
mp 484 548 1833
intro 1834
dne 1835
mp 482 1830 1836
intro 1837
mp 484 548 604
intro 1839
dne 1840
mp 239 1838 1841
intro 1842
mp 485 1843 548
intro 1844
mp 487 1473 1845
intro 1846
gen 1847
mp 491 1403 1848
intro 1849
spec 348 1 548
spec 347 5 1851
= 465 127
imp 1853 89
all 1854
imp 1855 89
spec 196 17 548
+ 353 1
= 1858 127
imp 1859 89
all 1860
imp 1861 89
= 420 1259
imp 1863 89
all 1864
imp 1865 89
+ 1259 1
= 1867 5
imp 1868 89
all 1869
imp 1870 89
imp 1871 1302
imp 1866 1872
* 208 208
spec 1348 1874 1349
spec 1873 17 1875
mp 469 548 548
intro 1877
intro 1878
mp 471 548 1879
intro 1880
dne 1881
mp 469 1876 1882
= 1858 455
imp 1884 89
all 1885
imp 1886 89
= 1867 1556
imp 1888 89
all 1889
imp 1890 89
imp 1607 1871
imp 1891 1892
= 1217 17
imp 1894 89
all 1895
imp 1896 89
= 1217 5
imp 1898 89
all 1899
imp 1900 89
imp 123 1901
imp 1897 1902
all 1903
spec 140 1874 548
spec 1904 350 1905
spec 1893 17 1906
= 1867 163
imp 1908 89
all 1909
imp 1910 89
imp 201 1911
imp 919 1912
= 465 142
imp 1914 89
all 1915
imp 1916 89
* 379 17
+ 1918 1
= 1919 1634
imp 1920 89
all 1921
imp 1922 89
imp 123 1923
imp 1917 1924
all 1925
* 419 17
+ 1927 1
= 1928 163
imp 1929 89
all 1930
imp 1931 89
imp 123 1932
imp 424 1933
all 1934
all 1935
spec 172 208 548
spec 1936 5 1937
spec 1926 208 1938
spec 1913 5 1939
mp 302 1940 548
mp 302 1941 548
mp 1887 1907 1942
mp 460 1943 548
mp 1862 1883 1944
mp 1856 1857 1945
intro 1946
mp 303 1852 1947
intro 1948
intro 1949
gen 1950
gen 1951
gen 1952
mp 477 1850 1953
intro 1954
imp 472 785
imp 1411 1956
spec 450 5 548
spec 1957 1 1958
mp 413 1959 548
mp 378 1960 548
intro 1961
gen 1962
intro 1963
gen 1964
mp 454 1955 1965
intro 1966
imp 136 89
imp 1968 785
spec 344 5 548
spec 1969 1 1970
= 184 17
imp 1972 89
all 1973
imp 1974 89
spec 196 5 548
= 456 17
imp 1977 89
all 1978
imp 1979 89
= 184 455
imp 1981 89
all 1982
imp 1983 89
= 465 1556
imp 1985 89
all 1986
imp 1987 89
imp 1607 735
imp 1988 1989
spec 1434 350 1435
spec 1990 5 1991
spec 446 5 548
mp 413 1993 548
mp 1984 1992 1994
= 456 350
imp 1996 89
all 1997
imp 1998 89
= 1557 455
imp 2000 89
all 2001
imp 2002 89
imp 1275 1607
imp 2003 2004
spec 1622 1291 1623
spec 2005 5 2006
= 1557 69
imp 2008 89
all 2009
imp 2010 89
imp 136 2011
imp 132 2012
spec 1667 1 1668
spec 170 5 2014
spec 2013 1 2015
mp 123 2016 548
mp 123 2017 548
mp 1999 2007 2018
mp 371 548 548
intro 2020
intro 2021
mp 377 548 2022
intro 2023
dne 2024
mp 371 2019 2025
mp 1980 1995 2026
mp 1975 1976 2027
intro 2028
mp 215 1971 2029
intro 2030
intro 2031
gen 2032
gen 2033
mp 451 1967 2034
intro 2035
s 1060
+ 2037 1
= 2038 350
imp 2039 89
all 2040
imp 2041 89
= 7 2037
imp 2043 89
all 2044
imp 2045 89
* 51 17
s 2047
= 184 2048
imp 2049 89
all 2050
imp 2051 89
+ 2048 1
= 2053 5
imp 2054 89
all 2055
imp 2056 89
imp 2057 201
imp 2052 2058
s 55
spec 738 2060 739
spec 2059 1291 2061
= 208 2060
= 6 1
imp 2064 201
spec 125 208 548
spec 2065 2060 2066
= 1 2037
= 2037 1
spec 15 1 548
spec 14 51 2070
+ 5 51
= 1 2072
= 2072 1
s 1004
+ 5 0
s 2076
= 2077 208
add0 1
law 2079
refl 2075
law 2081
subst 2078 1004 1 2080 2082
addS 1 0
law 2084
subst 2074 2075 208 2083 2085
refl 1117
law 2087
subst 2073 1117 208 2086 2088
= 2037 208
spec 56 1 548
refl 2060
law 2092
subst 2090 55 1 2091 2093
subst 2069 208 1117 2089 2094
subst 2069 1117 283 2071 2095
subst 2068 2060 283 2096 2093
subst 2064 1117 283 2071 2089
subst 2064 283 2060 2097 2098
mp 2063 2067 2099
mp 2046 2062 2100
= 2053 455
imp 2102 89
all 2103
imp 2104 89
imp 1275 2057
imp 2105 2106
* 51 127
s 2108
+ 2109 1
= 2110 17
imp 2111 89
all 2112
imp 2113 89
= 2110 5
imp 2115 89
all 2116
imp 2117 89
imp 123 2118
imp 2114 2119
all 2120
spec 140 2060 548
spec 2121 1291 2122
spec 2107 1291 2123
= 2053 69
imp 2125 89
all 2126
imp 2127 89
imp 123 2128
imp 428 2129
imp 413 2130
= 2053 163
imp 2132 89
all 2133
imp 2134 89
imp 123 2135
imp 428 2136
imp 1411 2137
all 2138
all 2139
spec 440 51 548
spec 2140 1 2141
spec 2139 1 2142
spec 2131 1 2143
mp 239 2144 548
spec 1514 1 1519
mp 1512 2146 1521
mp 239 2147 548
mp 287 2145 2148
spec 107 1 548
mp 107 2149 2150
mp 2042 2124 2151
= 1291 1291
= 350 1
imp 2154 1275
spec 125 1291 548
spec 2155 1291 2156
refl 1291
law 2158
mp 2153 2157 2159
mp 363 2152 2160
mp 2042 2101 2161
intro 2162
gen 2163
mp 447 2036 2164
intro 2165
= 430 1927
imp 2167 89
all 2168
imp 2169 89
* 1226 127
s 2171
+ 2172 1
* 1227 127
= 2173 2174
imp 2175 89
all 2176
imp 2177 89
+ 2174 1
= 2179 5
imp 2180 89
all 2181
imp 2182 89
= 2173 5
imp 2184 89
all 2185
imp 2186 89
imp 2183 2187
imp 2178 2188
* 1245 142
s 2190
+ 2191 1
= 2192 17
imp 2193 89
all 2194
imp 2195 89
= 2192 5
imp 2197 89
all 2198
imp 2199 89
imp 123 2200
imp 2196 2201
all 2202
* 379 5
s 163
spec 140 2205 548
spec 2203 2204 2206
spec 2189 70 2207
+ 161 51
+ 2209 1
= 2210 1927
imp 2211 89
all 2212
imp 2213 89
= 430 2209
imp 2215 89
all 2216
imp 2217 89
+ 2171 51
= 2173 2219
imp 2220 89
all 2221
imp 2222 89
+ 2219 1
= 2224 5
imp 2225 89
all 2226
imp 2227 89
imp 2228 2187
imp 2223 2229
+ 163 51
spec 2203 2231 2206
spec 2230 2204 2232
= 2205 2231
= 429 1
imp 2235 2187
spec 125 2205 548
spec 2236 2231 2237
* 5 127
+ 51 2239
= 1 2209
= 2209 1
+ 2239 51
* 17 142
+ 2244 1
+ 1 2244
= 2245 2246
spec 15 2239 548
spec 2247 51 2248
= 2209 1117
* 142 1
* 1 142
= 2251 2252
spec 66 127 548
spec 2253 5 2254
refl 2231
law 2256
subst 2250 163 2239 2255 2257
subst 2242 2243 2240 2249 2258
subst 2241 2231 2240 2259 2257
s 2239
+ 2244 51
= 1 2262
= 2262 1
+ 2239 0
s 2265
+ 2244 0
s 2267
= 2268 208
add0 2239
law 2270
refl 2266
law 2272
subst 2269 2265 2239 2271 2273
addS 2239 0
law 2275
subst 2264 2266 2261 2274 2276
refl 2243
law 2278
subst 2263 2243 2261 2277 2279
= 429 208
refl 2205
law 2282
subst 2281 163 2239 2255 2283
subst 2235 2261 2243 2280 2284
subst 2235 2243 2240 2249 2285
subst 2235 2240 2231 2260 2286
mp 2234 2238 2287
mp 2218 2233 2288
+ 161 17
+ 2290 1
= 2291 1927
imp 2292 89
all 2293
imp 2294 89
= 2210 2290
imp 2296 89
all 2297
imp 2298 89
+ 2171 127
= 2224 2300
imp 2301 89
all 2302
imp 2303 89
+ 2300 1
= 2305 5
imp 2306 89
all 2307
imp 2308 89
imp 2309 2228
imp 2304 2310
+ 2190 51
+ 2312 1
= 2313 17
imp 2314 89
all 2315
imp 2316 89
= 2313 5
imp 2318 89
all 2319
imp 2320 89
imp 123 2321
imp 2317 2322
all 2323
+ 163 5
spec 140 2231 548
spec 2324 2325 2326
spec 2311 2204 2327
= 162 161
imp 2329 89
all 2330
imp 2331 89
+ 2171 1
= 2333 2171
imp 2334 89
all 2335
imp 2336 89
+ 2171 5
= 2224 2338
imp 2339 89
all 2340
imp 2341 89
imp 287 2342
imp 2337 2343
+ 2190 1
= 2345 2190
imp 2346 89
all 2347
imp 2348 89
+ 2190 17
+ 2350 1
+ 2190 5
= 2351 2352
imp 2353 89
all 2354
imp 2355 89
imp 123 2356
imp 2349 2357
all 2358
v n7
* 2360 1226
+ 2361 1
= 2362 127
imp 2363 89
all 2364
imp 2365 89
+ 2361 17
+ 2367 1
= 2368 150
imp 2369 89
all 2370
imp 2371 89
imp 123 2372
imp 2366 2373
all 2374
all 2375
spec 159 163 548
spec 2376 163 2377
spec 2359 51 2378
spec 2344 5 2379
spec 107 163 548
mp 2332 2380 2381
mp 428 2382 548
mp 2299 2328 2383
= 2325 2204
= 2290 1
imp 2386 2309
spec 125 2325 548
spec 2387 2204 2388
+ 5 2239
= 1 1927
= 1927 1
+ 51 127
* 2393 5
+ 51 142
* 2395 17
= 2396 1
+ 1060 163
+ 2047 161
= 2399 1
+ 5 163
+ 17 161
= 2402 25
refl 2401
law 2404
subst 2403 163 2239 2255 2405
+ 1 161
= 2399 2407
spec 56 5 548
refl 2398
law 2410
subst 2408 1060 5 2409 2411
subst 2400 2401 2390 2406 2412
* 2395 1
+ 55 2251
= 2414 2415
spec 1083 127 1084
spec 2416 5 2417
subst 2397 2398 2390 2413 2418
= 1927 1490
= 419 1
+ 127 51
+ 1 142
= 143 2423
spec 15 127 548
spec 2424 51 2425
+ 142 51
= 1 2427
= 2427 1
+ 127 0
s 2430
+ 142 0
s 2432
= 2433 208
add0 127
law 2435
refl 2431
law 2437
subst 2434 2430 127 2436 2438
addS 127 0
law 2440
subst 2429 2431 379 2439 2441
refl 2422
law 2443
subst 2428 2422 379 2442 2444
subst 2421 2422 2393 2426 2445
refl 2204
law 2447
subst 2420 379 2393 2446 2448
subst 2392 2394 2390 2419 2449
subst 2391 2204 2390 2450 2448
+ 2239 5
spec 2247 5 2248
= 2290 42
refl 2325
law 2455
subst 2454 163 2239 2255 2456
subst 2386 2452 2390 2453 2457
subst 2386 2390 2204 2451 2458
mp 2385 2389 2459
mp 2295 2384 2460
mp 2214 2289 2461
mp 2170 2208 2462
= 1228 142
imp 2464 89
all 2465
imp 2466 89
= 2179 1634
imp 2468 89
all 2469
imp 2470 89
imp 136 2471
imp 2467 2472
= 1247 1226
imp 2474 89
all 2475
imp 2476 89
= 1327 1645
imp 2478 89
all 2479
imp 2480 89
imp 123 2481
imp 2477 2482
all 2483
s 2360
+ 2485 1
= 2486 127
imp 2487 89
all 2488
imp 2489 89
* 2485 17
+ 2491 1
= 2492 163
imp 2493 89
all 2494
imp 2495 89
imp 123 2496
imp 2490 2497
all 2498
all 2499
spec 172 379 548
spec 2500 17 2501
spec 2484 5 2502
spec 2473 1 2503
mp 424 2504 548
mp 123 2505 548
mp 1932 2463 2506
intro 2507
intro 2508
intro 2509
gen 2510
gen 2511
gen 2512
gen 2513
mp 441 2166 2514
intro 2515
= 17 51
imp 2517 89
imp 1536 253
imp 2518 2519
imp 323 2520
spec 408 5 548
spec 2521 1 2522
mp 276 2523 548
= 51 5
spec 599 5 600
mp 413 2526 548
subst 500 5 51 548 655
mp 2525 2527 2528
intro 2529
mp 404 2524 2530
spec 1537 1 1538
mp 201 2532 548
mp 202 2531 2533
intro 2534
intro 2535
intro 2536
gen 2537
gen 2538
mp 418 2516 2539
intro 2540
mp 249 548 548
intro 2542
intro 2543
mp 251 548 2544
intro 2545
dne 2546
spec 248 5 2547
mp 276 2548 548
mp 404 2549 548
mp 119 548 2550
intro 2551
intro 2552
intro 2553
intro 2554
gen 2555
gen 2556
mp 409 2541 2557
intro 2558
= 359 183
imp 2560 89
all 2561
imp 2562 89
s 183
+ 2564 1
= 2565 353
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
imp 2563 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 401 2575
all 2576
= 359 0
imp 2578 89
all 2579
imp 2580 89
= 283 353
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
imp 2581 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
ind 401
spec 2589 0 548
mp 342 2593 548
intro 2594
mp 2591 2592 2595
= 359 419
imp 2597 89
all 2598
imp 2599 89
s 419
+ 2601 1
= 2602 353
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 2600 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 472 2612
spec 397 5 548
spec 2613 1 2614
mp 378 2615 548
mp 395 548 2616
intro 2617
gen 2618
mp 400 548 2619
intro 2620
dne 2621
intro 2622
gen 2623
mp 2577 2596 2624
mp 402 2559 2625
intro 2626
= 1858 183
imp 2628 89
all 2629
imp 2630 89
s 6
* 2632 2632
= 2565 2633
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
imp 2631 2638
imp 2639 89
spec 393 208 548
* 2564 2564
= 7 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 1871 2647
imp 2648 89
= 8 1259
imp 2650 89
all 2651
imp 2652 89
= 353 1
imp 2653 2654
imp 1871 2655
spec 229 1874 548
spec 2656 6 2657
= 385 5
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
= 8 379
imp 2664 89
all 2665
imp 2666 89
imp 2663 2667
spec 348 6 548
spec 2668 1874 2669
mp 2570 2670 548
mp 2631 2658 2671
mp 375 548 548
intro 2673
intro 2674
mp 377 548 2675
intro 2676
dne 2677
mp 375 2672 2678
spec 366 208 548
subst 2649 1874 6 2679 2680
mp 2640 2641 2681
intro 2682
mp 395 548 2683
intro 2684
spec 393 1 548
= 25 183
imp 2687 89
all 2688
imp 2689 89
imp 136 1275
imp 460 2691
= 1557 17
imp 2693 89
all 2694
imp 2695 89
imp 123 1607
imp 2696 2697
all 2698
spec 140 1291 548
spec 2699 5 2700
spec 2692 6 2701
mp 371 2702 2025
spec 117 5 548
mp 2690 2703 2704
mp 2563 548 2705
mp 2569 2706 548
intro 2707
mp 2572 2686 2708
intro 2709
mp 395 548 2710
intro 2711
mp 2570 2685 2712
intro 2713
dne 2714
intro 2715
gen 2716
gen 2717
mp 398 2627 2718
intro 2719
spec 107 1291 548
mp 363 548 2721
spec 357 1 548
mp 357 2722 2723
intro 2724
gen 2725
mp 367 2720 2726
intro 2727
s 1291
+ 1 1
+ 2729 2730
= 2731 1874
spec 355 2730 548
+ 5 5
+ 351 2734
= 2735 1
+ 1 1291
+ 1 2737
+ 51 2738
= 1 353
* 283 283
* 1028 1028
= 2742 1
+ 283 2737
spec 1032 1 1033
spec 1031 2737 2745
* 1 283
+ 1056 2747
* 51 1028
* 5 1028
+ 2749 2750
= 2751 1
+ 283 2747
+ 1028 2750
= 2754 1029
= 2750 1
+ 52 1291
* 5 51
+ 2758 350
+ 1 350
= 2759 2760
spec 53 1 548
refl 2757
law 2763
subst 2761 52 1 2762 2764
* 5 283
+ 2758 59
= 2766 2767
spec 74 1 548
spec 73 51 2769
spec 2768 1 2770
subst 2756 2757 2737 2765 2771
refl 2753
law 2773
subst 2755 2747 2737 2772 2774
+ 1 2750
= 2751 2776
= 2749 1
+ 335 1060
= 2779 1
+ 51 55
+ 51 1060
= 2782 283
refl 2781
law 2784
subst 2783 55 1 2091 2785
+ 1 1060
= 2779 2787
refl 1057
law 2789
subst 2788 335 51 1046 2790
subst 2780 2781 283 2786 2791
spec 1058 1 1065
subst 2778 1057 283 2792 2793
refl 2748
law 2795
subst 2777 1056 283 2794 2796
subst 2752 2753 2744 2775 2797
spec 1083 1 1084
spec 1082 283 2799
subst 2743 2748 2744 2798 2800
subst 2743 2744 2739 2746 2801
* 283 208
* 1028 6
= 2804 1080
refl 2803
law 2806
subst 2805 208 283 2098 2807
* 1 6
= 353 2809
refl 1874
law 2811
subst 2810 208 283 2098 2812
subst 2654 2803 2741 2808 2813
subst 2654 2741 2739 2802 2814
subst 2740 1874 2739 2815 2812
+ 51 1291
+ 2817 2730
+ 51 350
+ 2819 2734
= 2820 1
+ 1291 2730
+ 51 2822
+ 350 2734
+ 51 2824
= 2825 283
= 2824 1
+ 1291 1
+ 1 2828
+ 350 5
+ 5 2830
= 2831 8
= 359 2760
spec 15 1291 548
spec 2833 1 2834
refl 2829
law 2836
subst 2832 2828 2737 2835 2837
+ 350 8
+ 5 359
= 2839 2840
+ 455 8
+ 5 456
= 2842 2843
all 2844
spec 34 1291 548
spec 2845 1 2846
spec 2841 1 2847
subst 2827 2829 2738 2838 2848
refl 2823
law 2850
subst 2826 2822 2738 2849 2851
+ 2819 1
+ 51 359
= 2853 2854
spec 1032 1291 1033
spec 2855 2730 2856
subst 2821 2823 2739 2852 2857
+ 1 2734
= 2735 2859
= 351 1
+ 1291 51
spec 2833 51 2834
+ 350 51
= 1 2864
= 2864 1
+ 1291 0
s 2867
+ 350 0
s 2869
= 2870 208
add0 1291
law 2872
refl 2868
law 2874
subst 2871 2867 1291 2873 2875
addS 1291 0
law 2877
subst 2866 2868 2729 2876 2878
refl 2862
law 2880
subst 2865 2862 2729 2879 2881
subst 2861 2862 2817 2863 2882
refl 2731
law 2884
subst 2860 2729 2817 2883 2885
subst 2736 2818 2739 2858 2886
subst 2736 2739 1874 2816 2887
mp 2732 2733 2888
intro 2889
gen 2890
mp 358 2728 2891
intro 2892
imp 219 89
spec 344 1 548
spec 343 5 2895
mp 2894 2896 548
mp 201 548 2897
intro 2898
dne 2899
intro 2900
gen 2901
gen 2902
mp 349 2893 2903
intro 2904
spec 225 1 548
spec 224 5 2906
imp 1968 634
spec 221 5 548
spec 2908 1 2909
mp 215 2910 548
mp 219 2907 2911
imp 635 136
spec 125 5 548
spec 2913 1 2914
subst 246 1 5 548 610
mp 119 2915 2916
mp 123 548 2917
intro 2918
mp 254 2912 2919
intro 2920
gen 2921
gen 2922
mp 345 2905 2923
intro 2924
+ 329 0
= 2926 0
spec 332 0 548
= 2926 1
+ 0 0
add0 0
law 2931
= 2926 1004
mul0 0
law 2934
refl 2926
law 2936
subst 2933 329 0 2935 2937
subst 2929 2930 0 2932 2938
mp 2927 2928 2939
intro 2940
mp 334 548 2941
= 984 335
spec 337 0 548
= 984 1
= 1 335
refl 335
law 2947
subst 2946 335 51 1046 2948
subst 2945 51 335 2949 988
mp 2943 2944 2950
intro 2951
mp 339 2942 2952
intro 2953
mp 342 2925 2954
intro 2955
= 2251 17
imp 2957 89
all 2958
imp 2959 89
* 1226 1
= 2961 127
imp 2962 89
all 2963
imp 2964 89
* 142 59
= 2966 17
spec 2963 59 548
* 1226 69
= 2969 1
* 1634 1
* 1658 5
= 2972 1
= 2972 64
refl 2971
law 2975
subst 2974 1634 127 548 2976
subst 2973 315 17 548 2977
= 1 2972
* 1658 1
* 1226 70
= 2980 2981
* 1245 5
* 2983 1
* 1245 59
= 2984 2985
all 2986
spec 86 142 548
spec 2987 5 2988
spec 2982 1 2989
subst 2979 2971 2966 2990 2976
subst 2970 2971 17 2978 2991
mp 2967 2968 2992
intro 2993
mp 2965 548 2994
intro 2995
gen 2996
mp 318 548 2997
intro 2998
dne 2999
mp 2960 548 3000
intro 3001
gen 3002
mp 318 548 3003
intro 3004
dne 3005
intro 3006
intro 3007
gen 3008
gen 3009
gen 3010
mp 328 2956 3011
intro 3012
spec 265 1 548
mp 239 3014 548
mp 253 3015 548
imp 785 89
imp 239 3017
imp 3018 89
imp 3019 89
imp 495 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
spec 3023 1 548
spec 280 5 1483
mp 243 3027 548
= 0 5
spec 1506 5 1507
spec 1514 5 1519
mp 1512 3031 1521
mp 413 3032 548
mp 428 3030 3033
mp 3029 3034 656
intro 3035
mp 278 3028 3036
mp 206 3037 765
intro 3038
mp 757 762 3039
mp 287 755 3040
mp 598 3041 774
mp 239 548 3042
mp 278 649 3036
mp 219 2907 3044
mp 254 3045 548
mp 302 3043 3046
intro 3047
mp 305 559 3048
intro 3049
mp 308 3026 3050
intro 3051
intro 3052
mp 254 548 548
intro 3054
intro 3055
mp 256 548 3056
intro 3057
dne 3058
mp 254 3053 3059
intro 3060
mp 245 548 548
intro 3062
intro 3063
mp 256 548 3064
intro 3065
dne 3066
mp 245 3061 3067
intro 3068
mp 257 548 548
intro 3070
intro 3071
mp 259 548 3072
intro 3073
dne 3074
mp 257 3069 3075
intro 3076
mp 259 548 561
intro 3078
dne 3079
mp 243 3077 3080
intro 3081
mp 260 3082 548
mp 3025 548 3083
intro 3084
gen 3085
mp 262 3016 3086
intro 3087
dne 3088
intro 3089
intro 3090
gen 3091
mp 314 3013 3092
intro 3093
+ 163 1
= 3095 17
imp 3096 89
all 3097
imp 3098 89
= 128 163
imp 3100 89
all 3101
imp 3102 89
= 143 161
imp 3104 89
all 3105
imp 3106 89
= 162 5
imp 3108 89
all 3109
imp 3110 89
imp 3111 1676
imp 3107 3112
= 1653 17
imp 3114 89
all 3115
imp 3116 89
= 1653 5
imp 3118 89
all 3119
imp 3120 89
imp 123 3121
imp 3117 3122
all 3123
spec 140 17 548
spec 3124 70 3125
spec 3113 5 3126
= 143 1634
imp 3128 89
all 3129
imp 3130 89
imp 287 3131
spec 293 17 548
spec 3132 1 3133
mp 287 3134 768
mp 3103 3127 3135
= 163 1
imp 3137 3111
spec 125 70 548
spec 3138 5 3139
mp 273 3140 548
mp 3099 3136 3141
intro 3142
* 17 0
mul0 17
law 3145
= 163 315
refl 70
law 3148
subst 3147 1 0 548 3149
subst 3137 3144 0 3146 3150
= 1 163
subst 3152 70 5 548 3149
subst 635 70 0 3151 3153
mp 277 548 3154
intro 3155
mp 207 3143 3156
mp 132 548 3157
intro 3158
gen 3159
mp 275 548 3160
intro 3161
dne 3162
intro 3163
intro 3164
gen 3165
gen 3166
mp 298 3094 3167
intro 3168
* 17 51
+ 3170 1
= 3171 69
imp 3172 89
all 3173
imp 3174 89
= 25 3170
imp 3176 89
all 3177
imp 3178 89
* 127 51
= 128 3180
imp 3181 89
all 3182
imp 3183 89
+ 3180 1
= 3185 5
imp 3186 89
all 3187
imp 3188 89
imp 3189 136
imp 3184 3190
= 143 17
imp 3192 89
all 3193
imp 3194 89
imp 123 1676
imp 3195 3196
all 3197
spec 140 5 548
spec 3198 2758 3199
spec 3191 59 3200
= 5 2758
spec 2913 2758 2914
= 1 3170
refl 2758
law 3205
subst 3204 2758 5 1542 3206
mp 3202 3203 3207
mp 3179 3201 3208
= 3185 163
imp 3210 89
all 3211
imp 3212 89
imp 287 3213
imp 1749 3214
= 162 1634
imp 3216 89
all 3217
imp 3218 89
imp 123 3219
imp 1753 3220
all 3221
spec 1667 5 1668
spec 3222 51 3223
spec 3215 1 3224
mp 1629 3225 1687
mp 287 3226 548
mp 3175 3209 3227
intro 3228
gen 3229
gen 3230
mp 294 3169 3231
intro 3232
mp 206 548 680
intro 3234
intro 3235
intro 3236
gen 3237
gen 3238
mp 282 3233 3239
intro 3240
spec 49 1 548
* 0 5
= 1 3243
refl 48
law 3245
subst 3244 48 5 548 3246
subst 635 48 0 3242 3247
mp 277 548 3248
intro 3249
gen 3250
mp 269 548 3251
intro 3252
dne 3253
intro 3254
gen 3255
mp 272 3241 3256
intro 3257
imp 500 89
imp 3259 89
imp 245 3260
imp 3261 89
imp 3262 89
imp 495 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
spec 3266 1 548
mp 254 3062 548
intro 3270
mp 257 559 3271
intro 3272
mp 260 3269 3273
intro 3274
mp 3268 548 3275
intro 3276
dne 3277
intro 3278
intro 3279
gen 3280
mp 249 602 3281
intro 3282
mp 252 548 3283
intro 3284
dne 3285
intro 3286
intro 3287
gen 3288
mp 266 3258 3289
intro 3290
+ 17 51
+ 3292 1
= 3293 2072
imp 3294 89
all 3295
imp 3296 89
+ 142 5
+ 3298 1
= 3299 18
imp 3300 89
all 3301
imp 3302 89
imp 3303 3195
all 3304
spec 181 5 548
spec 3305 1 3306
spec 179 51 3307
= 184 2072
imp 3309 89
all 3310
imp 3311 89
= 3293 183
imp 3313 89
all 3314
imp 3315 89
+ 2422 1
= 3317 379
imp 3318 89
all 3319
imp 3320 89
= 3317 5
imp 3322 89
all 3323
imp 3324 89
imp 735 3325
imp 3321 3326
+ 2427 1
= 3328 17
imp 3329 89
all 3330
imp 3331 89
= 3328 5
imp 3333 89
all 3334
imp 3335 89
imp 123 3336
imp 3332 3337
all 3338
spec 140 2072 548
spec 3339 6 3340
spec 3327 1117 3341
= 2072 6
= 3292 1
imp 3344 3325
spec 125 2072 548
spec 3345 6 3346
= 1 183
= 183 1
= 25 42
spec 15 5 548
spec 3350 51 3351
= 1 3292
+ 17 0
s 3354
= 3355 208
add0 5
law 3357
refl 2077
law 3359
subst 3356 2076 5 3358 3360
addS 5 0
law 3362
subst 3344 2077 6 3361 3363
refl 2072
law 3365
subst 3353 2072 6 3364 3366
subst 3349 2072 1028 3352 3367
refl 6
law 3369
subst 3348 6 1028 3368 3370
subst 3344 1028 6 3371 3352
mp 3343 3347 3372
mp 3316 3342 3373
= 7 2072
imp 3375 89
all 3376
imp 3377 89
spec 1431 1117 1436
mp 188 3379 548
= 208 1117
spec 2065 1117 2066
subst 2073 1117 283 2071 2088
subst 2064 283 1117 3383 2098
mp 3381 3382 3384
mp 3378 3380 3385
mp 3312 3374 3386
mp 3297 3308 3387
intro 3388
gen 3389
gen 3390
mp 233 3291 3391
intro 3392
spec 1434 1 1435
spec 737 5 3394
imp 1536 735
imp 136 3396
spec 225 5 548
spec 3397 1 3398
mp 123 3399 548
mp 202 3400 548
mp 201 3395 3401
mp 219 3402 548
mp 1975 1976 3403
intro 3404
dne 3405
intro 3406
intro 3407
gen 3408
gen 3409
mp 230 3393 3410
intro 3411
spec 213 1 548
mp 207 3413 548
spec 422 1 548
+ 419 5
= 3416 1
= 1 148
refl 150
law 3419
subst 3418 150 17 548 3420
subst 1412 17 150 3421 1526
= 3416 143
subst 500 5 208 548 655
+ 1 127
+ 51 3425
+ 127 208
+ 142 6
= 1 3428
= 3428 1
+ 127 283
+ 142 1028
= 3432 1
+ 51 128
+ 51 3298
= 3435 283
spec 2424 1 2425
refl 3434
law 3438
subst 3436 128 3425 3437 3439
+ 142 283
+ 51 143
= 3441 3442
+ 1226 8
+ 5 1653
= 3444 3445
all 3446
spec 34 127 548
spec 3447 51 3448
spec 3443 1 3449
subst 3433 3434 3426 3440 3450
= 3428 143
refl 3427
law 3453
subst 3452 208 283 2098 3454
subst 3430 3431 3426 3451 3455
subst 3429 3427 3426 3456 3454
+ 2393 1
+ 2395 5
= 3459 1
+ 2395 1
= 3461 3442
spec 1032 127 1033
spec 3462 1 3463
subst 3460 3434 3426 3440 3464
= 3416 13
refl 465
law 3467
subst 3466 379 2393 2446 3468
subst 3417 3458 3426 3465 3469
subst 3417 3426 3427 3457 3470
subst 3423 208 5 3424 3471
subst 3417 150 17 3422 3472
mp 728 3415 3473
intro 3474
mp 424 548 3475
intro 3476
gen 3477
mp 211 3414 3478
intro 3479
dne 3480
mp 731 548 3481
intro 3482
= 127 1
= 127 128
= 1 2430
add0 17
law 3487
refl 3354
law 3489
subst 3486 3354 17 3488 3490
subst 3485 0 1 675 3491
subst 3484 25 5 548 3492
mp 37 548 3493
intro 3494
dne 3495
mp 731 548 3496
intro 3497
mp 207 3483 3498
intro 3499
dne 3500
mp 731 548 3501
intro 3502
gen 3503
mp 122 548 3504
intro 3505
dne 3506
intro 3507
intro 3508
gen 3509
gen 3510
mp 226 3412 3511
intro 3512
= 8 183
imp 3514 89
all 3515
imp 3516 89
imp 346 3517
all 3518
imp 221 3519
all 3520
imp 112 89
= 8 0
imp 3523 89
all 3524
imp 3525 89
imp 3522 3526
all 3527
ind 221
mp 112 548 743
intro 3530
dne 3531
intro 3532
gen 3533
mp 3528 3529 3534
= 25 379
imp 3536 89
all 3537
imp 3538 89
= 8 419
imp 3540 89
all 3541
imp 3542 89
spec 190 1 548
spec 189 17 3544
spec 1682 1 548
= 420 6
imp 3547 89
all 3548
imp 3549 89
imp 1676 3550
spec 190 17 548
spec 3551 1 3552
mp 136 3553 548
subst 1302 208 5 3424 3554
mp 731 548 3555
intro 3556
mp 1968 3546 3557
mp 634 3545 3558
subst 3543 208 5 3424 3559
mp 3539 548 3560
intro 3561
gen 3562
mp 211 3414 3563
intro 3564
dne 3565
mp 3517 548 3566
intro 3567
spec 112 6 548
subst 2667 0 1 675 3569
mp 3517 548 3570
intro 3571
mp 207 3568 3572
intro 3573
dne 3574
intro 3575
gen 3576
intro 3577
gen 3578
mp 3521 3535 3579
mp 222 3513 3580
intro 3581
= 208 0
imp 3583 89
= 6 208
imp 3585 89
all 3586
imp 3587 89
imp 3584 3588
imp 213 3589
all 3590
= 0 0
imp 3592 89
= 0 208
imp 3594 89
all 3595
imp 3596 89
imp 3593 3597
ind 213
mp 3592 548 764
intro 3600
dne 3601
intro 3602
mp 3598 3599 3603
= 208 208
spec 3586 1 548
refl 208
law 3607
mp 3605 3606 3608
intro 3609
intro 3610
intro 3611
gen 3612
mp 3591 3604 3613
mp 214 3582 3614
intro 3615
mp 201 3395 548
spec 125 1 548
spec 124 5 3618
subst 500 5 1 548 655
mp 246 3619 3620
mp 219 3617 3621
mp 1975 1976 3622
intro 3623
intro 3624
gen 3625
gen 3626
mp 205 3616 3627
intro 3628
nz 1
law 3630
+ 5 208
= 3632 2076
+ 1 6
= 3634 1004
= 6 0
imp 3635 3636
+ 1 183
= 3638 13
= 183 5
imp 3639 3640
all 3641
spec 46 208 548
spec 3642 0 3643
spec 3637 5 3644
+ 17 6
= 3646 1
+ 183 5
= 3648 1
= 1 3354
refl 2076
law 3651
subst 3650 2076 5 3358 3652
subst 3649 5 2076 3653 548
+ 51 13
= 1 3648
+ 51 17
+ 3657 5
= 3658 1
+ 51 18
= 3660 283
spec 3350 1 3351
refl 1030
law 3663
subst 3661 8 13 3662 3664
+ 3657 1
+ 51 25
= 3666 3667
spec 1032 5 1033
spec 3668 1 3669
subst 3659 1030 3655 3665 3670
= 3648 13
refl 7
law 3673
subst 3672 6 1028 3368 3674
subst 3649 1029 3655 3671 3675
subst 3656 7 3655 3676 3674
+ 5 283
+ 17 1028
= 3679 1
+ 17 283
= 3681 3667
+ 127 8
+ 5 128
= 3683 3684
all 3685
spec 34 5 548
spec 3686 51 3687
spec 3682 1 3688
subst 3680 1030 3655 3665 3689
= 3646 25
refl 3632
law 3692
subst 3691 208 283 2098 3693
subst 3647 3678 3655 3690 3694
subst 3647 3655 7 3677 3695
subst 3647 7 2076 3654 3696
mp 3633 3645 3697
mp 3583 3631 3698
mp 89 548 3699
intro 3700
gen 3701
mp 194 548 3702
intro 3703
dne 3704
intro 3705
gen 3706
mp 197 3629 3707
intro 3708
spec 1427 1 548
+ 379 5
= 3711 208
= 1 150
refl 25
law 3714
subst 3713 25 5 548 3715
subst 500 5 25 3716 655
= 3711 1
+ 51 42
s 25
s 150
= 1 3721
= 3721 1
+ 42 51
+ 5 127
+ 3725 51
= 3726 1
+ 1 3657
= 3678 1030
spec 34 1 548
spec 33 51 3730
spec 3729 17 3731
+ 1 3292
+ 5 2422
= 3734 8
= 128 3425
spec 15 17 548
spec 3736 51 3737
refl 3733
law 3739
subst 3735 3292 3657 3738 3740
+ 3725 1
= 3742 3684
spec 23 1 548
spec 22 17 3744
spec 3743 51 3745
subst 3727 3733 3728 3741 3746
subst 3727 3728 3719 3732 3747
s 42
= 1 3726
+ 42 0
s 3751
+ 3725 0
s 3753
= 3754 208
add0 42
law 3756
refl 3752
law 3758
subst 3755 3751 42 3757 3759
addS 42 0
law 3761
subst 3727 3752 3749 3760 3762
refl 3724
law 3764
subst 3750 3724 3749 3763 3765
= 3721 208
spec 3736 1 3737
refl 3720
law 3769
subst 3767 25 42 3768 3770
subst 3723 3749 3724 3766 3771
subst 3723 3724 3719 3748 3772
subst 3722 3720 3719 3773 3770
+ 2393 5
= 3775 1
+ 51 150
= 3777 283
refl 3667
law 3779
subst 3778 25 42 3768 3780
= 3458 3434
spec 1032 17 1033
spec 3782 1 3783
subst 3776 3667 3719 3781 3784
= 3711 13
= 379 1
= 1 2422
= 2422 1
= 2431 208
refl 3355
law 3791
subst 3790 3354 17 3488 3792
addS 17 0
law 3794
subst 3789 3355 183 3793 3795
refl 3292
law 3797
subst 3788 3292 183 3796 3798
subst 3787 3292 3657 3738 3799
refl 184
law 3801
subst 3786 183 3657 3800 3802
subst 3718 3666 3719 3785 3803
subst 3718 3719 3720 3774 3804
subst 3712 25 5 3717 3805
mp 185 3710 3806
intro 3807
mp 1429 548 3808
intro 3809
gen 3810
mp 122 548 3811
intro 3812
dne 3813
intro 3814
gen 3815
gen 3816
mp 191 3709 3817
intro 3818
spec 145 1 548
+ 128 5
= 3821 18
= 3299 128
= 3298 127
imp 3823 3824
+ 1226 17
+ 3826 1
= 3827 8
= 3826 5
imp 3828 3829
all 3830
spec 40 128 548
spec 3831 17 3832
spec 3825 5 3833
+ 3298 17
= 3835 1
+ 1 3725
+ 148 5
= 1 3838
= 3838 1
+ 17 142
+ 3841 5
= 3842 1
+ 5 3425
spec 3686 1 3687
spec 32 127 3845
+ 17 3298
= 3847 25
refl 3684
law 3849
subst 3848 128 3425 3437 3850
+ 3841 1
+ 17 143
= 3852 3853
= 174 3683
all 3855
spec 23 5 548
spec 3856 127 3857
spec 3854 1 3858
subst 3843 3684 3844 3851 3859
subst 3843 3844 3837 3846 3860
= 3838 13
spec 2424 5 2425
refl 174
law 3864
subst 3862 150 3725 3863 3865
subst 3840 3742 3837 3861 3866
subst 3839 174 3837 3867 3865
+ 3425 5
+ 5 142
+ 3870 17
= 3871 1
+ 1 150
+ 5 148
= 3874 8
refl 3873
law 3876
subst 3875 150 3725 3863 3877
+ 3870 1
+ 5 143
= 3879 3880
spec 22 127 3744
spec 3881 5 3882
subst 3872 3873 3837 3878 3883
= 3835 42
refl 3821
law 3886
subst 3885 128 3425 3437 3887
subst 3836 3869 3837 3884 3888
subst 3836 3837 174 3868 3889
subst 3836 174 18 548 3890
mp 3822 3834 3891
mp 129 3820 3892
intro 3893
mp 147 548 3894
intro 3895
gen 3896
mp 177 548 3897
intro 3898
dne 3899
intro 3900
gen 3901
gen 3902
gen 3903
mp 182 3819 3904
intro 3905
= 2333 161
imp 3907 89
all 3908
imp 3909 89
= 2345 2171
imp 3911 89
all 3912
imp 3913 89
+ 2239 2251
+ 2171 3915
= 3916 161
spec 3912 3915 548
+ 2244 64
+ 2190 3919
* 1 127
= 3920 3921
+ 1226 5
= 1 1226
+ 1245 17
= 1 3925
refl 3923
law 3927
subst 3926 3923 142 548 3928
refl 142
law 3930
subst 3924 142 3923 3929 3931
* 3925 5
+ 2244 3933
+ 2190 3934
* 3925 1
= 3935 3936
= 1 3298
refl 128
law 3939
subst 3938 128 17 548 3940
subst 1412 17 128 3941 1526
= 3935 1
* 1 1226
* 127 1226
+ 2239 3945
+ 3944 3946
+ 64 3947
* 3923 128
* 3925 3298
= 1 3950
= 3950 1
+ 5 1226
* 3953 3425
+ 17 1245
* 3955 3870
= 3956 1
+ 64 2239
+ 3944 3945
+ 3958 3959
+ 1487 2244
* 5 1245
* 142 1245
+ 3962 3963
+ 3961 3964
= 3965 1
+ 2239 3959
+ 64 3967
+ 2244 3964
+ 1487 3969
+ 1487 1
= 3970 3971
+ 3962 1
+ 2244 3973
+ 3962 2245
= 3974 3975
+ 3945 8
+ 3945 1
+ 5 3978
= 3977 3979
all 3980
spec 34 2239 548
spec 3981 3944 3982
spec 3976 3945 3983
refl 3968
law 3985
subst 3972 3967 3947 3984 3986
+ 3961 1
+ 1487 2245
= 3988 3989
* 17 127
+ 3991 5
+ 3992 1
+ 3991 8
= 3993 3994
all 3995
spec 23 64 548
spec 3996 2239 3997
spec 3990 3959 3998
subst 3966 3968 3948 3987 3999
* 5 3425
* 1226 3425
+ 4001 4002
* 17 3870
* 1245 3870
+ 4004 4005
= 4006 1
+ 3958 4002
+ 3961 4005
= 4009 3988
= 4005 1
+ 2961 2171
+ 2983 2190
= 4013 1
+ 3944 2171
+ 3962 2190
= 4016 3973
* 1245 1
* 1 1245
= 4018 4019
spec 66 1226 548
spec 4020 127 4021
refl 4015
law 4023
subst 4017 2171 3945 4022 4024
+ 1 2190
= 4013 4026
spec 4020 1 4021
refl 4012
law 4029
subst 4027 2961 3944 4028 4030
subst 4014 4015 3959 4025 4031
* 1245 8
+ 2983 4018
= 4033 4034
* 2360 8
* 2360 5
* 2360 1
+ 4037 4038
= 4036 4039
all 4040
spec 74 1226 548
spec 4041 1 4042
spec 4035 127 4043
subst 4011 4012 3959 4032 4044
refl 4008
law 4046
subst 4010 4002 3959 4045 4047
+ 1 4005
= 4006 4049
= 4004 1
+ 59 2239
+ 69 2244
= 4053 2246
refl 4052
law 4055
subst 4054 59 64 1493 4056
* 127 8
+ 163 315
= 4058 4059
all 4060
spec 74 5 548
spec 4061 1 4062
spec 72 127 4063
subst 4051 4052 3958 4057 4064
refl 4003
law 4066
subst 4050 4001 3958 4065 4067
subst 4007 4008 3960 4048 4068
* 3955 1
+ 70 4018
= 4070 4071
* 150 1
+ 315 59
= 4073 4074
all 4075
spec 80 5 548
spec 4076 1226 4077
spec 4072 3425 4078
subst 3957 4003 3960 4069 4079
subst 3957 3960 3948 4000 4080
* 3953 128
* 3955 3298
= 4083 4070
refl 4082
law 4085
subst 4084 128 3425 3437 4086
* 1 3298
= 3950 4088
+ 1 1245
= 1771 4090
spec 15 1226 548
spec 4091 5 4092
refl 3949
law 4094
subst 4089 3923 3953 4093 4095
subst 3952 4082 3954 4087 4096
subst 3952 3954 3948 4081 4097
subst 3951 3949 3948 4098 4095
+ 3944 2239
+ 64 4100
+ 3945 4101
+ 3962 2244
+ 1487 4103
+ 3963 4104
= 4105 1
+ 3945 4100
+ 64 4107
+ 3963 4103
+ 1487 4109
= 4110 3971
= 4109 1
+ 3945 2239
+ 3944 4113
+ 3963 2244
+ 3962 4115
= 4116 3973
+ 3963 1
+ 1 3963
= 4118 4119
spec 15 3945 548
spec 4120 2239 4121
refl 4114
law 4123
subst 4117 4113 3946 4122 4124
+ 3963 3973
+ 3962 4118
= 4126 4127
* 1226 2360
+ 4129 8
+ 4129 1
+ 5 4131
= 4130 4132
all 4133
spec 34 3945 548
spec 4134 3944 4135
spec 4128 2239 4136
subst 4112 4114 3947 4125 4137
refl 4108
law 4139
subst 4111 4107 3947 4138 4140
+ 3963 3971
+ 1487 4118
= 4142 4143
spec 4134 64 4135
spec 4144 4100 4145
subst 4106 4108 3948 4141 4146
* 3923 1
+ 2239 4148
+ 3945 4149
+ 3963 3934
= 4151 4118
= 3934 1
+ 64 3944
+ 2239 4154
+ 1487 3962
+ 2244 4156
= 4157 1
+ 2239 3944
+ 64 4159
+ 2244 3962
+ 1487 4161
= 4162 3971
spec 2247 3944 2248
refl 4160
law 4165
subst 4163 4159 4100 4164 4166
+ 2244 3971
= 4168 3989
spec 3981 64 3982
spec 4169 3944 4170
subst 4158 4160 4101 4167 4171
= 3934 2245
= 3933 1
* 3953 1
* 3955 5
= 4176 1
+ 59 2961
+ 69 2983
= 4179 1
+ 64 2961
+ 1487 2983
= 4182 3971
refl 4181
law 4184
subst 4183 2961 3944 4028 4185
+ 1 2983
= 4179 4187
refl 4178
law 4189
subst 4188 59 64 1493 4190
subst 4180 4181 4154 4186 4191
spec 4072 1 4078
subst 4177 4178 4154 4192 4193
= 3933 64
refl 4148
law 4196
subst 4195 3923 3953 4093 4197
subst 4174 4175 4154 4194 4198
refl 4149
law 4200
subst 4173 4148 4154 4199 4201
subst 4153 4155 4101 4172 4202
refl 4150
law 4204
subst 4152 4149 4101 4203 4205
+ 1 3934
= 3935 4207
+ 2171 4149
refl 4209
law 4210
subst 4208 2171 3945 4022 4211
subst 3943 4150 4102 4206 4212
subst 3943 4102 3948 4147 4213
subst 3943 3948 3949 4099 4214
subst 3937 128 17 3942 4215
subst 3922 3923 142 3932 4216
mp 3917 3918 4217
intro 4218
mp 3914 548 4219
intro 4220
gen 4221
mp 131 548 4222
intro 4223
dne 4224
mp 3910 548 4225
intro 4226
gen 4227
mp 146 548 4228
intro 4229
dne 4230
intro 4231
intro 4232
gen 4233
gen 4234
gen 4235
gen 4236
mp 173 3906 4237
intro 4238
+ 1226 127
+ 4240 1
= 4241 148
imp 4242 89
all 4243
imp 4244 89
+ 1245 142
+ 4246 1
= 4247 4240
imp 4248 89
all 4249
imp 4250 89
+ 4240 8
= 4252 148
spec 4249 8 548
+ 4246 18
= 4255 3425
+ 3925 1
= 4255 4257
= 4255 1
+ 127 1226
+ 5 4260
+ 1 4261
+ 3923 128
+ 3925 3298
= 1 4264
= 4264 1
+ 3953 3425
+ 3955 3870
= 4268 1
+ 1 4260
+ 5 4270
spec 32 4260 3845
+ 1226 3425
+ 5 4273
+ 1245 3870
+ 17 4275
= 4276 25
= 4275 1
+ 1 4240
+ 5 4246
= 4280 8
spec 4091 127 4092
refl 4279
law 4283
subst 4281 4240 4260 4282 4284
+ 1245 8
+ 5 1771
= 4286 4287
+ 2360 8
+ 2360 1
+ 5 4290
= 4289 4291
all 4292
spec 34 1226 548
spec 4293 1 4294
spec 4288 127 4295
subst 4278 4279 4270 4285 4296
refl 4274
law 4298
subst 4277 4273 4270 4297 4299
+ 3955 1
+ 17 1771
= 4301 4302
spec 3856 1226 3857
spec 4303 3425 4304
subst 4269 4274 4271 4300 4305
subst 4269 4271 4262 4272 4306
+ 3953 128
+ 3955 3298
= 4309 4301
refl 4308
law 4311
subst 4310 128 3425 3437 4312
+ 1 3298
= 4264 4314
refl 4263
law 4316
subst 4315 3923 3953 4093 4317
subst 4266 4308 4267 4313 4318
subst 4266 4267 4262 4307 4319
subst 4265 4263 4262 4320 4317
+ 4260 13
+ 142 1245
+ 5 17
+ 4323 4324
= 4325 1
+ 1 3953
+ 127 4327
+ 5 3955
+ 142 4329
= 4330 1
+ 127 3953
+ 1 4332
+ 142 3955
+ 5 4334
= 4335 8
+ 142 25
= 4337 3853
spec 3447 5 3448
spec 4338 1226 4339
refl 4333
law 4341
subst 4336 4332 4261 4340 4342
+ 142 8
= 4344 3880
spec 3447 1 3448
spec 4345 3953 4346
subst 4331 4333 4262 4343 4347
+ 1226 13
+ 127 4349
+ 1245 4324
+ 142 4351
= 4352 143
= 4351 1
+ 1 3923
+ 5 3925
= 4356 8
refl 4355
law 4358
subst 4357 3923 3953 4093 4359
spec 4288 5 4295
subst 4354 4355 4327 4360 4361
refl 4350
law 4363
subst 4353 4349 4327 4362 4364
+ 4323 1
+ 142 1771
= 4366 4367
+ 3923 1
= 4369 3444
all 4370
spec 23 127 548
spec 4371 1226 4372
spec 4368 13 4373
subst 4326 4350 4328 4365 4374
subst 4326 4328 4262 4348 4375
+ 4260 8
+ 4323 18
= 4378 4366
refl 4377
law 4380
subst 4379 8 13 3662 4381
+ 1 18
= 4255 4383
refl 4252
law 4385
subst 4384 4240 4260 4282 4386
subst 4259 4377 4322 4382 4387
subst 4259 4322 4262 4376 4388
subst 4259 4262 4263 4321 4389
subst 4258 128 17 3942 4390
subst 4256 3923 142 3932 4391
mp 4253 4254 4392
intro 4393
mp 4251 548 4394
intro 4395
gen 4396
mp 131 548 4397
intro 4398
dne 4399
mp 4245 548 4400
intro 4401
gen 4402
mp 146 548 4403
intro 4404
dne 4405
intro 4406
intro 4407
gen 4408
gen 4409
gen 4410
gen 4411
mp 160 4239 4412
intro 4413
= 4344 17
spec 1655 8 548
+ 1226 18
= 4417 1
= 4417 13
= 1 142
= 1 3826
refl 3298
law 4422
subst 4421 3298 127 548 4423
refl 127
law 4425
subst 4420 127 3298 4424 4426
+ 1 3870
+ 3826 5
= 1 4429
= 4429 1
+ 17 1226
+ 4432 5
= 4433 1
+ 5 2423
spec 32 142 3845
+ 17 3923
= 4437 25
+ 1 1226
= 1653 4439
spec 15 142 548
spec 4440 1 4441
refl 3880
law 4443
subst 4438 143 2423 4442 4444
+ 4432 1
+ 17 1653
= 4446 4447
spec 3856 142 3857
spec 4448 1 4449
subst 4434 3880 4435 4445 4450
subst 4434 4435 4428 4436 4451
= 4429 13
spec 4440 5 4441
refl 3299
law 4455
subst 4453 3298 3870 4454 4456
subst 4431 3879 4428 4452 4457
subst 4430 3299 4428 4458 4456
+ 142 13
+ 1226 4324
= 4461 1
+ 5 3826
= 4463 8
refl 4314
law 4465
subst 4464 3298 3870 4454 4466
all 4288
spec 34 142 548
spec 4468 1 4469
spec 3446 5 4470
subst 4462 4314 4428 4467 4471
= 4417 1653
refl 4344
law 4474
subst 4473 8 13 3662 4475
subst 4418 4460 4428 4472 4476
subst 4418 4428 3299 4459 4477
subst 4419 3298 127 4427 4478
subst 4418 128 17 3942 4479
mp 4415 4416 4480
intro 4481
mp 1657 548 4482
intro 4483
gen 4484
mp 131 548 4485
intro 4486
dne 4487
mp 3195 548 4488
intro 4489
gen 4490
mp 131 548 4491
intro 4492
dne 4493
intro 4494
intro 4495
gen 4496
gen 4497
gen 4498
mp 141 4414 4499
intro 4500
= 2076 1
spec 121 0 548
= 3354 1
subst 4504 5 1 548 3358
mp 4502 4503 4505
intro 4506
intro 4507
gen 4508
gen 4509
mp 126 4501 4510
intro 4511
= 1117 208
spec 115 51 548
= 1 6
subst 4515 208 283 2098 3608
subst 2074 283 208 4516 2071
mp 4513 4514 4517
intro 4518
gen 4519
mp 118 4512 4520
intro 4521
spec 110 1 548
spec 3 1 548
mp 3 4523 4524
intro 4525
gen 4526
mp 113 4522 4527
intro 4528
= 1004 1
spec 105 0 548
mp 4530 4531 2080
intro 4532
gen 4533
mp 108 4529 4534
intro 4535
* 1 0
= 4537 0
spec 100 0 548
mul0 1
law 4540
mp 4538 4539 4541
intro 4542
gen 4543
mp 103 4536 4544
intro 4545
spec 95 1 548
mp 56 4547 2091
intro 4548
gen 4549
mp 98 4546 4550
intro 4551
spec 90 51 548
mp 53 4553 2762
intro 4554
gen 4555
mp 93 4552 4556
intro 4557
* 69 208
* 5 208
* 17 4560
= 4559 4561
imp 84 4562
all 4563
* 59 0
* 5 4537
= 4565 4566
ind 84
* 69 0
= 4569 1
* 5 0
= 3144 70
= 1 4571
refl 4537
law 4574
subst 4573 4537 0 4541 4575
refl 4571
law 4577
subst 4572 0 4537 4576 4578
= 1 3144
mul0 5
law 4581
subst 4580 4571 0 4582 4578
subst 756 4571 4566 4579 4583
mul0 59
law 4585
subst 4570 0 4566 4584 4586
mp 4567 4568 4587
* 1584 6
= 4589 1
+ 82 69
* 1584 5
+ 4592 1584
= 4593 1
+ 83 69
* 127 69
+ 4596 1584
= 4597 1
+ 59 5
* 17 4599
+ 69 17
* 127 4601
= 4602 315
* 17 6
= 1 4604
mulS 5 1
law 4606
refl 4560
law 4608
subst 4605 4560 4599 4607 4609
refl 4600
law 4611
subst 4603 4599 4560 4610 4612
= 1 4602
+ 69 1
* 127 4615
+ 4596 315
= 4616 4617
* 142 8
+ 1634 2251
= 4619 4620
all 4621
spec 74 17 548
spec 4622 59 4623
spec 4618 5 4624
subst 4614 4600 4595 4625 4612
subst 4598 4600 4561 4613 4626
+ 1 1584
= 4593 4628
refl 4591
law 4630
subst 4629 82 83 548 4631
subst 4594 4595 4561 4627 4632
mulS 69 1
law 4634
subst 4590 4591 4561 4633 4635
intro 4636
gen 4637
mp 4564 4588 4638
gen 4639
gen 4640
mp 87 4558 4641
intro 4642
+ 127 17
* 4644 5
= 4645 1
* 1 18
* 5 4644
= 4648 1
+ 1490 64
+ 2239 1487
= 4651 1
+ 70 64
+ 163 1487
= 4654 3095
spec 66 1 548
spec 65 5 4656
refl 4653
law 4658
subst 4655 64 59 4657 4659
+ 1 1487
= 4651 4661
spec 65 17 4656
refl 4650
law 4664
subst 4662 1490 70 4663 4665
subst 4652 4653 77 4660 4666
* 5 128
+ 2239 59
= 4668 4669
spec 73 17 2769
spec 4670 5 4671
subst 4649 4650 77 4667 4672
* 4644 1
* 1 4644
= 4674 4675
spec 66 18 548
spec 4676 1 4677
subst 4646 4647 77 4673 4678
gen 4679
gen 4680
gen 4681
mp 81 4643 4682
intro 4683
* 17 3632
* 17 208
+ 69 4686
= 4685 4687
imp 72 4688
all 4689
* 5 1004
+ 59 4571
= 4691 4692
ind 72
* 17 2076
= 4695 1
= 69 1
+ 59 0
+ 69 0
= 4699 4615
refl 4698
law 4701
subst 4700 0 4571 4583 4702
= 1 4699
add0 59
law 4705
subst 4704 4698 59 4706 4702
subst 4697 4698 4692 4703 4707
= 4695 70
refl 4691
law 4710
subst 4709 1004 1 2080 4711
subst 4696 59 4692 4708 4712
mp 4693 4694 4713
* 127 3646
= 4715 1
* 17 9
s 18
* 127 4718
= 4719 1
+ 68 17
* 127 18
+ 4722 127
= 4723 1
+ 71 17
+ 1584 163
+ 4726 127
= 4727 1
+ 70 17
+ 69 4729
+ 163 127
+ 1584 4731
= 4732 1585
* 127 6
= 1 4734
mulS 17 1
law 4736
refl 4686
law 4738
subst 4735 4686 4729 4737 4739
refl 4730
law 4741
subst 4733 4729 4686 4740 4742
+ 4726 1
+ 1584 3095
= 4744 4745
+ 1594 5
+ 4747 1
+ 1594 8
= 4748 4749
all 4750
spec 23 69 548
spec 4751 70 4752
spec 4746 17 4753
subst 4728 4730 4687 4743 4754
= 4723 3425
refl 4721
law 4757
subst 4756 68 71 548 4758
subst 4724 4725 4687 4755 4759
mulS 17 8
law 4761
subst 4720 4721 4687 4760 4762
= 4715 315
addS 5 1
law 4765
refl 4685
law 4767
subst 4764 3632 9 4766 4768
subst 4716 4717 4687 4763 4769
intro 4770
gen 4771
mp 4690 4714 4772
gen 4773
gen 4774
mp 75 4684 4775
intro 4776
* 208 5
= 4560 4778
imp 65 4779
all 4780
= 4537 48
ind 65
= 4571 1
subst 3244 48 0 3242 3246
subst 4784 0 48 4785 4541
mp 4782 4783 4786
= 4604 1
= 4601 1
+ 64 5
* 6 17
= 1 4791
spec 62 1 548
spec 61 5 4793
refl 4778
law 4795
subst 4792 4778 4790 4794 4796
= 4601 42
refl 4599
law 4799
subst 4798 59 64 548 4800
subst 4789 4790 4778 4797 4801
subst 4788 4599 4778 4802 4607
intro 4803
gen 4804
mp 4781 4787 4805
gen 4806
mp 67 4777 4807
intro 4808
* 6 208
+ 4560 208
= 4810 4811
imp 61 4812
all 4813
* 208 0
+ 4537 0
= 4815 4816
ind 61
* 6 0
= 4819 1
+ 4571 0
= 1 4821
add0 4537
law 4823
refl 4816
law 4825
subst 4822 4816 4537 4824 4826
subst 756 4537 4816 4827 4576
mul0 208
law 4829
subst 4820 0 4816 4828 4830
mp 4817 4818 4831
* 183 6
= 4833 1
+ 58 6
* 183 5
+ 4836 183
= 4837 1
+ 60 6
+ 69 5
+ 4840 183
= 4841 1
+ 60 5
s 4843
+ 4840 17
s 4845
= 4846 1
+ 4599 1
s 4848
+ 4601 5
s 4850
= 4851 1
+ 4599 208
+ 4601 6
= 4854 3634
refl 4853
law 4856
subst 4855 4599 4560 4610 4857
= 1 4854
addS 4599 1
law 4860
subst 4859 4853 4849 4861 4857
subst 4852 4853 4811 4858 4862
= 4846 208
+ 4840 1
+ 4615 5
= 4865 4866
+ 1584 5
+ 4868 1
+ 1585 5
= 4869 4870
all 4871
spec 29 59 548
spec 4872 1 4873
spec 4867 5 4874
refl 4844
law 4876
subst 4864 4843 4848 4875 4877
subst 4847 4849 4811 4863 4878
addS 60 5
law 4880
subst 4842 4844 4811 4879 4881
= 4837 3638
refl 4835
law 4884
subst 4883 58 60 548 4885
subst 4838 4839 4811 4882 4886
mulS 6 1
law 4888
subst 4834 4835 4811 4887 4889
intro 4890
gen 4891
mp 4814 4832 4892
gen 4893
mp 63 4809 4894
intro 4895
* 51 208
= 4897 208
imp 56 4898
all 4899
* 51 0
= 4901 0
ind 56
mul0 51
law 4904
mp 4902 4903 4905
* 51 6
= 4907 1
+ 55 51
+ 1060 51
= 4910 1
+ 55 0
s 4912
+ 1060 0
s 4914
= 4915 1
subst 2090 55 1 548 2093
= 4915 208
add0 55
law 4919
refl 4913
law 4921
subst 4918 4912 55 4920 4922
subst 4916 2060 208 4917 4923
addS 55 0
law 4925
subst 4911 4913 208 4924 4926
mulS 51 1
law 4928
subst 4908 4909 208 4927 4929
intro 4930
gen 4931
mp 4900 4906 4932
mp 57 4896 4933
intro 4934
= 2758 1
+ 4537 1
+ 4571 5
= 4938 1
= 4938 13
refl 4937
law 4941
subst 4940 4537 0 4541 4942
subst 4939 2 1 4524 4943
mulS 1 0
law 4945
subst 4936 4937 1 4944 4946
gen 4947
mp 54 4935 4948
intro 4949
* 0 208
= 4951 0
imp 49 4952
all 4953
= 329 0
ind 49
mp 4955 4956 2935
* 0 6
= 4958 1
+ 48 0
+ 3243 0
= 4961 1
add0 48
law 4963
subst 4962 48 0 548 4964
mulS 0 1
law 4966
subst 4959 4960 0 4965 4967
intro 4968
gen 4969
mp 4954 4957 4970
mp 50 4950 4971
intro 4972
= 128 25
= 127 17
imp 4974 4975
= 143 8
= 142 5
imp 4977 4978
all 4979
spec 40 17 548
spec 4980 5 4981
spec 4976 1 4982
= 150 1
= 3725 1
spec 14 5 2070
subst 4985 13 8 4986 548
subst 4984 42 8 4987 3768
mp 36 4983 4988
intro 4989
gen 4990
gen 4991
gen 4992
mp 47 4973 4993
intro 4994
+ 17 208
= 4996 3632
imp 4997 37
imp 38 4998
all 4999
= 2076 1004
imp 5001 119
ind 38
subst 4504 1004 1 2080 548
subst 635 2076 1 5004 3653
intro 5005
mp 5002 5003 5006
= 3720 9
inj 25 8
law 5009
+ 127 6
= 5011 1
subst 5012 3632 9 4766 548
= 1 5011
addS 17 1
law 5015
refl 4996
law 5017
subst 5014 4996 3720 5016 5018
subst 3723 4996 9 5013 5019
mp 5008 5010 5020
mp 36 548 5021
intro 5022
intro 5023
gen 5024
mp 5000 5007 5025
gen 5026
gen 5027
mp 41 4995 5028
intro 5029
+ 127 18
= 5031 1
+ 4644 5
= 5033 1
+ 4324 1
+ 17 127
+ 5036 1
+ 17 128
= 5037 5038
spec 3856 17 3857
spec 5039 1 5040
= 5033 13
spec 3736 5 3737
refl 19
law 5044
subst 5042 18 4324 5043 5045
subst 5034 5035 31 5041 5046
= 1 5033
+ 4644 1
+ 127 25
= 5049 5050
= 3299 4344
all 5052
spec 23 17 548
spec 5053 5 5054
spec 5051 1 5055
subst 5048 19 20 5056 5045
subst 5032 19 31 5047 5057
gen 5058
gen 5059
gen 5060
mp 35 5030 5061
intro 5062
+ 17 13
+ 150 17
= 1 5065
spec 5053 1 5054
spec 3855 5 5067
refl 26
law 5069
subst 5066 26 5064 5068 5070
= 5031 128
refl 20
law 5073
subst 5072 8 13 3662 5074
subst 5032 5064 26 5071 5075
subst 5034 20 26 5076 5056
gen 5077
gen 5078
gen 5079
mp 30 5063 5080
intro 5081
+ 18 208
+ 17 3632
= 5083 5084
imp 21 5085
all 5086
+ 8 0
+ 5 1004
= 5088 5089
ind 21
+ 18 0
= 5092 1
= 18 25
= 1 2076
refl 1004
law 5096
subst 5095 1004 1 2080 5097
refl 8
law 5099
subst 5094 1 1004 5098 5100
add0 8
law 5102
subst 5093 8 5089 5101 5103
mp 5090 5091 5104
+ 4644 6
= 5106 1
s 19
s 5033
= 5109 1
s 20
s 5031
= 5112 1
+ 17 9
+ 127 4718
= 5115 128
= 1 3646
subst 5117 3632 9 4766 3693
refl 5114
law 5119
subst 5116 9 3632 5118 5120
= 1 5115
addS 17 8
law 5123
subst 5122 5114 5111 5124 5120
subst 5113 5114 5084 5121 5125
= 5109 208
refl 5108
law 5128
subst 5127 19 20 548 5129
subst 5110 5111 5084 5126 5130
addS 18 1
law 5132
subst 5107 5108 5084 5131 5133
intro 5134
gen 5135
mp 5087 5105 5136
gen 5137
gen 5138
mp 24 5082 5139
intro 5140
+ 208 5
= 3632 5142
imp 14 5143
all 5144
= 1004 2
ind 14
+ 0 5
= 1 5148
refl 2
law 5150
subst 5149 2 1 4524 5151
subst 4502 1 2 5152 2080
mp 5146 5147 5153
= 4718 1
s 13
+ 6 17
= 1 5157
spec 11 1 548
spec 10 5 5159
refl 5142
law 5161
subst 5158 5142 5156 5160 5162
= 4718 208
refl 9
law 5165
subst 5164 8 13 548 5166
subst 5155 5156 5142 5163 5167
subst 3647 9 5142 5168 4766
intro 5169
gen 5170
mp 5145 5154 5171
gen 5172
mp 16 5141 5173
intro 5174
+ 6 208
s 3632
= 5176 5177
imp 10 5178
all 5179
+ 208 0
= 5181 2075
ind 10
+ 6 0
= 5184 1
subst 3585 1 1004 5098 3608
add0 208
law 5187
subst 5185 208 2075 5186 5188
mp 5182 5183 5189
+ 183 6
= 5191 1
s 7
s 3648
= 5194 1
s 9
s 4718
= 5197 208
refl 5196
law 5199
subst 5198 9 3632 5118 5200
= 5194 208
refl 5193
law 5203
subst 5202 7 9 548 5204
subst 5195 5196 5177 5201 5205
addS 6 1
law 5207
subst 5192 5193 5177 5206 5208
intro 5209
gen 5210
mp 5180 5190 5211
gen 5212
mp 12 5175 5213
intro 5214
+ 0 208
= 5216 208
imp 3 5217
all 5218
= 2930 0
ind 3
mp 5220 5221 2932
+ 0 6
= 5223 1
s 2
s 5148
= 5226 208
refl 5225
law 5228
subst 5227 2 1 548 5229
addS 0 1
law 5231
subst 5224 5225 208 5230 5232
intro 5233
gen 5234
mp 5219 5222 5235
mp 4 5215 5236"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 17
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 4
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 17 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 4 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (((((n0 = (Nat.succ 0)) → False) → ((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → ((n0 = (Nat.succ 0)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((((n0 = (Nat.succ 0)) → False) → (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ (∃ n2 : Nat, ((n1 * n2) = n0))))) → ((∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ (∃ n2 : Nat, ((n1 * n2) = n0)))) ∧ (n0 = (Nat.succ 0)))) → False)) :=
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
