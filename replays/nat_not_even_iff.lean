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
v n0
+ 1 1
= 0 2
bot
imp 3 4
all 5
imp 6 4
imp 7 4
z
s 9
s 10
= 11 9
= 1 0
imp 12 13
+ 10 1
= 15 11
imp 16 4
all 17
imp 18 4
s 0
+ 20 1
= 21 11
imp 22 4
all 23
imp 24 4
* 11 1
+ 26 0
v n2
= 27 28
imp 29 4
all 30
imp 31 4
imp 32 4
imp 25 33
imp 34 4
imp 19 35
imp 36 4
imp 14 37
imp 38 4
= 1 10
imp 39 40
all 41
imp 8 42
imp 42 8
imp 44 4
imp 43 45
imp 46 4
all 47"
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
imp 172 107
all 215
all 216
+ 51 1
= 218 6
imp 219 83
all 220
imp 221 83
all 222
s 51
= 224 0
= 1 5
imp 225 226
= 218 224
imp 228 83
all 229
imp 230 83
= 7 224
imp 232 83
all 233
imp 234 83
* 224 1
+ 236 5
= 237 17
imp 238 83
all 239
imp 240 83
imp 241 83
imp 235 242
imp 243 83
imp 231 244
imp 245 83
imp 227 246
imp 247 83
= 1 51
imp 191 249
imp 248 250
all 251
all 252
+ 1 1
= 5 254
imp 255 83
all 256
imp 257 83
= 236 5
imp 259 83
all 260
imp 261 83
imp 258 262
imp 262 258
imp 264 83
imp 263 265
imp 266 83
all 267
= 8 0
imp 269 83
all 270
imp 271 83
imp 272 190
all 273
* 111 1
= 275 17
imp 276 83
all 277
imp 278 83
= 275 18
imp 280 83
all 281
imp 282 83
= 275 5
imp 284 83
all 285
imp 286 83
imp 283 287
imp 279 288
all 289
all 290
all 291
imp 283 279
imp 287 293
all 294
all 295
all 296
+ 17 147
+ 0 275
= 298 299
imp 300 83
all 301
imp 302 83
imp 303 83
all 304
imp 305 83
= 70 5
imp 307 83
all 308
imp 309 83
imp 306 310
all 311
all 312
* 126 5
+ 111 314
* 126 1
+ 17 316
= 315 317
imp 318 83
all 319
imp 320 83
imp 321 83
all 322
imp 323 83
+ 17 314
+ 111 316
= 325 326
imp 327 83
all 328
imp 329 83
imp 330 83
all 331
imp 332 83
imp 324 333
all 334
all 335
all 336
= 218 5
imp 338 83
all 339
imp 340 83
imp 341 196
all 342
s 111
= 7 344
imp 345 83
all 346
imp 347 83
* 344 1
+ 349 5
= 350 17
imp 351 83
all 352
imp 353 83
imp 354 83
imp 348 355
imp 356 83
imp 357 83
all 358
imp 359 83
all 360
all 361
= 7 111
imp 363 83
all 364
imp 365 83
+ 69 1
= 367 111
imp 368 83
imp 366 369
imp 370 83
imp 371 83
all 372
imp 373 83
imp 374 83
all 375
imp 376 83
imp 341 377
all 378
all 379
= 17 0
= 5 0
imp 381 382
= 218 111
imp 384 83
all 385
imp 386 83
= 7 126
imp 388 83
all 389
imp 390 83
* 111 17
+ 392 1
= 393 126
imp 394 83
imp 391 395
imp 396 83
imp 397 83
all 398
imp 399 83
imp 387 400
imp 401 83
imp 383 402
imp 403 83
imp 371 404
all 405
all 406
all 407
all 408
imp 382 190
= 218 17
imp 411 83
all 412
imp 413 83
imp 414 374
imp 415 83
imp 410 416
imp 417 83
imp 418 83
all 419
imp 420 83
all 421
all 422
= 7 17
imp 424 83
all 425
imp 426 83
imp 199 427
all 428
all 429
s 126
+ 431 1
v n5
s 433
= 432 434
imp 435 83
all 436
imp 437 83
* 431 5
+ 439 111
= 440 433
* 431 1
+ 442 17
= 443 433
imp 444 203
imp 441 445
imp 438 446
all 447
all 448
all 449
all 450
all 451
all 452
+ 344 1
= 454 433
imp 455 83
all 456
imp 457 83
* 126 111
+ 459 17
= 460 433
imp 461 83
imp 458 462
imp 463 83
= 7 433
imp 465 83
all 466
imp 467 83
+ 314 1
= 469 433
imp 470 83
imp 468 471
imp 472 83
= 111 5
= 17 1
imp 475 83
imp 474 476
imp 477 83
imp 473 478
imp 464 479
all 480
all 481
all 482
all 483
all 484
all 485
= 1 111
imp 381 487
+ 275 5
= 489 126
imp 490 83
all 491
imp 492 83
imp 493 83
imp 366 494
imp 495 83
imp 387 496
imp 497 83
imp 488 498
imp 499 83
imp 500 371
imp 404 501
imp 387 502
all 503
all 504
all 505
all 506
imp 500 368
imp 404 508
all 509
all 510
all 511
all 512
= 1 17
imp 382 514
+ 70 5
= 516 111
imp 517 83
all 518
imp 519 83
imp 520 83
imp 427 521
imp 522 83
imp 414 523
imp 524 83
imp 515 525
imp 526 83
+ 126 275
= 298 528
imp 529 83
all 530
imp 531 83
imp 532 83
all 533
imp 534 83
imp 527 535
all 536
all 537
all 538
imp 371 500
all 540
all 541
all 542
all 543
imp 527 83
all 545
imp 546 83
all 547
all 548
= 25 69
imp 550 83
all 551
imp 552 83
imp 341 553
all 554
all 555
imp 191 107
imp 310 557
all 558
all 559
+ 17 126
* 433 5
+ 561 562
+ 17 111
* 433 1
+ 564 565
= 563 566
imp 567 83
all 568
imp 569 83
imp 570 83
all 571
imp 572 83
+ 126 562
+ 111 565
= 574 575
imp 576 83
all 577
imp 578 83
imp 579 83
all 580
imp 581 83
imp 573 582
all 583
all 584
all 585
all 586
imp 582 573
all 588
all 589
all 590
all 591
imp 310 306
all 593
all 594
+ 111 17
+ 596 316
= 315 597
imp 598 83
all 599
imp 600 83
imp 601 83
all 602
imp 603 83
imp 604 287
imp 287 604
imp 606 83
imp 605 607
imp 608 83
all 609
all 610
all 611
+ 564 1
= 613 5
imp 614 83
all 615
imp 616 83
imp 185 617
imp 324 618
all 619
all 620
all 621
+ 5 111
= 168 623
imp 624 83
all 625
imp 626 83
imp 627 107
imp 324 628
all 629
all 630
all 631
= 168 111
imp 633 83
all 634
imp 635 83
imp 366 103
imp 636 637
imp 324 638
all 639
all 640
all 641
+ 111 562
+ 17 565
= 643 644
imp 645 83
all 646
imp 647 83
imp 648 83
all 649
imp 650 83
= 574 644
imp 652 83
all 653
imp 654 83
imp 655 83
all 656
imp 657 83
imp 651 658
imp 582 659
all 660
all 661
all 662
all 663
+ 17 275
= 298 665
imp 666 83
all 667
imp 668 83
imp 669 83
all 670
imp 671 83
all 672
all 673
* 0 5
+ 111 675
+ 17 48
= 676 677
imp 678 83
all 679
imp 680 83
imp 681 83
all 682
imp 683 83
imp 684 103
imp 103 684
imp 686 83
imp 685 687
imp 688 83
all 689
all 690
= 126 0
= 5 111
imp 692 693
= 218 433
imp 695 83
all 696
imp 697 83
= 168 433
imp 699 83
all 700
imp 701 83
+ 565 17
= 703 126
imp 704 83
all 705
imp 706 83
imp 707 83
imp 702 708
imp 709 83
imp 698 710
imp 711 83
imp 694 712
imp 713 83
imp 692 514
+ 565 5
= 716 111
imp 717 83
all 718
imp 719 83
imp 720 83
imp 468 721
imp 722 83
imp 698 723
imp 724 83
imp 715 725
imp 726 83
v n6
* 728 5
+ 433 729
* 728 1
+ 126 731
= 730 732
imp 733 83
all 734
imp 735 83
imp 736 83
all 737
imp 738 83
imp 739 103
imp 103 739
imp 741 83
imp 740 742
imp 743 83
imp 727 744
imp 714 745
all 746
all 747
all 748
all 749
all 750
imp 381 693
+ 275 17
= 753 126
imp 754 83
all 755
imp 756 83
imp 757 83
imp 636 758
imp 759 83
imp 387 760
imp 761 83
imp 752 762
imp 763 83
imp 500 103
imp 764 765
all 766
all 767
all 768
all 769
= 516 0
imp 771 83
all 772
imp 773 83
imp 774 83
imp 427 775
imp 776 83
imp 414 777
imp 778 83
imp 410 779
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
imp 527 793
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
imp 382 487
= 516 126
imp 808 83
all 809
imp 810 83
imp 811 83
imp 427 812
imp 813 83
imp 414 814
imp 815 83
imp 807 816
imp 817 83
imp 818 514
all 819
imp 185 820
imp 806 821
all 822
all 823
all 824
imp 248 190
all 826
imp 258 827
imp 827 258
imp 829 83
imp 828 830
imp 831 83
all 832
imp 248 249
all 834
imp 258 83
imp 835 836
imp 836 835
hyp
imp 225 514
= 237 111
imp 841 83
all 842
imp 843 83
imp 844 83
imp 235 845
imp 846 83
imp 231 847
imp 848 83
imp 840 849
imp 850 83
imp 851 250
spec 252 5 839
spec 852 1 853
mp 248 854 839
= 17 254
imp 856 83
all 857
imp 858 83
= 236 17
imp 860 83
all 861
imp 862 83
imp 859 863
imp 863 859
imp 865 83
imp 864 866
spec 267 5 839
mp 865 839 839
intro 869
intro 870
mp 867 868 871
intro 872
dne 873
imp 190 863
imp 863 190
imp 876 83
imp 875 877
= 236 111
imp 879 83
all 880
imp 881 83
imp 190 882
imp 882 190
imp 884 83
imp 883 885
imp 886 83
imp 851 887
= 70 126
imp 889 83
all 890
imp 891 83
imp 190 892
imp 892 190
imp 894 83
imp 893 895
imp 896 83
imp 818 897
all 898
spec 796 5 839
spec 899 224 900
spec 888 1 901
mp 248 902 839
mp 875 839 839
intro 904
intro 905
mp 878 903 906
intro 907
dne 908
mp 190 909 839
mp 863 874 910
mp 859 839 911
intro 912
mp 191 855 913
intro 914
gen 915
intro 916
mp 838 839 917
imp 248 83
all 919
spec 548 1 839
spec 547 224 921
= 0 51
= 218 51
imp 924 83
all 925
imp 926 83
= 0 1
imp 928 83
imp 341 929
spec 188 0 839
spec 930 51 931
spec 222 0 839
mp 927 932 933
imp 851 249
spec 935 1 839
mp 248 936 839
imp 851 190
all 938
imp 859 939
imp 939 859
imp 941 83
imp 940 942
spec 832 5 839
mp 940 839 839
intro 945
intro 946
mp 943 944 947
intro 948
dne 949
mp 859 950 839
spec 938 1 951
mp 248 952 839
refl 1
law 954
subst 226 1 0 953 955
subst 928 1 51 937 956
mp 923 934 957
mp 83 839 958
intro 959
gen 960
mp 920 922 961
intro 962
dne 963
intro 964
intro 965
mp 837 918 966
intro 967
gen 968
intro 969
* 224 5
+ 17 971
+ 0 236
= 972 973
imp 974 83
all 975
imp 976 83
imp 977 83
all 978
imp 979 83
+ 111 69
+ 0 70
= 981 982
imp 983 83
all 984
imp 985 83
imp 986 83
all 987
imp 988 83
imp 527 190
all 990
imp 341 991
imp 989 992
spec 824 1 839
spec 823 0 994
spec 993 224 995
imp 262 980
spec 594 224 839
spec 997 1 998
spec 267 1 839
mp 263 839 839
intro 1001
intro 1002
mp 266 1000 1003
intro 1004
dne 1005
mp 258 1006 839
mp 262 999 1007
mp 980 996 1008
+ 51 51
= 1010 224
spec 229 51 839
= 1 224
= 1 1010
= 1010 1
+ 51 0
s 1016
= 1017 192
add0 51
law 1019
refl 1017
law 1021
subst 1018 1016 51 1020 1022
addS 51 0
law 1024
subst 1015 1017 224 1023 1025
refl 1010
law 1027
subst 1014 1010 224 1026 1028
refl 224
law 1030
subst 1013 224 1010 1029 1031
mp 1011 1012 1032
intro 1033
mp 231 1009 1034
intro 1035
mp 828 839 1036
mp 264 839 839
intro 1038
intro 1039
mp 266 1000 1040
intro 1041
dne 1042
imp 980 262
spec 312 224 839
spec 1044 1 1045
+ 111 971
= 1047 973
imp 1048 83
all 1049
imp 1050 83
imp 1051 83
all 1052
imp 1053 83
+ 126 971
+ 17 236
= 1055 1056
imp 1057 83
all 1058
imp 1059 83
imp 1060 83
all 1061
imp 1062 83
spec 938 1 839
mp 248 1064 839
+ 111 236
= 972 1066
imp 1067 83
all 1068
imp 1069 83
imp 1070 83
all 1071
imp 1072 83
= 1047 1056
imp 1074 83
all 1075
imp 1076 83
imp 1077 83
all 1078
imp 1079 83
imp 1080 1073
all 1081
spec 336 224 839
spec 1082 1 1083
spec 1081 5 1084
+ 126 236
= 972 1086
imp 1087 83
all 1088
imp 1089 83
imp 1090 83
all 1091
imp 1092 83
imp 851 1093
+ 433 275
= 298 1095
imp 1096 83
all 1097
imp 1098 83
imp 1099 83
all 1100
imp 1101 83
imp 818 1102
all 1103
spec 538 5 839
spec 1104 224 1105
spec 1094 1 1106
mp 248 1107 839
mp 1073 1085 1108
subst 1063 1 0 1065 1109
mp 1054 839 1110
intro 1111
gen 1112
mp 920 922 1113
intro 1114
dne 1115
mp 980 1046 1116
mp 262 1043 1117
intro 1118
mp 829 1037 1119
intro 1120
gen 1121
mp 833 970 1122
intro 1123
= 454 17
imp 1125 83
all 1126
imp 1127 83
= 168 126
imp 1129 83
all 1130
imp 1131 83
imp 391 103
imp 1132 1133
imp 651 1134
all 1135
spec 641 5 839
spec 1136 1 1137
spec 639 17 1138
+ 433 147
= 1140 528
imp 1141 83
all 1142
imp 1143 83
imp 1144 83
all 1145
imp 1146 83
+ 728 316
= 315 1148
imp 1149 83
all 1150
imp 1151 83
imp 1152 83
all 1153
imp 1154 83
+ 728 314
= 1156 317
imp 1157 83
all 1158
imp 1159 83
imp 1160 83
all 1161
imp 1162 83
imp 1163 324
imp 1155 1164
+ 126 729
+ 111 731
= 1166 1167
imp 1168 83
all 1169
imp 1170 83
imp 1171 83
all 1172
imp 1173 83
+ 111 729
+ 17 731
= 1175 1176
imp 1177 83
all 1178
imp 1179 83
imp 1180 83
all 1181
imp 1182 83
= 1166 1176
imp 1184 83
all 1185
imp 1186 83
imp 1187 83
all 1188
imp 1189 83
imp 1183 1190
imp 1174 1191
all 1192
all 1193
spec 663 5 839
spec 1194 1 1195
spec 661 111 1196
spec 1165 17 1197
= 1 126
imp 381 1199
= 489 433
imp 1201 83
all 1202
imp 1203 83
imp 1204 83
imp 366 1205
imp 1206 83
imp 387 1207
imp 1208 83
imp 1200 1209
imp 1210 83
= 325 1148
imp 1212 83
all 1213
imp 1214 83
imp 1215 83
all 1216
imp 1217 83
imp 1211 1218
= 1 433
imp 382 1220
= 516 728
imp 1222 83
all 1223
imp 1224 83
imp 1225 83
imp 427 1226
imp 1227 83
imp 414 1228
imp 1229 83
imp 1221 1230
imp 1231 83
v n7
+ 1233 275
= 298 1234
imp 1235 83
all 1236
imp 1237 83
imp 1238 83
all 1239
imp 1240 83
imp 1232 1241
all 1242
spec 538 111 839
spec 1243 5 1244
spec 1219 1 1245
mp 818 1246 839
mp 1102 1198 1247
mp 1147 1248 839
mp 535 1139 1249
mp 815 839 839
intro 1251
intro 1252
mp 817 839 1253
intro 1254
dne 1255
= 218 344
imp 1257 83
all 1258
imp 1259 83
= 218 431
imp 1261 83
all 1262
imp 1263 83
= 432 5
imp 1265 83
all 1266
imp 1267 83
imp 1268 341
imp 1264 1269
imp 107 341
imp 414 1271
all 1272
spec 124 51 839
spec 1273 167 1274
spec 1270 5 1275
= 2 111
imp 1277 83
all 1278
imp 1279 83
imp 96 222
spec 174 0 839
spec 1281 17 1282
spec 96 17 839
mp 1280 1283 1284
mp 1260 1276 1285
mp 1128 1286 839
mp 414 1256 1287
mp 427 839 839
intro 1289
intro 1290
mp 813 1288 1291
intro 1292
dne 1293
mp 427 1250 1294
mp 1128 1295 839
intro 1296
gen 1297
intro 1298
intro 1299
gen 1300
gen 1301
gen 1302
mp 825 1124 1303
intro 1304
+ 126 147
= 1306 299
imp 1307 83
all 1308
imp 1309 83
imp 1310 83
all 1311
imp 1312 83
+ 0 316
= 325 1314
imp 1315 83
all 1316
imp 1317 83
imp 1318 83
all 1319
imp 1320 83
imp 1321 287
spec 312 5 839
spec 1322 17 1323
+ 433 314
= 1325 317
imp 1326 83
all 1327
imp 1328 83
imp 1329 83
all 1330
imp 1331 83
+ 17 562
= 1333 575
imp 1334 83
all 1335
imp 1336 83
imp 1337 83
all 1338
imp 1339 83
imp 651 1340
all 1341
spec 336 5 839
spec 1342 1 1343
spec 334 17 1344
+ 433 316
= 325 1346
imp 1347 83
all 1348
imp 1349 83
imp 1350 83
all 1351
imp 1352 83
imp 500 1353
imp 382 1199
= 516 433
imp 1356 83
all 1357
imp 1358 83
imp 1359 83
imp 427 1360
imp 1361 83
imp 414 1362
imp 1363 83
imp 1355 1364
imp 1365 83
+ 728 275
= 298 1367
imp 1368 83
all 1369
imp 1370 83
imp 1371 83
all 1372
imp 1373 83
imp 1366 1374
all 1375
spec 538 17 839
spec 1376 5 1377
spec 1354 1 1378
mp 527 1379 839
mp 535 1345 1380
subst 1332 1 0 839 1381
mp 1313 1324 1382
intro 1383
mp 789 839 1384
imp 381 190
= 489 0
imp 1387 83
all 1388
imp 1389 83
imp 1390 83
imp 366 1391
imp 1392 83
imp 387 1393
imp 1394 83
imp 1386 1395
imp 1396 83
imp 1397 83
all 1398
imp 781 83
all 1400
imp 1401 83
spec 548 0 839
spec 1402 5 1403
= 111 0
imp 1405 190
= 218 126
imp 1407 83
all 1408
imp 1409 83
+ 316 5
= 1411 0
imp 1412 83
all 1413
imp 1414 83
imp 1415 83
imp 391 1416
imp 1417 83
imp 1410 1418
imp 1419 83
imp 1406 1420
imp 1421 83
imp 1422 190
spec 783 17 839
spec 1423 1 1424
mp 1397 1425 839
= 1325 1314
imp 1427 83
all 1428
imp 1429 83
imp 1430 83
all 1431
imp 1432 83
imp 1433 103
imp 103 1433
imp 1435 83
imp 1434 1436
= 17 126
imp 1405 1438
= 454 126
imp 1440 83
all 1441
imp 1442 83
+ 316 111
= 1444 433
imp 1445 83
all 1446
imp 1447 83
imp 1448 83
imp 1443 1449
imp 1450 83
imp 1410 1451
imp 1452 83
imp 1439 1453
imp 1454 83
+ 728 562
+ 0 565
= 1456 1457
imp 1458 83
all 1459
imp 1460 83
imp 1461 83
all 1462
imp 1463 83
imp 1464 475
imp 475 1464
imp 1466 83
imp 1465 1467
imp 1468 83
imp 1422 1469
imp 1455 1470
= 5 433
imp 692 1472
= 703 728
imp 1474 83
all 1475
imp 1476 83
imp 1477 83
imp 702 1478
imp 1479 83
imp 698 1480
imp 1481 83
imp 1473 1482
imp 1483 83
imp 692 190
= 716 0
imp 1486 83
all 1487
imp 1488 83
imp 1489 83
imp 468 1490
imp 1491 83
imp 698 1492
imp 1493 83
imp 1485 1494
imp 1495 83
+ 1233 729
+ 0 731
= 1497 1498
imp 1499 83
all 1500
imp 1501 83
imp 1502 83
all 1503
imp 1504 83
imp 1505 103
imp 103 1505
imp 1507 83
imp 1506 1508
imp 1509 83
imp 1496 1510
imp 1484 1511
all 1512
= 433 0
= 5 728
imp 1514 1515
= 218 728
imp 1517 83
all 1518
imp 1519 83
= 168 728
imp 1521 83
all 1522
imp 1523 83
+ 731 17
= 1525 1233
imp 1526 83
all 1527
imp 1528 83
imp 1529 83
imp 1524 1530
imp 1531 83
imp 1520 1532
imp 1533 83
imp 1516 1534
imp 1535 83
imp 1514 514
= 7 728
imp 1538 83
all 1539
imp 1540 83
+ 731 5
= 1542 111
imp 1543 83
all 1544
imp 1545 83
imp 1546 83
imp 1541 1547
imp 1548 83
imp 1520 1549
imp 1550 83
imp 1537 1551
imp 1552 83
v n8
* 1233 5
+ 1554 1555
* 1233 1
+ 126 1557
= 1556 1558
imp 1559 83
all 1560
imp 1561 83
imp 1562 83
all 1563
imp 1564 83
imp 1565 103
imp 103 1565
imp 1567 83
imp 1566 1568
imp 1569 83
imp 1553 1570
imp 1536 1571
all 1572
all 1573
= 728 0
imp 1575 693
= 218 1233
imp 1577 83
all 1578
imp 1579 83
= 168 1233
imp 1581 83
all 1582
imp 1583 83
+ 1557 17
= 1585 126
imp 1586 83
all 1587
imp 1588 83
imp 1589 83
imp 1584 1590
imp 1591 83
imp 1580 1592
imp 1593 83
imp 1576 1594
imp 1595 83
imp 1575 514
= 7 1233
imp 1598 83
all 1599
imp 1600 83
+ 1557 5
= 1602 111
imp 1603 83
all 1604
imp 1605 83
imp 1606 83
imp 1601 1607
imp 1608 83
imp 1580 1609
imp 1610 83
imp 1597 1611
imp 1612 83
* 1554 5
+ 433 1614
* 1554 1
+ 126 1616
= 1615 1617
imp 1618 83
all 1619
imp 1620 83
imp 1621 83
all 1622
imp 1623 83
imp 1624 103
imp 103 1624
imp 1626 83
imp 1625 1627
imp 1628 83
imp 1613 1629
imp 1596 1630
all 1631
all 1632
all 1633
spec 750 17 839
spec 1634 111 1635
spec 1574 0 1636
spec 1513 5 1637
spec 1471 1 1638
mp 764 1639 839
mp 1397 1640 839
mp 1434 839 839
intro 1642
intro 1643
mp 1437 1641 1644
intro 1645
dne 1646
= 275 126
imp 1648 83
all 1649
imp 1650 83
= 316 5
imp 1652 83
all 1653
imp 1654 83
= 1333 1457
imp 1656 83
all 1657
imp 1658 83
imp 1659 83
all 1660
imp 1661 83
imp 1655 1662
spec 594 17 839
spec 1663 111 1664
mp 1651 1665 839
mp 1433 1647 1666
subst 475 1 0 1426 1667
mp 382 839 1668
intro 1669
gen 1670
mp 1399 1404 1671
intro 1672
dne 1673
intro 1674
mp 790 1385 1675
intro 1676
intro 1677
gen 1678
gen 1679
gen 1680
mp 797 1305 1681
intro 1682
= 0 0
imp 382 1684
+ 70 0
= 1686 0
imp 1687 83
all 1688
imp 1689 83
imp 1690 83
imp 414 1691
imp 1692 83
imp 414 1693
imp 1694 83
imp 1685 1695
imp 1696 83
= 753 0
imp 1698 83
all 1699
imp 1700 83
imp 1701 83
imp 636 1702
imp 1703 83
imp 387 1704
imp 1705 83
imp 383 1706
imp 1707 83
imp 1397 103
imp 1708 1709
imp 1405 382
+ 316 17
= 1712 0
imp 1713 83
all 1714
imp 1715 83
imp 1716 83
imp 1132 1717
imp 1718 83
imp 1410 1719
imp 1720 83
imp 1711 1721
imp 1722 83
imp 1422 103
imp 1723 1724
all 1725
all 1710
all 1727
spec 769 0 839
spec 1728 5 1729
spec 1726 1 1730
spec 1710 0 1731
mp 781 1732 839
refl 0
law 1734
intro 1735
mp 1685 839 1736
mp 414 839 839
* 5 0
+ 1739 0
= 1740 0
spec 1688 0 839
* 17 0
+ 1743 0
= 1744 1
+ 0 0
add0 0
law 1747
+ 1 0
= 1744 1749
mul0 5
law 1751
refl 1740
law 1753
subst 1750 1739 0 1752 1754
subst 1745 1746 0 1748 1755
mp 1741 1742 1756
intro 1757
mp 1690 1738 1758
intro 1759
intro 1760
mp 1694 1737 1761
intro 1762
mp 1697 1733 1763
intro 1764
gen 1765
gen 1766
mp 784 1683 1767
intro 1768
imp 381 83
imp 1443 755
imp 1771 83
= 1712 433
imp 1773 83
all 1774
imp 1775 83
imp 1776 83
imp 1132 1777
imp 1778 83
= 111 17
imp 458 1774
imp 1781 83
imp 1780 83
imp 103 1783
= 432 433
imp 1785 83
all 1786
imp 1787 83
+ 314 111
= 1789 433
imp 1790 83
imp 1788 1791
imp 1792 83
+ 434 1
= 1794 728
imp 1795 83
all 1796
imp 1797 83
* 433 17
+ 1799 126
= 1800 728
imp 1801 83
imp 1798 1802
imp 1803 83
+ 562 1
= 1805 728
imp 1806 83
imp 1541 1807
imp 1808 83
= 126 1
imp 1810 83
imp 37 1811
imp 1812 83
imp 1809 1813
imp 1804 1814
s 728
+ 1816 1
= 1817 1233
imp 1818 83
all 1819
imp 1820 83
* 728 111
+ 1822 433
= 1823 1233
imp 1824 83
imp 1821 1825
imp 1826 83
+ 729 1
= 1828 1233
imp 1829 83
imp 1601 1830
imp 1831 83
= 433 1
imp 1833 83
imp 474 1834
imp 1835 83
imp 1832 1836
imp 1827 1837
all 1838
= 454 1554
imp 1840 83
all 1841
imp 1842 83
* 1233 126
+ 1844 17
= 1845 1554
imp 1846 83
imp 1843 1847
imp 1848 83
= 7 1554
imp 1850 83
all 1851
imp 1852 83
+ 1555 1
= 1854 1554
imp 1855 83
imp 1853 1856
imp 1857 83
= 126 5
imp 1859 476
imp 1860 83
imp 1858 1861
imp 1849 1862
all 1863
all 1864
v n9
= 454 1866
imp 1867 83
all 1868
imp 1869 83
* 1554 111
+ 1871 17
= 1872 1866
imp 1873 83
imp 1870 1874
imp 1875 83
= 7 1866
imp 1877 83
all 1878
imp 1879 83
+ 1614 1
= 1881 1866
imp 1882 83
imp 1880 1883
imp 1884 83
imp 1885 478
imp 1876 1886
all 1887
all 1888
all 1889
v n10
= 460 1891
imp 1892 83
imp 458 1893
imp 1894 83
= 469 1891
imp 1896 83
imp 468 1897
imp 1898 83
imp 1899 478
imp 1895 1900
all 1901
all 1902
all 1903
all 1904
spec 485 433 839
spec 1905 126 1906
spec 1890 5 1907
spec 1865 111 1908
spec 1839 1 1909
spec 1815 17 1910
mp 1793 1911 839
mp 1782 1912 839
mp 1780 839 839
intro 1914
intro 1915
mp 1784 1913 1916
intro 1917
dne 1918
intro 1919
mp 458 839 839
mp 1773 1921 839
intro 1922
mp 1782 1920 1923
mp 1780 839 1924
intro 1925
gen 1926
mp 1775 839 1927
intro 1928
dne 1929
intro 1930
mp 1776 839 839
intro 1932
intro 1933
mp 1778 839 1934
intro 1935
dne 1936
mp 1776 1931 1937
intro 1938
mp 1132 839 839
intro 1940
intro 1941
mp 1778 839 1942
intro 1943
dne 1944
mp 1132 1939 1945
intro 1946
= 5 126
imp 1405 1948
imp 1410 1779
imp 1950 83
imp 1949 1951
mp 1950 839 839
intro 1953
intro 1954
mp 1952 839 1955
intro 1956
dne 1957
= 0 111
imp 1959 83
= 2 126
imp 1961 83
all 1962
imp 1963 83
imp 929 341
imp 96 1965
spec 209 0 839
spec 1966 111 1967
spec 96 111 839
mp 1964 1968 1969
subst 190 0 111 839 1735
mp 1405 839 1971
intro 1972
mp 1960 1970 1973
mp 1410 1958 1974
mp 1779 1947 1975
intro 1976
mp 1443 839 839
mp 754 1978 839
intro 1979
mp 1772 1977 1980
mp 37 839 1981
intro 1982
gen 1983
mp 756 839 1984
intro 1985
dne 1986
intro 1987
mp 757 839 839
intro 1989
intro 1990
mp 759 839 1991
intro 1992
dne 1993
mp 757 1988 1994
intro 1995
mp 636 839 839
intro 1997
intro 1998
mp 759 839 1999
intro 2000
dne 2001
mp 636 1996 2002
intro 2003
mp 761 839 839
intro 2005
intro 2006
mp 763 839 2007
intro 2008
dne 2009
= 0 17
imp 2011 83
spec 1966 17 1967
mp 1280 2013 1284
subst 190 0 17 839 1735
mp 381 839 2015
intro 2016
mp 2012 2014 2017
mp 387 2010 2018
mp 760 2004 2019
mp 103 839 2020
intro 2021
mp 488 839 839
intro 2023
intro 2024
mp 499 839 2025
intro 2026
dne 2027
mp 381 2028 839
subst 226 1 111 2029 955
mp 752 839 839
intro 2031
intro 2032
mp 763 839 2033
intro 2034
dne 2035
mp 381 2036 839
subst 475 111 1 2030 2037
mp 103 839 2038
intro 2039
mp 1770 2022 2040
intro 2041
dne 2042
intro 2043
intro 2044
gen 2045
gen 2046
gen 2047
gen 2048
mp 770 1769 2049
intro 2050
imp 692 83
+ 126 1555
+ 17 1557
= 2053 2054
imp 2055 83
all 2056
imp 2057 83
imp 2058 83
all 2059
imp 2060 83
= 454 728
imp 2062 83
all 2063
imp 2064 83
imp 1541 475
imp 2065 2066
imp 2061 2067
+ 111 1614
+ 17 1616
= 2069 2070
imp 2071 83
all 2072
imp 2073 83
imp 2074 83
all 2075
imp 2076 83
imp 1601 103
imp 1584 2078
imp 2077 2079
all 2080
spec 641 126 839
spec 2081 5 2082
spec 2068 1 2083
= 730 1176
imp 2085 83
all 2086
imp 2087 83
imp 2088 83
all 2089
imp 2090 83
+ 433 731
= 1175 2092
imp 2093 83
all 2094
imp 2095 83
imp 2096 83
all 2097
imp 2098 83
+ 728 1557
= 2053 2100
imp 2101 83
all 2102
imp 2103 83
imp 2104 83
all 2105
imp 2106 83
+ 728 1555
= 2108 2054
imp 2109 83
all 2110
imp 2111 83
imp 2112 83
all 2113
imp 2114 83
imp 2115 2061
imp 2107 2116
+ 111 1616
= 1615 2118
imp 2119 83
all 2120
imp 2121 83
imp 2122 83
all 2123
imp 2124 83
= 1615 2070
imp 2126 83
all 2127
imp 2128 83
imp 2129 83
all 2130
imp 2131 83
imp 2077 2132
imp 2125 2133
all 2134
* 1866 5
+ 126 2136
* 1866 1
+ 111 2138
= 2137 2139
imp 2140 83
all 2141
imp 2142 83
imp 2143 83
all 2144
imp 2145 83
+ 111 2136
+ 17 2138
= 2147 2148
imp 2149 83
all 2150
imp 2151 83
imp 2152 83
all 2153
imp 2154 83
= 2137 2148
imp 2156 83
all 2157
imp 2158 83
imp 2159 83
all 2160
imp 2161 83
imp 2155 2162
imp 2146 2163
all 2164
all 2165
spec 663 126 839
spec 2166 5 2167
spec 2135 111 2168
spec 2117 1 2169
imp 1514 1199
= 1542 433
imp 2172 83
all 2173
imp 2174 83
imp 2175 83
imp 1541 2176
imp 2177 83
imp 1520 2178
imp 2179 83
imp 2171 2180
imp 2181 83
+ 17 1555
= 2183 2100
imp 2184 83
all 2185
imp 2186 83
imp 2187 83
all 2188
imp 2189 83
imp 2182 2190
spec 1243 126 1244
spec 2191 5 2192
mp 714 2193 839
mp 2099 2170 2194
+ 433 1557
= 2108 2196
imp 2197 83
all 2198
imp 2199 83
imp 2200 83
all 2201
imp 2202 83
+ 433 1555
= 2204 2054
imp 2205 83
all 2206
imp 2207 83
imp 2208 83
all 2209
imp 2210 83
imp 2211 2115
imp 2203 2212
+ 1233 1614
= 2214 2118
imp 2215 83
all 2216
imp 2217 83
imp 2218 83
all 2219
imp 2220 83
= 2214 2070
imp 2222 83
all 2223
imp 2224 83
imp 2225 83
all 2226
imp 2227 83
imp 2077 2228
imp 2221 2229
all 2230
spec 2166 111 2167
spec 2231 17 2232
spec 2213 1 2233
mp 739 2234 839
+ 17 729
= 2236 732
imp 2237 83
all 2238
imp 2239 83
imp 2240 83
all 2241
imp 2242 83
+ 111 1555
= 2244 2054
imp 2245 83
all 2246
imp 2247 83
imp 2248 83
all 2249
imp 2250 83
+ 111 1557
= 2183 2252
imp 2253 83
all 2254
imp 2255 83
imp 2256 83
all 2257
imp 2258 83
imp 2251 2259
+ 17 1614
= 2261 2118
imp 2262 83
all 2263
imp 2264 83
imp 2265 83
all 2266
imp 2267 83
imp 2077 2268
all 2269
spec 336 126 839
spec 2270 1 2271
spec 2260 17 2272
imp 1514 487
= 1542 126
imp 2275 83
all 2276
imp 2277 83
imp 2278 83
imp 1541 2279
imp 2280 83
imp 1520 2281
imp 2282 83
imp 2274 2283
imp 2284 83
= 2183 2196
imp 2286 83
all 2287
imp 2288 83
imp 2289 83
all 2290
imp 2291 83
imp 2285 2292
spec 1376 126 1377
spec 2293 1 2294
mp 727 2295 839
mp 2243 2273 2296
mp 1190 2235 2297
mp 2091 2195 2298
mp 1183 2084 2299
mp 711 839 839
intro 2301
intro 2302
mp 713 839 2303
intro 2304
dne 2305
= 0 126
imp 2307 83
= 2 433
imp 2309 83
all 2310
imp 2311 83
spec 1966 126 1967
spec 96 126 839
mp 2312 2313 2314
subst 190 0 126 839 1735
mp 692 839 2316
intro 2317
mp 2308 2315 2318
mp 698 2306 2319
mp 702 839 839
intro 2321
intro 2322
mp 709 2320 2323
intro 2324
dne 2325
mp 702 2300 2326
mp 724 839 839
intro 2328
intro 2329
mp 726 839 2330
intro 2331
dne 2332
mp 698 2333 2319
mp 468 839 839
intro 2335
intro 2336
mp 722 2334 2337
intro 2338
dne 2339
mp 468 2327 2340
mp 103 839 2341
intro 2342
mp 715 839 839
intro 2344
intro 2345
mp 726 839 2346
intro 2347
dne 2348
mp 692 2349 839
subst 226 1 17 2350 955
+ 433 675
+ 126 48
= 2352 2353
imp 2354 83
all 2355
imp 2356 83
imp 2357 83
all 2358
imp 2359 83
imp 2360 1780
imp 1780 2360
imp 2362 83
imp 2361 2363
+ 728 675
= 2365 677
imp 2366 83
all 2367
imp 2368 83
imp 2369 83
all 2370
imp 2371 83
imp 2372 1810
imp 1810 2372
imp 2374 83
imp 2373 2375
imp 2376 83
spec 690 111 839
spec 2377 17 2378
mp 2361 839 839
intro 2380
intro 2381
mp 2364 2379 2382
intro 2383
dne 2384
+ 728 69
+ 433 70
= 2386 2387
imp 2388 83
all 2389
imp 2390 83
imp 2391 83
all 2392
imp 2393 83
subst 2394 126 0 839 839
mp 2360 2385 2395
subst 1810 17 1 2351 2396
mp 694 839 839
intro 2398
intro 2399
mp 713 839 2400
intro 2401
dne 2402
mp 692 2403 839
subst 475 111 1 2397 2404
mp 103 839 2405
intro 2406
mp 2052 2343 2407
intro 2408
dne 2409
intro 2410
mp 740 839 2411
= 1175 732
imp 2413 83
all 2414
imp 2415 83
imp 2416 83
all 2417
imp 2418 83
= 730 1167
imp 2420 83
all 2421
imp 2422 83
imp 2423 83
all 2424
imp 2425 83
= 2108 1558
imp 2427 83
all 2428
imp 2429 83
imp 2430 83
all 2431
imp 2432 83
imp 2061 2115
imp 2433 2434
spec 2231 5 2232
spec 2435 17 2436
= 2183 1558
imp 2438 83
all 2439
imp 2440 83
imp 2441 83
all 2442
imp 2443 83
imp 2061 2444
spec 2270 5 2271
spec 2445 111 2446
mp 2099 2447 2194
mp 2426 2437 2448
refl 5
law 2450
subst 514 5 1 839 2451
subst 2292 1 5 2452 2296
mp 2419 2449 2453
intro 2454
mp 741 2412 2455
intro 2456
intro 2457
intro 2458
gen 2459
gen 2460
gen 2461
gen 2462
gen 2463
mp 751 2051 2464
intro 2465
* 0 17
+ 126 2467
= 2468 1
= 676 1
+ 17 0
add0 17
law 2472
= 676 112
spec 49 1 839
refl 677
law 2476
subst 2474 48 0 2475 2477
subst 2470 2471 17 2473 2478
subst 2469 677 17 2479 839
= 1 2468
+ 111 0
add0 111
law 2483
= 2468 127
spec 49 5 839
refl 676
law 2487
subst 2485 675 0 2486 2488
subst 2469 2482 111 2484 2489
subst 2481 676 111 2490 2488
subst 1810 676 17 2480 2491
mp 1780 839 2492
intro 2493
gen 2494
mp 680 839 2495
intro 2496
dne 2497
mp 37 839 2498
intro 2499
gen 2500
mp 683 839 2501
intro 2502
dne 2503
intro 2504
mp 685 839 2505
+ 126 675
= 2507 677
imp 2508 83
all 2509
imp 2510 83
imp 2511 83
all 2512
imp 2513 83
+ 17 675
= 2515 677
imp 2516 83
all 2517
imp 2518 83
imp 2519 83
all 2520
imp 2521 83
spec 673 0 839
spec 2522 5 2523
subst 2514 5 1 839 2524
intro 2525
mp 686 2506 2526
intro 2527
gen 2528
gen 2529
mp 691 2466 2530
intro 2531
+ 5 1743
+ 5 70
= 2533 2534
imp 2535 83
all 2536
imp 2537 83
spec 670 0 839
+ 1 1739
= 2540 2540
spec 2536 0 839
refl 2540
law 2543
mp 2541 2542 2544
intro 2545
mp 2538 2539 2546
intro 2547
gen 2548
gen 2549
mp 674 2532 2550
intro 2551
= 2204 1558
imp 2553 83
all 2554
imp 2555 83
imp 2556 83
all 2557
+ 433 1616
= 2214 2559
imp 2560 83
all 2561
imp 2562 83
imp 2563 83
all 2564
imp 2565 83
+ 1554 2136
+ 728 2138
= 2567 2568
imp 2569 83
all 2570
imp 2571 83
imp 2572 83
all 2573
imp 2574 83
* 1554 132
+ 1233 2576
= 2577 2559
imp 2578 83
all 2579
imp 2580 83
spec 2573 134 839
* 1233 134
+ 728 2583
* 1233 25
+ 126 2585
= 2584 2586
spec 2579 25 839
= 2577 1
* 1233 111
+ 728 2590
+ 2591 1555
* 1554 126
+ 1233 2593
* 1554 17
+ 2594 2595
= 2596 1
* 1233 17
+ 433 2598
+ 2599 1555
+ 728 1871
+ 2601 2595
= 2602 1
+ 2204 2598
+ 728 2595
+ 2605 1871
= 2606 1
+ 1558 2598
+ 1615 1871
= 2609 1
* 1 1233
* 17 1233
+ 2612 126
+ 2611 2613
* 1554 134
+ 433 2615
= 1 2616
= 2616 1
+ 2611 2612
+ 126 2619
* 5 1554
* 111 1554
+ 2621 2622
+ 433 2623
= 2624 1
+ 126 2612
+ 2611 2626
+ 433 2622
+ 2621 2628
+ 2621 1
= 2629 2630
+ 433 1
+ 1 433
= 2632 2633
spec 15 126 839
spec 2634 2612 2635
refl 2627
law 2637
subst 2631 2626 2613 2636 2638
+ 433 2630
+ 2621 2632
= 2640 2641
+ 728 8
+ 728 1
+ 5 2644
= 2643 2645
all 2646
spec 34 126 839
spec 2647 2611 2648
spec 2642 2612 2649
subst 2625 2627 2614 2639 2650
= 2616 2632
= 2615 1
* 1233 42
* 1554 623
= 2655 1
+ 1557 2598
+ 1614 1871
= 2658 1
+ 2611 2598
+ 2621 1871
= 2661 2630
* 1 1554
= 1616 2663
spec 66 1233 839
spec 2664 17 2665
refl 2660
law 2667
subst 2662 2598 2612 2666 2668
+ 1 1871
= 2658 2670
spec 2664 1 2665
refl 2657
law 2673
subst 2671 1557 2611 2672 2674
subst 2659 2660 2619 2669 2675
* 1554 8
+ 1614 1616
= 2677 2678
* 1866 8
+ 2136 2138
= 2680 2681
all 2682
spec 74 1233 839
spec 2683 1 2684
spec 2679 17 2685
subst 2656 2657 2619 2676 2686
= 2615 1616
+ 1 111
= 112 2689
spec 15 17 839
spec 2690 1 2691
refl 2585
law 2693
subst 2688 25 42 2692 2694
subst 2653 2654 2619 2687 2695
refl 2586
law 2697
subst 2652 2585 2619 2696 2698
subst 2618 2620 2614 2651 2699
subst 2617 2586 2614 2700 2698
+ 2611 126
+ 2702 2612
+ 2621 433
+ 2704 2622
= 2705 1
+ 2704 1
= 2707 2641
* 17 1866
+ 2709 5
+ 2710 1
+ 2709 8
= 2711 2712
all 2713
spec 23 2611 839
spec 2714 126 2715
spec 2708 2612 2716
subst 2706 2627 2614 2639 2717
+ 2702 2598
+ 2704 1871
= 2720 2707
refl 2719
law 2722
subst 2721 2598 2612 2666 2723
= 2609 2670
= 1615 1
+ 126 2611
spec 2634 2611 2635
= 1615 2632
refl 1558
law 2730
subst 2729 1557 2611 2672 2731
subst 2726 2727 2702 2728 2732
refl 2608
law 2734
subst 2725 1558 2702 2733 2735
subst 2610 2719 2703 2724 2736
subst 2610 2703 2614 2718 2737
subst 2610 2614 2586 2701 2738
= 2606 2670
refl 2604
law 2741
subst 2740 2204 1558 839 2742
subst 2607 2608 2586 2739 2743
* 5 1233
+ 2612 433
+ 2745 2746
= 1 2606
+ 2745 433
+ 2749 2612
* 17 1554
+ 2751 728
+ 2752 2622
= 2753 1
+ 433 2612
+ 2745 2755
+ 728 2622
+ 2751 2757
+ 2751 1
= 2758 2759
+ 1 728
= 2644 2761
spec 15 433 839
spec 2762 2612 2763
refl 2756
law 2765
subst 2760 2755 2746 2764 2766
+ 2752 1
+ 2751 2644
= 2768 2769
* 111 1866
+ 2771 5
+ 2772 1
+ 2771 8
= 2773 2774
all 2775
spec 23 2745 839
spec 2776 433 2777
spec 2770 2612 2778
subst 2754 2756 2747 2767 2779
+ 2749 2598
+ 2752 1871
= 2782 2768
refl 2781
law 2784
subst 2783 2598 2612 2666 2785
= 2605 1
+ 433 2745
spec 2762 2745 2763
= 2605 2644
spec 2664 5 2665
refl 2204
law 2792
subst 2790 1555 2745 2791 2793
subst 2787 2788 2749 2789 2794
subst 2740 2204 2749 2795 2742
subst 2607 2781 2750 2786 2796
subst 2607 2750 2747 2780 2797
subst 2748 2604 2747 2798 2742
+ 2746 2745
+ 2622 728
+ 2801 2751
= 2802 1
+ 2612 2749
+ 2622 2759
+ 2622 1
+ 2751 2806
= 2805 2807
* 126 1866
+ 2809 8
+ 2809 1
+ 5 2811
= 2810 2812
all 2813
spec 34 2612 839
spec 2814 2745 2815
spec 2808 433 2816
+ 2612 2788
+ 728 2751
+ 2622 2819
= 2820 2806
refl 2818
law 2822
subst 2821 2788 2749 2789 2823
+ 2801 1
+ 2622 2644
= 2825 2826
+ 2809 5
+ 2828 1
= 2829 2810
all 2830
spec 23 2612 839
spec 2831 433 2832
spec 2827 2745 2833
subst 2803 2818 2804 2824 2834
subst 2803 2804 2747 2817 2835
+ 2746 1555
+ 2801 2595
= 2838 2825
refl 2837
law 2840
subst 2839 1555 2745 2791 2841
+ 1 2595
= 2602 2843
= 2601 1
= 2601 2644
refl 2599
law 2847
subst 2846 2598 2612 2666 2848
subst 2845 2755 2746 2764 2849
refl 2600
law 2851
subst 2844 2599 2746 2850 2852
subst 2603 2837 2800 2842 2853
subst 2603 2800 2747 2836 2854
subst 2603 2747 2604 2799 2855
subst 2603 2604 2586 2744 2856
= 2596 2843
refl 2592
law 2859
subst 2858 2591 2599 839 2860
subst 2597 2600 2586 2857 2861
* 111 1233
+ 2863 728
+ 2745 2864
= 1 2596
+ 2864 2745
* 126 1554
+ 2868 1233
+ 2869 2751
= 2870 1
+ 2745 728
+ 2863 2872
+ 2868 2759
+ 2868 1
+ 2751 2875
= 2874 2876
* 433 1866
+ 2878 8
+ 2878 1
+ 5 2880
= 2879 2881
all 2882
spec 34 2863 839
spec 2883 2745 2884
spec 2877 728 2885
+ 728 2745
+ 2863 2887
+ 1233 2751
+ 2868 2889
= 2890 2875
+ 1233 1
+ 1 1233
= 2892 2893
spec 15 728 839
spec 2894 2745 2895
refl 2888
law 2897
subst 2891 2887 2872 2896 2898
+ 2869 1
+ 2868 2892
= 2900 2901
+ 2878 5
+ 2903 1
= 2904 2879
all 2905
spec 23 2863 839
spec 2906 728 2907
spec 2902 2745 2908
subst 2871 2888 2873 2899 2909
subst 2871 2873 2865 2886 2910
+ 2864 1555
+ 2869 2595
= 2913 2900
refl 2912
law 2915
subst 2914 1555 2745 2791 2916
= 2594 1
+ 728 2863
spec 2894 2863 2895
= 2594 2892
spec 2664 111 2665
refl 2591
law 2923
subst 2921 2590 2863 2922 2924
subst 2918 2919 2864 2920 2925
subst 2858 2591 2864 2926 2860
subst 2597 2912 2867 2917 2927
subst 2597 2867 2865 2911 2928
subst 2866 2592 2865 2929 2860
+ 2745 2863
+ 728 2931
+ 2751 2868
+ 1233 2933
= 2934 1
+ 2745 2919
+ 1233 2868
+ 2751 2937
= 2938 2759
refl 2936
law 2940
subst 2939 2919 2864 2920 2941
+ 1233 2759
+ 2751 2892
= 2943 2944
+ 1554 8
+ 1554 1
+ 5 2947
= 2946 2948
all 2949
spec 34 728 839
spec 2950 2745 2951
spec 2945 2863 2952
subst 2935 2936 2865 2942 2953
= 2577 2892
= 2576 1
* 1233 623
* 1554 561
= 2958 1
+ 1555 2590
+ 2595 2593
= 2961 1
+ 2745 2590
+ 2751 2593
= 2964 2759
refl 2963
law 2966
subst 2965 2590 2863 2922 2967
+ 1 2593
= 2961 2969
refl 2960
law 2971
subst 2970 1555 2745 2791 2972
subst 2962 2963 2931 2968 2973
* 1554 25
+ 2595 1616
= 2975 2976
spec 2683 5 2684
spec 2977 111 2978
subst 2959 2960 2931 2974 2979
= 2576 1616
+ 1 126
= 127 2982
spec 15 111 839
spec 2983 5 2984
refl 2583
law 2986
subst 2981 134 623 2985 2987
subst 2956 2957 2931 2980 2988
refl 2584
law 2990
subst 2955 2583 2931 2989 2991
subst 2589 2932 2865 2954 2992
subst 2589 2865 2592 2930 2993
subst 2589 2592 2586 2862 2994
mp 2587 2588 2995
intro 2996
mp 2581 2582 2997
intro 2998
mp 2575 839 2999
intro 3000
gen 3001
mp 2555 839 3002
intro 3003
dne 3004
mp 2566 839 3005
intro 3006
gen 3007
mp 2558 839 3008
intro 3009
dne 3010
mp 2433 839 3011
intro 3012
gen 3013
mp 578 839 3014
intro 3015
dne 3016
mp 2426 839 3017
intro 3018
gen 3019
mp 581 839 3020
intro 3021
dne 3022
intro 3023
intro 3024
gen 3025
gen 3026
gen 3027
gen 3028
mp 664 2552 3029
intro 3030
= 8 111
imp 3032 83
all 3033
imp 3034 83
imp 3035 475
imp 120 3036
spec 213 5 839
spec 3037 1 3038
+ 5 126
= 454 3040
imp 3041 83
all 3042
imp 3043 83
imp 3044 120
imp 658 3045
+ 5 433
= 168 3047
imp 3048 83
all 3049
imp 3050 83
imp 3051 107
imp 1183 3052
all 3053
spec 631 17 839
spec 3054 5 3055
spec 3046 1 3056
mp 324 3057 839
= 112 623
imp 3059 83
all 3060
imp 3061 83
= 127 5
imp 3063 83
all 3064
imp 3065 83
= 454 5
imp 3067 83
all 3068
imp 3069 83
imp 3066 3070
imp 1443 3071
= 432 17
imp 3073 83
all 3074
imp 3075 83
imp 107 1268
imp 3076 3077
all 3078
spec 124 6 839
spec 3079 17 3080
spec 3072 42 3081
mp 636 3082 839
= 25 42
spec 3060 1 839
mp 3084 3085 2692
intro 3086
mp 3062 3083 3087
mp 627 3058 3088
mp 107 3039 3089
= 7 564
imp 3091 83
all 3092
imp 3093 83
= 168 3040
imp 3095 83
all 3096
imp 3097 83
imp 3098 107
imp 651 3099
spec 3054 1 3055
spec 3100 5 3101
+ 126 565
= 1333 3103
imp 3104 83
all 3105
imp 3106 83
imp 3107 83
all 3108
imp 3109 83
imp 658 3110
= 2236 1167
imp 3112 83
all 3113
imp 3114 83
imp 3115 83
all 3116
imp 3117 83
imp 1183 3118
all 3119
spec 336 17 839
spec 3120 5 3121
spec 3111 1 3122
mp 324 3123 839
mp 333 3102 3124
= 112 564
imp 3126 83
all 3127
imp 3128 83
imp 3066 185
imp 1132 3130
+ 5 17
imp 107 3070
imp 1128 3133
all 3134
spec 124 192 839
spec 3135 17 3136
spec 3131 3132 3137
mp 366 3138 839
= 18 3132
spec 3127 5 839
spec 2690 5 2691
mp 3140 3141 3142
intro 3143
mp 3129 3139 3144
mp 3094 3125 3145
mp 203 3090 3146
intro 3147
intro 3148
intro 3149
gen 3150
gen 3151
gen 3152
mp 642 3031 3153
intro 3154
= 168 17
imp 3156 83
all 3157
imp 3158 83
spec 180 5 839
+ 623 1
= 3161 17
imp 3162 83
all 3163
imp 3164 83
= 454 561
imp 3166 83
all 3167
imp 3168 83
+ 561 1
= 3170 5
imp 3171 83
all 3172
imp 3173 83
imp 3174 3070
imp 3169 3175
spec 3079 42 3080
spec 3176 5 3177
mp 627 3178 839
imp 185 3174
imp 651 3180
+ 17 433
+ 3182 1
= 3183 5
imp 3184 83
all 3185
imp 3186 83
imp 185 3187
imp 1183 3188
all 3189
spec 621 17 839
spec 3190 1 3191
spec 3181 5 3192
mp 333 3193 3124
imp 120 83
imp 3195 366
spec 429 5 839
spec 3196 1 3197
mp 199 3198 839
mp 427 3194 3199
mp 3165 3179 3200
mp 3159 3160 3201
intro 3202
dne 3203
intro 3204
intro 3205
gen 3206
gen 3207
gen 3208
mp 632 3155 3209
intro 3210
= 25 167
imp 3212 83
all 3213
imp 3214 83
= 112 344
imp 3216 83
all 3217
imp 3218 83
imp 3070 120
imp 3219 3220
= 127 17
imp 3222 83
all 3223
imp 3224 83
imp 107 3066
imp 3225 3226
all 3227
spec 124 5 839
spec 3228 6 3229
spec 3221 1 3230
spec 101 5 839
mp 3215 3231 3232
mp 185 3233 839
+ 111 126
+ 3235 1
= 3236 17
imp 3237 83
all 3238
imp 3239 83
= 158 17
imp 3241 83
all 3242
imp 3243 83
= 3236 134
imp 3245 83
all 3246
imp 3247 83
+ 126 433
+ 3249 1
= 3250 132
imp 3251 83
all 3252
imp 3253 83
= 133 5
imp 3255 83
all 3256
imp 3257 83
= 3250 5
imp 3259 83
all 3260
imp 3261 83
imp 3258 3262
imp 3254 3263
+ 433 728
+ 3265 1
= 3266 17
imp 3267 83
all 3268
imp 3269 83
= 3266 5
imp 3271 83
all 3272
imp 3273 83
imp 107 3274
imp 3270 3275
all 3276
spec 124 564 839
spec 3277 25 3278
spec 3264 5 3279
= 112 111
imp 3281 83
all 3282
imp 3283 83
= 127 126
imp 3285 83
all 3286
imp 3287 83
= 2632 5
imp 3289 83
all 3290
imp 3291 83
+ 126 5
= 3250 3293
imp 3294 83
all 3295
imp 3296 83
imp 3292 3297
imp 3288 3298
= 2632 433
imp 3300 83
all 3301
imp 3302 83
+ 433 17
+ 3304 1
+ 433 5
= 3305 3306
imp 3307 83
all 3308
imp 3309 83
imp 107 3310
imp 3303 3311
all 3312
= 2644 111
imp 3314 83
all 3315
imp 3316 83
+ 728 17
+ 3318 1
= 3319 134
imp 3320 83
all 3321
imp 3322 83
imp 107 3323
imp 3317 3324
all 3325
all 3326
spec 143 17 839
spec 3327 17 3328
spec 3313 111 3329
spec 3299 1 3330
spec 91 17 839
mp 3284 3331 3332
= 565 5
imp 3334 83
all 3335
imp 3336 83
imp 191 3292
imp 3337 3338
spec 559 111 839
spec 3339 1 3340
+ 132 565
= 574 3342
imp 3343 83
all 3344
imp 3345 83
imp 3346 83
all 3347
imp 3348 83
imp 3349 1655
imp 1655 3349
imp 3351 83
imp 3350 3352
+ 3304 731
= 730 3354
imp 3355 83
all 3356
imp 3357 83
imp 3358 83
all 3359
imp 3360 83
imp 3361 3337
imp 3337 3361
imp 3363 83
imp 3362 3364
imp 3365 83
+ 596 1557
= 2244 3367
imp 3368 83
all 3369
imp 3370 83
imp 3371 83
all 3372
imp 3373 83
= 731 5
imp 3375 83
all 3376
imp 3377 83
imp 3374 3378
imp 3378 3374
imp 3380 83
imp 3379 3381
imp 3382 83
all 3383
spec 611 111 839
spec 3384 17 3385
spec 3366 1 3386
mp 3350 839 839
intro 3388
intro 3389
mp 3353 3387 3390
intro 3391
dne 3392
= 1 134
refl 25
law 3395
subst 3394 25 5 839 3396
subst 2091 5 25 3397 839
mp 3349 3393 3398
mp 1655 3341 3399
mp 191 3400 839
mp 3066 3333 3401
mp 3248 3280 3402
= 134 1
imp 3404 3258
spec 109 25 839
spec 3405 5 3406
mp 104 3407 839
mp 3244 3403 3408
intro 3409
= 111 1
imp 3411 83
imp 1268 3412
spec 188 17 839
spec 3413 5 3414
mp 1128 3415 839
= 2482 1
= 2482 112
subst 226 1 0 839 955
refl 2471
law 3420
subst 3418 0 1 3419 3421
subst 3417 25 5 839 3422
= 1 2482
subst 3424 2471 17 2473 3421
subst 3411 2471 5 3423 3425
mp 37 3416 3426
intro 3427
mp 191 3410 3428
mp 3240 839 3429
intro 3430
gen 3431
mp 106 3234 3432
intro 3433
dne 3434
intro 3435
intro 3436
gen 3437
gen 3438
gen 3439
mp 622 3211 3440
intro 3441
imp 1662 1655
spec 312 17 839
spec 3443 1 3444
+ 596 314
+ 2482 316
= 3446 3447
imp 3448 83
all 3449
imp 3450 83
imp 3451 83
all 3452
imp 3453 83
+ 564 562
+ 2471 565
= 3455 3456
imp 3457 83
all 3458
imp 3459 83
imp 3460 83
all 3461
imp 3462 83
= 643 1457
imp 3464 83
all 3465
imp 3466 83
imp 3467 83
all 3468
imp 3469 83
imp 3463 3470
+ 561 729
+ 564 731
= 3472 3473
imp 3474 83
all 3475
imp 3476 83
imp 3477 83
all 3478
imp 3479 83
imp 3480 1174
all 3481
+ 561 1555
+ 564 1557
= 3483 3484
imp 3485 83
all 3486
imp 3487 83
imp 3488 83
all 3489
imp 3490 83
= 2053 2252
imp 3492 83
all 3493
imp 3494 83
imp 3495 83
all 3496
imp 3497 83
imp 3491 3498
all 3499
all 3500
spec 586 17 839
spec 3501 1 3502
spec 3482 0 3503
spec 3471 5 3504
+ 126 111
+ 3506 562
= 3507 644
imp 3508 83
all 3509
imp 3510 83
imp 3511 83
all 3512
imp 3513 83
+ 5 0
= 1 2471
add0 5
law 3517
refl 3515
law 3519
subst 3516 3515 5 3518 3520
refl 8
law 3522
spec 3111 8 3122
mp 604 3524 839
subst 3110 8 8 3523 3525
subst 3514 5 3515 3521 3526
mp 3454 3505 3527
mp 1321 3445 3528
intro 3529
mp 605 839 3530
= 3446 326
imp 3532 83
all 3533
imp 3534 83
imp 3535 83
all 3536
imp 3537 83
+ 3506 565
= 1333 3539
imp 3540 83
all 3541
imp 3542 83
imp 3543 83
all 3544
imp 3545 83
imp 3514 3546
spec 3120 8 3121
spec 3547 5 3548
+ 126 0
+ 3550 565
= 1333 3551
imp 3552 83
all 3553
imp 3554 83
imp 3555 83
all 3556
imp 3557 83
imp 3470 3463
imp 1174 3480
all 3560
imp 3498 3491
all 3562
all 3563
spec 591 17 839
spec 3564 1 3565
spec 3561 0 3566
spec 3559 5 3567
spec 1663 1 1664
mp 287 3569 839
mp 1321 3568 3570
subst 3558 8 8 3523 3571
subst 3514 3515 5 3518 3572
mp 3538 3549 3573
intro 3574
mp 606 3531 3575
intro 3576
gen 3577
gen 3578
gen 3579
mp 612 3442 3580
intro 3581
= 315 1314
imp 3583 83
all 3584
imp 3585 83
imp 3586 83
all 3587
imp 3588 83
* 111 0
+ 17 3590
= 3591 299
imp 3592 83
all 3593
imp 3594 83
spec 3587 0 839
= 2533 982
spec 3593 1 839
= 3591 1
= 147 1
* 1 17
+ 0 147
= 1 3602
= 3602 1
+ 0 3601
spec 3 3601 839
= 3602 2
* 1 111
= 275 3608
spec 66 17 839
spec 3609 1 3610
refl 982
law 3612
subst 3607 70 3601 3611 3613
subst 3604 3605 3601 3606 3614
subst 3603 982 3601 3615 3613
subst 3600 3601 982 3616 3611
= 1 147
refl 70
law 3619
subst 3618 70 5 839 3620
subst 475 70 982 3617 3621
= 3591 25
mul0 17
law 3624
refl 2533
law 3626
subst 3623 1743 0 3625 3627
subst 3599 3515 5 3518 3628
subst 3599 5 982 3622 3629
mp 3597 3598 3630
intro 3631
mp 3595 3596 3632
intro 3633
mp 3589 839 3634
intro 3635
gen 3636
mp 309 839 3637
intro 3638
dne 3639
intro 3640
gen 3641
gen 3642
mp 595 3582 3643
intro 3644
+ 111 433
+ 3646 729
+ 3235 731
= 3647 3648
imp 3649 83
all 3650
imp 3651 83
imp 3652 83
all 3653
imp 3654 83
+ 126 728
+ 3656 1555
+ 3249 1557
= 3657 3658
imp 3659 83
all 3660
imp 3661 83
imp 3662 83
all 3663
imp 3664 83
* 728 17
+ 3646 3666
= 3667 3648
imp 3668 83
all 3669
imp 3670 83
spec 3663 5 839
spec 3669 1 839
= 3667 1
+ 17 574
+ 433 3666
+ 111 3676
= 3677 1
+ 17 575
+ 111 1166
= 3680 1
* 1 433
+ 3682 564
+ 3235 729
= 1 3684
= 3684 1
+ 564 3682
* 5 728
+ 3235 3688
= 3689 1
+ 3682 111
+ 17 3691
+ 3688 1
+ 111 3693
+ 3688 112
= 3694 3695
+ 126 8
+ 5 127
= 3697 3698
all 3699
spec 34 17 839
spec 3700 3682 3701
spec 3696 111 3702
+ 111 3682
+ 17 3704
+ 126 3688
+ 111 3706
= 3707 112
spec 2983 3682 2984
refl 3705
law 3710
subst 3708 3704 3691 3709 3711
+ 111 127
= 3236 3713
+ 3293 1
= 3715 3697
all 3716
spec 23 17 839
spec 3717 111 3718
spec 3714 3682 3719
subst 3690 3705 3692 3712 3720
subst 3690 3692 3683 3703 3721
= 3684 3236
* 1 728
= 731 3724
spec 66 433 839
spec 3725 1 3726
refl 566
law 3728
subst 3723 565 3682 3727 3729
subst 3686 3687 3683 3722 3730
subst 3685 566 3683 3731 3729
= 3680 112
= 1166 1
= 1166 127
refl 575
law 3736
subst 3735 565 3682 3727 3737
subst 3734 3704 3691 3709 3738
refl 3679
law 3740
subst 3733 575 3691 3739 3741
subst 3681 3692 3683 3703 3742
subst 3681 3683 566 3732 3743
= 3677 112
refl 3675
law 3746
subst 3745 574 575 839 3747
subst 3678 3679 566 3744 3748
* 5 433
+ 3750 561
= 1 3677
+ 3750 126
+ 17 3753
* 17 728
+ 3755 1
+ 111 3756
+ 3755 112
= 3757 3758
spec 3700 3750 3701
spec 3759 126 3760
= 3676 1
+ 126 3750
spec 2634 3750 2635
= 3676 2632
spec 3725 5 3726
refl 574
law 3767
subst 3765 562 3750 3766 3768
subst 3762 3763 3753 3764 3769
subst 3745 574 3753 3770 3747
subst 3678 3754 3751 3761 3771
subst 3752 3675 3751 3772 3747
+ 561 3750
+ 3646 3755
= 3775 1
+ 17 3763
+ 433 3755
+ 111 3778
= 3779 112
refl 3777
law 3781
subst 3780 3763 3753 3764 3782
+ 3646 1
+ 111 2632
= 3784 3785
spec 3717 126 3718
spec 3786 3750 3787
subst 3776 3777 3754 3783 3788
subst 3776 3754 3751 3761 3789
= 3667 3784
refl 563
law 3792
subst 3791 562 3750 3766 3793
subst 3674 3774 3751 3790 3794
subst 3674 3751 3675 3773 3795
subst 3674 3675 566 3749 3796
mp 567 3673 3797
intro 3798
mp 3671 3672 3799
intro 3800
mp 3665 839 3801
intro 3802
gen 3803
mp 578 839 3804
intro 3805
dne 3806
mp 3655 839 3807
intro 3808
gen 3809
mp 581 839 3810
intro 3811
dne 3812
intro 3813
gen 3814
gen 3815
gen 3816
gen 3817
mp 592 3645 3818
intro 3819
= 3676 732
imp 3821 83
all 3822
imp 3823 83
spec 2201 5 839
spec 3822 1 839
= 3675 3679
+ 1 3676
+ 1 1166
= 3828 3829
= 3676 1166
imp 3830 3831
+ 1 2591
= 3833 13
= 2591 5
imp 3834 3835
all 3836
spec 46 574 839
spec 3837 575 3838
spec 3832 17 3839
= 1 3680
subst 3841 3679 3683 3743 3741
subst 3686 3683 3679 3842 3731
subst 3674 566 3679 3843 839
= 1 3667
subst 3845 563 3751 3795 3793
subst 3678 3751 563 3846 3772
subst 3678 563 3679 3844 3847
mp 3827 3840 3848
mp 576 3826 3849
intro 3850
mp 3824 3825 3851
intro 3852
mp 2203 839 3853
intro 3854
gen 3855
mp 569 839 3856
intro 3857
dne 3858
mp 739 839 3859
intro 3860
gen 3861
mp 572 839 3862
intro 3863
dne 3864
intro 3865
gen 3866
gen 3867
gen 3868
gen 3869
mp 587 3820 3870
intro 3871
+ 147 1
= 3873 17
imp 3874 83
all 3875
imp 3876 83
= 112 147
imp 3878 83
all 3879
imp 3880 83
= 127 145
imp 3882 83
all 3883
imp 3884 83
= 146 5
imp 3886 83
all 3887
imp 3888 83
imp 3889 3066
imp 3885 3890
= 2632 17
imp 3892 83
all 3893
imp 3894 83
imp 107 3292
imp 3895 3896
all 3897
spec 124 17 839
spec 3898 70 3899
spec 3891 5 3900
= 127 314
imp 3902 83
all 3903
imp 3904 83
imp 341 3905
spec 555 17 839
spec 3906 1 3907
spec 1966 1 1967
spec 96 1 839
mp 96 3909 3910
subst 190 0 1 839 1735
mp 190 839 3912
intro 3913
mp 929 3911 3914
mp 341 3908 3915
mp 3881 3901 3916
imp 3600 3889
spec 109 70 839
spec 3918 5 3919
mp 307 3920 839
mp 3877 3917 3921
intro 3922
= 147 275
subst 3924 1 0 839 3620
subst 3600 1743 0 3625 3925
subst 475 70 0 3926 3621
mp 382 839 3927
intro 3928
mp 191 3923 3929
mp 116 839 3930
intro 3931
gen 3932
mp 309 839 3933
intro 3934
dne 3935
intro 3936
intro 3937
gen 3938
gen 3939
mp 560 3872 3940
intro 3941
* 17 51
+ 3943 1
= 3944 69
imp 3945 83
all 3946
imp 3947 83
= 25 3943
imp 3949 83
all 3950
imp 3951 83
* 111 51
= 112 3953
imp 3954 83
all 3955
imp 3956 83
+ 3953 1
= 3958 5
imp 3959 83
all 3960
imp 3961 83
imp 3962 120
imp 3957 3963
* 5 51
spec 3228 3965 3229
spec 3964 59 3966
= 5 3965
imp 475 120
spec 109 5 839
spec 3969 3965 3970
= 1 3943
spec 53 5 839
refl 3965
law 3974
subst 3972 3965 5 3973 3975
mp 3968 3971 3976
mp 3952 3967 3977
= 25 17
imp 3979 83
all 3980
imp 3981 83
= 3958 147
imp 3983 83
all 3984
imp 3985 83
imp 341 3986
imp 3284 3987
= 146 314
imp 3989 83
all 3990
imp 3991 83
imp 107 3992
imp 3288 3993
all 3994
= 2632 111
imp 3996 83
all 3997
imp 3998 83
+ 1799 1
= 4000 147
imp 4001 83
all 4002
imp 4003 83
imp 107 4004
imp 3999 4005
all 4006
all 4007
spec 156 5 839
spec 4008 5 4009
spec 3995 51 4010
spec 3988 1 4011
spec 91 5 839
mp 3982 4012 4013
mp 341 4014 839
mp 3948 3978 4015
intro 4016
gen 4017
gen 4018
mp 556 3942 4019
intro 4020
= 367 126
imp 4022 83
imp 366 4023
imp 4024 83
imp 4025 83
all 4026
imp 4027 83
imp 4028 83
all 4029
imp 4030 83
imp 341 4031
spec 379 5 839
spec 4032 1 4033
mp 341 4034 3915
imp 500 83
all 4036
imp 4037 83
imp 1405 1199
= 1411 433
imp 4040 83
all 4041
imp 4042 83
imp 4043 83
imp 391 4044
imp 4045 83
imp 1410 4046
imp 4047 83
imp 4039 4048
imp 4049 83
imp 4050 83
all 4051
imp 4052 83
spec 4051 1 839
imp 397 4050
imp 692 1220
= 716 728
imp 4057 83
all 4058
imp 4059 83
imp 4060 83
imp 468 4061
imp 4062 83
imp 698 4063
imp 4064 83
imp 4056 4065
imp 4066 83
imp 473 4067
all 4068
= 367 728
imp 4070 83
imp 366 4071
imp 4072 83
= 1 728
imp 381 4074
= 489 1233
imp 4076 83
all 4077
imp 4078 83
imp 4079 83
imp 366 4080
imp 4081 83
imp 387 4082
imp 4083 83
imp 4075 4084
imp 4085 83
imp 4073 4086
all 4087
all 4088
spec 543 111 839
spec 4089 17 4090
spec 4069 5 4091
spec 4055 1 4092
mp 371 4093 839
mp 500 4054 4094
intro 4095
mp 4053 839 4096
intro 4097
gen 4098
mp 373 839 4099
intro 4100
dne 4101
mp 4038 839 4102
intro 4103
gen 4104
mp 376 4035 4105
intro 4106
dne 4107
mp 547 839 4108
intro 4109
= 5 5
imp 190 4111
+ 59 17
= 4113 17
imp 4114 83
all 4115
imp 4116 83
imp 4117 83
imp 185 4118
imp 4119 83
imp 341 4120
imp 4121 83
imp 4112 4122
imp 4123 83
spec 545 5 839
intro 2451
mp 4112 839 4126
spec 930 1 931
mp 341 4128 839
mp 928 4129 3419
intro 4130
dne 4131
intro 4132
mp 4121 4127 4133
intro 4134
mp 4124 4125 4135
intro 4136
mp 547 839 4137
intro 4138
mp 191 4110 4139
intro 4140
dne 4141
gen 4142
gen 4143
mp 549 4021 4144
intro 4145
spec 930 17 931
= 218 167
imp 4148 83
all 4149
imp 4150 83
imp 185 341
imp 4151 4152
spec 1273 192 1274
spec 4153 17 4154
spec 1281 1 1282
mp 96 4156 3910
mp 222 4155 4157
mp 366 839 839
intro 4159
intro 4160
mp 370 839 4161
intro 4162
dne 4163
mp 366 4158 4164
mp 387 4147 4165
refl 17
law 4167
subst 487 17 0 839 4168
mp 2011 4166 4169
intro 4170
dne 4171
intro 4172
mp 488 839 4173
mp 366 839 4164
spec 491 5 839
mp 368 839 839
intro 4177
intro 4178
mp 370 839 4179
intro 4180
dne 4181
mp 368 4176 4182
intro 4183
mp 493 4175 4184
intro 4185
intro 4186
mp 497 4174 4187
intro 4188
intro 4189
gen 4190
gen 4191
gen 4192
gen 4193
mp 544 4146 4194
intro 4195
= 3873 126
imp 4197 83
imp 391 4198
imp 4199 83
imp 4200 83
all 4201
imp 4202 83
imp 387 4203
imp 4204 83
imp 1386 4205
imp 4206 83
imp 4207 83
all 4208
= 367 433
imp 4210 83
imp 366 4211
imp 4212 83
imp 4213 83
all 4214
imp 4215 83
imp 414 4216
imp 4217 83
imp 410 4218
imp 4219 83
imp 4220 83
all 4221
imp 4222 83
spec 422 17 839
spec 4223 5 4224
= 315 1346
imp 4226 83
all 4227
imp 4228 83
imp 4229 83
all 4230
imp 4231 83
spec 4230 1 839
+ 111 1743
= 2534 4234
spec 530 0 839
= 298 1
+ 147 17
= 4238 1
+ 126 3590
= 1 4240
= 4240 1
= 4240 127
refl 4234
law 4244
subst 4243 1743 0 3625 4245
subst 4242 2482 111 2484 4246
subst 4241 4234 111 4247 4245
= 146 433
imp 4249 83
imp 468 4250
imp 4251 83
imp 4252 83
all 4253
imp 4254 83
imp 1410 4255
imp 4256 83
imp 1711 4257
imp 4258 83
imp 4050 4197
imp 4259 4260
imp 692 382
= 4000 728
imp 4263 83
imp 1541 4264
imp 4265 83
imp 4266 83
all 4267
imp 4268 83
imp 698 4269
imp 4270 83
imp 4262 4271
imp 4272 83
imp 4067 470
imp 4273 4274
all 4275
= 393 1233
imp 4277 83
imp 391 4278
imp 4279 83
imp 4280 83
all 4281
imp 4282 83
imp 387 4283
imp 4284 83
imp 383 4285
imp 4286 83
imp 4086 4070
imp 4287 4288
all 4289
all 4290
spec 512 111 839
spec 4291 17 4292
spec 4276 1 4293
spec 4261 5 4294
mp 4207 4295 839
mp 764 4296 839
subst 4239 111 4234 4248 4297
+ 3601 5
= 1 4238
= 4238 42
refl 516
law 4302
subst 4301 70 3601 3611 4303
subst 4300 516 4299 4304 4303
+ 5 3601
spec 15 5 839
spec 3084 3601 4307
= 298 25
refl 2534
law 4310
subst 4309 70 3601 3611 4311
subst 4237 4306 4299 4308 4312
subst 4237 4299 516 4305 4313
subst 4237 516 4234 4298 4314
mp 4235 4236 4315
intro 4316
mp 532 4233 4317
intro 4318
mp 4232 839 4319
intro 4320
gen 4321
mp 4209 4225 4322
intro 4323
dne 4324
intro 4325
gen 4326
gen 4327
gen 4328
mp 539 4196 4329
intro 4330
imp 1405 381
+ 459 1
= 4333 433
imp 4334 83
imp 468 4335
imp 4336 83
imp 4337 83
all 4338
imp 4339 83
imp 1410 4340
imp 4341 83
imp 4332 4342
imp 4343 83
imp 4050 397
imp 4344 4345
imp 1410 4346
imp 4067 473
imp 4273 4348
imp 698 4349
all 4350
imp 4086 4073
imp 4287 4352
imp 387 4353
all 4354
all 4355
spec 506 111 839
spec 4356 17 4357
spec 4351 5 4358
spec 4347 1 4359
mp 387 4360 2018
mp 404 4361 839
mp 500 4362 839
mp 370 4363 4179
intro 4364
dne 4365
mp 368 839 4366
intro 4367
+ 392 5
= 4369 1
spec 3 1 839
= 4369 13
= 392 1
= 392 3601
refl 69
law 4375
subst 4374 17 0 839 4376
subst 4373 675 0 2486 4377
refl 367
law 4379
subst 4372 69 0 4378 4380
subst 4370 2 1 4371 4381
subst 4370 1 111 2029 4382
mp 368 839 4383
intro 4384
mp 1770 4368 4385
intro 4386
dne 4387
intro 4388
intro 4389
gen 4390
gen 4391
gen 4392
gen 4393
mp 513 4331 4394
intro 4395
mp 401 839 839
intro 4397
intro 4398
mp 403 839 4399
intro 4400
dne 4401
mp 387 4402 839
= 4369 126
imp 4404 83
imp 1132 4405
imp 4406 83
* 433 126
+ 4408 1
= 4409 728
imp 4410 83
imp 1541 4411
imp 4412 83
= 5 17
imp 4414 83
imp 3411 4415
+ 459 5
= 4417 433
imp 4418 83
imp 702 4419
imp 4420 83
+ 4408 17
= 4422 728
imp 4423 83
imp 2065 4424
imp 4425 83
imp 1809 1861
imp 4426 4427
= 432 1233
imp 4429 83
all 4430
imp 4431 83
* 728 433
+ 4433 111
= 4434 1233
imp 4435 83
imp 4432 4436
imp 4437 83
= 433 5
imp 4439 3412
imp 4440 83
imp 1832 4441
imp 4438 4442
all 4443
* 1233 728
+ 4445 17
= 4446 1554
imp 4447 83
imp 1843 4448
imp 4449 83
= 728 5
imp 4451 476
imp 4452 83
imp 1858 4453
imp 4450 4454
all 4455
all 4456
spec 1890 111 1907
spec 4457 5 4458
spec 4444 1 4459
spec 4428 17 4460
mp 4421 4461 839
mp 1782 4462 839
mp 4414 839 839
intro 4464
intro 4465
mp 4416 4463 4466
intro 4467
dne 4468
subst 4413 5 17 4469 839
intro 4470
mp 1782 4471 1923
mp 464 839 4472
intro 4473
gen 4474
mp 1775 839 4475
intro 4476
dne 4477
intro 4478
mp 1776 4479 1937
intro 4480
mp 1132 4481 1945
intro 4482
mp 1410 1958 839
mp 1779 4483 4484
intro 4485
mp 394 839 839
intro 4487
intro 4488
mp 396 839 4489
intro 4490
dne 4491
mp 394 4486 4492
intro 4493
mp 391 839 839
intro 4495
intro 4496
mp 396 839 4497
intro 4498
dne 4499
mp 391 4494 4500
intro 4501
mp 397 4502 839
mp 4407 839 4503
intro 4504
gen 4505
mp 399 4403 4506
intro 4507
dne 4508
intro 4509
intro 4510
intro 4511
gen 4512
gen 4513
gen 4514
gen 4515
mp 507 4396 4516
intro 4517
= 433 192
imp 4519 83
all 4520
spec 342 126 839
spec 1270 126 1275
mp 1260 4523 1285
intro 1921
intro 4525
mp 463 839 4526
intro 4527
dne 4528
mp 458 4524 4529
mp 698 4522 4530
= 126 17
imp 474 83
imp 4532 4533
imp 4534 83
= 432 6
imp 4536 83
all 4537
imp 4538 83
* 192 126
+ 4540 111
= 4541 728
imp 4542 83
imp 4539 4543
imp 4544 83
* 192 17
+ 4546 5
= 4547 728
imp 4548 83
imp 172 4549
imp 4550 83
= 112 433
imp 4552 83
all 4553
imp 4554 83
= 2644 5
imp 4556 83
all 4557
imp 4558 83
= 8 728
imp 4560 83
all 4561
imp 4562 83
imp 4563 1833
imp 4559 4564
spec 213 126 839
spec 4565 17 4566
= 454 167
imp 4568 83
all 4569
imp 4570 83
* 6 111
+ 4572 17
= 4573 1233
+ 58 126
= 4575 1233
= 8 126
imp 4577 83
all 4578
imp 4579 83
imp 4576 4580
imp 4574 4581
imp 4571 4582
= 432 344
imp 4584 83
all 4585
imp 4586 83
* 167 5
+ 4588 111
= 4589 1554
* 167 1
+ 4591 433
= 4592 1554
imp 4593 203
imp 4590 4594
imp 4587 4595
all 4596
= 1794 431
imp 4598 83
all 4599
imp 4600 83
* 344 5
+ 4602 126
= 4603 1866
+ 349 17
= 4605 1866
imp 4606 203
imp 4604 4607
imp 4601 4608
all 4609
all 4610
= 440 1891
= 443 1891
imp 4613 203
imp 4612 4614
imp 438 4615
all 4616
all 4617
all 4618
v n11
= 440 4620
= 443 4620
imp 4622 203
imp 4621 4623
imp 438 4624
all 4625
all 4626
all 4627
all 4628
spec 452 728 839
spec 4629 1 4630
spec 4619 5 4631
spec 4611 111 4632
spec 4597 17 4633
spec 4583 126 4634
mp 172 4635 839
mp 4548 4636 839
mp 4542 4637 839
mp 3999 4567 4638
= 1794 167
imp 4640 83
all 4641
imp 4642 83
* 6 433
+ 4644 126
= 4645 1233
+ 58 17
= 4647 1233
imp 4648 4563
imp 4646 4649
imp 4643 4650
= 1817 344
imp 4652 83
all 4653
imp 4654 83
+ 4588 433
= 4656 1554
+ 4591 111
= 4658 1554
imp 4659 203
imp 4657 4660
imp 4655 4661
all 4662
s 1233
+ 4664 1
= 4665 431
imp 4666 83
all 4667
imp 4668 83
+ 4602 728
= 4670 1866
imp 4671 4607
imp 4669 4672
all 4673
all 4674
spec 4619 111 4631
spec 4675 5 4676
spec 4663 126 4677
spec 4651 17 4678
mp 4539 4679 839
mp 4542 4680 839
mp 4548 4681 839
mp 4555 4639 4682
mp 4532 839 4683
+ 4540 5
= 4541 4685
= 2982 42
imp 4687 4532
= 2633 13
imp 4689 4439
all 4690
spec 46 111 839
spec 4691 5 4692
spec 4688 4540 4693
= 4645 1
= 1233 1
= 4573 4647
refl 126
law 4698
subst 1220 126 17 4683 4699
refl 4547
law 4701
subst 4697 17 126 4700 4702
= 1 4573
subst 4704 4547 728 839 4702
subst 4696 4547 4685 4703 4705
subst 4695 728 4685 4706 839
mp 4686 4694 4707
mp 474 4684 4708
intro 4709
intro 4710
mp 4548 839 839
intro 4712
intro 4713
mp 4550 839 4714
intro 4715
dne 4716
mp 4548 4711 4717
intro 4718
mp 172 839 839
intro 4720
intro 4721
mp 4550 839 4722
intro 4723
dne 4724
mp 172 4719 4725
intro 4726
+ 3608 17
= 4728 1233
imp 4729 83
imp 3070 4730
imp 4731 83
subst 4732 433 192 839 839
mp 4551 4727 4733
intro 4734
mp 4542 839 839
intro 4736
intro 4737
mp 4544 839 4738
intro 4739
dne 4740
mp 4542 4735 4741
intro 4742
mp 4539 839 839
intro 4744
intro 4745
mp 4544 839 4746
intro 4747
dne 4748
mp 4539 4743 4749
intro 4750
= 1794 5
imp 4752 83
all 4753
imp 4754 83
+ 3682 126
= 4756 1233
imp 4757 83
imp 4755 4758
imp 4759 83
subst 4760 433 192 839 839
mp 4545 4751 4761
mp 4535 839 4762
intro 4763
gen 4764
mp 4521 4531 4765
intro 4766
dne 4767
intro 4768
intro 4769
gen 4770
gen 4771
gen 4772
gen 4773
gen 4774
gen 4775
mp 486 4518 4776
intro 4777
* 434 17
+ 4779 126
s 4780
+ 4781 1
= 4782 4780
imp 4783 83
all 4784
imp 4785 83
spec 180 440 839
* 434 5
+ 4788 111
+ 4789 1
= 4790 4780
imp 4791 83
all 4792
imp 4793 83
= 4782 4789
imp 4795 83
all 4796
imp 4797 83
* 1816 111
+ 4799 433
s 4800
+ 4801 1
* 1816 17
+ 4803 126
= 4802 4804
imp 4805 83
all 4806
imp 4807 83
+ 4804 1
= 4809 5
imp 4810 83
all 4811
imp 4812 83
= 4802 5
imp 4814 83
all 4815
imp 4816 83
imp 4813 4817
imp 4808 4818
* 4664 126
+ 4820 728
s 4821
+ 4822 1
= 4823 17
imp 4824 83
all 4825
imp 4826 83
= 4823 5
imp 4828 83
all 4829
imp 4830 83
imp 107 4831
imp 4827 4832
all 4833
s 440
spec 124 4835 839
spec 4834 443 4836
spec 4819 440 4837
+ 4779 434
+ 4839 1
= 4840 4789
imp 4841 83
all 4842
imp 4843 83
= 4782 4839
imp 4845 83
all 4846
imp 4847 83
+ 4799 1816
= 4802 4849
imp 4850 83
all 4851
imp 4852 83
+ 4849 1
= 4854 5
imp 4855 83
all 4856
imp 4857 83
imp 4858 4817
imp 4853 4859
+ 439 431
spec 4834 4861 4836
spec 4860 443 4862
+ 4779 431
+ 4864 1
= 4865 4839
imp 4866 83
all 4867
imp 4868 83
= 4782 4864
imp 4870 83
all 4871
imp 4872 83
+ 4799 434
= 4802 4874
imp 4875 83
all 4876
imp 4877 83
+ 4874 1
= 4879 5
imp 4880 83
all 4881
imp 4882 83
imp 4883 4817
imp 4878 4884
+ 439 344
spec 4834 4886 4836
spec 4885 4861 4887
= 4835 4886
= 4781 1
imp 4890 4817
spec 109 4835 839
spec 4891 4886 4892
= 1 4864
addS 439 111
law 4895
refl 4886
law 4897
subst 4894 4886 4835 4896 4898
mp 4889 4893 4899
mp 4873 4888 4900
+ 4779 1
= 4902 4779
imp 4903 83
all 4904
imp 4905 83
+ 4799 1
= 4907 4799
imp 4908 83
all 4909
imp 4910 83
+ 4799 5
= 4879 4912
imp 4913 83
all 4914
imp 4915 83
imp 4755 4916
imp 4911 4917
+ 4820 1
= 4919 4820
imp 4920 83
all 4921
imp 4922 83
+ 4820 17
+ 4924 1
+ 4820 5
= 4925 4926
imp 4927 83
all 4928
imp 4929 83
imp 107 4930
imp 4923 4931
all 4932
s 1554
* 4934 433
+ 4935 1
= 4936 111
imp 4937 83
all 4938
imp 4939 83
+ 4935 17
+ 4941 1
= 4942 134
imp 4943 83
all 4944
imp 4945 83
imp 107 4946
imp 4940 4947
all 4948
all 4949
spec 143 439 839
spec 4950 439 4951
spec 4933 344 4952
spec 4918 431 4953
spec 91 439 839
mp 4906 4954 4955
mp 438 4956 839
mp 4869 4901 4957
mp 4848 4863 4958
+ 4788 1
= 4960 4789
imp 4961 83
all 4962
imp 4963 83
= 4840 4788
imp 4965 83
all 4966
imp 4967 83
= 4854 4803
imp 4969 83
all 4970
imp 4971 83
+ 4803 1
= 4973 5
imp 4974 83
all 4975
imp 4976 83
imp 4977 4858
imp 4972 4978
+ 4820 4664
+ 4980 1
= 4981 17
imp 4982 83
all 4983
imp 4984 83
= 4981 5
imp 4986 83
all 4987
imp 4988 83
imp 107 4989
imp 4985 4990
all 4991
spec 124 4861 839
spec 4992 442 4993
spec 4979 443 4994
* 434 167
+ 4996 1
= 4997 4788
imp 4998 83
all 4999
imp 5000 83
= 4840 4996
imp 5002 83
all 5003
imp 5004 83
* 1816 344
= 4854 5006
imp 5007 83
all 5008
imp 5009 83
+ 5006 1
= 5011 5
imp 5012 83
all 5013
imp 5014 83
imp 5015 4858
imp 5010 5016
* 431 6
spec 4992 5018 4993
spec 5017 442 5019
= 4861 5018
= 4839 1
imp 5022 4858
spec 109 4861 839
spec 5023 5018 5024
= 1 4996
mulS 431 5
law 5027
refl 5018
law 5029
subst 5026 5018 4861 5028 5030
mp 5021 5025 5031
mp 5005 5020 5032
= 1794 434
imp 5034 83
all 5035
imp 5036 83
= 1817 1816
imp 5038 83
all 5039
imp 5040 83
* 1816 5
= 5011 5042
imp 5043 83
all 5044
imp 5045 83
imp 3070 5046
imp 5041 5047
= 4665 4664
imp 5049 83
all 5050
imp 5051 83
* 4664 17
+ 5053 1
* 4664 5
= 5054 5055
imp 5056 83
all 5057
imp 5058 83
imp 107 5059
imp 5052 5060
all 5061
+ 4934 1
= 5063 111
imp 5064 83
all 5065
imp 5066 83
* 4934 17
+ 5068 1
= 5069 147
imp 5070 83
all 5071
imp 5072 83
imp 107 5073
imp 5067 5074
all 5075
all 5076
spec 156 431 839
spec 5077 431 5078
spec 5062 6 5079
spec 5048 1 5080
spec 91 431 839
mp 5037 5081 5082
mp 185 5083 839
mp 5001 5033 5084
mp 4968 4995 5085
= 443 443
spec 4962 17 839
refl 443
law 5089
mp 5087 5088 5090
intro 5091
mp 4964 5086 5092
mp 4844 4959 5093
mp 4798 4838 5094
= 443 440
= 4789 1
imp 5097 4813
spec 109 443 839
spec 5098 440 5099
= 1 4780
refl 440
law 5102
subst 5101 440 433 839 5103
subst 5097 433 440 5104 839
mp 5096 5100 5105
mp 4794 5095 5106
mp 4786 4787 5107
intro 5108
imp 203 83
spec 429 1 839
spec 428 5 5111
mp 5110 5112 839
mp 185 5109 5113
intro 5114
dne 5115
intro 5116
intro 5117
intro 5118
gen 5119
gen 5120
gen 5121
gen 5122
gen 5123
gen 5124
mp 453 4778 5125
intro 5126
imp 226 83
spec 209 1 839
spec 208 5 5129
imp 3195 3035
spec 205 5 839
spec 5131 1 5132
mp 199 5133 839
mp 203 5130 5134
spec 3969 1 3970
subst 226 1 5 839 955
mp 103 5136 5137
mp 107 839 5138
intro 5139
mp 5128 5135 5140
intro 5141
gen 5142
gen 5143
mp 430 5127 5144
intro 5145
imp 4209 83
imp 473 83
all 5148
imp 5149 83
imp 1410 5150
imp 5151 83
imp 1406 5152
imp 5153 83
imp 5154 83
all 5155
imp 5156 83
spec 5155 5 839
imp 397 4344
imp 473 4273
all 5160
imp 4073 4287
all 5162
all 5163
spec 408 111 839
spec 5164 17 5165
spec 5161 5 5166
spec 5159 1 5167
mp 371 5168 839
mp 404 5158 5169
intro 5170
mp 5157 839 5171
intro 5172
gen 5173
mp 373 839 5174
intro 5175
dne 5176
mp 5147 839 5177
intro 5178
gen 5179
mp 376 4035 5180
intro 5181
dne 5182
mp 421 839 5183
intro 5184
imp 190 1684
+ 1739 1
= 5187 17
imp 5188 83
imp 427 5189
imp 5190 83
imp 5191 83
all 5192
imp 5193 83
imp 341 5194
imp 5195 83
imp 5186 5196
imp 5197 83
spec 419 0 839
mp 5186 839 1736
mp 5195 5200 4133
intro 5201
mp 5198 5199 5202
intro 5203
mp 421 839 5204
intro 5205
mp 191 5185 5206
intro 5207
dne 5208
gen 5209
gen 5210
mp 423 5146 5211
intro 5212
mp 383 839 4173
spec 398 1 839
mp 371 5215 839
intro 5216
intro 5217
mp 401 5214 5218
intro 5219
intro 5220
gen 5221
gen 5222
gen 5223
gen 5224
mp 409 5213 5225
intro 5226
spec 342 1 839
mp 341 5228 839
imp 4203 83
all 5230
imp 5231 83
imp 4216 83
all 5233
imp 5234 83
subst 514 5 192 839 2451
= 7 167
imp 5237 83
all 5238
imp 5239 83
+ 4591 5
= 5241 126
imp 5242 83
all 5243
imp 5244 83
imp 5245 83
imp 5240 5246
imp 5247 83
imp 5248 83
all 5249
spec 361 1 839
spec 360 17 5251
= 7 431
imp 5253 83
all 5254
imp 5255 83
+ 4602 1
= 5257 433
imp 5258 83
imp 5256 5259
imp 5260 83
imp 5261 83
all 5262
imp 5263 83
imp 5264 83
all 5265
imp 5266 83
= 7 434
imp 5268 83
all 5269
imp 5270 83
+ 439 1
= 5272 728
imp 5273 83
imp 5271 5274
imp 5275 83
imp 5276 83
all 5277
imp 5278 83
imp 5279 83
all 5280
imp 5281 83
spec 5280 1 839
= 168 344
imp 5284 83
all 5285
imp 5286 83
imp 5287 5243
imp 5288 83
spec 5262 5 839
mp 5287 839 839
mp 5242 5291 839
intro 5292
mp 5289 5290 5293
intro 5294
mp 5264 5283 5295
intro 5296
mp 5282 839 5297
intro 5298
gen 5299
mp 5244 839 5300
intro 5301
dne 5302
intro 5303
mp 5245 839 839
intro 5305
intro 5306
mp 5247 839 5307
intro 5308
dne 5309
mp 5245 5304 5310
intro 5311
mp 5240 839 839
intro 5313
intro 5314
mp 5247 839 5315
intro 5316
dne 5317
mp 5240 5312 5318
intro 5319
mp 5248 5320 839
mp 5267 839 5321
intro 5322
gen 5323
mp 5250 5252 5324
intro 5325
dne 5326
subst 5235 192 5 5236 5327
mp 5232 839 5328
intro 5329
gen 5330
mp 195 5229 5331
intro 5332
dne 5333
intro 5334
gen 5335
gen 5336
mp 380 5227 5337
intro 5338
= 350 167
imp 5340 83
all 5341
imp 5342 83
imp 5343 83
imp 348 5344
imp 5345 83
imp 5346 83
all 5347
imp 5348 83
imp 360 5349
all 5350
= 5241 0
imp 5352 83
all 5353
imp 5354 83
imp 5355 83
imp 5240 5356
imp 5357 83
imp 5358 83
all 5359
imp 5360 83
ind 360
+ 58 0
= 5363 0
imp 5364 83
all 5365
imp 5366 83
imp 5367 83
imp 222 5368
imp 5369 83
spec 5359 0 839
spec 222 1 839
mp 222 839 5372
* 192 0
+ 5374 0
= 5375 0
spec 5365 0 839
* 6 0
+ 5378 0
= 5379 1
mul0 192
law 5381
add0 5374
law 5383
subst 5380 5374 0 5382 5384
mp 5376 5377 5385
intro 5386
mp 5367 5373 5387
intro 5388
mp 5370 5371 5389
intro 5390
mp 5361 5362 5391
+ 442 5
= 5393 344
imp 5394 83
all 5395
imp 5396 83
imp 5397 83
imp 5256 5398
imp 5399 83
imp 5400 83
all 5401
imp 5402 83
mp 354 839 839
intro 5404
intro 5405
mp 356 839 5406
intro 5407
dne 5408
* 434 1
+ 5410 5
= 5411 431
imp 5412 83
all 5413
imp 5414 83
imp 5415 83
imp 5271 5416
imp 5417 83
imp 5418 83
all 5419
imp 5420 83
= 6 344
imp 5422 83
s 167
+ 5424 1
= 5425 431
imp 5426 83
all 5427
imp 5428 83
+ 442 167
= 5430 344
imp 5431 83
all 5432
imp 5433 83
imp 5434 83
imp 5429 5435
imp 5436 83
spec 5419 6 839
= 168 431
imp 5439 83
all 5440
imp 5441 83
= 167 1
imp 5443 83
s 344
+ 5445 1
= 5446 5
imp 5447 83
all 5448
imp 5449 83
imp 5444 5450
imp 3070 5451
spec 209 6 839
spec 5452 344 5453
mp 5442 5454 839
mp 5423 5455 839
mp 5429 839 5456
+ 349 6
= 5458 167
spec 5432 1 839
+ 439 167
= 5461 1
s 350
+ 439 17
s 5464
= 5465 192
refl 5463
law 5467
subst 5466 350 17 839 5468
addS 349 5
law 5470
subst 5462 5463 167 5469 5471
mp 5459 5460 5472
intro 5473
mp 5434 5457 5474
intro 5475
mp 5437 5438 5476
intro 5477
mp 5421 839 5478
intro 5479
+ 442 0
= 5481 344
imp 5482 83
all 5483
imp 5484 83
imp 5485 83
imp 1264 5486
imp 5487 83
spec 5419 0 839
spec 222 111 839
mp 1264 839 5490
* 344 192
+ 5492 0
= 5493 167
spec 5483 192 839
+ 5018 0
= 5496 1
+ 349 344
= 4861 1
+ 64 1
+ 64 167
= 5500 5501
= 1 431
= 1 167
refl 6
law 5505
subst 5504 6 344 839 5506
refl 344
law 5508
subst 5503 344 6 5507 5509
+ 58 6
refl 5511
law 5512
subst 5502 6 344 5510 5513
subst 5499 5458 167 5472 5514
mulS 344 1
law 5516
add0 5492
law 5518
subst 5497 5492 5498 5517 5519
subst 5497 5498 167 5515 5520
mp 5494 5495 5521
intro 5522
mp 5485 5491 5523
intro 5524
mp 5488 5489 5525
intro 5526
mp 5421 839 5527
intro 5528
mp 5423 5480 5529
intro 5530
dne 5531
mp 5421 839 5532
intro 5533
gen 5534
mp 353 5409 5535
intro 5536
dne 5537
intro 5538
mp 348 839 839
intro 5540
intro 5541
mp 356 839 5542
intro 5543
dne 5544
mp 348 5539 5545
mp 5403 839 5546
intro 5547
gen 5548
mp 359 839 5549
intro 5550
dne 5551
intro 5552
gen 5553
mp 5351 5392 5554
gen 5555
mp 362 5339 5556
intro 5557
spec 197 1 839
mp 191 5559 4131
intro 5560
gen 5561
mp 343 5558 5562
intro 5563
= 643 3103
imp 5565 83
all 5566
imp 5567 83
imp 5568 83
all 5569
imp 5570 83
= 1166 2092
imp 5572 83
all 5573
imp 5574 83
imp 5575 83
all 5576
imp 5577 83
spec 5576 1 839
= 317 315
spec 5566 5 839
+ 126 1799
= 1 5582
refl 315
law 5584
subst 5583 315 317 839 5585
mp 5580 5581 5586
intro 5587
mp 5568 5579 5588
intro 5589
mp 5578 839 5590
intro 5591
gen 5592
mp 320 839 5593
intro 5594
dne 5595
mp 5571 839 5596
intro 5597
gen 5598
mp 323 839 5599
intro 5600
dne 5601
intro 5602
gen 5603
gen 5604
gen 5605
mp 337 5564 5606
intro 5607
= 316 111
imp 5609 83
all 5610
imp 5611 83
+ 111 145
= 316 5613
imp 5614 83
all 5615
imp 5616 83
= 316 145
imp 5618 83
all 5619
imp 5620 83
= 565 3293
imp 5622 83
all 5623
imp 5624 83
= 565 126
imp 5626 83
all 5627
imp 5628 83
imp 5625 5629
imp 3337 5630
= 731 18
imp 5632 83
all 5633
imp 5634 83
= 731 17
imp 5636 83
all 5637
imp 5638 83
imp 5635 5639
imp 3378 5640
all 5641
spec 296 111 839
spec 5642 17 5643
spec 5631 147 5644
= 147 147
spec 5619 5 839
refl 147
law 5648
mp 5646 5647 5649
intro 5650
mp 5621 5645 5651
= 275 298
spec 5615 1 839
= 314 1
= 1 5613
refl 298
law 5657
subst 5656 298 299 839 5658
+ 0 314
= 1 5660
= 5660 1
+ 0 3608
spec 3 3608 839
= 5660 2
* 1 126
= 316 5666
spec 66 111 839
spec 5667 1 5668
refl 299
law 5670
subst 5665 275 3608 5669 5671
subst 5662 5663 3608 5664 5672
subst 5661 299 3608 5673 5671
subst 5655 3608 299 5674 5669
subst 5655 299 298 5659 5675
mp 5653 5654 5676
intro 5677
mp 5617 5652 5678
mp 5612 839 5679
intro 5680
gen 5681
mp 302 839 5682
intro 5683
dne 5684
mp 279 839 5685
intro 5686
gen 5687
mp 305 839 5688
intro 5689
dne 5690
intro 5691
gen 5692
gen 5693
mp 313 5608 5694
intro 5695
= 275 3132
imp 5697 83
all 5698
imp 5699 83
= 316 17
imp 5701 83
all 5702
imp 5703 83
= 316 18
imp 5705 83
all 5706
imp 5707 83
imp 5708 1655
imp 5704 5709
= 565 17
imp 5711 83
all 5712
imp 5713 83
= 565 18
imp 5715 83
all 5716
imp 5717 83
imp 5718 3337
imp 5714 5719
all 5720
spec 291 17 839
spec 5721 1 5722
spec 5710 5 5723
mp 287 5724 839
spec 3084 1 4307
subst 1655 8 13 5726 839
mp 5700 5725 5727
intro 5728
intro 5729
gen 5730
gen 5731
gen 5732
mp 297 5696 5733
intro 5734
= 316 596
imp 5736 83
all 5737
= 565 111
imp 5739 83
all 5740
imp 5741 83
+ 3506 1
= 5743 126
imp 5744 83
all 5745
imp 5746 83
spec 86 126 839
subst 3378 0 17 4169 5748
intro 5749
= 112 0
imp 5751 83
all 5752
imp 5753 83
spec 273 17 839
+ 0 126
= 3236 5756
imp 5757 83
all 5758
imp 5759 83
+ 0 5
= 3715 5761
imp 5762 83
all 5763
imp 5764 83
= 127 0
imp 5766 83
all 5767
imp 5768 83
imp 5765 5769
+ 3306 1
= 5771 18
imp 5772 83
all 5773
imp 5774 83
imp 5775 3895
all 5776
spec 165 17 839
spec 5777 0 5778
spec 5770 111 5779
= 5743 5756
imp 5781 83
all 5782
imp 5783 83
= 3236 3506
imp 5785 83
all 5786
imp 5787 83
+ 433 126
= 3250 5789
imp 5790 83
all 5791
imp 5792 83
+ 5789 1
= 5794 5
imp 5795 83
all 5796
imp 5797 83
imp 5798 3262
imp 5793 5799
+ 0 111
spec 3277 596 3278
spec 5800 5801 5802
= 564 596
= 3235 1
imp 5805 3262
spec 109 564 839
spec 5806 596 5807
= 1 3506
spec 2983 17 2984
refl 596
law 5811
subst 5809 596 564 5810 5812
mp 5804 5808 5813
mp 5788 5803 5814
= 127 5756
imp 5816 83
all 5817
imp 5818 83
= 5794 433
imp 5820 83
all 5821
imp 5822 83
imp 3292 5798
imp 5823 5824
+ 728 433
+ 5826 1
= 5827 17
imp 5828 83
all 5829
imp 5830 83
= 5827 5
imp 5832 83
all 5833
imp 5834 83
imp 107 5835
imp 5831 5836
all 5837
spec 124 596 839
spec 5838 111 5839
spec 5825 5801 5840
mp 5747 5841 839
= 111 5801
imp 1810 3292
spec 109 111 839
spec 5844 5801 5845
= 1 5756
spec 3 111 839
refl 5801
law 5849
subst 5847 5801 111 5848 5850
mp 5843 5846 5851
mp 5819 5842 5852
mp 5784 5815 5853
mp 5760 5780 5854
mp 5754 5755 5855
mp 381 5750 5856
intro 5857
= 1805 126
imp 5859 83
all 5860
imp 5861 83
= 5743 562
imp 5863 83
all 5864
imp 5865 83
= 5794 3666
imp 5867 83
all 5868
imp 5869 83
+ 3666 1
= 5871 5
imp 5872 83
all 5873
imp 5874 83
imp 5875 5798
imp 5870 5876
spec 5838 316 5839
spec 5877 111 5878
= 596 316
= 3506 1
imp 5881 5798
spec 109 596 839
spec 5882 316 5883
= 1 562
refl 316
law 5886
subst 5885 316 596 839 5887
mp 5880 5884 5888
mp 5866 5879 5889
= 4000 126
imp 5891 83
all 5892
imp 5893 83
= 1805 1799
imp 5895 83
all 5896
imp 5897 83
= 5871 1822
imp 5899 83
all 5900
imp 5901 83
+ 1822 1
= 5903 5
imp 5904 83
all 5905
imp 5906 83
imp 5907 5875
imp 5902 5908
+ 2590 1
= 5910 17
imp 5911 83
all 5912
imp 5913 83
= 5910 5
imp 5915 83
all 5916
imp 5917 83
imp 107 5918
imp 5914 5919
all 5920
spec 124 316 839
spec 5921 314 5922
spec 5909 111 5923
= 2644 728
imp 5925 83
all 5926
imp 5927 83
= 5871 729
imp 5929 83
all 5930
imp 5931 83
imp 107 5932
imp 5928 5933
= 2892 1233
imp 5935 83
all 5936
imp 5937 83
+ 2598 1
= 5939 1555
imp 5940 83
all 5941
imp 5942 83
imp 107 5943
imp 5938 5944
all 5945
= 2947 111
imp 5947 83
all 5948
imp 5949 83
+ 2595 1
= 5951 147
imp 5952 83
all 5953
imp 5954 83
imp 107 5955
imp 5950 5956
all 5957
all 5958
spec 156 126 839
spec 5959 126 5960
spec 5946 1 5961
spec 5934 5 5962
spec 91 126 839
mp 3303 5963 5964
mp 203 5965 5134
mp 5898 5924 5966
= 314 111
= 1799 1
imp 5969 5907
spec 109 314 839
spec 5970 111 5971
mp 5968 5972 839
mp 5894 5967 5973
mp 5862 5890 5974
mp 5747 5858 5975
mp 5742 839 5976
intro 5977
= 731 126
imp 5979 83
all 5980
imp 5981 83
spec 5980 1 839
= 3103 3506
+ 1 729
= 5985 2982
= 729 126
imp 5986 5987
+ 1 2598
= 5989 13
= 2598 5
imp 5990 5991
all 5992
spec 46 565 839
spec 5993 111 5994
spec 5988 126 5995
= 730 1
+ 1799 565
+ 1822 729
= 5999 1
* 433 25
* 728 134
= 6002 1
= 6002 731
refl 6001
law 6005
subst 6004 25 5 839 6006
subst 6003 562 3506 839 6007
= 1 6002
* 728 112
+ 1822 731
= 6010 6011
* 1233 8
+ 1555 1557
= 6013 6014
all 6015
spec 74 433 839
spec 6016 17 6017
spec 6012 1 6018
subst 6009 6001 5998 6019 6006
subst 6000 6001 3506 6008 6020
= 730 5985
= 1 1822
refl 1799
law 6024
subst 6023 1799 126 839 6025
refl 3103
law 6027
subst 6022 126 1799 6026 6028
subst 5997 5998 3506 6021 6029
mp 5984 5996 6030
mp 5739 5983 6031
intro 6032
mp 5982 839 6033
intro 6034
gen 6035
mp 106 839 6036
intro 6037
dne 6038
mp 5742 839 6039
intro 6040
mp 199 5978 6041
intro 6042
dne 6043
mp 5742 839 6044
intro 6045
gen 6046
mp 5738 839 6047
intro 6048
dne 6049
mp 5704 839 6050
intro 6051
gen 6052
mp 278 839 6053
intro 6054
dne 6055
intro 6056
intro 6057
gen 6058
gen 6059
gen 6060
mp 292 5735 6061
intro 6062
spec 213 1 839
spec 212 0 6064
mp 272 6065 839
mp 96 6066 3910
intro 6067
gen 6068
mp 274 6063 6069
intro 6070
spec 861 1 839
= 971 1
subst 514 5 254 839 2451
* 1010 1
* 1010 5
= 6076 1
+ 55 55
* 51 5
+ 6079 6079
= 6080 1
+ 1 55
+ 5 6079
= 6083 8
spec 56 1 839
refl 6082
law 6086
subst 6084 55 1 6085 6087
+ 1 6079
= 6080 6089
refl 6078
law 6091
subst 6090 55 1 6085 6092
subst 6081 6082 254 6088 6093
= 6075 6078
+ 51 5
* 6096 1
+ 55 59
= 6097 6098
all 6099
spec 80 51 839
spec 6100 51 6101
spec 6095 1 6102
subst 6077 6078 254 6094 6103
= 971 64
refl 236
law 6106
subst 6105 224 1010 1029 6107
subst 6073 6075 254 6104 6108
subst 6073 254 5 6074 6109
mp 259 6072 6110
intro 6111
mp 863 839 6112
intro 6113
gen 6114
mp 257 839 6115
intro 6116
dne 6117
intro 6118
mp 263 839 6119
spec 857 1 839
= 1 971
subst 6122 236 5 839 6107
subst 475 236 254 6109 6123
mp 255 6121 6124
intro 6125
mp 859 839 6126
intro 6127
gen 6128
mp 261 839 6129
intro 6130
dne 6131
intro 6132
mp 264 6120 6133
intro 6134
gen 6135
mp 268 6071 6136
intro 6137
= 8 51
imp 6139 83
all 6140
imp 6141 83
spec 212 51 6064
spec 216 1 839
spec 215 51 6144
mp 245 839 839
intro 6146
intro 6147
mp 247 839 6148
intro 6149
dne 6150
spec 222 51 839
mp 231 6151 6152
mp 235 839 839
intro 6154
intro 6155
mp 243 6153 6156
intro 6157
dne 6158
mp 235 6145 6159
mp 6142 6143 6160
mp 341 6161 3915
intro 6162
intro 6163
gen 6164
gen 6165
mp 253 6138 6166
intro 6167
gen 4157
mp 223 6168 6169
intro 6170
+ 17 51
+ 6172 1
+ 5 51
= 6173 6174
imp 6175 83
all 6176
imp 6177 83
= 3715 18
imp 6179 83
all 6180
imp 6181 83
imp 6182 3225
all 6183
spec 165 5 839
spec 6184 1 6185
spec 163 51 6186
= 168 6174
imp 6188 83
all 6189
imp 6190 83
= 6173 167
imp 6192 83
all 6193
imp 6194 83
+ 111 51
+ 6196 1
= 6197 344
imp 6198 83
all 6199
imp 6200 83
= 6197 5
imp 6202 83
all 6203
imp 6204 83
imp 3070 6205
imp 6201 6206
+ 1 51
+ 126 51
+ 6209 1
= 6210 17
imp 6211 83
all 6212
imp 6213 83
= 6210 5
imp 6215 83
all 6216
imp 6217 83
imp 107 6218
imp 6214 6219
all 6220
spec 124 6174 839
spec 6221 6 6222
spec 6207 6208 6223
= 6174 6
= 6172 1
imp 6226 6205
spec 109 6174 839
spec 6227 6 6228
spec 3084 51 4307
= 1 6172
s 3515
s 2471
= 6233 192
refl 6232
law 6235
subst 6234 3515 5 3518 6236
addS 5 0
law 6238
subst 6226 6232 6 6237 6239
refl 6174
law 6241
subst 6231 6174 6 6240 6242
subst 5443 6174 6096 6230 6243
subst 5504 6 6096 6244 5506
subst 6226 6096 6 6245 6230
mp 6225 6229 6246
mp 6195 6224 6247
= 7 6174
imp 6249 83
all 6250
imp 6251 83
imp 185 3070
imp 4571 6253
spec 3079 192 3080
spec 6254 6208 6255
mp 172 6256 839
= 192 6208
= 6 1
imp 6259 185
spec 109 192 839
spec 6260 6208 6261
= 1 6174
spec 15 1 839
spec 14 51 6264
refl 6208
law 6266
subst 6263 6208 218 6265 6267
= 6174 1
s 1749
= 6232 192
add0 1
law 6272
refl 6270
law 6274
subst 6271 1749 1 6273 6275
addS 1 0
law 6277
subst 6269 6270 192 6276 6278
subst 6263 6208 192 6279 6267
subst 6259 6208 218 6265 6280
subst 6259 218 6208 6268 6281
mp 6258 6262 6282
mp 6252 6257 6283
mp 6191 6248 6284
mp 6178 6187 6285
intro 6286
gen 6287
gen 6288
mp 217 6171 6289
intro 6290
spec 3079 1 3080
spec 3134 5 6292
imp 476 3070
imp 120 6294
spec 209 5 839
spec 6295 1 6296
mp 107 6297 839
mp 186 6298 839
mp 185 6293 6299
mp 203 6300 839
mp 3159 3160 6301
intro 6302
dne 6303
intro 6304
intro 6305
gen 6306
gen 6307
mp 214 6291 6308
intro 6309
mp 191 5559 839
= 432 111
imp 6312 83
all 6313
imp 6314 83
spec 6313 1 839
+ 431 5
= 6317 1
= 1 132
refl 134
law 6320
subst 6319 134 17 839 6321
subst 487 17 134 6322 4168
= 6317 127
+ 51 2689
+ 111 192
+ 126 6
= 1 6327
= 6327 1
+ 111 218
+ 126 6096
= 6331 1
+ 51 112
+ 51 3293
= 6334 218
spec 2983 1 2984
refl 6333
law 6337
subst 6335 112 2689 6336 6338
+ 126 218
+ 51 127
= 6340 6341
+ 433 8
+ 5 2632
= 6343 6344
all 6345
spec 34 111 839
spec 6346 51 6347
spec 6342 1 6348
subst 6332 6333 6325 6339 6349
= 6327 127
refl 6326
law 6352
subst 6351 192 218 6281 6353
subst 6329 6330 6325 6350 6354
subst 6328 6326 6325 6355 6353
+ 51 111
+ 6357 1
+ 51 126
+ 6359 5
= 6360 1
+ 6359 1
= 6362 6341
+ 6096 1
+ 51 8
= 6364 6365
all 6366
spec 23 51 839
spec 6367 111 6368
spec 6363 1 6369
subst 6361 6333 6325 6339 6370
= 6317 13
= 431 1
spec 2983 51 2984
= 1 6209
= 6209 1
s 2482
s 3550
= 6378 192
refl 6377
law 6380
subst 6379 2482 111 2484 6381
addS 111 0
law 6383
subst 6376 6377 344 6382 6384
refl 6196
law 6386
subst 6375 6196 344 6385 6387
subst 6373 6196 6357 6374 6388
refl 454
law 6390
subst 6372 344 6357 6389 6391
subst 6318 6358 6325 6371 6392
subst 6318 6325 6326 6356 6393
subst 6324 192 5 5236 6394
subst 6318 134 17 6323 6395
mp 1125 6316 6396
intro 6397
mp 6315 839 6398
intro 6399
gen 6400
mp 195 6311 6401
intro 6402
dne 6403
mp 1128 839 6404
intro 6405
= 111 112
subst 6407 0 1 3419 3425
subst 3411 25 5 839 6408
mp 37 839 6409
intro 6410
dne 6411
mp 1128 839 6412
intro 6413
mp 191 6406 6414
intro 6415
dne 6416
mp 1128 839 6417
intro 6418
gen 6419
mp 106 839 6420
intro 6421
dne 6422
intro 6423
intro 6424
gen 6425
gen 6426
mp 210 6310 6427
intro 6428
imp 185 83
= 8 167
imp 6431 83
all 6432
imp 6433 83
imp 6430 6434
all 6435
imp 205 6436
all 6437
imp 96 83
imp 6439 272
all 6440
ind 205
mp 96 839 3910
intro 6443
dne 6444
intro 6445
gen 6446
mp 6441 6442 6447
= 25 344
imp 6449 83
all 6450
imp 6451 83
= 8 431
imp 6453 83
all 6454
imp 6455 83
spec 174 1 839
spec 173 17 6457
imp 3066 83
imp 6459 4580
spec 6460 1 839
imp 3066 4539
spec 174 17 839
spec 6462 1 6463
mp 120 6464 839
subst 1268 192 5 5236 6465
mp 1128 839 6466
intro 6467
mp 3195 6461 6468
mp 3035 6458 6469
subst 6456 192 5 5236 6470
mp 6452 839 6471
intro 6472
gen 6473
mp 195 6311 6474
intro 6475
dne 6476
mp 6434 839 6477
intro 6478
= 8 344
imp 6480 83
all 6481
imp 6482 83
spec 96 6 839
subst 6483 0 1 3419 6484
mp 6434 839 6485
intro 6486
mp 191 6479 6487
intro 6488
dne 6489
intro 6490
gen 6491
intro 6492
gen 6493
mp 6438 6448 6494
mp 206 6429 6495
intro 6496
= 192 0
imp 6498 83
= 6 192
imp 6500 83
all 6501
imp 6502 83
imp 6499 6503
imp 197 6504
all 6505
imp 1684 83
= 0 192
imp 6508 83
all 6509
imp 6510 83
imp 6507 6511
ind 197
mp 1684 839 1735
intro 6514
dne 6515
intro 6516
mp 6512 6513 6517
= 192 192
spec 6501 1 839
refl 192
law 6521
mp 6519 6520 6522
intro 6523
intro 6524
intro 6525
gen 6526
mp 6506 6518 6527
mp 198 6497 6528
intro 6529
mp 185 6293 839
spec 109 1 839
spec 108 5 6532
mp 226 6533 2452
mp 203 6531 6534
mp 3159 3160 6535
intro 6536
intro 6537
gen 6538
gen 6539
mp 189 6530 6540
intro 6541
nz 1
law 6543
+ 5 192
= 6545 3515
+ 1 6
= 6547 1749
= 6 0
imp 6548 6549
+ 1 167
= 6551 13
= 167 5
imp 6552 6553
all 6554
spec 46 192 839
spec 6555 0 6556
spec 6550 5 6557
+ 17 6
= 6559 1
+ 167 5
= 6561 1
subst 6562 5 3515 3521 839
+ 51 13
= 1 6561
+ 51 17
+ 6566 5
= 6567 1
+ 51 18
= 6569 218
refl 6365
law 6571
subst 6570 8 13 5726 6572
+ 6566 1
+ 51 25
= 6574 6575
spec 6367 5 6368
spec 6576 1 6577
subst 6568 6365 6564 6573 6578
= 6561 13
refl 7
law 6581
subst 6580 6 6096 6244 6582
subst 6562 6364 6564 6579 6583
subst 6565 7 6564 6584 6582
+ 5 218
+ 17 6096
= 6587 1
+ 17 218
= 6589 6575
+ 111 8
+ 5 112
= 6591 6592
all 6593
spec 34 5 839
spec 6594 51 6595
spec 6590 1 6596
subst 6588 6365 6564 6573 6597
= 6559 25
refl 6545
law 6600
subst 6599 192 218 6281 6601
subst 6560 6586 6564 6598 6602
subst 6560 6564 7 6585 6603
subst 6560 7 3515 6563 6604
mp 6546 6558 6605
mp 6498 6544 6606
mp 83 839 6607
intro 6608
gen 6609
mp 178 839 6610
intro 6611
dne 6612
intro 6613
gen 6614
mp 181 6542 6615
intro 6616
spec 4569 1 839
+ 344 5
= 6619 192
subst 514 5 25 3397 2451
= 6619 1
+ 51 42
s 25
s 134
= 1 6625
= 6625 1
+ 42 51
+ 623 51
= 6629 1
+ 1 6566
= 6586 6365
spec 34 1 839
spec 33 51 6633
spec 6632 17 6634
+ 1 6172
+ 5 6196
= 6637 8
spec 2690 51 2691
refl 6636
law 6640
subst 6638 6172 6566 6639 6641
= 3161 6592
spec 23 1 839
spec 22 17 6644
spec 6643 51 6645
subst 6630 6636 6631 6642 6646
subst 6630 6631 6623 6635 6647
s 42
= 1 6629
+ 42 0
s 6651
+ 623 0
s 6653
= 6654 192
add0 42
law 6656
refl 6652
law 6658
subst 6655 6651 42 6657 6659
addS 42 0
law 6661
subst 6630 6652 6649 6660 6662
refl 6628
law 6664
subst 6650 6628 6649 6663 6665
= 6625 192
refl 6624
law 6668
subst 6667 25 42 2692 6669
subst 6627 6649 6628 6666 6670
subst 6627 6628 6623 6648 6671
subst 6626 6624 6623 6672 6669
+ 6357 5
= 6674 1
+ 51 134
= 6676 218
refl 6575
law 6678
subst 6677 25 42 2692 6679
= 6358 6333
spec 6367 17 6368
spec 6681 1 6682
subst 6675 6575 6623 6680 6683
= 6619 13
= 344 1
= 1 6196
= 6196 1
= 6377 192
refl 6233
law 6690
subst 6689 2471 17 2473 6691
addS 17 0
law 6693
subst 6688 6233 167 6692 6694
refl 6172
law 6696
subst 6687 6172 167 6695 6697
subst 6686 6172 6566 6639 6698
refl 168
law 6700
subst 6685 167 6566 6699 6701
subst 6622 6574 6623 6684 6702
subst 6622 6623 6624 6673 6703
subst 6620 25 5 6621 6704
mp 169 6618 6705
intro 6706
mp 4571 839 6707
intro 6708
gen 6709
mp 106 839 6710
intro 6711
dne 6712
intro 6713
gen 6714
gen 6715
mp 175 6617 6716
intro 6717
spec 129 1 839
+ 112 5
= 6720 18
= 3715 112
= 3293 111
imp 6722 6723
= 3305 8
= 3304 5
imp 6725 6726
all 6727
spec 40 112 839
spec 6728 17 6729
spec 6724 5 6730
+ 3293 17
= 6732 1
+ 1 623
+ 132 5
= 1 6735
= 6735 1
+ 561 5
= 6738 1
+ 5 2689
spec 6594 1 6595
spec 32 111 6741
+ 17 3293
= 6743 25
refl 6592
law 6745
subst 6744 112 2689 6336 6746
+ 17 127
= 3170 6748
= 158 6591
all 6750
spec 23 5 839
spec 6751 111 6752
spec 6749 1 6753
subst 6739 6592 6740 6747 6754
subst 6739 6740 6734 6742 6755
= 6735 13
refl 158
law 6758
subst 6757 134 623 2985 6759
subst 6737 3161 6734 6756 6760
subst 6736 158 6734 6761 6759
+ 2689 5
+ 3040 17
= 6764 1
+ 1 134
+ 5 132
= 6767 8
refl 6766
law 6769
subst 6768 134 623 2985 6770
+ 3040 1
= 6772 3698
spec 22 111 6644
spec 6773 5 6774
subst 6765 6766 6734 6771 6775
= 6732 42
refl 6720
law 6778
subst 6777 112 2689 6336 6779
subst 6733 6763 6734 6776 6780
subst 6733 6734 158 6762 6781
subst 6733 158 18 839 6782
mp 6721 6731 6783
mp 113 6719 6784
intro 6785
mp 131 839 6786
intro 6787
gen 6788
mp 161 839 6789
intro 6790
dne 6791
intro 6792
gen 6793
gen 6794
gen 6795
mp 166 6718 6796
intro 6797
* 433 111
+ 6799 1
= 6800 145
imp 6801 83
all 6802
imp 6803 83
* 728 126
+ 6805 1
= 6806 6799
imp 6807 83
all 6808
imp 6809 83
* 5 111
+ 6811 316
+ 6799 6812
= 6813 145
spec 6808 6812 839
* 17 126
+ 6816 64
+ 6805 6817
= 6818 3608
= 1 3318
refl 3306
law 6821
subst 6820 3306 126 839 6822
subst 1220 126 3306 6823 4699
* 3318 5
+ 6816 6825
+ 6805 6826
* 3318 1
= 6827 6828
= 1 3293
refl 112
law 6831
subst 6830 112 17 839 6832
subst 487 17 112 6833 4168
= 6827 1
* 111 433
+ 6811 6836
+ 3682 6837
+ 64 6838
* 3306 112
* 3318 3293
= 1 6841
= 6841 1
* 3047 2689
+ 17 728
* 6845 3040
= 6846 1
+ 64 6811
+ 3682 6836
+ 6848 6849
* 5 17
+ 6851 6816
* 126 728
+ 3688 6853
+ 6852 6854
= 6855 1
+ 6811 6849
+ 64 6857
+ 6816 6854
+ 6851 6859
+ 6851 1
= 6860 6861
+ 6816 3693
+ 6816 1
+ 3688 6864
= 6863 6865
+ 6836 8
+ 6836 1
+ 5 6868
= 6867 6869
all 6870
spec 34 6811 839
spec 6871 3682 6872
spec 6866 6836 6873
refl 6858
law 6875
subst 6862 6857 6838 6874 6876
+ 6852 1
+ 6851 6864
= 6878 6879
* 17 111
+ 6881 5
+ 6882 1
+ 6881 8
= 6883 6884
all 6885
spec 23 64 839
spec 6886 6811 6887
spec 6880 6849 6888
subst 6856 6858 6839 6877 6889
* 5 2689
* 433 2689
+ 6891 6892
* 17 3040
* 728 3040
+ 6894 6895
= 6896 1
+ 6848 6892
+ 6852 6895
= 6899 6878
= 6895 1
+ 565 6799
+ 729 6805
= 6903 1
+ 3682 6799
+ 3688 6805
= 6906 3693
spec 3725 111 3726
refl 6905
law 6909
subst 6907 6799 6836 6908 6910
+ 1 6805
= 6903 6912
refl 6902
law 6914
subst 6913 565 3682 3727 6915
subst 6904 6905 6849 6911 6916
* 728 8
+ 729 731
= 6918 6919
spec 6016 1 6017
spec 6920 111 6921
subst 6901 6902 6849 6917 6922
refl 6898
law 6924
subst 6900 6892 6849 6923 6925
+ 1 6895
= 6896 6927
= 6894 1
+ 59 6811
+ 69 6816
+ 1 6816
= 6931 6932
= 70 3601
spec 66 5 839
spec 6934 1 6935
refl 6930
law 6937
subst 6933 59 64 6936 6938
* 111 8
+ 147 275
= 6940 6941
all 6942
spec 74 5 839
spec 6943 1 6944
spec 72 111 6945
subst 6929 6930 6848 6939 6946
refl 6893
law 6948
subst 6928 6891 6848 6947 6949
subst 6897 6898 6850 6926 6950
* 6845 1
+ 70 731
= 6952 6953
* 134 1
+ 275 59
= 6955 6956
all 6957
spec 80 5 839
spec 6958 433 6959
spec 6954 2689 6960
subst 6847 6893 6850 6951 6961
subst 6847 6850 6839 6890 6962
* 3047 112
* 6845 3293
= 6965 6952
refl 6964
law 6967
subst 6966 112 2689 6336 6968
* 1 3293
= 6841 6970
spec 2762 5 2763
refl 6840
law 6973
subst 6971 3306 3047 6972 6974
subst 6843 6964 6844 6969 6975
subst 6843 6844 6839 6963 6976
subst 6842 6840 6839 6977 6974
+ 3682 6811
+ 64 6979
+ 6836 6980
+ 3688 6816
+ 6851 6982
+ 6853 6983
= 6984 1
+ 6836 6979
+ 64 6986
+ 6853 6982
+ 6851 6988
= 6989 6861
= 6988 1
+ 6836 6811
+ 3682 6992
+ 6853 6816
+ 3688 6994
= 6995 3693
+ 6853 1
+ 1 6853
= 6997 6998
spec 15 6836 839
spec 6999 6811 7000
refl 6993
law 7002
subst 6996 6992 6837 7001 7003
+ 6853 3693
+ 3688 6997
= 7005 7006
* 433 1233
+ 7008 8
+ 7008 1
+ 5 7010
= 7009 7011
all 7012
spec 34 6836 839
spec 7013 3682 7014
spec 7007 6811 7015
subst 6991 6993 6838 7004 7016
refl 6987
law 7018
subst 6990 6986 6838 7017 7019
+ 6853 6861
+ 6851 6997
= 7021 7022
spec 7013 64 7014
spec 7023 6979 7024
subst 6985 6987 6839 7020 7025
* 3306 1
+ 6811 7027
+ 6836 7028
+ 6853 6826
= 7030 6997
= 6826 1
+ 64 3682
+ 6811 7033
+ 6851 3688
+ 6816 7035
= 7036 1
+ 6811 3682
+ 64 7038
+ 6816 3688
+ 6851 7040
= 7041 6861
= 6864 6932
spec 15 6811 839
spec 7043 3682 7044
refl 7039
law 7046
subst 7042 7038 6979 7045 7047
+ 6816 6861
= 7049 6879
spec 6871 64 6872
spec 7050 3682 7051
subst 7037 7039 6980 7048 7052
= 6826 6864
= 6825 1
* 3047 1
* 6845 5
= 7057 1
+ 59 565
+ 69 729
= 7060 1
+ 64 565
+ 6851 729
= 7063 6861
refl 7062
law 7065
subst 7064 565 3682 3727 7066
= 7060 5985
refl 7059
law 7069
subst 7068 59 64 6936 7070
subst 7061 7062 7033 7067 7071
spec 6954 1 6960
subst 7058 7059 7033 7072 7073
= 6825 64
refl 7027
law 7076
subst 7075 3306 3047 6972 7077
subst 7055 7056 7033 7074 7078
refl 7028
law 7080
subst 7054 7027 7033 7079 7081
subst 7032 7034 6980 7053 7082
refl 7029
law 7084
subst 7031 7028 6980 7083 7085
+ 1 6826
= 6827 7087
+ 6799 7028
refl 7089
law 7090
subst 7088 6799 6836 6908 7091
subst 6835 7029 6981 7086 7092
subst 6835 6981 6839 7026 7093
subst 6835 6839 6840 6978 7094
subst 6829 112 17 6834 7095
subst 6819 3306 126 6824 7096
mp 6814 6815 7097
intro 7098
mp 6810 839 7099
intro 7100
gen 7101
mp 115 839 7102
intro 7103
dne 7104
mp 6804 839 7105
intro 7106
gen 7107
mp 130 839 7108
intro 7109
dne 7110
intro 7111
intro 7112
gen 7113
gen 7114
gen 7115
gen 7116
mp 157 6798 7117
intro 7118
+ 433 111
+ 7120 1
= 7121 132
imp 7122 83
all 7123
imp 7124 83
+ 728 126
+ 7126 1
= 7127 7120
imp 7128 83
all 7129
imp 7130 83
+ 7120 8
= 7132 132
spec 7129 8 839
+ 7126 18
= 7135 2689
= 7135 3319
= 7135 1
+ 5 3646
+ 1 7139
+ 3306 112
+ 3318 3293
= 1 7142
= 7142 1
+ 3047 2689
+ 6845 3040
= 7146 1
+ 1 3646
+ 5 7148
spec 32 3646 6741
+ 433 2689
+ 5 7151
+ 728 3040
+ 17 7153
= 7154 25
= 7153 1
+ 1 7120
+ 5 7126
= 7158 8
spec 2762 111 2763
refl 7157
law 7161
subst 7159 7120 3646 7160 7162
+ 1233 8
+ 5 2892
= 7164 7165
all 7166
spec 34 433 839
spec 7167 1 7168
spec 2646 111 7169
subst 7156 7157 7148 7163 7170
refl 7152
law 7172
subst 7155 7151 7148 7171 7173
+ 6845 1
+ 17 2644
= 7175 7176
spec 6751 433 6752
spec 7177 2689 7178
subst 7147 7152 7149 7174 7179
subst 7147 7149 7140 7150 7180
+ 3047 112
+ 6845 3293
= 7183 7175
refl 7182
law 7185
subst 7184 112 2689 6336 7186
+ 1 3293
= 7142 7188
refl 7141
law 7190
subst 7189 3306 3047 6972 7191
subst 7144 7182 7145 7187 7192
subst 7144 7145 7140 7181 7193
subst 7143 7141 7140 7194 7191
+ 3646 13
+ 3656 3132
= 7197 1
+ 1 3047
+ 111 7199
+ 5 6845
+ 126 7201
= 7202 1
+ 111 3047
+ 1 7204
+ 126 6845
+ 5 7206
= 7207 8
+ 126 25
= 7209 6748
spec 6346 5 6347
spec 7210 433 7211
refl 7205
law 7213
subst 7208 7204 7139 7212 7214
spec 6346 1 6347
spec 3699 3047 7216
subst 7203 7205 7140 7215 7217
+ 433 13
+ 111 7219
+ 728 3132
+ 126 7221
= 7222 127
= 7221 1
+ 1 3306
+ 5 3318
= 7226 8
refl 7225
law 7228
subst 7227 3306 3047 6972 7229
spec 2646 5 7169
subst 7224 7225 7199 7230 7231
refl 7220
law 7233
subst 7223 7219 7199 7232 7234
+ 3656 1
+ 126 2644
= 7236 7237
= 5771 6343
all 7239
spec 23 111 839
spec 7240 433 7241
spec 7238 13 7242
subst 7198 7220 7200 7235 7243
subst 7198 7200 7140 7218 7244
+ 3646 8
+ 3656 18
= 7247 7236
refl 7246
law 7249
subst 7248 8 13 5726 7250
+ 1 18
= 7135 7252
refl 7132
law 7254
subst 7253 7120 3646 7160 7255
subst 7138 7246 7196 7251 7256
subst 7138 7196 7140 7245 7257
subst 7138 7140 7141 7195 7258
subst 7137 112 17 6834 7259
subst 7136 3306 126 6824 7260
mp 7133 7134 7261
intro 7262
mp 7131 839 7263
intro 7264
gen 7265
mp 115 839 7266
intro 7267
dne 7268
mp 7125 839 7269
intro 7270
gen 7271
mp 130 839 7272
intro 7273
dne 7274
intro 7275
intro 7276
gen 7277
gen 7278
gen 7279
gen 7280
mp 144 7119 7281
intro 7282
= 3697 17
spec 3997 8 839
+ 433 18
= 7286 1
= 7286 13
= 1 3304
refl 3293
law 7290
subst 7289 3293 111 839 7291
refl 111
law 7293
subst 1199 111 3293 7292 7294
+ 1 3040
+ 3304 5
= 1 7297
= 7297 1
+ 3182 5
= 7300 1
+ 5 2982
spec 32 126 6741
+ 17 3306
= 7304 25
spec 2634 1 2635
refl 3698
law 7307
subst 7305 127 2982 7306 7308
+ 17 2632
= 3183 7310
spec 6751 126 6752
spec 7311 1 7312
subst 7301 3698 7302 7309 7313
subst 7301 7302 7296 7303 7314
= 7297 13
spec 2634 5 2635
refl 3715
law 7318
subst 7316 3293 3040 7317 7319
subst 7299 6772 7296 7315 7320
subst 7298 3715 7296 7321 7319
+ 126 13
+ 433 3132
= 7324 1
+ 5 3304
= 7326 8
refl 7188
law 7328
subst 7327 3293 3040 7317 7329
spec 2647 1 2648
spec 6345 5 7331
subst 7325 7188 7296 7330 7332
= 7286 2632
refl 3697
law 7335
subst 7334 8 13 5726 7336
subst 7287 7323 7296 7333 7337
subst 7287 7296 3715 7322 7338
subst 7288 3293 111 7295 7339
subst 7287 112 17 6834 7340
mp 7284 7285 7341
intro 7342
mp 3999 839 7343
intro 7344
gen 7345
mp 115 839 7346
intro 7347
dne 7348
mp 3225 839 7349
intro 7350
gen 7351
mp 115 839 7352
intro 7353
dne 7354
intro 7355
intro 7356
gen 7357
gen 7358
gen 7359
mp 125 7283 7360
intro 7361
= 3515 1
spec 105 0 839
= 2471 1
subst 7365 5 1 839 3518
mp 7363 7364 7366
intro 7367
intro 7368
gen 7369
gen 7370
mp 110 7362 7371
intro 7372
= 6208 192
spec 99 51 839
= 1 6
subst 7376 192 218 6281 6522
subst 6269 218 192 7377 6265
mp 7374 7375 7378
intro 7379
gen 7380
mp 102 7373 7381
intro 7382
spec 94 1 839
mp 3 7384 4371
intro 7385
gen 7386
mp 97 7383 7387
intro 7388
= 1749 1
spec 89 0 839
mp 7390 7391 6273
intro 7392
gen 7393
mp 92 7389 7394
intro 7395
* 1 0
= 7397 0
spec 84 0 839
mul0 1
law 7400
mp 7398 7399 7401
intro 7402
gen 7403
mp 87 7396 7404
intro 7405
* 596 5
= 7407 1
* 1 18
* 5 596
= 7410 1
+ 3601 64
+ 6811 6851
= 7413 1
+ 70 64
+ 147 6851
= 7416 3873
spec 66 1 839
spec 65 5 7418
refl 7415
law 7420
subst 7417 64 59 7419 7421
+ 1 6851
= 7413 7423
spec 65 17 7418
refl 7412
law 7426
subst 7424 3601 70 7425 7427
subst 7414 7415 77 7422 7428
* 5 112
+ 6811 59
= 7430 7431
spec 74 1 839
spec 73 17 7433
spec 7432 5 7434
subst 7411 7412 77 7429 7435
* 596 1
* 1 596
= 7437 7438
spec 66 18 839
spec 7439 1 7440
subst 7408 7409 77 7436 7441
gen 7442
gen 7443
gen 7444
mp 81 7406 7445
intro 7446
* 17 6545
* 17 192
+ 69 7449
= 7448 7450
imp 72 7451
all 7452
* 5 1749
+ 59 1739
= 7454 7455
ind 72
* 17 3515
= 7458 1
= 69 1
+ 59 0
+ 69 0
= 7462 367
= 1 1743
refl 1739
law 7465
subst 7464 1739 0 1752 7466
refl 7461
law 7468
subst 7463 0 1739 7467 7469
= 1 7462
add0 59
law 7472
subst 7471 7461 59 7473 7469
subst 7460 7461 7455 7470 7474
= 7458 70
refl 7454
law 7477
subst 7476 1749 1 6273 7478
subst 7459 59 7455 7475 7479
mp 7456 7457 7480
* 111 6559
= 7482 1
* 17 9
s 18
* 111 7485
= 7486 1
+ 68 17
* 111 18
+ 7489 111
= 7490 1
+ 71 17
+ 392 147
+ 7493 111
= 7494 1
+ 70 17
+ 69 7496
+ 147 111
+ 392 7498
= 7499 393
* 111 6
= 1 7501
mulS 17 1
law 7503
refl 7449
law 7505
subst 7502 7449 7496 7504 7506
refl 7497
law 7508
subst 7500 7496 7449 7507 7509
+ 7493 1
+ 392 3873
= 7511 7512
+ 4417 1
+ 459 8
= 7514 7515
all 7516
spec 23 69 839
spec 7517 70 7518
spec 7513 17 7519
subst 7495 7497 7450 7510 7520
= 7490 2689
refl 7488
law 7523
subst 7522 68 71 839 7524
subst 7491 7492 7450 7521 7525
mulS 17 8
law 7527
subst 7487 7488 7450 7526 7528
= 7482 275
addS 5 1
law 7531
refl 7448
law 7533
subst 7530 6545 9 7532 7534
subst 7483 7484 7450 7529 7535
intro 7536
gen 7537
mp 7453 7481 7538
gen 7539
gen 7540
mp 75 7447 7541
intro 7542
* 5 192
* 192 5
= 7544 7545
imp 65 7546
all 7547
= 7397 48
ind 65
= 1739 1
= 1 675
refl 48
law 7553
subst 7552 48 0 2475 7554
subst 7551 0 48 7555 7401
mp 7549 7550 7556
* 17 6
= 7558 1
+ 59 5
+ 69 17
= 7561 1
+ 64 5
* 6 17
= 1 7564
spec 62 1 839
spec 61 5 7566
refl 7545
law 7568
subst 7565 7545 7563 7567 7569
= 7561 42
refl 7560
law 7572
subst 7571 59 64 839 7573
subst 7562 7563 7545 7570 7574
mulS 5 1
law 7576
subst 7559 7560 7545 7575 7577
intro 7578
gen 7579
mp 7548 7557 7580
gen 7581
mp 67 7543 7582
intro 7583
* 6 192
+ 7544 192
= 7585 7586
imp 61 7587
all 7588
+ 7397 0
= 5374 7590
ind 61
= 5378 1
= 1 1740
add0 7397
law 7595
refl 7590
law 7597
subst 7594 7590 7397 7596 7598
= 1 1739
refl 7397
law 7601
subst 7600 7397 0 7401 7602
subst 928 7397 7590 7599 7603
subst 7593 0 7590 7604 5382
mp 7591 7592 7605
* 167 6
= 7607 1
+ 4588 167
= 7609 1
+ 60 6
+ 69 5
+ 7612 167
= 7613 1
+ 60 5
s 7615
+ 7612 17
s 7617
= 7618 1
+ 7560 1
s 7620
+ 7561 5
s 7622
= 7623 1
+ 7560 192
+ 7561 6
= 7626 6547
= 1 7558
refl 7544
law 7629
subst 7628 7544 7560 7577 7630
refl 7625
law 7632
subst 7627 7560 7544 7631 7633
= 1 7626
addS 7560 1
law 7636
subst 7635 7625 7621 7637 7633
subst 7624 7625 7586 7634 7638
= 7618 192
+ 7612 1
+ 367 5
= 7641 7642
+ 4369 1
+ 393 5
= 7644 7645
all 7646
spec 29 59 839
spec 7647 1 7648
spec 7643 5 7649
refl 7616
law 7651
subst 7640 7615 7620 7650 7652
subst 7619 7621 7586 7639 7653
addS 60 5
law 7655
subst 7614 7616 7586 7654 7656
= 7609 6551
subst 7658 58 60 839 5513
subst 7610 7611 7586 7657 7659
mulS 6 1
law 7661
subst 7608 5511 7586 7660 7662
intro 7663
gen 7664
mp 7589 7606 7665
gen 7666
mp 63 7584 7667
intro 7668
* 51 192
= 7670 192
imp 56 7671
all 7672
* 51 0
= 7674 0
ind 56
mul0 51
law 7677
mp 7675 7676 7678
* 51 6
= 7680 1
+ 55 51
+ 6079 51
= 7683 1
+ 55 0
s 7685
+ 6079 0
s 7687
= 7688 1
s 55
s 6079
= 7691 192
refl 7690
law 7693
subst 7692 55 1 839 7694
= 7688 192
add0 55
law 7697
refl 7686
law 7699
subst 7696 7685 55 7698 7700
subst 7689 7690 192 7695 7701
addS 55 0
law 7703
subst 7684 7686 192 7702 7704
mulS 51 1
law 7706
subst 7681 7682 192 7705 7707
intro 7708
gen 7709
mp 7673 7679 7710
mp 57 7669 7711
intro 7712
= 3965 1
+ 7397 1
+ 1739 5
= 7716 1
= 7716 13
refl 7715
law 7719
subst 7718 7397 0 7401 7720
subst 7717 2 1 4371 7721
mulS 1 0
law 7723
subst 7714 7715 1 7722 7724
gen 7725
mp 54 7713 7726
intro 7727
* 0 192
= 7729 0
imp 49 7730
all 7731
* 0 0
= 7733 0
ind 49
mul0 0
law 7736
mp 7734 7735 7737
* 0 6
= 7739 1
+ 48 0
+ 675 0
= 7742 1
add0 48
law 7744
subst 7743 48 0 839 7745
mulS 0 1
law 7747
subst 7740 7741 0 7746 7748
intro 7749
gen 7750
mp 7732 7738 7751
mp 50 7728 7752
intro 7753
= 112 25
imp 7755 1780
= 127 8
imp 7757 1859
all 7758
spec 40 17 839
spec 7759 5 7760
spec 7756 1 7761
= 623 1
spec 14 5 6264
subst 7763 13 8 7764 839
subst 3404 42 8 7765 2692
mp 36 7762 7766
intro 7767
gen 7768
gen 7769
gen 7770
mp 47 7754 7771
intro 7772
+ 17 192
= 7774 6545
imp 7775 37
imp 38 7776
all 7777
= 3515 1749
imp 7779 103
ind 38
subst 7365 1749 1 6273 839
subst 475 3515 1 7782 3521
intro 7783
mp 7780 7781 7784
= 6624 9
inj 25 8
law 7787
+ 111 6
= 7789 1
subst 7790 6545 9 7532 839
= 1 7789
addS 17 1
law 7793
refl 7774
law 7795
subst 7792 7774 6624 7794 7796
subst 6627 7774 9 7791 7797
mp 7786 7788 7798
mp 36 839 7799
intro 7800
intro 7801
gen 7802
mp 7778 7785 7803
gen 7804
gen 7805
mp 41 7773 7806
intro 7807
+ 111 18
= 7809 1
+ 596 5
= 7811 1
+ 3132 1
+ 17 112
= 613 7814
spec 6751 17 6752
spec 7815 1 7816
= 7811 13
refl 19
law 7819
subst 7818 18 3132 3142 7820
subst 7812 7813 31 7817 7821
= 1 7811
+ 596 1
+ 111 25
= 7824 7825
spec 3717 5 3718
spec 7826 1 7827
subst 7823 19 20 7828 7820
subst 7810 19 31 7822 7829
gen 7830
gen 7831
gen 7832
mp 35 7808 7833
intro 7834
+ 17 13
+ 134 17
= 1 7837
spec 3717 1 3718
spec 6750 5 7839
refl 26
law 7841
subst 7838 26 7836 7840 7842
= 7809 112
refl 20
law 7845
subst 7844 8 13 5726 7846
subst 7810 7836 26 7843 7847
subst 7812 20 26 7848 7828
gen 7849
gen 7850
gen 7851
mp 30 7835 7852
intro 7853
+ 18 192
+ 17 6545
= 7855 7856
imp 21 7857
all 7858
+ 8 0
+ 5 1749
= 7860 7861
ind 21
+ 18 0
= 7864 1
= 18 25
= 1 3515
refl 1749
law 7868
subst 7867 1749 1 6273 7869
subst 7866 1 1749 7870 3523
add0 8
law 7872
subst 7865 8 7861 7871 7873
mp 7862 7863 7874
+ 596 6
= 7876 1
s 19
s 7811
= 7879 1
s 20
s 7809
= 7882 1
+ 17 9
+ 111 7485
= 7885 112
= 1 6559
subst 7887 6545 9 7532 6601
refl 7884
law 7889
subst 7886 9 6545 7888 7890
= 1 7885
addS 17 8
law 7893
subst 7892 7884 7881 7894 7890
subst 7883 7884 7856 7891 7895
= 7879 192
refl 7878
law 7898
subst 7897 19 20 839 7899
subst 7880 7881 7856 7896 7900
addS 18 1
law 7902
subst 7877 7878 7856 7901 7903
intro 7904
gen 7905
mp 7859 7875 7906
gen 7907
gen 7908
mp 24 7854 7909
intro 7910
+ 192 5
= 6545 7912
imp 14 7913
all 7914
= 1749 2
ind 14
= 1 5761
refl 2
law 7919
subst 7918 2 1 4371 7920
subst 7363 1 2 7921 6273
mp 7916 7917 7922
= 7485 1
s 13
+ 6 17
= 1 7926
spec 11 1 839
spec 10 5 7928
refl 7912
law 7930
subst 7927 7912 7925 7929 7931
= 7485 192
refl 9
law 7934
subst 7933 8 13 839 7935
subst 7924 7925 7912 7932 7936
subst 6560 9 7912 7937 7532
intro 7938
gen 7939
mp 7915 7923 7940
gen 7941
mp 16 7911 7942
intro 7943
+ 6 192
s 6545
= 7945 7946
imp 10 7947
all 7948
+ 192 0
= 7950 6270
ind 10
+ 6 0
= 7953 1
subst 6500 1 1749 7870 6522
add0 192
law 7956
subst 7954 192 6270 7955 7957
mp 7951 7952 7958
+ 167 6
= 7960 1
s 7
s 6561
= 7963 1
s 9
s 7485
= 7966 192
refl 7965
law 7968
subst 7967 9 6545 7888 7969
= 7963 192
refl 7962
law 7972
subst 7971 7 9 839 7973
subst 7964 7965 7946 7970 7974
addS 6 1
law 7976
subst 7961 7962 7946 7975 7977
intro 7978
gen 7979
mp 7949 7959 7980
gen 7981
mp 12 7944 7982
intro 7983
+ 0 192
= 7985 192
imp 3 7986
all 7987
= 1746 0
ind 3
mp 7989 7990 1748
+ 0 6
= 7992 1
s 2
s 5761
= 7995 192
refl 7994
law 7997
subst 7996 2 1 839 7998
addS 0 1
law 8000
subst 7993 7994 192 7999 8001
intro 8002
gen 8003
mp 7988 7991 8004
mp 4 7984 8005"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 6
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 6 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((((((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → False) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0))))) → (((∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0)))) → (((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((((∃ n1 : Nat, (n0 = (n1 + n1))) → False) → (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = (Nat.succ 0))))) → ((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = (Nat.succ 0)))) ∧ (∃ n1 : Nat, (n0 = (n1 + n1))))) → False)) :=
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
