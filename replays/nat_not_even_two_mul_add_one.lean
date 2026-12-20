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
s 1
v n1
* 2 3
+ 4 1
v n0
+ 6 6
= 5 7
bot
imp 8 9
all 10
imp 11 9
imp 12 9
all 13"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 5 1
= 25 5
imp 91 80
all 92
imp 93 80
imp 90 94
all 95
all 96
v n3
+ 98 1
= 99 17
imp 100 80
all 101
imp 102 80
= 99 5
imp 104 80
all 105
imp 106 80
imp 94 107
imp 103 108
all 109
all 110
all 111
v n4
+ 113 1
= 114 98
imp 115 80
all 116
imp 117 80
* 113 17
+ 119 1
* 98 5
= 120 121
imp 122 80
all 123
imp 124 80
imp 94 125
imp 118 126
all 127
all 128
all 129
all 130
s 17
+ 132 1
= 133 6
imp 134 80
all 135
imp 136 80
imp 94 137
all 138
all 139
= 7 5
imp 141 80
all 142
imp 143 80
imp 144 80
all 145
= 1 0
imp 147 80
s 1
= 5 149
imp 150 80
all 151
imp 152 80
imp 148 153
all 154
imp 94 80
= 8 17
imp 157 80
all 158
imp 159 80
imp 156 160
all 161
all 162
imp 90 80
= 133 5
imp 165 80
all 166
imp 167 80
imp 164 168
imp 94 169
all 170
all 171
= 7 17
imp 173 80
all 174
imp 175 80
imp 156 176
all 177
all 178
s 51
* 180 1
* 180 5
+ 182 51
= 181 183
imp 184 80
all 185
all 186
imp 186 80
imp 188 80
all 189
+ 1 1
= 5 191
imp 192 80
all 193
imp 194 80
= 181 5
imp 196 80
all 197
imp 198 80
imp 195 199
imp 199 195
imp 201 80
imp 200 202
imp 203 80
all 204
= 183 191
imp 206 80
all 207
imp 208 80
imp 209 80
all 210
hyp
spec 210 1 212
gen 213
intro 214
spec 189 1 212
imp 209 188
imp 188 209
imp 218 80
imp 217 219
+ 181 51
spec 204 221 212
mp 217 212 212
intro 223
intro 224
mp 220 222 225
intro 226
dne 227
mp 209 228 212
mp 188 216 229
intro 230
gen 231
mp 211 215 232
intro 233
= 181 17
imp 235 80
all 236
imp 237 80
spec 236 1 212
= 182 1
= 1 17
refl 5
law 242
subst 241 5 191 212 243
+ 51 51
* 245 1
* 245 5
= 247 1
+ 52 52
* 51 5
+ 250 250
= 251 1
+ 1 52
+ 5 250
= 254 8
spec 53 1 212
refl 253
law 257
subst 255 52 1 256 258
+ 1 250
= 251 260
refl 249
law 262
subst 261 52 1 256 263
subst 252 253 191 259 264
= 246 249
+ 51 5
* 267 1
+ 52 56
= 268 269
all 270
spec 77 51 212
spec 271 51 272
spec 266 1 273
subst 248 249 191 265 274
= 182 61
= 1 245
= 245 1
+ 51 0
s 279
= 280 149
add0 51
law 282
refl 280
law 284
subst 281 279 51 283 285
addS 51 0
law 287
subst 278 280 180 286 288
refl 245
law 290
subst 277 245 180 289 291
refl 181
law 293
subst 276 180 245 292 294
subst 240 246 191 275 295
subst 240 191 5 244 296
mp 196 239 297
intro 298
mp 238 212 299
intro 300
gen 301
mp 194 212 302
intro 303
dne 304
intro 305
mp 200 212 306
= 17 191
imp 308 80
all 309
imp 310 80
spec 309 1 212
= 17 1
= 1 182
subst 314 181 5 212 294
subst 313 181 191 296 315
mp 192 312 316
intro 317
mp 311 212 318
intro 319
gen 320
mp 198 212 321
intro 322
dne 323
intro 324
mp 201 307 325
intro 326
gen 327
mp 205 234 328
intro 329
* 180 17
+ 331 51
= 181 332
imp 333 80
spec 186 5 212
spec 334 1 335
mp 184 336 212
mp 80 212 337
intro 338
gen 339
mp 186 212 340
intro 341
dne 342
intro 343
gen 344
mp 190 330 345
intro 346
imp 160 80
s 332
+ 349 1
= 350 332
imp 351 80
all 352
imp 353 80
spec 145 183 212
+ 332 1
= 356 332
imp 357 80
all 358
imp 359 80
* 180 98
+ 361 51
s 362
+ 363 1
= 364 362
imp 365 80
all 366
imp 367 80
+ 362 1
= 369 5
imp 370 80
all 371
imp 372 80
= 364 5
imp 374 80
all 375
imp 376 80
imp 373 377
imp 368 378
* 180 113
+ 380 51
s 381
+ 382 1
= 383 17
imp 384 80
all 385
imp 386 80
= 383 5
imp 388 80
all 389
imp 390 80
imp 94 391
imp 387 392
all 393
s 183
spec 111 395 212
spec 394 183 396
spec 379 183 397
* 180 132
+ 399 1
= 400 332
imp 401 80
all 402
imp 403 80
= 350 399
imp 405 80
all 406
imp 407 80
s 98
* 180 409
= 364 410
imp 411 80
all 412
imp 413 80
+ 410 1
= 415 5
imp 416 80
all 417
imp 418 80
imp 419 377
imp 414 420
* 180 6
spec 394 422 396
spec 421 183 423
= 395 422
= 349 1
imp 426 377
spec 96 395 212
spec 427 422 428
+ 5 5
+ 51 430
+ 51 431
= 1 399
= 399 1
* 245 267
+ 51 17
* 245 436
= 437 1
+ 267 267
+ 436 436
= 440 1
+ 5 267
+ 51 442
+ 17 436
+ 51 444
+ 51 1
= 445 446
+ 17 446
+ 51 25
= 448 449
+ 98 8
+ 5 99
= 451 452
all 453
spec 34 5 212
spec 454 51 455
spec 450 5 456
refl 443
law 458
subst 447 442 431 457 459
+ 436 1
= 461 449
+ 267 1
+ 51 8
= 463 464
all 465
spec 23 51 212
spec 466 5 467
spec 462 267 468
subst 441 443 432 460 469
* 51 267
+ 471 471
* 51 436
+ 473 473
= 474 1
+ 267 471
+ 436 473
= 477 461
= 473 1
* 51 51
+ 480 250
* 51 17
+ 480 482
= 483 1
+ 51 250
+ 51 482
= 486 446
spec 53 5 212
refl 485
law 489
subst 487 250 5 488 490
+ 1 482
= 483 492
spec 53 51 212
refl 481
law 495
subst 493 480 51 494 496
subst 484 485 267 491 497
* 51 446
+ 480 52
= 499 500
* 51 8
+ 250 52
= 502 503
all 504
spec 71 51 212
spec 505 51 506
spec 501 5 507
subst 479 481 267 498 508
refl 476
law 510
subst 478 471 267 509 511
+ 1 473
= 474 513
refl 472
law 515
subst 514 471 267 509 516
subst 475 476 439 512 517
spec 266 267 273
subst 438 472 439 518 519
subst 438 439 432 470 520
* 245 6
* 245 132
= 523 246
= 132 1
+ 5 51
= 25 42
spec 15 5 212
spec 527 51 528
+ 17 51
= 1 530
= 530 1
+ 5 0
s 533
+ 17 0
s 535
= 536 149
add0 5
law 538
refl 534
law 540
subst 537 533 5 539 541
addS 5 0
law 543
subst 532 534 6 542 544
refl 526
law 546
subst 531 526 6 545 547
subst 525 526 267 529 548
refl 522
law 550
subst 524 6 267 549 551
* 1 132
= 399 553
refl 422
law 555
subst 554 180 245 292 556
subst 434 522 435 552 557
subst 434 435 432 521 558
subst 433 422 432 559 556
+ 431 51
+ 17 17
+ 51 562
+ 563 51
= 564 1
+ 430 51
+ 51 566
+ 562 51
+ 51 568
= 569 446
= 568 1
+ 5 526
+ 17 530
= 573 25
refl 572
law 575
subst 574 526 267 529 576
+ 562 1
+ 17 25
= 578 579
+ 98 5
+ 581 1
= 582 451
all 583
spec 23 5 212
spec 584 5 585
spec 580 51 586
subst 571 572 442 577 587
subst 571 442 431 457 588
refl 567
law 590
subst 570 566 431 589 591
+ 563 1
+ 51 578
= 593 594
spec 466 430 467
spec 595 51 596
subst 565 567 432 592 597
s 431
= 1 564
+ 431 0
s 601
+ 563 0
s 603
= 604 149
add0 431
law 606
refl 602
law 608
subst 605 601 431 607 609
addS 431 0
law 611
subst 565 602 599 610 612
refl 561
law 614
subst 600 561 599 613 615
= 349 149
= 332 1
+ 1 51
= 332 619
= 331 1
* 245 17
= 622 1
+ 482 482
= 624 1
+ 17 482
= 626 25
refl 254
law 628
subst 627 250 5 488 629
= 624 492
refl 251
law 632
subst 631 250 5 488 633
subst 625 254 430 630 634
spec 266 5 273
subst 623 251 430 635 636
* 1 17
= 331 638
refl 182
law 640
subst 639 180 245 292 641
subst 621 247 430 637 642
refl 183
law 644
subst 620 182 430 643 645
subst 618 566 431 589 646
refl 395
law 648
subst 617 183 431 647 649
subst 426 599 561 616 650
subst 426 561 432 598 651
subst 426 432 422 560 652
mp 425 429 653
mp 408 424 654
+ 182 1
= 656 332
imp 657 80
all 658
imp 659 80
= 400 182
imp 661 80
all 662
imp 663 80
= 415 331
imp 665 80
all 666
imp 667 80
+ 331 1
= 669 5
imp 670 80
all 671
imp 672 80
imp 673 419
imp 668 674
s 113
* 180 676
+ 677 1
= 678 17
imp 679 80
all 680
imp 681 80
= 678 5
imp 683 80
all 684
imp 685 80
imp 94 686
imp 682 687
all 688
spec 111 422 212
spec 689 181 690
spec 675 183 691
+ 180 1
= 693 180
imp 694 80
all 695
imp 696 80
+ 409 1
= 698 5
imp 699 80
all 700
imp 701 80
= 415 182
imp 703 80
all 704
imp 705 80
imp 702 706
imp 697 707
= 669 182
imp 709 80
all 710
imp 711 80
imp 94 712
imp 697 713
all 714
= 693 98
imp 716 80
all 717
imp 718 80
= 669 121
imp 720 80
all 721
imp 722 80
imp 94 723
imp 719 724
all 725
all 726
spec 130 180 212
spec 727 180 728
spec 715 6 729
spec 708 1 730
spec 83 180 212
mp 697 731 732
spec 178 1 212
spec 177 5 734
mp 348 735 212
mp 168 733 736
mp 664 692 737
imp 240 673
spec 96 181 212
spec 739 183 740
mp 184 741 212
mp 660 738 742
mp 404 655 743
mp 354 398 744
spec 83 183 212
mp 360 745 746
mp 354 355 747
mp 80 212 748
intro 749
s 331
+ 751 1
= 752 331
imp 753 80
all 754
imp 755 80
spec 145 182 212
= 669 331
imp 758 80
all 759
imp 760 80
s 361
+ 762 1
= 763 361
imp 764 80
all 765
imp 766 80
+ 361 1
= 768 5
imp 769 80
all 770
imp 771 80
= 763 5
imp 773 80
all 774
imp 775 80
imp 772 776
imp 767 777
s 380
+ 779 1
= 780 17
imp 781 80
all 782
imp 783 80
= 780 5
imp 785 80
all 786
imp 787 80
imp 94 788
imp 784 789
all 790
s 182
spec 111 792 212
spec 791 182 793
spec 778 182 794
= 656 331
imp 796 80
all 797
imp 798 80
= 752 182
imp 800 80
all 801
imp 802 80
= 763 331
imp 804 80
all 805
imp 806 80
imp 673 776
imp 807 808
spec 791 181 793
spec 809 182 810
= 792 181
= 751 1
imp 813 776
spec 96 792 212
spec 814 181 815
subst 314 181 183 212 294
= 1 332
subst 818 183 431 647 645
s 430
= 1 568
+ 430 0
s 822
+ 562 0
s 824
= 825 149
add0 430
law 827
refl 823
law 829
subst 826 822 430 828 830
addS 430 0
law 832
subst 571 823 820 831 833
refl 566
law 835
subst 821 566 820 834 836
= 751 149
refl 792
law 839
subst 838 182 430 643 840
subst 813 820 566 837 841
subst 813 566 431 589 842
subst 813 431 183 819 843
subst 813 183 181 817 844
mp 812 816 845
mp 803 811 846
spec 715 1 729
spec 714 5 848
mp 697 849 732
mp 160 850 212
mp 799 847 851
mp 756 795 852
spec 83 182 212
mp 761 853 854
mp 756 757 855
mp 80 212 856
intro 857
mp 348 750 858
intro 859
dne 860
intro 861
gen 862
gen 863
mp 187 347 864
intro 865
= 1 5
imp 867 80
spec 171 1 212
spec 170 5 869
imp 107 80
= 8 98
imp 872 80
all 873
imp 874 80
imp 871 875
spec 162 5 212
spec 876 1 877
mp 156 878 212
mp 160 870 879
imp 313 107
spec 96 5 212
spec 881 1 882
refl 1
law 884
subst 867 1 5 212 885
mp 90 883 886
mp 94 212 887
intro 888
mp 868 880 889
intro 890
gen 891
gen 892
mp 179 866 893
intro 894
= 698 17
imp 896 80
all 897
imp 898 80
spec 154 1 212
mp 148 900 212
+ 676 1
= 902 98
imp 903 80
all 904
imp 905 80
spec 904 1 212
+ 676 5
= 908 1
= 1 98
+ 113 17
= 1 911
refl 581
law 913
subst 912 581 17 212 914
refl 17
law 916
subst 910 17 581 915 917
= 908 114
subst 241 5 149 212 243
+ 1 98
+ 51 921
+ 98 149
+ 113 6
= 1 924
= 924 1
+ 98 446
+ 113 267
= 928 1
+ 51 99
+ 113 5
+ 51 931
= 932 446
+ 1 113
= 114 934
spec 15 98 212
spec 935 1 936
refl 930
law 938
subst 933 99 921 937 939
+ 113 446
+ 51 114
= 941 942
v n5
+ 944 8
+ 944 1
+ 5 946
= 945 947
all 948
spec 34 98 212
spec 949 51 950
spec 943 1 951
subst 929 930 922 940 952
= 924 114
= 6 1
spec 15 1 212
spec 14 51 956
= 1 526
= 526 1
+ 1 0
s 960
= 534 149
add0 1
law 963
refl 961
law 965
subst 962 960 1 964 966
addS 1 0
law 968
subst 959 961 149 967 969
refl 619
law 971
subst 958 619 149 970 972
subst 955 619 446 957 973
refl 923
law 975
subst 954 149 446 974 976
subst 926 927 922 953 977
subst 925 923 922 978 976
+ 51 98
+ 980 1
+ 51 113
+ 982 5
= 983 1
+ 982 1
= 985 942
spec 466 98 467
spec 986 1 987
subst 984 930 922 940 988
= 908 13
= 676 1
+ 98 51
spec 935 51 936
+ 113 51
= 1 994
= 994 1
+ 98 0
s 997
+ 113 0
s 999
= 1000 149
add0 98
law 1002
refl 998
law 1004
subst 1001 997 98 1003 1005
addS 98 0
law 1007
subst 996 998 409 1006 1008
refl 992
law 1010
subst 995 992 409 1009 1011
subst 991 992 980 993 1012
refl 698
law 1014
subst 990 409 980 1013 1015
subst 909 981 922 989 1016
subst 909 922 923 979 1017
subst 919 149 5 920 1018
subst 909 581 17 918 1019
mp 896 907 1020
intro 1021
mp 906 212 1022
intro 1023
gen 1024
mp 152 901 1025
intro 1026
dne 1027
mp 899 212 1028
intro 1029
= 98 1
= 98 99
subst 867 1 0 212 885
= 1 997
add0 17
law 1035
refl 535
law 1037
subst 1034 535 17 1036 1038
subst 1032 0 1 1033 1039
subst 1031 25 5 212 1040
mp 37 212 1041
intro 1042
dne 1043
mp 899 212 1044
intro 1045
mp 148 1030 1046
intro 1047
dne 1048
mp 899 212 1049
intro 1050
gen 1051
mp 93 212 1052
intro 1053
dne 1054
intro 1055
intro 1056
gen 1057
gen 1058
mp 172 895 1059
intro 1060
imp 168 80
= 8 132
imp 1063 80
all 1064
imp 1065 80
imp 1062 1066
all 1067
imp 162 1068
all 1069
imp 88 80
= 8 0
imp 1072 80
all 1073
imp 1074 80
imp 1071 1075
all 1076
ind 162
spec 88 1 212
mp 88 212 1079
intro 1080
dne 1081
intro 1082
gen 1083
mp 1077 1078 1084
= 25 409
imp 1086 80
all 1087
imp 1088 80
= 8 676
imp 1090 80
all 1091
imp 1092 80
spec 139 1 212
spec 138 17 1094
= 114 5
imp 1096 80
all 1097
imp 1098 80
imp 1099 80
= 8 113
imp 1101 80
all 1102
imp 1103 80
imp 1100 1104
spec 1105 1 212
= 902 5
imp 1107 80
all 1108
imp 1109 80
= 902 6
imp 1111 80
all 1112
imp 1113 80
imp 1099 1114
spec 139 17 212
spec 1115 1 1116
mp 107 1117 212
subst 1110 149 5 920 1118
mp 899 212 1119
intro 1120
mp 871 1106 1121
mp 875 1095 1122
subst 1093 149 5 920 1123
mp 1089 212 1124
intro 1125
gen 1126
mp 152 901 1127
intro 1128
dne 1129
mp 1066 212 1130
intro 1131
= 8 409
imp 1133 80
all 1134
imp 1135 80
spec 88 6 212
subst 1136 0 1 1033 1137
mp 1066 212 1138
intro 1139
mp 148 1132 1140
intro 1141
dne 1142
intro 1143
gen 1144
intro 1145
gen 1146
mp 1070 1085 1147
mp 163 1061 1148
intro 1149
= 149 0
imp 1151 80
= 6 149
imp 1153 80
all 1154
imp 1155 80
imp 1152 1156
imp 154 1157
all 1158
= 0 0
imp 1160 80
= 0 149
imp 1162 80
all 1163
imp 1164 80
imp 1161 1165
ind 154
refl 0
law 1168
mp 1160 212 1169
intro 1170
dne 1171
intro 1172
mp 1166 1167 1173
= 149 149
spec 1154 1 212
refl 149
law 1177
mp 1175 1176 1178
intro 1179
intro 1180
intro 1181
gen 1182
mp 1159 1174 1183
mp 155 1150 1184
intro 1185
nz 1
law 1187
+ 5 149
= 1189 533
+ 1 6
= 1191 960
= 6 0
imp 1192 1193
+ 1 132
= 1195 13
= 132 5
imp 1196 1197
all 1198
spec 46 149 212
spec 1199 0 1200
spec 1194 5 1201
+ 17 6
= 1203 1
+ 132 5
= 1205 1
= 1 535
refl 533
law 1208
subst 1207 533 5 539 1209
subst 1206 5 533 1210 212
+ 51 13
= 1 1205
+ 436 5
= 1214 1
+ 51 18
= 1216 446
spec 527 1 528
refl 464
law 1219
subst 1217 8 13 1218 1220
spec 462 1 468
subst 1215 464 1212 1221 1222
= 1205 13
refl 7
law 1225
subst 1224 6 267 549 1226
subst 1206 463 1212 1223 1227
subst 1213 7 1212 1228 1226
+ 5 446
+ 17 267
= 1231 1
spec 450 1 456
subst 1232 464 1212 1221 1233
= 1203 25
refl 1189
law 1236
subst 1235 149 446 974 1237
subst 1204 1230 1212 1234 1238
subst 1204 1212 7 1229 1239
subst 1204 7 533 1211 1240
mp 1190 1202 1241
mp 1151 1188 1242
mp 80 212 1243
intro 1244
gen 1245
mp 143 212 1246
intro 1247
dne 1248
intro 1249
gen 1250
mp 146 1186 1251
intro 1252
= 698 132
imp 1254 80
all 1255
imp 1256 80
spec 1255 1 212
+ 409 5
= 1259 149
= 1 581
refl 25
law 1262
subst 1261 25 5 212 1263
subst 241 5 25 1264 243
= 1259 1
+ 51 42
s 25
s 581
= 1 1269
= 1269 1
+ 42 51
+ 5 98
+ 1273 51
= 1274 1
+ 1 436
= 1230 464
spec 34 1 212
spec 33 51 1278
spec 1277 17 1279
+ 1 530
+ 5 992
= 1282 8
= 99 921
spec 15 17 212
spec 1284 51 1285
refl 1281
law 1287
subst 1283 530 436 1286 1288
+ 1273 1
= 1290 452
spec 23 1 212
spec 22 17 1292
spec 1291 51 1293
subst 1275 1281 1276 1289 1294
subst 1275 1276 1267 1280 1295
s 42
= 1 1274
+ 42 0
s 1299
+ 1273 0
s 1301
= 1302 149
add0 42
law 1304
refl 1300
law 1306
subst 1303 1299 42 1305 1307
addS 42 0
law 1309
subst 1275 1300 1297 1308 1310
refl 1272
law 1312
subst 1298 1272 1297 1311 1313
= 1269 149
spec 1284 1 1285
refl 1268
law 1317
subst 1315 25 42 1316 1318
subst 1271 1297 1272 1314 1319
subst 1271 1272 1267 1296 1320
subst 1270 1268 1267 1321 1318
+ 980 5
= 1323 1
+ 51 581
= 1325 446
refl 449
law 1327
subst 1326 25 42 1316 1328
= 981 930
spec 466 17 467
spec 1330 1 1331
subst 1324 449 1267 1329 1332
= 1259 13
= 409 1
= 1 992
= 992 1
= 998 149
refl 536
law 1339
subst 1338 535 17 1036 1340
addS 17 0
law 1342
subst 1337 536 132 1341 1343
refl 530
law 1345
subst 1336 530 132 1344 1346
subst 1335 530 436 1286 1347
refl 133
law 1349
subst 1334 132 436 1348 1350
subst 1266 461 1267 1333 1351
subst 1266 1267 1268 1322 1352
subst 1260 25 5 1265 1353
mp 134 1258 1354
intro 1355
mp 1257 212 1356
intro 1357
gen 1358
mp 93 212 1359
intro 1360
dne 1361
intro 1362
gen 1363
gen 1364
mp 140 1253 1365
intro 1366
* 944 98
+ 1368 1
= 1369 119
imp 1370 80
all 1371
imp 1372 80
v n6
* 1374 113
+ 1375 1
= 1376 1368
imp 1377 80
all 1378
imp 1379 80
* 5 98
* 113 1
+ 1381 1382
+ 1368 1383
= 1384 119
spec 1378 1383 212
* 17 113
+ 1387 61
+ 1375 1388
* 1 98
= 1389 1390
+ 944 5
= 1 944
+ 1374 17
= 1 1394
refl 1392
law 1396
subst 1395 1392 113 212 1397
refl 113
law 1399
subst 1393 113 1392 1398 1400
* 1394 5
+ 1387 1402
+ 1375 1403
* 1394 1
= 1404 1405
= 1 931
refl 99
law 1408
subst 1407 99 17 212 1409
subst 910 17 99 1410 917
= 1404 1
* 1 944
* 98 944
+ 1381 1414
+ 1413 1415
+ 61 1416
* 1392 99
* 1394 931
= 1 1419
= 1419 1
+ 5 944
* 1422 921
+ 17 1374
+ 5 113
* 1424 1425
= 1426 1
+ 61 1381
+ 1413 1414
+ 1428 1429
* 5 17
+ 1431 1387
* 5 1374
* 113 1374
+ 1433 1434
+ 1432 1435
= 1436 1
+ 1381 1429
+ 61 1438
+ 1387 1435
+ 1431 1440
+ 1431 1
= 1441 1442
+ 1433 1
+ 1387 1444
+ 1387 1
+ 1433 1446
= 1445 1447
+ 1414 8
+ 1414 1
+ 5 1450
= 1449 1451
all 1452
spec 34 1381 212
spec 1453 1413 1454
spec 1448 1414 1455
refl 1439
law 1457
subst 1443 1438 1416 1456 1458
+ 1432 1
+ 1431 1446
= 1460 1461
* 17 98
+ 1463 5
+ 1464 1
+ 1463 8
= 1465 1466
all 1467
spec 23 61 212
spec 1468 1381 1469
spec 1462 1429 1470
subst 1437 1439 1417 1459 1471
* 5 921
* 944 921
+ 1473 1474
* 17 1425
* 1374 1425
+ 1476 1477
= 1478 1
+ 1428 1474
+ 1432 1477
= 1481 1460
= 1477 1
* 944 1
+ 1484 1368
* 1374 5
+ 1486 1375
= 1487 1
+ 1413 1368
+ 1433 1375
= 1490 1444
* 1374 1
* 1 1374
= 1492 1493
spec 63 944 212
spec 1494 98 1495
refl 1489
law 1497
subst 1491 1368 1414 1496 1498
+ 1 1375
= 1487 1500
spec 1494 1 1495
refl 1485
law 1503
subst 1501 1484 1413 1502 1504
subst 1488 1489 1429 1499 1505
* 1374 8
+ 1486 1492
= 1507 1508
v n7
* 1510 8
* 1510 5
* 1510 1
+ 1512 1513
= 1511 1514
all 1515
spec 71 944 212
spec 1516 1 1517
spec 1509 98 1518
subst 1483 1485 1429 1506 1519
refl 1480
law 1521
subst 1482 1474 1429 1520 1522
+ 1 1477
= 1478 1524
= 1476 1
+ 56 1381
+ 66 1387
+ 1 1387
= 1528 1529
= 67 638
spec 63 5 212
spec 1531 1 1532
refl 1527
law 1534
subst 1530 56 61 1533 1535
* 98 8
* 98 1
+ 121 1538
= 1537 1539
all 1540
spec 71 5 212
spec 1541 1 1542
spec 69 98 1543
subst 1526 1527 1428 1536 1544
refl 1475
law 1546
subst 1525 1473 1428 1545 1547
subst 1479 1480 1430 1523 1548
* 1424 1
+ 67 1492
= 1550 1551
* 581 1
+ 1538 56
= 1553 1554
all 1555
spec 77 5 212
spec 1556 944 1557
spec 1552 921 1558
subst 1427 1475 1430 1549 1559
subst 1427 1430 1417 1472 1560
* 1422 99
* 1424 931
= 1563 1550
refl 1562
law 1565
subst 1564 99 921 937 1566
* 1 931
= 1419 1568
+ 1374 1
+ 1 1374
= 1570 1571
spec 15 944 212
spec 1572 5 1573
refl 1418
law 1575
subst 1569 1392 1422 1574 1576
subst 1421 1562 1423 1567 1577
subst 1421 1423 1417 1561 1578
subst 1420 1418 1417 1579 1576
+ 1413 1381
+ 61 1581
+ 1414 1582
+ 1433 1387
+ 1431 1584
+ 1434 1585
= 1586 1
+ 1414 1581
+ 61 1588
+ 1434 1584
+ 1431 1590
= 1591 1442
= 1590 1
+ 1414 1381
+ 1413 1594
+ 1434 1387
+ 1433 1596
= 1597 1444
+ 1434 1
+ 1 1434
= 1599 1600
spec 15 1414 212
spec 1601 1381 1602
refl 1595
law 1604
subst 1598 1594 1415 1603 1605
+ 1434 1444
+ 1433 1599
= 1607 1608
* 944 1510
+ 1610 8
+ 1610 1
+ 5 1612
= 1611 1613
all 1614
spec 34 1414 212
spec 1615 1413 1616
spec 1609 1381 1617
subst 1593 1595 1416 1606 1618
refl 1589
law 1620
subst 1592 1588 1416 1619 1621
+ 1434 1442
+ 1431 1599
= 1623 1624
spec 1615 61 1616
spec 1625 1581 1626
subst 1587 1589 1417 1622 1627
* 1392 1
+ 1381 1629
+ 1414 1630
+ 1434 1403
= 1632 1599
= 1403 1
+ 61 1413
+ 1381 1635
+ 1431 1433
+ 1387 1637
= 1638 1
+ 1381 1413
+ 61 1640
+ 1387 1433
+ 1431 1642
= 1643 1442
= 1446 1529
spec 15 1381 212
spec 1645 1413 1646
refl 1641
law 1648
subst 1644 1640 1581 1647 1649
+ 1387 1442
= 1651 1461
spec 1453 61 1454
spec 1652 1413 1653
subst 1639 1641 1582 1650 1654
= 1403 1446
= 1402 1
* 1422 1
* 1424 5
= 1659 1
+ 56 1484
+ 66 1486
= 1662 1
+ 61 1484
+ 1431 1486
= 1665 1442
refl 1664
law 1667
subst 1666 1484 1413 1502 1668
+ 1 1486
= 1662 1670
refl 1661
law 1672
subst 1671 56 61 1533 1673
subst 1663 1664 1635 1669 1674
spec 1552 1 1558
subst 1660 1661 1635 1675 1676
= 1402 61
refl 1629
law 1679
subst 1678 1392 1422 1574 1680
subst 1657 1658 1635 1677 1681
refl 1630
law 1683
subst 1656 1629 1635 1682 1684
subst 1634 1636 1582 1655 1685
refl 1631
law 1687
subst 1633 1630 1582 1686 1688
+ 1 1403
= 1404 1690
+ 1368 1630
refl 1692
law 1693
subst 1691 1368 1414 1496 1694
subst 1412 1631 1583 1689 1695
subst 1412 1583 1417 1628 1696
subst 1412 1417 1418 1580 1697
subst 1406 99 17 1411 1698
subst 1391 1392 113 1401 1699
mp 1385 1386 1700
intro 1701
mp 1380 212 1702
intro 1703
gen 1704
mp 102 212 1705
intro 1706
dne 1707
mp 1373 212 1708
intro 1709
gen 1710
mp 117 212 1711
intro 1712
dne 1713
intro 1714
intro 1715
gen 1716
gen 1717
gen 1718
gen 1719
mp 131 1367 1720
intro 1721
= 114 17
imp 1723 80
all 1724
imp 1725 80
= 946 98
imp 1727 80
all 1728
imp 1729 80
+ 113 8
= 1731 17
spec 1728 8 212
+ 944 18
= 1734 1
= 1734 13
= 1 113
+ 944 17
= 1 1738
refl 931
law 1740
subst 1739 931 98 212 1741
refl 98
law 1743
subst 1737 98 931 1742 1744
+ 1 1425
+ 931 1
+ 1738 5
= 1 1748
= 1748 1
+ 1425 1
+ 17 944
+ 1752 5
= 1753 1
+ 5 934
spec 454 1 455
spec 32 113 1756
+ 5 114
+ 17 1392
= 1759 25
+ 1 944
= 946 1761
spec 15 113 212
spec 1762 1 1763
refl 1758
law 1765
subst 1760 114 934 1764 1766
+ 1752 1
+ 17 946
= 1768 1769
spec 584 113 585
spec 1770 1 1771
subst 1754 1758 1755 1767 1772
subst 1754 1755 1746 1757 1773
= 1748 13
spec 1762 5 1763
refl 1747
law 1777
subst 1775 931 1425 1776 1778
subst 1750 1751 1746 1774 1779
subst 1749 1747 1746 1780 1778
+ 113 13
+ 5 17
+ 944 1783
= 1784 1
+ 1 931
+ 5 1738
= 1787 8
refl 1786
law 1789
subst 1788 931 1425 1776 1790
+ 1374 8
+ 5 1570
= 1792 1793
all 1794
spec 34 113 212
spec 1795 1 1796
spec 948 5 1797
subst 1785 1786 1746 1791 1798
= 1734 946
refl 1731
law 1801
subst 1800 8 13 1218 1802
subst 1735 1782 1746 1799 1803
subst 1735 1746 1747 1781 1804
subst 1736 931 98 1745 1805
subst 1735 99 17 1411 1806
mp 1732 1733 1807
intro 1808
mp 1730 212 1809
intro 1810
gen 1811
mp 102 212 1812
intro 1813
dne 1814
mp 1726 212 1815
intro 1816
gen 1817
mp 102 212 1818
intro 1819
dne 1820
intro 1821
intro 1822
gen 1823
gen 1824
gen 1825
mp 112 1722 1826
intro 1827
= 533 1
spec 92 0 212
= 535 1
subst 1831 5 1 212 539
mp 1829 1830 1832
intro 1833
intro 1834
gen 1835
gen 1836
mp 97 1828 1837
intro 1838
spec 86 1 212
spec 3 1 212
mp 3 1840 1841
intro 1842
gen 1843
mp 89 1839 1844
intro 1845
= 960 1
spec 81 0 212
mp 1847 1848 964
intro 1849
gen 1850
mp 84 1846 1851
intro 1852
+ 98 17
* 1854 5
= 1855 1
* 1 18
* 5 1854
= 1858 1
+ 638 61
+ 1381 1431
= 1861 1
+ 67 61
+ 121 1431
+ 121 1
= 1864 1865
spec 63 1 212
spec 62 5 1867
refl 1863
law 1869
subst 1866 61 56 1868 1870
+ 1 1431
= 1861 1872
spec 62 17 1867
refl 1860
law 1875
subst 1873 638 67 1874 1876
subst 1862 1863 74 1871 1877
* 5 99
+ 1381 56
= 1879 1880
spec 71 1 212
spec 70 17 1882
spec 1881 5 1883
subst 1859 1860 74 1878 1884
* 1854 1
* 1 1854
= 1886 1887
spec 63 18 212
spec 1888 1 1889
subst 1856 1857 74 1885 1890
gen 1891
gen 1892
gen 1893
mp 78 1853 1894
intro 1895
* 17 1189
* 17 149
+ 66 1898
= 1897 1899
imp 69 1900
all 1901
* 5 960
* 5 0
+ 56 1904
= 1903 1905
ind 69
* 17 533
= 1908 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1912 1913
* 17 0
= 1 1915
mul0 5
law 1917
refl 1904
law 1919
subst 1916 1904 0 1918 1920
refl 1911
law 1922
subst 1914 0 1904 1921 1923
= 1 1912
add0 56
law 1926
subst 1925 1911 56 1927 1923
subst 1910 1911 1905 1924 1928
= 1908 67
refl 1903
law 1931
subst 1930 960 1 964 1932
subst 1909 56 1905 1929 1933
mp 1906 1907 1934
* 98 1203
= 1936 1
* 17 9
s 18
* 98 1939
= 1940 1
+ 65 17
* 98 18
+ 1943 98
= 1944 1
+ 68 17
* 98 17
+ 1947 121
+ 1948 98
= 1949 1
+ 67 17
+ 66 1951
+ 121 98
+ 1947 1953
+ 1947 1
= 1954 1955
* 98 6
= 1 1957
mulS 17 1
law 1959
refl 1898
law 1961
subst 1958 1898 1951 1960 1962
refl 1952
law 1964
subst 1956 1951 1898 1963 1965
+ 1948 1
+ 1947 1865
= 1967 1968
* 113 98
+ 1970 5
+ 1971 1
+ 1970 8
= 1972 1973
all 1974
spec 23 66 212
spec 1975 67 1976
spec 1969 17 1977
subst 1950 1952 1899 1966 1978
= 1944 921
refl 1942
law 1981
subst 1980 65 68 212 1982
subst 1945 1946 1899 1979 1983
mulS 17 8
law 1985
subst 1941 1942 1899 1984 1986
= 1936 1538
addS 5 1
law 1989
refl 1897
law 1991
subst 1988 1189 9 1990 1992
subst 1937 1938 1899 1987 1993
intro 1994
gen 1995
mp 1902 1935 1996
gen 1997
gen 1998
mp 72 1896 1999
intro 2000
* 5 149
* 149 5
= 2002 2003
imp 62 2004
all 2005
* 1 0
= 2007 48
ind 62
= 1904 1
* 0 5
= 1 2011
spec 49 1 212
refl 48
law 2014
subst 2012 48 0 2013 2015
mul0 1
law 2017
subst 2010 0 48 2016 2018
mp 2008 2009 2019
* 17 6
= 2021 1
+ 56 5
+ 66 17
= 2024 1
+ 61 5
* 6 17
= 1 2027
spec 59 1 212
spec 58 5 2029
refl 2003
law 2031
subst 2028 2003 2026 2030 2032
= 2024 42
refl 2023
law 2035
subst 2034 56 61 212 2036
subst 2025 2026 2003 2033 2037
mulS 5 1
law 2039
subst 2022 2023 2003 2038 2040
intro 2041
gen 2042
mp 2006 2020 2043
gen 2044
mp 64 2001 2045
intro 2046
* 6 149
+ 2002 149
= 2048 2049
imp 58 2050
all 2051
* 149 0
+ 2007 0
= 2053 2054
ind 58
* 6 0
= 2057 1
= 0 1
+ 1904 0
= 1 2060
add0 2007
law 2062
refl 2054
law 2064
subst 2061 2054 2007 2063 2065
= 1 1904
refl 2007
law 2068
subst 2067 2007 0 2018 2069
subst 2059 2007 2054 2066 2070
mul0 149
law 2072
subst 2058 0 2054 2071 2073
mp 2055 2056 2074
* 132 6
= 2076 1
+ 55 6
* 132 5
+ 2079 132
= 2080 1
+ 57 6
+ 66 5
+ 2083 132
= 2084 1
+ 57 5
s 2086
+ 2083 17
s 2088
= 2089 1
+ 2023 1
s 2091
+ 2024 5
s 2093
= 2094 1
+ 2023 149
+ 2024 6
= 2097 1191
= 1 2021
refl 2002
law 2100
subst 2099 2002 2023 2040 2101
refl 2096
law 2103
subst 2098 2023 2002 2102 2104
= 1 2097
addS 2023 1
law 2107
subst 2106 2096 2092 2108 2104
subst 2095 2096 2049 2105 2109
= 2089 149
+ 2083 1
+ 1913 5
= 2112 2113
+ 1947 5
+ 2115 1
+ 1955 5
= 2116 2117
all 2118
spec 29 56 212
spec 2119 1 2120
spec 2114 5 2121
refl 2087
law 2123
subst 2111 2086 2091 2122 2124
subst 2090 2092 2049 2110 2125
addS 57 5
law 2127
subst 2085 2087 2049 2126 2128
= 2080 1195
refl 2078
law 2131
subst 2130 55 57 212 2132
subst 2081 2082 2049 2129 2133
mulS 6 1
law 2135
subst 2077 2078 2049 2134 2136
intro 2137
gen 2138
mp 2052 2075 2139
gen 2140
mp 60 2047 2141
intro 2142
* 51 149
= 2144 149
imp 53 2145
all 2146
* 51 0
= 2148 0
ind 53
mul0 51
law 2151
mp 2149 2150 2152
* 51 6
= 2154 1
+ 52 51
+ 250 51
= 2157 1
+ 52 0
s 2159
+ 250 0
s 2161
= 2162 1
s 52
s 250
= 2165 149
refl 2164
law 2167
subst 2166 52 1 212 2168
= 2162 149
add0 52
law 2171
refl 2160
law 2173
subst 2170 2159 52 2172 2174
subst 2163 2164 149 2169 2175
addS 52 0
law 2177
subst 2158 2160 149 2176 2178
mulS 51 1
law 2180
subst 2155 2156 149 2179 2181
intro 2182
gen 2183
mp 2147 2153 2184
mp 54 2143 2185
intro 2186
* 0 149
= 2188 0
imp 49 2189
all 2190
* 0 0
= 2192 0
ind 49
mul0 0
law 2195
mp 2193 2194 2196
* 0 6
= 2198 1
+ 48 0
+ 2011 0
= 2201 1
add0 48
law 2203
subst 2202 48 0 212 2204
mulS 0 1
law 2206
subst 2199 2200 0 2205 2207
intro 2208
gen 2209
mp 2191 2197 2210
mp 50 2187 2211
intro 2212
= 99 25
= 98 17
imp 2214 2215
= 114 8
= 113 5
imp 2217 2218
all 2219
spec 40 17 212
spec 2220 5 2221
spec 2216 1 2222
= 581 1
= 1273 1
spec 14 5 956
subst 2225 13 8 2226 212
subst 2224 42 8 2227 1316
mp 36 2223 2228
intro 2229
gen 2230
gen 2231
gen 2232
mp 47 2213 2233
intro 2234
+ 17 149
= 2236 1189
imp 2237 37
imp 38 2238
all 2239
= 533 960
imp 2241 90
ind 38
subst 1831 960 1 964 212
subst 313 533 1 2244 1210
intro 2245
mp 2242 2243 2246
= 1268 9
inj 25 8
law 2249
+ 98 6
= 2251 1
subst 2252 1189 9 1990 212
= 1 2251
addS 17 1
law 2255
refl 2236
law 2257
subst 2254 2236 1268 2256 2258
subst 1271 2236 9 2253 2259
mp 2248 2250 2260
mp 36 212 2261
intro 2262
intro 2263
gen 2264
mp 2240 2247 2265
gen 2266
gen 2267
mp 41 2235 2268
intro 2269
+ 98 18
= 2271 1
+ 1854 5
= 2273 1
+ 1783 1
+ 17 98
+ 2276 1
+ 17 99
= 2277 2278
spec 584 17 585
spec 2279 1 2280
= 2273 13
spec 1284 5 1285
refl 19
law 2284
subst 2282 18 1783 2283 2285
subst 2274 2275 31 2281 2286
= 1 2273
+ 1854 1
+ 98 25
= 2289 2290
= 1747 1731
all 2292
spec 23 17 212
spec 2293 5 2294
spec 2291 1 2295
subst 2288 19 20 2296 2285
subst 2272 19 31 2287 2297
gen 2298
gen 2299
gen 2300
mp 35 2270 2301
intro 2302
+ 17 13
+ 581 17
= 1 2305
spec 2293 1 2294
spec 583 5 2307
refl 26
law 2309
subst 2306 26 2304 2308 2310
= 2271 99
refl 20
law 2313
subst 2312 8 13 1218 2314
subst 2272 2304 26 2311 2315
subst 2274 20 26 2316 2296
gen 2317
gen 2318
gen 2319
mp 30 2303 2320
intro 2321
+ 18 149
+ 17 1189
= 2323 2324
imp 21 2325
all 2326
+ 8 0
+ 5 960
= 2328 2329
ind 21
+ 18 0
= 2332 1
= 18 25
= 1 533
refl 960
law 2336
subst 2335 960 1 964 2337
refl 8
law 2339
subst 2334 1 960 2338 2340
add0 8
law 2342
subst 2333 8 2329 2341 2343
mp 2330 2331 2344
+ 1854 6
= 2346 1
s 19
s 2273
= 2349 1
s 20
s 2271
= 2352 1
+ 17 9
+ 98 1939
= 2355 99
= 1 1203
subst 2357 1189 9 1990 1237
refl 2354
law 2359
subst 2356 9 1189 2358 2360
= 1 2355
addS 17 8
law 2363
subst 2362 2354 2351 2364 2360
subst 2353 2354 2324 2361 2365
= 2349 149
refl 2348
law 2368
subst 2367 19 20 212 2369
subst 2350 2351 2324 2366 2370
addS 18 1
law 2372
subst 2347 2348 2324 2371 2373
intro 2374
gen 2375
mp 2327 2345 2376
gen 2377
gen 2378
mp 24 2322 2379
intro 2380
+ 149 5
= 1189 2382
imp 14 2383
all 2384
= 960 2
ind 14
+ 0 5
= 1 2388
refl 2
law 2390
subst 2389 2 1 1841 2391
subst 1829 1 2 2392 964
mp 2386 2387 2393
= 1939 1
s 13
+ 6 17
= 1 2397
spec 11 1 212
spec 10 5 2399
refl 2382
law 2401
subst 2398 2382 2396 2400 2402
= 1939 149
refl 9
law 2405
subst 2404 8 13 212 2406
subst 2395 2396 2382 2403 2407
subst 1204 9 2382 2408 1990
intro 2409
gen 2410
mp 2385 2394 2411
gen 2412
mp 16 2381 2413
intro 2414
+ 6 149
s 1189
= 2416 2417
imp 10 2418
all 2419
+ 149 0
= 2421 961
ind 10
+ 6 0
= 2424 1
subst 1153 1 960 2338 1178
add0 149
law 2427
subst 2425 149 961 2426 2428
mp 2422 2423 2429
+ 132 6
= 2431 1
s 7
s 1205
= 2434 1
s 9
s 1939
= 2437 149
refl 2436
law 2439
subst 2438 9 1189 2358 2440
= 2434 149
refl 2433
law 2443
subst 2442 7 9 212 2444
subst 2435 2436 2417 2441 2445
addS 6 1
law 2447
subst 2432 2433 2417 2446 2448
intro 2449
gen 2450
mp 2420 2430 2451
gen 2452
mp 12 2415 2453
intro 2454
+ 0 149
= 2456 149
imp 3 2457
all 2458
+ 0 0
= 2460 0
ind 3
add0 0
law 2463
mp 2461 2462 2464
+ 0 6
= 2466 1
s 2
s 2388
= 2469 149
refl 2468
law 2471
subst 2470 2 1 212 2472
addS 0 1
law 2474
subst 2467 2468 149 2473 2475
intro 2476
gen 2477
mp 2459 2465 2478
mp 4 2455 2479"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) = (n1 + n1)) → False)) → False) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) = (n1 + n1))) → False)) :=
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
