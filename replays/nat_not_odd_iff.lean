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
imp 11 8
= 3 1
= 4 0
imp 13 14
+ 2 4
= 16 3
imp 17 8
all 18
imp 19 8
s 0
+ 21 4
= 22 3
imp 23 8
all 24
imp 25 8
+ 5 0
v n2
= 27 28
imp 29 8
all 30
imp 31 8
imp 32 8
imp 26 33
imp 34 8
imp 20 35
imp 36 8
imp 15 37
imp 38 8
= 4 1
imp 39 40
all 41
imp 12 42
imp 42 12
imp 44 8
imp 43 45
imp 46 8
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
+ 51 1
= 215 5
imp 216 83
all 217
imp 218 83
= 25 69
imp 220 83
all 221
imp 222 83
imp 219 223
all 224
all 225
= 70 5
imp 227 83
all 228
imp 229 83
imp 191 107
imp 230 231
all 232
all 233
= 8 0
imp 235 83
all 236
imp 237 83
imp 238 190
all 239
* 111 1
= 241 17
imp 242 83
all 243
imp 244 83
= 241 18
imp 246 83
all 247
imp 248 83
= 241 5
imp 250 83
all 251
imp 252 83
imp 249 253
imp 245 254
all 255
all 256
all 257
imp 249 245
imp 253 259
all 260
all 261
all 262
+ 17 147
+ 0 241
= 264 265
imp 266 83
all 267
imp 268 83
imp 269 83
all 270
imp 271 83
imp 272 230
all 273
all 274
+ 17 126
v n5
* 277 5
+ 276 278
+ 17 111
* 277 1
+ 280 281
= 279 282
imp 283 83
all 284
imp 285 83
imp 286 83
all 287
imp 288 83
+ 126 278
+ 111 281
= 290 291
imp 292 83
all 293
imp 294 83
imp 295 83
all 296
imp 297 83
imp 289 298
all 299
all 300
all 301
all 302
* 126 5
+ 111 304
* 126 1
+ 17 306
= 305 307
imp 308 83
all 309
imp 310 83
imp 311 83
all 312
imp 313 83
+ 17 304
+ 111 306
= 315 316
imp 317 83
all 318
imp 319 83
imp 320 83
all 321
imp 322 83
imp 314 323
all 324
all 325
all 326
imp 298 289
all 328
all 329
all 330
all 331
imp 230 272
all 333
all 334
+ 111 17
+ 336 306
= 305 337
imp 338 83
all 339
imp 340 83
imp 341 83
all 342
imp 343 83
imp 344 253
imp 253 344
imp 346 83
imp 345 347
imp 348 83
all 349
all 350
all 351
+ 280 1
= 353 5
imp 354 83
all 355
imp 356 83
imp 185 357
imp 314 358
all 359
all 360
all 361
= 7 17
imp 363 83
all 364
imp 365 83
imp 199 366
all 367
all 368
+ 5 111
= 168 370
imp 371 83
all 372
imp 373 83
imp 374 107
imp 314 375
all 376
all 377
all 378
= 168 111
imp 380 83
all 381
imp 382 83
= 7 111
imp 384 83
all 385
imp 386 83
imp 387 103
imp 383 388
imp 314 389
all 390
all 391
all 392
+ 111 278
+ 17 281
= 394 395
imp 396 83
all 397
imp 398 83
imp 399 83
all 400
imp 401 83
= 290 395
imp 403 83
all 404
imp 405 83
imp 406 83
all 407
imp 408 83
imp 402 409
imp 298 410
all 411
all 412
all 413
all 414
imp 219 196
all 416
= 215 6
imp 418 83
all 419
imp 420 83
all 421
s 111
= 7 423
imp 424 83
all 425
imp 426 83
* 423 1
+ 428 5
= 429 17
imp 430 83
all 431
imp 432 83
imp 433 83
imp 427 434
imp 435 83
imp 436 83
all 437
imp 438 83
all 439
all 440
+ 69 1
= 442 111
imp 443 83
imp 387 444
imp 445 83
imp 446 83
all 447
imp 448 83
imp 449 83
all 450
imp 451 83
imp 219 452
all 453
all 454
= 17 0
= 5 0
imp 456 457
= 215 111
imp 459 83
all 460
imp 461 83
= 7 126
imp 463 83
all 464
imp 465 83
* 111 17
+ 467 1
= 468 126
imp 469 83
imp 466 470
imp 471 83
imp 472 83
all 473
imp 474 83
imp 462 475
imp 476 83
imp 458 477
imp 478 83
imp 446 479
all 480
all 481
all 482
all 483
imp 457 190
= 215 17
imp 486 83
all 487
imp 488 83
imp 489 449
imp 490 83
imp 485 491
imp 492 83
imp 493 83
all 494
imp 495 83
all 496
all 497
s 126
+ 499 1
s 277
= 500 501
imp 502 83
all 503
imp 504 83
* 499 5
+ 506 111
= 507 277
* 499 1
+ 509 17
= 510 277
imp 511 203
imp 508 512
imp 505 513
all 514
all 515
all 516
all 517
all 518
all 519
+ 423 1
= 521 277
imp 522 83
all 523
imp 524 83
* 126 111
+ 526 17
= 527 277
imp 528 83
imp 525 529
imp 530 83
= 7 277
imp 532 83
all 533
imp 534 83
+ 304 1
= 536 277
imp 537 83
imp 535 538
imp 539 83
= 111 5
= 17 1
imp 542 83
imp 541 543
imp 544 83
imp 540 545
imp 531 546
all 547
all 548
all 549
all 550
all 551
all 552
= 1 111
imp 456 554
+ 241 5
= 556 126
imp 557 83
all 558
imp 559 83
imp 560 83
imp 387 561
imp 562 83
imp 462 563
imp 564 83
imp 555 565
imp 566 83
imp 567 446
imp 479 568
imp 462 569
all 570
all 571
all 572
all 573
imp 567 443
imp 479 575
all 576
all 577
all 578
all 579
= 1 17
imp 457 581
+ 70 5
= 583 111
imp 584 83
all 585
imp 586 83
imp 587 83
imp 366 588
imp 589 83
imp 489 590
imp 591 83
imp 582 592
imp 593 83
+ 126 241
= 264 595
imp 596 83
all 597
imp 598 83
imp 599 83
all 600
imp 601 83
imp 594 602
all 603
all 604
all 605
+ 126 69
+ 111 70
= 607 608
imp 609 83
all 610
imp 611 83
imp 612 83
all 613
imp 614 83
imp 457 554
= 583 126
imp 617 83
all 618
imp 619 83
imp 620 83
imp 366 621
imp 622 83
imp 489 623
imp 624 83
imp 616 625
imp 626 83
imp 627 581
all 628
imp 185 629
imp 615 630
all 631
all 632
all 633
+ 1 1
= 5 635
imp 636 83
all 637
imp 638 83
s 51
* 640 1
= 641 5
imp 642 83
all 643
imp 644 83
imp 639 645
imp 645 639
imp 647 83
imp 646 648
imp 649 83
all 650
imp 446 567
all 652
all 653
all 654
all 655
imp 594 83
all 657
imp 658 83
all 659
all 660
= 640 0
= 1 5
imp 662 663
= 215 640
imp 665 83
all 666
imp 667 83
= 7 640
imp 669 83
all 670
imp 671 83
+ 641 5
= 673 17
imp 674 83
all 675
imp 676 83
imp 677 83
imp 672 678
imp 679 83
imp 668 680
imp 681 83
imp 664 682
imp 683 83
imp 684 190
all 685
imp 639 686
imp 686 639
imp 688 83
imp 687 689
imp 690 83
all 691
imp 172 107
all 693
all 694
= 1 51
imp 191 696
imp 684 697
all 698
all 699
+ 17 241
= 264 701
imp 702 83
all 703
imp 704 83
imp 705 83
all 706
imp 707 83
all 708
all 709
* 0 5
+ 111 711
+ 17 48
= 712 713
imp 714 83
all 715
imp 716 83
imp 717 83
all 718
imp 719 83
imp 720 103
imp 103 720
imp 722 83
imp 721 723
imp 724 83
all 725
all 726
= 126 0
= 5 111
imp 728 729
= 215 277
imp 731 83
all 732
imp 733 83
= 168 277
imp 735 83
all 736
imp 737 83
+ 281 17
= 739 126
imp 740 83
all 741
imp 742 83
imp 743 83
imp 738 744
imp 745 83
imp 734 746
imp 747 83
imp 730 748
imp 749 83
imp 728 581
+ 281 5
= 752 111
imp 753 83
all 754
imp 755 83
imp 756 83
imp 535 757
imp 758 83
imp 734 759
imp 760 83
imp 751 761
imp 762 83
v n6
* 764 5
+ 277 765
* 764 1
+ 126 767
= 766 768
imp 769 83
all 770
imp 771 83
imp 772 83
all 773
imp 774 83
imp 775 103
imp 103 775
imp 777 83
imp 776 778
imp 779 83
imp 763 780
imp 750 781
all 782
all 783
all 784
all 785
all 786
imp 456 729
+ 241 17
= 789 126
imp 790 83
all 791
imp 792 83
imp 793 83
imp 383 794
imp 795 83
imp 462 796
imp 797 83
imp 788 798
imp 799 83
imp 567 103
imp 800 801
all 802
all 803
all 804
all 805
= 583 0
imp 807 83
all 808
imp 809 83
imp 810 83
imp 366 811
imp 812 83
imp 489 813
imp 814 83
imp 485 815
imp 816 83
imp 817 190
all 818
all 819
= 70 111
imp 821 83
all 822
imp 823 83
imp 190 824
imp 824 190
imp 826 83
imp 825 827
imp 828 83
imp 594 829
all 830
all 831
all 832
imp 639 83
imp 684 696
all 835
imp 834 836
imp 836 834
imp 838 83
imp 837 839
imp 840 83
all 841
* 640 5
+ 843 51
= 641 844
imp 845 83
all 846
all 847
imp 847 83
imp 849 83
all 850
= 844 635
imp 852 83
all 853
imp 854 83
imp 855 83
all 856
+ 641 51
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
imp 862 83
imp 869 639
imp 639 869
imp 871 83
imp 870 872
imp 873 83
all 874
imp 686 869
imp 869 686
hyp
spec 691 1 878
mp 687 878 878
intro 880
intro 881
mp 690 879 882
intro 883
dne 884
spec 874 1 878
mp 870 878 878
intro 887
intro 888
mp 873 886 889
intro 890
dne 891
mp 869 892 878
mp 639 885 893
intro 894
mp 877 878 895
spec 867 1 878
mp 864 878 878
intro 898
intro 899
mp 866 897 900
intro 901
dne 902
mp 862 903 878
mp 688 878 878
intro 905
intro 906
mp 690 879 907
intro 908
dne 909
mp 686 910 878
mp 639 904 911
intro 912
intro 913
mp 876 896 914
intro 915
gen 916
intro 917
mp 863 878 878
intro 919
intro 920
mp 866 897 921
intro 922
dne 923
mp 834 924 878
mp 862 878 925
intro 926
dne 927
intro 928
mp 870 878 929
mp 639 904 878
intro 931
intro 932
mp 871 930 933
intro 934
gen 935
mp 875 918 936
intro 937
imp 662 190
+ 843 1
= 940 17
imp 941 83
imp 672 942
imp 943 83
imp 944 83
all 945
imp 946 83
imp 668 947
imp 948 83
imp 939 949
imp 950 83
imp 951 83
all 952
spec 497 1 878
spec 496 640 954
= 17 858
imp 956 83
all 957
imp 958 83
imp 662 581
= 673 111
imp 961 83
all 962
imp 963 83
imp 964 83
imp 672 965
imp 966 83
imp 668 967
imp 968 83
imp 960 969
imp 970 83
imp 971 83
all 972
imp 627 83
all 974
imp 975 83
spec 660 5 878
spec 976 640 977
= 111 858
imp 979 83
all 980
imp 981 83
= 17 844
spec 980 5 878
* 640 17
+ 985 51
= 1 986
= 986 1
imp 662 457
+ 985 1
= 990 111
imp 991 83
imp 672 992
imp 993 83
imp 994 83
all 995
imp 996 83
imp 668 997
imp 998 83
imp 989 999
imp 1000 83
imp 662 456
* 640 111
+ 1003 1
= 1004 126
imp 1005 83
imp 672 1006
imp 1007 83
imp 1008 83
all 1009
imp 1010 83
imp 668 1011
imp 1012 83
imp 1002 1013
imp 1014 83
imp 662 554
= 673 126
imp 1017 83
all 1018
imp 1019 83
imp 1020 83
imp 672 1021
imp 1022 83
imp 668 1023
imp 1024 83
imp 1016 1025
imp 1026 83
imp 1027 991
imp 1015 1028
= 990 277
imp 1030 83
imp 672 1031
imp 1032 83
imp 1033 83
all 1034
imp 1035 83
imp 668 1036
imp 1037 83
imp 989 1038
imp 1039 83
= 1 126
imp 662 1041
= 673 277
imp 1043 83
all 1044
imp 1045 83
imp 1046 83
imp 672 1047
imp 1048 83
imp 668 1049
imp 1050 83
imp 1042 1051
imp 1052 83
= 940 126
imp 1053 1054
imp 1040 1055
all 1056
= 468 764
imp 1058 83
imp 466 1059
imp 1060 83
imp 1061 83
all 1062
imp 1063 83
imp 462 1064
imp 1065 83
imp 458 1066
imp 1067 83
= 1 277
imp 456 1069
= 556 764
imp 1071 83
all 1072
imp 1073 83
imp 1074 83
imp 387 1075
imp 1076 83
imp 462 1077
imp 1078 83
imp 1070 1079
imp 1080 83
= 442 277
imp 1081 1082
imp 1068 1083
all 1084
all 1085
spec 579 17 878
spec 1086 640 1087
spec 1057 5 1088
spec 1029 1 1089
mp 1001 1090 878
mp 971 1091 878
= 986 990
imp 1027 696
= 111 635
imp 1095 83
all 1096
imp 1097 83
imp 1098 83
all 1094
imp 1099 1100
imp 1100 1099
imp 1102 83
imp 1101 1103
spec 841 17 878
mp 1101 878 878
intro 1106
intro 1107
mp 1104 1105 1108
intro 1109
dne 1110
mp 1099 1111 878
spec 1094 1 1112
mp 971 1113 878
refl 1
law 1115
subst 663 1 51 1114 1116
refl 844
law 1118
subst 1093 51 1 1117 1119
subst 988 940 17 1092 1120
subst 987 844 17 1121 1119
mp 983 984 1122
intro 1123
mp 982 878 1124
intro 1125
gen 1126
mp 973 978 1127
intro 1128
dne 1129
mp 959 878 1130
intro 1131
gen 1132
mp 953 955 1133
intro 1134
dne 1135
intro 1136
mp 863 878 1137
= 17 635
imp 1139 83
all 1140
imp 1141 83
imp 1142 83
refl 5
law 1144
subst 581 5 858 878 1145
spec 856 1 878
subst 834 858 5 1146 1147
mp 1143 878 1148
intro 1149
gen 1150
mp 861 878 1151
intro 1152
dne 1153
intro 1154
mp 864 1138 1155
intro 1156
gen 1157
mp 868 938 1158
intro 1159
spec 850 1 878
imp 855 849
imp 849 855
imp 1163 83
imp 1162 1164
spec 650 858 878
mp 1162 878 878
intro 1167
intro 1168
mp 1165 1166 1169
intro 1170
dne 1171
mp 855 1172 878
mp 849 1161 1173
intro 1174
gen 1175
mp 857 1160 1176
intro 1177
= 641 986
imp 1179 83
spec 847 5 878
spec 1180 1 1181
mp 845 1182 878
mp 83 878 1183
intro 1184
gen 1185
mp 847 878 1186
intro 1187
dne 1188
intro 1189
gen 1190
mp 851 1178 1191
intro 1192
imp 203 83
s 986
+ 1195 1
= 1196 986
imp 1197 83
all 1198
imp 1199 83
spec 180 844 878
+ 986 1
= 1202 986
imp 1203 83
all 1204
imp 1205 83
+ 1003 51
s 1207
+ 1208 1
= 1209 1207
imp 1210 83
all 1211
imp 1212 83
+ 1207 1
= 1214 5
imp 1215 83
all 1216
imp 1217 83
= 1209 5
imp 1219 83
all 1220
imp 1221 83
imp 1218 1222
imp 1213 1223
* 640 126
+ 1225 51
s 1226
+ 1227 1
= 1228 17
imp 1229 83
all 1230
imp 1231 83
= 1228 5
imp 1233 83
all 1234
imp 1235 83
imp 107 1236
imp 1232 1237
all 1238
s 844
spec 124 1240 878
spec 1239 844 1241
spec 1224 844 1242
* 640 167
+ 1244 1
= 1245 986
imp 1246 83
all 1247
imp 1248 83
= 1196 1244
imp 1250 83
all 1251
imp 1252 83
* 640 423
= 1209 1254
imp 1255 83
all 1256
imp 1257 83
+ 1254 1
= 1259 5
imp 1260 83
all 1261
imp 1262 83
imp 1263 1222
imp 1258 1264
* 640 6
spec 1239 1266 1241
spec 1265 844 1267
= 1240 1266
= 1195 1
imp 1270 1222
spec 109 1240 878
spec 1271 1266 1272
+ 5 5
+ 51 1274
+ 51 1275
= 1 1244
= 1244 1
+ 51 51
+ 51 5
* 1279 1280
+ 51 17
* 1279 1282
= 1283 1
+ 1280 1280
+ 1282 1282
= 1286 1
+ 5 1280
+ 51 1288
+ 17 1282
+ 51 1290
= 1291 215
+ 17 215
+ 51 25
= 1293 1294
+ 111 8
+ 5 112
= 1296 1297
all 1298
spec 34 5 878
spec 1299 51 1300
spec 1295 5 1301
refl 1289
law 1303
subst 1292 1288 1275 1302 1304
+ 1282 1
= 1306 1294
+ 1280 1
+ 51 8
= 1308 1309
all 1310
spec 23 51 878
spec 1311 5 1312
spec 1307 1280 1313
subst 1287 1289 1276 1305 1314
* 51 1280
+ 1316 1316
* 51 1282
+ 1318 1318
= 1319 1
+ 1280 1316
+ 1282 1318
= 1322 1306
= 1318 1
* 51 51
* 51 5
+ 1325 1326
* 51 17
+ 1325 1328
= 1329 1
+ 51 1326
+ 51 1328
= 1332 215
spec 56 5 878
refl 1331
law 1335
subst 1333 1326 5 1334 1336
+ 1 1328
= 1329 1338
spec 56 51 878
refl 1327
law 1341
subst 1339 1325 51 1340 1342
subst 1330 1331 1280 1337 1343
* 51 215
+ 1325 55
= 1345 1346
* 51 8
+ 1326 55
= 1348 1349
all 1350
spec 74 51 878
spec 1351 51 1352
spec 1347 5 1353
subst 1324 1327 1280 1344 1354
refl 1321
law 1356
subst 1323 1316 1280 1355 1357
+ 1 1318
= 1319 1359
refl 1317
law 1361
subst 1360 1316 1280 1355 1362
subst 1320 1321 1285 1358 1363
* 1279 1
+ 55 55
= 1365 1366
* 1280 1
+ 55 59
= 1368 1369
all 1370
spec 80 51 878
spec 1371 51 1372
spec 1367 1280 1373
subst 1284 1317 1285 1364 1374
subst 1284 1285 1276 1315 1375
* 1279 6
* 1279 167
= 1378 1365
= 167 1
+ 5 51
= 25 42
spec 15 5 878
spec 1382 51 1383
+ 17 51
= 1 1385
= 1385 1
+ 5 0
s 1388
+ 17 0
s 1390
= 1391 192
add0 5
law 1393
refl 1389
law 1395
subst 1392 1388 5 1394 1396
addS 5 0
law 1398
subst 1387 1389 6 1397 1399
refl 1381
law 1401
subst 1386 1381 6 1400 1402
subst 1380 1381 1280 1384 1403
refl 1377
law 1405
subst 1379 6 1280 1404 1406
* 1 167
= 1244 1408
= 1 1279
= 1279 1
+ 51 0
s 1412
= 1413 192
add0 51
law 1415
refl 1413
law 1417
subst 1414 1412 51 1416 1418
addS 51 0
law 1420
subst 1411 1413 640 1419 1421
refl 1279
law 1423
subst 1410 1279 640 1422 1424
refl 1266
law 1426
subst 1409 640 1279 1425 1427
subst 1278 1377 1281 1407 1428
subst 1278 1281 1276 1376 1429
subst 1277 1266 1276 1430 1427
+ 1275 51
+ 17 17
+ 51 1433
+ 1434 51
= 1435 1
+ 1274 51
+ 51 1437
+ 1433 51
+ 51 1439
= 1440 215
= 1439 1
+ 5 1381
+ 17 1385
= 1444 25
refl 1443
law 1446
subst 1445 1381 1280 1384 1447
+ 1433 1
+ 17 25
= 1449 1450
= 158 1296
all 1452
spec 23 5 878
spec 1453 5 1454
spec 1451 51 1455
subst 1442 1443 1288 1448 1456
subst 1442 1288 1275 1302 1457
refl 1438
law 1459
subst 1441 1437 1275 1458 1460
+ 1434 1
+ 51 1449
= 1462 1463
spec 1311 1274 1312
spec 1464 51 1465
subst 1436 1438 1276 1461 1466
s 1275
= 1 1435
+ 1275 0
s 1470
+ 1434 0
s 1472
= 1473 192
add0 1275
law 1475
refl 1471
law 1477
subst 1474 1470 1275 1476 1478
addS 1275 0
law 1480
subst 1436 1471 1468 1479 1481
refl 1432
law 1483
subst 1469 1432 1468 1482 1484
= 1195 192
+ 1 51
= 986 1487
= 985 1
* 1279 5
* 1279 17
= 1491 1
+ 1326 1326
+ 1328 1328
= 1494 1
+ 5 1326
+ 17 1328
= 1497 25
refl 1496
law 1499
subst 1498 1326 5 1334 1500
= 1494 1338
refl 1493
law 1503
subst 1502 1326 5 1334 1504
subst 1495 1496 1274 1501 1505
spec 1367 5 1373
subst 1492 1493 1274 1506 1507
* 1 17
= 985 1509
refl 843
law 1511
subst 1510 640 1279 1425 1512
subst 1489 1490 1274 1508 1513
subst 1488 843 1274 1514 1119
subst 988 1437 1275 1458 1515
refl 1240
law 1517
subst 1486 844 1275 1516 1518
subst 1270 1468 1432 1485 1519
subst 1270 1432 1276 1467 1520
subst 1270 1276 1266 1431 1521
mp 1269 1273 1522
mp 1253 1268 1523
= 940 986
imp 1525 83
all 1526
imp 1527 83
= 1245 843
imp 1529 83
all 1530
imp 1531 83
= 1259 985
imp 1533 83
all 1534
imp 1535 83
= 990 5
imp 1537 83
all 1538
imp 1539 83
imp 1540 1263
imp 1536 1541
* 640 499
+ 1543 1
= 1544 17
imp 1545 83
all 1546
imp 1547 83
= 1544 5
imp 1549 83
all 1550
imp 1551 83
imp 107 1552
imp 1548 1553
all 1554
spec 124 1266 878
spec 1555 641 1556
spec 1542 844 1557
+ 640 1
= 1559 640
imp 1560 83
all 1561
imp 1562 83
= 521 5
imp 1564 83
all 1565
imp 1566 83
= 1259 843
imp 1568 83
all 1569
imp 1570 83
imp 1567 1571
imp 1563 1572
= 990 843
imp 1574 83
all 1575
imp 1576 83
imp 107 1577
imp 1563 1578
all 1579
= 1559 111
imp 1581 83
all 1582
imp 1583 83
= 990 147
imp 1585 83
all 1586
imp 1587 83
imp 107 1588
imp 1584 1589
all 1590
all 1591
spec 156 640 878
spec 1592 640 1593
spec 1580 6 1594
spec 1573 1 1595
spec 91 640 878
mp 1563 1596 1597
spec 368 1 878
spec 367 5 1599
mp 1194 1600 878
mp 185 1598 1601
mp 1532 1558 1602
= 843 1
imp 1604 1540
spec 109 641 878
spec 1605 844 1606
mp 845 1607 878
mp 1528 1603 1608
mp 1249 1524 1609
mp 1200 1243 1610
spec 91 844 878
mp 1206 1611 1612
mp 1200 1201 1613
mp 83 878 1614
intro 1615
s 985
+ 1617 1
= 1618 985
imp 1619 83
all 1620
imp 1621 83
spec 180 843 878
= 990 985
imp 1624 83
all 1625
imp 1626 83
s 1003
+ 1628 1
= 1629 1003
imp 1630 83
all 1631
imp 1632 83
= 1004 5
imp 1634 83
all 1635
imp 1636 83
= 1629 5
imp 1638 83
all 1639
imp 1640 83
imp 1637 1641
imp 1633 1642
s 1225
+ 1644 1
= 1645 17
imp 1646 83
all 1647
imp 1648 83
= 1645 5
imp 1650 83
all 1651
imp 1652 83
imp 107 1653
imp 1649 1654
all 1655
s 843
spec 124 1657 878
spec 1656 843 1658
spec 1643 843 1659
= 940 985
imp 1661 83
all 1662
imp 1663 83
= 1618 843
imp 1665 83
all 1666
imp 1667 83
= 1629 985
imp 1669 83
all 1670
imp 1671 83
imp 1540 1641
imp 1672 1673
spec 1656 641 1658
spec 1674 843 1675
= 1657 641
= 1617 1
imp 1678 1641
spec 109 1657 878
spec 1679 641 1680
= 1 843
refl 641
law 1683
subst 1682 641 844 878 1684
subst 987 844 1275 1516 1119
s 1274
= 1 1439
+ 1274 0
s 1689
+ 1433 0
s 1691
= 1692 192
add0 1274
law 1694
refl 1690
law 1696
subst 1693 1689 1274 1695 1697
addS 1274 0
law 1699
subst 1442 1690 1687 1698 1700
refl 1437
law 1702
subst 1688 1437 1687 1701 1703
= 1617 192
refl 1657
law 1706
subst 1705 843 1274 1514 1707
subst 1678 1687 1437 1704 1708
subst 1678 1437 1275 1458 1709
subst 1678 1275 844 1686 1710
subst 1678 844 641 1685 1711
mp 1677 1681 1712
mp 1668 1676 1713
spec 1580 1 1594
spec 1579 5 1715
mp 1563 1716 1597
mp 203 1717 878
mp 1664 1714 1718
mp 1622 1660 1719
spec 91 843 878
mp 1627 1720 1721
mp 1622 1623 1722
mp 83 878 1723
intro 1724
mp 1194 1616 1725
intro 1726
dne 1727
intro 1728
gen 1729
gen 1730
mp 848 1193 1731
intro 1732
imp 971 697
spec 699 5 878
spec 1734 1 1735
mp 684 1736 878
= 641 17
imp 1738 83
all 1739
imp 1740 83
imp 1142 1741
imp 1741 1142
imp 1743 83
imp 1742 1744
spec 650 5 878
mp 1743 878 878
intro 1747
intro 1748
mp 1745 1746 1749
intro 1750
dne 1751
imp 190 1741
imp 1741 190
imp 1754 83
imp 1753 1755
= 641 111
imp 1757 83
all 1758
imp 1759 83
imp 190 1760
imp 1760 190
imp 1762 83
imp 1761 1763
imp 1764 83
imp 971 1765
= 70 126
imp 1767 83
all 1768
imp 1769 83
imp 190 1770
imp 1770 190
imp 1772 83
imp 1771 1773
imp 1774 83
imp 627 1775
all 1776
spec 832 5 878
spec 1777 640 1778
spec 1766 1 1779
mp 684 1780 878
mp 1753 878 878
intro 1782
intro 1783
mp 1756 1781 1784
intro 1785
dne 1786
mp 190 1787 878
mp 1741 1752 1788
mp 1142 878 1789
intro 1790
mp 191 1737 1791
intro 1792
gen 1793
intro 1794
mp 837 878 1795
imp 684 83
all 1797
spec 660 1 878
spec 659 640 1799
= 0 51
= 215 51
imp 1802 83
all 1803
imp 1804 83
= 0 1
imp 1806 83
imp 219 1807
spec 188 0 878
spec 1808 51 1809
spec 421 0 878
mp 1805 1810 1811
imp 971 696
spec 1813 1 878
mp 684 1814 878
imp 971 190
all 1816
imp 1142 1817
imp 1817 1142
imp 1819 83
imp 1818 1820
spec 691 5 878
mp 1818 878 878
intro 1823
intro 1824
mp 1821 1822 1825
intro 1826
dne 1827
mp 1142 1828 878
spec 1816 1 1829
mp 684 1830 878
subst 663 1 0 1831 1116
subst 1806 1 51 1815 1832
mp 1801 1812 1833
mp 83 878 1834
intro 1835
gen 1836
mp 1798 1800 1837
intro 1838
dne 1839
intro 1840
intro 1841
mp 838 1796 1842
intro 1843
gen 1844
mp 842 1733 1845
intro 1846
+ 126 147
= 1848 265
imp 1849 83
all 1850
imp 1851 83
imp 1852 83
all 1853
imp 1854 83
+ 0 306
= 315 1856
imp 1857 83
all 1858
imp 1859 83
imp 1860 83
all 1861
imp 1862 83
imp 1863 253
spec 274 5 878
spec 1864 17 1865
+ 277 304
= 1867 307
imp 1868 83
all 1869
imp 1870 83
imp 1871 83
all 1872
imp 1873 83
+ 17 278
= 1875 291
imp 1876 83
all 1877
imp 1878 83
imp 1879 83
all 1880
imp 1881 83
imp 402 1882
all 1883
spec 326 5 878
spec 1884 1 1885
spec 324 17 1886
+ 277 306
= 315 1888
imp 1889 83
all 1890
imp 1891 83
imp 1892 83
all 1893
imp 1894 83
imp 567 1895
imp 457 1041
= 583 277
imp 1898 83
all 1899
imp 1900 83
imp 1901 83
imp 366 1902
imp 1903 83
imp 489 1904
imp 1905 83
imp 1897 1906
imp 1907 83
+ 764 241
= 264 1909
imp 1910 83
all 1911
imp 1912 83
imp 1913 83
all 1914
imp 1915 83
imp 1908 1916
all 1917
spec 605 17 878
spec 1918 5 1919
spec 1896 1 1920
mp 594 1921 878
mp 602 1887 1922
subst 1874 1 0 878 1923
mp 1855 1866 1924
intro 1925
mp 825 878 1926
imp 456 190
= 556 0
imp 1929 83
all 1930
imp 1931 83
imp 1932 83
imp 387 1933
imp 1934 83
imp 462 1935
imp 1936 83
imp 1928 1937
imp 1938 83
imp 1939 83
all 1940
imp 817 83
all 1942
imp 1943 83
spec 660 0 878
spec 1944 5 1945
= 111 0
imp 1947 190
= 215 126
imp 1949 83
all 1950
imp 1951 83
+ 306 5
= 1953 0
imp 1954 83
all 1955
imp 1956 83
imp 1957 83
imp 466 1958
imp 1959 83
imp 1952 1960
imp 1961 83
imp 1948 1962
imp 1963 83
imp 1964 190
spec 819 17 878
spec 1965 1 1966
mp 1939 1967 878
= 1867 1856
imp 1969 83
all 1970
imp 1971 83
imp 1972 83
all 1973
imp 1974 83
imp 1975 103
imp 103 1975
imp 1977 83
imp 1976 1978
= 17 126
imp 1947 1980
= 521 126
imp 1982 83
all 1983
imp 1984 83
+ 306 111
= 1986 277
imp 1987 83
all 1988
imp 1989 83
imp 1990 83
imp 1985 1991
imp 1992 83
imp 1952 1993
imp 1994 83
imp 1981 1995
imp 1996 83
+ 764 278
+ 0 281
= 1998 1999
imp 2000 83
all 2001
imp 2002 83
imp 2003 83
all 2004
imp 2005 83
imp 2006 542
imp 542 2006
imp 2008 83
imp 2007 2009
imp 2010 83
imp 1964 2011
imp 1997 2012
= 5 277
imp 728 2014
= 739 764
imp 2016 83
all 2017
imp 2018 83
imp 2019 83
imp 738 2020
imp 2021 83
imp 734 2022
imp 2023 83
imp 2015 2024
imp 2025 83
imp 728 190
= 752 0
imp 2028 83
all 2029
imp 2030 83
imp 2031 83
imp 535 2032
imp 2033 83
imp 734 2034
imp 2035 83
imp 2027 2036
imp 2037 83
v n7
+ 2039 765
+ 0 767
= 2040 2041
imp 2042 83
all 2043
imp 2044 83
imp 2045 83
all 2046
imp 2047 83
imp 2048 103
imp 103 2048
imp 2050 83
imp 2049 2051
imp 2052 83
imp 2038 2053
imp 2026 2054
all 2055
= 277 0
= 5 764
imp 2057 2058
= 215 764
imp 2060 83
all 2061
imp 2062 83
= 168 764
imp 2064 83
all 2065
imp 2066 83
+ 767 17
= 2068 2039
imp 2069 83
all 2070
imp 2071 83
imp 2072 83
imp 2067 2073
imp 2074 83
imp 2063 2075
imp 2076 83
imp 2059 2077
imp 2078 83
imp 2057 581
= 7 764
imp 2081 83
all 2082
imp 2083 83
+ 767 5
= 2085 111
imp 2086 83
all 2087
imp 2088 83
imp 2089 83
imp 2084 2090
imp 2091 83
imp 2063 2092
imp 2093 83
imp 2080 2094
imp 2095 83
v n8
* 2039 5
+ 2097 2098
* 2039 1
+ 126 2100
= 2099 2101
imp 2102 83
all 2103
imp 2104 83
imp 2105 83
all 2106
imp 2107 83
imp 2108 103
imp 103 2108
imp 2110 83
imp 2109 2111
imp 2112 83
imp 2096 2113
imp 2079 2114
all 2115
all 2116
= 764 0
imp 2118 729
= 215 2039
imp 2120 83
all 2121
imp 2122 83
= 168 2039
imp 2124 83
all 2125
imp 2126 83
+ 2100 17
= 2128 126
imp 2129 83
all 2130
imp 2131 83
imp 2132 83
imp 2127 2133
imp 2134 83
imp 2123 2135
imp 2136 83
imp 2119 2137
imp 2138 83
imp 2118 581
= 7 2039
imp 2141 83
all 2142
imp 2143 83
+ 2100 5
= 2145 111
imp 2146 83
all 2147
imp 2148 83
imp 2149 83
imp 2144 2150
imp 2151 83
imp 2123 2152
imp 2153 83
imp 2140 2154
imp 2155 83
* 2097 5
+ 277 2157
* 2097 1
+ 126 2159
= 2158 2160
imp 2161 83
all 2162
imp 2163 83
imp 2164 83
all 2165
imp 2166 83
imp 2167 103
imp 103 2167
imp 2169 83
imp 2168 2170
imp 2171 83
imp 2156 2172
imp 2139 2173
all 2174
all 2175
all 2176
spec 786 17 878
spec 2177 111 2178
spec 2117 0 2179
spec 2056 5 2180
spec 2013 1 2181
mp 800 2182 878
mp 1939 2183 878
mp 1976 878 878
intro 2185
intro 2186
mp 1979 2184 2187
intro 2188
dne 2189
= 241 126
imp 2191 83
all 2192
imp 2193 83
= 306 5
imp 2195 83
all 2196
imp 2197 83
= 1875 1999
imp 2199 83
all 2200
imp 2201 83
imp 2202 83
all 2203
imp 2204 83
imp 2198 2205
spec 334 17 878
spec 2206 111 2207
mp 2194 2208 878
mp 1975 2190 2209
subst 542 1 0 1968 2210
mp 457 878 2211
intro 2212
gen 2213
mp 1941 1946 2214
intro 2215
dne 2216
intro 2217
mp 826 1927 2218
intro 2219
intro 2220
gen 2221
gen 2222
gen 2223
mp 833 1847 2224
intro 2225
= 0 0
imp 457 2227
+ 70 0
= 2229 0
imp 2230 83
all 2231
imp 2232 83
imp 2233 83
imp 489 2234
imp 2235 83
imp 489 2236
imp 2237 83
imp 2228 2238
imp 2239 83
= 789 0
imp 2241 83
all 2242
imp 2243 83
imp 2244 83
imp 383 2245
imp 2246 83
imp 462 2247
imp 2248 83
imp 458 2249
imp 2250 83
imp 1939 103
imp 2251 2252
imp 1947 457
= 168 126
imp 2255 83
all 2256
imp 2257 83
+ 306 17
= 2259 0
imp 2260 83
all 2261
imp 2262 83
imp 2263 83
imp 2258 2264
imp 2265 83
imp 1952 2266
imp 2267 83
imp 2254 2268
imp 2269 83
imp 1964 103
imp 2270 2271
all 2272
all 2253
all 2274
spec 805 0 878
spec 2275 5 2276
spec 2273 1 2277
spec 2253 0 2278
mp 817 2279 878
refl 0
law 2281
intro 2282
mp 2228 878 2283
mp 489 878 878
* 5 0
+ 2286 0
= 2287 0
spec 2231 0 878
* 17 0
+ 2290 0
= 2291 1
+ 0 0
add0 0
law 2294
+ 1 0
= 2291 2296
mul0 5
law 2298
refl 2287
law 2300
subst 2297 2286 0 2299 2301
subst 2292 2293 0 2295 2302
mp 2288 2289 2303
intro 2304
mp 2233 2285 2305
intro 2306
intro 2307
mp 2237 2284 2308
intro 2309
mp 2240 2280 2310
intro 2311
gen 2312
gen 2313
mp 820 2226 2314
intro 2315
imp 456 83
imp 1985 791
imp 2318 83
= 2259 277
imp 2320 83
all 2321
imp 2322 83
imp 2323 83
imp 2258 2324
imp 2325 83
= 111 17
imp 525 2321
imp 2328 83
imp 2327 83
imp 103 2330
= 500 277
imp 2332 83
all 2333
imp 2334 83
+ 304 111
= 2336 277
imp 2337 83
imp 2335 2338
imp 2339 83
+ 501 1
= 2341 764
imp 2342 83
all 2343
imp 2344 83
* 277 17
+ 2346 126
= 2347 764
imp 2348 83
imp 2345 2349
imp 2350 83
+ 278 1
= 2352 764
imp 2353 83
imp 2084 2354
imp 2355 83
= 126 1
imp 2357 83
imp 37 2358
imp 2359 83
imp 2356 2360
imp 2351 2361
s 764
+ 2363 1
= 2364 2039
imp 2365 83
all 2366
imp 2367 83
* 764 111
+ 2369 277
= 2370 2039
imp 2371 83
imp 2368 2372
imp 2373 83
+ 765 1
= 2375 2039
imp 2376 83
imp 2144 2377
imp 2378 83
= 277 1
imp 2380 83
imp 541 2381
imp 2382 83
imp 2379 2383
imp 2374 2384
all 2385
= 521 2097
imp 2387 83
all 2388
imp 2389 83
* 2039 126
+ 2391 17
= 2392 2097
imp 2393 83
imp 2390 2394
imp 2395 83
= 7 2097
imp 2397 83
all 2398
imp 2399 83
+ 2098 1
= 2401 2097
imp 2402 83
imp 2400 2403
imp 2404 83
= 126 5
imp 2406 543
imp 2407 83
imp 2405 2408
imp 2396 2409
all 2410
all 2411
v n9
= 521 2413
imp 2414 83
all 2415
imp 2416 83
* 2097 111
+ 2418 17
= 2419 2413
imp 2420 83
imp 2417 2421
imp 2422 83
= 7 2413
imp 2424 83
all 2425
imp 2426 83
+ 2157 1
= 2428 2413
imp 2429 83
imp 2427 2430
imp 2431 83
imp 2432 545
imp 2423 2433
all 2434
all 2435
all 2436
v n10
= 527 2438
imp 2439 83
imp 525 2440
imp 2441 83
= 536 2438
imp 2443 83
imp 535 2444
imp 2445 83
imp 2446 545
imp 2442 2447
all 2448
all 2449
all 2450
all 2451
spec 552 277 878
spec 2452 126 2453
spec 2437 5 2454
spec 2412 111 2455
spec 2386 1 2456
spec 2362 17 2457
mp 2340 2458 878
mp 2329 2459 878
mp 2327 878 878
intro 2461
intro 2462
mp 2331 2460 2463
intro 2464
dne 2465
intro 2466
mp 525 878 878
mp 2320 2468 878
intro 2469
mp 2329 2467 2470
mp 2327 878 2471
intro 2472
gen 2473
mp 2322 878 2474
intro 2475
dne 2476
intro 2477
mp 2323 878 878
intro 2479
intro 2480
mp 2325 878 2481
intro 2482
dne 2483
mp 2323 2478 2484
intro 2485
mp 2258 878 878
intro 2487
intro 2488
mp 2325 878 2489
intro 2490
dne 2491
mp 2258 2486 2492
intro 2493
= 5 126
imp 1947 2495
imp 1952 2326
imp 2497 83
imp 2496 2498
mp 2497 878 878
intro 2500
intro 2501
mp 2499 878 2502
intro 2503
dne 2504
= 0 111
imp 2506 83
= 2 126
imp 2508 83
all 2509
imp 2510 83
imp 1807 219
imp 96 2512
spec 209 0 878
spec 2513 111 2514
spec 96 111 878
mp 2511 2515 2516
subst 190 0 111 878 2282
mp 1947 878 2518
intro 2519
mp 2507 2517 2520
mp 1952 2505 2521
mp 2326 2494 2522
intro 2523
mp 1985 878 878
mp 790 2525 878
intro 2526
mp 2319 2524 2527
mp 37 878 2528
intro 2529
gen 2530
mp 792 878 2531
intro 2532
dne 2533
intro 2534
mp 793 878 878
intro 2536
intro 2537
mp 795 878 2538
intro 2539
dne 2540
mp 793 2535 2541
intro 2542
mp 383 878 878
intro 2544
intro 2545
mp 795 878 2546
intro 2547
dne 2548
mp 383 2543 2549
intro 2550
mp 797 878 878
intro 2552
intro 2553
mp 799 878 2554
intro 2555
dne 2556
= 0 17
imp 2558 83
= 2 111
imp 2560 83
all 2561
imp 2562 83
spec 2513 17 2514
spec 96 17 878
mp 2563 2564 2565
subst 190 0 17 878 2282
mp 456 878 2567
intro 2568
mp 2559 2566 2569
mp 462 2557 2570
mp 796 2551 2571
mp 103 878 2572
intro 2573
mp 555 878 878
intro 2575
intro 2576
mp 566 878 2577
intro 2578
dne 2579
mp 456 2580 878
subst 663 1 111 2581 1116
mp 788 878 878
intro 2583
intro 2584
mp 799 878 2585
intro 2586
dne 2587
mp 456 2588 878
subst 542 111 1 2582 2589
mp 103 878 2590
intro 2591
mp 2317 2574 2592
intro 2593
dne 2594
intro 2595
intro 2596
gen 2597
gen 2598
gen 2599
gen 2600
mp 806 2316 2601
intro 2602
imp 728 83
+ 111 765
+ 17 767
= 2605 2606
imp 2607 83
all 2608
imp 2609 83
imp 2610 83
all 2611
imp 2612 83
+ 126 2098
+ 17 2100
= 2614 2615
imp 2616 83
all 2617
imp 2618 83
imp 2619 83
all 2620
imp 2621 83
= 521 764
imp 2623 83
all 2624
imp 2625 83
imp 2084 542
imp 2626 2627
imp 2622 2628
+ 111 2157
+ 17 2159
= 2630 2631
imp 2632 83
all 2633
imp 2634 83
imp 2635 83
all 2636
imp 2637 83
imp 2144 103
imp 2127 2639
imp 2638 2640
all 2641
spec 392 126 878
spec 2642 5 2643
spec 2629 1 2644
= 766 2606
imp 2646 83
all 2647
imp 2648 83
imp 2649 83
all 2650
imp 2651 83
+ 277 767
= 2605 2653
imp 2654 83
all 2655
imp 2656 83
imp 2657 83
all 2658
imp 2659 83
+ 764 2100
= 2614 2661
imp 2662 83
all 2663
imp 2664 83
imp 2665 83
all 2666
imp 2667 83
+ 764 2098
= 2669 2615
imp 2670 83
all 2671
imp 2672 83
imp 2673 83
all 2674
imp 2675 83
imp 2676 2622
imp 2668 2677
+ 111 2159
= 2158 2679
imp 2680 83
all 2681
imp 2682 83
imp 2683 83
all 2684
imp 2685 83
= 2158 2631
imp 2687 83
all 2688
imp 2689 83
imp 2690 83
all 2691
imp 2692 83
imp 2638 2693
imp 2686 2694
all 2695
* 2413 5
+ 126 2697
* 2413 1
+ 111 2699
= 2698 2700
imp 2701 83
all 2702
imp 2703 83
imp 2704 83
all 2705
imp 2706 83
+ 111 2697
+ 17 2699
= 2708 2709
imp 2710 83
all 2711
imp 2712 83
imp 2713 83
all 2714
imp 2715 83
= 2698 2709
imp 2717 83
all 2718
imp 2719 83
imp 2720 83
all 2721
imp 2722 83
imp 2716 2723
imp 2707 2724
all 2725
all 2726
spec 414 126 878
spec 2727 5 2728
spec 2696 111 2729
spec 2678 1 2730
imp 2057 1041
= 2085 277
imp 2733 83
all 2734
imp 2735 83
imp 2736 83
imp 2084 2737
imp 2738 83
imp 2063 2739
imp 2740 83
imp 2732 2741
imp 2742 83
+ 17 2098
= 2744 2661
imp 2745 83
all 2746
imp 2747 83
imp 2748 83
all 2749
imp 2750 83
imp 2743 2751
imp 457 1069
= 583 764
imp 2754 83
all 2755
imp 2756 83
imp 2757 83
imp 366 2758
imp 2759 83
imp 489 2760
imp 2761 83
imp 2753 2762
imp 2763 83
+ 2039 241
= 264 2765
imp 2766 83
all 2767
imp 2768 83
imp 2769 83
all 2770
imp 2771 83
imp 2764 2772
all 2773
spec 605 111 878
spec 2774 126 2775
spec 2752 5 2776
mp 750 2777 878
mp 2660 2731 2778
+ 126 765
= 2780 2606
imp 2781 83
all 2782
imp 2783 83
imp 2784 83
all 2785
imp 2786 83
+ 277 2100
= 2669 2788
imp 2789 83
all 2790
imp 2791 83
imp 2792 83
all 2793
imp 2794 83
+ 277 2098
= 2796 2615
imp 2797 83
all 2798
imp 2799 83
imp 2800 83
all 2801
imp 2802 83
imp 2803 2676
imp 2795 2804
+ 2039 2157
= 2806 2679
imp 2807 83
all 2808
imp 2809 83
imp 2810 83
all 2811
imp 2812 83
= 2806 2631
imp 2814 83
all 2815
imp 2816 83
imp 2817 83
all 2818
imp 2819 83
imp 2638 2820
imp 2813 2821
all 2822
spec 2727 111 2728
spec 2823 17 2824
spec 2805 1 2825
mp 775 2826 878
+ 17 765
= 2828 768
imp 2829 83
all 2830
imp 2831 83
imp 2832 83
all 2833
imp 2834 83
+ 111 2098
= 2836 2615
imp 2837 83
all 2838
imp 2839 83
imp 2840 83
all 2841
imp 2842 83
+ 111 2100
= 2744 2844
imp 2845 83
all 2846
imp 2847 83
imp 2848 83
all 2849
imp 2850 83
imp 2843 2851
+ 17 2157
= 2853 2679
imp 2854 83
all 2855
imp 2856 83
imp 2857 83
all 2858
imp 2859 83
imp 2638 2860
all 2861
spec 326 126 878
spec 2862 1 2863
spec 2852 17 2864
imp 2057 554
= 2085 126
imp 2867 83
all 2868
imp 2869 83
imp 2870 83
imp 2084 2871
imp 2872 83
imp 2063 2873
imp 2874 83
imp 2866 2875
imp 2876 83
= 2744 2788
imp 2878 83
all 2879
imp 2880 83
imp 2881 83
all 2882
imp 2883 83
imp 2877 2884
spec 1918 126 1919
spec 2885 1 2886
mp 763 2887 878
mp 2835 2865 2888
mp 2787 2827 2889
mp 2652 2779 2890
mp 2613 2645 2891
mp 747 878 878
intro 2893
intro 2894
mp 749 878 2895
intro 2896
dne 2897
= 0 126
imp 2899 83
= 2 277
imp 2901 83
all 2902
imp 2903 83
spec 2513 126 2514
spec 96 126 878
mp 2904 2905 2906
subst 190 0 126 878 2282
mp 728 878 2908
intro 2909
mp 2900 2907 2910
mp 734 2898 2911
mp 738 878 878
intro 2913
intro 2914
mp 745 2912 2915
intro 2916
dne 2917
mp 738 2892 2918
mp 760 878 878
intro 2920
intro 2921
mp 762 878 2922
intro 2923
dne 2924
mp 734 2925 2911
mp 535 878 878
intro 2927
intro 2928
mp 758 2926 2929
intro 2930
dne 2931
mp 535 2919 2932
mp 103 878 2933
intro 2934
mp 751 878 878
intro 2936
intro 2937
mp 762 878 2938
intro 2939
dne 2940
mp 728 2941 878
subst 663 1 17 2942 1116
+ 277 711
+ 126 48
= 2944 2945
imp 2946 83
all 2947
imp 2948 83
imp 2949 83
all 2950
imp 2951 83
imp 2952 2327
imp 2327 2952
imp 2954 83
imp 2953 2955
+ 764 711
= 2957 713
imp 2958 83
all 2959
imp 2960 83
imp 2961 83
all 2962
imp 2963 83
imp 2964 2357
imp 2357 2964
imp 2966 83
imp 2965 2967
imp 2968 83
spec 726 111 878
spec 2969 17 2970
mp 2953 878 878
intro 2972
intro 2973
mp 2956 2971 2974
intro 2975
dne 2976
+ 764 69
+ 277 70
= 2978 2979
imp 2980 83
all 2981
imp 2982 83
imp 2983 83
all 2984
imp 2985 83
subst 2986 126 0 878 878
mp 2952 2977 2987
subst 2357 17 1 2943 2988
mp 730 878 878
intro 2990
intro 2991
mp 749 878 2992
intro 2993
dne 2994
mp 728 2995 878
subst 542 111 1 2989 2996
mp 103 878 2997
intro 2998
mp 2604 2935 2999
intro 3000
dne 3001
intro 3002
mp 776 878 3003
= 2605 768
imp 3005 83
all 3006
imp 3007 83
imp 3008 83
all 3009
imp 3010 83
+ 111 767
= 766 3012
imp 3013 83
all 3014
imp 3015 83
imp 3016 83
all 3017
imp 3018 83
= 2669 2101
imp 3020 83
all 3021
imp 3022 83
imp 3023 83
all 3024
imp 3025 83
imp 2622 2676
imp 3026 3027
spec 2823 5 2824
spec 3028 17 3029
= 2744 2101
imp 3031 83
all 3032
imp 3033 83
imp 3034 83
all 3035
imp 3036 83
imp 2622 3037
spec 2862 5 2863
spec 3038 111 3039
mp 2660 3040 2778
mp 3019 3030 3041
subst 581 5 1 878 1145
subst 2884 1 5 3043 2888
mp 3011 3042 3044
intro 3045
mp 777 3004 3046
intro 3047
intro 3048
intro 3049
gen 3050
gen 3051
gen 3052
gen 3053
gen 3054
mp 787 2603 3055
intro 3056
* 0 17
+ 126 3058
= 3059 1
= 712 1
add0 17
law 3062
= 712 112
spec 49 1 878
refl 713
law 3066
subst 3064 48 0 3065 3067
subst 3061 1390 17 3063 3068
subst 3060 713 17 3069 878
= 1 3059
+ 111 0
add0 111
law 3073
= 3059 127
spec 49 5 878
refl 712
law 3077
subst 3075 711 0 3076 3078
subst 3060 3072 111 3074 3079
subst 3071 712 111 3080 3078
subst 2357 712 17 3070 3081
mp 2327 878 3082
intro 3083
gen 3084
mp 716 878 3085
intro 3086
dne 3087
mp 37 878 3088
intro 3089
gen 3090
mp 719 878 3091
intro 3092
dne 3093
intro 3094
mp 721 878 3095
+ 126 711
= 3097 713
imp 3098 83
all 3099
imp 3100 83
imp 3101 83
all 3102
imp 3103 83
+ 17 711
= 3105 713
imp 3106 83
all 3107
imp 3108 83
imp 3109 83
all 3110
imp 3111 83
spec 709 0 878
spec 3112 5 3113
subst 3104 5 1 878 3114
intro 3115
mp 722 3096 3116
intro 3117
gen 3118
gen 3119
mp 727 3057 3120
intro 3121
+ 5 2290
+ 5 70
= 3123 3124
imp 3125 83
all 3126
imp 3127 83
spec 706 0 878
+ 1 2286
= 3130 3130
spec 3126 0 878
refl 3130
law 3133
mp 3131 3132 3134
intro 3135
mp 3128 3129 3136
intro 3137
gen 3138
gen 3139
mp 710 3122 3140
intro 3141
= 8 51
imp 3143 83
all 3144
imp 3145 83
spec 213 1 878
spec 212 51 3147
spec 694 1 878
spec 693 51 3149
mp 681 878 878
intro 3151
intro 3152
mp 683 878 3153
intro 3154
dne 3155
spec 421 51 878
mp 668 3156 3157
mp 672 878 878
intro 3159
intro 3160
mp 679 3158 3161
intro 3162
dne 3163
mp 672 3150 3164
mp 3146 3148 3165
spec 2513 1 2514
spec 96 1 878
mp 96 3167 3168
subst 190 0 1 878 2282
mp 190 878 3170
intro 3171
mp 1807 3169 3172
mp 219 3166 3173
intro 3174
intro 3175
gen 3176
gen 3177
mp 700 3142 3178
intro 3179
+ 1385 1
= 3181 1381
imp 3182 83
all 3183
imp 3184 83
+ 126 5
+ 3186 1
= 3187 18
imp 3188 83
all 3189
imp 3190 83
= 127 17
imp 3192 83
all 3193
imp 3194 83
imp 3191 3195
all 3196
spec 165 5 878
spec 3197 1 3198
spec 163 51 3199
= 168 1381
imp 3201 83
all 3202
imp 3203 83
= 3181 167
imp 3205 83
all 3206
imp 3207 83
+ 111 51
+ 3209 1
= 3210 423
imp 3211 83
all 3212
imp 3213 83
= 3210 5
imp 3215 83
all 3216
imp 3217 83
imp 1567 3218
imp 3214 3219
+ 126 51
+ 3221 1
= 3222 17
imp 3223 83
all 3224
imp 3225 83
= 3222 5
imp 3227 83
all 3228
imp 3229 83
imp 107 3230
imp 3226 3231
all 3232
spec 124 1381 878
spec 3233 6 3234
spec 3220 1487 3235
= 1381 6
imp 1387 3218
spec 109 1381 878
spec 3238 6 3239
= 1 167
refl 6
law 3242
subst 3241 6 1280 1404 3243
subst 1387 1280 6 3244 1384
mp 3237 3240 3245
mp 3208 3236 3246
= 7 1381
imp 3248 83
all 3249
imp 3250 83
= 521 167
imp 3252 83
all 3253
imp 3254 83
imp 185 1567
imp 3255 3256
= 500 17
imp 3258 83
all 3259
imp 3260 83
= 500 5
imp 3262 83
all 3263
imp 3264 83
imp 107 3265
imp 3261 3266
all 3267
spec 124 6 878
spec 3268 192 3269
spec 3257 1487 3270
mp 172 3271 878
= 192 1487
= 6 1
imp 3274 185
spec 109 192 878
spec 3275 1487 3276
= 1 1381
spec 15 1 878
spec 14 51 3279
refl 1487
law 3281
subst 3278 1487 215 3280 3282
= 1381 1
s 2296
= 1389 192
add0 1
law 3287
refl 3285
law 3289
subst 3286 2296 1 3288 3290
addS 1 0
law 3292
subst 3284 3285 192 3291 3293
subst 3278 1487 192 3294 3282
subst 3274 1487 215 3280 3295
subst 3274 215 1487 3283 3296
mp 3273 3277 3297
mp 3251 3272 3298
mp 3204 3247 3299
mp 3185 3200 3300
intro 3301
gen 3302
gen 3303
mp 695 3180 3304
intro 3305
+ 17 843
+ 0 641
= 3307 3308
imp 3309 83
all 3310
imp 3311 83
imp 3312 83
all 3313
imp 3314 83
+ 111 69
+ 0 70
= 3316 3317
imp 3318 83
all 3319
imp 3320 83
imp 3321 83
all 3322
imp 3323 83
imp 594 190
all 3325
imp 219 3326
imp 3324 3327
spec 633 1 878
spec 632 0 3329
spec 3328 640 3330
imp 645 3315
spec 334 640 878
spec 3332 1 3333
spec 650 1 878
mp 646 878 878
intro 3336
intro 3337
mp 649 3335 3338
intro 3339
dne 3340
mp 639 3341 878
mp 645 3334 3342
mp 3315 3331 3343
= 1279 640
spec 666 51 878
= 1 640
refl 640
law 3348
subst 3347 640 1279 1425 3349
mp 3345 3346 3350
intro 3351
mp 668 3344 3352
intro 3353
mp 687 878 3354
mp 647 878 878
intro 3356
intro 3357
mp 649 3335 3358
intro 3359
dne 3360
imp 3315 645
spec 274 640 878
spec 3362 1 3363
+ 111 843
= 3365 3308
imp 3366 83
all 3367
imp 3368 83
imp 3369 83
all 3370
imp 3371 83
+ 126 843
+ 17 641
= 3373 3374
imp 3375 83
all 3376
imp 3377 83
imp 3378 83
all 3379
imp 3380 83
spec 1816 1 878
mp 684 3382 878
+ 111 641
= 3307 3384
imp 3385 83
all 3386
imp 3387 83
imp 3388 83
all 3389
imp 3390 83
= 3365 3374
imp 3392 83
all 3393
imp 3394 83
imp 3395 83
all 3396
imp 3397 83
imp 3398 3391
all 3399
spec 326 640 878
spec 3400 1 3401
spec 3399 5 3402
+ 126 641
= 3307 3404
imp 3405 83
all 3406
imp 3407 83
imp 3408 83
all 3409
imp 3410 83
imp 971 3411
+ 277 241
= 264 3413
imp 3414 83
all 3415
imp 3416 83
imp 3417 83
all 3418
imp 3419 83
imp 627 3420
all 3421
spec 605 5 878
spec 3422 640 3423
spec 3412 1 3424
mp 684 3425 878
mp 3391 3403 3426
subst 3381 1 0 3383 3427
mp 3372 878 3428
intro 3429
gen 3430
mp 1798 1800 3431
intro 3432
dne 3433
mp 3315 3364 3434
mp 645 3361 3435
intro 3436
mp 688 3355 3437
intro 3438
gen 3439
mp 692 3306 3440
intro 3441
= 442 126
imp 3443 83
imp 387 3444
imp 3445 83
imp 3446 83
all 3447
imp 3448 83
imp 3449 83
all 3450
imp 3451 83
imp 219 3452
spec 454 5 878
spec 3453 1 3454
mp 219 3455 3173
imp 567 83
all 3457
imp 3458 83
imp 1947 1041
= 1953 277
imp 3461 83
all 3462
imp 3463 83
imp 3464 83
imp 466 3465
imp 3466 83
imp 1952 3467
imp 3468 83
imp 3460 3469
imp 3470 83
imp 3471 83
all 3472
imp 3473 83
spec 3472 1 878
imp 472 3471
imp 728 1069
= 752 764
imp 3478 83
all 3479
imp 3480 83
imp 3481 83
imp 535 3482
imp 3483 83
imp 734 3484
imp 3485 83
imp 3477 3486
imp 3487 83
imp 540 3488
all 3489
= 442 764
imp 3491 83
imp 387 3492
imp 3493 83
= 1 764
imp 456 3495
= 556 2039
imp 3497 83
all 3498
imp 3499 83
imp 3500 83
imp 387 3501
imp 3502 83
imp 462 3503
imp 3504 83
imp 3496 3505
imp 3506 83
imp 3494 3507
all 3508
all 3509
spec 655 111 878
spec 3510 17 3511
spec 3490 5 3512
spec 3476 1 3513
mp 446 3514 878
mp 567 3475 3515
intro 3516
mp 3474 878 3517
intro 3518
gen 3519
mp 448 878 3520
intro 3521
dne 3522
mp 3459 878 3523
intro 3524
gen 3525
mp 451 3456 3526
intro 3527
dne 3528
mp 659 878 3529
intro 3530
= 5 5
imp 190 3532
+ 59 17
= 3534 17
imp 3535 83
all 3536
imp 3537 83
imp 3538 83
imp 185 3539
imp 3540 83
imp 219 3541
imp 3542 83
imp 3533 3543
imp 3544 83
spec 657 5 878
intro 1145
mp 3533 878 3547
spec 1808 1 1809
mp 219 3549 878
subst 663 1 0 878 1116
mp 1806 3550 3551
intro 3552
dne 3553
intro 3554
mp 3542 3548 3555
intro 3556
mp 3545 3546 3557
intro 3558
mp 659 878 3559
intro 3560
mp 191 3531 3561
intro 3562
dne 3563
gen 3564
gen 3565
mp 661 3442 3566
intro 3567
spec 1808 17 1809
= 215 167
imp 3570 83
all 3571
imp 3572 83
imp 185 219
imp 3573 3574
imp 107 219
imp 489 3576
all 3577
spec 124 51 878
spec 3578 192 3579
spec 3575 17 3580
imp 96 421
spec 174 0 878
spec 3582 1 3583
mp 96 3584 3168
mp 421 3581 3585
mp 387 878 878
intro 3587
intro 3588
mp 445 878 3589
intro 3590
dne 3591
mp 387 3586 3592
mp 462 3569 3593
refl 17
law 3595
subst 554 17 0 878 3596
mp 2558 3594 3597
intro 3598
dne 3599
intro 3600
mp 555 878 3601
mp 387 878 3592
spec 558 5 878
mp 443 878 878
intro 3605
intro 3606
mp 445 878 3607
intro 3608
dne 3609
mp 443 3604 3610
intro 3611
mp 560 3603 3612
intro 3613
intro 3614
mp 564 3602 3615
intro 3616
intro 3617
gen 3618
gen 3619
gen 3620
gen 3621
mp 656 3568 3622
intro 3623
spec 1739 1 878
subst 581 5 635 878 1145
= 1490 1
= 1493 1
+ 1 55
= 1496 8
spec 56 1 878
refl 3629
law 3632
subst 3630 55 1 3631 3633
+ 1 1326
= 1493 3635
refl 1366
law 3637
subst 3636 55 1 3631 3638
subst 3628 3629 635 3634 3639
spec 1367 1 1373
subst 3627 1366 635 3640 3641
= 843 64
subst 3643 640 1279 1425 1684
subst 1604 1365 635 3642 3644
subst 1604 635 5 3626 3645
mp 642 3625 3646
intro 3647
mp 1741 878 3648
intro 3649
gen 3650
mp 638 878 3651
intro 3652
dne 3653
intro 3654
mp 646 878 3655
spec 1140 1 878
subst 1682 641 5 878 1684
subst 542 641 635 3645 3658
mp 636 3657 3659
intro 3660
mp 1142 878 3661
intro 3662
gen 3663
mp 644 878 3664
intro 3665
dne 3666
intro 3667
mp 647 3656 3668
intro 3669
gen 3670
mp 651 3624 3671
intro 3672
= 521 17
imp 3674 83
all 3675
imp 3676 83
imp 466 103
imp 2258 3678
imp 402 3679
all 3680
spec 392 5 878
spec 3681 1 3682
spec 390 17 3683
+ 277 147
= 3685 595
imp 3686 83
all 3687
imp 3688 83
imp 3689 83
all 3690
imp 3691 83
+ 764 306
= 305 3693
imp 3694 83
all 3695
imp 3696 83
imp 3697 83
all 3698
imp 3699 83
+ 764 304
= 3701 307
imp 3702 83
all 3703
imp 3704 83
imp 3705 83
all 3706
imp 3707 83
imp 3708 314
imp 3700 3709
= 2780 3012
imp 3711 83
all 3712
imp 3713 83
imp 3714 83
all 3715
imp 3716 83
imp 2613 2787
imp 3717 3718
all 3719
all 3720
spec 414 5 878
spec 3721 1 3722
spec 412 111 3723
spec 3710 17 3724
imp 456 1041
= 556 277
imp 3727 83
all 3728
imp 3729 83
imp 3730 83
imp 387 3731
imp 3732 83
imp 462 3733
imp 3734 83
imp 3726 3735
imp 3736 83
= 315 3693
imp 3738 83
all 3739
imp 3740 83
imp 3741 83
all 3742
imp 3743 83
imp 3737 3744
spec 2774 5 2775
spec 3745 1 3746
mp 627 3747 878
mp 3420 3725 3748
mp 3692 3749 878
mp 602 3684 3750
mp 624 878 878
intro 3752
intro 3753
mp 626 878 3754
intro 3755
dne 3756
= 215 423
imp 3758 83
all 3759
imp 3760 83
= 215 499
imp 3762 83
all 3763
imp 3764 83
imp 3265 219
imp 3765 3766
spec 3578 167 3579
spec 3767 5 3768
spec 3582 17 3583
mp 2563 3770 2565
mp 3761 3769 3771
mp 3677 3772 878
mp 489 3757 3773
mp 366 878 878
intro 3775
intro 3776
mp 622 3774 3777
intro 3778
dne 3779
mp 366 3751 3780
mp 3677 3781 878
intro 3782
gen 3783
intro 3784
intro 3785
gen 3786
gen 3787
gen 3788
mp 634 3673 3789
intro 3790
+ 147 1
= 3792 126
imp 3793 83
imp 466 3794
imp 3795 83
imp 3796 83
all 3797
imp 3798 83
imp 462 3799
imp 3800 83
imp 1928 3801
imp 3802 83
imp 3803 83
all 3804
imp 1082 83
imp 387 3806
imp 3807 83
imp 3808 83
all 3809
imp 3810 83
imp 489 3811
imp 3812 83
imp 485 3813
imp 3814 83
imp 3815 83
all 3816
imp 3817 83
spec 497 17 878
spec 3818 5 3819
= 305 1888
imp 3821 83
all 3822
imp 3823 83
imp 3824 83
all 3825
imp 3826 83
spec 3825 1 878
+ 111 2290
= 3124 3829
spec 597 0 878
= 264 1
+ 147 17
= 3833 1
* 111 0
+ 126 3835
= 1 3836
= 3836 1
= 3836 127
mul0 17
law 3840
refl 3829
law 3842
subst 3839 2290 0 3841 3843
subst 3838 3072 111 3074 3844
subst 3837 3829 111 3845 3843
= 146 277
imp 3847 83
imp 535 3848
imp 3849 83
imp 3850 83
all 3851
imp 3852 83
imp 1952 3853
imp 3854 83
imp 2254 3855
imp 3856 83
imp 3471 3793
imp 3857 3858
imp 728 457
+ 2346 1
= 3861 764
imp 3862 83
imp 2084 3863
imp 3864 83
imp 3865 83
all 3866
imp 3867 83
imp 734 3868
imp 3869 83
imp 3860 3870
imp 3871 83
imp 3488 537
imp 3872 3873
all 3874
= 468 2039
imp 3876 83
imp 466 3877
imp 3878 83
imp 3879 83
all 3880
imp 3881 83
imp 462 3882
imp 3883 83
imp 458 3884
imp 3885 83
imp 3507 3491
imp 3886 3887
all 3888
all 3889
spec 579 111 878
spec 3890 17 3891
spec 3875 1 3892
spec 3859 5 3893
mp 3803 3894 878
mp 800 3895 878
subst 3834 111 3829 3846 3896
+ 1509 5
= 1 3833
= 3833 42
* 1 111
= 241 3901
spec 66 17 878
spec 3902 1 3903
refl 583
law 3905
subst 3900 70 1509 3904 3906
subst 3899 583 3898 3907 3906
+ 5 1509
spec 1382 1509 1383
= 264 25
refl 3124
law 3912
subst 3911 70 1509 3904 3913
subst 3832 3909 3898 3910 3914
subst 3832 3898 583 3908 3915
subst 3832 583 3829 3897 3916
mp 3830 3831 3917
intro 3918
mp 599 3828 3919
intro 3920
mp 3827 878 3921
intro 3922
gen 3923
mp 3805 3820 3924
intro 3925
dne 3926
intro 3927
gen 3928
gen 3929
gen 3930
mp 606 3791 3931
intro 3932
imp 1947 456
+ 526 1
= 3935 277
imp 3936 83
imp 535 3937
imp 3938 83
imp 3939 83
all 3940
imp 3941 83
imp 1952 3942
imp 3943 83
imp 3934 3944
imp 3945 83
imp 3471 472
imp 3946 3947
imp 1952 3948
imp 3488 540
imp 3872 3950
imp 734 3951
all 3952
imp 3507 3494
imp 3886 3954
imp 462 3955
all 3956
all 3957
spec 573 111 878
spec 3958 17 3959
spec 3953 5 3960
spec 3949 1 3961
mp 462 3962 2570
mp 479 3963 878
mp 567 3964 878
mp 445 3965 3607
intro 3966
dne 3967
mp 443 878 3968
intro 3969
+ 467 5
= 3971 1
spec 3 1 878
= 3971 13
= 467 1
= 467 1509
refl 69
law 3977
subst 3976 17 0 878 3978
subst 3975 711 0 3076 3979
refl 442
law 3981
subst 3974 69 0 3980 3982
subst 3972 2 1 3973 3983
subst 3972 1 111 2581 3984
mp 443 878 3985
intro 3986
mp 2317 3970 3987
intro 3988
dne 3989
intro 3990
intro 3991
gen 3992
gen 3993
gen 3994
gen 3995
mp 580 3933 3996
intro 3997
mp 476 878 878
intro 3999
intro 4000
mp 478 878 4001
intro 4002
dne 4003
mp 462 4004 878
= 3971 126
imp 4006 83
imp 2258 4007
imp 4008 83
* 277 126
+ 4010 1
= 4011 764
imp 4012 83
imp 2084 4013
imp 4014 83
= 111 1
= 5 17
imp 4017 83
imp 4016 4018
+ 526 5
= 4020 277
imp 4021 83
imp 738 4022
imp 4023 83
+ 4010 17
= 4025 764
imp 4026 83
imp 2626 4027
imp 4028 83
imp 2356 2408
imp 4029 4030
= 500 2039
imp 4032 83
all 4033
imp 4034 83
* 764 277
+ 4036 111
= 4037 2039
imp 4038 83
imp 4035 4039
imp 4040 83
= 277 5
imp 4016 83
imp 4042 4043
imp 4044 83
imp 2379 4045
imp 4041 4046
all 4047
* 2039 764
+ 4049 17
= 4050 2097
imp 4051 83
imp 2390 4052
imp 4053 83
= 764 5
imp 4055 543
imp 4056 83
imp 2405 4057
imp 4054 4058
all 4059
all 4060
spec 2437 111 2454
spec 4061 5 4062
spec 4048 1 4063
spec 4031 17 4064
mp 4024 4065 878
mp 2329 4066 878
mp 4017 878 878
intro 4068
intro 4069
mp 4019 4067 4070
intro 4071
dne 4072
subst 4015 5 17 4073 878
intro 4074
mp 2329 4075 2470
mp 531 878 4076
intro 4077
gen 4078
mp 2322 878 4079
intro 4080
dne 4081
intro 4082
mp 2323 4083 2484
intro 4084
mp 2258 4085 2492
intro 4086
mp 1952 2505 878
mp 2326 4087 4088
intro 4089
mp 469 878 878
intro 4091
intro 4092
mp 471 878 4093
intro 4094
dne 4095
mp 469 4090 4096
intro 4097
mp 466 878 878
intro 4099
intro 4100
mp 471 878 4101
intro 4102
dne 4103
mp 466 4098 4104
intro 4105
mp 472 4106 878
mp 4009 878 4107
intro 4108
gen 4109
mp 474 4005 4110
intro 4111
dne 4112
intro 4113
intro 4114
intro 4115
gen 4116
gen 4117
gen 4118
gen 4119
mp 574 3998 4120
intro 4121
= 277 192
imp 4123 83
all 4124
spec 416 126 878
spec 3767 126 3768
mp 3761 4127 3771
intro 2468
intro 4129
mp 530 878 4130
intro 4131
dne 4132
mp 525 4128 4133
mp 734 4126 4134
= 126 17
imp 541 83
imp 4136 4137
imp 4138 83
= 500 6
imp 4140 83
all 4141
imp 4142 83
* 192 126
+ 4144 111
= 4145 764
imp 4146 83
imp 4143 4147
imp 4148 83
* 192 17
+ 4150 5
= 4151 764
imp 4152 83
imp 172 4153
imp 4154 83
= 112 277
imp 4156 83
all 4157
imp 4158 83
+ 277 1
= 4160 111
imp 4161 83
all 4162
imp 4163 83
+ 764 1
= 4165 5
imp 4166 83
all 4167
imp 4168 83
= 8 764
imp 4170 83
all 4171
imp 4172 83
imp 4173 2380
imp 4169 4174
spec 213 126 878
spec 4175 17 4176
* 6 111
+ 4178 17
= 4179 2039
+ 58 126
= 4181 2039
= 8 126
imp 4183 83
all 4184
imp 4185 83
imp 4182 4186
imp 4180 4187
imp 3255 4188
= 500 423
imp 4190 83
all 4191
imp 4192 83
* 167 5
+ 4194 111
= 4195 2097
* 167 1
+ 4197 277
= 4198 2097
imp 4199 203
imp 4196 4200
imp 4193 4201
all 4202
= 2341 499
imp 4204 83
all 4205
imp 4206 83
* 423 5
+ 4208 126
= 4209 2413
+ 428 17
= 4211 2413
imp 4212 203
imp 4210 4213
imp 4207 4214
all 4215
all 4216
= 507 2438
= 510 2438
imp 4219 203
imp 4218 4220
imp 505 4221
all 4222
all 4223
all 4224
v n11
= 507 4226
= 510 4226
imp 4228 203
imp 4227 4229
imp 505 4230
all 4231
all 4232
all 4233
all 4234
spec 519 764 878
spec 4235 1 4236
spec 4225 5 4237
spec 4217 111 4238
spec 4203 17 4239
spec 4189 126 4240
mp 172 4241 878
mp 4152 4242 878
mp 4146 4243 878
mp 4164 4177 4244
= 2341 167
imp 4246 83
all 4247
imp 4248 83
* 6 277
+ 4250 126
= 4251 2039
+ 58 17
= 4253 2039
imp 4254 4173
imp 4252 4255
imp 4249 4256
= 2364 423
imp 4258 83
all 4259
imp 4260 83
+ 4194 277
= 4262 2097
+ 4197 111
= 4264 2097
imp 4265 203
imp 4263 4266
imp 4261 4267
all 4268
s 2039
+ 4270 1
= 4271 499
imp 4272 83
all 4273
imp 4274 83
+ 4208 764
= 4276 2413
imp 4277 4213
imp 4275 4278
all 4279
all 4280
spec 4225 111 4237
spec 4281 5 4282
spec 4269 126 4283
spec 4257 17 4284
mp 4143 4285 878
mp 4146 4286 878
mp 4152 4287 878
mp 4159 4245 4288
mp 4136 878 4289
+ 4144 5
= 4145 4291
+ 1 126
= 4293 42
imp 4294 4136
+ 1 277
= 4296 13
imp 4297 4042
all 4298
spec 46 111 878
spec 4299 5 4300
spec 4295 4144 4301
= 4251 1
= 2039 1
= 4179 4253
refl 126
law 4306
subst 1069 126 17 4289 4307
refl 4151
law 4309
subst 4305 17 126 4308 4310
= 1 4179
subst 4312 4151 764 878 4310
subst 4304 4151 4291 4311 4313
subst 4303 764 4291 4314 878
mp 4292 4302 4315
mp 541 4290 4316
intro 4317
intro 4318
mp 4152 878 878
intro 4320
intro 4321
mp 4154 878 4322
intro 4323
dne 4324
mp 4152 4319 4325
intro 4326
mp 172 878 878
intro 4328
intro 4329
mp 4154 878 4330
intro 4331
dne 4332
mp 172 4327 4333
intro 4334
+ 3901 17
= 4336 2039
imp 4337 83
imp 1567 4338
imp 4339 83
subst 4340 277 192 878 878
mp 4155 4335 4341
intro 4342
mp 4146 878 878
intro 4344
intro 4345
mp 4148 878 4346
intro 4347
dne 4348
mp 4146 4343 4349
intro 4350
mp 4143 878 878
intro 4352
intro 4353
mp 4148 878 4354
intro 4355
dne 4356
mp 4143 4351 4357
intro 4358
= 2341 5
imp 4360 83
all 4361
imp 4362 83
* 1 277
+ 4364 126
= 4365 2039
imp 4366 83
imp 4363 4367
imp 4368 83
subst 4369 277 192 878 878
mp 4149 4359 4370
mp 4139 878 4371
intro 4372
gen 4373
mp 4125 4135 4374
intro 4375
dne 4376
intro 4377
intro 4378
gen 4379
gen 4380
gen 4381
gen 4382
gen 4383
gen 4384
mp 553 4122 4385
intro 4386
* 501 17
+ 4388 126
s 4389
+ 4390 1
= 4391 4389
imp 4392 83
all 4393
imp 4394 83
spec 180 507 878
* 501 5
+ 4397 111
+ 4398 1
= 4399 4389
imp 4400 83
all 4401
imp 4402 83
= 4391 4398
imp 4404 83
all 4405
imp 4406 83
* 2363 111
+ 4408 277
s 4409
+ 4410 1
* 2363 17
+ 4412 126
= 4411 4413
imp 4414 83
all 4415
imp 4416 83
+ 4413 1
= 4418 5
imp 4419 83
all 4420
imp 4421 83
= 4411 5
imp 4423 83
all 4424
imp 4425 83
imp 4422 4426
imp 4417 4427
* 4270 126
+ 4429 764
s 4430
+ 4431 1
= 4432 17
imp 4433 83
all 4434
imp 4435 83
= 4432 5
imp 4437 83
all 4438
imp 4439 83
imp 107 4440
imp 4436 4441
all 4442
s 507
spec 124 4444 878
spec 4443 510 4445
spec 4428 507 4446
+ 4388 501
+ 4448 1
= 4449 4398
imp 4450 83
all 4451
imp 4452 83
= 4391 4448
imp 4454 83
all 4455
imp 4456 83
+ 4408 2363
= 4411 4458
imp 4459 83
all 4460
imp 4461 83
+ 4458 1
= 4463 5
imp 4464 83
all 4465
imp 4466 83
imp 4467 4426
imp 4462 4468
+ 506 499
spec 4443 4470 4445
spec 4469 510 4471
+ 4388 499
+ 4473 1
= 4474 4448
imp 4475 83
all 4476
imp 4477 83
= 4391 4473
imp 4479 83
all 4480
imp 4481 83
+ 4408 501
= 4411 4483
imp 4484 83
all 4485
imp 4486 83
+ 4483 1
= 4488 5
imp 4489 83
all 4490
imp 4491 83
imp 4492 4426
imp 4487 4493
+ 506 423
spec 4443 4495 4445
spec 4494 4470 4496
= 4444 4495
= 4390 1
imp 4499 4426
spec 109 4444 878
spec 4500 4495 4501
= 1 4473
addS 506 111
law 4504
refl 4495
law 4506
subst 4503 4495 4444 4505 4507
mp 4498 4502 4508
mp 4482 4497 4509
+ 4388 1
= 4511 4388
imp 4512 83
all 4513
imp 4514 83
+ 4408 1
= 4516 4408
imp 4517 83
all 4518
imp 4519 83
+ 4408 5
= 4488 4521
imp 4522 83
all 4523
imp 4524 83
imp 4363 4525
imp 4520 4526
+ 4429 1
= 4528 4429
imp 4529 83
all 4530
imp 4531 83
+ 4429 17
+ 4533 1
+ 4429 5
= 4534 4535
imp 4536 83
all 4537
imp 4538 83
imp 107 4539
imp 4532 4540
all 4541
s 2097
* 4543 277
+ 4544 1
= 4545 111
imp 4546 83
all 4547
imp 4548 83
+ 4544 17
+ 4550 1
= 4551 134
imp 4552 83
all 4553
imp 4554 83
imp 107 4555
imp 4549 4556
all 4557
all 4558
spec 143 506 878
spec 4559 506 4560
spec 4542 423 4561
spec 4527 499 4562
spec 91 506 878
mp 4515 4563 4564
mp 505 4565 878
mp 4478 4510 4566
mp 4457 4472 4567
+ 4397 1
= 4569 4398
imp 4570 83
all 4571
imp 4572 83
= 4449 4397
imp 4574 83
all 4575
imp 4576 83
= 4463 4412
imp 4578 83
all 4579
imp 4580 83
+ 4412 1
= 4582 5
imp 4583 83
all 4584
imp 4585 83
imp 4586 4467
imp 4581 4587
+ 4429 4270
+ 4589 1
= 4590 17
imp 4591 83
all 4592
imp 4593 83
= 4590 5
imp 4595 83
all 4596
imp 4597 83
imp 107 4598
imp 4594 4599
all 4600
spec 124 4470 878
spec 4601 509 4602
spec 4588 510 4603
* 501 167
+ 4605 1
= 4606 4397
imp 4607 83
all 4608
imp 4609 83
= 4449 4605
imp 4611 83
all 4612
imp 4613 83
* 2363 423
= 4463 4615
imp 4616 83
all 4617
imp 4618 83
+ 4615 1
= 4620 5
imp 4621 83
all 4622
imp 4623 83
imp 4624 4467
imp 4619 4625
* 499 6
spec 4601 4627 4602
spec 4626 509 4628
= 4470 4627
= 4448 1
imp 4631 4467
spec 109 4470 878
spec 4632 4627 4633
= 1 4605
mulS 499 5
law 4636
refl 4627
law 4638
subst 4635 4627 4470 4637 4639
mp 4630 4634 4640
mp 4614 4629 4641
= 2341 501
imp 4643 83
all 4644
imp 4645 83
= 2364 2363
imp 4647 83
all 4648
imp 4649 83
* 2363 5
= 4620 4651
imp 4652 83
all 4653
imp 4654 83
imp 1567 4655
imp 4650 4656
= 4271 4270
imp 4658 83
all 4659
imp 4660 83
* 4270 17
+ 4662 1
* 4270 5
= 4663 4664
imp 4665 83
all 4666
imp 4667 83
imp 107 4668
imp 4661 4669
all 4670
+ 4543 1
= 4672 111
imp 4673 83
all 4674
imp 4675 83
* 4543 17
+ 4677 1
= 4678 147
imp 4679 83
all 4680
imp 4681 83
imp 107 4682
imp 4676 4683
all 4684
all 4685
spec 156 499 878
spec 4686 499 4687
spec 4671 6 4688
spec 4657 1 4689
spec 91 499 878
mp 4646 4690 4691
mp 185 4692 878
mp 4610 4642 4693
mp 4577 4604 4694
= 510 510
spec 4571 17 878
refl 510
law 4698
mp 4696 4697 4699
intro 4700
mp 4573 4695 4701
mp 4453 4568 4702
mp 4407 4447 4703
= 510 507
= 4398 1
imp 4706 4422
spec 109 510 878
spec 4707 507 4708
= 1 4389
refl 507
law 4711
subst 4710 507 277 878 4712
subst 4706 277 507 4713 878
mp 4705 4709 4714
mp 4403 4704 4715
mp 4395 4396 4716
intro 4717
mp 185 4718 1601
intro 4719
dne 4720
intro 4721
intro 4722
intro 4723
gen 4724
gen 4725
gen 4726
gen 4727
gen 4728
gen 4729
mp 520 4387 4730
intro 4731
imp 3805 83
imp 540 83
all 4734
imp 4735 83
imp 1952 4736
imp 4737 83
imp 1948 4738
imp 4739 83
imp 4740 83
all 4741
imp 4742 83
spec 4741 5 878
imp 472 3946
imp 540 3872
all 4746
imp 3494 3886
all 4748
all 4749
spec 483 111 878
spec 4750 17 4751
spec 4747 5 4752
spec 4745 1 4753
mp 446 4754 878
mp 479 4744 4755
intro 4756
mp 4743 878 4757
intro 4758
gen 4759
mp 448 878 4760
intro 4761
dne 4762
mp 4733 878 4763
intro 4764
gen 4765
mp 451 3456 4766
intro 4767
dne 4768
mp 496 878 4769
intro 4770
imp 190 2227
+ 2286 1
= 4773 17
imp 4774 83
imp 366 4775
imp 4776 83
imp 4777 83
all 4778
imp 4779 83
imp 219 4780
imp 4781 83
imp 4772 4782
imp 4783 83
spec 494 0 878
mp 4772 878 2283
mp 4781 4786 3555
intro 4787
mp 4784 4785 4788
intro 4789
mp 496 878 4790
intro 4791
mp 191 4771 4792
intro 4793
dne 4794
gen 4795
gen 4796
mp 498 4732 4797
intro 4798
mp 458 878 3601
spec 473 1 878
mp 446 4801 878
intro 4802
intro 4803
mp 476 4800 4804
intro 4805
intro 4806
gen 4807
gen 4808
gen 4809
gen 4810
mp 484 4799 4811
intro 4812
spec 416 1 878
mp 219 4814 878
imp 3799 83
all 4816
imp 4817 83
imp 3811 83
all 4819
imp 4820 83
subst 581 5 192 878 1145
= 7 167
imp 4823 83
all 4824
imp 4825 83
+ 4197 5
= 4827 126
imp 4828 83
all 4829
imp 4830 83
imp 4831 83
imp 4826 4832
imp 4833 83
imp 4834 83
all 4835
spec 440 1 878
spec 439 17 4837
= 7 499
imp 4839 83
all 4840
imp 4841 83
+ 4208 1
= 4843 277
imp 4844 83
imp 4842 4845
imp 4846 83
imp 4847 83
all 4848
imp 4849 83
imp 4850 83
all 4851
imp 4852 83
= 7 501
imp 4854 83
all 4855
imp 4856 83
+ 506 1
= 4858 764
imp 4859 83
imp 4857 4860
imp 4861 83
imp 4862 83
all 4863
imp 4864 83
imp 4865 83
all 4866
imp 4867 83
spec 4866 1 878
= 168 423
imp 4870 83
all 4871
imp 4872 83
imp 4873 4829
imp 4874 83
spec 4848 5 878
mp 4873 878 878
mp 4828 4877 878
intro 4878
mp 4875 4876 4879
intro 4880
mp 4850 4869 4881
intro 4882
mp 4868 878 4883
intro 4884
gen 4885
mp 4830 878 4886
intro 4887
dne 4888
intro 4889
mp 4831 878 878
intro 4891
intro 4892
mp 4833 878 4893
intro 4894
dne 4895
mp 4831 4890 4896
intro 4897
mp 4826 878 878
intro 4899
intro 4900
mp 4833 878 4901
intro 4902
dne 4903
mp 4826 4898 4904
intro 4905
mp 4834 4906 878
mp 4853 878 4907
intro 4908
gen 4909
mp 4836 4838 4910
intro 4911
dne 4912
subst 4821 192 5 4822 4913
mp 4818 878 4914
intro 4915
gen 4916
mp 195 4815 4917
intro 4918
dne 4919
intro 4920
gen 4921
gen 4922
mp 455 4813 4923
intro 4924
= 429 167
imp 4926 83
all 4927
imp 4928 83
imp 4929 83
imp 427 4930
imp 4931 83
imp 4932 83
all 4933
imp 4934 83
imp 439 4935
all 4936
= 4827 0
imp 4938 83
all 4939
imp 4940 83
imp 4941 83
imp 4826 4942
imp 4943 83
imp 4944 83
all 4945
imp 4946 83
ind 439
+ 58 0
= 4949 0
imp 4950 83
all 4951
imp 4952 83
imp 4953 83
imp 421 4954
imp 4955 83
spec 4945 0 878
spec 421 1 878
mp 421 878 4958
* 192 0
+ 4960 0
= 4961 0
spec 4951 0 878
* 6 0
+ 4964 0
= 4965 1
mul0 192
law 4967
add0 4960
law 4969
subst 4966 4960 0 4968 4970
mp 4962 4963 4971
intro 4972
mp 4953 4959 4973
intro 4974
mp 4956 4957 4975
intro 4976
mp 4947 4948 4977
+ 509 5
= 4979 423
imp 4980 83
all 4981
imp 4982 83
imp 4983 83
imp 4842 4984
imp 4985 83
imp 4986 83
all 4987
imp 4988 83
mp 433 878 878
intro 4990
intro 4991
mp 435 878 4992
intro 4993
dne 4994
* 501 1
+ 4996 5
= 4997 499
imp 4998 83
all 4999
imp 5000 83
imp 5001 83
imp 4857 5002
imp 5003 83
imp 5004 83
all 5005
imp 5006 83
= 6 423
imp 5008 83
s 167
+ 5010 1
= 5011 499
imp 5012 83
all 5013
imp 5014 83
+ 509 167
= 5016 423
imp 5017 83
all 5018
imp 5019 83
imp 5020 83
imp 5015 5021
imp 5022 83
spec 5005 6 878
= 168 499
imp 5025 83
all 5026
imp 5027 83
imp 1380 83
s 423
+ 5030 1
= 5031 5
imp 5032 83
all 5033
imp 5034 83
imp 5029 5035
imp 1567 5036
spec 209 6 878
spec 5037 423 5038
mp 5028 5039 878
mp 5009 5040 878
mp 5015 878 5041
+ 428 6
= 5043 167
spec 5018 1 878
+ 506 167
= 5046 1
s 429
+ 506 17
s 5049
= 5050 192
refl 5048
law 5052
subst 5051 429 17 878 5053
addS 428 5
law 5055
subst 5047 5048 167 5054 5056
mp 5044 5045 5057
intro 5058
mp 5020 5042 5059
intro 5060
mp 5023 5024 5061
intro 5062
mp 5007 878 5063
intro 5064
+ 509 0
= 5066 423
imp 5067 83
all 5068
imp 5069 83
imp 5070 83
imp 3765 5071
imp 5072 83
spec 5005 0 878
spec 421 111 878
mp 3765 878 5075
* 423 192
+ 5077 0
= 5078 167
spec 5068 192 878
+ 4627 0
= 5081 1
+ 428 423
= 4470 1
+ 64 1
+ 64 167
= 5085 5086
= 1 499
subst 3241 6 423 878 3243
refl 423
law 5090
subst 5088 423 6 5089 5091
+ 58 6
refl 5093
law 5094
subst 5087 6 423 5092 5095
subst 5084 5043 167 5057 5096
mulS 423 1
law 5098
add0 5077
law 5100
subst 5082 5077 5083 5099 5101
subst 5082 5083 167 5097 5102
mp 5079 5080 5103
intro 5104
mp 5070 5076 5105
intro 5106
mp 5073 5074 5107
intro 5108
mp 5007 878 5109
intro 5110
mp 5009 5065 5111
intro 5112
dne 5113
mp 5007 878 5114
intro 5115
gen 5116
mp 432 4995 5117
intro 5118
dne 5119
intro 5120
mp 427 878 878
intro 5122
intro 5123
mp 435 878 5124
intro 5125
dne 5126
mp 427 5121 5127
mp 4989 878 5128
intro 5129
gen 5130
mp 438 878 5131
intro 5132
dne 5133
intro 5134
gen 5135
mp 4937 4978 5136
gen 5137
mp 441 4925 5138
intro 5139
gen 3585
mp 422 5140 5141
intro 5142
spec 197 1 878
mp 191 5144 3553
intro 5145
gen 5146
mp 417 5143 5147
intro 5148
= 2796 2101
imp 5150 83
all 5151
imp 5152 83
imp 5153 83
all 5154
+ 277 2159
= 2806 5156
imp 5157 83
all 5158
imp 5159 83
imp 5160 83
all 5161
imp 5162 83
+ 2097 2697
+ 764 2699
= 5164 5165
imp 5166 83
all 5167
imp 5168 83
imp 5169 83
all 5170
imp 5171 83
* 2097 132
+ 2039 5173
= 5174 5156
imp 5175 83
all 5176
imp 5177 83
spec 5170 134 878
* 2039 134
+ 764 5180
* 2039 25
+ 126 5182
= 5181 5183
spec 5176 25 878
= 5174 1
* 2039 111
+ 764 5187
+ 5188 2098
* 2097 126
+ 2039 5190
* 2097 17
+ 5191 5192
= 5193 1
* 2039 17
+ 277 5195
+ 5196 2098
+ 764 2418
+ 5198 5192
= 5199 1
+ 2796 5195
+ 764 5192
+ 5202 2418
= 5203 1
+ 2101 5195
+ 2158 2418
= 5206 1
* 1 2039
* 17 2039
+ 5209 126
+ 5208 5210
* 2097 134
+ 277 5212
= 1 5213
= 5213 1
+ 5208 5209
+ 126 5216
* 5 2097
* 111 2097
+ 5218 5219
+ 277 5220
= 5221 1
+ 126 5209
+ 5208 5223
+ 277 5219
+ 5218 5225
+ 5218 1
= 5226 5227
= 4160 4296
spec 15 126 878
spec 5229 5209 5230
refl 5224
law 5232
subst 5228 5223 5210 5231 5233
+ 277 5227
+ 5218 4160
= 5235 5236
+ 764 8
+ 5 4165
= 5238 5239
all 5240
spec 34 126 878
spec 5241 5208 5242
spec 5237 5209 5243
subst 5222 5224 5211 5234 5244
= 5213 4160
= 5212 1
* 2039 42
* 2097 370
= 5249 1
+ 2100 5195
+ 2157 2418
= 5252 1
+ 5208 5195
+ 5218 2418
= 5255 5227
* 1 2097
= 2159 5257
spec 66 2039 878
spec 5258 17 5259
refl 5254
law 5261
subst 5256 5195 5209 5260 5262
+ 1 2418
= 5252 5264
spec 5258 1 5259
refl 5251
law 5267
subst 5265 2100 5208 5266 5268
subst 5253 5254 5216 5263 5269
* 2097 8
+ 2157 2159
= 5271 5272
* 2413 8
+ 2697 2699
= 5274 5275
all 5276
spec 74 2039 878
spec 5277 1 5278
spec 5273 17 5279
subst 5250 5251 5216 5270 5280
= 5212 2159
+ 1 111
= 112 5283
spec 15 17 878
spec 5284 1 5285
refl 5182
law 5287
subst 5282 25 42 5286 5288
subst 5247 5248 5216 5281 5289
refl 5183
law 5291
subst 5246 5182 5216 5290 5292
subst 5215 5217 5211 5245 5293
subst 5214 5183 5211 5294 5292
+ 5208 126
+ 5296 5209
+ 5218 277
+ 5298 5219
= 5299 1
+ 5298 1
= 5301 5236
* 17 2413
+ 5303 5
+ 5304 1
+ 5303 8
= 5305 5306
all 5307
spec 23 5208 878
spec 5308 126 5309
spec 5302 5209 5310
subst 5300 5224 5211 5234 5311
+ 5296 5195
+ 5298 2418
= 5314 5301
refl 5313
law 5316
subst 5315 5195 5209 5260 5317
= 5206 5264
= 2158 1
+ 126 5208
spec 5229 5208 5230
= 2158 4160
refl 2101
law 5324
subst 5323 2100 5208 5266 5325
subst 5320 5321 5296 5322 5326
refl 5205
law 5328
subst 5319 2101 5296 5327 5329
subst 5207 5313 5297 5318 5330
subst 5207 5297 5211 5312 5331
subst 5207 5211 5183 5295 5332
= 5203 5264
refl 5201
law 5335
subst 5334 2796 2101 878 5336
subst 5204 5205 5183 5333 5337
* 5 2039
+ 5209 277
+ 5339 5340
= 1 5203
+ 5339 277
+ 5343 5209
* 17 2097
+ 5345 764
+ 5346 5219
= 5347 1
+ 277 5209
+ 5339 5349
+ 764 5219
+ 5345 5351
+ 5345 1
= 5352 5353
+ 1 764
= 4165 5355
spec 15 277 878
spec 5356 5209 5357
refl 5350
law 5359
subst 5354 5349 5340 5358 5360
+ 5346 1
+ 5345 4165
= 5362 5363
* 111 2413
+ 5365 5
+ 5366 1
+ 5365 8
= 5367 5368
all 5369
spec 23 5339 878
spec 5370 277 5371
spec 5364 5209 5372
subst 5348 5350 5341 5361 5373
+ 5343 5195
+ 5346 2418
= 5376 5362
refl 5375
law 5378
subst 5377 5195 5209 5260 5379
= 5202 1
+ 277 5339
spec 5356 5339 5357
= 5202 4165
spec 5258 5 5259
refl 2796
law 5386
subst 5384 2098 5339 5385 5387
subst 5381 5382 5343 5383 5388
subst 5334 2796 5343 5389 5336
subst 5204 5375 5344 5380 5390
subst 5204 5344 5341 5374 5391
subst 5342 5201 5341 5392 5336
+ 5340 5339
+ 5219 764
+ 5395 5345
= 5396 1
+ 5209 5343
+ 5219 5353
+ 5219 1
+ 5345 5400
= 5399 5401
* 126 2413
+ 5403 8
+ 5403 1
+ 5 5405
= 5404 5406
all 5407
spec 34 5209 878
spec 5408 5339 5409
spec 5402 277 5410
+ 5209 5382
+ 764 5345
+ 5219 5413
= 5414 5400
refl 5412
law 5416
subst 5415 5382 5343 5383 5417
+ 5395 1
+ 5219 4165
= 5419 5420
+ 5403 5
+ 5422 1
= 5423 5404
all 5424
spec 23 5209 878
spec 5425 277 5426
spec 5421 5339 5427
subst 5397 5412 5398 5418 5428
subst 5397 5398 5341 5411 5429
+ 5340 2098
+ 5395 5192
= 5432 5419
refl 5431
law 5434
subst 5433 2098 5339 5385 5435
+ 1 5192
= 5199 5437
= 5198 1
= 5198 4165
refl 5196
law 5441
subst 5440 5195 5209 5260 5442
subst 5439 5349 5340 5358 5443
refl 5197
law 5445
subst 5438 5196 5340 5444 5446
subst 5200 5431 5394 5436 5447
subst 5200 5394 5341 5430 5448
subst 5200 5341 5201 5393 5449
subst 5200 5201 5183 5338 5450
= 5193 5437
refl 5189
law 5453
subst 5452 5188 5196 878 5454
subst 5194 5197 5183 5451 5455
* 111 2039
+ 5457 764
+ 5339 5458
= 1 5193
+ 5458 5339
* 126 2097
+ 5462 2039
+ 5463 5345
= 5464 1
+ 5339 764
+ 5457 5466
+ 5462 5353
+ 5462 1
+ 5345 5469
= 5468 5470
* 277 2413
+ 5472 8
+ 5472 1
+ 5 5474
= 5473 5475
all 5476
spec 34 5457 878
spec 5477 5339 5478
spec 5471 764 5479
+ 764 5339
+ 5457 5481
+ 2039 5345
+ 5462 5483
= 5484 5469
+ 2039 1
+ 1 2039
= 5486 5487
spec 15 764 878
spec 5488 5339 5489
refl 5482
law 5491
subst 5485 5481 5466 5490 5492
+ 5463 1
+ 5462 5486
= 5494 5495
+ 5472 5
+ 5497 1
= 5498 5473
all 5499
spec 23 5457 878
spec 5500 764 5501
spec 5496 5339 5502
subst 5465 5482 5467 5493 5503
subst 5465 5467 5459 5480 5504
+ 5458 2098
+ 5463 5192
= 5507 5494
refl 5506
law 5509
subst 5508 2098 5339 5385 5510
= 5191 1
+ 764 5457
spec 5488 5457 5489
= 5191 5486
spec 5258 111 5259
refl 5188
law 5517
subst 5515 5187 5457 5516 5518
subst 5512 5513 5458 5514 5519
subst 5452 5188 5458 5520 5454
subst 5194 5506 5461 5511 5521
subst 5194 5461 5459 5505 5522
subst 5460 5189 5459 5523 5454
+ 5339 5457
+ 764 5525
+ 5345 5462
+ 2039 5527
= 5528 1
+ 5339 5513
+ 2039 5462
+ 5345 5531
= 5532 5353
refl 5530
law 5534
subst 5533 5513 5458 5514 5535
+ 2039 5353
+ 5345 5486
= 5537 5538
+ 2097 8
+ 2097 1
+ 5 5541
= 5540 5542
all 5543
spec 34 764 878
spec 5544 5339 5545
spec 5539 5457 5546
subst 5529 5530 5459 5536 5547
= 5174 5486
= 5173 1
* 2039 370
* 2097 276
= 5552 1
+ 2098 5187
+ 5192 5190
= 5555 1
+ 5339 5187
+ 5345 5190
= 5558 5353
refl 5557
law 5560
subst 5559 5187 5457 5516 5561
+ 1 5190
= 5555 5563
refl 5554
law 5565
subst 5564 2098 5339 5385 5566
subst 5556 5557 5525 5562 5567
* 2097 25
+ 5192 2159
= 5569 5570
spec 5277 5 5278
spec 5571 111 5572
subst 5553 5554 5525 5568 5573
= 5173 2159
= 127 4293
spec 15 111 878
spec 5576 5 5577
refl 5180
law 5579
subst 5575 134 370 5578 5580
subst 5550 5551 5525 5574 5581
refl 5181
law 5583
subst 5549 5180 5525 5582 5584
subst 5186 5526 5459 5548 5585
subst 5186 5459 5189 5524 5586
subst 5186 5189 5183 5456 5587
mp 5184 5185 5588
intro 5589
mp 5178 5179 5590
intro 5591
mp 5172 878 5592
intro 5593
gen 5594
mp 5152 878 5595
intro 5596
dne 5597
mp 5163 878 5598
intro 5599
gen 5600
mp 5155 878 5601
intro 5602
dne 5603
mp 3026 878 5604
intro 5605
gen 5606
mp 294 878 5607
intro 5608
dne 5609
mp 3019 878 5610
intro 5611
gen 5612
mp 297 878 5613
intro 5614
dne 5615
intro 5616
intro 5617
gen 5618
gen 5619
gen 5620
gen 5621
mp 415 5149 5622
intro 5623
= 8 111
imp 5625 83
all 5626
imp 5627 83
imp 5628 542
imp 120 5629
spec 213 5 878
spec 5630 1 5631
+ 5 126
= 521 5633
imp 5634 83
all 5635
imp 5636 83
imp 5637 120
imp 409 5638
+ 5 277
= 168 5640
imp 5641 83
all 5642
imp 5643 83
imp 5644 107
imp 2613 5645
all 5646
spec 378 17 878
spec 5647 5 5648
spec 5639 1 5649
mp 314 5650 878
= 112 370
imp 5652 83
all 5653
imp 5654 83
= 127 5
imp 5656 83
all 5657
imp 5658 83
imp 5659 1567
imp 1985 5660
spec 3268 17 3269
spec 5661 42 5662
mp 383 5663 878
spec 5653 1 878
mp 1382 5665 5286
intro 5666
mp 5655 5664 5667
mp 374 5651 5668
mp 107 5632 5669
= 7 280
imp 5671 83
all 5672
imp 5673 83
= 168 5633
imp 5675 83
all 5676
imp 5677 83
imp 5678 107
imp 402 5679
spec 5647 1 5648
spec 5680 5 5681
+ 126 281
= 1875 5683
imp 5684 83
all 5685
imp 5686 83
imp 5687 83
all 5688
imp 5689 83
imp 409 5690
= 2828 3012
imp 5692 83
all 5693
imp 5694 83
imp 5695 83
all 5696
imp 5697 83
imp 2613 5698
all 5699
spec 326 17 878
spec 5700 5 5701
spec 5691 1 5702
mp 314 5703 878
mp 323 5682 5704
= 112 280
imp 5706 83
all 5707
imp 5708 83
imp 5659 185
imp 2258 5710
+ 5 17
imp 107 1567
imp 3677 5713
all 5714
spec 124 192 878
spec 5715 17 5716
spec 5711 5712 5717
mp 387 5718 878
= 18 5712
spec 5707 5 878
spec 5284 5 5285
mp 5720 5721 5722
intro 5723
mp 5709 5719 5724
mp 5674 5705 5725
mp 203 5670 5726
intro 5727
intro 5728
intro 5729
gen 5730
gen 5731
gen 5732
mp 393 5624 5733
intro 5734
= 168 17
imp 5736 83
all 5737
imp 5738 83
spec 180 5 878
+ 370 1
= 5741 17
imp 5742 83
all 5743
imp 5744 83
= 521 276
imp 5746 83
all 5747
imp 5748 83
+ 276 1
= 5750 5
imp 5751 83
all 5752
imp 5753 83
imp 5754 1567
imp 5749 5755
spec 3268 42 3269
spec 5756 5 5757
mp 374 5758 878
imp 185 5754
imp 402 5760
+ 17 277
+ 5762 1
= 5763 5
imp 5764 83
all 5765
imp 5766 83
imp 185 5767
imp 2613 5768
all 5769
spec 361 17 878
spec 5770 1 5771
spec 5761 5 5772
mp 323 5773 5704
imp 120 83
imp 5775 387
spec 368 5 878
spec 5776 1 5777
mp 199 5778 878
mp 366 5774 5779
mp 5745 5759 5780
mp 5739 5740 5781
intro 5782
dne 5783
intro 5784
intro 5785
gen 5786
gen 5787
gen 5788
mp 379 5735 5789
intro 5790
imp 663 83
spec 209 1 878
spec 208 5 5793
imp 5775 5628
spec 205 5 878
spec 5795 1 5796
mp 199 5797 878
mp 203 5794 5798
imp 542 120
spec 109 5 878
spec 5800 1 5801
subst 663 1 5 878 1116
mp 103 5802 5803
mp 107 878 5804
intro 5805
mp 5792 5799 5806
intro 5807
gen 5808
gen 5809
mp 369 5791 5810
intro 5811
= 25 167
imp 5813 83
all 5814
imp 5815 83
= 112 423
imp 5817 83
all 5818
imp 5819 83
imp 1567 120
imp 5820 5821
imp 107 5659
imp 3195 5823
all 5824
spec 124 5 878
spec 5825 6 5826
spec 5822 1 5827
spec 101 5 878
mp 5816 5828 5829
mp 185 5830 878
+ 111 126
+ 5832 1
= 5833 17
imp 5834 83
all 5835
imp 5836 83
= 158 17
imp 5838 83
all 5839
imp 5840 83
= 5833 134
imp 5842 83
all 5843
imp 5844 83
+ 126 277
+ 5846 1
= 5847 132
imp 5848 83
all 5849
imp 5850 83
= 133 5
imp 5852 83
all 5853
imp 5854 83
= 5847 5
imp 5856 83
all 5857
imp 5858 83
imp 5855 5859
imp 5851 5860
+ 277 764
+ 5862 1
= 5863 17
imp 5864 83
all 5865
imp 5866 83
= 5863 5
imp 5868 83
all 5869
imp 5870 83
imp 107 5871
imp 5867 5872
all 5873
spec 124 280 878
spec 5874 25 5875
spec 5861 5 5876
= 112 111
imp 5878 83
all 5879
imp 5880 83
= 127 126
imp 5882 83
all 5883
imp 5884 83
= 4160 5
imp 5886 83
all 5887
imp 5888 83
= 5847 3186
imp 5890 83
all 5891
imp 5892 83
imp 5889 5893
imp 5885 5894
= 4160 277
imp 5896 83
all 5897
imp 5898 83
+ 277 17
+ 5900 1
+ 277 5
= 5901 5902
imp 5903 83
all 5904
imp 5905 83
imp 107 5906
imp 5899 5907
all 5908
= 4165 111
imp 5910 83
all 5911
imp 5912 83
+ 764 17
+ 5914 1
= 5915 134
imp 5916 83
all 5917
imp 5918 83
imp 107 5919
imp 5913 5920
all 5921
all 5922
spec 143 17 878
spec 5923 17 5924
spec 5909 111 5925
spec 5895 1 5926
spec 91 17 878
mp 5881 5927 5928
= 281 5
imp 5930 83
all 5931
imp 5932 83
imp 191 5889
imp 5933 5934
spec 233 111 878
spec 5935 1 5936
+ 132 281
= 290 5938
imp 5939 83
all 5940
imp 5941 83
imp 5942 83
all 5943
imp 5944 83
imp 5945 2198
imp 2198 5945
imp 5947 83
imp 5946 5948
+ 5900 767
= 766 5950
imp 5951 83
all 5952
imp 5953 83
imp 5954 83
all 5955
imp 5956 83
imp 5957 5933
imp 5933 5957
imp 5959 83
imp 5958 5960
imp 5961 83
+ 336 2100
= 2836 5963
imp 5964 83
all 5965
imp 5966 83
imp 5967 83
all 5968
imp 5969 83
= 767 5
imp 5971 83
all 5972
imp 5973 83
imp 5970 5974
imp 5974 5970
imp 5976 83
imp 5975 5977
imp 5978 83
all 5979
spec 351 111 878
spec 5980 17 5981
spec 5962 1 5982
mp 5946 878 878
intro 5984
intro 5985
mp 5949 5983 5986
intro 5987
dne 5988
= 1 134
refl 25
law 5991
subst 5990 25 5 878 5992
subst 2652 5 25 5993 878
mp 5945 5989 5994
mp 2198 5937 5995
mp 191 5996 878
mp 5659 5929 5997
mp 5845 5877 5998
= 134 1
imp 6000 5855
spec 109 25 878
spec 6001 5 6002
mp 104 6003 878
mp 5841 5999 6004
intro 6005
imp 3265 4043
spec 188 17 878
spec 6007 5 6008
mp 3677 6009 878
= 3072 1
= 3072 112
refl 1390
law 6013
subst 6012 0 1 3551 6014
subst 6011 25 5 878 6015
= 1 3072
subst 6017 1390 17 3063 6014
subst 4016 1390 5 6016 6018
mp 37 6010 6019
intro 6020
mp 191 6006 6021
mp 5837 878 6022
intro 6023
gen 6024
mp 106 5831 6025
intro 6026
dne 6027
intro 6028
intro 6029
gen 6030
gen 6031
gen 6032
mp 362 5812 6033
intro 6034
imp 2205 2198
spec 274 17 878
spec 6036 1 6037
+ 336 304
+ 3072 306
= 6039 6040
imp 6041 83
all 6042
imp 6043 83
imp 6044 83
all 6045
imp 6046 83
+ 280 278
+ 1390 281
= 6048 6049
imp 6050 83
all 6051
imp 6052 83
imp 6053 83
all 6054
imp 6055 83
= 394 1999
imp 6057 83
all 6058
imp 6059 83
imp 6060 83
all 6061
imp 6062 83
imp 6056 6063
+ 276 765
+ 280 767
= 6065 6066
imp 6067 83
all 6068
imp 6069 83
imp 6070 83
all 6071
imp 6072 83
imp 6073 3717
all 6074
+ 276 2098
+ 280 2100
= 6076 6077
imp 6078 83
all 6079
imp 6080 83
imp 6081 83
all 6082
imp 6083 83
= 2614 2844
imp 6085 83
all 6086
imp 6087 83
imp 6088 83
all 6089
imp 6090 83
imp 6084 6091
all 6092
all 6093
spec 302 17 878
spec 6094 1 6095
spec 6075 0 6096
spec 6064 5 6097
+ 126 111
+ 6099 278
= 6100 395
imp 6101 83
all 6102
imp 6103 83
imp 6104 83
all 6105
imp 6106 83
= 1 1390
refl 1388
law 6109
subst 6108 1388 5 1394 6110
refl 8
law 6112
spec 5691 8 5702
mp 344 6114 878
subst 5690 8 8 6113 6115
subst 6107 5 1388 6111 6116
mp 6047 6098 6117
mp 1863 6038 6118
intro 6119
mp 345 878 6120
= 6039 316
imp 6122 83
all 6123
imp 6124 83
imp 6125 83
all 6126
imp 6127 83
+ 6099 281
= 1875 6129
imp 6130 83
all 6131
imp 6132 83
imp 6133 83
all 6134
imp 6135 83
imp 6107 6136
spec 5700 8 5701
spec 6137 5 6138
+ 126 0
+ 6140 281
= 1875 6141
imp 6142 83
all 6143
imp 6144 83
imp 6145 83
all 6146
imp 6147 83
imp 6063 6056
imp 3717 6073
all 6150
imp 6091 6084
all 6152
all 6153
spec 331 17 878
spec 6154 1 6155
spec 6151 0 6156
spec 6149 5 6157
spec 2206 1 2207
mp 253 6159 878
mp 1863 6158 6160
subst 6148 8 8 6113 6161
subst 6107 1388 5 1394 6162
mp 6128 6139 6163
intro 6164
mp 346 6121 6165
intro 6166
gen 6167
gen 6168
gen 6169
mp 352 6035 6170
intro 6171
= 305 1856
imp 6173 83
all 6174
imp 6175 83
imp 6176 83
all 6177
imp 6178 83
+ 17 3835
= 6180 265
imp 6181 83
all 6182
imp 6183 83
spec 6177 0 878
= 3123 3317
spec 6182 1 878
= 6180 1
= 147 1
+ 0 147
= 1 6190
= 6190 1
+ 0 1509
spec 3 1509 878
= 6190 2
refl 3317
law 6196
subst 6195 70 1509 3904 6197
subst 6192 6193 1509 6194 6198
subst 6191 3317 1509 6199 6197
subst 6189 1509 3317 6200 3904
= 1 147
refl 70
law 6203
subst 6202 70 5 878 6204
subst 542 70 3317 6201 6205
= 6180 25
refl 3123
law 6208
subst 6207 2290 0 3841 6209
subst 6188 1388 5 1394 6210
subst 6188 5 3317 6206 6211
mp 6186 6187 6212
intro 6213
mp 6184 6185 6214
intro 6215
mp 6179 878 6216
intro 6217
gen 6218
mp 229 878 6219
intro 6220
dne 6221
intro 6222
gen 6223
gen 6224
mp 335 6172 6225
intro 6226
+ 111 277
+ 6228 765
+ 5832 767
= 6229 6230
imp 6231 83
all 6232
imp 6233 83
imp 6234 83
all 6235
imp 6236 83
+ 126 764
+ 6238 2098
+ 5846 2100
= 6239 6240
imp 6241 83
all 6242
imp 6243 83
imp 6244 83
all 6245
imp 6246 83
* 764 17
+ 6228 6248
= 6249 6230
imp 6250 83
all 6251
imp 6252 83
spec 6245 5 878
spec 6251 1 878
= 6249 1
+ 17 290
+ 277 6248
+ 111 6258
= 6259 1
+ 17 291
+ 111 2780
= 6262 1
+ 4364 280
+ 5832 765
= 1 6265
= 6265 1
+ 280 4364
* 5 764
+ 5832 6269
= 6270 1
+ 4364 111
+ 17 6272
+ 6269 1
+ 111 6274
+ 6269 112
= 6275 6276
+ 126 8
+ 5 127
= 6278 6279
all 6280
spec 34 17 878
spec 6281 4364 6282
spec 6277 111 6283
+ 111 4364
+ 17 6285
+ 126 6269
+ 111 6287
= 6288 112
spec 5576 4364 5577
refl 6286
law 6291
subst 6289 6285 6272 6290 6292
+ 111 127
= 5833 6294
= 3187 6278
all 6296
spec 23 17 878
spec 6297 111 6298
spec 6295 4364 6299
subst 6271 6286 6273 6293 6300
subst 6271 6273 6264 6284 6301
= 6265 5833
* 1 764
= 767 6304
spec 66 277 878
spec 6305 1 6306
refl 282
law 6308
subst 6303 281 4364 6307 6309
subst 6267 6268 6264 6302 6310
subst 6266 282 6264 6311 6309
= 6262 112
= 2780 1
= 2780 127
refl 291
law 6316
subst 6315 281 4364 6307 6317
subst 6314 6285 6272 6290 6318
refl 6261
law 6320
subst 6313 291 6272 6319 6321
subst 6263 6273 6264 6284 6322
subst 6263 6264 282 6312 6323
= 6259 112
refl 6257
law 6326
subst 6325 290 291 878 6327
subst 6260 6261 282 6324 6328
* 5 277
+ 6330 276
= 1 6259
+ 6330 126
+ 17 6333
* 17 764
+ 6335 1
+ 111 6336
+ 6335 112
= 6337 6338
spec 6281 6330 6282
spec 6339 126 6340
= 6258 1
+ 126 6330
spec 5229 6330 5230
= 6258 4160
spec 6305 5 6306
refl 290
law 6347
subst 6345 278 6330 6346 6348
subst 6342 6343 6333 6344 6349
subst 6325 290 6333 6350 6327
subst 6260 6334 6331 6341 6351
subst 6332 6257 6331 6352 6327
+ 276 6330
+ 6228 6335
= 6355 1
+ 17 6343
+ 277 6335
+ 111 6358
= 6359 112
refl 6357
law 6361
subst 6360 6343 6333 6344 6362
+ 6228 1
+ 111 4160
= 6364 6365
spec 6297 126 6298
spec 6366 6330 6367
subst 6356 6357 6334 6363 6368
subst 6356 6334 6331 6341 6369
= 6249 6364
refl 279
law 6372
subst 6371 278 6330 6346 6373
subst 6256 6354 6331 6370 6374
subst 6256 6331 6257 6353 6375
subst 6256 6257 282 6329 6376
mp 283 6255 6377
intro 6378
mp 6253 6254 6379
intro 6380
mp 6247 878 6381
intro 6382
gen 6383
mp 294 878 6384
intro 6385
dne 6386
mp 6237 878 6387
intro 6388
gen 6389
mp 297 878 6390
intro 6391
dne 6392
intro 6393
gen 6394
gen 6395
gen 6396
gen 6397
mp 332 6227 6398
intro 6399
= 394 5683
imp 6401 83
all 6402
imp 6403 83
imp 6404 83
all 6405
imp 6406 83
= 2780 2653
imp 6408 83
all 6409
imp 6410 83
imp 6411 83
all 6412
imp 6413 83
spec 6412 1 878
= 307 305
spec 6402 5 878
+ 126 2346
= 1 6418
refl 305
law 6420
subst 6419 305 307 878 6421
mp 6416 6417 6422
intro 6423
mp 6404 6415 6424
intro 6425
mp 6414 878 6426
intro 6427
gen 6428
mp 310 878 6429
intro 6430
dne 6431
mp 6407 878 6432
intro 6433
gen 6434
mp 313 878 6435
intro 6436
dne 6437
intro 6438
gen 6439
gen 6440
gen 6441
mp 327 6400 6442
intro 6443
= 6258 768
imp 6445 83
all 6446
imp 6447 83
spec 2793 5 878
spec 6446 1 878
= 6257 6261
+ 1 6258
+ 1 2780
= 6452 6453
= 6258 2780
imp 6454 6455
+ 1 5188
= 6457 13
= 5188 5
imp 6458 6459
all 6460
spec 46 290 878
spec 6461 291 6462
spec 6456 17 6463
= 1 6262
subst 6465 6261 6264 6323 6321
subst 6267 6264 6261 6466 6311
subst 6256 282 6261 6467 878
= 1 6249
subst 6469 279 6331 6375 6373
subst 6260 6331 279 6470 6352
subst 6260 279 6261 6468 6471
mp 6451 6464 6472
mp 292 6450 6473
intro 6474
mp 6448 6449 6475
intro 6476
mp 2795 878 6477
intro 6478
gen 6479
mp 285 878 6480
intro 6481
dne 6482
mp 775 878 6483
intro 6484
gen 6485
mp 288 878 6486
intro 6487
dne 6488
intro 6489
gen 6490
gen 6491
gen 6492
gen 6493
mp 303 6444 6494
intro 6495
= 306 111
imp 6497 83
all 6498
imp 6499 83
+ 111 145
= 306 6501
imp 6502 83
all 6503
imp 6504 83
= 306 145
imp 6506 83
all 6507
imp 6508 83
= 281 3186
imp 6510 83
all 6511
imp 6512 83
= 281 126
imp 6514 83
all 6515
imp 6516 83
imp 6513 6517
imp 5933 6518
= 767 18
imp 6520 83
all 6521
imp 6522 83
= 767 17
imp 6524 83
all 6525
imp 6526 83
imp 6523 6527
imp 5974 6528
all 6529
spec 262 111 878
spec 6530 17 6531
spec 6519 147 6532
= 147 147
spec 6507 5 878
refl 147
law 6536
mp 6534 6535 6537
intro 6538
mp 6509 6533 6539
= 241 264
spec 6503 1 878
= 304 1
= 1 6501
refl 264
law 6545
subst 6544 264 265 878 6546
+ 0 304
= 1 6548
= 6548 1
+ 0 3901
spec 3 3901 878
= 6548 2
* 1 126
= 306 6554
spec 66 111 878
spec 6555 1 6556
refl 265
law 6558
subst 6553 241 3901 6557 6559
subst 6550 6551 3901 6552 6560
subst 6549 265 3901 6561 6559
subst 6543 3901 265 6562 6557
subst 6543 265 264 6547 6563
mp 6541 6542 6564
intro 6565
mp 6505 6540 6566
mp 6500 878 6567
intro 6568
gen 6569
mp 268 878 6570
intro 6571
dne 6572
mp 245 878 6573
intro 6574
gen 6575
mp 271 878 6576
intro 6577
dne 6578
intro 6579
gen 6580
gen 6581
mp 275 6496 6582
intro 6583
= 241 5712
imp 6585 83
all 6586
imp 6587 83
= 306 17
imp 6589 83
all 6590
imp 6591 83
= 306 18
imp 6593 83
all 6594
imp 6595 83
imp 6596 2198
imp 6592 6597
= 281 17
imp 6599 83
all 6600
imp 6601 83
= 281 18
imp 6603 83
all 6604
imp 6605 83
imp 6606 5933
imp 6602 6607
all 6608
spec 257 17 878
spec 6609 1 6610
spec 6598 5 6611
mp 253 6612 878
spec 1382 1 1383
subst 2198 8 13 6614 878
mp 6588 6613 6615
intro 6616
intro 6617
gen 6618
gen 6619
gen 6620
mp 263 6584 6621
intro 6622
= 306 336
imp 6624 83
all 6625
= 281 111
imp 6627 83
all 6628
imp 6629 83
+ 6099 1
= 6631 126
imp 6632 83
all 6633
imp 6634 83
spec 86 126 878
subst 5974 0 17 3597 6636
intro 6637
= 112 0
imp 6639 83
all 6640
imp 6641 83
spec 239 17 878
+ 0 126
= 5833 6644
imp 6645 83
all 6646
imp 6647 83
+ 0 5
= 3187 6649
imp 6650 83
all 6651
imp 6652 83
= 127 0
imp 6654 83
all 6655
imp 6656 83
imp 6653 6657
+ 5902 1
= 6659 18
imp 6660 83
all 6661
imp 6662 83
= 4160 17
imp 6664 83
all 6665
imp 6666 83
imp 6663 6667
all 6668
spec 165 17 878
spec 6669 0 6670
spec 6658 111 6671
= 6631 6644
imp 6673 83
all 6674
imp 6675 83
= 5833 6099
imp 6677 83
all 6678
imp 6679 83
+ 277 126
= 5847 6681
imp 6682 83
all 6683
imp 6684 83
+ 6681 1
= 6686 5
imp 6687 83
all 6688
imp 6689 83
imp 6690 5859
imp 6685 6691
+ 0 111
spec 5874 336 5875
spec 6692 6693 6694
= 280 336
= 5832 1
imp 6697 5859
spec 109 280 878
spec 6698 336 6699
= 1 6099
spec 5576 17 5577
refl 336
law 6703
subst 6701 336 280 6702 6704
mp 6696 6700 6705
mp 6680 6695 6706
= 127 6644
imp 6708 83
all 6709
imp 6710 83
= 6686 277
imp 6712 83
all 6713
imp 6714 83
imp 5889 6690
imp 6715 6716
+ 764 277
+ 6718 1
= 6719 17
imp 6720 83
all 6721
imp 6722 83
= 6719 5
imp 6724 83
all 6725
imp 6726 83
imp 107 6727
imp 6723 6728
all 6729
spec 124 336 878
spec 6730 111 6731
spec 6717 6693 6732
mp 6635 6733 878
= 111 6693
imp 2357 5889
spec 109 111 878
spec 6736 6693 6737
= 1 6644
spec 3 111 878
refl 6693
law 6741
subst 6739 6693 111 6740 6742
mp 6735 6738 6743
mp 6711 6734 6744
mp 6676 6707 6745
mp 6648 6672 6746
mp 6642 6643 6747
mp 456 6638 6748
intro 6749
= 2352 126
imp 6751 83
all 6752
imp 6753 83
= 6631 278
imp 6755 83
all 6756
imp 6757 83
= 6686 6248
imp 6759 83
all 6760
imp 6761 83
+ 6248 1
= 6763 5
imp 6764 83
all 6765
imp 6766 83
imp 6767 6690
imp 6762 6768
spec 6730 306 6731
spec 6769 111 6770
= 336 306
= 6099 1
imp 6773 6690
spec 109 336 878
spec 6774 306 6775
= 1 278
refl 306
law 6778
subst 6777 306 336 878 6779
mp 6772 6776 6780
mp 6758 6771 6781
= 3861 126
imp 6783 83
all 6784
imp 6785 83
= 2352 2346
imp 6787 83
all 6788
imp 6789 83
= 6763 2369
imp 6791 83
all 6792
imp 6793 83
+ 2369 1
= 6795 5
imp 6796 83
all 6797
imp 6798 83
imp 6799 6767
imp 6794 6800
+ 5187 1
= 6802 17
imp 6803 83
all 6804
imp 6805 83
= 6802 5
imp 6807 83
all 6808
imp 6809 83
imp 107 6810
imp 6806 6811
all 6812
spec 124 306 878
spec 6813 304 6814
spec 6801 111 6815
= 4165 764
imp 6817 83
all 6818
imp 6819 83
= 6763 765
imp 6821 83
all 6822
imp 6823 83
imp 107 6824
imp 6820 6825
= 5486 2039
imp 6827 83
all 6828
imp 6829 83
+ 5195 1
= 6831 2098
imp 6832 83
all 6833
imp 6834 83
imp 107 6835
imp 6830 6836
all 6837
= 5541 111
imp 6839 83
all 6840
imp 6841 83
+ 5192 1
= 6843 147
imp 6844 83
all 6845
imp 6846 83
imp 107 6847
imp 6842 6848
all 6849
all 6850
spec 156 126 878
spec 6851 126 6852
spec 6838 1 6853
spec 6826 5 6854
spec 91 126 878
mp 5899 6855 6856
mp 203 6857 5798
mp 6790 6816 6858
= 304 111
= 2346 1
imp 6861 6799
spec 109 304 878
spec 6862 111 6863
mp 6860 6864 878
mp 6786 6859 6865
mp 6754 6782 6866
mp 6635 6750 6867
mp 6630 878 6868
intro 6869
= 767 126
imp 6871 83
all 6872
imp 6873 83
spec 6872 1 878
= 5683 6099
+ 1 765
= 6877 4293
= 765 126
imp 6878 6879
+ 1 5195
= 6881 13
= 5195 5
imp 6882 6883
all 6884
spec 46 281 878
spec 6885 111 6886
spec 6880 126 6887
= 766 1
+ 2346 281
+ 2369 765
= 6891 1
* 277 25
* 764 134
= 6894 1
= 6894 767
refl 6893
law 6897
subst 6896 25 5 878 6898
subst 6895 278 6099 878 6899
= 1 6894
* 764 112
+ 2369 767
= 6902 6903
* 2039 8
+ 2098 2100
= 6905 6906
all 6907
spec 74 277 878
spec 6908 17 6909
spec 6904 1 6910
subst 6901 6893 6890 6911 6898
subst 6892 6893 6099 6900 6912
= 766 6877
= 1 2369
refl 2346
law 6916
subst 6915 2346 126 878 6917
refl 5683
law 6919
subst 6914 126 2346 6918 6920
subst 6889 6890 6099 6913 6921
mp 6876 6888 6922
mp 6627 6875 6923
intro 6924
mp 6874 878 6925
intro 6926
gen 6927
mp 106 878 6928
intro 6929
dne 6930
mp 6630 878 6931
intro 6932
mp 199 6870 6933
intro 6934
dne 6935
mp 6630 878 6936
intro 6937
gen 6938
mp 6626 878 6939
intro 6940
dne 6941
mp 6592 878 6942
intro 6943
gen 6944
mp 244 878 6945
intro 6946
dne 6947
intro 6948
intro 6949
gen 6950
gen 6951
gen 6952
mp 258 6623 6953
intro 6954
spec 212 0 3147
mp 238 6956 878
mp 96 6957 3168
intro 6958
gen 6959
mp 240 6955 6960
intro 6961
= 3792 17
imp 6963 83
all 6964
imp 6965 83
= 112 147
imp 6967 83
all 6968
imp 6969 83
= 127 145
imp 6971 83
all 6972
imp 6973 83
= 146 5
imp 6975 83
all 6976
imp 6977 83
imp 6978 5659
imp 6974 6979
imp 107 5889
imp 6667 6981
all 6982
spec 124 17 878
spec 6983 70 6984
spec 6980 5 6985
= 127 304
imp 6987 83
all 6988
imp 6989 83
imp 219 6990
spec 225 17 878
spec 6991 1 6992
mp 219 6993 3173
mp 6970 6986 6994
imp 6189 6978
spec 109 70 878
spec 6996 5 6997
mp 227 6998 878
mp 6966 6995 6999
intro 7000
= 147 241
subst 7002 1 0 878 6204
subst 6189 2290 0 3841 7003
subst 542 70 0 7004 6205
mp 457 878 7005
intro 7006
mp 191 7001 7007
mp 116 878 7008
intro 7009
gen 7010
mp 229 878 7011
intro 7012
dne 7013
intro 7014
intro 7015
gen 7016
gen 7017
mp 234 6962 7018
intro 7019
* 17 51
+ 7021 1
= 7022 69
imp 7023 83
all 7024
imp 7025 83
= 25 7021
imp 7027 83
all 7028
imp 7029 83
* 111 51
= 112 7031
imp 7032 83
all 7033
imp 7034 83
+ 7031 1
= 7036 5
imp 7037 83
all 7038
imp 7039 83
imp 7040 120
imp 7035 7041
* 5 51
spec 5825 7043 5826
spec 7042 59 7044
= 5 7043
spec 5800 7043 5801
= 1 7021
spec 53 5 878
refl 7043
law 7050
subst 7048 7043 5 7049 7051
mp 7046 7047 7052
mp 7030 7045 7053
= 25 17
imp 7055 83
all 7056
imp 7057 83
= 7036 147
imp 7059 83
all 7060
imp 7061 83
imp 219 7062
imp 5881 7063
= 146 304
imp 7065 83
all 7066
imp 7067 83
imp 107 7068
imp 5885 7069
all 7070
= 3861 147
imp 7072 83
all 7073
imp 7074 83
imp 107 7075
imp 4164 7076
all 7077
all 7078
spec 156 5 878
spec 7079 5 7080
spec 7071 51 7081
spec 7064 1 7082
spec 91 5 878
mp 7058 7083 7084
mp 219 7085 878
mp 7026 7054 7086
intro 7087
gen 7088
gen 7089
mp 226 7020 7090
intro 7091
spec 3268 1 3269
spec 5714 5 7093
imp 543 1567
imp 120 7095
spec 209 5 878
spec 7096 1 7097
mp 107 7098 878
mp 186 7099 878
mp 185 7094 7100
mp 203 7101 878
mp 5739 5740 7102
intro 7103
dne 7104
intro 7105
intro 7106
gen 7107
gen 7108
mp 214 7092 7109
intro 7110
mp 191 5144 878
= 500 111
imp 7113 83
all 7114
imp 7115 83
spec 7114 1 878
+ 499 5
= 7118 1
= 1 132
refl 134
law 7121
subst 7120 134 17 878 7122
subst 554 17 134 7123 3596
= 7118 127
+ 51 5283
+ 111 192
+ 126 6
= 1 7128
= 7128 1
+ 111 215
+ 126 1280
= 7132 1
+ 51 112
+ 51 3186
= 7135 215
spec 5576 1 5577
refl 7134
law 7138
subst 7136 112 5283 7137 7139
+ 126 215
+ 51 127
= 7141 7142
+ 277 8
+ 5 4160
= 7144 7145
all 7146
spec 34 111 878
spec 7147 51 7148
spec 7143 1 7149
subst 7133 7134 7126 7140 7150
= 7128 127
refl 7127
law 7153
subst 7152 192 215 3296 7154
subst 7130 7131 7126 7151 7155
subst 7129 7127 7126 7156 7154
+ 51 111
+ 7158 1
+ 51 126
+ 7160 5
= 7161 1
+ 7160 1
= 7163 7142
spec 1311 111 1312
spec 7164 1 7165
subst 7162 7134 7126 7140 7166
= 7118 13
= 499 1
spec 5576 51 5577
= 1 3221
= 3221 1
s 3072
s 6140
= 7174 192
refl 7173
law 7176
subst 7175 3072 111 3074 7177
addS 111 0
law 7179
subst 7172 7173 423 7178 7180
refl 3209
law 7182
subst 7171 3209 423 7181 7183
subst 7169 3209 7158 7170 7184
refl 521
law 7186
subst 7168 423 7158 7185 7187
subst 7119 7159 7126 7167 7188
subst 7119 7126 7127 7157 7189
subst 7125 192 5 4822 7190
subst 7119 134 17 7124 7191
mp 3674 7117 7192
intro 7193
mp 7116 878 7194
intro 7195
gen 7196
mp 195 7112 7197
intro 7198
dne 7199
mp 3677 878 7200
intro 7201
= 111 112
subst 7203 0 1 3551 6018
subst 4016 25 5 878 7204
mp 37 878 7205
intro 7206
dne 7207
mp 3677 878 7208
intro 7209
mp 191 7202 7210
intro 7211
dne 7212
mp 3677 878 7213
intro 7214
gen 7215
mp 106 878 7216
intro 7217
dne 7218
intro 7219
intro 7220
gen 7221
gen 7222
mp 210 7111 7223
intro 7224
imp 185 83
= 8 167
imp 7227 83
all 7228
imp 7229 83
imp 7226 7230
all 7231
imp 205 7232
all 7233
imp 96 83
imp 7235 238
all 7236
ind 205
mp 96 878 3168
intro 7239
dne 7240
intro 7241
gen 7242
mp 7237 7238 7243
= 25 423
imp 7245 83
all 7246
imp 7247 83
= 8 499
imp 7249 83
all 7250
imp 7251 83
spec 174 1 878
spec 173 17 7253
imp 5659 83
imp 7255 4186
spec 7256 1 878
imp 5659 4143
spec 174 17 878
spec 7258 1 7259
mp 120 7260 878
subst 3265 192 5 4822 7261
mp 3677 878 7262
intro 7263
mp 5775 7257 7264
mp 5628 7254 7265
subst 7252 192 5 4822 7266
mp 7248 878 7267
intro 7268
gen 7269
mp 195 7112 7270
intro 7271
dne 7272
mp 7230 878 7273
intro 7274
= 8 423
imp 7276 83
all 7277
imp 7278 83
spec 96 6 878
subst 7279 0 1 3551 7280
mp 7230 878 7281
intro 7282
mp 191 7275 7283
intro 7284
dne 7285
intro 7286
gen 7287
intro 7288
gen 7289
mp 7234 7244 7290
mp 206 7225 7291
intro 7292
= 192 0
imp 7294 83
= 6 192
imp 7296 83
all 7297
imp 7298 83
imp 7295 7299
imp 197 7300
all 7301
imp 2227 83
= 0 192
imp 7304 83
all 7305
imp 7306 83
imp 7303 7307
ind 197
mp 2227 878 2282
intro 7310
dne 7311
intro 7312
mp 7308 7309 7313
= 192 192
spec 7297 1 878
refl 192
law 7317
mp 7315 7316 7318
intro 7319
intro 7320
intro 7321
gen 7322
mp 7302 7314 7323
mp 198 7293 7324
intro 7325
mp 185 7094 878
spec 109 1 878
spec 108 5 7328
mp 663 7329 3043
mp 203 7327 7330
mp 5739 5740 7331
intro 7332
intro 7333
gen 7334
gen 7335
mp 189 7326 7336
intro 7337
nz 1
law 7339
+ 5 192
= 7341 1388
+ 1 6
= 7343 2296
= 6 0
imp 7344 7345
+ 1 167
= 7347 13
= 167 5
imp 7348 7349
all 7350
spec 46 192 878
spec 7351 0 7352
spec 7346 5 7353
+ 17 6
= 7355 1
+ 167 5
= 7357 1
subst 7358 5 1388 6111 878
+ 51 13
= 1 7357
+ 1282 5
= 7362 1
+ 51 18
= 7364 215
refl 1309
law 7366
subst 7365 8 13 6614 7367
spec 1307 1 1313
subst 7363 1309 7360 7368 7369
= 7357 13
refl 7
law 7372
subst 7371 6 1280 1404 7373
subst 7358 1308 7360 7370 7374
subst 7361 7 7360 7375 7373
+ 5 215
+ 17 1280
= 7378 1
spec 1295 1 1301
subst 7379 1309 7360 7368 7380
= 7355 25
refl 7341
law 7383
subst 7382 192 215 3296 7384
subst 7356 7377 7360 7381 7385
subst 7356 7360 7 7376 7386
subst 7356 7 1388 7359 7387
mp 7342 7354 7388
mp 7294 7340 7389
mp 83 878 7390
intro 7391
gen 7392
mp 178 878 7393
intro 7394
dne 7395
intro 7396
gen 7397
mp 181 7338 7398
intro 7399
spec 3253 1 878
+ 423 5
= 7402 192
subst 581 5 25 5993 1145
= 7402 1
+ 51 42
s 25
s 134
= 1 7408
= 7408 1
+ 42 51
+ 370 51
= 7412 1
+ 1 1282
= 7377 1309
spec 34 1 878
spec 33 51 7416
spec 7415 17 7417
+ 1 1385
+ 5 3209
= 7420 8
spec 5284 51 5285
refl 7419
law 7423
subst 7421 1385 1282 7422 7424
= 5741 1297
spec 23 1 878
spec 22 17 7427
spec 7426 51 7428
subst 7413 7419 7414 7425 7429
subst 7413 7414 7406 7418 7430
s 42
= 1 7412
+ 42 0
s 7434
+ 370 0
s 7436
= 7437 192
add0 42
law 7439
refl 7435
law 7441
subst 7438 7434 42 7440 7442
addS 42 0
law 7444
subst 7413 7435 7432 7443 7445
refl 7411
law 7447
subst 7433 7411 7432 7446 7448
= 7408 192
refl 7407
law 7451
subst 7450 25 42 5286 7452
subst 7410 7432 7411 7449 7453
subst 7410 7411 7406 7431 7454
subst 7409 7407 7406 7455 7452
+ 7158 5
= 7457 1
+ 51 134
= 7459 215
refl 1294
law 7461
subst 7460 25 42 5286 7462
= 7159 7134
spec 1311 17 1312
spec 7464 1 7465
subst 7458 1294 7406 7463 7466
= 7402 13
= 423 1
= 1 3209
= 3209 1
= 7173 192
refl 1391
law 7473
subst 7472 1390 17 3063 7474
addS 17 0
law 7476
subst 7471 1391 167 7475 7477
refl 1385
law 7479
subst 7470 1385 167 7478 7480
subst 7469 1385 1282 7422 7481
refl 168
law 7483
subst 7468 167 1282 7482 7484
subst 7405 1306 7406 7467 7485
subst 7405 7406 7407 7456 7486
subst 7403 25 5 7404 7487
mp 169 7401 7488
intro 7489
mp 3255 878 7490
intro 7491
gen 7492
mp 106 878 7493
intro 7494
dne 7495
intro 7496
gen 7497
gen 7498
mp 175 7400 7499
intro 7500
spec 129 1 878
+ 112 5
= 7503 18
= 3187 112
= 3186 111
imp 7505 7506
= 5901 8
= 5900 5
imp 7508 7509
all 7510
spec 40 112 878
spec 7511 17 7512
spec 7507 5 7513
+ 3186 17
= 7515 1
+ 1 370
+ 132 5
= 1 7518
= 7518 1
+ 276 5
= 7521 1
+ 5 5283
spec 1299 1 1300
spec 32 111 7524
+ 17 3186
= 7526 25
refl 1297
law 7528
subst 7527 112 5283 7137 7529
+ 17 127
= 5750 7531
spec 1453 111 1454
spec 7532 1 7533
subst 7522 1297 7523 7530 7534
subst 7522 7523 7517 7525 7535
= 7518 13
refl 158
law 7538
subst 7537 134 370 5578 7539
subst 7520 5741 7517 7536 7540
subst 7519 158 7517 7541 7539
+ 5283 5
+ 5633 17
= 7544 1
+ 1 134
+ 5 132
= 7547 8
refl 7546
law 7549
subst 7548 134 370 5578 7550
+ 5633 1
= 7552 6279
spec 22 111 7427
spec 7553 5 7554
subst 7545 7546 7517 7551 7555
= 7515 42
refl 7503
law 7558
subst 7557 112 5283 7137 7559
subst 7516 7543 7517 7556 7560
subst 7516 7517 158 7542 7561
subst 7516 158 18 878 7562
mp 7504 7514 7563
mp 113 7502 7564
intro 7565
mp 131 878 7566
intro 7567
gen 7568
mp 161 878 7569
intro 7570
dne 7571
intro 7572
gen 7573
gen 7574
gen 7575
mp 166 7501 7576
intro 7577
* 277 111
+ 7579 1
= 7580 145
imp 7581 83
all 7582
imp 7583 83
* 764 126
+ 7585 1
= 7586 7579
imp 7587 83
all 7588
imp 7589 83
* 5 111
+ 7591 306
+ 7579 7592
= 7593 145
spec 7588 7592 878
* 17 126
+ 7596 64
+ 7585 7597
= 7598 3901
= 1 5914
refl 5902
law 7601
subst 7600 5902 126 878 7602
subst 1069 126 5902 7603 4307
* 5914 5
+ 7596 7605
+ 7585 7606
* 5914 1
= 7607 7608
= 1 3186
refl 112
law 7611
subst 7610 112 17 878 7612
subst 554 17 112 7613 3596
= 7607 1
* 111 277
+ 7591 7616
+ 4364 7617
+ 64 7618
* 5902 112
* 5914 3186
= 1 7621
= 7621 1
* 5640 5283
+ 17 764
* 7625 5633
= 7626 1
+ 64 7591
+ 4364 7616
+ 7628 7629
* 5 17
+ 7631 7596
* 126 764
+ 6269 7633
+ 7632 7634
= 7635 1
+ 7591 7629
+ 64 7637
+ 7596 7634
+ 7631 7639
+ 7631 1
= 7640 7641
+ 7596 6274
+ 7596 1
+ 6269 7644
= 7643 7645
+ 7616 8
+ 7616 1
+ 5 7648
= 7647 7649
all 7650
spec 34 7591 878
spec 7651 4364 7652
spec 7646 7616 7653
refl 7638
law 7655
subst 7642 7637 7618 7654 7656
+ 7632 1
+ 7631 7644
= 7658 7659
* 17 111
+ 7661 5
+ 7662 1
+ 7661 8
= 7663 7664
all 7665
spec 23 64 878
spec 7666 7591 7667
spec 7660 7629 7668
subst 7636 7638 7619 7657 7669
* 5 5283
* 277 5283
+ 7671 7672
* 17 5633
* 764 5633
+ 7674 7675
= 7676 1
+ 7628 7672
+ 7632 7675
= 7679 7658
= 7675 1
+ 281 7579
+ 765 7585
= 7683 1
+ 4364 7579
+ 6269 7585
= 7686 6274
spec 6305 111 6306
refl 7685
law 7689
subst 7687 7579 7616 7688 7690
+ 1 7585
= 7683 7692
refl 7682
law 7694
subst 7693 281 4364 6307 7695
subst 7684 7685 7629 7691 7696
* 764 8
+ 765 767
= 7698 7699
spec 6908 1 6909
spec 7700 111 7701
subst 7681 7682 7629 7697 7702
refl 7678
law 7704
subst 7680 7672 7629 7703 7705
+ 1 7675
= 7676 7707
= 7674 1
+ 59 7591
+ 69 7596
+ 1 7596
= 7711 7712
= 70 1509
spec 66 5 878
spec 7714 1 7715
refl 7710
law 7717
subst 7713 59 64 7716 7718
* 111 8
+ 147 241
= 7720 7721
all 7722
spec 74 5 878
spec 7723 1 7724
spec 72 111 7725
subst 7709 7710 7628 7719 7726
refl 7673
law 7728
subst 7708 7671 7628 7727 7729
subst 7677 7678 7630 7706 7730
* 7625 1
+ 70 767
= 7732 7733
* 134 1
+ 241 59
= 7735 7736
all 7737
spec 80 5 878
spec 7738 277 7739
spec 7734 5283 7740
subst 7627 7673 7630 7731 7741
subst 7627 7630 7619 7670 7742
* 5640 112
* 7625 3186
= 7745 7732
refl 7744
law 7747
subst 7746 112 5283 7137 7748
* 1 3186
= 7621 7750
spec 5356 5 5357
refl 7620
law 7753
subst 7751 5902 5640 7752 7754
subst 7623 7744 7624 7749 7755
subst 7623 7624 7619 7743 7756
subst 7622 7620 7619 7757 7754
+ 4364 7591
+ 64 7759
+ 7616 7760
+ 6269 7596
+ 7631 7762
+ 7633 7763
= 7764 1
+ 7616 7759
+ 64 7766
+ 7633 7762
+ 7631 7768
= 7769 7641
= 7768 1
+ 7616 7591
+ 4364 7772
+ 7633 7596
+ 6269 7774
= 7775 6274
+ 7633 1
+ 1 7633
= 7777 7778
spec 15 7616 878
spec 7779 7591 7780
refl 7773
law 7782
subst 7776 7772 7617 7781 7783
+ 7633 6274
+ 6269 7777
= 7785 7786
* 277 2039
+ 7788 8
+ 7788 1
+ 5 7790
= 7789 7791
all 7792
spec 34 7616 878
spec 7793 4364 7794
spec 7787 7591 7795
subst 7771 7773 7618 7784 7796
refl 7767
law 7798
subst 7770 7766 7618 7797 7799
+ 7633 7641
+ 7631 7777
= 7801 7802
spec 7793 64 7794
spec 7803 7759 7804
subst 7765 7767 7619 7800 7805
* 5902 1
+ 7591 7807
+ 7616 7808
+ 7633 7606
= 7810 7777
= 7606 1
+ 64 4364
+ 7591 7813
+ 7631 6269
+ 7596 7815
= 7816 1
+ 7591 4364
+ 64 7818
+ 7596 6269
+ 7631 7820
= 7821 7641
= 7644 7712
spec 15 7591 878
spec 7823 4364 7824
refl 7819
law 7826
subst 7822 7818 7759 7825 7827
+ 7596 7641
= 7829 7659
spec 7651 64 7652
spec 7830 4364 7831
subst 7817 7819 7760 7828 7832
= 7606 7644
= 7605 1
* 5640 1
* 7625 5
= 7837 1
+ 59 281
+ 69 765
= 7840 1
+ 64 281
+ 7631 765
= 7843 7641
refl 7842
law 7845
subst 7844 281 4364 6307 7846
= 7840 6877
refl 7839
law 7849
subst 7848 59 64 7716 7850
subst 7841 7842 7813 7847 7851
spec 7734 1 7740
subst 7838 7839 7813 7852 7853
= 7605 64
refl 7807
law 7856
subst 7855 5902 5640 7752 7857
subst 7835 7836 7813 7854 7858
refl 7808
law 7860
subst 7834 7807 7813 7859 7861
subst 7812 7814 7760 7833 7862
refl 7809
law 7864
subst 7811 7808 7760 7863 7865
+ 1 7606
= 7607 7867
+ 7579 7808
refl 7869
law 7870
subst 7868 7579 7616 7688 7871
subst 7615 7809 7761 7866 7872
subst 7615 7761 7619 7806 7873
subst 7615 7619 7620 7758 7874
subst 7609 112 17 7614 7875
subst 7599 5902 126 7604 7876
mp 7594 7595 7877
intro 7878
mp 7590 878 7879
intro 7880
gen 7881
mp 115 878 7882
intro 7883
dne 7884
mp 7584 878 7885
intro 7886
gen 7887
mp 130 878 7888
intro 7889
dne 7890
intro 7891
intro 7892
gen 7893
gen 7894
gen 7895
gen 7896
mp 157 7578 7897
intro 7898
+ 277 111
+ 7900 1
= 7901 132
imp 7902 83
all 7903
imp 7904 83
+ 764 126
+ 7906 1
= 7907 7900
imp 7908 83
all 7909
imp 7910 83
+ 7900 8
= 7912 132
spec 7909 8 878
+ 7906 18
= 7915 5283
= 7915 5915
= 7915 1
+ 5 6228
+ 1 7919
+ 5902 112
+ 5914 3186
= 1 7922
= 7922 1
+ 5640 5283
+ 7625 5633
= 7926 1
+ 1 6228
+ 5 7928
spec 32 6228 7524
+ 277 5283
+ 5 7931
+ 764 5633
+ 17 7933
= 7934 25
= 7933 1
+ 1 7900
+ 5 7906
= 7938 8
spec 5356 111 5357
refl 7937
law 7941
subst 7939 7900 6228 7940 7942
+ 2039 8
+ 5 5486
= 7944 7945
all 7946
spec 34 277 878
spec 7947 1 7948
spec 5240 111 7949
subst 7936 7937 7928 7943 7950
refl 7932
law 7952
subst 7935 7931 7928 7951 7953
+ 7625 1
+ 17 4165
= 7955 7956
spec 1453 277 1454
spec 7957 5283 7958
subst 7927 7932 7929 7954 7959
subst 7927 7929 7920 7930 7960
+ 5640 112
+ 7625 3186
= 7963 7955
refl 7962
law 7965
subst 7964 112 5283 7137 7966
+ 1 3186
= 7922 7968
refl 7921
law 7970
subst 7969 5902 5640 7752 7971
subst 7924 7962 7925 7967 7972
subst 7924 7925 7920 7961 7973
subst 7923 7921 7920 7974 7971
+ 6228 13
+ 6238 5712
= 7977 1
+ 1 5640
+ 111 7979
+ 5 7625
+ 126 7981
= 7982 1
+ 111 5640
+ 1 7984
+ 126 7625
+ 5 7986
= 7987 8
+ 126 25
= 7989 7531
spec 7147 5 7148
spec 7990 277 7991
refl 7985
law 7993
subst 7988 7984 7919 7992 7994
spec 7147 1 7148
spec 6280 5640 7996
subst 7983 7985 7920 7995 7997
+ 277 13
+ 111 7999
+ 764 5712
+ 126 8001
= 8002 127
= 8001 1
+ 1 5902
+ 5 5914
= 8006 8
refl 8005
law 8008
subst 8007 5902 5640 7752 8009
spec 5240 5 7949
subst 8004 8005 7979 8010 8011
refl 8000
law 8013
subst 8003 7999 7979 8012 8014
+ 6238 1
+ 126 4165
= 8016 8017
= 6659 7144
all 8019
spec 23 111 878
spec 8020 277 8021
spec 8018 13 8022
subst 7978 8000 7980 8015 8023
subst 7978 7980 7920 7998 8024
+ 6228 8
+ 6238 18
= 8027 8016
refl 8026
law 8029
subst 8028 8 13 6614 8030
+ 1 18
= 7915 8032
refl 7912
law 8034
subst 8033 7900 6228 7940 8035
subst 7918 8026 7976 8031 8036
subst 7918 7976 7920 8025 8037
subst 7918 7920 7921 7975 8038
subst 7917 112 17 7614 8039
subst 7916 5902 126 7604 8040
mp 7913 7914 8041
intro 8042
mp 7911 878 8043
intro 8044
gen 8045
mp 115 878 8046
intro 8047
dne 8048
mp 7905 878 8049
intro 8050
gen 8051
mp 130 878 8052
intro 8053
dne 8054
intro 8055
intro 8056
gen 8057
gen 8058
gen 8059
gen 8060
mp 144 7899 8061
intro 8062
= 6278 17
spec 4162 8 878
+ 277 18
= 8066 1
= 8066 13
= 1 5900
refl 3186
law 8070
subst 8069 3186 111 878 8071
refl 111
law 8073
subst 1041 111 3186 8072 8074
+ 1 5633
+ 5900 5
= 1 8077
= 8077 1
+ 5762 5
= 8080 1
+ 5 4293
spec 32 126 7524
+ 17 5902
= 8084 25
spec 5229 1 5230
refl 6279
law 8087
subst 8085 127 4293 8086 8088
+ 17 4160
= 5763 8090
spec 1453 126 1454
spec 8091 1 8092
subst 8081 6279 8082 8089 8093
subst 8081 8082 8076 8083 8094
= 8077 13
spec 5229 5 5230
refl 3187
law 8098
subst 8096 3186 5633 8097 8099
subst 8079 7552 8076 8095 8100
subst 8078 3187 8076 8101 8099
+ 126 13
+ 277 5712
= 8104 1
+ 5 5900
= 8106 8
refl 7968
law 8108
subst 8107 3186 5633 8097 8109
spec 5241 1 5242
spec 7146 5 8111
subst 8105 7968 8076 8110 8112
= 8066 4160
refl 6278
law 8115
subst 8114 8 13 6614 8116
subst 8067 8103 8076 8113 8117
subst 8067 8076 3187 8102 8118
subst 8068 3186 111 8075 8119
subst 8067 112 17 7614 8120
mp 8064 8065 8121
intro 8122
mp 4164 878 8123
intro 8124
gen 8125
mp 115 878 8126
intro 8127
dne 8128
mp 3195 878 8129
intro 8130
gen 8131
mp 115 878 8132
intro 8133
dne 8134
intro 8135
intro 8136
gen 8137
gen 8138
gen 8139
mp 125 8063 8140
intro 8141
= 1388 1
spec 105 0 878
= 1390 1
subst 8145 5 1 878 1394
mp 8143 8144 8146
intro 8147
intro 8148
gen 8149
gen 8150
mp 110 8142 8151
intro 8152
= 1487 192
spec 99 51 878
= 1 6
subst 8156 192 215 3296 7318
subst 3284 215 192 8157 3280
mp 8154 8155 8158
intro 8159
gen 8160
mp 102 8153 8161
intro 8162
spec 94 1 878
mp 3 8164 3973
intro 8165
gen 8166
mp 97 8163 8167
intro 8168
= 2296 1
spec 89 0 878
mp 8170 8171 3288
intro 8172
gen 8173
mp 92 8169 8174
intro 8175
* 1 0
= 8177 0
spec 84 0 878
mul0 1
law 8180
mp 8178 8179 8181
intro 8182
gen 8183
mp 87 8176 8184
intro 8185
* 336 5
= 8187 1
* 1 18
* 5 336
= 8190 1
+ 1509 64
+ 7591 7631
= 8193 1
+ 70 64
+ 147 7631
= 8196 3792
spec 66 1 878
spec 65 5 8198
refl 8195
law 8200
subst 8197 64 59 8199 8201
+ 1 7631
= 8193 8203
spec 65 17 8198
refl 8192
law 8206
subst 8204 1509 70 8205 8207
subst 8194 8195 77 8202 8208
* 5 112
+ 7591 59
= 8210 8211
spec 74 1 878
spec 73 17 8213
spec 8212 5 8214
subst 8191 8192 77 8209 8215
* 336 1
* 1 336
= 8217 8218
spec 66 18 878
spec 8219 1 8220
subst 8188 8189 77 8216 8221
gen 8222
gen 8223
gen 8224
mp 81 8186 8225
intro 8226
* 17 7341
* 17 192
+ 69 8229
= 8228 8230
imp 72 8231
all 8232
* 5 2296
+ 59 2286
= 8234 8235
ind 72
* 17 1388
= 8238 1
= 69 1
+ 59 0
+ 69 0
= 8242 442
= 1 2290
refl 2286
law 8245
subst 8244 2286 0 2299 8246
refl 8241
law 8248
subst 8243 0 2286 8247 8249
= 1 8242
add0 59
law 8252
subst 8251 8241 59 8253 8249
subst 8240 8241 8235 8250 8254
= 8238 70
refl 8234
law 8257
subst 8256 2296 1 3288 8258
subst 8239 59 8235 8255 8259
mp 8236 8237 8260
* 111 7355
= 8262 1
* 17 9
s 18
* 111 8265
= 8266 1
+ 68 17
* 111 18
+ 8269 111
= 8270 1
+ 71 17
+ 467 147
+ 8273 111
= 8274 1
+ 70 17
+ 69 8276
+ 147 111
+ 467 8278
= 8279 468
* 111 6
= 1 8281
mulS 17 1
law 8283
refl 8229
law 8285
subst 8282 8229 8276 8284 8286
refl 8277
law 8288
subst 8280 8276 8229 8287 8289
+ 8273 1
+ 467 3792
= 8291 8292
+ 4020 1
+ 526 8
= 8294 8295
all 8296
spec 23 69 878
spec 8297 70 8298
spec 8293 17 8299
subst 8275 8277 8230 8290 8300
= 8270 5283
refl 8268
law 8303
subst 8302 68 71 878 8304
subst 8271 8272 8230 8301 8305
mulS 17 8
law 8307
subst 8267 8268 8230 8306 8308
= 8262 241
addS 5 1
law 8311
refl 8228
law 8313
subst 8310 7341 9 8312 8314
subst 8263 8264 8230 8309 8315
intro 8316
gen 8317
mp 8233 8261 8318
gen 8319
gen 8320
mp 75 8227 8321
intro 8322
* 5 192
* 192 5
= 8324 8325
imp 65 8326
all 8327
= 8177 48
ind 65
= 2286 1
= 1 711
refl 48
law 8333
subst 8332 48 0 3065 8334
subst 8331 0 48 8335 8181
mp 8329 8330 8336
* 17 6
= 8338 1
+ 59 5
+ 69 17
= 8341 1
+ 64 5
* 6 17
= 1 8344
spec 62 1 878
spec 61 5 8346
refl 8325
law 8348
subst 8345 8325 8343 8347 8349
= 8341 42
refl 8340
law 8352
subst 8351 59 64 878 8353
subst 8342 8343 8325 8350 8354
mulS 5 1
law 8356
subst 8339 8340 8325 8355 8357
intro 8358
gen 8359
mp 8328 8337 8360
gen 8361
mp 67 8323 8362
intro 8363
* 6 192
+ 8324 192
= 8365 8366
imp 61 8367
all 8368
+ 8177 0
= 4960 8370
ind 61
= 4964 1
= 1 2287
add0 8177
law 8375
refl 8370
law 8377
subst 8374 8370 8177 8376 8378
= 1 2286
refl 8177
law 8381
subst 8380 8177 0 8181 8382
subst 1806 8177 8370 8379 8383
subst 8373 0 8370 8384 4968
mp 8371 8372 8385
* 167 6
= 8387 1
+ 4194 167
= 8389 1
+ 60 6
+ 69 5
+ 8392 167
= 8393 1
+ 60 5
s 8395
+ 8392 17
s 8397
= 8398 1
+ 8340 1
s 8400
+ 8341 5
s 8402
= 8403 1
+ 8340 192
+ 8341 6
= 8406 7343
= 1 8338
refl 8324
law 8409
subst 8408 8324 8340 8357 8410
refl 8405
law 8412
subst 8407 8340 8324 8411 8413
= 1 8406
addS 8340 1
law 8416
subst 8415 8405 8401 8417 8413
subst 8404 8405 8366 8414 8418
= 8398 192
+ 8392 1
+ 442 5
= 8421 8422
+ 3971 1
+ 468 5
= 8424 8425
all 8426
spec 29 59 878
spec 8427 1 8428
spec 8423 5 8429
refl 8396
law 8431
subst 8420 8395 8400 8430 8432
subst 8399 8401 8366 8419 8433
addS 60 5
law 8435
subst 8394 8396 8366 8434 8436
= 8389 7347
subst 8438 58 60 878 5095
subst 8390 8391 8366 8437 8439
mulS 6 1
law 8441
subst 8388 5093 8366 8440 8442
intro 8443
gen 8444
mp 8369 8386 8445
gen 8446
mp 63 8364 8447
intro 8448
* 51 192
= 8450 192
imp 56 8451
all 8452
* 51 0
= 8454 0
ind 56
mul0 51
law 8457
mp 8455 8456 8458
* 51 6
= 8460 1
+ 55 51
+ 1326 51
= 8463 1
+ 55 0
s 8465
+ 1326 0
s 8467
= 8468 1
s 55
s 1326
= 8471 192
refl 8470
law 8473
subst 8472 55 1 878 8474
= 8468 192
add0 55
law 8477
refl 8466
law 8479
subst 8476 8465 55 8478 8480
subst 8469 8470 192 8475 8481
addS 55 0
law 8483
subst 8464 8466 192 8482 8484
mulS 51 1
law 8486
subst 8461 8462 192 8485 8487
intro 8488
gen 8489
mp 8453 8459 8490
mp 57 8449 8491
intro 8492
= 7043 1
+ 8177 1
+ 2286 5
= 8496 1
= 8496 13
refl 8495
law 8499
subst 8498 8177 0 8181 8500
subst 8497 2 1 3973 8501
mulS 1 0
law 8503
subst 8494 8495 1 8502 8504
gen 8505
mp 54 8493 8506
intro 8507
* 0 192
= 8509 0
imp 49 8510
all 8511
* 0 0
= 8513 0
ind 49
mul0 0
law 8516
mp 8514 8515 8517
* 0 6
= 8519 1
+ 48 0
+ 711 0
= 8522 1
add0 48
law 8524
subst 8523 48 0 878 8525
mulS 0 1
law 8527
subst 8520 8521 0 8526 8528
intro 8529
gen 8530
mp 8512 8518 8531
mp 50 8508 8532
intro 8533
= 112 25
imp 8535 2327
= 127 8
imp 8537 2406
all 8538
spec 40 17 878
spec 8539 5 8540
spec 8536 1 8541
= 370 1
spec 14 5 3279
subst 8543 13 8 8544 878
subst 6000 42 8 8545 5286
mp 36 8542 8546
intro 8547
gen 8548
gen 8549
gen 8550
mp 47 8534 8551
intro 8552
+ 17 192
= 8554 7341
imp 8555 37
imp 38 8556
all 8557
= 1388 2296
imp 8559 103
ind 38
subst 8145 2296 1 3288 878
subst 542 1388 1 8562 6111
intro 8563
mp 8560 8561 8564
= 7407 9
inj 25 8
law 8567
+ 111 6
= 8569 1
subst 8570 7341 9 8312 878
= 1 8569
addS 17 1
law 8573
refl 8554
law 8575
subst 8572 8554 7407 8574 8576
subst 7410 8554 9 8571 8577
mp 8566 8568 8578
mp 36 878 8579
intro 8580
intro 8581
gen 8582
mp 8558 8565 8583
gen 8584
gen 8585
mp 41 8553 8586
intro 8587
+ 111 18
= 8589 1
+ 336 5
= 8591 1
+ 5712 1
+ 17 112
= 353 8594
spec 1453 17 1454
spec 8595 1 8596
= 8591 13
refl 19
law 8599
subst 8598 18 5712 5722 8600
subst 8592 8593 31 8597 8601
= 1 8591
+ 336 1
+ 111 25
= 8604 8605
spec 6297 5 6298
spec 8606 1 8607
subst 8603 19 20 8608 8600
subst 8590 19 31 8602 8609
gen 8610
gen 8611
gen 8612
mp 35 8588 8613
intro 8614
+ 17 13
+ 134 17
= 1 8617
spec 6297 1 6298
spec 1452 5 8619
refl 26
law 8621
subst 8618 26 8616 8620 8622
= 8589 112
refl 20
law 8625
subst 8624 8 13 6614 8626
subst 8590 8616 26 8623 8627
subst 8592 20 26 8628 8608
gen 8629
gen 8630
gen 8631
mp 30 8615 8632
intro 8633
+ 18 192
+ 17 7341
= 8635 8636
imp 21 8637
all 8638
+ 8 0
+ 5 2296
= 8640 8641
ind 21
+ 18 0
= 8644 1
= 18 25
= 1 1388
refl 2296
law 8648
subst 8647 2296 1 3288 8649
subst 8646 1 2296 8650 6113
add0 8
law 8652
subst 8645 8 8641 8651 8653
mp 8642 8643 8654
+ 336 6
= 8656 1
s 19
s 8591
= 8659 1
s 20
s 8589
= 8662 1
+ 17 9
+ 111 8265
= 8665 112
= 1 7355
subst 8667 7341 9 8312 7384
refl 8664
law 8669
subst 8666 9 7341 8668 8670
= 1 8665
addS 17 8
law 8673
subst 8672 8664 8661 8674 8670
subst 8663 8664 8636 8671 8675
= 8659 192
refl 8658
law 8678
subst 8677 19 20 878 8679
subst 8660 8661 8636 8676 8680
addS 18 1
law 8682
subst 8657 8658 8636 8681 8683
intro 8684
gen 8685
mp 8639 8655 8686
gen 8687
gen 8688
mp 24 8634 8689
intro 8690
+ 192 5
= 7341 8692
imp 14 8693
all 8694
= 2296 2
ind 14
= 1 6649
refl 2
law 8699
subst 8698 2 1 3973 8700
subst 8143 1 2 8701 3288
mp 8696 8697 8702
= 8265 1
s 13
+ 6 17
= 1 8706
spec 11 1 878
spec 10 5 8708
refl 8692
law 8710
subst 8707 8692 8705 8709 8711
= 8265 192
refl 9
law 8714
subst 8713 8 13 878 8715
subst 8704 8705 8692 8712 8716
subst 7356 9 8692 8717 8312
intro 8718
gen 8719
mp 8695 8703 8720
gen 8721
mp 16 8691 8722
intro 8723
+ 6 192
s 7341
= 8725 8726
imp 10 8727
all 8728
+ 192 0
= 8730 3285
ind 10
+ 6 0
= 8733 1
subst 7296 1 2296 8650 7318
add0 192
law 8736
subst 8734 192 3285 8735 8737
mp 8731 8732 8738
+ 167 6
= 8740 1
s 7
s 7357
= 8743 1
s 9
s 8265
= 8746 192
refl 8745
law 8748
subst 8747 9 7341 8668 8749
= 8743 192
refl 8742
law 8752
subst 8751 7 9 878 8753
subst 8744 8745 8726 8750 8754
addS 6 1
law 8756
subst 8741 8742 8726 8755 8757
intro 8758
gen 8759
mp 8729 8739 8760
gen 8761
mp 12 8724 8762
intro 8763
+ 0 192
= 8765 192
imp 3 8766
all 8767
= 2293 0
ind 3
mp 8769 8770 2295
+ 0 6
= 8772 1
s 2
s 6649
= 8775 192
refl 8774
law 8777
subst 8776 2 1 878 8778
addS 0 1
law 8780
subst 8773 8774 192 8779 8781
intro 8782
gen 8783
mp 8768 8771 8784
mp 4 8764 8785"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 9
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 9 result5
    (link Peanis.Theory.pa target part5.rest 5 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((((((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → False) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0)))) → (((∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0))) → (((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → False) → (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = 0)))) → ((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = 0))) ∧ (∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → False)) :=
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
