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
v n0
+ 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
imp 25 7
s 5
+ 27 3
= 28 12
imp 29 7
all 30
imp 31 7
imp 32 7
imp 10 33
imp 34 7
imp 35 7
imp 16 36
imp 37 7
imp 38 7
all 39
imp 40 7
imp 26 41
imp 41 26
imp 43 7
imp 42 44
imp 45 7
imp 10 46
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
* 127 17
+ 133 1
* 112 5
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
= 7 5
imp 146 89
all 147
imp 148 89
imp 149 89
all 150
s 17
+ 152 1
= 153 5
imp 154 89
all 155
imp 156 89
imp 104 89
imp 157 158
all 159
all 160
= 1 0
imp 162 89
s 1
= 5 164
imp 165 89
all 166
imp 167 89
imp 163 168
all 169
imp 158 157
imp 108 171
all 172
all 173
s 51
+ 175 1
= 176 5
imp 177 89
all 178
imp 179 89
= 59 17
imp 181 89
all 182
imp 183 89
= 1 51
imp 185 89
= 1 5
imp 186 187
imp 184 188
all 189
imp 190 89
imp 180 191
imp 192 89
imp 193 89
imp 187 89
imp 195 89
imp 186 196
imp 197 89
imp 198 89
imp 184 199
imp 200 89
imp 201 89
all 202
imp 203 89
imp 194 204
imp 180 205
all 206
= 48 5
imp 208 89
all 209
imp 210 89
imp 211 162
all 212
= 70 5
imp 214 89
all 215
imp 216 89
= 5 0
imp 218 89
imp 163 219
imp 217 220
all 221
all 222
+ 51 1
= 224 5
imp 225 89
all 226
imp 227 89
= 25 69
imp 229 89
all 230
imp 231 89
imp 228 232
all 233
all 234
imp 163 108
imp 217 236
all 237
all 238
= 7 17
imp 240 89
all 241
imp 242 89
imp 243 89
imp 180 244
imp 245 89
imp 246 89
imp 184 247
imp 248 89
imp 249 89
all 250
imp 251 89
imp 194 252
imp 180 253
all 254
= 5 51
imp 256 89
imp 158 194
imp 257 258
imp 217 259
all 260
all 261
= 176 17
imp 263 89
all 264
imp 265 89
imp 157 194
imp 266 267
imp 217 268
all 269
all 270
imp 252 194
hyp
spec 254 1 273
mp 180 274 273
mp 194 275 273
intro 276
mp 253 273 277
= 59 112
imp 279 89
all 280
imp 281 89
= 1 17
imp 186 283
imp 282 284
all 285
imp 286 89
imp 266 287
imp 288 89
imp 289 89
spec 270 1 273
spec 269 5 291
mp 184 292 273
mp 180 293 273
mp 243 294 273
intro 295
mp 243 273 273
intro 297
intro 298
mp 245 273 299
intro 300
dne 301
mp 243 296 302
intro 303
mp 180 273 273
intro 305
intro 306
mp 245 273 307
intro 308
dne 309
mp 180 304 310
intro 311
mp 246 273 273
intro 313
intro 314
mp 248 273 315
intro 316
dne 317
mp 246 312 318
intro 319
mp 184 273 273
intro 321
intro 322
mp 248 273 323
intro 324
dne 325
mp 184 320 326
intro 327
mp 249 328 273
mp 290 273 329
intro 330
gen 331
mp 251 273 332
intro 333
dne 334
intro 335
mp 272 278 336
intro 337
intro 338
gen 339
intro 340
* 112 1
= 342 5
imp 343 89
all 344
imp 345 89
= 17 51
imp 347 89
= 17 1
imp 349 89
imp 350 194
imp 348 351
imp 346 352
spec 261 5 273
spec 353 1 354
mp 217 355 273
= 51 5
= 51 1
imp 358 89
imp 180 359
spec 160 51 273
spec 360 5 361
mp 266 362 273
refl 5
law 364
subst 283 5 51 273 365
mp 357 363 366
intro 367
mp 257 356 368
s 112
+ 370 1
= 371 5
imp 372 89
all 373
imp 374 89
imp 375 350
spec 160 5 273
spec 376 1 377
mp 157 378 273
mp 158 369 379
intro 380
intro 381
intro 382
gen 383
gen 384
mp 271 341 385
intro 386
mp 190 273 273
intro 388
intro 389
mp 192 273 390
intro 391
dne 392
spec 189 5 393
mp 217 394 273
mp 257 395 273
mp 104 273 396
intro 397
intro 398
intro 399
intro 400
gen 401
gen 402
mp 262 387 403
intro 404
spec 206 1 273
mp 180 406 273
mp 194 407 273
= 7 112
imp 409 89
all 410
imp 411 89
imp 412 89
imp 180 413
imp 414 89
imp 415 89
imp 282 416
imp 417 89
imp 418 89
all 419
imp 420 89
spec 419 1 273
imp 359 180
imp 228 423
spec 173 51 273
spec 424 1 425
= 0 1
imp 427 89
imp 428 228
imp 97 429
spec 173 0 273
spec 430 1 431
spec 97 1 273
mp 97 432 433
spec 222 1 273
spec 221 5 435
mp 184 436 273
= 0 5
= 224 17
imp 439 89
all 440
imp 441 89
imp 228 428
spec 160 0 273
spec 443 5 444
= 224 175
imp 446 89
all 447
imp 448 89
imp 180 228
imp 449 450
imp 108 228
imp 442 452
all 453
spec 125 51 273
spec 454 175 455
spec 451 5 456
spec 102 51 273
mp 449 457 458
mp 266 459 273
mp 442 445 460
subst 283 5 0 273 365
mp 438 461 462
intro 463
mp 219 437 464
refl 0
law 466
subst 162 0 1 273 467
mp 162 465 468
intro 469
mp 428 434 470
mp 228 426 471
refl 51
law 473
subst 185 51 1 273 474
mp 185 273 475
intro 476
mp 359 472 477
mp 180 273 478
= 8 17
imp 480 89
all 481
imp 482 89
spec 173 1 273
spec 172 5 484
spec 238 1 273
spec 237 5 486
mp 184 487 273
mp 219 488 464
mp 483 485 489
mp 195 490 273
mp 243 479 491
intro 492
mp 246 321 493
intro 494
mp 249 422 495
intro 496
intro 497
mp 195 273 273
intro 499
intro 500
mp 197 273 501
intro 502
dne 503
mp 195 498 504
intro 505
mp 186 273 273
intro 507
intro 508
mp 197 273 509
intro 510
dne 511
mp 186 506 512
intro 513
mp 198 273 273
intro 515
intro 516
mp 200 273 517
intro 518
dne 519
mp 198 514 520
intro 521
mp 200 273 323
intro 523
dne 524
mp 184 522 525
intro 526
mp 201 527 273
mp 421 273 528
intro 529
gen 530
mp 203 408 531
intro 532
dne 533
intro 534
intro 535
gen 536
mp 255 405 537
intro 538
+ 135 1
= 540 17
imp 541 89
all 542
imp 543 89
= 113 135
imp 545 89
all 546
imp 547 89
= 128 133
imp 549 89
all 550
imp 551 89
= 134 5
imp 553 89
all 554
imp 555 89
= 128 5
imp 557 89
all 558
imp 559 89
imp 556 560
imp 552 561
v n5
+ 563 1
= 564 17
imp 565 89
all 566
imp 567 89
= 564 5
imp 569 89
all 570
imp 571 89
imp 108 572
imp 568 573
all 574
spec 125 17 273
spec 575 70 576
spec 562 5 577
* 127 5
= 128 579
imp 580 89
all 581
imp 582 89
imp 228 583
spec 234 17 273
spec 584 1 585
mp 162 273 468
intro 587
mp 428 434 588
mp 228 586 589
mp 548 578 590
= 135 1
imp 592 556
spec 110 70 273
spec 593 5 594
mp 214 595 273
mp 544 591 596
intro 597
* 17 0
mul0 17
law 600
= 135 342
refl 70
law 603
subst 602 1 0 273 604
subst 592 599 0 601 605
= 1 135
subst 607 70 5 273 604
subst 349 70 0 606 608
mp 218 273 609
intro 610
mp 163 598 611
mp 117 273 612
intro 613
gen 614
mp 216 273 615
intro 616
dne 617
intro 618
intro 619
gen 620
gen 621
mp 239 539 622
intro 623
* 17 51
+ 625 1
= 626 69
imp 627 89
all 628
imp 629 89
= 25 625
imp 631 89
all 632
imp 633 89
* 112 51
= 113 635
imp 636 89
all 637
imp 638 89
+ 635 1
= 640 5
imp 641 89
all 642
imp 643 89
imp 644 121
imp 639 645
= 128 17
imp 647 89
all 648
imp 649 89
imp 108 560
imp 650 651
all 652
* 5 51
spec 125 5 273
spec 653 654 655
spec 646 59 656
= 5 654
imp 349 121
spec 110 5 273
spec 659 654 660
= 1 625
spec 53 5 273
refl 654
law 664
subst 662 654 5 663 665
mp 658 661 666
mp 634 657 667
= 25 17
imp 669 89
all 670
imp 671 89
= 113 112
imp 673 89
all 674
imp 675 89
= 640 135
imp 677 89
all 678
imp 679 89
imp 228 680
imp 676 681
= 128 127
imp 683 89
all 684
imp 685 89
= 134 579
imp 687 89
all 688
imp 689 89
imp 108 690
imp 686 691
all 692
= 564 112
imp 694 89
all 695
imp 696 89
* 563 17
+ 698 1
= 699 135
imp 700 89
all 701
imp 702 89
imp 108 703
imp 697 704
all 705
all 706
spec 144 5 273
spec 707 5 708
spec 693 51 709
spec 682 1 710
spec 92 5 273
mp 672 711 712
mp 228 713 273
mp 630 668 714
intro 715
gen 716
gen 717
mp 235 624 718
intro 719
spec 212 1 273
subst 184 5 0 273 273
mp 211 721 722
mp 162 273 723
intro 724
intro 725
intro 726
gen 727
gen 728
mp 223 720 729
intro 730
spec 49 1 273
* 0 5
= 1 733
refl 48
law 735
subst 734 48 5 273 736
subst 349 48 0 732 737
mp 218 273 738
intro 739
gen 740
mp 210 273 741
intro 742
dne 743
intro 744
gen 745
mp 213 731 746
intro 747
imp 283 89
imp 749 89
imp 186 750
imp 751 89
imp 752 89
imp 282 753
imp 754 89
imp 755 89
all 756
imp 757 89
spec 756 1 273
mp 195 507 273
intro 760
mp 198 321 761
intro 762
mp 201 759 763
intro 764
mp 758 273 765
intro 766
dne 767
intro 768
intro 769
gen 770
mp 190 305 771
intro 772
mp 193 273 773
intro 774
dne 775
intro 776
intro 777
gen 778
mp 207 748 779
intro 780
= 371 17
imp 782 89
all 783
imp 784 89
spec 169 1 273
mp 163 786 273
s 127
+ 788 1
= 789 112
imp 790 89
all 791
imp 792 89
spec 791 1 273
+ 788 5
= 795 1
+ 112 5
= 1 112
+ 127 17
= 1 799
refl 797
law 801
subst 800 797 17 273 802
refl 17
law 804
subst 798 17 797 803 805
= 795 128
subst 283 5 164 273 365
+ 1 112
+ 51 809
+ 112 164
+ 127 6
= 1 812
= 812 1
+ 112 224
+ 51 5
+ 127 816
= 817 1
+ 51 113
+ 127 5
+ 51 820
= 821 224
+ 1 127
= 128 823
spec 15 112 273
spec 824 1 825
refl 819
law 827
subst 822 113 809 826 828
+ 127 224
+ 51 128
= 830 831
+ 563 8
+ 5 564
= 833 834
all 835
spec 34 112 273
spec 836 51 837
spec 832 1 838
subst 818 819 810 829 839
= 812 128
= 6 1
+ 1 51
spec 15 1 273
spec 14 51 844
+ 5 51
= 1 846
= 846 1
+ 1 0
s 849
+ 5 0
s 851
= 852 164
add0 1
law 854
refl 850
law 856
subst 853 849 1 855 857
addS 1 0
law 859
subst 848 850 164 858 860
refl 843
law 862
subst 847 843 164 861 863
subst 842 843 224 845 864
refl 811
law 866
subst 841 164 224 865 867
subst 814 815 810 840 868
subst 813 811 810 869 867
+ 51 112
+ 871 1
+ 51 127
+ 873 5
= 874 1
+ 873 1
= 876 831
+ 816 1
+ 51 8
= 878 879
all 880
spec 23 51 273
spec 881 112 882
spec 877 1 883
subst 875 819 810 829 884
= 795 13
= 788 1
+ 112 51
spec 824 51 825
+ 127 51
= 1 890
= 890 1
+ 112 0
s 893
+ 127 0
s 895
= 896 164
add0 112
law 898
refl 894
law 900
subst 897 893 112 899 901
addS 112 0
law 903
subst 892 894 370 902 904
refl 888
law 906
subst 891 888 370 905 907
subst 887 888 871 889 908
refl 371
law 910
subst 886 370 871 909 911
subst 796 872 810 885 912
subst 796 810 811 870 913
subst 807 164 5 808 914
subst 796 797 17 806 915
mp 782 794 916
intro 917
mp 793 273 918
intro 919
gen 920
mp 167 787 921
intro 922
dne 923
mp 785 273 924
intro 925
= 112 1
= 112 113
refl 1
law 929
subst 187 1 0 273 930
= 1 893
+ 17 0
add0 17
law 934
refl 933
law 936
subst 932 933 17 935 937
subst 928 0 1 931 938
subst 927 25 5 273 939
mp 37 273 940
intro 941
dne 942
mp 785 273 943
intro 944
mp 163 926 945
intro 946
dne 947
mp 785 273 948
intro 949
gen 950
mp 107 273 951
intro 952
dne 953
intro 954
intro 955
gen 956
gen 957
mp 174 781 958
intro 959
= 164 0
imp 961 89
= 6 164
imp 963 89
all 964
imp 965 89
imp 962 966
imp 169 967
all 968
= 0 0
imp 970 89
= 0 164
imp 972 89
all 973
imp 974 89
imp 971 975
ind 169
mp 970 273 467
intro 978
dne 979
intro 980
mp 976 977 981
= 164 164
spec 964 1 273
refl 164
law 985
mp 983 984 986
intro 987
intro 988
intro 989
gen 990
mp 969 982 991
mp 170 960 992
intro 993
= 153 17
imp 995 89
all 996
imp 997 89
spec 150 5 273
imp 108 375
imp 785 1000
= 789 17
imp 1002 89
all 1003
imp 1004 89
= 789 5
imp 1006 89
all 1007
imp 1008 89
imp 108 1009
imp 1005 1010
all 1011
spec 125 6 273
spec 1012 1 1013
spec 1001 5 1014
mp 157 1015 273
spec 110 1 273
spec 109 5 1017
subst 283 5 1 273 365
mp 187 1018 1019
mp 483 1016 1020
mp 998 999 1021
intro 1022
intro 1023
gen 1024
gen 1025
mp 161 994 1026
intro 1027
nz 1
law 1029
+ 5 164
= 1031 851
+ 1 6
= 1033 849
= 6 0
imp 1034 1035
+ 1 152
= 1037 13
= 152 5
imp 1038 1039
all 1040
spec 46 164 273
spec 1041 0 1042
spec 1036 5 1043
+ 17 6
= 1045 1
+ 152 5
= 1047 1
= 1 933
add0 5
law 1050
refl 851
law 1052
subst 1049 851 5 1051 1053
subst 1048 5 851 1054 273
+ 51 13
= 1 1047
+ 51 17
+ 1058 5
= 1059 1
+ 51 18
= 1061 224
= 25 42
spec 15 5 273
spec 1063 1 1064
refl 879
law 1066
subst 1062 8 13 1065 1067
+ 1058 1
+ 51 25
= 1069 1070
spec 881 5 882
spec 1071 1 1072
subst 1060 879 1056 1068 1073
= 1047 13
= 152 1
spec 1063 51 1064
+ 17 51
= 1 1078
= 1078 1
s 933
= 1081 164
refl 852
law 1083
subst 1082 851 5 1051 1084
addS 5 0
law 1086
subst 1080 852 6 1085 1087
refl 846
law 1089
subst 1079 846 6 1088 1090
subst 1076 846 816 1077 1091
refl 7
law 1093
subst 1075 6 816 1092 1094
subst 1048 878 1056 1074 1095
subst 1057 7 1056 1096 1094
+ 5 224
+ 17 816
= 1099 1
+ 17 224
= 1101 1070
+ 112 8
+ 5 113
= 1103 1104
all 1105
spec 34 5 273
spec 1106 51 1107
spec 1102 1 1108
subst 1100 879 1056 1068 1109
= 1045 25
refl 1031
law 1112
subst 1111 164 224 865 1113
subst 1046 1098 1056 1110 1114
subst 1046 1056 7 1097 1115
subst 1046 7 851 1055 1116
mp 1032 1044 1117
mp 961 1030 1118
mp 89 273 1119
intro 1120
gen 1121
mp 148 273 1122
intro 1123
dne 1124
intro 1125
gen 1126
mp 151 1028 1127
intro 1128
* 563 112
+ 1130 1
= 1131 133
imp 1132 89
all 1133
imp 1134 89
v n6
* 1136 127
+ 1137 1
= 1138 1130
imp 1139 89
all 1140
imp 1141 89
* 5 112
* 127 1
+ 1143 1144
+ 1130 1145
= 1146 133
spec 1140 1145 273
* 17 127
+ 1149 64
+ 1137 1150
* 1 112
= 1151 1152
+ 563 5
= 1 563
+ 1136 17
= 1 1156
refl 1154
law 1158
subst 1157 1154 127 273 1159
refl 127
law 1161
subst 1155 127 1154 1160 1162
* 1156 5
+ 1149 1164
+ 1137 1165
* 1156 1
= 1166 1167
= 1 820
refl 113
law 1170
subst 1169 113 17 273 1171
subst 798 17 113 1172 805
= 1166 1
* 1 563
* 112 563
+ 1143 1176
+ 1175 1177
+ 64 1178
* 1154 113
* 1156 820
= 1 1181
= 1181 1
+ 5 563
* 1184 809
+ 17 1136
+ 5 127
* 1186 1187
= 1188 1
+ 64 1143
+ 1175 1176
+ 1190 1191
* 5 17
+ 1193 1149
* 5 1136
* 127 1136
+ 1195 1196
+ 1194 1197
= 1198 1
+ 1143 1191
+ 64 1200
+ 1149 1197
+ 1193 1202
+ 1193 1
= 1203 1204
+ 1195 1
+ 1149 1206
+ 1149 1
+ 1195 1208
= 1207 1209
+ 1176 8
+ 1176 1
+ 5 1212
= 1211 1213
all 1214
spec 34 1143 273
spec 1215 1175 1216
spec 1210 1176 1217
refl 1201
law 1219
subst 1205 1200 1178 1218 1220
+ 1194 1
+ 1193 1208
= 1222 1223
* 17 112
+ 1225 5
+ 1226 1
+ 1225 8
= 1227 1228
all 1229
spec 23 64 273
spec 1230 1143 1231
spec 1224 1191 1232
subst 1199 1201 1179 1221 1233
* 5 809
* 563 809
+ 1235 1236
* 17 1187
* 1136 1187
+ 1238 1239
= 1240 1
+ 1190 1236
+ 1194 1239
= 1243 1222
= 1239 1
* 563 1
+ 1246 1130
* 1136 5
+ 1248 1137
= 1249 1
+ 1175 1130
+ 1195 1137
= 1252 1206
* 1136 1
* 1 1136
= 1254 1255
spec 66 563 273
spec 1256 112 1257
refl 1251
law 1259
subst 1253 1130 1176 1258 1260
+ 1 1137
= 1249 1262
spec 1256 1 1257
refl 1247
law 1265
subst 1263 1246 1175 1264 1266
subst 1250 1251 1191 1261 1267
* 1136 8
+ 1248 1254
= 1269 1270
v n7
* 1272 8
* 1272 5
* 1272 1
+ 1274 1275
= 1273 1276
all 1277
spec 74 563 273
spec 1278 1 1279
spec 1271 112 1280
subst 1245 1247 1191 1268 1281
refl 1242
law 1283
subst 1244 1236 1191 1282 1284
+ 1 1239
= 1240 1286
= 1238 1
+ 59 1143
+ 69 1149
+ 1 1149
= 1290 1291
* 1 17
= 70 1293
spec 66 5 273
spec 1294 1 1295
refl 1289
law 1297
subst 1292 59 64 1296 1298
* 112 8
+ 135 342
= 1300 1301
all 1302
spec 74 5 273
spec 1303 1 1304
spec 72 112 1305
subst 1288 1289 1190 1299 1306
refl 1237
law 1308
subst 1287 1235 1190 1307 1309
subst 1241 1242 1192 1285 1310
* 1186 1
+ 70 1254
= 1312 1313
* 797 1
+ 342 59
= 1315 1316
all 1317
spec 80 5 273
spec 1318 563 1319
spec 1314 809 1320
subst 1189 1237 1192 1311 1321
subst 1189 1192 1179 1234 1322
* 1184 113
* 1186 820
= 1325 1312
refl 1324
law 1327
subst 1326 113 809 826 1328
* 1 820
= 1181 1330
+ 1136 1
+ 1 1136
= 1332 1333
spec 15 563 273
spec 1334 5 1335
refl 1180
law 1337
subst 1331 1154 1184 1336 1338
subst 1183 1324 1185 1329 1339
subst 1183 1185 1179 1323 1340
subst 1182 1180 1179 1341 1338
+ 1175 1143
+ 64 1343
+ 1176 1344
+ 1195 1149
+ 1193 1346
+ 1196 1347
= 1348 1
+ 1176 1343
+ 64 1350
+ 1196 1346
+ 1193 1352
= 1353 1204
= 1352 1
+ 1176 1143
+ 1175 1356
+ 1196 1149
+ 1195 1358
= 1359 1206
+ 1196 1
+ 1 1196
= 1361 1362
spec 15 1176 273
spec 1363 1143 1364
refl 1357
law 1366
subst 1360 1356 1177 1365 1367
+ 1196 1206
+ 1195 1361
= 1369 1370
* 563 1272
+ 1372 8
+ 1372 1
+ 5 1374
= 1373 1375
all 1376
spec 34 1176 273
spec 1377 1175 1378
spec 1371 1143 1379
subst 1355 1357 1178 1368 1380
refl 1351
law 1382
subst 1354 1350 1178 1381 1383
+ 1196 1204
+ 1193 1361
= 1385 1386
spec 1377 64 1378
spec 1387 1343 1388
subst 1349 1351 1179 1384 1389
* 1154 1
+ 1143 1391
+ 1176 1392
+ 1196 1165
= 1394 1361
= 1165 1
+ 64 1175
+ 1143 1397
+ 1193 1195
+ 1149 1399
= 1400 1
+ 1143 1175
+ 64 1402
+ 1149 1195
+ 1193 1404
= 1405 1204
= 1208 1291
spec 15 1143 273
spec 1407 1175 1408
refl 1403
law 1410
subst 1406 1402 1343 1409 1411
+ 1149 1204
= 1413 1223
spec 1215 64 1216
spec 1414 1175 1415
subst 1401 1403 1344 1412 1416
= 1165 1208
= 1164 1
* 1184 1
* 1186 5
= 1421 1
+ 59 1246
+ 69 1248
= 1424 1
+ 64 1246
+ 1193 1248
= 1427 1204
refl 1426
law 1429
subst 1428 1246 1175 1264 1430
+ 1 1248
= 1424 1432
refl 1423
law 1434
subst 1433 59 64 1296 1435
subst 1425 1426 1397 1431 1436
spec 1314 1 1320
subst 1422 1423 1397 1437 1438
= 1164 64
refl 1391
law 1441
subst 1440 1154 1184 1336 1442
subst 1419 1420 1397 1439 1443
refl 1392
law 1445
subst 1418 1391 1397 1444 1446
subst 1396 1398 1344 1417 1447
refl 1393
law 1449
subst 1395 1392 1344 1448 1450
+ 1 1165
= 1166 1452
+ 1130 1392
refl 1454
law 1455
subst 1453 1130 1176 1258 1456
subst 1174 1393 1345 1451 1457
subst 1174 1345 1179 1390 1458
subst 1174 1179 1180 1342 1459
subst 1168 113 17 1173 1460
subst 1153 1154 127 1163 1461
mp 1147 1148 1462
intro 1463
mp 1142 273 1464
intro 1465
gen 1466
mp 116 273 1467
intro 1468
dne 1469
mp 1135 273 1470
intro 1471
gen 1472
mp 131 273 1473
intro 1474
dne 1475
intro 1476
intro 1477
gen 1478
gen 1479
gen 1480
gen 1481
mp 145 1129 1482
intro 1483
+ 127 8
= 1485 17
spec 695 8 273
+ 563 18
= 1488 1
= 1488 13
= 1 127
+ 563 17
= 1 1492
refl 820
law 1494
subst 1493 820 112 273 1495
refl 112
law 1497
subst 1491 112 820 1496 1498
+ 1 1187
+ 820 1
+ 1492 5
= 1 1502
= 1502 1
+ 1187 1
+ 17 563
+ 1506 5
= 1507 1
+ 5 823
spec 1106 1 1107
spec 32 127 1510
+ 5 128
+ 17 1154
= 1513 25
+ 1 563
= 564 1515
spec 15 127 273
spec 1516 1 1517
refl 1512
law 1519
subst 1514 128 823 1518 1520
+ 1506 1
+ 17 564
= 1522 1523
+ 797 1
= 1525 1103
all 1526
spec 23 5 273
spec 1527 127 1528
spec 1524 1 1529
subst 1508 1512 1509 1521 1530
subst 1508 1509 1500 1511 1531
= 1502 13
spec 1516 5 1517
refl 1501
law 1535
subst 1533 820 1187 1534 1536
subst 1504 1505 1500 1532 1537
subst 1503 1501 1500 1538 1536
+ 127 13
+ 5 17
+ 563 1541
= 1542 1
+ 1 820
+ 5 1492
= 1545 8
refl 1544
law 1547
subst 1546 820 1187 1534 1548
+ 1136 8
+ 5 1332
= 1550 1551
all 1552
spec 34 127 273
spec 1553 1 1554
spec 835 5 1555
subst 1543 1544 1500 1549 1556
= 1488 564
refl 1485
law 1559
subst 1558 8 13 1065 1560
subst 1489 1540 1500 1557 1561
subst 1489 1500 1501 1539 1562
subst 1490 820 112 1499 1563
subst 1489 113 17 1173 1564
mp 1486 1487 1565
intro 1566
mp 697 273 1567
intro 1568
gen 1569
mp 116 273 1570
intro 1571
dne 1572
mp 650 273 1573
intro 1574
gen 1575
mp 116 273 1576
intro 1577
dne 1578
intro 1579
intro 1580
gen 1581
gen 1582
gen 1583
mp 126 1484 1584
intro 1585
= 851 1
spec 106 0 273
= 933 1
subst 1589 5 1 273 1051
mp 1587 1588 1590
intro 1591
intro 1592
gen 1593
gen 1594
mp 111 1586 1595
intro 1596
= 843 164
spec 100 51 273
= 1 6
subst 1600 164 224 865 986
subst 848 224 164 1601 845
mp 1598 1599 1602
intro 1603
gen 1604
mp 103 1597 1605
intro 1606
spec 95 1 273
spec 3 1 273
mp 3 1608 1609
intro 1610
gen 1611
mp 98 1607 1612
intro 1613
= 849 1
spec 90 0 273
mp 1615 1616 855
intro 1617
gen 1618
mp 93 1614 1619
intro 1620
* 69 164
* 5 164
* 17 1623
= 1622 1624
imp 84 1625
all 1626
* 59 0
* 1 0
* 5 1629
= 1628 1630
ind 84
* 69 0
= 1633 1
* 5 0
= 599 70
= 1 1635
mul0 1
law 1638
refl 1629
law 1640
subst 1637 1629 0 1639 1641
refl 1635
law 1643
subst 1636 0 1629 1642 1644
= 1 599
mul0 5
law 1647
subst 1646 1635 0 1648 1644
subst 427 1635 1630 1645 1649
mul0 59
law 1651
subst 1634 0 1630 1650 1652
mp 1631 1632 1653
* 112 17
* 1655 6
= 1656 1
+ 82 69
* 1655 5
+ 1659 1655
= 1660 1
+ 83 69
* 112 69
+ 1663 1655
= 1664 1
+ 59 5
* 17 1666
+ 69 17
* 112 1668
= 1669 342
* 17 6
= 1 1671
mulS 5 1
law 1673
refl 1623
law 1675
subst 1672 1623 1666 1674 1676
refl 1667
law 1678
subst 1670 1666 1623 1677 1679
= 1 1669
+ 69 1
* 112 1682
+ 1663 342
= 1683 1684
* 127 8
+ 579 1144
= 1686 1687
all 1688
spec 74 17 273
spec 1689 59 1690
spec 1685 5 1691
subst 1681 1667 1662 1692 1679
subst 1665 1667 1624 1680 1693
+ 1 1655
= 1660 1695
refl 1658
law 1697
subst 1696 82 83 273 1698
subst 1661 1662 1624 1694 1699
mulS 69 1
law 1701
subst 1657 1658 1624 1700 1702
intro 1703
gen 1704
mp 1627 1654 1705
gen 1706
gen 1707
mp 87 1621 1708
intro 1709
+ 112 17
* 1711 5
= 1712 1
* 1 18
* 5 1711
= 1715 1
+ 1293 64
+ 1143 1193
= 1718 1
+ 70 64
+ 135 1193
= 1721 540
spec 66 1 273
spec 65 5 1723
refl 1720
law 1725
subst 1722 64 59 1724 1726
+ 1 1193
= 1718 1728
spec 65 17 1723
refl 1717
law 1731
subst 1729 1293 70 1730 1732
subst 1719 1720 77 1727 1733
* 5 113
+ 1143 59
= 1735 1736
spec 74 1 273
spec 73 17 1738
spec 1737 5 1739
subst 1716 1717 77 1734 1740
* 1711 1
* 1 1711
= 1742 1743
spec 66 18 273
spec 1744 1 1745
subst 1713 1714 77 1741 1746
gen 1747
gen 1748
gen 1749
mp 81 1710 1750
intro 1751
* 17 1031
* 17 164
+ 69 1754
= 1753 1755
imp 72 1756
all 1757
* 5 849
+ 59 1635
= 1759 1760
ind 72
* 17 851
= 1763 1
= 69 1
+ 59 0
+ 69 0
= 1767 1682
refl 1766
law 1769
subst 1768 0 1635 1649 1770
= 1 1767
add0 59
law 1773
subst 1772 1766 59 1774 1770
subst 1765 1766 1760 1771 1775
= 1763 70
refl 1759
law 1778
subst 1777 849 1 855 1779
subst 1764 59 1760 1776 1780
mp 1761 1762 1781
* 112 1045
= 1783 1
* 17 9
s 18
* 112 1786
= 1787 1
+ 68 17
* 112 18
+ 1790 112
= 1791 1
+ 71 17
+ 1655 135
+ 1794 112
= 1795 1
+ 70 17
+ 69 1797
+ 135 112
+ 1655 1799
+ 1655 1
= 1800 1801
* 112 6
= 1 1803
mulS 17 1
law 1805
refl 1754
law 1807
subst 1804 1754 1797 1806 1808
refl 1798
law 1810
subst 1802 1797 1754 1809 1811
+ 1794 1
+ 1655 540
= 1813 1814
* 127 112
+ 1816 5
+ 1817 1
+ 1816 8
= 1818 1819
all 1820
spec 23 69 273
spec 1821 70 1822
spec 1815 17 1823
subst 1796 1798 1755 1812 1824
= 1791 809
refl 1789
law 1827
subst 1826 68 71 273 1828
subst 1792 1793 1755 1825 1829
mulS 17 8
law 1831
subst 1788 1789 1755 1830 1832
= 1783 342
addS 5 1
law 1835
refl 1753
law 1837
subst 1834 1031 9 1836 1838
subst 1784 1785 1755 1833 1839
intro 1840
gen 1841
mp 1758 1782 1842
gen 1843
gen 1844
mp 75 1752 1845
intro 1846
* 164 5
= 1623 1848
imp 65 1849
all 1850
= 1629 48
ind 65
= 1635 1
subst 734 48 0 732 736
subst 1854 0 48 1855 1639
mp 1852 1853 1856
= 1671 1
= 1668 1
+ 64 5
* 6 17
= 1 1861
spec 62 1 273
spec 61 5 1863
refl 1848
law 1865
subst 1862 1848 1860 1864 1866
= 1668 42
refl 1666
law 1869
subst 1868 59 64 273 1870
subst 1859 1860 1848 1867 1871
subst 1858 1666 1848 1872 1674
intro 1873
gen 1874
mp 1851 1857 1875
gen 1876
mp 67 1847 1877
intro 1878
* 6 164
+ 1623 164
= 1880 1881
imp 61 1882
all 1883
* 164 0
+ 1629 0
= 1885 1886
ind 61
* 6 0
= 1889 1
+ 1635 0
= 1 1891
add0 1629
law 1893
refl 1886
law 1895
subst 1892 1886 1629 1894 1896
subst 427 1629 1886 1897 1642
mul0 164
law 1899
subst 1890 0 1886 1898 1900
mp 1887 1888 1901
* 152 6
= 1903 1
+ 58 6
* 152 5
+ 1906 152
= 1907 1
+ 60 6
+ 69 5
+ 1910 152
= 1911 1
+ 60 5
s 1913
+ 1910 17
s 1915
= 1916 1
+ 1666 1
s 1918
+ 1668 5
s 1920
= 1921 1
+ 1666 164
+ 1668 6
= 1924 1033
refl 1923
law 1926
subst 1925 1666 1623 1677 1927
= 1 1924
addS 1666 1
law 1930
subst 1929 1923 1919 1931 1927
subst 1922 1923 1881 1928 1932
= 1916 164
+ 1910 1
+ 1682 5
= 1935 1936
+ 1655 5
+ 1938 1
+ 1801 5
= 1939 1940
all 1941
spec 29 59 273
spec 1942 1 1943
spec 1937 5 1944
refl 1914
law 1946
subst 1934 1913 1918 1945 1947
subst 1917 1919 1881 1933 1948
addS 60 5
law 1950
subst 1912 1914 1881 1949 1951
= 1907 1037
refl 1905
law 1954
subst 1953 58 60 273 1955
subst 1908 1909 1881 1952 1956
mulS 6 1
law 1958
subst 1904 1905 1881 1957 1959
intro 1960
gen 1961
mp 1884 1902 1962
gen 1963
mp 63 1879 1964
intro 1965
* 51 164
= 1967 164
imp 56 1968
all 1969
* 51 0
= 1971 0
ind 56
mul0 51
law 1974
mp 1972 1973 1975
* 51 6
= 1977 1
+ 55 51
* 51 5
+ 1980 51
= 1981 1
+ 55 0
s 1983
+ 1980 0
s 1985
= 1986 1
s 55
s 1980
= 1989 164
refl 1988
law 1991
subst 1990 55 1 273 1992
= 1986 164
add0 55
law 1995
refl 1984
law 1997
subst 1994 1983 55 1996 1998
subst 1987 1988 164 1993 1999
addS 55 0
law 2001
subst 1982 1984 164 2000 2002
mulS 51 1
law 2004
subst 1978 1979 164 2003 2005
intro 2006
gen 2007
mp 1970 1976 2008
mp 57 1966 2009
intro 2010
= 654 1
+ 1629 1
+ 1635 5
= 2014 1
= 2014 13
refl 2013
law 2017
subst 2016 1629 0 1639 2018
subst 2015 2 1 1609 2019
mulS 1 0
law 2021
subst 2012 2013 1 2020 2022
gen 2023
mp 54 2011 2024
intro 2025
* 0 164
= 2027 0
imp 49 2028
all 2029
* 0 0
= 2031 0
ind 49
mul0 0
law 2034
mp 2032 2033 2035
* 0 6
= 2037 1
+ 48 0
+ 733 0
= 2040 1
add0 48
law 2042
subst 2041 48 0 273 2043
mulS 0 1
law 2045
subst 2038 2039 0 2044 2046
intro 2047
gen 2048
mp 2030 2036 2049
mp 50 2026 2050
intro 2051
= 113 25
= 112 17
imp 2053 2054
= 128 8
= 127 5
imp 2056 2057
all 2058
spec 40 17 273
spec 2059 5 2060
spec 2055 1 2061
= 797 1
+ 5 112
= 2064 1
spec 14 5 844
subst 2065 13 8 2066 273
= 113 809
spec 15 17 273
spec 2068 1 2069
subst 2063 42 8 2067 2070
mp 36 2062 2071
intro 2072
gen 2073
gen 2074
gen 2075
mp 47 2052 2076
intro 2077
+ 17 164
= 2079 1031
imp 2080 37
imp 38 2081
all 2082
= 851 849
imp 2084 104
ind 38
subst 1589 849 1 855 273
subst 349 851 1 2087 1054
intro 2088
mp 2085 2086 2089
s 25
= 2091 9
inj 25 8
law 2093
s 797
= 2095 1
+ 112 6
= 2097 1
subst 2098 1031 9 1836 273
= 1 2097
addS 17 1
law 2101
refl 2079
law 2103
subst 2100 2079 2091 2102 2104
subst 2096 2079 9 2099 2105
mp 2092 2094 2106
mp 36 273 2107
intro 2108
intro 2109
gen 2110
mp 2083 2090 2111
gen 2112
gen 2113
mp 41 2078 2114
intro 2115
+ 112 18
= 2117 1
+ 1711 5
= 2119 1
+ 1541 1
+ 17 112
+ 2122 1
+ 17 113
= 2123 2124
spec 1527 17 1528
spec 2125 1 2126
= 2119 13
spec 2068 5 2069
refl 19
law 2130
subst 2128 18 1541 2129 2131
subst 2120 2121 31 2127 2132
= 1 2119
+ 1711 1
+ 112 25
= 2135 2136
= 1501 1485
all 2138
spec 23 17 273
spec 2139 5 2140
spec 2137 1 2141
subst 2134 19 20 2142 2131
subst 2118 19 31 2133 2143
gen 2144
gen 2145
gen 2146
mp 35 2116 2147
intro 2148
+ 17 13
+ 797 17
= 1 2151
spec 2139 1 2140
spec 1526 5 2153
refl 26
law 2155
subst 2152 26 2150 2154 2156
= 2117 113
refl 20
law 2159
subst 2158 8 13 1065 2160
subst 2118 2150 26 2157 2161
subst 2120 20 26 2162 2142
gen 2163
gen 2164
gen 2165
mp 30 2149 2166
intro 2167
+ 18 164
+ 17 1031
= 2169 2170
imp 21 2171
all 2172
+ 8 0
+ 5 849
= 2174 2175
ind 21
+ 18 0
= 2178 1
= 18 25
= 1 851
refl 849
law 2182
subst 2181 849 1 855 2183
refl 8
law 2185
subst 2180 1 849 2184 2186
add0 8
law 2188
subst 2179 8 2175 2187 2189
mp 2176 2177 2190
+ 1711 6
= 2192 1
s 19
s 2119
= 2195 1
s 20
s 2117
= 2198 1
+ 17 9
+ 112 1786
= 2201 113
= 1 1045
subst 2203 1031 9 1836 1113
refl 2200
law 2205
subst 2202 9 1031 2204 2206
= 1 2201
addS 17 8
law 2209
subst 2208 2200 2197 2210 2206
subst 2199 2200 2170 2207 2211
= 2195 164
refl 2194
law 2214
subst 2213 19 20 273 2215
subst 2196 2197 2170 2212 2216
addS 18 1
law 2218
subst 2193 2194 2170 2217 2219
intro 2220
gen 2221
mp 2173 2191 2222
gen 2223
gen 2224
mp 24 2168 2225
intro 2226
+ 164 5
= 1031 2228
imp 14 2229
all 2230
= 849 2
ind 14
+ 0 5
= 1 2234
refl 2
law 2236
subst 2235 2 1 1609 2237
subst 1587 1 2 2238 855
mp 2232 2233 2239
= 1786 1
s 13
+ 6 17
= 1 2243
spec 11 1 273
spec 10 5 2245
refl 2228
law 2247
subst 2244 2228 2242 2246 2248
= 1786 164
refl 9
law 2251
subst 2250 8 13 273 2252
subst 2241 2242 2228 2249 2253
subst 1046 9 2228 2254 1836
intro 2255
gen 2256
mp 2231 2240 2257
gen 2258
mp 16 2227 2259
intro 2260
+ 6 164
s 1031
= 2262 2263
imp 10 2264
all 2265
+ 164 0
= 2267 850
ind 10
+ 6 0
= 2270 1
subst 963 1 849 2184 986
add0 164
law 2273
subst 2271 164 850 2272 2274
mp 2268 2269 2275
+ 152 6
= 2277 1
s 7
s 1047
= 2280 1
s 9
s 1786
= 2283 164
refl 2282
law 2285
subst 2284 9 1031 2204 2286
= 2280 164
refl 2279
law 2289
subst 2288 7 9 273 2290
subst 2281 2282 2263 2287 2291
addS 6 1
law 2293
subst 2278 2279 2263 2292 2294
intro 2295
gen 2296
mp 2266 2276 2297
gen 2298
mp 12 2261 2299
intro 2300
+ 0 164
= 2302 164
imp 3 2303
all 2304
+ 0 0
= 2306 0
ind 3
add0 0
law 2309
mp 2307 2308 2310
+ 0 6
= 2312 1
s 2
s 2234
= 2315 164
refl 2314
law 2317
subst 2316 2 1 273 2318
addS 0 1
law 2320
subst 2313 2314 164 2319 2321
intro 2322
gen 2323
mp 2305 2311 2324
mp 4 2301 2325"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((((((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → ((((((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → False) → (∃ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)))))) → ((∃ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0))))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))))) → False))) :=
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
