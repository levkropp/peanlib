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
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
= 4 1
bot
imp 5 6
all 7
imp 8 6
v n1
* 10 3
= 11 1
imp 12 6
all 13
imp 14 6
= 3 1
imp 16 6
imp 17 16
imp 15 18
all 19
imp 20 6
imp 9 21
imp 22 6
imp 23 6"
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
= 7 5
bot
imp 88 89
all 90
imp 91 89
imp 92 89
all 93
s 51
+ 95 1
= 96 51
imp 97 89
all 98
imp 99 89
hyp
spec 93 51 101
= 59 51
imp 103 89
all 104
imp 105 89
= 1 51
imp 107 89
imp 108 107
imp 106 109
all 110
imp 111 89
imp 100 112
mp 100 101 101
intro 114
intro 115
mp 113 101 116
intro 117
dne 118
mp 100 102 119
intro 120
intro 121
s 1
= 123 0
nz 1
law 125
+ 5 123
+ 5 0
= 127 128
+ 1 6
+ 1 0
= 130 131
= 6 0
imp 132 133
s 17
+ 1 135
= 136 13
= 135 5
imp 137 138
all 139
spec 46 123 101
spec 140 0 141
spec 134 5 142
+ 17 6
= 144 1
+ 135 5
= 146 1
+ 17 0
= 1 148
add0 5
law 150
refl 128
law 152
subst 149 128 5 151 153
subst 147 5 128 154 101
+ 51 13
= 1 146
+ 51 5
+ 158 1
+ 51 17
+ 160 5
= 161 1
+ 51 8
+ 51 18
+ 51 1
= 164 165
= 25 42
spec 15 5 101
spec 167 1 168
refl 163
law 170
subst 166 8 13 169 171
+ 160 1
+ 51 25
= 173 174
= 159 163
all 176
spec 23 51 101
spec 177 5 178
spec 175 1 179
subst 162 163 156 172 180
= 146 13
= 135 1
+ 5 51
spec 167 51 168
+ 17 51
= 1 186
= 186 1
s 128
s 148
= 190 123
refl 189
law 192
subst 191 128 5 151 193
addS 5 0
law 195
subst 188 189 6 194 196
refl 184
law 198
subst 187 184 6 197 199
subst 183 184 158 185 200
refl 7
law 202
subst 182 6 158 201 203
subst 147 159 156 181 204
subst 157 7 156 205 203
+ 5 165
+ 17 158
= 208 1
+ 17 165
= 210 174
v n3
+ 212 8
+ 212 1
+ 5 214
= 213 215
all 216
spec 34 5 101
spec 217 51 218
spec 211 1 219
subst 209 163 156 172 220
= 144 25
= 6 1
+ 1 51
spec 15 1 101
spec 14 51 225
= 1 184
= 184 1
s 131
= 189 123
add0 1
law 231
refl 229
law 233
subst 230 131 1 232 234
addS 1 0
law 236
subst 228 229 123 235 237
refl 224
law 239
subst 227 224 123 238 240
subst 223 224 165 226 241
refl 127
law 243
subst 222 123 165 242 244
subst 145 207 156 221 245
subst 145 156 7 206 246
subst 145 7 128 155 247
mp 129 143 248
mp 124 126 249
mp 89 101 250
intro 251
gen 252
mp 91 101 253
intro 254
dne 255
intro 256
gen 257
mp 94 122 258
intro 259
* 69 123
* 5 123
* 17 262
= 261 263
imp 84 264
all 265
* 59 0
* 1 0
* 5 268
= 267 269
ind 84
* 69 0
= 272 1
= 0 1
* 5 0
* 17 0
= 276 70
= 1 275
mul0 1
law 279
refl 268
law 281
subst 278 268 0 280 282
refl 275
law 284
subst 277 0 268 283 285
= 1 276
mul0 5
law 288
subst 287 275 0 289 285
subst 274 275 269 286 290
mul0 59
law 292
subst 273 0 269 291 293
mp 270 271 294
* 212 17
* 296 6
= 297 1
+ 82 69
* 296 5
+ 300 296
= 301 1
+ 83 69
* 212 69
+ 304 296
= 305 1
+ 59 5
* 17 307
+ 69 17
* 212 309
* 212 1
= 310 311
* 17 6
= 1 313
mulS 5 1
law 315
refl 262
law 317
subst 314 262 307 316 318
refl 308
law 320
subst 312 307 262 319 321
= 1 310
+ 69 1
* 212 324
+ 304 311
= 325 326
v n4
* 328 8
* 328 5
* 328 1
+ 330 331
= 329 332
all 333
spec 74 17 101
spec 334 59 335
spec 327 5 336
subst 323 308 303 337 321
subst 306 308 263 322 338
+ 1 296
= 301 340
refl 299
law 342
subst 341 82 83 101 343
subst 302 303 263 339 344
mulS 69 1
law 346
subst 298 299 263 345 347
intro 348
gen 349
mp 266 295 350
gen 351
gen 352
mp 87 260 353
intro 354
+ 212 17
* 356 5
= 357 1
* 1 18
* 5 356
= 360 1
* 1 17
+ 362 64
* 5 212
* 5 17
+ 364 365
= 366 1
+ 70 64
* 212 5
+ 369 365
+ 369 1
= 370 371
spec 66 1 101
spec 65 5 373
refl 368
law 375
subst 372 64 59 374 376
+ 1 365
= 366 378
spec 65 17 373
refl 363
law 381
subst 379 362 70 380 382
subst 367 368 77 377 383
* 5 214
+ 364 59
= 385 386
spec 74 1 101
spec 73 17 388
spec 387 5 389
subst 361 363 77 384 390
* 356 1
* 1 356
= 392 393
spec 66 18 101
spec 394 1 395
subst 358 359 77 391 396
gen 397
gen 398
gen 399
mp 81 355 400
intro 401
* 17 127
* 17 123
+ 69 404
= 403 405
imp 72 406
all 407
* 5 131
+ 59 275
= 409 410
ind 72
* 17 128
= 413 1
= 69 1
+ 59 0
+ 69 0
= 417 324
refl 416
law 419
subst 418 0 275 290 420
= 1 417
add0 59
law 423
subst 422 416 59 424 420
subst 415 416 410 421 425
= 413 70
refl 409
law 428
subst 427 131 1 232 429
subst 414 59 410 426 430
mp 411 412 431
* 212 144
= 433 1
* 17 9
s 18
* 212 436
= 437 1
+ 68 17
* 212 18
+ 440 212
= 441 1
+ 71 17
+ 296 369
+ 444 212
= 445 1
+ 70 17
+ 69 447
+ 369 212
+ 296 449
+ 296 1
= 450 451
* 212 6
= 1 453
mulS 17 1
law 455
refl 404
law 457
subst 454 404 447 456 458
refl 448
law 460
subst 452 447 404 459 461
+ 444 1
+ 296 371
= 463 464
* 328 212
+ 466 5
+ 467 1
+ 466 8
= 468 469
all 470
spec 23 69 101
spec 471 70 472
spec 465 17 473
subst 446 448 405 462 474
+ 1 212
= 441 476
refl 439
law 478
subst 477 68 71 101 479
subst 442 443 405 475 480
mulS 17 8
law 482
subst 438 439 405 481 483
= 433 311
addS 5 1
law 486
refl 403
law 488
subst 485 127 9 487 489
subst 434 435 405 484 490
intro 491
gen 492
mp 408 432 493
gen 494
gen 495
mp 75 402 496
intro 497
* 123 5
= 262 499
imp 65 500
all 501
= 268 48
ind 65
= 275 1
* 0 5
= 1 506
spec 49 1 101
refl 48
law 509
subst 507 48 0 508 510
subst 505 0 48 511 280
mp 503 504 512
= 313 1
= 309 1
+ 64 5
* 6 17
= 1 517
spec 62 1 101
spec 61 5 519
refl 499
law 521
subst 518 499 516 520 522
= 309 42
refl 307
law 525
subst 524 59 64 101 526
subst 515 516 499 523 527
subst 514 307 499 528 316
intro 529
gen 530
mp 502 513 531
gen 532
mp 67 498 533
intro 534
* 6 123
+ 262 123
= 536 537
imp 61 538
all 539
* 123 0
+ 268 0
= 541 542
ind 61
* 6 0
= 545 1
+ 275 0
= 1 547
add0 268
law 549
refl 542
law 551
subst 548 542 268 550 552
subst 274 268 542 553 283
mul0 123
law 555
subst 546 0 542 554 556
mp 543 544 557
* 135 6
= 559 1
+ 58 6
* 135 5
+ 562 135
= 563 1
+ 60 6
+ 69 5
+ 566 135
= 567 1
+ 60 5
s 569
+ 566 17
s 571
= 572 1
+ 307 1
s 574
+ 309 5
s 576
= 577 1
+ 307 123
+ 309 6
= 580 130
refl 579
law 582
subst 581 307 262 319 583
= 1 580
addS 307 1
law 586
subst 585 579 575 587 583
subst 578 579 537 584 588
= 572 123
+ 566 1
+ 324 5
= 591 592
+ 296 5
+ 594 1
+ 451 5
= 595 596
all 597
spec 29 59 101
spec 598 1 599
spec 593 5 600
refl 570
law 602
subst 590 569 574 601 603
subst 573 575 537 589 604
addS 60 5
law 606
subst 568 570 537 605 607
= 563 136
refl 561
law 610
subst 609 58 60 101 611
subst 564 565 537 608 612
mulS 6 1
law 614
subst 560 561 537 613 615
intro 616
gen 617
mp 540 558 618
gen 619
mp 63 535 620
intro 621
* 51 123
= 623 123
imp 56 624
all 625
* 51 0
= 627 0
ind 56
mul0 51
law 630
mp 628 629 631
* 51 6
= 633 1
+ 55 51
* 51 5
+ 636 51
= 637 1
+ 55 0
s 639
+ 636 0
s 641
= 642 1
s 55
s 636
= 645 123
refl 644
law 647
subst 646 55 1 101 648
= 642 123
add0 55
law 651
refl 640
law 653
subst 650 639 55 652 654
subst 643 644 123 649 655
addS 55 0
law 657
subst 638 640 123 656 658
mulS 51 1
law 660
subst 634 635 123 659 661
intro 662
gen 663
mp 626 632 664
mp 57 622 665
intro 666
* 5 51
= 668 1
+ 268 1
+ 275 5
= 671 1
spec 3 1 101
= 671 13
refl 670
law 675
subst 674 268 0 280 676
subst 672 2 1 673 677
mulS 1 0
law 679
subst 669 670 1 678 680
gen 681
mp 54 667 682
intro 683
* 0 123
= 685 0
imp 49 686
all 687
* 0 0
= 689 0
ind 49
mul0 0
law 692
mp 690 691 693
* 0 6
= 695 1
+ 48 0
+ 506 0
= 698 1
add0 48
law 700
subst 699 48 0 101 701
mulS 0 1
law 703
subst 696 697 0 702 704
intro 705
gen 706
mp 688 694 707
mp 50 684 708
intro 709
= 214 25
= 212 17
imp 711 712
+ 328 1
= 714 8
= 328 5
imp 715 716
all 717
spec 40 17 101
spec 718 5 719
spec 713 1 720
+ 212 5
= 722 1
+ 5 212
= 724 1
spec 14 5 225
subst 725 13 8 726 101
= 214 476
spec 15 17 101
spec 728 1 729
subst 723 42 8 727 730
mp 36 721 731
intro 732
gen 733
gen 734
gen 735
mp 47 710 736
intro 737
+ 17 123
= 739 127
imp 740 37
imp 38 741
all 742
= 128 131
= 5 1
imp 744 745
ind 38
= 17 1
= 148 1
subst 749 131 1 232 101
subst 748 128 1 750 154
intro 751
mp 746 747 752
s 25
= 754 9
inj 25 8
law 756
s 722
= 758 1
+ 212 6
= 760 1
subst 761 127 9 487 101
= 1 760
addS 17 1
law 764
refl 739
law 766
subst 763 739 754 765 767
subst 759 739 9 762 768
mp 755 757 769
mp 36 101 770
intro 771
intro 772
gen 773
mp 743 753 774
gen 775
gen 776
mp 41 738 777
intro 778
+ 212 18
= 780 1
+ 356 5
= 782 1
+ 5 17
+ 784 1
+ 17 212
+ 786 1
+ 17 214
= 787 788
+ 722 1
= 790 213
all 791
spec 23 5 101
spec 792 17 793
spec 789 1 794
= 782 13
spec 728 5 729
refl 19
law 798
subst 796 18 784 797 799
subst 783 785 31 795 800
= 1 782
+ 356 1
+ 212 25
= 803 804
+ 328 5
+ 806 1
+ 328 8
= 807 808
all 809
spec 23 17 101
spec 810 5 811
spec 805 1 812
subst 802 19 20 813 799
subst 781 19 31 801 814
gen 815
gen 816
gen 817
mp 35 779 818
intro 819
+ 17 13
+ 722 17
= 1 822
spec 810 1 811
spec 791 5 824
refl 26
law 826
subst 823 26 821 825 827
= 780 214
refl 20
law 830
subst 829 8 13 169 831
subst 781 821 26 828 832
subst 783 20 26 833 813
gen 834
gen 835
gen 836
mp 30 820 837
intro 838
+ 18 123
+ 17 127
= 840 841
imp 21 842
all 843
+ 8 0
+ 5 131
= 845 846
ind 21
+ 18 0
= 849 1
= 18 25
= 1 128
refl 131
law 853
subst 852 131 1 232 854
refl 8
law 856
subst 851 1 131 855 857
add0 8
law 859
subst 850 8 846 858 860
mp 847 848 861
+ 356 6
= 863 1
s 19
s 782
= 866 1
s 20
s 780
= 869 1
+ 17 9
+ 212 436
= 872 214
= 1 144
subst 874 127 9 487 244
refl 871
law 876
subst 873 9 127 875 877
= 1 872
addS 17 8
law 880
subst 879 871 868 881 877
subst 870 871 841 878 882
= 866 123
refl 865
law 885
subst 884 19 20 101 886
subst 867 868 841 883 887
addS 18 1
law 889
subst 864 865 841 888 890
intro 891
gen 892
mp 844 862 893
gen 894
gen 895
mp 24 839 896
intro 897
+ 123 5
= 127 899
imp 14 900
all 901
= 131 2
ind 14
= 128 1
+ 0 5
= 1 906
refl 2
law 908
subst 907 2 1 673 909
subst 905 1 2 910 232
mp 903 904 911
= 436 1
s 13
+ 6 17
= 1 915
spec 11 1 101
spec 10 5 917
refl 899
law 919
subst 916 899 914 918 920
= 436 123
refl 9
law 923
subst 922 8 13 101 924
subst 913 914 899 921 925
subst 145 9 899 926 487
intro 927
gen 928
mp 902 912 929
gen 930
mp 16 898 931
intro 932
+ 6 123
s 127
= 934 935
imp 10 936
all 937
+ 123 0
= 939 229
ind 10
+ 6 0
= 942 1
= 6 123
refl 123
law 945
subst 944 1 131 855 946
add0 123
law 948
subst 943 123 229 947 949
mp 940 941 950
+ 135 6
= 952 1
s 7
s 146
= 955 1
s 9
s 436
= 958 123
refl 957
law 960
subst 959 9 127 875 961
= 955 123
refl 954
law 964
subst 963 7 9 101 965
subst 956 957 935 962 966
addS 6 1
law 968
subst 953 954 935 967 969
intro 970
gen 971
mp 938 951 972
gen 973
mp 12 933 974
intro 975
+ 0 123
= 977 123
imp 3 978
all 979
+ 0 0
= 981 0
ind 3
add0 0
law 984
mp 982 983 985
+ 0 6
= 987 1
s 2
s 906
= 990 123
refl 989
law 992
subst 991 2 1 101 993
addS 0 1
law 995
subst 988 989 123 994 996
intro 997
gen 998
mp 980 986 999
mp 4 976 1000"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ 0)) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ 0)) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ 0))))) → False)) → False) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ 0))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ 0))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ 0)))))) → False) :=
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
