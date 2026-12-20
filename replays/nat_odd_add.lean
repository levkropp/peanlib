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
  peanis_table% "v n2
v n1
+ 0 1
z
s 3
s 4
v n0
* 5 6
+ 7 4
= 2 8
bot
imp 9 10
all 11
imp 12 10
= 0 8
imp 14 10
all 15
imp 16 10
+ 6 6
= 1 18
imp 19 10
all 20
imp 21 10
imp 17 22
imp 22 17
imp 24 10
imp 23 25
imp 26 10
imp 13 27
imp 27 13
imp 29 10
imp 28 30
imp 31 10
all 32
all 33"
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
imp 219 196
all 220
= 215 6
imp 222 83
all 223
imp 224 83
all 225
s 111
= 7 227
imp 228 83
all 229
imp 230 83
* 227 1
+ 232 5
= 233 17
imp 234 83
all 235
imp 236 83
imp 237 83
imp 231 238
imp 239 83
imp 240 83
all 241
imp 242 83
all 243
all 244
= 7 111
imp 246 83
all 247
imp 248 83
+ 69 1
= 250 111
imp 251 83
imp 249 252
imp 253 83
imp 254 83
all 255
imp 256 83
imp 257 83
all 258
imp 259 83
imp 219 260
all 261
all 262
= 17 0
= 5 0
imp 264 265
= 215 111
imp 267 83
all 268
imp 269 83
= 7 126
imp 271 83
all 272
imp 273 83
* 111 17
+ 275 1
= 276 126
imp 277 83
imp 274 278
imp 279 83
imp 280 83
all 281
imp 282 83
imp 270 283
imp 284 83
imp 266 285
imp 286 83
imp 254 287
all 288
all 289
all 290
all 291
imp 265 190
= 215 17
imp 294 83
all 295
imp 296 83
imp 297 257
imp 298 83
imp 293 299
imp 300 83
imp 301 83
all 302
imp 303 83
all 304
all 305
= 1 111
imp 264 307
* 111 1
+ 309 5
= 310 126
imp 311 83
all 312
imp 313 83
imp 314 83
imp 249 315
imp 316 83
imp 270 317
imp 318 83
imp 308 319
imp 320 83
imp 254 321
all 322
all 323
all 324
all 325
= 1 17
imp 265 327
= 7 17
imp 329 83
all 330
imp 331 83
+ 70 5
= 333 111
imp 334 83
all 335
imp 336 83
imp 337 83
imp 332 338
imp 339 83
imp 297 340
imp 341 83
imp 328 342
imp 343 83
imp 344 83
all 345
imp 346 83
all 347
all 348
imp 172 107
all 350
all 351
s 51
= 353 0
= 1 5
imp 354 355
= 215 353
imp 357 83
all 358
imp 359 83
= 7 353
imp 361 83
all 362
imp 363 83
* 353 1
+ 365 5
= 366 17
imp 367 83
all 368
imp 369 83
imp 370 83
imp 364 371
imp 372 83
imp 360 373
imp 374 83
imp 356 375
imp 376 83
= 1 51
imp 191 378
imp 377 379
all 380
all 381
+ 1 1
= 5 383
imp 384 83
all 385
imp 386 83
= 365 5
imp 388 83
all 389
imp 390 83
imp 387 391
imp 391 387
imp 393 83
imp 392 394
imp 395 83
all 396
= 8 0
imp 398 83
all 399
imp 400 83
imp 401 190
all 402
= 309 17
imp 404 83
all 405
imp 406 83
= 309 18
imp 408 83
all 409
imp 410 83
= 309 5
imp 412 83
all 413
imp 414 83
imp 411 415
imp 407 416
all 417
all 418
all 419
imp 411 407
imp 415 421
all 422
all 423
all 424
+ 17 147
+ 0 309
= 426 427
imp 428 83
all 429
imp 430 83
imp 431 83
all 432
imp 433 83
= 70 5
imp 435 83
all 436
imp 437 83
imp 434 438
all 439
all 440
* 126 5
+ 111 442
* 126 1
+ 17 444
= 443 445
imp 446 83
all 447
imp 448 83
imp 449 83
all 450
imp 451 83
+ 17 442
+ 111 444
= 453 454
imp 455 83
all 456
imp 457 83
imp 458 83
all 459
imp 460 83
imp 452 461
all 462
all 463
all 464
imp 199 332
all 466
all 467
s 126
+ 469 1
v n5
s 471
= 470 472
imp 473 83
all 474
imp 475 83
* 469 5
+ 477 111
= 478 471
* 469 1
+ 480 17
= 481 471
imp 482 203
imp 479 483
imp 476 484
all 485
all 486
all 487
all 488
all 489
all 490
+ 227 1
= 492 471
imp 493 83
all 494
imp 495 83
* 126 111
+ 497 17
= 498 471
imp 499 83
imp 496 500
imp 501 83
= 7 471
imp 503 83
all 504
imp 505 83
+ 442 1
= 507 471
imp 508 83
imp 506 509
imp 510 83
= 111 5
= 17 1
imp 513 83
imp 512 514
imp 515 83
imp 511 516
imp 502 517
all 518
all 519
all 520
all 521
all 522
all 523
imp 321 254
imp 287 525
imp 270 526
all 527
all 528
all 529
all 530
imp 321 251
imp 287 532
all 533
all 534
all 535
all 536
+ 126 309
= 426 538
imp 539 83
all 540
imp 541 83
imp 542 83
all 543
imp 544 83
imp 344 545
all 546
all 547
all 548
= 25 69
imp 550 83
all 551
imp 552 83
imp 219 553
all 554
all 555
imp 191 107
imp 438 557
all 558
all 559
+ 17 126
* 471 5
+ 561 562
+ 17 111
* 471 1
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
imp 438 434
all 593
all 594
+ 111 17
+ 596 444
= 443 597
imp 598 83
all 599
imp 600 83
imp 601 83
all 602
imp 603 83
imp 604 415
imp 415 604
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
imp 452 618
all 619
all 620
all 621
+ 5 111
= 168 623
imp 624 83
all 625
imp 626 83
imp 627 107
imp 452 628
all 629
all 630
all 631
= 168 111
imp 633 83
all 634
imp 635 83
imp 249 103
imp 636 637
imp 452 638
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
+ 17 309
= 426 665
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
= 215 471
imp 695 83
all 696
imp 697 83
= 168 471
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
imp 692 327
+ 565 5
= 716 111
imp 717 83
all 718
imp 719 83
imp 720 83
imp 506 721
imp 722 83
imp 698 723
imp 724 83
imp 715 725
imp 726 83
v n6
* 728 5
+ 471 729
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
imp 264 693
+ 309 17
= 753 126
imp 754 83
all 755
imp 756 83
imp 757 83
imp 636 758
imp 759 83
imp 270 760
imp 761 83
imp 752 762
imp 763 83
imp 321 103
imp 764 765
all 766
all 767
all 768
all 769
= 333 0
imp 771 83
all 772
imp 773 83
imp 774 83
imp 332 775
imp 776 83
imp 297 777
imp 778 83
imp 293 779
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
imp 344 793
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
imp 265 307
= 333 126
imp 808 83
all 809
imp 810 83
imp 811 83
imp 332 812
imp 813 83
imp 297 814
imp 815 83
imp 807 816
imp 817 83
imp 818 327
all 819
imp 185 820
imp 806 821
all 822
all 823
all 824
imp 377 190
all 826
imp 387 827
imp 827 387
imp 829 83
imp 828 830
imp 831 83
all 832
imp 387 83
imp 377 378
all 835
imp 834 836
imp 836 834
imp 838 83
imp 837 839
imp 840 83
all 841
* 353 5
+ 843 51
= 365 844
imp 845 83
all 846
all 847
imp 847 83
imp 849 83
all 850
= 844 383
imp 852 83
all 853
imp 854 83
imp 855 83
all 856
+ 365 51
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
= 17 383
imp 869 83
all 870
imp 871 83
imp 872 387
imp 387 872
imp 874 83
imp 873 875
imp 876 83
imp 877 83
= 17 858
imp 879 83
all 880
imp 881 83
imp 882 387
imp 387 882
imp 884 83
imp 883 885
imp 886 83
imp 878 887
imp 887 878
imp 889 83
imp 888 890
imp 891 83
all 892
all 893
+ 111 843
+ 17 365
= 895 896
imp 897 83
all 898
imp 899 83
imp 900 83
all 901
imp 902 83
imp 903 877
imp 877 903
imp 905 83
imp 904 906
imp 907 83
all 908
all 909
+ 132 562
+ 596 565
= 911 912
imp 913 83
all 914
imp 915 83
imp 916 83
all 917
imp 918 83
imp 919 582
all 920
all 921
all 922
all 923
imp 582 919
all 925
all 926
all 927
all 928
= 18 383
imp 930 83
all 931
imp 932 83
imp 933 877
imp 877 933
imp 935 83
imp 934 936
imp 937 83
all 938
all 939
= 18 858
imp 941 83
all 942
imp 943 83
imp 887 944
imp 944 887
hyp
= 111 383
imp 948 83
all 949
imp 950 83
imp 951 387
imp 387 951
imp 953 83
imp 952 954
imp 955 83
imp 956 83
= 111 858
imp 958 83
all 959
imp 960 83
imp 961 387
imp 387 961
imp 963 83
imp 962 964
imp 965 83
imp 957 966
imp 966 957
imp 968 83
imp 967 969
imp 970 83
spec 893 5 947
spec 971 1 972
mp 888 947 947
intro 974
intro 975
mp 891 973 976
intro 977
dne 978
imp 933 83
imp 980 944
imp 944 980
imp 982 83
imp 981 983
spec 867 8 947
mp 982 947 947
intro 986
intro 987
mp 984 985 988
intro 989
dne 990
mp 944 991 947
= 134 383
imp 993 83
all 994
imp 995 83
imp 996 956
imp 956 996
imp 998 83
imp 997 999
imp 1000 83
spec 939 5 947
spec 1001 1 1002
mp 935 947 947
intro 1004
intro 1005
mp 937 1003 1006
intro 1007
dne 1008
mp 877 1009 947
mp 933 992 1010
intro 1011
mp 878 979 1012
intro 1013
mp 946 947 1014
mp 981 947 947
intro 1016
intro 1017
mp 984 985 1018
intro 1019
dne 1020
mp 889 947 947
intro 1022
intro 1023
mp 891 973 1024
intro 1025
dne 1026
mp 887 1027 947
mp 934 947 947
intro 1029
intro 1030
mp 937 1003 1031
intro 1032
dne 1033
mp 933 1034 947
mp 877 1028 1035
intro 1036
mp 980 1021 1037
intro 1038
mp 945 1015 1039
intro 1040
gen 1041
gen 1042
intro 1043
+ 126 843
= 1045 896
imp 1046 83
all 1047
imp 1048 83
imp 1049 83
all 1050
imp 1051 83
imp 1052 956
imp 956 1052
imp 1054 83
imp 1053 1055
imp 1056 83
spec 909 5 947
spec 1057 1 1058
mp 904 947 947
intro 1060
intro 1061
mp 907 1059 1062
intro 1063
dne 1064
+ 596 843
+ 17 17
+ 1067 365
= 1066 1068
imp 1069 83
all 1070
imp 1071 83
imp 1072 83
all 1073
imp 1074 83
+ 132 843
+ 596 365
= 1076 1077
imp 1078 83
all 1079
imp 1080 83
imp 1081 83
all 1082
imp 1083 83
+ 111 365
= 1045 1085
imp 1086 83
all 1087
imp 1088 83
imp 1089 83
all 1090
imp 1091 83
imp 1084 1092
+ 471 17
+ 1094 843
= 1095 1077
imp 1096 83
all 1097
imp 1098 83
imp 1099 83
all 1100
imp 1101 83
+ 471 843
= 1103 1085
imp 1104 83
all 1105
imp 1106 83
imp 1107 83
all 1108
imp 1109 83
imp 1102 1110
all 1111
all 1093
all 1113
spec 923 353 947
spec 1114 5 1115
spec 1112 1 1116
spec 1093 1 1117
+ 0 843
= 1119 1068
imp 1120 83
all 1121
imp 1122 83
imp 1123 83
all 1124
imp 1125 83
+ 0 365
= 1066 1127
imp 1128 83
all 1129
imp 1130 83
imp 1131 83
all 1132
imp 1133 83
+ 126 111
+ 1135 843
= 1136 1127
imp 1137 83
all 1138
imp 1139 83
imp 1140 83
all 1141
imp 1142 83
= 1119 896
imp 1144 83
all 1145
imp 1146 83
imp 1147 83
all 1148
imp 1149 83
= 1136 896
imp 1151 83
all 1152
imp 1153 83
imp 1154 83
all 1155
imp 1156 83
imp 1150 1157
imp 1143 1158
+ 471 126
+ 1160 843
= 1161 1085
imp 1162 83
all 1163
imp 1164 83
imp 1165 83
all 1166
imp 1167 83
= 1161 896
imp 1169 83
all 1170
imp 1171 83
imp 1172 83
all 1173
imp 1174 83
imp 903 1175
imp 1168 1176
all 1177
imp 903 1052
imp 1092 1179
all 1180
all 1181
spec 663 353 947
spec 1182 8 1183
spec 1178 0 1184
spec 1159 383 1185
= 365 18
imp 1187 83
all 1188
imp 1189 83
+ 17 843
= 1191 1127
imp 1192 83
all 1193
imp 1194 83
imp 1195 83
all 1196
imp 1197 83
imp 391 1198
spec 594 353 947
spec 1199 8 1200
imp 933 1190
imp 1190 933
imp 1203 83
imp 1202 1204
spec 396 8 947
mp 1202 947 947
intro 1207
intro 1208
mp 1205 1206 1209
intro 1210
dne 1211
mp 933 1212 947
mp 1190 1201 1213
mp 1134 1186 1214
+ 1067 843
= 1216 1127
imp 1217 83
all 1218
imp 1219 83
imp 1220 83
all 1221
imp 1222 83
+ 111 111
+ 1224 843
= 1225 896
imp 1226 83
all 1227
imp 1228 83
imp 1229 83
all 1230
imp 1231 83
+ 1224 365
= 1191 1233
imp 1234 83
all 1235
imp 1236 83
imp 1237 83
all 1238
imp 1239 83
imp 1232 1240
= 1191 1085
imp 1242 83
all 1243
imp 1244 83
imp 1245 83
all 1246
imp 1247 83
imp 903 1248
all 1249
spec 464 353 947
spec 1250 383 1251
spec 1241 0 1252
+ 5 5
= 365 1254
imp 1255 83
all 1256
imp 1257 83
spec 1199 383 1200
= 1254 383
imp 1260 83
all 1261
imp 1262 83
imp 1263 1258
imp 1258 1263
imp 1265 83
imp 1264 1266
spec 396 383 947
mp 1264 947 947
intro 1269
intro 1270
mp 1267 1268 1271
intro 1272
dne 1273
= 383 383
spec 1261 1 947
refl 383
law 1277
mp 1275 1276 1278
intro 1279
mp 1263 1274 1280
mp 1258 1259 1281
mp 1223 1253 1282
mp 1126 1215 1283
mp 1075 1118 1284
mp 903 1065 1285
intro 1286
mp 934 947 1287
mp 1203 947 947
intro 1289
intro 1290
mp 1205 1206 1291
intro 1292
dne 1293
imp 1198 391
spec 440 353 947
spec 1295 8 1296
= 1136 1233
imp 1298 83
all 1299
imp 1300 83
imp 1301 83
all 1302
imp 1303 83
imp 1232 1157
imp 1304 1305
spec 1178 383 1184
spec 1306 0 1307
imp 1092 1084
imp 1110 1102
all 1310
all 1309
all 1312
spec 928 353 947
spec 1313 5 1314
spec 1311 1 1315
spec 1309 1 1316
mp 905 947 947
intro 1318
intro 1319
mp 907 1059 1320
intro 1321
dne 1322
mp 877 1323 947
mp 903 1317 1324
mp 1075 1308 1325
mp 1223 1326 1282
mp 1134 1297 1327
mp 1190 1294 1328
intro 1329
mp 935 1288 1330
intro 1331
gen 1332
gen 1333
mp 940 1044 1334
intro 1335
+ 471 111
+ 1337 729
+ 1135 731
= 1338 1339
imp 1340 83
all 1341
imp 1342 83
imp 1343 83
all 1344
imp 1345 83
+ 728 126
v n7
* 1348 5
+ 1347 1349
* 1348 1
+ 1160 1351
= 1350 1352
imp 1353 83
all 1354
imp 1355 83
imp 1356 83
all 1357
imp 1358 83
* 728 17
+ 1337 1360
= 1361 1339
imp 1362 83
all 1363
imp 1364 83
spec 1357 5 947
spec 1363 1 947
= 1361 1
+ 574 17
+ 471 1360
+ 1370 111
= 1371 1
+ 575 17
+ 126 729
+ 1374 111
= 1375 1
* 1 471
+ 1377 564
+ 1135 729
= 1 1379
= 1379 1
+ 564 1377
+ 111 126
* 5 728
+ 1383 1384
= 1385 1
+ 1377 111
+ 17 1387
+ 1384 1
+ 111 1389
+ 1384 112
= 1390 1391
+ 126 8
+ 5 127
= 1393 1394
all 1395
spec 34 17 947
spec 1396 1377 1397
spec 1392 111 1398
+ 111 1377
+ 17 1400
+ 126 1384
+ 111 1402
= 1403 112
+ 1 126
= 127 1405
spec 15 111 947
spec 1406 1377 1407
refl 1401
law 1409
subst 1404 1400 1387 1408 1410
+ 1383 1
+ 111 127
= 1412 1413
+ 126 5
+ 1415 1
= 1416 1393
all 1417
spec 23 17 947
spec 1418 111 1419
spec 1414 1377 1420
subst 1386 1401 1388 1411 1421
subst 1386 1388 1378 1399 1422
+ 1383 729
= 1424 1412
* 1 728
= 731 1426
spec 66 471 947
spec 1427 1 1428
refl 566
law 1430
subst 1425 565 1377 1429 1431
+ 1 729
= 1379 1433
spec 1406 17 1407
refl 912
law 1436
subst 1434 596 564 1435 1437
subst 1381 566 1382 1432 1438
subst 1381 1382 1378 1423 1439
subst 1380 912 1378 1440 1437
+ 1387 17
+ 1384 126
+ 1443 111
= 1444 1
+ 1377 596
+ 1384 1135
= 1447 1389
refl 1446
law 1449
subst 1448 596 564 1435 1450
+ 1443 1
+ 1384 127
= 1452 1453
* 17 1348
+ 1455 5
+ 1456 1
+ 1455 8
= 1457 1458
all 1459
spec 23 1377 947
spec 1460 111 1461
spec 1454 17 1462
subst 1445 1446 1378 1451 1463
+ 1 111
= 1375 1465
= 1374 1
= 1374 127
refl 575
law 1469
subst 1468 565 1377 1429 1470
subst 1467 1400 1387 1408 1471
refl 1373
law 1473
subst 1466 575 1387 1472 1474
subst 1376 1442 1378 1464 1475
subst 1376 1378 912 1441 1476
= 1371 1465
refl 1369
law 1479
subst 1478 574 575 947 1480
subst 1372 1373 912 1477 1481
* 5 471
+ 1483 561
= 1 1371
+ 1483 126
+ 1486 17
* 17 728
+ 1488 471
+ 1489 111
= 1490 1
+ 1483 132
+ 1488 1337
+ 1488 1
= 1493 1494
+ 471 1
+ 1 471
= 1496 1497
spec 15 126 947
spec 1498 17 1499
refl 1492
law 1501
subst 1495 132 561 1500 1502
+ 1489 1
+ 1488 1496
= 1504 1505
* 111 1348
+ 1507 5
+ 1508 1
+ 1507 8
= 1509 1510
all 1511
spec 23 1483 947
spec 1512 126 1513
spec 1506 17 1514
subst 1491 1492 1484 1503 1515
= 1370 1
+ 126 1483
spec 1498 1483 1499
= 1370 1496
spec 1427 5 1428
refl 574
law 1522
subst 1520 562 1483 1521 1523
subst 1517 1518 1486 1519 1524
subst 1478 574 1486 1525 1480
subst 1372 1487 1484 1516 1526
subst 1485 1369 1484 1527 1480
+ 561 1483
+ 111 471
+ 1530 1488
= 1531 1
+ 17 1486
+ 111 1494
+ 1488 112
= 1534 1535
spec 1396 1483 1397
spec 1536 126 1537
+ 17 1518
+ 471 1488
+ 111 1540
= 1541 112
refl 1539
law 1543
subst 1542 1518 1486 1519 1544
+ 1530 1
+ 111 1496
= 1546 1547
spec 1418 126 1419
spec 1548 1483 1549
subst 1532 1539 1533 1545 1550
subst 1532 1533 1484 1538 1551
+ 1530 1360
= 1553 1546
refl 563
law 1555
subst 1554 562 1483 1521 1556
+ 1 1360
= 1361 1558
refl 911
law 1560
subst 1559 132 561 1500 1561
subst 1368 563 1529 1557 1562
subst 1368 1529 1484 1552 1563
subst 1368 1484 1369 1528 1564
subst 1368 1369 912 1482 1565
mp 913 1367 1566
intro 1567
mp 1365 1366 1568
intro 1569
mp 1359 947 1570
intro 1571
gen 1572
mp 578 947 1573
intro 1574
dne 1575
mp 1346 947 1576
intro 1577
gen 1578
mp 581 947 1579
intro 1580
dne 1581
intro 1582
gen 1583
gen 1584
gen 1585
gen 1586
mp 929 1336 1587
intro 1588
+ 728 1349
+ 471 1351
= 1590 1591
imp 1592 83
all 1593
imp 1594 83
imp 1595 83
all 1596
imp 1597 83
= 1370 732
imp 1599 83
all 1600
imp 1601 83
spec 1596 5 947
spec 1600 1 947
+ 17 574
+ 17 575
= 1605 1606
+ 1 1370
+ 1 1374
= 1608 1609
= 1370 1374
imp 1610 1611
* 1348 111
+ 728 1613
+ 1 1614
= 1615 13
= 1614 5
imp 1616 1617
all 1618
spec 46 574 947
spec 1619 575 1620
spec 1612 17 1621
+ 111 1370
= 1623 1
+ 111 1374
= 1 1625
= 1625 1
= 1625 112
refl 1606
law 1629
subst 1628 575 1387 1472 1630
subst 1627 1388 1378 1399 1631
subst 1626 1606 1378 1632 1630
subst 1381 1378 1606 1633 1440
subst 1368 912 1606 1634 947
= 1 1361
subst 1636 911 1484 1564 1561
= 1623 112
refl 1605
law 1639
subst 1638 574 1486 1525 1640
subst 1624 1533 1484 1538 1641
subst 1624 1484 911 1637 1642
subst 1624 911 1606 1635 1643
mp 1607 1622 1644
mp 576 1604 1645
intro 1646
mp 1602 1603 1647
intro 1648
mp 1598 947 1649
intro 1650
gen 1651
mp 915 947 1652
intro 1653
dne 1654
mp 739 947 1655
intro 1656
gen 1657
mp 918 947 1658
intro 1659
dne 1660
intro 1661
gen 1662
gen 1663
gen 1664
gen 1665
mp 924 1589 1666
intro 1667
spec 396 1 947
mp 393 947 947
intro 1670
intro 1671
mp 395 1669 1672
intro 1673
dne 1674
spec 1295 1 1296
= 895 1127
imp 1677 83
all 1678
imp 1679 83
imp 1680 83
all 1681
imp 1682 83
+ 126 365
= 895 1684
imp 1685 83
all 1686
imp 1687 83
imp 1688 83
all 1689
imp 1690 83
imp 1052 903
imp 1691 1692
spec 1182 1 1183
spec 1181 5 1694
spec 1693 0 1695
= 1191 1684
imp 1697 83
all 1698
imp 1699 83
imp 1700 83
all 1701
imp 1702 83
imp 1052 1703
spec 1250 5 1251
spec 1704 1 1705
mp 903 1706 947
mp 1248 1696 1707
= 365 17
imp 1709 83
all 1710
imp 1711 83
spec 1199 5 1200
imp 872 1712
imp 1712 872
imp 1715 83
imp 1714 1716
spec 396 5 947
mp 1714 947 947
intro 1719
intro 1720
mp 1717 1718 1721
intro 1722
dne 1723
mp 872 1724 947
mp 1712 1713 1725
mp 1683 1708 1726
mp 1198 1676 1727
mp 391 1675 1728
intro 1729
mp 873 947 1730
mp 1715 947 947
intro 1732
intro 1733
mp 1717 1718 1734
intro 1735
dne 1736
spec 1295 5 1296
= 1103 896
imp 1739 83
all 1740
imp 1741 83
imp 1742 83
all 1743
imp 1744 83
imp 903 1745
imp 1110 1746
all 1747
spec 1182 5 1183
spec 1748 1 1749
spec 1180 0 1750
spec 1250 1 1251
spec 1249 5 1752
mp 1248 1753 1707
mp 903 1751 1754
spec 1199 1 1200
mp 392 947 947
intro 1757
intro 1758
mp 395 1669 1759
intro 1760
dne 1761
mp 387 1762 947
mp 391 1756 1763
mp 1198 1755 1764
mp 1683 1738 1765
mp 1712 1737 1766
intro 1767
mp 874 1731 1768
intro 1769
intro 1770
mp 904 947 1771
imp 872 83
+ 51 843
= 1774 896
imp 1775 83
all 1776
imp 1777 83
imp 1778 83
all 1779
imp 1780 83
+ 51 365
= 895 1782
imp 1783 83
all 1784
imp 1785 83
imp 1786 83
all 1787
imp 1788 83
= 1045 1782
imp 1790 83
all 1791
imp 1792 83
imp 1793 83
all 1794
imp 1795 83
imp 1781 1052
imp 1796 1797
spec 1748 51 1749
spec 1798 1 1799
imp 354 327
= 366 111
imp 1802 83
all 1803
imp 1804 83
imp 1805 83
imp 364 1806
imp 1807 83
imp 360 1808
imp 1809 83
imp 1801 1810
imp 1811 83
imp 1812 83
all 1813
imp 818 83
all 1815
imp 1816 83
spec 348 5 947
spec 1817 353 1818
imp 354 307
= 366 126
imp 1821 83
all 1822
imp 1823 83
imp 1824 83
imp 364 1825
imp 1826 83
imp 360 1827
imp 1828 83
imp 1820 1829
imp 1830 83
imp 1831 378
imp 951 83
all 1832
imp 1833 1834
imp 1834 1833
imp 1836 83
imp 1835 1837
spec 841 17 947
mp 1835 947 947
intro 1840
intro 1841
mp 1838 1839 1842
intro 1843
dne 1844
mp 1833 1845 947
spec 1832 1 1846
mp 1812 1847 947
spec 1249 17 1752
+ 471 365
= 1191 1850
imp 1851 83
all 1852
imp 1853 83
imp 1854 83
all 1855
imp 1856 83
imp 1831 1857
= 1 126
imp 265 1859
= 333 471
imp 1861 83
all 1862
imp 1863 83
imp 1864 83
imp 332 1865
imp 1866 83
imp 297 1867
imp 1868 83
imp 1860 1869
imp 1870 83
+ 728 309
= 426 1872
imp 1873 83
all 1874
imp 1875 83
imp 1876 83
all 1877
imp 1878 83
imp 1871 1879
all 1880
spec 548 17 947
spec 1881 353 1882
spec 1858 1 1883
mp 1812 1884 947
mp 1703 1849 1885
subst 1745 1 51 1848 1886
mp 1796 947 1887
intro 1888
gen 1889
mp 1814 1819 1890
intro 1891
dne 1892
mp 1789 1800 1893
= 1191 1782
imp 1895 83
all 1896
imp 1897 83
imp 1898 83
all 1899
imp 1900 83
spec 1249 51 1752
imp 377 83
all 1903
spec 348 1 947
spec 347 353 1905
imp 1812 378
all 1907
imp 1773 1908
imp 1908 1773
imp 1910 83
imp 1909 1911
spec 841 5 947
mp 1909 947 947
intro 1914
intro 1915
mp 1912 1913 1916
intro 1917
dne 1918
imp 951 872
imp 872 951
imp 1921 83
imp 1920 1922
mp 1921 947 947
intro 1924
intro 1925
mp 1923 947 1926
intro 1927
dne 1928
mp 872 1929 947
mp 951 947 1930
intro 1931
mp 1773 1919 1932
spec 1907 1 1933
mp 377 1934 947
imp 1812 1703
+ 471 309
= 426 1937
imp 1938 83
all 1939
imp 1940 83
imp 1941 83
all 1942
imp 1943 83
imp 818 1944
all 1945
spec 548 5 947
spec 1946 353 1947
spec 1936 1 1948
mp 377 1949 947
mp 1248 1753 1950
subst 1052 1 51 1935 1951
mp 1789 947 1952
intro 1953
gen 1954
mp 1904 1906 1955
intro 1956
dne 1957
mp 1901 1902 1958
mp 1781 1894 1959
mp 903 947 1960
intro 1961
= 1045 1127
imp 1963 83
all 1964
imp 1965 83
imp 1966 83
all 1967
imp 1968 83
imp 1150 1052
imp 1969 1970
spec 1748 0 1749
spec 1971 1 1972
mp 1683 1973 1726
spec 1249 0 1752
mp 873 947 947
intro 1976
intro 1977
mp 876 947 1978
intro 1979
dne 1980
mp 872 1981 947
mp 387 1762 1982
mp 391 1756 1983
mp 1198 1975 1984
mp 1150 1974 1985
mp 903 947 1986
intro 1987
mp 1773 1962 1988
intro 1989
dne 1990
intro 1991
mp 905 1772 1992
intro 1993
gen 1994
gen 1995
mp 910 1668 1996
intro 1997
imp 1773 882
imp 882 1773
imp 2000 83
imp 1999 2001
spec 867 5 947
mp 2000 947 947
intro 2004
intro 2005
mp 2002 2003 2006
intro 2007
dne 2008
mp 882 2009 947
mp 872 2010 947
intro 2011
dne 2012
intro 2013
mp 873 947 2014
mp 387 947 947
intro 2016
dne 2017
intro 2018
mp 874 2015 2019
intro 2020
mp 877 947 2021
intro 2022
dne 2023
intro 2024
mp 883 947 2025
mp 1999 947 947
intro 2027
intro 2028
mp 2002 2003 2029
intro 2030
dne 2031
intro 947
mp 873 947 2033
mp 874 2034 2033
intro 2035
mp 877 947 2036
intro 2037
mp 1773 2032 2038
intro 2039
mp 884 2026 2040
intro 2041
intro 2042
mp 888 947 2043
mp 874 947 947
intro 2045
intro 2046
mp 876 947 2047
intro 2048
dne 2049
mp 883 947 947
intro 2051
intro 2052
mp 886 947 2053
intro 2054
dne 2055
mp 1773 2032 947
mp 882 2056 2057
mp 387 2050 2058
mp 872 947 2059
mp 83 947 2060
intro 2061
mp 884 947 947
intro 2063
intro 2064
mp 886 947 2065
intro 2066
dne 2067
mp 387 2068 1982
mp 882 2009 2069
mp 872 2070 947
mp 83 947 2071
intro 2072
mp 1773 2062 2073
intro 2074
dne 2075
intro 2076
intro 2077
mp 889 2044 2078
intro 2079
gen 2080
gen 2081
mp 894 1998 2082
intro 2083
imp 354 190
+ 843 1
= 2086 17
imp 2087 83
imp 364 2088
imp 2089 83
imp 2090 83
all 2091
imp 2092 83
imp 360 2093
imp 2094 83
imp 2085 2095
imp 2096 83
imp 2097 83
all 2098
spec 305 1 947
spec 304 353 2100
= 17 844
spec 959 5 947
* 353 17
+ 2104 51
= 1 2105
= 2105 1
imp 354 265
+ 2104 1
= 2109 111
imp 2110 83
imp 364 2111
imp 2112 83
imp 2113 83
all 2114
imp 2115 83
imp 360 2116
imp 2117 83
imp 2108 2118
imp 2119 83
imp 354 264
* 353 111
+ 2122 1
= 2123 126
imp 2124 83
imp 364 2125
imp 2126 83
imp 2127 83
all 2128
imp 2129 83
imp 360 2130
imp 2131 83
imp 2121 2132
imp 2133 83
imp 1831 2110
imp 2134 2135
= 2109 471
imp 2137 83
imp 364 2138
imp 2139 83
imp 2140 83
all 2141
imp 2142 83
imp 360 2143
imp 2144 83
imp 2108 2145
imp 2146 83
imp 354 1859
= 366 471
imp 2149 83
all 2150
imp 2151 83
imp 2152 83
imp 364 2153
imp 2154 83
imp 360 2155
imp 2156 83
imp 2148 2157
imp 2158 83
= 2086 126
imp 2159 2160
imp 2147 2161
all 2162
= 276 728
imp 2164 83
imp 274 2165
imp 2166 83
imp 2167 83
all 2168
imp 2169 83
imp 270 2170
imp 2171 83
imp 266 2172
imp 2173 83
= 1 471
imp 264 2175
= 310 728
imp 2177 83
all 2178
imp 2179 83
imp 2180 83
imp 249 2181
imp 2182 83
imp 270 2183
imp 2184 83
imp 2176 2185
imp 2186 83
= 250 471
imp 2187 2188
imp 2174 2189
all 2190
all 2191
spec 536 17 947
spec 2192 353 2193
spec 2163 5 2194
spec 2136 1 2195
mp 2120 2196 947
mp 1812 2197 947
= 2105 2109
refl 1
law 2200
subst 355 1 51 1848 2201
refl 844
law 2203
subst 2199 51 1 2202 2204
subst 2107 2086 17 2198 2205
subst 2106 844 17 2206 2204
mp 2102 2103 2207
intro 2208
mp 961 947 2209
intro 2210
gen 2211
mp 1814 1819 2212
intro 2213
dne 2214
mp 882 947 2215
intro 2216
gen 2217
mp 2099 2101 2218
intro 2219
dne 2220
intro 2221
mp 863 947 2222
refl 5
law 2224
subst 327 5 858 947 2225
spec 856 1 947
subst 834 858 5 2226 2227
mp 1773 947 2228
intro 2229
gen 2230
mp 861 947 2231
intro 2232
dne 2233
intro 2234
mp 864 2223 2235
intro 2236
gen 2237
mp 868 2084 2238
intro 2239
spec 850 1 947
imp 855 849
imp 849 855
imp 2243 83
imp 2242 2244
spec 396 858 947
mp 2242 947 947
intro 2247
intro 2248
mp 2245 2246 2249
intro 2250
dne 2251
mp 855 2252 947
mp 849 2241 2253
intro 2254
gen 2255
mp 857 2240 2256
intro 2257
= 365 2105
imp 2259 83
spec 847 5 947
spec 2260 1 2261
mp 845 2262 947
mp 83 947 2263
intro 2264
gen 2265
mp 847 947 2266
intro 2267
dne 2268
intro 2269
gen 2270
mp 851 2258 2271
intro 2272
imp 203 83
s 2105
+ 2275 1
= 2276 2105
imp 2277 83
all 2278
imp 2279 83
spec 180 844 947
+ 2105 1
= 2282 2105
imp 2283 83
all 2284
imp 2285 83
+ 2122 51
s 2287
+ 2288 1
= 2289 2287
imp 2290 83
all 2291
imp 2292 83
+ 2287 1
= 2294 5
imp 2295 83
all 2296
imp 2297 83
= 2289 5
imp 2299 83
all 2300
imp 2301 83
imp 2298 2302
imp 2293 2303
* 353 126
+ 2305 51
s 2306
+ 2307 1
= 2308 17
imp 2309 83
all 2310
imp 2311 83
= 2308 5
imp 2313 83
all 2314
imp 2315 83
imp 107 2316
imp 2312 2317
all 2318
s 844
spec 124 2320 947
spec 2319 844 2321
spec 2304 844 2322
* 353 167
+ 2324 1
= 2325 2105
imp 2326 83
all 2327
imp 2328 83
= 2276 2324
imp 2330 83
all 2331
imp 2332 83
* 353 227
= 2289 2334
imp 2335 83
all 2336
imp 2337 83
+ 2334 1
= 2339 5
imp 2340 83
all 2341
imp 2342 83
imp 2343 2302
imp 2338 2344
* 353 6
spec 2319 2346 2321
spec 2345 844 2347
= 2320 2346
= 2275 1
imp 2350 2302
spec 109 2320 947
spec 2351 2346 2352
+ 51 1254
+ 51 2354
= 1 2324
= 2324 1
+ 51 51
+ 51 5
* 2358 2359
+ 51 17
* 2358 2361
= 2362 1
+ 2359 2359
+ 2361 2361
= 2365 1
+ 5 2359
+ 51 2367
+ 17 2361
+ 51 2369
= 2370 215
+ 17 215
+ 51 25
= 2372 2373
+ 111 8
+ 5 112
= 2375 2376
all 2377
spec 34 5 947
spec 2378 51 2379
spec 2374 5 2380
refl 2368
law 2382
subst 2371 2367 2354 2381 2383
+ 2361 1
= 2385 2373
+ 2359 1
+ 51 8
= 2387 2388
all 2389
spec 23 51 947
spec 2390 5 2391
spec 2386 2359 2392
subst 2366 2368 2355 2384 2393
* 51 2359
+ 2395 2395
* 51 2361
+ 2397 2397
= 2398 1
+ 2359 2395
+ 2361 2397
= 2401 2385
= 2397 1
* 51 51
* 51 5
+ 2404 2405
* 51 17
+ 2404 2407
= 2408 1
+ 51 2405
+ 51 2407
= 2411 215
spec 56 5 947
refl 2410
law 2414
subst 2412 2405 5 2413 2415
+ 1 2407
= 2408 2417
spec 56 51 947
refl 2406
law 2420
subst 2418 2404 51 2419 2421
subst 2409 2410 2359 2416 2422
* 51 215
+ 2404 55
= 2424 2425
* 51 8
+ 2405 55
= 2427 2428
all 2429
spec 74 51 947
spec 2430 51 2431
spec 2426 5 2432
subst 2403 2406 2359 2423 2433
refl 2400
law 2435
subst 2402 2395 2359 2434 2436
+ 1 2397
= 2398 2438
refl 2396
law 2440
subst 2439 2395 2359 2434 2441
subst 2399 2400 2364 2437 2442
* 2358 1
+ 55 55
= 2444 2445
* 2359 1
+ 55 59
= 2447 2448
all 2449
spec 80 51 947
spec 2450 51 2451
spec 2446 2359 2452
subst 2363 2396 2364 2443 2453
subst 2363 2364 2355 2394 2454
* 2358 6
* 2358 167
= 2457 2444
= 167 1
+ 5 51
= 25 42
spec 15 5 947
spec 2461 51 2462
+ 17 51
= 1 2464
= 2464 1
+ 5 0
s 2467
+ 17 0
s 2469
= 2470 192
add0 5
law 2472
refl 2468
law 2474
subst 2471 2467 5 2473 2475
addS 5 0
law 2477
subst 2466 2468 6 2476 2478
refl 2460
law 2480
subst 2465 2460 6 2479 2481
subst 2459 2460 2359 2463 2482
refl 2456
law 2484
subst 2458 6 2359 2483 2485
* 1 167
= 2324 2487
= 1 2358
= 2358 1
+ 51 0
s 2491
= 2492 192
add0 51
law 2494
refl 2492
law 2496
subst 2493 2491 51 2495 2497
addS 51 0
law 2499
subst 2490 2492 353 2498 2500
refl 2358
law 2502
subst 2489 2358 353 2501 2503
refl 2346
law 2505
subst 2488 353 2358 2504 2506
subst 2357 2456 2360 2486 2507
subst 2357 2360 2355 2455 2508
subst 2356 2346 2355 2509 2506
+ 2354 51
+ 51 1067
+ 2512 51
= 2513 1
+ 1254 51
+ 51 2515
+ 1067 51
+ 51 2517
= 2518 215
= 2517 1
+ 5 2460
+ 17 2464
= 2522 25
refl 2521
law 2524
subst 2523 2460 2359 2463 2525
+ 1067 1
+ 17 25
= 2527 2528
= 158 2375
all 2530
spec 23 5 947
spec 2531 5 2532
spec 2529 51 2533
subst 2520 2521 2367 2526 2534
subst 2520 2367 2354 2381 2535
refl 2516
law 2537
subst 2519 2515 2354 2536 2538
+ 2512 1
+ 51 2527
= 2540 2541
spec 2390 1254 2391
spec 2542 51 2543
subst 2514 2516 2355 2539 2544
s 2354
= 1 2513
+ 2354 0
s 2548
+ 2512 0
s 2550
= 2551 192
add0 2354
law 2553
refl 2549
law 2555
subst 2552 2548 2354 2554 2556
addS 2354 0
law 2558
subst 2514 2549 2546 2557 2559
refl 2511
law 2561
subst 2547 2511 2546 2560 2562
= 2275 192
+ 1 51
= 2105 2565
= 2104 1
* 2358 5
* 2358 17
= 2569 1
+ 2405 2405
+ 2407 2407
= 2572 1
+ 5 2405
+ 17 2407
= 2575 25
refl 2574
law 2577
subst 2576 2405 5 2413 2578
= 2572 2417
refl 2571
law 2581
subst 2580 2405 5 2413 2582
subst 2573 2574 1254 2579 2583
spec 2446 5 2452
subst 2570 2571 1254 2584 2585
* 1 17
= 2104 2587
refl 843
law 2589
subst 2588 353 2358 2504 2590
subst 2567 2568 1254 2586 2591
subst 2566 843 1254 2592 2204
subst 2107 2515 2354 2536 2593
refl 2320
law 2595
subst 2564 844 2354 2594 2596
subst 2350 2546 2511 2563 2597
subst 2350 2511 2355 2545 2598
subst 2350 2355 2346 2510 2599
mp 2349 2353 2600
mp 2333 2348 2601
= 2086 2105
imp 2603 83
all 2604
imp 2605 83
= 2325 843
imp 2607 83
all 2608
imp 2609 83
= 2339 2104
imp 2611 83
all 2612
imp 2613 83
= 2109 5
imp 2615 83
all 2616
imp 2617 83
imp 2618 2343
imp 2614 2619
* 353 469
+ 2621 1
= 2622 17
imp 2623 83
all 2624
imp 2625 83
= 2622 5
imp 2627 83
all 2628
imp 2629 83
imp 107 2630
imp 2626 2631
all 2632
spec 124 2346 947
spec 2633 365 2634
spec 2620 844 2635
+ 353 1
= 2637 353
imp 2638 83
all 2639
imp 2640 83
= 492 5
imp 2642 83
all 2643
imp 2644 83
= 2339 843
imp 2646 83
all 2647
imp 2648 83
imp 2645 2649
imp 2641 2650
= 2109 843
imp 2652 83
all 2653
imp 2654 83
imp 107 2655
imp 2641 2656
all 2657
= 2637 111
imp 2659 83
all 2660
imp 2661 83
= 2109 147
imp 2663 83
all 2664
imp 2665 83
imp 107 2666
imp 2662 2667
all 2668
all 2669
spec 156 353 947
spec 2670 353 2671
spec 2658 6 2672
spec 2651 1 2673
spec 91 353 947
mp 2641 2674 2675
spec 467 1 947
spec 466 5 2677
mp 2274 2678 947
mp 185 2676 2679
mp 2610 2636 2680
= 843 1
imp 2682 2618
spec 109 365 947
spec 2683 844 2684
mp 845 2685 947
mp 2606 2681 2686
mp 2329 2602 2687
mp 2280 2323 2688
spec 91 844 947
mp 2286 2689 2690
mp 2280 2281 2691
mp 83 947 2692
intro 2693
s 2104
+ 2695 1
= 2696 2104
imp 2697 83
all 2698
imp 2699 83
spec 180 843 947
= 2109 2104
imp 2702 83
all 2703
imp 2704 83
s 2122
+ 2706 1
= 2707 2122
imp 2708 83
all 2709
imp 2710 83
= 2123 5
imp 2712 83
all 2713
imp 2714 83
= 2707 5
imp 2716 83
all 2717
imp 2718 83
imp 2715 2719
imp 2711 2720
s 2305
+ 2722 1
= 2723 17
imp 2724 83
all 2725
imp 2726 83
= 2723 5
imp 2728 83
all 2729
imp 2730 83
imp 107 2731
imp 2727 2732
all 2733
s 843
spec 124 2735 947
spec 2734 843 2736
spec 2721 843 2737
= 2086 2104
imp 2739 83
all 2740
imp 2741 83
= 2696 843
imp 2743 83
all 2744
imp 2745 83
= 2707 2104
imp 2747 83
all 2748
imp 2749 83
imp 2618 2719
imp 2750 2751
spec 2734 365 2736
spec 2752 843 2753
= 2735 365
= 2695 1
imp 2756 2719
spec 109 2735 947
spec 2757 365 2758
= 1 843
refl 365
law 2761
subst 2760 365 844 947 2762
subst 2106 844 2354 2594 2204
s 1254
= 1 2517
+ 1254 0
s 2767
+ 1067 0
s 2769
= 2770 192
add0 1254
law 2772
refl 2768
law 2774
subst 2771 2767 1254 2773 2775
addS 1254 0
law 2777
subst 2520 2768 2765 2776 2778
refl 2515
law 2780
subst 2766 2515 2765 2779 2781
= 2695 192
refl 2735
law 2784
subst 2783 843 1254 2592 2785
subst 2756 2765 2515 2782 2786
subst 2756 2515 2354 2536 2787
subst 2756 2354 844 2764 2788
subst 2756 844 365 2763 2789
mp 2755 2759 2790
mp 2746 2754 2791
spec 2658 1 2672
spec 2657 5 2793
mp 2641 2794 2675
mp 203 2795 947
mp 2742 2792 2796
mp 2700 2738 2797
spec 91 843 947
mp 2705 2798 2799
mp 2700 2701 2800
mp 83 947 2801
intro 2802
mp 2274 2694 2803
intro 2804
dne 2805
intro 2806
gen 2807
gen 2808
mp 848 2273 2809
intro 2810
imp 1812 379
spec 381 5 947
spec 2812 1 2813
mp 377 2814 947
imp 190 1712
imp 1712 190
imp 2817 83
imp 2816 2818
= 365 111
imp 2820 83
all 2821
imp 2822 83
imp 190 2823
imp 2823 190
imp 2825 83
imp 2824 2826
imp 2827 83
imp 1812 2828
= 70 126
imp 2830 83
all 2831
imp 2832 83
imp 190 2833
imp 2833 190
imp 2835 83
imp 2834 2836
imp 2837 83
imp 818 2838
all 2839
spec 796 5 947
spec 2840 353 2841
spec 2829 1 2842
mp 377 2843 947
mp 2816 947 947
intro 2845
intro 2846
mp 2819 2844 2847
intro 2848
dne 2849
mp 190 2850 947
mp 1712 1737 2851
mp 872 947 2852
intro 2853
mp 191 2815 2854
intro 2855
gen 2856
intro 2857
mp 837 947 2858
= 0 51
= 215 51
imp 2861 83
all 2862
imp 2863 83
= 0 1
imp 2865 83
imp 219 2866
spec 188 0 947
spec 2867 51 2868
spec 225 0 947
mp 2864 2869 2870
spec 1907 1 947
mp 377 2872 947
imp 1812 190
all 2874
imp 872 2875
imp 2875 872
imp 2877 83
imp 2876 2878
spec 832 5 947
mp 2876 947 947
intro 2881
intro 2882
mp 2879 2880 2883
intro 2884
dne 2885
mp 872 2886 947
spec 2874 1 2887
mp 377 2888 947
subst 355 1 0 2889 2201
subst 2865 1 51 2873 2890
mp 2860 2871 2891
mp 83 947 2892
intro 2893
gen 2894
mp 1904 1906 2895
intro 2896
dne 2897
intro 2898
intro 2899
mp 838 2859 2900
intro 2901
gen 2902
mp 842 2811 2903
intro 2904
+ 111 69
+ 0 70
= 2906 2907
imp 2908 83
all 2909
imp 2910 83
imp 2911 83
all 2912
imp 2913 83
imp 344 190
all 2915
imp 219 2916
imp 2914 2917
spec 824 1 947
spec 823 0 2919
spec 2918 353 2920
mp 1198 2921 1764
= 2358 353
spec 358 51 947
= 1 353
refl 353
law 2926
subst 2925 353 2358 2504 2927
mp 2923 2924 2928
intro 2929
mp 360 2922 2930
intro 2931
mp 828 947 2932
spec 2874 1 947
mp 377 2934 947
subst 1052 1 0 2935 1951
mp 1683 947 2936
intro 2937
gen 2938
mp 1904 1906 2939
intro 2940
dne 2941
mp 1198 1676 2942
mp 391 1675 2943
intro 2944
mp 829 2933 2945
intro 2946
gen 2947
mp 833 2905 2948
intro 2949
= 492 17
imp 2951 83
all 2952
imp 2953 83
= 168 126
imp 2955 83
all 2956
imp 2957 83
imp 274 103
imp 2958 2959
imp 651 2960
all 2961
spec 641 5 947
spec 2962 1 2963
spec 639 17 2964
+ 471 147
= 2966 538
imp 2967 83
all 2968
imp 2969 83
imp 2970 83
all 2971
imp 2972 83
+ 728 444
= 443 2974
imp 2975 83
all 2976
imp 2977 83
imp 2978 83
all 2979
imp 2980 83
+ 728 442
= 2982 445
imp 2983 83
all 2984
imp 2985 83
imp 2986 83
all 2987
imp 2988 83
imp 2989 452
imp 2981 2990
+ 111 731
= 1374 2992
imp 2993 83
all 2994
imp 2995 83
imp 2996 83
all 2997
imp 2998 83
+ 111 729
+ 17 731
= 3000 3001
imp 3002 83
all 3003
imp 3004 83
imp 3005 83
all 3006
imp 3007 83
= 1374 3001
imp 3009 83
all 3010
imp 3011 83
imp 3012 83
all 3013
imp 3014 83
imp 3008 3015
imp 2999 3016
all 3017
all 3018
spec 663 5 947
spec 3019 1 3020
spec 661 111 3021
spec 2991 17 3022
imp 264 1859
= 310 471
imp 3025 83
all 3026
imp 3027 83
imp 3028 83
imp 249 3029
imp 3030 83
imp 270 3031
imp 3032 83
imp 3024 3033
imp 3034 83
= 453 2974
imp 3036 83
all 3037
imp 3038 83
imp 3039 83
all 3040
imp 3041 83
imp 3035 3042
imp 265 2175
= 333 728
imp 3045 83
all 3046
imp 3047 83
imp 3048 83
imp 332 3049
imp 3050 83
imp 297 3051
imp 3052 83
imp 3044 3053
imp 3054 83
+ 1348 309
= 426 3056
imp 3057 83
all 3058
imp 3059 83
imp 3060 83
all 3061
imp 3062 83
imp 3055 3063
all 3064
spec 548 111 947
spec 3065 5 3066
spec 3043 1 3067
mp 818 3068 947
mp 1944 3023 3069
mp 2973 3070 947
mp 545 2965 3071
mp 815 947 947
intro 3073
intro 3074
mp 817 947 3075
intro 3076
dne 3077
= 215 227
imp 3079 83
all 3080
imp 3081 83
= 215 469
imp 3083 83
all 3084
imp 3085 83
= 470 5
imp 3087 83
all 3088
imp 3089 83
imp 3090 219
imp 3086 3091
imp 107 219
imp 297 3093
all 3094
spec 124 51 947
spec 3095 167 3096
spec 3092 5 3097
= 2 111
imp 3099 83
all 3100
imp 3101 83
imp 96 225
spec 174 0 947
spec 3103 17 3104
spec 96 17 947
mp 3102 3105 3106
mp 3082 3098 3107
mp 2954 3108 947
mp 297 3078 3109
mp 332 947 947
intro 3111
intro 3112
mp 813 3110 3113
intro 3114
dne 3115
mp 332 3072 3116
mp 2954 3117 947
intro 3118
gen 3119
intro 3120
intro 3121
gen 3122
gen 3123
gen 3124
mp 825 2950 3125
intro 3126
+ 126 147
= 3128 427
imp 3129 83
all 3130
imp 3131 83
imp 3132 83
all 3133
imp 3134 83
+ 0 444
= 453 3136
imp 3137 83
all 3138
imp 3139 83
imp 3140 83
all 3141
imp 3142 83
imp 3143 415
spec 440 5 947
spec 3144 17 3145
+ 471 442
= 3147 445
imp 3148 83
all 3149
imp 3150 83
imp 3151 83
all 3152
imp 3153 83
+ 17 562
= 3155 575
imp 3156 83
all 3157
imp 3158 83
imp 3159 83
all 3160
imp 3161 83
imp 651 3162
all 3163
spec 464 5 947
spec 3164 1 3165
spec 462 17 3166
+ 471 444
= 453 3168
imp 3169 83
all 3170
imp 3171 83
imp 3172 83
all 3173
imp 3174 83
imp 321 3175
spec 1881 5 1882
spec 3176 1 3177
mp 344 3178 947
mp 545 3167 3179
subst 3154 1 0 947 3180
mp 3135 3146 3181
intro 3182
mp 789 947 3183
imp 264 190
= 310 0
imp 3186 83
all 3187
imp 3188 83
imp 3189 83
imp 249 3190
imp 3191 83
imp 270 3192
imp 3193 83
imp 3185 3194
imp 3195 83
imp 3196 83
all 3197
imp 781 83
all 3199
imp 3200 83
spec 348 0 947
spec 3201 5 3202
= 111 0
imp 3204 190
= 215 126
imp 3206 83
all 3207
imp 3208 83
+ 444 5
= 3210 0
imp 3211 83
all 3212
imp 3213 83
imp 3214 83
imp 274 3215
imp 3216 83
imp 3209 3217
imp 3218 83
imp 3205 3219
imp 3220 83
imp 3221 190
spec 783 17 947
spec 3222 1 3223
mp 3196 3224 947
= 3147 3136
imp 3226 83
all 3227
imp 3228 83
imp 3229 83
all 3230
imp 3231 83
imp 3232 103
imp 103 3232
imp 3234 83
imp 3233 3235
= 17 126
imp 3204 3237
= 492 126
imp 3239 83
all 3240
imp 3241 83
+ 444 111
= 3243 471
imp 3244 83
all 3245
imp 3246 83
imp 3247 83
imp 3242 3248
imp 3249 83
imp 3209 3250
imp 3251 83
imp 3238 3252
imp 3253 83
+ 728 562
+ 0 565
= 3255 3256
imp 3257 83
all 3258
imp 3259 83
imp 3260 83
all 3261
imp 3262 83
imp 3263 513
imp 513 3263
imp 3265 83
imp 3264 3266
imp 3267 83
imp 3221 3268
imp 3254 3269
= 5 471
imp 692 3271
= 703 728
imp 3273 83
all 3274
imp 3275 83
imp 3276 83
imp 702 3277
imp 3278 83
imp 698 3279
imp 3280 83
imp 3272 3281
imp 3282 83
imp 692 190
= 716 0
imp 3285 83
all 3286
imp 3287 83
imp 3288 83
imp 506 3289
imp 3290 83
imp 698 3291
imp 3292 83
imp 3284 3293
imp 3294 83
+ 1348 729
+ 0 731
= 3296 3297
imp 3298 83
all 3299
imp 3300 83
imp 3301 83
all 3302
imp 3303 83
imp 3304 103
imp 103 3304
imp 3306 83
imp 3305 3307
imp 3308 83
imp 3295 3309
imp 3283 3310
all 3311
= 471 0
= 5 728
imp 3313 3314
= 215 728
imp 3316 83
all 3317
imp 3318 83
= 168 728
imp 3320 83
all 3321
imp 3322 83
+ 731 17
= 3324 1348
imp 3325 83
all 3326
imp 3327 83
imp 3328 83
imp 3323 3329
imp 3330 83
imp 3319 3331
imp 3332 83
imp 3315 3333
imp 3334 83
imp 3313 327
= 7 728
imp 3337 83
all 3338
imp 3339 83
+ 731 5
= 3341 111
imp 3342 83
all 3343
imp 3344 83
imp 3345 83
imp 3340 3346
imp 3347 83
imp 3319 3348
imp 3349 83
imp 3336 3350
imp 3351 83
v n8
+ 3353 1349
+ 126 1351
= 3354 3355
imp 3356 83
all 3357
imp 3358 83
imp 3359 83
all 3360
imp 3361 83
imp 3362 103
imp 103 3362
imp 3364 83
imp 3363 3365
imp 3366 83
imp 3352 3367
imp 3335 3368
all 3369
all 3370
= 728 0
imp 3372 693
= 215 1348
imp 3374 83
all 3375
imp 3376 83
= 168 1348
imp 3378 83
all 3379
imp 3380 83
+ 1351 17
= 3382 126
imp 3383 83
all 3384
imp 3385 83
imp 3386 83
imp 3381 3387
imp 3388 83
imp 3377 3389
imp 3390 83
imp 3373 3391
imp 3392 83
imp 3372 327
= 7 1348
imp 3395 83
all 3396
imp 3397 83
+ 1351 5
= 3399 111
imp 3400 83
all 3401
imp 3402 83
imp 3403 83
imp 3398 3404
imp 3405 83
imp 3377 3406
imp 3407 83
imp 3394 3408
imp 3409 83
* 3353 5
+ 471 3411
* 3353 1
+ 126 3413
= 3412 3414
imp 3415 83
all 3416
imp 3417 83
imp 3418 83
all 3419
imp 3420 83
imp 3421 103
imp 103 3421
imp 3423 83
imp 3422 3424
imp 3425 83
imp 3410 3426
imp 3393 3427
all 3428
all 3429
all 3430
spec 750 17 947
spec 3431 111 3432
spec 3371 0 3433
spec 3312 5 3434
spec 3270 1 3435
mp 764 3436 947
mp 3196 3437 947
mp 3233 947 947
intro 3439
intro 3440
mp 3236 3438 3441
intro 3442
dne 3443
= 309 126
imp 3445 83
all 3446
imp 3447 83
= 444 5
imp 3449 83
all 3450
imp 3451 83
= 3155 3256
imp 3453 83
all 3454
imp 3455 83
imp 3456 83
all 3457
imp 3458 83
imp 3452 3459
spec 594 17 947
spec 3460 111 3461
mp 3448 3462 947
mp 3232 3444 3463
subst 513 1 0 3225 3464
mp 265 947 3465
intro 3466
gen 3467
mp 3198 3203 3468
intro 3469
dne 3470
intro 3471
mp 790 3184 3472
intro 3473
intro 3474
gen 3475
gen 3476
gen 3477
mp 797 3127 3478
intro 3479
= 0 0
imp 265 3481
+ 70 0
= 3483 0
imp 3484 83
all 3485
imp 3486 83
imp 3487 83
imp 297 3488
imp 3489 83
imp 297 3490
imp 3491 83
imp 3482 3492
imp 3493 83
= 753 0
imp 3495 83
all 3496
imp 3497 83
imp 3498 83
imp 636 3499
imp 3500 83
imp 270 3501
imp 3502 83
imp 266 3503
imp 3504 83
imp 3196 103
imp 3505 3506
imp 3204 265
+ 444 17
= 3509 0
imp 3510 83
all 3511
imp 3512 83
imp 3513 83
imp 2958 3514
imp 3515 83
imp 3209 3516
imp 3517 83
imp 3508 3518
imp 3519 83
imp 3221 103
imp 3520 3521
all 3522
all 3507
all 3524
spec 769 0 947
spec 3525 5 3526
spec 3523 1 3527
spec 3507 0 3528
mp 781 3529 947
refl 0
law 3531
intro 3532
mp 3482 947 3533
mp 297 947 947
* 5 0
+ 3536 0
= 3537 0
spec 3485 0 947
* 17 0
+ 3540 0
= 3541 1
+ 0 0
add0 0
law 3544
+ 1 0
= 3541 3546
mul0 5
law 3548
refl 3537
law 3550
subst 3547 3536 0 3549 3551
subst 3542 3543 0 3545 3552
mp 3538 3539 3553
intro 3554
mp 3487 3535 3555
intro 3556
intro 3557
mp 3491 3534 3558
intro 3559
mp 3494 3530 3560
intro 3561
gen 3562
gen 3563
mp 784 3480 3564
intro 3565
imp 264 83
imp 3242 755
imp 3568 83
= 3509 471
imp 3570 83
all 3571
imp 3572 83
imp 3573 83
imp 2958 3574
imp 3575 83
= 111 17
imp 496 3571
imp 3578 83
imp 3577 83
imp 103 3580
= 470 471
imp 3582 83
all 3583
imp 3584 83
+ 442 111
= 3586 471
imp 3587 83
imp 3585 3588
imp 3589 83
+ 472 1
= 3591 728
imp 3592 83
all 3593
imp 3594 83
* 471 17
+ 3596 126
= 3597 728
imp 3598 83
imp 3595 3599
imp 3600 83
+ 562 1
= 3602 728
imp 3603 83
imp 3340 3604
imp 3605 83
= 126 1
imp 3607 83
imp 37 3608
imp 3609 83
imp 3606 3610
imp 3601 3611
s 728
+ 3613 1
= 3614 1348
imp 3615 83
all 3616
imp 3617 83
* 728 111
+ 3619 471
= 3620 1348
imp 3621 83
imp 3618 3622
imp 3623 83
+ 729 1
= 3625 1348
imp 3626 83
imp 3398 3627
imp 3628 83
= 471 1
imp 3630 83
imp 512 3631
imp 3632 83
imp 3629 3633
imp 3624 3634
all 3635
= 492 3353
imp 3637 83
all 3638
imp 3639 83
* 1348 126
+ 3641 17
= 3642 3353
imp 3643 83
imp 3640 3644
imp 3645 83
= 7 3353
imp 3647 83
all 3648
imp 3649 83
+ 1349 1
= 3651 3353
imp 3652 83
imp 3650 3653
imp 3654 83
= 126 5
imp 3656 514
imp 3657 83
imp 3655 3658
imp 3646 3659
all 3660
all 3661
v n9
= 492 3663
imp 3664 83
all 3665
imp 3666 83
* 3353 111
+ 3668 17
= 3669 3663
imp 3670 83
imp 3667 3671
imp 3672 83
= 7 3663
imp 3674 83
all 3675
imp 3676 83
+ 3411 1
= 3678 3663
imp 3679 83
imp 3677 3680
imp 3681 83
imp 3682 516
imp 3673 3683
all 3684
all 3685
all 3686
v n10
= 498 3688
imp 3689 83
imp 496 3690
imp 3691 83
= 507 3688
imp 3693 83
imp 506 3694
imp 3695 83
imp 3696 516
imp 3692 3697
all 3698
all 3699
all 3700
all 3701
spec 523 471 947
spec 3702 126 3703
spec 3687 5 3704
spec 3662 111 3705
spec 3636 1 3706
spec 3612 17 3707
mp 3590 3708 947
mp 3579 3709 947
mp 3577 947 947
intro 3711
intro 3712
mp 3581 3710 3713
intro 3714
dne 3715
intro 3716
mp 496 947 947
mp 3570 3718 947
intro 3719
mp 3579 3717 3720
mp 3577 947 3721
intro 3722
gen 3723
mp 3572 947 3724
intro 3725
dne 3726
intro 3727
mp 3573 947 947
intro 3729
intro 3730
mp 3575 947 3731
intro 3732
dne 3733
mp 3573 3728 3734
intro 3735
mp 2958 947 947
intro 3737
intro 3738
mp 3575 947 3739
intro 3740
dne 3741
mp 2958 3736 3742
intro 3743
= 5 126
imp 3204 3745
imp 3209 3576
imp 3747 83
imp 3746 3748
mp 3747 947 947
intro 3750
intro 3751
mp 3749 947 3752
intro 3753
dne 3754
= 0 111
imp 3756 83
= 2 126
imp 3758 83
all 3759
imp 3760 83
imp 2866 219
imp 96 3762
spec 209 0 947
spec 3763 111 3764
spec 96 111 947
mp 3761 3765 3766
subst 190 0 111 947 3532
mp 3204 947 3768
intro 3769
mp 3757 3767 3770
mp 3209 3755 3771
mp 3576 3744 3772
intro 3773
mp 3242 947 947
mp 754 3775 947
intro 3776
mp 3569 3774 3777
mp 37 947 3778
intro 3779
gen 3780
mp 756 947 3781
intro 3782
dne 3783
intro 3784
mp 757 947 947
intro 3786
intro 3787
mp 759 947 3788
intro 3789
dne 3790
mp 757 3785 3791
intro 3792
mp 636 947 947
intro 3794
intro 3795
mp 759 947 3796
intro 3797
dne 3798
mp 636 3793 3799
intro 3800
mp 761 947 947
intro 3802
intro 3803
mp 763 947 3804
intro 3805
dne 3806
= 0 17
imp 3808 83
spec 3763 17 3764
mp 3102 3810 3106
subst 190 0 17 947 3532
mp 264 947 3812
intro 3813
mp 3809 3811 3814
mp 270 3807 3815
mp 760 3801 3816
mp 103 947 3817
intro 3818
mp 308 947 947
intro 3820
intro 3821
mp 320 947 3822
intro 3823
dne 3824
mp 264 3825 947
subst 355 1 111 3826 2201
mp 752 947 947
intro 3828
intro 3829
mp 763 947 3830
intro 3831
dne 3832
mp 264 3833 947
subst 513 111 1 3827 3834
mp 103 947 3835
intro 3836
mp 3567 3819 3837
intro 3838
dne 3839
intro 3840
intro 3841
gen 3842
gen 3843
gen 3844
gen 3845
mp 770 3566 3846
intro 3847
imp 692 83
+ 126 1349
+ 17 1351
= 3850 3851
imp 3852 83
all 3853
imp 3854 83
imp 3855 83
all 3856
imp 3857 83
= 492 728
imp 3859 83
all 3860
imp 3861 83
imp 3340 513
imp 3862 3863
imp 3858 3864
+ 111 3411
+ 17 3413
= 3866 3867
imp 3868 83
all 3869
imp 3870 83
imp 3871 83
all 3872
imp 3873 83
imp 3398 103
imp 3381 3875
imp 3874 3876
all 3877
spec 641 126 947
spec 3878 5 3879
spec 3865 1 3880
= 730 3001
imp 3882 83
all 3883
imp 3884 83
imp 3885 83
all 3886
imp 3887 83
+ 471 731
= 3000 3889
imp 3890 83
all 3891
imp 3892 83
imp 3893 83
all 3894
imp 3895 83
+ 728 1351
= 3850 3897
imp 3898 83
all 3899
imp 3900 83
imp 3901 83
all 3902
imp 3903 83
= 1590 3851
imp 3905 83
all 3906
imp 3907 83
imp 3908 83
all 3909
imp 3910 83
imp 3911 3858
imp 3904 3912
+ 111 3413
= 3412 3914
imp 3915 83
all 3916
imp 3917 83
imp 3918 83
all 3919
imp 3920 83
= 3412 3867
imp 3922 83
all 3923
imp 3924 83
imp 3925 83
all 3926
imp 3927 83
imp 3874 3928
imp 3921 3929
all 3930
* 3663 5
+ 126 3932
* 3663 1
+ 111 3934
= 3933 3935
imp 3936 83
all 3937
imp 3938 83
imp 3939 83
all 3940
imp 3941 83
+ 111 3932
+ 17 3934
= 3943 3944
imp 3945 83
all 3946
imp 3947 83
imp 3948 83
all 3949
imp 3950 83
= 3933 3944
imp 3952 83
all 3953
imp 3954 83
imp 3955 83
all 3956
imp 3957 83
imp 3951 3958
imp 3942 3959
all 3960
all 3961
spec 663 126 947
spec 3962 5 3963
spec 3931 111 3964
spec 3913 1 3965
imp 3313 1859
= 3341 471
imp 3968 83
all 3969
imp 3970 83
imp 3971 83
imp 3340 3972
imp 3973 83
imp 3319 3974
imp 3975 83
imp 3967 3976
imp 3977 83
+ 17 1349
= 3979 3897
imp 3980 83
all 3981
imp 3982 83
imp 3983 83
all 3984
imp 3985 83
imp 3978 3986
spec 3065 126 3066
spec 3987 5 3988
mp 714 3989 947
mp 3896 3966 3990
+ 471 1349
= 3992 3851
imp 3993 83
all 3994
imp 3995 83
imp 3996 83
all 3997
imp 3998 83
imp 3999 3911
imp 1598 4000
+ 1348 3411
= 4002 3914
imp 4003 83
all 4004
imp 4005 83
imp 4006 83
all 4007
imp 4008 83
= 4002 3867
imp 4010 83
all 4011
imp 4012 83
imp 4013 83
all 4014
imp 4015 83
imp 3874 4016
imp 4009 4017
all 4018
spec 3962 111 3963
spec 4019 17 4020
spec 4001 1 4021
mp 739 4022 947
+ 17 729
= 4024 732
imp 4025 83
all 4026
imp 4027 83
imp 4028 83
all 4029
imp 4030 83
+ 111 1349
= 4032 3851
imp 4033 83
all 4034
imp 4035 83
imp 4036 83
all 4037
imp 4038 83
+ 111 1351
= 3979 4040
imp 4041 83
all 4042
imp 4043 83
imp 4044 83
all 4045
imp 4046 83
imp 4039 4047
+ 17 3411
= 4049 3914
imp 4050 83
all 4051
imp 4052 83
imp 4053 83
all 4054
imp 4055 83
imp 3874 4056
all 4057
spec 464 126 947
spec 4058 1 4059
spec 4048 17 4060
imp 3313 307
= 3341 126
imp 4063 83
all 4064
imp 4065 83
imp 4066 83
imp 3340 4067
imp 4068 83
imp 3319 4069
imp 4070 83
imp 4062 4071
imp 4072 83
= 3979 1591
imp 4074 83
all 4075
imp 4076 83
imp 4077 83
all 4078
imp 4079 83
imp 4073 4080
spec 1881 126 1882
spec 4081 1 4082
mp 727 4083 947
mp 4031 4061 4084
mp 3015 4023 4085
mp 3888 3991 4086
mp 3008 3881 4087
mp 711 947 947
intro 4089
intro 4090
mp 713 947 4091
intro 4092
dne 4093
= 0 126
imp 4095 83
= 2 471
imp 4097 83
all 4098
imp 4099 83
spec 3763 126 3764
spec 96 126 947
mp 4100 4101 4102
subst 190 0 126 947 3532
mp 692 947 4104
intro 4105
mp 4096 4103 4106
mp 698 4094 4107
mp 702 947 947
intro 4109
intro 4110
mp 709 4108 4111
intro 4112
dne 4113
mp 702 4088 4114
mp 724 947 947
intro 4116
intro 4117
mp 726 947 4118
intro 4119
dne 4120
mp 698 4121 4107
mp 506 947 947
intro 4123
intro 4124
mp 722 4122 4125
intro 4126
dne 4127
mp 506 4115 4128
mp 103 947 4129
intro 4130
mp 715 947 947
intro 4132
intro 4133
mp 726 947 4134
intro 4135
dne 4136
mp 692 4137 947
subst 355 1 17 4138 2201
+ 471 675
+ 126 48
= 4140 4141
imp 4142 83
all 4143
imp 4144 83
imp 4145 83
all 4146
imp 4147 83
imp 4148 3577
imp 3577 4148
imp 4150 83
imp 4149 4151
+ 728 675
= 4153 677
imp 4154 83
all 4155
imp 4156 83
imp 4157 83
all 4158
imp 4159 83
imp 4160 3607
imp 3607 4160
imp 4162 83
imp 4161 4163
imp 4164 83
spec 690 111 947
spec 4165 17 4166
mp 4149 947 947
intro 4168
intro 4169
mp 4152 4167 4170
intro 4171
dne 4172
+ 728 69
+ 471 70
= 4174 4175
imp 4176 83
all 4177
imp 4178 83
imp 4179 83
all 4180
imp 4181 83
subst 4182 126 0 947 947
mp 4148 4173 4183
subst 3607 17 1 4139 4184
mp 694 947 947
intro 4186
intro 4187
mp 713 947 4188
intro 4189
dne 4190
mp 692 4191 947
subst 513 111 1 4185 4192
mp 103 947 4193
intro 4194
mp 3849 4131 4195
intro 4196
dne 4197
intro 4198
mp 740 947 4199
= 3000 732
imp 4201 83
all 4202
imp 4203 83
imp 4204 83
all 4205
imp 4206 83
= 730 2992
imp 4208 83
all 4209
imp 4210 83
imp 4211 83
all 4212
imp 4213 83
= 1590 3355
imp 4215 83
all 4216
imp 4217 83
imp 4218 83
all 4219
imp 4220 83
imp 3858 3911
imp 4221 4222
spec 4019 5 4020
spec 4223 17 4224
= 3979 3355
imp 4226 83
all 4227
imp 4228 83
imp 4229 83
all 4230
imp 4231 83
imp 3858 4232
spec 4058 5 4059
spec 4233 111 4234
mp 3896 4235 3990
mp 4214 4225 4236
subst 327 5 1 947 2225
subst 4080 1 5 4238 4084
mp 4207 4237 4239
intro 4240
mp 741 4200 4241
intro 4242
intro 4243
intro 4244
gen 4245
gen 4246
gen 4247
gen 4248
gen 4249
mp 751 3848 4250
intro 4251
* 0 17
+ 126 4253
= 4254 1
= 676 1
add0 17
law 4257
= 676 112
spec 49 1 947
refl 677
law 4261
subst 4259 48 0 4260 4262
subst 4256 2469 17 4258 4263
subst 4255 677 17 4264 947
= 1 4254
+ 111 0
add0 111
law 4268
= 4254 127
spec 49 5 947
refl 676
law 4272
subst 4270 675 0 4271 4273
subst 4255 4267 111 4269 4274
subst 4266 676 111 4275 4273
subst 3607 676 17 4265 4276
mp 3577 947 4277
intro 4278
gen 4279
mp 680 947 4280
intro 4281
dne 4282
mp 37 947 4283
intro 4284
gen 4285
mp 683 947 4286
intro 4287
dne 4288
intro 4289
mp 685 947 4290
+ 126 675
= 4292 677
imp 4293 83
all 4294
imp 4295 83
imp 4296 83
all 4297
imp 4298 83
+ 17 675
= 4300 677
imp 4301 83
all 4302
imp 4303 83
imp 4304 83
all 4305
imp 4306 83
spec 673 0 947
spec 4307 5 4308
subst 4299 5 1 947 4309
intro 4310
mp 686 4291 4311
intro 4312
gen 4313
gen 4314
mp 691 4252 4315
intro 4316
+ 5 3540
+ 5 70
= 4318 4319
imp 4320 83
all 4321
imp 4322 83
spec 670 0 947
+ 1 3536
= 4325 4325
spec 4321 0 947
refl 4325
law 4328
mp 4326 4327 4329
intro 4330
mp 4323 4324 4331
intro 4332
gen 4333
gen 4334
mp 674 4317 4335
intro 4336
= 3992 3355
imp 4338 83
all 4339
imp 4340 83
imp 4341 83
all 4342
+ 471 3413
= 4002 4344
imp 4345 83
all 4346
imp 4347 83
imp 4348 83
all 4349
imp 4350 83
+ 3353 3932
+ 728 3934
= 4352 4353
imp 4354 83
all 4355
imp 4356 83
imp 4357 83
all 4358
imp 4359 83
* 3353 132
+ 1348 4361
= 4362 4344
imp 4363 83
all 4364
imp 4365 83
spec 4358 134 947
* 1348 134
+ 728 4368
* 1348 25
+ 126 4370
= 4369 4371
spec 4364 25 947
= 4362 1
+ 1614 1349
* 3353 126
+ 1348 4376
* 3353 17
+ 4377 4378
= 4379 1
* 1348 17
+ 471 4381
+ 4382 1349
+ 728 3668
+ 4384 4378
= 4385 1
+ 3992 4381
+ 728 4378
+ 4388 3668
= 4389 1
+ 3355 4381
+ 3412 3668
= 4392 1
* 1 1348
+ 1455 126
+ 4394 4395
* 3353 134
+ 471 4397
= 1 4398
= 4398 1
+ 4394 1455
+ 126 4401
* 5 3353
* 111 3353
+ 4403 4404
+ 471 4405
= 4406 1
+ 126 1455
+ 4394 4408
+ 471 4404
+ 4403 4410
+ 4403 1
= 4411 4412
spec 1498 1455 1499
refl 4409
law 4415
subst 4413 4408 4395 4414 4416
+ 471 4412
+ 4403 1496
= 4418 4419
+ 728 8
+ 728 1
+ 5 4422
= 4421 4423
all 4424
spec 34 126 947
spec 4425 4394 4426
spec 4420 1455 4427
subst 4407 4409 4396 4417 4428
= 4398 1496
= 4397 1
* 1348 42
* 3353 623
= 4433 1
+ 1351 4381
+ 3411 3668
= 4436 1
+ 4394 4381
+ 4403 3668
= 4439 4412
* 1 3353
= 3413 4441
spec 66 1348 947
spec 4442 17 4443
refl 4438
law 4445
subst 4440 4381 1455 4444 4446
+ 1 3668
= 4436 4448
spec 4442 1 4443
refl 4435
law 4451
subst 4449 1351 4394 4450 4452
subst 4437 4438 4401 4447 4453
* 3353 8
+ 3411 3413
= 4455 4456
* 3663 8
+ 3932 3934
= 4458 4459
all 4460
spec 74 1348 947
spec 4461 1 4462
spec 4457 17 4463
subst 4434 4435 4401 4454 4464
= 4397 3413
= 112 1465
spec 15 17 947
spec 4467 1 4468
refl 4370
law 4470
subst 4466 25 42 4469 4471
subst 4431 4432 4401 4465 4472
refl 4371
law 4474
subst 4430 4370 4401 4473 4475
subst 4400 4402 4396 4429 4476
subst 4399 4371 4396 4477 4475
+ 4394 126
+ 4479 1455
+ 4403 471
+ 4481 4404
= 4482 1
+ 4481 1
= 4484 4419
* 17 3663
+ 4486 5
+ 4487 1
+ 4486 8
= 4488 4489
all 4490
spec 23 4394 947
spec 4491 126 4492
spec 4485 1455 4493
subst 4483 4409 4396 4417 4494
+ 4479 4381
+ 4481 3668
= 4497 4484
refl 4496
law 4499
subst 4498 4381 1455 4444 4500
= 4392 4448
= 3412 1
+ 126 4394
spec 1498 4394 1499
= 3412 1496
refl 3355
law 4507
subst 4506 1351 4394 4450 4508
subst 4503 4504 4479 4505 4509
refl 4391
law 4511
subst 4502 3355 4479 4510 4512
subst 4393 4496 4480 4501 4513
subst 4393 4480 4396 4495 4514
subst 4393 4396 4371 4478 4515
= 4389 4448
refl 4387
law 4518
subst 4517 3992 3355 947 4519
subst 4390 4391 4371 4516 4520
* 5 1348
+ 1455 471
+ 4522 4523
= 1 4389
+ 4522 471
+ 4526 1455
* 17 3353
+ 4528 728
+ 4529 4404
= 4530 1
+ 471 1455
+ 4522 4532
+ 728 4404
+ 4528 4534
+ 4528 1
= 4535 4536
+ 1 728
= 4422 4538
spec 15 471 947
spec 4539 1455 4540
refl 4533
law 4542
subst 4537 4532 4523 4541 4543
+ 4529 1
+ 4528 4422
= 4545 4546
* 111 3663
+ 4548 5
+ 4549 1
+ 4548 8
= 4550 4551
all 4552
spec 23 4522 947
spec 4553 471 4554
spec 4547 1455 4555
subst 4531 4533 4524 4544 4556
+ 4526 4381
+ 4529 3668
= 4559 4545
refl 4558
law 4561
subst 4560 4381 1455 4444 4562
= 4388 1
+ 471 4522
spec 4539 4522 4540
= 4388 4422
spec 4442 5 4443
refl 3992
law 4569
subst 4567 1349 4522 4568 4570
subst 4564 4565 4526 4566 4571
subst 4517 3992 4526 4572 4519
subst 4390 4558 4527 4563 4573
subst 4390 4527 4524 4557 4574
subst 4525 4387 4524 4575 4519
+ 4523 4522
+ 4404 728
+ 4578 4528
= 4579 1
+ 1455 4526
+ 4404 4536
+ 4404 1
+ 4528 4583
= 4582 4584
* 126 3663
+ 4586 8
+ 4586 1
+ 5 4588
= 4587 4589
all 4590
spec 34 1455 947
spec 4591 4522 4592
spec 4585 471 4593
+ 1455 4565
+ 728 4528
+ 4404 4596
= 4597 4583
refl 4595
law 4599
subst 4598 4565 4526 4566 4600
+ 4578 1
+ 4404 4422
= 4602 4603
+ 4586 5
+ 4605 1
= 4606 4587
all 4607
spec 23 1455 947
spec 4608 471 4609
spec 4604 4522 4610
subst 4580 4595 4581 4601 4611
subst 4580 4581 4524 4594 4612
+ 4523 1349
+ 4578 4378
= 4615 4602
refl 4614
law 4617
subst 4616 1349 4522 4568 4618
+ 1 4378
= 4385 4620
= 4384 1
= 4384 4422
refl 4382
law 4624
subst 4623 4381 1455 4444 4625
subst 4622 4532 4523 4541 4626
refl 4383
law 4628
subst 4621 4382 4523 4627 4629
subst 4386 4614 4577 4619 4630
subst 4386 4577 4524 4613 4631
subst 4386 4524 4387 4576 4632
subst 4386 4387 4371 4521 4633
= 4379 4620
refl 4375
law 4636
subst 4635 1614 4382 947 4637
subst 4380 4383 4371 4634 4638
+ 1507 728
+ 4522 4640
= 1 4379
+ 4640 4522
* 126 3353
+ 4644 1348
+ 4645 4528
= 4646 1
+ 4522 728
+ 1507 4648
+ 4644 4536
+ 4644 1
+ 4528 4651
= 4650 4652
* 471 3663
+ 4654 8
+ 4654 1
+ 5 4656
= 4655 4657
all 4658
spec 34 1507 947
spec 4659 4522 4660
spec 4653 728 4661
+ 728 4522
+ 1507 4663
+ 1348 4528
+ 4644 4665
= 4666 4651
+ 1348 1
+ 1 1348
= 4668 4669
spec 15 728 947
spec 4670 4522 4671
refl 4664
law 4673
subst 4667 4663 4648 4672 4674
+ 4645 1
+ 4644 4668
= 4676 4677
+ 4654 5
+ 4679 1
= 4680 4655
all 4681
spec 23 1507 947
spec 4682 728 4683
spec 4678 4522 4684
subst 4647 4664 4649 4675 4685
subst 4647 4649 4641 4662 4686
+ 4640 1349
+ 4645 4378
= 4689 4676
refl 4688
law 4691
subst 4690 1349 4522 4568 4692
= 4377 1
+ 728 1507
spec 4670 1507 4671
= 4377 4668
spec 4442 111 4443
refl 1614
law 4699
subst 4697 1613 1507 4698 4700
subst 4694 4695 4640 4696 4701
subst 4635 1614 4640 4702 4637
subst 4380 4688 4643 4693 4703
subst 4380 4643 4641 4687 4704
subst 4642 4375 4641 4705 4637
+ 4522 1507
+ 728 4707
+ 4528 4644
+ 1348 4709
= 4710 1
+ 4522 4695
+ 1348 4644
+ 4528 4713
= 4714 4536
refl 4712
law 4716
subst 4715 4695 4640 4696 4717
+ 1348 4536
+ 4528 4668
= 4719 4720
+ 3353 8
+ 3353 1
+ 5 4723
= 4722 4724
all 4725
spec 34 728 947
spec 4726 4522 4727
spec 4721 1507 4728
subst 4711 4712 4641 4718 4729
= 4362 4668
= 4361 1
* 1348 623
* 3353 561
= 4734 1
+ 1349 1613
+ 4378 4376
= 4737 1
+ 4522 1613
+ 4528 4376
= 4740 4536
refl 4739
law 4742
subst 4741 1613 1507 4698 4743
+ 1 4376
= 4737 4745
refl 4736
law 4747
subst 4746 1349 4522 4568 4748
subst 4738 4739 4707 4744 4749
* 3353 25
+ 4378 3413
= 4751 4752
spec 4461 5 4462
spec 4753 111 4754
subst 4735 4736 4707 4750 4755
= 4361 3413
spec 1406 5 1407
refl 4368
law 4759
subst 4757 134 623 4758 4760
subst 4732 4733 4707 4756 4761
refl 4369
law 4763
subst 4731 4368 4707 4762 4764
subst 4374 4708 4641 4730 4765
subst 4374 4641 4375 4706 4766
subst 4374 4375 4371 4639 4767
mp 4372 4373 4768
intro 4769
mp 4366 4367 4770
intro 4771
mp 4360 947 4772
intro 4773
gen 4774
mp 4340 947 4775
intro 4776
dne 4777
mp 4351 947 4778
intro 4779
gen 4780
mp 4343 947 4781
intro 4782
dne 4783
mp 4221 947 4784
intro 4785
gen 4786
mp 578 947 4787
intro 4788
dne 4789
mp 4214 947 4790
intro 4791
gen 4792
mp 581 947 4793
intro 4794
dne 4795
intro 4796
intro 4797
gen 4798
gen 4799
gen 4800
gen 4801
mp 664 4337 4802
intro 4803
= 8 111
imp 4805 83
all 4806
imp 4807 83
imp 4808 513
imp 120 4809
spec 213 5 947
spec 4810 1 4811
+ 5 126
= 492 4813
imp 4814 83
all 4815
imp 4816 83
imp 4817 120
imp 658 4818
+ 5 471
= 168 4820
imp 4821 83
all 4822
imp 4823 83
imp 4824 107
imp 3008 4825
all 4826
spec 631 17 947
spec 4827 5 4828
spec 4819 1 4829
mp 452 4830 947
= 112 623
imp 4832 83
all 4833
imp 4834 83
= 127 5
imp 4836 83
all 4837
imp 4838 83
imp 4839 2645
imp 3242 4840
= 470 17
imp 4842 83
all 4843
imp 4844 83
imp 107 3090
imp 4845 4846
all 4847
spec 124 6 947
spec 4848 17 4849
spec 4841 42 4850
mp 636 4851 947
spec 4833 1 947
mp 2461 4853 4469
intro 4854
mp 4835 4852 4855
mp 627 4831 4856
mp 107 4812 4857
= 7 564
imp 4859 83
all 4860
imp 4861 83
= 168 4813
imp 4863 83
all 4864
imp 4865 83
imp 4866 107
imp 651 4867
spec 4827 1 4828
spec 4868 5 4869
+ 126 565
= 3155 4871
imp 4872 83
all 4873
imp 4874 83
imp 4875 83
all 4876
imp 4877 83
imp 658 4878
= 4024 2992
imp 4880 83
all 4881
imp 4882 83
imp 4883 83
all 4884
imp 4885 83
imp 3008 4886
all 4887
spec 464 17 947
spec 4888 5 4889
spec 4879 1 4890
mp 452 4891 947
mp 461 4870 4892
= 112 564
imp 4894 83
all 4895
imp 4896 83
imp 4839 185
imp 2958 4898
+ 5 17
imp 107 2645
imp 2954 4901
all 4902
spec 124 192 947
spec 4903 17 4904
spec 4899 4900 4905
mp 249 4906 947
= 18 4900
spec 4895 5 947
spec 4467 5 4468
mp 4908 4909 4910
intro 4911
mp 4897 4907 4912
mp 4862 4893 4913
mp 203 4858 4914
intro 4915
intro 4916
intro 4917
gen 4918
gen 4919
gen 4920
mp 642 4804 4921
intro 4922
= 168 17
imp 4924 83
all 4925
imp 4926 83
spec 180 5 947
+ 623 1
= 4929 17
imp 4930 83
all 4931
imp 4932 83
= 492 561
imp 4934 83
all 4935
imp 4936 83
+ 561 1
= 4938 5
imp 4939 83
all 4940
imp 4941 83
imp 4942 2645
imp 4937 4943
spec 4848 42 4849
spec 4944 5 4945
mp 627 4946 947
imp 185 4942
imp 651 4948
+ 17 471
+ 4950 1
= 4951 5
imp 4952 83
all 4953
imp 4954 83
imp 185 4955
imp 3008 4956
all 4957
spec 621 17 947
spec 4958 1 4959
spec 4949 5 4960
mp 461 4961 4892
imp 120 83
imp 4963 249
spec 467 5 947
spec 4964 1 4965
mp 199 4966 947
mp 332 4962 4967
mp 4933 4947 4968
mp 4927 4928 4969
intro 4970
dne 4971
intro 4972
intro 4973
gen 4974
gen 4975
gen 4976
mp 632 4923 4977
intro 4978
= 25 167
imp 4980 83
all 4981
imp 4982 83
= 112 227
imp 4984 83
all 4985
imp 4986 83
imp 2645 120
imp 4987 4988
= 127 17
imp 4990 83
all 4991
imp 4992 83
imp 107 4839
imp 4993 4994
all 4995
spec 124 5 947
spec 4996 6 4997
spec 4989 1 4998
spec 101 5 947
mp 4983 4999 5000
mp 185 5001 947
= 1412 17
imp 5003 83
all 5004
imp 5005 83
= 158 17
imp 5007 83
all 5008
imp 5009 83
= 1412 134
imp 5011 83
all 5012
imp 5013 83
+ 126 471
+ 5015 1
= 5016 132
imp 5017 83
all 5018
imp 5019 83
= 133 5
imp 5021 83
all 5022
imp 5023 83
= 5016 5
imp 5025 83
all 5026
imp 5027 83
imp 5024 5028
imp 5020 5029
+ 471 728
+ 5031 1
= 5032 17
imp 5033 83
all 5034
imp 5035 83
= 5032 5
imp 5037 83
all 5038
imp 5039 83
imp 107 5040
imp 5036 5041
all 5042
spec 124 564 947
spec 5043 25 5044
spec 5030 5 5045
= 112 111
imp 5047 83
all 5048
imp 5049 83
= 127 126
imp 5051 83
all 5052
imp 5053 83
= 1496 5
imp 5055 83
all 5056
imp 5057 83
= 5016 1415
imp 5059 83
all 5060
imp 5061 83
imp 5058 5062
imp 5054 5063
= 1496 471
imp 5065 83
all 5066
imp 5067 83
+ 1094 1
+ 471 5
= 5069 5070
imp 5071 83
all 5072
imp 5073 83
imp 107 5074
imp 5068 5075
all 5076
= 4422 111
imp 5078 83
all 5079
imp 5080 83
+ 728 17
+ 5082 1
= 5083 134
imp 5084 83
all 5085
imp 5086 83
imp 107 5087
imp 5081 5088
all 5089
all 5090
spec 143 17 947
spec 5091 17 5092
spec 5077 111 5093
spec 5064 1 5094
spec 91 17 947
mp 5050 5095 5096
= 565 5
imp 5098 83
all 5099
imp 5100 83
imp 191 5058
imp 5101 5102
spec 559 111 947
spec 5103 1 5104
+ 132 565
= 574 5106
imp 5107 83
all 5108
imp 5109 83
imp 5110 83
all 5111
imp 5112 83
imp 5113 3452
imp 3452 5113
imp 5115 83
imp 5114 5116
+ 1094 731
= 730 5118
imp 5119 83
all 5120
imp 5121 83
imp 5122 83
all 5123
imp 5124 83
imp 5125 5101
imp 5101 5125
imp 5127 83
imp 5126 5128
imp 5129 83
+ 596 1351
= 4032 5131
imp 5132 83
all 5133
imp 5134 83
imp 5135 83
all 5136
imp 5137 83
= 731 5
imp 5139 83
all 5140
imp 5141 83
imp 5138 5142
imp 5142 5138
imp 5144 83
imp 5143 5145
imp 5146 83
all 5147
spec 611 111 947
spec 5148 17 5149
spec 5130 1 5150
mp 5114 947 947
intro 5152
intro 5153
mp 5117 5151 5154
intro 5155
dne 5156
= 1 134
refl 25
law 5159
subst 5158 25 5 947 5160
subst 3888 5 25 5161 947
mp 5113 5157 5162
mp 3452 5105 5163
mp 191 5164 947
mp 4839 5097 5165
mp 5014 5046 5166
= 134 1
imp 5168 5024
spec 109 25 947
spec 5169 5 5170
mp 104 5171 947
mp 5010 5167 5172
intro 5173
= 111 1
imp 5175 83
imp 3090 5176
spec 188 17 947
spec 5177 5 5178
mp 2954 5179 947
= 4267 1
= 4267 112
subst 355 1 0 947 2201
refl 2469
law 5184
subst 5182 0 1 5183 5185
subst 5181 25 5 947 5186
= 1 4267
subst 5188 2469 17 4258 5185
subst 5175 2469 5 5187 5189
mp 37 5180 5190
intro 5191
mp 191 5174 5192
mp 5006 947 5193
intro 5194
gen 5195
mp 106 5002 5196
intro 5197
dne 5198
intro 5199
intro 5200
gen 5201
gen 5202
gen 5203
mp 622 4979 5204
intro 5205
imp 3459 3452
spec 440 17 947
spec 5207 1 5208
+ 596 442
+ 4267 444
= 5210 5211
imp 5212 83
all 5213
imp 5214 83
imp 5215 83
all 5216
imp 5217 83
+ 564 562
+ 2469 565
= 5219 5220
imp 5221 83
all 5222
imp 5223 83
imp 5224 83
all 5225
imp 5226 83
= 643 3256
imp 5228 83
all 5229
imp 5230 83
imp 5231 83
all 5232
imp 5233 83
imp 5227 5234
+ 561 729
+ 564 731
= 5236 5237
imp 5238 83
all 5239
imp 5240 83
imp 5241 83
all 5242
imp 5243 83
imp 5244 2999
all 5245
+ 561 1349
+ 564 1351
= 5247 5248
imp 5249 83
all 5250
imp 5251 83
imp 5252 83
all 5253
imp 5254 83
= 3850 4040
imp 5256 83
all 5257
imp 5258 83
imp 5259 83
all 5260
imp 5261 83
imp 5255 5262
all 5263
all 5264
spec 586 17 947
spec 5265 1 5266
spec 5246 0 5267
spec 5235 5 5268
+ 1135 562
= 5270 644
imp 5271 83
all 5272
imp 5273 83
imp 5274 83
all 5275
imp 5276 83
= 1 2469
refl 2467
law 5279
subst 5278 2467 5 2473 5280
refl 8
law 5282
spec 4879 8 4890
mp 604 5284 947
subst 4878 8 8 5283 5285
subst 5277 5 2467 5281 5286
mp 5218 5269 5287
mp 3143 5209 5288
intro 5289
mp 605 947 5290
= 5210 454
imp 5292 83
all 5293
imp 5294 83
imp 5295 83
all 5296
imp 5297 83
+ 1135 565
= 3155 5299
imp 5300 83
all 5301
imp 5302 83
imp 5303 83
all 5304
imp 5305 83
imp 5277 5306
spec 4888 8 4889
spec 5307 5 5308
+ 126 0
+ 5310 565
= 3155 5311
imp 5312 83
all 5313
imp 5314 83
imp 5315 83
all 5316
imp 5317 83
imp 5234 5227
imp 2999 5244
all 5320
imp 5262 5255
all 5322
all 5323
spec 591 17 947
spec 5324 1 5325
spec 5321 0 5326
spec 5319 5 5327
spec 3460 1 3461
mp 415 5329 947
mp 3143 5328 5330
subst 5318 8 8 5283 5331
subst 5277 2467 5 2473 5332
mp 5298 5309 5333
intro 5334
mp 606 5291 5335
intro 5336
gen 5337
gen 5338
gen 5339
mp 612 5206 5340
intro 5341
= 443 3136
imp 5343 83
all 5344
imp 5345 83
imp 5346 83
all 5347
imp 5348 83
* 111 0
+ 17 5350
= 5351 427
imp 5352 83
all 5353
imp 5354 83
spec 5347 0 947
= 4318 2907
spec 5353 1 947
= 5351 1
= 147 1
+ 0 147
= 1 5361
= 5361 1
+ 0 2587
spec 3 2587 947
= 5361 2
* 1 111
= 309 5367
spec 66 17 947
spec 5368 1 5369
refl 2907
law 5371
subst 5366 70 2587 5370 5372
subst 5363 5364 2587 5365 5373
subst 5362 2907 2587 5374 5372
subst 5360 2587 2907 5375 5370
= 1 147
refl 70
law 5378
subst 5377 70 5 947 5379
subst 513 70 2907 5376 5380
= 5351 25
mul0 17
law 5383
refl 4318
law 5385
subst 5382 3540 0 5384 5386
subst 5359 2467 5 2473 5387
subst 5359 5 2907 5381 5388
mp 5357 5358 5389
intro 5390
mp 5355 5356 5391
intro 5392
mp 5349 947 5393
intro 5394
gen 5395
mp 437 947 5396
intro 5397
dne 5398
intro 5399
gen 5400
gen 5401
mp 595 5342 5402
intro 5403
+ 1530 729
+ 1383 731
= 5405 5406
imp 5407 83
all 5408
imp 5409 83
imp 5410 83
all 5411
imp 5412 83
+ 126 728
+ 5414 1349
+ 5015 1351
= 5415 5416
imp 5417 83
all 5418
imp 5419 83
imp 5420 83
all 5421
imp 5422 83
= 1553 5406
imp 5424 83
all 5425
imp 5426 83
spec 5421 5 947
spec 5425 1 947
= 1553 1
= 1 1424
= 1424 1
subst 5432 1382 1378 1423 1432
subst 5431 566 1378 5433 1431
subst 1627 1378 566 5434 1632
subst 1638 574 575 947 1640
subst 1624 1606 566 5435 5436
= 1 1623
subst 5438 1605 1484 1642 1640
subst 5430 1529 1484 1552 1557
subst 5430 1484 1605 5439 5440
subst 5430 1605 566 5437 5441
mp 567 5429 5442
intro 5443
mp 5427 5428 5444
intro 5445
mp 5423 947 5446
intro 5447
gen 5448
mp 578 947 5449
intro 5450
dne 5451
mp 5413 947 5452
intro 5453
gen 5454
mp 581 947 5455
intro 5456
dne 5457
intro 5458
gen 5459
gen 5460
gen 5461
gen 5462
mp 592 5404 5463
intro 5464
subst 5432 1378 1606 1633 5433
subst 5430 566 1606 5466 947
= 1 1553
subst 5468 563 1484 5440 1556
subst 1624 1484 563 5469 1642
subst 1624 563 1606 5467 5470
mp 1607 1622 5471
mp 576 1604 5472
intro 5473
mp 1602 1603 5474
intro 5475
mp 1598 947 5476
intro 5477
gen 5478
mp 569 947 5479
intro 5480
dne 5481
mp 739 947 5482
intro 5483
gen 5484
mp 572 947 5485
intro 5486
dne 5487
intro 5488
gen 5489
gen 5490
gen 5491
gen 5492
mp 587 5465 5493
intro 5494
+ 147 1
= 5496 17
imp 5497 83
all 5498
imp 5499 83
= 112 147
imp 5501 83
all 5502
imp 5503 83
= 127 145
imp 5505 83
all 5506
imp 5507 83
= 146 5
imp 5509 83
all 5510
imp 5511 83
imp 5512 4839
imp 5508 5513
= 1496 17
imp 5515 83
all 5516
imp 5517 83
imp 107 5058
imp 5518 5519
all 5520
spec 124 17 947
spec 5521 70 5522
spec 5514 5 5523
= 127 442
imp 5525 83
all 5526
imp 5527 83
imp 219 5528
spec 555 17 947
spec 5529 1 5530
spec 3763 1 3764
spec 96 1 947
mp 96 5532 5533
subst 190 0 1 947 3532
mp 190 947 5535
intro 5536
mp 2866 5534 5537
mp 219 5531 5538
mp 5504 5524 5539
imp 5360 5512
spec 109 70 947
spec 5541 5 5542
mp 435 5543 947
mp 5500 5540 5544
intro 5545
= 147 309
subst 5547 1 0 947 5379
subst 5360 3540 0 5384 5548
subst 513 70 0 5549 5380
mp 265 947 5550
intro 5551
mp 191 5546 5552
mp 116 947 5553
intro 5554
gen 5555
mp 437 947 5556
intro 5557
dne 5558
intro 5559
intro 5560
gen 5561
gen 5562
mp 560 5495 5563
intro 5564
* 17 51
+ 5566 1
= 5567 69
imp 5568 83
all 5569
imp 5570 83
= 25 5566
imp 5572 83
all 5573
imp 5574 83
* 111 51
= 112 5576
imp 5577 83
all 5578
imp 5579 83
+ 5576 1
= 5581 5
imp 5582 83
all 5583
imp 5584 83
imp 5585 120
imp 5580 5586
* 5 51
spec 4996 5588 4997
spec 5587 59 5589
= 5 5588
imp 513 120
spec 109 5 947
spec 5592 5588 5593
= 1 5566
spec 53 5 947
refl 5588
law 5597
subst 5595 5588 5 5596 5598
mp 5591 5594 5599
mp 5575 5590 5600
= 25 17
imp 5602 83
all 5603
imp 5604 83
= 5581 147
imp 5606 83
all 5607
imp 5608 83
imp 219 5609
imp 5050 5610
= 146 442
imp 5612 83
all 5613
imp 5614 83
imp 107 5615
imp 5054 5616
all 5617
= 1496 111
imp 5619 83
all 5620
imp 5621 83
+ 3596 1
= 5623 147
imp 5624 83
all 5625
imp 5626 83
imp 107 5627
imp 5622 5628
all 5629
all 5630
spec 156 5 947
spec 5631 5 5632
spec 5618 51 5633
spec 5611 1 5634
spec 91 5 947
mp 5605 5635 5636
mp 219 5637 947
mp 5571 5601 5638
intro 5639
gen 5640
gen 5641
mp 556 5565 5642
intro 5643
= 5496 126
imp 5645 83
imp 274 5646
imp 5647 83
imp 5648 83
all 5649
imp 5650 83
imp 270 5651
imp 5652 83
imp 3185 5653
imp 5654 83
imp 5655 83
all 5656
imp 2188 83
imp 249 5658
imp 5659 83
imp 5660 83
all 5661
imp 5662 83
imp 297 5663
imp 5664 83
imp 293 5665
imp 5666 83
imp 5667 83
all 5668
imp 5669 83
spec 305 17 947
spec 5670 5 5671
= 443 3168
imp 5673 83
all 5674
imp 5675 83
imp 5676 83
all 5677
imp 5678 83
spec 5677 1 947
+ 111 3540
= 4319 5681
spec 540 0 947
= 426 1
+ 147 17
= 5685 1
+ 126 5350
= 1 5687
= 5687 1
= 5687 127
refl 5681
law 5691
subst 5690 3540 0 5384 5692
subst 5689 4267 111 4269 5693
subst 5688 5681 111 5694 5692
= 146 471
imp 5696 83
imp 506 5697
imp 5698 83
imp 5699 83
all 5700
imp 5701 83
imp 3209 5702
imp 5703 83
imp 3508 5704
imp 5705 83
imp 3204 1859
= 3210 471
imp 5708 83
all 5709
imp 5710 83
imp 5711 83
imp 274 5712
imp 5713 83
imp 3209 5714
imp 5715 83
imp 5707 5716
imp 5717 83
imp 5718 5645
imp 5706 5719
imp 692 265
= 5623 728
imp 5722 83
imp 3340 5723
imp 5724 83
imp 5725 83
all 5726
imp 5727 83
imp 698 5728
imp 5729 83
imp 5721 5730
imp 5731 83
imp 692 2175
= 716 728
imp 5734 83
all 5735
imp 5736 83
imp 5737 83
imp 506 5738
imp 5739 83
imp 698 5740
imp 5741 83
imp 5733 5742
imp 5743 83
imp 5744 508
imp 5732 5745
all 5746
= 276 1348
imp 5748 83
imp 274 5749
imp 5750 83
imp 5751 83
all 5752
imp 5753 83
imp 270 5754
imp 5755 83
imp 266 5756
imp 5757 83
= 1 728
imp 264 5759
= 310 1348
imp 5761 83
all 5762
imp 5763 83
imp 5764 83
imp 249 5765
imp 5766 83
imp 270 5767
imp 5768 83
imp 5760 5769
imp 5770 83
= 250 728
imp 5771 5772
imp 5758 5773
all 5774
all 5775
spec 536 111 947
spec 5776 17 5777
spec 5747 1 5778
spec 5720 5 5779
mp 5655 5780 947
mp 764 5781 947
subst 5686 111 5681 5695 5782
+ 2587 5
= 1 5685
= 5685 42
refl 333
law 5787
subst 5786 70 2587 5370 5788
subst 5785 333 5784 5789 5788
+ 5 2587
spec 2461 2587 2462
= 426 25
refl 4319
law 5794
subst 5793 70 2587 5370 5795
subst 5684 5791 5784 5792 5796
subst 5684 5784 333 5790 5797
subst 5684 333 5681 5783 5798
mp 5682 5683 5799
intro 5800
mp 542 5680 5801
intro 5802
mp 5679 947 5803
intro 5804
gen 5805
mp 5657 5672 5806
intro 5807
dne 5808
intro 5809
gen 5810
gen 5811
gen 5812
mp 549 5644 5813
intro 5814
imp 3204 264
+ 497 1
= 5817 471
imp 5818 83
imp 506 5819
imp 5820 83
imp 5821 83
all 5822
imp 5823 83
imp 3209 5824
imp 5825 83
imp 5816 5826
imp 5827 83
imp 5718 280
imp 5828 5829
imp 3209 5830
imp 5744 511
imp 5732 5832
imp 698 5833
all 5834
imp 5772 83
imp 249 5836
imp 5837 83
imp 5771 5838
imp 5758 5839
imp 270 5840
all 5841
all 5842
spec 530 111 947
spec 5843 17 5844
spec 5835 5 5845
spec 5831 1 5846
mp 270 5847 3815
mp 287 5848 947
mp 321 5849 947
mp 251 947 947
intro 5851
intro 5852
mp 253 5850 5853
intro 5854
dne 5855
mp 251 947 5856
intro 5857
+ 275 5
= 5859 1
spec 3 1 947
= 5859 13
= 275 1
= 275 2587
refl 69
law 5865
subst 5864 17 0 947 5866
subst 5863 675 0 4271 5867
refl 250
law 5869
subst 5862 69 0 5868 5870
subst 5860 2 1 5861 5871
subst 5860 1 111 3826 5872
mp 251 947 5873
intro 5874
mp 3567 5858 5875
intro 5876
dne 5877
intro 5878
intro 5879
gen 5880
gen 5881
gen 5882
gen 5883
mp 537 5815 5884
intro 5885
mp 284 947 947
intro 5887
intro 5888
mp 286 947 5889
intro 5890
dne 5891
mp 270 5892 947
= 5859 126
imp 5894 83
imp 2958 5895
imp 5896 83
* 471 126
+ 5898 1
= 5899 728
imp 5900 83
imp 3340 5901
imp 5902 83
= 5 17
imp 5904 83
imp 5175 5905
+ 497 5
= 5907 471
imp 5908 83
imp 702 5909
imp 5910 83
+ 5898 17
= 5912 728
imp 5913 83
imp 3862 5914
imp 5915 83
imp 3606 3658
imp 5916 5917
= 470 1348
imp 5919 83
all 5920
imp 5921 83
* 728 471
+ 5923 111
= 5924 1348
imp 5925 83
imp 5922 5926
imp 5927 83
= 471 5
imp 5929 5176
imp 5930 83
imp 3629 5931
imp 5928 5932
all 5933
* 1348 728
+ 5935 17
= 5936 3353
imp 5937 83
imp 3640 5938
imp 5939 83
= 728 5
imp 5941 514
imp 5942 83
imp 3655 5943
imp 5940 5944
all 5945
all 5946
spec 3687 111 3704
spec 5947 5 5948
spec 5934 1 5949
spec 5918 17 5950
mp 5911 5951 947
mp 3579 5952 947
mp 5904 947 947
intro 5954
intro 5955
mp 5906 5953 5956
intro 5957
dne 5958
subst 5903 5 17 5959 947
intro 5960
mp 3579 5961 3720
mp 502 947 5962
intro 5963
gen 5964
mp 3572 947 5965
intro 5966
dne 5967
intro 5968
mp 3573 5969 3734
intro 5970
mp 2958 5971 3742
intro 5972
mp 3209 3755 947
mp 3576 5973 5974
intro 5975
mp 277 947 947
intro 5977
intro 5978
mp 279 947 5979
intro 5980
dne 5981
mp 277 5976 5982
intro 5983
mp 274 947 947
intro 5985
intro 5986
mp 279 947 5987
intro 5988
dne 5989
mp 274 5984 5990
intro 5991
mp 280 5992 947
mp 5897 947 5993
intro 5994
gen 5995
mp 282 5893 5996
intro 5997
dne 5998
intro 5999
intro 6000
intro 6001
gen 6002
gen 6003
gen 6004
gen 6005
mp 531 5886 6006
intro 6007
= 471 192
imp 6009 83
all 6010
spec 220 126 947
spec 3092 126 3097
mp 3082 6013 3107
intro 3718
intro 6015
mp 501 947 6016
intro 6017
dne 6018
mp 496 6014 6019
mp 698 6012 6020
= 126 17
imp 512 83
imp 6022 6023
imp 6024 83
= 470 6
imp 6026 83
all 6027
imp 6028 83
* 192 126
+ 6030 111
= 6031 728
imp 6032 83
imp 6029 6033
imp 6034 83
* 192 17
+ 6036 5
= 6037 728
imp 6038 83
imp 172 6039
imp 6040 83
= 112 471
imp 6042 83
all 6043
imp 6044 83
= 4422 5
imp 6046 83
all 6047
imp 6048 83
= 8 728
imp 6050 83
all 6051
imp 6052 83
imp 6053 3630
imp 6049 6054
spec 213 126 947
spec 6055 17 6056
= 492 167
imp 6058 83
all 6059
imp 6060 83
* 6 111
+ 6062 17
= 6063 1348
+ 58 126
= 6065 1348
= 8 126
imp 6067 83
all 6068
imp 6069 83
imp 6066 6070
imp 6064 6071
imp 6061 6072
= 470 227
imp 6074 83
all 6075
imp 6076 83
* 167 5
+ 6078 111
= 6079 3353
* 167 1
+ 6081 471
= 6082 3353
imp 6083 203
imp 6080 6084
imp 6077 6085
all 6086
= 3591 469
imp 6088 83
all 6089
imp 6090 83
* 227 5
+ 6092 126
= 6093 3663
+ 232 17
= 6095 3663
imp 6096 203
imp 6094 6097
imp 6091 6098
all 6099
all 6100
= 478 3688
= 481 3688
imp 6103 203
imp 6102 6104
imp 476 6105
all 6106
all 6107
all 6108
v n11
= 478 6110
= 481 6110
imp 6112 203
imp 6111 6113
imp 476 6114
all 6115
all 6116
all 6117
all 6118
spec 490 728 947
spec 6119 1 6120
spec 6109 5 6121
spec 6101 111 6122
spec 6087 17 6123
spec 6073 126 6124
mp 172 6125 947
mp 6038 6126 947
mp 6032 6127 947
mp 5622 6057 6128
= 3591 167
imp 6130 83
all 6131
imp 6132 83
* 6 471
+ 6134 126
= 6135 1348
+ 58 17
= 6137 1348
imp 6138 6053
imp 6136 6139
imp 6133 6140
= 3614 227
imp 6142 83
all 6143
imp 6144 83
+ 6078 471
= 6146 3353
+ 6081 111
= 6148 3353
imp 6149 203
imp 6147 6150
imp 6145 6151
all 6152
s 1348
+ 6154 1
= 6155 469
imp 6156 83
all 6157
imp 6158 83
+ 6092 728
= 6160 3663
imp 6161 6097
imp 6159 6162
all 6163
all 6164
spec 6109 111 6121
spec 6165 5 6166
spec 6153 126 6167
spec 6141 17 6168
mp 6029 6169 947
mp 6032 6170 947
mp 6038 6171 947
mp 6045 6129 6172
mp 6022 947 6173
+ 6030 5
= 6031 6175
= 1405 42
imp 6177 6022
= 1497 13
imp 6179 5929
all 6180
spec 46 111 947
spec 6181 5 6182
spec 6178 6030 6183
= 6135 1
= 1348 1
= 6063 6137
refl 126
law 6188
subst 2175 126 17 6173 6189
refl 6037
law 6191
subst 6187 17 126 6190 6192
= 1 6063
subst 6194 6037 728 947 6192
subst 6186 6037 6175 6193 6195
subst 6185 728 6175 6196 947
mp 6176 6184 6197
mp 512 6174 6198
intro 6199
intro 6200
mp 6038 947 947
intro 6202
intro 6203
mp 6040 947 6204
intro 6205
dne 6206
mp 6038 6201 6207
intro 6208
mp 172 947 947
intro 6210
intro 6211
mp 6040 947 6212
intro 6213
dne 6214
mp 172 6209 6215
intro 6216
+ 5367 17
= 6218 1348
imp 6219 83
imp 2645 6220
imp 6221 83
subst 6222 471 192 947 947
mp 6041 6217 6223
intro 6224
mp 6032 947 947
intro 6226
intro 6227
mp 6034 947 6228
intro 6229
dne 6230
mp 6032 6225 6231
intro 6232
mp 6029 947 947
intro 6234
intro 6235
mp 6034 947 6236
intro 6237
dne 6238
mp 6029 6233 6239
intro 6240
= 3591 5
imp 6242 83
all 6243
imp 6244 83
+ 1377 126
= 6246 1348
imp 6247 83
imp 6245 6248
imp 6249 83
subst 6250 471 192 947 947
mp 6035 6241 6251
mp 6025 947 6252
intro 6253
gen 6254
mp 6011 6021 6255
intro 6256
dne 6257
intro 6258
intro 6259
gen 6260
gen 6261
gen 6262
gen 6263
gen 6264
gen 6265
mp 524 6008 6266
intro 6267
* 472 17
+ 6269 126
s 6270
+ 6271 1
= 6272 6270
imp 6273 83
all 6274
imp 6275 83
spec 180 478 947
* 472 5
+ 6278 111
+ 6279 1
= 6280 6270
imp 6281 83
all 6282
imp 6283 83
= 6272 6279
imp 6285 83
all 6286
imp 6287 83
* 3613 111
+ 6289 471
s 6290
+ 6291 1
* 3613 17
+ 6293 126
= 6292 6294
imp 6295 83
all 6296
imp 6297 83
+ 6294 1
= 6299 5
imp 6300 83
all 6301
imp 6302 83
= 6292 5
imp 6304 83
all 6305
imp 6306 83
imp 6303 6307
imp 6298 6308
* 6154 126
+ 6310 728
s 6311
+ 6312 1
= 6313 17
imp 6314 83
all 6315
imp 6316 83
= 6313 5
imp 6318 83
all 6319
imp 6320 83
imp 107 6321
imp 6317 6322
all 6323
s 478
spec 124 6325 947
spec 6324 481 6326
spec 6309 478 6327
+ 6269 472
+ 6329 1
= 6330 6279
imp 6331 83
all 6332
imp 6333 83
= 6272 6329
imp 6335 83
all 6336
imp 6337 83
+ 6289 3613
= 6292 6339
imp 6340 83
all 6341
imp 6342 83
+ 6339 1
= 6344 5
imp 6345 83
all 6346
imp 6347 83
imp 6348 6307
imp 6343 6349
+ 477 469
spec 6324 6351 6326
spec 6350 481 6352
+ 6269 469
+ 6354 1
= 6355 6329
imp 6356 83
all 6357
imp 6358 83
= 6272 6354
imp 6360 83
all 6361
imp 6362 83
+ 6289 472
= 6292 6364
imp 6365 83
all 6366
imp 6367 83
+ 6364 1
= 6369 5
imp 6370 83
all 6371
imp 6372 83
imp 6373 6307
imp 6368 6374
+ 477 227
spec 6324 6376 6326
spec 6375 6351 6377
= 6325 6376
= 6271 1
imp 6380 6307
spec 109 6325 947
spec 6381 6376 6382
= 1 6354
addS 477 111
law 6385
refl 6376
law 6387
subst 6384 6376 6325 6386 6388
mp 6379 6383 6389
mp 6363 6378 6390
+ 6269 1
= 6392 6269
imp 6393 83
all 6394
imp 6395 83
+ 6289 1
= 6397 6289
imp 6398 83
all 6399
imp 6400 83
+ 6289 5
= 6369 6402
imp 6403 83
all 6404
imp 6405 83
imp 6245 6406
imp 6401 6407
+ 6310 1
= 6409 6310
imp 6410 83
all 6411
imp 6412 83
+ 6310 17
+ 6414 1
+ 6310 5
= 6415 6416
imp 6417 83
all 6418
imp 6419 83
imp 107 6420
imp 6413 6421
all 6422
s 3353
* 6424 471
+ 6425 1
= 6426 111
imp 6427 83
all 6428
imp 6429 83
+ 6425 17
+ 6431 1
= 6432 134
imp 6433 83
all 6434
imp 6435 83
imp 107 6436
imp 6430 6437
all 6438
all 6439
spec 143 477 947
spec 6440 477 6441
spec 6423 227 6442
spec 6408 469 6443
spec 91 477 947
mp 6396 6444 6445
mp 476 6446 947
mp 6359 6391 6447
mp 6338 6353 6448
+ 6278 1
= 6450 6279
imp 6451 83
all 6452
imp 6453 83
= 6330 6278
imp 6455 83
all 6456
imp 6457 83
= 6344 6293
imp 6459 83
all 6460
imp 6461 83
+ 6293 1
= 6463 5
imp 6464 83
all 6465
imp 6466 83
imp 6467 6348
imp 6462 6468
+ 6310 6154
+ 6470 1
= 6471 17
imp 6472 83
all 6473
imp 6474 83
= 6471 5
imp 6476 83
all 6477
imp 6478 83
imp 107 6479
imp 6475 6480
all 6481
spec 124 6351 947
spec 6482 480 6483
spec 6469 481 6484
* 472 167
+ 6486 1
= 6487 6278
imp 6488 83
all 6489
imp 6490 83
= 6330 6486
imp 6492 83
all 6493
imp 6494 83
* 3613 227
= 6344 6496
imp 6497 83
all 6498
imp 6499 83
+ 6496 1
= 6501 5
imp 6502 83
all 6503
imp 6504 83
imp 6505 6348
imp 6500 6506
* 469 6
spec 6482 6508 6483
spec 6507 480 6509
= 6351 6508
= 6329 1
imp 6512 6348
spec 109 6351 947
spec 6513 6508 6514
= 1 6486
mulS 469 5
law 6517
refl 6508
law 6519
subst 6516 6508 6351 6518 6520
mp 6511 6515 6521
mp 6495 6510 6522
= 3591 472
imp 6524 83
all 6525
imp 6526 83
= 3614 3613
imp 6528 83
all 6529
imp 6530 83
* 3613 5
= 6501 6532
imp 6533 83
all 6534
imp 6535 83
imp 2645 6536
imp 6531 6537
= 6155 6154
imp 6539 83
all 6540
imp 6541 83
* 6154 17
+ 6543 1
* 6154 5
= 6544 6545
imp 6546 83
all 6547
imp 6548 83
imp 107 6549
imp 6542 6550
all 6551
+ 6424 1
= 6553 111
imp 6554 83
all 6555
imp 6556 83
* 6424 17
+ 6558 1
= 6559 147
imp 6560 83
all 6561
imp 6562 83
imp 107 6563
imp 6557 6564
all 6565
all 6566
spec 156 469 947
spec 6567 469 6568
spec 6552 6 6569
spec 6538 1 6570
spec 91 469 947
mp 6527 6571 6572
mp 185 6573 947
mp 6491 6523 6574
mp 6458 6485 6575
= 481 481
spec 6452 17 947
refl 481
law 6579
mp 6577 6578 6580
intro 6581
mp 6454 6576 6582
mp 6334 6449 6583
mp 6288 6328 6584
= 481 478
= 6279 1
imp 6587 6303
spec 109 481 947
spec 6588 478 6589
= 1 6270
refl 478
law 6592
subst 6591 478 471 947 6593
subst 6587 471 478 6594 947
mp 6586 6590 6595
mp 6284 6585 6596
mp 6276 6277 6597
intro 6598
mp 185 6599 2679
intro 6600
dne 6601
intro 6602
intro 6603
intro 6604
gen 6605
gen 6606
gen 6607
gen 6608
gen 6609
gen 6610
mp 491 6268 6611
intro 6612
imp 355 83
spec 209 1 947
spec 208 5 6615
imp 4963 4808
spec 205 5 947
spec 6617 1 6618
mp 199 6619 947
mp 203 6616 6620
spec 5592 1 5593
subst 355 1 5 947 2201
mp 103 6622 6623
mp 107 947 6624
intro 6625
mp 6614 6621 6626
intro 6627
gen 6628
gen 6629
mp 468 6613 6630
intro 6631
= 643 4871
imp 6633 83
all 6634
imp 6635 83
imp 6636 83
all 6637
imp 6638 83
= 1374 3889
imp 6640 83
all 6641
imp 6642 83
imp 6643 83
all 6644
imp 6645 83
spec 6644 1 947
= 445 443
spec 6634 5 947
+ 126 3596
= 1 6650
refl 443
law 6652
subst 6651 443 445 947 6653
mp 6648 6649 6654
intro 6655
mp 6636 6647 6656
intro 6657
mp 6646 947 6658
intro 6659
gen 6660
mp 448 947 6661
intro 6662
dne 6663
mp 6639 947 6664
intro 6665
gen 6666
mp 451 947 6667
intro 6668
dne 6669
intro 6670
gen 6671
gen 6672
gen 6673
mp 465 6632 6674
intro 6675
= 444 111
imp 6677 83
all 6678
imp 6679 83
+ 111 145
= 444 6681
imp 6682 83
all 6683
imp 6684 83
= 444 145
imp 6686 83
all 6687
imp 6688 83
= 565 1415
imp 6690 83
all 6691
imp 6692 83
= 565 126
imp 6694 83
all 6695
imp 6696 83
imp 6693 6697
imp 5101 6698
= 731 18
imp 6700 83
all 6701
imp 6702 83
= 731 17
imp 6704 83
all 6705
imp 6706 83
imp 6703 6707
imp 5142 6708
all 6709
spec 424 111 947
spec 6710 17 6711
spec 6699 147 6712
= 147 147
spec 6687 5 947
refl 147
law 6716
mp 6714 6715 6717
intro 6718
mp 6689 6713 6719
= 309 426
spec 6683 1 947
= 442 1
= 1 6681
refl 426
law 6725
subst 6724 426 427 947 6726
+ 0 442
= 1 6728
= 6728 1
+ 0 5367
spec 3 5367 947
= 6728 2
* 1 126
= 444 6734
spec 66 111 947
spec 6735 1 6736
refl 427
law 6738
subst 6733 309 5367 6737 6739
subst 6730 6731 5367 6732 6740
subst 6729 427 5367 6741 6739
subst 6723 5367 427 6742 6737
subst 6723 427 426 6727 6743
mp 6721 6722 6744
intro 6745
mp 6685 6720 6746
mp 6680 947 6747
intro 6748
gen 6749
mp 430 947 6750
intro 6751
dne 6752
mp 407 947 6753
intro 6754
gen 6755
mp 433 947 6756
intro 6757
dne 6758
intro 6759
gen 6760
gen 6761
mp 441 6676 6762
intro 6763
= 309 4900
imp 6765 83
all 6766
imp 6767 83
= 444 17
imp 6769 83
all 6770
imp 6771 83
= 444 18
imp 6773 83
all 6774
imp 6775 83
imp 6776 3452
imp 6772 6777
= 565 17
imp 6779 83
all 6780
imp 6781 83
= 565 18
imp 6783 83
all 6784
imp 6785 83
imp 6786 5101
imp 6782 6787
all 6788
spec 419 17 947
spec 6789 1 6790
spec 6778 5 6791
mp 415 6792 947
spec 2461 1 2462
subst 3452 8 13 6794 947
mp 6768 6793 6795
intro 6796
intro 6797
gen 6798
gen 6799
gen 6800
mp 425 6764 6801
intro 6802
= 444 596
imp 6804 83
all 6805
= 565 111
imp 6807 83
all 6808
imp 6809 83
+ 1135 1
= 6811 126
imp 6812 83
all 6813
imp 6814 83
refl 17
law 6816
subst 307 17 0 947 6817
spec 86 126 947
subst 5142 0 17 6818 6819
intro 6820
= 112 0
imp 6822 83
all 6823
imp 6824 83
spec 402 17 947
+ 0 126
= 1412 6827
imp 6828 83
all 6829
imp 6830 83
+ 0 5
= 1416 6832
imp 6833 83
all 6834
imp 6835 83
= 127 0
imp 6837 83
all 6838
imp 6839 83
imp 6836 6840
+ 5070 1
= 6842 18
imp 6843 83
all 6844
imp 6845 83
imp 6846 5518
all 6847
spec 165 17 947
spec 6848 0 6849
spec 6841 111 6850
= 6811 6827
imp 6852 83
all 6853
imp 6854 83
= 1412 1135
imp 6856 83
all 6857
imp 6858 83
= 5016 1160
imp 6860 83
all 6861
imp 6862 83
+ 1160 1
= 6864 5
imp 6865 83
all 6866
imp 6867 83
imp 6868 5028
imp 6863 6869
+ 0 111
spec 5043 596 5044
spec 6870 6871 6872
= 564 596
= 1383 1
imp 6875 5028
spec 109 564 947
spec 6876 596 6877
= 1 1135
refl 596
law 6880
subst 6879 596 564 1435 6881
mp 6874 6878 6882
mp 6859 6873 6883
= 127 6827
imp 6885 83
all 6886
imp 6887 83
= 6864 471
imp 6889 83
all 6890
imp 6891 83
imp 5058 6868
imp 6892 6893
+ 728 471
+ 6895 1
= 6896 17
imp 6897 83
all 6898
imp 6899 83
= 6896 5
imp 6901 83
all 6902
imp 6903 83
imp 107 6904
imp 6900 6905
all 6906
spec 124 596 947
spec 6907 111 6908
spec 6894 6871 6909
mp 6815 6910 947
= 111 6871
imp 3607 5058
spec 109 111 947
spec 6913 6871 6914
= 1 6827
spec 3 111 947
refl 6871
law 6918
subst 6916 6871 111 6917 6919
mp 6912 6915 6920
mp 6888 6911 6921
mp 6855 6884 6922
mp 6831 6851 6923
mp 6825 6826 6924
mp 264 6821 6925
intro 6926
= 3602 126
imp 6928 83
all 6929
imp 6930 83
= 6811 562
imp 6932 83
all 6933
imp 6934 83
= 6864 1360
imp 6936 83
all 6937
imp 6938 83
+ 1360 1
= 6940 5
imp 6941 83
all 6942
imp 6943 83
imp 6944 6868
imp 6939 6945
spec 6907 444 6908
spec 6946 111 6947
= 596 444
= 1135 1
imp 6950 6868
spec 109 596 947
spec 6951 444 6952
= 1 562
refl 444
law 6955
subst 6954 444 596 947 6956
mp 6949 6953 6957
mp 6935 6948 6958
= 5623 126
imp 6960 83
all 6961
imp 6962 83
= 3602 3596
imp 6964 83
all 6965
imp 6966 83
= 6940 3619
imp 6968 83
all 6969
imp 6970 83
+ 3619 1
= 6972 5
imp 6973 83
all 6974
imp 6975 83
imp 6976 6944
imp 6971 6977
+ 1613 1
= 6979 17
imp 6980 83
all 6981
imp 6982 83
= 6979 5
imp 6984 83
all 6985
imp 6986 83
imp 107 6987
imp 6983 6988
all 6989
spec 124 444 947
spec 6990 442 6991
spec 6978 111 6992
= 4422 728
imp 6994 83
all 6995
imp 6996 83
= 6940 729
imp 6998 83
all 6999
imp 7000 83
imp 107 7001
imp 6997 7002
= 4668 1348
imp 7004 83
all 7005
imp 7006 83
+ 4381 1
= 7008 1349
imp 7009 83
all 7010
imp 7011 83
imp 107 7012
imp 7007 7013
all 7014
= 4723 111
imp 7016 83
all 7017
imp 7018 83
+ 4378 1
= 7020 147
imp 7021 83
all 7022
imp 7023 83
imp 107 7024
imp 7019 7025
all 7026
all 7027
spec 156 126 947
spec 7028 126 7029
spec 7015 1 7030
spec 7003 5 7031
spec 91 126 947
mp 5068 7032 7033
mp 203 7034 6620
mp 6967 6993 7035
= 442 111
= 3596 1
imp 7038 6976
spec 109 442 947
spec 7039 111 7040
mp 7037 7041 947
mp 6963 7036 7042
mp 6931 6959 7043
mp 6815 6927 7044
mp 6810 947 7045
intro 7046
= 731 126
imp 7048 83
all 7049
imp 7050 83
spec 7049 1 947
= 4871 1135
= 1433 1405
= 729 126
imp 7054 7055
+ 1 4381
= 7057 13
= 4381 5
imp 7058 7059
all 7060
spec 46 565 947
spec 7061 111 7062
spec 7056 126 7063
= 730 1
+ 3596 565
+ 3619 729
= 7067 1
* 471 25
* 728 134
= 7070 1
= 7070 731
refl 7069
law 7073
subst 7072 25 5 947 7074
subst 7071 562 1135 947 7075
= 1 7070
* 728 112
+ 3619 731
= 7078 7079
* 1348 8
+ 1349 1351
= 7081 7082
all 7083
spec 74 471 947
spec 7084 17 7085
spec 7080 1 7086
subst 7077 7069 7066 7087 7074
subst 7068 7069 1135 7076 7088
= 730 1433
= 1 3619
refl 3596
law 7092
subst 7091 3596 126 947 7093
refl 4871
law 7095
subst 7090 126 3596 7094 7096
subst 7065 7066 1135 7089 7097
mp 7053 7064 7098
mp 6807 7052 7099
intro 7100
mp 7051 947 7101
intro 7102
gen 7103
mp 106 947 7104
intro 7105
dne 7106
mp 6810 947 7107
intro 7108
mp 199 7047 7109
intro 7110
dne 7111
mp 6810 947 7112
intro 7113
gen 7114
mp 6806 947 7115
intro 7116
dne 7117
mp 6772 947 7118
intro 7119
gen 7120
mp 406 947 7121
intro 7122
dne 7123
intro 7124
intro 7125
gen 7126
gen 7127
gen 7128
mp 420 6803 7129
intro 7130
spec 213 1 947
spec 212 0 7132
mp 401 7133 947
mp 96 7134 5533
intro 7135
gen 7136
mp 403 7131 7137
intro 7138
spec 1710 1 947
subst 327 5 383 947 2225
= 2568 1
= 2571 1
+ 1 55
= 2574 8
spec 56 1 947
refl 7144
law 7147
subst 7145 55 1 7146 7148
+ 1 2405
= 2571 7150
refl 2445
law 7152
subst 7151 55 1 7146 7153
subst 7143 7144 383 7149 7154
spec 2446 1 2452
subst 7142 2445 383 7155 7156
= 843 64
subst 7158 353 2358 2504 2762
subst 2682 2444 383 7157 7159
subst 2682 383 5 7141 7160
mp 388 7140 7161
intro 7162
mp 1712 947 7163
intro 7164
gen 7165
mp 386 947 7166
intro 7167
dne 7168
intro 7169
mp 392 947 7170
spec 870 1 947
subst 2760 365 5 947 2762
subst 513 365 383 7160 7173
mp 384 7172 7174
intro 7175
mp 872 947 7176
intro 7177
gen 7178
mp 390 947 7179
intro 7180
dne 7181
intro 7182
mp 393 7171 7183
intro 7184
gen 7185
mp 397 7139 7186
intro 7187
= 8 51
imp 7189 83
all 7190
imp 7191 83
spec 212 51 7132
spec 351 1 947
spec 350 51 7194
mp 374 947 947
intro 7196
intro 7197
mp 376 947 7198
intro 7199
dne 7200
spec 225 51 947
mp 360 7201 7202
mp 364 947 947
intro 7204
intro 7205
mp 372 7203 7206
intro 7207
dne 7208
mp 364 7195 7209
mp 7192 7193 7210
mp 219 7211 5538
intro 7212
intro 7213
gen 7214
gen 7215
mp 382 7188 7216
intro 7217
+ 2464 1
= 7219 2460
imp 7220 83
all 7221
imp 7222 83
= 1416 18
imp 7224 83
all 7225
imp 7226 83
imp 7227 4993
all 7228
spec 165 5 947
spec 7229 1 7230
spec 163 51 7231
= 168 2460
imp 7233 83
all 7234
imp 7235 83
= 7219 167
imp 7237 83
all 7238
imp 7239 83
+ 111 51
+ 7241 1
= 7242 227
imp 7243 83
all 7244
imp 7245 83
= 7242 5
imp 7247 83
all 7248
imp 7249 83
imp 2645 7250
imp 7246 7251
+ 126 51
+ 7253 1
= 7254 17
imp 7255 83
all 7256
imp 7257 83
= 7254 5
imp 7259 83
all 7260
imp 7261 83
imp 107 7262
imp 7258 7263
all 7264
spec 124 2460 947
spec 7265 6 7266
spec 7252 2565 7267
= 2460 6
imp 2466 7250
spec 109 2460 947
spec 7270 6 7271
= 1 167
refl 6
law 7274
subst 7273 6 2359 2483 7275
subst 2466 2359 6 7276 2463
mp 7269 7272 7277
mp 7240 7268 7278
= 7 2460
imp 7280 83
all 7281
imp 7282 83
imp 185 2645
imp 6061 7284
spec 4848 192 4849
spec 7285 2565 7286
mp 172 7287 947
= 192 2565
= 6 1
imp 7290 185
spec 109 192 947
spec 7291 2565 7292
= 1 2460
spec 15 1 947
spec 14 51 7295
refl 2565
law 7297
subst 7294 2565 215 7296 7298
= 2460 1
s 3546
= 2468 192
add0 1
law 7303
refl 7301
law 7305
subst 7302 3546 1 7304 7306
addS 1 0
law 7308
subst 7300 7301 192 7307 7309
subst 7294 2565 192 7310 7298
subst 7290 2565 215 7296 7311
subst 7290 215 2565 7299 7312
mp 7289 7293 7313
mp 7283 7288 7314
mp 7236 7279 7315
mp 7223 7232 7316
intro 7317
gen 7318
gen 7319
mp 352 7218 7320
intro 7321
= 250 126
imp 7323 83
imp 249 7324
imp 7325 83
imp 7326 83
all 7327
imp 7328 83
imp 7329 83
all 7330
imp 7331 83
imp 219 7332
spec 262 5 947
spec 7333 1 7334
mp 219 7335 5538
imp 321 83
all 7337
imp 7338 83
imp 5718 83
all 7340
imp 7341 83
spec 7340 1 947
imp 280 5718
imp 511 5744
all 7345
imp 5838 5771
all 7347
all 7348
spec 325 111 947
spec 7349 17 7350
spec 7346 5 7351
spec 7344 1 7352
mp 254 7353 947
mp 321 7343 7354
intro 7355
mp 7342 947 7356
intro 7357
gen 7358
mp 256 947 7359
intro 7360
dne 7361
mp 7339 947 7362
intro 7363
gen 7364
mp 259 7336 7365
intro 7366
dne 7367
mp 347 947 7368
intro 7369
= 5 5
imp 190 7371
+ 59 17
= 7373 17
imp 7374 83
all 7375
imp 7376 83
imp 7377 83
imp 185 7378
imp 7379 83
imp 219 7380
imp 7381 83
imp 7372 7382
imp 7383 83
spec 345 5 947
intro 2225
mp 7372 947 7386
spec 2867 1 2868
mp 219 7388 947
mp 2865 7389 5183
intro 7390
dne 7391
intro 7392
mp 7381 7387 7393
intro 7394
mp 7384 7385 7395
intro 7396
mp 347 947 7397
intro 7398
mp 191 7370 7399
intro 7400
dne 7401
gen 7402
gen 7403
mp 349 7322 7404
intro 7405
spec 2867 17 2868
= 215 167
imp 7408 83
all 7409
imp 7410 83
imp 185 219
imp 7411 7412
spec 3095 192 3096
spec 7413 17 7414
spec 3103 1 3104
mp 96 7416 5533
mp 225 7415 7417
mp 249 947 947
intro 7419
intro 7420
mp 253 947 7421
intro 7422
dne 7423
mp 249 7418 7424
mp 270 7407 7425
mp 3808 7426 6818
intro 7427
dne 7428
intro 7429
mp 308 947 7430
mp 249 947 7424
spec 312 5 947
mp 253 947 5853
intro 7434
dne 7435
mp 251 7433 7436
intro 7437
mp 314 7432 7438
intro 7439
intro 7440
mp 318 7431 7441
intro 7442
intro 7443
gen 7444
gen 7445
gen 7446
gen 7447
mp 326 7406 7448
intro 7449
imp 5657 83
imp 511 83
all 7452
imp 7453 83
imp 3209 7454
imp 7455 83
imp 3205 7456
imp 7457 83
imp 7458 83
all 7459
imp 7460 83
spec 7459 5 947
imp 280 5828
imp 511 5732
all 7464
imp 5838 5758
all 7466
all 7467
spec 291 111 947
spec 7468 17 7469
spec 7465 5 7470
spec 7463 1 7471
mp 254 7472 947
mp 287 7462 7473
intro 7474
mp 7461 947 7475
intro 7476
gen 7477
mp 256 947 7478
intro 7479
dne 7480
mp 7451 947 7481
intro 7482
gen 7483
mp 259 7336 7484
intro 7485
dne 7486
mp 304 947 7487
intro 7488
imp 190 3481
+ 3536 1
= 7491 17
imp 7492 83
imp 332 7493
imp 7494 83
imp 7495 83
all 7496
imp 7497 83
imp 219 7498
imp 7499 83
imp 7490 7500
imp 7501 83
spec 302 0 947
mp 7490 947 3533
mp 7499 7504 7393
intro 7505
mp 7502 7503 7506
intro 7507
mp 304 947 7508
intro 7509
mp 191 7489 7510
intro 7511
dne 7512
gen 7513
gen 7514
mp 306 7450 7515
intro 7516
mp 266 947 7430
spec 281 1 947
mp 254 7519 947
intro 7520
intro 7521
mp 284 7518 7522
intro 7523
intro 7524
gen 7525
gen 7526
gen 7527
gen 7528
mp 292 7517 7529
intro 7530
spec 220 1 947
mp 219 7532 947
imp 5651 83
all 7534
imp 7535 83
imp 5663 83
all 7537
imp 7538 83
subst 327 5 192 947 2225
= 7 167
imp 7541 83
all 7542
imp 7543 83
+ 6081 5
= 7545 126
imp 7546 83
all 7547
imp 7548 83
imp 7549 83
imp 7544 7550
imp 7551 83
imp 7552 83
all 7553
spec 244 1 947
spec 243 17 7555
= 7 469
imp 7557 83
all 7558
imp 7559 83
+ 6092 1
= 7561 471
imp 7562 83
imp 7560 7563
imp 7564 83
imp 7565 83
all 7566
imp 7567 83
imp 7568 83
all 7569
imp 7570 83
= 7 472
imp 7572 83
all 7573
imp 7574 83
+ 477 1
= 7576 728
imp 7577 83
imp 7575 7578
imp 7579 83
imp 7580 83
all 7581
imp 7582 83
imp 7583 83
all 7584
imp 7585 83
spec 7584 1 947
= 168 227
imp 7588 83
all 7589
imp 7590 83
imp 7591 7547
imp 7592 83
spec 7566 5 947
mp 7591 947 947
mp 7546 7595 947
intro 7596
mp 7593 7594 7597
intro 7598
mp 7568 7587 7599
intro 7600
mp 7586 947 7601
intro 7602
gen 7603
mp 7548 947 7604
intro 7605
dne 7606
intro 7607
mp 7549 947 947
intro 7609
intro 7610
mp 7551 947 7611
intro 7612
dne 7613
mp 7549 7608 7614
intro 7615
mp 7544 947 947
intro 7617
intro 7618
mp 7551 947 7619
intro 7620
dne 7621
mp 7544 7616 7622
intro 7623
mp 7552 7624 947
mp 7571 947 7625
intro 7626
gen 7627
mp 7554 7556 7628
intro 7629
dne 7630
subst 7539 192 5 7540 7631
mp 7536 947 7632
intro 7633
gen 7634
mp 195 7533 7635
intro 7636
dne 7637
intro 7638
gen 7639
gen 7640
mp 263 7531 7641
intro 7642
= 233 167
imp 7644 83
all 7645
imp 7646 83
imp 7647 83
imp 231 7648
imp 7649 83
imp 7650 83
all 7651
imp 7652 83
imp 243 7653
all 7654
= 7545 0
imp 7656 83
all 7657
imp 7658 83
imp 7659 83
imp 7544 7660
imp 7661 83
imp 7662 83
all 7663
imp 7664 83
ind 243
+ 58 0
= 7667 0
imp 7668 83
all 7669
imp 7670 83
imp 7671 83
imp 225 7672
imp 7673 83
spec 7663 0 947
spec 225 1 947
mp 225 947 7676
* 192 0
+ 7678 0
= 7679 0
spec 7669 0 947
* 6 0
+ 7682 0
= 7683 1
mul0 192
law 7685
add0 7678
law 7687
subst 7684 7678 0 7686 7688
mp 7680 7681 7689
intro 7690
mp 7671 7677 7691
intro 7692
mp 7674 7675 7693
intro 7694
mp 7665 7666 7695
+ 480 5
= 7697 227
imp 7698 83
all 7699
imp 7700 83
imp 7701 83
imp 7560 7702
imp 7703 83
imp 7704 83
all 7705
imp 7706 83
mp 237 947 947
intro 7708
intro 7709
mp 239 947 7710
intro 7711
dne 7712
* 472 1
+ 7714 5
= 7715 469
imp 7716 83
all 7717
imp 7718 83
imp 7719 83
imp 7575 7720
imp 7721 83
imp 7722 83
all 7723
imp 7724 83
= 6 227
imp 7726 83
s 167
+ 7728 1
= 7729 469
imp 7730 83
all 7731
imp 7732 83
+ 480 167
= 7734 227
imp 7735 83
all 7736
imp 7737 83
imp 7738 83
imp 7733 7739
imp 7740 83
spec 7723 6 947
= 168 469
imp 7743 83
all 7744
imp 7745 83
imp 2459 83
s 227
+ 7748 1
= 7749 5
imp 7750 83
all 7751
imp 7752 83
imp 7747 7753
imp 2645 7754
spec 209 6 947
spec 7755 227 7756
mp 7746 7757 947
mp 7727 7758 947
mp 7733 947 7759
+ 232 6
= 7761 167
spec 7736 1 947
+ 477 167
= 7764 1
s 233
+ 477 17
s 7767
= 7768 192
refl 7766
law 7770
subst 7769 233 17 947 7771
addS 232 5
law 7773
subst 7765 7766 167 7772 7774
mp 7762 7763 7775
intro 7776
mp 7738 7760 7777
intro 7778
mp 7741 7742 7779
intro 7780
mp 7725 947 7781
intro 7782
+ 480 0
= 7784 227
imp 7785 83
all 7786
imp 7787 83
imp 7788 83
imp 3086 7789
imp 7790 83
spec 7723 0 947
spec 225 111 947
mp 3086 947 7793
* 227 192
+ 7795 0
= 7796 167
spec 7786 192 947
+ 6508 0
= 7799 1
+ 232 227
= 6351 1
+ 64 1
+ 64 167
= 7803 7804
= 1 469
subst 7273 6 227 947 7275
refl 227
law 7808
subst 7806 227 6 7807 7809
+ 58 6
refl 7811
law 7812
subst 7805 6 227 7810 7813
subst 7802 7761 167 7775 7814
mulS 227 1
law 7816
add0 7795
law 7818
subst 7800 7795 7801 7817 7819
subst 7800 7801 167 7815 7820
mp 7797 7798 7821
intro 7822
mp 7788 7794 7823
intro 7824
mp 7791 7792 7825
intro 7826
mp 7725 947 7827
intro 7828
mp 7727 7783 7829
intro 7830
dne 7831
mp 7725 947 7832
intro 7833
gen 7834
mp 236 7713 7835
intro 7836
dne 7837
intro 7838
mp 231 947 947
intro 7840
intro 7841
mp 239 947 7842
intro 7843
dne 7844
mp 231 7839 7845
mp 7707 947 7846
intro 7847
gen 7848
mp 242 947 7849
intro 7850
dne 7851
intro 7852
gen 7853
mp 7655 7696 7854
gen 7855
mp 245 7643 7856
intro 7857
gen 7417
mp 226 7858 7859
intro 7860
spec 197 1 947
mp 191 7862 7391
intro 7863
gen 7864
mp 221 7861 7865
intro 7866
spec 4848 1 4849
spec 4902 5 7868
imp 514 2645
imp 120 7870
spec 209 5 947
spec 7871 1 7872
mp 107 7873 947
mp 186 7874 947
mp 185 7869 7875
mp 203 7876 947
mp 4927 4928 7877
intro 7878
dne 7879
intro 7880
intro 7881
gen 7882
gen 7883
mp 214 7867 7884
intro 7885
mp 191 7862 947
= 470 111
imp 7888 83
all 7889
imp 7890 83
spec 7889 1 947
+ 469 5
= 7893 1
= 1 132
refl 134
law 7896
subst 7895 134 17 947 7897
subst 307 17 134 7898 6817
= 7893 127
+ 51 1465
+ 111 192
+ 126 6
= 1 7903
= 7903 1
+ 111 215
+ 126 2359
= 7907 1
+ 51 112
+ 51 1415
= 7910 215
spec 1406 1 1407
refl 7909
law 7913
subst 7911 112 1465 7912 7914
+ 126 215
+ 51 127
= 7916 7917
+ 471 8
+ 5 1496
= 7919 7920
all 7921
spec 34 111 947
spec 7922 51 7923
spec 7918 1 7924
subst 7908 7909 7901 7915 7925
= 7903 127
refl 7902
law 7928
subst 7927 192 215 7312 7929
subst 7905 7906 7901 7926 7930
subst 7904 7902 7901 7931 7929
+ 51 111
+ 7933 1
+ 51 126
+ 7935 5
= 7936 1
+ 7935 1
= 7938 7917
spec 2390 111 2391
spec 7939 1 7940
subst 7937 7909 7901 7915 7941
= 7893 13
= 469 1
spec 1406 51 1407
= 1 7253
= 7253 1
s 4267
s 5310
= 7949 192
refl 7948
law 7951
subst 7950 4267 111 4269 7952
addS 111 0
law 7954
subst 7947 7948 227 7953 7955
refl 7241
law 7957
subst 7946 7241 227 7956 7958
subst 7944 7241 7933 7945 7959
refl 492
law 7961
subst 7943 227 7933 7960 7962
subst 7894 7934 7901 7942 7963
subst 7894 7901 7902 7932 7964
subst 7900 192 5 7540 7965
subst 7894 134 17 7899 7966
mp 2951 7892 7967
intro 7968
mp 7891 947 7969
intro 7970
gen 7971
mp 195 7887 7972
intro 7973
dne 7974
mp 2954 947 7975
intro 7976
= 111 112
subst 7978 0 1 5183 5189
subst 5175 25 5 947 7979
mp 37 947 7980
intro 7981
dne 7982
mp 2954 947 7983
intro 7984
mp 191 7977 7985
intro 7986
dne 7987
mp 2954 947 7988
intro 7989
gen 7990
mp 106 947 7991
intro 7992
dne 7993
intro 7994
intro 7995
gen 7996
gen 7997
mp 210 7886 7998
intro 7999
imp 185 83
= 8 167
imp 8002 83
all 8003
imp 8004 83
imp 8001 8005
all 8006
imp 205 8007
all 8008
imp 96 83
imp 8010 401
all 8011
ind 205
mp 96 947 5533
intro 8014
dne 8015
intro 8016
gen 8017
mp 8012 8013 8018
= 25 227
imp 8020 83
all 8021
imp 8022 83
= 8 469
imp 8024 83
all 8025
imp 8026 83
spec 174 1 947
spec 173 17 8028
imp 4839 83
imp 8030 6070
spec 8031 1 947
imp 4839 6029
spec 174 17 947
spec 8033 1 8034
mp 120 8035 947
subst 3090 192 5 7540 8036
mp 2954 947 8037
intro 8038
mp 4963 8032 8039
mp 4808 8029 8040
subst 8027 192 5 7540 8041
mp 8023 947 8042
intro 8043
gen 8044
mp 195 7887 8045
intro 8046
dne 8047
mp 8005 947 8048
intro 8049
= 8 227
imp 8051 83
all 8052
imp 8053 83
spec 96 6 947
subst 8054 0 1 5183 8055
mp 8005 947 8056
intro 8057
mp 191 8050 8058
intro 8059
dne 8060
intro 8061
gen 8062
intro 8063
gen 8064
mp 8009 8019 8065
mp 206 8000 8066
intro 8067
= 192 0
imp 8069 83
= 6 192
imp 8071 83
all 8072
imp 8073 83
imp 8070 8074
imp 197 8075
all 8076
imp 3481 83
= 0 192
imp 8079 83
all 8080
imp 8081 83
imp 8078 8082
ind 197
mp 3481 947 3532
intro 8085
dne 8086
intro 8087
mp 8083 8084 8088
= 192 192
spec 8072 1 947
refl 192
law 8092
mp 8090 8091 8093
intro 8094
intro 8095
intro 8096
gen 8097
mp 8077 8089 8098
mp 198 8068 8099
intro 8100
mp 185 7869 947
spec 109 1 947
spec 108 5 8103
mp 355 8104 4238
mp 203 8102 8105
mp 4927 4928 8106
intro 8107
intro 8108
gen 8109
gen 8110
mp 189 8101 8111
intro 8112
nz 1
law 8114
+ 5 192
= 8116 2467
+ 1 6
= 8118 3546
= 6 0
imp 8119 8120
+ 1 167
= 8122 13
= 167 5
imp 8123 8124
all 8125
spec 46 192 947
spec 8126 0 8127
spec 8121 5 8128
+ 17 6
= 8130 1
+ 167 5
= 8132 1
subst 8133 5 2467 5281 947
+ 51 13
= 1 8132
+ 2361 5
= 8137 1
+ 51 18
= 8139 215
refl 2388
law 8141
subst 8140 8 13 6794 8142
spec 2386 1 2392
subst 8138 2388 8135 8143 8144
= 8132 13
refl 7
law 8147
subst 8146 6 2359 2483 8148
subst 8133 2387 8135 8145 8149
subst 8136 7 8135 8150 8148
+ 5 215
+ 17 2359
= 8153 1
spec 2374 1 2380
subst 8154 2388 8135 8143 8155
= 8130 25
refl 8116
law 8158
subst 8157 192 215 7312 8159
subst 8131 8152 8135 8156 8160
subst 8131 8135 7 8151 8161
subst 8131 7 2467 8134 8162
mp 8117 8129 8163
mp 8069 8115 8164
mp 83 947 8165
intro 8166
gen 8167
mp 178 947 8168
intro 8169
dne 8170
intro 8171
gen 8172
mp 181 8113 8173
intro 8174
spec 6059 1 947
+ 227 5
= 8177 192
subst 327 5 25 5161 2225
= 8177 1
+ 51 42
s 25
s 134
= 1 8183
= 8183 1
+ 42 51
+ 623 51
= 8187 1
+ 1 2361
= 8152 2388
spec 34 1 947
spec 33 51 8191
spec 8190 17 8192
+ 1 2464
+ 5 7241
= 8195 8
spec 4467 51 4468
refl 8194
law 8198
subst 8196 2464 2361 8197 8199
= 4929 2376
spec 23 1 947
spec 22 17 8202
spec 8201 51 8203
subst 8188 8194 8189 8200 8204
subst 8188 8189 8181 8193 8205
s 42
= 1 8187
+ 42 0
s 8209
+ 623 0
s 8211
= 8212 192
add0 42
law 8214
refl 8210
law 8216
subst 8213 8209 42 8215 8217
addS 42 0
law 8219
subst 8188 8210 8207 8218 8220
refl 8186
law 8222
subst 8208 8186 8207 8221 8223
= 8183 192
refl 8182
law 8226
subst 8225 25 42 4469 8227
subst 8185 8207 8186 8224 8228
subst 8185 8186 8181 8206 8229
subst 8184 8182 8181 8230 8227
+ 7933 5
= 8232 1
+ 51 134
= 8234 215
refl 2373
law 8236
subst 8235 25 42 4469 8237
= 7934 7909
spec 2390 17 2391
spec 8239 1 8240
subst 8233 2373 8181 8238 8241
= 8177 13
= 227 1
= 1 7241
= 7241 1
= 7948 192
refl 2470
law 8248
subst 8247 2469 17 4258 8249
addS 17 0
law 8251
subst 8246 2470 167 8250 8252
refl 2464
law 8254
subst 8245 2464 167 8253 8255
subst 8244 2464 2361 8197 8256
refl 168
law 8258
subst 8243 167 2361 8257 8259
subst 8180 2385 8181 8242 8260
subst 8180 8181 8182 8231 8261
subst 8178 25 5 8179 8262
mp 169 8176 8263
intro 8264
mp 6061 947 8265
intro 8266
gen 8267
mp 106 947 8268
intro 8269
dne 8270
intro 8271
gen 8272
gen 8273
mp 175 8175 8274
intro 8275
spec 129 1 947
+ 112 5
= 8278 18
= 1416 112
= 1415 111
imp 8280 8281
= 5069 8
= 1094 5
imp 8283 8284
all 8285
spec 40 112 947
spec 8286 17 8287
spec 8282 5 8288
+ 1415 17
= 8290 1
+ 1 623
+ 132 5
= 1 8293
= 8293 1
+ 561 5
= 8296 1
+ 5 1465
spec 2378 1 2379
spec 32 111 8299
+ 17 1415
= 8301 25
refl 2376
law 8303
subst 8302 112 1465 7912 8304
+ 17 127
= 4938 8306
spec 2531 111 2532
spec 8307 1 8308
subst 8297 2376 8298 8305 8309
subst 8297 8298 8292 8300 8310
= 8293 13
refl 158
law 8313
subst 8312 134 623 4758 8314
subst 8295 4929 8292 8311 8315
subst 8294 158 8292 8316 8314
+ 1465 5
+ 4813 17
= 8319 1
+ 1 134
+ 5 132
= 8322 8
refl 8321
law 8324
subst 8323 134 623 4758 8325
+ 4813 1
= 8327 1394
spec 22 111 8202
spec 8328 5 8329
subst 8320 8321 8292 8326 8330
= 8290 42
refl 8278
law 8333
subst 8332 112 1465 7912 8334
subst 8291 8318 8292 8331 8335
subst 8291 8292 158 8317 8336
subst 8291 158 18 947 8337
mp 8279 8289 8338
mp 113 8277 8339
intro 8340
mp 131 947 8341
intro 8342
gen 8343
mp 161 947 8344
intro 8345
dne 8346
intro 8347
gen 8348
gen 8349
gen 8350
mp 166 8276 8351
intro 8352
* 471 111
+ 8354 1
= 8355 145
imp 8356 83
all 8357
imp 8358 83
* 728 126
+ 8360 1
= 8361 8354
imp 8362 83
all 8363
imp 8364 83
* 5 111
+ 8366 444
+ 8354 8367
= 8368 145
spec 8363 8367 947
* 17 126
+ 8371 64
+ 8360 8372
= 8373 5367
= 1 5082
refl 5070
law 8376
subst 8375 5070 126 947 8377
subst 2175 126 5070 8378 6189
* 5082 5
+ 8371 8380
+ 8360 8381
* 5082 1
= 8382 8383
= 1 1415
refl 112
law 8386
subst 8385 112 17 947 8387
subst 307 17 112 8388 6817
= 8382 1
* 111 471
+ 8366 8391
+ 1377 8392
+ 64 8393
* 5070 112
* 5082 1415
= 1 8396
= 8396 1
* 4820 1465
+ 17 728
* 8400 4813
= 8401 1
+ 64 8366
+ 1377 8391
+ 8403 8404
* 5 17
+ 8406 8371
* 126 728
+ 1384 8408
+ 8407 8409
= 8410 1
+ 8366 8404
+ 64 8412
+ 8371 8409
+ 8406 8414
+ 8406 1
= 8415 8416
+ 8371 1389
+ 8371 1
+ 1384 8419
= 8418 8420
+ 8391 8
+ 8391 1
+ 5 8423
= 8422 8424
all 8425
spec 34 8366 947
spec 8426 1377 8427
spec 8421 8391 8428
refl 8413
law 8430
subst 8417 8412 8393 8429 8431
+ 8407 1
+ 8406 8419
= 8433 8434
* 17 111
+ 8436 5
+ 8437 1
+ 8436 8
= 8438 8439
all 8440
spec 23 64 947
spec 8441 8366 8442
spec 8435 8404 8443
subst 8411 8413 8394 8432 8444
* 5 1465
* 471 1465
+ 8446 8447
* 17 4813
* 728 4813
+ 8449 8450
= 8451 1
+ 8403 8447
+ 8407 8450
= 8454 8433
= 8450 1
+ 565 8354
+ 729 8360
= 8458 1
+ 1377 8354
+ 1384 8360
= 8461 1389
spec 1427 111 1428
refl 8460
law 8464
subst 8462 8354 8391 8463 8465
+ 1 8360
= 8458 8467
refl 8457
law 8469
subst 8468 565 1377 1429 8470
subst 8459 8460 8404 8466 8471
* 728 8
+ 729 731
= 8473 8474
spec 7084 1 7085
spec 8475 111 8476
subst 8456 8457 8404 8472 8477
refl 8453
law 8479
subst 8455 8447 8404 8478 8480
+ 1 8450
= 8451 8482
= 8449 1
+ 59 8366
+ 69 8371
+ 1 8371
= 8486 8487
= 70 2587
spec 66 5 947
spec 8489 1 8490
refl 8485
law 8492
subst 8488 59 64 8491 8493
* 111 8
+ 147 309
= 8495 8496
all 8497
spec 74 5 947
spec 8498 1 8499
spec 72 111 8500
subst 8484 8485 8403 8494 8501
refl 8448
law 8503
subst 8483 8446 8403 8502 8504
subst 8452 8453 8405 8481 8505
* 8400 1
+ 70 731
= 8507 8508
* 134 1
+ 309 59
= 8510 8511
all 8512
spec 80 5 947
spec 8513 471 8514
spec 8509 1465 8515
subst 8402 8448 8405 8506 8516
subst 8402 8405 8394 8445 8517
* 4820 112
* 8400 1415
= 8520 8507
refl 8519
law 8522
subst 8521 112 1465 7912 8523
* 1 1415
= 8396 8525
spec 4539 5 4540
refl 8395
law 8528
subst 8526 5070 4820 8527 8529
subst 8398 8519 8399 8524 8530
subst 8398 8399 8394 8518 8531
subst 8397 8395 8394 8532 8529
+ 1377 8366
+ 64 8534
+ 8391 8535
+ 1384 8371
+ 8406 8537
+ 8408 8538
= 8539 1
+ 8391 8534
+ 64 8541
+ 8408 8537
+ 8406 8543
= 8544 8416
= 8543 1
+ 8391 8366
+ 1377 8547
+ 8408 8371
+ 1384 8549
= 8550 1389
+ 8408 1
+ 1 8408
= 8552 8553
spec 15 8391 947
spec 8554 8366 8555
refl 8548
law 8557
subst 8551 8547 8392 8556 8558
+ 8408 1389
+ 1384 8552
= 8560 8561
* 471 1348
+ 8563 8
+ 8563 1
+ 5 8565
= 8564 8566
all 8567
spec 34 8391 947
spec 8568 1377 8569
spec 8562 8366 8570
subst 8546 8548 8393 8559 8571
refl 8542
law 8573
subst 8545 8541 8393 8572 8574
+ 8408 8416
+ 8406 8552
= 8576 8577
spec 8568 64 8569
spec 8578 8534 8579
subst 8540 8542 8394 8575 8580
* 5070 1
+ 8366 8582
+ 8391 8583
+ 8408 8381
= 8585 8552
= 8381 1
+ 64 1377
+ 8366 8588
+ 8406 1384
+ 8371 8590
= 8591 1
+ 8366 1377
+ 64 8593
+ 8371 1384
+ 8406 8595
= 8596 8416
= 8419 8487
spec 15 8366 947
spec 8598 1377 8599
refl 8594
law 8601
subst 8597 8593 8534 8600 8602
+ 8371 8416
= 8604 8434
spec 8426 64 8427
spec 8605 1377 8606
subst 8592 8594 8535 8603 8607
= 8381 8419
= 8380 1
* 4820 1
* 8400 5
= 8612 1
+ 59 565
+ 69 729
= 8615 1
+ 64 565
+ 8406 729
= 8618 8416
refl 8617
law 8620
subst 8619 565 1377 1429 8621
= 8615 1433
refl 8614
law 8624
subst 8623 59 64 8491 8625
subst 8616 8617 8588 8622 8626
spec 8509 1 8515
subst 8613 8614 8588 8627 8628
= 8380 64
refl 8582
law 8631
subst 8630 5070 4820 8527 8632
subst 8610 8611 8588 8629 8633
refl 8583
law 8635
subst 8609 8582 8588 8634 8636
subst 8587 8589 8535 8608 8637
refl 8584
law 8639
subst 8586 8583 8535 8638 8640
+ 1 8381
= 8382 8642
+ 8354 8583
refl 8644
law 8645
subst 8643 8354 8391 8463 8646
subst 8390 8584 8536 8641 8647
subst 8390 8536 8394 8581 8648
subst 8390 8394 8395 8533 8649
subst 8384 112 17 8389 8650
subst 8374 5070 126 8379 8651
mp 8369 8370 8652
intro 8653
mp 8365 947 8654
intro 8655
gen 8656
mp 115 947 8657
intro 8658
dne 8659
mp 8359 947 8660
intro 8661
gen 8662
mp 130 947 8663
intro 8664
dne 8665
intro 8666
intro 8667
gen 8668
gen 8669
gen 8670
gen 8671
mp 157 8353 8672
intro 8673
+ 1337 1
= 8675 132
imp 8676 83
all 8677
imp 8678 83
+ 1347 1
= 8680 1337
imp 8681 83
all 8682
imp 8683 83
+ 1337 8
= 8685 132
spec 8682 8 947
+ 1347 18
= 8688 1465
= 8688 5083
= 8688 1
+ 5 1530
+ 1 8692
+ 5070 112
+ 5082 1415
= 1 8695
= 8695 1
+ 4820 1465
+ 8400 4813
= 8699 1
+ 1 1530
+ 5 8701
spec 32 1530 8299
+ 471 1465
+ 5 8704
+ 728 4813
+ 17 8706
= 8707 25
= 8706 1
+ 1 1337
+ 5 1347
= 8711 8
spec 4539 111 4540
refl 8710
law 8714
subst 8712 1337 1530 8713 8715
+ 1348 8
+ 5 4668
= 8717 8718
all 8719
spec 34 471 947
spec 8720 1 8721
spec 4424 111 8722
subst 8709 8710 8701 8716 8723
refl 8705
law 8725
subst 8708 8704 8701 8724 8726
+ 8400 1
+ 17 4422
= 8728 8729
spec 2531 471 2532
spec 8730 1465 8731
subst 8700 8705 8702 8727 8732
subst 8700 8702 8693 8703 8733
+ 4820 112
+ 8400 1415
= 8736 8728
refl 8735
law 8738
subst 8737 112 1465 7912 8739
+ 1 1415
= 8695 8741
refl 8694
law 8743
subst 8742 5070 4820 8527 8744
subst 8697 8735 8698 8740 8745
subst 8697 8698 8693 8734 8746
subst 8696 8694 8693 8747 8744
+ 1530 13
+ 5414 4900
= 8750 1
+ 1 4820
+ 111 8752
+ 5 8400
+ 126 8754
= 8755 1
+ 111 4820
+ 1 8757
+ 126 8400
+ 5 8759
= 8760 8
+ 126 25
= 8762 8306
spec 7922 5 7923
spec 8763 471 8764
refl 8758
law 8766
subst 8761 8757 8692 8765 8767
spec 7922 1 7923
spec 1395 4820 8769
subst 8756 8758 8693 8768 8770
+ 471 13
+ 111 8772
+ 728 4900
+ 126 8774
= 8775 127
= 8774 1
+ 1 5070
+ 5 5082
= 8779 8
refl 8778
law 8781
subst 8780 5070 4820 8527 8782
spec 4424 5 8722
subst 8777 8778 8752 8783 8784
refl 8773
law 8786
subst 8776 8772 8752 8785 8787
+ 5414 1
+ 126 4422
= 8789 8790
= 6842 7919
all 8792
spec 23 111 947
spec 8793 471 8794
spec 8791 13 8795
subst 8751 8773 8753 8788 8796
subst 8751 8753 8693 8771 8797
+ 1530 8
+ 5414 18
= 8800 8789
refl 8799
law 8802
subst 8801 8 13 6794 8803
+ 1 18
= 8688 8805
refl 8685
law 8807
subst 8806 1337 1530 8713 8808
subst 8691 8799 8749 8804 8809
subst 8691 8749 8693 8798 8810
subst 8691 8693 8694 8748 8811
subst 8690 112 17 8389 8812
subst 8689 5070 126 8379 8813
mp 8686 8687 8814
intro 8815
mp 8684 947 8816
intro 8817
gen 8818
mp 115 947 8819
intro 8820
dne 8821
mp 8679 947 8822
intro 8823
gen 8824
mp 130 947 8825
intro 8826
dne 8827
intro 8828
intro 8829
gen 8830
gen 8831
gen 8832
gen 8833
mp 144 8674 8834
intro 8835
= 1393 17
spec 5620 8 947
+ 471 18
= 8839 1
= 8839 13
= 1 1094
refl 1415
law 8843
subst 8842 1415 111 947 8844
refl 111
law 8846
subst 1859 111 1415 8845 8847
+ 1 4813
+ 1094 5
= 1 8850
= 8850 1
+ 4950 5
= 8853 1
+ 5 1405
spec 32 126 8299
+ 17 5070
= 8857 25
spec 1498 1 1499
refl 1394
law 8860
subst 8858 127 1405 8859 8861
+ 17 1496
= 4951 8863
spec 2531 126 2532
spec 8864 1 8865
subst 8854 1394 8855 8862 8866
subst 8854 8855 8849 8856 8867
= 8850 13
spec 1498 5 1499
refl 1416
law 8871
subst 8869 1415 4813 8870 8872
subst 8852 8327 8849 8868 8873
subst 8851 1416 8849 8874 8872
+ 126 13
+ 471 4900
= 8877 1
+ 5 1094
= 8879 8
refl 8741
law 8881
subst 8880 1415 4813 8870 8882
spec 4425 1 4426
spec 7921 5 8884
subst 8878 8741 8849 8883 8885
= 8839 1496
refl 1393
law 8888
subst 8887 8 13 6794 8889
subst 8840 8876 8849 8886 8890
subst 8840 8849 1416 8875 8891
subst 8841 1415 111 8848 8892
subst 8840 112 17 8389 8893
mp 8837 8838 8894
intro 8895
mp 5622 947 8896
intro 8897
gen 8898
mp 115 947 8899
intro 8900
dne 8901
mp 4993 947 8902
intro 8903
gen 8904
mp 115 947 8905
intro 8906
dne 8907
intro 8908
intro 8909
gen 8910
gen 8911
gen 8912
mp 125 8836 8913
intro 8914
= 2467 1
spec 105 0 947
= 2469 1
subst 8918 5 1 947 2473
mp 8916 8917 8919
intro 8920
intro 8921
gen 8922
gen 8923
mp 110 8915 8924
intro 8925
= 2565 192
spec 99 51 947
= 1 6
subst 8929 192 215 7312 8093
subst 7300 215 192 8930 7296
mp 8927 8928 8931
intro 8932
gen 8933
mp 102 8926 8934
intro 8935
spec 94 1 947
mp 3 8937 5861
intro 8938
gen 8939
mp 97 8936 8940
intro 8941
= 3546 1
spec 89 0 947
mp 8943 8944 7304
intro 8945
gen 8946
mp 92 8942 8947
intro 8948
* 1 0
= 8950 0
spec 84 0 947
mul0 1
law 8953
mp 8951 8952 8954
intro 8955
gen 8956
mp 87 8949 8957
intro 8958
* 596 5
= 8960 1
* 1 18
* 5 596
= 8963 1
+ 2587 64
+ 8366 8406
= 8966 1
+ 70 64
+ 147 8406
= 8969 5496
spec 66 1 947
spec 65 5 8971
refl 8968
law 8973
subst 8970 64 59 8972 8974
+ 1 8406
= 8966 8976
spec 65 17 8971
refl 8965
law 8979
subst 8977 2587 70 8978 8980
subst 8967 8968 77 8975 8981
* 5 112
+ 8366 59
= 8983 8984
spec 74 1 947
spec 73 17 8986
spec 8985 5 8987
subst 8964 8965 77 8982 8988
* 596 1
* 1 596
= 8990 8991
spec 66 18 947
spec 8992 1 8993
subst 8961 8962 77 8989 8994
gen 8995
gen 8996
gen 8997
mp 81 8959 8998
intro 8999
* 17 8116
* 17 192
+ 69 9002
= 9001 9003
imp 72 9004
all 9005
* 5 3546
+ 59 3536
= 9007 9008
ind 72
* 17 2467
= 9011 1
= 69 1
+ 59 0
+ 69 0
= 9015 250
= 1 3540
refl 3536
law 9018
subst 9017 3536 0 3549 9019
refl 9014
law 9021
subst 9016 0 3536 9020 9022
= 1 9015
add0 59
law 9025
subst 9024 9014 59 9026 9022
subst 9013 9014 9008 9023 9027
= 9011 70
refl 9007
law 9030
subst 9029 3546 1 7304 9031
subst 9012 59 9008 9028 9032
mp 9009 9010 9033
* 111 8130
= 9035 1
* 17 9
s 18
* 111 9038
= 9039 1
+ 68 17
* 111 18
+ 9042 111
= 9043 1
+ 71 17
+ 275 147
+ 9046 111
= 9047 1
+ 70 17
+ 69 9049
+ 147 111
+ 275 9051
= 9052 276
* 111 6
= 1 9054
mulS 17 1
law 9056
refl 9002
law 9058
subst 9055 9002 9049 9057 9059
refl 9050
law 9061
subst 9053 9049 9002 9060 9062
+ 9046 1
+ 275 5496
= 9064 9065
+ 5907 1
+ 497 8
= 9067 9068
all 9069
spec 23 69 947
spec 9070 70 9071
spec 9066 17 9072
subst 9048 9050 9003 9063 9073
= 9043 1465
refl 9041
law 9076
subst 9075 68 71 947 9077
subst 9044 9045 9003 9074 9078
mulS 17 8
law 9080
subst 9040 9041 9003 9079 9081
= 9035 309
addS 5 1
law 9084
refl 9001
law 9086
subst 9083 8116 9 9085 9087
subst 9036 9037 9003 9082 9088
intro 9089
gen 9090
mp 9006 9034 9091
gen 9092
gen 9093
mp 75 9000 9094
intro 9095
* 5 192
* 192 5
= 9097 9098
imp 65 9099
all 9100
= 8950 48
ind 65
= 3536 1
= 1 675
refl 48
law 9106
subst 9105 48 0 4260 9107
subst 9104 0 48 9108 8954
mp 9102 9103 9109
* 17 6
= 9111 1
+ 59 5
+ 69 17
= 9114 1
+ 64 5
* 6 17
= 1 9117
spec 62 1 947
spec 61 5 9119
refl 9098
law 9121
subst 9118 9098 9116 9120 9122
= 9114 42
refl 9113
law 9125
subst 9124 59 64 947 9126
subst 9115 9116 9098 9123 9127
mulS 5 1
law 9129
subst 9112 9113 9098 9128 9130
intro 9131
gen 9132
mp 9101 9110 9133
gen 9134
mp 67 9096 9135
intro 9136
* 6 192
+ 9097 192
= 9138 9139
imp 61 9140
all 9141
+ 8950 0
= 7678 9143
ind 61
= 7682 1
= 1 3537
add0 8950
law 9148
refl 9143
law 9150
subst 9147 9143 8950 9149 9151
= 1 3536
refl 8950
law 9154
subst 9153 8950 0 8954 9155
subst 2865 8950 9143 9152 9156
subst 9146 0 9143 9157 7686
mp 9144 9145 9158
* 167 6
= 9160 1
+ 6078 167
= 9162 1
+ 60 6
+ 69 5
+ 9165 167
= 9166 1
+ 60 5
s 9168
+ 9165 17
s 9170
= 9171 1
+ 9113 1
s 9173
+ 9114 5
s 9175
= 9176 1
+ 9113 192
+ 9114 6
= 9179 8118
= 1 9111
refl 9097
law 9182
subst 9181 9097 9113 9130 9183
refl 9178
law 9185
subst 9180 9113 9097 9184 9186
= 1 9179
addS 9113 1
law 9189
subst 9188 9178 9174 9190 9186
subst 9177 9178 9139 9187 9191
= 9171 192
+ 9165 1
+ 250 5
= 9194 9195
+ 5859 1
+ 276 5
= 9197 9198
all 9199
spec 29 59 947
spec 9200 1 9201
spec 9196 5 9202
refl 9169
law 9204
subst 9193 9168 9173 9203 9205
subst 9172 9174 9139 9192 9206
addS 60 5
law 9208
subst 9167 9169 9139 9207 9209
= 9162 8122
subst 9211 58 60 947 7813
subst 9163 9164 9139 9210 9212
mulS 6 1
law 9214
subst 9161 7811 9139 9213 9215
intro 9216
gen 9217
mp 9142 9159 9218
gen 9219
mp 63 9137 9220
intro 9221
* 51 192
= 9223 192
imp 56 9224
all 9225
* 51 0
= 9227 0
ind 56
mul0 51
law 9230
mp 9228 9229 9231
* 51 6
= 9233 1
+ 55 51
+ 2405 51
= 9236 1
+ 55 0
s 9238
+ 2405 0
s 9240
= 9241 1
s 55
s 2405
= 9244 192
refl 9243
law 9246
subst 9245 55 1 947 9247
= 9241 192
add0 55
law 9250
refl 9239
law 9252
subst 9249 9238 55 9251 9253
subst 9242 9243 192 9248 9254
addS 55 0
law 9256
subst 9237 9239 192 9255 9257
mulS 51 1
law 9259
subst 9234 9235 192 9258 9260
intro 9261
gen 9262
mp 9226 9232 9263
mp 57 9222 9264
intro 9265
= 5588 1
+ 8950 1
+ 3536 5
= 9269 1
= 9269 13
refl 9268
law 9272
subst 9271 8950 0 8954 9273
subst 9270 2 1 5861 9274
mulS 1 0
law 9276
subst 9267 9268 1 9275 9277
gen 9278
mp 54 9266 9279
intro 9280
* 0 192
= 9282 0
imp 49 9283
all 9284
* 0 0
= 9286 0
ind 49
mul0 0
law 9289
mp 9287 9288 9290
* 0 6
= 9292 1
+ 48 0
+ 675 0
= 9295 1
add0 48
law 9297
subst 9296 48 0 947 9298
mulS 0 1
law 9300
subst 9293 9294 0 9299 9301
intro 9302
gen 9303
mp 9285 9291 9304
mp 50 9281 9305
intro 9306
= 112 25
imp 9308 3577
= 127 8
imp 9310 3656
all 9311
spec 40 17 947
spec 9312 5 9313
spec 9309 1 9314
= 623 1
spec 14 5 7295
subst 9316 13 8 9317 947
subst 5168 42 8 9318 4469
mp 36 9315 9319
intro 9320
gen 9321
gen 9322
gen 9323
mp 47 9307 9324
intro 9325
+ 17 192
= 9327 8116
imp 9328 37
imp 38 9329
all 9330
= 2467 3546
imp 9332 103
ind 38
subst 8918 3546 1 7304 947
subst 513 2467 1 9335 5281
intro 9336
mp 9333 9334 9337
= 8182 9
inj 25 8
law 9340
+ 111 6
= 9342 1
subst 9343 8116 9 9085 947
= 1 9342
addS 17 1
law 9346
refl 9327
law 9348
subst 9345 9327 8182 9347 9349
subst 8185 9327 9 9344 9350
mp 9339 9341 9351
mp 36 947 9352
intro 9353
intro 9354
gen 9355
mp 9331 9338 9356
gen 9357
gen 9358
mp 41 9326 9359
intro 9360
+ 111 18
= 9362 1
+ 596 5
= 9364 1
+ 4900 1
+ 17 112
= 613 9367
spec 2531 17 2532
spec 9368 1 9369
= 9364 13
refl 19
law 9372
subst 9371 18 4900 4910 9373
subst 9365 9366 31 9370 9374
= 1 9364
+ 596 1
+ 111 25
= 9377 9378
spec 1418 5 1419
spec 9379 1 9380
subst 9376 19 20 9381 9373
subst 9363 19 31 9375 9382
gen 9383
gen 9384
gen 9385
mp 35 9361 9386
intro 9387
+ 17 13
+ 134 17
= 1 9390
spec 1418 1 1419
spec 2530 5 9392
refl 26
law 9394
subst 9391 26 9389 9393 9395
= 9362 112
refl 20
law 9398
subst 9397 8 13 6794 9399
subst 9363 9389 26 9396 9400
subst 9365 20 26 9401 9381
gen 9402
gen 9403
gen 9404
mp 30 9388 9405
intro 9406
+ 18 192
+ 17 8116
= 9408 9409
imp 21 9410
all 9411
+ 8 0
+ 5 3546
= 9413 9414
ind 21
+ 18 0
= 9417 1
= 18 25
= 1 2467
refl 3546
law 9421
subst 9420 3546 1 7304 9422
subst 9419 1 3546 9423 5283
add0 8
law 9425
subst 9418 8 9414 9424 9426
mp 9415 9416 9427
+ 596 6
= 9429 1
s 19
s 9364
= 9432 1
s 20
s 9362
= 9435 1
+ 17 9
+ 111 9038
= 9438 112
= 1 8130
subst 9440 8116 9 9085 8159
refl 9437
law 9442
subst 9439 9 8116 9441 9443
= 1 9438
addS 17 8
law 9446
subst 9445 9437 9434 9447 9443
subst 9436 9437 9409 9444 9448
= 9432 192
refl 9431
law 9451
subst 9450 19 20 947 9452
subst 9433 9434 9409 9449 9453
addS 18 1
law 9455
subst 9430 9431 9409 9454 9456
intro 9457
gen 9458
mp 9412 9428 9459
gen 9460
gen 9461
mp 24 9407 9462
intro 9463
+ 192 5
= 8116 9465
imp 14 9466
all 9467
= 3546 2
ind 14
= 1 6832
refl 2
law 9472
subst 9471 2 1 5861 9473
subst 8916 1 2 9474 7304
mp 9469 9470 9475
= 9038 1
s 13
+ 6 17
= 1 9479
spec 11 1 947
spec 10 5 9481
refl 9465
law 9483
subst 9480 9465 9478 9482 9484
= 9038 192
refl 9
law 9487
subst 9486 8 13 947 9488
subst 9477 9478 9465 9485 9489
subst 8131 9 9465 9490 9085
intro 9491
gen 9492
mp 9468 9476 9493
gen 9494
mp 16 9464 9495
intro 9496
+ 6 192
s 8116
= 9498 9499
imp 10 9500
all 9501
+ 192 0
= 9503 7301
ind 10
+ 6 0
= 9506 1
subst 8071 1 3546 9423 8093
add0 192
law 9509
subst 9507 192 7301 9508 9510
mp 9504 9505 9511
+ 167 6
= 9513 1
s 7
s 8132
= 9516 1
s 9
s 9038
= 9519 192
refl 9518
law 9521
subst 9520 9 8116 9441 9522
= 9516 192
refl 9515
law 9525
subst 9524 7 9 947 9526
subst 9517 9518 9499 9523 9527
addS 6 1
law 9529
subst 9514 9515 9499 9528 9530
intro 9531
gen 9532
mp 9502 9512 9533
gen 9534
mp 12 9497 9535
intro 9536
+ 0 192
= 9538 192
imp 3 9539
all 9540
= 3543 0
ind 3
mp 9542 9543 3545
+ 0 6
= 9545 1
s 2
s 6832
= 9548 192
refl 9547
law 9550
subst 9549 2 1 947 9551
addS 0 1
law 9553
subst 9546 9547 192 9552 9554
intro 9555
gen 9556
mp 9541 9544 9557
mp 4 9537 9558"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 6
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 4 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((n0 + n1) = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → (((((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False)) → ((((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)) → False)) → False)) → (((((((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False)) → ((((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)) → False)) → False) → ((∀ n2 : Nat, (((n0 + n1) = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n0 + n1) = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (((∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∃ n2 : Nat, (n1 = (n2 + n2)))) ∧ ((∃ n2 : Nat, (n1 = (n2 + n2))) → (∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))))))) ∧ ((((∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∃ n2 : Nat, (n1 = (n2 + n2)))) ∧ ((∃ n2 : Nat, (n1 = (n2 + n2))) → (∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))))) → (∃ n2 : Nat, ((n0 + n1) = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))))))) :=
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
