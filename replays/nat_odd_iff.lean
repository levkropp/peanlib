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
= 3 1
= 4 0
imp 12 13
+ 2 4
= 15 3
imp 16 8
all 17
imp 18 8
s 0
+ 20 4
= 21 3
imp 22 8
all 23
imp 24 8
+ 5 0
v n2
= 26 27
imp 28 8
all 29
imp 30 8
imp 31 8
imp 25 32
imp 33 8
imp 19 34
imp 35 8
imp 14 36
imp 37 8
= 4 2
imp 38 39
all 40
imp 11 41
imp 41 11
imp 43 8
imp 42 44
imp 45 8
all 46"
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
imp 258 83
imp 248 249
all 835
imp 834 836
imp 836 834
imp 838 83
imp 837 839
imp 840 83
all 841
* 224 5
+ 843 51
= 236 844
imp 845 83
all 846
all 847
imp 847 83
imp 849 83
all 850
= 844 254
imp 852 83
all 853
imp 854 83
imp 855 83
all 856
+ 236 51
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
imp 836 862
imp 862 836
hyp
spec 841 1 871
mp 837 871 871
intro 873
intro 874
mp 840 872 875
intro 876
dne 877
spec 867 1 871
mp 864 871 871
intro 880
intro 881
mp 866 879 882
intro 883
dne 884
mp 862 885 871
mp 834 878 886
intro 887
mp 870 871 888
mp 863 871 871
intro 890
intro 891
mp 866 879 892
intro 893
dne 894
mp 838 871 871
intro 896
intro 897
mp 840 872 898
intro 899
dne 900
mp 836 901 871
mp 834 895 902
intro 903
mp 869 889 904
intro 905
gen 906
intro 907
imp 225 190
+ 843 1
= 910 17
imp 911 83
imp 235 912
imp 913 83
imp 914 83
all 915
imp 916 83
imp 231 917
imp 918 83
imp 909 919
imp 920 83
imp 921 83
all 922
spec 422 1 871
spec 421 224 924
= 17 858
imp 926 83
all 927
imp 928 83
imp 225 514
= 237 111
imp 931 83
all 932
imp 933 83
imp 934 83
imp 235 935
imp 936 83
imp 231 937
imp 938 83
imp 930 939
imp 940 83
imp 941 83
all 942
imp 818 83
all 944
imp 945 83
spec 548 5 871
spec 946 224 947
= 111 858
imp 949 83
all 950
imp 951 83
= 17 844
spec 950 5 871
* 224 17
+ 955 51
= 1 956
= 956 1
imp 225 382
+ 955 1
= 960 111
imp 961 83
imp 235 962
imp 963 83
imp 964 83
all 965
imp 966 83
imp 231 967
imp 968 83
imp 959 969
imp 970 83
imp 225 381
* 224 111
+ 973 1
= 974 126
imp 975 83
imp 235 976
imp 977 83
imp 978 83
all 979
imp 980 83
imp 231 981
imp 982 83
imp 972 983
imp 984 83
imp 225 487
= 237 126
imp 987 83
all 988
imp 989 83
imp 990 83
imp 235 991
imp 992 83
imp 231 993
imp 994 83
imp 986 995
imp 996 83
imp 997 961
imp 985 998
= 960 433
imp 1000 83
imp 235 1001
imp 1002 83
imp 1003 83
all 1004
imp 1005 83
imp 231 1006
imp 1007 83
imp 959 1008
imp 1009 83
= 1 126
imp 225 1011
= 237 433
imp 1013 83
all 1014
imp 1015 83
imp 1016 83
imp 235 1017
imp 1018 83
imp 231 1019
imp 1020 83
imp 1012 1021
imp 1022 83
= 910 126
imp 1023 1024
imp 1010 1025
all 1026
= 393 728
imp 1028 83
imp 391 1029
imp 1030 83
imp 1031 83
all 1032
imp 1033 83
imp 387 1034
imp 1035 83
imp 383 1036
imp 1037 83
= 1 433
imp 381 1039
= 489 728
imp 1041 83
all 1042
imp 1043 83
imp 1044 83
imp 366 1045
imp 1046 83
imp 387 1047
imp 1048 83
imp 1040 1049
imp 1050 83
= 367 433
imp 1051 1052
imp 1038 1053
all 1054
all 1055
spec 512 17 871
spec 1056 224 1057
spec 1027 5 1058
spec 999 1 1059
mp 971 1060 871
mp 941 1061 871
= 956 960
imp 997 249
= 111 254
imp 1065 83
all 1066
imp 1067 83
imp 1068 83
all 1064
imp 1069 1070
imp 1070 1069
imp 1072 83
imp 1071 1073
spec 841 17 871
mp 1071 871 871
intro 1076
intro 1077
mp 1074 1075 1078
intro 1079
dne 1080
mp 1069 1081 871
spec 1064 1 1082
mp 941 1083 871
refl 1
law 1085
subst 226 1 51 1084 1086
refl 844
law 1088
subst 1063 51 1 1087 1089
subst 958 910 17 1062 1090
subst 957 844 17 1091 1089
mp 953 954 1092
intro 1093
mp 952 871 1094
intro 1095
gen 1096
mp 943 948 1097
intro 1098
dne 1099
mp 929 871 1100
intro 1101
gen 1102
mp 923 925 1103
intro 1104
dne 1105
intro 1106
mp 863 871 1107
= 17 254
imp 1109 83
all 1110
imp 1111 83
imp 1112 83
refl 5
law 1114
subst 514 5 858 871 1115
spec 856 1 871
subst 834 858 5 1116 1117
mp 1113 871 1118
intro 1119
gen 1120
mp 861 871 1121
intro 1122
dne 1123
intro 1124
mp 864 1108 1125
intro 1126
gen 1127
mp 868 908 1128
intro 1129
spec 850 1 871
imp 855 849
imp 849 855
imp 1133 83
imp 1132 1134
spec 267 858 871
mp 1132 871 871
intro 1137
intro 1138
mp 1135 1136 1139
intro 1140
dne 1141
mp 855 1142 871
mp 849 1131 1143
intro 1144
gen 1145
mp 857 1130 1146
intro 1147
= 236 956
imp 1149 83
spec 847 5 871
spec 1150 1 1151
mp 845 1152 871
mp 83 871 1153
intro 1154
gen 1155
mp 847 871 1156
intro 1157
dne 1158
intro 1159
gen 1160
mp 851 1148 1161
intro 1162
imp 203 83
s 956
+ 1165 1
= 1166 956
imp 1167 83
all 1168
imp 1169 83
spec 180 844 871
+ 956 1
= 1172 956
imp 1173 83
all 1174
imp 1175 83
+ 973 51
s 1177
+ 1178 1
= 1179 1177
imp 1180 83
all 1181
imp 1182 83
+ 1177 1
= 1184 5
imp 1185 83
all 1186
imp 1187 83
= 1179 5
imp 1189 83
all 1190
imp 1191 83
imp 1188 1192
imp 1183 1193
* 224 126
+ 1195 51
s 1196
+ 1197 1
= 1198 17
imp 1199 83
all 1200
imp 1201 83
= 1198 5
imp 1203 83
all 1204
imp 1205 83
imp 107 1206
imp 1202 1207
all 1208
s 844
spec 124 1210 871
spec 1209 844 1211
spec 1194 844 1212
* 224 167
+ 1214 1
= 1215 956
imp 1216 83
all 1217
imp 1218 83
= 1166 1214
imp 1220 83
all 1221
imp 1222 83
* 224 344
= 1179 1224
imp 1225 83
all 1226
imp 1227 83
+ 1224 1
= 1229 5
imp 1230 83
all 1231
imp 1232 83
imp 1233 1192
imp 1228 1234
* 224 6
spec 1209 1236 1211
spec 1235 844 1237
= 1210 1236
= 1165 1
imp 1240 1192
spec 109 1210 871
spec 1241 1236 1242
+ 5 5
+ 51 1244
+ 51 1245
= 1 1214
= 1214 1
+ 51 51
+ 51 5
* 1249 1250
+ 51 17
* 1249 1252
= 1253 1
+ 1250 1250
+ 1252 1252
= 1256 1
+ 5 1250
+ 51 1258
+ 17 1252
+ 51 1260
= 1261 218
+ 17 218
+ 51 25
= 1263 1264
+ 111 8
+ 5 112
= 1266 1267
all 1268
spec 34 5 871
spec 1269 51 1270
spec 1265 5 1271
refl 1259
law 1273
subst 1262 1258 1245 1272 1274
+ 1252 1
= 1276 1264
+ 1250 1
+ 51 8
= 1278 1279
all 1280
spec 23 51 871
spec 1281 5 1282
spec 1277 1250 1283
subst 1257 1259 1246 1275 1284
* 51 1250
+ 1286 1286
* 51 1252
+ 1288 1288
= 1289 1
+ 1250 1286
+ 1252 1288
= 1292 1276
= 1288 1
* 51 51
* 51 5
+ 1295 1296
* 51 17
+ 1295 1298
= 1299 1
+ 51 1296
+ 51 1298
= 1302 218
spec 56 5 871
refl 1301
law 1305
subst 1303 1296 5 1304 1306
+ 1 1298
= 1299 1308
spec 56 51 871
refl 1297
law 1311
subst 1309 1295 51 1310 1312
subst 1300 1301 1250 1307 1313
* 51 218
+ 1295 55
= 1315 1316
* 51 8
+ 1296 55
= 1318 1319
all 1320
spec 74 51 871
spec 1321 51 1322
spec 1317 5 1323
subst 1294 1297 1250 1314 1324
refl 1291
law 1326
subst 1293 1286 1250 1325 1327
+ 1 1288
= 1289 1329
refl 1287
law 1331
subst 1330 1286 1250 1325 1332
subst 1290 1291 1255 1328 1333
* 1249 1
+ 55 55
= 1335 1336
* 1250 1
+ 55 59
= 1338 1339
all 1340
spec 80 51 871
spec 1341 51 1342
spec 1337 1250 1343
subst 1254 1287 1255 1334 1344
subst 1254 1255 1246 1285 1345
* 1249 6
* 1249 167
= 1348 1335
= 167 1
+ 5 51
= 25 42
spec 15 5 871
spec 1352 51 1353
+ 17 51
= 1 1355
= 1355 1
+ 5 0
s 1358
+ 17 0
s 1360
= 1361 192
add0 5
law 1363
refl 1359
law 1365
subst 1362 1358 5 1364 1366
addS 5 0
law 1368
subst 1357 1359 6 1367 1369
refl 1351
law 1371
subst 1356 1351 6 1370 1372
subst 1350 1351 1250 1354 1373
refl 1347
law 1375
subst 1349 6 1250 1374 1376
* 1 167
= 1214 1378
= 1 1249
= 1249 1
+ 51 0
s 1382
= 1383 192
add0 51
law 1385
refl 1383
law 1387
subst 1384 1382 51 1386 1388
addS 51 0
law 1390
subst 1381 1383 224 1389 1391
refl 1249
law 1393
subst 1380 1249 224 1392 1394
refl 1236
law 1396
subst 1379 224 1249 1395 1397
subst 1248 1347 1251 1377 1398
subst 1248 1251 1246 1346 1399
subst 1247 1236 1246 1400 1397
+ 1245 51
+ 17 17
+ 51 1403
+ 1404 51
= 1405 1
+ 1244 51
+ 51 1407
+ 1403 51
+ 51 1409
= 1410 218
= 1409 1
+ 5 1351
+ 17 1355
= 1414 25
refl 1413
law 1416
subst 1415 1351 1250 1354 1417
+ 1403 1
+ 17 25
= 1419 1420
= 158 1266
all 1422
spec 23 5 871
spec 1423 5 1424
spec 1421 51 1425
subst 1412 1413 1258 1418 1426
subst 1412 1258 1245 1272 1427
refl 1408
law 1429
subst 1411 1407 1245 1428 1430
+ 1404 1
+ 51 1419
= 1432 1433
spec 1281 1244 1282
spec 1434 51 1435
subst 1406 1408 1246 1431 1436
s 1245
= 1 1405
+ 1245 0
s 1440
+ 1404 0
s 1442
= 1443 192
add0 1245
law 1445
refl 1441
law 1447
subst 1444 1440 1245 1446 1448
addS 1245 0
law 1450
subst 1406 1441 1438 1449 1451
refl 1402
law 1453
subst 1439 1402 1438 1452 1454
= 1165 192
+ 1 51
= 956 1457
= 955 1
* 1249 5
* 1249 17
= 1461 1
+ 1296 1296
+ 1298 1298
= 1464 1
+ 5 1296
+ 17 1298
= 1467 25
refl 1466
law 1469
subst 1468 1296 5 1304 1470
= 1464 1308
refl 1463
law 1473
subst 1472 1296 5 1304 1474
subst 1465 1466 1244 1471 1475
spec 1337 5 1343
subst 1462 1463 1244 1476 1477
* 1 17
= 955 1479
refl 843
law 1481
subst 1480 224 1249 1395 1482
subst 1459 1460 1244 1478 1483
subst 1458 843 1244 1484 1089
subst 958 1407 1245 1428 1485
refl 1210
law 1487
subst 1456 844 1245 1486 1488
subst 1240 1438 1402 1455 1489
subst 1240 1402 1246 1437 1490
subst 1240 1246 1236 1401 1491
mp 1239 1243 1492
mp 1223 1238 1493
= 910 956
imp 1495 83
all 1496
imp 1497 83
= 1215 843
imp 1499 83
all 1500
imp 1501 83
= 1229 955
imp 1503 83
all 1504
imp 1505 83
= 960 5
imp 1507 83
all 1508
imp 1509 83
imp 1510 1233
imp 1506 1511
* 224 431
+ 1513 1
= 1514 17
imp 1515 83
all 1516
imp 1517 83
= 1514 5
imp 1519 83
all 1520
imp 1521 83
imp 107 1522
imp 1518 1523
all 1524
spec 124 1236 871
spec 1525 236 1526
spec 1512 844 1527
+ 224 1
= 1529 224
imp 1530 83
all 1531
imp 1532 83
= 454 5
imp 1534 83
all 1535
imp 1536 83
= 1229 843
imp 1538 83
all 1539
imp 1540 83
imp 1537 1541
imp 1533 1542
= 960 843
imp 1544 83
all 1545
imp 1546 83
imp 107 1547
imp 1533 1548
all 1549
= 1529 111
imp 1551 83
all 1552
imp 1553 83
= 960 147
imp 1555 83
all 1556
imp 1557 83
imp 107 1558
imp 1554 1559
all 1560
all 1561
spec 156 224 871
spec 1562 224 1563
spec 1550 6 1564
spec 1543 1 1565
spec 91 224 871
mp 1533 1566 1567
spec 429 1 871
spec 428 5 1569
mp 1164 1570 871
mp 185 1568 1571
mp 1502 1528 1572
= 843 1
imp 1574 1510
spec 109 236 871
spec 1575 844 1576
mp 845 1577 871
mp 1498 1573 1578
mp 1219 1494 1579
mp 1170 1213 1580
spec 91 844 871
mp 1176 1581 1582
mp 1170 1171 1583
mp 83 871 1584
intro 1585
s 955
+ 1587 1
= 1588 955
imp 1589 83
all 1590
imp 1591 83
spec 180 843 871
= 960 955
imp 1594 83
all 1595
imp 1596 83
s 973
+ 1598 1
= 1599 973
imp 1600 83
all 1601
imp 1602 83
= 974 5
imp 1604 83
all 1605
imp 1606 83
= 1599 5
imp 1608 83
all 1609
imp 1610 83
imp 1607 1611
imp 1603 1612
s 1195
+ 1614 1
= 1615 17
imp 1616 83
all 1617
imp 1618 83
= 1615 5
imp 1620 83
all 1621
imp 1622 83
imp 107 1623
imp 1619 1624
all 1625
s 843
spec 124 1627 871
spec 1626 843 1628
spec 1613 843 1629
= 910 955
imp 1631 83
all 1632
imp 1633 83
= 1588 843
imp 1635 83
all 1636
imp 1637 83
= 1599 955
imp 1639 83
all 1640
imp 1641 83
imp 1510 1611
imp 1642 1643
spec 1626 236 1628
spec 1644 843 1645
= 1627 236
= 1587 1
imp 1648 1611
spec 109 1627 871
spec 1649 236 1650
= 1 843
refl 236
law 1653
subst 1652 236 844 871 1654
subst 957 844 1245 1486 1089
s 1244
= 1 1409
+ 1244 0
s 1659
+ 1403 0
s 1661
= 1662 192
add0 1244
law 1664
refl 1660
law 1666
subst 1663 1659 1244 1665 1667
addS 1244 0
law 1669
subst 1412 1660 1657 1668 1670
refl 1407
law 1672
subst 1658 1407 1657 1671 1673
= 1587 192
refl 1627
law 1676
subst 1675 843 1244 1484 1677
subst 1648 1657 1407 1674 1678
subst 1648 1407 1245 1428 1679
subst 1648 1245 844 1656 1680
subst 1648 844 236 1655 1681
mp 1647 1651 1682
mp 1638 1646 1683
spec 1550 1 1564
spec 1549 5 1685
mp 1533 1686 1567
mp 203 1687 871
mp 1634 1684 1688
mp 1592 1630 1689
spec 91 843 871
mp 1597 1690 1691
mp 1592 1593 1692
mp 83 871 1693
intro 1694
mp 1164 1586 1695
intro 1696
dne 1697
intro 1698
gen 1699
gen 1700
mp 848 1163 1701
intro 1702
imp 941 250
spec 252 5 871
spec 1704 1 1705
mp 248 1706 871
= 236 17
imp 1708 83
all 1709
imp 1710 83
imp 1112 1711
imp 1711 1112
imp 1713 83
imp 1712 1714
spec 267 5 871
mp 1713 871 871
intro 1717
intro 1718
mp 1715 1716 1719
intro 1720
dne 1721
imp 190 1711
imp 1711 190
imp 1724 83
imp 1723 1725
= 236 111
imp 1727 83
all 1728
imp 1729 83
imp 190 1730
imp 1730 190
imp 1732 83
imp 1731 1733
imp 1734 83
imp 941 1735
= 70 126
imp 1737 83
all 1738
imp 1739 83
imp 190 1740
imp 1740 190
imp 1742 83
imp 1741 1743
imp 1744 83
imp 818 1745
all 1746
spec 796 5 871
spec 1747 224 1748
spec 1736 1 1749
mp 248 1750 871
mp 1723 871 871
intro 1752
intro 1753
mp 1726 1751 1754
intro 1755
dne 1756
mp 190 1757 871
mp 1711 1722 1758
mp 1112 871 1759
intro 1760
mp 191 1707 1761
intro 1762
gen 1763
intro 1764
mp 837 871 1765
imp 248 83
all 1767
spec 548 1 871
spec 547 224 1769
= 0 51
= 218 51
imp 1772 83
all 1773
imp 1774 83
= 0 1
imp 1776 83
imp 341 1777
spec 188 0 871
spec 1778 51 1779
spec 222 0 871
mp 1775 1780 1781
imp 941 249
spec 1783 1 871
mp 248 1784 871
imp 941 190
all 1786
imp 1112 1787
imp 1787 1112
imp 1789 83
imp 1788 1790
spec 832 5 871
mp 1788 871 871
intro 1793
intro 1794
mp 1791 1792 1795
intro 1796
dne 1797
mp 1112 1798 871
spec 1786 1 1799
mp 248 1800 871
subst 226 1 0 1801 1086
subst 1776 1 51 1785 1802
mp 1771 1782 1803
mp 83 871 1804
intro 1805
gen 1806
mp 1768 1770 1807
intro 1808
dne 1809
intro 1810
intro 1811
mp 838 1766 1812
intro 1813
gen 1814
mp 842 1703 1815
intro 1816
+ 17 843
+ 0 236
= 1818 1819
imp 1820 83
all 1821
imp 1822 83
imp 1823 83
all 1824
imp 1825 83
+ 111 69
+ 0 70
= 1827 1828
imp 1829 83
all 1830
imp 1831 83
imp 1832 83
all 1833
imp 1834 83
imp 527 190
all 1836
imp 341 1837
imp 1835 1838
spec 824 1 871
spec 823 0 1840
spec 1839 224 1841
imp 262 1826
spec 594 224 871
spec 1843 1 1844
spec 267 1 871
mp 263 871 871
intro 1847
intro 1848
mp 266 1846 1849
intro 1850
dne 1851
mp 258 1852 871
mp 262 1845 1853
mp 1826 1842 1854
= 1249 224
spec 229 51 871
= 1 224
refl 224
law 1859
subst 1858 224 1249 1395 1860
mp 1856 1857 1861
intro 1862
mp 231 1855 1863
intro 1864
mp 828 871 1865
mp 264 871 871
intro 1867
intro 1868
mp 266 1846 1869
intro 1870
dne 1871
imp 1826 262
spec 312 224 871
spec 1873 1 1874
+ 111 843
= 1876 1819
imp 1877 83
all 1878
imp 1879 83
imp 1880 83
all 1881
imp 1882 83
+ 126 843
+ 17 236
= 1884 1885
imp 1886 83
all 1887
imp 1888 83
imp 1889 83
all 1890
imp 1891 83
spec 1786 1 871
mp 248 1893 871
+ 111 236
= 1818 1895
imp 1896 83
all 1897
imp 1898 83
imp 1899 83
all 1900
imp 1901 83
= 1876 1885
imp 1903 83
all 1904
imp 1905 83
imp 1906 83
all 1907
imp 1908 83
imp 1909 1902
all 1910
spec 336 224 871
spec 1911 1 1912
spec 1910 5 1913
+ 126 236
= 1818 1915
imp 1916 83
all 1917
imp 1918 83
imp 1919 83
all 1920
imp 1921 83
imp 941 1922
+ 433 275
= 298 1924
imp 1925 83
all 1926
imp 1927 83
imp 1928 83
all 1929
imp 1930 83
imp 818 1931
all 1932
spec 538 5 871
spec 1933 224 1934
spec 1923 1 1935
mp 248 1936 871
mp 1902 1914 1937
subst 1892 1 0 1894 1938
mp 1883 871 1939
intro 1940
gen 1941
mp 1768 1770 1942
intro 1943
dne 1944
mp 1826 1875 1945
mp 262 1872 1946
intro 1947
mp 829 1866 1948
intro 1949
gen 1950
mp 833 1817 1951
intro 1952
= 454 17
imp 1954 83
all 1955
imp 1956 83
= 168 126
imp 1958 83
all 1959
imp 1960 83
imp 391 103
imp 1961 1962
imp 651 1963
all 1964
spec 641 5 871
spec 1965 1 1966
spec 639 17 1967
+ 433 147
= 1969 528
imp 1970 83
all 1971
imp 1972 83
imp 1973 83
all 1974
imp 1975 83
+ 728 316
= 315 1977
imp 1978 83
all 1979
imp 1980 83
imp 1981 83
all 1982
imp 1983 83
+ 728 314
= 1985 317
imp 1986 83
all 1987
imp 1988 83
imp 1989 83
all 1990
imp 1991 83
imp 1992 324
imp 1984 1993
+ 126 729
+ 111 731
= 1995 1996
imp 1997 83
all 1998
imp 1999 83
imp 2000 83
all 2001
imp 2002 83
+ 111 729
+ 17 731
= 2004 2005
imp 2006 83
all 2007
imp 2008 83
imp 2009 83
all 2010
imp 2011 83
= 1995 2005
imp 2013 83
all 2014
imp 2015 83
imp 2016 83
all 2017
imp 2018 83
imp 2012 2019
imp 2003 2020
all 2021
all 2022
spec 663 5 871
spec 2023 1 2024
spec 661 111 2025
spec 1994 17 2026
imp 381 1011
= 489 433
imp 2029 83
all 2030
imp 2031 83
imp 2032 83
imp 366 2033
imp 2034 83
imp 387 2035
imp 2036 83
imp 2028 2037
imp 2038 83
= 325 1977
imp 2040 83
all 2041
imp 2042 83
imp 2043 83
all 2044
imp 2045 83
imp 2039 2046
imp 382 1039
= 516 728
imp 2049 83
all 2050
imp 2051 83
imp 2052 83
imp 427 2053
imp 2054 83
imp 414 2055
imp 2056 83
imp 2048 2057
imp 2058 83
v n7
+ 2060 275
= 298 2061
imp 2062 83
all 2063
imp 2064 83
imp 2065 83
all 2066
imp 2067 83
imp 2059 2068
all 2069
spec 538 111 871
spec 2070 5 2071
spec 2047 1 2072
mp 818 2073 871
mp 1931 2027 2074
mp 1976 2075 871
mp 535 1968 2076
mp 815 871 871
intro 2078
intro 2079
mp 817 871 2080
intro 2081
dne 2082
= 218 344
imp 2084 83
all 2085
imp 2086 83
= 218 431
imp 2088 83
all 2089
imp 2090 83
= 432 5
imp 2092 83
all 2093
imp 2094 83
imp 2095 341
imp 2091 2096
imp 107 341
imp 414 2098
all 2099
spec 124 51 871
spec 2100 167 2101
spec 2097 5 2102
= 2 111
imp 2104 83
all 2105
imp 2106 83
imp 96 222
spec 174 0 871
spec 2108 17 2109
spec 96 17 871
mp 2107 2110 2111
mp 2087 2103 2112
mp 1957 2113 871
mp 414 2083 2114
mp 427 871 871
intro 2116
intro 2117
mp 813 2115 2118
intro 2119
dne 2120
mp 427 2077 2121
mp 1957 2122 871
intro 2123
gen 2124
intro 2125
intro 2126
gen 2127
gen 2128
gen 2129
mp 825 1953 2130
intro 2131
+ 126 147
= 2133 299
imp 2134 83
all 2135
imp 2136 83
imp 2137 83
all 2138
imp 2139 83
+ 0 316
= 325 2141
imp 2142 83
all 2143
imp 2144 83
imp 2145 83
all 2146
imp 2147 83
imp 2148 287
spec 312 5 871
spec 2149 17 2150
+ 433 314
= 2152 317
imp 2153 83
all 2154
imp 2155 83
imp 2156 83
all 2157
imp 2158 83
+ 17 562
= 2160 575
imp 2161 83
all 2162
imp 2163 83
imp 2164 83
all 2165
imp 2166 83
imp 651 2167
all 2168
spec 336 5 871
spec 2169 1 2170
spec 334 17 2171
+ 433 316
= 325 2173
imp 2174 83
all 2175
imp 2176 83
imp 2177 83
all 2178
imp 2179 83
imp 500 2180
imp 382 1011
= 516 433
imp 2183 83
all 2184
imp 2185 83
imp 2186 83
imp 427 2187
imp 2188 83
imp 414 2189
imp 2190 83
imp 2182 2191
imp 2192 83
+ 728 275
= 298 2194
imp 2195 83
all 2196
imp 2197 83
imp 2198 83
all 2199
imp 2200 83
imp 2193 2201
all 2202
spec 538 17 871
spec 2203 5 2204
spec 2181 1 2205
mp 527 2206 871
mp 535 2172 2207
subst 2159 1 0 871 2208
mp 2140 2151 2209
intro 2210
mp 789 871 2211
imp 381 190
= 489 0
imp 2214 83
all 2215
imp 2216 83
imp 2217 83
imp 366 2218
imp 2219 83
imp 387 2220
imp 2221 83
imp 2213 2222
imp 2223 83
imp 2224 83
all 2225
imp 781 83
all 2227
imp 2228 83
spec 548 0 871
spec 2229 5 2230
= 111 0
imp 2232 190
= 218 126
imp 2234 83
all 2235
imp 2236 83
+ 316 5
= 2238 0
imp 2239 83
all 2240
imp 2241 83
imp 2242 83
imp 391 2243
imp 2244 83
imp 2237 2245
imp 2246 83
imp 2233 2247
imp 2248 83
imp 2249 190
spec 783 17 871
spec 2250 1 2251
mp 2224 2252 871
= 2152 2141
imp 2254 83
all 2255
imp 2256 83
imp 2257 83
all 2258
imp 2259 83
imp 2260 103
imp 103 2260
imp 2262 83
imp 2261 2263
= 17 126
imp 2232 2265
= 454 126
imp 2267 83
all 2268
imp 2269 83
+ 316 111
= 2271 433
imp 2272 83
all 2273
imp 2274 83
imp 2275 83
imp 2270 2276
imp 2277 83
imp 2237 2278
imp 2279 83
imp 2266 2280
imp 2281 83
+ 728 562
+ 0 565
= 2283 2284
imp 2285 83
all 2286
imp 2287 83
imp 2288 83
all 2289
imp 2290 83
imp 2291 475
imp 475 2291
imp 2293 83
imp 2292 2294
imp 2295 83
imp 2249 2296
imp 2282 2297
= 5 433
imp 692 2299
= 703 728
imp 2301 83
all 2302
imp 2303 83
imp 2304 83
imp 702 2305
imp 2306 83
imp 698 2307
imp 2308 83
imp 2300 2309
imp 2310 83
imp 692 190
= 716 0
imp 2313 83
all 2314
imp 2315 83
imp 2316 83
imp 468 2317
imp 2318 83
imp 698 2319
imp 2320 83
imp 2312 2321
imp 2322 83
+ 2060 729
+ 0 731
= 2324 2325
imp 2326 83
all 2327
imp 2328 83
imp 2329 83
all 2330
imp 2331 83
imp 2332 103
imp 103 2332
imp 2334 83
imp 2333 2335
imp 2336 83
imp 2323 2337
imp 2311 2338
all 2339
= 433 0
= 5 728
imp 2341 2342
= 218 728
imp 2344 83
all 2345
imp 2346 83
= 168 728
imp 2348 83
all 2349
imp 2350 83
+ 731 17
= 2352 2060
imp 2353 83
all 2354
imp 2355 83
imp 2356 83
imp 2351 2357
imp 2358 83
imp 2347 2359
imp 2360 83
imp 2343 2361
imp 2362 83
imp 2341 514
= 7 728
imp 2365 83
all 2366
imp 2367 83
+ 731 5
= 2369 111
imp 2370 83
all 2371
imp 2372 83
imp 2373 83
imp 2368 2374
imp 2375 83
imp 2347 2376
imp 2377 83
imp 2364 2378
imp 2379 83
v n8
* 2060 5
+ 2381 2382
* 2060 1
+ 126 2384
= 2383 2385
imp 2386 83
all 2387
imp 2388 83
imp 2389 83
all 2390
imp 2391 83
imp 2392 103
imp 103 2392
imp 2394 83
imp 2393 2395
imp 2396 83
imp 2380 2397
imp 2363 2398
all 2399
all 2400
= 728 0
imp 2402 693
= 218 2060
imp 2404 83
all 2405
imp 2406 83
= 168 2060
imp 2408 83
all 2409
imp 2410 83
+ 2384 17
= 2412 126
imp 2413 83
all 2414
imp 2415 83
imp 2416 83
imp 2411 2417
imp 2418 83
imp 2407 2419
imp 2420 83
imp 2403 2421
imp 2422 83
imp 2402 514
= 7 2060
imp 2425 83
all 2426
imp 2427 83
+ 2384 5
= 2429 111
imp 2430 83
all 2431
imp 2432 83
imp 2433 83
imp 2428 2434
imp 2435 83
imp 2407 2436
imp 2437 83
imp 2424 2438
imp 2439 83
* 2381 5
+ 433 2441
* 2381 1
+ 126 2443
= 2442 2444
imp 2445 83
all 2446
imp 2447 83
imp 2448 83
all 2449
imp 2450 83
imp 2451 103
imp 103 2451
imp 2453 83
imp 2452 2454
imp 2455 83
imp 2440 2456
imp 2423 2457
all 2458
all 2459
all 2460
spec 750 17 871
spec 2461 111 2462
spec 2401 0 2463
spec 2340 5 2464
spec 2298 1 2465
mp 764 2466 871
mp 2224 2467 871
mp 2261 871 871
intro 2469
intro 2470
mp 2264 2468 2471
intro 2472
dne 2473
= 275 126
imp 2475 83
all 2476
imp 2477 83
= 316 5
imp 2479 83
all 2480
imp 2481 83
= 2160 2284
imp 2483 83
all 2484
imp 2485 83
imp 2486 83
all 2487
imp 2488 83
imp 2482 2489
spec 594 17 871
spec 2490 111 2491
mp 2478 2492 871
mp 2260 2474 2493
subst 475 1 0 2253 2494
mp 382 871 2495
intro 2496
gen 2497
mp 2226 2231 2498
intro 2499
dne 2500
intro 2501
mp 790 2212 2502
intro 2503
intro 2504
gen 2505
gen 2506
gen 2507
mp 797 2132 2508
intro 2509
= 0 0
imp 382 2511
+ 70 0
= 2513 0
imp 2514 83
all 2515
imp 2516 83
imp 2517 83
imp 414 2518
imp 2519 83
imp 414 2520
imp 2521 83
imp 2512 2522
imp 2523 83
= 753 0
imp 2525 83
all 2526
imp 2527 83
imp 2528 83
imp 636 2529
imp 2530 83
imp 387 2531
imp 2532 83
imp 383 2533
imp 2534 83
imp 2224 103
imp 2535 2536
imp 2232 382
+ 316 17
= 2539 0
imp 2540 83
all 2541
imp 2542 83
imp 2543 83
imp 1961 2544
imp 2545 83
imp 2237 2546
imp 2547 83
imp 2538 2548
imp 2549 83
imp 2249 103
imp 2550 2551
all 2552
all 2537
all 2554
spec 769 0 871
spec 2555 5 2556
spec 2553 1 2557
spec 2537 0 2558
mp 781 2559 871
refl 0
law 2561
intro 2562
mp 2512 871 2563
mp 414 871 871
* 5 0
+ 2566 0
= 2567 0
spec 2515 0 871
* 17 0
+ 2570 0
= 2571 1
+ 0 0
add0 0
law 2574
+ 1 0
= 2571 2576
mul0 5
law 2578
refl 2567
law 2580
subst 2577 2566 0 2579 2581
subst 2572 2573 0 2575 2582
mp 2568 2569 2583
intro 2584
mp 2517 2565 2585
intro 2586
intro 2587
mp 2521 2564 2588
intro 2589
mp 2524 2560 2590
intro 2591
gen 2592
gen 2593
mp 784 2510 2594
intro 2595
imp 381 83
imp 2270 755
imp 2598 83
= 2539 433
imp 2600 83
all 2601
imp 2602 83
imp 2603 83
imp 1961 2604
imp 2605 83
= 111 17
imp 458 2601
imp 2608 83
imp 2607 83
imp 103 2610
= 432 433
imp 2612 83
all 2613
imp 2614 83
+ 314 111
= 2616 433
imp 2617 83
imp 2615 2618
imp 2619 83
+ 434 1
= 2621 728
imp 2622 83
all 2623
imp 2624 83
* 433 17
+ 2626 126
= 2627 728
imp 2628 83
imp 2625 2629
imp 2630 83
+ 562 1
= 2632 728
imp 2633 83
imp 2368 2634
imp 2635 83
= 126 1
imp 2637 83
imp 37 2638
imp 2639 83
imp 2636 2640
imp 2631 2641
s 728
+ 2643 1
= 2644 2060
imp 2645 83
all 2646
imp 2647 83
* 728 111
+ 2649 433
= 2650 2060
imp 2651 83
imp 2648 2652
imp 2653 83
+ 729 1
= 2655 2060
imp 2656 83
imp 2428 2657
imp 2658 83
= 433 1
imp 2660 83
imp 474 2661
imp 2662 83
imp 2659 2663
imp 2654 2664
all 2665
= 454 2381
imp 2667 83
all 2668
imp 2669 83
* 2060 126
+ 2671 17
= 2672 2381
imp 2673 83
imp 2670 2674
imp 2675 83
= 7 2381
imp 2677 83
all 2678
imp 2679 83
+ 2382 1
= 2681 2381
imp 2682 83
imp 2680 2683
imp 2684 83
= 126 5
imp 2686 476
imp 2687 83
imp 2685 2688
imp 2676 2689
all 2690
all 2691
v n9
= 454 2693
imp 2694 83
all 2695
imp 2696 83
* 2381 111
+ 2698 17
= 2699 2693
imp 2700 83
imp 2697 2701
imp 2702 83
= 7 2693
imp 2704 83
all 2705
imp 2706 83
+ 2441 1
= 2708 2693
imp 2709 83
imp 2707 2710
imp 2711 83
imp 2712 478
imp 2703 2713
all 2714
all 2715
all 2716
v n10
= 460 2718
imp 2719 83
imp 458 2720
imp 2721 83
= 469 2718
imp 2723 83
imp 468 2724
imp 2725 83
imp 2726 478
imp 2722 2727
all 2728
all 2729
all 2730
all 2731
spec 485 433 871
spec 2732 126 2733
spec 2717 5 2734
spec 2692 111 2735
spec 2666 1 2736
spec 2642 17 2737
mp 2620 2738 871
mp 2609 2739 871
mp 2607 871 871
intro 2741
intro 2742
mp 2611 2740 2743
intro 2744
dne 2745
intro 2746
mp 458 871 871
mp 2600 2748 871
intro 2749
mp 2609 2747 2750
mp 2607 871 2751
intro 2752
gen 2753
mp 2602 871 2754
intro 2755
dne 2756
intro 2757
mp 2603 871 871
intro 2759
intro 2760
mp 2605 871 2761
intro 2762
dne 2763
mp 2603 2758 2764
intro 2765
mp 1961 871 871
intro 2767
intro 2768
mp 2605 871 2769
intro 2770
dne 2771
mp 1961 2766 2772
intro 2773
= 5 126
imp 2232 2775
imp 2237 2606
imp 2777 83
imp 2776 2778
mp 2777 871 871
intro 2780
intro 2781
mp 2779 871 2782
intro 2783
dne 2784
= 0 111
imp 2786 83
= 2 126
imp 2788 83
all 2789
imp 2790 83
imp 1777 341
imp 96 2792
spec 209 0 871
spec 2793 111 2794
spec 96 111 871
mp 2791 2795 2796
subst 190 0 111 871 2562
mp 2232 871 2798
intro 2799
mp 2787 2797 2800
mp 2237 2785 2801
mp 2606 2774 2802
intro 2803
mp 2270 871 871
mp 754 2805 871
intro 2806
mp 2599 2804 2807
mp 37 871 2808
intro 2809
gen 2810
mp 756 871 2811
intro 2812
dne 2813
intro 2814
mp 757 871 871
intro 2816
intro 2817
mp 759 871 2818
intro 2819
dne 2820
mp 757 2815 2821
intro 2822
mp 636 871 871
intro 2824
intro 2825
mp 759 871 2826
intro 2827
dne 2828
mp 636 2823 2829
intro 2830
mp 761 871 871
intro 2832
intro 2833
mp 763 871 2834
intro 2835
dne 2836
= 0 17
imp 2838 83
spec 2793 17 2794
mp 2107 2840 2111
subst 190 0 17 871 2562
mp 381 871 2842
intro 2843
mp 2839 2841 2844
mp 387 2837 2845
mp 760 2831 2846
mp 103 871 2847
intro 2848
mp 488 871 871
intro 2850
intro 2851
mp 499 871 2852
intro 2853
dne 2854
mp 381 2855 871
subst 226 1 111 2856 1086
mp 752 871 871
intro 2858
intro 2859
mp 763 871 2860
intro 2861
dne 2862
mp 381 2863 871
subst 475 111 1 2857 2864
mp 103 871 2865
intro 2866
mp 2597 2849 2867
intro 2868
dne 2869
intro 2870
intro 2871
gen 2872
gen 2873
gen 2874
gen 2875
mp 770 2596 2876
intro 2877
imp 692 83
+ 126 2382
+ 17 2384
= 2880 2881
imp 2882 83
all 2883
imp 2884 83
imp 2885 83
all 2886
imp 2887 83
= 454 728
imp 2889 83
all 2890
imp 2891 83
imp 2368 475
imp 2892 2893
imp 2888 2894
+ 111 2441
+ 17 2443
= 2896 2897
imp 2898 83
all 2899
imp 2900 83
imp 2901 83
all 2902
imp 2903 83
imp 2428 103
imp 2411 2905
imp 2904 2906
all 2907
spec 641 126 871
spec 2908 5 2909
spec 2895 1 2910
= 730 2005
imp 2912 83
all 2913
imp 2914 83
imp 2915 83
all 2916
imp 2917 83
+ 433 731
= 2004 2919
imp 2920 83
all 2921
imp 2922 83
imp 2923 83
all 2924
imp 2925 83
+ 728 2384
= 2880 2927
imp 2928 83
all 2929
imp 2930 83
imp 2931 83
all 2932
imp 2933 83
+ 728 2382
= 2935 2881
imp 2936 83
all 2937
imp 2938 83
imp 2939 83
all 2940
imp 2941 83
imp 2942 2888
imp 2934 2943
+ 111 2443
= 2442 2945
imp 2946 83
all 2947
imp 2948 83
imp 2949 83
all 2950
imp 2951 83
= 2442 2897
imp 2953 83
all 2954
imp 2955 83
imp 2956 83
all 2957
imp 2958 83
imp 2904 2959
imp 2952 2960
all 2961
* 2693 5
+ 126 2963
* 2693 1
+ 111 2965
= 2964 2966
imp 2967 83
all 2968
imp 2969 83
imp 2970 83
all 2971
imp 2972 83
+ 111 2963
+ 17 2965
= 2974 2975
imp 2976 83
all 2977
imp 2978 83
imp 2979 83
all 2980
imp 2981 83
= 2964 2975
imp 2983 83
all 2984
imp 2985 83
imp 2986 83
all 2987
imp 2988 83
imp 2982 2989
imp 2973 2990
all 2991
all 2992
spec 663 126 871
spec 2993 5 2994
spec 2962 111 2995
spec 2944 1 2996
imp 2341 1011
= 2369 433
imp 2999 83
all 3000
imp 3001 83
imp 3002 83
imp 2368 3003
imp 3004 83
imp 2347 3005
imp 3006 83
imp 2998 3007
imp 3008 83
+ 17 2382
= 3010 2927
imp 3011 83
all 3012
imp 3013 83
imp 3014 83
all 3015
imp 3016 83
imp 3009 3017
spec 2070 126 2071
spec 3018 5 3019
mp 714 3020 871
mp 2926 2997 3021
+ 433 2384
= 2935 3023
imp 3024 83
all 3025
imp 3026 83
imp 3027 83
all 3028
imp 3029 83
+ 433 2382
= 3031 2881
imp 3032 83
all 3033
imp 3034 83
imp 3035 83
all 3036
imp 3037 83
imp 3038 2942
imp 3030 3039
+ 2060 2441
= 3041 2945
imp 3042 83
all 3043
imp 3044 83
imp 3045 83
all 3046
imp 3047 83
= 3041 2897
imp 3049 83
all 3050
imp 3051 83
imp 3052 83
all 3053
imp 3054 83
imp 2904 3055
imp 3048 3056
all 3057
spec 2993 111 2994
spec 3058 17 3059
spec 3040 1 3060
mp 739 3061 871
+ 17 729
= 3063 732
imp 3064 83
all 3065
imp 3066 83
imp 3067 83
all 3068
imp 3069 83
+ 111 2382
= 3071 2881
imp 3072 83
all 3073
imp 3074 83
imp 3075 83
all 3076
imp 3077 83
+ 111 2384
= 3010 3079
imp 3080 83
all 3081
imp 3082 83
imp 3083 83
all 3084
imp 3085 83
imp 3078 3086
+ 17 2441
= 3088 2945
imp 3089 83
all 3090
imp 3091 83
imp 3092 83
all 3093
imp 3094 83
imp 2904 3095
all 3096
spec 336 126 871
spec 3097 1 3098
spec 3087 17 3099
imp 2341 487
= 2369 126
imp 3102 83
all 3103
imp 3104 83
imp 3105 83
imp 2368 3106
imp 3107 83
imp 2347 3108
imp 3109 83
imp 3101 3110
imp 3111 83
= 3010 3023
imp 3113 83
all 3114
imp 3115 83
imp 3116 83
all 3117
imp 3118 83
imp 3112 3119
spec 2203 126 2204
spec 3120 1 3121
mp 727 3122 871
mp 3070 3100 3123
mp 2019 3062 3124
mp 2918 3022 3125
mp 2012 2911 3126
mp 711 871 871
intro 3128
intro 3129
mp 713 871 3130
intro 3131
dne 3132
= 0 126
imp 3134 83
= 2 433
imp 3136 83
all 3137
imp 3138 83
spec 2793 126 2794
spec 96 126 871
mp 3139 3140 3141
subst 190 0 126 871 2562
mp 692 871 3143
intro 3144
mp 3135 3142 3145
mp 698 3133 3146
mp 702 871 871
intro 3148
intro 3149
mp 709 3147 3150
intro 3151
dne 3152
mp 702 3127 3153
mp 724 871 871
intro 3155
intro 3156
mp 726 871 3157
intro 3158
dne 3159
mp 698 3160 3146
mp 468 871 871
intro 3162
intro 3163
mp 722 3161 3164
intro 3165
dne 3166
mp 468 3154 3167
mp 103 871 3168
intro 3169
mp 715 871 871
intro 3171
intro 3172
mp 726 871 3173
intro 3174
dne 3175
mp 692 3176 871
subst 226 1 17 3177 1086
+ 433 675
+ 126 48
= 3179 3180
imp 3181 83
all 3182
imp 3183 83
imp 3184 83
all 3185
imp 3186 83
imp 3187 2607
imp 2607 3187
imp 3189 83
imp 3188 3190
+ 728 675
= 3192 677
imp 3193 83
all 3194
imp 3195 83
imp 3196 83
all 3197
imp 3198 83
imp 3199 2637
imp 2637 3199
imp 3201 83
imp 3200 3202
imp 3203 83
spec 690 111 871
spec 3204 17 3205
mp 3188 871 871
intro 3207
intro 3208
mp 3191 3206 3209
intro 3210
dne 3211
+ 728 69
+ 433 70
= 3213 3214
imp 3215 83
all 3216
imp 3217 83
imp 3218 83
all 3219
imp 3220 83
subst 3221 126 0 871 871
mp 3187 3212 3222
subst 2637 17 1 3178 3223
mp 694 871 871
intro 3225
intro 3226
mp 713 871 3227
intro 3228
dne 3229
mp 692 3230 871
subst 475 111 1 3224 3231
mp 103 871 3232
intro 3233
mp 2879 3170 3234
intro 3235
dne 3236
intro 3237
mp 740 871 3238
= 2004 732
imp 3240 83
all 3241
imp 3242 83
imp 3243 83
all 3244
imp 3245 83
= 730 1996
imp 3247 83
all 3248
imp 3249 83
imp 3250 83
all 3251
imp 3252 83
= 2935 2385
imp 3254 83
all 3255
imp 3256 83
imp 3257 83
all 3258
imp 3259 83
imp 2888 2942
imp 3260 3261
spec 3058 5 3059
spec 3262 17 3263
= 3010 2385
imp 3265 83
all 3266
imp 3267 83
imp 3268 83
all 3269
imp 3270 83
imp 2888 3271
spec 3097 5 3098
spec 3272 111 3273
mp 2926 3274 3021
mp 3253 3264 3275
subst 514 5 1 871 1115
subst 3119 1 5 3277 3123
mp 3246 3276 3278
intro 3279
mp 741 3239 3280
intro 3281
intro 3282
intro 3283
gen 3284
gen 3285
gen 3286
gen 3287
gen 3288
mp 751 2878 3289
intro 3290
* 0 17
+ 126 3292
= 3293 1
= 676 1
add0 17
law 3296
= 676 112
spec 49 1 871
refl 677
law 3300
subst 3298 48 0 3299 3301
subst 3295 1360 17 3297 3302
subst 3294 677 17 3303 871
= 1 3293
+ 111 0
add0 111
law 3307
= 3293 127
spec 49 5 871
refl 676
law 3311
subst 3309 675 0 3310 3312
subst 3294 3306 111 3308 3313
subst 3305 676 111 3314 3312
subst 2637 676 17 3304 3315
mp 2607 871 3316
intro 3317
gen 3318
mp 680 871 3319
intro 3320
dne 3321
mp 37 871 3322
intro 3323
gen 3324
mp 683 871 3325
intro 3326
dne 3327
intro 3328
mp 685 871 3329
+ 126 675
= 3331 677
imp 3332 83
all 3333
imp 3334 83
imp 3335 83
all 3336
imp 3337 83
+ 17 675
= 3339 677
imp 3340 83
all 3341
imp 3342 83
imp 3343 83
all 3344
imp 3345 83
spec 673 0 871
spec 3346 5 3347
subst 3338 5 1 871 3348
intro 3349
mp 686 3330 3350
intro 3351
gen 3352
gen 3353
mp 691 3291 3354
intro 3355
+ 5 2570
+ 5 70
= 3357 3358
imp 3359 83
all 3360
imp 3361 83
spec 670 0 871
+ 1 2566
= 3364 3364
spec 3360 0 871
refl 3364
law 3367
mp 3365 3366 3368
intro 3369
mp 3362 3363 3370
intro 3371
gen 3372
gen 3373
mp 674 3356 3374
intro 3375
= 3031 2385
imp 3377 83
all 3378
imp 3379 83
imp 3380 83
all 3381
+ 433 2443
= 3041 3383
imp 3384 83
all 3385
imp 3386 83
imp 3387 83
all 3388
imp 3389 83
+ 2381 2963
+ 728 2965
= 3391 3392
imp 3393 83
all 3394
imp 3395 83
imp 3396 83
all 3397
imp 3398 83
* 2381 132
+ 2060 3400
= 3401 3383
imp 3402 83
all 3403
imp 3404 83
spec 3397 134 871
* 2060 134
+ 728 3407
* 2060 25
+ 126 3409
= 3408 3410
spec 3403 25 871
= 3401 1
* 2060 111
+ 728 3414
+ 3415 2382
* 2381 126
+ 2060 3417
* 2381 17
+ 3418 3419
= 3420 1
* 2060 17
+ 433 3422
+ 3423 2382
+ 728 2698
+ 3425 3419
= 3426 1
+ 3031 3422
+ 728 3419
+ 3429 2698
= 3430 1
+ 2385 3422
+ 2442 2698
= 3433 1
* 1 2060
* 17 2060
+ 3436 126
+ 3435 3437
* 2381 134
+ 433 3439
= 1 3440
= 3440 1
+ 3435 3436
+ 126 3443
* 5 2381
* 111 2381
+ 3445 3446
+ 433 3447
= 3448 1
+ 126 3436
+ 3435 3450
+ 433 3446
+ 3445 3452
+ 3445 1
= 3453 3454
+ 433 1
+ 1 433
= 3456 3457
spec 15 126 871
spec 3458 3436 3459
refl 3451
law 3461
subst 3455 3450 3437 3460 3462
+ 433 3454
+ 3445 3456
= 3464 3465
+ 728 8
+ 728 1
+ 5 3468
= 3467 3469
all 3470
spec 34 126 871
spec 3471 3435 3472
spec 3466 3436 3473
subst 3449 3451 3438 3463 3474
= 3440 3456
= 3439 1
* 2060 42
* 2381 623
= 3479 1
+ 2384 3422
+ 2441 2698
= 3482 1
+ 3435 3422
+ 3445 2698
= 3485 3454
* 1 2381
= 2443 3487
spec 66 2060 871
spec 3488 17 3489
refl 3484
law 3491
subst 3486 3422 3436 3490 3492
+ 1 2698
= 3482 3494
spec 3488 1 3489
refl 3481
law 3497
subst 3495 2384 3435 3496 3498
subst 3483 3484 3443 3493 3499
* 2381 8
+ 2441 2443
= 3501 3502
* 2693 8
+ 2963 2965
= 3504 3505
all 3506
spec 74 2060 871
spec 3507 1 3508
spec 3503 17 3509
subst 3480 3481 3443 3500 3510
= 3439 2443
+ 1 111
= 112 3513
spec 15 17 871
spec 3514 1 3515
refl 3409
law 3517
subst 3512 25 42 3516 3518
subst 3477 3478 3443 3511 3519
refl 3410
law 3521
subst 3476 3409 3443 3520 3522
subst 3442 3444 3438 3475 3523
subst 3441 3410 3438 3524 3522
+ 3435 126
+ 3526 3436
+ 3445 433
+ 3528 3446
= 3529 1
+ 3528 1
= 3531 3465
* 17 2693
+ 3533 5
+ 3534 1
+ 3533 8
= 3535 3536
all 3537
spec 23 3435 871
spec 3538 126 3539
spec 3532 3436 3540
subst 3530 3451 3438 3463 3541
+ 3526 3422
+ 3528 2698
= 3544 3531
refl 3543
law 3546
subst 3545 3422 3436 3490 3547
= 3433 3494
= 2442 1
+ 126 3435
spec 3458 3435 3459
= 2442 3456
refl 2385
law 3554
subst 3553 2384 3435 3496 3555
subst 3550 3551 3526 3552 3556
refl 3432
law 3558
subst 3549 2385 3526 3557 3559
subst 3434 3543 3527 3548 3560
subst 3434 3527 3438 3542 3561
subst 3434 3438 3410 3525 3562
= 3430 3494
refl 3428
law 3565
subst 3564 3031 2385 871 3566
subst 3431 3432 3410 3563 3567
* 5 2060
+ 3436 433
+ 3569 3570
= 1 3430
+ 3569 433
+ 3573 3436
* 17 2381
+ 3575 728
+ 3576 3446
= 3577 1
+ 433 3436
+ 3569 3579
+ 728 3446
+ 3575 3581
+ 3575 1
= 3582 3583
+ 1 728
= 3468 3585
spec 15 433 871
spec 3586 3436 3587
refl 3580
law 3589
subst 3584 3579 3570 3588 3590
+ 3576 1
+ 3575 3468
= 3592 3593
* 111 2693
+ 3595 5
+ 3596 1
+ 3595 8
= 3597 3598
all 3599
spec 23 3569 871
spec 3600 433 3601
spec 3594 3436 3602
subst 3578 3580 3571 3591 3603
+ 3573 3422
+ 3576 2698
= 3606 3592
refl 3605
law 3608
subst 3607 3422 3436 3490 3609
= 3429 1
+ 433 3569
spec 3586 3569 3587
= 3429 3468
spec 3488 5 3489
refl 3031
law 3616
subst 3614 2382 3569 3615 3617
subst 3611 3612 3573 3613 3618
subst 3564 3031 3573 3619 3566
subst 3431 3605 3574 3610 3620
subst 3431 3574 3571 3604 3621
subst 3572 3428 3571 3622 3566
+ 3570 3569
+ 3446 728
+ 3625 3575
= 3626 1
+ 3436 3573
+ 3446 3583
+ 3446 1
+ 3575 3630
= 3629 3631
* 126 2693
+ 3633 8
+ 3633 1
+ 5 3635
= 3634 3636
all 3637
spec 34 3436 871
spec 3638 3569 3639
spec 3632 433 3640
+ 3436 3612
+ 728 3575
+ 3446 3643
= 3644 3630
refl 3642
law 3646
subst 3645 3612 3573 3613 3647
+ 3625 1
+ 3446 3468
= 3649 3650
+ 3633 5
+ 3652 1
= 3653 3634
all 3654
spec 23 3436 871
spec 3655 433 3656
spec 3651 3569 3657
subst 3627 3642 3628 3648 3658
subst 3627 3628 3571 3641 3659
+ 3570 2382
+ 3625 3419
= 3662 3649
refl 3661
law 3664
subst 3663 2382 3569 3615 3665
+ 1 3419
= 3426 3667
= 3425 1
= 3425 3468
refl 3423
law 3671
subst 3670 3422 3436 3490 3672
subst 3669 3579 3570 3588 3673
refl 3424
law 3675
subst 3668 3423 3570 3674 3676
subst 3427 3661 3624 3666 3677
subst 3427 3624 3571 3660 3678
subst 3427 3571 3428 3623 3679
subst 3427 3428 3410 3568 3680
= 3420 3667
refl 3416
law 3683
subst 3682 3415 3423 871 3684
subst 3421 3424 3410 3681 3685
* 111 2060
+ 3687 728
+ 3569 3688
= 1 3420
+ 3688 3569
* 126 2381
+ 3692 2060
+ 3693 3575
= 3694 1
+ 3569 728
+ 3687 3696
+ 3692 3583
+ 3692 1
+ 3575 3699
= 3698 3700
* 433 2693
+ 3702 8
+ 3702 1
+ 5 3704
= 3703 3705
all 3706
spec 34 3687 871
spec 3707 3569 3708
spec 3701 728 3709
+ 728 3569
+ 3687 3711
+ 2060 3575
+ 3692 3713
= 3714 3699
+ 2060 1
+ 1 2060
= 3716 3717
spec 15 728 871
spec 3718 3569 3719
refl 3712
law 3721
subst 3715 3711 3696 3720 3722
+ 3693 1
+ 3692 3716
= 3724 3725
+ 3702 5
+ 3727 1
= 3728 3703
all 3729
spec 23 3687 871
spec 3730 728 3731
spec 3726 3569 3732
subst 3695 3712 3697 3723 3733
subst 3695 3697 3689 3710 3734
+ 3688 2382
+ 3693 3419
= 3737 3724
refl 3736
law 3739
subst 3738 2382 3569 3615 3740
= 3418 1
+ 728 3687
spec 3718 3687 3719
= 3418 3716
spec 3488 111 3489
refl 3415
law 3747
subst 3745 3414 3687 3746 3748
subst 3742 3743 3688 3744 3749
subst 3682 3415 3688 3750 3684
subst 3421 3736 3691 3741 3751
subst 3421 3691 3689 3735 3752
subst 3690 3416 3689 3753 3684
+ 3569 3687
+ 728 3755
+ 3575 3692
+ 2060 3757
= 3758 1
+ 3569 3743
+ 2060 3692
+ 3575 3761
= 3762 3583
refl 3760
law 3764
subst 3763 3743 3688 3744 3765
+ 2060 3583
+ 3575 3716
= 3767 3768
+ 2381 8
+ 2381 1
+ 5 3771
= 3770 3772
all 3773
spec 34 728 871
spec 3774 3569 3775
spec 3769 3687 3776
subst 3759 3760 3689 3766 3777
= 3401 3716
= 3400 1
* 2060 623
* 2381 561
= 3782 1
+ 2382 3414
+ 3419 3417
= 3785 1
+ 3569 3414
+ 3575 3417
= 3788 3583
refl 3787
law 3790
subst 3789 3414 3687 3746 3791
+ 1 3417
= 3785 3793
refl 3784
law 3795
subst 3794 2382 3569 3615 3796
subst 3786 3787 3755 3792 3797
* 2381 25
+ 3419 2443
= 3799 3800
spec 3507 5 3508
spec 3801 111 3802
subst 3783 3784 3755 3798 3803
= 3400 2443
+ 1 126
= 127 3806
spec 15 111 871
spec 3807 5 3808
refl 3407
law 3810
subst 3805 134 623 3809 3811
subst 3780 3781 3755 3804 3812
refl 3408
law 3814
subst 3779 3407 3755 3813 3815
subst 3413 3756 3689 3778 3816
subst 3413 3689 3416 3754 3817
subst 3413 3416 3410 3686 3818
mp 3411 3412 3819
intro 3820
mp 3405 3406 3821
intro 3822
mp 3399 871 3823
intro 3824
gen 3825
mp 3379 871 3826
intro 3827
dne 3828
mp 3390 871 3829
intro 3830
gen 3831
mp 3382 871 3832
intro 3833
dne 3834
mp 3260 871 3835
intro 3836
gen 3837
mp 578 871 3838
intro 3839
dne 3840
mp 3253 871 3841
intro 3842
gen 3843
mp 581 871 3844
intro 3845
dne 3846
intro 3847
intro 3848
gen 3849
gen 3850
gen 3851
gen 3852
mp 664 3376 3853
intro 3854
= 8 111
imp 3856 83
all 3857
imp 3858 83
imp 3859 475
imp 120 3860
spec 213 5 871
spec 3861 1 3862
+ 5 126
= 454 3864
imp 3865 83
all 3866
imp 3867 83
imp 3868 120
imp 658 3869
+ 5 433
= 168 3871
imp 3872 83
all 3873
imp 3874 83
imp 3875 107
imp 2012 3876
all 3877
spec 631 17 871
spec 3878 5 3879
spec 3870 1 3880
mp 324 3881 871
= 112 623
imp 3883 83
all 3884
imp 3885 83
= 127 5
imp 3887 83
all 3888
imp 3889 83
imp 3890 1537
imp 2270 3891
= 432 17
imp 3893 83
all 3894
imp 3895 83
imp 107 2095
imp 3896 3897
all 3898
spec 124 6 871
spec 3899 17 3900
spec 3892 42 3901
mp 636 3902 871
spec 3884 1 871
mp 1352 3904 3516
intro 3905
mp 3886 3903 3906
mp 627 3882 3907
mp 107 3863 3908
= 7 564
imp 3910 83
all 3911
imp 3912 83
= 168 3864
imp 3914 83
all 3915
imp 3916 83
imp 3917 107
imp 651 3918
spec 3878 1 3879
spec 3919 5 3920
+ 126 565
= 2160 3922
imp 3923 83
all 3924
imp 3925 83
imp 3926 83
all 3927
imp 3928 83
imp 658 3929
= 3063 1996
imp 3931 83
all 3932
imp 3933 83
imp 3934 83
all 3935
imp 3936 83
imp 2012 3937
all 3938
spec 336 17 871
spec 3939 5 3940
spec 3930 1 3941
mp 324 3942 871
mp 333 3921 3943
= 112 564
imp 3945 83
all 3946
imp 3947 83
imp 3890 185
imp 1961 3949
+ 5 17
imp 107 1537
imp 1957 3952
all 3953
spec 124 192 871
spec 3954 17 3955
spec 3950 3951 3956
mp 366 3957 871
= 18 3951
spec 3946 5 871
spec 3514 5 3515
mp 3959 3960 3961
intro 3962
mp 3948 3958 3963
mp 3913 3944 3964
mp 203 3909 3965
intro 3966
intro 3967
intro 3968
gen 3969
gen 3970
gen 3971
mp 642 3855 3972
intro 3973
= 168 17
imp 3975 83
all 3976
imp 3977 83
spec 180 5 871
+ 623 1
= 3980 17
imp 3981 83
all 3982
imp 3983 83
= 454 561
imp 3985 83
all 3986
imp 3987 83
+ 561 1
= 3989 5
imp 3990 83
all 3991
imp 3992 83
imp 3993 1537
imp 3988 3994
spec 3899 42 3900
spec 3995 5 3996
mp 627 3997 871
imp 185 3993
imp 651 3999
+ 17 433
+ 4001 1
= 4002 5
imp 4003 83
all 4004
imp 4005 83
imp 185 4006
imp 2012 4007
all 4008
spec 621 17 871
spec 4009 1 4010
spec 4000 5 4011
mp 333 4012 3943
imp 120 83
imp 4014 366
spec 429 5 871
spec 4015 1 4016
mp 199 4017 871
mp 427 4013 4018
mp 3984 3998 4019
mp 3978 3979 4020
intro 4021
dne 4022
intro 4023
intro 4024
gen 4025
gen 4026
gen 4027
mp 632 3974 4028
intro 4029
= 25 167
imp 4031 83
all 4032
imp 4033 83
= 112 344
imp 4035 83
all 4036
imp 4037 83
imp 1537 120
imp 4038 4039
= 127 17
imp 4041 83
all 4042
imp 4043 83
imp 107 3890
imp 4044 4045
all 4046
spec 124 5 871
spec 4047 6 4048
spec 4040 1 4049
spec 101 5 871
mp 4034 4050 4051
mp 185 4052 871
+ 111 126
+ 4054 1
= 4055 17
imp 4056 83
all 4057
imp 4058 83
= 158 17
imp 4060 83
all 4061
imp 4062 83
= 4055 134
imp 4064 83
all 4065
imp 4066 83
+ 126 433
+ 4068 1
= 4069 132
imp 4070 83
all 4071
imp 4072 83
= 133 5
imp 4074 83
all 4075
imp 4076 83
= 4069 5
imp 4078 83
all 4079
imp 4080 83
imp 4077 4081
imp 4073 4082
+ 433 728
+ 4084 1
= 4085 17
imp 4086 83
all 4087
imp 4088 83
= 4085 5
imp 4090 83
all 4091
imp 4092 83
imp 107 4093
imp 4089 4094
all 4095
spec 124 564 871
spec 4096 25 4097
spec 4083 5 4098
= 112 111
imp 4100 83
all 4101
imp 4102 83
= 127 126
imp 4104 83
all 4105
imp 4106 83
= 3456 5
imp 4108 83
all 4109
imp 4110 83
+ 126 5
= 4069 4112
imp 4113 83
all 4114
imp 4115 83
imp 4111 4116
imp 4107 4117
= 3456 433
imp 4119 83
all 4120
imp 4121 83
+ 433 17
+ 4123 1
+ 433 5
= 4124 4125
imp 4126 83
all 4127
imp 4128 83
imp 107 4129
imp 4122 4130
all 4131
= 3468 111
imp 4133 83
all 4134
imp 4135 83
+ 728 17
+ 4137 1
= 4138 134
imp 4139 83
all 4140
imp 4141 83
imp 107 4142
imp 4136 4143
all 4144
all 4145
spec 143 17 871
spec 4146 17 4147
spec 4132 111 4148
spec 4118 1 4149
spec 91 17 871
mp 4103 4150 4151
= 565 5
imp 4153 83
all 4154
imp 4155 83
imp 191 4111
imp 4156 4157
spec 559 111 871
spec 4158 1 4159
+ 132 565
= 574 4161
imp 4162 83
all 4163
imp 4164 83
imp 4165 83
all 4166
imp 4167 83
imp 4168 2482
imp 2482 4168
imp 4170 83
imp 4169 4171
+ 4123 731
= 730 4173
imp 4174 83
all 4175
imp 4176 83
imp 4177 83
all 4178
imp 4179 83
imp 4180 4156
imp 4156 4180
imp 4182 83
imp 4181 4183
imp 4184 83
+ 596 2384
= 3071 4186
imp 4187 83
all 4188
imp 4189 83
imp 4190 83
all 4191
imp 4192 83
= 731 5
imp 4194 83
all 4195
imp 4196 83
imp 4193 4197
imp 4197 4193
imp 4199 83
imp 4198 4200
imp 4201 83
all 4202
spec 611 111 871
spec 4203 17 4204
spec 4185 1 4205
mp 4169 871 871
intro 4207
intro 4208
mp 4172 4206 4209
intro 4210
dne 4211
= 1 134
refl 25
law 4214
subst 4213 25 5 871 4215
subst 2918 5 25 4216 871
mp 4168 4212 4217
mp 2482 4160 4218
mp 191 4219 871
mp 3890 4152 4220
mp 4067 4099 4221
= 134 1
imp 4223 4077
spec 109 25 871
spec 4224 5 4225
mp 104 4226 871
mp 4063 4222 4227
intro 4228
= 111 1
imp 4230 83
imp 2095 4231
spec 188 17 871
spec 4232 5 4233
mp 1957 4234 871
= 3306 1
= 3306 112
subst 226 1 0 871 1086
refl 1360
law 4239
subst 4237 0 1 4238 4240
subst 4236 25 5 871 4241
= 1 3306
subst 4243 1360 17 3297 4240
subst 4230 1360 5 4242 4244
mp 37 4235 4245
intro 4246
mp 191 4229 4247
mp 4059 871 4248
intro 4249
gen 4250
mp 106 4053 4251
intro 4252
dne 4253
intro 4254
intro 4255
gen 4256
gen 4257
gen 4258
mp 622 4030 4259
intro 4260
imp 2489 2482
spec 312 17 871
spec 4262 1 4263
+ 596 314
+ 3306 316
= 4265 4266
imp 4267 83
all 4268
imp 4269 83
imp 4270 83
all 4271
imp 4272 83
+ 564 562
+ 1360 565
= 4274 4275
imp 4276 83
all 4277
imp 4278 83
imp 4279 83
all 4280
imp 4281 83
= 643 2284
imp 4283 83
all 4284
imp 4285 83
imp 4286 83
all 4287
imp 4288 83
imp 4282 4289
+ 561 729
+ 564 731
= 4291 4292
imp 4293 83
all 4294
imp 4295 83
imp 4296 83
all 4297
imp 4298 83
imp 4299 2003
all 4300
+ 561 2382
+ 564 2384
= 4302 4303
imp 4304 83
all 4305
imp 4306 83
imp 4307 83
all 4308
imp 4309 83
= 2880 3079
imp 4311 83
all 4312
imp 4313 83
imp 4314 83
all 4315
imp 4316 83
imp 4310 4317
all 4318
all 4319
spec 586 17 871
spec 4320 1 4321
spec 4301 0 4322
spec 4290 5 4323
+ 126 111
+ 4325 562
= 4326 644
imp 4327 83
all 4328
imp 4329 83
imp 4330 83
all 4331
imp 4332 83
= 1 1360
refl 1358
law 4335
subst 4334 1358 5 1364 4336
refl 8
law 4338
spec 3930 8 3941
mp 604 4340 871
subst 3929 8 8 4339 4341
subst 4333 5 1358 4337 4342
mp 4273 4324 4343
mp 2148 4264 4344
intro 4345
mp 605 871 4346
= 4265 326
imp 4348 83
all 4349
imp 4350 83
imp 4351 83
all 4352
imp 4353 83
+ 4325 565
= 2160 4355
imp 4356 83
all 4357
imp 4358 83
imp 4359 83
all 4360
imp 4361 83
imp 4333 4362
spec 3939 8 3940
spec 4363 5 4364
+ 126 0
+ 4366 565
= 2160 4367
imp 4368 83
all 4369
imp 4370 83
imp 4371 83
all 4372
imp 4373 83
imp 4289 4282
imp 2003 4299
all 4376
imp 4317 4310
all 4378
all 4379
spec 591 17 871
spec 4380 1 4381
spec 4377 0 4382
spec 4375 5 4383
spec 2490 1 2491
mp 287 4385 871
mp 2148 4384 4386
subst 4374 8 8 4339 4387
subst 4333 1358 5 1364 4388
mp 4354 4365 4389
intro 4390
mp 606 4347 4391
intro 4392
gen 4393
gen 4394
gen 4395
mp 612 4261 4396
intro 4397
= 315 2141
imp 4399 83
all 4400
imp 4401 83
imp 4402 83
all 4403
imp 4404 83
* 111 0
+ 17 4406
= 4407 299
imp 4408 83
all 4409
imp 4410 83
spec 4403 0 871
= 3357 1828
spec 4409 1 871
= 4407 1
= 147 1
+ 0 147
= 1 4417
= 4417 1
+ 0 1479
spec 3 1479 871
= 4417 2
* 1 111
= 275 4423
spec 66 17 871
spec 4424 1 4425
refl 1828
law 4427
subst 4422 70 1479 4426 4428
subst 4419 4420 1479 4421 4429
subst 4418 1828 1479 4430 4428
subst 4416 1479 1828 4431 4426
= 1 147
refl 70
law 4434
subst 4433 70 5 871 4435
subst 475 70 1828 4432 4436
= 4407 25
mul0 17
law 4439
refl 3357
law 4441
subst 4438 2570 0 4440 4442
subst 4415 1358 5 1364 4443
subst 4415 5 1828 4437 4444
mp 4413 4414 4445
intro 4446
mp 4411 4412 4447
intro 4448
mp 4405 871 4449
intro 4450
gen 4451
mp 309 871 4452
intro 4453
dne 4454
intro 4455
gen 4456
gen 4457
mp 595 4398 4458
intro 4459
+ 111 433
+ 4461 729
+ 4054 731
= 4462 4463
imp 4464 83
all 4465
imp 4466 83
imp 4467 83
all 4468
imp 4469 83
+ 126 728
+ 4471 2382
+ 4068 2384
= 4472 4473
imp 4474 83
all 4475
imp 4476 83
imp 4477 83
all 4478
imp 4479 83
* 728 17
+ 4461 4481
= 4482 4463
imp 4483 83
all 4484
imp 4485 83
spec 4478 5 871
spec 4484 1 871
= 4482 1
+ 17 574
+ 433 4481
+ 111 4491
= 4492 1
+ 17 575
+ 111 1995
= 4495 1
* 1 433
+ 4497 564
+ 4054 729
= 1 4499
= 4499 1
+ 564 4497
* 5 728
+ 4054 4503
= 4504 1
+ 4497 111
+ 17 4506
+ 4503 1
+ 111 4508
+ 4503 112
= 4509 4510
+ 126 8
+ 5 127
= 4512 4513
all 4514
spec 34 17 871
spec 4515 4497 4516
spec 4511 111 4517
+ 111 4497
+ 17 4519
+ 126 4503
+ 111 4521
= 4522 112
spec 3807 4497 3808
refl 4520
law 4525
subst 4523 4519 4506 4524 4526
+ 111 127
= 4055 4528
+ 4112 1
= 4530 4512
all 4531
spec 23 17 871
spec 4532 111 4533
spec 4529 4497 4534
subst 4505 4520 4507 4527 4535
subst 4505 4507 4498 4518 4536
= 4499 4055
* 1 728
= 731 4539
spec 66 433 871
spec 4540 1 4541
refl 566
law 4543
subst 4538 565 4497 4542 4544
subst 4501 4502 4498 4537 4545
subst 4500 566 4498 4546 4544
= 4495 112
= 1995 1
= 1995 127
refl 575
law 4551
subst 4550 565 4497 4542 4552
subst 4549 4519 4506 4524 4553
refl 4494
law 4555
subst 4548 575 4506 4554 4556
subst 4496 4507 4498 4518 4557
subst 4496 4498 566 4547 4558
= 4492 112
refl 4490
law 4561
subst 4560 574 575 871 4562
subst 4493 4494 566 4559 4563
* 5 433
+ 4565 561
= 1 4492
+ 4565 126
+ 17 4568
* 17 728
+ 4570 1
+ 111 4571
+ 4570 112
= 4572 4573
spec 4515 4565 4516
spec 4574 126 4575
= 4491 1
+ 126 4565
spec 3458 4565 3459
= 4491 3456
spec 4540 5 4541
refl 574
law 4582
subst 4580 562 4565 4581 4583
subst 4577 4578 4568 4579 4584
subst 4560 574 4568 4585 4562
subst 4493 4569 4566 4576 4586
subst 4567 4490 4566 4587 4562
+ 561 4565
+ 4461 4570
= 4590 1
+ 17 4578
+ 433 4570
+ 111 4593
= 4594 112
refl 4592
law 4596
subst 4595 4578 4568 4579 4597
+ 4461 1
+ 111 3456
= 4599 4600
spec 4532 126 4533
spec 4601 4565 4602
subst 4591 4592 4569 4598 4603
subst 4591 4569 4566 4576 4604
= 4482 4599
refl 563
law 4607
subst 4606 562 4565 4581 4608
subst 4489 4589 4566 4605 4609
subst 4489 4566 4490 4588 4610
subst 4489 4490 566 4564 4611
mp 567 4488 4612
intro 4613
mp 4486 4487 4614
intro 4615
mp 4480 871 4616
intro 4617
gen 4618
mp 578 871 4619
intro 4620
dne 4621
mp 4470 871 4622
intro 4623
gen 4624
mp 581 871 4625
intro 4626
dne 4627
intro 4628
gen 4629
gen 4630
gen 4631
gen 4632
mp 592 4460 4633
intro 4634
= 4491 732
imp 4636 83
all 4637
imp 4638 83
spec 3028 5 871
spec 4637 1 871
= 4490 4494
+ 1 4491
+ 1 1995
= 4643 4644
= 4491 1995
imp 4645 4646
+ 1 3415
= 4648 13
= 3415 5
imp 4649 4650
all 4651
spec 46 574 871
spec 4652 575 4653
spec 4647 17 4654
= 1 4495
subst 4656 4494 4498 4558 4556
subst 4501 4498 4494 4657 4546
subst 4489 566 4494 4658 871
= 1 4482
subst 4660 563 4566 4610 4608
subst 4493 4566 563 4661 4587
subst 4493 563 4494 4659 4662
mp 4642 4655 4663
mp 576 4641 4664
intro 4665
mp 4639 4640 4666
intro 4667
mp 3030 871 4668
intro 4669
gen 4670
mp 569 871 4671
intro 4672
dne 4673
mp 739 871 4674
intro 4675
gen 4676
mp 572 871 4677
intro 4678
dne 4679
intro 4680
gen 4681
gen 4682
gen 4683
gen 4684
mp 587 4635 4685
intro 4686
+ 147 1
= 4688 17
imp 4689 83
all 4690
imp 4691 83
= 112 147
imp 4693 83
all 4694
imp 4695 83
= 127 145
imp 4697 83
all 4698
imp 4699 83
= 146 5
imp 4701 83
all 4702
imp 4703 83
imp 4704 3890
imp 4700 4705
= 3456 17
imp 4707 83
all 4708
imp 4709 83
imp 107 4111
imp 4710 4711
all 4712
spec 124 17 871
spec 4713 70 4714
spec 4706 5 4715
= 127 314
imp 4717 83
all 4718
imp 4719 83
imp 341 4720
spec 555 17 871
spec 4721 1 4722
spec 2793 1 2794
spec 96 1 871
mp 96 4724 4725
subst 190 0 1 871 2562
mp 190 871 4727
intro 4728
mp 1777 4726 4729
mp 341 4723 4730
mp 4696 4716 4731
imp 4416 4704
spec 109 70 871
spec 4733 5 4734
mp 307 4735 871
mp 4692 4732 4736
intro 4737
= 147 275
subst 4739 1 0 871 4435
subst 4416 2570 0 4440 4740
subst 475 70 0 4741 4436
mp 382 871 4742
intro 4743
mp 191 4738 4744
mp 116 871 4745
intro 4746
gen 4747
mp 309 871 4748
intro 4749
dne 4750
intro 4751
intro 4752
gen 4753
gen 4754
mp 560 4687 4755
intro 4756
* 17 51
+ 4758 1
= 4759 69
imp 4760 83
all 4761
imp 4762 83
= 25 4758
imp 4764 83
all 4765
imp 4766 83
* 111 51
= 112 4768
imp 4769 83
all 4770
imp 4771 83
+ 4768 1
= 4773 5
imp 4774 83
all 4775
imp 4776 83
imp 4777 120
imp 4772 4778
* 5 51
spec 4047 4780 4048
spec 4779 59 4781
= 5 4780
imp 475 120
spec 109 5 871
spec 4784 4780 4785
= 1 4758
spec 53 5 871
refl 4780
law 4789
subst 4787 4780 5 4788 4790
mp 4783 4786 4791
mp 4767 4782 4792
= 25 17
imp 4794 83
all 4795
imp 4796 83
= 4773 147
imp 4798 83
all 4799
imp 4800 83
imp 341 4801
imp 4103 4802
= 146 314
imp 4804 83
all 4805
imp 4806 83
imp 107 4807
imp 4107 4808
all 4809
= 3456 111
imp 4811 83
all 4812
imp 4813 83
+ 2626 1
= 4815 147
imp 4816 83
all 4817
imp 4818 83
imp 107 4819
imp 4814 4820
all 4821
all 4822
spec 156 5 871
spec 4823 5 4824
spec 4810 51 4825
spec 4803 1 4826
spec 91 5 871
mp 4797 4827 4828
mp 341 4829 871
mp 4763 4793 4830
intro 4831
gen 4832
gen 4833
mp 556 4757 4834
intro 4835
= 367 126
imp 4837 83
imp 366 4838
imp 4839 83
imp 4840 83
all 4841
imp 4842 83
imp 4843 83
all 4844
imp 4845 83
imp 341 4846
spec 379 5 871
spec 4847 1 4848
mp 341 4849 4730
imp 500 83
all 4851
imp 4852 83
imp 2232 1011
= 2238 433
imp 4855 83
all 4856
imp 4857 83
imp 4858 83
imp 391 4859
imp 4860 83
imp 2237 4861
imp 4862 83
imp 4854 4863
imp 4864 83
imp 4865 83
all 4866
imp 4867 83
spec 4866 1 871
imp 397 4865
imp 692 1039
= 716 728
imp 4872 83
all 4873
imp 4874 83
imp 4875 83
imp 468 4876
imp 4877 83
imp 698 4878
imp 4879 83
imp 4871 4880
imp 4881 83
imp 473 4882
all 4883
= 367 728
imp 4885 83
imp 366 4886
imp 4887 83
= 1 728
imp 381 4889
= 489 2060
imp 4891 83
all 4892
imp 4893 83
imp 4894 83
imp 366 4895
imp 4896 83
imp 387 4897
imp 4898 83
imp 4890 4899
imp 4900 83
imp 4888 4901
all 4902
all 4903
spec 543 111 871
spec 4904 17 4905
spec 4884 5 4906
spec 4870 1 4907
mp 371 4908 871
mp 500 4869 4909
intro 4910
mp 4868 871 4911
intro 4912
gen 4913
mp 373 871 4914
intro 4915
dne 4916
mp 4853 871 4917
intro 4918
gen 4919
mp 376 4850 4920
intro 4921
dne 4922
mp 547 871 4923
intro 4924
= 5 5
imp 190 4926
+ 59 17
= 4928 17
imp 4929 83
all 4930
imp 4931 83
imp 4932 83
imp 185 4933
imp 4934 83
imp 341 4935
imp 4936 83
imp 4927 4937
imp 4938 83
spec 545 5 871
intro 1115
mp 4927 871 4941
spec 1778 1 1779
mp 341 4943 871
mp 1776 4944 4238
intro 4945
dne 4946
intro 4947
mp 4936 4942 4948
intro 4949
mp 4939 4940 4950
intro 4951
mp 547 871 4952
intro 4953
mp 191 4925 4954
intro 4955
dne 4956
gen 4957
gen 4958
mp 549 4836 4959
intro 4960
spec 1778 17 1779
= 218 167
imp 4963 83
all 4964
imp 4965 83
imp 185 341
imp 4966 4967
spec 2100 192 2101
spec 4968 17 4969
spec 2108 1 2109
mp 96 4971 4725
mp 222 4970 4972
mp 366 871 871
intro 4974
intro 4975
mp 370 871 4976
intro 4977
dne 4978
mp 366 4973 4979
mp 387 4962 4980
refl 17
law 4982
subst 487 17 0 871 4983
mp 2838 4981 4984
intro 4985
dne 4986
intro 4987
mp 488 871 4988
mp 366 871 4979
spec 491 5 871
mp 368 871 871
intro 4992
intro 4993
mp 370 871 4994
intro 4995
dne 4996
mp 368 4991 4997
intro 4998
mp 493 4990 4999
intro 5000
intro 5001
mp 497 4989 5002
intro 5003
intro 5004
gen 5005
gen 5006
gen 5007
gen 5008
mp 544 4961 5009
intro 5010
= 4688 126
imp 5012 83
imp 391 5013
imp 5014 83
imp 5015 83
all 5016
imp 5017 83
imp 387 5018
imp 5019 83
imp 2213 5020
imp 5021 83
imp 5022 83
all 5023
imp 1052 83
imp 366 5025
imp 5026 83
imp 5027 83
all 5028
imp 5029 83
imp 414 5030
imp 5031 83
imp 410 5032
imp 5033 83
imp 5034 83
all 5035
imp 5036 83
spec 422 17 871
spec 5037 5 5038
= 315 2173
imp 5040 83
all 5041
imp 5042 83
imp 5043 83
all 5044
imp 5045 83
spec 5044 1 871
+ 111 2570
= 3358 5048
spec 530 0 871
= 298 1
+ 147 17
= 5052 1
+ 126 4406
= 1 5054
= 5054 1
= 5054 127
refl 5048
law 5058
subst 5057 2570 0 4440 5059
subst 5056 3306 111 3308 5060
subst 5055 5048 111 5061 5059
= 146 433
imp 5063 83
imp 468 5064
imp 5065 83
imp 5066 83
all 5067
imp 5068 83
imp 2237 5069
imp 5070 83
imp 2538 5071
imp 5072 83
imp 4865 5012
imp 5073 5074
imp 692 382
= 4815 728
imp 5077 83
imp 2368 5078
imp 5079 83
imp 5080 83
all 5081
imp 5082 83
imp 698 5083
imp 5084 83
imp 5076 5085
imp 5086 83
imp 4882 470
imp 5087 5088
all 5089
= 393 2060
imp 5091 83
imp 391 5092
imp 5093 83
imp 5094 83
all 5095
imp 5096 83
imp 387 5097
imp 5098 83
imp 383 5099
imp 5100 83
imp 4901 4885
imp 5101 5102
all 5103
all 5104
spec 512 111 871
spec 5105 17 5106
spec 5090 1 5107
spec 5075 5 5108
mp 5022 5109 871
mp 764 5110 871
subst 5053 111 5048 5062 5111
+ 1479 5
= 1 5052
= 5052 42
refl 516
law 5116
subst 5115 70 1479 4426 5117
subst 5114 516 5113 5118 5117
+ 5 1479
spec 1352 1479 1353
= 298 25
refl 3358
law 5123
subst 5122 70 1479 4426 5124
subst 5051 5120 5113 5121 5125
subst 5051 5113 516 5119 5126
subst 5051 516 5048 5112 5127
mp 5049 5050 5128
intro 5129
mp 532 5047 5130
intro 5131
mp 5046 871 5132
intro 5133
gen 5134
mp 5024 5039 5135
intro 5136
dne 5137
intro 5138
gen 5139
gen 5140
gen 5141
mp 539 5011 5142
intro 5143
imp 2232 381
+ 459 1
= 5146 433
imp 5147 83
imp 468 5148
imp 5149 83
imp 5150 83
all 5151
imp 5152 83
imp 2237 5153
imp 5154 83
imp 5145 5155
imp 5156 83
imp 4865 397
imp 5157 5158
imp 2237 5159
imp 4882 473
imp 5087 5161
imp 698 5162
all 5163
imp 4901 4888
imp 5101 5165
imp 387 5166
all 5167
all 5168
spec 506 111 871
spec 5169 17 5170
spec 5164 5 5171
spec 5160 1 5172
mp 387 5173 2845
mp 404 5174 871
mp 500 5175 871
mp 370 5176 4994
intro 5177
dne 5178
mp 368 871 5179
intro 5180
+ 392 5
= 5182 1
spec 3 1 871
= 5182 13
= 392 1
= 392 1479
refl 69
law 5188
subst 5187 17 0 871 5189
subst 5186 675 0 3310 5190
refl 367
law 5192
subst 5185 69 0 5191 5193
subst 5183 2 1 5184 5194
subst 5183 1 111 2856 5195
mp 368 871 5196
intro 5197
mp 2597 5181 5198
intro 5199
dne 5200
intro 5201
intro 5202
gen 5203
gen 5204
gen 5205
gen 5206
mp 513 5144 5207
intro 5208
mp 401 871 871
intro 5210
intro 5211
mp 403 871 5212
intro 5213
dne 5214
mp 387 5215 871
= 5182 126
imp 5217 83
imp 1961 5218
imp 5219 83
* 433 126
+ 5221 1
= 5222 728
imp 5223 83
imp 2368 5224
imp 5225 83
= 5 17
imp 5227 83
imp 4230 5228
+ 459 5
= 5230 433
imp 5231 83
imp 702 5232
imp 5233 83
+ 5221 17
= 5235 728
imp 5236 83
imp 2892 5237
imp 5238 83
imp 2636 2688
imp 5239 5240
= 432 2060
imp 5242 83
all 5243
imp 5244 83
* 728 433
+ 5246 111
= 5247 2060
imp 5248 83
imp 5245 5249
imp 5250 83
= 433 5
imp 5252 4231
imp 5253 83
imp 2659 5254
imp 5251 5255
all 5256
* 2060 728
+ 5258 17
= 5259 2381
imp 5260 83
imp 2670 5261
imp 5262 83
= 728 5
imp 5264 476
imp 5265 83
imp 2685 5266
imp 5263 5267
all 5268
all 5269
spec 2717 111 2734
spec 5270 5 5271
spec 5257 1 5272
spec 5241 17 5273
mp 5234 5274 871
mp 2609 5275 871
mp 5227 871 871
intro 5277
intro 5278
mp 5229 5276 5279
intro 5280
dne 5281
subst 5226 5 17 5282 871
intro 5283
mp 2609 5284 2750
mp 464 871 5285
intro 5286
gen 5287
mp 2602 871 5288
intro 5289
dne 5290
intro 5291
mp 2603 5292 2764
intro 5293
mp 1961 5294 2772
intro 5295
mp 2237 2785 871
mp 2606 5296 5297
intro 5298
mp 394 871 871
intro 5300
intro 5301
mp 396 871 5302
intro 5303
dne 5304
mp 394 5299 5305
intro 5306
mp 391 871 871
intro 5308
intro 5309
mp 396 871 5310
intro 5311
dne 5312
mp 391 5307 5313
intro 5314
mp 397 5315 871
mp 5220 871 5316
intro 5317
gen 5318
mp 399 5216 5319
intro 5320
dne 5321
intro 5322
intro 5323
intro 5324
gen 5325
gen 5326
gen 5327
gen 5328
mp 507 5209 5329
intro 5330
= 433 192
imp 5332 83
all 5333
spec 342 126 871
spec 2097 126 2102
mp 2087 5336 2112
intro 2748
intro 5338
mp 463 871 5339
intro 5340
dne 5341
mp 458 5337 5342
mp 698 5335 5343
= 126 17
imp 474 83
imp 5345 5346
imp 5347 83
= 432 6
imp 5349 83
all 5350
imp 5351 83
* 192 126
+ 5353 111
= 5354 728
imp 5355 83
imp 5352 5356
imp 5357 83
* 192 17
+ 5359 5
= 5360 728
imp 5361 83
imp 172 5362
imp 5363 83
= 112 433
imp 5365 83
all 5366
imp 5367 83
= 3468 5
imp 5369 83
all 5370
imp 5371 83
= 8 728
imp 5373 83
all 5374
imp 5375 83
imp 5376 2660
imp 5372 5377
spec 213 126 871
spec 5378 17 5379
= 454 167
imp 5381 83
all 5382
imp 5383 83
* 6 111
+ 5385 17
= 5386 2060
+ 58 126
= 5388 2060
= 8 126
imp 5390 83
all 5391
imp 5392 83
imp 5389 5393
imp 5387 5394
imp 5384 5395
= 432 344
imp 5397 83
all 5398
imp 5399 83
* 167 5
+ 5401 111
= 5402 2381
* 167 1
+ 5404 433
= 5405 2381
imp 5406 203
imp 5403 5407
imp 5400 5408
all 5409
= 2621 431
imp 5411 83
all 5412
imp 5413 83
* 344 5
+ 5415 126
= 5416 2693
+ 349 17
= 5418 2693
imp 5419 203
imp 5417 5420
imp 5414 5421
all 5422
all 5423
= 440 2718
= 443 2718
imp 5426 203
imp 5425 5427
imp 438 5428
all 5429
all 5430
all 5431
v n11
= 440 5433
= 443 5433
imp 5435 203
imp 5434 5436
imp 438 5437
all 5438
all 5439
all 5440
all 5441
spec 452 728 871
spec 5442 1 5443
spec 5432 5 5444
spec 5424 111 5445
spec 5410 17 5446
spec 5396 126 5447
mp 172 5448 871
mp 5361 5449 871
mp 5355 5450 871
mp 4814 5380 5451
= 2621 167
imp 5453 83
all 5454
imp 5455 83
* 6 433
+ 5457 126
= 5458 2060
+ 58 17
= 5460 2060
imp 5461 5376
imp 5459 5462
imp 5456 5463
= 2644 344
imp 5465 83
all 5466
imp 5467 83
+ 5401 433
= 5469 2381
+ 5404 111
= 5471 2381
imp 5472 203
imp 5470 5473
imp 5468 5474
all 5475
s 2060
+ 5477 1
= 5478 431
imp 5479 83
all 5480
imp 5481 83
+ 5415 728
= 5483 2693
imp 5484 5420
imp 5482 5485
all 5486
all 5487
spec 5432 111 5444
spec 5488 5 5489
spec 5476 126 5490
spec 5464 17 5491
mp 5352 5492 871
mp 5355 5493 871
mp 5361 5494 871
mp 5368 5452 5495
mp 5345 871 5496
+ 5353 5
= 5354 5498
= 3806 42
imp 5500 5345
= 3457 13
imp 5502 5252
all 5503
spec 46 111 871
spec 5504 5 5505
spec 5501 5353 5506
= 5458 1
= 2060 1
= 5386 5460
refl 126
law 5511
subst 1039 126 17 5496 5512
refl 5360
law 5514
subst 5510 17 126 5513 5515
= 1 5386
subst 5517 5360 728 871 5515
subst 5509 5360 5498 5516 5518
subst 5508 728 5498 5519 871
mp 5499 5507 5520
mp 474 5497 5521
intro 5522
intro 5523
mp 5361 871 871
intro 5525
intro 5526
mp 5363 871 5527
intro 5528
dne 5529
mp 5361 5524 5530
intro 5531
mp 172 871 871
intro 5533
intro 5534
mp 5363 871 5535
intro 5536
dne 5537
mp 172 5532 5538
intro 5539
+ 4423 17
= 5541 2060
imp 5542 83
imp 1537 5543
imp 5544 83
subst 5545 433 192 871 871
mp 5364 5540 5546
intro 5547
mp 5355 871 871
intro 5549
intro 5550
mp 5357 871 5551
intro 5552
dne 5553
mp 5355 5548 5554
intro 5555
mp 5352 871 871
intro 5557
intro 5558
mp 5357 871 5559
intro 5560
dne 5561
mp 5352 5556 5562
intro 5563
= 2621 5
imp 5565 83
all 5566
imp 5567 83
+ 4497 126
= 5569 2060
imp 5570 83
imp 5568 5571
imp 5572 83
subst 5573 433 192 871 871
mp 5358 5564 5574
mp 5348 871 5575
intro 5576
gen 5577
mp 5334 5344 5578
intro 5579
dne 5580
intro 5581
intro 5582
gen 5583
gen 5584
gen 5585
gen 5586
gen 5587
gen 5588
mp 486 5331 5589
intro 5590
* 434 17
+ 5592 126
s 5593
+ 5594 1
= 5595 5593
imp 5596 83
all 5597
imp 5598 83
spec 180 440 871
* 434 5
+ 5601 111
+ 5602 1
= 5603 5593
imp 5604 83
all 5605
imp 5606 83
= 5595 5602
imp 5608 83
all 5609
imp 5610 83
* 2643 111
+ 5612 433
s 5613
+ 5614 1
* 2643 17
+ 5616 126
= 5615 5617
imp 5618 83
all 5619
imp 5620 83
+ 5617 1
= 5622 5
imp 5623 83
all 5624
imp 5625 83
= 5615 5
imp 5627 83
all 5628
imp 5629 83
imp 5626 5630
imp 5621 5631
* 5477 126
+ 5633 728
s 5634
+ 5635 1
= 5636 17
imp 5637 83
all 5638
imp 5639 83
= 5636 5
imp 5641 83
all 5642
imp 5643 83
imp 107 5644
imp 5640 5645
all 5646
s 440
spec 124 5648 871
spec 5647 443 5649
spec 5632 440 5650
+ 5592 434
+ 5652 1
= 5653 5602
imp 5654 83
all 5655
imp 5656 83
= 5595 5652
imp 5658 83
all 5659
imp 5660 83
+ 5612 2643
= 5615 5662
imp 5663 83
all 5664
imp 5665 83
+ 5662 1
= 5667 5
imp 5668 83
all 5669
imp 5670 83
imp 5671 5630
imp 5666 5672
+ 439 431
spec 5647 5674 5649
spec 5673 443 5675
+ 5592 431
+ 5677 1
= 5678 5652
imp 5679 83
all 5680
imp 5681 83
= 5595 5677
imp 5683 83
all 5684
imp 5685 83
+ 5612 434
= 5615 5687
imp 5688 83
all 5689
imp 5690 83
+ 5687 1
= 5692 5
imp 5693 83
all 5694
imp 5695 83
imp 5696 5630
imp 5691 5697
+ 439 344
spec 5647 5699 5649
spec 5698 5674 5700
= 5648 5699
= 5594 1
imp 5703 5630
spec 109 5648 871
spec 5704 5699 5705
= 1 5677
addS 439 111
law 5708
refl 5699
law 5710
subst 5707 5699 5648 5709 5711
mp 5702 5706 5712
mp 5686 5701 5713
+ 5592 1
= 5715 5592
imp 5716 83
all 5717
imp 5718 83
+ 5612 1
= 5720 5612
imp 5721 83
all 5722
imp 5723 83
+ 5612 5
= 5692 5725
imp 5726 83
all 5727
imp 5728 83
imp 5568 5729
imp 5724 5730
+ 5633 1
= 5732 5633
imp 5733 83
all 5734
imp 5735 83
+ 5633 17
+ 5737 1
+ 5633 5
= 5738 5739
imp 5740 83
all 5741
imp 5742 83
imp 107 5743
imp 5736 5744
all 5745
s 2381
* 5747 433
+ 5748 1
= 5749 111
imp 5750 83
all 5751
imp 5752 83
+ 5748 17
+ 5754 1
= 5755 134
imp 5756 83
all 5757
imp 5758 83
imp 107 5759
imp 5753 5760
all 5761
all 5762
spec 143 439 871
spec 5763 439 5764
spec 5746 344 5765
spec 5731 431 5766
spec 91 439 871
mp 5719 5767 5768
mp 438 5769 871
mp 5682 5714 5770
mp 5661 5676 5771
+ 5601 1
= 5773 5602
imp 5774 83
all 5775
imp 5776 83
= 5653 5601
imp 5778 83
all 5779
imp 5780 83
= 5667 5616
imp 5782 83
all 5783
imp 5784 83
+ 5616 1
= 5786 5
imp 5787 83
all 5788
imp 5789 83
imp 5790 5671
imp 5785 5791
+ 5633 5477
+ 5793 1
= 5794 17
imp 5795 83
all 5796
imp 5797 83
= 5794 5
imp 5799 83
all 5800
imp 5801 83
imp 107 5802
imp 5798 5803
all 5804
spec 124 5674 871
spec 5805 442 5806
spec 5792 443 5807
* 434 167
+ 5809 1
= 5810 5601
imp 5811 83
all 5812
imp 5813 83
= 5653 5809
imp 5815 83
all 5816
imp 5817 83
* 2643 344
= 5667 5819
imp 5820 83
all 5821
imp 5822 83
+ 5819 1
= 5824 5
imp 5825 83
all 5826
imp 5827 83
imp 5828 5671
imp 5823 5829
* 431 6
spec 5805 5831 5806
spec 5830 442 5832
= 5674 5831
= 5652 1
imp 5835 5671
spec 109 5674 871
spec 5836 5831 5837
= 1 5809
mulS 431 5
law 5840
refl 5831
law 5842
subst 5839 5831 5674 5841 5843
mp 5834 5838 5844
mp 5818 5833 5845
= 2621 434
imp 5847 83
all 5848
imp 5849 83
= 2644 2643
imp 5851 83
all 5852
imp 5853 83
* 2643 5
= 5824 5855
imp 5856 83
all 5857
imp 5858 83
imp 1537 5859
imp 5854 5860
= 5478 5477
imp 5862 83
all 5863
imp 5864 83
* 5477 17
+ 5866 1
* 5477 5
= 5867 5868
imp 5869 83
all 5870
imp 5871 83
imp 107 5872
imp 5865 5873
all 5874
+ 5747 1
= 5876 111
imp 5877 83
all 5878
imp 5879 83
* 5747 17
+ 5881 1
= 5882 147
imp 5883 83
all 5884
imp 5885 83
imp 107 5886
imp 5880 5887
all 5888
all 5889
spec 156 431 871
spec 5890 431 5891
spec 5875 6 5892
spec 5861 1 5893
spec 91 431 871
mp 5850 5894 5895
mp 185 5896 871
mp 5814 5846 5897
mp 5781 5808 5898
= 443 443
spec 5775 17 871
refl 443
law 5902
mp 5900 5901 5903
intro 5904
mp 5777 5899 5905
mp 5657 5772 5906
mp 5611 5651 5907
= 443 440
= 5602 1
imp 5910 5626
spec 109 443 871
spec 5911 440 5912
= 1 5593
refl 440
law 5915
subst 5914 440 433 871 5916
subst 5910 433 440 5917 871
mp 5909 5913 5918
mp 5607 5908 5919
mp 5599 5600 5920
intro 5921
mp 185 5922 1571
intro 5923
dne 5924
intro 5925
intro 5926
intro 5927
gen 5928
gen 5929
gen 5930
gen 5931
gen 5932
gen 5933
mp 453 5591 5934
intro 5935
imp 226 83
spec 209 1 871
spec 208 5 5938
imp 4014 3859
spec 205 5 871
spec 5940 1 5941
mp 199 5942 871
mp 203 5939 5943
spec 4784 1 4785
subst 226 1 5 871 1086
mp 103 5945 5946
mp 107 871 5947
intro 5948
mp 5937 5944 5949
intro 5950
gen 5951
gen 5952
mp 430 5936 5953
intro 5954
imp 5024 83
imp 473 83
all 5957
imp 5958 83
imp 2237 5959
imp 5960 83
imp 2233 5961
imp 5962 83
imp 5963 83
all 5964
imp 5965 83
spec 5964 5 871
imp 397 5157
imp 473 5087
all 5969
imp 4888 5101
all 5971
all 5972
spec 408 111 871
spec 5973 17 5974
spec 5970 5 5975
spec 5968 1 5976
mp 371 5977 871
mp 404 5967 5978
intro 5979
mp 5966 871 5980
intro 5981
gen 5982
mp 373 871 5983
intro 5984
dne 5985
mp 5956 871 5986
intro 5987
gen 5988
mp 376 4850 5989
intro 5990
dne 5991
mp 421 871 5992
intro 5993
imp 190 2511
+ 2566 1
= 5996 17
imp 5997 83
imp 427 5998
imp 5999 83
imp 6000 83
all 6001
imp 6002 83
imp 341 6003
imp 6004 83
imp 5995 6005
imp 6006 83
spec 419 0 871
mp 5995 871 2563
mp 6004 6009 4948
intro 6010
mp 6007 6008 6011
intro 6012
mp 421 871 6013
intro 6014
mp 191 5994 6015
intro 6016
dne 6017
gen 6018
gen 6019
mp 423 5955 6020
intro 6021
mp 383 871 4988
spec 398 1 871
mp 371 6024 871
intro 6025
intro 6026
mp 401 6023 6027
intro 6028
intro 6029
gen 6030
gen 6031
gen 6032
gen 6033
mp 409 6022 6034
intro 6035
spec 342 1 871
mp 341 6037 871
imp 5018 83
all 6039
imp 6040 83
imp 5030 83
all 6042
imp 6043 83
subst 514 5 192 871 1115
= 7 167
imp 6046 83
all 6047
imp 6048 83
+ 5404 5
= 6050 126
imp 6051 83
all 6052
imp 6053 83
imp 6054 83
imp 6049 6055
imp 6056 83
imp 6057 83
all 6058
spec 361 1 871
spec 360 17 6060
= 7 431
imp 6062 83
all 6063
imp 6064 83
+ 5415 1
= 6066 433
imp 6067 83
imp 6065 6068
imp 6069 83
imp 6070 83
all 6071
imp 6072 83
imp 6073 83
all 6074
imp 6075 83
= 7 434
imp 6077 83
all 6078
imp 6079 83
+ 439 1
= 6081 728
imp 6082 83
imp 6080 6083
imp 6084 83
imp 6085 83
all 6086
imp 6087 83
imp 6088 83
all 6089
imp 6090 83
spec 6089 1 871
= 168 344
imp 6093 83
all 6094
imp 6095 83
imp 6096 6052
imp 6097 83
spec 6071 5 871
mp 6096 871 871
mp 6051 6100 871
intro 6101
mp 6098 6099 6102
intro 6103
mp 6073 6092 6104
intro 6105
mp 6091 871 6106
intro 6107
gen 6108
mp 6053 871 6109
intro 6110
dne 6111
intro 6112
mp 6054 871 871
intro 6114
intro 6115
mp 6056 871 6116
intro 6117
dne 6118
mp 6054 6113 6119
intro 6120
mp 6049 871 871
intro 6122
intro 6123
mp 6056 871 6124
intro 6125
dne 6126
mp 6049 6121 6127
intro 6128
mp 6057 6129 871
mp 6076 871 6130
intro 6131
gen 6132
mp 6059 6061 6133
intro 6134
dne 6135
subst 6044 192 5 6045 6136
mp 6041 871 6137
intro 6138
gen 6139
mp 195 6038 6140
intro 6141
dne 6142
intro 6143
gen 6144
gen 6145
mp 380 6036 6146
intro 6147
= 350 167
imp 6149 83
all 6150
imp 6151 83
imp 6152 83
imp 348 6153
imp 6154 83
imp 6155 83
all 6156
imp 6157 83
imp 360 6158
all 6159
= 6050 0
imp 6161 83
all 6162
imp 6163 83
imp 6164 83
imp 6049 6165
imp 6166 83
imp 6167 83
all 6168
imp 6169 83
ind 360
+ 58 0
= 6172 0
imp 6173 83
all 6174
imp 6175 83
imp 6176 83
imp 222 6177
imp 6178 83
spec 6168 0 871
spec 222 1 871
mp 222 871 6181
* 192 0
+ 6183 0
= 6184 0
spec 6174 0 871
* 6 0
+ 6187 0
= 6188 1
mul0 192
law 6190
add0 6183
law 6192
subst 6189 6183 0 6191 6193
mp 6185 6186 6194
intro 6195
mp 6176 6182 6196
intro 6197
mp 6179 6180 6198
intro 6199
mp 6170 6171 6200
+ 442 5
= 6202 344
imp 6203 83
all 6204
imp 6205 83
imp 6206 83
imp 6065 6207
imp 6208 83
imp 6209 83
all 6210
imp 6211 83
mp 354 871 871
intro 6213
intro 6214
mp 356 871 6215
intro 6216
dne 6217
* 434 1
+ 6219 5
= 6220 431
imp 6221 83
all 6222
imp 6223 83
imp 6224 83
imp 6080 6225
imp 6226 83
imp 6227 83
all 6228
imp 6229 83
= 6 344
imp 6231 83
s 167
+ 6233 1
= 6234 431
imp 6235 83
all 6236
imp 6237 83
+ 442 167
= 6239 344
imp 6240 83
all 6241
imp 6242 83
imp 6243 83
imp 6238 6244
imp 6245 83
spec 6228 6 871
= 168 431
imp 6248 83
all 6249
imp 6250 83
imp 1350 83
s 344
+ 6253 1
= 6254 5
imp 6255 83
all 6256
imp 6257 83
imp 6252 6258
imp 1537 6259
spec 209 6 871
spec 6260 344 6261
mp 6251 6262 871
mp 6232 6263 871
mp 6238 871 6264
+ 349 6
= 6266 167
spec 6241 1 871
+ 439 167
= 6269 1
s 350
+ 439 17
s 6272
= 6273 192
refl 6271
law 6275
subst 6274 350 17 871 6276
addS 349 5
law 6278
subst 6270 6271 167 6277 6279
mp 6267 6268 6280
intro 6281
mp 6243 6265 6282
intro 6283
mp 6246 6247 6284
intro 6285
mp 6230 871 6286
intro 6287
+ 442 0
= 6289 344
imp 6290 83
all 6291
imp 6292 83
imp 6293 83
imp 2091 6294
imp 6295 83
spec 6228 0 871
spec 222 111 871
mp 2091 871 6298
* 344 192
+ 6300 0
= 6301 167
spec 6291 192 871
+ 5831 0
= 6304 1
+ 349 344
= 5674 1
+ 64 1
+ 64 167
= 6308 6309
= 1 431
= 1 167
refl 6
law 6313
subst 6312 6 344 871 6314
refl 344
law 6316
subst 6311 344 6 6315 6317
+ 58 6
refl 6319
law 6320
subst 6310 6 344 6318 6321
subst 6307 6266 167 6280 6322
mulS 344 1
law 6324
add0 6300
law 6326
subst 6305 6300 6306 6325 6327
subst 6305 6306 167 6323 6328
mp 6302 6303 6329
intro 6330
mp 6293 6299 6331
intro 6332
mp 6296 6297 6333
intro 6334
mp 6230 871 6335
intro 6336
mp 6232 6288 6337
intro 6338
dne 6339
mp 6230 871 6340
intro 6341
gen 6342
mp 353 6218 6343
intro 6344
dne 6345
intro 6346
mp 348 871 871
intro 6348
intro 6349
mp 356 871 6350
intro 6351
dne 6352
mp 348 6347 6353
mp 6212 871 6354
intro 6355
gen 6356
mp 359 871 6357
intro 6358
dne 6359
intro 6360
gen 6361
mp 6160 6201 6362
gen 6363
mp 362 6148 6364
intro 6365
spec 197 1 871
mp 191 6367 4946
intro 6368
gen 6369
mp 343 6366 6370
intro 6371
= 643 3922
imp 6373 83
all 6374
imp 6375 83
imp 6376 83
all 6377
imp 6378 83
= 1995 2919
imp 6380 83
all 6381
imp 6382 83
imp 6383 83
all 6384
imp 6385 83
spec 6384 1 871
= 317 315
spec 6374 5 871
+ 126 2626
= 1 6390
refl 315
law 6392
subst 6391 315 317 871 6393
mp 6388 6389 6394
intro 6395
mp 6376 6387 6396
intro 6397
mp 6386 871 6398
intro 6399
gen 6400
mp 320 871 6401
intro 6402
dne 6403
mp 6379 871 6404
intro 6405
gen 6406
mp 323 871 6407
intro 6408
dne 6409
intro 6410
gen 6411
gen 6412
gen 6413
mp 337 6372 6414
intro 6415
= 316 111
imp 6417 83
all 6418
imp 6419 83
+ 111 145
= 316 6421
imp 6422 83
all 6423
imp 6424 83
= 316 145
imp 6426 83
all 6427
imp 6428 83
= 565 4112
imp 6430 83
all 6431
imp 6432 83
= 565 126
imp 6434 83
all 6435
imp 6436 83
imp 6433 6437
imp 4156 6438
= 731 18
imp 6440 83
all 6441
imp 6442 83
= 731 17
imp 6444 83
all 6445
imp 6446 83
imp 6443 6447
imp 4197 6448
all 6449
spec 296 111 871
spec 6450 17 6451
spec 6439 147 6452
= 147 147
spec 6427 5 871
refl 147
law 6456
mp 6454 6455 6457
intro 6458
mp 6429 6453 6459
= 275 298
spec 6423 1 871
= 314 1
= 1 6421
refl 298
law 6465
subst 6464 298 299 871 6466
+ 0 314
= 1 6468
= 6468 1
+ 0 4423
spec 3 4423 871
= 6468 2
* 1 126
= 316 6474
spec 66 111 871
spec 6475 1 6476
refl 299
law 6478
subst 6473 275 4423 6477 6479
subst 6470 6471 4423 6472 6480
subst 6469 299 4423 6481 6479
subst 6463 4423 299 6482 6477
subst 6463 299 298 6467 6483
mp 6461 6462 6484
intro 6485
mp 6425 6460 6486
mp 6420 871 6487
intro 6488
gen 6489
mp 302 871 6490
intro 6491
dne 6492
mp 279 871 6493
intro 6494
gen 6495
mp 305 871 6496
intro 6497
dne 6498
intro 6499
gen 6500
gen 6501
mp 313 6416 6502
intro 6503
= 275 3951
imp 6505 83
all 6506
imp 6507 83
= 316 17
imp 6509 83
all 6510
imp 6511 83
= 316 18
imp 6513 83
all 6514
imp 6515 83
imp 6516 2482
imp 6512 6517
= 565 17
imp 6519 83
all 6520
imp 6521 83
= 565 18
imp 6523 83
all 6524
imp 6525 83
imp 6526 4156
imp 6522 6527
all 6528
spec 291 17 871
spec 6529 1 6530
spec 6518 5 6531
mp 287 6532 871
spec 1352 1 1353
subst 2482 8 13 6534 871
mp 6508 6533 6535
intro 6536
intro 6537
gen 6538
gen 6539
gen 6540
mp 297 6504 6541
intro 6542
= 316 596
imp 6544 83
all 6545
= 565 111
imp 6547 83
all 6548
imp 6549 83
+ 4325 1
= 6551 126
imp 6552 83
all 6553
imp 6554 83
spec 86 126 871
subst 4197 0 17 4984 6556
intro 6557
= 112 0
imp 6559 83
all 6560
imp 6561 83
spec 273 17 871
+ 0 126
= 4055 6564
imp 6565 83
all 6566
imp 6567 83
+ 0 5
= 4530 6569
imp 6570 83
all 6571
imp 6572 83
= 127 0
imp 6574 83
all 6575
imp 6576 83
imp 6573 6577
+ 4125 1
= 6579 18
imp 6580 83
all 6581
imp 6582 83
imp 6583 4710
all 6584
spec 165 17 871
spec 6585 0 6586
spec 6578 111 6587
= 6551 6564
imp 6589 83
all 6590
imp 6591 83
= 4055 4325
imp 6593 83
all 6594
imp 6595 83
+ 433 126
= 4069 6597
imp 6598 83
all 6599
imp 6600 83
+ 6597 1
= 6602 5
imp 6603 83
all 6604
imp 6605 83
imp 6606 4081
imp 6601 6607
+ 0 111
spec 4096 596 4097
spec 6608 6609 6610
= 564 596
= 4054 1
imp 6613 4081
spec 109 564 871
spec 6614 596 6615
= 1 4325
spec 3807 17 3808
refl 596
law 6619
subst 6617 596 564 6618 6620
mp 6612 6616 6621
mp 6596 6611 6622
= 127 6564
imp 6624 83
all 6625
imp 6626 83
= 6602 433
imp 6628 83
all 6629
imp 6630 83
imp 4111 6606
imp 6631 6632
+ 728 433
+ 6634 1
= 6635 17
imp 6636 83
all 6637
imp 6638 83
= 6635 5
imp 6640 83
all 6641
imp 6642 83
imp 107 6643
imp 6639 6644
all 6645
spec 124 596 871
spec 6646 111 6647
spec 6633 6609 6648
mp 6555 6649 871
= 111 6609
imp 2637 4111
spec 109 111 871
spec 6652 6609 6653
= 1 6564
spec 3 111 871
refl 6609
law 6657
subst 6655 6609 111 6656 6658
mp 6651 6654 6659
mp 6627 6650 6660
mp 6592 6623 6661
mp 6568 6588 6662
mp 6562 6563 6663
mp 381 6558 6664
intro 6665
= 2632 126
imp 6667 83
all 6668
imp 6669 83
= 6551 562
imp 6671 83
all 6672
imp 6673 83
= 6602 4481
imp 6675 83
all 6676
imp 6677 83
+ 4481 1
= 6679 5
imp 6680 83
all 6681
imp 6682 83
imp 6683 6606
imp 6678 6684
spec 6646 316 6647
spec 6685 111 6686
= 596 316
= 4325 1
imp 6689 6606
spec 109 596 871
spec 6690 316 6691
= 1 562
refl 316
law 6694
subst 6693 316 596 871 6695
mp 6688 6692 6696
mp 6674 6687 6697
= 4815 126
imp 6699 83
all 6700
imp 6701 83
= 2632 2626
imp 6703 83
all 6704
imp 6705 83
= 6679 2649
imp 6707 83
all 6708
imp 6709 83
+ 2649 1
= 6711 5
imp 6712 83
all 6713
imp 6714 83
imp 6715 6683
imp 6710 6716
+ 3414 1
= 6718 17
imp 6719 83
all 6720
imp 6721 83
= 6718 5
imp 6723 83
all 6724
imp 6725 83
imp 107 6726
imp 6722 6727
all 6728
spec 124 316 871
spec 6729 314 6730
spec 6717 111 6731
= 3468 728
imp 6733 83
all 6734
imp 6735 83
= 6679 729
imp 6737 83
all 6738
imp 6739 83
imp 107 6740
imp 6736 6741
= 3716 2060
imp 6743 83
all 6744
imp 6745 83
+ 3422 1
= 6747 2382
imp 6748 83
all 6749
imp 6750 83
imp 107 6751
imp 6746 6752
all 6753
= 3771 111
imp 6755 83
all 6756
imp 6757 83
+ 3419 1
= 6759 147
imp 6760 83
all 6761
imp 6762 83
imp 107 6763
imp 6758 6764
all 6765
all 6766
spec 156 126 871
spec 6767 126 6768
spec 6754 1 6769
spec 6742 5 6770
spec 91 126 871
mp 4122 6771 6772
mp 203 6773 5943
mp 6706 6732 6774
= 314 111
= 2626 1
imp 6777 6715
spec 109 314 871
spec 6778 111 6779
mp 6776 6780 871
mp 6702 6775 6781
mp 6670 6698 6782
mp 6555 6666 6783
mp 6550 871 6784
intro 6785
= 731 126
imp 6787 83
all 6788
imp 6789 83
spec 6788 1 871
= 3922 4325
+ 1 729
= 6793 3806
= 729 126
imp 6794 6795
+ 1 3422
= 6797 13
= 3422 5
imp 6798 6799
all 6800
spec 46 565 871
spec 6801 111 6802
spec 6796 126 6803
= 730 1
+ 2626 565
+ 2649 729
= 6807 1
* 433 25
* 728 134
= 6810 1
= 6810 731
refl 6809
law 6813
subst 6812 25 5 871 6814
subst 6811 562 4325 871 6815
= 1 6810
* 728 112
+ 2649 731
= 6818 6819
* 2060 8
+ 2382 2384
= 6821 6822
all 6823
spec 74 433 871
spec 6824 17 6825
spec 6820 1 6826
subst 6817 6809 6806 6827 6814
subst 6808 6809 4325 6816 6828
= 730 6793
= 1 2649
refl 2626
law 6832
subst 6831 2626 126 871 6833
refl 3922
law 6835
subst 6830 126 2626 6834 6836
subst 6805 6806 4325 6829 6837
mp 6792 6804 6838
mp 6547 6791 6839
intro 6840
mp 6790 871 6841
intro 6842
gen 6843
mp 106 871 6844
intro 6845
dne 6846
mp 6550 871 6847
intro 6848
mp 199 6786 6849
intro 6850
dne 6851
mp 6550 871 6852
intro 6853
gen 6854
mp 6546 871 6855
intro 6856
dne 6857
mp 6512 871 6858
intro 6859
gen 6860
mp 278 871 6861
intro 6862
dne 6863
intro 6864
intro 6865
gen 6866
gen 6867
gen 6868
mp 292 6543 6869
intro 6870
spec 213 1 871
spec 212 0 6872
mp 272 6873 871
mp 96 6874 4725
intro 6875
gen 6876
mp 274 6871 6877
intro 6878
spec 1709 1 871
subst 514 5 254 871 1115
= 1460 1
= 1463 1
+ 1 55
= 1466 8
spec 56 1 871
refl 6884
law 6887
subst 6885 55 1 6886 6888
+ 1 1296
= 1463 6890
refl 1336
law 6892
subst 6891 55 1 6886 6893
subst 6883 6884 254 6889 6894
spec 1337 1 1343
subst 6882 1336 254 6895 6896
= 843 64
subst 6898 224 1249 1395 1654
subst 1574 1335 254 6897 6899
subst 1574 254 5 6881 6900
mp 259 6880 6901
intro 6902
mp 1711 871 6903
intro 6904
gen 6905
mp 257 871 6906
intro 6907
dne 6908
intro 6909
mp 263 871 6910
spec 1110 1 871
subst 1652 236 5 871 1654
subst 475 236 254 6900 6913
mp 255 6912 6914
intro 6915
mp 1112 871 6916
intro 6917
gen 6918
mp 261 871 6919
intro 6920
dne 6921
intro 6922
mp 264 6911 6923
intro 6924
gen 6925
mp 268 6879 6926
intro 6927
= 8 51
imp 6929 83
all 6930
imp 6931 83
spec 212 51 6872
spec 216 1 871
spec 215 51 6934
mp 245 871 871
intro 6936
intro 6937
mp 247 871 6938
intro 6939
dne 6940
spec 222 51 871
mp 231 6941 6942
mp 235 871 871
intro 6944
intro 6945
mp 243 6943 6946
intro 6947
dne 6948
mp 235 6935 6949
mp 6932 6933 6950
mp 341 6951 4730
intro 6952
intro 6953
gen 6954
gen 6955
mp 253 6928 6956
intro 6957
gen 4972
mp 223 6958 6959
intro 6960
+ 1355 1
= 6962 1351
imp 6963 83
all 6964
imp 6965 83
= 4530 18
imp 6967 83
all 6968
imp 6969 83
imp 6970 4044
all 6971
spec 165 5 871
spec 6972 1 6973
spec 163 51 6974
= 168 1351
imp 6976 83
all 6977
imp 6978 83
= 6962 167
imp 6980 83
all 6981
imp 6982 83
+ 111 51
+ 6984 1
= 6985 344
imp 6986 83
all 6987
imp 6988 83
= 6985 5
imp 6990 83
all 6991
imp 6992 83
imp 1537 6993
imp 6989 6994
+ 126 51
+ 6996 1
= 6997 17
imp 6998 83
all 6999
imp 7000 83
= 6997 5
imp 7002 83
all 7003
imp 7004 83
imp 107 7005
imp 7001 7006
all 7007
spec 124 1351 871
spec 7008 6 7009
spec 6995 1457 7010
= 1351 6
imp 1357 6993
spec 109 1351 871
spec 7013 6 7014
subst 6312 6 1250 1374 6314
subst 1357 1250 6 7016 1354
mp 7012 7015 7017
mp 6983 7011 7018
= 7 1351
imp 7020 83
all 7021
imp 7022 83
imp 185 1537
imp 5384 7024
spec 3899 192 3900
spec 7025 1457 7026
mp 172 7027 871
= 192 1457
= 6 1
imp 7030 185
spec 109 192 871
spec 7031 1457 7032
= 1 1351
spec 15 1 871
spec 14 51 7035
refl 1457
law 7037
subst 7034 1457 218 7036 7038
= 1351 1
s 2576
= 1359 192
add0 1
law 7043
refl 7041
law 7045
subst 7042 2576 1 7044 7046
addS 1 0
law 7048
subst 7040 7041 192 7047 7049
subst 7034 1457 192 7050 7038
subst 7030 1457 218 7036 7051
subst 7030 218 1457 7039 7052
mp 7029 7033 7053
mp 7023 7028 7054
mp 6979 7019 7055
mp 6966 6975 7056
intro 7057
gen 7058
gen 7059
mp 217 6961 7060
intro 7061
spec 3899 1 3900
spec 3953 5 7063
imp 476 1537
imp 120 7065
spec 209 5 871
spec 7066 1 7067
mp 107 7068 871
mp 186 7069 871
mp 185 7064 7070
mp 203 7071 871
mp 3978 3979 7072
intro 7073
dne 7074
intro 7075
intro 7076
gen 7077
gen 7078
mp 214 7062 7079
intro 7080
mp 191 6367 871
= 432 111
imp 7083 83
all 7084
imp 7085 83
spec 7084 1 871
+ 431 5
= 7088 1
= 1 132
refl 134
law 7091
subst 7090 134 17 871 7092
subst 487 17 134 7093 4983
= 7088 127
+ 51 3513
+ 111 192
+ 126 6
= 1 7098
= 7098 1
+ 111 218
+ 126 1250
= 7102 1
+ 51 112
+ 51 4112
= 7105 218
spec 3807 1 3808
refl 7104
law 7108
subst 7106 112 3513 7107 7109
+ 126 218
+ 51 127
= 7111 7112
+ 433 8
+ 5 3456
= 7114 7115
all 7116
spec 34 111 871
spec 7117 51 7118
spec 7113 1 7119
subst 7103 7104 7096 7110 7120
= 7098 127
refl 7097
law 7123
subst 7122 192 218 7052 7124
subst 7100 7101 7096 7121 7125
subst 7099 7097 7096 7126 7124
+ 51 111
+ 7128 1
+ 51 126
+ 7130 5
= 7131 1
+ 7130 1
= 7133 7112
spec 1281 111 1282
spec 7134 1 7135
subst 7132 7104 7096 7110 7136
= 7088 13
= 431 1
spec 3807 51 3808
= 1 6996
= 6996 1
s 3306
s 4366
= 7144 192
refl 7143
law 7146
subst 7145 3306 111 3308 7147
addS 111 0
law 7149
subst 7142 7143 344 7148 7150
refl 6984
law 7152
subst 7141 6984 344 7151 7153
subst 7139 6984 7128 7140 7154
refl 454
law 7156
subst 7138 344 7128 7155 7157
subst 7089 7129 7096 7137 7158
subst 7089 7096 7097 7127 7159
subst 7095 192 5 6045 7160
subst 7089 134 17 7094 7161
mp 1954 7087 7162
intro 7163
mp 7086 871 7164
intro 7165
gen 7166
mp 195 7082 7167
intro 7168
dne 7169
mp 1957 871 7170
intro 7171
= 111 112
subst 7173 0 1 4238 4244
subst 4230 25 5 871 7174
mp 37 871 7175
intro 7176
dne 7177
mp 1957 871 7178
intro 7179
mp 191 7172 7180
intro 7181
dne 7182
mp 1957 871 7183
intro 7184
gen 7185
mp 106 871 7186
intro 7187
dne 7188
intro 7189
intro 7190
gen 7191
gen 7192
mp 210 7081 7193
intro 7194
imp 185 83
= 8 167
imp 7197 83
all 7198
imp 7199 83
imp 7196 7200
all 7201
imp 205 7202
all 7203
imp 96 83
imp 7205 272
all 7206
ind 205
mp 96 871 4725
intro 7209
dne 7210
intro 7211
gen 7212
mp 7207 7208 7213
= 25 344
imp 7215 83
all 7216
imp 7217 83
= 8 431
imp 7219 83
all 7220
imp 7221 83
spec 174 1 871
spec 173 17 7223
imp 3890 83
imp 7225 5393
spec 7226 1 871
imp 3890 5352
spec 174 17 871
spec 7228 1 7229
mp 120 7230 871
subst 2095 192 5 6045 7231
mp 1957 871 7232
intro 7233
mp 4014 7227 7234
mp 3859 7224 7235
subst 7222 192 5 6045 7236
mp 7218 871 7237
intro 7238
gen 7239
mp 195 7082 7240
intro 7241
dne 7242
mp 7200 871 7243
intro 7244
= 8 344
imp 7246 83
all 7247
imp 7248 83
spec 96 6 871
subst 7249 0 1 4238 7250
mp 7200 871 7251
intro 7252
mp 191 7245 7253
intro 7254
dne 7255
intro 7256
gen 7257
intro 7258
gen 7259
mp 7204 7214 7260
mp 206 7195 7261
intro 7262
= 192 0
imp 7264 83
= 6 192
imp 7266 83
all 7267
imp 7268 83
imp 7265 7269
imp 197 7270
all 7271
imp 2511 83
= 0 192
imp 7274 83
all 7275
imp 7276 83
imp 7273 7277
ind 197
mp 2511 871 2562
intro 7280
dne 7281
intro 7282
mp 7278 7279 7283
= 192 192
spec 7267 1 871
refl 192
law 7287
mp 7285 7286 7288
intro 7289
intro 7290
intro 7291
gen 7292
mp 7272 7284 7293
mp 198 7263 7294
intro 7295
mp 185 7064 871
spec 109 1 871
spec 108 5 7298
mp 226 7299 3277
mp 203 7297 7300
mp 3978 3979 7301
intro 7302
intro 7303
gen 7304
gen 7305
mp 189 7296 7306
intro 7307
nz 1
law 7309
+ 5 192
= 7311 1358
+ 1 6
= 7313 2576
= 6 0
imp 7314 7315
+ 1 167
= 7317 13
= 167 5
imp 7318 7319
all 7320
spec 46 192 871
spec 7321 0 7322
spec 7316 5 7323
+ 17 6
= 7325 1
+ 167 5
= 7327 1
subst 7328 5 1358 4337 871
+ 51 13
= 1 7327
+ 1252 5
= 7332 1
+ 51 18
= 7334 218
refl 1279
law 7336
subst 7335 8 13 6534 7337
spec 1277 1 1283
subst 7333 1279 7330 7338 7339
= 7327 13
refl 7
law 7342
subst 7341 6 1250 1374 7343
subst 7328 1278 7330 7340 7344
subst 7331 7 7330 7345 7343
+ 5 218
+ 17 1250
= 7348 1
spec 1265 1 1271
subst 7349 1279 7330 7338 7350
= 7325 25
refl 7311
law 7353
subst 7352 192 218 7052 7354
subst 7326 7347 7330 7351 7355
subst 7326 7330 7 7346 7356
subst 7326 7 1358 7329 7357
mp 7312 7324 7358
mp 7264 7310 7359
mp 83 871 7360
intro 7361
gen 7362
mp 178 871 7363
intro 7364
dne 7365
intro 7366
gen 7367
mp 181 7308 7368
intro 7369
spec 5382 1 871
+ 344 5
= 7372 192
subst 514 5 25 4216 1115
= 7372 1
+ 51 42
s 25
s 134
= 1 7378
= 7378 1
+ 42 51
+ 623 51
= 7382 1
+ 1 1252
= 7347 1279
spec 34 1 871
spec 33 51 7386
spec 7385 17 7387
+ 1 1355
+ 5 6984
= 7390 8
spec 3514 51 3515
refl 7389
law 7393
subst 7391 1355 1252 7392 7394
= 3980 1267
spec 23 1 871
spec 22 17 7397
spec 7396 51 7398
subst 7383 7389 7384 7395 7399
subst 7383 7384 7376 7388 7400
s 42
= 1 7382
+ 42 0
s 7404
+ 623 0
s 7406
= 7407 192
add0 42
law 7409
refl 7405
law 7411
subst 7408 7404 42 7410 7412
addS 42 0
law 7414
subst 7383 7405 7402 7413 7415
refl 7381
law 7417
subst 7403 7381 7402 7416 7418
= 7378 192
refl 7377
law 7421
subst 7420 25 42 3516 7422
subst 7380 7402 7381 7419 7423
subst 7380 7381 7376 7401 7424
subst 7379 7377 7376 7425 7422
+ 7128 5
= 7427 1
+ 51 134
= 7429 218
refl 1264
law 7431
subst 7430 25 42 3516 7432
= 7129 7104
spec 1281 17 1282
spec 7434 1 7435
subst 7428 1264 7376 7433 7436
= 7372 13
= 344 1
= 1 6984
= 6984 1
= 7143 192
refl 1361
law 7443
subst 7442 1360 17 3297 7444
addS 17 0
law 7446
subst 7441 1361 167 7445 7447
refl 1355
law 7449
subst 7440 1355 167 7448 7450
subst 7439 1355 1252 7392 7451
refl 168
law 7453
subst 7438 167 1252 7452 7454
subst 7375 1276 7376 7437 7455
subst 7375 7376 7377 7426 7456
subst 7373 25 5 7374 7457
mp 169 7371 7458
intro 7459
mp 5384 871 7460
intro 7461
gen 7462
mp 106 871 7463
intro 7464
dne 7465
intro 7466
gen 7467
gen 7468
mp 175 7370 7469
intro 7470
spec 129 1 871
+ 112 5
= 7473 18
= 4530 112
= 4112 111
imp 7475 7476
= 4124 8
= 4123 5
imp 7478 7479
all 7480
spec 40 112 871
spec 7481 17 7482
spec 7477 5 7483
+ 4112 17
= 7485 1
+ 1 623
+ 132 5
= 1 7488
= 7488 1
+ 561 5
= 7491 1
+ 5 3513
spec 1269 1 1270
spec 32 111 7494
+ 17 4112
= 7496 25
refl 1267
law 7498
subst 7497 112 3513 7107 7499
+ 17 127
= 3989 7501
spec 1423 111 1424
spec 7502 1 7503
subst 7492 1267 7493 7500 7504
subst 7492 7493 7487 7495 7505
= 7488 13
refl 158
law 7508
subst 7507 134 623 3809 7509
subst 7490 3980 7487 7506 7510
subst 7489 158 7487 7511 7509
+ 3513 5
+ 3864 17
= 7514 1
+ 1 134
+ 5 132
= 7517 8
refl 7516
law 7519
subst 7518 134 623 3809 7520
+ 3864 1
= 7522 4513
spec 22 111 7397
spec 7523 5 7524
subst 7515 7516 7487 7521 7525
= 7485 42
refl 7473
law 7528
subst 7527 112 3513 7107 7529
subst 7486 7513 7487 7526 7530
subst 7486 7487 158 7512 7531
subst 7486 158 18 871 7532
mp 7474 7484 7533
mp 113 7472 7534
intro 7535
mp 131 871 7536
intro 7537
gen 7538
mp 161 871 7539
intro 7540
dne 7541
intro 7542
gen 7543
gen 7544
gen 7545
mp 166 7471 7546
intro 7547
* 433 111
+ 7549 1
= 7550 145
imp 7551 83
all 7552
imp 7553 83
* 728 126
+ 7555 1
= 7556 7549
imp 7557 83
all 7558
imp 7559 83
* 5 111
+ 7561 316
+ 7549 7562
= 7563 145
spec 7558 7562 871
* 17 126
+ 7566 64
+ 7555 7567
= 7568 4423
= 1 4137
refl 4125
law 7571
subst 7570 4125 126 871 7572
subst 1039 126 4125 7573 5512
* 4137 5
+ 7566 7575
+ 7555 7576
* 4137 1
= 7577 7578
= 1 4112
refl 112
law 7581
subst 7580 112 17 871 7582
subst 487 17 112 7583 4983
= 7577 1
* 111 433
+ 7561 7586
+ 4497 7587
+ 64 7588
* 4125 112
* 4137 4112
= 1 7591
= 7591 1
* 3871 3513
+ 17 728
* 7595 3864
= 7596 1
+ 64 7561
+ 4497 7586
+ 7598 7599
* 5 17
+ 7601 7566
* 126 728
+ 4503 7603
+ 7602 7604
= 7605 1
+ 7561 7599
+ 64 7607
+ 7566 7604
+ 7601 7609
+ 7601 1
= 7610 7611
+ 7566 4508
+ 7566 1
+ 4503 7614
= 7613 7615
+ 7586 8
+ 7586 1
+ 5 7618
= 7617 7619
all 7620
spec 34 7561 871
spec 7621 4497 7622
spec 7616 7586 7623
refl 7608
law 7625
subst 7612 7607 7588 7624 7626
+ 7602 1
+ 7601 7614
= 7628 7629
* 17 111
+ 7631 5
+ 7632 1
+ 7631 8
= 7633 7634
all 7635
spec 23 64 871
spec 7636 7561 7637
spec 7630 7599 7638
subst 7606 7608 7589 7627 7639
* 5 3513
* 433 3513
+ 7641 7642
* 17 3864
* 728 3864
+ 7644 7645
= 7646 1
+ 7598 7642
+ 7602 7645
= 7649 7628
= 7645 1
+ 565 7549
+ 729 7555
= 7653 1
+ 4497 7549
+ 4503 7555
= 7656 4508
spec 4540 111 4541
refl 7655
law 7659
subst 7657 7549 7586 7658 7660
+ 1 7555
= 7653 7662
refl 7652
law 7664
subst 7663 565 4497 4542 7665
subst 7654 7655 7599 7661 7666
* 728 8
+ 729 731
= 7668 7669
spec 6824 1 6825
spec 7670 111 7671
subst 7651 7652 7599 7667 7672
refl 7648
law 7674
subst 7650 7642 7599 7673 7675
+ 1 7645
= 7646 7677
= 7644 1
+ 59 7561
+ 69 7566
+ 1 7566
= 7681 7682
= 70 1479
spec 66 5 871
spec 7684 1 7685
refl 7680
law 7687
subst 7683 59 64 7686 7688
* 111 8
+ 147 275
= 7690 7691
all 7692
spec 74 5 871
spec 7693 1 7694
spec 72 111 7695
subst 7679 7680 7598 7689 7696
refl 7643
law 7698
subst 7678 7641 7598 7697 7699
subst 7647 7648 7600 7676 7700
* 7595 1
+ 70 731
= 7702 7703
* 134 1
+ 275 59
= 7705 7706
all 7707
spec 80 5 871
spec 7708 433 7709
spec 7704 3513 7710
subst 7597 7643 7600 7701 7711
subst 7597 7600 7589 7640 7712
* 3871 112
* 7595 4112
= 7715 7702
refl 7714
law 7717
subst 7716 112 3513 7107 7718
* 1 4112
= 7591 7720
spec 3586 5 3587
refl 7590
law 7723
subst 7721 4125 3871 7722 7724
subst 7593 7714 7594 7719 7725
subst 7593 7594 7589 7713 7726
subst 7592 7590 7589 7727 7724
+ 4497 7561
+ 64 7729
+ 7586 7730
+ 4503 7566
+ 7601 7732
+ 7603 7733
= 7734 1
+ 7586 7729
+ 64 7736
+ 7603 7732
+ 7601 7738
= 7739 7611
= 7738 1
+ 7586 7561
+ 4497 7742
+ 7603 7566
+ 4503 7744
= 7745 4508
+ 7603 1
+ 1 7603
= 7747 7748
spec 15 7586 871
spec 7749 7561 7750
refl 7743
law 7752
subst 7746 7742 7587 7751 7753
+ 7603 4508
+ 4503 7747
= 7755 7756
* 433 2060
+ 7758 8
+ 7758 1
+ 5 7760
= 7759 7761
all 7762
spec 34 7586 871
spec 7763 4497 7764
spec 7757 7561 7765
subst 7741 7743 7588 7754 7766
refl 7737
law 7768
subst 7740 7736 7588 7767 7769
+ 7603 7611
+ 7601 7747
= 7771 7772
spec 7763 64 7764
spec 7773 7729 7774
subst 7735 7737 7589 7770 7775
* 4125 1
+ 7561 7777
+ 7586 7778
+ 7603 7576
= 7780 7747
= 7576 1
+ 64 4497
+ 7561 7783
+ 7601 4503
+ 7566 7785
= 7786 1
+ 7561 4497
+ 64 7788
+ 7566 4503
+ 7601 7790
= 7791 7611
= 7614 7682
spec 15 7561 871
spec 7793 4497 7794
refl 7789
law 7796
subst 7792 7788 7729 7795 7797
+ 7566 7611
= 7799 7629
spec 7621 64 7622
spec 7800 4497 7801
subst 7787 7789 7730 7798 7802
= 7576 7614
= 7575 1
* 3871 1
* 7595 5
= 7807 1
+ 59 565
+ 69 729
= 7810 1
+ 64 565
+ 7601 729
= 7813 7611
refl 7812
law 7815
subst 7814 565 4497 4542 7816
= 7810 6793
refl 7809
law 7819
subst 7818 59 64 7686 7820
subst 7811 7812 7783 7817 7821
spec 7704 1 7710
subst 7808 7809 7783 7822 7823
= 7575 64
refl 7777
law 7826
subst 7825 4125 3871 7722 7827
subst 7805 7806 7783 7824 7828
refl 7778
law 7830
subst 7804 7777 7783 7829 7831
subst 7782 7784 7730 7803 7832
refl 7779
law 7834
subst 7781 7778 7730 7833 7835
+ 1 7576
= 7577 7837
+ 7549 7778
refl 7839
law 7840
subst 7838 7549 7586 7658 7841
subst 7585 7779 7731 7836 7842
subst 7585 7731 7589 7776 7843
subst 7585 7589 7590 7728 7844
subst 7579 112 17 7584 7845
subst 7569 4125 126 7574 7846
mp 7564 7565 7847
intro 7848
mp 7560 871 7849
intro 7850
gen 7851
mp 115 871 7852
intro 7853
dne 7854
mp 7554 871 7855
intro 7856
gen 7857
mp 130 871 7858
intro 7859
dne 7860
intro 7861
intro 7862
gen 7863
gen 7864
gen 7865
gen 7866
mp 157 7548 7867
intro 7868
+ 433 111
+ 7870 1
= 7871 132
imp 7872 83
all 7873
imp 7874 83
+ 728 126
+ 7876 1
= 7877 7870
imp 7878 83
all 7879
imp 7880 83
+ 7870 8
= 7882 132
spec 7879 8 871
+ 7876 18
= 7885 3513
= 7885 4138
= 7885 1
+ 5 4461
+ 1 7889
+ 4125 112
+ 4137 4112
= 1 7892
= 7892 1
+ 3871 3513
+ 7595 3864
= 7896 1
+ 1 4461
+ 5 7898
spec 32 4461 7494
+ 433 3513
+ 5 7901
+ 728 3864
+ 17 7903
= 7904 25
= 7903 1
+ 1 7870
+ 5 7876
= 7908 8
spec 3586 111 3587
refl 7907
law 7911
subst 7909 7870 4461 7910 7912
+ 2060 8
+ 5 3716
= 7914 7915
all 7916
spec 34 433 871
spec 7917 1 7918
spec 3470 111 7919
subst 7906 7907 7898 7913 7920
refl 7902
law 7922
subst 7905 7901 7898 7921 7923
+ 7595 1
+ 17 3468
= 7925 7926
spec 1423 433 1424
spec 7927 3513 7928
subst 7897 7902 7899 7924 7929
subst 7897 7899 7890 7900 7930
+ 3871 112
+ 7595 4112
= 7933 7925
refl 7932
law 7935
subst 7934 112 3513 7107 7936
+ 1 4112
= 7892 7938
refl 7891
law 7940
subst 7939 4125 3871 7722 7941
subst 7894 7932 7895 7937 7942
subst 7894 7895 7890 7931 7943
subst 7893 7891 7890 7944 7941
+ 4461 13
+ 4471 3951
= 7947 1
+ 1 3871
+ 111 7949
+ 5 7595
+ 126 7951
= 7952 1
+ 111 3871
+ 1 7954
+ 126 7595
+ 5 7956
= 7957 8
+ 126 25
= 7959 7501
spec 7117 5 7118
spec 7960 433 7961
refl 7955
law 7963
subst 7958 7954 7889 7962 7964
spec 7117 1 7118
spec 4514 3871 7966
subst 7953 7955 7890 7965 7967
+ 433 13
+ 111 7969
+ 728 3951
+ 126 7971
= 7972 127
= 7971 1
+ 1 4125
+ 5 4137
= 7976 8
refl 7975
law 7978
subst 7977 4125 3871 7722 7979
spec 3470 5 7919
subst 7974 7975 7949 7980 7981
refl 7970
law 7983
subst 7973 7969 7949 7982 7984
+ 4471 1
+ 126 3468
= 7986 7987
= 6579 7114
all 7989
spec 23 111 871
spec 7990 433 7991
spec 7988 13 7992
subst 7948 7970 7950 7985 7993
subst 7948 7950 7890 7968 7994
+ 4461 8
+ 4471 18
= 7997 7986
refl 7996
law 7999
subst 7998 8 13 6534 8000
+ 1 18
= 7885 8002
refl 7882
law 8004
subst 8003 7870 4461 7910 8005
subst 7888 7996 7946 8001 8006
subst 7888 7946 7890 7995 8007
subst 7888 7890 7891 7945 8008
subst 7887 112 17 7584 8009
subst 7886 4125 126 7574 8010
mp 7883 7884 8011
intro 8012
mp 7881 871 8013
intro 8014
gen 8015
mp 115 871 8016
intro 8017
dne 8018
mp 7875 871 8019
intro 8020
gen 8021
mp 130 871 8022
intro 8023
dne 8024
intro 8025
intro 8026
gen 8027
gen 8028
gen 8029
gen 8030
mp 144 7869 8031
intro 8032
= 4512 17
spec 4812 8 871
+ 433 18
= 8036 1
= 8036 13
= 1 4123
refl 4112
law 8040
subst 8039 4112 111 871 8041
refl 111
law 8043
subst 1011 111 4112 8042 8044
+ 1 3864
+ 4123 5
= 1 8047
= 8047 1
+ 4001 5
= 8050 1
+ 5 3806
spec 32 126 7494
+ 17 4125
= 8054 25
spec 3458 1 3459
refl 4513
law 8057
subst 8055 127 3806 8056 8058
+ 17 3456
= 4002 8060
spec 1423 126 1424
spec 8061 1 8062
subst 8051 4513 8052 8059 8063
subst 8051 8052 8046 8053 8064
= 8047 13
spec 3458 5 3459
refl 4530
law 8068
subst 8066 4112 3864 8067 8069
subst 8049 7522 8046 8065 8070
subst 8048 4530 8046 8071 8069
+ 126 13
+ 433 3951
= 8074 1
+ 5 4123
= 8076 8
refl 7938
law 8078
subst 8077 4112 3864 8067 8079
spec 3471 1 3472
spec 7116 5 8081
subst 8075 7938 8046 8080 8082
= 8036 3456
refl 4512
law 8085
subst 8084 8 13 6534 8086
subst 8037 8073 8046 8083 8087
subst 8037 8046 4530 8072 8088
subst 8038 4112 111 8045 8089
subst 8037 112 17 7584 8090
mp 8034 8035 8091
intro 8092
mp 4814 871 8093
intro 8094
gen 8095
mp 115 871 8096
intro 8097
dne 8098
mp 4044 871 8099
intro 8100
gen 8101
mp 115 871 8102
intro 8103
dne 8104
intro 8105
intro 8106
gen 8107
gen 8108
gen 8109
mp 125 8033 8110
intro 8111
= 1358 1
spec 105 0 871
= 1360 1
subst 8115 5 1 871 1364
mp 8113 8114 8116
intro 8117
intro 8118
gen 8119
gen 8120
mp 110 8112 8121
intro 8122
= 1457 192
spec 99 51 871
= 1 6
subst 8126 192 218 7052 7288
subst 7040 218 192 8127 7036
mp 8124 8125 8128
intro 8129
gen 8130
mp 102 8123 8131
intro 8132
spec 94 1 871
mp 3 8134 5184
intro 8135
gen 8136
mp 97 8133 8137
intro 8138
= 2576 1
spec 89 0 871
mp 8140 8141 7044
intro 8142
gen 8143
mp 92 8139 8144
intro 8145
* 1 0
= 8147 0
spec 84 0 871
mul0 1
law 8150
mp 8148 8149 8151
intro 8152
gen 8153
mp 87 8146 8154
intro 8155
* 596 5
= 8157 1
* 1 18
* 5 596
= 8160 1
+ 1479 64
+ 7561 7601
= 8163 1
+ 70 64
+ 147 7601
= 8166 4688
spec 66 1 871
spec 65 5 8168
refl 8165
law 8170
subst 8167 64 59 8169 8171
+ 1 7601
= 8163 8173
spec 65 17 8168
refl 8162
law 8176
subst 8174 1479 70 8175 8177
subst 8164 8165 77 8172 8178
* 5 112
+ 7561 59
= 8180 8181
spec 74 1 871
spec 73 17 8183
spec 8182 5 8184
subst 8161 8162 77 8179 8185
* 596 1
* 1 596
= 8187 8188
spec 66 18 871
spec 8189 1 8190
subst 8158 8159 77 8186 8191
gen 8192
gen 8193
gen 8194
mp 81 8156 8195
intro 8196
* 17 7311
* 17 192
+ 69 8199
= 8198 8200
imp 72 8201
all 8202
* 5 2576
+ 59 2566
= 8204 8205
ind 72
* 17 1358
= 8208 1
= 69 1
+ 59 0
+ 69 0
= 8212 367
= 1 2570
refl 2566
law 8215
subst 8214 2566 0 2579 8216
refl 8211
law 8218
subst 8213 0 2566 8217 8219
= 1 8212
add0 59
law 8222
subst 8221 8211 59 8223 8219
subst 8210 8211 8205 8220 8224
= 8208 70
refl 8204
law 8227
subst 8226 2576 1 7044 8228
subst 8209 59 8205 8225 8229
mp 8206 8207 8230
* 111 7325
= 8232 1
* 17 9
s 18
* 111 8235
= 8236 1
+ 68 17
* 111 18
+ 8239 111
= 8240 1
+ 71 17
+ 392 147
+ 8243 111
= 8244 1
+ 70 17
+ 69 8246
+ 147 111
+ 392 8248
= 8249 393
* 111 6
= 1 8251
mulS 17 1
law 8253
refl 8199
law 8255
subst 8252 8199 8246 8254 8256
refl 8247
law 8258
subst 8250 8246 8199 8257 8259
+ 8243 1
+ 392 4688
= 8261 8262
+ 5230 1
+ 459 8
= 8264 8265
all 8266
spec 23 69 871
spec 8267 70 8268
spec 8263 17 8269
subst 8245 8247 8200 8260 8270
= 8240 3513
refl 8238
law 8273
subst 8272 68 71 871 8274
subst 8241 8242 8200 8271 8275
mulS 17 8
law 8277
subst 8237 8238 8200 8276 8278
= 8232 275
addS 5 1
law 8281
refl 8198
law 8283
subst 8280 7311 9 8282 8284
subst 8233 8234 8200 8279 8285
intro 8286
gen 8287
mp 8203 8231 8288
gen 8289
gen 8290
mp 75 8197 8291
intro 8292
* 5 192
* 192 5
= 8294 8295
imp 65 8296
all 8297
= 8147 48
ind 65
= 2566 1
= 1 675
refl 48
law 8303
subst 8302 48 0 3299 8304
subst 8301 0 48 8305 8151
mp 8299 8300 8306
* 17 6
= 8308 1
+ 59 5
+ 69 17
= 8311 1
+ 64 5
* 6 17
= 1 8314
spec 62 1 871
spec 61 5 8316
refl 8295
law 8318
subst 8315 8295 8313 8317 8319
= 8311 42
refl 8310
law 8322
subst 8321 59 64 871 8323
subst 8312 8313 8295 8320 8324
mulS 5 1
law 8326
subst 8309 8310 8295 8325 8327
intro 8328
gen 8329
mp 8298 8307 8330
gen 8331
mp 67 8293 8332
intro 8333
* 6 192
+ 8294 192
= 8335 8336
imp 61 8337
all 8338
+ 8147 0
= 6183 8340
ind 61
= 6187 1
= 1 2567
add0 8147
law 8345
refl 8340
law 8347
subst 8344 8340 8147 8346 8348
= 1 2566
refl 8147
law 8351
subst 8350 8147 0 8151 8352
subst 1776 8147 8340 8349 8353
subst 8343 0 8340 8354 6191
mp 8341 8342 8355
* 167 6
= 8357 1
+ 5401 167
= 8359 1
+ 60 6
+ 69 5
+ 8362 167
= 8363 1
+ 60 5
s 8365
+ 8362 17
s 8367
= 8368 1
+ 8310 1
s 8370
+ 8311 5
s 8372
= 8373 1
+ 8310 192
+ 8311 6
= 8376 7313
= 1 8308
refl 8294
law 8379
subst 8378 8294 8310 8327 8380
refl 8375
law 8382
subst 8377 8310 8294 8381 8383
= 1 8376
addS 8310 1
law 8386
subst 8385 8375 8371 8387 8383
subst 8374 8375 8336 8384 8388
= 8368 192
+ 8362 1
+ 367 5
= 8391 8392
+ 5182 1
+ 393 5
= 8394 8395
all 8396
spec 29 59 871
spec 8397 1 8398
spec 8393 5 8399
refl 8366
law 8401
subst 8390 8365 8370 8400 8402
subst 8369 8371 8336 8389 8403
addS 60 5
law 8405
subst 8364 8366 8336 8404 8406
= 8359 7317
subst 8408 58 60 871 6321
subst 8360 8361 8336 8407 8409
mulS 6 1
law 8411
subst 8358 6319 8336 8410 8412
intro 8413
gen 8414
mp 8339 8356 8415
gen 8416
mp 63 8334 8417
intro 8418
* 51 192
= 8420 192
imp 56 8421
all 8422
* 51 0
= 8424 0
ind 56
mul0 51
law 8427
mp 8425 8426 8428
* 51 6
= 8430 1
+ 55 51
+ 1296 51
= 8433 1
+ 55 0
s 8435
+ 1296 0
s 8437
= 8438 1
s 55
s 1296
= 8441 192
refl 8440
law 8443
subst 8442 55 1 871 8444
= 8438 192
add0 55
law 8447
refl 8436
law 8449
subst 8446 8435 55 8448 8450
subst 8439 8440 192 8445 8451
addS 55 0
law 8453
subst 8434 8436 192 8452 8454
mulS 51 1
law 8456
subst 8431 8432 192 8455 8457
intro 8458
gen 8459
mp 8423 8429 8460
mp 57 8419 8461
intro 8462
= 4780 1
+ 8147 1
+ 2566 5
= 8466 1
= 8466 13
refl 8465
law 8469
subst 8468 8147 0 8151 8470
subst 8467 2 1 5184 8471
mulS 1 0
law 8473
subst 8464 8465 1 8472 8474
gen 8475
mp 54 8463 8476
intro 8477
* 0 192
= 8479 0
imp 49 8480
all 8481
* 0 0
= 8483 0
ind 49
mul0 0
law 8486
mp 8484 8485 8487
* 0 6
= 8489 1
+ 48 0
+ 675 0
= 8492 1
add0 48
law 8494
subst 8493 48 0 871 8495
mulS 0 1
law 8497
subst 8490 8491 0 8496 8498
intro 8499
gen 8500
mp 8482 8488 8501
mp 50 8478 8502
intro 8503
= 112 25
imp 8505 2607
= 127 8
imp 8507 2686
all 8508
spec 40 17 871
spec 8509 5 8510
spec 8506 1 8511
= 623 1
spec 14 5 7035
subst 8513 13 8 8514 871
subst 4223 42 8 8515 3516
mp 36 8512 8516
intro 8517
gen 8518
gen 8519
gen 8520
mp 47 8504 8521
intro 8522
+ 17 192
= 8524 7311
imp 8525 37
imp 38 8526
all 8527
= 1358 2576
imp 8529 103
ind 38
subst 8115 2576 1 7044 871
subst 475 1358 1 8532 4337
intro 8533
mp 8530 8531 8534
= 7377 9
inj 25 8
law 8537
+ 111 6
= 8539 1
subst 8540 7311 9 8282 871
= 1 8539
addS 17 1
law 8543
refl 8524
law 8545
subst 8542 8524 7377 8544 8546
subst 7380 8524 9 8541 8547
mp 8536 8538 8548
mp 36 871 8549
intro 8550
intro 8551
gen 8552
mp 8528 8535 8553
gen 8554
gen 8555
mp 41 8523 8556
intro 8557
+ 111 18
= 8559 1
+ 596 5
= 8561 1
+ 3951 1
+ 17 112
= 613 8564
spec 1423 17 1424
spec 8565 1 8566
= 8561 13
refl 19
law 8569
subst 8568 18 3951 3961 8570
subst 8562 8563 31 8567 8571
= 1 8561
+ 596 1
+ 111 25
= 8574 8575
spec 4532 5 4533
spec 8576 1 8577
subst 8573 19 20 8578 8570
subst 8560 19 31 8572 8579
gen 8580
gen 8581
gen 8582
mp 35 8558 8583
intro 8584
+ 17 13
+ 134 17
= 1 8587
spec 4532 1 4533
spec 1422 5 8589
refl 26
law 8591
subst 8588 26 8586 8590 8592
= 8559 112
refl 20
law 8595
subst 8594 8 13 6534 8596
subst 8560 8586 26 8593 8597
subst 8562 20 26 8598 8578
gen 8599
gen 8600
gen 8601
mp 30 8585 8602
intro 8603
+ 18 192
+ 17 7311
= 8605 8606
imp 21 8607
all 8608
+ 8 0
+ 5 2576
= 8610 8611
ind 21
+ 18 0
= 8614 1
= 18 25
= 1 1358
refl 2576
law 8618
subst 8617 2576 1 7044 8619
subst 8616 1 2576 8620 4339
add0 8
law 8622
subst 8615 8 8611 8621 8623
mp 8612 8613 8624
+ 596 6
= 8626 1
s 19
s 8561
= 8629 1
s 20
s 8559
= 8632 1
+ 17 9
+ 111 8235
= 8635 112
= 1 7325
subst 8637 7311 9 8282 7354
refl 8634
law 8639
subst 8636 9 7311 8638 8640
= 1 8635
addS 17 8
law 8643
subst 8642 8634 8631 8644 8640
subst 8633 8634 8606 8641 8645
= 8629 192
refl 8628
law 8648
subst 8647 19 20 871 8649
subst 8630 8631 8606 8646 8650
addS 18 1
law 8652
subst 8627 8628 8606 8651 8653
intro 8654
gen 8655
mp 8609 8625 8656
gen 8657
gen 8658
mp 24 8604 8659
intro 8660
+ 192 5
= 7311 8662
imp 14 8663
all 8664
= 2576 2
ind 14
= 1 6569
refl 2
law 8669
subst 8668 2 1 5184 8670
subst 8113 1 2 8671 7044
mp 8666 8667 8672
= 8235 1
s 13
+ 6 17
= 1 8676
spec 11 1 871
spec 10 5 8678
refl 8662
law 8680
subst 8677 8662 8675 8679 8681
= 8235 192
refl 9
law 8684
subst 8683 8 13 871 8685
subst 8674 8675 8662 8682 8686
subst 7326 9 8662 8687 8282
intro 8688
gen 8689
mp 8665 8673 8690
gen 8691
mp 16 8661 8692
intro 8693
+ 6 192
s 7311
= 8695 8696
imp 10 8697
all 8698
+ 192 0
= 8700 7041
ind 10
+ 6 0
= 8703 1
subst 7266 1 2576 8620 7288
add0 192
law 8706
subst 8704 192 7041 8705 8707
mp 8701 8702 8708
+ 167 6
= 8710 1
s 7
s 7327
= 8713 1
s 9
s 8235
= 8716 192
refl 8715
law 8718
subst 8717 9 7311 8638 8719
= 8713 192
refl 8712
law 8722
subst 8721 7 9 871 8723
subst 8714 8715 8696 8720 8724
addS 6 1
law 8726
subst 8711 8712 8696 8725 8727
intro 8728
gen 8729
mp 8699 8709 8730
gen 8731
mp 12 8694 8732
intro 8733
+ 0 192
= 8735 192
imp 3 8736
all 8737
= 2573 0
ind 3
mp 8739 8740 2575
+ 0 6
= 8742 1
s 2
s 6569
= 8745 192
refl 8744
law 8747
subst 8746 2 1 871 8748
addS 0 1
law 8750
subst 8743 8744 192 8749 8751
intro 8752
gen 8753
mp 8738 8741 8754
mp 4 8734 8755"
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
noncomputable def part5 := take Peanis.Theory.pa part4.rest 7
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 7 result5
    (link Peanis.Theory.pa target part5.rest 4 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0))))) → (((∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0)))) → ((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = (Nat.succ 0))))) ∧ ((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = (Nat.succ 0)))) → (∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))))) :=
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
