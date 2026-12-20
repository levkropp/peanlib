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
= 2 0
v n0
v n2
= 4 5
imp 3 6
+ 1 4
= 8 2
bot
imp 9 10
all 11
imp 12 10
v n1
s 14
+ 15 4
= 16 2
imp 17 10
all 18
imp 19 10
* 2 4
+ 21 14
v n3
= 22 23
imp 24 10
all 25
imp 26 10
imp 27 10
imp 20 28
imp 29 10
imp 13 30
imp 31 10
imp 7 32
imp 33 10
= 4 1
imp 34 35
all 36
= 4 14
imp 3 38
= 22 5
imp 40 10
all 41
imp 42 10
imp 43 10
imp 20 44
imp 45 10
imp 13 46
imp 47 10
imp 39 48
imp 49 10
imp 50 35
all 51
* 5 14
= 4 53
imp 3 54
* 23 5
= 22 56
imp 57 10
all 58
imp 59 10
imp 60 10
imp 20 61
imp 62 10
imp 13 63
imp 64 10
imp 55 65
imp 66 10
imp 67 35
all 68
imp 52 69
imp 37 70
all 71
all 72"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
+ 51 1
= 221 5
imp 222 89
all 223
imp 224 89
= 25 69
imp 226 89
all 227
imp 228 89
imp 225 229
all 230
all 231
= 70 5
imp 233 89
all 234
imp 235 89
imp 197 113
imp 236 237
all 238
all 239
= 8 0
imp 241 89
all 242
imp 243 89
imp 244 196
all 245
* 117 1
= 247 17
imp 248 89
all 249
imp 250 89
= 247 18
imp 252 89
all 253
imp 254 89
= 247 5
imp 256 89
all 257
imp 258 89
imp 255 259
imp 251 260
all 261
all 262
all 263
imp 255 251
imp 259 265
all 266
all 267
all 268
+ 17 153
+ 0 247
= 270 271
imp 272 89
all 273
imp 274 89
imp 275 89
all 276
imp 277 89
imp 278 236
all 279
all 280
+ 17 132
v n5
* 283 5
+ 282 284
+ 17 117
* 283 1
+ 286 287
= 285 288
imp 289 89
all 290
imp 291 89
imp 292 89
all 293
imp 294 89
+ 132 284
+ 117 287
= 296 297
imp 298 89
all 299
imp 300 89
imp 301 89
all 302
imp 303 89
imp 295 304
all 305
all 306
all 307
all 308
* 132 5
+ 117 310
* 132 1
+ 17 312
= 311 313
imp 314 89
all 315
imp 316 89
imp 317 89
all 318
imp 319 89
+ 17 310
+ 117 312
= 321 322
imp 323 89
all 324
imp 325 89
imp 326 89
all 327
imp 328 89
imp 320 329
all 330
all 331
all 332
imp 304 295
all 334
all 335
all 336
all 337
imp 236 278
all 339
all 340
+ 117 17
+ 342 312
= 311 343
imp 344 89
all 345
imp 346 89
imp 347 89
all 348
imp 349 89
imp 350 259
imp 259 350
imp 352 89
imp 351 353
imp 354 89
all 355
all 356
all 357
+ 286 1
= 359 5
imp 360 89
all 361
imp 362 89
imp 191 363
imp 320 364
all 365
all 366
all 367
= 7 17
imp 369 89
all 370
imp 371 89
imp 205 372
all 373
all 374
+ 5 117
= 174 376
imp 377 89
all 378
imp 379 89
imp 380 113
imp 320 381
all 382
all 383
all 384
= 174 117
imp 386 89
all 387
imp 388 89
= 7 117
imp 390 89
all 391
imp 392 89
imp 393 109
imp 389 394
imp 320 395
all 396
all 397
all 398
+ 117 284
+ 17 287
= 400 401
imp 402 89
all 403
imp 404 89
imp 405 89
all 406
imp 407 89
= 296 401
imp 409 89
all 410
imp 411 89
imp 412 89
all 413
imp 414 89
imp 408 415
imp 304 416
all 417
all 418
all 419
all 420
imp 225 202
all 422
= 221 6
imp 424 89
all 425
imp 426 89
all 427
s 117
= 7 429
imp 430 89
all 431
imp 432 89
* 429 1
+ 434 5
= 435 17
imp 436 89
all 437
imp 438 89
imp 439 89
imp 433 440
imp 441 89
imp 442 89
all 443
imp 444 89
all 445
all 446
+ 69 1
= 448 117
imp 449 89
imp 393 450
imp 451 89
imp 452 89
all 453
imp 454 89
imp 455 89
all 456
imp 457 89
imp 225 458
all 459
all 460
= 17 0
= 5 0
imp 462 463
= 221 117
imp 465 89
all 466
imp 467 89
= 7 132
imp 469 89
all 470
imp 471 89
* 117 17
+ 473 1
= 474 132
imp 475 89
imp 472 476
imp 477 89
imp 478 89
all 479
imp 480 89
imp 468 481
imp 482 89
imp 464 483
imp 484 89
imp 452 485
all 486
all 487
all 488
all 489
imp 463 196
= 221 17
imp 492 89
all 493
imp 494 89
imp 495 455
imp 496 89
imp 491 497
imp 498 89
imp 499 89
all 500
imp 501 89
all 502
all 503
s 132
+ 505 1
s 283
= 506 507
imp 508 89
all 509
imp 510 89
* 505 5
+ 512 117
= 513 283
* 505 1
+ 515 17
= 516 283
imp 517 209
imp 514 518
imp 511 519
all 520
all 521
all 522
all 523
all 524
all 525
+ 429 1
= 527 283
imp 528 89
all 529
imp 530 89
* 132 117
+ 532 17
= 533 283
imp 534 89
imp 531 535
imp 536 89
= 7 283
imp 538 89
all 539
imp 540 89
+ 310 1
= 542 283
imp 543 89
imp 541 544
imp 545 89
= 117 5
= 17 1
imp 548 89
imp 547 549
imp 550 89
imp 546 551
imp 537 552
all 553
all 554
all 555
all 556
all 557
all 558
= 1 117
imp 462 560
+ 247 5
= 562 132
imp 563 89
all 564
imp 565 89
imp 566 89
imp 393 567
imp 568 89
imp 468 569
imp 570 89
imp 561 571
imp 572 89
imp 573 452
imp 485 574
imp 468 575
all 576
all 577
all 578
all 579
imp 573 449
imp 485 581
all 582
all 583
all 584
all 585
= 1 17
imp 463 587
+ 70 5
= 589 117
imp 590 89
all 591
imp 592 89
imp 593 89
imp 372 594
imp 595 89
imp 495 596
imp 597 89
imp 588 598
imp 599 89
+ 132 247
= 270 601
imp 602 89
all 603
imp 604 89
imp 605 89
all 606
imp 607 89
imp 600 608
all 609
all 610
all 611
+ 132 69
+ 117 70
= 613 614
imp 615 89
all 616
imp 617 89
imp 618 89
all 619
imp 620 89
imp 463 560
= 589 132
imp 623 89
all 624
imp 625 89
imp 626 89
imp 372 627
imp 628 89
imp 495 629
imp 630 89
imp 622 631
imp 632 89
imp 633 587
all 634
imp 191 635
imp 621 636
all 637
all 638
all 639
+ 151 284
+ 473 287
= 641 642
imp 643 89
all 644
imp 645 89
imp 646 89
all 647
imp 648 89
imp 304 649
all 650
all 651
all 652
all 653
* 17 132
+ 655 284
* 17 117
+ 657 287
= 656 658
imp 659 89
all 660
imp 661 89
imp 662 89
all 663
imp 664 89
imp 304 665
all 666
all 667
all 668
all 669
v n6
* 671 5
+ 283 672
* 671 1
+ 132 674
= 673 675
imp 676 89
all 677
imp 678 89
imp 679 89
all 680
imp 681 89
+ 117 672
+ 17 674
= 683 684
imp 685 89
all 686
imp 687 89
imp 688 89
all 689
imp 690 89
* 283 117
+ 692 672
+ 151 674
= 693 694
imp 695 89
all 696
imp 697 89
imp 698 89
all 699
imp 700 89
imp 691 701
imp 682 702
all 703
all 704
all 705
all 706
all 707
imp 452 573
all 709
all 710
all 711
all 712
imp 600 89
all 714
imp 715 89
all 716
all 717
s 51
+ 719 1
= 720 719
imp 721 89
all 722
imp 723 89
* 719 5
+ 473 725
* 719 1
+ 51 727
= 726 728
imp 729 89
all 730
imp 731 89
imp 732 89
all 733
imp 734 89
+ 532 69
+ 51 70
= 736 737
imp 738 89
all 739
imp 740 89
imp 741 89
all 742
imp 743 89
= 720 5
imp 745 89
all 746
imp 747 89
= 1 473
imp 463 749
= 589 532
imp 751 89
all 752
imp 753 89
imp 754 89
imp 372 755
imp 756 89
imp 495 757
imp 758 89
imp 750 759
imp 760 89
= 1 51
imp 761 762
all 763
imp 748 764
imp 744 765
* 283 132
+ 767 69
= 768 614
imp 769 89
all 770
imp 771 89
imp 772 89
all 773
imp 774 89
= 1 532
imp 463 776
= 589 767
imp 778 89
all 779
imp 780 89
imp 781 89
imp 372 782
imp 783 89
imp 495 784
imp 785 89
imp 777 786
imp 787 89
imp 788 587
all 789
imp 191 790
imp 775 791
all 792
hyp
spec 639 59 794
spec 793 51 795
spec 766 719 796
+ 532 725
+ 17 727
= 798 799
imp 800 89
all 801
imp 802 89
imp 803 89
all 804
imp 805 89
* 51 51
spec 56 51 794
+ 17 725
+ 807 727
= 809 810
imp 811 89
all 812
imp 813 89
imp 814 89
all 815
imp 816 89
refl 59
law 818
= 809 728
imp 820 89
all 821
imp 822 89
imp 823 89
all 824
imp 825 89
+ 117 725
= 827 728
imp 828 89
all 829
imp 830 89
imp 831 89
all 832
imp 833 89
+ 132 725
= 835 728
imp 836 89
all 837
imp 838 89
imp 839 89
all 840
imp 841 89
= 827 799
imp 843 89
all 844
imp 845 89
imp 846 89
all 847
imp 848 89
* 51 17
+ 850 727
= 798 851
imp 852 89
all 853
imp 854 89
imp 855 89
all 856
imp 857 89
imp 849 858
imp 842 859
+ 283 725
= 861 728
imp 862 89
all 863
imp 864 89
imp 865 89
all 866
imp 867 89
+ 692 725
= 869 851
imp 870 89
all 871
imp 872 89
imp 873 89
all 874
imp 875 89
imp 849 876
imp 868 877
all 878
+ 671 725
+ 132 727
= 880 881
imp 882 89
all 883
imp 884 89
imp 885 89
all 886
imp 887 89
* 671 117
+ 889 725
+ 151 727
= 890 891
imp 892 89
all 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 849 898
imp 888 899
all 900
all 901
= 861 881
imp 903 89
all 904
imp 905 89
imp 906 89
all 907
imp 908 89
= 869 891
imp 910 89
all 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 849 916
imp 909 917
all 918
all 919
all 920
spec 707 719 794
spec 921 5 922
spec 902 51 923
spec 879 1 924
spec 860 51 925
= 719 0
imp 927 587
= 221 719
imp 929 89
all 930
imp 931 89
= 7 719
imp 933 89
all 934
imp 935 89
+ 727 5
= 937 117
imp 938 89
all 939
imp 940 89
imp 941 89
imp 936 942
imp 943 89
imp 932 944
imp 945 89
imp 928 946
imp 947 89
imp 948 89
all 949
imp 633 89
all 951
imp 952 89
spec 717 5 794
spec 953 719 954
= 861 799
imp 956 89
all 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 927 560
= 937 132
imp 964 89
all 965
imp 966 89
imp 967 89
imp 936 968
imp 969 89
imp 932 970
imp 971 89
imp 963 972
imp 973 89
imp 974 762
spec 975 1 794
mp 948 976 794
= 809 881
imp 978 89
all 979
imp 980 89
imp 981 89
all 982
imp 983 89
+ 117 727
= 809 985
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 849 992
all 993
spec 332 719 794
spec 994 1 995
spec 993 17 996
+ 283 727
= 809 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
all 1003
imp 1004 89
imp 974 1005
= 1 132
imp 463 1007
= 589 283
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
imp 372 1013
imp 1014 89
imp 495 1015
imp 1016 89
imp 1008 1017
imp 1018 89
+ 671 247
= 270 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1019 1027
all 1028
spec 611 17 794
spec 1029 719 1030
spec 1006 1 1031
mp 948 1032 794
mp 984 997 1033
subst 962 1 51 977 1034
mp 842 794 1035
intro 1036
gen 1037
mp 950 955 1038
intro 1039
dne 1040
mp 834 926 1041
= 1 5
imp 927 1043
= 937 17
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
imp 936 1049
imp 1050 89
imp 932 1051
imp 1052 89
imp 1044 1053
imp 1054 89
imp 1055 89
all 1056
spec 717 1 794
spec 716 719 1058
= 835 799
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 948 762
spec 1067 1 794
mp 1055 1068 794
spec 993 5 996
imp 948 984
+ 283 247
= 270 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
imp 633 1079
all 1080
spec 611 5 794
spec 1081 719 1082
spec 1071 1 1083
mp 1055 1084 794
mp 992 1070 1085
subst 1066 1 51 1069 1086
mp 834 794 1087
intro 1088
gen 1089
mp 1057 1059 1090
intro 1091
dne 1092
mp 826 1042 1093
subst 817 59 59 819 1094
subst 806 807 51 808 1095
mp 735 797 1096
+ 719 0
= 1098 719
spec 722 0 794
= 1098 1
+ 51 51
= 1 719
= 1 1102
= 1102 1
+ 51 0
s 1106
= 1107 198
add0 51
law 1109
refl 1107
law 1111
subst 1108 1106 51 1110 1112
addS 51 0
law 1114
subst 1105 1107 719 1113 1115
refl 1102
law 1117
subst 1104 1102 719 1116 1118
refl 719
law 1120
subst 1103 719 1102 1119 1121
+ 1102 0
add0 1102
law 1124
+ 1 0
= 1098 1126
refl 1098
law 1128
subst 1127 719 1102 1119 1129
subst 1101 1123 1102 1125 1130
subst 1101 1102 719 1122 1131
mp 1099 1100 1132
intro 1133
mp 724 1097 1134
intro 1135
intro 1136
gen 1137
gen 1138
intro 1139
= 448 132
imp 1141 89
imp 393 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
imp 225 1150
spec 460 5 794
spec 1151 1 1152
= 0 1
imp 1154 89
imp 1155 225
imp 102 1156
spec 215 0 794
spec 1157 1 1158
spec 102 1 794
mp 102 1159 1160
refl 0
law 1162
subst 196 0 1 794 1163
mp 196 794 1164
intro 1165
mp 1155 1161 1166
mp 225 1153 1167
imp 573 89
all 1169
imp 1170 89
= 117 0
imp 1172 1007
= 221 132
imp 1174 89
all 1175
imp 1176 89
+ 312 5
= 1178 283
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 472 1183
imp 1184 89
imp 1177 1185
imp 1186 89
imp 1173 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
spec 1190 1 794
imp 478 1189
= 132 0
= 1 283
imp 1195 1196
= 221 283
imp 1198 89
all 1199
imp 1200 89
+ 287 5
= 1202 671
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
imp 541 1207
imp 1208 89
imp 1201 1209
imp 1210 89
imp 1197 1211
imp 1212 89
imp 546 1213
all 1214
= 448 671
imp 1216 89
imp 393 1217
imp 1218 89
= 1 671
imp 462 1220
v n7
= 562 1222
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
imp 393 1227
imp 1228 89
imp 468 1229
imp 1230 89
imp 1221 1231
imp 1232 89
imp 1219 1233
all 1234
all 1235
spec 712 117 794
spec 1236 17 1237
spec 1215 5 1238
spec 1194 1 1239
mp 452 1240 794
mp 573 1193 1241
intro 1242
mp 1192 794 1243
intro 1244
gen 1245
mp 454 794 1246
intro 1247
dne 1248
mp 1171 794 1249
intro 1250
gen 1251
mp 457 1168 1252
intro 1253
dne 1254
mp 716 794 1255
intro 1256
= 5 5
imp 196 1258
+ 59 17
= 1260 17
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 191 1265
imp 1266 89
imp 225 1267
imp 1268 89
imp 1259 1269
imp 1270 89
spec 714 5 794
refl 5
law 1273
intro 1274
mp 1259 794 1275
imp 225 1155
spec 194 0 794
spec 1277 1 1278
mp 225 1279 794
refl 1
law 1281
subst 1043 1 0 794 1282
mp 1154 1280 1283
intro 1284
dne 1285
intro 1286
mp 1268 1276 1287
intro 1288
mp 1271 1272 1289
intro 1290
mp 716 794 1291
intro 1292
mp 197 1257 1293
intro 1294
dne 1295
gen 1296
gen 1297
mp 718 1140 1298
intro 1299
= 0 17
spec 1277 17 1278
= 221 173
imp 1303 89
all 1304
imp 1305 89
imp 191 225
imp 1306 1307
imp 113 225
imp 495 1309
all 1310
spec 130 51 794
spec 1311 198 1312
spec 1308 17 1313
imp 102 427
spec 180 0 794
spec 1315 1 1316
mp 102 1317 1160
mp 427 1314 1318
mp 393 794 794
intro 1320
intro 1321
mp 451 794 1322
intro 1323
dne 1324
mp 393 1319 1325
mp 468 1302 1326
refl 17
law 1328
subst 560 17 0 794 1329
mp 1301 1327 1330
intro 1331
dne 1332
intro 1333
mp 561 794 1334
mp 393 794 1325
spec 564 5 794
mp 449 794 794
intro 1338
intro 1339
mp 451 794 1340
intro 1341
dne 1342
mp 449 1337 1343
intro 1344
mp 566 1336 1345
intro 1346
intro 1347
mp 570 1335 1348
intro 1349
intro 1350
gen 1351
gen 1352
gen 1353
gen 1354
mp 713 1300 1355
intro 1356
+ 532 672
= 1358 694
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
+ 532 674
= 693 1366
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
* 671 132
* 1222 5
+ 1374 1375
* 1222 1
+ 767 1377
= 1376 1378
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
+ 767 1375
+ 17 1377
= 1386 1387
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
= 1376 1387
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1394 1401
imp 1385 1402
* 1222 283
v n8
* 1405 5
+ 1404 1406
* 1405 1
+ 117 1408
= 1407 1409
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
+ 117 1406
+ 17 1408
= 1417 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
= 1407 1418
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1425 1432
imp 1416 1433
all 1434
v n9
* 1436 5
+ 132 1437
* 1436 1
+ 117 1439
= 1438 1440
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
+ 117 1437
+ 17 1439
= 1448 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
= 1438 1449
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 1456 1463
imp 1447 1464
all 1465
all 1466
spec 420 132 794
spec 1467 153 1468
spec 1435 69 1469
spec 1403 70 1470
+ 671 1375
+ 283 1377
= 1472 1473
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
* 671 17
+ 1481 1375
* 283 17
+ 1483 1377
= 1482 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1480 1491
+ 1222 1406
= 1493 1409
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
* 1222 17
+ 1501 1406
+ 473 1408
= 1502 1503
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1500 1510
all 1511
+ 151 1437
+ 473 1439
= 1513 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 1447 1521
all 1522
all 1523
spec 653 132 794
spec 1524 117 1525
spec 1512 17 1526
spec 1492 5 1527
mp 682 1528 794
mp 1373 1471 1529
+ 132 1375
+ 117 1377
= 1531 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
+ 655 1375
+ 657 1377
= 1540 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1539 1548
+ 283 1406
= 1550 1409
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
* 17 283
+ 1558 1406
+ 657 1408
= 1559 1560
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 1557 1567
all 1568
+ 655 1437
+ 657 1439
= 1570 1571
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1447 1578
all 1579
all 1580
spec 669 132 794
spec 1581 5 1582
spec 1569 1 1583
spec 1549 17 1584
mp 691 1585 794
mp 1365 1530 1586
intro 1587
intro 1588
gen 1589
gen 1590
gen 1591
gen 1592
gen 1593
mp 708 1357 1594
intro 1595
* 117 283
+ 1597 672
* 117 132
+ 1599 674
= 1598 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
* 132 671
+ 1608 1375
* 132 283
+ 1610 1377
= 1609 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
* 671 473
+ 1597 1619
= 1620 1600
imp 1621 89
all 1622
imp 1623 89
spec 1616 69 794
* 283 69
+ 655 1626
* 283 70
+ 657 1628
= 1627 1629
spec 1622 70 794
= 1620 1
* 17 296
+ 283 1481
* 117 1634
= 1635 1
* 17 297
+ 132 672
* 117 1638
= 1639 1
* 1 1558
+ 1641 657
* 671 153
+ 1599 1643
= 1 1644
= 1644 1
+ 657 1641
+ 1599 1
+ 1 1599
= 1648 1649
spec 15 657 794
spec 1650 1641 1651
= 1644 1648
= 1643 1
* 1 17
* 283 1655
* 5 117
* 671 1657
= 1658 1
* 1 1483
* 5 889
= 1661 59
* 1 671
= 674 1663
spec 66 283 794
spec 1664 17 1665
refl 1660
law 1667
subst 1662 1483 1558 1666 1668
* 1 283
* 1670 17
* 5 671
* 1672 1
* 5 674
= 1673 1674
spec 86 1 794
spec 85 283 1676
spec 1675 17 1677
* 287 17
* 672 117
* 1 117
= 1680 1681
spec 1664 1 1665
refl 1679
law 1684
subst 1682 287 1670 1683 1685
= 1 1680
* 672 1
* 671 59
= 1688 1689
* 1375 1
* 1222 59
= 1691 1692
all 1693
spec 86 283 794
spec 1694 1 1695
spec 1690 17 1696
subst 1687 1679 1656 1697 1685
subst 1659 1679 1671 1686 1698
subst 1659 1671 1660 1678 1699
subst 1659 1660 1641 1669 1700
= 1643 674
= 247 1681
spec 66 17 794
spec 1703 1 1704
refl 1628
law 1706
subst 1702 70 1655 1705 1707
subst 1654 1656 1641 1701 1708
refl 1629
law 1710
subst 1653 1628 1641 1709 1711
subst 1646 1647 1642 1652 1712
subst 1645 1629 1642 1713 1711
+ 1670 117
* 17 1715
+ 1672 132
* 117 1717
= 1718 1
* 17 1670
+ 1720 657
* 117 1672
+ 1722 1599
= 1723 1649
= 1722 1
* 1655 283
* 1657 1
* 5 247
= 1727 1728
spec 85 17 1676
spec 1729 283 1730
* 70 283
* 153 671
= 1733 1663
refl 1732
law 1735
subst 1734 70 1655 1705 1736
= 1 1733
* 153 1
* 117 59
= 1739 1740
* 310 1
* 132 59
= 1742 1743
all 1744
spec 86 17 794
spec 1745 1 1746
spec 1741 283 1747
subst 1738 1732 1720 1748 1736
subst 1725 1732 1726 1737 1749
subst 1725 1726 1641 1731 1750
refl 1721
law 1752
subst 1724 1720 1641 1751 1753
+ 1672 1
* 117 1755
+ 1722 247
= 1756 1757
* 132 8
+ 310 312
= 1759 1760
all 1761
spec 74 17 794
spec 1762 1670 1763
spec 1758 117 1764
subst 1719 1721 1642 1754 1765
= 1639 247
= 1638 1
+ 117 1670
+ 1 132
= 133 1770
spec 15 117 794
spec 1771 1670 1772
= 1638 133
refl 297
law 1775
subst 1774 287 1670 1683 1776
subst 1768 1769 1715 1773 1777
refl 1637
law 1779
subst 1767 297 1715 1778 1780
subst 1640 1716 1642 1766 1781
subst 1640 1642 1629 1714 1782
= 1635 247
refl 1633
law 1785
subst 1784 296 297 794 1786
subst 1636 1637 1629 1783 1787
* 5 1558
+ 1789 655
= 1 1635
* 5 283
+ 1792 132
* 17 1793
* 17 671
+ 1795 283
* 117 1796
= 1797 1
* 17 1792
+ 1799 655
* 117 1795
+ 1801 1597
+ 1 1597
= 1802 1803
= 1801 1
* 5 17
* 1806 283
* 657 1
* 17 247
= 1808 1809
all 1741
spec 86 5 794
spec 1811 17 1812
spec 1810 283 1813
* 69 283
* 473 671
= 1816 1663
spec 1703 5 1704
refl 1815
law 1819
subst 1817 69 1806 1818 1820
= 1 1816
* 473 1
* 117 70
= 1823 1824
spec 1745 5 1746
spec 1825 283 1826
subst 1822 1815 1799 1827 1820
subst 1805 1815 1807 1821 1828
subst 1805 1807 1789 1814 1829
refl 1800
law 1831
subst 1804 1799 1789 1830 1832
+ 1795 1
* 117 1834
+ 1801 247
= 1835 1836
spec 1762 1792 1763
spec 1837 132 1838
subst 1798 1800 1790 1833 1839
= 1634 1
+ 132 1792
+ 283 1
+ 1 283
= 1843 1844
spec 15 132 794
spec 1845 1792 1846
= 1634 1843
spec 1664 5 1665
refl 296
law 1850
subst 1848 284 1792 1849 1851
subst 1841 1842 1793 1847 1852
subst 1784 296 1793 1853 1786
subst 1636 1794 1790 1840 1854
subst 1791 1633 1790 1855 1786
+ 655 1789
+ 1597 1
= 1858 1803
spec 15 655 794
spec 1859 1789 1860
= 1620 1858
= 1619 1
* 283 1806
* 671 657
= 1865 1
* 5 1483
* 17 889
= 1868 70
refl 1867
law 1870
subst 1869 1483 1558 1666 1871
* 1792 17
* 1795 1
* 17 674
= 1874 1875
spec 1811 283 1812
spec 1876 17 1877
* 284 17
* 1481 117
= 1880 1681
refl 1879
law 1882
subst 1881 284 1792 1849 1883
= 1 1880
* 1481 1
* 671 70
= 1886 1887
spec 1694 5 1695
spec 1888 17 1889
subst 1885 1879 1864 1890 1883
subst 1866 1879 1873 1884 1891
subst 1866 1873 1867 1878 1892
subst 1866 1867 1789 1872 1893
= 1619 674
refl 1626
law 1896
subst 1895 69 1806 1818 1897
subst 1863 1864 1789 1894 1898
refl 1627
law 1900
subst 1862 1626 1789 1899 1901
subst 1632 1857 1790 1861 1902
subst 1632 1790 1633 1856 1903
subst 1632 1633 1629 1788 1904
mp 1630 1631 1905
intro 1906
mp 1624 1625 1907
intro 1908
mp 1618 794 1909
intro 1910
gen 1911
mp 300 794 1912
intro 1913
dne 1914
mp 1607 794 1915
intro 1916
gen 1917
mp 303 794 1918
intro 1919
dne 1920
intro 1921
gen 1922
gen 1923
gen 1924
gen 1925
mp 670 1596 1926
intro 1927
+ 692 1619
= 1929 1366
imp 1930 89
all 1931
imp 1932 89
spec 1383 69 794
+ 151 1626
+ 473 1628
= 1935 1936
spec 1931 70 794
= 1929 1
* 296 17
* 1634 117
= 1941 1
* 297 17
* 1638 117
= 1944 1
+ 532 1643
= 1 1946
= 1946 1
+ 1 1643
= 1946 1949
* 1 132
= 312 1951
spec 66 117 794
spec 1952 17 1953
refl 1936
law 1955
subst 1950 473 657 1954 1956
subst 1948 1629 1647 1712 1957
subst 1948 1647 1642 1652 1958
subst 1947 1936 1642 1959 1956
* 1715 17
* 1717 117
= 1962 1
+ 1671 473
* 1672 117
+ 1965 532
= 1966 1
+ 1641 473
* 117 671
* 5 1969
+ 1970 532
+ 1970 1
= 1971 1972
refl 1968
law 1974
subst 1973 473 657 1954 1975
+ 1 532
= 1966 1977
= 1965 1
subst 1979 1660 1641 1669 1678
refl 1964
law 1981
subst 1978 1671 1641 1980 1982
subst 1967 1968 1642 1976 1983
* 1717 1
+ 1673 312
= 1985 1986
* 17 1222
+ 1988 5
* 1989 1
* 1988 1
+ 1991 59
= 1990 1992
all 1993
spec 80 1670 794
spec 1994 117 1995
spec 1987 17 1996
subst 1963 1964 1642 1984 1997
= 1944 1681
refl 1943
law 2000
subst 1999 297 1715 1778 2001
subst 1945 1961 1642 1998 2002
subst 1945 1642 1936 1960 2003
= 1941 1681
refl 1940
law 2006
subst 2005 296 297 794 2007
subst 1942 1943 1936 2004 2008
= 1 1941
* 1793 17
* 1796 117
= 2012 1
+ 1873 151
* 1795 117
+ 2015 692
= 2016 1
+ 1789 151
* 17 1969
+ 2019 692
+ 2019 1
= 2020 2021
= 287 1670
spec 66 132 794
spec 2023 17 2024
refl 2018
law 2026
subst 2022 151 655 2025 2027
+ 1 692
= 2016 2029
= 2015 1
subst 2031 1867 1789 1872 1878
refl 2014
law 2033
subst 2030 1873 1789 2032 2034
subst 2017 2018 1790 2028 2035
* 1796 1
+ 1874 287
= 2037 2038
* 117 1222
+ 2040 5
* 2041 1
* 2040 1
+ 2043 59
= 2042 2044
all 2045
spec 80 1792 794
spec 2046 132 2047
spec 2039 17 2048
subst 2013 2014 1790 2036 2049
subst 2005 296 1793 1853 2007
subst 1942 2011 1790 2050 2051
subst 2010 1940 1790 2052 2007
+ 1 1619
= 1929 2054
refl 1935
law 2056
subst 2055 151 655 2025 2057
subst 1939 1627 1857 1902 2058
subst 1939 1857 1790 1861 2059
subst 1939 1790 1940 2053 2060
subst 1939 1940 1936 2009 2061
mp 1937 1938 2062
intro 2063
mp 1933 1934 2064
intro 2065
mp 1385 794 2066
intro 2067
gen 2068
mp 300 794 2069
intro 2070
dne 2071
mp 1373 794 2072
intro 2073
gen 2074
mp 303 794 2075
intro 2076
dne 2077
intro 2078
gen 2079
gen 2080
gen 2081
gen 2082
mp 654 1928 2083
intro 2084
= 527 17
imp 2086 89
all 2087
imp 2088 89
= 174 132
imp 2090 89
all 2091
imp 2092 89
imp 472 109
imp 2093 2094
imp 408 2095
all 2096
spec 398 5 794
spec 2097 1 2098
spec 396 17 2099
+ 283 153
= 2101 601
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
+ 671 312
= 311 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
+ 671 310
= 2117 313
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 320
imp 2116 2125
+ 117 674
= 1638 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
= 1638 684
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 691 2141
imp 2134 2142
all 2143
all 2144
spec 420 5 794
spec 2145 1 2146
spec 418 117 2147
spec 2126 17 2148
imp 462 1007
= 562 283
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
imp 393 2155
imp 2156 89
imp 468 2157
imp 2158 89
imp 2150 2159
imp 2160 89
= 321 2109
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2161 2168
imp 463 1196
= 589 671
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 372 2175
imp 2176 89
imp 495 2177
imp 2178 89
imp 2170 2179
imp 2180 89
+ 1222 247
= 270 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2181 2189
all 2190
spec 611 117 794
spec 2191 5 2192
spec 2169 1 2193
mp 633 2194 794
mp 1079 2149 2195
mp 2108 2196 794
mp 608 2100 2197
mp 630 794 794
intro 2199
intro 2200
mp 632 794 2201
intro 2202
dne 2203
= 221 429
imp 2205 89
all 2206
imp 2207 89
= 221 505
imp 2209 89
all 2210
imp 2211 89
= 506 5
imp 2213 89
all 2214
imp 2215 89
imp 2216 225
imp 2212 2217
spec 1311 173 1312
spec 2218 5 2219
= 2 117
imp 2221 89
all 2222
imp 2223 89
spec 1315 17 1316
spec 102 17 794
mp 2224 2225 2226
mp 2208 2220 2227
mp 2089 2228 794
mp 495 2204 2229
mp 372 794 794
intro 2231
intro 2232
mp 628 2230 2233
intro 2234
dne 2235
mp 372 2198 2236
mp 2089 2237 794
intro 2238
gen 2239
intro 2240
intro 2241
gen 2242
gen 2243
gen 2244
mp 640 2085 2245
intro 2246
imp 462 196
+ 153 1
= 2249 132
imp 2250 89
imp 472 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 468 2256
imp 2257 89
imp 2248 2258
imp 2259 89
imp 2260 89
all 2261
= 448 283
imp 2263 89
imp 393 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 495 2269
imp 2270 89
imp 491 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
spec 503 17 794
spec 2276 5 2277
+ 283 312
= 311 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
spec 2284 1 794
+ 5 70
* 17 0
+ 117 2289
= 2288 2290
spec 603 0 794
= 270 1
+ 153 17
= 2294 1
* 117 0
+ 132 2296
= 1 2297
= 2297 1
+ 117 0
add0 117
law 2301
= 2297 133
mul0 17
law 2304
refl 2290
law 2306
subst 2303 2289 0 2305 2307
subst 2299 2300 117 2302 2308
subst 2298 2290 117 2309 2307
= 5 117
imp 462 2311
+ 247 17
= 2313 132
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 389 2318
imp 2319 89
imp 468 2320
imp 2321 89
imp 2312 2322
imp 2323 89
imp 1172 463
= 152 283
imp 2326 89
imp 541 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 1177 2332
imp 2333 89
imp 2325 2334
imp 2335 89
imp 1189 2250
imp 2336 2337
imp 1195 463
= 7 671
imp 2340 89
all 2341
imp 2342 89
+ 1483 1
= 2344 671
imp 2345 89
imp 2343 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 1201 2351
imp 2352 89
imp 2339 2353
imp 2354 89
imp 1213 543
imp 2355 2356
all 2357
= 474 1222
imp 2359 89
imp 472 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 468 2365
imp 2366 89
imp 464 2367
imp 2368 89
imp 1233 1216
imp 2369 2370
all 2371
all 2372
spec 585 117 794
spec 2373 17 2374
spec 2358 1 2375
spec 2338 5 2376
mp 2260 2377 794
mp 2324 2378 794
subst 2295 117 2290 2310 2379
+ 1655 5
= 1 2294
= 2294 42
refl 589
law 2384
subst 2383 70 1655 1705 2385
subst 2382 589 2381 2386 2385
+ 5 1655
= 25 42
spec 15 5 794
spec 2389 1655 2390
= 270 25
refl 2288
law 2393
subst 2392 70 1655 1705 2394
subst 2293 2388 2381 2391 2395
subst 2293 2381 589 2387 2396
subst 2293 589 2290 2380 2397
mp 2291 2292 2398
intro 2399
mp 605 2287 2400
intro 2401
mp 2286 794 2402
intro 2403
gen 2404
mp 2262 2278 2405
intro 2406
dne 2407
intro 2408
gen 2409
gen 2410
gen 2411
mp 612 2247 2412
intro 2413
imp 462 89
imp 1172 462
+ 532 1
= 2417 283
imp 2418 89
imp 541 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 1177 2424
imp 2425 89
imp 2416 2426
imp 2427 89
imp 1189 478
imp 2428 2429
imp 1177 2430
imp 1213 546
imp 2355 2432
imp 1201 2433
all 2434
imp 1233 1219
imp 2369 2436
imp 468 2437
all 2438
all 2439
spec 579 117 794
spec 2440 17 2441
spec 2435 5 2442
spec 2431 1 2443
imp 1301 89
spec 1157 17 1158
mp 2224 2446 2226
subst 196 0 17 794 1163
mp 462 794 2448
intro 2449
mp 2445 2447 2450
mp 468 2444 2451
mp 485 2452 794
mp 573 2453 794
mp 451 2454 1340
intro 2455
dne 2456
mp 449 794 2457
intro 2458
+ 473 5
= 2460 1
mp 561 794 794
intro 2462
intro 2463
mp 572 794 2464
intro 2465
dne 2466
mp 462 2467 794
spec 3 1 794
= 2460 13
= 473 1
* 0 5
spec 49 5 794
= 473 1655
refl 69
law 2475
subst 2474 17 0 794 2476
subst 2471 2472 0 2473 2477
refl 448
law 2479
subst 2470 69 0 2478 2480
subst 2461 2 1 2469 2481
subst 2461 1 117 2468 2482
mp 449 794 2483
intro 2484
mp 2415 2459 2485
intro 2486
dne 2487
intro 2488
intro 2489
gen 2490
gen 2491
gen 2492
gen 2493
mp 586 2414 2494
intro 2495
mp 482 794 794
intro 2497
intro 2498
mp 484 794 2499
intro 2500
dne 2501
mp 468 2502 794
= 2460 132
imp 2504 89
imp 2093 2505
imp 2506 89
+ 312 17
= 2508 283
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
imp 2093 2513
imp 2514 89
imp 531 2510
imp 2516 89
+ 767 1
= 2518 671
imp 2519 89
imp 2343 2520
imp 2521 89
= 117 1
= 5 17
imp 2524 89
imp 2523 2525
= 174 283
imp 2527 89
all 2528
imp 2529 89
+ 532 5
= 2531 283
imp 2532 89
imp 2530 2533
imp 2534 89
= 527 671
imp 2536 89
all 2537
imp 2538 89
+ 767 17
= 2540 671
imp 2541 89
imp 2539 2542
imp 2543 89
+ 284 1
= 2545 671
imp 2546 89
imp 2343 2547
imp 2548 89
= 132 5
imp 2550 549
imp 2551 89
imp 2549 2552
imp 2544 2553
= 506 1222
imp 2555 89
all 2556
imp 2557 89
* 671 283
+ 2559 117
= 2560 1222
imp 2561 89
imp 2558 2562
imp 2563 89
= 7 1222
imp 2565 89
all 2566
imp 2567 89
+ 672 1
= 2569 1222
imp 2570 89
imp 2568 2571
imp 2572 89
= 283 5
imp 2523 89
imp 2574 2575
imp 2576 89
imp 2573 2577
imp 2564 2578
all 2579
= 527 1405
imp 2581 89
all 2582
imp 2583 89
* 1222 671
+ 2585 17
= 2586 1405
imp 2587 89
imp 2584 2588
imp 2589 89
= 7 1405
imp 2591 89
all 2592
imp 2593 89
+ 1375 1
= 2595 1405
imp 2596 89
imp 2594 2597
imp 2598 89
= 671 5
imp 2600 549
imp 2601 89
imp 2599 2602
imp 2590 2603
all 2604
all 2605
= 527 1436
imp 2607 89
all 2608
imp 2609 89
* 1405 117
+ 2611 17
= 2612 1436
imp 2613 89
imp 2610 2614
imp 2615 89
= 7 1436
imp 2617 89
all 2618
imp 2619 89
+ 1406 1
= 2621 1436
imp 2622 89
imp 2620 2623
imp 2624 89
imp 2625 551
imp 2616 2626
all 2627
all 2628
all 2629
v n10
= 533 2631
imp 2632 89
imp 531 2633
imp 2634 89
= 542 2631
imp 2636 89
imp 541 2637
imp 2638 89
imp 2639 551
imp 2635 2640
all 2641
all 2642
all 2643
all 2644
spec 558 283 794
spec 2645 132 2646
spec 2630 117 2647
spec 2606 5 2648
spec 2580 1 2649
spec 2554 17 2650
mp 2535 2651 794
mp 2517 2652 794
mp 2524 794 794
intro 2654
intro 2655
mp 2526 2653 2656
intro 2657
dne 2658
subst 2522 5 17 2659 794
intro 2660
mp 531 794 794
mp 2509 2662 794
intro 2663
mp 2517 2661 2664
mp 537 794 2665
intro 2666
gen 2667
mp 2511 794 2668
intro 2669
dne 2670
intro 2671
mp 2512 794 794
intro 2673
intro 2674
mp 2514 794 2675
intro 2676
dne 2677
mp 2512 2672 2678
intro 2679
mp 2093 794 794
intro 2681
intro 2682
mp 2514 794 2683
intro 2684
dne 2685
mp 2093 2680 2686
intro 2687
= 5 132
imp 1172 2689
imp 1177 2515
imp 2691 89
imp 2690 2692
mp 2691 794 794
intro 2694
intro 2695
mp 2693 794 2696
intro 2697
dne 2698
mp 1177 2699 794
mp 2515 2688 2700
intro 2701
mp 475 794 794
intro 2703
intro 2704
mp 477 794 2705
intro 2706
dne 2707
mp 475 2702 2708
intro 2709
mp 472 794 794
intro 2711
intro 2712
mp 477 794 2713
intro 2714
dne 2715
mp 472 2710 2716
intro 2717
mp 478 2718 794
mp 2507 794 2719
intro 2720
gen 2721
mp 480 2503 2722
intro 2723
dne 2724
intro 2725
intro 2726
intro 2727
gen 2728
gen 2729
gen 2730
gen 2731
mp 580 2496 2732
intro 2733
= 283 198
imp 2735 89
all 2736
spec 422 132 794
spec 2218 132 2219
mp 2208 2739 2227
intro 2662
intro 2741
mp 536 794 2742
intro 2743
dne 2744
mp 531 2740 2745
mp 1201 2738 2746
= 132 17
imp 547 89
imp 2748 2749
imp 2750 89
= 506 6
imp 2752 89
all 2753
imp 2754 89
* 198 132
+ 2756 117
= 2757 671
imp 2758 89
imp 2755 2759
imp 2760 89
* 198 17
+ 2762 5
= 2763 671
imp 2764 89
imp 178 2765
imp 2766 89
= 118 283
imp 2768 89
all 2769
imp 2770 89
= 1843 117
imp 2772 89
all 2773
imp 2774 89
+ 671 1
= 2776 5
imp 2777 89
all 2778
imp 2779 89
= 8 671
imp 2781 89
all 2782
imp 2783 89
= 283 1
imp 2784 2785
imp 2780 2786
spec 219 132 794
spec 2787 17 2788
= 527 173
imp 2790 89
all 2791
imp 2792 89
* 6 117
+ 2794 17
= 2795 1222
+ 58 132
= 2797 1222
= 8 132
imp 2799 89
all 2800
imp 2801 89
imp 2798 2802
imp 2796 2803
imp 2793 2804
= 506 429
imp 2806 89
all 2807
imp 2808 89
* 173 5
+ 2810 117
= 2811 1405
* 173 1
+ 2813 283
= 2814 1405
imp 2815 209
imp 2812 2816
imp 2809 2817
all 2818
+ 507 1
= 2820 505
imp 2821 89
all 2822
imp 2823 89
* 429 5
+ 2825 132
= 2826 1436
+ 434 17
= 2828 1436
imp 2829 209
imp 2827 2830
imp 2824 2831
all 2832
all 2833
= 513 2631
= 516 2631
imp 2836 209
imp 2835 2837
imp 511 2838
all 2839
all 2840
all 2841
v n11
= 513 2843
= 516 2843
imp 2845 209
imp 2844 2846
imp 511 2847
all 2848
all 2849
all 2850
all 2851
spec 525 671 794
spec 2852 1 2853
spec 2842 5 2854
spec 2834 117 2855
spec 2819 17 2856
spec 2805 132 2857
mp 178 2858 794
mp 2764 2859 794
mp 2758 2860 794
mp 2775 2789 2861
= 2820 173
imp 2863 89
all 2864
imp 2865 89
* 6 283
+ 2867 132
= 2868 1222
+ 58 17
= 2870 1222
imp 2871 2784
imp 2869 2872
imp 2866 2873
s 671
+ 2875 1
= 2876 429
imp 2877 89
all 2878
imp 2879 89
+ 2810 283
= 2881 1405
+ 2813 117
= 2883 1405
imp 2884 209
imp 2882 2885
imp 2880 2886
all 2887
s 1222
+ 2889 1
= 2890 505
imp 2891 89
all 2892
imp 2893 89
+ 2825 671
= 2895 1436
imp 2896 2830
imp 2894 2897
all 2898
all 2899
spec 2842 117 2854
spec 2900 5 2901
spec 2888 132 2902
spec 2874 17 2903
mp 2755 2904 794
mp 2758 2905 794
mp 2764 2906 794
mp 2771 2862 2907
mp 2748 794 2908
+ 2756 5
= 2757 2910
= 1770 42
imp 2912 2748
= 1844 13
imp 2914 2574
all 2915
spec 46 117 794
spec 2916 5 2917
spec 2913 2756 2918
= 2868 1
= 1222 1
= 2795 2870
refl 132
law 2923
subst 1196 132 17 2908 2924
refl 2763
law 2926
subst 2922 17 132 2925 2927
= 1 2795
subst 2929 2763 671 794 2927
subst 2921 2763 2910 2928 2930
subst 2920 671 2910 2931 794
mp 2911 2919 2932
mp 547 2909 2933
intro 2934
intro 2935
mp 2764 794 794
intro 2937
intro 2938
mp 2766 794 2939
intro 2940
dne 2941
mp 2764 2936 2942
intro 2943
mp 178 794 794
intro 2945
intro 2946
mp 2766 794 2947
intro 2948
dne 2949
mp 178 2944 2950
intro 2951
= 527 5
imp 2953 89
all 2954
imp 2955 89
+ 1681 17
= 2957 1222
imp 2958 89
imp 2956 2959
imp 2960 89
subst 2961 283 198 794 794
mp 2767 2952 2962
intro 2963
mp 2758 794 794
intro 2965
intro 2966
mp 2760 794 2967
intro 2968
dne 2969
mp 2758 2964 2970
intro 2971
mp 2755 794 794
intro 2973
intro 2974
mp 2760 794 2975
intro 2976
dne 2977
mp 2755 2972 2978
intro 2979
= 2820 5
imp 2981 89
all 2982
imp 2983 89
+ 1670 132
= 2985 1222
imp 2986 89
imp 2984 2987
imp 2988 89
subst 2989 283 198 794 794
mp 2761 2980 2990
mp 2751 794 2991
intro 2992
gen 2993
mp 2737 2747 2994
intro 2995
dne 2996
intro 2997
intro 2998
gen 2999
gen 3000
gen 3001
gen 3002
gen 3003
gen 3004
mp 559 2734 3005
intro 3006
* 507 17
+ 3008 132
s 3009
+ 3010 1
= 3011 3009
imp 3012 89
all 3013
imp 3014 89
spec 186 513 794
* 507 5
+ 3017 117
+ 3018 1
= 3019 3009
imp 3020 89
all 3021
imp 3022 89
= 3011 3018
imp 3024 89
all 3025
imp 3026 89
* 2875 117
+ 3028 283
s 3029
+ 3030 1
* 2875 17
+ 3032 132
= 3031 3033
imp 3034 89
all 3035
imp 3036 89
+ 3033 1
= 3038 5
imp 3039 89
all 3040
imp 3041 89
= 3031 5
imp 3043 89
all 3044
imp 3045 89
imp 3042 3046
imp 3037 3047
* 2889 132
+ 3049 671
s 3050
+ 3051 1
= 3052 17
imp 3053 89
all 3054
imp 3055 89
= 3052 5
imp 3057 89
all 3058
imp 3059 89
imp 113 3060
imp 3056 3061
all 3062
s 513
spec 130 3064 794
spec 3063 516 3065
spec 3048 513 3066
+ 3008 507
+ 3068 1
= 3069 3018
imp 3070 89
all 3071
imp 3072 89
= 3011 3068
imp 3074 89
all 3075
imp 3076 89
+ 3028 2875
= 3031 3078
imp 3079 89
all 3080
imp 3081 89
+ 3078 1
= 3083 5
imp 3084 89
all 3085
imp 3086 89
imp 3087 3046
imp 3082 3088
+ 512 505
spec 3063 3090 3065
spec 3089 516 3091
+ 3008 505
+ 3093 1
= 3094 3068
imp 3095 89
all 3096
imp 3097 89
= 3011 3093
imp 3099 89
all 3100
imp 3101 89
+ 3028 507
= 3031 3103
imp 3104 89
all 3105
imp 3106 89
+ 3103 1
= 3108 5
imp 3109 89
all 3110
imp 3111 89
imp 3112 3046
imp 3107 3113
+ 512 429
spec 3063 3115 3065
spec 3114 3090 3116
= 3064 3115
= 3010 1
imp 3119 3046
spec 115 3064 794
spec 3120 3115 3121
= 1 3093
addS 512 117
law 3124
refl 3115
law 3126
subst 3123 3115 3064 3125 3127
mp 3118 3122 3128
mp 3102 3117 3129
+ 3008 1
= 3131 3008
imp 3132 89
all 3133
imp 3134 89
+ 3028 1
= 3136 3028
imp 3137 89
all 3138
imp 3139 89
+ 3028 5
= 3108 3141
imp 3142 89
all 3143
imp 3144 89
imp 2984 3145
imp 3140 3146
+ 3049 1
= 3148 3049
imp 3149 89
all 3150
imp 3151 89
+ 3049 17
+ 3153 1
+ 3049 5
= 3154 3155
imp 3156 89
all 3157
imp 3158 89
imp 113 3159
imp 3152 3160
all 3161
s 1405
* 3163 283
+ 3164 1
= 3165 117
imp 3166 89
all 3167
imp 3168 89
+ 3164 17
+ 3170 1
= 3171 140
imp 3172 89
all 3173
imp 3174 89
imp 113 3175
imp 3169 3176
all 3177
all 3178
spec 149 512 794
spec 3179 512 3180
spec 3162 429 3181
spec 3147 505 3182
spec 97 512 794
mp 3135 3183 3184
mp 511 3185 794
mp 3098 3130 3186
mp 3077 3092 3187
+ 3017 1
= 3189 3018
imp 3190 89
all 3191
imp 3192 89
= 3069 3017
imp 3194 89
all 3195
imp 3196 89
= 3083 3032
imp 3198 89
all 3199
imp 3200 89
+ 3032 1
= 3202 5
imp 3203 89
all 3204
imp 3205 89
imp 3206 3087
imp 3201 3207
+ 3049 2889
+ 3209 1
= 3210 17
imp 3211 89
all 3212
imp 3213 89
= 3210 5
imp 3215 89
all 3216
imp 3217 89
imp 113 3218
imp 3214 3219
all 3220
spec 130 3090 794
spec 3221 515 3222
spec 3208 516 3223
* 507 173
+ 3225 1
= 3226 3017
imp 3227 89
all 3228
imp 3229 89
= 3069 3225
imp 3231 89
all 3232
imp 3233 89
* 2875 429
= 3083 3235
imp 3236 89
all 3237
imp 3238 89
+ 3235 1
= 3240 5
imp 3241 89
all 3242
imp 3243 89
imp 3244 3087
imp 3239 3245
* 505 6
spec 3221 3247 3222
spec 3246 515 3248
= 3090 3247
= 3068 1
imp 3251 3087
spec 115 3090 794
spec 3252 3247 3253
= 1 3225
mulS 505 5
law 3256
refl 3247
law 3258
subst 3255 3247 3090 3257 3259
mp 3250 3254 3260
mp 3234 3249 3261
= 2820 507
imp 3263 89
all 3264
imp 3265 89
= 2876 2875
imp 3267 89
all 3268
imp 3269 89
* 2875 5
= 3240 3271
imp 3272 89
all 3273
imp 3274 89
imp 2956 3275
imp 3270 3276
= 2890 2889
imp 3278 89
all 3279
imp 3280 89
* 2889 17
+ 3282 1
* 2889 5
= 3283 3284
imp 3285 89
all 3286
imp 3287 89
imp 113 3288
imp 3281 3289
all 3290
+ 3163 1
= 3292 117
imp 3293 89
all 3294
imp 3295 89
* 3163 17
+ 3297 1
= 3298 153
imp 3299 89
all 3300
imp 3301 89
imp 113 3302
imp 3296 3303
all 3304
all 3305
spec 162 505 794
spec 3306 505 3307
spec 3291 6 3308
spec 3277 1 3309
spec 97 505 794
mp 3266 3310 3311
mp 191 3312 794
mp 3230 3262 3313
mp 3197 3224 3314
= 516 516
spec 3191 17 794
refl 516
law 3318
mp 3316 3317 3319
intro 3320
mp 3193 3315 3321
mp 3073 3188 3322
mp 3027 3067 3323
= 516 513
= 3018 1
imp 3326 3042
spec 115 516 794
spec 3327 513 3328
= 1 3009
refl 513
law 3331
subst 3330 513 283 794 3332
subst 3326 283 513 3333 794
mp 3325 3329 3334
mp 3023 3324 3335
mp 3015 3016 3336
intro 3337
imp 209 89
spec 374 1 794
spec 373 5 3340
mp 3339 3341 794
mp 191 3338 3342
intro 3343
dne 3344
intro 3345
intro 3346
intro 3347
gen 3348
gen 3349
gen 3350
gen 3351
gen 3352
gen 3353
mp 526 3007 3354
intro 3355
imp 2262 89
imp 1172 196
imp 546 89
all 3359
imp 3360 89
imp 1177 3361
imp 3362 89
imp 3358 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
spec 3366 5 794
imp 478 2428
imp 546 2355
all 3371
imp 1219 2369
all 3373
all 3374
spec 489 117 794
spec 3375 17 3376
spec 3372 5 3377
spec 3370 1 3378
mp 452 3379 794
mp 485 3369 3380
intro 3381
mp 3368 794 3382
intro 3383
gen 3384
mp 454 794 3385
intro 3386
dne 3387
mp 3357 794 3388
intro 3389
gen 3390
mp 457 1168 3391
intro 3392
dne 3393
mp 502 794 3394
intro 3395
= 0 0
imp 196 3397
* 5 0
+ 3399 1
= 3400 17
imp 3401 89
imp 372 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 225 3407
imp 3408 89
imp 3398 3409
imp 3410 89
spec 500 0 794
intro 1163
mp 3398 794 3413
mp 3408 3414 1287
intro 3415
mp 3411 3412 3416
intro 3417
mp 502 794 3418
intro 3419
mp 197 3396 3420
intro 3421
dne 3422
gen 3423
gen 3424
mp 504 3356 3425
intro 3426
mp 464 794 1334
spec 479 1 794
mp 452 3429 794
intro 3430
intro 3431
mp 482 3428 3432
intro 3433
intro 3434
gen 3435
gen 3436
gen 3437
gen 3438
mp 490 3427 3439
intro 3440
spec 422 1 794
mp 225 3442 794
imp 2256 89
all 3444
imp 3445 89
imp 2269 89
all 3447
imp 3448 89
subst 587 5 198 794 1274
= 7 173
imp 3451 89
all 3452
imp 3453 89
+ 2813 5
= 3455 132
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 3454 3460
imp 3461 89
imp 3462 89
all 3463
spec 446 1 794
spec 445 17 3465
= 7 505
imp 3467 89
all 3468
imp 3469 89
+ 2825 1
= 3471 283
imp 3472 89
imp 3470 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
= 7 507
imp 3482 89
all 3483
imp 3484 89
+ 512 1
= 3486 671
imp 3487 89
imp 3485 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
spec 3494 1 794
= 174 429
imp 3498 89
all 3499
imp 3500 89
imp 3501 3457
imp 3502 89
spec 3476 5 794
mp 3501 794 794
mp 3456 3505 794
intro 3506
mp 3503 3504 3507
intro 3508
mp 3478 3497 3509
intro 3510
mp 3496 794 3511
intro 3512
gen 3513
mp 3458 794 3514
intro 3515
dne 3516
intro 3517
mp 3459 794 794
intro 3519
intro 3520
mp 3461 794 3521
intro 3522
dne 3523
mp 3459 3518 3524
intro 3525
mp 3454 794 794
intro 3527
intro 3528
mp 3461 794 3529
intro 3530
dne 3531
mp 3454 3526 3532
intro 3533
mp 3462 3534 794
mp 3481 794 3535
intro 3536
gen 3537
mp 3464 3466 3538
intro 3539
dne 3540
subst 3449 198 5 3450 3541
mp 3446 794 3542
intro 3543
gen 3544
mp 201 3443 3545
intro 3546
dne 3547
intro 3548
gen 3549
gen 3550
mp 461 3441 3551
intro 3552
= 435 173
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 433 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 445 3563
all 3564
= 3455 0
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
imp 3454 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
ind 445
+ 58 0
= 3577 0
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
imp 427 3582
imp 3583 89
spec 3573 0 794
spec 427 1 794
mp 427 794 3586
* 198 0
+ 3588 0
= 3589 0
spec 3579 0 794
* 6 0
+ 3592 0
= 3593 1
mul0 198
law 3595
add0 3588
law 3597
subst 3594 3588 0 3596 3598
mp 3590 3591 3599
intro 3600
mp 3581 3587 3601
intro 3602
mp 3584 3585 3603
intro 3604
mp 3575 3576 3605
+ 515 5
= 3607 429
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
imp 3470 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
mp 439 794 794
intro 3618
intro 3619
mp 441 794 3620
intro 3621
dne 3622
* 507 1
+ 3624 5
= 3625 505
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
imp 3485 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
= 6 429
imp 3636 89
s 173
+ 3638 1
= 3639 505
imp 3640 89
all 3641
imp 3642 89
+ 515 173
= 3644 429
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
imp 3643 3649
imp 3650 89
spec 3633 6 794
= 174 505
imp 3653 89
all 3654
imp 3655 89
= 173 1
imp 3657 89
s 429
+ 3659 1
= 3660 5
imp 3661 89
all 3662
imp 3663 89
imp 3658 3664
imp 2956 3665
spec 215 6 794
spec 3666 429 3667
mp 3656 3668 794
mp 3637 3669 794
mp 3643 794 3670
+ 434 6
= 3672 173
spec 3646 1 794
+ 512 173
= 3675 1
s 435
+ 512 17
s 3678
= 3679 198
refl 3677
law 3681
subst 3680 435 17 794 3682
addS 434 5
law 3684
subst 3676 3677 173 3683 3685
mp 3673 3674 3686
intro 3687
mp 3648 3671 3688
intro 3689
mp 3651 3652 3690
intro 3691
mp 3635 794 3692
intro 3693
+ 515 0
= 3695 429
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
imp 2212 3700
imp 3701 89
spec 3633 0 794
spec 427 117 794
mp 2212 794 3704
* 429 198
+ 3706 0
= 3707 173
spec 3697 198 794
+ 3247 0
= 3710 1
+ 434 429
= 3090 1
+ 64 1
+ 64 173
= 3714 3715
= 1 505
= 1 173
refl 6
law 3719
subst 3718 6 429 794 3720
refl 429
law 3722
subst 3717 429 6 3721 3723
+ 58 6
refl 3725
law 3726
subst 3716 6 429 3724 3727
subst 3713 3672 173 3686 3728
mulS 429 1
law 3730
add0 3706
law 3732
subst 3711 3706 3712 3731 3733
subst 3711 3712 173 3729 3734
mp 3708 3709 3735
intro 3736
mp 3699 3705 3737
intro 3738
mp 3702 3703 3739
intro 3740
mp 3635 794 3741
intro 3742
mp 3637 3694 3743
intro 3744
dne 3745
mp 3635 794 3746
intro 3747
gen 3748
mp 438 3623 3749
intro 3750
dne 3751
intro 3752
mp 433 794 794
intro 3754
intro 3755
mp 441 794 3756
intro 3757
dne 3758
mp 433 3753 3759
mp 3617 794 3760
intro 3761
gen 3762
mp 444 794 3763
intro 3764
dne 3765
intro 3766
gen 3767
mp 3565 3606 3768
gen 3769
mp 447 3553 3770
intro 3771
gen 1318
mp 428 3772 3773
intro 3774
spec 203 1 794
mp 197 3776 1285
intro 3777
gen 3778
mp 423 3775 3779
intro 3780
= 673 2127
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
+ 132 1377
= 1472 3789
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
+ 283 1375
= 3797 3789
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
all 3802
+ 283 1408
= 1493 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
+ 1405 1437
+ 671 1439
= 3812 3813
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
* 1405 138
+ 1222 3821
= 3822 3804
imp 3823 89
all 3824
imp 3825 89
spec 3818 140 794
* 1222 140
+ 671 3828
* 1222 25
+ 132 3830
= 3829 3831
spec 3824 25 794
= 3822 1
* 1222 117
+ 671 3835
+ 3836 1375
* 1405 132
+ 1222 3838
* 1405 17
+ 3839 3840
= 3841 1
+ 283 1501
+ 3843 1375
+ 671 2611
+ 3845 3840
= 3846 1
+ 3797 1501
+ 671 3840
+ 3849 2611
= 3850 1
+ 3789 1501
+ 1550 2611
= 3853 1
* 1 1222
+ 1988 132
+ 3855 3856
* 1405 140
+ 283 3858
= 1 3859
= 3859 1
+ 3855 1988
+ 132 3862
* 5 1405
* 117 1405
+ 3864 3865
+ 283 3866
= 3867 1
+ 132 1988
+ 3855 3869
+ 283 3865
+ 3864 3871
+ 3864 1
= 3872 3873
spec 1845 1988 1846
refl 3870
law 3876
subst 3874 3869 3856 3875 3877
+ 283 3873
+ 3864 1843
= 3879 3880
+ 671 8
+ 5 2776
= 3882 3883
all 3884
spec 34 132 794
spec 3885 3855 3886
spec 3881 1988 3887
subst 3868 3870 3857 3878 3888
= 3859 1843
= 3858 1
* 1222 42
* 1405 376
= 3893 1
+ 1377 1501
+ 1406 2611
= 3896 1
+ 3855 1501
+ 3864 2611
= 3899 3873
* 1 1405
= 1408 3901
spec 66 1222 794
spec 3902 17 3903
refl 3898
law 3905
subst 3900 1501 1988 3904 3906
+ 1 2611
= 3896 3908
spec 3902 1 3903
refl 3895
law 3911
subst 3909 1377 3855 3910 3912
subst 3897 3898 3862 3907 3913
* 1405 8
+ 1406 1408
= 3915 3916
* 1436 8
+ 1437 1439
= 3918 3919
all 3920
spec 74 1222 794
spec 3921 1 3922
spec 3917 17 3923
subst 3894 3895 3862 3914 3924
= 3858 1408
+ 1 117
= 118 3927
spec 15 17 794
spec 3928 1 3929
refl 3830
law 3931
subst 3926 25 42 3930 3932
subst 3891 3892 3862 3925 3933
refl 3831
law 3935
subst 3890 3830 3862 3934 3936
subst 3861 3863 3857 3889 3937
subst 3860 3831 3857 3938 3936
+ 3855 132
+ 3940 1988
+ 3864 283
+ 3942 3865
= 3943 1
+ 3942 1
= 3945 3880
* 17 1436
+ 3947 5
+ 3948 1
+ 3947 8
= 3949 3950
all 3951
spec 23 3855 794
spec 3952 132 3953
spec 3946 1988 3954
subst 3944 3870 3857 3878 3955
+ 3940 1501
+ 3942 2611
= 3958 3945
refl 3957
law 3960
subst 3959 1501 1988 3904 3961
= 3853 3908
= 1550 1
+ 132 3855
spec 1845 3855 1846
= 1550 1843
refl 3789
law 3968
subst 3967 1377 3855 3910 3969
subst 3964 3965 3940 3966 3970
refl 3852
law 3972
subst 3963 3789 3940 3971 3973
subst 3854 3957 3941 3962 3974
subst 3854 3941 3857 3956 3975
subst 3854 3857 3831 3939 3976
= 3850 3908
refl 3848
law 3979
subst 3978 3797 3789 794 3980
subst 3851 3852 3831 3977 3981
* 5 1222
+ 1988 283
+ 3983 3984
= 1 3850
+ 3983 283
+ 3987 1988
* 17 1405
+ 3989 671
+ 3990 3865
= 3991 1
+ 283 1988
+ 3983 3993
+ 671 3865
+ 3989 3995
+ 3989 1
= 3996 3997
+ 1 671
= 2776 3999
spec 15 283 794
spec 4000 1988 4001
refl 3994
law 4003
subst 3998 3993 3984 4002 4004
+ 3990 1
+ 3989 2776
= 4006 4007
* 117 1436
+ 4009 5
+ 4010 1
+ 4009 8
= 4011 4012
all 4013
spec 23 3983 794
spec 4014 283 4015
spec 4008 1988 4016
subst 3992 3994 3985 4005 4017
+ 3987 1501
+ 3990 2611
= 4020 4006
refl 4019
law 4022
subst 4021 1501 1988 3904 4023
= 3849 1
+ 283 3983
spec 4000 3983 4001
= 3849 2776
spec 3902 5 3903
refl 3797
law 4030
subst 4028 1375 3983 4029 4031
subst 4025 4026 3987 4027 4032
subst 3978 3797 3987 4033 3980
subst 3851 4019 3988 4024 4034
subst 3851 3988 3985 4018 4035
subst 3986 3848 3985 4036 3980
+ 3984 3983
+ 3865 671
+ 4039 3989
= 4040 1
+ 1988 3987
+ 3865 3997
+ 3865 1
+ 3989 4044
= 4043 4045
* 132 1436
+ 4047 8
+ 4047 1
+ 5 4049
= 4048 4050
all 4051
spec 34 1988 794
spec 4052 3983 4053
spec 4046 283 4054
+ 1988 4026
+ 671 3989
+ 3865 4057
= 4058 4044
refl 4056
law 4060
subst 4059 4026 3987 4027 4061
+ 4039 1
+ 3865 2776
= 4063 4064
+ 4047 5
+ 4066 1
= 4067 4048
all 4068
spec 23 1988 794
spec 4069 283 4070
spec 4065 3983 4071
subst 4041 4056 4042 4062 4072
subst 4041 4042 3985 4055 4073
+ 3984 1375
+ 4039 3840
= 4076 4063
refl 4075
law 4078
subst 4077 1375 3983 4029 4079
+ 1 3840
= 3846 4081
= 3845 1
= 3845 2776
refl 3843
law 4085
subst 4084 1501 1988 3904 4086
subst 4083 3993 3984 4002 4087
refl 3844
law 4089
subst 4082 3843 3984 4088 4090
subst 3847 4075 4038 4080 4091
subst 3847 4038 3985 4074 4092
subst 3847 3985 3848 4037 4093
subst 3847 3848 3831 3982 4094
= 3841 4081
refl 3837
law 4097
subst 4096 3836 3843 794 4098
subst 3842 3844 3831 4095 4099
+ 2040 671
+ 3983 4101
= 1 3841
+ 4101 3983
* 132 1405
+ 4105 1222
+ 4106 3989
= 4107 1
+ 3983 671
+ 2040 4109
+ 4105 3997
+ 4105 1
+ 3989 4112
= 4111 4113
* 283 1436
+ 4115 8
+ 4115 1
+ 5 4117
= 4116 4118
all 4119
spec 34 2040 794
spec 4120 3983 4121
spec 4114 671 4122
+ 671 3983
+ 2040 4124
+ 1222 3989
+ 4105 4126
= 4127 4112
+ 1222 1
+ 1 1222
= 4129 4130
spec 15 671 794
spec 4131 3983 4132
refl 4125
law 4134
subst 4128 4124 4109 4133 4135
+ 4106 1
+ 4105 4129
= 4137 4138
+ 4115 5
+ 4140 1
= 4141 4116
all 4142
spec 23 2040 794
spec 4143 671 4144
spec 4139 3983 4145
subst 4108 4125 4110 4136 4146
subst 4108 4110 4102 4123 4147
+ 4101 1375
+ 4106 3840
= 4150 4137
refl 4149
law 4152
subst 4151 1375 3983 4029 4153
= 3839 1
+ 671 2040
spec 4131 2040 4132
= 3839 4129
spec 3902 117 3903
refl 3836
law 4160
subst 4158 3835 2040 4159 4161
subst 4155 4156 4101 4157 4162
subst 4096 3836 4101 4163 4098
subst 3842 4149 4104 4154 4164
subst 3842 4104 4102 4148 4165
subst 4103 3837 4102 4166 4098
+ 3983 2040
+ 671 4168
+ 3989 4105
+ 1222 4170
= 4171 1
+ 3983 4156
+ 1222 4105
+ 3989 4174
= 4175 3997
refl 4173
law 4177
subst 4176 4156 4101 4157 4178
+ 1222 3997
+ 3989 4129
= 4180 4181
+ 1405 8
+ 1405 1
+ 5 4184
= 4183 4185
all 4186
spec 34 671 794
spec 4187 3983 4188
spec 4182 2040 4189
subst 4172 4173 4102 4179 4190
= 3822 4129
= 3821 1
* 1222 376
* 1405 282
= 4195 1
+ 1375 3835
+ 3840 3838
= 4198 1
+ 3983 3835
+ 3989 3838
= 4201 3997
refl 4200
law 4203
subst 4202 3835 2040 4159 4204
+ 1 3838
= 4198 4206
refl 4197
law 4208
subst 4207 1375 3983 4029 4209
subst 4199 4200 4168 4205 4210
* 1405 25
+ 3840 1408
= 4212 4213
spec 3921 5 3922
spec 4214 117 4215
subst 4196 4197 4168 4211 4216
= 3821 1408
spec 1771 5 1772
refl 3828
law 4220
subst 4218 140 376 4219 4221
subst 4193 4194 4168 4217 4222
refl 3829
law 4224
subst 4192 3828 4168 4223 4225
subst 3834 4169 4102 4191 4226
subst 3834 4102 3837 4167 4227
subst 3834 3837 3831 4100 4228
mp 3832 3833 4229
intro 4230
mp 3826 3827 4231
intro 4232
mp 3820 794 4233
intro 4234
gen 4235
mp 3800 794 4236
intro 4237
dne 4238
mp 3811 794 4239
intro 4240
gen 4241
mp 3803 794 4242
intro 4243
dne 4244
mp 3796 794 4245
intro 4246
gen 4247
mp 300 794 4248
intro 4249
dne 4250
mp 3788 794 4251
intro 4252
gen 4253
mp 303 794 4254
intro 4255
dne 4256
intro 4257
intro 4258
gen 4259
gen 4260
gen 4261
gen 4262
mp 421 3781 4263
intro 4264
= 8 117
imp 4266 89
all 4267
imp 4268 89
imp 4269 548
imp 126 4270
spec 219 5 794
spec 4271 1 4272
+ 5 132
= 527 4274
imp 4275 89
all 4276
imp 4277 89
imp 4278 126
imp 415 4279
+ 5 283
= 174 4281
imp 4282 89
all 4283
imp 4284 89
imp 4285 113
imp 691 4286
all 4287
spec 384 17 794
spec 4288 5 4289
spec 4280 1 4290
mp 320 4291 794
= 118 376
imp 4293 89
all 4294
imp 4295 89
= 527 132
imp 4297 89
all 4298
imp 4299 89
= 133 5
imp 4301 89
all 4302
imp 4303 89
imp 4304 2956
imp 4300 4305
= 506 17
imp 4307 89
all 4308
imp 4309 89
imp 113 2216
imp 4310 4311
all 4312
spec 130 6 794
spec 4313 17 4314
spec 4306 42 4315
mp 389 4316 794
spec 4294 1 794
mp 2389 4318 3930
intro 4319
mp 4296 4317 4320
mp 380 4292 4321
mp 113 4273 4322
= 7 286
imp 4324 89
all 4325
imp 4326 89
= 174 4274
imp 4328 89
all 4329
imp 4330 89
imp 4331 113
imp 408 4332
spec 4288 1 4289
spec 4333 5 4334
+ 17 284
+ 132 287
= 4336 4337
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 415 4344
+ 17 672
= 4346 2127
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 691 4353
all 4354
spec 332 17 794
spec 4355 5 4356
spec 4345 1 4357
mp 320 4358 794
mp 329 4335 4359
= 118 286
imp 4361 89
all 4362
imp 4363 89
imp 4304 191
imp 2093 4365
+ 5 17
imp 113 2956
imp 2089 4368
all 4369
spec 130 198 794
spec 4370 17 4371
spec 4366 4367 4372
mp 393 4373 794
= 18 4367
spec 4362 5 794
spec 3928 5 3929
mp 4375 4376 4377
intro 4378
mp 4364 4374 4379
mp 4327 4360 4380
mp 209 4323 4381
intro 4382
intro 4383
intro 4384
gen 4385
gen 4386
gen 4387
mp 399 4265 4388
intro 4389
= 174 17
imp 4391 89
all 4392
imp 4393 89
spec 186 5 794
+ 376 1
= 4396 17
imp 4397 89
all 4398
imp 4399 89
= 527 282
imp 4401 89
all 4402
imp 4403 89
+ 282 1
= 4405 5
imp 4406 89
all 4407
imp 4408 89
imp 4409 2956
imp 4404 4410
spec 4313 42 4314
spec 4411 5 4412
mp 380 4413 794
imp 191 4409
imp 408 4415
+ 17 283
+ 4417 1
= 4418 5
imp 4419 89
all 4420
imp 4421 89
imp 191 4422
imp 691 4423
all 4424
spec 367 17 794
spec 4425 1 4426
spec 4416 5 4427
mp 329 4428 4359
imp 126 89
imp 4430 393
spec 374 5 794
spec 4431 1 4432
mp 205 4433 794
mp 372 4429 4434
mp 4400 4414 4435
mp 4394 4395 4436
intro 4437
dne 4438
intro 4439
intro 4440
gen 4441
gen 4442
gen 4443
mp 385 4390 4444
intro 4445
imp 1043 89
spec 215 1 794
spec 214 5 4448
imp 4430 4269
spec 211 5 794
spec 4450 1 4451
mp 205 4452 794
mp 209 4449 4453
imp 548 126
spec 115 5 794
spec 4455 1 4456
subst 1043 1 5 794 1282
mp 109 4457 4458
mp 113 794 4459
intro 4460
mp 4447 4454 4461
intro 4462
gen 4463
gen 4464
mp 375 4446 4465
intro 4466
= 25 173
imp 4468 89
all 4469
imp 4470 89
= 118 429
imp 4472 89
all 4473
imp 4474 89
imp 2956 126
imp 4475 4476
= 133 17
imp 4478 89
all 4479
imp 4480 89
imp 113 4304
imp 4481 4482
all 4483
spec 130 5 794
spec 4484 6 4485
spec 4477 1 4486
spec 107 5 794
mp 4471 4487 4488
mp 191 4489 794
+ 117 132
+ 4491 1
= 4492 17
imp 4493 89
all 4494
imp 4495 89
= 164 17
imp 4497 89
all 4498
imp 4499 89
= 4492 140
imp 4501 89
all 4502
imp 4503 89
+ 132 283
+ 4505 1
= 4506 138
imp 4507 89
all 4508
imp 4509 89
= 139 5
imp 4511 89
all 4512
imp 4513 89
= 4506 5
imp 4515 89
all 4516
imp 4517 89
imp 4514 4518
imp 4510 4519
+ 283 671
+ 4521 1
= 4522 17
imp 4523 89
all 4524
imp 4525 89
= 4522 5
imp 4527 89
all 4528
imp 4529 89
imp 113 4530
imp 4526 4531
all 4532
spec 130 286 794
spec 4533 25 4534
spec 4520 5 4535
= 118 117
imp 4537 89
all 4538
imp 4539 89
= 133 132
imp 4541 89
all 4542
imp 4543 89
= 1843 5
imp 4545 89
all 4546
imp 4547 89
+ 132 5
= 4506 4549
imp 4550 89
all 4551
imp 4552 89
imp 4548 4553
imp 4544 4554
= 1843 283
imp 4556 89
all 4557
imp 4558 89
+ 283 17
+ 4560 1
+ 283 5
= 4561 4562
imp 4563 89
all 4564
imp 4565 89
imp 113 4566
imp 4559 4567
all 4568
= 2776 117
imp 4570 89
all 4571
imp 4572 89
+ 671 17
+ 4574 1
= 4575 140
imp 4576 89
all 4577
imp 4578 89
imp 113 4579
imp 4573 4580
all 4581
all 4582
spec 149 17 794
spec 4583 17 4584
spec 4569 117 4585
spec 4555 1 4586
spec 97 17 794
mp 4540 4587 4588
= 312 5
imp 4590 89
all 4591
imp 4592 89
= 287 5
imp 4594 89
all 4595
imp 4596 89
imp 197 4548
imp 4597 4598
spec 239 117 794
spec 4599 1 4600
+ 138 287
= 296 4602
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 4593
imp 4593 4609
imp 4611 89
imp 4610 4612
+ 4560 674
= 673 4614
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 4597
imp 4597 4621
imp 4623 89
imp 4622 4624
imp 4625 89
+ 117 1375
+ 342 1377
= 4627 4628
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
= 674 5
imp 4636 89
all 4637
imp 4638 89
imp 4635 4639
imp 4639 4635
imp 4641 89
imp 4640 4642
imp 4643 89
all 4644
spec 357 117 794
spec 4645 17 4646
spec 4626 1 4647
mp 4610 794 794
intro 4649
intro 4650
mp 4613 4648 4651
intro 4652
dne 4653
= 673 684
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
= 1 140
refl 25
law 4663
subst 4662 25 5 794 4664
subst 4661 5 25 4665 794
mp 4609 4654 4666
mp 4593 4601 4667
mp 197 4668 794
mp 4304 4589 4669
mp 4504 4536 4670
= 140 1
imp 4672 4514
spec 115 25 794
spec 4673 5 4674
mp 110 4675 794
mp 4500 4671 4676
intro 4677
imp 2216 2575
spec 194 17 794
spec 4679 5 4680
mp 2089 4681 794
+ 17 0
= 2300 1
= 2300 118
refl 4683
law 4686
subst 4685 0 1 1283 4687
subst 4684 25 5 794 4688
= 1 2300
add0 17
law 4691
subst 4690 4683 17 4692 4687
subst 2523 4683 5 4689 4693
mp 37 4682 4694
intro 4695
mp 197 4678 4696
mp 4496 794 4697
intro 4698
gen 4699
mp 112 4490 4700
intro 4701
dne 4702
intro 4703
intro 4704
gen 4705
gen 4706
gen 4707
mp 368 4467 4708
intro 4709
+ 0 312
= 321 4711
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
+ 0 287
= 4336 4719
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4726 4593
spec 280 17 794
spec 4727 1 4728
+ 342 310
+ 2300 312
= 4730 4731
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
+ 286 284
+ 4683 287
= 4739 4740
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
= 400 4719
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4747 4754
+ 282 672
+ 286 674
= 4756 4757
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 2134
all 4765
+ 282 1375
+ 286 1377
= 4767 4768
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4775 1539
all 4776
all 4777
spec 308 17 794
spec 4778 1 4779
spec 4766 0 4780
spec 4755 5 4781
+ 132 117
+ 4783 284
= 4784 401
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
+ 5 0
= 1 4683
add0 5
law 4794
refl 4792
law 4796
subst 4793 4792 5 4795 4797
refl 8
law 4799
spec 4345 8 4357
mp 350 4801 794
subst 4344 8 8 4800 4802
subst 4791 5 4792 4798 4803
mp 4738 4782 4804
mp 4718 4729 4805
intro 4806
mp 351 794 4807
= 4730 322
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
+ 4783 287
= 4336 4816
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4791 4823
spec 4355 8 4356
spec 4824 5 4825
+ 132 0
+ 4827 287
= 4336 4828
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4754 4747
imp 2134 4764
all 4837
imp 1539 4775
all 4839
all 4840
spec 337 17 794
spec 4841 1 4842
spec 4838 0 4843
spec 4836 5 4844
imp 4593 4726
spec 340 17 794
spec 4846 1 4847
mp 259 4848 794
mp 4718 4845 4849
subst 4835 8 8 4800 4850
subst 4791 4792 5 4795 4851
mp 4815 4826 4852
intro 4853
mp 352 4808 4854
intro 4855
gen 4856
gen 4857
gen 4858
mp 358 4710 4859
intro 4860
= 311 4711
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
+ 17 2296
= 4869 271
imp 4870 89
all 4871
imp 4872 89
spec 4866 0 794
+ 5 2289
+ 0 70
= 4875 4876
spec 4871 1 794
= 4869 1
= 153 1
+ 0 153
= 1 4881
= 4881 1
+ 0 1655
spec 3 1655 794
= 4881 2
refl 4876
law 4887
subst 4886 70 1655 1705 4888
subst 4883 4884 1655 4885 4889
subst 4882 4876 1655 4890 4888
subst 4880 1655 4876 4891 1705
= 1 153
refl 70
law 4894
subst 4893 70 5 794 4895
subst 548 70 4876 4892 4896
= 4869 25
refl 4875
law 4899
subst 4898 2289 0 2305 4900
subst 4879 4792 5 4795 4901
subst 4879 5 4876 4897 4902
mp 4877 4878 4903
intro 4904
mp 4873 4874 4905
intro 4906
mp 4868 794 4907
intro 4908
gen 4909
mp 235 794 4910
intro 4911
dne 4912
intro 4913
gen 4914
gen 4915
mp 341 4861 4916
intro 4917
+ 117 283
+ 4919 672
+ 4491 674
= 4920 4921
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
+ 132 671
+ 4929 1375
+ 4505 1377
= 4930 4931
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
+ 4919 1481
= 4939 4921
imp 4940 89
all 4941
imp 4942 89
spec 4936 5 794
spec 4941 1 794
= 4939 1
+ 17 296
+ 117 1634
= 4948 1
+ 17 297
+ 117 1638
= 4951 1
+ 1670 286
+ 4491 672
= 1 4954
= 4954 1
+ 286 1670
+ 4491 1672
= 4958 1
+ 17 1715
+ 117 1755
+ 1672 118
= 4961 4962
+ 132 8
+ 5 133
= 4964 4965
all 4966
spec 34 17 794
spec 4967 1670 4968
spec 4963 117 4969
+ 17 1769
+ 132 1672
+ 117 4972
= 4973 118
refl 4971
law 4975
subst 4974 1769 1715 1773 4976
+ 117 133
= 4492 4978
+ 4549 1
= 4980 4964
all 4981
spec 23 17 794
spec 4982 117 4983
spec 4979 1670 4984
subst 4959 4971 4960 4977 4985
subst 4959 4960 4953 4970 4986
= 4954 4492
refl 288
law 4989
subst 4988 287 1670 1683 4990
subst 4956 4957 4953 4987 4991
subst 4955 288 4953 4992 4990
= 4951 118
refl 4950
law 4995
subst 4994 297 1715 1778 4996
subst 4952 4960 4953 4970 4997
subst 4952 4953 288 4993 4998
= 4948 118
refl 4947
law 5001
subst 5000 296 297 794 5002
subst 4949 4950 288 4999 5003
+ 1792 282
= 1 4948
+ 17 1793
+ 117 1834
+ 1795 118
= 5008 5009
spec 4967 1792 4968
spec 5010 132 5011
subst 5000 296 1793 1853 5002
subst 4949 5007 5005 5012 5013
subst 5006 4947 5005 5014 5002
+ 282 1792
+ 4919 1795
= 5017 1
+ 17 1842
+ 283 1795
+ 117 5020
= 5021 118
refl 5019
law 5023
subst 5022 1842 1793 1847 5024
+ 4919 1
+ 117 1843
= 5026 5027
spec 4982 132 4983
spec 5028 1792 5029
subst 5018 5019 5007 5025 5030
subst 5018 5007 5005 5012 5031
= 4939 5026
refl 285
law 5034
subst 5033 284 1792 1849 5035
subst 4946 5016 5005 5032 5036
subst 4946 5005 4947 5015 5037
subst 4946 4947 288 5004 5038
mp 289 4945 5039
intro 5040
mp 4943 4944 5041
intro 5042
mp 4938 794 5043
intro 5044
gen 5045
mp 300 794 5046
intro 5047
dne 5048
mp 4928 794 5049
intro 5050
gen 5051
mp 303 794 5052
intro 5053
dne 5054
intro 5055
gen 5056
gen 5057
gen 5058
gen 5059
mp 338 4918 5060
intro 5061
= 400 4337
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
+ 283 674
= 1638 5070
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
spec 5075 1 794
= 313 311
spec 5064 5 794
+ 132 1483
= 1 5081
refl 311
law 5083
subst 5082 311 313 794 5084
mp 5079 5080 5085
intro 5086
mp 5066 5078 5087
intro 5088
mp 5077 794 5089
intro 5090
gen 5091
mp 316 794 5092
intro 5093
dne 5094
mp 5069 794 5095
intro 5096
gen 5097
mp 319 794 5098
intro 5099
dne 5100
intro 5101
gen 5102
gen 5103
gen 5104
mp 333 5062 5105
intro 5106
= 1634 675
imp 5108 89
all 5109
imp 5110 89
spec 1478 5 794
spec 5109 1 794
= 4947 4950
+ 1 1634
+ 1 1638
= 5115 5116
= 1634 1638
imp 5117 5118
+ 1 3836
= 5120 13
= 3836 5
imp 5121 5122
all 5123
spec 46 296 794
spec 5124 297 5125
spec 5119 17 5126
= 1 4951
subst 5128 4950 4953 4998 4996
subst 4956 4953 4950 5129 4992
subst 4946 288 4950 5130 794
= 1 4939
subst 5132 285 5005 5037 5035
subst 4949 5005 285 5133 5014
subst 4949 285 4950 5131 5134
mp 5114 5127 5135
mp 298 5113 5136
intro 5137
mp 5111 5112 5138
intro 5139
mp 1480 794 5140
intro 5141
gen 5142
mp 291 794 5143
intro 5144
dne 5145
mp 682 794 5146
intro 5147
gen 5148
mp 294 794 5149
intro 5150
dne 5151
intro 5152
gen 5153
gen 5154
gen 5155
gen 5156
mp 309 5107 5157
intro 5158
= 312 117
imp 5160 89
all 5161
imp 5162 89
+ 117 151
= 312 5164
imp 5165 89
all 5166
imp 5167 89
= 312 151
imp 5169 89
all 5170
imp 5171 89
= 287 4549
imp 5173 89
all 5174
imp 5175 89
= 287 132
imp 5177 89
all 5178
imp 5179 89
imp 5176 5180
imp 4597 5181
= 674 18
imp 5183 89
all 5184
imp 5185 89
= 674 17
imp 5187 89
all 5188
imp 5189 89
imp 5186 5190
imp 4639 5191
all 5192
spec 268 117 794
spec 5193 17 5194
spec 5182 153 5195
= 153 153
spec 5170 5 794
refl 153
law 5199
mp 5197 5198 5200
intro 5201
mp 5172 5196 5202
= 247 270
spec 5166 1 794
= 310 1
= 1 5164
refl 270
law 5208
subst 5207 270 271 794 5209
+ 0 310
= 1 5211
= 5211 1
+ 0 1681
spec 3 1681 794
= 5211 2
spec 1952 1 1953
refl 271
law 5218
subst 5216 247 1681 5217 5219
subst 5213 5214 1681 5215 5220
subst 5212 271 1681 5221 5219
subst 5206 1681 271 5222 5217
subst 5206 271 270 5210 5223
mp 5204 5205 5224
intro 5225
mp 5168 5203 5226
mp 5163 794 5227
intro 5228
gen 5229
mp 274 794 5230
intro 5231
dne 5232
mp 251 794 5233
intro 5234
gen 5235
mp 277 794 5236
intro 5237
dne 5238
intro 5239
gen 5240
gen 5241
mp 281 5159 5242
intro 5243
= 247 4367
imp 5245 89
all 5246
imp 5247 89
= 312 17
imp 5249 89
all 5250
imp 5251 89
= 312 18
imp 5253 89
all 5254
imp 5255 89
imp 5256 4593
imp 5252 5257
= 287 17
imp 5259 89
all 5260
imp 5261 89
= 287 18
imp 5263 89
all 5264
imp 5265 89
imp 5266 4597
imp 5262 5267
all 5268
spec 263 17 794
spec 5269 1 5270
spec 5258 5 5271
mp 259 5272 794
spec 2389 1 2390
subst 4593 8 13 5274 794
mp 5248 5273 5275
intro 5276
intro 5277
gen 5278
gen 5279
gen 5280
mp 269 5244 5281
intro 5282
= 312 342
imp 5284 89
all 5285
= 287 117
imp 5287 89
all 5288
imp 5289 89
+ 4783 1
= 5291 132
imp 5292 89
all 5293
imp 5294 89
spec 92 132 794
subst 4639 0 17 1330 5296
intro 5297
= 118 0
imp 5299 89
all 5300
imp 5301 89
spec 245 17 794
+ 0 132
= 4492 5304
imp 5305 89
all 5306
imp 5307 89
+ 0 5
= 4980 5309
imp 5310 89
all 5311
imp 5312 89
= 133 0
imp 5314 89
all 5315
imp 5316 89
imp 5313 5317
+ 4562 1
= 5319 18
imp 5320 89
all 5321
imp 5322 89
= 1843 17
imp 5324 89
all 5325
imp 5326 89
imp 5323 5327
all 5328
spec 171 17 794
spec 5329 0 5330
spec 5318 117 5331
= 5291 5304
imp 5333 89
all 5334
imp 5335 89
= 4492 4783
imp 5337 89
all 5338
imp 5339 89
+ 283 132
= 4506 5341
imp 5342 89
all 5343
imp 5344 89
+ 5341 1
= 5346 5
imp 5347 89
all 5348
imp 5349 89
imp 5350 4518
imp 5345 5351
+ 0 117
spec 4533 342 4534
spec 5352 5353 5354
= 286 342
= 4491 1
imp 5357 4518
spec 115 286 794
spec 5358 342 5359
= 1 4783
spec 1771 17 1772
refl 342
law 5363
subst 5361 342 286 5362 5364
mp 5356 5360 5365
mp 5340 5355 5366
= 133 5304
imp 5368 89
all 5369
imp 5370 89
= 5346 283
imp 5372 89
all 5373
imp 5374 89
imp 4548 5350
imp 5375 5376
+ 671 283
+ 5378 1
= 5379 17
imp 5380 89
all 5381
imp 5382 89
= 5379 5
imp 5384 89
all 5385
imp 5386 89
imp 113 5387
imp 5383 5388
all 5389
spec 130 342 794
spec 5390 117 5391
spec 5377 5353 5392
mp 5295 5393 794
= 117 5353
= 132 1
imp 5396 4548
spec 115 117 794
spec 5397 5353 5398
= 1 5304
spec 3 117 794
refl 5353
law 5402
subst 5400 5353 117 5401 5403
mp 5395 5399 5404
mp 5371 5394 5405
mp 5336 5367 5406
mp 5308 5332 5407
mp 5302 5303 5408
mp 462 5298 5409
intro 5410
= 2545 132
imp 5412 89
all 5413
imp 5414 89
= 5291 284
imp 5416 89
all 5417
imp 5418 89
= 5346 1481
imp 5420 89
all 5421
imp 5422 89
+ 1481 1
= 5424 5
imp 5425 89
all 5426
imp 5427 89
imp 5428 5350
imp 5423 5429
spec 5390 312 5391
spec 5430 117 5431
= 342 312
= 4783 1
imp 5434 5350
spec 115 342 794
spec 5435 312 5436
= 1 284
refl 312
law 5439
subst 5438 312 342 794 5440
mp 5433 5437 5441
mp 5419 5432 5442
= 2344 132
imp 5444 89
all 5445
imp 5446 89
= 2545 1483
imp 5448 89
all 5449
imp 5450 89
= 5424 889
imp 5452 89
all 5453
imp 5454 89
+ 889 1
= 5456 5
imp 5457 89
all 5458
imp 5459 89
imp 5460 5428
imp 5455 5461
+ 3835 1
= 5463 17
imp 5464 89
all 5465
imp 5466 89
= 5463 5
imp 5468 89
all 5469
imp 5470 89
imp 113 5471
imp 5467 5472
all 5473
spec 130 312 794
spec 5474 310 5475
spec 5462 117 5476
= 2776 671
imp 5478 89
all 5479
imp 5480 89
= 5424 672
imp 5482 89
all 5483
imp 5484 89
imp 113 5485
imp 5481 5486
= 4129 1222
imp 5488 89
all 5489
imp 5490 89
+ 1501 1
= 5492 1375
imp 5493 89
all 5494
imp 5495 89
imp 113 5496
imp 5491 5497
all 5498
= 4184 117
imp 5500 89
all 5501
imp 5502 89
+ 3840 1
= 5504 153
imp 5505 89
all 5506
imp 5507 89
imp 113 5508
imp 5503 5509
all 5510
all 5511
spec 162 132 794
spec 5512 132 5513
spec 5499 1 5514
spec 5487 5 5515
spec 97 132 794
mp 4559 5516 5517
mp 209 5518 4453
mp 5451 5477 5519
= 310 117
= 1483 1
imp 5522 5460
spec 115 310 794
spec 5523 117 5524
mp 5521 5525 794
mp 5447 5520 5526
mp 5415 5443 5527
mp 5295 5411 5528
mp 5290 794 5529
intro 5530
= 674 132
imp 5532 89
all 5533
imp 5534 89
spec 5533 1 794
= 4337 4783
+ 1 672
= 5538 1770
= 672 132
imp 5539 5540
+ 1 1501
= 5542 13
= 1501 5
imp 5543 5544
all 5545
spec 46 287 794
spec 5546 117 5547
spec 5541 132 5548
= 673 1
+ 1483 287
+ 889 672
= 5552 1
* 283 25
* 671 140
= 5555 1
= 5555 674
refl 5554
law 5558
subst 5557 25 5 794 5559
subst 5556 284 4783 794 5560
= 1 5555
* 671 118
+ 889 674
= 5563 5564
* 1222 8
+ 1375 1377
= 5566 5567
all 5568
spec 74 283 794
spec 5569 17 5570
spec 5565 1 5571
subst 5562 5554 5551 5572 5559
subst 5553 5554 4783 5561 5573
= 673 5538
= 1 889
refl 1483
law 5577
subst 5576 1483 132 794 5578
refl 4337
law 5580
subst 5575 132 1483 5579 5581
subst 5550 5551 4783 5574 5582
mp 5537 5549 5583
mp 5287 5536 5584
intro 5585
mp 5535 794 5586
intro 5587
gen 5588
mp 112 794 5589
intro 5590
dne 5591
mp 5290 794 5592
intro 5593
mp 205 5531 5594
intro 5595
dne 5596
mp 5290 794 5597
intro 5598
gen 5599
mp 5286 794 5600
intro 5601
dne 5602
mp 5252 794 5603
intro 5604
gen 5605
mp 250 794 5606
intro 5607
dne 5608
intro 5609
intro 5610
gen 5611
gen 5612
gen 5613
mp 264 5283 5614
intro 5615
spec 219 1 794
spec 218 0 5617
mp 244 5618 794
mp 102 5619 1160
intro 5620
gen 5621
mp 246 5616 5622
intro 5623
= 2249 17
imp 5625 89
all 5626
imp 5627 89
= 118 153
imp 5629 89
all 5630
imp 5631 89
= 133 151
imp 5633 89
all 5634
imp 5635 89
= 152 5
imp 5637 89
all 5638
imp 5639 89
imp 5640 4304
imp 5636 5641
imp 113 4548
imp 5327 5643
all 5644
spec 130 17 794
spec 5645 70 5646
spec 5642 5 5647
= 133 310
imp 5649 89
all 5650
imp 5651 89
imp 225 5652
spec 231 17 794
spec 5653 1 5654
mp 225 5655 1167
mp 5632 5648 5656
imp 4880 5640
spec 115 70 794
spec 5658 5 5659
mp 233 5660 794
mp 5628 5657 5661
intro 5662
= 153 247
subst 5664 1 0 794 4895
subst 4880 2289 0 2305 5665
subst 548 70 0 5666 4896
mp 463 794 5667
intro 5668
mp 197 5663 5669
mp 122 794 5670
intro 5671
gen 5672
mp 235 794 5673
intro 5674
dne 5675
intro 5676
intro 5677
gen 5678
gen 5679
mp 240 5624 5680
intro 5681
* 17 51
+ 5683 1
= 5684 69
imp 5685 89
all 5686
imp 5687 89
= 25 5683
imp 5689 89
all 5690
imp 5691 89
* 117 51
= 118 5693
imp 5694 89
all 5695
imp 5696 89
+ 5693 1
= 5698 5
imp 5699 89
all 5700
imp 5701 89
imp 5702 126
imp 5697 5703
* 5 51
spec 4484 5705 4485
spec 5704 59 5706
= 5 5705
spec 4455 5705 4456
= 1 5683
spec 53 5 794
refl 5705
law 5712
subst 5710 5705 5 5711 5713
mp 5708 5709 5714
mp 5692 5707 5715
= 25 17
imp 5717 89
all 5718
imp 5719 89
= 5698 153
imp 5721 89
all 5722
imp 5723 89
imp 225 5724
imp 4540 5725
= 152 310
imp 5727 89
all 5728
imp 5729 89
imp 113 5730
imp 4544 5731
all 5732
= 2344 153
imp 5734 89
all 5735
imp 5736 89
imp 113 5737
imp 2775 5738
all 5739
all 5740
spec 162 5 794
spec 5741 5 5742
spec 5733 51 5743
spec 5726 1 5744
spec 97 5 794
mp 5720 5745 5746
mp 225 5747 794
mp 5688 5716 5748
intro 5749
gen 5750
gen 5751
mp 232 5682 5752
intro 5753
spec 4313 1 4314
spec 4369 5 5755
imp 549 2956
imp 126 5757
spec 215 5 794
spec 5758 1 5759
mp 113 5760 794
mp 192 5761 794
mp 191 5756 5762
mp 209 5763 794
mp 4394 4395 5764
intro 5765
dne 5766
intro 5767
intro 5768
gen 5769
gen 5770
mp 220 5754 5771
intro 5772
mp 197 3776 794
= 506 117
imp 5775 89
all 5776
imp 5777 89
spec 5776 1 794
+ 505 5
= 5780 1
= 1 138
refl 140
law 5783
subst 5782 140 17 794 5784
subst 560 17 140 5785 1329
= 5780 133
+ 51 3927
+ 117 198
+ 132 6
= 1 5790
= 5790 1
+ 117 221
+ 51 5
+ 132 5794
= 5795 1
+ 51 118
+ 51 4549
= 5798 221
spec 1771 1 1772
refl 5797
law 5801
subst 5799 118 3927 5800 5802
+ 132 221
+ 51 133
= 5804 5805
+ 283 8
+ 5 1843
= 5807 5808
all 5809
spec 34 117 794
spec 5810 51 5811
spec 5806 1 5812
subst 5796 5797 5788 5803 5813
= 5790 133
= 6 1
+ 1 51
spec 15 1 794
spec 14 51 5818
+ 5 51
= 1 5820
= 5820 1
s 1126
s 4792
= 5824 198
add0 1
law 5826
refl 5823
law 5828
subst 5825 1126 1 5827 5829
addS 1 0
law 5831
subst 5822 5823 198 5830 5832
refl 5817
law 5834
subst 5821 5817 198 5833 5835
subst 5816 5817 221 5819 5836
refl 5789
law 5838
subst 5815 198 221 5837 5839
subst 5792 5793 5788 5814 5840
subst 5791 5789 5788 5841 5839
+ 51 117
+ 5843 1
+ 51 132
+ 5845 5
= 5846 1
+ 5845 1
= 5848 5805
+ 5794 1
+ 51 8
= 5850 5851
all 5852
spec 23 51 794
spec 5853 117 5854
spec 5849 1 5855
subst 5847 5797 5788 5803 5856
= 5780 13
= 505 1
+ 117 51
spec 1771 51 1772
+ 132 51
= 1 5862
= 5862 1
s 2300
s 4827
= 5866 198
refl 5865
law 5868
subst 5867 2300 117 2302 5869
addS 117 0
law 5871
subst 5864 5865 429 5870 5872
refl 5860
law 5874
subst 5863 5860 429 5873 5875
subst 5859 5860 5843 5861 5876
refl 527
law 5878
subst 5858 429 5843 5877 5879
subst 5781 5844 5788 5857 5880
subst 5781 5788 5789 5842 5881
subst 5787 198 5 3450 5882
subst 5781 140 17 5786 5883
mp 2086 5779 5884
intro 5885
mp 5778 794 5886
intro 5887
gen 5888
mp 201 5774 5889
intro 5890
dne 5891
mp 2089 794 5892
intro 5893
= 117 118
subst 5895 0 1 1283 4693
subst 2523 25 5 794 5896
mp 37 794 5897
intro 5898
dne 5899
mp 2089 794 5900
intro 5901
mp 197 5894 5902
intro 5903
dne 5904
mp 2089 794 5905
intro 5906
gen 5907
mp 112 794 5908
intro 5909
dne 5910
intro 5911
intro 5912
gen 5913
gen 5914
mp 216 5773 5915
intro 5916
imp 191 89
= 8 173
imp 5919 89
all 5920
imp 5921 89
imp 5918 5922
all 5923
imp 211 5924
all 5925
imp 102 89
imp 5927 244
all 5928
ind 211
mp 102 794 1160
intro 5931
dne 5932
intro 5933
gen 5934
mp 5929 5930 5935
= 25 429
imp 5937 89
all 5938
imp 5939 89
= 8 505
imp 5941 89
all 5942
imp 5943 89
spec 180 1 794
spec 179 17 5945
imp 4304 89
imp 5947 2802
spec 5948 1 794
imp 4304 2755
spec 180 17 794
spec 5950 1 5951
mp 126 5952 794
subst 2216 198 5 3450 5953
mp 2089 794 5954
intro 5955
mp 4430 5949 5956
mp 4269 5946 5957
subst 5944 198 5 3450 5958
mp 5940 794 5959
intro 5960
gen 5961
mp 201 5774 5962
intro 5963
dne 5964
mp 5922 794 5965
intro 5966
= 8 429
imp 5968 89
all 5969
imp 5970 89
spec 102 6 794
subst 5971 0 1 1283 5972
mp 5922 794 5973
intro 5974
mp 197 5967 5975
intro 5976
dne 5977
intro 5978
gen 5979
intro 5980
gen 5981
mp 5926 5936 5982
mp 212 5917 5983
intro 5984
= 198 0
imp 5986 89
= 6 198
imp 5988 89
all 5989
imp 5990 89
imp 5987 5991
imp 203 5992
all 5993
imp 3397 89
= 0 198
imp 5996 89
all 5997
imp 5998 89
imp 5995 5999
ind 203
mp 3397 794 1163
intro 6002
dne 6003
intro 6004
mp 6000 6001 6005
= 198 198
spec 5989 1 794
refl 198
law 6009
mp 6007 6008 6010
intro 6011
intro 6012
intro 6013
gen 6014
mp 5994 6006 6015
mp 204 5985 6016
intro 6017
mp 191 5756 794
spec 115 1 794
spec 114 5 6020
subst 587 5 1 794 1274
mp 1043 6021 6022
mp 209 6019 6023
mp 4394 4395 6024
intro 6025
intro 6026
gen 6027
gen 6028
mp 195 6018 6029
intro 6030
nz 1
law 6032
+ 5 198
= 6034 4792
+ 1 6
= 6036 1126
= 6 0
imp 6037 6038
+ 1 173
= 6040 13
= 173 5
imp 6041 6042
all 6043
spec 46 198 794
spec 6044 0 6045
spec 6039 5 6046
+ 17 6
= 6048 1
+ 173 5
= 6050 1
subst 6051 5 4792 4798 794
+ 51 13
= 1 6050
+ 51 17
+ 6055 5
= 6056 1
+ 51 18
= 6058 221
refl 5851
law 6060
subst 6059 8 13 5274 6061
+ 6055 1
+ 51 25
= 6063 6064
spec 5853 5 5854
spec 6065 1 6066
subst 6057 5851 6053 6062 6067
= 6050 13
spec 2389 51 2390
+ 17 51
= 1 6071
= 6071 1
s 4683
= 6074 198
refl 5824
law 6076
subst 6075 4792 5 4795 6077
addS 5 0
law 6079
subst 6073 5824 6 6078 6080
refl 5820
law 6082
subst 6072 5820 6 6081 6083
subst 3657 5820 5794 6070 6084
refl 7
law 6086
subst 6069 6 5794 6085 6087
subst 6051 5850 6053 6068 6088
subst 6054 7 6053 6089 6087
+ 5 221
+ 17 5794
= 6092 1
+ 17 221
= 6094 6064
+ 117 8
+ 5 118
= 6096 6097
all 6098
spec 34 5 794
spec 6099 51 6100
spec 6095 1 6101
subst 6093 5851 6053 6062 6102
= 6048 25
refl 6034
law 6105
subst 6104 198 221 5837 6106
subst 6049 6091 6053 6103 6107
subst 6049 6053 7 6090 6108
subst 6049 7 4792 6052 6109
mp 6035 6047 6110
mp 5986 6033 6111
mp 89 794 6112
intro 6113
gen 6114
mp 184 794 6115
intro 6116
dne 6117
intro 6118
gen 6119
mp 187 6031 6120
intro 6121
spec 2791 1 794
+ 429 5
= 6124 198
subst 587 5 25 4665 1274
= 6124 1
+ 51 42
s 25
s 140
= 1 6130
= 6130 1
+ 42 51
+ 376 51
= 6134 1
+ 1 6055
= 6091 5851
spec 34 1 794
spec 33 51 6138
spec 6137 17 6139
+ 1 6071
+ 5 5860
= 6142 8
spec 3928 51 3929
refl 6141
law 6145
subst 6143 6071 6055 6144 6146
= 4396 6097
spec 23 1 794
spec 22 17 6149
spec 6148 51 6150
subst 6135 6141 6136 6147 6151
subst 6135 6136 6128 6140 6152
s 42
= 1 6134
+ 42 0
s 6156
+ 376 0
s 6158
= 6159 198
add0 42
law 6161
refl 6157
law 6163
subst 6160 6156 42 6162 6164
addS 42 0
law 6166
subst 6135 6157 6154 6165 6167
refl 6133
law 6169
subst 6155 6133 6154 6168 6170
= 6130 198
refl 6129
law 6173
subst 6172 25 42 3930 6174
subst 6132 6154 6133 6171 6175
subst 6132 6133 6128 6153 6176
subst 6131 6129 6128 6177 6174
+ 5843 5
= 6179 1
+ 51 140
= 6181 221
refl 6064
law 6183
subst 6182 25 42 3930 6184
= 5844 5797
spec 5853 17 5854
spec 6186 1 6187
subst 6180 6064 6128 6185 6188
= 6124 13
= 429 1
= 1 5860
= 5860 1
= 5865 198
refl 6074
law 6195
subst 6194 4683 17 4692 6196
addS 17 0
law 6198
subst 6193 6074 173 6197 6199
refl 6071
law 6201
subst 6192 6071 173 6200 6202
subst 6191 6071 6055 6144 6203
refl 174
law 6205
subst 6190 173 6055 6204 6206
subst 6127 6063 6128 6189 6207
subst 6127 6128 6129 6178 6208
subst 6125 25 5 6126 6209
mp 175 6123 6210
intro 6211
mp 2793 794 6212
intro 6213
gen 6214
mp 112 794 6215
intro 6216
dne 6217
intro 6218
gen 6219
gen 6220
mp 181 6122 6221
intro 6222
spec 135 1 794
+ 118 5
= 6225 18
= 4980 118
= 4549 117
imp 6227 6228
= 4561 8
= 4560 5
imp 6230 6231
all 6232
spec 40 118 794
spec 6233 17 6234
spec 6229 5 6235
+ 4549 17
= 6237 1
+ 1 376
+ 138 5
= 1 6240
= 6240 1
+ 282 5
= 6243 1
+ 5 3927
spec 6099 1 6100
spec 32 117 6246
+ 17 4549
= 6248 25
refl 6097
law 6250
subst 6249 118 3927 5800 6251
+ 17 133
= 4405 6253
= 164 6096
all 6255
spec 23 5 794
spec 6256 117 6257
spec 6254 1 6258
subst 6244 6097 6245 6252 6259
subst 6244 6245 6239 6247 6260
= 6240 13
refl 164
law 6263
subst 6262 140 376 4219 6264
subst 6242 4396 6239 6261 6265
subst 6241 164 6239 6266 6264
+ 3927 5
+ 4274 17
= 6269 1
+ 1 140
+ 5 138
= 6272 8
refl 6271
law 6274
subst 6273 140 376 4219 6275
+ 4274 1
= 6277 4965
spec 22 117 6149
spec 6278 5 6279
subst 6270 6271 6239 6276 6280
= 6237 42
refl 6225
law 6283
subst 6282 118 3927 5800 6284
subst 6238 6268 6239 6281 6285
subst 6238 6239 164 6267 6286
subst 6238 164 18 794 6287
mp 6226 6236 6288
mp 119 6224 6289
intro 6290
mp 137 794 6291
intro 6292
gen 6293
mp 167 794 6294
intro 6295
dne 6296
intro 6297
gen 6298
gen 6299
gen 6300
mp 172 6223 6301
intro 6302
+ 692 1
= 6304 151
imp 6305 89
all 6306
imp 6307 89
+ 1374 1
= 6309 692
imp 6310 89
all 6311
imp 6312 89
+ 1657 312
+ 692 6314
= 6315 151
spec 6311 6314 794
+ 655 64
+ 1374 6318
= 6319 1681
= 1 4574
refl 4562
law 6322
subst 6321 4562 132 794 6323
subst 1196 132 4562 6324 2924
* 4574 5
+ 655 6326
+ 1374 6327
* 4574 1
= 6328 6329
= 1 4549
refl 118
law 6332
subst 6331 118 17 794 6333
subst 560 17 118 6334 1329
= 6328 1
+ 1657 1597
+ 1670 6337
+ 64 6338
* 4562 118
* 4574 4549
= 1 6341
= 6341 1
* 4281 3927
+ 17 671
* 6345 4274
= 6346 1
+ 64 1657
+ 1670 1597
+ 6348 6349
+ 1806 655
+ 1672 1608
+ 6351 6352
= 6353 1
+ 1657 6349
+ 64 6355
+ 655 6352
+ 1806 6357
+ 1806 1
= 6358 6359
+ 655 1755
+ 655 1
+ 1672 6362
= 6361 6363
+ 1597 8
+ 5 1858
= 6365 6366
all 6367
spec 34 1657 794
spec 6368 1670 6369
spec 6364 1597 6370
refl 6356
law 6372
subst 6360 6355 6338 6371 6373
+ 6351 1
+ 1806 6362
= 6375 6376
+ 657 5
+ 6378 1
+ 657 8
= 6379 6380
all 6381
spec 23 64 794
spec 6382 1657 6383
spec 6377 6349 6384
subst 6354 6356 6339 6374 6385
* 5 3927
* 283 3927
+ 6387 6388
* 17 4274
* 671 4274
+ 6390 6391
= 6392 1
+ 6348 6388
+ 6351 6391
= 6395 6375
= 6391 1
+ 287 692
+ 672 1374
= 6399 1
+ 1670 692
+ 1672 1374
= 6402 1755
spec 1664 117 1665
refl 6401
law 6405
subst 6403 692 1597 6404 6406
+ 1 1374
= 6399 6408
refl 6398
law 6410
subst 6409 287 1670 1683 6411
subst 6400 6401 6349 6407 6412
* 671 8
+ 672 674
= 6414 6415
spec 5569 1 5570
spec 6416 117 6417
subst 6397 6398 6349 6413 6418
refl 6394
law 6420
subst 6396 6388 6349 6419 6421
+ 1 6391
= 6392 6423
= 6390 1
+ 59 1657
+ 69 655
+ 1 655
= 6427 6428
= 70 1655
spec 66 5 794
spec 6430 1 6431
refl 6426
law 6433
subst 6429 59 64 6432 6434
* 117 8
+ 153 247
= 6436 6437
all 6438
spec 74 5 794
spec 6439 1 6440
spec 72 117 6441
subst 6425 6426 6348 6435 6442
refl 6389
law 6444
subst 6424 6387 6348 6443 6445
subst 6393 6394 6350 6422 6446
* 6345 1
+ 70 674
= 6448 6449
* 140 1
+ 247 59
= 6451 6452
all 6453
spec 80 5 794
spec 6454 283 6455
spec 6450 3927 6456
subst 6347 6389 6350 6447 6457
subst 6347 6350 6339 6386 6458
* 4281 118
* 6345 4549
= 6461 6448
refl 6460
law 6463
subst 6462 118 3927 5800 6464
* 1 4549
= 6341 6466
spec 4000 5 4001
refl 6340
law 6469
subst 6467 4562 4281 6468 6470
subst 6343 6460 6344 6465 6471
subst 6343 6344 6339 6459 6472
subst 6342 6340 6339 6473 6470
+ 1670 1657
+ 64 6475
+ 1597 6476
+ 1672 655
+ 1806 6478
+ 1608 6479
= 6480 1
+ 1597 6475
+ 64 6482
+ 1608 6478
+ 1806 6484
= 6485 6359
= 6484 1
+ 1597 1657
+ 1670 6488
+ 1608 655
+ 1672 6490
= 6491 1755
+ 1608 1
+ 1 1608
= 6493 6494
spec 15 1597 794
spec 6495 1657 6496
refl 6489
law 6498
subst 6492 6488 6337 6497 6499
+ 1608 1755
+ 1672 6493
= 6501 6502
* 283 1222
+ 6504 8
+ 6504 1
+ 5 6506
= 6505 6507
all 6508
spec 34 1597 794
spec 6509 1670 6510
spec 6503 1657 6511
subst 6487 6489 6338 6500 6512
refl 6483
law 6514
subst 6486 6482 6338 6513 6515
+ 1608 6359
+ 1806 6493
= 6517 6518
spec 6509 64 6510
spec 6519 6475 6520
subst 6481 6483 6339 6516 6521
* 4562 1
+ 1657 6523
+ 1597 6524
+ 1608 6327
= 6526 6493
= 6327 1
+ 64 1670
+ 1657 6529
+ 1806 1672
+ 655 6531
= 6532 1
+ 1657 1670
+ 64 6534
+ 655 1672
+ 1806 6536
= 6537 6359
= 6362 6428
spec 15 1657 794
spec 6539 1670 6540
refl 6535
law 6542
subst 6538 6534 6475 6541 6543
+ 655 6359
= 6545 6376
spec 6368 64 6369
spec 6546 1670 6547
subst 6533 6535 6476 6544 6548
= 6327 6362
= 6326 1
* 4281 1
* 6345 5
= 6553 1
+ 59 287
+ 69 672
= 6556 1
+ 64 287
+ 1806 672
= 6559 6359
refl 6558
law 6561
subst 6560 287 1670 1683 6562
= 6556 5538
refl 6555
law 6565
subst 6564 59 64 6432 6566
subst 6557 6558 6529 6563 6567
spec 6450 1 6456
subst 6554 6555 6529 6568 6569
= 6326 64
refl 6523
law 6572
subst 6571 4562 4281 6468 6573
subst 6551 6552 6529 6570 6574
refl 6524
law 6576
subst 6550 6523 6529 6575 6577
subst 6528 6530 6476 6549 6578
refl 6525
law 6580
subst 6527 6524 6476 6579 6581
+ 1 6327
= 6328 6583
+ 692 6524
refl 6585
law 6586
subst 6584 692 1597 6404 6587
subst 6336 6525 6477 6582 6588
subst 6336 6477 6339 6522 6589
subst 6336 6339 6340 6474 6590
subst 6330 118 17 6335 6591
subst 6320 4562 132 6325 6592
mp 6316 6317 6593
intro 6594
mp 6313 794 6595
intro 6596
gen 6597
mp 121 794 6598
intro 6599
dne 6600
mp 6308 794 6601
intro 6602
gen 6603
mp 136 794 6604
intro 6605
dne 6606
intro 6607
intro 6608
gen 6609
gen 6610
gen 6611
gen 6612
mp 163 6303 6613
intro 6614
+ 283 117
+ 6616 1
= 6617 138
imp 6618 89
all 6619
imp 6620 89
+ 671 132
+ 6622 1
= 6623 6616
imp 6624 89
all 6625
imp 6626 89
+ 6616 8
= 6628 138
spec 6625 8 794
+ 6622 18
= 6631 3927
= 6631 4575
= 6631 1
+ 5 4919
+ 1 6635
+ 4562 118
+ 4574 4549
= 1 6638
= 6638 1
+ 4281 3927
+ 6345 4274
= 6642 1
+ 1 4919
+ 5 6644
spec 32 4919 6246
+ 283 3927
+ 5 6647
+ 671 4274
+ 17 6649
= 6650 25
= 6649 1
+ 1 6616
+ 5 6622
= 6654 8
spec 4000 117 4001
refl 6653
law 6657
subst 6655 6616 4919 6656 6658
+ 1222 8
+ 5 4129
= 6660 6661
all 6662
spec 34 283 794
spec 6663 1 6664
spec 3884 117 6665
subst 6652 6653 6644 6659 6666
refl 6648
law 6668
subst 6651 6647 6644 6667 6669
+ 6345 1
+ 17 2776
= 6671 6672
spec 6256 283 6257
spec 6673 3927 6674
subst 6643 6648 6645 6670 6675
subst 6643 6645 6636 6646 6676
+ 4281 118
+ 6345 4549
= 6679 6671
refl 6678
law 6681
subst 6680 118 3927 5800 6682
+ 1 4549
= 6638 6684
refl 6637
law 6686
subst 6685 4562 4281 6468 6687
subst 6640 6678 6641 6683 6688
subst 6640 6641 6636 6677 6689
subst 6639 6637 6636 6690 6687
+ 4919 13
+ 4929 4367
= 6693 1
+ 1 4281
+ 117 6695
+ 5 6345
+ 132 6697
= 6698 1
+ 117 4281
+ 1 6700
+ 132 6345
+ 5 6702
= 6703 8
+ 132 25
= 6705 6253
spec 5810 5 5811
spec 6706 283 6707
refl 6701
law 6709
subst 6704 6700 6635 6708 6710
spec 5810 1 5811
spec 4966 4281 6712
subst 6699 6701 6636 6711 6713
+ 283 13
+ 117 6715
+ 671 4367
+ 132 6717
= 6718 133
= 6717 1
+ 1 4562
+ 5 4574
= 6722 8
refl 6721
law 6724
subst 6723 4562 4281 6468 6725
spec 3884 5 6665
subst 6720 6721 6695 6726 6727
refl 6716
law 6729
subst 6719 6715 6695 6728 6730
+ 4929 1
+ 132 2776
= 6732 6733
= 5319 5807
all 6735
spec 23 117 794
spec 6736 283 6737
spec 6734 13 6738
subst 6694 6716 6696 6731 6739
subst 6694 6696 6636 6714 6740
+ 4919 8
+ 4929 18
= 6743 6732
refl 6742
law 6745
subst 6744 8 13 5274 6746
+ 1 18
= 6631 6748
refl 6628
law 6750
subst 6749 6616 4919 6656 6751
subst 6634 6742 6692 6747 6752
subst 6634 6692 6636 6741 6753
subst 6634 6636 6637 6691 6754
subst 6633 118 17 6335 6755
subst 6632 4562 132 6325 6756
mp 6629 6630 6757
intro 6758
mp 6627 794 6759
intro 6760
gen 6761
mp 121 794 6762
intro 6763
dne 6764
mp 6621 794 6765
intro 6766
gen 6767
mp 136 794 6768
intro 6769
dne 6770
intro 6771
intro 6772
gen 6773
gen 6774
gen 6775
gen 6776
mp 150 6615 6777
intro 6778
= 4964 17
spec 2773 8 794
+ 283 18
= 6782 1
= 6782 13
= 1 4560
refl 4549
law 6786
subst 6785 4549 117 794 6787
refl 117
law 6789
subst 1007 117 4549 6788 6790
+ 1 4274
+ 4560 5
= 1 6793
= 6793 1
+ 4417 5
= 6796 1
+ 5 1770
spec 32 132 6246
+ 17 4562
= 6800 25
spec 1845 1 1846
refl 4965
law 6803
subst 6801 133 1770 6802 6804
+ 17 1843
= 4418 6806
spec 6256 132 6257
spec 6807 1 6808
subst 6797 4965 6798 6805 6809
subst 6797 6798 6792 6799 6810
= 6793 13
spec 1845 5 1846
refl 4980
law 6814
subst 6812 4549 4274 6813 6815
subst 6795 6277 6792 6811 6816
subst 6794 4980 6792 6817 6815
+ 132 13
+ 283 4367
= 6820 1
+ 5 4560
= 6822 8
refl 6684
law 6824
subst 6823 4549 4274 6813 6825
spec 3885 1 3886
spec 5809 5 6827
subst 6821 6684 6792 6826 6828
= 6782 1843
refl 4964
law 6831
subst 6830 8 13 5274 6832
subst 6783 6819 6792 6829 6833
subst 6783 6792 4980 6818 6834
subst 6784 4549 117 6791 6835
subst 6783 118 17 6335 6836
mp 6780 6781 6837
intro 6838
mp 2775 794 6839
intro 6840
gen 6841
mp 121 794 6842
intro 6843
dne 6844
mp 4481 794 6845
intro 6846
gen 6847
mp 121 794 6848
intro 6849
dne 6850
intro 6851
intro 6852
gen 6853
gen 6854
gen 6855
mp 131 6779 6856
intro 6857
= 4792 1
spec 111 0 794
= 4683 1
subst 6861 5 1 794 4795
mp 6859 6860 6862
intro 6863
intro 6864
gen 6865
gen 6866
mp 116 6858 6867
intro 6868
= 5817 198
spec 105 51 794
= 1 6
subst 6872 198 221 5837 6010
subst 5822 221 198 6873 5819
mp 6870 6871 6874
intro 6875
gen 6876
mp 108 6869 6877
intro 6878
spec 100 1 794
mp 3 6880 2469
intro 6881
gen 6882
mp 103 6879 6883
intro 6884
= 1126 1
spec 95 0 794
mp 6886 6887 5827
intro 6888
gen 6889
mp 98 6885 6890
intro 6891
* 1 0
= 6893 0
spec 90 0 794
mul0 1
law 6896
mp 6894 6895 6897
intro 6898
gen 6899
mp 93 6892 6900
intro 6901
* 69 198
* 5 198
* 17 6904
= 6903 6905
imp 84 6906
all 6907
* 59 0
* 5 6893
= 6909 6910
ind 84
* 69 0
= 6913 1
= 2289 70
= 1 3399
refl 6893
law 6917
subst 6916 6893 0 6897 6918
refl 3399
law 6920
subst 6915 0 6893 6919 6921
= 1 2289
mul0 5
law 6924
subst 6923 3399 0 6925 6921
subst 1154 3399 6910 6922 6926
mul0 59
law 6928
subst 6914 0 6910 6927 6929
mp 6911 6912 6930
* 473 6
= 6932 1
+ 82 69
* 473 5
+ 6935 473
= 6936 1
+ 83 69
* 117 69
+ 6939 473
= 6940 1
+ 59 5
* 17 6942
+ 69 17
* 117 6944
= 6945 247
* 17 6
= 1 6947
mulS 5 1
law 6949
refl 6904
law 6951
subst 6948 6904 6942 6950 6952
refl 6943
law 6954
subst 6946 6942 6904 6953 6955
= 1 6945
* 117 448
+ 6939 247
= 6958 6959
spec 1762 59 1763
spec 6960 5 6961
subst 6957 6943 6938 6962 6955
subst 6941 6943 6905 6956 6963
+ 1 473
= 6936 6965
refl 6934
law 6967
subst 6966 82 83 794 6968
subst 6937 6938 6905 6964 6969
mulS 69 1
law 6971
subst 6933 6934 6905 6970 6972
intro 6973
gen 6974
mp 6908 6931 6975
gen 6976
gen 6977
mp 87 6902 6978
intro 6979
* 342 5
= 6981 1
* 1 18
* 5 342
= 6984 1
+ 1655 64
+ 1657 1806
= 6987 1
+ 70 64
+ 153 1806
= 6990 2249
spec 66 1 794
spec 65 5 6992
refl 6989
law 6994
subst 6991 64 59 6993 6995
+ 1 1806
= 6987 6997
spec 65 17 6992
refl 6986
law 7000
subst 6998 1655 70 6999 7001
subst 6988 6989 77 6996 7002
* 5 118
+ 1657 59
= 7004 7005
spec 74 1 794
spec 73 17 7007
spec 7006 5 7008
subst 6985 6986 77 7003 7009
* 342 1
* 1 342
= 7011 7012
spec 66 18 794
spec 7013 1 7014
subst 6982 6983 77 7010 7015
gen 7016
gen 7017
gen 7018
mp 81 6980 7019
intro 7020
* 17 6034
* 17 198
+ 69 7023
= 7022 7024
imp 72 7025
all 7026
* 5 1126
+ 59 3399
= 7028 7029
ind 72
* 17 4792
= 7032 1
= 69 1
+ 59 0
+ 69 0
= 7036 448
refl 7035
law 7038
subst 7037 0 3399 6926 7039
= 1 7036
add0 59
law 7042
subst 7041 7035 59 7043 7039
subst 7034 7035 7029 7040 7044
= 7032 70
refl 7028
law 7047
subst 7046 1126 1 5827 7048
subst 7033 59 7029 7045 7049
mp 7030 7031 7050
* 117 6048
= 7052 1
* 17 9
s 18
* 117 7055
= 7056 1
+ 68 17
* 117 18
+ 7059 117
= 7060 1
+ 71 17
+ 473 153
+ 7063 117
= 7064 1
+ 70 17
+ 69 7066
+ 153 117
+ 473 7068
= 7069 474
* 117 6
= 1 7071
mulS 17 1
law 7073
refl 7023
law 7075
subst 7072 7023 7066 7074 7076
refl 7067
law 7078
subst 7070 7066 7023 7077 7079
+ 7063 1
+ 473 2249
= 7081 7082
+ 2531 1
+ 532 8
= 7084 7085
all 7086
spec 23 69 794
spec 7087 70 7088
spec 7083 17 7089
subst 7065 7067 7024 7080 7090
= 7060 3927
refl 7058
law 7093
subst 7092 68 71 794 7094
subst 7061 7062 7024 7091 7095
mulS 17 8
law 7097
subst 7057 7058 7024 7096 7098
= 7052 247
addS 5 1
law 7101
refl 7022
law 7103
subst 7100 6034 9 7102 7104
subst 7053 7054 7024 7099 7105
intro 7106
gen 7107
mp 7027 7051 7108
gen 7109
gen 7110
mp 75 7021 7111
intro 7112
* 198 5
= 6904 7114
imp 65 7115
all 7116
= 6893 48
ind 65
= 3399 1
= 1 2472
spec 49 1 794
refl 48
law 7123
subst 7121 48 0 7122 7124
subst 7120 0 48 7125 6897
mp 7118 7119 7126
= 6947 1
= 6944 1
+ 64 5
* 6 17
= 1 7131
spec 62 1 794
spec 61 5 7133
refl 7114
law 7135
subst 7132 7114 7130 7134 7136
= 6944 42
refl 6942
law 7139
subst 7138 59 64 794 7140
subst 7129 7130 7114 7137 7141
subst 7128 6942 7114 7142 6950
intro 7143
gen 7144
mp 7117 7127 7145
gen 7146
mp 67 7113 7147
intro 7148
* 6 198
+ 6904 198
= 7150 7151
imp 61 7152
all 7153
+ 6893 0
= 3588 7155
ind 61
= 3592 1
+ 3399 0
= 1 7159
add0 6893
law 7161
refl 7155
law 7163
subst 7160 7155 6893 7162 7164
subst 1154 6893 7155 7165 6919
subst 7158 0 7155 7166 3596
mp 7156 7157 7167
* 173 6
= 7169 1
+ 2810 173
= 7171 1
+ 60 6
+ 69 5
+ 7174 173
= 7175 1
+ 60 5
s 7177
+ 7174 17
s 7179
= 7180 1
+ 6942 1
s 7182
+ 6944 5
s 7184
= 7185 1
+ 6942 198
+ 6944 6
= 7188 6036
refl 7187
law 7190
subst 7189 6942 6904 6953 7191
= 1 7188
addS 6942 1
law 7194
subst 7193 7187 7183 7195 7191
subst 7186 7187 7151 7192 7196
= 7180 198
+ 7174 1
+ 448 5
= 7199 7200
+ 2460 1
+ 474 5
= 7202 7203
all 7204
spec 29 59 794
spec 7205 1 7206
spec 7201 5 7207
refl 7178
law 7209
subst 7198 7177 7182 7208 7210
subst 7181 7183 7151 7197 7211
addS 60 5
law 7213
subst 7176 7178 7151 7212 7214
= 7171 6040
subst 7216 58 60 794 3727
subst 7172 7173 7151 7215 7217
mulS 6 1
law 7219
subst 7170 3725 7151 7218 7220
intro 7221
gen 7222
mp 7154 7168 7223
gen 7224
mp 63 7149 7225
intro 7226
* 51 198
= 7228 198
imp 56 7229
all 7230
* 51 0
= 7232 0
ind 56
mul0 51
law 7235
mp 7233 7234 7236
* 51 6
= 7238 1
+ 55 51
* 51 5
+ 7241 51
= 7242 1
+ 55 0
s 7244
+ 7241 0
s 7246
= 7247 1
s 55
s 7241
= 7250 198
refl 7249
law 7252
subst 7251 55 1 794 7253
= 7247 198
add0 55
law 7256
refl 7245
law 7258
subst 7255 7244 55 7257 7259
subst 7248 7249 198 7254 7260
addS 55 0
law 7262
subst 7243 7245 198 7261 7263
mulS 51 1
law 7265
subst 7239 7240 198 7264 7266
intro 7267
gen 7268
mp 7231 7237 7269
mp 57 7227 7270
intro 7271
= 5705 1
+ 6893 1
+ 3399 5
= 7275 1
= 7275 13
refl 7274
law 7278
subst 7277 6893 0 6897 7279
subst 7276 2 1 2469 7280
mulS 1 0
law 7282
subst 7273 7274 1 7281 7283
gen 7284
mp 54 7272 7285
intro 7286
* 0 198
= 7288 0
imp 49 7289
all 7290
* 0 0
= 7292 0
ind 49
mul0 0
law 7295
mp 7293 7294 7296
* 0 6
= 7298 1
+ 48 0
+ 2472 0
= 7301 1
add0 48
law 7303
subst 7302 48 0 794 7304
mulS 0 1
law 7306
subst 7299 7300 0 7305 7307
intro 7308
gen 7309
mp 7291 7297 7310
mp 50 7287 7311
intro 7312
= 118 25
= 117 17
imp 7314 7315
= 133 8
imp 7317 2550
all 7318
spec 40 17 794
spec 7319 5 7320
spec 7316 1 7321
= 376 1
spec 14 5 5818
subst 7323 13 8 7324 794
subst 4672 42 8 7325 3930
mp 36 7322 7326
intro 7327
gen 7328
gen 7329
gen 7330
mp 47 7313 7331
intro 7332
+ 17 198
= 7334 6034
imp 7335 37
imp 38 7336
all 7337
= 4792 1126
imp 7339 109
ind 38
subst 6861 1126 1 5827 794
subst 548 4792 1 7342 4798
intro 7343
mp 7340 7341 7344
= 6129 9
inj 25 8
law 7347
+ 117 6
= 7349 1
subst 7350 6034 9 7102 794
= 1 7349
addS 17 1
law 7353
refl 7334
law 7355
subst 7352 7334 6129 7354 7356
subst 6132 7334 9 7351 7357
mp 7346 7348 7358
mp 36 794 7359
intro 7360
intro 7361
gen 7362
mp 7338 7345 7363
gen 7364
gen 7365
mp 41 7333 7366
intro 7367
+ 117 18
= 7369 1
+ 342 5
= 7371 1
+ 4367 1
+ 17 118
= 359 7374
spec 6256 17 6257
spec 7375 1 7376
= 7371 13
refl 19
law 7379
subst 7378 18 4367 4377 7380
subst 7372 7373 31 7377 7381
= 1 7371
+ 342 1
+ 117 25
= 7384 7385
spec 4982 5 4983
spec 7386 1 7387
subst 7383 19 20 7388 7380
subst 7370 19 31 7382 7389
gen 7390
gen 7391
gen 7392
mp 35 7368 7393
intro 7394
+ 17 13
+ 140 17
= 1 7397
spec 4982 1 4983
spec 6255 5 7399
refl 26
law 7401
subst 7398 26 7396 7400 7402
= 7369 118
refl 20
law 7405
subst 7404 8 13 5274 7406
subst 7370 7396 26 7403 7407
subst 7372 20 26 7408 7388
gen 7409
gen 7410
gen 7411
mp 30 7395 7412
intro 7413
+ 18 198
+ 17 6034
= 7415 7416
imp 21 7417
all 7418
+ 8 0
+ 5 1126
= 7420 7421
ind 21
+ 18 0
= 7424 1
= 18 25
= 1 4792
refl 1126
law 7428
subst 7427 1126 1 5827 7429
subst 7426 1 1126 7430 4800
add0 8
law 7432
subst 7425 8 7421 7431 7433
mp 7422 7423 7434
+ 342 6
= 7436 1
s 19
s 7371
= 7439 1
s 20
s 7369
= 7442 1
+ 17 9
+ 117 7055
= 7445 118
= 1 6048
subst 7447 6034 9 7102 6106
refl 7444
law 7449
subst 7446 9 6034 7448 7450
= 1 7445
addS 17 8
law 7453
subst 7452 7444 7441 7454 7450
subst 7443 7444 7416 7451 7455
= 7439 198
refl 7438
law 7458
subst 7457 19 20 794 7459
subst 7440 7441 7416 7456 7460
addS 18 1
law 7462
subst 7437 7438 7416 7461 7463
intro 7464
gen 7465
mp 7419 7435 7466
gen 7467
gen 7468
mp 24 7414 7469
intro 7470
+ 198 5
= 6034 7472
imp 14 7473
all 7474
= 1126 2
ind 14
= 1 5309
refl 2
law 7479
subst 7478 2 1 2469 7480
subst 6859 1 2 7481 5827
mp 7476 7477 7482
= 7055 1
s 13
+ 6 17
= 1 7486
spec 11 1 794
spec 10 5 7488
refl 7472
law 7490
subst 7487 7472 7485 7489 7491
= 7055 198
refl 9
law 7494
subst 7493 8 13 794 7495
subst 7484 7485 7472 7492 7496
subst 6049 9 7472 7497 7102
intro 7498
gen 7499
mp 7475 7483 7500
gen 7501
mp 16 7471 7502
intro 7503
+ 6 198
s 6034
= 7505 7506
imp 10 7507
all 7508
+ 198 0
= 7510 5823
ind 10
+ 6 0
= 7513 1
subst 5988 1 1126 7430 6010
add0 198
law 7516
subst 7514 198 5823 7515 7517
mp 7511 7512 7518
+ 173 6
= 7520 1
s 7
s 6050
= 7523 1
s 9
s 7055
= 7526 198
refl 7525
law 7528
subst 7527 9 6034 7448 7529
= 7523 198
refl 7522
law 7532
subst 7531 7 9 794 7533
subst 7524 7525 7506 7530 7534
addS 6 1
law 7536
subst 7521 7522 7506 7535 7537
intro 7538
gen 7539
mp 7509 7519 7540
gen 7541
mp 12 7504 7542
intro 7543
+ 0 198
= 7545 198
imp 3 7546
all 7547
+ 0 0
= 7549 0
ind 3
add0 0
law 7552
mp 7550 7551 7553
+ 0 6
= 7555 1
s 2
s 5309
= 7558 198
refl 7557
law 7560
subst 7559 2 1 794 7561
addS 0 1
law 7563
subst 7556 7557 198 7562 7564
intro 7565
gen 7566
mp 7548 7554 7567
mp 4 7544 7568"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 6
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 4
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 6 result4
    (link Peanis.Theory.pa target part4.rest 4 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (Nat.succ 0)))) → ((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n1)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (Nat.succ 0)))) → (∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (n0 * n1))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n2) = (n0 * n1)) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (Nat.succ 0)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n2) = n0))))) → (n2 = (Nat.succ 0)))) → ((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n2) = n1))))) → (n2 = (Nat.succ 0)))) → (∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (n0 * n1))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n2) = (n0 * n1)))))) → (n2 = (Nat.succ 0)))))))) :=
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
