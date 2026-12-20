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
s 2
s 3
= 4 0
v n0
v n1
= 6 7
imp 5 8
+ 1 6
= 10 4
bot
imp 11 12
all 13
imp 14 12
s 7
+ 16 6
= 17 4
imp 18 12
all 19
imp 20 12
* 4 6
+ 22 7
v n2
= 23 24
imp 25 12
all 26
imp 27 12
imp 28 12
imp 21 29
imp 30 12
imp 15 31
imp 32 12
imp 9 33
imp 34 12
= 6 3
imp 35 36
all 37
= 2 0
imp 39 8
= 10 2
imp 41 12
all 42
imp 43 12
= 17 2
imp 45 12
all 46
imp 47 12
* 2 6
+ 49 7
= 50 24
imp 51 12
all 52
imp 53 12
imp 54 12
imp 48 55
imp 56 12
imp 44 57
imp 58 12
imp 40 59
imp 60 12
= 6 1
imp 61 62
all 63
imp 38 64
all 65"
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
= 312 117
imp 641 89
all 642
imp 643 89
imp 320 408
imp 644 645
all 646
all 647
all 648
all 649
imp 452 573
all 651
all 652
all 653
all 654
imp 600 89
all 656
imp 657 89
all 658
all 659
s 51
+ 661 1
= 662 661
imp 663 89
all 664
imp 665 89
* 661 5
+ 17 667
* 661 1
+ 51 669
= 668 670
imp 671 89
all 672
imp 673 89
imp 674 89
all 675
imp 676 89
+ 117 69
+ 51 70
= 678 679
imp 680 89
all 681
imp 682 89
imp 683 89
all 684
imp 685 89
= 662 5
imp 687 89
all 688
imp 689 89
= 1 51
imp 600 691
all 692
imp 690 693
imp 686 694
hyp
spec 639 1 696
spec 638 51 697
spec 695 661 698
s 661
+ 700 667
= 701 670
imp 702 89
all 703
imp 704 89
imp 705 89
all 706
imp 707 89
+ 700 669
= 668 709
imp 710 89
all 711
imp 712 89
imp 713 89
all 714
imp 715 89
+ 117 667
= 717 709
imp 718 89
all 719
imp 720 89
imp 721 89
all 722
imp 723 89
+ 17 669
= 701 725
imp 726 89
all 727
imp 728 89
imp 729 89
all 730
imp 731 89
= 717 725
imp 733 89
all 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 732 739
imp 724 740
+ 132 667
+ 117 669
= 742 743
imp 744 89
all 745
imp 746 89
imp 747 89
all 748
imp 749 89
= 742 725
imp 751 89
all 752
imp 753 89
imp 754 89
all 755
imp 756 89
imp 739 757
imp 750 758
all 759
all 760
spec 420 661 696
spec 761 1 762
spec 760 700 763
spec 741 51 764
s 700
* 766 5
+ 17 767
* 766 1
+ 700 769
= 768 770
imp 771 89
all 772
imp 773 89
imp 774 89
all 775
imp 776 89
= 669 766
imp 778 89
all 779
imp 780 89
+ 117 767
+ 17 769
= 782 783
imp 784 89
all 785
imp 786 89
imp 787 89
all 788
imp 789 89
imp 790 739
imp 781 791
all 792
= 669 117
imp 794 89
all 795
imp 796 89
imp 320 739
imp 797 798
all 799
all 800
spec 649 661 696
spec 801 766 802
spec 793 1 803
spec 792 700 804
* 661 661
= 806 766
spec 779 661 696
= 806 1
+ 51 51
+ 51 810
+ 51 811
= 1 766
= 766 1
+ 811 51
= 815 1
+ 810 51
+ 51 817
= 818 221
+ 810 1
+ 51 221
= 820 821
+ 51 5
+ 823 1
+ 51 8
= 824 825
all 826
spec 23 51 696
spec 827 51 828
spec 822 51 829
refl 818
law 831
subst 819 817 811 830 832
+ 811 1
+ 51 820
= 834 835
spec 827 810 828
spec 836 51 837
subst 816 818 812 833 838
s 811
= 1 815
+ 811 0
s 842
= 843 198
add0 811
law 845
refl 843
law 847
subst 844 842 811 846 848
addS 811 0
law 850
subst 816 843 840 849 851
refl 815
law 853
subst 841 815 840 852 854
= 766 198
= 700 1
s 810
= 1 817
= 817 1
+ 810 0
s 861
= 862 198
add0 810
law 864
refl 862
law 866
subst 863 861 810 865 867
addS 810 0
law 869
subst 860 862 858 868 870
refl 817
law 872
subst 859 817 858 871 873
= 700 198
= 1 810
= 810 1
+ 51 0
s 878
= 879 198
add0 51
law 881
refl 879
law 883
subst 880 878 51 882 884
addS 51 0
law 886
subst 877 879 661 885 887
refl 810
law 889
subst 876 810 661 888 890
refl 700
law 892
subst 875 661 810 891 893
subst 857 858 817 874 894
subst 857 817 811 830 895
refl 766
law 897
subst 856 700 811 896 898
subst 814 840 815 855 899
subst 814 815 812 839 900
subst 813 766 812 901 898
* 810 810
= 903 1
+ 810 810
spec 822 810 829
* 51 810
+ 907 907
= 908 1
+ 810 907
= 910 820
= 907 1
* 51 51
+ 913 913
= 914 1
+ 51 913
= 916 221
spec 56 51 696
refl 916
law 919
subst 917 913 51 918 920
+ 1 913
= 914 922
refl 914
law 924
subst 923 913 51 918 925
subst 915 916 810 921 926
* 51 221
+ 913 55
= 928 929
* 51 8
* 51 5
+ 932 55
= 931 933
all 934
spec 74 51 696
spec 935 51 936
spec 930 51 937
subst 912 914 810 927 938
refl 910
law 940
subst 911 907 810 939 941
+ 1 907
= 908 943
refl 908
law 945
subst 944 907 810 939 946
subst 909 910 905 942 947
* 810 1
+ 55 55
= 949 950
* 823 1
+ 55 59
= 952 953
all 954
spec 80 51 696
spec 955 51 956
spec 951 810 957
subst 904 908 905 948 958
subst 904 905 812 906 959
* 810 661
= 961 949
refl 961
law 963
subst 962 661 810 891 964
* 1 661
= 806 966
refl 806
law 968
subst 967 661 810 891 969
subst 809 961 903 965 970
subst 809 903 812 960 971
subst 809 812 766 902 972
mp 807 808 973
intro 974
mp 781 805 975
= 766 0
= 1 5
imp 977 978
= 221 766
imp 980 89
all 981
imp 982 89
= 7 766
imp 984 89
all 985
imp 986 89
+ 769 5
= 988 17
imp 989 89
all 990
imp 991 89
imp 992 89
imp 987 993
imp 994 89
imp 983 995
imp 996 89
imp 979 997
imp 998 89
imp 999 89
all 1000
spec 659 1 696
spec 658 766 1002
= 782 770
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
+ 132 767
= 1011 783
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
imp 977 587
= 988 117
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
imp 987 1024
imp 1025 89
imp 983 1026
imp 1027 89
imp 1019 1028
imp 1029 89
= 1 700
imp 1030 1031
spec 1032 1 696
mp 999 1033 696
+ 117 769
= 768 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 790 1042
all 1043
spec 332 766 696
spec 1044 1 1045
spec 1043 5 1046
+ 132 769
= 768 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1030 1055
+ 283 247
= 270 1057
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 633 1064
all 1065
spec 611 5 696
spec 1066 766 1067
spec 1056 1 1068
mp 999 1069 696
mp 1042 1047 1070
subst 1018 1 700 1034 1071
mp 1010 696 1072
intro 1073
gen 1074
mp 1001 1003 1075
intro 1076
dne 1077
mp 777 976 1078
mp 716 765 1079
* 661 0
+ 700 1081
= 1082 670
imp 1083 89
all 1084
imp 1085 89
spec 706 0 696
* 661 51
+ 51 1088
= 1082 1089
spec 1084 51 696
= 1082 1
= 1 1089
= 1089 221
= 1088 1
* 810 51
= 1096 1
spec 951 51 957
subst 1097 914 810 927 1098
= 1088 52
refl 1088
law 1101
subst 1100 661 810 891 1102
subst 1095 1096 810 1099 1103
refl 1089
law 1105
subst 1094 1088 810 1104 1106
subst 1093 1089 811 1107 1106
+ 811 1081
= 1109 834
= 1081 1
* 810 0
mul0 810
law 1113
* 1 0
= 1081 1115
refl 1081
law 1117
subst 1116 661 810 891 1118
subst 1111 1112 0 1114 1119
refl 1109
law 1121
subst 1110 1081 0 1120 1122
+ 1 1081
= 1082 1124
refl 1082
law 1126
subst 1125 700 811 896 1127
subst 1092 1109 842 1123 1128
subst 1092 842 811 846 1129
subst 1092 811 1089 1108 1130
mp 1090 1091 1131
intro 1132
mp 1086 1087 1133
intro 1134
mp 708 1080 1135
mp 677 699 1136
+ 661 0
= 1138 661
spec 664 0 696
= 1138 1
= 1 661
refl 661
law 1143
subst 1142 661 810 891 1144
+ 1 0
= 1138 1146
refl 1138
law 1148
subst 1147 661 810 891 1149
subst 1141 861 810 865 1150
subst 1141 810 661 1145 1151
mp 1139 1140 1152
intro 1153
mp 666 1137 1154
intro 1155
gen 1156
intro 1157
= 448 132
imp 1159 89
imp 393 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 225 1168
spec 460 5 696
spec 1169 1 1170
= 0 1
imp 1172 89
imp 1173 225
imp 102 1174
spec 215 0 696
spec 1175 1 1176
spec 102 1 696
mp 102 1177 1178
refl 0
law 1180
subst 196 0 1 696 1181
mp 196 696 1182
intro 1183
mp 1173 1179 1184
mp 225 1171 1185
imp 573 89
all 1187
imp 1188 89
= 117 0
= 1 132
imp 1190 1191
= 221 132
imp 1193 89
all 1194
imp 1195 89
+ 312 5
= 1197 283
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
imp 472 1202
imp 1203 89
imp 1196 1204
imp 1205 89
imp 1192 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
spec 1209 1 696
imp 478 1208
= 132 0
= 1 283
imp 1214 1215
= 221 283
imp 1217 89
all 1218
imp 1219 89
+ 287 5
v n6
= 1221 1222
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
imp 541 1227
imp 1228 89
imp 1220 1229
imp 1230 89
imp 1216 1231
imp 1232 89
imp 546 1233
all 1234
= 448 1222
imp 1236 89
imp 393 1237
imp 1238 89
= 1 1222
imp 462 1240
v n7
= 562 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 393 1247
imp 1248 89
imp 468 1249
imp 1250 89
imp 1241 1251
imp 1252 89
imp 1239 1253
all 1254
all 1255
spec 654 117 696
spec 1256 17 1257
spec 1235 5 1258
spec 1213 1 1259
mp 452 1260 696
mp 573 1212 1261
intro 1262
mp 1211 696 1263
intro 1264
gen 1265
mp 454 696 1266
intro 1267
dne 1268
mp 1189 696 1269
intro 1270
gen 1271
mp 457 1186 1272
intro 1273
dne 1274
mp 658 696 1275
intro 1276
= 5 5
imp 196 1278
+ 59 17
= 1280 17
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 191 1285
imp 1286 89
imp 225 1287
imp 1288 89
imp 1279 1289
imp 1290 89
spec 656 5 696
refl 5
law 1293
intro 1294
mp 1279 696 1295
imp 225 1173
spec 194 0 696
spec 1297 1 1298
mp 225 1299 696
refl 1
law 1301
subst 978 1 0 696 1302
mp 1172 1300 1303
intro 1304
dne 1305
intro 1306
mp 1288 1296 1307
intro 1308
mp 1291 1292 1309
intro 1310
mp 658 696 1311
intro 1312
mp 197 1277 1313
intro 1314
dne 1315
gen 1316
gen 1317
mp 660 1158 1318
intro 1319
= 0 17
spec 1297 17 1298
= 221 173
imp 1323 89
all 1324
imp 1325 89
imp 191 225
imp 1326 1327
imp 113 225
imp 495 1329
all 1330
spec 130 51 696
spec 1331 198 1332
spec 1328 17 1333
imp 102 427
spec 180 0 696
spec 1335 1 1336
mp 102 1337 1178
mp 427 1334 1338
mp 393 696 696
intro 1340
intro 1341
mp 451 696 1342
intro 1343
dne 1344
mp 393 1339 1345
mp 468 1322 1346
refl 17
law 1348
subst 560 17 0 696 1349
mp 1321 1347 1350
intro 1351
dne 1352
intro 1353
mp 561 696 1354
mp 393 696 1345
spec 564 5 696
mp 449 696 696
intro 1358
intro 1359
mp 451 696 1360
intro 1361
dne 1362
mp 449 1357 1363
intro 1364
mp 566 1356 1365
intro 1366
intro 1367
mp 570 1355 1368
intro 1369
intro 1370
gen 1371
gen 1372
gen 1373
gen 1374
mp 655 1320 1375
intro 1376
* 1222 5
+ 132 1378
* 1222 1
+ 117 1380
= 1379 1381
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
* 1242 5
+ 283 1389
* 1242 1
+ 132 1391
= 1390 1392
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
v n8
* 1400 5
+ 1222 1401
* 1400 1
+ 283 1403
= 1402 1404
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
* 1242 473
+ 283 1412
= 1413 1392
imp 1414 89
all 1415
imp 1416 89
spec 1409 69 696
* 1222 69
+ 132 1419
* 1222 70
+ 117 1421
= 1420 1422
spec 1415 70 696
= 1413 1
* 1222 17
* 1426 5
+ 132 1427
* 1242 117
* 1429 17
+ 283 1430
= 1431 1
+ 283 1426
= 1433 1
= 1379 1
* 1426 1
+ 117 1436
* 1429 5
+ 132 1438
= 1439 1
* 17 1222
* 1 1441
+ 1442 117
* 1242 153
+ 132 1444
= 1 1445
= 1445 1
+ 117 1442
+ 1 132
= 133 1449
spec 15 117 696
spec 1450 1442 1451
= 1445 133
= 1444 1
* 1 17
* 1222 1455
* 5 117
* 1242 1457
= 1458 1
* 1 1426
* 5 1429
= 1461 59
* 1 1242
= 1391 1463
spec 66 1222 696
spec 1464 17 1465
refl 1460
law 1467
subst 1462 1426 1441 1466 1468
* 1 1222
* 1470 17
* 5 1242
* 1472 1
* 5 1391
= 1473 1474
spec 86 1 696
spec 85 1222 1476
spec 1475 17 1477
* 1380 17
* 1389 117
* 1 117
= 1480 1481
spec 1464 1 1465
refl 1479
law 1484
subst 1482 1380 1470 1483 1485
= 1 1480
* 1389 1
* 1242 59
= 1488 1489
* 1401 1
* 1400 59
= 1491 1492
all 1493
spec 86 1222 696
spec 1494 1 1495
spec 1490 17 1496
subst 1487 1479 1456 1497 1485
subst 1459 1479 1471 1486 1498
subst 1459 1471 1460 1478 1499
subst 1459 1460 1442 1469 1500
= 1444 1391
= 247 1481
spec 66 17 696
spec 1503 1 1504
refl 1421
law 1506
subst 1502 70 1455 1505 1507
subst 1454 1456 1442 1501 1508
refl 1422
law 1510
subst 1453 1421 1442 1509 1511
subst 1447 1448 1443 1452 1512
subst 1446 1422 1443 1513 1511
= 1439 133
= 1438 1
* 1441 1
* 117 1242
* 1518 5
= 1519 1
* 17 1470
* 117 1472
= 1522 1
* 1455 1222
* 1457 1
* 5 247
= 1525 1526
spec 85 17 1476
spec 1527 1222 1528
* 70 1222
* 153 1242
= 1531 1463
refl 1530
law 1533
subst 1532 70 1455 1505 1534
= 1 1531
* 153 1
* 117 59
= 1537 1538
* 310 1
* 132 59
= 1540 1541
all 1542
spec 86 17 696
spec 1543 1 1544
spec 1539 1222 1545
subst 1536 1530 1521 1546 1534
subst 1523 1530 1524 1535 1547
subst 1523 1524 1442 1529 1548
* 17 1380
* 117 1389
= 1551 247
refl 1550
law 1553
subst 1552 1380 1470 1483 1554
* 1518 1
* 117 1391
= 1556 1557
spec 1543 1222 1544
spec 1558 1 1559
subst 1520 1550 1521 1555 1560
subst 1520 1521 1442 1549 1561
= 1438 64
refl 1436
law 1564
subst 1563 1426 1441 1466 1565
subst 1516 1517 1442 1562 1566
refl 1437
law 1568
subst 1515 1436 1442 1567 1569
subst 1440 1448 1443 1452 1570
subst 1440 1443 1422 1514 1571
+ 132 64
= 1379 1573
= 1 1429
refl 1426
law 1576
subst 1575 1426 283 696 1577
refl 297
law 1579
subst 1574 283 1426 1578 1580
subst 1435 1437 1422 1572 1581
subst 1434 297 1422 1582 696
+ 283 1455
= 1431 1584
refl 1428
law 1586
subst 1585 1426 283 696 1587
subst 1432 296 1422 1583 1588
* 5 1441
+ 1590 132
= 1 1431
+ 132 1590
+ 283 1
+ 1 283
= 1594 1595
spec 15 132 696
spec 1596 1590 1597
= 1431 1594
= 1430 1
* 1441 5
* 1518 17
= 1602 1
* 5 1222
* 17 1604
* 17 1242
* 117 1606
= 1607 1
* 5 17
* 1609 1222
* 17 117
* 1611 1
* 17 247
= 1612 1613
all 1539
spec 86 5 696
spec 1615 17 1616
spec 1614 1222 1617
* 69 1222
* 473 1242
= 1620 1463
spec 1503 5 1504
refl 1619
law 1623
subst 1621 69 1609 1622 1624
= 1 1620
* 473 1
* 117 70
= 1627 1628
spec 1543 5 1544
spec 1629 1222 1630
subst 1626 1619 1605 1631 1624
subst 1608 1619 1610 1625 1632
subst 1608 1610 1590 1618 1633
* 17 1378
* 1242 17
* 117 1636
= 1637 247
spec 1464 5 1465
refl 1635
law 1640
subst 1638 1378 1604 1639 1641
spec 1558 5 1559
subst 1603 1635 1605 1642 1643
subst 1603 1605 1590 1634 1644
= 1430 1455
refl 1427
law 1647
subst 1646 1426 1441 1466 1648
subst 1600 1601 1590 1645 1649
subst 1599 1427 1590 1650 1587
subst 1432 1593 1591 1598 1651
subst 1592 1428 1591 1652 1587
= 1413 1594
= 1412 1
* 1222 1609
* 1242 1611
= 1657 1
* 5 1426
* 17 1429
= 1660 70
refl 1659
law 1662
subst 1661 1426 1441 1466 1663
* 1604 17
* 1606 1
* 17 1391
= 1666 1667
spec 1615 1222 1616
spec 1668 17 1669
* 1378 17
* 1636 117
= 1672 1481
refl 1671
law 1674
subst 1673 1378 1604 1639 1675
= 1 1672
* 1636 1
* 1242 70
= 1678 1679
spec 1494 5 1495
spec 1680 17 1681
subst 1677 1671 1656 1682 1675
subst 1658 1671 1665 1676 1683
subst 1658 1665 1659 1670 1684
subst 1658 1659 1590 1664 1685
= 1412 1391
refl 1419
law 1688
subst 1687 69 1609 1622 1689
subst 1655 1656 1590 1686 1690
refl 1420
law 1692
subst 1654 1419 1590 1691 1693
subst 1425 1593 1591 1598 1694
subst 1425 1591 1428 1653 1695
subst 1425 1428 1422 1589 1696
mp 1423 1424 1697
intro 1698
mp 1417 1418 1699
intro 1700
mp 1411 696 1701
intro 1702
gen 1703
mp 300 696 1704
intro 1705
dne 1706
mp 1399 696 1707
intro 1708
gen 1709
mp 303 696 1710
intro 1711
dne 1712
mp 1388 696 1713
intro 1714
gen 1715
mp 643 696 1716
intro 1717
dne 1718
intro 1719
intro 1720
gen 1721
gen 1722
gen 1723
gen 1724
mp 650 1377 1725
intro 1726
= 527 17
imp 1728 89
all 1729
imp 1730 89
= 174 132
imp 1732 89
all 1733
imp 1734 89
imp 472 109
imp 1735 1736
imp 408 1737
all 1738
spec 398 5 696
spec 1739 1 1740
spec 396 17 1741
+ 283 153
= 1743 601
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
+ 1222 312
= 311 1751
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
+ 1222 310
= 1759 313
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 320
imp 1758 1767
+ 117 1378
+ 17 1380
= 1769 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
= 1379 1770
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1777 1784
imp 1388 1785
all 1786
all 1787
spec 420 5 696
spec 1788 1 1789
spec 418 117 1790
spec 1768 17 1791
imp 462 1191
= 562 283
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
imp 393 1798
imp 1799 89
imp 468 1800
imp 1801 89
imp 1793 1802
imp 1803 89
= 321 1751
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1804 1811
imp 463 1215
= 589 1222
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
imp 372 1818
imp 1819 89
imp 495 1820
imp 1821 89
imp 1813 1822
imp 1823 89
+ 1242 247
= 270 1825
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1824 1832
all 1833
spec 611 117 696
spec 1834 5 1835
spec 1812 1 1836
mp 633 1837 696
mp 1064 1792 1838
mp 1750 1839 696
mp 608 1742 1840
mp 630 696 696
intro 1842
intro 1843
mp 632 696 1844
intro 1845
dne 1846
= 221 429
imp 1848 89
all 1849
imp 1850 89
= 221 505
imp 1852 89
all 1853
imp 1854 89
= 506 5
imp 1856 89
all 1857
imp 1858 89
imp 1859 225
imp 1855 1860
spec 1331 173 1332
spec 1861 5 1862
= 2 117
imp 1864 89
all 1865
imp 1866 89
spec 1335 17 1336
spec 102 17 696
mp 1867 1868 1869
mp 1851 1863 1870
mp 1731 1871 696
mp 495 1847 1872
mp 372 696 696
intro 1874
intro 1875
mp 628 1873 1876
intro 1877
dne 1878
mp 372 1841 1879
mp 1731 1880 696
intro 1881
gen 1882
intro 1883
intro 1884
gen 1885
gen 1886
gen 1887
mp 640 1727 1888
intro 1889
imp 462 196
+ 153 1
= 1892 132
imp 1893 89
imp 472 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 468 1899
imp 1900 89
imp 1891 1901
imp 1902 89
imp 1903 89
all 1904
= 448 283
imp 1906 89
imp 393 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 495 1912
imp 1913 89
imp 491 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
spec 503 17 696
spec 1919 5 1920
+ 283 312
= 311 1922
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
spec 1927 1 696
+ 5 70
* 17 0
+ 117 1932
= 1931 1933
spec 603 0 696
= 270 1
+ 153 17
= 1937 1
* 117 0
+ 132 1939
= 1 1940
= 1940 1
+ 117 0
add0 117
law 1944
= 1940 133
mul0 17
law 1947
refl 1933
law 1949
subst 1946 1932 0 1948 1950
subst 1942 1943 117 1945 1951
subst 1941 1933 117 1952 1950
= 5 117
imp 462 1954
+ 247 17
= 1956 132
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
imp 389 1961
imp 1962 89
imp 468 1963
imp 1964 89
imp 1955 1965
imp 1966 89
imp 1190 463
= 152 283
imp 1969 89
imp 541 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1196 1975
imp 1976 89
imp 1968 1977
imp 1978 89
imp 1208 1893
imp 1979 1980
imp 1214 463
= 7 1222
imp 1983 89
all 1984
imp 1985 89
* 283 17
+ 1987 1
= 1988 1222
imp 1989 89
imp 1986 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1220 1995
imp 1996 89
imp 1982 1997
imp 1998 89
imp 1233 543
imp 1999 2000
all 2001
= 474 1242
imp 2003 89
imp 472 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 468 2009
imp 2010 89
imp 464 2011
imp 2012 89
imp 1253 1236
imp 2013 2014
all 2015
all 2016
spec 585 117 696
spec 2017 17 2018
spec 2002 1 2019
spec 1981 5 2020
mp 1903 2021 696
mp 1967 2022 696
subst 1938 117 1933 1953 2023
+ 1455 5
= 1 1937
= 1937 42
refl 589
law 2028
subst 2027 70 1455 1505 2029
subst 2026 589 2025 2030 2029
+ 5 1455
= 25 42
spec 15 5 696
spec 2033 1455 2034
= 270 25
refl 1931
law 2037
subst 2036 70 1455 1505 2038
subst 1936 2032 2025 2035 2039
subst 1936 2025 589 2031 2040
subst 1936 589 1933 2024 2041
mp 1934 1935 2042
intro 2043
mp 605 1930 2044
intro 2045
mp 1929 696 2046
intro 2047
gen 2048
mp 1905 1921 2049
intro 2050
dne 2051
intro 2052
gen 2053
gen 2054
gen 2055
mp 612 1890 2056
intro 2057
imp 462 89
imp 1190 462
+ 532 1
= 2061 283
imp 2062 89
imp 541 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 1196 2068
imp 2069 89
imp 2060 2070
imp 2071 89
imp 1208 478
imp 2072 2073
imp 1196 2074
imp 1233 546
imp 1999 2076
imp 1220 2077
all 2078
imp 1253 1239
imp 2013 2080
imp 468 2081
all 2082
all 2083
spec 579 117 696
spec 2084 17 2085
spec 2079 5 2086
spec 2075 1 2087
imp 1321 89
spec 1175 17 1176
mp 1867 2090 1869
subst 196 0 17 696 1181
mp 462 696 2092
intro 2093
mp 2089 2091 2094
mp 468 2088 2095
mp 485 2096 696
mp 573 2097 696
mp 451 2098 1360
intro 2099
dne 2100
mp 449 696 2101
intro 2102
+ 473 5
= 2104 1
mp 561 696 696
intro 2106
intro 2107
mp 572 696 2108
intro 2109
dne 2110
mp 462 2111 696
spec 3 1 696
= 2104 13
= 473 1
* 0 5
spec 49 5 696
= 473 1455
refl 69
law 2119
subst 2118 17 0 696 2120
subst 2115 2116 0 2117 2121
refl 448
law 2123
subst 2114 69 0 2122 2124
subst 2105 2 1 2113 2125
subst 2105 1 117 2112 2126
mp 449 696 2127
intro 2128
mp 2059 2103 2129
intro 2130
dne 2131
intro 2132
intro 2133
gen 2134
gen 2135
gen 2136
gen 2137
mp 586 2058 2138
intro 2139
mp 482 696 696
intro 2141
intro 2142
mp 484 696 2143
intro 2144
dne 2145
mp 468 2146 696
= 2104 132
imp 2148 89
imp 1735 2149
imp 2150 89
+ 312 17
= 2152 283
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 1735 2157
imp 2158 89
imp 531 2154
imp 2160 89
* 283 132
+ 2162 1
= 2163 1222
imp 2164 89
imp 1986 2165
imp 2166 89
= 117 1
= 5 17
imp 2169 89
imp 2168 2170
= 174 283
imp 2172 89
all 2173
imp 2174 89
+ 532 5
= 2176 283
imp 2177 89
imp 2175 2178
imp 2179 89
= 527 1222
imp 2181 89
all 2182
imp 2183 89
+ 2162 17
= 2185 1222
imp 2186 89
imp 2184 2187
imp 2188 89
+ 284 1
= 2190 1222
imp 2191 89
imp 1986 2192
imp 2193 89
= 132 5
imp 2195 549
imp 2196 89
imp 2194 2197
imp 2189 2198
= 506 1242
imp 2200 89
all 2201
imp 2202 89
* 1222 283
+ 2204 117
= 2205 1242
imp 2206 89
imp 2203 2207
imp 2208 89
= 7 1242
imp 2210 89
all 2211
imp 2212 89
+ 1378 1
= 2214 1242
imp 2215 89
imp 2213 2216
imp 2217 89
= 283 5
imp 2168 89
imp 2219 2220
imp 2221 89
imp 2218 2222
imp 2209 2223
all 2224
= 527 1400
imp 2226 89
all 2227
imp 2228 89
* 1242 1222
+ 2230 17
= 2231 1400
imp 2232 89
imp 2229 2233
imp 2234 89
= 7 1400
imp 2236 89
all 2237
imp 2238 89
+ 1389 1
= 2240 1400
imp 2241 89
imp 2239 2242
imp 2243 89
= 1222 5
imp 2245 549
imp 2246 89
imp 2244 2247
imp 2235 2248
all 2249
all 2250
v n9
= 527 2252
imp 2253 89
all 2254
imp 2255 89
* 1400 117
+ 2257 17
= 2258 2252
imp 2259 89
imp 2256 2260
imp 2261 89
= 7 2252
imp 2263 89
all 2264
imp 2265 89
+ 1401 1
= 2267 2252
imp 2268 89
imp 2266 2269
imp 2270 89
imp 2271 551
imp 2262 2272
all 2273
all 2274
all 2275
v n10
= 533 2277
imp 2278 89
imp 531 2279
imp 2280 89
= 542 2277
imp 2282 89
imp 541 2283
imp 2284 89
imp 2285 551
imp 2281 2286
all 2287
all 2288
all 2289
all 2290
spec 558 283 696
spec 2291 132 2292
spec 2276 117 2293
spec 2251 5 2294
spec 2225 1 2295
spec 2199 17 2296
mp 2180 2297 696
mp 2161 2298 696
mp 2169 696 696
intro 2300
intro 2301
mp 2171 2299 2302
intro 2303
dne 2304
subst 2167 5 17 2305 696
intro 2306
mp 531 696 696
mp 2153 2308 696
intro 2309
mp 2161 2307 2310
mp 537 696 2311
intro 2312
gen 2313
mp 2155 696 2314
intro 2315
dne 2316
intro 2317
mp 2156 696 696
intro 2319
intro 2320
mp 2158 696 2321
intro 2322
dne 2323
mp 2156 2318 2324
intro 2325
mp 1735 696 696
intro 2327
intro 2328
mp 2158 696 2329
intro 2330
dne 2331
mp 1735 2326 2332
intro 2333
= 5 132
imp 1190 2335
imp 1196 2159
imp 2337 89
imp 2336 2338
mp 2337 696 696
intro 2340
intro 2341
mp 2339 696 2342
intro 2343
dne 2344
mp 1196 2345 696
mp 2159 2334 2346
intro 2347
mp 475 696 696
intro 2349
intro 2350
mp 477 696 2351
intro 2352
dne 2353
mp 475 2348 2354
intro 2355
mp 472 696 696
intro 2357
intro 2358
mp 477 696 2359
intro 2360
dne 2361
mp 472 2356 2362
intro 2363
mp 478 2364 696
mp 2151 696 2365
intro 2366
gen 2367
mp 480 2147 2368
intro 2369
dne 2370
intro 2371
intro 2372
intro 2373
gen 2374
gen 2375
gen 2376
gen 2377
mp 580 2140 2378
intro 2379
= 283 198
imp 2381 89
all 2382
spec 422 132 696
spec 1861 132 1862
mp 1851 2385 1870
intro 2308
intro 2387
mp 536 696 2388
intro 2389
dne 2390
mp 531 2386 2391
mp 1220 2384 2392
= 132 17
imp 547 89
imp 2394 2395
imp 2396 89
= 506 6
imp 2398 89
all 2399
imp 2400 89
* 198 132
+ 2402 117
= 2403 1222
imp 2404 89
imp 2401 2405
imp 2406 89
* 198 17
+ 2408 5
= 2409 1222
imp 2410 89
imp 178 2411
imp 2412 89
= 118 283
imp 2414 89
all 2415
imp 2416 89
= 1594 117
imp 2418 89
all 2419
imp 2420 89
+ 1222 1
= 2422 5
imp 2423 89
all 2424
imp 2425 89
= 8 1222
imp 2427 89
all 2428
imp 2429 89
= 283 1
imp 2430 2431
imp 2426 2432
spec 219 132 696
spec 2433 17 2434
= 527 173
imp 2436 89
all 2437
imp 2438 89
* 6 117
+ 2440 17
= 2441 1242
+ 58 132
= 2443 1242
= 8 132
imp 2445 89
all 2446
imp 2447 89
imp 2444 2448
imp 2442 2449
imp 2439 2450
= 506 429
imp 2452 89
all 2453
imp 2454 89
* 173 5
+ 2456 117
= 2457 1400
* 173 1
+ 2459 283
= 2460 1400
imp 2461 209
imp 2458 2462
imp 2455 2463
all 2464
+ 507 1
= 2466 505
imp 2467 89
all 2468
imp 2469 89
* 429 5
+ 2471 132
= 2472 2252
+ 434 17
= 2474 2252
imp 2475 209
imp 2473 2476
imp 2470 2477
all 2478
all 2479
= 513 2277
= 516 2277
imp 2482 209
imp 2481 2483
imp 511 2484
all 2485
all 2486
all 2487
v n11
= 513 2489
= 516 2489
imp 2491 209
imp 2490 2492
imp 511 2493
all 2494
all 2495
all 2496
all 2497
spec 525 1222 696
spec 2498 1 2499
spec 2488 5 2500
spec 2480 117 2501
spec 2465 17 2502
spec 2451 132 2503
mp 178 2504 696
mp 2410 2505 696
mp 2404 2506 696
mp 2421 2435 2507
= 2466 173
imp 2509 89
all 2510
imp 2511 89
* 6 283
+ 2513 132
= 2514 1242
+ 58 17
= 2516 1242
imp 2517 2430
imp 2515 2518
imp 2512 2519
s 1222
+ 2521 1
= 2522 429
imp 2523 89
all 2524
imp 2525 89
+ 2456 283
= 2527 1400
+ 2459 117
= 2529 1400
imp 2530 209
imp 2528 2531
imp 2526 2532
all 2533
s 1242
+ 2535 1
= 2536 505
imp 2537 89
all 2538
imp 2539 89
+ 2471 1222
= 2541 2252
imp 2542 2476
imp 2540 2543
all 2544
all 2545
spec 2488 117 2500
spec 2546 5 2547
spec 2534 132 2548
spec 2520 17 2549
mp 2401 2550 696
mp 2404 2551 696
mp 2410 2552 696
mp 2417 2508 2553
mp 2394 696 2554
+ 2402 5
= 2403 2556
= 1449 42
imp 2558 2394
= 1595 13
imp 2560 2219
all 2561
spec 46 117 696
spec 2562 5 2563
spec 2559 2402 2564
= 2514 1
= 1242 1
= 2441 2516
refl 132
law 2569
subst 1215 132 17 2554 2570
refl 2409
law 2572
subst 2568 17 132 2571 2573
= 1 2441
subst 2575 2409 1222 696 2573
subst 2567 2409 2556 2574 2576
subst 2566 1222 2556 2577 696
mp 2557 2565 2578
mp 547 2555 2579
intro 2580
intro 2581
mp 2410 696 696
intro 2583
intro 2584
mp 2412 696 2585
intro 2586
dne 2587
mp 2410 2582 2588
intro 2589
mp 178 696 696
intro 2591
intro 2592
mp 2412 696 2593
intro 2594
dne 2595
mp 178 2590 2596
intro 2597
= 527 5
imp 2599 89
all 2600
imp 2601 89
+ 1481 17
= 2603 1242
imp 2604 89
imp 2602 2605
imp 2606 89
subst 2607 283 198 696 696
mp 2413 2598 2608
intro 2609
mp 2404 696 696
intro 2611
intro 2612
mp 2406 696 2613
intro 2614
dne 2615
mp 2404 2610 2616
intro 2617
mp 2401 696 696
intro 2619
intro 2620
mp 2406 696 2621
intro 2622
dne 2623
mp 2401 2618 2624
intro 2625
= 2466 5
imp 2627 89
all 2628
imp 2629 89
* 1 283
+ 2631 132
= 2632 1242
imp 2633 89
imp 2630 2634
imp 2635 89
subst 2636 283 198 696 696
mp 2407 2626 2637
mp 2397 696 2638
intro 2639
gen 2640
mp 2383 2393 2641
intro 2642
dne 2643
intro 2644
intro 2645
gen 2646
gen 2647
gen 2648
gen 2649
gen 2650
gen 2651
mp 559 2380 2652
intro 2653
* 507 17
+ 2655 132
s 2656
+ 2657 1
= 2658 2656
imp 2659 89
all 2660
imp 2661 89
spec 186 513 696
* 507 5
+ 2664 117
+ 2665 1
= 2666 2656
imp 2667 89
all 2668
imp 2669 89
= 2658 2665
imp 2671 89
all 2672
imp 2673 89
* 2521 117
+ 2675 283
s 2676
+ 2677 1
* 2521 17
+ 2679 132
= 2678 2680
imp 2681 89
all 2682
imp 2683 89
+ 2680 1
= 2685 5
imp 2686 89
all 2687
imp 2688 89
= 2678 5
imp 2690 89
all 2691
imp 2692 89
imp 2689 2693
imp 2684 2694
* 2535 132
+ 2696 1222
s 2697
+ 2698 1
= 2699 17
imp 2700 89
all 2701
imp 2702 89
= 2699 5
imp 2704 89
all 2705
imp 2706 89
imp 113 2707
imp 2703 2708
all 2709
s 513
spec 130 2711 696
spec 2710 516 2712
spec 2695 513 2713
+ 2655 507
+ 2715 1
= 2716 2665
imp 2717 89
all 2718
imp 2719 89
= 2658 2715
imp 2721 89
all 2722
imp 2723 89
+ 2675 2521
= 2678 2725
imp 2726 89
all 2727
imp 2728 89
+ 2725 1
= 2730 5
imp 2731 89
all 2732
imp 2733 89
imp 2734 2693
imp 2729 2735
+ 512 505
spec 2710 2737 2712
spec 2736 516 2738
+ 2655 505
+ 2740 1
= 2741 2715
imp 2742 89
all 2743
imp 2744 89
= 2658 2740
imp 2746 89
all 2747
imp 2748 89
+ 2675 507
= 2678 2750
imp 2751 89
all 2752
imp 2753 89
+ 2750 1
= 2755 5
imp 2756 89
all 2757
imp 2758 89
imp 2759 2693
imp 2754 2760
+ 512 429
spec 2710 2762 2712
spec 2761 2737 2763
= 2711 2762
= 2657 1
imp 2766 2693
spec 115 2711 696
spec 2767 2762 2768
= 1 2740
addS 512 117
law 2771
refl 2762
law 2773
subst 2770 2762 2711 2772 2774
mp 2765 2769 2775
mp 2749 2764 2776
+ 2655 1
= 2778 2655
imp 2779 89
all 2780
imp 2781 89
+ 2675 1
= 2783 2675
imp 2784 89
all 2785
imp 2786 89
+ 2675 5
= 2755 2788
imp 2789 89
all 2790
imp 2791 89
imp 2630 2792
imp 2787 2793
+ 2696 1
= 2795 2696
imp 2796 89
all 2797
imp 2798 89
+ 2696 17
+ 2800 1
+ 2696 5
= 2801 2802
imp 2803 89
all 2804
imp 2805 89
imp 113 2806
imp 2799 2807
all 2808
s 1400
* 2810 283
+ 2811 1
= 2812 117
imp 2813 89
all 2814
imp 2815 89
+ 2811 17
+ 2817 1
= 2818 140
imp 2819 89
all 2820
imp 2821 89
imp 113 2822
imp 2816 2823
all 2824
all 2825
spec 149 512 696
spec 2826 512 2827
spec 2809 429 2828
spec 2794 505 2829
spec 97 512 696
mp 2782 2830 2831
mp 511 2832 696
mp 2745 2777 2833
mp 2724 2739 2834
+ 2664 1
= 2836 2665
imp 2837 89
all 2838
imp 2839 89
= 2716 2664
imp 2841 89
all 2842
imp 2843 89
= 2730 2679
imp 2845 89
all 2846
imp 2847 89
+ 2679 1
= 2849 5
imp 2850 89
all 2851
imp 2852 89
imp 2853 2734
imp 2848 2854
+ 2696 2535
+ 2856 1
= 2857 17
imp 2858 89
all 2859
imp 2860 89
= 2857 5
imp 2862 89
all 2863
imp 2864 89
imp 113 2865
imp 2861 2866
all 2867
spec 130 2737 696
spec 2868 515 2869
spec 2855 516 2870
* 507 173
+ 2872 1
= 2873 2664
imp 2874 89
all 2875
imp 2876 89
= 2716 2872
imp 2878 89
all 2879
imp 2880 89
* 2521 429
= 2730 2882
imp 2883 89
all 2884
imp 2885 89
+ 2882 1
= 2887 5
imp 2888 89
all 2889
imp 2890 89
imp 2891 2734
imp 2886 2892
* 505 6
spec 2868 2894 2869
spec 2893 515 2895
= 2737 2894
= 2715 1
imp 2898 2734
spec 115 2737 696
spec 2899 2894 2900
= 1 2872
mulS 505 5
law 2903
refl 2894
law 2905
subst 2902 2894 2737 2904 2906
mp 2897 2901 2907
mp 2881 2896 2908
= 2466 507
imp 2910 89
all 2911
imp 2912 89
= 2522 2521
imp 2914 89
all 2915
imp 2916 89
* 2521 5
= 2887 2918
imp 2919 89
all 2920
imp 2921 89
imp 2602 2922
imp 2917 2923
= 2536 2535
imp 2925 89
all 2926
imp 2927 89
* 2535 17
+ 2929 1
* 2535 5
= 2930 2931
imp 2932 89
all 2933
imp 2934 89
imp 113 2935
imp 2928 2936
all 2937
+ 2810 1
= 2939 117
imp 2940 89
all 2941
imp 2942 89
* 2810 17
+ 2944 1
= 2945 153
imp 2946 89
all 2947
imp 2948 89
imp 113 2949
imp 2943 2950
all 2951
all 2952
spec 162 505 696
spec 2953 505 2954
spec 2938 6 2955
spec 2924 1 2956
spec 97 505 696
mp 2913 2957 2958
mp 191 2959 696
mp 2877 2909 2960
mp 2844 2871 2961
= 516 516
spec 2838 17 696
refl 516
law 2965
mp 2963 2964 2966
intro 2967
mp 2840 2962 2968
mp 2720 2835 2969
mp 2674 2714 2970
= 516 513
= 2665 1
imp 2973 2689
spec 115 516 696
spec 2974 513 2975
= 1 2656
refl 513
law 2978
subst 2977 513 283 696 2979
subst 2973 283 513 2980 696
mp 2972 2976 2981
mp 2670 2971 2982
mp 2662 2663 2983
intro 2984
imp 209 89
spec 374 1 696
spec 373 5 2987
mp 2986 2988 696
mp 191 2985 2989
intro 2990
dne 2991
intro 2992
intro 2993
intro 2994
gen 2995
gen 2996
gen 2997
gen 2998
gen 2999
gen 3000
mp 526 2654 3001
intro 3002
imp 1905 89
imp 1190 196
imp 546 89
all 3006
imp 3007 89
imp 1196 3008
imp 3009 89
imp 3005 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
spec 3013 5 696
imp 478 2072
imp 546 1999
all 3018
imp 1239 2013
all 3020
all 3021
spec 489 117 696
spec 3022 17 3023
spec 3019 5 3024
spec 3017 1 3025
mp 452 3026 696
mp 485 3016 3027
intro 3028
mp 3015 696 3029
intro 3030
gen 3031
mp 454 696 3032
intro 3033
dne 3034
mp 3004 696 3035
intro 3036
gen 3037
mp 457 1186 3038
intro 3039
dne 3040
mp 502 696 3041
intro 3042
= 0 0
imp 196 3044
* 5 0
+ 3046 1
= 3047 17
imp 3048 89
imp 372 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 225 3054
imp 3055 89
imp 3045 3056
imp 3057 89
spec 500 0 696
intro 1181
mp 3045 696 3060
mp 3055 3061 1307
intro 3062
mp 3058 3059 3063
intro 3064
mp 502 696 3065
intro 3066
mp 197 3043 3067
intro 3068
dne 3069
gen 3070
gen 3071
mp 504 3003 3072
intro 3073
mp 464 696 1354
spec 479 1 696
mp 452 3076 696
intro 3077
intro 3078
mp 482 3075 3079
intro 3080
intro 3081
gen 3082
gen 3083
gen 3084
gen 3085
mp 490 3074 3086
intro 3087
spec 422 1 696
mp 225 3089 696
imp 1899 89
all 3091
imp 3092 89
imp 1912 89
all 3094
imp 3095 89
subst 587 5 198 696 1294
= 7 173
imp 3098 89
all 3099
imp 3100 89
+ 2459 5
= 3102 132
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
imp 3101 3107
imp 3108 89
imp 3109 89
all 3110
spec 446 1 696
spec 445 17 3112
= 7 505
imp 3114 89
all 3115
imp 3116 89
+ 2471 1
= 3118 283
imp 3119 89
imp 3117 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
= 7 507
imp 3129 89
all 3130
imp 3131 89
+ 512 1
= 3133 1222
imp 3134 89
imp 3132 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
spec 3141 1 696
= 174 429
imp 3145 89
all 3146
imp 3147 89
imp 3148 3104
imp 3149 89
spec 3123 5 696
mp 3148 696 696
mp 3103 3152 696
intro 3153
mp 3150 3151 3154
intro 3155
mp 3125 3144 3156
intro 3157
mp 3143 696 3158
intro 3159
gen 3160
mp 3105 696 3161
intro 3162
dne 3163
intro 3164
mp 3106 696 696
intro 3166
intro 3167
mp 3108 696 3168
intro 3169
dne 3170
mp 3106 3165 3171
intro 3172
mp 3101 696 696
intro 3174
intro 3175
mp 3108 696 3176
intro 3177
dne 3178
mp 3101 3173 3179
intro 3180
mp 3109 3181 696
mp 3128 696 3182
intro 3183
gen 3184
mp 3111 3113 3185
intro 3186
dne 3187
subst 3096 198 5 3097 3188
mp 3093 696 3189
intro 3190
gen 3191
mp 201 3090 3192
intro 3193
dne 3194
intro 3195
gen 3196
gen 3197
mp 461 3088 3198
intro 3199
= 435 173
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
imp 433 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 445 3210
all 3211
= 3102 0
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
imp 3101 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
ind 445
+ 58 0
= 3224 0
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 427 3229
imp 3230 89
spec 3220 0 696
spec 427 1 696
mp 427 696 3233
* 198 0
+ 3235 0
= 3236 0
spec 3226 0 696
* 6 0
+ 3239 0
= 3240 1
mul0 198
law 3242
add0 3235
law 3244
subst 3241 3235 0 3243 3245
mp 3237 3238 3246
intro 3247
mp 3228 3234 3248
intro 3249
mp 3231 3232 3250
intro 3251
mp 3222 3223 3252
+ 515 5
= 3254 429
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
imp 3117 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
mp 439 696 696
intro 3265
intro 3266
mp 441 696 3267
intro 3268
dne 3269
* 507 1
+ 3271 5
= 3272 505
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
imp 3132 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
= 6 429
imp 3283 89
s 173
+ 3285 1
= 3286 505
imp 3287 89
all 3288
imp 3289 89
+ 515 173
= 3291 429
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3290 3296
imp 3297 89
spec 3280 6 696
= 174 505
imp 3300 89
all 3301
imp 3302 89
= 173 1
imp 3304 89
s 429
+ 3306 1
= 3307 5
imp 3308 89
all 3309
imp 3310 89
imp 3305 3311
imp 2602 3312
spec 215 6 696
spec 3313 429 3314
mp 3303 3315 696
mp 3284 3316 696
mp 3290 696 3317
+ 434 6
= 3319 173
spec 3293 1 696
+ 512 173
= 3322 1
s 435
+ 512 17
s 3325
= 3326 198
refl 3324
law 3328
subst 3327 435 17 696 3329
addS 434 5
law 3331
subst 3323 3324 173 3330 3332
mp 3320 3321 3333
intro 3334
mp 3295 3318 3335
intro 3336
mp 3298 3299 3337
intro 3338
mp 3282 696 3339
intro 3340
+ 515 0
= 3342 429
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 1855 3347
imp 3348 89
spec 3280 0 696
spec 427 117 696
mp 1855 696 3351
* 429 198
+ 3353 0
= 3354 173
spec 3344 198 696
+ 2894 0
= 3357 1
+ 434 429
= 2737 1
+ 64 1
+ 64 173
= 3361 3362
= 1 505
= 1 173
refl 6
law 3366
subst 3365 6 429 696 3367
refl 429
law 3369
subst 3364 429 6 3368 3370
+ 58 6
refl 3372
law 3373
subst 3363 6 429 3371 3374
subst 3360 3319 173 3333 3375
mulS 429 1
law 3377
add0 3353
law 3379
subst 3358 3353 3359 3378 3380
subst 3358 3359 173 3376 3381
mp 3355 3356 3382
intro 3383
mp 3346 3352 3384
intro 3385
mp 3349 3350 3386
intro 3387
mp 3282 696 3388
intro 3389
mp 3284 3341 3390
intro 3391
dne 3392
mp 3282 696 3393
intro 3394
gen 3395
mp 438 3270 3396
intro 3397
dne 3398
intro 3399
mp 433 696 696
intro 3401
intro 3402
mp 441 696 3403
intro 3404
dne 3405
mp 433 3400 3406
mp 3264 696 3407
intro 3408
gen 3409
mp 444 696 3410
intro 3411
dne 3412
intro 3413
gen 3414
mp 3212 3253 3415
gen 3416
mp 447 3200 3417
intro 3418
gen 1338
mp 428 3419 3420
intro 3421
spec 203 1 696
mp 197 3423 1305
intro 3424
gen 3425
mp 423 3422 3426
intro 3427
+ 283 1378
= 3429 1381
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
+ 1222 1389
= 3437 1392
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
+ 1242 1401
= 3445 1404
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
* 2252 5
+ 1400 3453
* 2252 1
+ 1222 3455
= 3454 3456
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
* 1400 138
+ 1242 3464
= 3465 1404
imp 3466 89
all 3467
imp 3468 89
spec 3461 140 696
* 1242 140
+ 1222 3471
* 1242 25
+ 132 3473
= 3472 3474
spec 3467 25 696
= 3465 1
+ 1222 1429
+ 3478 1389
* 1400 132
+ 1242 3480
* 1400 17
+ 3481 3482
= 3483 1
+ 283 1636
+ 3485 1389
+ 1222 2257
+ 3487 3482
= 3488 1
+ 1390 1636
+ 1222 3482
+ 3491 2257
= 3492 1
+ 1392 1636
+ 283 1401
+ 3495 2257
= 3496 1
+ 1606 132
+ 1463 3498
* 1400 140
+ 283 3500
= 1 3501
= 3501 1
+ 1463 1606
+ 132 3504
* 5 1400
* 117 1400
+ 3506 3507
+ 283 3508
= 3509 1
+ 132 1606
+ 1463 3511
+ 283 3507
+ 3506 3513
+ 3506 1
= 3514 3515
spec 1596 1606 1597
refl 3512
law 3518
subst 3516 3511 3498 3517 3519
+ 283 3515
+ 3506 1594
= 3521 3522
+ 1222 8
+ 5 2422
= 3524 3525
all 3526
spec 34 132 696
spec 3527 1463 3528
spec 3523 1606 3529
subst 3510 3512 3499 3520 3530
= 3501 1594
= 3500 1
* 1242 42
* 1400 376
= 3535 1
+ 1391 1636
+ 1401 2257
= 3538 1
+ 1463 1636
+ 3506 2257
= 3541 3515
* 1 1400
= 1403 3543
spec 66 1242 696
spec 3544 17 3545
refl 3540
law 3547
subst 3542 1636 1606 3546 3548
+ 1 2257
= 3538 3550
spec 3544 1 3545
refl 3537
law 3553
subst 3551 1391 1463 3552 3554
subst 3539 3540 3504 3549 3555
* 1400 8
+ 1401 1403
= 3557 3558
* 2252 8
+ 3453 3455
= 3560 3561
all 3562
spec 74 1242 696
spec 3563 1 3564
spec 3559 17 3565
subst 3536 3537 3504 3556 3566
= 3500 1403
+ 1 117
= 118 3569
spec 15 17 696
spec 3570 1 3571
refl 3473
law 3573
subst 3568 25 42 3572 3574
subst 3533 3534 3504 3567 3575
refl 3474
law 3577
subst 3532 3473 3504 3576 3578
subst 3503 3505 3499 3531 3579
subst 3502 3474 3499 3580 3578
+ 1463 132
+ 3582 1606
+ 3506 283
+ 3584 3507
= 3585 1
+ 3584 1
= 3587 3522
* 17 2252
+ 3589 5
+ 3590 1
+ 3589 8
= 3591 3592
all 3593
spec 23 1463 696
spec 3594 132 3595
spec 3588 1606 3596
subst 3586 3512 3499 3520 3597
+ 3582 1636
+ 3584 2257
= 3600 3587
refl 3599
law 3602
subst 3601 1636 1606 3546 3603
= 3496 3550
= 3495 1
+ 132 1463
spec 1596 1463 1597
= 3495 1594
refl 1392
law 3610
subst 3609 1391 1463 3552 3611
subst 3606 3607 3582 3608 3612
refl 3494
law 3614
subst 3605 1392 3582 3613 3615
subst 3497 3599 3583 3604 3616
subst 3497 3583 3499 3598 3617
subst 3497 3499 3474 3581 3618
= 3492 3550
refl 3490
law 3621
subst 3620 1390 1392 696 3622
subst 3493 3494 3474 3619 3623
+ 1606 283
+ 1472 3625
= 1 3492
+ 1472 283
+ 3628 1606
* 17 1400
+ 3630 1222
+ 3631 3507
= 3632 1
+ 283 1606
+ 1472 3634
+ 1222 3507
+ 3630 3636
+ 3630 1
= 3637 3638
+ 1 1222
= 2422 3640
spec 15 283 696
spec 3641 1606 3642
refl 3635
law 3644
subst 3639 3634 3625 3643 3645
+ 3631 1
+ 3630 2422
= 3647 3648
* 117 2252
+ 3650 5
+ 3651 1
+ 3650 8
= 3652 3653
all 3654
spec 23 1472 696
spec 3655 283 3656
spec 3649 1606 3657
subst 3633 3635 3626 3646 3658
+ 3628 1636
+ 3631 2257
= 3661 3647
refl 3660
law 3663
subst 3662 1636 1606 3546 3664
= 3491 1
+ 283 1472
spec 3641 1472 3642
= 3491 2422
spec 3544 5 3545
refl 1390
law 3671
subst 3669 1389 1472 3670 3672
subst 3666 3667 3628 3668 3673
subst 3620 1390 3628 3674 3622
subst 3493 3660 3629 3665 3675
subst 3493 3629 3626 3659 3676
subst 3627 3490 3626 3677 3622
+ 3625 1472
+ 3507 1222
+ 3680 3630
= 3681 1
+ 1606 3628
+ 3507 3638
+ 3507 1
+ 3630 3685
= 3684 3686
* 132 2252
+ 3688 8
+ 3688 1
+ 5 3690
= 3689 3691
all 3692
spec 34 1606 696
spec 3693 1472 3694
spec 3687 283 3695
+ 1606 3667
+ 1222 3630
+ 3507 3698
= 3699 3685
refl 3697
law 3701
subst 3700 3667 3628 3668 3702
+ 3680 1
+ 3507 2422
= 3704 3705
+ 3688 5
+ 3707 1
= 3708 3689
all 3709
spec 23 1606 696
spec 3710 283 3711
spec 3706 1472 3712
subst 3682 3697 3683 3703 3713
subst 3682 3683 3626 3696 3714
+ 3625 1389
+ 3680 3482
= 3717 3704
refl 3716
law 3719
subst 3718 1389 1472 3670 3720
+ 1 3482
= 3488 3722
= 3487 1
= 3487 2422
refl 3485
law 3726
subst 3725 1636 1606 3546 3727
subst 3724 3634 3625 3643 3728
refl 3486
law 3730
subst 3723 3485 3625 3729 3731
subst 3489 3716 3679 3721 3732
subst 3489 3679 3626 3715 3733
subst 3489 3626 3490 3678 3734
subst 3489 3490 3474 3624 3735
= 3483 3722
refl 3479
law 3738
subst 3737 3478 3485 696 3739
subst 3484 3486 3474 3736 3740
+ 1518 1222
+ 1472 3742
= 1 3483
+ 3742 1472
* 132 1400
+ 3746 1242
+ 3747 3630
= 3748 1
+ 1472 1222
+ 1518 3750
+ 3746 3638
+ 3746 1
+ 3630 3753
= 3752 3754
* 283 2252
+ 3756 8
+ 3756 1
+ 5 3758
= 3757 3759
all 3760
spec 34 1518 696
spec 3761 1472 3762
spec 3755 1222 3763
+ 1222 1472
+ 1518 3765
+ 1242 3630
+ 3746 3767
= 3768 3753
+ 1242 1
+ 1 1242
= 3770 3771
spec 15 1222 696
spec 3772 1472 3773
refl 3766
law 3775
subst 3769 3765 3750 3774 3776
+ 3747 1
+ 3746 3770
= 3778 3779
+ 3756 5
+ 3781 1
= 3782 3757
all 3783
spec 23 1518 696
spec 3784 1222 3785
spec 3780 1472 3786
subst 3749 3766 3751 3777 3787
subst 3749 3751 3743 3764 3788
+ 3742 1389
+ 3747 3482
= 3791 3778
refl 3790
law 3793
subst 3792 1389 1472 3670 3794
= 3481 1
+ 1222 1518
spec 3772 1518 3773
= 3481 3770
spec 3544 117 3545
refl 3478
law 3801
subst 3799 1429 1518 3800 3802
subst 3796 3797 3742 3798 3803
subst 3737 3478 3742 3804 3739
subst 3484 3790 3745 3795 3805
subst 3484 3745 3743 3789 3806
subst 3744 3479 3743 3807 3739
+ 1472 1518
+ 1222 3809
+ 3630 3746
+ 1242 3811
= 3812 1
+ 1472 3797
+ 1242 3746
+ 3630 3815
= 3816 3638
refl 3814
law 3818
subst 3817 3797 3742 3798 3819
+ 1242 3638
+ 3630 3770
= 3821 3822
+ 1400 8
+ 1400 1
+ 5 3825
= 3824 3826
all 3827
spec 34 1222 696
spec 3828 1472 3829
spec 3823 1518 3830
subst 3813 3814 3743 3820 3831
= 3465 3770
= 3464 1
* 1242 376
* 1400 282
= 3836 1
+ 1389 1429
+ 3482 3480
= 3839 1
+ 1472 1429
+ 3630 3480
= 3842 3638
refl 3841
law 3844
subst 3843 1429 1518 3800 3845
+ 1 3480
= 3839 3847
refl 3838
law 3849
subst 3848 1389 1472 3670 3850
subst 3840 3841 3809 3846 3851
* 1400 25
+ 3482 1403
= 3853 3854
spec 3563 5 3564
spec 3855 117 3856
subst 3837 3838 3809 3852 3857
= 3464 1403
spec 1450 5 1451
refl 3471
law 3861
subst 3859 140 376 3860 3862
subst 3834 3835 3809 3858 3863
refl 3472
law 3865
subst 3833 3471 3809 3864 3866
subst 3477 3810 3743 3832 3867
subst 3477 3743 3479 3808 3868
subst 3477 3479 3474 3741 3869
mp 3475 3476 3870
intro 3871
mp 3469 3470 3872
intro 3873
mp 3463 696 3874
intro 3875
gen 3876
mp 1395 696 3877
intro 3878
dne 3879
mp 3452 696 3880
intro 3881
gen 3882
mp 1398 696 3883
intro 3884
dne 3885
mp 3444 696 3886
intro 3887
gen 3888
mp 300 696 3889
intro 3890
dne 3891
mp 3436 696 3892
intro 3893
gen 3894
mp 303 696 3895
intro 3896
dne 3897
intro 3898
intro 3899
gen 3900
gen 3901
gen 3902
gen 3903
mp 421 3428 3904
intro 3905
= 8 117
imp 3907 89
all 3908
imp 3909 89
imp 3910 548
imp 126 3911
spec 219 5 696
spec 3912 1 3913
+ 5 132
= 527 3915
imp 3916 89
all 3917
imp 3918 89
imp 3919 126
imp 415 3920
+ 5 283
= 174 3922
imp 3923 89
all 3924
imp 3925 89
imp 3926 113
imp 1777 3927
all 3928
spec 384 17 696
spec 3929 5 3930
spec 3921 1 3931
mp 320 3932 696
= 118 376
imp 3934 89
all 3935
imp 3936 89
= 527 132
imp 3938 89
all 3939
imp 3940 89
= 133 5
imp 3942 89
all 3943
imp 3944 89
imp 3945 2602
imp 3941 3946
= 506 17
imp 3948 89
all 3949
imp 3950 89
imp 113 1859
imp 3951 3952
all 3953
spec 130 6 696
spec 3954 17 3955
spec 3947 42 3956
mp 389 3957 696
spec 3935 1 696
mp 2033 3959 3572
intro 3960
mp 3937 3958 3961
mp 380 3933 3962
mp 113 3914 3963
= 7 286
imp 3965 89
all 3966
imp 3967 89
= 174 3915
imp 3969 89
all 3970
imp 3971 89
imp 3972 113
imp 408 3973
spec 3929 1 3930
spec 3974 5 3975
+ 17 284
+ 132 287
= 3977 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 415 3985
+ 17 1378
= 3987 1381
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 1777 3994
all 3995
spec 332 17 696
spec 3996 5 3997
spec 3986 1 3998
mp 320 3999 696
mp 329 3976 4000
= 118 286
imp 4002 89
all 4003
imp 4004 89
imp 3945 191
imp 1735 4006
+ 5 17
imp 113 2602
imp 1731 4009
all 4010
spec 130 198 696
spec 4011 17 4012
spec 4007 4008 4013
mp 393 4014 696
= 18 4008
spec 4003 5 696
spec 3570 5 3571
mp 4016 4017 4018
intro 4019
mp 4005 4015 4020
mp 3968 4001 4021
mp 209 3964 4022
intro 4023
intro 4024
intro 4025
gen 4026
gen 4027
gen 4028
mp 399 3906 4029
intro 4030
= 174 17
imp 4032 89
all 4033
imp 4034 89
spec 186 5 696
+ 376 1
= 4037 17
imp 4038 89
all 4039
imp 4040 89
= 527 282
imp 4042 89
all 4043
imp 4044 89
+ 282 1
= 4046 5
imp 4047 89
all 4048
imp 4049 89
imp 4050 2602
imp 4045 4051
spec 3954 42 3955
spec 4052 5 4053
mp 380 4054 696
imp 191 4050
imp 408 4056
+ 17 283
+ 4058 1
= 4059 5
imp 4060 89
all 4061
imp 4062 89
imp 191 4063
imp 1777 4064
all 4065
spec 367 17 696
spec 4066 1 4067
spec 4057 5 4068
mp 329 4069 4000
imp 126 89
imp 4071 393
spec 374 5 696
spec 4072 1 4073
mp 205 4074 696
mp 372 4070 4075
mp 4041 4055 4076
mp 4035 4036 4077
intro 4078
dne 4079
intro 4080
intro 4081
gen 4082
gen 4083
gen 4084
mp 385 4031 4085
intro 4086
imp 978 89
spec 215 1 696
spec 214 5 4089
imp 4071 3910
spec 211 5 696
spec 4091 1 4092
mp 205 4093 696
mp 209 4090 4094
imp 548 126
spec 115 5 696
spec 4096 1 4097
subst 978 1 5 696 1302
mp 109 4098 4099
mp 113 696 4100
intro 4101
mp 4088 4095 4102
intro 4103
gen 4104
gen 4105
mp 375 4087 4106
intro 4107
= 25 173
imp 4109 89
all 4110
imp 4111 89
= 118 429
imp 4113 89
all 4114
imp 4115 89
imp 2602 126
imp 4116 4117
= 133 17
imp 4119 89
all 4120
imp 4121 89
imp 113 3945
imp 4122 4123
all 4124
spec 130 5 696
spec 4125 6 4126
spec 4118 1 4127
spec 107 5 696
mp 4112 4128 4129
mp 191 4130 696
+ 117 132
+ 4132 1
= 4133 17
imp 4134 89
all 4135
imp 4136 89
= 164 17
imp 4138 89
all 4139
imp 4140 89
= 4133 140
imp 4142 89
all 4143
imp 4144 89
+ 132 283
+ 4146 1
= 4147 138
imp 4148 89
all 4149
imp 4150 89
= 139 5
imp 4152 89
all 4153
imp 4154 89
= 4147 5
imp 4156 89
all 4157
imp 4158 89
imp 4155 4159
imp 4151 4160
+ 283 1222
+ 4162 1
= 4163 17
imp 4164 89
all 4165
imp 4166 89
= 4163 5
imp 4168 89
all 4169
imp 4170 89
imp 113 4171
imp 4167 4172
all 4173
spec 130 286 696
spec 4174 25 4175
spec 4161 5 4176
= 118 117
imp 4178 89
all 4179
imp 4180 89
= 133 132
imp 4182 89
all 4183
imp 4184 89
= 1594 5
imp 4186 89
all 4187
imp 4188 89
+ 132 5
= 4147 4190
imp 4191 89
all 4192
imp 4193 89
imp 4189 4194
imp 4185 4195
= 1594 283
imp 4197 89
all 4198
imp 4199 89
+ 283 17
+ 4201 1
+ 283 5
= 4202 4203
imp 4204 89
all 4205
imp 4206 89
imp 113 4207
imp 4200 4208
all 4209
= 2422 117
imp 4211 89
all 4212
imp 4213 89
+ 1222 17
+ 4215 1
= 4216 140
imp 4217 89
all 4218
imp 4219 89
imp 113 4220
imp 4214 4221
all 4222
all 4223
spec 149 17 696
spec 4224 17 4225
spec 4210 117 4226
spec 4196 1 4227
spec 97 17 696
mp 4181 4228 4229
= 312 5
imp 4231 89
all 4232
imp 4233 89
= 287 5
imp 4235 89
all 4236
imp 4237 89
imp 197 4189
imp 4238 4239
spec 239 117 696
spec 4240 1 4241
+ 138 287
= 296 4243
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 4234
imp 4234 4250
imp 4252 89
imp 4251 4253
+ 4201 1380
= 3429 4255
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 4238
imp 4238 4262
imp 4264 89
imp 4263 4265
imp 4266 89
+ 117 1389
+ 342 1391
= 4268 4269
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
= 1380 5
imp 4277 89
all 4278
imp 4279 89
imp 4276 4280
imp 4280 4276
imp 4282 89
imp 4281 4283
imp 4284 89
all 4285
spec 357 117 696
spec 4286 17 4287
spec 4267 1 4288
mp 4251 696 696
intro 4290
intro 4291
mp 4254 4289 4292
intro 4293
dne 4294
= 3429 1770
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
= 1 140
refl 25
law 4304
subst 4303 25 5 696 4305
subst 4302 5 25 4306 696
mp 4250 4295 4307
mp 4234 4242 4308
mp 197 4309 696
mp 3945 4230 4310
mp 4145 4177 4311
= 140 1
imp 4313 4155
spec 115 25 696
spec 4314 5 4315
mp 110 4316 696
mp 4141 4312 4317
intro 4318
imp 1859 2220
spec 194 17 696
spec 4320 5 4321
mp 1731 4322 696
+ 17 0
= 1943 1
= 1943 118
refl 4324
law 4327
subst 4326 0 1 1303 4328
subst 4325 25 5 696 4329
= 1 1943
add0 17
law 4332
subst 4331 4324 17 4333 4328
subst 2168 4324 5 4330 4334
mp 37 4323 4335
intro 4336
mp 197 4319 4337
mp 4137 696 4338
intro 4339
gen 4340
mp 112 4131 4341
intro 4342
dne 4343
intro 4344
intro 4345
gen 4346
gen 4347
gen 4348
mp 368 4108 4349
intro 4350
+ 0 312
= 321 4352
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
+ 0 287
= 3977 4360
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 4367 4234
spec 280 17 696
spec 4368 1 4369
+ 342 310
+ 1943 312
= 4371 4372
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
+ 286 284
+ 4324 287
= 4380 4381
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
= 400 4360
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4388 4395
+ 282 1378
+ 286 1380
= 4397 4398
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4405 1388
all 4406
+ 282 1389
+ 286 1391
= 4408 4409
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
+ 132 1389
+ 117 1391
= 4417 4418
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4416 4425
all 4426
all 4427
spec 308 17 696
spec 4428 1 4429
spec 4407 0 4430
spec 4396 5 4431
+ 132 117
+ 4433 284
= 4434 401
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
+ 5 0
= 1 4324
add0 5
law 4444
refl 4442
law 4446
subst 4443 4442 5 4445 4447
refl 8
law 4449
spec 3986 8 3998
mp 350 4451 696
subst 3985 8 8 4450 4452
subst 4441 5 4442 4448 4453
mp 4379 4432 4454
mp 4359 4370 4455
intro 4456
mp 351 696 4457
= 4371 322
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
+ 4433 287
= 3977 4466
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4441 4473
spec 3996 8 3997
spec 4474 5 4475
+ 132 0
+ 4477 287
= 3977 4478
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 4395 4388
imp 1388 4405
all 4487
imp 4425 4416
all 4489
all 4490
spec 337 17 696
spec 4491 1 4492
spec 4488 0 4493
spec 4486 5 4494
imp 4234 4367
spec 340 17 696
spec 4496 1 4497
mp 259 4498 696
mp 4359 4495 4499
subst 4485 8 8 4450 4500
subst 4441 4442 5 4445 4501
mp 4465 4476 4502
intro 4503
mp 352 4458 4504
intro 4505
gen 4506
gen 4507
gen 4508
mp 358 4351 4509
intro 4510
= 311 4352
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
+ 17 1939
= 4519 271
imp 4520 89
all 4521
imp 4522 89
spec 4516 0 696
+ 5 1932
+ 0 70
= 4525 4526
spec 4521 1 696
= 4519 1
= 153 1
+ 0 153
= 1 4531
= 4531 1
+ 0 1455
spec 3 1455 696
= 4531 2
refl 4526
law 4537
subst 4536 70 1455 1505 4538
subst 4533 4534 1455 4535 4539
subst 4532 4526 1455 4540 4538
subst 4530 1455 4526 4541 1505
= 1 153
refl 70
law 4544
subst 4543 70 5 696 4545
subst 548 70 4526 4542 4546
= 4519 25
refl 4525
law 4549
subst 4548 1932 0 1948 4550
subst 4529 4442 5 4445 4551
subst 4529 5 4526 4547 4552
mp 4527 4528 4553
intro 4554
mp 4523 4524 4555
intro 4556
mp 4518 696 4557
intro 4558
gen 4559
mp 235 696 4560
intro 4561
dne 4562
intro 4563
gen 4564
gen 4565
mp 341 4511 4566
intro 4567
+ 117 283
+ 4569 1378
+ 4132 1380
= 4570 4571
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
+ 132 1222
+ 4579 1389
+ 4146 1391
= 4580 4581
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
+ 4569 1426
= 4589 4571
imp 4590 89
all 4591
imp 4592 89
spec 4586 5 696
spec 4591 1 696
= 4589 1
+ 17 296
+ 117 1433
= 4598 1
+ 17 297
+ 117 1379
= 4601 1
+ 2631 286
+ 4132 1378
= 1 4604
= 4604 1
+ 286 2631
+ 4132 1604
= 4608 1
+ 2631 117
+ 17 4610
+ 1604 1
+ 117 4612
+ 1604 118
= 4613 4614
+ 132 8
+ 5 133
= 4616 4617
all 4618
spec 34 17 696
spec 4619 2631 4620
spec 4615 117 4621
+ 117 2631
+ 17 4623
+ 132 1604
+ 117 4625
= 4626 118
spec 1450 2631 1451
refl 4624
law 4629
subst 4627 4623 4610 4628 4630
+ 117 133
= 4133 4632
+ 4190 1
= 4634 4616
all 4635
spec 23 17 696
spec 4636 117 4637
spec 4633 2631 4638
subst 4609 4624 4611 4631 4639
subst 4609 4611 4603 4622 4640
= 4604 4133
= 1380 1470
spec 66 283 696
spec 4643 1 4644
refl 288
law 4646
subst 4642 287 2631 4645 4647
subst 4606 4607 4603 4641 4648
subst 4605 288 4603 4649 4647
= 4601 118
= 1379 133
subst 4652 287 2631 4645 1580
subst 1435 4623 4610 4628 4653
refl 4600
law 4655
subst 4651 297 4610 4654 4656
subst 4602 4611 4603 4622 4657
subst 4602 4603 288 4650 4658
= 4598 118
refl 4597
law 4661
subst 4660 296 297 696 4662
subst 4599 4600 288 4659 4663
* 5 283
+ 4665 282
= 1 4598
+ 4665 132
+ 17 4668
+ 1441 1
+ 117 4670
+ 1441 118
= 4671 4672
spec 4619 4665 4620
spec 4673 132 4674
+ 132 4665
spec 1596 4665 1597
= 1433 1594
spec 4643 5 4644
refl 296
law 4680
subst 4678 284 4665 4679 4681
subst 1434 4676 4668 4677 4682
subst 4660 296 4668 4683 4662
subst 4599 4669 4666 4675 4684
subst 4667 4597 4666 4685 4662
+ 282 4665
+ 4569 1441
= 4688 1
+ 17 4676
+ 283 1441
+ 117 4691
= 4692 118
refl 4690
law 4694
subst 4693 4676 4668 4677 4695
+ 4569 1
+ 117 1594
= 4697 4698
spec 4636 132 4637
spec 4699 4665 4700
subst 4689 4690 4669 4696 4701
subst 4689 4669 4666 4675 4702
= 4589 4697
refl 285
law 4705
subst 4704 284 4665 4679 4706
subst 4596 4687 4666 4703 4707
subst 4596 4666 4597 4686 4708
subst 4596 4597 288 4664 4709
mp 289 4595 4710
intro 4711
mp 4593 4594 4712
intro 4713
mp 4588 696 4714
intro 4715
gen 4716
mp 300 696 4717
intro 4718
dne 4719
mp 4578 696 4720
intro 4721
gen 4722
mp 303 696 4723
intro 4724
dne 4725
intro 4726
gen 4727
gen 4728
gen 4729
gen 4730
mp 338 4568 4731
intro 4732
= 400 3978
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
+ 283 1380
= 1379 4741
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
spec 4746 1 696
= 313 311
spec 4735 5 696
+ 132 1987
= 1 4752
refl 311
law 4754
subst 4753 311 313 696 4755
mp 4750 4751 4756
intro 4757
mp 4737 4749 4758
intro 4759
mp 4748 696 4760
intro 4761
gen 4762
mp 316 696 4763
intro 4764
dne 4765
mp 4740 696 4766
intro 4767
gen 4768
mp 319 696 4769
intro 4770
dne 4771
intro 4772
gen 4773
gen 4774
gen 4775
mp 333 4733 4776
intro 4777
+ 132 1380
= 3429 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
+ 283 1391
= 3437 4787
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
= 1433 4779
imp 4795 89
all 4796
imp 4797 89
spec 4792 5 696
spec 4796 1 696
= 4597 4600
+ 1 1433
+ 1 1379
= 4802 4803
= 1433 1379
imp 4804 4805
+ 1 3478
= 4807 13
= 3478 5
imp 4808 4809
all 4810
spec 46 296 696
spec 4811 297 4812
spec 4806 17 4813
= 1 4601
subst 4815 4600 4603 4658 4656
subst 4606 4603 4600 4816 4649
subst 4596 288 4600 4817 696
= 1 4589
subst 4819 285 4666 4708 4706
subst 4599 4666 285 4820 4685
subst 4599 285 4600 4818 4821
mp 4801 4814 4822
mp 298 4800 4823
intro 4824
mp 4798 4799 4825
intro 4826
mp 4794 696 4827
intro 4828
gen 4829
mp 291 696 4830
intro 4831
dne 4832
mp 4786 696 4833
intro 4834
gen 4835
mp 294 696 4836
intro 4837
dne 4838
intro 4839
gen 4840
gen 4841
gen 4842
gen 4843
mp 309 4778 4844
intro 4845
+ 117 151
= 312 4847
imp 4848 89
all 4849
imp 4850 89
= 312 151
imp 4852 89
all 4853
imp 4854 89
= 287 4190
imp 4856 89
all 4857
imp 4858 89
= 287 132
imp 4860 89
all 4861
imp 4862 89
imp 4859 4863
imp 4238 4864
= 1380 18
imp 4866 89
all 4867
imp 4868 89
= 1380 17
imp 4870 89
all 4871
imp 4872 89
imp 4869 4873
imp 4280 4874
all 4875
spec 268 117 696
spec 4876 17 4877
spec 4865 153 4878
= 153 153
spec 4853 5 696
refl 153
law 4882
mp 4880 4881 4883
intro 4884
mp 4855 4879 4885
= 247 270
spec 4849 1 696
= 310 1
= 1 4847
refl 270
law 4891
subst 4890 270 271 696 4892
+ 0 310
= 1 4894
= 4894 1
+ 0 1481
spec 3 1481 696
= 4894 2
* 1 132
= 312 4900
spec 66 117 696
spec 4901 1 4902
refl 271
law 4904
subst 4899 247 1481 4903 4905
subst 4896 4897 1481 4898 4906
subst 4895 271 1481 4907 4905
subst 4889 1481 271 4908 4903
subst 4889 271 270 4893 4909
mp 4887 4888 4910
intro 4911
mp 4851 4886 4912
mp 644 696 4913
intro 4914
gen 4915
mp 274 696 4916
intro 4917
dne 4918
mp 251 696 4919
intro 4920
gen 4921
mp 277 696 4922
intro 4923
dne 4924
intro 4925
gen 4926
gen 4927
mp 281 4846 4928
intro 4929
= 247 4008
imp 4931 89
all 4932
imp 4933 89
= 312 17
imp 4935 89
all 4936
imp 4937 89
= 312 18
imp 4939 89
all 4940
imp 4941 89
imp 4942 4234
imp 4938 4943
= 287 17
imp 4945 89
all 4946
imp 4947 89
= 287 18
imp 4949 89
all 4950
imp 4951 89
imp 4952 4238
imp 4948 4953
all 4954
spec 263 17 696
spec 4955 1 4956
spec 4944 5 4957
mp 259 4958 696
spec 2033 1 2034
subst 4234 8 13 4960 696
mp 4934 4959 4961
intro 4962
intro 4963
gen 4964
gen 4965
gen 4966
mp 269 4930 4967
intro 4968
= 312 342
imp 4970 89
all 4971
= 287 117
imp 4973 89
all 4974
imp 4975 89
+ 4433 1
= 4977 132
imp 4978 89
all 4979
imp 4980 89
spec 92 132 696
subst 4280 0 17 1350 4982
intro 4983
= 118 0
imp 4985 89
all 4986
imp 4987 89
spec 245 17 696
+ 0 132
= 4133 4990
imp 4991 89
all 4992
imp 4993 89
+ 0 5
= 4634 4995
imp 4996 89
all 4997
imp 4998 89
= 133 0
imp 5000 89
all 5001
imp 5002 89
imp 4999 5003
+ 4203 1
= 5005 18
imp 5006 89
all 5007
imp 5008 89
= 1594 17
imp 5010 89
all 5011
imp 5012 89
imp 5009 5013
all 5014
spec 171 17 696
spec 5015 0 5016
spec 5004 117 5017
= 4977 4990
imp 5019 89
all 5020
imp 5021 89
= 4133 4433
imp 5023 89
all 5024
imp 5025 89
+ 283 132
= 4147 5027
imp 5028 89
all 5029
imp 5030 89
+ 5027 1
= 5032 5
imp 5033 89
all 5034
imp 5035 89
imp 5036 4159
imp 5031 5037
+ 0 117
spec 4174 342 4175
spec 5038 5039 5040
= 286 342
= 4132 1
imp 5043 4159
spec 115 286 696
spec 5044 342 5045
= 1 4433
spec 1450 17 1451
refl 342
law 5049
subst 5047 342 286 5048 5050
mp 5042 5046 5051
mp 5026 5041 5052
= 133 4990
imp 5054 89
all 5055
imp 5056 89
= 5032 283
imp 5058 89
all 5059
imp 5060 89
imp 4189 5036
imp 5061 5062
+ 1222 283
+ 5064 1
= 5065 17
imp 5066 89
all 5067
imp 5068 89
= 5065 5
imp 5070 89
all 5071
imp 5072 89
imp 113 5073
imp 5069 5074
all 5075
spec 130 342 696
spec 5076 117 5077
spec 5063 5039 5078
mp 4981 5079 696
= 117 5039
= 132 1
imp 5082 4189
spec 115 117 696
spec 5083 5039 5084
= 1 4990
spec 3 117 696
refl 5039
law 5088
subst 5086 5039 117 5087 5089
mp 5081 5085 5090
mp 5057 5080 5091
mp 5022 5053 5092
mp 4994 5018 5093
mp 4988 4989 5094
mp 462 4984 5095
intro 5096
= 2190 132
imp 5098 89
all 5099
imp 5100 89
= 4977 284
imp 5102 89
all 5103
imp 5104 89
= 5032 1426
imp 5106 89
all 5107
imp 5108 89
+ 1426 1
= 5110 5
imp 5111 89
all 5112
imp 5113 89
imp 5114 5036
imp 5109 5115
spec 5076 312 5077
spec 5116 117 5117
= 342 312
= 4433 1
imp 5120 5036
spec 115 342 696
spec 5121 312 5122
= 1 284
refl 312
law 5125
subst 5124 312 342 696 5126
mp 5119 5123 5127
mp 5105 5118 5128
= 1988 132
imp 5130 89
all 5131
imp 5132 89
= 2190 1987
imp 5134 89
all 5135
imp 5136 89
* 1222 117
= 5110 5138
imp 5139 89
all 5140
imp 5141 89
+ 5138 1
= 5143 5
imp 5144 89
all 5145
imp 5146 89
imp 5147 5114
imp 5142 5148
+ 1429 1
= 5150 17
imp 5151 89
all 5152
imp 5153 89
= 5150 5
imp 5155 89
all 5156
imp 5157 89
imp 113 5158
imp 5154 5159
all 5160
spec 130 312 696
spec 5161 310 5162
spec 5149 117 5163
= 2422 1222
imp 5165 89
all 5166
imp 5167 89
= 5110 1378
imp 5169 89
all 5170
imp 5171 89
imp 113 5172
imp 5168 5173
= 3770 1242
imp 5175 89
all 5176
imp 5177 89
+ 1636 1
= 5179 1389
imp 5180 89
all 5181
imp 5182 89
imp 113 5183
imp 5178 5184
all 5185
= 3825 117
imp 5187 89
all 5188
imp 5189 89
+ 3482 1
= 5191 153
imp 5192 89
all 5193
imp 5194 89
imp 113 5195
imp 5190 5196
all 5197
all 5198
spec 162 132 696
spec 5199 132 5200
spec 5186 1 5201
spec 5174 5 5202
spec 97 132 696
mp 4200 5203 5204
mp 209 5205 4094
mp 5137 5164 5206
= 310 117
= 1987 1
imp 5209 5147
spec 115 310 696
spec 5210 117 5211
mp 5208 5212 696
mp 5133 5207 5213
mp 5101 5129 5214
mp 4981 5097 5215
mp 4976 696 5216
intro 5217
= 1380 132
imp 5219 89
all 5220
imp 5221 89
spec 5220 1 696
= 3978 4433
+ 1 1378
= 5225 1449
= 1378 132
imp 5226 5227
+ 1 1636
= 5229 13
= 1636 5
imp 5230 5231
all 5232
spec 46 287 696
spec 5233 117 5234
spec 5228 132 5235
= 3429 1
+ 1987 287
+ 5138 1378
= 5239 1
* 283 25
* 1222 140
= 5242 1
= 5242 1380
refl 5241
law 5245
subst 5244 25 5 696 5246
subst 5243 284 4433 696 5247
= 1 5242
* 1222 118
+ 5138 1380
= 5250 5251
* 1242 8
+ 1389 1391
= 5253 5254
all 5255
spec 74 283 696
spec 5256 17 5257
spec 5252 1 5258
subst 5249 5241 5238 5259 5246
subst 5240 5241 4433 5248 5260
= 3429 5225
= 1 5138
refl 1987
law 5264
subst 5263 1987 132 696 5265
refl 3978
law 5267
subst 5262 132 1987 5266 5268
subst 5237 5238 4433 5261 5269
mp 5224 5236 5270
mp 4973 5223 5271
intro 5272
mp 5222 696 5273
intro 5274
gen 5275
mp 112 696 5276
intro 5277
dne 5278
mp 4976 696 5279
intro 5280
mp 205 5218 5281
intro 5282
dne 5283
mp 4976 696 5284
intro 5285
gen 5286
mp 4972 696 5287
intro 5288
dne 5289
mp 4938 696 5290
intro 5291
gen 5292
mp 250 696 5293
intro 5294
dne 5295
intro 5296
intro 5297
gen 5298
gen 5299
gen 5300
mp 264 4969 5301
intro 5302
spec 219 1 696
spec 218 0 5304
mp 244 5305 696
mp 102 5306 1178
intro 5307
gen 5308
mp 246 5303 5309
intro 5310
= 1892 17
imp 5312 89
all 5313
imp 5314 89
= 118 153
imp 5316 89
all 5317
imp 5318 89
= 133 151
imp 5320 89
all 5321
imp 5322 89
= 152 5
imp 5324 89
all 5325
imp 5326 89
imp 5327 3945
imp 5323 5328
imp 113 4189
imp 5013 5330
all 5331
spec 130 17 696
spec 5332 70 5333
spec 5329 5 5334
= 133 310
imp 5336 89
all 5337
imp 5338 89
imp 225 5339
spec 231 17 696
spec 5340 1 5341
mp 225 5342 1185
mp 5319 5335 5343
imp 4530 5327
spec 115 70 696
spec 5345 5 5346
mp 233 5347 696
mp 5315 5344 5348
intro 5349
= 153 247
subst 5351 1 0 696 4545
subst 4530 1932 0 1948 5352
subst 548 70 0 5353 4546
mp 463 696 5354
intro 5355
mp 197 5350 5356
mp 122 696 5357
intro 5358
gen 5359
mp 235 696 5360
intro 5361
dne 5362
intro 5363
intro 5364
gen 5365
gen 5366
mp 240 5311 5367
intro 5368
* 17 51
+ 5370 1
= 5371 69
imp 5372 89
all 5373
imp 5374 89
= 25 5370
imp 5376 89
all 5377
imp 5378 89
* 117 51
= 118 5380
imp 5381 89
all 5382
imp 5383 89
+ 5380 1
= 5385 5
imp 5386 89
all 5387
imp 5388 89
imp 5389 126
imp 5384 5390
* 5 51
spec 4125 5392 4126
spec 5391 59 5393
= 5 5392
spec 4096 5392 4097
= 1 5370
spec 53 5 696
refl 5392
law 5399
subst 5397 5392 5 5398 5400
mp 5395 5396 5401
mp 5379 5394 5402
= 25 17
imp 5404 89
all 5405
imp 5406 89
= 5385 153
imp 5408 89
all 5409
imp 5410 89
imp 225 5411
imp 4181 5412
= 152 310
imp 5414 89
all 5415
imp 5416 89
imp 113 5417
imp 4185 5418
all 5419
= 1988 153
imp 5421 89
all 5422
imp 5423 89
imp 113 5424
imp 2421 5425
all 5426
all 5427
spec 162 5 696
spec 5428 5 5429
spec 5420 51 5430
spec 5413 1 5431
spec 97 5 696
mp 5407 5432 5433
mp 225 5434 696
mp 5375 5403 5435
intro 5436
gen 5437
gen 5438
mp 232 5369 5439
intro 5440
spec 3954 1 3955
spec 4010 5 5442
imp 549 2602
imp 126 5444
spec 215 5 696
spec 5445 1 5446
mp 113 5447 696
mp 192 5448 696
mp 191 5443 5449
mp 209 5450 696
mp 4035 4036 5451
intro 5452
dne 5453
intro 5454
intro 5455
gen 5456
gen 5457
mp 220 5441 5458
intro 5459
mp 197 3423 696
= 506 117
imp 5462 89
all 5463
imp 5464 89
spec 5463 1 696
+ 505 5
= 5467 1
= 1 138
refl 140
law 5470
subst 5469 140 17 696 5471
subst 560 17 140 5472 1349
= 5467 133
+ 51 3569
+ 117 198
+ 132 6
= 1 5477
= 5477 1
+ 117 221
+ 132 823
= 5481 1
+ 51 118
+ 51 4190
= 5484 221
spec 1450 1 1451
refl 5483
law 5487
subst 5485 118 3569 5486 5488
+ 132 221
+ 51 133
= 5490 5491
+ 283 8
+ 5 1594
= 5493 5494
all 5495
spec 34 117 696
spec 5496 51 5497
spec 5492 1 5498
subst 5482 5483 5475 5489 5499
= 5477 133
= 6 1
+ 1 51
spec 15 1 696
spec 14 51 5504
+ 5 51
= 1 5506
= 5506 1
s 1146
s 4442
= 5510 198
add0 1
law 5512
refl 5509
law 5514
subst 5511 1146 1 5513 5515
addS 1 0
law 5517
subst 5508 5509 198 5516 5518
refl 5503
law 5520
subst 5507 5503 198 5519 5521
subst 5502 5503 221 5505 5522
refl 5476
law 5524
subst 5501 198 221 5523 5525
subst 5479 5480 5475 5500 5526
subst 5478 5476 5475 5527 5525
+ 51 117
+ 5529 1
+ 51 132
+ 5531 5
= 5532 1
+ 5531 1
= 5534 5491
spec 827 117 828
spec 5535 1 5536
subst 5533 5483 5475 5489 5537
= 5467 13
= 505 1
+ 117 51
spec 1450 51 1451
+ 132 51
= 1 5543
= 5543 1
s 1943
s 4477
= 5547 198
refl 5546
law 5549
subst 5548 1943 117 1945 5550
addS 117 0
law 5552
subst 5545 5546 429 5551 5553
refl 5541
law 5555
subst 5544 5541 429 5554 5556
subst 5540 5541 5529 5542 5557
refl 527
law 5559
subst 5539 429 5529 5558 5560
subst 5468 5530 5475 5538 5561
subst 5468 5475 5476 5528 5562
subst 5474 198 5 3097 5563
subst 5468 140 17 5473 5564
mp 1728 5466 5565
intro 5566
mp 5465 696 5567
intro 5568
gen 5569
mp 201 5461 5570
intro 5571
dne 5572
mp 1731 696 5573
intro 5574
= 117 118
subst 5576 0 1 1303 4334
subst 2168 25 5 696 5577
mp 37 696 5578
intro 5579
dne 5580
mp 1731 696 5581
intro 5582
mp 197 5575 5583
intro 5584
dne 5585
mp 1731 696 5586
intro 5587
gen 5588
mp 112 696 5589
intro 5590
dne 5591
intro 5592
intro 5593
gen 5594
gen 5595
mp 216 5460 5596
intro 5597
imp 191 89
= 8 173
imp 5600 89
all 5601
imp 5602 89
imp 5599 5603
all 5604
imp 211 5605
all 5606
imp 102 89
imp 5608 244
all 5609
ind 211
mp 102 696 1178
intro 5612
dne 5613
intro 5614
gen 5615
mp 5610 5611 5616
= 25 429
imp 5618 89
all 5619
imp 5620 89
= 8 505
imp 5622 89
all 5623
imp 5624 89
spec 180 1 696
spec 179 17 5626
imp 3945 89
imp 5628 2448
spec 5629 1 696
imp 3945 2401
spec 180 17 696
spec 5631 1 5632
mp 126 5633 696
subst 1859 198 5 3097 5634
mp 1731 696 5635
intro 5636
mp 4071 5630 5637
mp 3910 5627 5638
subst 5625 198 5 3097 5639
mp 5621 696 5640
intro 5641
gen 5642
mp 201 5461 5643
intro 5644
dne 5645
mp 5603 696 5646
intro 5647
= 8 429
imp 5649 89
all 5650
imp 5651 89
spec 102 6 696
subst 5652 0 1 1303 5653
mp 5603 696 5654
intro 5655
mp 197 5648 5656
intro 5657
dne 5658
intro 5659
gen 5660
intro 5661
gen 5662
mp 5607 5617 5663
mp 212 5598 5664
intro 5665
= 198 0
imp 5667 89
= 6 198
imp 5669 89
all 5670
imp 5671 89
imp 5668 5672
imp 203 5673
all 5674
imp 3044 89
= 0 198
imp 5677 89
all 5678
imp 5679 89
imp 5676 5680
ind 203
mp 3044 696 1181
intro 5683
dne 5684
intro 5685
mp 5681 5682 5686
= 198 198
spec 5670 1 696
refl 198
law 5690
mp 5688 5689 5691
intro 5692
intro 5693
intro 5694
gen 5695
mp 5675 5687 5696
mp 204 5666 5697
intro 5698
mp 191 5443 696
spec 115 1 696
spec 114 5 5701
subst 587 5 1 696 1294
mp 978 5702 5703
mp 209 5700 5704
mp 4035 4036 5705
intro 5706
intro 5707
gen 5708
gen 5709
mp 195 5699 5710
intro 5711
nz 1
law 5713
+ 5 198
= 5715 4442
+ 1 6
= 5717 1146
= 6 0
imp 5718 5719
+ 1 173
= 5721 13
= 173 5
imp 5722 5723
all 5724
spec 46 198 696
spec 5725 0 5726
spec 5720 5 5727
+ 17 6
= 5729 1
+ 173 5
= 5731 1
subst 5732 5 4442 4448 696
+ 51 13
= 1 5731
+ 51 17
+ 5736 5
= 5737 1
+ 51 18
= 5739 221
refl 825
law 5741
subst 5740 8 13 4960 5742
+ 5736 1
+ 51 25
= 5744 5745
spec 827 5 828
spec 5746 1 5747
subst 5738 825 5734 5743 5748
= 5731 13
spec 2033 51 2034
+ 17 51
= 1 5752
= 5752 1
s 4324
= 5755 198
refl 5510
law 5757
subst 5756 4442 5 4445 5758
addS 5 0
law 5760
subst 5754 5510 6 5759 5761
refl 5506
law 5763
subst 5753 5506 6 5762 5764
subst 3304 5506 823 5751 5765
refl 7
law 5767
subst 5750 6 823 5766 5768
subst 5732 824 5734 5749 5769
subst 5735 7 5734 5770 5768
+ 5 221
+ 17 823
= 5773 1
+ 17 221
= 5775 5745
+ 117 8
+ 5 118
= 5777 5778
all 5779
spec 34 5 696
spec 5780 51 5781
spec 5776 1 5782
subst 5774 825 5734 5743 5783
= 5729 25
refl 5715
law 5786
subst 5785 198 221 5523 5787
subst 5730 5772 5734 5784 5788
subst 5730 5734 7 5771 5789
subst 5730 7 4442 5733 5790
mp 5716 5728 5791
mp 5667 5714 5792
mp 89 696 5793
intro 5794
gen 5795
mp 184 696 5796
intro 5797
dne 5798
intro 5799
gen 5800
mp 187 5712 5801
intro 5802
spec 2437 1 696
+ 429 5
= 5805 198
subst 587 5 25 4306 1294
= 5805 1
+ 51 42
s 25
s 140
= 1 5811
= 5811 1
+ 42 51
+ 376 51
= 5815 1
+ 1 5736
= 5772 825
spec 34 1 696
spec 33 51 5819
spec 5818 17 5820
+ 1 5752
+ 5 5541
= 5823 8
spec 3570 51 3571
refl 5822
law 5826
subst 5824 5752 5736 5825 5827
= 4037 5778
spec 23 1 696
spec 22 17 5830
spec 5829 51 5831
subst 5816 5822 5817 5828 5832
subst 5816 5817 5809 5821 5833
s 42
= 1 5815
+ 42 0
s 5837
+ 376 0
s 5839
= 5840 198
add0 42
law 5842
refl 5838
law 5844
subst 5841 5837 42 5843 5845
addS 42 0
law 5847
subst 5816 5838 5835 5846 5848
refl 5814
law 5850
subst 5836 5814 5835 5849 5851
= 5811 198
refl 5810
law 5854
subst 5853 25 42 3572 5855
subst 5813 5835 5814 5852 5856
subst 5813 5814 5809 5834 5857
subst 5812 5810 5809 5858 5855
+ 5529 5
= 5860 1
+ 51 140
= 5862 221
refl 5745
law 5864
subst 5863 25 42 3572 5865
= 5530 5483
spec 827 17 828
spec 5867 1 5868
subst 5861 5745 5809 5866 5869
= 5805 13
= 429 1
= 1 5541
= 5541 1
= 5546 198
refl 5755
law 5876
subst 5875 4324 17 4333 5877
addS 17 0
law 5879
subst 5874 5755 173 5878 5880
refl 5752
law 5882
subst 5873 5752 173 5881 5883
subst 5872 5752 5736 5825 5884
refl 174
law 5886
subst 5871 173 5736 5885 5887
subst 5808 5744 5809 5870 5888
subst 5808 5809 5810 5859 5889
subst 5806 25 5 5807 5890
mp 175 5804 5891
intro 5892
mp 2439 696 5893
intro 5894
gen 5895
mp 112 696 5896
intro 5897
dne 5898
intro 5899
gen 5900
gen 5901
mp 181 5803 5902
intro 5903
spec 135 1 696
+ 118 5
= 5906 18
= 4634 118
= 4190 117
imp 5908 5909
= 4202 8
= 4201 5
imp 5911 5912
all 5913
spec 40 118 696
spec 5914 17 5915
spec 5910 5 5916
+ 4190 17
= 5918 1
+ 1 376
+ 138 5
= 1 5921
= 5921 1
+ 282 5
= 5924 1
+ 5 3569
spec 5780 1 5781
spec 32 117 5927
+ 17 4190
= 5929 25
refl 5778
law 5931
subst 5930 118 3569 5486 5932
+ 17 133
= 4046 5934
= 164 5777
all 5936
spec 23 5 696
spec 5937 117 5938
spec 5935 1 5939
subst 5925 5778 5926 5933 5940
subst 5925 5926 5920 5928 5941
= 5921 13
refl 164
law 5944
subst 5943 140 376 3860 5945
subst 5923 4037 5920 5942 5946
subst 5922 164 5920 5947 5945
+ 3569 5
+ 3915 17
= 5950 1
+ 1 140
+ 5 138
= 5953 8
refl 5952
law 5955
subst 5954 140 376 3860 5956
+ 3915 1
= 5958 4617
spec 22 117 5830
spec 5959 5 5960
subst 5951 5952 5920 5957 5961
= 5918 42
refl 5906
law 5964
subst 5963 118 3569 5486 5965
subst 5919 5949 5920 5962 5966
subst 5919 5920 164 5948 5967
subst 5919 164 18 696 5968
mp 5907 5917 5969
mp 119 5905 5970
intro 5971
mp 137 696 5972
intro 5973
gen 5974
mp 167 696 5975
intro 5976
dne 5977
intro 5978
gen 5979
gen 5980
gen 5981
mp 172 5904 5982
intro 5983
* 283 117
+ 5985 1
= 5986 151
imp 5987 89
all 5988
imp 5989 89
* 1222 132
+ 5991 1
= 5992 5985
imp 5993 89
all 5994
imp 5995 89
+ 1457 312
+ 5985 5997
= 5998 151
spec 5994 5997 696
* 17 132
+ 6001 64
+ 5991 6002
= 6003 1481
= 1 4215
refl 4203
law 6006
subst 6005 4203 132 696 6007
subst 1215 132 4203 6008 2570
* 4215 5
+ 6001 6010
+ 5991 6011
* 4215 1
= 6012 6013
= 1 4190
refl 118
law 6016
subst 6015 118 17 696 6017
subst 560 17 118 6018 1349
= 6012 1
* 117 283
+ 1457 6021
+ 2631 6022
+ 64 6023
* 4203 118
* 4215 4190
= 1 6026
= 6026 1
* 3922 3569
+ 17 1222
* 6030 3915
= 6031 1
+ 64 1457
+ 2631 6021
+ 6033 6034
+ 1609 6001
* 132 1222
+ 1604 6037
+ 6036 6038
= 6039 1
+ 1457 6034
+ 64 6041
+ 6001 6038
+ 1609 6043
+ 1609 1
= 6044 6045
+ 6001 4612
+ 6001 1
+ 1604 6048
= 6047 6049
+ 6021 8
+ 6021 1
+ 5 6052
= 6051 6053
all 6054
spec 34 1457 696
spec 6055 2631 6056
spec 6050 6021 6057
refl 6042
law 6059
subst 6046 6041 6023 6058 6060
+ 6036 1
+ 1609 6048
= 6062 6063
+ 1611 5
+ 6065 1
+ 1611 8
= 6066 6067
all 6068
spec 23 64 696
spec 6069 1457 6070
spec 6064 6034 6071
subst 6040 6042 6024 6061 6072
* 5 3569
* 283 3569
+ 6074 6075
* 17 3915
* 1222 3915
+ 6077 6078
= 6079 1
+ 6033 6075
+ 6036 6078
= 6082 6062
= 6078 1
+ 287 5985
+ 1378 5991
= 6086 1
+ 2631 5985
+ 1604 5991
= 6089 4612
spec 4643 117 4644
refl 6088
law 6092
subst 6090 5985 6021 6091 6093
+ 1 5991
= 6086 6095
refl 6085
law 6097
subst 6096 287 2631 4645 6098
subst 6087 6088 6034 6094 6099
* 1222 8
+ 1378 1380
= 6101 6102
spec 5256 1 5257
spec 6103 117 6104
subst 6084 6085 6034 6100 6105
refl 6081
law 6107
subst 6083 6075 6034 6106 6108
+ 1 6078
= 6079 6110
= 6077 1
+ 59 1457
+ 69 6001
+ 1 6001
= 6114 6115
= 70 1455
spec 66 5 696
spec 6117 1 6118
refl 6113
law 6120
subst 6116 59 64 6119 6121
* 117 8
+ 153 247
= 6123 6124
all 6125
spec 74 5 696
spec 6126 1 6127
spec 72 117 6128
subst 6112 6113 6033 6122 6129
refl 6076
law 6131
subst 6111 6074 6033 6130 6132
subst 6080 6081 6035 6109 6133
* 6030 1
+ 70 1380
= 6135 6136
* 140 1
+ 247 59
= 6138 6139
all 6140
spec 80 5 696
spec 6141 283 6142
spec 6137 3569 6143
subst 6032 6076 6035 6134 6144
subst 6032 6035 6024 6073 6145
* 3922 118
* 6030 4190
= 6148 6135
refl 6147
law 6150
subst 6149 118 3569 5486 6151
* 1 4190
= 6026 6153
spec 3641 5 3642
refl 6025
law 6156
subst 6154 4203 3922 6155 6157
subst 6028 6147 6029 6152 6158
subst 6028 6029 6024 6146 6159
subst 6027 6025 6024 6160 6157
+ 2631 1457
+ 64 6162
+ 6021 6163
+ 1604 6001
+ 1609 6165
+ 6037 6166
= 6167 1
+ 6021 6162
+ 64 6169
+ 6037 6165
+ 1609 6171
= 6172 6045
= 6171 1
+ 6021 1457
+ 2631 6175
+ 6037 6001
+ 1604 6177
= 6178 4612
+ 6037 1
+ 1 6037
= 6180 6181
spec 15 6021 696
spec 6182 1457 6183
refl 6176
law 6185
subst 6179 6175 6022 6184 6186
+ 6037 4612
+ 1604 6180
= 6188 6189
* 283 1242
+ 6191 8
+ 6191 1
+ 5 6193
= 6192 6194
all 6195
spec 34 6021 696
spec 6196 2631 6197
spec 6190 1457 6198
subst 6174 6176 6023 6187 6199
refl 6170
law 6201
subst 6173 6169 6023 6200 6202
+ 6037 6045
+ 1609 6180
= 6204 6205
spec 6196 64 6197
spec 6206 6162 6207
subst 6168 6170 6024 6203 6208
* 4203 1
+ 1457 6210
+ 6021 6211
+ 6037 6011
= 6213 6180
= 6011 1
+ 64 2631
+ 1457 6216
+ 1609 1604
+ 6001 6218
= 6219 1
+ 1457 2631
+ 64 6221
+ 6001 1604
+ 1609 6223
= 6224 6045
= 6048 6115
spec 15 1457 696
spec 6226 2631 6227
refl 6222
law 6229
subst 6225 6221 6162 6228 6230
+ 6001 6045
= 6232 6063
spec 6055 64 6056
spec 6233 2631 6234
subst 6220 6222 6163 6231 6235
= 6011 6048
= 6010 1
* 3922 1
* 6030 5
= 6240 1
+ 59 287
+ 69 1378
= 6243 1
+ 64 287
+ 1609 1378
= 6246 6045
refl 6245
law 6248
subst 6247 287 2631 4645 6249
= 6243 5225
refl 6242
law 6252
subst 6251 59 64 6119 6253
subst 6244 6245 6216 6250 6254
spec 6137 1 6143
subst 6241 6242 6216 6255 6256
= 6010 64
refl 6210
law 6259
subst 6258 4203 3922 6155 6260
subst 6238 6239 6216 6257 6261
refl 6211
law 6263
subst 6237 6210 6216 6262 6264
subst 6215 6217 6163 6236 6265
refl 6212
law 6267
subst 6214 6211 6163 6266 6268
+ 1 6011
= 6012 6270
+ 5985 6211
refl 6272
law 6273
subst 6271 5985 6021 6091 6274
subst 6020 6212 6164 6269 6275
subst 6020 6164 6024 6209 6276
subst 6020 6024 6025 6161 6277
subst 6014 118 17 6019 6278
subst 6004 4203 132 6009 6279
mp 5999 6000 6280
intro 6281
mp 5996 696 6282
intro 6283
gen 6284
mp 121 696 6285
intro 6286
dne 6287
mp 5990 696 6288
intro 6289
gen 6290
mp 136 696 6291
intro 6292
dne 6293
intro 6294
intro 6295
gen 6296
gen 6297
gen 6298
gen 6299
mp 163 5984 6300
intro 6301
+ 283 117
+ 6303 1
= 6304 138
imp 6305 89
all 6306
imp 6307 89
+ 1222 132
+ 6309 1
= 6310 6303
imp 6311 89
all 6312
imp 6313 89
+ 6303 8
= 6315 138
spec 6312 8 696
+ 6309 18
= 6318 3569
= 6318 4216
= 6318 1
+ 5 4569
+ 1 6322
+ 4203 118
+ 4215 4190
= 1 6325
= 6325 1
+ 3922 3569
+ 6030 3915
= 6329 1
+ 1 4569
+ 5 6331
spec 32 4569 5927
+ 283 3569
+ 5 6334
+ 1222 3915
+ 17 6336
= 6337 25
= 6336 1
+ 1 6303
+ 5 6309
= 6341 8
spec 3641 117 3642
refl 6340
law 6344
subst 6342 6303 4569 6343 6345
+ 1242 8
+ 5 3770
= 6347 6348
all 6349
spec 34 283 696
spec 6350 1 6351
spec 3526 117 6352
subst 6339 6340 6331 6346 6353
refl 6335
law 6355
subst 6338 6334 6331 6354 6356
+ 6030 1
+ 17 2422
= 6358 6359
spec 5937 283 5938
spec 6360 3569 6361
subst 6330 6335 6332 6357 6362
subst 6330 6332 6323 6333 6363
+ 3922 118
+ 6030 4190
= 6366 6358
refl 6365
law 6368
subst 6367 118 3569 5486 6369
+ 1 4190
= 6325 6371
refl 6324
law 6373
subst 6372 4203 3922 6155 6374
subst 6327 6365 6328 6370 6375
subst 6327 6328 6323 6364 6376
subst 6326 6324 6323 6377 6374
+ 4569 13
+ 4579 4008
= 6380 1
+ 1 3922
+ 117 6382
+ 5 6030
+ 132 6384
= 6385 1
+ 117 3922
+ 1 6387
+ 132 6030
+ 5 6389
= 6390 8
+ 132 25
= 6392 5934
spec 5496 5 5497
spec 6393 283 6394
refl 6388
law 6396
subst 6391 6387 6322 6395 6397
spec 5496 1 5497
spec 4618 3922 6399
subst 6386 6388 6323 6398 6400
+ 283 13
+ 117 6402
+ 1222 4008
+ 132 6404
= 6405 133
= 6404 1
+ 1 4203
+ 5 4215
= 6409 8
refl 6408
law 6411
subst 6410 4203 3922 6155 6412
spec 3526 5 6352
subst 6407 6408 6382 6413 6414
refl 6403
law 6416
subst 6406 6402 6382 6415 6417
+ 4579 1
+ 132 2422
= 6419 6420
= 5005 5493
all 6422
spec 23 117 696
spec 6423 283 6424
spec 6421 13 6425
subst 6381 6403 6383 6418 6426
subst 6381 6383 6323 6401 6427
+ 4569 8
+ 4579 18
= 6430 6419
refl 6429
law 6432
subst 6431 8 13 4960 6433
+ 1 18
= 6318 6435
refl 6315
law 6437
subst 6436 6303 4569 6343 6438
subst 6321 6429 6379 6434 6439
subst 6321 6379 6323 6428 6440
subst 6321 6323 6324 6378 6441
subst 6320 118 17 6019 6442
subst 6319 4203 132 6009 6443
mp 6316 6317 6444
intro 6445
mp 6314 696 6446
intro 6447
gen 6448
mp 121 696 6449
intro 6450
dne 6451
mp 6308 696 6452
intro 6453
gen 6454
mp 136 696 6455
intro 6456
dne 6457
intro 6458
intro 6459
gen 6460
gen 6461
gen 6462
gen 6463
mp 150 6302 6464
intro 6465
= 4616 17
spec 2419 8 696
+ 283 18
= 6469 1
= 6469 13
= 1 4201
refl 4190
law 6473
subst 6472 4190 117 696 6474
refl 117
law 6476
subst 1191 117 4190 6475 6477
+ 1 3915
+ 4201 5
= 1 6480
= 6480 1
+ 4058 5
= 6483 1
+ 5 1449
spec 32 132 5927
+ 17 4203
= 6487 25
spec 1596 1 1597
refl 4617
law 6490
subst 6488 133 1449 6489 6491
+ 17 1594
= 4059 6493
spec 5937 132 5938
spec 6494 1 6495
subst 6484 4617 6485 6492 6496
subst 6484 6485 6479 6486 6497
= 6480 13
spec 1596 5 1597
refl 4634
law 6501
subst 6499 4190 3915 6500 6502
subst 6482 5958 6479 6498 6503
subst 6481 4634 6479 6504 6502
+ 132 13
+ 283 4008
= 6507 1
+ 5 4201
= 6509 8
refl 6371
law 6511
subst 6510 4190 3915 6500 6512
spec 3527 1 3528
spec 5495 5 6514
subst 6508 6371 6479 6513 6515
= 6469 1594
refl 4616
law 6518
subst 6517 8 13 4960 6519
subst 6470 6506 6479 6516 6520
subst 6470 6479 4634 6505 6521
subst 6471 4190 117 6478 6522
subst 6470 118 17 6019 6523
mp 6467 6468 6524
intro 6525
mp 2421 696 6526
intro 6527
gen 6528
mp 121 696 6529
intro 6530
dne 6531
mp 4122 696 6532
intro 6533
gen 6534
mp 121 696 6535
intro 6536
dne 6537
intro 6538
intro 6539
gen 6540
gen 6541
gen 6542
mp 131 6466 6543
intro 6544
= 4442 1
spec 111 0 696
= 4324 1
subst 6548 5 1 696 4445
mp 6546 6547 6549
intro 6550
intro 6551
gen 6552
gen 6553
mp 116 6545 6554
intro 6555
= 5503 198
spec 105 51 696
= 1 6
subst 6559 198 221 5523 5691
subst 5508 221 198 6560 5505
mp 6557 6558 6561
intro 6562
gen 6563
mp 108 6556 6564
intro 6565
spec 100 1 696
mp 3 6567 2113
intro 6568
gen 6569
mp 103 6566 6570
intro 6571
= 1146 1
spec 95 0 696
mp 6573 6574 5513
intro 6575
gen 6576
mp 98 6572 6577
intro 6578
= 1115 0
spec 90 0 696
mul0 1
law 6582
mp 6580 6581 6583
intro 6584
gen 6585
mp 93 6579 6586
intro 6587
* 69 198
* 5 198
* 17 6590
= 6589 6591
imp 84 6592
all 6593
* 59 0
* 5 1115
= 6595 6596
ind 84
* 69 0
= 6599 1
= 1932 70
= 1 3046
refl 1115
law 6603
subst 6602 1115 0 6583 6604
refl 3046
law 6606
subst 6601 0 1115 6605 6607
= 1 1932
mul0 5
law 6610
subst 6609 3046 0 6611 6607
subst 1172 3046 6596 6608 6612
mul0 59
law 6614
subst 6600 0 6596 6613 6615
mp 6597 6598 6616
* 473 6
= 6618 1
+ 82 69
* 473 5
+ 6621 473
= 6622 1
+ 83 69
* 117 69
+ 6625 473
= 6626 1
+ 59 5
* 17 6628
+ 69 17
* 117 6630
= 6631 247
* 17 6
= 1 6633
mulS 5 1
law 6635
refl 6590
law 6637
subst 6634 6590 6628 6636 6638
refl 6629
law 6640
subst 6632 6628 6590 6639 6641
= 1 6631
* 117 448
+ 6625 247
= 6644 6645
* 132 8
+ 310 312
= 6647 6648
all 6649
spec 74 17 696
spec 6650 59 6651
spec 6646 5 6652
subst 6643 6629 6624 6653 6641
subst 6627 6629 6591 6642 6654
+ 1 473
= 6622 6656
refl 6620
law 6658
subst 6657 82 83 696 6659
subst 6623 6624 6591 6655 6660
mulS 69 1
law 6662
subst 6619 6620 6591 6661 6663
intro 6664
gen 6665
mp 6594 6617 6666
gen 6667
gen 6668
mp 87 6588 6669
intro 6670
* 342 5
= 6672 1
* 1 18
* 5 342
= 6675 1
+ 1455 64
+ 1457 1609
= 6678 1
+ 70 64
+ 153 1609
= 6681 1892
spec 66 1 696
spec 65 5 6683
refl 6680
law 6685
subst 6682 64 59 6684 6686
+ 1 1609
= 6678 6688
spec 65 17 6683
refl 6677
law 6691
subst 6689 1455 70 6690 6692
subst 6679 6680 77 6687 6693
* 5 118
+ 1457 59
= 6695 6696
spec 74 1 696
spec 73 17 6698
spec 6697 5 6699
subst 6676 6677 77 6694 6700
* 342 1
* 1 342
= 6702 6703
spec 66 18 696
spec 6704 1 6705
subst 6673 6674 77 6701 6706
gen 6707
gen 6708
gen 6709
mp 81 6671 6710
intro 6711
* 17 5715
* 17 198
+ 69 6714
= 6713 6715
imp 72 6716
all 6717
* 5 1146
+ 59 3046
= 6719 6720
ind 72
* 17 4442
= 6723 1
= 69 1
+ 59 0
+ 69 0
= 6727 448
refl 6726
law 6729
subst 6728 0 3046 6612 6730
= 1 6727
add0 59
law 6733
subst 6732 6726 59 6734 6730
subst 6725 6726 6720 6731 6735
= 6723 70
refl 6719
law 6738
subst 6737 1146 1 5513 6739
subst 6724 59 6720 6736 6740
mp 6721 6722 6741
* 117 5729
= 6743 1
* 17 9
s 18
* 117 6746
= 6747 1
+ 68 17
* 117 18
+ 6750 117
= 6751 1
+ 71 17
+ 473 153
+ 6754 117
= 6755 1
+ 70 17
+ 69 6757
+ 153 117
+ 473 6759
= 6760 474
* 117 6
= 1 6762
mulS 17 1
law 6764
refl 6714
law 6766
subst 6763 6714 6757 6765 6767
refl 6758
law 6769
subst 6761 6757 6714 6768 6770
+ 6754 1
+ 473 1892
= 6772 6773
+ 2176 1
+ 532 8
= 6775 6776
all 6777
spec 23 69 696
spec 6778 70 6779
spec 6774 17 6780
subst 6756 6758 6715 6771 6781
= 6751 3569
refl 6749
law 6784
subst 6783 68 71 696 6785
subst 6752 6753 6715 6782 6786
mulS 17 8
law 6788
subst 6748 6749 6715 6787 6789
= 6743 247
addS 5 1
law 6792
refl 6713
law 6794
subst 6791 5715 9 6793 6795
subst 6744 6745 6715 6790 6796
intro 6797
gen 6798
mp 6718 6742 6799
gen 6800
gen 6801
mp 75 6712 6802
intro 6803
* 198 5
= 6590 6805
imp 65 6806
all 6807
= 1115 48
ind 65
= 3046 1
= 1 2116
spec 49 1 696
refl 48
law 6814
subst 6812 48 0 6813 6815
subst 6811 0 48 6816 6583
mp 6809 6810 6817
= 6633 1
= 6630 1
+ 64 5
* 6 17
= 1 6822
spec 62 1 696
spec 61 5 6824
refl 6805
law 6826
subst 6823 6805 6821 6825 6827
= 6630 42
refl 6628
law 6830
subst 6829 59 64 696 6831
subst 6820 6821 6805 6828 6832
subst 6819 6628 6805 6833 6636
intro 6834
gen 6835
mp 6808 6818 6836
gen 6837
mp 67 6804 6838
intro 6839
* 6 198
+ 6590 198
= 6841 6842
imp 61 6843
all 6844
+ 1115 0
= 3235 6846
ind 61
= 3239 1
+ 3046 0
= 1 6850
add0 1115
law 6852
refl 6846
law 6854
subst 6851 6846 1115 6853 6855
subst 1172 1115 6846 6856 6605
subst 6849 0 6846 6857 3243
mp 6847 6848 6858
* 173 6
= 6860 1
+ 2456 173
= 6862 1
+ 60 6
+ 69 5
+ 6865 173
= 6866 1
+ 60 5
s 6868
+ 6865 17
s 6870
= 6871 1
+ 6628 1
s 6873
+ 6630 5
s 6875
= 6876 1
+ 6628 198
+ 6630 6
= 6879 5717
refl 6878
law 6881
subst 6880 6628 6590 6639 6882
= 1 6879
addS 6628 1
law 6885
subst 6884 6878 6874 6886 6882
subst 6877 6878 6842 6883 6887
= 6871 198
+ 6865 1
+ 448 5
= 6890 6891
+ 2104 1
+ 474 5
= 6893 6894
all 6895
spec 29 59 696
spec 6896 1 6897
spec 6892 5 6898
refl 6869
law 6900
subst 6889 6868 6873 6899 6901
subst 6872 6874 6842 6888 6902
addS 60 5
law 6904
subst 6867 6869 6842 6903 6905
= 6862 5721
subst 6907 58 60 696 3374
subst 6863 6864 6842 6906 6908
mulS 6 1
law 6910
subst 6861 3372 6842 6909 6911
intro 6912
gen 6913
mp 6845 6859 6914
gen 6915
mp 63 6840 6916
intro 6917
* 51 198
= 6919 198
imp 56 6920
all 6921
* 51 0
= 6923 0
ind 56
mul0 51
law 6926
mp 6924 6925 6927
* 51 6
= 6929 1
+ 55 51
+ 932 51
= 6932 1
+ 55 0
s 6934
+ 932 0
s 6936
= 6937 1
s 55
s 932
= 6940 198
refl 6939
law 6942
subst 6941 55 1 696 6943
= 6937 198
add0 55
law 6946
refl 6935
law 6948
subst 6945 6934 55 6947 6949
subst 6938 6939 198 6944 6950
addS 55 0
law 6952
subst 6933 6935 198 6951 6953
mulS 51 1
law 6955
subst 6930 6931 198 6954 6956
intro 6957
gen 6958
mp 6922 6928 6959
mp 57 6918 6960
intro 6961
= 5392 1
+ 1115 1
+ 3046 5
= 6965 1
= 6965 13
refl 6964
law 6968
subst 6967 1115 0 6583 6969
subst 6966 2 1 2113 6970
mulS 1 0
law 6972
subst 6963 6964 1 6971 6973
gen 6974
mp 54 6962 6975
intro 6976
* 0 198
= 6978 0
imp 49 6979
all 6980
* 0 0
= 6982 0
ind 49
mul0 0
law 6985
mp 6983 6984 6986
* 0 6
= 6988 1
+ 48 0
+ 2116 0
= 6991 1
add0 48
law 6993
subst 6992 48 0 696 6994
mulS 0 1
law 6996
subst 6989 6990 0 6995 6997
intro 6998
gen 6999
mp 6981 6987 7000
mp 50 6977 7001
intro 7002
= 118 25
= 117 17
imp 7004 7005
= 133 8
imp 7007 2195
all 7008
spec 40 17 696
spec 7009 5 7010
spec 7006 1 7011
= 376 1
spec 14 5 5504
subst 7013 13 8 7014 696
subst 4313 42 8 7015 3572
mp 36 7012 7016
intro 7017
gen 7018
gen 7019
gen 7020
mp 47 7003 7021
intro 7022
+ 17 198
= 7024 5715
imp 7025 37
imp 38 7026
all 7027
= 4442 1146
imp 7029 109
ind 38
subst 6548 1146 1 5513 696
subst 548 4442 1 7032 4448
intro 7033
mp 7030 7031 7034
= 5810 9
inj 25 8
law 7037
+ 117 6
= 7039 1
subst 7040 5715 9 6793 696
= 1 7039
addS 17 1
law 7043
refl 7024
law 7045
subst 7042 7024 5810 7044 7046
subst 5813 7024 9 7041 7047
mp 7036 7038 7048
mp 36 696 7049
intro 7050
intro 7051
gen 7052
mp 7028 7035 7053
gen 7054
gen 7055
mp 41 7023 7056
intro 7057
+ 117 18
= 7059 1
+ 342 5
= 7061 1
+ 4008 1
+ 17 118
= 359 7064
spec 5937 17 5938
spec 7065 1 7066
= 7061 13
refl 19
law 7069
subst 7068 18 4008 4018 7070
subst 7062 7063 31 7067 7071
= 1 7061
+ 342 1
+ 117 25
= 7074 7075
spec 4636 5 4637
spec 7076 1 7077
subst 7073 19 20 7078 7070
subst 7060 19 31 7072 7079
gen 7080
gen 7081
gen 7082
mp 35 7058 7083
intro 7084
+ 17 13
+ 140 17
= 1 7087
spec 4636 1 4637
spec 5936 5 7089
refl 26
law 7091
subst 7088 26 7086 7090 7092
= 7059 118
refl 20
law 7095
subst 7094 8 13 4960 7096
subst 7060 7086 26 7093 7097
subst 7062 20 26 7098 7078
gen 7099
gen 7100
gen 7101
mp 30 7085 7102
intro 7103
+ 18 198
+ 17 5715
= 7105 7106
imp 21 7107
all 7108
+ 8 0
+ 5 1146
= 7110 7111
ind 21
+ 18 0
= 7114 1
= 18 25
= 1 4442
refl 1146
law 7118
subst 7117 1146 1 5513 7119
subst 7116 1 1146 7120 4450
add0 8
law 7122
subst 7115 8 7111 7121 7123
mp 7112 7113 7124
+ 342 6
= 7126 1
s 19
s 7061
= 7129 1
s 20
s 7059
= 7132 1
+ 17 9
+ 117 6746
= 7135 118
= 1 5729
subst 7137 5715 9 6793 5787
refl 7134
law 7139
subst 7136 9 5715 7138 7140
= 1 7135
addS 17 8
law 7143
subst 7142 7134 7131 7144 7140
subst 7133 7134 7106 7141 7145
= 7129 198
refl 7128
law 7148
subst 7147 19 20 696 7149
subst 7130 7131 7106 7146 7150
addS 18 1
law 7152
subst 7127 7128 7106 7151 7153
intro 7154
gen 7155
mp 7109 7125 7156
gen 7157
gen 7158
mp 24 7104 7159
intro 7160
+ 198 5
= 5715 7162
imp 14 7163
all 7164
= 1146 2
ind 14
= 1 4995
refl 2
law 7169
subst 7168 2 1 2113 7170
subst 6546 1 2 7171 5513
mp 7166 7167 7172
= 6746 1
s 13
+ 6 17
= 1 7176
spec 11 1 696
spec 10 5 7178
refl 7162
law 7180
subst 7177 7162 7175 7179 7181
= 6746 198
refl 9
law 7184
subst 7183 8 13 696 7185
subst 7174 7175 7162 7182 7186
subst 5730 9 7162 7187 6793
intro 7188
gen 7189
mp 7165 7173 7190
gen 7191
mp 16 7161 7192
intro 7193
+ 6 198
s 5715
= 7195 7196
imp 10 7197
all 7198
+ 198 0
= 7200 5509
ind 10
+ 6 0
= 7203 1
subst 5669 1 1146 7120 5691
add0 198
law 7206
subst 7204 198 5509 7205 7207
mp 7201 7202 7208
+ 173 6
= 7210 1
s 7
s 5731
= 7213 1
s 9
s 6746
= 7216 198
refl 7215
law 7218
subst 7217 9 5715 7138 7219
= 7213 198
refl 7212
law 7222
subst 7221 7 9 696 7223
subst 7214 7215 7196 7220 7224
addS 6 1
law 7226
subst 7211 7212 7196 7225 7227
intro 7228
gen 7229
mp 7199 7209 7230
gen 7231
mp 12 7194 7232
intro 7233
+ 0 198
= 7235 198
imp 3 7236
all 7237
+ 0 0
= 7239 0
ind 3
add0 0
law 7242
mp 7240 7241 7243
+ 0 6
= 7245 1
s 2
s 4995
= 7248 198
refl 7247
law 7250
subst 7249 2 1 696 7251
addS 0 1
law 7253
subst 7246 7247 198 7252 7254
intro 7255
gen 7256
mp 7238 7244 7257
mp 4 7234 7258"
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
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 1 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ (Nat.succ (Nat.succ 0)))))) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + n1) = n0))))) → (n1 = (Nat.succ (Nat.succ (Nat.succ 0)))))) → (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = (Nat.succ 0)))))) :=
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
