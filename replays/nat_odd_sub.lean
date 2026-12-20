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
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
+ 3 1
v n3
= 9 10
imp 11 5
all 12
imp 13 5
imp 14 4
+ 10 1
= 16 3
imp 17 5
all 18
imp 19 5
z
= 1 21
imp 20 22
imp 23 5
imp 15 24
imp 25 5
s 21
s 27
* 28 1
+ 29 27
= 0 30
imp 31 5
all 32
imp 33 5
imp 26 34
all 35
= 3 30
imp 37 5
all 38
imp 39 5
+ 1 1
= 0 41
imp 42 5
all 43
imp 44 5
imp 40 45
imp 45 40
imp 47 5
imp 46 48
imp 49 5
imp 36 50
imp 50 36
imp 52 5
imp 51 53
imp 54 5
imp 8 55
all 56
all 57"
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
= 25 111
imp 895 83
all 896
imp 897 83
imp 898 200
imp 116 190
imp 900 83
imp 899 901
imp 902 83
imp 903 83
all 904
imp 905 83
all 906
all 907
+ 111 843
+ 17 365
= 909 910
imp 911 83
all 912
imp 913 83
imp 914 83
all 915
imp 916 83
imp 917 877
imp 877 917
imp 919 83
imp 918 920
imp 921 83
all 922
all 923
= 444 5
imp 925 83
all 926
imp 927 83
imp 582 928
imp 928 582
imp 930 83
imp 929 931
imp 932 83
imp 104 933
all 934
all 935
all 936
all 937
imp 903 387
all 939
imp 940 877
imp 877 940
imp 942 83
imp 941 943
imp 944 83
imp 203 945
all 946
all 947
= 112 126
imp 949 83
all 950
imp 951 83
= 18 111
imp 952 953
imp 131 265
imp 955 83
imp 954 956
imp 957 83
imp 952 895
imp 131 190
imp 960 83
imp 959 961
imp 962 83
imp 963 103
imp 958 964
all 965
all 966
all 967
all 968
imp 903 862
all 970
imp 887 971
imp 971 887
hyp
= 111 383
imp 975 83
all 976
imp 977 83
imp 978 387
imp 387 978
imp 980 83
imp 979 981
imp 982 83
imp 983 83
= 111 858
imp 985 83
all 986
imp 987 83
imp 988 387
imp 387 988
imp 990 83
imp 989 991
imp 992 83
imp 984 993
imp 993 984
imp 995 83
imp 994 996
imp 997 83
spec 893 5 974
spec 998 1 999
mp 888 974 974
intro 1001
intro 1002
mp 891 1000 1003
intro 1004
dne 1005
= 25 126
imp 1007 83
all 1008
imp 1009 83
= 8 111
imp 1010 1011
= 127 17
imp 1013 83
all 1014
imp 1015 83
imp 1016 190
imp 1017 83
imp 1012 1018
imp 1019 83
imp 1020 83
all 1021
imp 1022 83
spec 907 5 974
spec 1023 1 1024
spec 867 1 974
mp 864 974 974
intro 1027
intro 1028
mp 866 1026 1029
intro 1030
dne 1031
imp 963 862
spec 1033 1 974
mp 903 1034 974
mp 862 1032 1035
imp 963 387
imp 978 872
imp 872 978
imp 1039 83
imp 1038 1040
imp 1041 83
all 1037
imp 1043 1042
imp 1042 1043
imp 1045 83
imp 1044 1046
= 8 126
imp 1048 83
all 1049
imp 1050 83
= 25 471
imp 1052 83
all 1053
imp 1054 83
imp 1055 1048
+ 471 1
= 1057 17
imp 1058 83
all 1059
imp 1060 83
imp 1061 190
imp 1062 83
imp 1056 1063
imp 1064 83
imp 1065 387
all 1066
= 126 383
imp 1068 83
all 1069
imp 1070 83
imp 1071 387
imp 387 1071
imp 1073 83
imp 1072 1074
imp 1075 83
imp 1067 1076
imp 1076 1067
imp 1078 83
imp 1077 1079
imp 1080 83
imp 1051 1081
spec 947 17 974
spec 1082 5 1083
mp 898 1084 974
mp 1045 974 974
intro 1086
intro 1087
mp 1047 1085 1088
intro 1089
dne 1090
mp 1042 1091 974
spec 1037 1 1092
mp 903 1093 974
mp 387 1036 1094
mp 83 974 1095
intro 1096
gen 1097
mp 905 1025 1098
intro 1099
dne 1100
intro 1101
mp 878 1006 1102
intro 1103
mp 973 974 1104
mp 863 974 974
intro 1106
intro 1107
mp 866 1026 1108
intro 1109
dne 1110
imp 988 872
imp 872 988
imp 1113 83
imp 1112 1114
imp 1115 83
imp 1042 83
imp 1117 1116
imp 1116 1117
imp 1119 83
imp 1118 1120
imp 1076 83
= 126 858
imp 1123 83
all 1124
imp 1125 83
imp 1126 387
imp 387 1126
imp 1128 83
imp 1127 1129
imp 1130 83
imp 1122 1131
imp 1131 1122
imp 1133 83
imp 1132 1134
imp 1135 83
spec 893 17 974
spec 1136 5 1137
mp 1119 974 974
intro 1139
intro 1140
mp 1121 1138 1141
intro 1142
dne 1143
mp 1116 1144 974
mp 1044 974 974
intro 1146
intro 1147
mp 1047 1085 1148
intro 1149
dne 1150
= 127 471
imp 1152 83
all 1153
imp 1154 83
= 596 126
imp 1155 1156
= 1057 126
imp 1158 83
all 1159
imp 1160 83
imp 1161 264
imp 1162 83
imp 1157 1163
imp 1164 83
imp 1155 949
imp 1161 190
imp 1167 83
imp 1166 1168
imp 1169 83
imp 1170 513
imp 1165 1171
= 1057 728
imp 1173 83
all 1174
imp 1175 83
+ 126 5
= 1177 471
imp 1176 1178
+ 728 1
= 1180 471
imp 1181 83
all 1182
imp 1183 83
imp 1184 265
imp 1185 83
imp 1179 1186
imp 1187 83
imp 1176 1152
imp 1184 190
imp 1190 83
imp 1189 1191
imp 1192 83
imp 1193 103
imp 1188 1194
all 1195
v n7
= 112 1197
imp 1198 83
all 1199
imp 1200 83
= 18 728
imp 1201 1202
+ 1197 1
= 1204 111
imp 1205 83
all 1206
imp 1207 83
imp 1208 265
imp 1209 83
imp 1203 1210
imp 1211 83
= 25 728
imp 1201 1213
imp 1208 190
imp 1215 83
imp 1214 1216
imp 1217 83
imp 1218 103
imp 1212 1219
all 1220
all 1221
spec 968 111 974
spec 1222 17 1223
spec 1196 5 1224
spec 1172 1 1225
mp 958 1226 974
mp 963 1227 974
subst 387 5 1 1228 974
intro 1229
gen 1230
mp 1043 1151 1231
mp 1042 1145 1232
intro 1233
mp 834 1111 1234
intro 1235
gen 1236
intro 1237
mp 972 1105 1238
intro 1239
intro 1240
gen 1241
gen 1242
intro 1243
imp 131 83
= 18 25
+ 1 111
= 1247 13
imp 1248 512
all 1249
spec 46 5 974
spec 1250 1 1251
spec 44 17 1252
= 596 1
= 1 134
mp 959 974 974
intro 1256
intro 1257
mp 962 974 1258
intro 1259
dne 1260
= 1057 5
imp 1262 83
all 1263
imp 1264 83
imp 1265 83
= 8 471
imp 1267 83
all 1268
imp 1269 83
imp 1266 1270
spec 205 111 974
spec 1271 17 1272
mp 1245 1273 974
mp 952 1261 1274
refl 25
law 1276
subst 1255 25 111 1275 1277
mp 954 974 974
intro 1279
intro 1280
mp 957 974 1281
intro 1282
dne 1283
mp 952 1284 1274
subst 1254 111 25 1278 1285
mp 1246 1253 1286
mp 103 974 1287
intro 1288
mp 960 974 974
intro 1290
intro 1291
mp 962 974 1292
intro 1293
dne 1294
mp 131 1295 974
refl 1
law 1297
subst 355 1 0 1296 1298
mp 955 974 974
intro 1300
intro 1301
mp 957 974 1302
intro 1303
dne 1304
mp 131 1305 974
subst 513 0 1 1299 1306
mp 103 974 1307
intro 1308
mp 1245 1289 1309
intro 1310
dne 1311
intro 1312
intro 1313
gen 1314
gen 1315
gen 1316
gen 1317
mp 969 1244 1318
intro 1319
+ 126 843
+ 111 365
= 1321 1322
imp 1323 83
all 1324
imp 1325 83
imp 1326 83
all 1327
imp 1328 83
imp 1329 1042
imp 1042 1329
imp 1331 83
imp 1330 1332
+ 471 843
= 1334 910
imp 1335 83
all 1336
imp 1337 83
imp 1338 83
all 1339
imp 1340 83
imp 1341 1076
imp 1076 1341
imp 1343 83
imp 1342 1344
imp 1345 83
spec 923 17 974
spec 1346 5 1347
mp 1330 974 974
intro 1349
intro 1350
mp 1333 1348 1351
intro 1352
dne 1353
+ 126 365
= 909 1355
imp 1356 83
all 1357
imp 1358 83
imp 1359 83
all 1360
imp 1361 83
= 1321 910
imp 1363 83
all 1364
imp 1365 83
imp 1366 83
all 1367
imp 1368 83
+ 17 843
= 1370 1355
imp 1371 83
all 1372
imp 1373 83
imp 1374 83
all 1375
imp 1376 83
imp 1369 1377
= 1370 1322
imp 1379 83
all 1380
imp 1381 83
imp 1382 83
all 1383
imp 1384 83
imp 917 1385
all 1386
spec 464 353 974
spec 1387 5 1388
spec 1378 17 1389
imp 1362 391
imp 391 1362
imp 1392 83
imp 1391 1393
+ 471 365
= 1321 1395
imp 1396 83
all 1397
imp 1398 83
imp 1399 83
all 1400
imp 1401 83
imp 1402 391
imp 391 1402
imp 1404 83
imp 1403 1405
imp 1406 83
imp 895 1407
= 1334 1322
imp 1409 83
all 1410
imp 1411 83
imp 1412 83
all 1413
imp 1414 83
imp 1415 391
imp 391 1415
imp 1417 83
imp 1416 1418
imp 1419 83
imp 117 1420
all 1421
imp 1329 391
imp 391 1329
imp 1424 83
imp 1423 1425
imp 1426 83
imp 104 1427
all 1428
all 1429
spec 937 353 974
spec 1430 5 1431
spec 1422 17 1432
spec 1408 1 1433
mp 899 974 974
intro 1435
intro 1436
mp 902 974 1437
intro 1438
dne 1439
mp 898 1440 974
mp 200 1434 1441
mp 1392 974 974
intro 1443
intro 1444
mp 1394 1442 1445
intro 1446
dne 1447
spec 396 1 974
mp 392 974 974
intro 1450
intro 1451
mp 395 1449 1452
intro 1453
dne 1454
spec 1037 1 974
mp 903 1456 974
mp 387 1455 1457
mp 391 1448 1458
mp 1362 1390 1459
mp 1329 1354 1460
mp 1042 974 1461
intro 1462
gen 1463
mp 905 1025 1464
intro 1465
dne 1466
intro 1467
mp 941 974 1468
mp 393 974 974
intro 1470
intro 1471
mp 395 1449 1472
intro 1473
dne 1474
mp 1391 974 974
intro 1476
intro 1477
mp 1394 1442 1478
intro 1479
dne 1480
= 1370 1395
imp 1482 83
all 1483
imp 1484 83
imp 1485 83
all 1486
imp 1487 83
imp 1341 1488
spec 1387 17 1388
spec 1489 5 1490
mp 1331 974 974
intro 1492
intro 1493
mp 1333 1348 1494
intro 1495
dne 1496
mp 1042 1497 974
mp 1329 1491 1498
mp 1362 1481 1499
mp 391 1475 1500
intro 1501
gen 1502
intro 1503
mp 942 1469 1504
intro 1505
intro 1506
gen 1507
gen 1508
mp 948 1320 1509
intro 1510
+ 132 565
= 574 1512
imp 1513 83
all 1514
imp 1515 83
imp 1516 83
all 1517
imp 1518 83
imp 1519 928
imp 928 1519
imp 1521 83
imp 1520 1522
+ 471 17
+ 1524 731
= 730 1525
imp 1526 83
all 1527
imp 1528 83
imp 1529 83
all 1530
imp 1531 83
= 565 5
imp 1533 83
all 1534
imp 1535 83
imp 1532 1536
imp 1536 1532
imp 1538 83
imp 1537 1539
imp 1540 83
* 1197 5
+ 111 1542
* 1197 1
+ 596 1544
= 1543 1545
imp 1546 83
all 1547
imp 1548 83
imp 1549 83
all 1550
imp 1551 83
= 731 5
imp 1553 83
all 1554
imp 1555 83
imp 1552 1556
imp 1556 1552
imp 1558 83
imp 1557 1559
imp 1560 83
all 1561
spec 611 111 974
spec 1562 17 1563
spec 1541 1 1564
mp 1520 974 974
intro 1566
intro 1567
mp 1523 1565 1568
intro 1569
dne 1570
+ 17 731
= 730 1572
imp 1573 83
all 1574
imp 1575 83
imp 1576 83
all 1577
imp 1578 83
subst 1255 25 5 974 1277
subst 1579 5 25 1580 974
mp 1519 1571 1581
intro 1582
mp 929 974 1583
mp 1521 974 974
intro 1585
intro 1586
mp 1523 1565 1587
intro 1588
dne 1589
mp 928 1590 974
subst 1579 25 5 974 1591
intro 1592
mp 930 1584 1593
intro 1594
intro 1595
gen 1596
gen 1597
gen 1598
gen 1599
mp 938 1511 1600
intro 1601
+ 0 365
= 1370 1603
imp 1604 83
all 1605
imp 1606 83
imp 1607 83
all 1608
imp 1609 83
imp 1610 391
spec 440 353 974
spec 1611 1 1612
= 909 1603
imp 1614 83
all 1615
imp 1616 83
imp 1617 83
all 1618
imp 1619 83
imp 1369 917
imp 1362 1621
imp 917 1369
imp 1329 1623
all 1624
all 1625
spec 663 353 974
spec 1626 1 1627
spec 1625 5 1628
spec 1622 0 1629
spec 1378 1 1389
mp 917 1631 974
mp 1385 1630 1632
= 365 17
imp 1634 83
all 1635
imp 1636 83
imp 391 1610
spec 594 353 974
spec 1638 5 1639
imp 872 1637
imp 1637 872
imp 1642 83
imp 1641 1643
spec 396 5 974
mp 1641 974 974
intro 1646
intro 1647
mp 1644 1645 1648
intro 1649
dne 1650
mp 872 1651 974
mp 1637 1640 1652
mp 1620 1633 1653
mp 1610 1613 1654
mp 391 1475 1655
intro 1656
mp 873 974 1657
mp 1642 974 974
intro 1659
intro 1660
mp 1644 1645 1661
intro 1662
dne 1663
spec 1611 5 1612
imp 917 1341
imp 1415 1666
all 1667
spec 1626 5 1627
spec 1668 1 1669
spec 1624 0 1670
spec 1387 1 1388
spec 1386 5 1672
mp 1385 1673 1632
mp 917 1671 1674
spec 1638 1 1639
mp 387 1455 974
mp 391 1676 1677
mp 1610 1675 1678
mp 1620 1665 1679
mp 1637 1664 1680
intro 1681
mp 874 1658 1682
intro 1683
intro 1684
mp 918 974 1685
imp 872 83
+ 51 843
= 1688 910
imp 1689 83
all 1690
imp 1691 83
imp 1692 83
all 1693
imp 1694 83
+ 51 365
= 909 1696
imp 1697 83
all 1698
imp 1699 83
imp 1700 83
all 1701
imp 1702 83
= 1321 1696
imp 1704 83
all 1705
imp 1706 83
imp 1707 83
all 1708
imp 1709 83
imp 1695 1369
imp 1710 1711
spec 1668 51 1669
spec 1712 1 1713
imp 354 327
= 366 111
imp 1716 83
all 1717
imp 1718 83
imp 1719 83
imp 364 1720
imp 1721 83
imp 360 1722
imp 1723 83
imp 1715 1724
imp 1725 83
imp 1726 83
all 1727
imp 818 83
all 1729
imp 1730 83
spec 348 5 974
spec 1731 353 1732
imp 354 307
= 366 126
imp 1735 83
all 1736
imp 1737 83
imp 1738 83
imp 364 1739
imp 1740 83
imp 360 1741
imp 1742 83
imp 1734 1743
imp 1744 83
imp 1745 378
imp 978 83
all 1746
imp 1747 1748
imp 1748 1747
imp 1750 83
imp 1749 1751
spec 841 17 974
mp 1749 974 974
intro 1754
intro 1755
mp 1752 1753 1756
intro 1757
dne 1758
mp 1747 1759 974
spec 1746 1 1760
mp 1726 1761 974
spec 1386 17 1672
imp 1745 1488
= 1 126
imp 265 1765
= 333 471
imp 1767 83
all 1768
imp 1769 83
imp 1770 83
imp 332 1771
imp 1772 83
imp 297 1773
imp 1774 83
imp 1766 1775
imp 1776 83
+ 728 309
= 426 1778
imp 1779 83
all 1780
imp 1781 83
imp 1782 83
all 1783
imp 1784 83
imp 1777 1785
all 1786
spec 548 17 974
spec 1787 353 1788
spec 1764 1 1789
mp 1726 1790 974
mp 1377 1763 1791
subst 1341 1 51 1762 1792
mp 1710 974 1793
intro 1794
gen 1795
mp 1728 1733 1796
intro 1797
dne 1798
mp 1703 1714 1799
= 1370 1696
imp 1801 83
all 1802
imp 1803 83
imp 1804 83
all 1805
imp 1806 83
spec 1386 51 1672
imp 377 83
all 1809
spec 348 1 974
spec 347 353 1811
imp 1726 378
all 1813
imp 1687 1814
imp 1814 1687
imp 1816 83
imp 1815 1817
spec 841 5 974
mp 1815 974 974
intro 1820
intro 1821
mp 1818 1819 1822
intro 1823
dne 1824
mp 1039 974 974
intro 1826
intro 1827
mp 1041 974 1828
intro 1829
dne 1830
mp 872 1831 974
mp 978 974 1832
intro 1833
mp 1687 1825 1834
spec 1813 1 1835
mp 377 1836 974
imp 1726 1377
+ 471 309
= 426 1839
imp 1840 83
all 1841
imp 1842 83
imp 1843 83
all 1844
imp 1845 83
imp 818 1846
all 1847
spec 548 5 974
spec 1848 353 1849
spec 1838 1 1850
mp 377 1851 974
mp 1385 1673 1852
subst 1369 1 51 1837 1853
mp 1703 974 1854
intro 1855
gen 1856
mp 1810 1812 1857
intro 1858
dne 1859
mp 1807 1808 1860
mp 1695 1800 1861
mp 917 974 1862
intro 1863
+ 0 843
= 1865 910
imp 1866 83
all 1867
imp 1868 83
imp 1869 83
all 1870
imp 1871 83
= 1321 1603
imp 1873 83
all 1874
imp 1875 83
imp 1876 83
all 1877
imp 1878 83
imp 1872 1369
imp 1879 1880
spec 1668 0 1669
spec 1881 1 1882
mp 1620 1883 1653
spec 1386 0 1672
mp 873 974 974
intro 1886
intro 1887
mp 876 974 1888
intro 1889
dne 1890
mp 872 1891 974
mp 387 1455 1892
mp 391 1676 1893
mp 1610 1885 1894
mp 1872 1884 1895
mp 917 974 1896
intro 1897
mp 1687 1864 1898
intro 1899
dne 1900
intro 1901
mp 919 1686 1902
intro 1903
gen 1904
gen 1905
mp 924 1602 1906
intro 1907
imp 120 83
imp 1011 83
all 1910
imp 1911 83
imp 1909 1912
spec 205 5 974
spec 1913 1 1914
mp 199 1915 974
imp 963 83
all 1917
imp 1918 83
spec 1917 1 974
intro 974
mp 899 974 1921
mp 116 974 974
intro 1923
dne 1924
intro 1925
mp 900 1922 1926
intro 1927
mp 903 1920 1928
intro 1929
mp 1919 974 1930
intro 1931
gen 1932
mp 202 1916 1933
intro 1934
dne 1935
mp 906 974 1936
intro 1937
+ 1 0
= 1939 5
imp 203 1940
= 0 0
imp 107 1942
imp 1943 83
imp 1941 1944
imp 1945 83
spec 904 0 974
+ 5 0
= 1948 1
spec 213 1 974
spec 212 5 1950
mp 203 1951 974
mp 107 1952 974
add0 1
law 1954
subst 1949 1 5 1953 1955
intro 1956
mp 1941 974 1957
refl 0
law 1959
intro 1960
mp 1943 1958 1961
intro 1962
mp 1946 1947 1963
intro 1964
mp 906 974 1965
intro 1966
mp 199 1938 1967
intro 1968
dne 1969
gen 1970
gen 1971
mp 908 1908 1972
intro 1973
imp 1687 882
imp 882 1687
imp 1976 83
imp 1975 1977
spec 867 5 974
mp 1976 974 974
intro 1980
intro 1981
mp 1978 1979 1982
intro 1983
dne 1984
mp 882 1985 974
mp 872 1986 974
intro 1987
dne 1988
intro 1989
mp 873 974 1990
mp 387 974 974
intro 1992
dne 1993
intro 1994
mp 874 1991 1995
intro 1996
mp 877 974 1997
intro 1998
dne 1999
intro 2000
mp 883 974 2001
mp 1975 974 974
intro 2003
intro 2004
mp 1978 1979 2005
intro 2006
dne 2007
mp 873 974 1921
mp 874 2009 1921
intro 2010
mp 877 974 2011
intro 2012
mp 1687 2008 2013
intro 2014
mp 884 2002 2015
intro 2016
intro 2017
mp 888 974 2018
mp 874 974 974
intro 2020
intro 2021
mp 876 974 2022
intro 2023
dne 2024
mp 883 974 974
intro 2026
intro 2027
mp 886 974 2028
intro 2029
dne 2030
mp 1687 2008 974
mp 882 2031 2032
mp 387 2025 2033
mp 872 974 2034
mp 83 974 2035
intro 2036
mp 884 974 974
intro 2038
intro 2039
mp 886 974 2040
intro 2041
dne 2042
mp 387 2043 1892
mp 882 1985 2044
mp 872 2045 974
mp 83 974 2046
intro 2047
mp 1687 2037 2048
intro 2049
dne 2050
intro 2051
intro 2052
mp 889 2019 2053
intro 2054
gen 2055
gen 2056
mp 894 1974 2057
intro 2058
imp 354 190
+ 843 1
= 2061 17
imp 2062 83
imp 364 2063
imp 2064 83
imp 2065 83
all 2066
imp 2067 83
imp 360 2068
imp 2069 83
imp 2060 2070
imp 2071 83
imp 2072 83
all 2073
spec 305 1 974
spec 304 353 2075
= 17 844
spec 986 5 974
* 353 17
+ 2079 51
= 1 2080
= 2080 1
imp 354 265
+ 2079 1
= 2084 111
imp 2085 83
imp 364 2086
imp 2087 83
imp 2088 83
all 2089
imp 2090 83
imp 360 2091
imp 2092 83
imp 2083 2093
imp 2094 83
imp 354 264
* 353 111
+ 2097 1
= 2098 126
imp 2099 83
imp 364 2100
imp 2101 83
imp 2102 83
all 2103
imp 2104 83
imp 360 2105
imp 2106 83
imp 2096 2107
imp 2108 83
imp 1745 2085
imp 2109 2110
= 2084 471
imp 2112 83
imp 364 2113
imp 2114 83
imp 2115 83
all 2116
imp 2117 83
imp 360 2118
imp 2119 83
imp 2083 2120
imp 2121 83
imp 354 1765
= 366 471
imp 2124 83
all 2125
imp 2126 83
imp 2127 83
imp 364 2128
imp 2129 83
imp 360 2130
imp 2131 83
imp 2123 2132
imp 2133 83
= 2061 126
imp 2134 2135
imp 2122 2136
all 2137
= 276 728
imp 2139 83
imp 274 2140
imp 2141 83
imp 2142 83
all 2143
imp 2144 83
imp 270 2145
imp 2146 83
imp 266 2147
imp 2148 83
= 1 471
imp 264 2150
= 310 728
imp 2152 83
all 2153
imp 2154 83
imp 2155 83
imp 249 2156
imp 2157 83
imp 270 2158
imp 2159 83
imp 2151 2160
imp 2161 83
= 250 471
imp 2162 2163
imp 2149 2164
all 2165
all 2166
spec 536 17 974
spec 2167 353 2168
spec 2138 5 2169
spec 2111 1 2170
mp 2095 2171 974
mp 1726 2172 974
= 2080 2084
subst 355 1 51 1762 1298
refl 844
law 2176
subst 2174 51 1 2175 2177
subst 2082 2061 17 2173 2178
subst 2081 844 17 2179 2177
mp 2077 2078 2180
intro 2181
mp 988 974 2182
intro 2183
gen 2184
mp 1728 1733 2185
intro 2186
dne 2187
mp 882 974 2188
intro 2189
gen 2190
mp 2074 2076 2191
intro 2192
dne 2193
intro 2194
mp 863 974 2195
refl 5
law 2197
subst 327 5 858 974 2198
spec 856 1 974
subst 834 858 5 2199 2200
mp 1687 974 2201
intro 2202
gen 2203
mp 861 974 2204
intro 2205
dne 2206
intro 2207
mp 864 2196 2208
intro 2209
gen 2210
mp 868 2059 2211
intro 2212
spec 850 1 974
imp 855 849
imp 849 855
imp 2216 83
imp 2215 2217
spec 396 858 974
mp 2215 974 974
intro 2220
intro 2221
mp 2218 2219 2222
intro 2223
dne 2224
mp 855 2225 974
mp 849 2214 2226
intro 2227
gen 2228
mp 857 2213 2229
intro 2230
= 365 2080
imp 2232 83
spec 847 5 974
spec 2233 1 2234
mp 845 2235 974
mp 83 974 2236
intro 2237
gen 2238
mp 847 974 2239
intro 2240
dne 2241
intro 2242
gen 2243
mp 851 2231 2244
intro 2245
imp 203 83
s 2080
+ 2248 1
= 2249 2080
imp 2250 83
all 2251
imp 2252 83
spec 180 844 974
+ 2080 1
= 2255 2080
imp 2256 83
all 2257
imp 2258 83
+ 2097 51
s 2260
+ 2261 1
= 2262 2260
imp 2263 83
all 2264
imp 2265 83
+ 2260 1
= 2267 5
imp 2268 83
all 2269
imp 2270 83
= 2262 5
imp 2272 83
all 2273
imp 2274 83
imp 2271 2275
imp 2266 2276
* 353 126
+ 2278 51
s 2279
+ 2280 1
= 2281 17
imp 2282 83
all 2283
imp 2284 83
= 2281 5
imp 2286 83
all 2287
imp 2288 83
imp 107 2289
imp 2285 2290
all 2291
s 844
spec 124 2293 974
spec 2292 844 2294
spec 2277 844 2295
* 353 167
+ 2297 1
= 2298 2080
imp 2299 83
all 2300
imp 2301 83
= 2249 2297
imp 2303 83
all 2304
imp 2305 83
* 353 227
= 2262 2307
imp 2308 83
all 2309
imp 2310 83
+ 2307 1
= 2312 5
imp 2313 83
all 2314
imp 2315 83
imp 2316 2275
imp 2311 2317
* 353 6
spec 2292 2319 2294
spec 2318 844 2320
= 2293 2319
= 2248 1
imp 2323 2275
spec 109 2293 974
spec 2324 2319 2325
+ 5 5
+ 51 2327
+ 51 2328
= 1 2297
= 2297 1
+ 51 51
+ 51 5
* 2332 2333
+ 51 17
* 2332 2335
= 2336 1
+ 2333 2333
+ 2335 2335
= 2339 1
+ 5 2333
+ 51 2341
+ 17 2335
+ 51 2343
= 2344 215
+ 17 215
+ 51 25
= 2346 2347
+ 111 8
+ 5 112
= 2349 2350
all 2351
spec 34 5 974
spec 2352 51 2353
spec 2348 5 2354
refl 2342
law 2356
subst 2345 2341 2328 2355 2357
+ 2335 1
= 2359 2347
+ 2333 1
+ 51 8
= 2361 2362
all 2363
spec 23 51 974
spec 2364 5 2365
spec 2360 2333 2366
subst 2340 2342 2329 2358 2367
* 51 2333
+ 2369 2369
* 51 2335
+ 2371 2371
= 2372 1
+ 2333 2369
+ 2335 2371
= 2375 2359
= 2371 1
* 51 51
* 51 5
+ 2378 2379
* 51 17
+ 2378 2381
= 2382 1
+ 51 2379
+ 51 2381
= 2385 215
spec 56 5 974
refl 2384
law 2388
subst 2386 2379 5 2387 2389
+ 1 2381
= 2382 2391
spec 56 51 974
refl 2380
law 2394
subst 2392 2378 51 2393 2395
subst 2383 2384 2333 2390 2396
* 51 215
+ 2378 55
= 2398 2399
* 51 8
+ 2379 55
= 2401 2402
all 2403
spec 74 51 974
spec 2404 51 2405
spec 2400 5 2406
subst 2377 2380 2333 2397 2407
refl 2374
law 2409
subst 2376 2369 2333 2408 2410
+ 1 2371
= 2372 2412
refl 2370
law 2414
subst 2413 2369 2333 2408 2415
subst 2373 2374 2338 2411 2416
* 2332 1
+ 55 55
= 2418 2419
* 2333 1
+ 55 59
= 2421 2422
all 2423
spec 80 51 974
spec 2424 51 2425
spec 2420 2333 2426
subst 2337 2370 2338 2417 2427
subst 2337 2338 2329 2368 2428
* 2332 6
* 2332 167
= 2431 2418
= 167 1
+ 5 51
= 25 42
spec 15 5 974
spec 2435 51 2436
+ 17 51
= 1 2438
= 2438 1
s 1948
+ 17 0
s 2442
= 2443 192
add0 5
law 2445
refl 2441
law 2447
subst 2444 1948 5 2446 2448
addS 5 0
law 2450
subst 2440 2441 6 2449 2451
refl 2434
law 2453
subst 2439 2434 6 2452 2454
subst 2433 2434 2333 2437 2455
refl 2430
law 2457
subst 2432 6 2333 2456 2458
* 1 167
= 2297 2460
= 1 2332
= 2332 1
+ 51 0
s 2464
= 2465 192
add0 51
law 2467
refl 2465
law 2469
subst 2466 2464 51 2468 2470
addS 51 0
law 2472
subst 2463 2465 353 2471 2473
refl 2332
law 2475
subst 2462 2332 353 2474 2476
refl 2319
law 2478
subst 2461 353 2332 2477 2479
subst 2331 2430 2334 2459 2480
subst 2331 2334 2329 2429 2481
subst 2330 2319 2329 2482 2479
+ 2328 51
+ 17 17
+ 51 2485
+ 2486 51
= 2487 1
+ 2327 51
+ 51 2489
+ 2485 51
+ 51 2491
= 2492 215
= 2491 1
+ 5 2434
+ 17 2438
= 2496 25
refl 2495
law 2498
subst 2497 2434 2333 2437 2499
+ 2485 1
+ 17 25
= 2501 2502
= 158 2349
all 2504
spec 23 5 974
spec 2505 5 2506
spec 2503 51 2507
subst 2494 2495 2341 2500 2508
subst 2494 2341 2328 2355 2509
refl 2490
law 2511
subst 2493 2489 2328 2510 2512
+ 2486 1
+ 51 2501
= 2514 2515
spec 2364 2327 2365
spec 2516 51 2517
subst 2488 2490 2329 2513 2518
s 2328
= 1 2487
+ 2328 0
s 2522
+ 2486 0
s 2524
= 2525 192
add0 2328
law 2527
refl 2523
law 2529
subst 2526 2522 2328 2528 2530
addS 2328 0
law 2532
subst 2488 2523 2520 2531 2533
refl 2484
law 2535
subst 2521 2484 2520 2534 2536
= 2248 192
+ 1 51
= 2080 2539
= 2079 1
* 2332 5
* 2332 17
= 2543 1
+ 2379 2379
+ 2381 2381
= 2546 1
+ 5 2379
+ 17 2381
= 2549 25
refl 2548
law 2551
subst 2550 2379 5 2387 2552
= 2546 2391
refl 2545
law 2555
subst 2554 2379 5 2387 2556
subst 2547 2548 2327 2553 2557
spec 2420 5 2426
subst 2544 2545 2327 2558 2559
* 1 17
= 2079 2561
refl 843
law 2563
subst 2562 353 2332 2477 2564
subst 2541 2542 2327 2560 2565
subst 2540 843 2327 2566 2177
subst 2082 2489 2328 2510 2567
refl 2293
law 2569
subst 2538 844 2328 2568 2570
subst 2323 2520 2484 2537 2571
subst 2323 2484 2329 2519 2572
subst 2323 2329 2319 2483 2573
mp 2322 2326 2574
mp 2306 2321 2575
= 2061 2080
imp 2577 83
all 2578
imp 2579 83
= 2298 843
imp 2581 83
all 2582
imp 2583 83
= 2312 2079
imp 2585 83
all 2586
imp 2587 83
= 2084 5
imp 2589 83
all 2590
imp 2591 83
imp 2592 2316
imp 2588 2593
* 353 469
+ 2595 1
= 2596 17
imp 2597 83
all 2598
imp 2599 83
= 2596 5
imp 2601 83
all 2602
imp 2603 83
imp 107 2604
imp 2600 2605
all 2606
spec 124 2319 974
spec 2607 365 2608
spec 2594 844 2609
+ 353 1
= 2611 353
imp 2612 83
all 2613
imp 2614 83
= 492 5
imp 2616 83
all 2617
imp 2618 83
= 2312 843
imp 2620 83
all 2621
imp 2622 83
imp 2619 2623
imp 2615 2624
= 2084 843
imp 2626 83
all 2627
imp 2628 83
imp 107 2629
imp 2615 2630
all 2631
= 2611 111
imp 2633 83
all 2634
imp 2635 83
= 2084 147
imp 2637 83
all 2638
imp 2639 83
imp 107 2640
imp 2636 2641
all 2642
all 2643
spec 156 353 974
spec 2644 353 2645
spec 2632 6 2646
spec 2625 1 2647
spec 91 353 974
mp 2615 2648 2649
spec 467 1 974
spec 466 5 2651
mp 2247 2652 974
mp 185 2650 2653
mp 2584 2610 2654
= 843 1
imp 2656 2592
spec 109 365 974
spec 2657 844 2658
mp 845 2659 974
mp 2580 2655 2660
mp 2302 2576 2661
mp 2253 2296 2662
spec 91 844 974
mp 2259 2663 2664
mp 2253 2254 2665
mp 83 974 2666
intro 2667
s 2079
+ 2669 1
= 2670 2079
imp 2671 83
all 2672
imp 2673 83
spec 180 843 974
= 2084 2079
imp 2676 83
all 2677
imp 2678 83
s 2097
+ 2680 1
= 2681 2097
imp 2682 83
all 2683
imp 2684 83
= 2098 5
imp 2686 83
all 2687
imp 2688 83
= 2681 5
imp 2690 83
all 2691
imp 2692 83
imp 2689 2693
imp 2685 2694
s 2278
+ 2696 1
= 2697 17
imp 2698 83
all 2699
imp 2700 83
= 2697 5
imp 2702 83
all 2703
imp 2704 83
imp 107 2705
imp 2701 2706
all 2707
s 843
spec 124 2709 974
spec 2708 843 2710
spec 2695 843 2711
= 2061 2079
imp 2713 83
all 2714
imp 2715 83
= 2670 843
imp 2717 83
all 2718
imp 2719 83
= 2681 2079
imp 2721 83
all 2722
imp 2723 83
imp 2592 2693
imp 2724 2725
spec 2708 365 2710
spec 2726 843 2727
= 2709 365
= 2669 1
imp 2730 2693
spec 109 2709 974
spec 2731 365 2732
= 1 843
refl 365
law 2735
subst 2734 365 844 974 2736
subst 2081 844 2328 2568 2177
s 2327
= 1 2491
+ 2327 0
s 2741
+ 2485 0
s 2743
= 2744 192
add0 2327
law 2746
refl 2742
law 2748
subst 2745 2741 2327 2747 2749
addS 2327 0
law 2751
subst 2494 2742 2739 2750 2752
refl 2489
law 2754
subst 2740 2489 2739 2753 2755
= 2669 192
refl 2709
law 2758
subst 2757 843 2327 2566 2759
subst 2730 2739 2489 2756 2760
subst 2730 2489 2328 2510 2761
subst 2730 2328 844 2738 2762
subst 2730 844 365 2737 2763
mp 2729 2733 2764
mp 2720 2728 2765
spec 2632 1 2646
spec 2631 5 2767
mp 2615 2768 2649
mp 203 2769 974
mp 2716 2766 2770
mp 2674 2712 2771
spec 91 843 974
mp 2679 2772 2773
mp 2674 2675 2774
mp 83 974 2775
intro 2776
mp 2247 2668 2777
intro 2778
dne 2779
intro 2780
gen 2781
gen 2782
mp 848 2246 2783
intro 2784
imp 1726 379
spec 381 5 974
spec 2786 1 2787
mp 377 2788 974
imp 190 1637
imp 1637 190
imp 2791 83
imp 2790 2792
= 365 111
imp 2794 83
all 2795
imp 2796 83
imp 190 2797
imp 2797 190
imp 2799 83
imp 2798 2800
imp 2801 83
imp 1726 2802
= 70 126
imp 2804 83
all 2805
imp 2806 83
imp 190 2807
imp 2807 190
imp 2809 83
imp 2808 2810
imp 2811 83
imp 818 2812
all 2813
spec 796 5 974
spec 2814 353 2815
spec 2803 1 2816
mp 377 2817 974
mp 2790 974 974
intro 2819
intro 2820
mp 2793 2818 2821
intro 2822
dne 2823
mp 190 2824 974
mp 1637 1664 2825
mp 872 974 2826
intro 2827
mp 191 2789 2828
intro 2829
gen 2830
intro 2831
mp 837 974 2832
= 0 51
= 215 51
imp 2835 83
all 2836
imp 2837 83
= 0 1
imp 2839 83
imp 219 2840
spec 188 0 974
spec 2841 51 2842
spec 225 0 974
mp 2838 2843 2844
spec 1813 1 974
mp 377 2846 974
imp 1726 190
all 2848
imp 872 2849
imp 2849 872
imp 2851 83
imp 2850 2852
spec 832 5 974
mp 2850 974 974
intro 2855
intro 2856
mp 2853 2854 2857
intro 2858
dne 2859
mp 872 2860 974
spec 2848 1 2861
mp 377 2862 974
subst 355 1 0 2863 1298
subst 2839 1 51 2847 2864
mp 2834 2845 2865
mp 83 974 2866
intro 2867
gen 2868
mp 1810 1812 2869
intro 2870
dne 2871
intro 2872
intro 2873
mp 838 2833 2874
intro 2875
gen 2876
mp 842 2785 2877
intro 2878
+ 111 69
+ 0 70
= 2880 2881
imp 2882 83
all 2883
imp 2884 83
imp 2885 83
all 2886
imp 2887 83
imp 344 190
all 2889
imp 219 2890
imp 2888 2891
spec 824 1 974
spec 823 0 2893
spec 2892 353 2894
mp 1610 2895 1678
= 2332 353
spec 358 51 974
= 1 353
refl 353
law 2900
subst 2899 353 2332 2477 2901
mp 2897 2898 2902
intro 2903
mp 360 2896 2904
intro 2905
mp 828 974 2906
spec 2848 1 974
mp 377 2908 974
subst 1369 1 0 2909 1853
mp 1620 974 2910
intro 2911
gen 2912
mp 1810 1812 2913
intro 2914
dne 2915
mp 1610 1613 2916
mp 391 1475 2917
intro 2918
mp 829 2907 2919
intro 2920
gen 2921
mp 833 2879 2922
intro 2923
= 492 17
imp 2925 83
all 2926
imp 2927 83
= 168 126
imp 2929 83
all 2930
imp 2931 83
imp 274 103
imp 2932 2933
imp 651 2934
all 2935
spec 641 5 974
spec 2936 1 2937
spec 639 17 2938
+ 471 147
= 2940 538
imp 2941 83
all 2942
imp 2943 83
imp 2944 83
all 2945
imp 2946 83
+ 728 444
= 443 2948
imp 2949 83
all 2950
imp 2951 83
imp 2952 83
all 2953
imp 2954 83
+ 728 442
= 2956 445
imp 2957 83
all 2958
imp 2959 83
imp 2960 83
all 2961
imp 2962 83
imp 2963 452
imp 2955 2964
+ 126 729
+ 111 731
= 2966 2967
imp 2968 83
all 2969
imp 2970 83
imp 2971 83
all 2972
imp 2973 83
+ 111 729
= 2975 1572
imp 2976 83
all 2977
imp 2978 83
imp 2979 83
all 2980
imp 2981 83
= 2966 1572
imp 2983 83
all 2984
imp 2985 83
imp 2986 83
all 2987
imp 2988 83
imp 2982 2989
imp 2974 2990
all 2991
all 2992
spec 663 5 974
spec 2993 1 2994
spec 661 111 2995
spec 2965 17 2996
imp 264 1765
= 310 471
imp 2999 83
all 3000
imp 3001 83
imp 3002 83
imp 249 3003
imp 3004 83
imp 270 3005
imp 3006 83
imp 2998 3007
imp 3008 83
= 453 2948
imp 3010 83
all 3011
imp 3012 83
imp 3013 83
all 3014
imp 3015 83
imp 3009 3016
imp 265 2150
= 333 728
imp 3019 83
all 3020
imp 3021 83
imp 3022 83
imp 332 3023
imp 3024 83
imp 297 3025
imp 3026 83
imp 3018 3027
imp 3028 83
+ 1197 309
= 426 3030
imp 3031 83
all 3032
imp 3033 83
imp 3034 83
all 3035
imp 3036 83
imp 3029 3037
all 3038
spec 548 111 974
spec 3039 5 3040
spec 3017 1 3041
mp 818 3042 974
mp 1846 2997 3043
mp 2947 3044 974
mp 545 2939 3045
mp 815 974 974
intro 3047
intro 3048
mp 817 974 3049
intro 3050
dne 3051
= 215 227
imp 3053 83
all 3054
imp 3055 83
= 215 469
imp 3057 83
all 3058
imp 3059 83
= 470 5
imp 3061 83
all 3062
imp 3063 83
imp 3064 219
imp 3060 3065
imp 107 219
imp 297 3067
all 3068
spec 124 51 974
spec 3069 167 3070
spec 3066 5 3071
= 2 111
imp 3073 83
all 3074
imp 3075 83
imp 96 225
spec 174 0 974
spec 3077 17 3078
spec 96 17 974
mp 3076 3079 3080
mp 3056 3072 3081
mp 2928 3082 974
mp 297 3052 3083
mp 332 974 974
intro 3085
intro 3086
mp 813 3084 3087
intro 3088
dne 3089
mp 332 3046 3090
mp 2928 3091 974
intro 3092
gen 3093
intro 3094
intro 3095
gen 3096
gen 3097
gen 3098
mp 825 2924 3099
intro 3100
+ 126 147
= 3102 427
imp 3103 83
all 3104
imp 3105 83
imp 3106 83
all 3107
imp 3108 83
+ 0 444
= 453 3110
imp 3111 83
all 3112
imp 3113 83
imp 3114 83
all 3115
imp 3116 83
imp 3117 415
spec 440 5 974
spec 3118 17 3119
+ 471 442
= 3121 445
imp 3122 83
all 3123
imp 3124 83
imp 3125 83
all 3126
imp 3127 83
+ 17 562
= 3129 575
imp 3130 83
all 3131
imp 3132 83
imp 3133 83
all 3134
imp 3135 83
imp 651 3136
all 3137
spec 464 5 974
spec 3138 1 3139
spec 462 17 3140
+ 471 444
= 453 3142
imp 3143 83
all 3144
imp 3145 83
imp 3146 83
all 3147
imp 3148 83
imp 321 3149
spec 1787 5 1788
spec 3150 1 3151
mp 344 3152 974
mp 545 3141 3153
subst 3128 1 0 974 3154
mp 3109 3120 3155
intro 3156
mp 789 974 3157
imp 264 190
= 310 0
imp 3160 83
all 3161
imp 3162 83
imp 3163 83
imp 249 3164
imp 3165 83
imp 270 3166
imp 3167 83
imp 3159 3168
imp 3169 83
imp 3170 83
all 3171
imp 781 83
all 3173
imp 3174 83
spec 348 0 974
spec 3175 5 3176
= 111 0
imp 3178 190
= 215 126
imp 3180 83
all 3181
imp 3182 83
+ 444 5
= 3184 0
imp 3185 83
all 3186
imp 3187 83
imp 3188 83
imp 274 3189
imp 3190 83
imp 3183 3191
imp 3192 83
imp 3179 3193
imp 3194 83
imp 3195 190
spec 783 17 974
spec 3196 1 3197
mp 3170 3198 974
= 3121 3110
imp 3200 83
all 3201
imp 3202 83
imp 3203 83
all 3204
imp 3205 83
imp 3206 103
imp 103 3206
imp 3208 83
imp 3207 3209
= 17 126
imp 3178 3211
= 492 126
imp 3213 83
all 3214
imp 3215 83
+ 444 111
= 3217 471
imp 3218 83
all 3219
imp 3220 83
imp 3221 83
imp 3216 3222
imp 3223 83
imp 3183 3224
imp 3225 83
imp 3212 3226
imp 3227 83
+ 728 562
+ 0 565
= 3229 3230
imp 3231 83
all 3232
imp 3233 83
imp 3234 83
all 3235
imp 3236 83
imp 3237 513
imp 513 3237
imp 3239 83
imp 3238 3240
imp 3241 83
imp 3195 3242
imp 3228 3243
= 5 471
imp 692 3245
= 703 728
imp 3247 83
all 3248
imp 3249 83
imp 3250 83
imp 702 3251
imp 3252 83
imp 698 3253
imp 3254 83
imp 3246 3255
imp 3256 83
imp 692 190
= 716 0
imp 3259 83
all 3260
imp 3261 83
imp 3262 83
imp 506 3263
imp 3264 83
imp 698 3265
imp 3266 83
imp 3258 3267
imp 3268 83
+ 1197 729
+ 0 731
= 3270 3271
imp 3272 83
all 3273
imp 3274 83
imp 3275 83
all 3276
imp 3277 83
imp 3278 103
imp 103 3278
imp 3280 83
imp 3279 3281
imp 3282 83
imp 3269 3283
imp 3257 3284
all 3285
= 471 0
= 5 728
imp 3287 3288
= 215 728
imp 3290 83
all 3291
imp 3292 83
= 168 728
imp 3294 83
all 3295
imp 3296 83
+ 731 17
= 3298 1197
imp 3299 83
all 3300
imp 3301 83
imp 3302 83
imp 3297 3303
imp 3304 83
imp 3293 3305
imp 3306 83
imp 3289 3307
imp 3308 83
imp 3287 327
= 7 728
imp 3311 83
all 3312
imp 3313 83
+ 731 5
= 3315 111
imp 3316 83
all 3317
imp 3318 83
imp 3319 83
imp 3314 3320
imp 3321 83
imp 3293 3322
imp 3323 83
imp 3310 3324
imp 3325 83
v n8
+ 3327 1542
+ 126 1544
= 3328 3329
imp 3330 83
all 3331
imp 3332 83
imp 3333 83
all 3334
imp 3335 83
imp 3336 103
imp 103 3336
imp 3338 83
imp 3337 3339
imp 3340 83
imp 3326 3341
imp 3309 3342
all 3343
all 3344
= 728 0
imp 3346 693
= 215 1197
imp 3348 83
all 3349
imp 3350 83
= 168 1197
imp 3352 83
all 3353
imp 3354 83
+ 1544 17
= 3356 126
imp 3357 83
all 3358
imp 3359 83
imp 3360 83
imp 3355 3361
imp 3362 83
imp 3351 3363
imp 3364 83
imp 3347 3365
imp 3366 83
imp 3346 327
= 7 1197
imp 3369 83
all 3370
imp 3371 83
+ 1544 5
= 3373 111
imp 3374 83
all 3375
imp 3376 83
imp 3377 83
imp 3372 3378
imp 3379 83
imp 3351 3380
imp 3381 83
imp 3368 3382
imp 3383 83
* 3327 5
+ 471 3385
* 3327 1
+ 126 3387
= 3386 3388
imp 3389 83
all 3390
imp 3391 83
imp 3392 83
all 3393
imp 3394 83
imp 3395 103
imp 103 3395
imp 3397 83
imp 3396 3398
imp 3399 83
imp 3384 3400
imp 3367 3401
all 3402
all 3403
all 3404
spec 750 17 974
spec 3405 111 3406
spec 3345 0 3407
spec 3286 5 3408
spec 3244 1 3409
mp 764 3410 974
mp 3170 3411 974
mp 3207 974 974
intro 3413
intro 3414
mp 3210 3412 3415
intro 3416
dne 3417
= 309 126
imp 3419 83
all 3420
imp 3421 83
= 3129 3230
imp 3423 83
all 3424
imp 3425 83
imp 3426 83
all 3427
imp 3428 83
imp 928 3429
spec 594 17 974
spec 3430 111 3431
mp 3422 3432 974
mp 3206 3418 3433
subst 513 1 0 3199 3434
mp 265 974 3435
intro 3436
gen 3437
mp 3172 3177 3438
intro 3439
dne 3440
intro 3441
mp 790 3158 3442
intro 3443
intro 3444
gen 3445
gen 3446
gen 3447
mp 797 3101 3448
intro 3449
imp 265 1942
+ 70 0
= 3452 0
imp 3453 83
all 3454
imp 3455 83
imp 3456 83
imp 297 3457
imp 3458 83
imp 297 3459
imp 3460 83
imp 3451 3461
imp 3462 83
= 753 0
imp 3464 83
all 3465
imp 3466 83
imp 3467 83
imp 636 3468
imp 3469 83
imp 270 3470
imp 3471 83
imp 266 3472
imp 3473 83
imp 3170 103
imp 3474 3475
imp 3178 265
+ 444 17
= 3478 0
imp 3479 83
all 3480
imp 3481 83
imp 3482 83
imp 2932 3483
imp 3484 83
imp 3183 3485
imp 3486 83
imp 3477 3487
imp 3488 83
imp 3195 103
imp 3489 3490
all 3491
all 3476
all 3493
spec 769 0 974
spec 3494 5 3495
spec 3492 1 3496
spec 3476 0 3497
mp 781 3498 974
mp 3451 974 1961
mp 297 974 974
* 5 0
+ 3502 0
= 3503 0
spec 3454 0 974
* 17 0
+ 3506 0
= 3507 1
+ 0 0
add0 0
law 3510
= 3507 1939
mul0 5
law 3513
refl 3503
law 3515
subst 3512 3502 0 3514 3516
subst 3508 3509 0 3511 3517
mp 3504 3505 3518
intro 3519
mp 3456 3501 3520
intro 3521
intro 3522
mp 3460 3500 3523
intro 3524
mp 3463 3499 3525
intro 3526
gen 3527
gen 3528
mp 784 3450 3529
intro 3530
imp 264 83
imp 3216 755
imp 3533 83
= 3478 471
imp 3535 83
all 3536
imp 3537 83
imp 3538 83
imp 2932 3539
imp 3540 83
= 111 17
imp 496 3536
imp 3543 83
imp 3542 83
imp 103 3545
= 470 471
imp 3547 83
all 3548
imp 3549 83
+ 442 111
= 3551 471
imp 3552 83
imp 3550 3553
imp 3554 83
+ 472 1
= 3556 728
imp 3557 83
all 3558
imp 3559 83
* 471 17
+ 3561 126
= 3562 728
imp 3563 83
imp 3560 3564
imp 3565 83
+ 562 1
= 3567 728
imp 3568 83
imp 3314 3569
imp 3570 83
= 126 1
imp 3572 83
imp 37 3573
imp 3574 83
imp 3571 3575
imp 3566 3576
s 728
+ 3578 1
= 3579 1197
imp 3580 83
all 3581
imp 3582 83
* 728 111
+ 3584 471
= 3585 1197
imp 3586 83
imp 3583 3587
imp 3588 83
+ 729 1
= 3590 1197
imp 3591 83
imp 3372 3592
imp 3593 83
= 471 1
imp 3595 83
imp 512 3596
imp 3597 83
imp 3594 3598
imp 3589 3599
all 3600
= 492 3327
imp 3602 83
all 3603
imp 3604 83
* 1197 126
+ 3606 17
= 3607 3327
imp 3608 83
imp 3605 3609
imp 3610 83
= 7 3327
imp 3612 83
all 3613
imp 3614 83
+ 1542 1
= 3616 3327
imp 3617 83
imp 3615 3618
imp 3619 83
= 126 5
imp 3621 514
imp 3622 83
imp 3620 3623
imp 3611 3624
all 3625
all 3626
v n9
= 492 3628
imp 3629 83
all 3630
imp 3631 83
* 3327 111
+ 3633 17
= 3634 3628
imp 3635 83
imp 3632 3636
imp 3637 83
= 7 3628
imp 3639 83
all 3640
imp 3641 83
+ 3385 1
= 3643 3628
imp 3644 83
imp 3642 3645
imp 3646 83
imp 3647 516
imp 3638 3648
all 3649
all 3650
all 3651
v n10
= 498 3653
imp 3654 83
imp 496 3655
imp 3656 83
= 507 3653
imp 3658 83
imp 506 3659
imp 3660 83
imp 3661 516
imp 3657 3662
all 3663
all 3664
all 3665
all 3666
spec 523 471 974
spec 3667 126 3668
spec 3652 5 3669
spec 3627 111 3670
spec 3601 1 3671
spec 3577 17 3672
mp 3555 3673 974
mp 3544 3674 974
mp 3542 974 974
intro 3676
intro 3677
mp 3546 3675 3678
intro 3679
dne 3680
intro 3681
mp 496 974 974
mp 3535 3683 974
intro 3684
mp 3544 3682 3685
mp 3542 974 3686
intro 3687
gen 3688
mp 3537 974 3689
intro 3690
dne 3691
intro 3692
mp 3538 974 974
intro 3694
intro 3695
mp 3540 974 3696
intro 3697
dne 3698
mp 3538 3693 3699
intro 3700
mp 2932 974 974
intro 3702
intro 3703
mp 3540 974 3704
intro 3705
dne 3706
mp 2932 3701 3707
intro 3708
= 5 126
imp 3178 3710
imp 3183 3541
imp 3712 83
imp 3711 3713
mp 3712 974 974
intro 3715
intro 3716
mp 3714 974 3717
intro 3718
dne 3719
= 0 111
imp 3721 83
= 2 126
imp 3723 83
all 3724
imp 3725 83
imp 2840 219
imp 96 3727
spec 209 0 974
spec 3728 111 3729
spec 96 111 974
mp 3726 3730 3731
subst 190 0 111 974 1960
mp 3178 974 3733
intro 3734
mp 3722 3732 3735
mp 3183 3720 3736
mp 3541 3709 3737
intro 3738
mp 3216 974 974
mp 754 3740 974
intro 3741
mp 3534 3739 3742
mp 37 974 3743
intro 3744
gen 3745
mp 756 974 3746
intro 3747
dne 3748
intro 3749
mp 757 974 974
intro 3751
intro 3752
mp 759 974 3753
intro 3754
dne 3755
mp 757 3750 3756
intro 3757
mp 636 974 974
intro 3759
intro 3760
mp 759 974 3761
intro 3762
dne 3763
mp 636 3758 3764
intro 3765
mp 761 974 974
intro 3767
intro 3768
mp 763 974 3769
intro 3770
dne 3771
= 0 17
imp 3773 83
spec 3728 17 3729
mp 3076 3775 3080
subst 190 0 17 974 1960
mp 264 974 3777
intro 3778
mp 3774 3776 3779
mp 270 3772 3780
mp 760 3766 3781
mp 103 974 3782
intro 3783
mp 308 974 974
intro 3785
intro 3786
mp 320 974 3787
intro 3788
dne 3789
mp 264 3790 974
subst 355 1 111 3791 1298
mp 752 974 974
intro 3793
intro 3794
mp 763 974 3795
intro 3796
dne 3797
mp 264 3798 974
subst 513 111 1 3792 3799
mp 103 974 3800
intro 3801
mp 3532 3784 3802
intro 3803
dne 3804
intro 3805
intro 3806
gen 3807
gen 3808
gen 3809
gen 3810
mp 770 3531 3811
intro 3812
imp 692 83
+ 126 1542
+ 17 1544
= 3815 3816
imp 3817 83
all 3818
imp 3819 83
imp 3820 83
all 3821
imp 3822 83
= 492 728
imp 3824 83
all 3825
imp 3826 83
imp 3314 513
imp 3827 3828
imp 3823 3829
+ 111 3385
+ 17 3387
= 3831 3832
imp 3833 83
all 3834
imp 3835 83
imp 3836 83
all 3837
imp 3838 83
imp 3372 103
imp 3355 3840
imp 3839 3841
all 3842
spec 641 126 974
spec 3843 5 3844
spec 3830 1 3845
+ 471 731
= 2975 3847
imp 3848 83
all 3849
imp 3850 83
imp 3851 83
all 3852
imp 3853 83
+ 728 1544
= 3815 3855
imp 3856 83
all 3857
imp 3858 83
imp 3859 83
all 3860
imp 3861 83
+ 728 1542
= 3863 3816
imp 3864 83
all 3865
imp 3866 83
imp 3867 83
all 3868
imp 3869 83
imp 3870 3823
imp 3862 3871
+ 111 3387
= 3386 3873
imp 3874 83
all 3875
imp 3876 83
imp 3877 83
all 3878
imp 3879 83
= 3386 3832
imp 3881 83
all 3882
imp 3883 83
imp 3884 83
all 3885
imp 3886 83
imp 3839 3887
imp 3880 3888
all 3889
* 3628 5
+ 126 3891
* 3628 1
+ 111 3893
= 3892 3894
imp 3895 83
all 3896
imp 3897 83
imp 3898 83
all 3899
imp 3900 83
+ 111 3891
+ 17 3893
= 3902 3903
imp 3904 83
all 3905
imp 3906 83
imp 3907 83
all 3908
imp 3909 83
= 3892 3903
imp 3911 83
all 3912
imp 3913 83
imp 3914 83
all 3915
imp 3916 83
imp 3910 3917
imp 3901 3918
all 3919
all 3920
spec 663 126 974
spec 3921 5 3922
spec 3890 111 3923
spec 3872 1 3924
imp 3287 1765
= 3315 471
imp 3927 83
all 3928
imp 3929 83
imp 3930 83
imp 3314 3931
imp 3932 83
imp 3293 3933
imp 3934 83
imp 3926 3935
imp 3936 83
+ 17 1542
= 3938 3855
imp 3939 83
all 3940
imp 3941 83
imp 3942 83
all 3943
imp 3944 83
imp 3937 3945
spec 3039 126 3040
spec 3946 5 3947
mp 714 3948 974
mp 3854 3925 3949
+ 471 1544
= 3863 3951
imp 3952 83
all 3953
imp 3954 83
imp 3955 83
all 3956
imp 3957 83
+ 471 1542
= 3959 3816
imp 3960 83
all 3961
imp 3962 83
imp 3963 83
all 3964
imp 3965 83
imp 3966 3870
imp 3958 3967
+ 1197 3385
= 3969 3873
imp 3970 83
all 3971
imp 3972 83
imp 3973 83
all 3974
imp 3975 83
= 3969 3832
imp 3977 83
all 3978
imp 3979 83
imp 3980 83
all 3981
imp 3982 83
imp 3839 3983
imp 3976 3984
all 3985
spec 3921 111 3922
spec 3986 17 3987
spec 3968 1 3988
mp 739 3989 974
+ 17 729
= 3991 732
imp 3992 83
all 3993
imp 3994 83
imp 3995 83
all 3996
imp 3997 83
= 1543 3816
imp 3999 83
all 4000
imp 4001 83
imp 4002 83
all 4003
imp 4004 83
+ 111 1544
= 3938 4006
imp 4007 83
all 4008
imp 4009 83
imp 4010 83
all 4011
imp 4012 83
imp 4005 4013
+ 17 3385
= 4015 3873
imp 4016 83
all 4017
imp 4018 83
imp 4019 83
all 4020
imp 4021 83
imp 3839 4022
all 4023
spec 464 126 974
spec 4024 1 4025
spec 4014 17 4026
imp 3287 307
= 3315 126
imp 4029 83
all 4030
imp 4031 83
imp 4032 83
imp 3314 4033
imp 4034 83
imp 3293 4035
imp 4036 83
imp 4028 4037
imp 4038 83
= 3938 3951
imp 4040 83
all 4041
imp 4042 83
imp 4043 83
all 4044
imp 4045 83
imp 4039 4046
spec 1787 126 1788
spec 4047 1 4048
mp 727 4049 974
mp 3998 4027 4050
mp 2989 3990 4051
mp 1579 3950 4052
mp 2982 3846 4053
mp 711 974 974
intro 4055
intro 4056
mp 713 974 4057
intro 4058
dne 4059
= 0 126
imp 4061 83
= 2 471
imp 4063 83
all 4064
imp 4065 83
spec 3728 126 3729
spec 96 126 974
mp 4066 4067 4068
subst 190 0 126 974 1960
mp 692 974 4070
intro 4071
mp 4062 4069 4072
mp 698 4060 4073
mp 702 974 974
intro 4075
intro 4076
mp 709 4074 4077
intro 4078
dne 4079
mp 702 4054 4080
mp 724 974 974
intro 4082
intro 4083
mp 726 974 4084
intro 4085
dne 4086
mp 698 4087 4073
mp 506 974 974
intro 4089
intro 4090
mp 722 4088 4091
intro 4092
dne 4093
mp 506 4081 4094
mp 103 974 4095
intro 4096
mp 715 974 974
intro 4098
intro 4099
mp 726 974 4100
intro 4101
dne 4102
mp 692 4103 974
subst 355 1 17 4104 1298
+ 471 675
+ 126 48
= 4106 4107
imp 4108 83
all 4109
imp 4110 83
imp 4111 83
all 4112
imp 4113 83
imp 4114 3542
imp 3542 4114
imp 4116 83
imp 4115 4117
+ 728 675
= 4119 677
imp 4120 83
all 4121
imp 4122 83
imp 4123 83
all 4124
imp 4125 83
imp 4126 3572
imp 3572 4126
imp 4128 83
imp 4127 4129
imp 4130 83
spec 690 111 974
spec 4131 17 4132
mp 4115 974 974
intro 4134
intro 4135
mp 4118 4133 4136
intro 4137
dne 4138
+ 728 69
+ 471 70
= 4140 4141
imp 4142 83
all 4143
imp 4144 83
imp 4145 83
all 4146
imp 4147 83
subst 4148 126 0 974 974
mp 4114 4139 4149
subst 3572 17 1 4105 4150
mp 694 974 974
intro 4152
intro 4153
mp 713 974 4154
intro 4155
dne 4156
mp 692 4157 974
subst 513 111 1 4151 4158
mp 103 974 4159
intro 4160
mp 3814 4097 4161
intro 4162
dne 4163
intro 4164
mp 740 974 4165
= 2975 732
imp 4167 83
all 4168
imp 4169 83
imp 4170 83
all 4171
imp 4172 83
= 730 2967
imp 4174 83
all 4175
imp 4176 83
imp 4177 83
all 4178
imp 4179 83
= 3863 3329
imp 4181 83
all 4182
imp 4183 83
imp 4184 83
all 4185
imp 4186 83
imp 3823 3870
imp 4187 4188
spec 3986 5 3987
spec 4189 17 4190
= 3938 3329
imp 4192 83
all 4193
imp 4194 83
imp 4195 83
all 4196
imp 4197 83
imp 3823 4198
spec 4024 5 4025
spec 4199 111 4200
mp 3854 4201 3949
mp 4180 4191 4202
subst 327 5 1 974 2198
subst 4046 1 5 4204 4050
mp 4173 4203 4205
intro 4206
mp 741 4166 4207
intro 4208
intro 4209
intro 4210
gen 4211
gen 4212
gen 4213
gen 4214
gen 4215
mp 751 3813 4216
intro 4217
* 0 17
+ 126 4219
= 4220 1
= 676 1
add0 17
law 4223
= 676 112
spec 49 1 974
refl 677
law 4227
subst 4225 48 0 4226 4228
subst 4222 2442 17 4224 4229
subst 4221 677 17 4230 974
= 1 4220
+ 111 0
add0 111
law 4234
= 4220 127
spec 49 5 974
refl 676
law 4238
subst 4236 675 0 4237 4239
subst 4221 4233 111 4235 4240
subst 4232 676 111 4241 4239
subst 3572 676 17 4231 4242
mp 3542 974 4243
intro 4244
gen 4245
mp 680 974 4246
intro 4247
dne 4248
mp 37 974 4249
intro 4250
gen 4251
mp 683 974 4252
intro 4253
dne 4254
intro 4255
mp 685 974 4256
+ 126 675
= 4258 677
imp 4259 83
all 4260
imp 4261 83
imp 4262 83
all 4263
imp 4264 83
+ 17 675
= 4266 677
imp 4267 83
all 4268
imp 4269 83
imp 4270 83
all 4271
imp 4272 83
spec 673 0 974
spec 4273 5 4274
subst 4265 5 1 974 4275
intro 4276
mp 686 4257 4277
intro 4278
gen 4279
gen 4280
mp 691 4218 4281
intro 4282
+ 5 3506
+ 5 70
= 4284 4285
imp 4286 83
all 4287
imp 4288 83
spec 670 0 974
+ 1 3502
= 4291 4291
spec 4287 0 974
refl 4291
law 4294
mp 4292 4293 4295
intro 4296
mp 4289 4290 4297
intro 4298
gen 4299
gen 4300
mp 674 4283 4301
intro 4302
= 3959 3329
imp 4304 83
all 4305
imp 4306 83
imp 4307 83
all 4308
+ 471 3387
= 3969 4310
imp 4311 83
all 4312
imp 4313 83
imp 4314 83
all 4315
imp 4316 83
+ 3327 3891
+ 728 3893
= 4318 4319
imp 4320 83
all 4321
imp 4322 83
imp 4323 83
all 4324
imp 4325 83
* 3327 132
+ 1197 4327
= 4328 4310
imp 4329 83
all 4330
imp 4331 83
spec 4324 134 974
* 1197 134
+ 728 4334
* 1197 25
+ 126 4336
= 4335 4337
spec 4330 25 974
= 4328 1
* 1197 111
+ 728 4341
+ 4342 1542
* 3327 126
+ 1197 4344
* 3327 17
+ 4345 4346
= 4347 1
* 1197 17
+ 471 4349
+ 4350 1542
+ 728 3633
+ 4352 4346
= 4353 1
+ 3959 4349
+ 728 4346
+ 4356 3633
= 4357 1
+ 3329 4349
+ 3386 3633
= 4360 1
* 1 1197
* 17 1197
+ 4363 126
+ 4362 4364
* 3327 134
+ 471 4366
= 1 4367
= 4367 1
+ 4362 4363
+ 126 4370
* 5 3327
* 111 3327
+ 4372 4373
+ 471 4374
= 4375 1
+ 126 4363
+ 4362 4377
+ 471 4373
+ 4372 4379
+ 4372 1
= 4380 4381
+ 1 471
= 1057 4383
spec 15 126 974
spec 4384 4363 4385
refl 4378
law 4387
subst 4382 4377 4364 4386 4388
+ 471 4381
+ 4372 1057
= 4390 4391
+ 728 8
+ 5 1180
= 4393 4394
all 4395
spec 34 126 974
spec 4396 4362 4397
spec 4392 4363 4398
subst 4376 4378 4365 4389 4399
= 4367 1057
= 4366 1
* 1197 42
* 3327 623
= 4404 1
+ 1544 4349
+ 3385 3633
= 4407 1
+ 4362 4349
+ 4372 3633
= 4410 4381
* 1 3327
= 3387 4412
spec 66 1197 974
spec 4413 17 4414
refl 4409
law 4416
subst 4411 4349 4363 4415 4417
+ 1 3633
= 4407 4419
spec 4413 1 4414
refl 4406
law 4422
subst 4420 1544 4362 4421 4423
subst 4408 4409 4370 4418 4424
* 3327 8
+ 3385 3387
= 4426 4427
* 3628 8
+ 3891 3893
= 4429 4430
all 4431
spec 74 1197 974
spec 4432 1 4433
spec 4428 17 4434
subst 4405 4406 4370 4425 4435
= 4366 3387
= 112 1247
spec 15 17 974
spec 4438 1 4439
refl 4336
law 4441
subst 4437 25 42 4440 4442
subst 4402 4403 4370 4436 4443
refl 4337
law 4445
subst 4401 4336 4370 4444 4446
subst 4369 4371 4365 4400 4447
subst 4368 4337 4365 4448 4446
+ 4362 126
+ 4450 4363
+ 4372 471
+ 4452 4373
= 4453 1
+ 4452 1
= 4455 4391
* 17 3628
+ 4457 5
+ 4458 1
+ 4457 8
= 4459 4460
all 4461
spec 23 4362 974
spec 4462 126 4463
spec 4456 4363 4464
subst 4454 4378 4365 4389 4465
+ 4450 4349
+ 4452 3633
= 4468 4455
refl 4467
law 4470
subst 4469 4349 4363 4415 4471
= 4360 4419
= 3386 1
+ 126 4362
spec 4384 4362 4385
= 3386 1057
refl 3329
law 4478
subst 4477 1544 4362 4421 4479
subst 4474 4475 4450 4476 4480
refl 4359
law 4482
subst 4473 3329 4450 4481 4483
subst 4361 4467 4451 4472 4484
subst 4361 4451 4365 4466 4485
subst 4361 4365 4337 4449 4486
= 4357 4419
refl 4355
law 4489
subst 4488 3959 3329 974 4490
subst 4358 4359 4337 4487 4491
* 5 1197
+ 4363 471
+ 4493 4494
= 1 4357
+ 4493 471
+ 4497 4363
* 17 3327
+ 4499 728
+ 4500 4373
= 4501 1
+ 471 4363
+ 4493 4503
+ 728 4373
+ 4499 4505
+ 4499 1
= 4506 4507
+ 1 728
= 1180 4509
spec 15 471 974
spec 4510 4363 4511
refl 4504
law 4513
subst 4508 4503 4494 4512 4514
+ 4500 1
+ 4499 1180
= 4516 4517
* 111 3628
+ 4519 5
+ 4520 1
+ 4519 8
= 4521 4522
all 4523
spec 23 4493 974
spec 4524 471 4525
spec 4518 4363 4526
subst 4502 4504 4495 4515 4527
+ 4497 4349
+ 4500 3633
= 4530 4516
refl 4529
law 4532
subst 4531 4349 4363 4415 4533
= 4356 1
+ 471 4493
spec 4510 4493 4511
= 4356 1180
spec 4413 5 4414
refl 3959
law 4540
subst 4538 1542 4493 4539 4541
subst 4535 4536 4497 4537 4542
subst 4488 3959 4497 4543 4490
subst 4358 4529 4498 4534 4544
subst 4358 4498 4495 4528 4545
subst 4496 4355 4495 4546 4490
+ 4494 4493
+ 4373 728
+ 4549 4499
= 4550 1
+ 4363 4497
+ 4373 4507
+ 4373 1
+ 4499 4554
= 4553 4555
* 126 3628
+ 4557 8
+ 4557 1
+ 5 4559
= 4558 4560
all 4561
spec 34 4363 974
spec 4562 4493 4563
spec 4556 471 4564
+ 4363 4536
+ 728 4499
+ 4373 4567
= 4568 4554
refl 4566
law 4570
subst 4569 4536 4497 4537 4571
+ 4549 1
+ 4373 1180
= 4573 4574
+ 4557 5
+ 4576 1
= 4577 4558
all 4578
spec 23 4363 974
spec 4579 471 4580
spec 4575 4493 4581
subst 4551 4566 4552 4572 4582
subst 4551 4552 4495 4565 4583
+ 4494 1542
+ 4549 4346
= 4586 4573
refl 4585
law 4588
subst 4587 1542 4493 4539 4589
+ 1 4346
= 4353 4591
= 4352 1
= 4352 1180
refl 4350
law 4595
subst 4594 4349 4363 4415 4596
subst 4593 4503 4494 4512 4597
refl 4351
law 4599
subst 4592 4350 4494 4598 4600
subst 4354 4585 4548 4590 4601
subst 4354 4548 4495 4584 4602
subst 4354 4495 4355 4547 4603
subst 4354 4355 4337 4492 4604
= 4347 4591
refl 4343
law 4607
subst 4606 4342 4350 974 4608
subst 4348 4351 4337 4605 4609
* 111 1197
+ 4611 728
+ 4493 4612
= 1 4347
+ 4612 4493
* 126 3327
+ 4616 1197
+ 4617 4499
= 4618 1
+ 4493 728
+ 4611 4620
+ 4616 4507
+ 4616 1
+ 4499 4623
= 4622 4624
* 471 3628
+ 4626 8
+ 4626 1
+ 5 4628
= 4627 4629
all 4630
spec 34 4611 974
spec 4631 4493 4632
spec 4625 728 4633
+ 728 4493
+ 4611 4635
+ 1197 4499
+ 4616 4637
= 4638 4623
+ 1 1197
= 1204 4640
spec 15 728 974
spec 4641 4493 4642
refl 4636
law 4644
subst 4639 4635 4620 4643 4645
+ 4617 1
+ 4616 1204
= 4647 4648
+ 4626 5
+ 4650 1
= 4651 4627
all 4652
spec 23 4611 974
spec 4653 728 4654
spec 4649 4493 4655
subst 4619 4636 4621 4646 4656
subst 4619 4621 4613 4634 4657
+ 4612 1542
+ 4617 4346
= 4660 4647
refl 4659
law 4662
subst 4661 1542 4493 4539 4663
= 4345 1
+ 728 4611
spec 4641 4611 4642
= 4345 1204
spec 4413 111 4414
refl 4342
law 4670
subst 4668 4341 4611 4669 4671
subst 4665 4666 4612 4667 4672
subst 4606 4342 4612 4673 4608
subst 4348 4659 4615 4664 4674
subst 4348 4615 4613 4658 4675
subst 4614 4343 4613 4676 4608
+ 4493 4611
+ 728 4678
+ 4499 4616
+ 1197 4680
= 4681 1
+ 4493 4666
+ 1197 4616
+ 4499 4684
= 4685 4507
refl 4683
law 4687
subst 4686 4666 4612 4667 4688
+ 1197 4507
+ 4499 1204
= 4690 4691
+ 3327 8
+ 3327 1
+ 5 4694
= 4693 4695
all 4696
spec 34 728 974
spec 4697 4493 4698
spec 4692 4611 4699
subst 4682 4683 4613 4689 4700
= 4328 1204
= 4327 1
* 1197 623
* 3327 561
= 4705 1
+ 1542 4341
+ 4346 4344
= 4708 1
+ 4493 4341
+ 4499 4344
= 4711 4507
refl 4710
law 4713
subst 4712 4341 4611 4669 4714
+ 1 4344
= 4708 4716
refl 4707
law 4718
subst 4717 1542 4493 4539 4719
subst 4709 4710 4678 4715 4720
* 3327 25
+ 4346 3387
= 4722 4723
spec 4432 5 4433
spec 4724 111 4725
subst 4706 4707 4678 4721 4726
= 4327 3387
+ 1 126
= 127 4729
spec 15 111 974
spec 4730 5 4731
refl 4334
law 4733
subst 4728 134 623 4732 4734
subst 4703 4704 4678 4727 4735
refl 4335
law 4737
subst 4702 4334 4678 4736 4738
subst 4340 4679 4613 4701 4739
subst 4340 4613 4343 4677 4740
subst 4340 4343 4337 4610 4741
mp 4338 4339 4742
intro 4743
mp 4332 4333 4744
intro 4745
mp 4326 974 4746
intro 4747
gen 4748
mp 4306 974 4749
intro 4750
dne 4751
mp 4317 974 4752
intro 4753
gen 4754
mp 4309 974 4755
intro 4756
dne 4757
mp 4187 974 4758
intro 4759
gen 4760
mp 578 974 4761
intro 4762
dne 4763
mp 4180 974 4764
intro 4765
gen 4766
mp 581 974 4767
intro 4768
dne 4769
intro 4770
intro 4771
gen 4772
gen 4773
gen 4774
gen 4775
mp 664 4303 4776
intro 4777
imp 1912 513
imp 120 4779
spec 213 5 974
spec 4780 1 4781
+ 5 126
= 492 4783
imp 4784 83
all 4785
imp 4786 83
imp 4787 120
imp 658 4788
+ 5 471
= 168 4790
imp 4791 83
all 4792
imp 4793 83
imp 4794 107
imp 2982 4795
all 4796
spec 631 17 974
spec 4797 5 4798
spec 4789 1 4799
mp 452 4800 974
= 112 623
imp 4802 83
all 4803
imp 4804 83
= 127 5
imp 4806 83
all 4807
imp 4808 83
imp 4809 2619
imp 3216 4810
= 470 17
imp 4812 83
all 4813
imp 4814 83
imp 107 3064
imp 4815 4816
all 4817
spec 124 6 974
spec 4818 17 4819
spec 4811 42 4820
mp 636 4821 974
spec 4803 1 974
mp 2435 4823 4440
intro 4824
mp 4805 4822 4825
mp 627 4801 4826
mp 107 4782 4827
= 7 564
imp 4829 83
all 4830
imp 4831 83
= 168 4783
imp 4833 83
all 4834
imp 4835 83
imp 4836 107
imp 651 4837
spec 4797 1 4798
spec 4838 5 4839
+ 126 565
= 3129 4841
imp 4842 83
all 4843
imp 4844 83
imp 4845 83
all 4846
imp 4847 83
imp 658 4848
= 3991 2967
imp 4850 83
all 4851
imp 4852 83
imp 4853 83
all 4854
imp 4855 83
imp 2982 4856
all 4857
spec 464 17 974
spec 4858 5 4859
spec 4849 1 4860
mp 452 4861 974
mp 461 4840 4862
= 112 564
imp 4864 83
all 4865
imp 4866 83
imp 4809 185
imp 2932 4868
+ 5 17
imp 107 2619
imp 2928 4871
all 4872
spec 124 192 974
spec 4873 17 4874
spec 4869 4870 4875
mp 249 4876 974
= 18 4870
spec 4865 5 974
spec 4438 5 4439
mp 4878 4879 4880
intro 4881
mp 4867 4877 4882
mp 4832 4863 4883
mp 203 4828 4884
intro 4885
intro 4886
intro 4887
gen 4888
gen 4889
gen 4890
mp 642 4778 4891
intro 4892
= 168 17
imp 4894 83
all 4895
imp 4896 83
spec 180 5 974
+ 623 1
= 4899 17
imp 4900 83
all 4901
imp 4902 83
= 492 561
imp 4904 83
all 4905
imp 4906 83
+ 561 1
= 4908 5
imp 4909 83
all 4910
imp 4911 83
imp 4912 2619
imp 4907 4913
spec 4818 42 4819
spec 4914 5 4915
mp 627 4916 974
imp 185 4912
imp 651 4918
+ 17 471
+ 4920 1
= 4921 5
imp 4922 83
all 4923
imp 4924 83
imp 185 4925
imp 2982 4926
all 4927
spec 621 17 974
spec 4928 1 4929
spec 4919 5 4930
mp 461 4931 4862
imp 1909 249
spec 467 5 974
spec 4933 1 4934
mp 199 4935 974
mp 332 4932 4936
mp 4903 4917 4937
mp 4897 4898 4938
intro 4939
dne 4940
intro 4941
intro 4942
gen 4943
gen 4944
gen 4945
mp 632 4893 4946
intro 4947
= 25 167
imp 4949 83
all 4950
imp 4951 83
= 112 227
imp 4953 83
all 4954
imp 4955 83
imp 2619 120
imp 4956 4957
imp 107 4809
imp 1016 4959
all 4960
spec 124 5 974
spec 4961 6 4962
spec 4958 1 4963
spec 101 5 974
mp 4952 4964 4965
mp 185 4966 974
+ 111 126
+ 4968 1
= 4969 17
imp 4970 83
all 4971
imp 4972 83
= 158 17
imp 4974 83
all 4975
imp 4976 83
= 4969 134
imp 4978 83
all 4979
imp 4980 83
+ 126 471
+ 4982 1
= 4983 132
imp 4984 83
all 4985
imp 4986 83
= 133 5
imp 4988 83
all 4989
imp 4990 83
= 4983 5
imp 4992 83
all 4993
imp 4994 83
imp 4991 4995
imp 4987 4996
+ 471 728
+ 4998 1
= 4999 17
imp 5000 83
all 5001
imp 5002 83
= 4999 5
imp 5004 83
all 5005
imp 5006 83
imp 107 5007
imp 5003 5008
all 5009
spec 124 564 974
spec 5010 25 5011
spec 4997 5 5012
= 112 111
imp 5014 83
all 5015
imp 5016 83
= 127 126
imp 5018 83
all 5019
imp 5020 83
= 4983 1177
imp 5022 83
all 5023
imp 5024 83
imp 1265 5025
imp 5021 5026
= 1057 471
imp 5028 83
all 5029
imp 5030 83
+ 1524 1
+ 471 5
= 5032 5033
imp 5034 83
all 5035
imp 5036 83
imp 107 5037
imp 5031 5038
all 5039
= 1180 111
imp 5041 83
all 5042
imp 5043 83
+ 728 17
+ 5045 1
= 5046 134
imp 5047 83
all 5048
imp 5049 83
imp 107 5050
imp 5044 5051
all 5052
all 5053
spec 143 17 974
spec 5054 17 5055
spec 5040 111 5056
spec 5027 1 5057
spec 91 17 974
mp 5017 5058 5059
imp 191 1265
imp 1536 5061
spec 559 111 974
spec 5062 1 5063
mp 928 5064 1582
mp 191 5065 974
mp 4809 5060 5066
mp 4981 5013 5067
= 134 1
imp 5069 4991
spec 109 25 974
spec 5070 5 5071
mp 104 5072 974
mp 4977 5068 5073
intro 5074
= 111 1
imp 5076 83
imp 3064 5077
spec 188 17 974
spec 5078 5 5079
mp 2928 5080 974
= 4233 1
= 4233 112
subst 355 1 0 974 1298
refl 2442
law 5085
subst 5083 0 1 5084 5086
subst 5082 25 5 974 5087
= 1 4233
subst 5089 2442 17 4224 5086
subst 5076 2442 5 5088 5090
mp 37 5081 5091
intro 5092
mp 191 5075 5093
mp 4973 974 5094
intro 5095
gen 5096
mp 106 4967 5097
intro 5098
dne 5099
intro 5100
intro 5101
gen 5102
gen 5103
gen 5104
mp 622 4948 5105
intro 5106
imp 3429 928
spec 440 17 974
spec 5108 1 5109
+ 596 442
+ 4233 444
= 5111 5112
imp 5113 83
all 5114
imp 5115 83
imp 5116 83
all 5117
imp 5118 83
+ 564 562
+ 2442 565
= 5120 5121
imp 5122 83
all 5123
imp 5124 83
imp 5125 83
all 5126
imp 5127 83
= 643 3230
imp 5129 83
all 5130
imp 5131 83
imp 5132 83
all 5133
imp 5134 83
imp 5128 5135
+ 561 729
+ 564 731
= 5137 5138
imp 5139 83
all 5140
imp 5141 83
imp 5142 83
all 5143
imp 5144 83
imp 5145 2974
all 5146
+ 561 1542
+ 564 1544
= 5148 5149
imp 5150 83
all 5151
imp 5152 83
imp 5153 83
all 5154
imp 5155 83
= 3815 4006
imp 5157 83
all 5158
imp 5159 83
imp 5160 83
all 5161
imp 5162 83
imp 5156 5163
all 5164
all 5165
spec 586 17 974
spec 5166 1 5167
spec 5147 0 5168
spec 5136 5 5169
+ 126 111
+ 5171 562
= 5172 644
imp 5173 83
all 5174
imp 5175 83
imp 5176 83
all 5177
imp 5178 83
= 1 2442
refl 1948
law 5181
subst 5180 1948 5 2446 5182
refl 8
law 5184
spec 4849 8 4860
mp 604 5186 974
subst 4848 8 8 5185 5187
subst 5179 5 1948 5183 5188
mp 5119 5170 5189
mp 3117 5110 5190
intro 5191
mp 605 974 5192
= 5111 454
imp 5194 83
all 5195
imp 5196 83
imp 5197 83
all 5198
imp 5199 83
+ 5171 565
= 3129 5201
imp 5202 83
all 5203
imp 5204 83
imp 5205 83
all 5206
imp 5207 83
imp 5179 5208
spec 4858 8 4859
spec 5209 5 5210
+ 126 0
+ 5212 565
= 3129 5213
imp 5214 83
all 5215
imp 5216 83
imp 5217 83
all 5218
imp 5219 83
imp 5135 5128
imp 2974 5145
all 5222
imp 5163 5156
all 5224
all 5225
spec 591 17 974
spec 5226 1 5227
spec 5223 0 5228
spec 5221 5 5229
spec 3430 1 3431
mp 415 5231 974
mp 3117 5230 5232
subst 5220 8 8 5185 5233
subst 5179 1948 5 2446 5234
mp 5200 5211 5235
intro 5236
mp 606 5193 5237
intro 5238
gen 5239
gen 5240
gen 5241
mp 612 5107 5242
intro 5243
= 443 3110
imp 5245 83
all 5246
imp 5247 83
imp 5248 83
all 5249
imp 5250 83
* 111 0
+ 17 5252
= 5253 427
imp 5254 83
all 5255
imp 5256 83
spec 5249 0 974
= 4284 2881
spec 5255 1 974
= 5253 1
= 147 1
+ 0 147
= 1 5263
= 5263 1
+ 0 2561
spec 3 2561 974
= 5263 2
* 1 111
= 309 5269
spec 66 17 974
spec 5270 1 5271
refl 2881
law 5273
subst 5268 70 2561 5272 5274
subst 5265 5266 2561 5267 5275
subst 5264 2881 2561 5276 5274
subst 5262 2561 2881 5277 5272
= 1 147
refl 70
law 5280
subst 5279 70 5 974 5281
subst 513 70 2881 5278 5282
= 5253 25
mul0 17
law 5285
refl 4284
law 5287
subst 5284 3506 0 5286 5288
subst 5261 1948 5 2446 5289
subst 5261 5 2881 5283 5290
mp 5259 5260 5291
intro 5292
mp 5257 5258 5293
intro 5294
mp 5251 974 5295
intro 5296
gen 5297
mp 437 974 5298
intro 5299
dne 5300
intro 5301
gen 5302
gen 5303
mp 595 5244 5304
intro 5305
+ 111 471
+ 5307 729
+ 4968 731
= 5308 5309
imp 5310 83
all 5311
imp 5312 83
imp 5313 83
all 5314
imp 5315 83
+ 126 728
+ 5317 1542
+ 4982 1544
= 5318 5319
imp 5320 83
all 5321
imp 5322 83
imp 5323 83
all 5324
imp 5325 83
* 728 17
+ 5307 5327
= 5328 5309
imp 5329 83
all 5330
imp 5331 83
spec 5324 5 974
spec 5330 1 974
= 5328 1
+ 17 574
+ 471 5327
+ 111 5337
= 5338 1
+ 17 575
+ 111 2966
= 5341 1
* 1 471
+ 5343 564
+ 4968 729
= 1 5345
= 5345 1
+ 564 5343
* 5 728
+ 4968 5349
= 5350 1
+ 5343 111
+ 17 5352
+ 5349 1
+ 111 5354
+ 5349 112
= 5355 5356
+ 126 8
+ 5 127
= 5358 5359
all 5360
spec 34 17 974
spec 5361 5343 5362
spec 5357 111 5363
+ 111 5343
+ 17 5365
+ 126 5349
+ 111 5367
= 5368 112
spec 4730 5343 4731
refl 5366
law 5371
subst 5369 5365 5352 5370 5372
+ 111 127
= 4969 5374
+ 1177 1
= 5376 5358
all 5377
spec 23 17 974
spec 5378 111 5379
spec 5375 5343 5380
subst 5351 5366 5353 5373 5381
subst 5351 5353 5344 5364 5382
= 5345 4969
* 1 728
= 731 5385
spec 66 471 974
spec 5386 1 5387
refl 566
law 5389
subst 5384 565 5343 5388 5390
subst 5347 5348 5344 5383 5391
subst 5346 566 5344 5392 5390
= 5341 112
= 2966 1
= 2966 127
refl 575
law 5397
subst 5396 565 5343 5388 5398
subst 5395 5365 5352 5370 5399
refl 5340
law 5401
subst 5394 575 5352 5400 5402
subst 5342 5353 5344 5364 5403
subst 5342 5344 566 5393 5404
= 5338 112
refl 5336
law 5407
subst 5406 574 575 974 5408
subst 5339 5340 566 5405 5409
* 5 471
+ 5411 561
= 1 5338
+ 5411 126
+ 17 5414
* 17 728
+ 5416 1
+ 111 5417
+ 5416 112
= 5418 5419
spec 5361 5411 5362
spec 5420 126 5421
= 5337 1
+ 126 5411
spec 4384 5411 4385
= 5337 1057
spec 5386 5 5387
refl 574
law 5428
subst 5426 562 5411 5427 5429
subst 5423 5424 5414 5425 5430
subst 5406 574 5414 5431 5408
subst 5339 5415 5412 5422 5432
subst 5413 5336 5412 5433 5408
+ 561 5411
+ 5307 5416
= 5436 1
+ 17 5424
+ 471 5416
+ 111 5439
= 5440 112
refl 5438
law 5442
subst 5441 5424 5414 5425 5443
+ 5307 1
+ 111 1057
= 5445 5446
spec 5378 126 5379
spec 5447 5411 5448
subst 5437 5438 5415 5444 5449
subst 5437 5415 5412 5422 5450
= 5328 5445
refl 563
law 5453
subst 5452 562 5411 5427 5454
subst 5335 5435 5412 5451 5455
subst 5335 5412 5336 5434 5456
subst 5335 5336 566 5410 5457
mp 567 5334 5458
intro 5459
mp 5332 5333 5460
intro 5461
mp 5326 974 5462
intro 5463
gen 5464
mp 578 974 5465
intro 5466
dne 5467
mp 5316 974 5468
intro 5469
gen 5470
mp 581 974 5471
intro 5472
dne 5473
intro 5474
gen 5475
gen 5476
gen 5477
gen 5478
mp 592 5306 5479
intro 5480
= 5337 732
imp 5482 83
all 5483
imp 5484 83
spec 3956 5 974
spec 5483 1 974
= 5336 5340
+ 1 5337
+ 1 2966
= 5489 5490
= 5337 2966
imp 5491 5492
+ 1 4342
= 5494 13
= 4342 5
imp 5495 5496
all 5497
spec 46 574 974
spec 5498 575 5499
spec 5493 17 5500
= 1 5341
subst 5502 5340 5344 5404 5402
subst 5347 5344 5340 5503 5392
subst 5335 566 5340 5504 974
= 1 5328
subst 5506 563 5412 5456 5454
subst 5339 5412 563 5507 5433
subst 5339 563 5340 5505 5508
mp 5488 5501 5509
mp 576 5487 5510
intro 5511
mp 5485 5486 5512
intro 5513
mp 3958 974 5514
intro 5515
gen 5516
mp 569 974 5517
intro 5518
dne 5519
mp 739 974 5520
intro 5521
gen 5522
mp 572 974 5523
intro 5524
dne 5525
intro 5526
gen 5527
gen 5528
gen 5529
gen 5530
mp 587 5481 5531
intro 5532
+ 147 1
= 5534 17
imp 5535 83
all 5536
imp 5537 83
= 112 147
imp 5539 83
all 5540
imp 5541 83
= 127 145
imp 5543 83
all 5544
imp 5545 83
= 146 5
imp 5547 83
all 5548
imp 5549 83
imp 5550 4809
imp 5546 5551
imp 107 1265
imp 1061 5553
all 5554
spec 124 17 974
spec 5555 70 5556
spec 5552 5 5557
= 127 442
imp 5559 83
all 5560
imp 5561 83
imp 219 5562
spec 555 17 974
spec 5563 1 5564
spec 3728 1 3729
spec 96 1 974
mp 96 5566 5567
subst 190 0 1 974 1960
mp 190 974 5569
intro 5570
mp 2840 5568 5571
mp 219 5565 5572
mp 5542 5558 5573
imp 5262 5550
spec 109 70 974
spec 5575 5 5576
mp 435 5577 974
mp 5538 5574 5578
intro 5579
= 147 309
subst 5581 1 0 974 5281
subst 5262 3506 0 5286 5582
subst 513 70 0 5583 5282
mp 265 974 5584
intro 5585
mp 191 5580 5586
mp 116 974 5587
intro 5588
gen 5589
mp 437 974 5590
intro 5591
dne 5592
intro 5593
intro 5594
gen 5595
gen 5596
mp 560 5533 5597
intro 5598
* 17 51
+ 5600 1
= 5601 69
imp 5602 83
all 5603
imp 5604 83
= 25 5600
imp 5606 83
all 5607
imp 5608 83
* 111 51
= 112 5610
imp 5611 83
all 5612
imp 5613 83
+ 5610 1
= 5615 5
imp 5616 83
all 5617
imp 5618 83
imp 5619 120
imp 5614 5620
* 5 51
spec 4961 5622 4962
spec 5621 59 5623
= 5 5622
imp 513 120
spec 109 5 974
spec 5626 5622 5627
= 1 5600
spec 53 5 974
refl 5622
law 5631
subst 5629 5622 5 5630 5632
mp 5625 5628 5633
mp 5609 5624 5634
= 25 17
imp 5636 83
all 5637
imp 5638 83
= 5615 147
imp 5640 83
all 5641
imp 5642 83
imp 219 5643
imp 5017 5644
= 146 442
imp 5646 83
all 5647
imp 5648 83
imp 107 5649
imp 5021 5650
all 5651
= 1057 111
imp 5653 83
all 5654
imp 5655 83
+ 3561 1
= 5657 147
imp 5658 83
all 5659
imp 5660 83
imp 107 5661
imp 5656 5662
all 5663
all 5664
spec 156 5 974
spec 5665 5 5666
spec 5652 51 5667
spec 5645 1 5668
spec 91 5 974
mp 5639 5669 5670
mp 219 5671 974
mp 5605 5635 5672
intro 5673
gen 5674
gen 5675
mp 556 5599 5676
intro 5677
= 5534 126
imp 5679 83
imp 274 5680
imp 5681 83
imp 5682 83
all 5683
imp 5684 83
imp 270 5685
imp 5686 83
imp 3159 5687
imp 5688 83
imp 5689 83
all 5690
imp 2163 83
imp 249 5692
imp 5693 83
imp 5694 83
all 5695
imp 5696 83
imp 297 5697
imp 5698 83
imp 293 5699
imp 5700 83
imp 5701 83
all 5702
imp 5703 83
spec 305 17 974
spec 5704 5 5705
= 443 3142
imp 5707 83
all 5708
imp 5709 83
imp 5710 83
all 5711
imp 5712 83
spec 5711 1 974
+ 111 3506
= 4285 5715
spec 540 0 974
= 426 1
+ 147 17
= 5719 1
+ 126 5252
= 1 5721
= 5721 1
= 5721 127
refl 5715
law 5725
subst 5724 3506 0 5286 5726
subst 5723 4233 111 4235 5727
subst 5722 5715 111 5728 5726
= 146 471
imp 5730 83
imp 506 5731
imp 5732 83
imp 5733 83
all 5734
imp 5735 83
imp 3183 5736
imp 5737 83
imp 3477 5738
imp 5739 83
imp 3178 1765
= 3184 471
imp 5742 83
all 5743
imp 5744 83
imp 5745 83
imp 274 5746
imp 5747 83
imp 3183 5748
imp 5749 83
imp 5741 5750
imp 5751 83
imp 5752 5679
imp 5740 5753
imp 692 265
= 5657 728
imp 5756 83
imp 3314 5757
imp 5758 83
imp 5759 83
all 5760
imp 5761 83
imp 698 5762
imp 5763 83
imp 5755 5764
imp 5765 83
imp 692 2150
= 716 728
imp 5768 83
all 5769
imp 5770 83
imp 5771 83
imp 506 5772
imp 5773 83
imp 698 5774
imp 5775 83
imp 5767 5776
imp 5777 83
imp 5778 508
imp 5766 5779
all 5780
= 276 1197
imp 5782 83
imp 274 5783
imp 5784 83
imp 5785 83
all 5786
imp 5787 83
imp 270 5788
imp 5789 83
imp 266 5790
imp 5791 83
= 1 728
imp 264 5793
= 310 1197
imp 5795 83
all 5796
imp 5797 83
imp 5798 83
imp 249 5799
imp 5800 83
imp 270 5801
imp 5802 83
imp 5794 5803
imp 5804 83
= 250 728
imp 5805 5806
imp 5792 5807
all 5808
all 5809
spec 536 111 974
spec 5810 17 5811
spec 5781 1 5812
spec 5754 5 5813
mp 5689 5814 974
mp 764 5815 974
subst 5720 111 5715 5729 5816
+ 2561 5
= 1 5719
= 5719 42
refl 333
law 5821
subst 5820 70 2561 5272 5822
subst 5819 333 5818 5823 5822
+ 5 2561
spec 2435 2561 2436
= 426 25
refl 4285
law 5828
subst 5827 70 2561 5272 5829
subst 5718 5825 5818 5826 5830
subst 5718 5818 333 5824 5831
subst 5718 333 5715 5817 5832
mp 5716 5717 5833
intro 5834
mp 542 5714 5835
intro 5836
mp 5713 974 5837
intro 5838
gen 5839
mp 5691 5706 5840
intro 5841
dne 5842
intro 5843
gen 5844
gen 5845
gen 5846
mp 549 5678 5847
intro 5848
imp 3178 264
+ 497 1
= 5851 471
imp 5852 83
imp 506 5853
imp 5854 83
imp 5855 83
all 5856
imp 5857 83
imp 3183 5858
imp 5859 83
imp 5850 5860
imp 5861 83
imp 5752 280
imp 5862 5863
imp 3183 5864
imp 5778 511
imp 5766 5866
imp 698 5867
all 5868
imp 5806 83
imp 249 5870
imp 5871 83
imp 5805 5872
imp 5792 5873
imp 270 5874
all 5875
all 5876
spec 530 111 974
spec 5877 17 5878
spec 5869 5 5879
spec 5865 1 5880
mp 270 5881 3780
mp 287 5882 974
mp 321 5883 974
mp 251 974 974
intro 5885
intro 5886
mp 253 5884 5887
intro 5888
dne 5889
mp 251 974 5890
intro 5891
+ 275 5
= 5893 1
spec 3 1 974
= 5893 13
= 275 1
= 275 2561
refl 69
law 5899
subst 5898 17 0 974 5900
subst 5897 675 0 4237 5901
refl 250
law 5903
subst 5896 69 0 5902 5904
subst 5894 2 1 5895 5905
subst 5894 1 111 3791 5906
mp 251 974 5907
intro 5908
mp 3532 5892 5909
intro 5910
dne 5911
intro 5912
intro 5913
gen 5914
gen 5915
gen 5916
gen 5917
mp 537 5849 5918
intro 5919
mp 284 974 974
intro 5921
intro 5922
mp 286 974 5923
intro 5924
dne 5925
mp 270 5926 974
= 5893 126
imp 5928 83
imp 2932 5929
imp 5930 83
* 471 126
+ 5932 1
= 5933 728
imp 5934 83
imp 3314 5935
imp 5936 83
= 5 17
imp 5938 83
imp 5076 5939
+ 497 5
= 5941 471
imp 5942 83
imp 702 5943
imp 5944 83
+ 5932 17
= 5946 728
imp 5947 83
imp 3827 5948
imp 5949 83
imp 3571 3623
imp 5950 5951
= 470 1197
imp 5953 83
all 5954
imp 5955 83
* 728 471
+ 5957 111
= 5958 1197
imp 5959 83
imp 5956 5960
imp 5961 83
= 471 5
imp 5963 5077
imp 5964 83
imp 3594 5965
imp 5962 5966
all 5967
* 1197 728
+ 5969 17
= 5970 3327
imp 5971 83
imp 3605 5972
imp 5973 83
= 728 5
imp 5975 514
imp 5976 83
imp 3620 5977
imp 5974 5978
all 5979
all 5980
spec 3652 111 3669
spec 5981 5 5982
spec 5968 1 5983
spec 5952 17 5984
mp 5945 5985 974
mp 3544 5986 974
mp 5938 974 974
intro 5988
intro 5989
mp 5940 5987 5990
intro 5991
dne 5992
subst 5937 5 17 5993 974
intro 5994
mp 3544 5995 3685
mp 502 974 5996
intro 5997
gen 5998
mp 3537 974 5999
intro 6000
dne 6001
intro 6002
mp 3538 6003 3699
intro 6004
mp 2932 6005 3707
intro 6006
mp 3183 3720 974
mp 3541 6007 6008
intro 6009
mp 277 974 974
intro 6011
intro 6012
mp 279 974 6013
intro 6014
dne 6015
mp 277 6010 6016
intro 6017
mp 274 974 974
intro 6019
intro 6020
mp 279 974 6021
intro 6022
dne 6023
mp 274 6018 6024
intro 6025
mp 280 6026 974
mp 5931 974 6027
intro 6028
gen 6029
mp 282 5927 6030
intro 6031
dne 6032
intro 6033
intro 6034
intro 6035
gen 6036
gen 6037
gen 6038
gen 6039
mp 531 5920 6040
intro 6041
= 471 192
imp 6043 83
all 6044
spec 220 126 974
spec 3066 126 3071
mp 3056 6047 3081
intro 3683
intro 6049
mp 501 974 6050
intro 6051
dne 6052
mp 496 6048 6053
mp 698 6046 6054
= 126 17
imp 512 83
imp 6056 6057
imp 6058 83
= 470 6
imp 6060 83
all 6061
imp 6062 83
* 192 126
+ 6064 111
= 6065 728
imp 6066 83
imp 6063 6067
imp 6068 83
* 192 17
+ 6070 5
= 6071 728
imp 6072 83
imp 172 6073
imp 6074 83
= 112 471
imp 6076 83
all 6077
imp 6078 83
= 1180 5
imp 6080 83
all 6081
imp 6082 83
= 8 728
imp 6084 83
all 6085
imp 6086 83
imp 6087 3595
imp 6083 6088
spec 213 126 974
spec 6089 17 6090
= 492 167
imp 6092 83
all 6093
imp 6094 83
* 6 111
+ 6096 17
= 6097 1197
+ 58 126
= 6099 1197
imp 6100 1051
imp 6098 6101
imp 6095 6102
= 470 227
imp 6104 83
all 6105
imp 6106 83
* 167 5
+ 6108 111
= 6109 3327
* 167 1
+ 6111 471
= 6112 3327
imp 6113 203
imp 6110 6114
imp 6107 6115
all 6116
= 3556 469
imp 6118 83
all 6119
imp 6120 83
* 227 5
+ 6122 126
= 6123 3628
+ 232 17
= 6125 3628
imp 6126 203
imp 6124 6127
imp 6121 6128
all 6129
all 6130
= 478 3653
= 481 3653
imp 6133 203
imp 6132 6134
imp 476 6135
all 6136
all 6137
all 6138
v n11
= 478 6140
= 481 6140
imp 6142 203
imp 6141 6143
imp 476 6144
all 6145
all 6146
all 6147
all 6148
spec 490 728 974
spec 6149 1 6150
spec 6139 5 6151
spec 6131 111 6152
spec 6117 17 6153
spec 6103 126 6154
mp 172 6155 974
mp 6072 6156 974
mp 6066 6157 974
mp 5656 6091 6158
= 3556 167
imp 6160 83
all 6161
imp 6162 83
* 6 471
+ 6164 126
= 6165 1197
+ 58 17
= 6167 1197
imp 6168 6087
imp 6166 6169
imp 6163 6170
= 3579 227
imp 6172 83
all 6173
imp 6174 83
+ 6108 471
= 6176 3327
+ 6111 111
= 6178 3327
imp 6179 203
imp 6177 6180
imp 6175 6181
all 6182
s 1197
+ 6184 1
= 6185 469
imp 6186 83
all 6187
imp 6188 83
+ 6122 728
= 6190 3628
imp 6191 6127
imp 6189 6192
all 6193
all 6194
spec 6139 111 6151
spec 6195 5 6196
spec 6183 126 6197
spec 6171 17 6198
mp 6063 6199 974
mp 6066 6200 974
mp 6072 6201 974
mp 6079 6159 6202
mp 6056 974 6203
+ 6064 5
= 6065 6205
= 4729 42
imp 6207 6056
= 4383 13
imp 6209 5963
all 6210
spec 46 111 974
spec 6211 5 6212
spec 6208 6064 6213
= 6165 1
= 1197 1
= 6097 6167
refl 126
law 6218
subst 2150 126 17 6203 6219
refl 6071
law 6221
subst 6217 17 126 6220 6222
= 1 6097
subst 6224 6071 728 974 6222
subst 6216 6071 6205 6223 6225
subst 6215 728 6205 6226 974
mp 6206 6214 6227
mp 512 6204 6228
intro 6229
intro 6230
mp 6072 974 974
intro 6232
intro 6233
mp 6074 974 6234
intro 6235
dne 6236
mp 6072 6231 6237
intro 6238
mp 172 974 974
intro 6240
intro 6241
mp 6074 974 6242
intro 6243
dne 6244
mp 172 6239 6245
intro 6246
+ 5269 17
= 6248 1197
imp 6249 83
imp 2619 6250
imp 6251 83
subst 6252 471 192 974 974
mp 6075 6247 6253
intro 6254
mp 6066 974 974
intro 6256
intro 6257
mp 6068 974 6258
intro 6259
dne 6260
mp 6066 6255 6261
intro 6262
mp 6063 974 974
intro 6264
intro 6265
mp 6068 974 6266
intro 6267
dne 6268
mp 6063 6263 6269
intro 6270
= 3556 5
imp 6272 83
all 6273
imp 6274 83
+ 5343 126
= 6276 1197
imp 6277 83
imp 6275 6278
imp 6279 83
subst 6280 471 192 974 974
mp 6069 6271 6281
mp 6059 974 6282
intro 6283
gen 6284
mp 6045 6055 6285
intro 6286
dne 6287
intro 6288
intro 6289
gen 6290
gen 6291
gen 6292
gen 6293
gen 6294
gen 6295
mp 524 6042 6296
intro 6297
* 472 17
+ 6299 126
s 6300
+ 6301 1
= 6302 6300
imp 6303 83
all 6304
imp 6305 83
spec 180 478 974
* 472 5
+ 6308 111
+ 6309 1
= 6310 6300
imp 6311 83
all 6312
imp 6313 83
= 6302 6309
imp 6315 83
all 6316
imp 6317 83
* 3578 111
+ 6319 471
s 6320
+ 6321 1
* 3578 17
+ 6323 126
= 6322 6324
imp 6325 83
all 6326
imp 6327 83
+ 6324 1
= 6329 5
imp 6330 83
all 6331
imp 6332 83
= 6322 5
imp 6334 83
all 6335
imp 6336 83
imp 6333 6337
imp 6328 6338
* 6184 126
+ 6340 728
s 6341
+ 6342 1
= 6343 17
imp 6344 83
all 6345
imp 6346 83
= 6343 5
imp 6348 83
all 6349
imp 6350 83
imp 107 6351
imp 6347 6352
all 6353
s 478
spec 124 6355 974
spec 6354 481 6356
spec 6339 478 6357
+ 6299 472
+ 6359 1
= 6360 6309
imp 6361 83
all 6362
imp 6363 83
= 6302 6359
imp 6365 83
all 6366
imp 6367 83
+ 6319 3578
= 6322 6369
imp 6370 83
all 6371
imp 6372 83
+ 6369 1
= 6374 5
imp 6375 83
all 6376
imp 6377 83
imp 6378 6337
imp 6373 6379
+ 477 469
spec 6354 6381 6356
spec 6380 481 6382
+ 6299 469
+ 6384 1
= 6385 6359
imp 6386 83
all 6387
imp 6388 83
= 6302 6384
imp 6390 83
all 6391
imp 6392 83
+ 6319 472
= 6322 6394
imp 6395 83
all 6396
imp 6397 83
+ 6394 1
= 6399 5
imp 6400 83
all 6401
imp 6402 83
imp 6403 6337
imp 6398 6404
+ 477 227
spec 6354 6406 6356
spec 6405 6381 6407
= 6355 6406
= 6301 1
imp 6410 6337
spec 109 6355 974
spec 6411 6406 6412
= 1 6384
addS 477 111
law 6415
refl 6406
law 6417
subst 6414 6406 6355 6416 6418
mp 6409 6413 6419
mp 6393 6408 6420
+ 6299 1
= 6422 6299
imp 6423 83
all 6424
imp 6425 83
+ 6319 1
= 6427 6319
imp 6428 83
all 6429
imp 6430 83
+ 6319 5
= 6399 6432
imp 6433 83
all 6434
imp 6435 83
imp 6275 6436
imp 6431 6437
+ 6340 1
= 6439 6340
imp 6440 83
all 6441
imp 6442 83
+ 6340 17
+ 6444 1
+ 6340 5
= 6445 6446
imp 6447 83
all 6448
imp 6449 83
imp 107 6450
imp 6443 6451
all 6452
s 3327
* 6454 471
+ 6455 1
= 6456 111
imp 6457 83
all 6458
imp 6459 83
+ 6455 17
+ 6461 1
= 6462 134
imp 6463 83
all 6464
imp 6465 83
imp 107 6466
imp 6460 6467
all 6468
all 6469
spec 143 477 974
spec 6470 477 6471
spec 6453 227 6472
spec 6438 469 6473
spec 91 477 974
mp 6426 6474 6475
mp 476 6476 974
mp 6389 6421 6477
mp 6368 6383 6478
+ 6308 1
= 6480 6309
imp 6481 83
all 6482
imp 6483 83
= 6360 6308
imp 6485 83
all 6486
imp 6487 83
= 6374 6323
imp 6489 83
all 6490
imp 6491 83
+ 6323 1
= 6493 5
imp 6494 83
all 6495
imp 6496 83
imp 6497 6378
imp 6492 6498
+ 6340 6184
+ 6500 1
= 6501 17
imp 6502 83
all 6503
imp 6504 83
= 6501 5
imp 6506 83
all 6507
imp 6508 83
imp 107 6509
imp 6505 6510
all 6511
spec 124 6381 974
spec 6512 480 6513
spec 6499 481 6514
* 472 167
+ 6516 1
= 6517 6308
imp 6518 83
all 6519
imp 6520 83
= 6360 6516
imp 6522 83
all 6523
imp 6524 83
* 3578 227
= 6374 6526
imp 6527 83
all 6528
imp 6529 83
+ 6526 1
= 6531 5
imp 6532 83
all 6533
imp 6534 83
imp 6535 6378
imp 6530 6536
* 469 6
spec 6512 6538 6513
spec 6537 480 6539
= 6381 6538
= 6359 1
imp 6542 6378
spec 109 6381 974
spec 6543 6538 6544
= 1 6516
mulS 469 5
law 6547
refl 6538
law 6549
subst 6546 6538 6381 6548 6550
mp 6541 6545 6551
mp 6525 6540 6552
= 3556 472
imp 6554 83
all 6555
imp 6556 83
= 3579 3578
imp 6558 83
all 6559
imp 6560 83
* 3578 5
= 6531 6562
imp 6563 83
all 6564
imp 6565 83
imp 2619 6566
imp 6561 6567
= 6185 6184
imp 6569 83
all 6570
imp 6571 83
* 6184 17
+ 6573 1
* 6184 5
= 6574 6575
imp 6576 83
all 6577
imp 6578 83
imp 107 6579
imp 6572 6580
all 6581
+ 6454 1
= 6583 111
imp 6584 83
all 6585
imp 6586 83
* 6454 17
+ 6588 1
= 6589 147
imp 6590 83
all 6591
imp 6592 83
imp 107 6593
imp 6587 6594
all 6595
all 6596
spec 156 469 974
spec 6597 469 6598
spec 6582 6 6599
spec 6568 1 6600
spec 91 469 974
mp 6557 6601 6602
mp 185 6603 974
mp 6521 6553 6604
mp 6488 6515 6605
= 481 481
spec 6482 17 974
refl 481
law 6609
mp 6607 6608 6610
intro 6611
mp 6484 6606 6612
mp 6364 6479 6613
mp 6318 6358 6614
= 481 478
= 6309 1
imp 6617 6333
spec 109 481 974
spec 6618 478 6619
= 1 6300
refl 478
law 6622
subst 6621 478 471 974 6623
subst 6617 471 478 6624 974
mp 6616 6620 6625
mp 6314 6615 6626
mp 6306 6307 6627
intro 6628
mp 185 6629 2653
intro 6630
dne 6631
intro 6632
intro 6633
intro 6634
gen 6635
gen 6636
gen 6637
gen 6638
gen 6639
gen 6640
mp 491 6298 6641
intro 6642
imp 355 83
spec 209 1 974
spec 208 5 6645
mp 203 6646 1916
spec 5626 1 5627
subst 355 1 5 974 1298
mp 103 6648 6649
mp 107 974 6650
intro 6651
mp 6644 6647 6652
intro 6653
gen 6654
gen 6655
mp 468 6643 6656
intro 6657
= 643 4841
imp 6659 83
all 6660
imp 6661 83
imp 6662 83
all 6663
imp 6664 83
= 2966 3847
imp 6666 83
all 6667
imp 6668 83
imp 6669 83
all 6670
imp 6671 83
spec 6670 1 974
= 445 443
spec 6660 5 974
+ 126 3561
= 1 6676
refl 443
law 6678
subst 6677 443 445 974 6679
mp 6674 6675 6680
intro 6681
mp 6662 6673 6682
intro 6683
mp 6672 974 6684
intro 6685
gen 6686
mp 448 974 6687
intro 6688
dne 6689
mp 6665 974 6690
intro 6691
gen 6692
mp 451 974 6693
intro 6694
dne 6695
intro 6696
gen 6697
gen 6698
gen 6699
mp 465 6658 6700
intro 6701
= 444 111
imp 6703 83
all 6704
imp 6705 83
+ 111 145
= 444 6707
imp 6708 83
all 6709
imp 6710 83
= 444 145
imp 6712 83
all 6713
imp 6714 83
= 565 1177
imp 6716 83
all 6717
imp 6718 83
= 565 126
imp 6720 83
all 6721
imp 6722 83
imp 6719 6723
imp 1536 6724
= 731 18
imp 6726 83
all 6727
imp 6728 83
= 731 17
imp 6730 83
all 6731
imp 6732 83
imp 6729 6733
imp 1556 6734
all 6735
spec 424 111 974
spec 6736 17 6737
spec 6725 147 6738
= 147 147
spec 6713 5 974
refl 147
law 6742
mp 6740 6741 6743
intro 6744
mp 6715 6739 6745
= 309 426
spec 6709 1 974
= 442 1
= 1 6707
refl 426
law 6751
subst 6750 426 427 974 6752
+ 0 442
= 1 6754
= 6754 1
+ 0 5269
spec 3 5269 974
= 6754 2
* 1 126
= 444 6760
spec 66 111 974
spec 6761 1 6762
refl 427
law 6764
subst 6759 309 5269 6763 6765
subst 6756 6757 5269 6758 6766
subst 6755 427 5269 6767 6765
subst 6749 5269 427 6768 6763
subst 6749 427 426 6753 6769
mp 6747 6748 6770
intro 6771
mp 6711 6746 6772
mp 6706 974 6773
intro 6774
gen 6775
mp 430 974 6776
intro 6777
dne 6778
mp 407 974 6779
intro 6780
gen 6781
mp 433 974 6782
intro 6783
dne 6784
intro 6785
gen 6786
gen 6787
mp 441 6702 6788
intro 6789
= 309 4870
imp 6791 83
all 6792
imp 6793 83
= 444 17
imp 6795 83
all 6796
imp 6797 83
= 444 18
imp 6799 83
all 6800
imp 6801 83
imp 6802 928
imp 6798 6803
= 565 17
imp 6805 83
all 6806
imp 6807 83
= 565 18
imp 6809 83
all 6810
imp 6811 83
imp 6812 1536
imp 6808 6813
all 6814
spec 419 17 974
spec 6815 1 6816
spec 6804 5 6817
mp 415 6818 974
spec 2435 1 2436
subst 928 8 13 6820 974
mp 6794 6819 6821
intro 6822
intro 6823
gen 6824
gen 6825
gen 6826
mp 425 6790 6827
intro 6828
= 444 596
imp 6830 83
all 6831
= 565 111
imp 6833 83
all 6834
imp 6835 83
+ 5171 1
= 6837 126
imp 6838 83
all 6839
imp 6840 83
refl 17
law 6842
subst 307 17 0 974 6843
spec 86 126 974
subst 1556 0 17 6844 6845
intro 6846
= 112 0
imp 6848 83
all 6849
imp 6850 83
spec 402 17 974
+ 0 126
= 4969 6853
imp 6854 83
all 6855
imp 6856 83
+ 0 5
= 5376 6858
imp 6859 83
all 6860
imp 6861 83
= 127 0
imp 6863 83
all 6864
imp 6865 83
imp 6862 6866
+ 5033 1
= 6868 18
imp 6869 83
all 6870
imp 6871 83
imp 6872 1061
all 6873
spec 165 17 974
spec 6874 0 6875
spec 6867 111 6876
= 6837 6853
imp 6878 83
all 6879
imp 6880 83
= 4969 5171
imp 6882 83
all 6883
imp 6884 83
+ 471 126
= 4983 6886
imp 6887 83
all 6888
imp 6889 83
+ 6886 1
= 6891 5
imp 6892 83
all 6893
imp 6894 83
imp 6895 4995
imp 6890 6896
+ 0 111
spec 5010 596 5011
spec 6897 6898 6899
= 564 596
= 4968 1
imp 6902 4995
spec 109 564 974
spec 6903 596 6904
= 1 5171
spec 4730 17 4731
refl 596
law 6908
subst 6906 596 564 6907 6909
mp 6901 6905 6910
mp 6885 6900 6911
= 127 6853
imp 6913 83
all 6914
imp 6915 83
= 6891 471
imp 6917 83
all 6918
imp 6919 83
imp 1265 6895
imp 6920 6921
+ 728 471
+ 6923 1
= 6924 17
imp 6925 83
all 6926
imp 6927 83
= 6924 5
imp 6929 83
all 6930
imp 6931 83
imp 107 6932
imp 6928 6933
all 6934
spec 124 596 974
spec 6935 111 6936
spec 6922 6898 6937
mp 6841 6938 974
= 111 6898
imp 3572 1265
spec 109 111 974
spec 6941 6898 6942
= 1 6853
spec 3 111 974
refl 6898
law 6946
subst 6944 6898 111 6945 6947
mp 6940 6943 6948
mp 6916 6939 6949
mp 6881 6912 6950
mp 6857 6877 6951
mp 6851 6852 6952
mp 264 6847 6953
intro 6954
= 3567 126
imp 6956 83
all 6957
imp 6958 83
= 6837 562
imp 6960 83
all 6961
imp 6962 83
= 6891 5327
imp 6964 83
all 6965
imp 6966 83
+ 5327 1
= 6968 5
imp 6969 83
all 6970
imp 6971 83
imp 6972 6895
imp 6967 6973
spec 6935 444 6936
spec 6974 111 6975
= 596 444
= 5171 1
imp 6978 6895
spec 109 596 974
spec 6979 444 6980
= 1 562
refl 444
law 6983
subst 6982 444 596 974 6984
mp 6977 6981 6985
mp 6963 6976 6986
= 5657 126
imp 6988 83
all 6989
imp 6990 83
= 3567 3561
imp 6992 83
all 6993
imp 6994 83
= 6968 3584
imp 6996 83
all 6997
imp 6998 83
+ 3584 1
= 7000 5
imp 7001 83
all 7002
imp 7003 83
imp 7004 6972
imp 6999 7005
+ 4341 1
= 7007 17
imp 7008 83
all 7009
imp 7010 83
= 7007 5
imp 7012 83
all 7013
imp 7014 83
imp 107 7015
imp 7011 7016
all 7017
spec 124 444 974
spec 7018 442 7019
spec 7006 111 7020
= 1180 728
imp 7022 83
all 7023
imp 7024 83
= 6968 729
imp 7026 83
all 7027
imp 7028 83
imp 107 7029
imp 7025 7030
= 1204 1197
imp 7032 83
all 7033
imp 7034 83
+ 4349 1
= 7036 1542
imp 7037 83
all 7038
imp 7039 83
imp 107 7040
imp 7035 7041
all 7042
= 4694 111
imp 7044 83
all 7045
imp 7046 83
+ 4346 1
= 7048 147
imp 7049 83
all 7050
imp 7051 83
imp 107 7052
imp 7047 7053
all 7054
all 7055
spec 156 126 974
spec 7056 126 7057
spec 7043 1 7058
spec 7031 5 7059
spec 91 126 974
mp 5031 7060 7061
mp 203 7062 1916
mp 6995 7021 7063
= 442 111
= 3561 1
imp 7066 7004
spec 109 442 974
spec 7067 111 7068
mp 7065 7069 974
mp 6991 7064 7070
mp 6959 6987 7071
mp 6841 6955 7072
mp 6836 974 7073
intro 7074
= 731 126
imp 7076 83
all 7077
imp 7078 83
spec 7077 1 974
= 4841 5171
+ 1 729
= 7082 4729
= 729 126
imp 7083 7084
+ 1 4349
= 7086 13
= 4349 5
imp 7087 7088
all 7089
spec 46 565 974
spec 7090 111 7091
spec 7085 126 7092
= 730 1
+ 3561 565
+ 3584 729
= 7096 1
* 471 25
* 728 134
= 7099 1
= 7099 731
refl 7098
law 7102
subst 7101 25 5 974 7103
subst 7100 562 5171 974 7104
= 1 7099
* 728 112
+ 3584 731
= 7107 7108
* 1197 8
+ 1542 1544
= 7110 7111
all 7112
spec 74 471 974
spec 7113 17 7114
spec 7109 1 7115
subst 7106 7098 7095 7116 7103
subst 7097 7098 5171 7105 7117
= 730 7082
= 1 3584
refl 3561
law 7121
subst 7120 3561 126 974 7122
refl 4841
law 7124
subst 7119 126 3561 7123 7125
subst 7094 7095 5171 7118 7126
mp 7081 7093 7127
mp 6833 7080 7128
intro 7129
mp 7079 974 7130
intro 7131
gen 7132
mp 106 974 7133
intro 7134
dne 7135
mp 6836 974 7136
intro 7137
mp 199 7075 7138
intro 7139
dne 7140
mp 6836 974 7141
intro 7142
gen 7143
mp 6832 974 7144
intro 7145
dne 7146
mp 6798 974 7147
intro 7148
gen 7149
mp 406 974 7150
intro 7151
dne 7152
intro 7153
intro 7154
gen 7155
gen 7156
gen 7157
mp 420 6829 7158
intro 7159
spec 212 0 1950
mp 401 7161 974
mp 96 7162 5567
intro 7163
gen 7164
mp 403 7160 7165
intro 7166
spec 1635 1 974
subst 327 5 383 974 2198
= 2542 1
= 2545 1
+ 1 55
= 2548 8
spec 56 1 974
refl 7172
law 7175
subst 7173 55 1 7174 7176
+ 1 2379
= 2545 7178
refl 2419
law 7180
subst 7179 55 1 7174 7181
subst 7171 7172 383 7177 7182
spec 2420 1 2426
subst 7170 2419 383 7183 7184
= 843 64
subst 7186 353 2332 2477 2736
subst 2656 2418 383 7185 7187
subst 2656 383 5 7169 7188
mp 388 7168 7189
intro 7190
mp 1637 974 7191
intro 7192
gen 7193
mp 386 974 7194
intro 7195
dne 7196
intro 7197
mp 392 974 7198
spec 870 1 974
subst 2734 365 5 974 2736
subst 513 365 383 7188 7201
mp 384 7200 7202
intro 7203
mp 872 974 7204
intro 7205
gen 7206
mp 390 974 7207
intro 7208
dne 7209
intro 7210
mp 393 7199 7211
intro 7212
gen 7213
mp 397 7167 7214
intro 7215
= 8 51
imp 7217 83
all 7218
imp 7219 83
spec 212 51 1950
spec 351 1 974
spec 350 51 7222
mp 374 974 974
intro 7224
intro 7225
mp 376 974 7226
intro 7227
dne 7228
spec 225 51 974
mp 360 7229 7230
mp 364 974 974
intro 7232
intro 7233
mp 372 7231 7234
intro 7235
dne 7236
mp 364 7223 7237
mp 7220 7221 7238
mp 219 7239 5572
intro 7240
intro 7241
gen 7242
gen 7243
mp 382 7216 7244
intro 7245
+ 2438 1
= 7247 2434
imp 7248 83
all 7249
imp 7250 83
= 5376 18
imp 7252 83
all 7253
imp 7254 83
imp 7255 1016
all 7256
spec 165 5 974
spec 7257 1 7258
spec 163 51 7259
= 168 2434
imp 7261 83
all 7262
imp 7263 83
= 7247 167
imp 7265 83
all 7266
imp 7267 83
+ 111 51
+ 7269 1
= 7270 227
imp 7271 83
all 7272
imp 7273 83
= 7270 5
imp 7275 83
all 7276
imp 7277 83
imp 2619 7278
imp 7274 7279
+ 126 51
+ 7281 1
= 7282 17
imp 7283 83
all 7284
imp 7285 83
= 7282 5
imp 7287 83
all 7288
imp 7289 83
imp 107 7290
imp 7286 7291
all 7292
spec 124 2434 974
spec 7293 6 7294
spec 7280 2539 7295
= 2434 6
imp 2440 7278
spec 109 2434 974
spec 7298 6 7299
= 1 167
refl 6
law 7302
subst 7301 6 2333 2456 7303
subst 2440 2333 6 7304 2437
mp 7297 7300 7305
mp 7268 7296 7306
= 7 2434
imp 7308 83
all 7309
imp 7310 83
imp 185 2619
imp 6095 7312
spec 4818 192 4819
spec 7313 2539 7314
mp 172 7315 974
= 192 2539
= 6 1
imp 7318 185
spec 109 192 974
spec 7319 2539 7320
= 1 2434
spec 15 1 974
spec 14 51 7323
refl 2539
law 7325
subst 7322 2539 215 7324 7326
= 2434 1
s 1939
= 2441 192
refl 7329
law 7331
subst 7330 1939 1 1955 7332
addS 1 0
law 7334
subst 7328 7329 192 7333 7335
subst 7322 2539 192 7336 7326
subst 7318 2539 215 7324 7337
subst 7318 215 2539 7327 7338
mp 7317 7321 7339
mp 7311 7316 7340
mp 7264 7307 7341
mp 7251 7260 7342
intro 7343
gen 7344
gen 7345
mp 352 7246 7346
intro 7347
= 250 126
imp 7349 83
imp 249 7350
imp 7351 83
imp 7352 83
all 7353
imp 7354 83
imp 7355 83
all 7356
imp 7357 83
imp 219 7358
spec 262 5 974
spec 7359 1 7360
mp 219 7361 5572
imp 321 83
all 7363
imp 7364 83
imp 5752 83
all 7366
imp 7367 83
spec 7366 1 974
imp 280 5752
imp 511 5778
all 7371
imp 5872 5805
all 7373
all 7374
spec 325 111 974
spec 7375 17 7376
spec 7372 5 7377
spec 7370 1 7378
mp 254 7379 974
mp 321 7369 7380
intro 7381
mp 7368 974 7382
intro 7383
gen 7384
mp 256 974 7385
intro 7386
dne 7387
mp 7365 974 7388
intro 7389
gen 7390
mp 259 7362 7391
intro 7392
dne 7393
mp 347 974 7394
intro 7395
= 5 5
imp 190 7397
+ 59 17
= 7399 17
imp 7400 83
all 7401
imp 7402 83
imp 7403 83
imp 185 7404
imp 7405 83
imp 219 7406
imp 7407 83
imp 7398 7408
imp 7409 83
spec 345 5 974
intro 2198
mp 7398 974 7412
spec 2841 1 2842
mp 219 7414 974
mp 2839 7415 5084
intro 7416
dne 7417
intro 7418
mp 7407 7413 7419
intro 7420
mp 7410 7411 7421
intro 7422
mp 347 974 7423
intro 7424
mp 191 7396 7425
intro 7426
dne 7427
gen 7428
gen 7429
mp 349 7348 7430
intro 7431
spec 2841 17 2842
= 215 167
imp 7434 83
all 7435
imp 7436 83
imp 185 219
imp 7437 7438
spec 3069 192 3070
spec 7439 17 7440
spec 3077 1 3078
mp 96 7442 5567
mp 225 7441 7443
mp 249 974 974
intro 7445
intro 7446
mp 253 974 7447
intro 7448
dne 7449
mp 249 7444 7450
mp 270 7433 7451
mp 3773 7452 6844
intro 7453
dne 7454
intro 7455
mp 308 974 7456
mp 249 974 7450
spec 312 5 974
mp 253 974 5887
intro 7460
dne 7461
mp 251 7459 7462
intro 7463
mp 314 7458 7464
intro 7465
intro 7466
mp 318 7457 7467
intro 7468
intro 7469
gen 7470
gen 7471
gen 7472
gen 7473
mp 326 7432 7474
intro 7475
imp 5691 83
imp 511 83
all 7478
imp 7479 83
imp 3183 7480
imp 7481 83
imp 3179 7482
imp 7483 83
imp 7484 83
all 7485
imp 7486 83
spec 7485 5 974
imp 280 5862
imp 511 5766
all 7490
imp 5872 5792
all 7492
all 7493
spec 291 111 974
spec 7494 17 7495
spec 7491 5 7496
spec 7489 1 7497
mp 254 7498 974
mp 287 7488 7499
intro 7500
mp 7487 974 7501
intro 7502
gen 7503
mp 256 974 7504
intro 7505
dne 7506
mp 7477 974 7507
intro 7508
gen 7509
mp 259 7362 7510
intro 7511
dne 7512
mp 304 974 7513
intro 7514
imp 190 1942
+ 3502 1
= 7517 17
imp 7518 83
imp 332 7519
imp 7520 83
imp 7521 83
all 7522
imp 7523 83
imp 219 7524
imp 7525 83
imp 7516 7526
imp 7527 83
spec 302 0 974
mp 7516 974 1961
mp 7525 7530 7419
intro 7531
mp 7528 7529 7532
intro 7533
mp 304 974 7534
intro 7535
mp 191 7515 7536
intro 7537
dne 7538
gen 7539
gen 7540
mp 306 7476 7541
intro 7542
mp 266 974 7456
spec 281 1 974
mp 254 7545 974
intro 7546
intro 7547
mp 284 7544 7548
intro 7549
intro 7550
gen 7551
gen 7552
gen 7553
gen 7554
mp 292 7543 7555
intro 7556
spec 220 1 974
mp 219 7558 974
imp 5685 83
all 7560
imp 7561 83
imp 5697 83
all 7563
imp 7564 83
subst 327 5 192 974 2198
= 7 167
imp 7567 83
all 7568
imp 7569 83
+ 6111 5
= 7571 126
imp 7572 83
all 7573
imp 7574 83
imp 7575 83
imp 7570 7576
imp 7577 83
imp 7578 83
all 7579
spec 244 1 974
spec 243 17 7581
= 7 469
imp 7583 83
all 7584
imp 7585 83
+ 6122 1
= 7587 471
imp 7588 83
imp 7586 7589
imp 7590 83
imp 7591 83
all 7592
imp 7593 83
imp 7594 83
all 7595
imp 7596 83
= 7 472
imp 7598 83
all 7599
imp 7600 83
+ 477 1
= 7602 728
imp 7603 83
imp 7601 7604
imp 7605 83
imp 7606 83
all 7607
imp 7608 83
imp 7609 83
all 7610
imp 7611 83
spec 7610 1 974
= 168 227
imp 7614 83
all 7615
imp 7616 83
imp 7617 7573
imp 7618 83
spec 7592 5 974
mp 7617 974 974
mp 7572 7621 974
intro 7622
mp 7619 7620 7623
intro 7624
mp 7594 7613 7625
intro 7626
mp 7612 974 7627
intro 7628
gen 7629
mp 7574 974 7630
intro 7631
dne 7632
intro 7633
mp 7575 974 974
intro 7635
intro 7636
mp 7577 974 7637
intro 7638
dne 7639
mp 7575 7634 7640
intro 7641
mp 7570 974 974
intro 7643
intro 7644
mp 7577 974 7645
intro 7646
dne 7647
mp 7570 7642 7648
intro 7649
mp 7578 7650 974
mp 7597 974 7651
intro 7652
gen 7653
mp 7580 7582 7654
intro 7655
dne 7656
subst 7565 192 5 7566 7657
mp 7562 974 7658
intro 7659
gen 7660
mp 195 7559 7661
intro 7662
dne 7663
intro 7664
gen 7665
gen 7666
mp 263 7557 7667
intro 7668
= 233 167
imp 7670 83
all 7671
imp 7672 83
imp 7673 83
imp 231 7674
imp 7675 83
imp 7676 83
all 7677
imp 7678 83
imp 243 7679
all 7680
= 7571 0
imp 7682 83
all 7683
imp 7684 83
imp 7685 83
imp 7570 7686
imp 7687 83
imp 7688 83
all 7689
imp 7690 83
ind 243
+ 58 0
= 7693 0
imp 7694 83
all 7695
imp 7696 83
imp 7697 83
imp 225 7698
imp 7699 83
spec 7689 0 974
spec 225 1 974
mp 225 974 7702
* 192 0
+ 7704 0
= 7705 0
spec 7695 0 974
* 6 0
+ 7708 0
= 7709 1
mul0 192
law 7711
add0 7704
law 7713
subst 7710 7704 0 7712 7714
mp 7706 7707 7715
intro 7716
mp 7697 7703 7717
intro 7718
mp 7700 7701 7719
intro 7720
mp 7691 7692 7721
+ 480 5
= 7723 227
imp 7724 83
all 7725
imp 7726 83
imp 7727 83
imp 7586 7728
imp 7729 83
imp 7730 83
all 7731
imp 7732 83
mp 237 974 974
intro 7734
intro 7735
mp 239 974 7736
intro 7737
dne 7738
* 472 1
+ 7740 5
= 7741 469
imp 7742 83
all 7743
imp 7744 83
imp 7745 83
imp 7601 7746
imp 7747 83
imp 7748 83
all 7749
imp 7750 83
= 6 227
imp 7752 83
s 167
+ 7754 1
= 7755 469
imp 7756 83
all 7757
imp 7758 83
+ 480 167
= 7760 227
imp 7761 83
all 7762
imp 7763 83
imp 7764 83
imp 7759 7765
imp 7766 83
spec 7749 6 974
= 168 469
imp 7769 83
all 7770
imp 7771 83
imp 2433 83
s 227
+ 7774 1
= 7775 5
imp 7776 83
all 7777
imp 7778 83
imp 7773 7779
imp 2619 7780
spec 209 6 974
spec 7781 227 7782
mp 7772 7783 974
mp 7753 7784 974
mp 7759 974 7785
+ 232 6
= 7787 167
spec 7762 1 974
+ 477 167
= 7790 1
s 233
+ 477 17
s 7793
= 7794 192
refl 7792
law 7796
subst 7795 233 17 974 7797
addS 232 5
law 7799
subst 7791 7792 167 7798 7800
mp 7788 7789 7801
intro 7802
mp 7764 7786 7803
intro 7804
mp 7767 7768 7805
intro 7806
mp 7751 974 7807
intro 7808
+ 480 0
= 7810 227
imp 7811 83
all 7812
imp 7813 83
imp 7814 83
imp 3060 7815
imp 7816 83
spec 7749 0 974
spec 225 111 974
mp 3060 974 7819
* 227 192
+ 7821 0
= 7822 167
spec 7812 192 974
+ 6538 0
= 7825 1
+ 232 227
= 6381 1
+ 64 1
+ 64 167
= 7829 7830
= 1 469
subst 7301 6 227 974 7303
refl 227
law 7834
subst 7832 227 6 7833 7835
+ 58 6
refl 7837
law 7838
subst 7831 6 227 7836 7839
subst 7828 7787 167 7801 7840
mulS 227 1
law 7842
add0 7821
law 7844
subst 7826 7821 7827 7843 7845
subst 7826 7827 167 7841 7846
mp 7823 7824 7847
intro 7848
mp 7814 7820 7849
intro 7850
mp 7817 7818 7851
intro 7852
mp 7751 974 7853
intro 7854
mp 7753 7809 7855
intro 7856
dne 7857
mp 7751 974 7858
intro 7859
gen 7860
mp 236 7739 7861
intro 7862
dne 7863
intro 7864
mp 231 974 974
intro 7866
intro 7867
mp 239 974 7868
intro 7869
dne 7870
mp 231 7865 7871
mp 7733 974 7872
intro 7873
gen 7874
mp 242 974 7875
intro 7876
dne 7877
intro 7878
gen 7879
mp 7681 7722 7880
gen 7881
mp 245 7669 7882
intro 7883
gen 7443
mp 226 7884 7885
intro 7886
spec 197 1 974
mp 191 7888 7417
intro 7889
gen 7890
mp 221 7887 7891
intro 7892
spec 4818 1 4819
spec 4872 5 7894
imp 514 2619
imp 120 7896
spec 209 5 974
spec 7897 1 7898
mp 107 7899 974
mp 186 7900 974
mp 185 7895 7901
mp 203 7902 974
mp 4897 4898 7903
intro 7904
dne 7905
intro 7906
intro 7907
gen 7908
gen 7909
mp 214 7893 7910
intro 7911
mp 191 7888 974
= 470 111
imp 7914 83
all 7915
imp 7916 83
spec 7915 1 974
+ 469 5
= 7919 1
= 1 132
refl 134
law 7922
subst 7921 134 17 974 7923
subst 307 17 134 7924 6843
= 7919 127
+ 51 1247
+ 111 192
+ 126 6
= 1 7929
= 7929 1
+ 111 215
+ 126 2333
= 7933 1
+ 51 112
+ 51 1177
= 7936 215
spec 4730 1 4731
refl 7935
law 7939
subst 7937 112 1247 7938 7940
+ 126 215
+ 51 127
= 7942 7943
+ 471 8
+ 5 1057
= 7945 7946
all 7947
spec 34 111 974
spec 7948 51 7949
spec 7944 1 7950
subst 7934 7935 7927 7941 7951
= 7929 127
refl 7928
law 7954
subst 7953 192 215 7338 7955
subst 7931 7932 7927 7952 7956
subst 7930 7928 7927 7957 7955
+ 51 111
+ 7959 1
+ 51 126
+ 7961 5
= 7962 1
+ 7961 1
= 7964 7943
spec 2364 111 2365
spec 7965 1 7966
subst 7963 7935 7927 7941 7967
= 7919 13
= 469 1
spec 4730 51 4731
= 1 7281
= 7281 1
s 4233
s 5212
= 7975 192
refl 7974
law 7977
subst 7976 4233 111 4235 7978
addS 111 0
law 7980
subst 7973 7974 227 7979 7981
refl 7269
law 7983
subst 7972 7269 227 7982 7984
subst 7970 7269 7959 7971 7985
refl 492
law 7987
subst 7969 227 7959 7986 7988
subst 7920 7960 7927 7968 7989
subst 7920 7927 7928 7958 7990
subst 7926 192 5 7566 7991
subst 7920 134 17 7925 7992
mp 2925 7918 7993
intro 7994
mp 7917 974 7995
intro 7996
gen 7997
mp 195 7913 7998
intro 7999
dne 8000
mp 2928 974 8001
intro 8002
= 111 112
subst 8004 0 1 5084 5090
subst 5076 25 5 974 8005
mp 37 974 8006
intro 8007
dne 8008
mp 2928 974 8009
intro 8010
mp 191 8003 8011
intro 8012
dne 8013
mp 2928 974 8014
intro 8015
gen 8016
mp 106 974 8017
intro 8018
dne 8019
intro 8020
intro 8021
gen 8022
gen 8023
mp 210 7912 8024
intro 8025
imp 185 83
= 8 167
imp 8028 83
all 8029
imp 8030 83
imp 8027 8031
all 8032
imp 205 8033
all 8034
imp 96 83
imp 8036 401
all 8037
ind 205
mp 96 974 5567
intro 8040
dne 8041
intro 8042
gen 8043
mp 8038 8039 8044
= 25 227
imp 8046 83
all 8047
imp 8048 83
= 8 469
imp 8050 83
all 8051
imp 8052 83
spec 174 1 974
spec 173 17 8054
imp 4809 83
imp 8056 1051
spec 8057 1 974
imp 4809 6063
spec 174 17 974
spec 8059 1 8060
mp 120 8061 974
subst 3064 192 5 7566 8062
mp 2928 974 8063
intro 8064
mp 1909 8058 8065
mp 1912 8055 8066
subst 8053 192 5 7566 8067
mp 8049 974 8068
intro 8069
gen 8070
mp 195 7913 8071
intro 8072
dne 8073
mp 8031 974 8074
intro 8075
= 8 227
imp 8077 83
all 8078
imp 8079 83
spec 96 6 974
subst 8080 0 1 5084 8081
mp 8031 974 8082
intro 8083
mp 191 8076 8084
intro 8085
dne 8086
intro 8087
gen 8088
intro 8089
gen 8090
mp 8035 8045 8091
mp 206 8026 8092
intro 8093
= 192 0
imp 8095 83
= 6 192
imp 8097 83
all 8098
imp 8099 83
imp 8096 8100
imp 197 8101
all 8102
imp 1942 83
= 0 192
imp 8105 83
all 8106
imp 8107 83
imp 8104 8108
ind 197
mp 1942 974 1960
intro 8111
dne 8112
intro 8113
mp 8109 8110 8114
= 192 192
spec 8098 1 974
refl 192
law 8118
mp 8116 8117 8119
intro 8120
intro 8121
intro 8122
gen 8123
mp 8103 8115 8124
mp 198 8094 8125
intro 8126
mp 185 7895 974
spec 109 1 974
spec 108 5 8129
mp 355 8130 4204
mp 203 8128 8131
mp 4897 4898 8132
intro 8133
intro 8134
gen 8135
gen 8136
mp 189 8127 8137
intro 8138
nz 1
law 8140
+ 5 192
= 8142 1948
+ 1 6
= 8144 1939
= 6 0
imp 8145 8146
+ 1 167
= 8148 13
= 167 5
imp 8149 8150
all 8151
spec 46 192 974
spec 8152 0 8153
spec 8147 5 8154
+ 17 6
= 8156 1
+ 167 5
= 8158 1
subst 8159 5 1948 5183 974
+ 51 13
= 1 8158
+ 2335 5
= 8163 1
+ 51 18
= 8165 215
refl 2362
law 8167
subst 8166 8 13 6820 8168
spec 2360 1 2366
subst 8164 2362 8161 8169 8170
= 8158 13
refl 7
law 8173
subst 8172 6 2333 2456 8174
subst 8159 2361 8161 8171 8175
subst 8162 7 8161 8176 8174
+ 5 215
+ 17 2333
= 8179 1
spec 2348 1 2354
subst 8180 2362 8161 8169 8181
= 8156 25
refl 8142
law 8184
subst 8183 192 215 7338 8185
subst 8157 8178 8161 8182 8186
subst 8157 8161 7 8177 8187
subst 8157 7 1948 8160 8188
mp 8143 8155 8189
mp 8095 8141 8190
mp 83 974 8191
intro 8192
gen 8193
mp 178 974 8194
intro 8195
dne 8196
intro 8197
gen 8198
mp 181 8139 8199
intro 8200
spec 6093 1 974
+ 227 5
= 8203 192
subst 327 5 25 1580 2198
= 8203 1
+ 51 42
s 25
s 134
= 1 8209
= 8209 1
+ 42 51
+ 623 51
= 8213 1
+ 1 2335
= 8178 2362
spec 34 1 974
spec 33 51 8217
spec 8216 17 8218
+ 1 2438
+ 5 7269
= 8221 8
spec 4438 51 4439
refl 8220
law 8224
subst 8222 2438 2335 8223 8225
= 4899 2350
spec 23 1 974
spec 22 17 8228
spec 8227 51 8229
subst 8214 8220 8215 8226 8230
subst 8214 8215 8207 8219 8231
s 42
= 1 8213
+ 42 0
s 8235
+ 623 0
s 8237
= 8238 192
add0 42
law 8240
refl 8236
law 8242
subst 8239 8235 42 8241 8243
addS 42 0
law 8245
subst 8214 8236 8233 8244 8246
refl 8212
law 8248
subst 8234 8212 8233 8247 8249
= 8209 192
refl 8208
law 8252
subst 8251 25 42 4440 8253
subst 8211 8233 8212 8250 8254
subst 8211 8212 8207 8232 8255
subst 8210 8208 8207 8256 8253
+ 7959 5
= 8258 1
+ 51 134
= 8260 215
refl 2347
law 8262
subst 8261 25 42 4440 8263
= 7960 7935
spec 2364 17 2365
spec 8265 1 8266
subst 8259 2347 8207 8264 8267
= 8203 13
= 227 1
= 1 7269
= 7269 1
= 7974 192
refl 2443
law 8274
subst 8273 2442 17 4224 8275
addS 17 0
law 8277
subst 8272 2443 167 8276 8278
refl 2438
law 8280
subst 8271 2438 167 8279 8281
subst 8270 2438 2335 8223 8282
refl 168
law 8284
subst 8269 167 2335 8283 8285
subst 8206 2359 8207 8268 8286
subst 8206 8207 8208 8257 8287
subst 8204 25 5 8205 8288
mp 169 8202 8289
intro 8290
mp 6095 974 8291
intro 8292
gen 8293
mp 106 974 8294
intro 8295
dne 8296
intro 8297
gen 8298
gen 8299
mp 175 8201 8300
intro 8301
spec 129 1 974
+ 112 5
= 8304 18
= 5376 112
= 1177 111
imp 8306 8307
= 5032 8
= 1524 5
imp 8309 8310
all 8311
spec 40 112 974
spec 8312 17 8313
spec 8308 5 8314
+ 1177 17
= 8316 1
+ 1 623
+ 132 5
= 1 8319
= 8319 1
+ 561 5
= 8322 1
+ 5 1247
spec 2352 1 2353
spec 32 111 8325
+ 17 1177
= 8327 25
refl 2350
law 8329
subst 8328 112 1247 7938 8330
+ 17 127
= 4908 8332
spec 2505 111 2506
spec 8333 1 8334
subst 8323 2350 8324 8331 8335
subst 8323 8324 8318 8326 8336
= 8319 13
refl 158
law 8339
subst 8338 134 623 4732 8340
subst 8321 4899 8318 8337 8341
subst 8320 158 8318 8342 8340
+ 1247 5
+ 4783 17
= 8345 1
+ 1 134
+ 5 132
= 8348 8
refl 8347
law 8350
subst 8349 134 623 4732 8351
+ 4783 1
= 8353 5359
spec 22 111 8228
spec 8354 5 8355
subst 8346 8347 8318 8352 8356
= 8316 42
refl 8304
law 8359
subst 8358 112 1247 7938 8360
subst 8317 8344 8318 8357 8361
subst 8317 8318 158 8343 8362
subst 8317 158 18 974 8363
mp 8305 8315 8364
mp 113 8303 8365
intro 8366
mp 131 974 8367
intro 8368
gen 8369
mp 161 974 8370
intro 8371
dne 8372
intro 8373
gen 8374
gen 8375
gen 8376
mp 166 8302 8377
intro 8378
* 471 111
+ 8380 1
= 8381 145
imp 8382 83
all 8383
imp 8384 83
* 728 126
+ 8386 1
= 8387 8380
imp 8388 83
all 8389
imp 8390 83
* 5 111
+ 8392 444
+ 8380 8393
= 8394 145
spec 8389 8393 974
* 17 126
+ 8397 64
+ 8386 8398
= 8399 5269
= 1 5045
refl 5033
law 8402
subst 8401 5033 126 974 8403
subst 2150 126 5033 8404 6219
* 5045 5
+ 8397 8406
+ 8386 8407
* 5045 1
= 8408 8409
= 1 1177
refl 112
law 8412
subst 8411 112 17 974 8413
subst 307 17 112 8414 6843
= 8408 1
* 111 471
+ 8392 8417
+ 5343 8418
+ 64 8419
* 5033 112
* 5045 1177
= 1 8422
= 8422 1
* 4790 1247
+ 17 728
* 8426 4783
= 8427 1
+ 64 8392
+ 5343 8417
+ 8429 8430
* 5 17
+ 8432 8397
* 126 728
+ 5349 8434
+ 8433 8435
= 8436 1
+ 8392 8430
+ 64 8438
+ 8397 8435
+ 8432 8440
+ 8432 1
= 8441 8442
+ 8397 5354
+ 8397 1
+ 5349 8445
= 8444 8446
+ 8417 8
+ 8417 1
+ 5 8449
= 8448 8450
all 8451
spec 34 8392 974
spec 8452 5343 8453
spec 8447 8417 8454
refl 8439
law 8456
subst 8443 8438 8419 8455 8457
+ 8433 1
+ 8432 8445
= 8459 8460
* 17 111
+ 8462 5
+ 8463 1
+ 8462 8
= 8464 8465
all 8466
spec 23 64 974
spec 8467 8392 8468
spec 8461 8430 8469
subst 8437 8439 8420 8458 8470
* 5 1247
* 471 1247
+ 8472 8473
* 17 4783
* 728 4783
+ 8475 8476
= 8477 1
+ 8429 8473
+ 8433 8476
= 8480 8459
= 8476 1
+ 565 8380
+ 729 8386
= 8484 1
+ 5343 8380
+ 5349 8386
= 8487 5354
spec 5386 111 5387
refl 8486
law 8490
subst 8488 8380 8417 8489 8491
+ 1 8386
= 8484 8493
refl 8483
law 8495
subst 8494 565 5343 5388 8496
subst 8485 8486 8430 8492 8497
* 728 8
+ 729 731
= 8499 8500
spec 7113 1 7114
spec 8501 111 8502
subst 8482 8483 8430 8498 8503
refl 8479
law 8505
subst 8481 8473 8430 8504 8506
+ 1 8476
= 8477 8508
= 8475 1
+ 59 8392
+ 69 8397
+ 1 8397
= 8512 8513
= 70 2561
spec 66 5 974
spec 8515 1 8516
refl 8511
law 8518
subst 8514 59 64 8517 8519
* 111 8
+ 147 309
= 8521 8522
all 8523
spec 74 5 974
spec 8524 1 8525
spec 72 111 8526
subst 8510 8511 8429 8520 8527
refl 8474
law 8529
subst 8509 8472 8429 8528 8530
subst 8478 8479 8431 8507 8531
* 8426 1
+ 70 731
= 8533 8534
* 134 1
+ 309 59
= 8536 8537
all 8538
spec 80 5 974
spec 8539 471 8540
spec 8535 1247 8541
subst 8428 8474 8431 8532 8542
subst 8428 8431 8420 8471 8543
* 4790 112
* 8426 1177
= 8546 8533
refl 8545
law 8548
subst 8547 112 1247 7938 8549
* 1 1177
= 8422 8551
spec 4510 5 4511
refl 8421
law 8554
subst 8552 5033 4790 8553 8555
subst 8424 8545 8425 8550 8556
subst 8424 8425 8420 8544 8557
subst 8423 8421 8420 8558 8555
+ 5343 8392
+ 64 8560
+ 8417 8561
+ 5349 8397
+ 8432 8563
+ 8434 8564
= 8565 1
+ 8417 8560
+ 64 8567
+ 8434 8563
+ 8432 8569
= 8570 8442
= 8569 1
+ 8417 8392
+ 5343 8573
+ 8434 8397
+ 5349 8575
= 8576 5354
+ 8434 1
+ 1 8434
= 8578 8579
spec 15 8417 974
spec 8580 8392 8581
refl 8574
law 8583
subst 8577 8573 8418 8582 8584
+ 8434 5354
+ 5349 8578
= 8586 8587
* 471 1197
+ 8589 8
+ 8589 1
+ 5 8591
= 8590 8592
all 8593
spec 34 8417 974
spec 8594 5343 8595
spec 8588 8392 8596
subst 8572 8574 8419 8585 8597
refl 8568
law 8599
subst 8571 8567 8419 8598 8600
+ 8434 8442
+ 8432 8578
= 8602 8603
spec 8594 64 8595
spec 8604 8560 8605
subst 8566 8568 8420 8601 8606
* 5033 1
+ 8392 8608
+ 8417 8609
+ 8434 8407
= 8611 8578
= 8407 1
+ 64 5343
+ 8392 8614
+ 8432 5349
+ 8397 8616
= 8617 1
+ 8392 5343
+ 64 8619
+ 8397 5349
+ 8432 8621
= 8622 8442
= 8445 8513
spec 15 8392 974
spec 8624 5343 8625
refl 8620
law 8627
subst 8623 8619 8560 8626 8628
+ 8397 8442
= 8630 8460
spec 8452 64 8453
spec 8631 5343 8632
subst 8618 8620 8561 8629 8633
= 8407 8445
= 8406 1
* 4790 1
* 8426 5
= 8638 1
+ 59 565
+ 69 729
= 8641 1
+ 64 565
+ 8432 729
= 8644 8442
refl 8643
law 8646
subst 8645 565 5343 5388 8647
= 8641 7082
refl 8640
law 8650
subst 8649 59 64 8517 8651
subst 8642 8643 8614 8648 8652
spec 8535 1 8541
subst 8639 8640 8614 8653 8654
= 8406 64
refl 8608
law 8657
subst 8656 5033 4790 8553 8658
subst 8636 8637 8614 8655 8659
refl 8609
law 8661
subst 8635 8608 8614 8660 8662
subst 8613 8615 8561 8634 8663
refl 8610
law 8665
subst 8612 8609 8561 8664 8666
+ 1 8407
= 8408 8668
+ 8380 8609
refl 8670
law 8671
subst 8669 8380 8417 8489 8672
subst 8416 8610 8562 8667 8673
subst 8416 8562 8420 8607 8674
subst 8416 8420 8421 8559 8675
subst 8410 112 17 8415 8676
subst 8400 5033 126 8405 8677
mp 8395 8396 8678
intro 8679
mp 8391 974 8680
intro 8681
gen 8682
mp 115 974 8683
intro 8684
dne 8685
mp 8385 974 8686
intro 8687
gen 8688
mp 130 974 8689
intro 8690
dne 8691
intro 8692
intro 8693
gen 8694
gen 8695
gen 8696
gen 8697
mp 157 8379 8698
intro 8699
+ 471 111
+ 8701 1
= 8702 132
imp 8703 83
all 8704
imp 8705 83
+ 728 126
+ 8707 1
= 8708 8701
imp 8709 83
all 8710
imp 8711 83
+ 8701 8
= 8713 132
spec 8710 8 974
+ 8707 18
= 8716 1247
= 8716 5046
= 8716 1
+ 5 5307
+ 1 8720
+ 5033 112
+ 5045 1177
= 1 8723
= 8723 1
+ 4790 1247
+ 8426 4783
= 8727 1
+ 1 5307
+ 5 8729
spec 32 5307 8325
+ 471 1247
+ 5 8732
+ 728 4783
+ 17 8734
= 8735 25
= 8734 1
+ 1 8701
+ 5 8707
= 8739 8
spec 4510 111 4511
refl 8738
law 8742
subst 8740 8701 5307 8741 8743
+ 1197 8
+ 5 1204
= 8745 8746
all 8747
spec 34 471 974
spec 8748 1 8749
spec 4395 111 8750
subst 8737 8738 8729 8744 8751
refl 8733
law 8753
subst 8736 8732 8729 8752 8754
+ 8426 1
+ 17 1180
= 8756 8757
spec 2505 471 2506
spec 8758 1247 8759
subst 8728 8733 8730 8755 8760
subst 8728 8730 8721 8731 8761
+ 4790 112
+ 8426 1177
= 8764 8756
refl 8763
law 8766
subst 8765 112 1247 7938 8767
+ 1 1177
= 8723 8769
refl 8722
law 8771
subst 8770 5033 4790 8553 8772
subst 8725 8763 8726 8768 8773
subst 8725 8726 8721 8762 8774
subst 8724 8722 8721 8775 8772
+ 5307 13
+ 5317 4870
= 8778 1
+ 1 4790
+ 111 8780
+ 5 8426
+ 126 8782
= 8783 1
+ 111 4790
+ 1 8785
+ 126 8426
+ 5 8787
= 8788 8
+ 126 25
= 8790 8332
spec 7948 5 7949
spec 8791 471 8792
refl 8786
law 8794
subst 8789 8785 8720 8793 8795
spec 7948 1 7949
spec 5360 4790 8797
subst 8784 8786 8721 8796 8798
+ 471 13
+ 111 8800
+ 728 4870
+ 126 8802
= 8803 127
= 8802 1
+ 1 5033
+ 5 5045
= 8807 8
refl 8806
law 8809
subst 8808 5033 4790 8553 8810
spec 4395 5 8750
subst 8805 8806 8780 8811 8812
refl 8801
law 8814
subst 8804 8800 8780 8813 8815
+ 5317 1
+ 126 1180
= 8817 8818
= 6868 7945
all 8820
spec 23 111 974
spec 8821 471 8822
spec 8819 13 8823
subst 8779 8801 8781 8816 8824
subst 8779 8781 8721 8799 8825
+ 5307 8
+ 5317 18
= 8828 8817
refl 8827
law 8830
subst 8829 8 13 6820 8831
+ 1 18
= 8716 8833
refl 8713
law 8835
subst 8834 8701 5307 8741 8836
subst 8719 8827 8777 8832 8837
subst 8719 8777 8721 8826 8838
subst 8719 8721 8722 8776 8839
subst 8718 112 17 8415 8840
subst 8717 5033 126 8405 8841
mp 8714 8715 8842
intro 8843
mp 8712 974 8844
intro 8845
gen 8846
mp 115 974 8847
intro 8848
dne 8849
mp 8706 974 8850
intro 8851
gen 8852
mp 130 974 8853
intro 8854
dne 8855
intro 8856
intro 8857
gen 8858
gen 8859
gen 8860
gen 8861
mp 144 8700 8862
intro 8863
= 5358 17
spec 5654 8 974
+ 471 18
= 8867 1
= 8867 13
= 1 1524
refl 1177
law 8871
subst 8870 1177 111 974 8872
refl 111
law 8874
subst 1765 111 1177 8873 8875
+ 1 4783
+ 1524 5
= 1 8878
= 8878 1
+ 4920 5
= 8881 1
+ 5 4729
spec 32 126 8325
+ 17 5033
= 8885 25
spec 4384 1 4385
refl 5359
law 8888
subst 8886 127 4729 8887 8889
+ 17 1057
= 4921 8891
spec 2505 126 2506
spec 8892 1 8893
subst 8882 5359 8883 8890 8894
subst 8882 8883 8877 8884 8895
= 8878 13
spec 4384 5 4385
refl 5376
law 8899
subst 8897 1177 4783 8898 8900
subst 8880 8353 8877 8896 8901
subst 8879 5376 8877 8902 8900
+ 126 13
+ 471 4870
= 8905 1
+ 5 1524
= 8907 8
refl 8769
law 8909
subst 8908 1177 4783 8898 8910
spec 4396 1 4397
spec 7947 5 8912
subst 8906 8769 8877 8911 8913
= 8867 1057
refl 5358
law 8916
subst 8915 8 13 6820 8917
subst 8868 8904 8877 8914 8918
subst 8868 8877 5376 8903 8919
subst 8869 1177 111 8876 8920
subst 8868 112 17 8415 8921
mp 8865 8866 8922
intro 8923
mp 5656 974 8924
intro 8925
gen 8926
mp 115 974 8927
intro 8928
dne 8929
mp 1016 974 8930
intro 8931
gen 8932
mp 115 974 8933
intro 8934
dne 8935
intro 8936
intro 8937
gen 8938
gen 8939
gen 8940
mp 125 8864 8941
intro 8942
spec 105 0 974
= 2442 1
subst 8945 5 1 974 2446
mp 1949 8944 8946
intro 8947
intro 8948
gen 8949
gen 8950
mp 110 8943 8951
intro 8952
= 2539 192
spec 99 51 974
= 1 6
subst 8956 192 215 7338 8119
subst 7328 215 192 8957 7324
mp 8954 8955 8958
intro 8959
gen 8960
mp 102 8953 8961
intro 8962
spec 94 1 974
mp 3 8964 5895
intro 8965
gen 8966
mp 97 8963 8967
intro 8968
= 1939 1
spec 89 0 974
mp 8970 8971 1955
intro 8972
gen 8973
mp 92 8969 8974
intro 8975
* 1 0
= 8977 0
spec 84 0 974
mul0 1
law 8980
mp 8978 8979 8981
intro 8982
gen 8983
mp 87 8976 8984
intro 8985
* 596 5
= 8987 1
* 1 18
* 5 596
= 8990 1
+ 2561 64
+ 8392 8432
= 8993 1
+ 70 64
+ 147 8432
= 8996 5534
spec 66 1 974
spec 65 5 8998
refl 8995
law 9000
subst 8997 64 59 8999 9001
+ 1 8432
= 8993 9003
spec 65 17 8998
refl 8992
law 9006
subst 9004 2561 70 9005 9007
subst 8994 8995 77 9002 9008
* 5 112
+ 8392 59
= 9010 9011
spec 74 1 974
spec 73 17 9013
spec 9012 5 9014
subst 8991 8992 77 9009 9015
* 596 1
* 1 596
= 9017 9018
spec 66 18 974
spec 9019 1 9020
subst 8988 8989 77 9016 9021
gen 9022
gen 9023
gen 9024
mp 81 8986 9025
intro 9026
* 17 8142
* 17 192
+ 69 9029
= 9028 9030
imp 72 9031
all 9032
* 5 1939
+ 59 3502
= 9034 9035
ind 72
* 17 1948
= 9038 1
= 69 1
+ 59 0
+ 69 0
= 9042 250
= 1 3506
refl 3502
law 9045
subst 9044 3502 0 3514 9046
refl 9041
law 9048
subst 9043 0 3502 9047 9049
= 1 9042
add0 59
law 9052
subst 9051 9041 59 9053 9049
subst 9040 9041 9035 9050 9054
= 9038 70
refl 9034
law 9057
subst 9056 1939 1 1955 9058
subst 9039 59 9035 9055 9059
mp 9036 9037 9060
* 111 8156
= 9062 1
* 17 9
s 18
* 111 9065
= 9066 1
+ 68 17
* 111 18
+ 9069 111
= 9070 1
+ 71 17
+ 275 147
+ 9073 111
= 9074 1
+ 70 17
+ 69 9076
+ 147 111
+ 275 9078
= 9079 276
* 111 6
= 1 9081
mulS 17 1
law 9083
refl 9029
law 9085
subst 9082 9029 9076 9084 9086
refl 9077
law 9088
subst 9080 9076 9029 9087 9089
+ 9073 1
+ 275 5534
= 9091 9092
+ 5941 1
+ 497 8
= 9094 9095
all 9096
spec 23 69 974
spec 9097 70 9098
spec 9093 17 9099
subst 9075 9077 9030 9090 9100
= 9070 1247
refl 9068
law 9103
subst 9102 68 71 974 9104
subst 9071 9072 9030 9101 9105
mulS 17 8
law 9107
subst 9067 9068 9030 9106 9108
= 9062 309
addS 5 1
law 9111
refl 9028
law 9113
subst 9110 8142 9 9112 9114
subst 9063 9064 9030 9109 9115
intro 9116
gen 9117
mp 9033 9061 9118
gen 9119
gen 9120
mp 75 9027 9121
intro 9122
* 5 192
* 192 5
= 9124 9125
imp 65 9126
all 9127
= 8977 48
ind 65
= 3502 1
= 1 675
refl 48
law 9133
subst 9132 48 0 4226 9134
subst 9131 0 48 9135 8981
mp 9129 9130 9136
* 17 6
= 9138 1
+ 59 5
+ 69 17
= 9141 1
+ 64 5
* 6 17
= 1 9144
spec 62 1 974
spec 61 5 9146
refl 9125
law 9148
subst 9145 9125 9143 9147 9149
= 9141 42
refl 9140
law 9152
subst 9151 59 64 974 9153
subst 9142 9143 9125 9150 9154
mulS 5 1
law 9156
subst 9139 9140 9125 9155 9157
intro 9158
gen 9159
mp 9128 9137 9160
gen 9161
mp 67 9123 9162
intro 9163
* 6 192
+ 9124 192
= 9165 9166
imp 61 9167
all 9168
+ 8977 0
= 7704 9170
ind 61
= 7708 1
= 1 3503
add0 8977
law 9175
refl 9170
law 9177
subst 9174 9170 8977 9176 9178
= 1 3502
refl 8977
law 9181
subst 9180 8977 0 8981 9182
subst 2839 8977 9170 9179 9183
subst 9173 0 9170 9184 7712
mp 9171 9172 9185
* 167 6
= 9187 1
+ 6108 167
= 9189 1
+ 60 6
+ 69 5
+ 9192 167
= 9193 1
+ 60 5
s 9195
+ 9192 17
s 9197
= 9198 1
+ 9140 1
s 9200
+ 9141 5
s 9202
= 9203 1
+ 9140 192
+ 9141 6
= 9206 8144
= 1 9138
refl 9124
law 9209
subst 9208 9124 9140 9157 9210
refl 9205
law 9212
subst 9207 9140 9124 9211 9213
= 1 9206
addS 9140 1
law 9216
subst 9215 9205 9201 9217 9213
subst 9204 9205 9166 9214 9218
= 9198 192
+ 9192 1
+ 250 5
= 9221 9222
+ 5893 1
+ 276 5
= 9224 9225
all 9226
spec 29 59 974
spec 9227 1 9228
spec 9223 5 9229
refl 9196
law 9231
subst 9220 9195 9200 9230 9232
subst 9199 9201 9166 9219 9233
addS 60 5
law 9235
subst 9194 9196 9166 9234 9236
= 9189 8148
subst 9238 58 60 974 7839
subst 9190 9191 9166 9237 9239
mulS 6 1
law 9241
subst 9188 7837 9166 9240 9242
intro 9243
gen 9244
mp 9169 9186 9245
gen 9246
mp 63 9164 9247
intro 9248
* 51 192
= 9250 192
imp 56 9251
all 9252
* 51 0
= 9254 0
ind 56
mul0 51
law 9257
mp 9255 9256 9258
* 51 6
= 9260 1
+ 55 51
+ 2379 51
= 9263 1
+ 55 0
s 9265
+ 2379 0
s 9267
= 9268 1
s 55
s 2379
= 9271 192
refl 9270
law 9273
subst 9272 55 1 974 9274
= 9268 192
add0 55
law 9277
refl 9266
law 9279
subst 9276 9265 55 9278 9280
subst 9269 9270 192 9275 9281
addS 55 0
law 9283
subst 9264 9266 192 9282 9284
mulS 51 1
law 9286
subst 9261 9262 192 9285 9287
intro 9288
gen 9289
mp 9253 9259 9290
mp 57 9249 9291
intro 9292
= 5622 1
+ 8977 1
+ 3502 5
= 9296 1
= 9296 13
refl 9295
law 9299
subst 9298 8977 0 8981 9300
subst 9297 2 1 5895 9301
mulS 1 0
law 9303
subst 9294 9295 1 9302 9304
gen 9305
mp 54 9293 9306
intro 9307
* 0 192
= 9309 0
imp 49 9310
all 9311
* 0 0
= 9313 0
ind 49
mul0 0
law 9316
mp 9314 9315 9317
* 0 6
= 9319 1
+ 48 0
+ 675 0
= 9322 1
add0 48
law 9324
subst 9323 48 0 974 9325
mulS 0 1
law 9327
subst 9320 9321 0 9326 9328
intro 9329
gen 9330
mp 9312 9318 9331
mp 50 9308 9332
intro 9333
= 112 25
imp 9335 3542
= 127 8
imp 9337 3621
all 9338
spec 40 17 974
spec 9339 5 9340
spec 9336 1 9341
= 623 1
spec 14 5 7323
subst 9343 13 8 9344 974
subst 5069 42 8 9345 4440
mp 36 9342 9346
intro 9347
gen 9348
gen 9349
gen 9350
mp 47 9334 9351
intro 9352
+ 17 192
= 9354 8142
imp 9355 37
imp 38 9356
all 9357
= 1948 1939
imp 9359 103
ind 38
subst 8945 1939 1 1955 974
subst 513 1948 1 9362 5183
intro 9363
mp 9360 9361 9364
= 8208 9
inj 25 8
law 9367
+ 111 6
= 9369 1
subst 9370 8142 9 9112 974
= 1 9369
addS 17 1
law 9373
refl 9354
law 9375
subst 9372 9354 8208 9374 9376
subst 8211 9354 9 9371 9377
mp 9366 9368 9378
mp 36 974 9379
intro 9380
intro 9381
gen 9382
mp 9358 9365 9383
gen 9384
gen 9385
mp 41 9353 9386
intro 9387
+ 111 18
= 9389 1
+ 596 5
= 9391 1
+ 4870 1
+ 17 112
= 613 9394
spec 2505 17 2506
spec 9395 1 9396
= 9391 13
refl 19
law 9399
subst 9398 18 4870 4880 9400
subst 9392 9393 31 9397 9401
= 1 9391
+ 596 1
+ 111 25
= 9404 9405
spec 5378 5 5379
spec 9406 1 9407
subst 9403 19 20 9408 9400
subst 9390 19 31 9402 9409
gen 9410
gen 9411
gen 9412
mp 35 9388 9413
intro 9414
+ 17 13
+ 134 17
= 1 9417
spec 5378 1 5379
spec 2504 5 9419
refl 26
law 9421
subst 9418 26 9416 9420 9422
= 9389 112
refl 20
law 9425
subst 9424 8 13 6820 9426
subst 9390 9416 26 9423 9427
subst 9392 20 26 9428 9408
gen 9429
gen 9430
gen 9431
mp 30 9415 9432
intro 9433
+ 18 192
+ 17 8142
= 9435 9436
imp 21 9437
all 9438
+ 8 0
+ 5 1939
= 9440 9441
ind 21
+ 18 0
= 9444 1
= 1 1948
refl 1939
law 9447
subst 9446 1939 1 1955 9448
subst 1246 1 1939 9449 5185
add0 8
law 9451
subst 9445 8 9441 9450 9452
mp 9442 9443 9453
+ 596 6
= 9455 1
s 19
s 9391
= 9458 1
s 20
s 9389
= 9461 1
+ 17 9
+ 111 9065
= 9464 112
= 1 8156
subst 9466 8142 9 9112 8185
refl 9463
law 9468
subst 9465 9 8142 9467 9469
= 1 9464
addS 17 8
law 9472
subst 9471 9463 9460 9473 9469
subst 9462 9463 9436 9470 9474
= 9458 192
refl 9457
law 9477
subst 9476 19 20 974 9478
subst 9459 9460 9436 9475 9479
addS 18 1
law 9481
subst 9456 9457 9436 9480 9482
intro 9483
gen 9484
mp 9439 9454 9485
gen 9486
gen 9487
mp 24 9434 9488
intro 9489
+ 192 5
= 8142 9491
imp 14 9492
all 9493
= 1939 2
ind 14
= 1 6858
refl 2
law 9498
subst 9497 2 1 5895 9499
subst 1949 1 2 9500 1955
mp 9495 9496 9501
= 9065 1
s 13
+ 6 17
= 1 9505
spec 11 1 974
spec 10 5 9507
refl 9491
law 9509
subst 9506 9491 9504 9508 9510
= 9065 192
refl 9
law 9513
subst 9512 8 13 974 9514
subst 9503 9504 9491 9511 9515
subst 8157 9 9491 9516 9112
intro 9517
gen 9518
mp 9494 9502 9519
gen 9520
mp 16 9490 9521
intro 9522
+ 6 192
s 8142
= 9524 9525
imp 10 9526
all 9527
+ 192 0
= 9529 7329
ind 10
+ 6 0
= 9532 1
subst 8097 1 1939 9449 8119
add0 192
law 9535
subst 9533 192 7329 9534 9536
mp 9530 9531 9537
+ 167 6
= 9539 1
s 7
s 8158
= 9542 1
s 9
s 9065
= 9545 192
refl 9544
law 9547
subst 9546 9 8142 9467 9548
= 9542 192
refl 9541
law 9551
subst 9550 7 9 974 9552
subst 9543 9544 9525 9549 9553
addS 6 1
law 9555
subst 9540 9541 9525 9554 9556
intro 9557
gen 9558
mp 9528 9538 9559
gen 9560
mp 12 9523 9561
intro 9562
+ 0 192
= 9564 192
imp 3 9565
all 9566
= 3509 0
ind 3
mp 9568 9569 3511
+ 0 6
= 9571 1
s 2
s 6858
= 9574 192
refl 9573
law 9576
subst 9575 2 1 974 9577
addS 0 1
law 9579
subst 9572 9573 192 9578 9580
intro 9581
gen 9582
mp 9567 9570 9583
mp 4 9563 9584"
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 6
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
    (link Peanis.Theory.pa target part5.rest 6 result6
    (link Peanis.Theory.pa target part6.rest 4 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((∀ n3 : Nat, ((n2 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False))) → (((((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False)) → ((((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)) → False)) → False)) → (((((((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False)) → ((((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)) → False)) → False) → (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((∀ n3 : Nat, ((n2 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False)))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) → (((∀ n2 : Nat, ((((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))) → (∃ n3 : Nat, (n2 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))))) → (((∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∃ n2 : Nat, (n1 = (n2 + n2)))) ∧ ((∃ n2 : Nat, (n1 = (n2 + n2))) → (∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))))))) ∧ ((((∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∃ n2 : Nat, (n1 = (n2 + n2)))) ∧ ((∃ n2 : Nat, (n1 = (n2 + n2))) → (∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))))) → (∀ n2 : Nat, ((((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))) → (∃ n3 : Nat, (n2 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))))))))))) :=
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
