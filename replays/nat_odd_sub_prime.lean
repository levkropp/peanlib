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
+ 1 1
= 3 37
imp 38 5
all 39
imp 40 5
imp 34 41
imp 41 34
imp 43 5
imp 42 44
imp 45 5
imp 36 46
imp 46 36
imp 48 5
imp 47 49
imp 50 5
imp 8 51
all 52
all 53"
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
imp 971 887
imp 887 971
imp 973 83
imp 972 974
imp 975 83
imp 203 976
all 977
all 978
imp 862 83
imp 980 387
imp 387 980
imp 982 83
imp 981 983
imp 984 83
all 985
imp 862 872
imp 872 862
imp 988 83
imp 987 989
imp 990 83
imp 991 971
imp 971 991
hyp
imp 882 83
imp 995 872
imp 872 995
imp 997 83
imp 996 998
spec 985 5 994
mp 996 994 994
intro 1001
intro 1002
mp 999 1000 1003
intro 1004
dne 1005
spec 867 1 994
mp 864 994 994
intro 1008
intro 1009
mp 866 1007 1010
intro 1011
dne 1012
mp 862 1013 994
mp 972 994 994
intro 1015
intro 1016
mp 975 994 1017
intro 1018
dne 1019
mp 971 1020 994
mp 883 994 994
intro 1022
intro 1023
mp 886 1021 1024
intro 1025
dne 1026
mp 882 1027 994
mp 387 1014 1028
intro 1029
mp 995 1006 1030
intro 1031
mp 987 994 1032
mp 863 994 994
intro 1034
intro 1035
mp 866 1007 1036
intro 1037
dne 1038
imp 872 83
imp 1040 882
imp 882 1040
imp 1042 83
imp 1041 1043
spec 867 5 994
mp 1042 994 994
intro 1046
intro 1047
mp 1044 1045 1048
intro 1049
dne 1050
mp 882 1051 994
mp 872 1052 994
intro 1053
mp 884 994 994
intro 1055
intro 1056
mp 886 1021 1057
intro 1058
dne 1059
mp 387 1060 994
mp 882 1054 1061
intro 1062
mp 834 1039 1063
intro 1064
mp 988 1033 1065
intro 1066
intro 1067
mp 993 994 1068
mp 973 994 994
intro 1070
intro 1071
mp 975 994 1072
intro 1073
dne 1074
spec 985 1 994
mp 981 994 994
intro 1077
intro 1078
mp 984 1076 1079
intro 1080
dne 1081
mp 987 994 994
intro 1083
intro 1084
mp 990 994 1085
intro 1086
dne 1087
mp 862 1088 994
mp 872 1052 1089
intro 1090
mp 980 1082 1091
intro 1092
mp 883 994 1093
mp 1041 994 994
intro 1095
intro 1096
mp 1044 1045 1097
intro 1098
dne 1099
mp 387 1014 994
intro 1101
mp 988 994 994
intro 1103
intro 1104
mp 990 994 1105
intro 1106
dne 1107
mp 872 1108 994
mp 862 1102 1109
intro 1110
mp 1040 1100 1111
intro 1112
mp 884 1094 1113
intro 1114
mp 887 1075 1115
intro 1116
mp 992 1069 1117
intro 1118
intro 1119
= 8 111
imp 1121 83
all 1122
imp 1123 83
= 25 126
imp 1125 83
all 1126
imp 1127 83
imp 1128 1121
= 127 17
imp 1130 83
all 1131
imp 1132 83
imp 1133 190
imp 1134 83
imp 1129 1135
imp 1136 83
imp 1137 862
all 1138
= 111 858
imp 1140 83
all 1141
imp 1142 83
imp 1143 387
imp 387 1143
imp 1145 83
imp 1144 1146
imp 1147 83
imp 1139 1148
imp 1148 1139
imp 1150 83
imp 1149 1151
imp 1152 83
imp 1124 1153
spec 978 5 994
spec 1154 1 1155
mp 203 1156 994
mp 976 1120 1157
intro 1158
gen 1159
gen 1160
intro 1161
mp 834 1039 994
mp 862 994 1163
intro 1164
dne 1165
intro 1166
mp 981 994 1167
intro 1102
mp 982 1168 1169
intro 1170
gen 1171
mp 986 1162 1172
intro 1173
= 111 383
imp 1175 83
all 1176
imp 1177 83
imp 1178 387
imp 387 1178
imp 1180 83
imp 1179 1181
imp 1182 83
imp 1183 83
imp 1184 1148
imp 1148 1184
imp 1186 83
imp 1185 1187
imp 1188 83
spec 893 5 994
spec 1189 1 1190
mp 888 994 994
intro 1192
intro 1193
mp 891 1191 1194
intro 1195
dne 1196
imp 1137 83
all 1198
imp 1199 83
spec 907 5 994
spec 1200 1 1201
imp 963 862
spec 1203 1 994
mp 903 1204 994
mp 862 1013 1205
imp 963 387
imp 1178 872
imp 872 1178
imp 1209 83
imp 1208 1210
imp 1211 83
all 1207
imp 1213 1212
imp 1212 1213
imp 1215 83
imp 1214 1216
= 8 126
imp 1218 83
all 1219
imp 1220 83
= 25 471
imp 1222 83
all 1223
imp 1224 83
imp 1225 1218
+ 471 1
= 1227 17
imp 1228 83
all 1229
imp 1230 83
imp 1231 190
imp 1232 83
imp 1226 1233
imp 1234 83
imp 1235 387
all 1236
= 126 383
imp 1238 83
all 1239
imp 1240 83
imp 1241 387
imp 387 1241
imp 1243 83
imp 1242 1244
imp 1245 83
imp 1237 1246
imp 1246 1237
imp 1248 83
imp 1247 1249
imp 1250 83
imp 1221 1251
spec 947 17 994
spec 1252 5 1253
mp 898 1254 994
mp 1215 994 994
intro 1256
intro 1257
mp 1217 1255 1258
intro 1259
dne 1260
mp 1212 1261 994
spec 1207 1 1262
mp 903 1263 994
mp 387 1206 1264
mp 83 994 1265
intro 1266
gen 1267
mp 905 1202 1268
intro 1269
dne 1270
intro 1271
mp 878 1197 1272
intro 1273
mp 972 994 1274
imp 1143 872
imp 872 1143
imp 1277 83
imp 1276 1278
imp 1279 83
imp 1212 83
imp 1281 1280
imp 1280 1281
imp 1283 83
imp 1282 1284
imp 1246 83
= 126 858
imp 1287 83
all 1288
imp 1289 83
imp 1290 387
imp 387 1290
imp 1292 83
imp 1291 1293
imp 1294 83
imp 1286 1295
imp 1295 1286
imp 1297 83
imp 1296 1298
imp 1299 83
spec 893 17 994
spec 1300 5 1301
mp 1283 994 994
intro 1303
intro 1304
mp 1285 1302 1305
intro 1306
dne 1307
mp 1280 1308 994
mp 1214 994 994
intro 1310
intro 1311
mp 1217 1255 1312
intro 1313
dne 1314
= 127 471
imp 1316 83
all 1317
imp 1318 83
= 596 126
imp 1319 1320
= 1227 126
imp 1322 83
all 1323
imp 1324 83
imp 1325 264
imp 1326 83
imp 1321 1327
imp 1328 83
imp 1319 949
imp 1325 190
imp 1331 83
imp 1330 1332
imp 1333 83
imp 1334 513
imp 1329 1335
= 1227 728
imp 1337 83
all 1338
imp 1339 83
+ 126 5
= 1341 471
imp 1340 1342
+ 728 1
= 1344 471
imp 1345 83
all 1346
imp 1347 83
imp 1348 265
imp 1349 83
imp 1343 1350
imp 1351 83
imp 1340 1316
imp 1348 190
imp 1354 83
imp 1353 1355
imp 1356 83
imp 1357 103
imp 1352 1358
all 1359
v n7
= 112 1361
imp 1362 83
all 1363
imp 1364 83
= 18 728
imp 1365 1366
+ 1361 1
= 1368 111
imp 1369 83
all 1370
imp 1371 83
imp 1372 265
imp 1373 83
imp 1367 1374
imp 1375 83
= 25 728
imp 1365 1377
imp 1372 190
imp 1379 83
imp 1378 1380
imp 1381 83
imp 1382 103
imp 1376 1383
all 1384
all 1385
spec 968 111 994
spec 1386 17 1387
spec 1360 5 1388
spec 1336 1 1389
mp 958 1390 994
mp 963 1391 994
subst 387 5 1 1392 994
intro 1393
gen 1394
mp 1213 1315 1395
mp 1212 1309 1396
intro 1397
mp 834 1039 1398
intro 1399
gen 1400
intro 1401
mp 973 1275 1402
intro 1403
intro 1404
gen 1405
gen 1406
mp 979 1174 1407
intro 1408
imp 131 83
= 18 25
+ 1 111
= 1412 13
imp 1413 512
all 1414
spec 46 5 994
spec 1415 1 1416
spec 44 17 1417
= 596 1
= 1 134
mp 959 994 994
intro 1421
intro 1422
mp 962 994 1423
intro 1424
dne 1425
= 1227 5
imp 1427 83
all 1428
imp 1429 83
imp 1430 83
= 8 471
imp 1432 83
all 1433
imp 1434 83
imp 1431 1435
spec 205 111 994
spec 1436 17 1437
mp 1410 1438 994
mp 952 1426 1439
refl 25
law 1441
subst 1420 25 111 1440 1442
mp 954 994 994
intro 1444
intro 1445
mp 957 994 1446
intro 1447
dne 1448
mp 952 1449 1439
subst 1419 111 25 1443 1450
mp 1411 1418 1451
mp 103 994 1452
intro 1453
mp 960 994 994
intro 1455
intro 1456
mp 962 994 1457
intro 1458
dne 1459
mp 131 1460 994
refl 1
law 1462
subst 355 1 0 1461 1463
mp 955 994 994
intro 1465
intro 1466
mp 957 994 1467
intro 1468
dne 1469
mp 131 1470 994
subst 513 0 1 1464 1471
mp 103 994 1472
intro 1473
mp 1410 1454 1474
intro 1475
dne 1476
intro 1477
intro 1478
gen 1479
gen 1480
gen 1481
gen 1482
mp 969 1409 1483
intro 1484
+ 126 843
+ 111 365
= 1486 1487
imp 1488 83
all 1489
imp 1490 83
imp 1491 83
all 1492
imp 1493 83
imp 1494 1212
imp 1212 1494
imp 1496 83
imp 1495 1497
+ 471 843
= 1499 910
imp 1500 83
all 1501
imp 1502 83
imp 1503 83
all 1504
imp 1505 83
imp 1506 1246
imp 1246 1506
imp 1508 83
imp 1507 1509
imp 1510 83
spec 923 17 994
spec 1511 5 1512
mp 1495 994 994
intro 1514
intro 1515
mp 1498 1513 1516
intro 1517
dne 1518
+ 126 365
= 909 1520
imp 1521 83
all 1522
imp 1523 83
imp 1524 83
all 1525
imp 1526 83
= 1486 910
imp 1528 83
all 1529
imp 1530 83
imp 1531 83
all 1532
imp 1533 83
+ 17 843
= 1535 1520
imp 1536 83
all 1537
imp 1538 83
imp 1539 83
all 1540
imp 1541 83
imp 1534 1542
= 1535 1487
imp 1544 83
all 1545
imp 1546 83
imp 1547 83
all 1548
imp 1549 83
imp 917 1550
all 1551
spec 464 353 994
spec 1552 5 1553
spec 1543 17 1554
imp 1527 391
imp 391 1527
imp 1557 83
imp 1556 1558
+ 471 365
= 1486 1560
imp 1561 83
all 1562
imp 1563 83
imp 1564 83
all 1565
imp 1566 83
imp 1567 391
imp 391 1567
imp 1569 83
imp 1568 1570
imp 1571 83
imp 895 1572
= 1499 1487
imp 1574 83
all 1575
imp 1576 83
imp 1577 83
all 1578
imp 1579 83
imp 1580 391
imp 391 1580
imp 1582 83
imp 1581 1583
imp 1584 83
imp 117 1585
all 1586
imp 1494 391
imp 391 1494
imp 1589 83
imp 1588 1590
imp 1591 83
imp 104 1592
all 1593
all 1594
spec 937 353 994
spec 1595 5 1596
spec 1587 17 1597
spec 1573 1 1598
mp 899 994 994
intro 1600
intro 1601
mp 902 994 1602
intro 1603
dne 1604
mp 898 1605 994
mp 200 1599 1606
mp 1557 994 994
intro 1608
intro 1609
mp 1559 1607 1610
intro 1611
dne 1612
spec 396 1 994
mp 392 994 994
intro 1615
intro 1616
mp 395 1614 1617
intro 1618
dne 1619
spec 1207 1 994
mp 903 1621 994
mp 387 1620 1622
mp 391 1613 1623
mp 1527 1555 1624
mp 1494 1519 1625
mp 1212 994 1626
intro 1627
gen 1628
mp 905 1202 1629
intro 1630
dne 1631
intro 1632
mp 941 994 1633
mp 393 994 994
intro 1635
intro 1636
mp 395 1614 1637
intro 1638
dne 1639
mp 1556 994 994
intro 1641
intro 1642
mp 1559 1607 1643
intro 1644
dne 1645
= 1535 1560
imp 1647 83
all 1648
imp 1649 83
imp 1650 83
all 1651
imp 1652 83
imp 1506 1653
spec 1552 17 1553
spec 1654 5 1655
mp 1496 994 994
intro 1657
intro 1658
mp 1498 1513 1659
intro 1660
dne 1661
mp 1212 1662 994
mp 1494 1656 1663
mp 1527 1646 1664
mp 391 1640 1665
intro 1666
gen 1667
intro 1668
mp 942 1634 1669
intro 1670
intro 1671
gen 1672
gen 1673
mp 948 1485 1674
intro 1675
+ 132 565
= 574 1677
imp 1678 83
all 1679
imp 1680 83
imp 1681 83
all 1682
imp 1683 83
imp 1684 928
imp 928 1684
imp 1686 83
imp 1685 1687
+ 471 17
+ 1689 731
= 730 1690
imp 1691 83
all 1692
imp 1693 83
imp 1694 83
all 1695
imp 1696 83
= 565 5
imp 1698 83
all 1699
imp 1700 83
imp 1697 1701
imp 1701 1697
imp 1703 83
imp 1702 1704
imp 1705 83
* 1361 5
+ 111 1707
* 1361 1
+ 596 1709
= 1708 1710
imp 1711 83
all 1712
imp 1713 83
imp 1714 83
all 1715
imp 1716 83
= 731 5
imp 1718 83
all 1719
imp 1720 83
imp 1717 1721
imp 1721 1717
imp 1723 83
imp 1722 1724
imp 1725 83
all 1726
spec 611 111 994
spec 1727 17 1728
spec 1706 1 1729
mp 1685 994 994
intro 1731
intro 1732
mp 1688 1730 1733
intro 1734
dne 1735
+ 17 731
= 730 1737
imp 1738 83
all 1739
imp 1740 83
imp 1741 83
all 1742
imp 1743 83
subst 1420 25 5 994 1442
subst 1744 5 25 1745 994
mp 1684 1736 1746
intro 1747
mp 929 994 1748
mp 1686 994 994
intro 1750
intro 1751
mp 1688 1730 1752
intro 1753
dne 1754
mp 928 1755 994
subst 1744 25 5 994 1756
intro 1757
mp 930 1749 1758
intro 1759
intro 1760
gen 1761
gen 1762
gen 1763
gen 1764
mp 938 1676 1765
intro 1766
+ 0 365
= 1535 1768
imp 1769 83
all 1770
imp 1771 83
imp 1772 83
all 1773
imp 1774 83
imp 1775 391
spec 440 353 994
spec 1776 1 1777
= 909 1768
imp 1779 83
all 1780
imp 1781 83
imp 1782 83
all 1783
imp 1784 83
imp 1534 917
imp 1527 1786
imp 917 1534
imp 1494 1788
all 1789
all 1790
spec 663 353 994
spec 1791 1 1792
spec 1790 5 1793
spec 1787 0 1794
spec 1543 1 1554
mp 917 1796 994
mp 1550 1795 1797
= 365 17
imp 1799 83
all 1800
imp 1801 83
imp 391 1775
spec 594 353 994
spec 1803 5 1804
imp 872 1802
imp 1802 872
imp 1807 83
imp 1806 1808
spec 396 5 994
mp 1806 994 994
intro 1811
intro 1812
mp 1809 1810 1813
intro 1814
dne 1815
mp 872 1816 994
mp 1802 1805 1817
mp 1785 1798 1818
mp 1775 1778 1819
mp 391 1640 1820
intro 1821
mp 873 994 1822
mp 1807 994 994
intro 1824
intro 1825
mp 1809 1810 1826
intro 1827
dne 1828
spec 1776 5 1777
imp 917 1506
imp 1580 1831
all 1832
spec 1791 5 1792
spec 1833 1 1834
spec 1789 0 1835
spec 1552 1 1553
spec 1551 5 1837
mp 1550 1838 1797
mp 917 1836 1839
spec 1803 1 1804
mp 387 1620 994
mp 391 1841 1842
mp 1775 1840 1843
mp 1785 1830 1844
mp 1802 1829 1845
intro 1846
mp 874 1823 1847
intro 1848
intro 1849
mp 918 994 1850
+ 51 843
= 1852 910
imp 1853 83
all 1854
imp 1855 83
imp 1856 83
all 1857
imp 1858 83
+ 51 365
= 909 1860
imp 1861 83
all 1862
imp 1863 83
imp 1864 83
all 1865
imp 1866 83
= 1486 1860
imp 1868 83
all 1869
imp 1870 83
imp 1871 83
all 1872
imp 1873 83
imp 1859 1534
imp 1874 1875
spec 1833 51 1834
spec 1876 1 1877
imp 354 327
= 366 111
imp 1880 83
all 1881
imp 1882 83
imp 1883 83
imp 364 1884
imp 1885 83
imp 360 1886
imp 1887 83
imp 1879 1888
imp 1889 83
imp 1890 83
all 1891
imp 818 83
all 1893
imp 1894 83
spec 348 5 994
spec 1895 353 1896
imp 354 307
= 366 126
imp 1899 83
all 1900
imp 1901 83
imp 1902 83
imp 364 1903
imp 1904 83
imp 360 1905
imp 1906 83
imp 1898 1907
imp 1908 83
imp 1909 378
imp 1178 83
all 1910
imp 1911 1912
imp 1912 1911
imp 1914 83
imp 1913 1915
spec 841 17 994
mp 1913 994 994
intro 1918
intro 1919
mp 1916 1917 1920
intro 1921
dne 1922
mp 1911 1923 994
spec 1910 1 1924
mp 1890 1925 994
spec 1551 17 1837
imp 1909 1653
= 1 126
imp 265 1929
= 333 471
imp 1931 83
all 1932
imp 1933 83
imp 1934 83
imp 332 1935
imp 1936 83
imp 297 1937
imp 1938 83
imp 1930 1939
imp 1940 83
+ 728 309
= 426 1942
imp 1943 83
all 1944
imp 1945 83
imp 1946 83
all 1947
imp 1948 83
imp 1941 1949
all 1950
spec 548 17 994
spec 1951 353 1952
spec 1928 1 1953
mp 1890 1954 994
mp 1542 1927 1955
subst 1506 1 51 1926 1956
mp 1874 994 1957
intro 1958
gen 1959
mp 1892 1897 1960
intro 1961
dne 1962
mp 1867 1878 1963
= 1535 1860
imp 1965 83
all 1966
imp 1967 83
imp 1968 83
all 1969
imp 1970 83
spec 1551 51 1837
imp 377 83
all 1973
spec 348 1 994
spec 347 353 1975
imp 1890 378
all 1977
imp 1040 1978
imp 1978 1040
imp 1980 83
imp 1979 1981
spec 841 5 994
mp 1979 994 994
intro 1984
intro 1985
mp 1982 1983 1986
intro 1987
dne 1988
mp 1209 994 994
intro 1990
intro 1991
mp 1211 994 1992
intro 1993
dne 1994
mp 872 1995 994
mp 1178 994 1996
intro 1997
mp 1040 1989 1998
spec 1977 1 1999
mp 377 2000 994
imp 1890 1542
+ 471 309
= 426 2003
imp 2004 83
all 2005
imp 2006 83
imp 2007 83
all 2008
imp 2009 83
imp 818 2010
all 2011
spec 548 5 994
spec 2012 353 2013
spec 2002 1 2014
mp 377 2015 994
mp 1550 1838 2016
subst 1534 1 51 2001 2017
mp 1867 994 2018
intro 2019
gen 2020
mp 1974 1976 2021
intro 2022
dne 2023
mp 1971 1972 2024
mp 1859 1964 2025
mp 917 994 2026
intro 2027
+ 0 843
= 2029 910
imp 2030 83
all 2031
imp 2032 83
imp 2033 83
all 2034
imp 2035 83
= 1486 1768
imp 2037 83
all 2038
imp 2039 83
imp 2040 83
all 2041
imp 2042 83
imp 2036 1534
imp 2043 2044
spec 1833 0 1834
spec 2045 1 2046
mp 1785 2047 1818
spec 1551 0 1837
mp 873 994 994
intro 2050
intro 2051
mp 876 994 2052
intro 2053
dne 2054
mp 872 2055 994
mp 387 1620 2056
mp 391 1841 2057
mp 1775 2049 2058
mp 2036 2048 2059
mp 917 994 2060
intro 2061
mp 1040 2028 2062
intro 2063
dne 2064
intro 2065
mp 919 1851 2066
intro 2067
gen 2068
gen 2069
mp 924 1767 2070
intro 2071
imp 120 83
imp 2073 1124
spec 205 5 994
spec 2074 1 2075
mp 199 2076 994
imp 963 83
all 2078
imp 2079 83
spec 2078 1 994
intro 994
mp 899 994 2082
mp 116 994 994
intro 2084
dne 2085
intro 2086
mp 900 2083 2087
intro 2088
mp 903 2081 2089
intro 2090
mp 2080 994 2091
intro 2092
gen 2093
mp 202 2077 2094
intro 2095
dne 2096
mp 906 994 2097
intro 2098
+ 1 0
= 2100 5
imp 203 2101
= 0 0
imp 107 2103
imp 2104 83
imp 2102 2105
imp 2106 83
spec 904 0 994
+ 5 0
= 2109 1
spec 213 1 994
spec 212 5 2111
mp 203 2112 994
mp 107 2113 994
add0 1
law 2115
subst 2110 1 5 2114 2116
intro 2117
mp 2102 994 2118
refl 0
law 2120
intro 2121
mp 2104 2119 2122
intro 2123
mp 2107 2108 2124
intro 2125
mp 906 994 2126
intro 2127
mp 199 2099 2128
intro 2129
dne 2130
gen 2131
gen 2132
mp 908 2072 2133
intro 2134
dne 1054
intro 2136
mp 873 994 2137
mp 387 994 994
intro 2139
dne 2140
intro 2141
mp 874 2138 2142
intro 2143
mp 877 994 2144
intro 2145
dne 2146
intro 2147
mp 883 994 2148
mp 873 994 2082
mp 874 2150 2082
intro 2151
mp 877 994 2152
intro 2153
mp 1040 1100 2154
intro 2155
mp 884 2149 2156
intro 2157
intro 2158
mp 888 994 2159
mp 874 994 994
intro 2161
intro 2162
mp 876 994 2163
intro 2164
dne 2165
mp 886 994 1024
intro 2167
dne 2168
mp 1040 1100 994
mp 882 2169 2170
mp 387 2166 2171
mp 872 994 2172
mp 83 994 2173
intro 2174
mp 886 994 1057
intro 2176
dne 2177
mp 387 2178 2056
mp 882 1051 2179
mp 872 2180 994
mp 83 994 2181
intro 2182
mp 1040 2175 2183
intro 2184
dne 2185
intro 2186
intro 2187
mp 889 2160 2188
intro 2189
gen 2190
gen 2191
mp 894 2135 2192
intro 2193
imp 354 190
+ 843 1
= 2196 17
imp 2197 83
imp 364 2198
imp 2199 83
imp 2200 83
all 2201
imp 2202 83
imp 360 2203
imp 2204 83
imp 2195 2205
imp 2206 83
imp 2207 83
all 2208
spec 305 1 994
spec 304 353 2210
= 17 844
spec 1141 5 994
* 353 17
+ 2214 51
= 1 2215
= 2215 1
imp 354 265
+ 2214 1
= 2219 111
imp 2220 83
imp 364 2221
imp 2222 83
imp 2223 83
all 2224
imp 2225 83
imp 360 2226
imp 2227 83
imp 2218 2228
imp 2229 83
imp 354 264
* 353 111
+ 2232 1
= 2233 126
imp 2234 83
imp 364 2235
imp 2236 83
imp 2237 83
all 2238
imp 2239 83
imp 360 2240
imp 2241 83
imp 2231 2242
imp 2243 83
imp 1909 2220
imp 2244 2245
= 2219 471
imp 2247 83
imp 364 2248
imp 2249 83
imp 2250 83
all 2251
imp 2252 83
imp 360 2253
imp 2254 83
imp 2218 2255
imp 2256 83
imp 354 1929
= 366 471
imp 2259 83
all 2260
imp 2261 83
imp 2262 83
imp 364 2263
imp 2264 83
imp 360 2265
imp 2266 83
imp 2258 2267
imp 2268 83
= 2196 126
imp 2269 2270
imp 2257 2271
all 2272
= 276 728
imp 2274 83
imp 274 2275
imp 2276 83
imp 2277 83
all 2278
imp 2279 83
imp 270 2280
imp 2281 83
imp 266 2282
imp 2283 83
= 1 471
imp 264 2285
= 310 728
imp 2287 83
all 2288
imp 2289 83
imp 2290 83
imp 249 2291
imp 2292 83
imp 270 2293
imp 2294 83
imp 2286 2295
imp 2296 83
= 250 471
imp 2297 2298
imp 2284 2299
all 2300
all 2301
spec 536 17 994
spec 2302 353 2303
spec 2273 5 2304
spec 2246 1 2305
mp 2230 2306 994
mp 1890 2307 994
= 2215 2219
subst 355 1 51 1926 1463
refl 844
law 2311
subst 2309 51 1 2310 2312
subst 2217 2196 17 2308 2313
subst 2216 844 17 2314 2312
mp 2212 2213 2315
intro 2316
mp 1143 994 2317
intro 2318
gen 2319
mp 1892 1897 2320
intro 2321
dne 2322
mp 882 994 2323
intro 2324
gen 2325
mp 2209 2211 2326
intro 2327
dne 2328
intro 2329
mp 863 994 2330
refl 5
law 2332
subst 327 5 858 994 2333
spec 856 1 994
subst 834 858 5 2334 2335
mp 1040 994 2336
intro 2337
gen 2338
mp 861 994 2339
intro 2340
dne 2341
intro 2342
mp 864 2331 2343
intro 2344
gen 2345
mp 868 2194 2346
intro 2347
spec 850 1 994
imp 855 849
imp 849 855
imp 2351 83
imp 2350 2352
spec 396 858 994
mp 2350 994 994
intro 2355
intro 2356
mp 2353 2354 2357
intro 2358
dne 2359
mp 855 2360 994
mp 849 2349 2361
intro 2362
gen 2363
mp 857 2348 2364
intro 2365
= 365 2215
imp 2367 83
spec 847 5 994
spec 2368 1 2369
mp 845 2370 994
mp 83 994 2371
intro 2372
gen 2373
mp 847 994 2374
intro 2375
dne 2376
intro 2377
gen 2378
mp 851 2366 2379
intro 2380
imp 203 83
s 2215
+ 2383 1
= 2384 2215
imp 2385 83
all 2386
imp 2387 83
spec 180 844 994
+ 2215 1
= 2390 2215
imp 2391 83
all 2392
imp 2393 83
+ 2232 51
s 2395
+ 2396 1
= 2397 2395
imp 2398 83
all 2399
imp 2400 83
+ 2395 1
= 2402 5
imp 2403 83
all 2404
imp 2405 83
= 2397 5
imp 2407 83
all 2408
imp 2409 83
imp 2406 2410
imp 2401 2411
* 353 126
+ 2413 51
s 2414
+ 2415 1
= 2416 17
imp 2417 83
all 2418
imp 2419 83
= 2416 5
imp 2421 83
all 2422
imp 2423 83
imp 107 2424
imp 2420 2425
all 2426
s 844
spec 124 2428 994
spec 2427 844 2429
spec 2412 844 2430
* 353 167
+ 2432 1
= 2433 2215
imp 2434 83
all 2435
imp 2436 83
= 2384 2432
imp 2438 83
all 2439
imp 2440 83
* 353 227
= 2397 2442
imp 2443 83
all 2444
imp 2445 83
+ 2442 1
= 2447 5
imp 2448 83
all 2449
imp 2450 83
imp 2451 2410
imp 2446 2452
* 353 6
spec 2427 2454 2429
spec 2453 844 2455
= 2428 2454
= 2383 1
imp 2458 2410
spec 109 2428 994
spec 2459 2454 2460
+ 5 5
+ 51 2462
+ 51 2463
= 1 2432
= 2432 1
+ 51 51
+ 51 5
* 2467 2468
+ 51 17
* 2467 2470
= 2471 1
+ 2468 2468
+ 2470 2470
= 2474 1
+ 5 2468
+ 51 2476
+ 17 2470
+ 51 2478
= 2479 215
+ 17 215
+ 51 25
= 2481 2482
+ 111 8
+ 5 112
= 2484 2485
all 2486
spec 34 5 994
spec 2487 51 2488
spec 2483 5 2489
refl 2477
law 2491
subst 2480 2476 2463 2490 2492
+ 2470 1
= 2494 2482
+ 2468 1
+ 51 8
= 2496 2497
all 2498
spec 23 51 994
spec 2499 5 2500
spec 2495 2468 2501
subst 2475 2477 2464 2493 2502
* 51 2468
+ 2504 2504
* 51 2470
+ 2506 2506
= 2507 1
+ 2468 2504
+ 2470 2506
= 2510 2494
= 2506 1
* 51 51
* 51 5
+ 2513 2514
* 51 17
+ 2513 2516
= 2517 1
+ 51 2514
+ 51 2516
= 2520 215
spec 56 5 994
refl 2519
law 2523
subst 2521 2514 5 2522 2524
+ 1 2516
= 2517 2526
spec 56 51 994
refl 2515
law 2529
subst 2527 2513 51 2528 2530
subst 2518 2519 2468 2525 2531
* 51 215
+ 2513 55
= 2533 2534
* 51 8
+ 2514 55
= 2536 2537
all 2538
spec 74 51 994
spec 2539 51 2540
spec 2535 5 2541
subst 2512 2515 2468 2532 2542
refl 2509
law 2544
subst 2511 2504 2468 2543 2545
+ 1 2506
= 2507 2547
refl 2505
law 2549
subst 2548 2504 2468 2543 2550
subst 2508 2509 2473 2546 2551
* 2467 1
+ 55 55
= 2553 2554
* 2468 1
+ 55 59
= 2556 2557
all 2558
spec 80 51 994
spec 2559 51 2560
spec 2555 2468 2561
subst 2472 2505 2473 2552 2562
subst 2472 2473 2464 2503 2563
* 2467 6
* 2467 167
= 2566 2553
= 167 1
+ 5 51
= 25 42
spec 15 5 994
spec 2570 51 2571
+ 17 51
= 1 2573
= 2573 1
s 2109
+ 17 0
s 2577
= 2578 192
add0 5
law 2580
refl 2576
law 2582
subst 2579 2109 5 2581 2583
addS 5 0
law 2585
subst 2575 2576 6 2584 2586
refl 2569
law 2588
subst 2574 2569 6 2587 2589
subst 2568 2569 2468 2572 2590
refl 2565
law 2592
subst 2567 6 2468 2591 2593
* 1 167
= 2432 2595
= 1 2467
= 2467 1
+ 51 0
s 2599
= 2600 192
add0 51
law 2602
refl 2600
law 2604
subst 2601 2599 51 2603 2605
addS 51 0
law 2607
subst 2598 2600 353 2606 2608
refl 2467
law 2610
subst 2597 2467 353 2609 2611
refl 2454
law 2613
subst 2596 353 2467 2612 2614
subst 2466 2565 2469 2594 2615
subst 2466 2469 2464 2564 2616
subst 2465 2454 2464 2617 2614
+ 2463 51
+ 17 17
+ 51 2620
+ 2621 51
= 2622 1
+ 2462 51
+ 51 2624
+ 2620 51
+ 51 2626
= 2627 215
= 2626 1
+ 5 2569
+ 17 2573
= 2631 25
refl 2630
law 2633
subst 2632 2569 2468 2572 2634
+ 2620 1
+ 17 25
= 2636 2637
= 158 2484
all 2639
spec 23 5 994
spec 2640 5 2641
spec 2638 51 2642
subst 2629 2630 2476 2635 2643
subst 2629 2476 2463 2490 2644
refl 2625
law 2646
subst 2628 2624 2463 2645 2647
+ 2621 1
+ 51 2636
= 2649 2650
spec 2499 2462 2500
spec 2651 51 2652
subst 2623 2625 2464 2648 2653
s 2463
= 1 2622
+ 2463 0
s 2657
+ 2621 0
s 2659
= 2660 192
add0 2463
law 2662
refl 2658
law 2664
subst 2661 2657 2463 2663 2665
addS 2463 0
law 2667
subst 2623 2658 2655 2666 2668
refl 2619
law 2670
subst 2656 2619 2655 2669 2671
= 2383 192
+ 1 51
= 2215 2674
= 2214 1
* 2467 5
* 2467 17
= 2678 1
+ 2514 2514
+ 2516 2516
= 2681 1
+ 5 2514
+ 17 2516
= 2684 25
refl 2683
law 2686
subst 2685 2514 5 2522 2687
= 2681 2526
refl 2680
law 2690
subst 2689 2514 5 2522 2691
subst 2682 2683 2462 2688 2692
spec 2555 5 2561
subst 2679 2680 2462 2693 2694
* 1 17
= 2214 2696
refl 843
law 2698
subst 2697 353 2467 2612 2699
subst 2676 2677 2462 2695 2700
subst 2675 843 2462 2701 2312
subst 2217 2624 2463 2645 2702
refl 2428
law 2704
subst 2673 844 2463 2703 2705
subst 2458 2655 2619 2672 2706
subst 2458 2619 2464 2654 2707
subst 2458 2464 2454 2618 2708
mp 2457 2461 2709
mp 2441 2456 2710
= 2196 2215
imp 2712 83
all 2713
imp 2714 83
= 2433 843
imp 2716 83
all 2717
imp 2718 83
= 2447 2214
imp 2720 83
all 2721
imp 2722 83
= 2219 5
imp 2724 83
all 2725
imp 2726 83
imp 2727 2451
imp 2723 2728
* 353 469
+ 2730 1
= 2731 17
imp 2732 83
all 2733
imp 2734 83
= 2731 5
imp 2736 83
all 2737
imp 2738 83
imp 107 2739
imp 2735 2740
all 2741
spec 124 2454 994
spec 2742 365 2743
spec 2729 844 2744
+ 353 1
= 2746 353
imp 2747 83
all 2748
imp 2749 83
= 492 5
imp 2751 83
all 2752
imp 2753 83
= 2447 843
imp 2755 83
all 2756
imp 2757 83
imp 2754 2758
imp 2750 2759
= 2219 843
imp 2761 83
all 2762
imp 2763 83
imp 107 2764
imp 2750 2765
all 2766
= 2746 111
imp 2768 83
all 2769
imp 2770 83
= 2219 147
imp 2772 83
all 2773
imp 2774 83
imp 107 2775
imp 2771 2776
all 2777
all 2778
spec 156 353 994
spec 2779 353 2780
spec 2767 6 2781
spec 2760 1 2782
spec 91 353 994
mp 2750 2783 2784
spec 467 1 994
spec 466 5 2786
mp 2382 2787 994
mp 185 2785 2788
mp 2719 2745 2789
= 843 1
imp 2791 2727
spec 109 365 994
spec 2792 844 2793
mp 845 2794 994
mp 2715 2790 2795
mp 2437 2711 2796
mp 2388 2431 2797
spec 91 844 994
mp 2394 2798 2799
mp 2388 2389 2800
mp 83 994 2801
intro 2802
s 2214
+ 2804 1
= 2805 2214
imp 2806 83
all 2807
imp 2808 83
spec 180 843 994
= 2219 2214
imp 2811 83
all 2812
imp 2813 83
s 2232
+ 2815 1
= 2816 2232
imp 2817 83
all 2818
imp 2819 83
= 2233 5
imp 2821 83
all 2822
imp 2823 83
= 2816 5
imp 2825 83
all 2826
imp 2827 83
imp 2824 2828
imp 2820 2829
s 2413
+ 2831 1
= 2832 17
imp 2833 83
all 2834
imp 2835 83
= 2832 5
imp 2837 83
all 2838
imp 2839 83
imp 107 2840
imp 2836 2841
all 2842
s 843
spec 124 2844 994
spec 2843 843 2845
spec 2830 843 2846
= 2196 2214
imp 2848 83
all 2849
imp 2850 83
= 2805 843
imp 2852 83
all 2853
imp 2854 83
= 2816 2214
imp 2856 83
all 2857
imp 2858 83
imp 2727 2828
imp 2859 2860
spec 2843 365 2845
spec 2861 843 2862
= 2844 365
= 2804 1
imp 2865 2828
spec 109 2844 994
spec 2866 365 2867
= 1 843
refl 365
law 2870
subst 2869 365 844 994 2871
subst 2216 844 2463 2703 2312
s 2462
= 1 2626
+ 2462 0
s 2876
+ 2620 0
s 2878
= 2879 192
add0 2462
law 2881
refl 2877
law 2883
subst 2880 2876 2462 2882 2884
addS 2462 0
law 2886
subst 2629 2877 2874 2885 2887
refl 2624
law 2889
subst 2875 2624 2874 2888 2890
= 2804 192
refl 2844
law 2893
subst 2892 843 2462 2701 2894
subst 2865 2874 2624 2891 2895
subst 2865 2624 2463 2645 2896
subst 2865 2463 844 2873 2897
subst 2865 844 365 2872 2898
mp 2864 2868 2899
mp 2855 2863 2900
spec 2767 1 2781
spec 2766 5 2902
mp 2750 2903 2784
mp 203 2904 994
mp 2851 2901 2905
mp 2809 2847 2906
spec 91 843 994
mp 2814 2907 2908
mp 2809 2810 2909
mp 83 994 2910
intro 2911
mp 2382 2803 2912
intro 2913
dne 2914
intro 2915
gen 2916
gen 2917
mp 848 2381 2918
intro 2919
imp 1890 379
spec 381 5 994
spec 2921 1 2922
mp 377 2923 994
imp 190 1802
imp 1802 190
imp 2926 83
imp 2925 2927
= 365 111
imp 2929 83
all 2930
imp 2931 83
imp 190 2932
imp 2932 190
imp 2934 83
imp 2933 2935
imp 2936 83
imp 1890 2937
= 70 126
imp 2939 83
all 2940
imp 2941 83
imp 190 2942
imp 2942 190
imp 2944 83
imp 2943 2945
imp 2946 83
imp 818 2947
all 2948
spec 796 5 994
spec 2949 353 2950
spec 2938 1 2951
mp 377 2952 994
mp 2925 994 994
intro 2954
intro 2955
mp 2928 2953 2956
intro 2957
dne 2958
mp 190 2959 994
mp 1802 1829 2960
mp 872 994 2961
intro 2962
mp 191 2924 2963
intro 2964
gen 2965
intro 2966
mp 837 994 2967
= 0 51
= 215 51
imp 2970 83
all 2971
imp 2972 83
= 0 1
imp 2974 83
imp 219 2975
spec 188 0 994
spec 2976 51 2977
spec 225 0 994
mp 2973 2978 2979
spec 1977 1 994
mp 377 2981 994
imp 1890 190
all 2983
imp 872 2984
imp 2984 872
imp 2986 83
imp 2985 2987
spec 832 5 994
mp 2985 994 994
intro 2990
intro 2991
mp 2988 2989 2992
intro 2993
dne 2994
mp 872 2995 994
spec 2983 1 2996
mp 377 2997 994
subst 355 1 0 2998 1463
subst 2974 1 51 2982 2999
mp 2969 2980 3000
mp 83 994 3001
intro 3002
gen 3003
mp 1974 1976 3004
intro 3005
dne 3006
intro 3007
intro 3008
mp 838 2968 3009
intro 3010
gen 3011
mp 842 2920 3012
intro 3013
+ 111 69
+ 0 70
= 3015 3016
imp 3017 83
all 3018
imp 3019 83
imp 3020 83
all 3021
imp 3022 83
imp 344 190
all 3024
imp 219 3025
imp 3023 3026
spec 824 1 994
spec 823 0 3028
spec 3027 353 3029
mp 1775 3030 1843
= 2467 353
spec 358 51 994
= 1 353
refl 353
law 3035
subst 3034 353 2467 2612 3036
mp 3032 3033 3037
intro 3038
mp 360 3031 3039
intro 3040
mp 828 994 3041
spec 2983 1 994
mp 377 3043 994
subst 1534 1 0 3044 2017
mp 1785 994 3045
intro 3046
gen 3047
mp 1974 1976 3048
intro 3049
dne 3050
mp 1775 1778 3051
mp 391 1640 3052
intro 3053
mp 829 3042 3054
intro 3055
gen 3056
mp 833 3014 3057
intro 3058
= 492 17
imp 3060 83
all 3061
imp 3062 83
= 168 126
imp 3064 83
all 3065
imp 3066 83
imp 274 103
imp 3067 3068
imp 651 3069
all 3070
spec 641 5 994
spec 3071 1 3072
spec 639 17 3073
+ 471 147
= 3075 538
imp 3076 83
all 3077
imp 3078 83
imp 3079 83
all 3080
imp 3081 83
+ 728 444
= 443 3083
imp 3084 83
all 3085
imp 3086 83
imp 3087 83
all 3088
imp 3089 83
+ 728 442
= 3091 445
imp 3092 83
all 3093
imp 3094 83
imp 3095 83
all 3096
imp 3097 83
imp 3098 452
imp 3090 3099
+ 126 729
+ 111 731
= 3101 3102
imp 3103 83
all 3104
imp 3105 83
imp 3106 83
all 3107
imp 3108 83
+ 111 729
= 3110 1737
imp 3111 83
all 3112
imp 3113 83
imp 3114 83
all 3115
imp 3116 83
= 3101 1737
imp 3118 83
all 3119
imp 3120 83
imp 3121 83
all 3122
imp 3123 83
imp 3117 3124
imp 3109 3125
all 3126
all 3127
spec 663 5 994
spec 3128 1 3129
spec 661 111 3130
spec 3100 17 3131
imp 264 1929
= 310 471
imp 3134 83
all 3135
imp 3136 83
imp 3137 83
imp 249 3138
imp 3139 83
imp 270 3140
imp 3141 83
imp 3133 3142
imp 3143 83
= 453 3083
imp 3145 83
all 3146
imp 3147 83
imp 3148 83
all 3149
imp 3150 83
imp 3144 3151
imp 265 2285
= 333 728
imp 3154 83
all 3155
imp 3156 83
imp 3157 83
imp 332 3158
imp 3159 83
imp 297 3160
imp 3161 83
imp 3153 3162
imp 3163 83
+ 1361 309
= 426 3165
imp 3166 83
all 3167
imp 3168 83
imp 3169 83
all 3170
imp 3171 83
imp 3164 3172
all 3173
spec 548 111 994
spec 3174 5 3175
spec 3152 1 3176
mp 818 3177 994
mp 2010 3132 3178
mp 3082 3179 994
mp 545 3074 3180
mp 815 994 994
intro 3182
intro 3183
mp 817 994 3184
intro 3185
dne 3186
= 215 227
imp 3188 83
all 3189
imp 3190 83
= 215 469
imp 3192 83
all 3193
imp 3194 83
= 470 5
imp 3196 83
all 3197
imp 3198 83
imp 3199 219
imp 3195 3200
imp 107 219
imp 297 3202
all 3203
spec 124 51 994
spec 3204 167 3205
spec 3201 5 3206
= 2 111
imp 3208 83
all 3209
imp 3210 83
imp 96 225
spec 174 0 994
spec 3212 17 3213
spec 96 17 994
mp 3211 3214 3215
mp 3191 3207 3216
mp 3063 3217 994
mp 297 3187 3218
mp 332 994 994
intro 3220
intro 3221
mp 813 3219 3222
intro 3223
dne 3224
mp 332 3181 3225
mp 3063 3226 994
intro 3227
gen 3228
intro 3229
intro 3230
gen 3231
gen 3232
gen 3233
mp 825 3059 3234
intro 3235
+ 126 147
= 3237 427
imp 3238 83
all 3239
imp 3240 83
imp 3241 83
all 3242
imp 3243 83
+ 0 444
= 453 3245
imp 3246 83
all 3247
imp 3248 83
imp 3249 83
all 3250
imp 3251 83
imp 3252 415
spec 440 5 994
spec 3253 17 3254
+ 471 442
= 3256 445
imp 3257 83
all 3258
imp 3259 83
imp 3260 83
all 3261
imp 3262 83
+ 17 562
= 3264 575
imp 3265 83
all 3266
imp 3267 83
imp 3268 83
all 3269
imp 3270 83
imp 651 3271
all 3272
spec 464 5 994
spec 3273 1 3274
spec 462 17 3275
+ 471 444
= 453 3277
imp 3278 83
all 3279
imp 3280 83
imp 3281 83
all 3282
imp 3283 83
imp 321 3284
spec 1951 5 1952
spec 3285 1 3286
mp 344 3287 994
mp 545 3276 3288
subst 3263 1 0 994 3289
mp 3244 3255 3290
intro 3291
mp 789 994 3292
imp 264 190
= 310 0
imp 3295 83
all 3296
imp 3297 83
imp 3298 83
imp 249 3299
imp 3300 83
imp 270 3301
imp 3302 83
imp 3294 3303
imp 3304 83
imp 3305 83
all 3306
imp 781 83
all 3308
imp 3309 83
spec 348 0 994
spec 3310 5 3311
= 111 0
imp 3313 190
= 215 126
imp 3315 83
all 3316
imp 3317 83
+ 444 5
= 3319 0
imp 3320 83
all 3321
imp 3322 83
imp 3323 83
imp 274 3324
imp 3325 83
imp 3318 3326
imp 3327 83
imp 3314 3328
imp 3329 83
imp 3330 190
spec 783 17 994
spec 3331 1 3332
mp 3305 3333 994
= 3256 3245
imp 3335 83
all 3336
imp 3337 83
imp 3338 83
all 3339
imp 3340 83
imp 3341 103
imp 103 3341
imp 3343 83
imp 3342 3344
= 17 126
imp 3313 3346
= 492 126
imp 3348 83
all 3349
imp 3350 83
+ 444 111
= 3352 471
imp 3353 83
all 3354
imp 3355 83
imp 3356 83
imp 3351 3357
imp 3358 83
imp 3318 3359
imp 3360 83
imp 3347 3361
imp 3362 83
+ 728 562
+ 0 565
= 3364 3365
imp 3366 83
all 3367
imp 3368 83
imp 3369 83
all 3370
imp 3371 83
imp 3372 513
imp 513 3372
imp 3374 83
imp 3373 3375
imp 3376 83
imp 3330 3377
imp 3363 3378
= 5 471
imp 692 3380
= 703 728
imp 3382 83
all 3383
imp 3384 83
imp 3385 83
imp 702 3386
imp 3387 83
imp 698 3388
imp 3389 83
imp 3381 3390
imp 3391 83
imp 692 190
= 716 0
imp 3394 83
all 3395
imp 3396 83
imp 3397 83
imp 506 3398
imp 3399 83
imp 698 3400
imp 3401 83
imp 3393 3402
imp 3403 83
+ 1361 729
+ 0 731
= 3405 3406
imp 3407 83
all 3408
imp 3409 83
imp 3410 83
all 3411
imp 3412 83
imp 3413 103
imp 103 3413
imp 3415 83
imp 3414 3416
imp 3417 83
imp 3404 3418
imp 3392 3419
all 3420
= 471 0
= 5 728
imp 3422 3423
= 215 728
imp 3425 83
all 3426
imp 3427 83
= 168 728
imp 3429 83
all 3430
imp 3431 83
+ 731 17
= 3433 1361
imp 3434 83
all 3435
imp 3436 83
imp 3437 83
imp 3432 3438
imp 3439 83
imp 3428 3440
imp 3441 83
imp 3424 3442
imp 3443 83
imp 3422 327
= 7 728
imp 3446 83
all 3447
imp 3448 83
+ 731 5
= 3450 111
imp 3451 83
all 3452
imp 3453 83
imp 3454 83
imp 3449 3455
imp 3456 83
imp 3428 3457
imp 3458 83
imp 3445 3459
imp 3460 83
v n8
+ 3462 1707
+ 126 1709
= 3463 3464
imp 3465 83
all 3466
imp 3467 83
imp 3468 83
all 3469
imp 3470 83
imp 3471 103
imp 103 3471
imp 3473 83
imp 3472 3474
imp 3475 83
imp 3461 3476
imp 3444 3477
all 3478
all 3479
= 728 0
imp 3481 693
= 215 1361
imp 3483 83
all 3484
imp 3485 83
= 168 1361
imp 3487 83
all 3488
imp 3489 83
+ 1709 17
= 3491 126
imp 3492 83
all 3493
imp 3494 83
imp 3495 83
imp 3490 3496
imp 3497 83
imp 3486 3498
imp 3499 83
imp 3482 3500
imp 3501 83
imp 3481 327
= 7 1361
imp 3504 83
all 3505
imp 3506 83
+ 1709 5
= 3508 111
imp 3509 83
all 3510
imp 3511 83
imp 3512 83
imp 3507 3513
imp 3514 83
imp 3486 3515
imp 3516 83
imp 3503 3517
imp 3518 83
* 3462 5
+ 471 3520
* 3462 1
+ 126 3522
= 3521 3523
imp 3524 83
all 3525
imp 3526 83
imp 3527 83
all 3528
imp 3529 83
imp 3530 103
imp 103 3530
imp 3532 83
imp 3531 3533
imp 3534 83
imp 3519 3535
imp 3502 3536
all 3537
all 3538
all 3539
spec 750 17 994
spec 3540 111 3541
spec 3480 0 3542
spec 3421 5 3543
spec 3379 1 3544
mp 764 3545 994
mp 3305 3546 994
mp 3342 994 994
intro 3548
intro 3549
mp 3345 3547 3550
intro 3551
dne 3552
= 309 126
imp 3554 83
all 3555
imp 3556 83
= 3264 3365
imp 3558 83
all 3559
imp 3560 83
imp 3561 83
all 3562
imp 3563 83
imp 928 3564
spec 594 17 994
spec 3565 111 3566
mp 3557 3567 994
mp 3341 3553 3568
subst 513 1 0 3334 3569
mp 265 994 3570
intro 3571
gen 3572
mp 3307 3312 3573
intro 3574
dne 3575
intro 3576
mp 790 3293 3577
intro 3578
intro 3579
gen 3580
gen 3581
gen 3582
mp 797 3236 3583
intro 3584
imp 265 2103
+ 70 0
= 3587 0
imp 3588 83
all 3589
imp 3590 83
imp 3591 83
imp 297 3592
imp 3593 83
imp 297 3594
imp 3595 83
imp 3586 3596
imp 3597 83
= 753 0
imp 3599 83
all 3600
imp 3601 83
imp 3602 83
imp 636 3603
imp 3604 83
imp 270 3605
imp 3606 83
imp 266 3607
imp 3608 83
imp 3305 103
imp 3609 3610
imp 3313 265
+ 444 17
= 3613 0
imp 3614 83
all 3615
imp 3616 83
imp 3617 83
imp 3067 3618
imp 3619 83
imp 3318 3620
imp 3621 83
imp 3612 3622
imp 3623 83
imp 3330 103
imp 3624 3625
all 3626
all 3611
all 3628
spec 769 0 994
spec 3629 5 3630
spec 3627 1 3631
spec 3611 0 3632
mp 781 3633 994
mp 3586 994 2122
mp 297 994 994
* 5 0
+ 3637 0
= 3638 0
spec 3589 0 994
* 17 0
+ 3641 0
= 3642 1
+ 0 0
add0 0
law 3645
= 3642 2100
mul0 5
law 3648
refl 3638
law 3650
subst 3647 3637 0 3649 3651
subst 3643 3644 0 3646 3652
mp 3639 3640 3653
intro 3654
mp 3591 3636 3655
intro 3656
intro 3657
mp 3595 3635 3658
intro 3659
mp 3598 3634 3660
intro 3661
gen 3662
gen 3663
mp 784 3585 3664
intro 3665
imp 264 83
imp 3351 755
imp 3668 83
= 3613 471
imp 3670 83
all 3671
imp 3672 83
imp 3673 83
imp 3067 3674
imp 3675 83
= 111 17
imp 496 3671
imp 3678 83
imp 3677 83
imp 103 3680
= 470 471
imp 3682 83
all 3683
imp 3684 83
+ 442 111
= 3686 471
imp 3687 83
imp 3685 3688
imp 3689 83
+ 472 1
= 3691 728
imp 3692 83
all 3693
imp 3694 83
* 471 17
+ 3696 126
= 3697 728
imp 3698 83
imp 3695 3699
imp 3700 83
+ 562 1
= 3702 728
imp 3703 83
imp 3449 3704
imp 3705 83
= 126 1
imp 3707 83
imp 37 3708
imp 3709 83
imp 3706 3710
imp 3701 3711
s 728
+ 3713 1
= 3714 1361
imp 3715 83
all 3716
imp 3717 83
* 728 111
+ 3719 471
= 3720 1361
imp 3721 83
imp 3718 3722
imp 3723 83
+ 729 1
= 3725 1361
imp 3726 83
imp 3507 3727
imp 3728 83
= 471 1
imp 3730 83
imp 512 3731
imp 3732 83
imp 3729 3733
imp 3724 3734
all 3735
= 492 3462
imp 3737 83
all 3738
imp 3739 83
* 1361 126
+ 3741 17
= 3742 3462
imp 3743 83
imp 3740 3744
imp 3745 83
= 7 3462
imp 3747 83
all 3748
imp 3749 83
+ 1707 1
= 3751 3462
imp 3752 83
imp 3750 3753
imp 3754 83
= 126 5
imp 3756 514
imp 3757 83
imp 3755 3758
imp 3746 3759
all 3760
all 3761
v n9
= 492 3763
imp 3764 83
all 3765
imp 3766 83
* 3462 111
+ 3768 17
= 3769 3763
imp 3770 83
imp 3767 3771
imp 3772 83
= 7 3763
imp 3774 83
all 3775
imp 3776 83
+ 3520 1
= 3778 3763
imp 3779 83
imp 3777 3780
imp 3781 83
imp 3782 516
imp 3773 3783
all 3784
all 3785
all 3786
v n10
= 498 3788
imp 3789 83
imp 496 3790
imp 3791 83
= 507 3788
imp 3793 83
imp 506 3794
imp 3795 83
imp 3796 516
imp 3792 3797
all 3798
all 3799
all 3800
all 3801
spec 523 471 994
spec 3802 126 3803
spec 3787 5 3804
spec 3762 111 3805
spec 3736 1 3806
spec 3712 17 3807
mp 3690 3808 994
mp 3679 3809 994
mp 3677 994 994
intro 3811
intro 3812
mp 3681 3810 3813
intro 3814
dne 3815
intro 3816
mp 496 994 994
mp 3670 3818 994
intro 3819
mp 3679 3817 3820
mp 3677 994 3821
intro 3822
gen 3823
mp 3672 994 3824
intro 3825
dne 3826
intro 3827
mp 3673 994 994
intro 3829
intro 3830
mp 3675 994 3831
intro 3832
dne 3833
mp 3673 3828 3834
intro 3835
mp 3067 994 994
intro 3837
intro 3838
mp 3675 994 3839
intro 3840
dne 3841
mp 3067 3836 3842
intro 3843
= 5 126
imp 3313 3845
imp 3318 3676
imp 3847 83
imp 3846 3848
mp 3847 994 994
intro 3850
intro 3851
mp 3849 994 3852
intro 3853
dne 3854
= 0 111
imp 3856 83
= 2 126
imp 3858 83
all 3859
imp 3860 83
imp 2975 219
imp 96 3862
spec 209 0 994
spec 3863 111 3864
spec 96 111 994
mp 3861 3865 3866
subst 190 0 111 994 2121
mp 3313 994 3868
intro 3869
mp 3857 3867 3870
mp 3318 3855 3871
mp 3676 3844 3872
intro 3873
mp 3351 994 994
mp 754 3875 994
intro 3876
mp 3669 3874 3877
mp 37 994 3878
intro 3879
gen 3880
mp 756 994 3881
intro 3882
dne 3883
intro 3884
mp 757 994 994
intro 3886
intro 3887
mp 759 994 3888
intro 3889
dne 3890
mp 757 3885 3891
intro 3892
mp 636 994 994
intro 3894
intro 3895
mp 759 994 3896
intro 3897
dne 3898
mp 636 3893 3899
intro 3900
mp 761 994 994
intro 3902
intro 3903
mp 763 994 3904
intro 3905
dne 3906
= 0 17
imp 3908 83
spec 3863 17 3864
mp 3211 3910 3215
subst 190 0 17 994 2121
mp 264 994 3912
intro 3913
mp 3909 3911 3914
mp 270 3907 3915
mp 760 3901 3916
mp 103 994 3917
intro 3918
mp 308 994 994
intro 3920
intro 3921
mp 320 994 3922
intro 3923
dne 3924
mp 264 3925 994
subst 355 1 111 3926 1463
mp 752 994 994
intro 3928
intro 3929
mp 763 994 3930
intro 3931
dne 3932
mp 264 3933 994
subst 513 111 1 3927 3934
mp 103 994 3935
intro 3936
mp 3667 3919 3937
intro 3938
dne 3939
intro 3940
intro 3941
gen 3942
gen 3943
gen 3944
gen 3945
mp 770 3666 3946
intro 3947
imp 692 83
+ 126 1707
+ 17 1709
= 3950 3951
imp 3952 83
all 3953
imp 3954 83
imp 3955 83
all 3956
imp 3957 83
= 492 728
imp 3959 83
all 3960
imp 3961 83
imp 3449 513
imp 3962 3963
imp 3958 3964
+ 111 3520
+ 17 3522
= 3966 3967
imp 3968 83
all 3969
imp 3970 83
imp 3971 83
all 3972
imp 3973 83
imp 3507 103
imp 3490 3975
imp 3974 3976
all 3977
spec 641 126 994
spec 3978 5 3979
spec 3965 1 3980
+ 471 731
= 3110 3982
imp 3983 83
all 3984
imp 3985 83
imp 3986 83
all 3987
imp 3988 83
+ 728 1709
= 3950 3990
imp 3991 83
all 3992
imp 3993 83
imp 3994 83
all 3995
imp 3996 83
+ 728 1707
= 3998 3951
imp 3999 83
all 4000
imp 4001 83
imp 4002 83
all 4003
imp 4004 83
imp 4005 3958
imp 3997 4006
+ 111 3522
= 3521 4008
imp 4009 83
all 4010
imp 4011 83
imp 4012 83
all 4013
imp 4014 83
= 3521 3967
imp 4016 83
all 4017
imp 4018 83
imp 4019 83
all 4020
imp 4021 83
imp 3974 4022
imp 4015 4023
all 4024
* 3763 5
+ 126 4026
* 3763 1
+ 111 4028
= 4027 4029
imp 4030 83
all 4031
imp 4032 83
imp 4033 83
all 4034
imp 4035 83
+ 111 4026
+ 17 4028
= 4037 4038
imp 4039 83
all 4040
imp 4041 83
imp 4042 83
all 4043
imp 4044 83
= 4027 4038
imp 4046 83
all 4047
imp 4048 83
imp 4049 83
all 4050
imp 4051 83
imp 4045 4052
imp 4036 4053
all 4054
all 4055
spec 663 126 994
spec 4056 5 4057
spec 4025 111 4058
spec 4007 1 4059
imp 3422 1929
= 3450 471
imp 4062 83
all 4063
imp 4064 83
imp 4065 83
imp 3449 4066
imp 4067 83
imp 3428 4068
imp 4069 83
imp 4061 4070
imp 4071 83
+ 17 1707
= 4073 3990
imp 4074 83
all 4075
imp 4076 83
imp 4077 83
all 4078
imp 4079 83
imp 4072 4080
spec 3174 126 3175
spec 4081 5 4082
mp 714 4083 994
mp 3989 4060 4084
+ 471 1709
= 3998 4086
imp 4087 83
all 4088
imp 4089 83
imp 4090 83
all 4091
imp 4092 83
+ 471 1707
= 4094 3951
imp 4095 83
all 4096
imp 4097 83
imp 4098 83
all 4099
imp 4100 83
imp 4101 4005
imp 4093 4102
+ 1361 3520
= 4104 4008
imp 4105 83
all 4106
imp 4107 83
imp 4108 83
all 4109
imp 4110 83
= 4104 3967
imp 4112 83
all 4113
imp 4114 83
imp 4115 83
all 4116
imp 4117 83
imp 3974 4118
imp 4111 4119
all 4120
spec 4056 111 4057
spec 4121 17 4122
spec 4103 1 4123
mp 739 4124 994
+ 17 729
= 4126 732
imp 4127 83
all 4128
imp 4129 83
imp 4130 83
all 4131
imp 4132 83
= 1708 3951
imp 4134 83
all 4135
imp 4136 83
imp 4137 83
all 4138
imp 4139 83
+ 111 1709
= 4073 4141
imp 4142 83
all 4143
imp 4144 83
imp 4145 83
all 4146
imp 4147 83
imp 4140 4148
+ 17 3520
= 4150 4008
imp 4151 83
all 4152
imp 4153 83
imp 4154 83
all 4155
imp 4156 83
imp 3974 4157
all 4158
spec 464 126 994
spec 4159 1 4160
spec 4149 17 4161
imp 3422 307
= 3450 126
imp 4164 83
all 4165
imp 4166 83
imp 4167 83
imp 3449 4168
imp 4169 83
imp 3428 4170
imp 4171 83
imp 4163 4172
imp 4173 83
= 4073 4086
imp 4175 83
all 4176
imp 4177 83
imp 4178 83
all 4179
imp 4180 83
imp 4174 4181
spec 1951 126 1952
spec 4182 1 4183
mp 727 4184 994
mp 4133 4162 4185
mp 3124 4125 4186
mp 1744 4085 4187
mp 3117 3981 4188
mp 711 994 994
intro 4190
intro 4191
mp 713 994 4192
intro 4193
dne 4194
= 0 126
imp 4196 83
= 2 471
imp 4198 83
all 4199
imp 4200 83
spec 3863 126 3864
spec 96 126 994
mp 4201 4202 4203
subst 190 0 126 994 2121
mp 692 994 4205
intro 4206
mp 4197 4204 4207
mp 698 4195 4208
mp 702 994 994
intro 4210
intro 4211
mp 709 4209 4212
intro 4213
dne 4214
mp 702 4189 4215
mp 724 994 994
intro 4217
intro 4218
mp 726 994 4219
intro 4220
dne 4221
mp 698 4222 4208
mp 506 994 994
intro 4224
intro 4225
mp 722 4223 4226
intro 4227
dne 4228
mp 506 4216 4229
mp 103 994 4230
intro 4231
mp 715 994 994
intro 4233
intro 4234
mp 726 994 4235
intro 4236
dne 4237
mp 692 4238 994
subst 355 1 17 4239 1463
+ 471 675
+ 126 48
= 4241 4242
imp 4243 83
all 4244
imp 4245 83
imp 4246 83
all 4247
imp 4248 83
imp 4249 3677
imp 3677 4249
imp 4251 83
imp 4250 4252
+ 728 675
= 4254 677
imp 4255 83
all 4256
imp 4257 83
imp 4258 83
all 4259
imp 4260 83
imp 4261 3707
imp 3707 4261
imp 4263 83
imp 4262 4264
imp 4265 83
spec 690 111 994
spec 4266 17 4267
mp 4250 994 994
intro 4269
intro 4270
mp 4253 4268 4271
intro 4272
dne 4273
+ 728 69
+ 471 70
= 4275 4276
imp 4277 83
all 4278
imp 4279 83
imp 4280 83
all 4281
imp 4282 83
subst 4283 126 0 994 994
mp 4249 4274 4284
subst 3707 17 1 4240 4285
mp 694 994 994
intro 4287
intro 4288
mp 713 994 4289
intro 4290
dne 4291
mp 692 4292 994
subst 513 111 1 4286 4293
mp 103 994 4294
intro 4295
mp 3949 4232 4296
intro 4297
dne 4298
intro 4299
mp 740 994 4300
= 3110 732
imp 4302 83
all 4303
imp 4304 83
imp 4305 83
all 4306
imp 4307 83
= 730 3102
imp 4309 83
all 4310
imp 4311 83
imp 4312 83
all 4313
imp 4314 83
= 3998 3464
imp 4316 83
all 4317
imp 4318 83
imp 4319 83
all 4320
imp 4321 83
imp 3958 4005
imp 4322 4323
spec 4121 5 4122
spec 4324 17 4325
= 4073 3464
imp 4327 83
all 4328
imp 4329 83
imp 4330 83
all 4331
imp 4332 83
imp 3958 4333
spec 4159 5 4160
spec 4334 111 4335
mp 3989 4336 4084
mp 4315 4326 4337
subst 327 5 1 994 2333
subst 4181 1 5 4339 4185
mp 4308 4338 4340
intro 4341
mp 741 4301 4342
intro 4343
intro 4344
intro 4345
gen 4346
gen 4347
gen 4348
gen 4349
gen 4350
mp 751 3948 4351
intro 4352
* 0 17
+ 126 4354
= 4355 1
= 676 1
add0 17
law 4358
= 676 112
spec 49 1 994
refl 677
law 4362
subst 4360 48 0 4361 4363
subst 4357 2577 17 4359 4364
subst 4356 677 17 4365 994
= 1 4355
+ 111 0
add0 111
law 4369
= 4355 127
spec 49 5 994
refl 676
law 4373
subst 4371 675 0 4372 4374
subst 4356 4368 111 4370 4375
subst 4367 676 111 4376 4374
subst 3707 676 17 4366 4377
mp 3677 994 4378
intro 4379
gen 4380
mp 680 994 4381
intro 4382
dne 4383
mp 37 994 4384
intro 4385
gen 4386
mp 683 994 4387
intro 4388
dne 4389
intro 4390
mp 685 994 4391
+ 126 675
= 4393 677
imp 4394 83
all 4395
imp 4396 83
imp 4397 83
all 4398
imp 4399 83
+ 17 675
= 4401 677
imp 4402 83
all 4403
imp 4404 83
imp 4405 83
all 4406
imp 4407 83
spec 673 0 994
spec 4408 5 4409
subst 4400 5 1 994 4410
intro 4411
mp 686 4392 4412
intro 4413
gen 4414
gen 4415
mp 691 4353 4416
intro 4417
+ 5 3641
+ 5 70
= 4419 4420
imp 4421 83
all 4422
imp 4423 83
spec 670 0 994
+ 1 3637
= 4426 4426
spec 4422 0 994
refl 4426
law 4429
mp 4427 4428 4430
intro 4431
mp 4424 4425 4432
intro 4433
gen 4434
gen 4435
mp 674 4418 4436
intro 4437
= 4094 3464
imp 4439 83
all 4440
imp 4441 83
imp 4442 83
all 4443
+ 471 3522
= 4104 4445
imp 4446 83
all 4447
imp 4448 83
imp 4449 83
all 4450
imp 4451 83
+ 3462 4026
+ 728 4028
= 4453 4454
imp 4455 83
all 4456
imp 4457 83
imp 4458 83
all 4459
imp 4460 83
* 3462 132
+ 1361 4462
= 4463 4445
imp 4464 83
all 4465
imp 4466 83
spec 4459 134 994
* 1361 134
+ 728 4469
* 1361 25
+ 126 4471
= 4470 4472
spec 4465 25 994
= 4463 1
* 1361 111
+ 728 4476
+ 4477 1707
* 3462 126
+ 1361 4479
* 3462 17
+ 4480 4481
= 4482 1
* 1361 17
+ 471 4484
+ 4485 1707
+ 728 3768
+ 4487 4481
= 4488 1
+ 4094 4484
+ 728 4481
+ 4491 3768
= 4492 1
+ 3464 4484
+ 3521 3768
= 4495 1
* 1 1361
* 17 1361
+ 4498 126
+ 4497 4499
* 3462 134
+ 471 4501
= 1 4502
= 4502 1
+ 4497 4498
+ 126 4505
* 5 3462
* 111 3462
+ 4507 4508
+ 471 4509
= 4510 1
+ 126 4498
+ 4497 4512
+ 471 4508
+ 4507 4514
+ 4507 1
= 4515 4516
+ 1 471
= 1227 4518
spec 15 126 994
spec 4519 4498 4520
refl 4513
law 4522
subst 4517 4512 4499 4521 4523
+ 471 4516
+ 4507 1227
= 4525 4526
+ 728 8
+ 5 1344
= 4528 4529
all 4530
spec 34 126 994
spec 4531 4497 4532
spec 4527 4498 4533
subst 4511 4513 4500 4524 4534
= 4502 1227
= 4501 1
* 1361 42
* 3462 623
= 4539 1
+ 1709 4484
+ 3520 3768
= 4542 1
+ 4497 4484
+ 4507 3768
= 4545 4516
* 1 3462
= 3522 4547
spec 66 1361 994
spec 4548 17 4549
refl 4544
law 4551
subst 4546 4484 4498 4550 4552
+ 1 3768
= 4542 4554
spec 4548 1 4549
refl 4541
law 4557
subst 4555 1709 4497 4556 4558
subst 4543 4544 4505 4553 4559
* 3462 8
+ 3520 3522
= 4561 4562
* 3763 8
+ 4026 4028
= 4564 4565
all 4566
spec 74 1361 994
spec 4567 1 4568
spec 4563 17 4569
subst 4540 4541 4505 4560 4570
= 4501 3522
= 112 1412
spec 15 17 994
spec 4573 1 4574
refl 4471
law 4576
subst 4572 25 42 4575 4577
subst 4537 4538 4505 4571 4578
refl 4472
law 4580
subst 4536 4471 4505 4579 4581
subst 4504 4506 4500 4535 4582
subst 4503 4472 4500 4583 4581
+ 4497 126
+ 4585 4498
+ 4507 471
+ 4587 4508
= 4588 1
+ 4587 1
= 4590 4526
* 17 3763
+ 4592 5
+ 4593 1
+ 4592 8
= 4594 4595
all 4596
spec 23 4497 994
spec 4597 126 4598
spec 4591 4498 4599
subst 4589 4513 4500 4524 4600
+ 4585 4484
+ 4587 3768
= 4603 4590
refl 4602
law 4605
subst 4604 4484 4498 4550 4606
= 4495 4554
= 3521 1
+ 126 4497
spec 4519 4497 4520
= 3521 1227
refl 3464
law 4613
subst 4612 1709 4497 4556 4614
subst 4609 4610 4585 4611 4615
refl 4494
law 4617
subst 4608 3464 4585 4616 4618
subst 4496 4602 4586 4607 4619
subst 4496 4586 4500 4601 4620
subst 4496 4500 4472 4584 4621
= 4492 4554
refl 4490
law 4624
subst 4623 4094 3464 994 4625
subst 4493 4494 4472 4622 4626
* 5 1361
+ 4498 471
+ 4628 4629
= 1 4492
+ 4628 471
+ 4632 4498
* 17 3462
+ 4634 728
+ 4635 4508
= 4636 1
+ 471 4498
+ 4628 4638
+ 728 4508
+ 4634 4640
+ 4634 1
= 4641 4642
+ 1 728
= 1344 4644
spec 15 471 994
spec 4645 4498 4646
refl 4639
law 4648
subst 4643 4638 4629 4647 4649
+ 4635 1
+ 4634 1344
= 4651 4652
* 111 3763
+ 4654 5
+ 4655 1
+ 4654 8
= 4656 4657
all 4658
spec 23 4628 994
spec 4659 471 4660
spec 4653 4498 4661
subst 4637 4639 4630 4650 4662
+ 4632 4484
+ 4635 3768
= 4665 4651
refl 4664
law 4667
subst 4666 4484 4498 4550 4668
= 4491 1
+ 471 4628
spec 4645 4628 4646
= 4491 1344
spec 4548 5 4549
refl 4094
law 4675
subst 4673 1707 4628 4674 4676
subst 4670 4671 4632 4672 4677
subst 4623 4094 4632 4678 4625
subst 4493 4664 4633 4669 4679
subst 4493 4633 4630 4663 4680
subst 4631 4490 4630 4681 4625
+ 4629 4628
+ 4508 728
+ 4684 4634
= 4685 1
+ 4498 4632
+ 4508 4642
+ 4508 1
+ 4634 4689
= 4688 4690
* 126 3763
+ 4692 8
+ 4692 1
+ 5 4694
= 4693 4695
all 4696
spec 34 4498 994
spec 4697 4628 4698
spec 4691 471 4699
+ 4498 4671
+ 728 4634
+ 4508 4702
= 4703 4689
refl 4701
law 4705
subst 4704 4671 4632 4672 4706
+ 4684 1
+ 4508 1344
= 4708 4709
+ 4692 5
+ 4711 1
= 4712 4693
all 4713
spec 23 4498 994
spec 4714 471 4715
spec 4710 4628 4716
subst 4686 4701 4687 4707 4717
subst 4686 4687 4630 4700 4718
+ 4629 1707
+ 4684 4481
= 4721 4708
refl 4720
law 4723
subst 4722 1707 4628 4674 4724
+ 1 4481
= 4488 4726
= 4487 1
= 4487 1344
refl 4485
law 4730
subst 4729 4484 4498 4550 4731
subst 4728 4638 4629 4647 4732
refl 4486
law 4734
subst 4727 4485 4629 4733 4735
subst 4489 4720 4683 4725 4736
subst 4489 4683 4630 4719 4737
subst 4489 4630 4490 4682 4738
subst 4489 4490 4472 4627 4739
= 4482 4726
refl 4478
law 4742
subst 4741 4477 4485 994 4743
subst 4483 4486 4472 4740 4744
* 111 1361
+ 4746 728
+ 4628 4747
= 1 4482
+ 4747 4628
* 126 3462
+ 4751 1361
+ 4752 4634
= 4753 1
+ 4628 728
+ 4746 4755
+ 4751 4642
+ 4751 1
+ 4634 4758
= 4757 4759
* 471 3763
+ 4761 8
+ 4761 1
+ 5 4763
= 4762 4764
all 4765
spec 34 4746 994
spec 4766 4628 4767
spec 4760 728 4768
+ 728 4628
+ 4746 4770
+ 1361 4634
+ 4751 4772
= 4773 4758
+ 1 1361
= 1368 4775
spec 15 728 994
spec 4776 4628 4777
refl 4771
law 4779
subst 4774 4770 4755 4778 4780
+ 4752 1
+ 4751 1368
= 4782 4783
+ 4761 5
+ 4785 1
= 4786 4762
all 4787
spec 23 4746 994
spec 4788 728 4789
spec 4784 4628 4790
subst 4754 4771 4756 4781 4791
subst 4754 4756 4748 4769 4792
+ 4747 1707
+ 4752 4481
= 4795 4782
refl 4794
law 4797
subst 4796 1707 4628 4674 4798
= 4480 1
+ 728 4746
spec 4776 4746 4777
= 4480 1368
spec 4548 111 4549
refl 4477
law 4805
subst 4803 4476 4746 4804 4806
subst 4800 4801 4747 4802 4807
subst 4741 4477 4747 4808 4743
subst 4483 4794 4750 4799 4809
subst 4483 4750 4748 4793 4810
subst 4749 4478 4748 4811 4743
+ 4628 4746
+ 728 4813
+ 4634 4751
+ 1361 4815
= 4816 1
+ 4628 4801
+ 1361 4751
+ 4634 4819
= 4820 4642
refl 4818
law 4822
subst 4821 4801 4747 4802 4823
+ 1361 4642
+ 4634 1368
= 4825 4826
+ 3462 8
+ 3462 1
+ 5 4829
= 4828 4830
all 4831
spec 34 728 994
spec 4832 4628 4833
spec 4827 4746 4834
subst 4817 4818 4748 4824 4835
= 4463 1368
= 4462 1
* 1361 623
* 3462 561
= 4840 1
+ 1707 4476
+ 4481 4479
= 4843 1
+ 4628 4476
+ 4634 4479
= 4846 4642
refl 4845
law 4848
subst 4847 4476 4746 4804 4849
+ 1 4479
= 4843 4851
refl 4842
law 4853
subst 4852 1707 4628 4674 4854
subst 4844 4845 4813 4850 4855
* 3462 25
+ 4481 3522
= 4857 4858
spec 4567 5 4568
spec 4859 111 4860
subst 4841 4842 4813 4856 4861
= 4462 3522
+ 1 126
= 127 4864
spec 15 111 994
spec 4865 5 4866
refl 4469
law 4868
subst 4863 134 623 4867 4869
subst 4838 4839 4813 4862 4870
refl 4470
law 4872
subst 4837 4469 4813 4871 4873
subst 4475 4814 4748 4836 4874
subst 4475 4748 4478 4812 4875
subst 4475 4478 4472 4745 4876
mp 4473 4474 4877
intro 4878
mp 4467 4468 4879
intro 4880
mp 4461 994 4881
intro 4882
gen 4883
mp 4441 994 4884
intro 4885
dne 4886
mp 4452 994 4887
intro 4888
gen 4889
mp 4444 994 4890
intro 4891
dne 4892
mp 4322 994 4893
intro 4894
gen 4895
mp 578 994 4896
intro 4897
dne 4898
mp 4315 994 4899
intro 4900
gen 4901
mp 581 994 4902
intro 4903
dne 4904
intro 4905
intro 4906
gen 4907
gen 4908
gen 4909
gen 4910
mp 664 4438 4911
intro 4912
imp 1124 513
imp 120 4914
spec 213 5 994
spec 4915 1 4916
+ 5 126
= 492 4918
imp 4919 83
all 4920
imp 4921 83
imp 4922 120
imp 658 4923
+ 5 471
= 168 4925
imp 4926 83
all 4927
imp 4928 83
imp 4929 107
imp 3117 4930
all 4931
spec 631 17 994
spec 4932 5 4933
spec 4924 1 4934
mp 452 4935 994
= 112 623
imp 4937 83
all 4938
imp 4939 83
= 127 5
imp 4941 83
all 4942
imp 4943 83
imp 4944 2754
imp 3351 4945
= 470 17
imp 4947 83
all 4948
imp 4949 83
imp 107 3199
imp 4950 4951
all 4952
spec 124 6 994
spec 4953 17 4954
spec 4946 42 4955
mp 636 4956 994
spec 4938 1 994
mp 2570 4958 4575
intro 4959
mp 4940 4957 4960
mp 627 4936 4961
mp 107 4917 4962
= 7 564
imp 4964 83
all 4965
imp 4966 83
= 168 4918
imp 4968 83
all 4969
imp 4970 83
imp 4971 107
imp 651 4972
spec 4932 1 4933
spec 4973 5 4974
+ 126 565
= 3264 4976
imp 4977 83
all 4978
imp 4979 83
imp 4980 83
all 4981
imp 4982 83
imp 658 4983
= 4126 3102
imp 4985 83
all 4986
imp 4987 83
imp 4988 83
all 4989
imp 4990 83
imp 3117 4991
all 4992
spec 464 17 994
spec 4993 5 4994
spec 4984 1 4995
mp 452 4996 994
mp 461 4975 4997
= 112 564
imp 4999 83
all 5000
imp 5001 83
imp 4944 185
imp 3067 5003
+ 5 17
imp 107 2754
imp 3063 5006
all 5007
spec 124 192 994
spec 5008 17 5009
spec 5004 5005 5010
mp 249 5011 994
= 18 5005
spec 5000 5 994
spec 4573 5 4574
mp 5013 5014 5015
intro 5016
mp 5002 5012 5017
mp 4967 4998 5018
mp 203 4963 5019
intro 5020
intro 5021
intro 5022
gen 5023
gen 5024
gen 5025
mp 642 4913 5026
intro 5027
= 168 17
imp 5029 83
all 5030
imp 5031 83
spec 180 5 994
+ 623 1
= 5034 17
imp 5035 83
all 5036
imp 5037 83
= 492 561
imp 5039 83
all 5040
imp 5041 83
+ 561 1
= 5043 5
imp 5044 83
all 5045
imp 5046 83
imp 5047 2754
imp 5042 5048
spec 4953 42 4954
spec 5049 5 5050
mp 627 5051 994
imp 185 5047
imp 651 5053
+ 17 471
+ 5055 1
= 5056 5
imp 5057 83
all 5058
imp 5059 83
imp 185 5060
imp 3117 5061
all 5062
spec 621 17 994
spec 5063 1 5064
spec 5054 5 5065
mp 461 5066 4997
imp 2073 249
spec 467 5 994
spec 5068 1 5069
mp 199 5070 994
mp 332 5067 5071
mp 5038 5052 5072
mp 5032 5033 5073
intro 5074
dne 5075
intro 5076
intro 5077
gen 5078
gen 5079
gen 5080
mp 632 5028 5081
intro 5082
= 25 167
imp 5084 83
all 5085
imp 5086 83
= 112 227
imp 5088 83
all 5089
imp 5090 83
imp 2754 120
imp 5091 5092
imp 107 4944
imp 1133 5094
all 5095
spec 124 5 994
spec 5096 6 5097
spec 5093 1 5098
spec 101 5 994
mp 5087 5099 5100
mp 185 5101 994
+ 111 126
+ 5103 1
= 5104 17
imp 5105 83
all 5106
imp 5107 83
= 158 17
imp 5109 83
all 5110
imp 5111 83
= 5104 134
imp 5113 83
all 5114
imp 5115 83
+ 126 471
+ 5117 1
= 5118 132
imp 5119 83
all 5120
imp 5121 83
= 133 5
imp 5123 83
all 5124
imp 5125 83
= 5118 5
imp 5127 83
all 5128
imp 5129 83
imp 5126 5130
imp 5122 5131
+ 471 728
+ 5133 1
= 5134 17
imp 5135 83
all 5136
imp 5137 83
= 5134 5
imp 5139 83
all 5140
imp 5141 83
imp 107 5142
imp 5138 5143
all 5144
spec 124 564 994
spec 5145 25 5146
spec 5132 5 5147
= 112 111
imp 5149 83
all 5150
imp 5151 83
= 127 126
imp 5153 83
all 5154
imp 5155 83
= 5118 1341
imp 5157 83
all 5158
imp 5159 83
imp 1430 5160
imp 5156 5161
= 1227 471
imp 5163 83
all 5164
imp 5165 83
+ 1689 1
+ 471 5
= 5167 5168
imp 5169 83
all 5170
imp 5171 83
imp 107 5172
imp 5166 5173
all 5174
= 1344 111
imp 5176 83
all 5177
imp 5178 83
+ 728 17
+ 5180 1
= 5181 134
imp 5182 83
all 5183
imp 5184 83
imp 107 5185
imp 5179 5186
all 5187
all 5188
spec 143 17 994
spec 5189 17 5190
spec 5175 111 5191
spec 5162 1 5192
spec 91 17 994
mp 5152 5193 5194
imp 191 1430
imp 1701 5196
spec 559 111 994
spec 5197 1 5198
mp 928 5199 1747
mp 191 5200 994
mp 4944 5195 5201
mp 5116 5148 5202
= 134 1
imp 5204 5126
spec 109 25 994
spec 5205 5 5206
mp 104 5207 994
mp 5112 5203 5208
intro 5209
= 111 1
imp 5211 83
imp 3199 5212
spec 188 17 994
spec 5213 5 5214
mp 3063 5215 994
= 4368 1
= 4368 112
subst 355 1 0 994 1463
refl 2577
law 5220
subst 5218 0 1 5219 5221
subst 5217 25 5 994 5222
= 1 4368
subst 5224 2577 17 4359 5221
subst 5211 2577 5 5223 5225
mp 37 5216 5226
intro 5227
mp 191 5210 5228
mp 5108 994 5229
intro 5230
gen 5231
mp 106 5102 5232
intro 5233
dne 5234
intro 5235
intro 5236
gen 5237
gen 5238
gen 5239
mp 622 5083 5240
intro 5241
imp 3564 928
spec 440 17 994
spec 5243 1 5244
+ 596 442
+ 4368 444
= 5246 5247
imp 5248 83
all 5249
imp 5250 83
imp 5251 83
all 5252
imp 5253 83
+ 564 562
+ 2577 565
= 5255 5256
imp 5257 83
all 5258
imp 5259 83
imp 5260 83
all 5261
imp 5262 83
= 643 3365
imp 5264 83
all 5265
imp 5266 83
imp 5267 83
all 5268
imp 5269 83
imp 5263 5270
+ 561 729
+ 564 731
= 5272 5273
imp 5274 83
all 5275
imp 5276 83
imp 5277 83
all 5278
imp 5279 83
imp 5280 3109
all 5281
+ 561 1707
+ 564 1709
= 5283 5284
imp 5285 83
all 5286
imp 5287 83
imp 5288 83
all 5289
imp 5290 83
= 3950 4141
imp 5292 83
all 5293
imp 5294 83
imp 5295 83
all 5296
imp 5297 83
imp 5291 5298
all 5299
all 5300
spec 586 17 994
spec 5301 1 5302
spec 5282 0 5303
spec 5271 5 5304
+ 126 111
+ 5306 562
= 5307 644
imp 5308 83
all 5309
imp 5310 83
imp 5311 83
all 5312
imp 5313 83
= 1 2577
refl 2109
law 5316
subst 5315 2109 5 2581 5317
refl 8
law 5319
spec 4984 8 4995
mp 604 5321 994
subst 4983 8 8 5320 5322
subst 5314 5 2109 5318 5323
mp 5254 5305 5324
mp 3252 5245 5325
intro 5326
mp 605 994 5327
= 5246 454
imp 5329 83
all 5330
imp 5331 83
imp 5332 83
all 5333
imp 5334 83
+ 5306 565
= 3264 5336
imp 5337 83
all 5338
imp 5339 83
imp 5340 83
all 5341
imp 5342 83
imp 5314 5343
spec 4993 8 4994
spec 5344 5 5345
+ 126 0
+ 5347 565
= 3264 5348
imp 5349 83
all 5350
imp 5351 83
imp 5352 83
all 5353
imp 5354 83
imp 5270 5263
imp 3109 5280
all 5357
imp 5298 5291
all 5359
all 5360
spec 591 17 994
spec 5361 1 5362
spec 5358 0 5363
spec 5356 5 5364
spec 3565 1 3566
mp 415 5366 994
mp 3252 5365 5367
subst 5355 8 8 5320 5368
subst 5314 2109 5 2581 5369
mp 5335 5346 5370
intro 5371
mp 606 5328 5372
intro 5373
gen 5374
gen 5375
gen 5376
mp 612 5242 5377
intro 5378
= 443 3245
imp 5380 83
all 5381
imp 5382 83
imp 5383 83
all 5384
imp 5385 83
* 111 0
+ 17 5387
= 5388 427
imp 5389 83
all 5390
imp 5391 83
spec 5384 0 994
= 4419 3016
spec 5390 1 994
= 5388 1
= 147 1
+ 0 147
= 1 5398
= 5398 1
+ 0 2696
spec 3 2696 994
= 5398 2
* 1 111
= 309 5404
spec 66 17 994
spec 5405 1 5406
refl 3016
law 5408
subst 5403 70 2696 5407 5409
subst 5400 5401 2696 5402 5410
subst 5399 3016 2696 5411 5409
subst 5397 2696 3016 5412 5407
= 1 147
refl 70
law 5415
subst 5414 70 5 994 5416
subst 513 70 3016 5413 5417
= 5388 25
mul0 17
law 5420
refl 4419
law 5422
subst 5419 3641 0 5421 5423
subst 5396 2109 5 2581 5424
subst 5396 5 3016 5418 5425
mp 5394 5395 5426
intro 5427
mp 5392 5393 5428
intro 5429
mp 5386 994 5430
intro 5431
gen 5432
mp 437 994 5433
intro 5434
dne 5435
intro 5436
gen 5437
gen 5438
mp 595 5379 5439
intro 5440
+ 111 471
+ 5442 729
+ 5103 731
= 5443 5444
imp 5445 83
all 5446
imp 5447 83
imp 5448 83
all 5449
imp 5450 83
+ 126 728
+ 5452 1707
+ 5117 1709
= 5453 5454
imp 5455 83
all 5456
imp 5457 83
imp 5458 83
all 5459
imp 5460 83
* 728 17
+ 5442 5462
= 5463 5444
imp 5464 83
all 5465
imp 5466 83
spec 5459 5 994
spec 5465 1 994
= 5463 1
+ 17 574
+ 471 5462
+ 111 5472
= 5473 1
+ 17 575
+ 111 3101
= 5476 1
* 1 471
+ 5478 564
+ 5103 729
= 1 5480
= 5480 1
+ 564 5478
* 5 728
+ 5103 5484
= 5485 1
+ 5478 111
+ 17 5487
+ 5484 1
+ 111 5489
+ 5484 112
= 5490 5491
+ 126 8
+ 5 127
= 5493 5494
all 5495
spec 34 17 994
spec 5496 5478 5497
spec 5492 111 5498
+ 111 5478
+ 17 5500
+ 126 5484
+ 111 5502
= 5503 112
spec 4865 5478 4866
refl 5501
law 5506
subst 5504 5500 5487 5505 5507
+ 111 127
= 5104 5509
+ 1341 1
= 5511 5493
all 5512
spec 23 17 994
spec 5513 111 5514
spec 5510 5478 5515
subst 5486 5501 5488 5508 5516
subst 5486 5488 5479 5499 5517
= 5480 5104
* 1 728
= 731 5520
spec 66 471 994
spec 5521 1 5522
refl 566
law 5524
subst 5519 565 5478 5523 5525
subst 5482 5483 5479 5518 5526
subst 5481 566 5479 5527 5525
= 5476 112
= 3101 1
= 3101 127
refl 575
law 5532
subst 5531 565 5478 5523 5533
subst 5530 5500 5487 5505 5534
refl 5475
law 5536
subst 5529 575 5487 5535 5537
subst 5477 5488 5479 5499 5538
subst 5477 5479 566 5528 5539
= 5473 112
refl 5471
law 5542
subst 5541 574 575 994 5543
subst 5474 5475 566 5540 5544
* 5 471
+ 5546 561
= 1 5473
+ 5546 126
+ 17 5549
* 17 728
+ 5551 1
+ 111 5552
+ 5551 112
= 5553 5554
spec 5496 5546 5497
spec 5555 126 5556
= 5472 1
+ 126 5546
spec 4519 5546 4520
= 5472 1227
spec 5521 5 5522
refl 574
law 5563
subst 5561 562 5546 5562 5564
subst 5558 5559 5549 5560 5565
subst 5541 574 5549 5566 5543
subst 5474 5550 5547 5557 5567
subst 5548 5471 5547 5568 5543
+ 561 5546
+ 5442 5551
= 5571 1
+ 17 5559
+ 471 5551
+ 111 5574
= 5575 112
refl 5573
law 5577
subst 5576 5559 5549 5560 5578
+ 5442 1
+ 111 1227
= 5580 5581
spec 5513 126 5514
spec 5582 5546 5583
subst 5572 5573 5550 5579 5584
subst 5572 5550 5547 5557 5585
= 5463 5580
refl 563
law 5588
subst 5587 562 5546 5562 5589
subst 5470 5570 5547 5586 5590
subst 5470 5547 5471 5569 5591
subst 5470 5471 566 5545 5592
mp 567 5469 5593
intro 5594
mp 5467 5468 5595
intro 5596
mp 5461 994 5597
intro 5598
gen 5599
mp 578 994 5600
intro 5601
dne 5602
mp 5451 994 5603
intro 5604
gen 5605
mp 581 994 5606
intro 5607
dne 5608
intro 5609
gen 5610
gen 5611
gen 5612
gen 5613
mp 592 5441 5614
intro 5615
= 5472 732
imp 5617 83
all 5618
imp 5619 83
spec 4091 5 994
spec 5618 1 994
= 5471 5475
+ 1 5472
+ 1 3101
= 5624 5625
= 5472 3101
imp 5626 5627
+ 1 4477
= 5629 13
= 4477 5
imp 5630 5631
all 5632
spec 46 574 994
spec 5633 575 5634
spec 5628 17 5635
= 1 5476
subst 5637 5475 5479 5539 5537
subst 5482 5479 5475 5638 5527
subst 5470 566 5475 5639 994
= 1 5463
subst 5641 563 5547 5591 5589
subst 5474 5547 563 5642 5568
subst 5474 563 5475 5640 5643
mp 5623 5636 5644
mp 576 5622 5645
intro 5646
mp 5620 5621 5647
intro 5648
mp 4093 994 5649
intro 5650
gen 5651
mp 569 994 5652
intro 5653
dne 5654
mp 739 994 5655
intro 5656
gen 5657
mp 572 994 5658
intro 5659
dne 5660
intro 5661
gen 5662
gen 5663
gen 5664
gen 5665
mp 587 5616 5666
intro 5667
+ 147 1
= 5669 17
imp 5670 83
all 5671
imp 5672 83
= 112 147
imp 5674 83
all 5675
imp 5676 83
= 127 145
imp 5678 83
all 5679
imp 5680 83
= 146 5
imp 5682 83
all 5683
imp 5684 83
imp 5685 4944
imp 5681 5686
imp 107 1430
imp 1231 5688
all 5689
spec 124 17 994
spec 5690 70 5691
spec 5687 5 5692
= 127 442
imp 5694 83
all 5695
imp 5696 83
imp 219 5697
spec 555 17 994
spec 5698 1 5699
spec 3863 1 3864
spec 96 1 994
mp 96 5701 5702
subst 190 0 1 994 2121
mp 190 994 5704
intro 5705
mp 2975 5703 5706
mp 219 5700 5707
mp 5677 5693 5708
imp 5397 5685
spec 109 70 994
spec 5710 5 5711
mp 435 5712 994
mp 5673 5709 5713
intro 5714
= 147 309
subst 5716 1 0 994 5416
subst 5397 3641 0 5421 5717
subst 513 70 0 5718 5417
mp 265 994 5719
intro 5720
mp 191 5715 5721
mp 116 994 5722
intro 5723
gen 5724
mp 437 994 5725
intro 5726
dne 5727
intro 5728
intro 5729
gen 5730
gen 5731
mp 560 5668 5732
intro 5733
* 17 51
+ 5735 1
= 5736 69
imp 5737 83
all 5738
imp 5739 83
= 25 5735
imp 5741 83
all 5742
imp 5743 83
* 111 51
= 112 5745
imp 5746 83
all 5747
imp 5748 83
+ 5745 1
= 5750 5
imp 5751 83
all 5752
imp 5753 83
imp 5754 120
imp 5749 5755
* 5 51
spec 5096 5757 5097
spec 5756 59 5758
= 5 5757
imp 513 120
spec 109 5 994
spec 5761 5757 5762
= 1 5735
spec 53 5 994
refl 5757
law 5766
subst 5764 5757 5 5765 5767
mp 5760 5763 5768
mp 5744 5759 5769
= 25 17
imp 5771 83
all 5772
imp 5773 83
= 5750 147
imp 5775 83
all 5776
imp 5777 83
imp 219 5778
imp 5152 5779
= 146 442
imp 5781 83
all 5782
imp 5783 83
imp 107 5784
imp 5156 5785
all 5786
= 1227 111
imp 5788 83
all 5789
imp 5790 83
+ 3696 1
= 5792 147
imp 5793 83
all 5794
imp 5795 83
imp 107 5796
imp 5791 5797
all 5798
all 5799
spec 156 5 994
spec 5800 5 5801
spec 5787 51 5802
spec 5780 1 5803
spec 91 5 994
mp 5774 5804 5805
mp 219 5806 994
mp 5740 5770 5807
intro 5808
gen 5809
gen 5810
mp 556 5734 5811
intro 5812
= 5669 126
imp 5814 83
imp 274 5815
imp 5816 83
imp 5817 83
all 5818
imp 5819 83
imp 270 5820
imp 5821 83
imp 3294 5822
imp 5823 83
imp 5824 83
all 5825
imp 2298 83
imp 249 5827
imp 5828 83
imp 5829 83
all 5830
imp 5831 83
imp 297 5832
imp 5833 83
imp 293 5834
imp 5835 83
imp 5836 83
all 5837
imp 5838 83
spec 305 17 994
spec 5839 5 5840
= 443 3277
imp 5842 83
all 5843
imp 5844 83
imp 5845 83
all 5846
imp 5847 83
spec 5846 1 994
+ 111 3641
= 4420 5850
spec 540 0 994
= 426 1
+ 147 17
= 5854 1
+ 126 5387
= 1 5856
= 5856 1
= 5856 127
refl 5850
law 5860
subst 5859 3641 0 5421 5861
subst 5858 4368 111 4370 5862
subst 5857 5850 111 5863 5861
= 146 471
imp 5865 83
imp 506 5866
imp 5867 83
imp 5868 83
all 5869
imp 5870 83
imp 3318 5871
imp 5872 83
imp 3612 5873
imp 5874 83
imp 3313 1929
= 3319 471
imp 5877 83
all 5878
imp 5879 83
imp 5880 83
imp 274 5881
imp 5882 83
imp 3318 5883
imp 5884 83
imp 5876 5885
imp 5886 83
imp 5887 5814
imp 5875 5888
imp 692 265
= 5792 728
imp 5891 83
imp 3449 5892
imp 5893 83
imp 5894 83
all 5895
imp 5896 83
imp 698 5897
imp 5898 83
imp 5890 5899
imp 5900 83
imp 692 2285
= 716 728
imp 5903 83
all 5904
imp 5905 83
imp 5906 83
imp 506 5907
imp 5908 83
imp 698 5909
imp 5910 83
imp 5902 5911
imp 5912 83
imp 5913 508
imp 5901 5914
all 5915
= 276 1361
imp 5917 83
imp 274 5918
imp 5919 83
imp 5920 83
all 5921
imp 5922 83
imp 270 5923
imp 5924 83
imp 266 5925
imp 5926 83
= 1 728
imp 264 5928
= 310 1361
imp 5930 83
all 5931
imp 5932 83
imp 5933 83
imp 249 5934
imp 5935 83
imp 270 5936
imp 5937 83
imp 5929 5938
imp 5939 83
= 250 728
imp 5940 5941
imp 5927 5942
all 5943
all 5944
spec 536 111 994
spec 5945 17 5946
spec 5916 1 5947
spec 5889 5 5948
mp 5824 5949 994
mp 764 5950 994
subst 5855 111 5850 5864 5951
+ 2696 5
= 1 5854
= 5854 42
refl 333
law 5956
subst 5955 70 2696 5407 5957
subst 5954 333 5953 5958 5957
+ 5 2696
spec 2570 2696 2571
= 426 25
refl 4420
law 5963
subst 5962 70 2696 5407 5964
subst 5853 5960 5953 5961 5965
subst 5853 5953 333 5959 5966
subst 5853 333 5850 5952 5967
mp 5851 5852 5968
intro 5969
mp 542 5849 5970
intro 5971
mp 5848 994 5972
intro 5973
gen 5974
mp 5826 5841 5975
intro 5976
dne 5977
intro 5978
gen 5979
gen 5980
gen 5981
mp 549 5813 5982
intro 5983
imp 3313 264
+ 497 1
= 5986 471
imp 5987 83
imp 506 5988
imp 5989 83
imp 5990 83
all 5991
imp 5992 83
imp 3318 5993
imp 5994 83
imp 5985 5995
imp 5996 83
imp 5887 280
imp 5997 5998
imp 3318 5999
imp 5913 511
imp 5901 6001
imp 698 6002
all 6003
imp 5941 83
imp 249 6005
imp 6006 83
imp 5940 6007
imp 5927 6008
imp 270 6009
all 6010
all 6011
spec 530 111 994
spec 6012 17 6013
spec 6004 5 6014
spec 6000 1 6015
mp 270 6016 3915
mp 287 6017 994
mp 321 6018 994
mp 251 994 994
intro 6020
intro 6021
mp 253 6019 6022
intro 6023
dne 6024
mp 251 994 6025
intro 6026
+ 275 5
= 6028 1
spec 3 1 994
= 6028 13
= 275 1
= 275 2696
refl 69
law 6034
subst 6033 17 0 994 6035
subst 6032 675 0 4372 6036
refl 250
law 6038
subst 6031 69 0 6037 6039
subst 6029 2 1 6030 6040
subst 6029 1 111 3926 6041
mp 251 994 6042
intro 6043
mp 3667 6027 6044
intro 6045
dne 6046
intro 6047
intro 6048
gen 6049
gen 6050
gen 6051
gen 6052
mp 537 5984 6053
intro 6054
mp 284 994 994
intro 6056
intro 6057
mp 286 994 6058
intro 6059
dne 6060
mp 270 6061 994
= 6028 126
imp 6063 83
imp 3067 6064
imp 6065 83
* 471 126
+ 6067 1
= 6068 728
imp 6069 83
imp 3449 6070
imp 6071 83
= 5 17
imp 6073 83
imp 5211 6074
+ 497 5
= 6076 471
imp 6077 83
imp 702 6078
imp 6079 83
+ 6067 17
= 6081 728
imp 6082 83
imp 3962 6083
imp 6084 83
imp 3706 3758
imp 6085 6086
= 470 1361
imp 6088 83
all 6089
imp 6090 83
* 728 471
+ 6092 111
= 6093 1361
imp 6094 83
imp 6091 6095
imp 6096 83
= 471 5
imp 6098 5212
imp 6099 83
imp 3729 6100
imp 6097 6101
all 6102
* 1361 728
+ 6104 17
= 6105 3462
imp 6106 83
imp 3740 6107
imp 6108 83
= 728 5
imp 6110 514
imp 6111 83
imp 3755 6112
imp 6109 6113
all 6114
all 6115
spec 3787 111 3804
spec 6116 5 6117
spec 6103 1 6118
spec 6087 17 6119
mp 6080 6120 994
mp 3679 6121 994
mp 6073 994 994
intro 6123
intro 6124
mp 6075 6122 6125
intro 6126
dne 6127
subst 6072 5 17 6128 994
intro 6129
mp 3679 6130 3820
mp 502 994 6131
intro 6132
gen 6133
mp 3672 994 6134
intro 6135
dne 6136
intro 6137
mp 3673 6138 3834
intro 6139
mp 3067 6140 3842
intro 6141
mp 3318 3855 994
mp 3676 6142 6143
intro 6144
mp 277 994 994
intro 6146
intro 6147
mp 279 994 6148
intro 6149
dne 6150
mp 277 6145 6151
intro 6152
mp 274 994 994
intro 6154
intro 6155
mp 279 994 6156
intro 6157
dne 6158
mp 274 6153 6159
intro 6160
mp 280 6161 994
mp 6066 994 6162
intro 6163
gen 6164
mp 282 6062 6165
intro 6166
dne 6167
intro 6168
intro 6169
intro 6170
gen 6171
gen 6172
gen 6173
gen 6174
mp 531 6055 6175
intro 6176
= 471 192
imp 6178 83
all 6179
spec 220 126 994
spec 3201 126 3206
mp 3191 6182 3216
intro 3818
intro 6184
mp 501 994 6185
intro 6186
dne 6187
mp 496 6183 6188
mp 698 6181 6189
= 126 17
imp 512 83
imp 6191 6192
imp 6193 83
= 470 6
imp 6195 83
all 6196
imp 6197 83
* 192 126
+ 6199 111
= 6200 728
imp 6201 83
imp 6198 6202
imp 6203 83
* 192 17
+ 6205 5
= 6206 728
imp 6207 83
imp 172 6208
imp 6209 83
= 112 471
imp 6211 83
all 6212
imp 6213 83
= 1344 5
imp 6215 83
all 6216
imp 6217 83
= 8 728
imp 6219 83
all 6220
imp 6221 83
imp 6222 3730
imp 6218 6223
spec 213 126 994
spec 6224 17 6225
= 492 167
imp 6227 83
all 6228
imp 6229 83
* 6 111
+ 6231 17
= 6232 1361
+ 58 126
= 6234 1361
imp 6235 1221
imp 6233 6236
imp 6230 6237
= 470 227
imp 6239 83
all 6240
imp 6241 83
* 167 5
+ 6243 111
= 6244 3462
* 167 1
+ 6246 471
= 6247 3462
imp 6248 203
imp 6245 6249
imp 6242 6250
all 6251
= 3691 469
imp 6253 83
all 6254
imp 6255 83
* 227 5
+ 6257 126
= 6258 3763
+ 232 17
= 6260 3763
imp 6261 203
imp 6259 6262
imp 6256 6263
all 6264
all 6265
= 478 3788
= 481 3788
imp 6268 203
imp 6267 6269
imp 476 6270
all 6271
all 6272
all 6273
v n11
= 478 6275
= 481 6275
imp 6277 203
imp 6276 6278
imp 476 6279
all 6280
all 6281
all 6282
all 6283
spec 490 728 994
spec 6284 1 6285
spec 6274 5 6286
spec 6266 111 6287
spec 6252 17 6288
spec 6238 126 6289
mp 172 6290 994
mp 6207 6291 994
mp 6201 6292 994
mp 5791 6226 6293
= 3691 167
imp 6295 83
all 6296
imp 6297 83
* 6 471
+ 6299 126
= 6300 1361
+ 58 17
= 6302 1361
imp 6303 6222
imp 6301 6304
imp 6298 6305
= 3714 227
imp 6307 83
all 6308
imp 6309 83
+ 6243 471
= 6311 3462
+ 6246 111
= 6313 3462
imp 6314 203
imp 6312 6315
imp 6310 6316
all 6317
s 1361
+ 6319 1
= 6320 469
imp 6321 83
all 6322
imp 6323 83
+ 6257 728
= 6325 3763
imp 6326 6262
imp 6324 6327
all 6328
all 6329
spec 6274 111 6286
spec 6330 5 6331
spec 6318 126 6332
spec 6306 17 6333
mp 6198 6334 994
mp 6201 6335 994
mp 6207 6336 994
mp 6214 6294 6337
mp 6191 994 6338
+ 6199 5
= 6200 6340
= 4864 42
imp 6342 6191
= 4518 13
imp 6344 6098
all 6345
spec 46 111 994
spec 6346 5 6347
spec 6343 6199 6348
= 6300 1
= 1361 1
= 6232 6302
refl 126
law 6353
subst 2285 126 17 6338 6354
refl 6206
law 6356
subst 6352 17 126 6355 6357
= 1 6232
subst 6359 6206 728 994 6357
subst 6351 6206 6340 6358 6360
subst 6350 728 6340 6361 994
mp 6341 6349 6362
mp 512 6339 6363
intro 6364
intro 6365
mp 6207 994 994
intro 6367
intro 6368
mp 6209 994 6369
intro 6370
dne 6371
mp 6207 6366 6372
intro 6373
mp 172 994 994
intro 6375
intro 6376
mp 6209 994 6377
intro 6378
dne 6379
mp 172 6374 6380
intro 6381
+ 5404 17
= 6383 1361
imp 6384 83
imp 2754 6385
imp 6386 83
subst 6387 471 192 994 994
mp 6210 6382 6388
intro 6389
mp 6201 994 994
intro 6391
intro 6392
mp 6203 994 6393
intro 6394
dne 6395
mp 6201 6390 6396
intro 6397
mp 6198 994 994
intro 6399
intro 6400
mp 6203 994 6401
intro 6402
dne 6403
mp 6198 6398 6404
intro 6405
= 3691 5
imp 6407 83
all 6408
imp 6409 83
+ 5478 126
= 6411 1361
imp 6412 83
imp 6410 6413
imp 6414 83
subst 6415 471 192 994 994
mp 6204 6406 6416
mp 6194 994 6417
intro 6418
gen 6419
mp 6180 6190 6420
intro 6421
dne 6422
intro 6423
intro 6424
gen 6425
gen 6426
gen 6427
gen 6428
gen 6429
gen 6430
mp 524 6177 6431
intro 6432
* 472 17
+ 6434 126
s 6435
+ 6436 1
= 6437 6435
imp 6438 83
all 6439
imp 6440 83
spec 180 478 994
* 472 5
+ 6443 111
+ 6444 1
= 6445 6435
imp 6446 83
all 6447
imp 6448 83
= 6437 6444
imp 6450 83
all 6451
imp 6452 83
* 3713 111
+ 6454 471
s 6455
+ 6456 1
* 3713 17
+ 6458 126
= 6457 6459
imp 6460 83
all 6461
imp 6462 83
+ 6459 1
= 6464 5
imp 6465 83
all 6466
imp 6467 83
= 6457 5
imp 6469 83
all 6470
imp 6471 83
imp 6468 6472
imp 6463 6473
* 6319 126
+ 6475 728
s 6476
+ 6477 1
= 6478 17
imp 6479 83
all 6480
imp 6481 83
= 6478 5
imp 6483 83
all 6484
imp 6485 83
imp 107 6486
imp 6482 6487
all 6488
s 478
spec 124 6490 994
spec 6489 481 6491
spec 6474 478 6492
+ 6434 472
+ 6494 1
= 6495 6444
imp 6496 83
all 6497
imp 6498 83
= 6437 6494
imp 6500 83
all 6501
imp 6502 83
+ 6454 3713
= 6457 6504
imp 6505 83
all 6506
imp 6507 83
+ 6504 1
= 6509 5
imp 6510 83
all 6511
imp 6512 83
imp 6513 6472
imp 6508 6514
+ 477 469
spec 6489 6516 6491
spec 6515 481 6517
+ 6434 469
+ 6519 1
= 6520 6494
imp 6521 83
all 6522
imp 6523 83
= 6437 6519
imp 6525 83
all 6526
imp 6527 83
+ 6454 472
= 6457 6529
imp 6530 83
all 6531
imp 6532 83
+ 6529 1
= 6534 5
imp 6535 83
all 6536
imp 6537 83
imp 6538 6472
imp 6533 6539
+ 477 227
spec 6489 6541 6491
spec 6540 6516 6542
= 6490 6541
= 6436 1
imp 6545 6472
spec 109 6490 994
spec 6546 6541 6547
= 1 6519
addS 477 111
law 6550
refl 6541
law 6552
subst 6549 6541 6490 6551 6553
mp 6544 6548 6554
mp 6528 6543 6555
+ 6434 1
= 6557 6434
imp 6558 83
all 6559
imp 6560 83
+ 6454 1
= 6562 6454
imp 6563 83
all 6564
imp 6565 83
+ 6454 5
= 6534 6567
imp 6568 83
all 6569
imp 6570 83
imp 6410 6571
imp 6566 6572
+ 6475 1
= 6574 6475
imp 6575 83
all 6576
imp 6577 83
+ 6475 17
+ 6579 1
+ 6475 5
= 6580 6581
imp 6582 83
all 6583
imp 6584 83
imp 107 6585
imp 6578 6586
all 6587
s 3462
* 6589 471
+ 6590 1
= 6591 111
imp 6592 83
all 6593
imp 6594 83
+ 6590 17
+ 6596 1
= 6597 134
imp 6598 83
all 6599
imp 6600 83
imp 107 6601
imp 6595 6602
all 6603
all 6604
spec 143 477 994
spec 6605 477 6606
spec 6588 227 6607
spec 6573 469 6608
spec 91 477 994
mp 6561 6609 6610
mp 476 6611 994
mp 6524 6556 6612
mp 6503 6518 6613
+ 6443 1
= 6615 6444
imp 6616 83
all 6617
imp 6618 83
= 6495 6443
imp 6620 83
all 6621
imp 6622 83
= 6509 6458
imp 6624 83
all 6625
imp 6626 83
+ 6458 1
= 6628 5
imp 6629 83
all 6630
imp 6631 83
imp 6632 6513
imp 6627 6633
+ 6475 6319
+ 6635 1
= 6636 17
imp 6637 83
all 6638
imp 6639 83
= 6636 5
imp 6641 83
all 6642
imp 6643 83
imp 107 6644
imp 6640 6645
all 6646
spec 124 6516 994
spec 6647 480 6648
spec 6634 481 6649
* 472 167
+ 6651 1
= 6652 6443
imp 6653 83
all 6654
imp 6655 83
= 6495 6651
imp 6657 83
all 6658
imp 6659 83
* 3713 227
= 6509 6661
imp 6662 83
all 6663
imp 6664 83
+ 6661 1
= 6666 5
imp 6667 83
all 6668
imp 6669 83
imp 6670 6513
imp 6665 6671
* 469 6
spec 6647 6673 6648
spec 6672 480 6674
= 6516 6673
= 6494 1
imp 6677 6513
spec 109 6516 994
spec 6678 6673 6679
= 1 6651
mulS 469 5
law 6682
refl 6673
law 6684
subst 6681 6673 6516 6683 6685
mp 6676 6680 6686
mp 6660 6675 6687
= 3691 472
imp 6689 83
all 6690
imp 6691 83
= 3714 3713
imp 6693 83
all 6694
imp 6695 83
* 3713 5
= 6666 6697
imp 6698 83
all 6699
imp 6700 83
imp 2754 6701
imp 6696 6702
= 6320 6319
imp 6704 83
all 6705
imp 6706 83
* 6319 17
+ 6708 1
* 6319 5
= 6709 6710
imp 6711 83
all 6712
imp 6713 83
imp 107 6714
imp 6707 6715
all 6716
+ 6589 1
= 6718 111
imp 6719 83
all 6720
imp 6721 83
* 6589 17
+ 6723 1
= 6724 147
imp 6725 83
all 6726
imp 6727 83
imp 107 6728
imp 6722 6729
all 6730
all 6731
spec 156 469 994
spec 6732 469 6733
spec 6717 6 6734
spec 6703 1 6735
spec 91 469 994
mp 6692 6736 6737
mp 185 6738 994
mp 6656 6688 6739
mp 6623 6650 6740
= 481 481
spec 6617 17 994
refl 481
law 6744
mp 6742 6743 6745
intro 6746
mp 6619 6741 6747
mp 6499 6614 6748
mp 6453 6493 6749
= 481 478
= 6444 1
imp 6752 6468
spec 109 481 994
spec 6753 478 6754
= 1 6435
refl 478
law 6757
subst 6756 478 471 994 6758
subst 6752 471 478 6759 994
mp 6751 6755 6760
mp 6449 6750 6761
mp 6441 6442 6762
intro 6763
mp 185 6764 2788
intro 6765
dne 6766
intro 6767
intro 6768
intro 6769
gen 6770
gen 6771
gen 6772
gen 6773
gen 6774
gen 6775
mp 491 6433 6776
intro 6777
imp 355 83
spec 209 1 994
spec 208 5 6780
mp 203 6781 2077
spec 5761 1 5762
subst 355 1 5 994 1463
mp 103 6783 6784
mp 107 994 6785
intro 6786
mp 6779 6782 6787
intro 6788
gen 6789
gen 6790
mp 468 6778 6791
intro 6792
= 643 4976
imp 6794 83
all 6795
imp 6796 83
imp 6797 83
all 6798
imp 6799 83
= 3101 3982
imp 6801 83
all 6802
imp 6803 83
imp 6804 83
all 6805
imp 6806 83
spec 6805 1 994
= 445 443
spec 6795 5 994
+ 126 3696
= 1 6811
refl 443
law 6813
subst 6812 443 445 994 6814
mp 6809 6810 6815
intro 6816
mp 6797 6808 6817
intro 6818
mp 6807 994 6819
intro 6820
gen 6821
mp 448 994 6822
intro 6823
dne 6824
mp 6800 994 6825
intro 6826
gen 6827
mp 451 994 6828
intro 6829
dne 6830
intro 6831
gen 6832
gen 6833
gen 6834
mp 465 6793 6835
intro 6836
= 444 111
imp 6838 83
all 6839
imp 6840 83
+ 111 145
= 444 6842
imp 6843 83
all 6844
imp 6845 83
= 444 145
imp 6847 83
all 6848
imp 6849 83
= 565 1341
imp 6851 83
all 6852
imp 6853 83
= 565 126
imp 6855 83
all 6856
imp 6857 83
imp 6854 6858
imp 1701 6859
= 731 18
imp 6861 83
all 6862
imp 6863 83
= 731 17
imp 6865 83
all 6866
imp 6867 83
imp 6864 6868
imp 1721 6869
all 6870
spec 424 111 994
spec 6871 17 6872
spec 6860 147 6873
= 147 147
spec 6848 5 994
refl 147
law 6877
mp 6875 6876 6878
intro 6879
mp 6850 6874 6880
= 309 426
spec 6844 1 994
= 442 1
= 1 6842
refl 426
law 6886
subst 6885 426 427 994 6887
+ 0 442
= 1 6889
= 6889 1
+ 0 5404
spec 3 5404 994
= 6889 2
* 1 126
= 444 6895
spec 66 111 994
spec 6896 1 6897
refl 427
law 6899
subst 6894 309 5404 6898 6900
subst 6891 6892 5404 6893 6901
subst 6890 427 5404 6902 6900
subst 6884 5404 427 6903 6898
subst 6884 427 426 6888 6904
mp 6882 6883 6905
intro 6906
mp 6846 6881 6907
mp 6841 994 6908
intro 6909
gen 6910
mp 430 994 6911
intro 6912
dne 6913
mp 407 994 6914
intro 6915
gen 6916
mp 433 994 6917
intro 6918
dne 6919
intro 6920
gen 6921
gen 6922
mp 441 6837 6923
intro 6924
= 309 5005
imp 6926 83
all 6927
imp 6928 83
= 444 17
imp 6930 83
all 6931
imp 6932 83
= 444 18
imp 6934 83
all 6935
imp 6936 83
imp 6937 928
imp 6933 6938
= 565 17
imp 6940 83
all 6941
imp 6942 83
= 565 18
imp 6944 83
all 6945
imp 6946 83
imp 6947 1701
imp 6943 6948
all 6949
spec 419 17 994
spec 6950 1 6951
spec 6939 5 6952
mp 415 6953 994
spec 2570 1 2571
subst 928 8 13 6955 994
mp 6929 6954 6956
intro 6957
intro 6958
gen 6959
gen 6960
gen 6961
mp 425 6925 6962
intro 6963
= 444 596
imp 6965 83
all 6966
= 565 111
imp 6968 83
all 6969
imp 6970 83
+ 5306 1
= 6972 126
imp 6973 83
all 6974
imp 6975 83
refl 17
law 6977
subst 307 17 0 994 6978
spec 86 126 994
subst 1721 0 17 6979 6980
intro 6981
= 112 0
imp 6983 83
all 6984
imp 6985 83
spec 402 17 994
+ 0 126
= 5104 6988
imp 6989 83
all 6990
imp 6991 83
+ 0 5
= 5511 6993
imp 6994 83
all 6995
imp 6996 83
= 127 0
imp 6998 83
all 6999
imp 7000 83
imp 6997 7001
+ 5168 1
= 7003 18
imp 7004 83
all 7005
imp 7006 83
imp 7007 1231
all 7008
spec 165 17 994
spec 7009 0 7010
spec 7002 111 7011
= 6972 6988
imp 7013 83
all 7014
imp 7015 83
= 5104 5306
imp 7017 83
all 7018
imp 7019 83
+ 471 126
= 5118 7021
imp 7022 83
all 7023
imp 7024 83
+ 7021 1
= 7026 5
imp 7027 83
all 7028
imp 7029 83
imp 7030 5130
imp 7025 7031
+ 0 111
spec 5145 596 5146
spec 7032 7033 7034
= 564 596
= 5103 1
imp 7037 5130
spec 109 564 994
spec 7038 596 7039
= 1 5306
spec 4865 17 4866
refl 596
law 7043
subst 7041 596 564 7042 7044
mp 7036 7040 7045
mp 7020 7035 7046
= 127 6988
imp 7048 83
all 7049
imp 7050 83
= 7026 471
imp 7052 83
all 7053
imp 7054 83
imp 1430 7030
imp 7055 7056
+ 728 471
+ 7058 1
= 7059 17
imp 7060 83
all 7061
imp 7062 83
= 7059 5
imp 7064 83
all 7065
imp 7066 83
imp 107 7067
imp 7063 7068
all 7069
spec 124 596 994
spec 7070 111 7071
spec 7057 7033 7072
mp 6976 7073 994
= 111 7033
imp 3707 1430
spec 109 111 994
spec 7076 7033 7077
= 1 6988
spec 3 111 994
refl 7033
law 7081
subst 7079 7033 111 7080 7082
mp 7075 7078 7083
mp 7051 7074 7084
mp 7016 7047 7085
mp 6992 7012 7086
mp 6986 6987 7087
mp 264 6982 7088
intro 7089
= 3702 126
imp 7091 83
all 7092
imp 7093 83
= 6972 562
imp 7095 83
all 7096
imp 7097 83
= 7026 5462
imp 7099 83
all 7100
imp 7101 83
+ 5462 1
= 7103 5
imp 7104 83
all 7105
imp 7106 83
imp 7107 7030
imp 7102 7108
spec 7070 444 7071
spec 7109 111 7110
= 596 444
= 5306 1
imp 7113 7030
spec 109 596 994
spec 7114 444 7115
= 1 562
refl 444
law 7118
subst 7117 444 596 994 7119
mp 7112 7116 7120
mp 7098 7111 7121
= 5792 126
imp 7123 83
all 7124
imp 7125 83
= 3702 3696
imp 7127 83
all 7128
imp 7129 83
= 7103 3719
imp 7131 83
all 7132
imp 7133 83
+ 3719 1
= 7135 5
imp 7136 83
all 7137
imp 7138 83
imp 7139 7107
imp 7134 7140
+ 4476 1
= 7142 17
imp 7143 83
all 7144
imp 7145 83
= 7142 5
imp 7147 83
all 7148
imp 7149 83
imp 107 7150
imp 7146 7151
all 7152
spec 124 444 994
spec 7153 442 7154
spec 7141 111 7155
= 1344 728
imp 7157 83
all 7158
imp 7159 83
= 7103 729
imp 7161 83
all 7162
imp 7163 83
imp 107 7164
imp 7160 7165
= 1368 1361
imp 7167 83
all 7168
imp 7169 83
+ 4484 1
= 7171 1707
imp 7172 83
all 7173
imp 7174 83
imp 107 7175
imp 7170 7176
all 7177
= 4829 111
imp 7179 83
all 7180
imp 7181 83
+ 4481 1
= 7183 147
imp 7184 83
all 7185
imp 7186 83
imp 107 7187
imp 7182 7188
all 7189
all 7190
spec 156 126 994
spec 7191 126 7192
spec 7178 1 7193
spec 7166 5 7194
spec 91 126 994
mp 5166 7195 7196
mp 203 7197 2077
mp 7130 7156 7198
= 442 111
= 3696 1
imp 7201 7139
spec 109 442 994
spec 7202 111 7203
mp 7200 7204 994
mp 7126 7199 7205
mp 7094 7122 7206
mp 6976 7090 7207
mp 6971 994 7208
intro 7209
= 731 126
imp 7211 83
all 7212
imp 7213 83
spec 7212 1 994
= 4976 5306
+ 1 729
= 7217 4864
= 729 126
imp 7218 7219
+ 1 4484
= 7221 13
= 4484 5
imp 7222 7223
all 7224
spec 46 565 994
spec 7225 111 7226
spec 7220 126 7227
= 730 1
+ 3696 565
+ 3719 729
= 7231 1
* 471 25
* 728 134
= 7234 1
= 7234 731
refl 7233
law 7237
subst 7236 25 5 994 7238
subst 7235 562 5306 994 7239
= 1 7234
* 728 112
+ 3719 731
= 7242 7243
* 1361 8
+ 1707 1709
= 7245 7246
all 7247
spec 74 471 994
spec 7248 17 7249
spec 7244 1 7250
subst 7241 7233 7230 7251 7238
subst 7232 7233 5306 7240 7252
= 730 7217
= 1 3719
refl 3696
law 7256
subst 7255 3696 126 994 7257
refl 4976
law 7259
subst 7254 126 3696 7258 7260
subst 7229 7230 5306 7253 7261
mp 7216 7228 7262
mp 6968 7215 7263
intro 7264
mp 7214 994 7265
intro 7266
gen 7267
mp 106 994 7268
intro 7269
dne 7270
mp 6971 994 7271
intro 7272
mp 199 7210 7273
intro 7274
dne 7275
mp 6971 994 7276
intro 7277
gen 7278
mp 6967 994 7279
intro 7280
dne 7281
mp 6933 994 7282
intro 7283
gen 7284
mp 406 994 7285
intro 7286
dne 7287
intro 7288
intro 7289
gen 7290
gen 7291
gen 7292
mp 420 6964 7293
intro 7294
spec 212 0 2111
mp 401 7296 994
mp 96 7297 5702
intro 7298
gen 7299
mp 403 7295 7300
intro 7301
spec 1800 1 994
subst 327 5 383 994 2333
= 2677 1
= 2680 1
+ 1 55
= 2683 8
spec 56 1 994
refl 7307
law 7310
subst 7308 55 1 7309 7311
+ 1 2514
= 2680 7313
refl 2554
law 7315
subst 7314 55 1 7309 7316
subst 7306 7307 383 7312 7317
spec 2555 1 2561
subst 7305 2554 383 7318 7319
= 843 64
subst 7321 353 2467 2612 2871
subst 2791 2553 383 7320 7322
subst 2791 383 5 7304 7323
mp 388 7303 7324
intro 7325
mp 1802 994 7326
intro 7327
gen 7328
mp 386 994 7329
intro 7330
dne 7331
intro 7332
mp 392 994 7333
spec 870 1 994
subst 2869 365 5 994 2871
subst 513 365 383 7323 7336
mp 384 7335 7337
intro 7338
mp 872 994 7339
intro 7340
gen 7341
mp 390 994 7342
intro 7343
dne 7344
intro 7345
mp 393 7334 7346
intro 7347
gen 7348
mp 397 7302 7349
intro 7350
= 8 51
imp 7352 83
all 7353
imp 7354 83
spec 212 51 2111
spec 351 1 994
spec 350 51 7357
mp 374 994 994
intro 7359
intro 7360
mp 376 994 7361
intro 7362
dne 7363
spec 225 51 994
mp 360 7364 7365
mp 364 994 994
intro 7367
intro 7368
mp 372 7366 7369
intro 7370
dne 7371
mp 364 7358 7372
mp 7355 7356 7373
mp 219 7374 5707
intro 7375
intro 7376
gen 7377
gen 7378
mp 382 7351 7379
intro 7380
+ 2573 1
= 7382 2569
imp 7383 83
all 7384
imp 7385 83
= 5511 18
imp 7387 83
all 7388
imp 7389 83
imp 7390 1133
all 7391
spec 165 5 994
spec 7392 1 7393
spec 163 51 7394
= 168 2569
imp 7396 83
all 7397
imp 7398 83
= 7382 167
imp 7400 83
all 7401
imp 7402 83
+ 111 51
+ 7404 1
= 7405 227
imp 7406 83
all 7407
imp 7408 83
= 7405 5
imp 7410 83
all 7411
imp 7412 83
imp 2754 7413
imp 7409 7414
+ 126 51
+ 7416 1
= 7417 17
imp 7418 83
all 7419
imp 7420 83
= 7417 5
imp 7422 83
all 7423
imp 7424 83
imp 107 7425
imp 7421 7426
all 7427
spec 124 2569 994
spec 7428 6 7429
spec 7415 2674 7430
= 2569 6
imp 2575 7413
spec 109 2569 994
spec 7433 6 7434
= 1 167
refl 6
law 7437
subst 7436 6 2468 2591 7438
subst 2575 2468 6 7439 2572
mp 7432 7435 7440
mp 7403 7431 7441
= 7 2569
imp 7443 83
all 7444
imp 7445 83
imp 185 2754
imp 6230 7447
spec 4953 192 4954
spec 7448 2674 7449
mp 172 7450 994
= 192 2674
= 6 1
imp 7453 185
spec 109 192 994
spec 7454 2674 7455
= 1 2569
spec 15 1 994
spec 14 51 7458
refl 2674
law 7460
subst 7457 2674 215 7459 7461
= 2569 1
s 2100
= 2576 192
refl 7464
law 7466
subst 7465 2100 1 2116 7467
addS 1 0
law 7469
subst 7463 7464 192 7468 7470
subst 7457 2674 192 7471 7461
subst 7453 2674 215 7459 7472
subst 7453 215 2674 7462 7473
mp 7452 7456 7474
mp 7446 7451 7475
mp 7399 7442 7476
mp 7386 7395 7477
intro 7478
gen 7479
gen 7480
mp 352 7381 7481
intro 7482
= 250 126
imp 7484 83
imp 249 7485
imp 7486 83
imp 7487 83
all 7488
imp 7489 83
imp 7490 83
all 7491
imp 7492 83
imp 219 7493
spec 262 5 994
spec 7494 1 7495
mp 219 7496 5707
imp 321 83
all 7498
imp 7499 83
imp 5887 83
all 7501
imp 7502 83
spec 7501 1 994
imp 280 5887
imp 511 5913
all 7506
imp 6007 5940
all 7508
all 7509
spec 325 111 994
spec 7510 17 7511
spec 7507 5 7512
spec 7505 1 7513
mp 254 7514 994
mp 321 7504 7515
intro 7516
mp 7503 994 7517
intro 7518
gen 7519
mp 256 994 7520
intro 7521
dne 7522
mp 7500 994 7523
intro 7524
gen 7525
mp 259 7497 7526
intro 7527
dne 7528
mp 347 994 7529
intro 7530
= 5 5
imp 190 7532
+ 59 17
= 7534 17
imp 7535 83
all 7536
imp 7537 83
imp 7538 83
imp 185 7539
imp 7540 83
imp 219 7541
imp 7542 83
imp 7533 7543
imp 7544 83
spec 345 5 994
intro 2333
mp 7533 994 7547
spec 2976 1 2977
mp 219 7549 994
mp 2974 7550 5219
intro 7551
dne 7552
intro 7553
mp 7542 7548 7554
intro 7555
mp 7545 7546 7556
intro 7557
mp 347 994 7558
intro 7559
mp 191 7531 7560
intro 7561
dne 7562
gen 7563
gen 7564
mp 349 7483 7565
intro 7566
spec 2976 17 2977
= 215 167
imp 7569 83
all 7570
imp 7571 83
imp 185 219
imp 7572 7573
spec 3204 192 3205
spec 7574 17 7575
spec 3212 1 3213
mp 96 7577 5702
mp 225 7576 7578
mp 249 994 994
intro 7580
intro 7581
mp 253 994 7582
intro 7583
dne 7584
mp 249 7579 7585
mp 270 7568 7586
mp 3908 7587 6979
intro 7588
dne 7589
intro 7590
mp 308 994 7591
mp 249 994 7585
spec 312 5 994
mp 253 994 6022
intro 7595
dne 7596
mp 251 7594 7597
intro 7598
mp 314 7593 7599
intro 7600
intro 7601
mp 318 7592 7602
intro 7603
intro 7604
gen 7605
gen 7606
gen 7607
gen 7608
mp 326 7567 7609
intro 7610
imp 5826 83
imp 511 83
all 7613
imp 7614 83
imp 3318 7615
imp 7616 83
imp 3314 7617
imp 7618 83
imp 7619 83
all 7620
imp 7621 83
spec 7620 5 994
imp 280 5997
imp 511 5901
all 7625
imp 6007 5927
all 7627
all 7628
spec 291 111 994
spec 7629 17 7630
spec 7626 5 7631
spec 7624 1 7632
mp 254 7633 994
mp 287 7623 7634
intro 7635
mp 7622 994 7636
intro 7637
gen 7638
mp 256 994 7639
intro 7640
dne 7641
mp 7612 994 7642
intro 7643
gen 7644
mp 259 7497 7645
intro 7646
dne 7647
mp 304 994 7648
intro 7649
imp 190 2103
+ 3637 1
= 7652 17
imp 7653 83
imp 332 7654
imp 7655 83
imp 7656 83
all 7657
imp 7658 83
imp 219 7659
imp 7660 83
imp 7651 7661
imp 7662 83
spec 302 0 994
mp 7651 994 2122
mp 7660 7665 7554
intro 7666
mp 7663 7664 7667
intro 7668
mp 304 994 7669
intro 7670
mp 191 7650 7671
intro 7672
dne 7673
gen 7674
gen 7675
mp 306 7611 7676
intro 7677
mp 266 994 7591
spec 281 1 994
mp 254 7680 994
intro 7681
intro 7682
mp 284 7679 7683
intro 7684
intro 7685
gen 7686
gen 7687
gen 7688
gen 7689
mp 292 7678 7690
intro 7691
spec 220 1 994
mp 219 7693 994
imp 5820 83
all 7695
imp 7696 83
imp 5832 83
all 7698
imp 7699 83
subst 327 5 192 994 2333
= 7 167
imp 7702 83
all 7703
imp 7704 83
+ 6246 5
= 7706 126
imp 7707 83
all 7708
imp 7709 83
imp 7710 83
imp 7705 7711
imp 7712 83
imp 7713 83
all 7714
spec 244 1 994
spec 243 17 7716
= 7 469
imp 7718 83
all 7719
imp 7720 83
+ 6257 1
= 7722 471
imp 7723 83
imp 7721 7724
imp 7725 83
imp 7726 83
all 7727
imp 7728 83
imp 7729 83
all 7730
imp 7731 83
= 7 472
imp 7733 83
all 7734
imp 7735 83
+ 477 1
= 7737 728
imp 7738 83
imp 7736 7739
imp 7740 83
imp 7741 83
all 7742
imp 7743 83
imp 7744 83
all 7745
imp 7746 83
spec 7745 1 994
= 168 227
imp 7749 83
all 7750
imp 7751 83
imp 7752 7708
imp 7753 83
spec 7727 5 994
mp 7752 994 994
mp 7707 7756 994
intro 7757
mp 7754 7755 7758
intro 7759
mp 7729 7748 7760
intro 7761
mp 7747 994 7762
intro 7763
gen 7764
mp 7709 994 7765
intro 7766
dne 7767
intro 7768
mp 7710 994 994
intro 7770
intro 7771
mp 7712 994 7772
intro 7773
dne 7774
mp 7710 7769 7775
intro 7776
mp 7705 994 994
intro 7778
intro 7779
mp 7712 994 7780
intro 7781
dne 7782
mp 7705 7777 7783
intro 7784
mp 7713 7785 994
mp 7732 994 7786
intro 7787
gen 7788
mp 7715 7717 7789
intro 7790
dne 7791
subst 7700 192 5 7701 7792
mp 7697 994 7793
intro 7794
gen 7795
mp 195 7694 7796
intro 7797
dne 7798
intro 7799
gen 7800
gen 7801
mp 263 7692 7802
intro 7803
= 233 167
imp 7805 83
all 7806
imp 7807 83
imp 7808 83
imp 231 7809
imp 7810 83
imp 7811 83
all 7812
imp 7813 83
imp 243 7814
all 7815
= 7706 0
imp 7817 83
all 7818
imp 7819 83
imp 7820 83
imp 7705 7821
imp 7822 83
imp 7823 83
all 7824
imp 7825 83
ind 243
+ 58 0
= 7828 0
imp 7829 83
all 7830
imp 7831 83
imp 7832 83
imp 225 7833
imp 7834 83
spec 7824 0 994
spec 225 1 994
mp 225 994 7837
* 192 0
+ 7839 0
= 7840 0
spec 7830 0 994
* 6 0
+ 7843 0
= 7844 1
mul0 192
law 7846
add0 7839
law 7848
subst 7845 7839 0 7847 7849
mp 7841 7842 7850
intro 7851
mp 7832 7838 7852
intro 7853
mp 7835 7836 7854
intro 7855
mp 7826 7827 7856
+ 480 5
= 7858 227
imp 7859 83
all 7860
imp 7861 83
imp 7862 83
imp 7721 7863
imp 7864 83
imp 7865 83
all 7866
imp 7867 83
mp 237 994 994
intro 7869
intro 7870
mp 239 994 7871
intro 7872
dne 7873
* 472 1
+ 7875 5
= 7876 469
imp 7877 83
all 7878
imp 7879 83
imp 7880 83
imp 7736 7881
imp 7882 83
imp 7883 83
all 7884
imp 7885 83
= 6 227
imp 7887 83
s 167
+ 7889 1
= 7890 469
imp 7891 83
all 7892
imp 7893 83
+ 480 167
= 7895 227
imp 7896 83
all 7897
imp 7898 83
imp 7899 83
imp 7894 7900
imp 7901 83
spec 7884 6 994
= 168 469
imp 7904 83
all 7905
imp 7906 83
imp 2568 83
s 227
+ 7909 1
= 7910 5
imp 7911 83
all 7912
imp 7913 83
imp 7908 7914
imp 2754 7915
spec 209 6 994
spec 7916 227 7917
mp 7907 7918 994
mp 7888 7919 994
mp 7894 994 7920
+ 232 6
= 7922 167
spec 7897 1 994
+ 477 167
= 7925 1
s 233
+ 477 17
s 7928
= 7929 192
refl 7927
law 7931
subst 7930 233 17 994 7932
addS 232 5
law 7934
subst 7926 7927 167 7933 7935
mp 7923 7924 7936
intro 7937
mp 7899 7921 7938
intro 7939
mp 7902 7903 7940
intro 7941
mp 7886 994 7942
intro 7943
+ 480 0
= 7945 227
imp 7946 83
all 7947
imp 7948 83
imp 7949 83
imp 3195 7950
imp 7951 83
spec 7884 0 994
spec 225 111 994
mp 3195 994 7954
* 227 192
+ 7956 0
= 7957 167
spec 7947 192 994
+ 6673 0
= 7960 1
+ 232 227
= 6516 1
+ 64 1
+ 64 167
= 7964 7965
= 1 469
subst 7436 6 227 994 7438
refl 227
law 7969
subst 7967 227 6 7968 7970
+ 58 6
refl 7972
law 7973
subst 7966 6 227 7971 7974
subst 7963 7922 167 7936 7975
mulS 227 1
law 7977
add0 7956
law 7979
subst 7961 7956 7962 7978 7980
subst 7961 7962 167 7976 7981
mp 7958 7959 7982
intro 7983
mp 7949 7955 7984
intro 7985
mp 7952 7953 7986
intro 7987
mp 7886 994 7988
intro 7989
mp 7888 7944 7990
intro 7991
dne 7992
mp 7886 994 7993
intro 7994
gen 7995
mp 236 7874 7996
intro 7997
dne 7998
intro 7999
mp 231 994 994
intro 8001
intro 8002
mp 239 994 8003
intro 8004
dne 8005
mp 231 8000 8006
mp 7868 994 8007
intro 8008
gen 8009
mp 242 994 8010
intro 8011
dne 8012
intro 8013
gen 8014
mp 7816 7857 8015
gen 8016
mp 245 7804 8017
intro 8018
gen 7578
mp 226 8019 8020
intro 8021
spec 197 1 994
mp 191 8023 7552
intro 8024
gen 8025
mp 221 8022 8026
intro 8027
spec 4953 1 4954
spec 5007 5 8029
imp 514 2754
imp 120 8031
spec 209 5 994
spec 8032 1 8033
mp 107 8034 994
mp 186 8035 994
mp 185 8030 8036
mp 203 8037 994
mp 5032 5033 8038
intro 8039
dne 8040
intro 8041
intro 8042
gen 8043
gen 8044
mp 214 8028 8045
intro 8046
mp 191 8023 994
= 470 111
imp 8049 83
all 8050
imp 8051 83
spec 8050 1 994
+ 469 5
= 8054 1
= 1 132
refl 134
law 8057
subst 8056 134 17 994 8058
subst 307 17 134 8059 6978
= 8054 127
+ 51 1412
+ 111 192
+ 126 6
= 1 8064
= 8064 1
+ 111 215
+ 126 2468
= 8068 1
+ 51 112
+ 51 1341
= 8071 215
spec 4865 1 4866
refl 8070
law 8074
subst 8072 112 1412 8073 8075
+ 126 215
+ 51 127
= 8077 8078
+ 471 8
+ 5 1227
= 8080 8081
all 8082
spec 34 111 994
spec 8083 51 8084
spec 8079 1 8085
subst 8069 8070 8062 8076 8086
= 8064 127
refl 8063
law 8089
subst 8088 192 215 7473 8090
subst 8066 8067 8062 8087 8091
subst 8065 8063 8062 8092 8090
+ 51 111
+ 8094 1
+ 51 126
+ 8096 5
= 8097 1
+ 8096 1
= 8099 8078
spec 2499 111 2500
spec 8100 1 8101
subst 8098 8070 8062 8076 8102
= 8054 13
= 469 1
spec 4865 51 4866
= 1 7416
= 7416 1
s 4368
s 5347
= 8110 192
refl 8109
law 8112
subst 8111 4368 111 4370 8113
addS 111 0
law 8115
subst 8108 8109 227 8114 8116
refl 7404
law 8118
subst 8107 7404 227 8117 8119
subst 8105 7404 8094 8106 8120
refl 492
law 8122
subst 8104 227 8094 8121 8123
subst 8055 8095 8062 8103 8124
subst 8055 8062 8063 8093 8125
subst 8061 192 5 7701 8126
subst 8055 134 17 8060 8127
mp 3060 8053 8128
intro 8129
mp 8052 994 8130
intro 8131
gen 8132
mp 195 8048 8133
intro 8134
dne 8135
mp 3063 994 8136
intro 8137
= 111 112
subst 8139 0 1 5219 5225
subst 5211 25 5 994 8140
mp 37 994 8141
intro 8142
dne 8143
mp 3063 994 8144
intro 8145
mp 191 8138 8146
intro 8147
dne 8148
mp 3063 994 8149
intro 8150
gen 8151
mp 106 994 8152
intro 8153
dne 8154
intro 8155
intro 8156
gen 8157
gen 8158
mp 210 8047 8159
intro 8160
imp 185 83
= 8 167
imp 8163 83
all 8164
imp 8165 83
imp 8162 8166
all 8167
imp 205 8168
all 8169
imp 96 83
imp 8171 401
all 8172
ind 205
mp 96 994 5702
intro 8175
dne 8176
intro 8177
gen 8178
mp 8173 8174 8179
= 25 227
imp 8181 83
all 8182
imp 8183 83
= 8 469
imp 8185 83
all 8186
imp 8187 83
spec 174 1 994
spec 173 17 8189
imp 4944 83
imp 8191 1221
spec 8192 1 994
imp 4944 6198
spec 174 17 994
spec 8194 1 8195
mp 120 8196 994
subst 3199 192 5 7701 8197
mp 3063 994 8198
intro 8199
mp 2073 8193 8200
mp 1124 8190 8201
subst 8188 192 5 7701 8202
mp 8184 994 8203
intro 8204
gen 8205
mp 195 8048 8206
intro 8207
dne 8208
mp 8166 994 8209
intro 8210
= 8 227
imp 8212 83
all 8213
imp 8214 83
spec 96 6 994
subst 8215 0 1 5219 8216
mp 8166 994 8217
intro 8218
mp 191 8211 8219
intro 8220
dne 8221
intro 8222
gen 8223
intro 8224
gen 8225
mp 8170 8180 8226
mp 206 8161 8227
intro 8228
= 192 0
imp 8230 83
= 6 192
imp 8232 83
all 8233
imp 8234 83
imp 8231 8235
imp 197 8236
all 8237
imp 2103 83
= 0 192
imp 8240 83
all 8241
imp 8242 83
imp 8239 8243
ind 197
mp 2103 994 2121
intro 8246
dne 8247
intro 8248
mp 8244 8245 8249
= 192 192
spec 8233 1 994
refl 192
law 8253
mp 8251 8252 8254
intro 8255
intro 8256
intro 8257
gen 8258
mp 8238 8250 8259
mp 198 8229 8260
intro 8261
mp 185 8030 994
spec 109 1 994
spec 108 5 8264
mp 355 8265 4339
mp 203 8263 8266
mp 5032 5033 8267
intro 8268
intro 8269
gen 8270
gen 8271
mp 189 8262 8272
intro 8273
nz 1
law 8275
+ 5 192
= 8277 2109
+ 1 6
= 8279 2100
= 6 0
imp 8280 8281
+ 1 167
= 8283 13
= 167 5
imp 8284 8285
all 8286
spec 46 192 994
spec 8287 0 8288
spec 8282 5 8289
+ 17 6
= 8291 1
+ 167 5
= 8293 1
subst 8294 5 2109 5318 994
+ 51 13
= 1 8293
+ 2470 5
= 8298 1
+ 51 18
= 8300 215
refl 2497
law 8302
subst 8301 8 13 6955 8303
spec 2495 1 2501
subst 8299 2497 8296 8304 8305
= 8293 13
refl 7
law 8308
subst 8307 6 2468 2591 8309
subst 8294 2496 8296 8306 8310
subst 8297 7 8296 8311 8309
+ 5 215
+ 17 2468
= 8314 1
spec 2483 1 2489
subst 8315 2497 8296 8304 8316
= 8291 25
refl 8277
law 8319
subst 8318 192 215 7473 8320
subst 8292 8313 8296 8317 8321
subst 8292 8296 7 8312 8322
subst 8292 7 2109 8295 8323
mp 8278 8290 8324
mp 8230 8276 8325
mp 83 994 8326
intro 8327
gen 8328
mp 178 994 8329
intro 8330
dne 8331
intro 8332
gen 8333
mp 181 8274 8334
intro 8335
spec 6228 1 994
+ 227 5
= 8338 192
subst 327 5 25 1745 2333
= 8338 1
+ 51 42
s 25
s 134
= 1 8344
= 8344 1
+ 42 51
+ 623 51
= 8348 1
+ 1 2470
= 8313 2497
spec 34 1 994
spec 33 51 8352
spec 8351 17 8353
+ 1 2573
+ 5 7404
= 8356 8
spec 4573 51 4574
refl 8355
law 8359
subst 8357 2573 2470 8358 8360
= 5034 2485
spec 23 1 994
spec 22 17 8363
spec 8362 51 8364
subst 8349 8355 8350 8361 8365
subst 8349 8350 8342 8354 8366
s 42
= 1 8348
+ 42 0
s 8370
+ 623 0
s 8372
= 8373 192
add0 42
law 8375
refl 8371
law 8377
subst 8374 8370 42 8376 8378
addS 42 0
law 8380
subst 8349 8371 8368 8379 8381
refl 8347
law 8383
subst 8369 8347 8368 8382 8384
= 8344 192
refl 8343
law 8387
subst 8386 25 42 4575 8388
subst 8346 8368 8347 8385 8389
subst 8346 8347 8342 8367 8390
subst 8345 8343 8342 8391 8388
+ 8094 5
= 8393 1
+ 51 134
= 8395 215
refl 2482
law 8397
subst 8396 25 42 4575 8398
= 8095 8070
spec 2499 17 2500
spec 8400 1 8401
subst 8394 2482 8342 8399 8402
= 8338 13
= 227 1
= 1 7404
= 7404 1
= 8109 192
refl 2578
law 8409
subst 8408 2577 17 4359 8410
addS 17 0
law 8412
subst 8407 2578 167 8411 8413
refl 2573
law 8415
subst 8406 2573 167 8414 8416
subst 8405 2573 2470 8358 8417
refl 168
law 8419
subst 8404 167 2470 8418 8420
subst 8341 2494 8342 8403 8421
subst 8341 8342 8343 8392 8422
subst 8339 25 5 8340 8423
mp 169 8337 8424
intro 8425
mp 6230 994 8426
intro 8427
gen 8428
mp 106 994 8429
intro 8430
dne 8431
intro 8432
gen 8433
gen 8434
mp 175 8336 8435
intro 8436
spec 129 1 994
+ 112 5
= 8439 18
= 5511 112
= 1341 111
imp 8441 8442
= 5167 8
= 1689 5
imp 8444 8445
all 8446
spec 40 112 994
spec 8447 17 8448
spec 8443 5 8449
+ 1341 17
= 8451 1
+ 1 623
+ 132 5
= 1 8454
= 8454 1
+ 561 5
= 8457 1
+ 5 1412
spec 2487 1 2488
spec 32 111 8460
+ 17 1341
= 8462 25
refl 2485
law 8464
subst 8463 112 1412 8073 8465
+ 17 127
= 5043 8467
spec 2640 111 2641
spec 8468 1 8469
subst 8458 2485 8459 8466 8470
subst 8458 8459 8453 8461 8471
= 8454 13
refl 158
law 8474
subst 8473 134 623 4867 8475
subst 8456 5034 8453 8472 8476
subst 8455 158 8453 8477 8475
+ 1412 5
+ 4918 17
= 8480 1
+ 1 134
+ 5 132
= 8483 8
refl 8482
law 8485
subst 8484 134 623 4867 8486
+ 4918 1
= 8488 5494
spec 22 111 8363
spec 8489 5 8490
subst 8481 8482 8453 8487 8491
= 8451 42
refl 8439
law 8494
subst 8493 112 1412 8073 8495
subst 8452 8479 8453 8492 8496
subst 8452 8453 158 8478 8497
subst 8452 158 18 994 8498
mp 8440 8450 8499
mp 113 8438 8500
intro 8501
mp 131 994 8502
intro 8503
gen 8504
mp 161 994 8505
intro 8506
dne 8507
intro 8508
gen 8509
gen 8510
gen 8511
mp 166 8437 8512
intro 8513
* 471 111
+ 8515 1
= 8516 145
imp 8517 83
all 8518
imp 8519 83
* 728 126
+ 8521 1
= 8522 8515
imp 8523 83
all 8524
imp 8525 83
* 5 111
+ 8527 444
+ 8515 8528
= 8529 145
spec 8524 8528 994
* 17 126
+ 8532 64
+ 8521 8533
= 8534 5404
= 1 5180
refl 5168
law 8537
subst 8536 5168 126 994 8538
subst 2285 126 5168 8539 6354
* 5180 5
+ 8532 8541
+ 8521 8542
* 5180 1
= 8543 8544
= 1 1341
refl 112
law 8547
subst 8546 112 17 994 8548
subst 307 17 112 8549 6978
= 8543 1
* 111 471
+ 8527 8552
+ 5478 8553
+ 64 8554
* 5168 112
* 5180 1341
= 1 8557
= 8557 1
* 4925 1412
+ 17 728
* 8561 4918
= 8562 1
+ 64 8527
+ 5478 8552
+ 8564 8565
* 5 17
+ 8567 8532
* 126 728
+ 5484 8569
+ 8568 8570
= 8571 1
+ 8527 8565
+ 64 8573
+ 8532 8570
+ 8567 8575
+ 8567 1
= 8576 8577
+ 8532 5489
+ 8532 1
+ 5484 8580
= 8579 8581
+ 8552 8
+ 8552 1
+ 5 8584
= 8583 8585
all 8586
spec 34 8527 994
spec 8587 5478 8588
spec 8582 8552 8589
refl 8574
law 8591
subst 8578 8573 8554 8590 8592
+ 8568 1
+ 8567 8580
= 8594 8595
* 17 111
+ 8597 5
+ 8598 1
+ 8597 8
= 8599 8600
all 8601
spec 23 64 994
spec 8602 8527 8603
spec 8596 8565 8604
subst 8572 8574 8555 8593 8605
* 5 1412
* 471 1412
+ 8607 8608
* 17 4918
* 728 4918
+ 8610 8611
= 8612 1
+ 8564 8608
+ 8568 8611
= 8615 8594
= 8611 1
+ 565 8515
+ 729 8521
= 8619 1
+ 5478 8515
+ 5484 8521
= 8622 5489
spec 5521 111 5522
refl 8621
law 8625
subst 8623 8515 8552 8624 8626
+ 1 8521
= 8619 8628
refl 8618
law 8630
subst 8629 565 5478 5523 8631
subst 8620 8621 8565 8627 8632
* 728 8
+ 729 731
= 8634 8635
spec 7248 1 7249
spec 8636 111 8637
subst 8617 8618 8565 8633 8638
refl 8614
law 8640
subst 8616 8608 8565 8639 8641
+ 1 8611
= 8612 8643
= 8610 1
+ 59 8527
+ 69 8532
+ 1 8532
= 8647 8648
= 70 2696
spec 66 5 994
spec 8650 1 8651
refl 8646
law 8653
subst 8649 59 64 8652 8654
* 111 8
+ 147 309
= 8656 8657
all 8658
spec 74 5 994
spec 8659 1 8660
spec 72 111 8661
subst 8645 8646 8564 8655 8662
refl 8609
law 8664
subst 8644 8607 8564 8663 8665
subst 8613 8614 8566 8642 8666
* 8561 1
+ 70 731
= 8668 8669
* 134 1
+ 309 59
= 8671 8672
all 8673
spec 80 5 994
spec 8674 471 8675
spec 8670 1412 8676
subst 8563 8609 8566 8667 8677
subst 8563 8566 8555 8606 8678
* 4925 112
* 8561 1341
= 8681 8668
refl 8680
law 8683
subst 8682 112 1412 8073 8684
* 1 1341
= 8557 8686
spec 4645 5 4646
refl 8556
law 8689
subst 8687 5168 4925 8688 8690
subst 8559 8680 8560 8685 8691
subst 8559 8560 8555 8679 8692
subst 8558 8556 8555 8693 8690
+ 5478 8527
+ 64 8695
+ 8552 8696
+ 5484 8532
+ 8567 8698
+ 8569 8699
= 8700 1
+ 8552 8695
+ 64 8702
+ 8569 8698
+ 8567 8704
= 8705 8577
= 8704 1
+ 8552 8527
+ 5478 8708
+ 8569 8532
+ 5484 8710
= 8711 5489
+ 8569 1
+ 1 8569
= 8713 8714
spec 15 8552 994
spec 8715 8527 8716
refl 8709
law 8718
subst 8712 8708 8553 8717 8719
+ 8569 5489
+ 5484 8713
= 8721 8722
* 471 1361
+ 8724 8
+ 8724 1
+ 5 8726
= 8725 8727
all 8728
spec 34 8552 994
spec 8729 5478 8730
spec 8723 8527 8731
subst 8707 8709 8554 8720 8732
refl 8703
law 8734
subst 8706 8702 8554 8733 8735
+ 8569 8577
+ 8567 8713
= 8737 8738
spec 8729 64 8730
spec 8739 8695 8740
subst 8701 8703 8555 8736 8741
* 5168 1
+ 8527 8743
+ 8552 8744
+ 8569 8542
= 8746 8713
= 8542 1
+ 64 5478
+ 8527 8749
+ 8567 5484
+ 8532 8751
= 8752 1
+ 8527 5478
+ 64 8754
+ 8532 5484
+ 8567 8756
= 8757 8577
= 8580 8648
spec 15 8527 994
spec 8759 5478 8760
refl 8755
law 8762
subst 8758 8754 8695 8761 8763
+ 8532 8577
= 8765 8595
spec 8587 64 8588
spec 8766 5478 8767
subst 8753 8755 8696 8764 8768
= 8542 8580
= 8541 1
* 4925 1
* 8561 5
= 8773 1
+ 59 565
+ 69 729
= 8776 1
+ 64 565
+ 8567 729
= 8779 8577
refl 8778
law 8781
subst 8780 565 5478 5523 8782
= 8776 7217
refl 8775
law 8785
subst 8784 59 64 8652 8786
subst 8777 8778 8749 8783 8787
spec 8670 1 8676
subst 8774 8775 8749 8788 8789
= 8541 64
refl 8743
law 8792
subst 8791 5168 4925 8688 8793
subst 8771 8772 8749 8790 8794
refl 8744
law 8796
subst 8770 8743 8749 8795 8797
subst 8748 8750 8696 8769 8798
refl 8745
law 8800
subst 8747 8744 8696 8799 8801
+ 1 8542
= 8543 8803
+ 8515 8744
refl 8805
law 8806
subst 8804 8515 8552 8624 8807
subst 8551 8745 8697 8802 8808
subst 8551 8697 8555 8742 8809
subst 8551 8555 8556 8694 8810
subst 8545 112 17 8550 8811
subst 8535 5168 126 8540 8812
mp 8530 8531 8813
intro 8814
mp 8526 994 8815
intro 8816
gen 8817
mp 115 994 8818
intro 8819
dne 8820
mp 8520 994 8821
intro 8822
gen 8823
mp 130 994 8824
intro 8825
dne 8826
intro 8827
intro 8828
gen 8829
gen 8830
gen 8831
gen 8832
mp 157 8514 8833
intro 8834
+ 471 111
+ 8836 1
= 8837 132
imp 8838 83
all 8839
imp 8840 83
+ 728 126
+ 8842 1
= 8843 8836
imp 8844 83
all 8845
imp 8846 83
+ 8836 8
= 8848 132
spec 8845 8 994
+ 8842 18
= 8851 1412
= 8851 5181
= 8851 1
+ 5 5442
+ 1 8855
+ 5168 112
+ 5180 1341
= 1 8858
= 8858 1
+ 4925 1412
+ 8561 4918
= 8862 1
+ 1 5442
+ 5 8864
spec 32 5442 8460
+ 471 1412
+ 5 8867
+ 728 4918
+ 17 8869
= 8870 25
= 8869 1
+ 1 8836
+ 5 8842
= 8874 8
spec 4645 111 4646
refl 8873
law 8877
subst 8875 8836 5442 8876 8878
+ 1361 8
+ 5 1368
= 8880 8881
all 8882
spec 34 471 994
spec 8883 1 8884
spec 4530 111 8885
subst 8872 8873 8864 8879 8886
refl 8868
law 8888
subst 8871 8867 8864 8887 8889
+ 8561 1
+ 17 1344
= 8891 8892
spec 2640 471 2641
spec 8893 1412 8894
subst 8863 8868 8865 8890 8895
subst 8863 8865 8856 8866 8896
+ 4925 112
+ 8561 1341
= 8899 8891
refl 8898
law 8901
subst 8900 112 1412 8073 8902
+ 1 1341
= 8858 8904
refl 8857
law 8906
subst 8905 5168 4925 8688 8907
subst 8860 8898 8861 8903 8908
subst 8860 8861 8856 8897 8909
subst 8859 8857 8856 8910 8907
+ 5442 13
+ 5452 5005
= 8913 1
+ 1 4925
+ 111 8915
+ 5 8561
+ 126 8917
= 8918 1
+ 111 4925
+ 1 8920
+ 126 8561
+ 5 8922
= 8923 8
+ 126 25
= 8925 8467
spec 8083 5 8084
spec 8926 471 8927
refl 8921
law 8929
subst 8924 8920 8855 8928 8930
spec 8083 1 8084
spec 5495 4925 8932
subst 8919 8921 8856 8931 8933
+ 471 13
+ 111 8935
+ 728 5005
+ 126 8937
= 8938 127
= 8937 1
+ 1 5168
+ 5 5180
= 8942 8
refl 8941
law 8944
subst 8943 5168 4925 8688 8945
spec 4530 5 8885
subst 8940 8941 8915 8946 8947
refl 8936
law 8949
subst 8939 8935 8915 8948 8950
+ 5452 1
+ 126 1344
= 8952 8953
= 7003 8080
all 8955
spec 23 111 994
spec 8956 471 8957
spec 8954 13 8958
subst 8914 8936 8916 8951 8959
subst 8914 8916 8856 8934 8960
+ 5442 8
+ 5452 18
= 8963 8952
refl 8962
law 8965
subst 8964 8 13 6955 8966
+ 1 18
= 8851 8968
refl 8848
law 8970
subst 8969 8836 5442 8876 8971
subst 8854 8962 8912 8967 8972
subst 8854 8912 8856 8961 8973
subst 8854 8856 8857 8911 8974
subst 8853 112 17 8550 8975
subst 8852 5168 126 8540 8976
mp 8849 8850 8977
intro 8978
mp 8847 994 8979
intro 8980
gen 8981
mp 115 994 8982
intro 8983
dne 8984
mp 8841 994 8985
intro 8986
gen 8987
mp 130 994 8988
intro 8989
dne 8990
intro 8991
intro 8992
gen 8993
gen 8994
gen 8995
gen 8996
mp 144 8835 8997
intro 8998
= 5493 17
spec 5789 8 994
+ 471 18
= 9002 1
= 9002 13
= 1 1689
refl 1341
law 9006
subst 9005 1341 111 994 9007
refl 111
law 9009
subst 1929 111 1341 9008 9010
+ 1 4918
+ 1689 5
= 1 9013
= 9013 1
+ 5055 5
= 9016 1
+ 5 4864
spec 32 126 8460
+ 17 5168
= 9020 25
spec 4519 1 4520
refl 5494
law 9023
subst 9021 127 4864 9022 9024
+ 17 1227
= 5056 9026
spec 2640 126 2641
spec 9027 1 9028
subst 9017 5494 9018 9025 9029
subst 9017 9018 9012 9019 9030
= 9013 13
spec 4519 5 4520
refl 5511
law 9034
subst 9032 1341 4918 9033 9035
subst 9015 8488 9012 9031 9036
subst 9014 5511 9012 9037 9035
+ 126 13
+ 471 5005
= 9040 1
+ 5 1689
= 9042 8
refl 8904
law 9044
subst 9043 1341 4918 9033 9045
spec 4531 1 4532
spec 8082 5 9047
subst 9041 8904 9012 9046 9048
= 9002 1227
refl 5493
law 9051
subst 9050 8 13 6955 9052
subst 9003 9039 9012 9049 9053
subst 9003 9012 5511 9038 9054
subst 9004 1341 111 9011 9055
subst 9003 112 17 8550 9056
mp 9000 9001 9057
intro 9058
mp 5791 994 9059
intro 9060
gen 9061
mp 115 994 9062
intro 9063
dne 9064
mp 1133 994 9065
intro 9066
gen 9067
mp 115 994 9068
intro 9069
dne 9070
intro 9071
intro 9072
gen 9073
gen 9074
gen 9075
mp 125 8999 9076
intro 9077
spec 105 0 994
= 2577 1
subst 9080 5 1 994 2581
mp 2110 9079 9081
intro 9082
intro 9083
gen 9084
gen 9085
mp 110 9078 9086
intro 9087
= 2674 192
spec 99 51 994
= 1 6
subst 9091 192 215 7473 8254
subst 7463 215 192 9092 7459
mp 9089 9090 9093
intro 9094
gen 9095
mp 102 9088 9096
intro 9097
spec 94 1 994
mp 3 9099 6030
intro 9100
gen 9101
mp 97 9098 9102
intro 9103
= 2100 1
spec 89 0 994
mp 9105 9106 2116
intro 9107
gen 9108
mp 92 9104 9109
intro 9110
* 1 0
= 9112 0
spec 84 0 994
mul0 1
law 9115
mp 9113 9114 9116
intro 9117
gen 9118
mp 87 9111 9119
intro 9120
* 596 5
= 9122 1
* 1 18
* 5 596
= 9125 1
+ 2696 64
+ 8527 8567
= 9128 1
+ 70 64
+ 147 8567
= 9131 5669
spec 66 1 994
spec 65 5 9133
refl 9130
law 9135
subst 9132 64 59 9134 9136
+ 1 8567
= 9128 9138
spec 65 17 9133
refl 9127
law 9141
subst 9139 2696 70 9140 9142
subst 9129 9130 77 9137 9143
* 5 112
+ 8527 59
= 9145 9146
spec 74 1 994
spec 73 17 9148
spec 9147 5 9149
subst 9126 9127 77 9144 9150
* 596 1
* 1 596
= 9152 9153
spec 66 18 994
spec 9154 1 9155
subst 9123 9124 77 9151 9156
gen 9157
gen 9158
gen 9159
mp 81 9121 9160
intro 9161
* 17 8277
* 17 192
+ 69 9164
= 9163 9165
imp 72 9166
all 9167
* 5 2100
+ 59 3637
= 9169 9170
ind 72
* 17 2109
= 9173 1
= 69 1
+ 59 0
+ 69 0
= 9177 250
= 1 3641
refl 3637
law 9180
subst 9179 3637 0 3649 9181
refl 9176
law 9183
subst 9178 0 3637 9182 9184
= 1 9177
add0 59
law 9187
subst 9186 9176 59 9188 9184
subst 9175 9176 9170 9185 9189
= 9173 70
refl 9169
law 9192
subst 9191 2100 1 2116 9193
subst 9174 59 9170 9190 9194
mp 9171 9172 9195
* 111 8291
= 9197 1
* 17 9
s 18
* 111 9200
= 9201 1
+ 68 17
* 111 18
+ 9204 111
= 9205 1
+ 71 17
+ 275 147
+ 9208 111
= 9209 1
+ 70 17
+ 69 9211
+ 147 111
+ 275 9213
= 9214 276
* 111 6
= 1 9216
mulS 17 1
law 9218
refl 9164
law 9220
subst 9217 9164 9211 9219 9221
refl 9212
law 9223
subst 9215 9211 9164 9222 9224
+ 9208 1
+ 275 5669
= 9226 9227
+ 6076 1
+ 497 8
= 9229 9230
all 9231
spec 23 69 994
spec 9232 70 9233
spec 9228 17 9234
subst 9210 9212 9165 9225 9235
= 9205 1412
refl 9203
law 9238
subst 9237 68 71 994 9239
subst 9206 9207 9165 9236 9240
mulS 17 8
law 9242
subst 9202 9203 9165 9241 9243
= 9197 309
addS 5 1
law 9246
refl 9163
law 9248
subst 9245 8277 9 9247 9249
subst 9198 9199 9165 9244 9250
intro 9251
gen 9252
mp 9168 9196 9253
gen 9254
gen 9255
mp 75 9162 9256
intro 9257
* 5 192
* 192 5
= 9259 9260
imp 65 9261
all 9262
= 9112 48
ind 65
= 3637 1
= 1 675
refl 48
law 9268
subst 9267 48 0 4361 9269
subst 9266 0 48 9270 9116
mp 9264 9265 9271
* 17 6
= 9273 1
+ 59 5
+ 69 17
= 9276 1
+ 64 5
* 6 17
= 1 9279
spec 62 1 994
spec 61 5 9281
refl 9260
law 9283
subst 9280 9260 9278 9282 9284
= 9276 42
refl 9275
law 9287
subst 9286 59 64 994 9288
subst 9277 9278 9260 9285 9289
mulS 5 1
law 9291
subst 9274 9275 9260 9290 9292
intro 9293
gen 9294
mp 9263 9272 9295
gen 9296
mp 67 9258 9297
intro 9298
* 6 192
+ 9259 192
= 9300 9301
imp 61 9302
all 9303
+ 9112 0
= 7839 9305
ind 61
= 7843 1
= 1 3638
add0 9112
law 9310
refl 9305
law 9312
subst 9309 9305 9112 9311 9313
= 1 3637
refl 9112
law 9316
subst 9315 9112 0 9116 9317
subst 2974 9112 9305 9314 9318
subst 9308 0 9305 9319 7847
mp 9306 9307 9320
* 167 6
= 9322 1
+ 6243 167
= 9324 1
+ 60 6
+ 69 5
+ 9327 167
= 9328 1
+ 60 5
s 9330
+ 9327 17
s 9332
= 9333 1
+ 9275 1
s 9335
+ 9276 5
s 9337
= 9338 1
+ 9275 192
+ 9276 6
= 9341 8279
= 1 9273
refl 9259
law 9344
subst 9343 9259 9275 9292 9345
refl 9340
law 9347
subst 9342 9275 9259 9346 9348
= 1 9341
addS 9275 1
law 9351
subst 9350 9340 9336 9352 9348
subst 9339 9340 9301 9349 9353
= 9333 192
+ 9327 1
+ 250 5
= 9356 9357
+ 6028 1
+ 276 5
= 9359 9360
all 9361
spec 29 59 994
spec 9362 1 9363
spec 9358 5 9364
refl 9331
law 9366
subst 9355 9330 9335 9365 9367
subst 9334 9336 9301 9354 9368
addS 60 5
law 9370
subst 9329 9331 9301 9369 9371
= 9324 8283
subst 9373 58 60 994 7974
subst 9325 9326 9301 9372 9374
mulS 6 1
law 9376
subst 9323 7972 9301 9375 9377
intro 9378
gen 9379
mp 9304 9321 9380
gen 9381
mp 63 9299 9382
intro 9383
* 51 192
= 9385 192
imp 56 9386
all 9387
* 51 0
= 9389 0
ind 56
mul0 51
law 9392
mp 9390 9391 9393
* 51 6
= 9395 1
+ 55 51
+ 2514 51
= 9398 1
+ 55 0
s 9400
+ 2514 0
s 9402
= 9403 1
s 55
s 2514
= 9406 192
refl 9405
law 9408
subst 9407 55 1 994 9409
= 9403 192
add0 55
law 9412
refl 9401
law 9414
subst 9411 9400 55 9413 9415
subst 9404 9405 192 9410 9416
addS 55 0
law 9418
subst 9399 9401 192 9417 9419
mulS 51 1
law 9421
subst 9396 9397 192 9420 9422
intro 9423
gen 9424
mp 9388 9394 9425
mp 57 9384 9426
intro 9427
= 5757 1
+ 9112 1
+ 3637 5
= 9431 1
= 9431 13
refl 9430
law 9434
subst 9433 9112 0 9116 9435
subst 9432 2 1 6030 9436
mulS 1 0
law 9438
subst 9429 9430 1 9437 9439
gen 9440
mp 54 9428 9441
intro 9442
* 0 192
= 9444 0
imp 49 9445
all 9446
* 0 0
= 9448 0
ind 49
mul0 0
law 9451
mp 9449 9450 9452
* 0 6
= 9454 1
+ 48 0
+ 675 0
= 9457 1
add0 48
law 9459
subst 9458 48 0 994 9460
mulS 0 1
law 9462
subst 9455 9456 0 9461 9463
intro 9464
gen 9465
mp 9447 9453 9466
mp 50 9443 9467
intro 9468
= 112 25
imp 9470 3677
= 127 8
imp 9472 3756
all 9473
spec 40 17 994
spec 9474 5 9475
spec 9471 1 9476
= 623 1
spec 14 5 7458
subst 9478 13 8 9479 994
subst 5204 42 8 9480 4575
mp 36 9477 9481
intro 9482
gen 9483
gen 9484
gen 9485
mp 47 9469 9486
intro 9487
+ 17 192
= 9489 8277
imp 9490 37
imp 38 9491
all 9492
= 2109 2100
imp 9494 103
ind 38
subst 9080 2100 1 2116 994
subst 513 2109 1 9497 5318
intro 9498
mp 9495 9496 9499
= 8343 9
inj 25 8
law 9502
+ 111 6
= 9504 1
subst 9505 8277 9 9247 994
= 1 9504
addS 17 1
law 9508
refl 9489
law 9510
subst 9507 9489 8343 9509 9511
subst 8346 9489 9 9506 9512
mp 9501 9503 9513
mp 36 994 9514
intro 9515
intro 9516
gen 9517
mp 9493 9500 9518
gen 9519
gen 9520
mp 41 9488 9521
intro 9522
+ 111 18
= 9524 1
+ 596 5
= 9526 1
+ 5005 1
+ 17 112
= 613 9529
spec 2640 17 2641
spec 9530 1 9531
= 9526 13
refl 19
law 9534
subst 9533 18 5005 5015 9535
subst 9527 9528 31 9532 9536
= 1 9526
+ 596 1
+ 111 25
= 9539 9540
spec 5513 5 5514
spec 9541 1 9542
subst 9538 19 20 9543 9535
subst 9525 19 31 9537 9544
gen 9545
gen 9546
gen 9547
mp 35 9523 9548
intro 9549
+ 17 13
+ 134 17
= 1 9552
spec 5513 1 5514
spec 2639 5 9554
refl 26
law 9556
subst 9553 26 9551 9555 9557
= 9524 112
refl 20
law 9560
subst 9559 8 13 6955 9561
subst 9525 9551 26 9558 9562
subst 9527 20 26 9563 9543
gen 9564
gen 9565
gen 9566
mp 30 9550 9567
intro 9568
+ 18 192
+ 17 8277
= 9570 9571
imp 21 9572
all 9573
+ 8 0
+ 5 2100
= 9575 9576
ind 21
+ 18 0
= 9579 1
= 1 2109
refl 2100
law 9582
subst 9581 2100 1 2116 9583
subst 1411 1 2100 9584 5320
add0 8
law 9586
subst 9580 8 9576 9585 9587
mp 9577 9578 9588
+ 596 6
= 9590 1
s 19
s 9526
= 9593 1
s 20
s 9524
= 9596 1
+ 17 9
+ 111 9200
= 9599 112
= 1 8291
subst 9601 8277 9 9247 8320
refl 9598
law 9603
subst 9600 9 8277 9602 9604
= 1 9599
addS 17 8
law 9607
subst 9606 9598 9595 9608 9604
subst 9597 9598 9571 9605 9609
= 9593 192
refl 9592
law 9612
subst 9611 19 20 994 9613
subst 9594 9595 9571 9610 9614
addS 18 1
law 9616
subst 9591 9592 9571 9615 9617
intro 9618
gen 9619
mp 9574 9589 9620
gen 9621
gen 9622
mp 24 9569 9623
intro 9624
+ 192 5
= 8277 9626
imp 14 9627
all 9628
= 2100 2
ind 14
= 1 6993
refl 2
law 9633
subst 9632 2 1 6030 9634
subst 2110 1 2 9635 2116
mp 9630 9631 9636
= 9200 1
s 13
+ 6 17
= 1 9640
spec 11 1 994
spec 10 5 9642
refl 9626
law 9644
subst 9641 9626 9639 9643 9645
= 9200 192
refl 9
law 9648
subst 9647 8 13 994 9649
subst 9638 9639 9626 9646 9650
subst 8292 9 9626 9651 9247
intro 9652
gen 9653
mp 9629 9637 9654
gen 9655
mp 16 9625 9656
intro 9657
+ 6 192
s 8277
= 9659 9660
imp 10 9661
all 9662
+ 192 0
= 9664 7464
ind 10
+ 6 0
= 9667 1
subst 8232 1 2100 9584 8254
add0 192
law 9670
subst 9668 192 7464 9669 9671
mp 9665 9666 9672
+ 167 6
= 9674 1
s 7
s 8293
= 9677 1
s 9
s 9200
= 9680 192
refl 9679
law 9682
subst 9681 9 8277 9602 9683
= 9677 192
refl 9676
law 9686
subst 9685 7 9 994 9687
subst 9678 9679 9660 9684 9688
addS 6 1
law 9690
subst 9675 9676 9660 9689 9691
intro 9692
gen 9693
mp 9663 9673 9694
gen 9695
mp 12 9658 9696
intro 9697
+ 0 192
= 9699 192
imp 3 9700
all 9701
= 3644 0
ind 3
mp 9703 9704 3646
+ 0 6
= 9706 1
s 2
s 6993
= 9709 192
refl 9708
law 9711
subst 9710 2 1 994 9712
addS 0 1
law 9714
subst 9707 9708 192 9713 9715
intro 9716
gen 9717
mp 9702 9705 9718
mp 4 9698 9719"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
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
    (link Peanis.Theory.pa target part6.rest 6 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((∀ n3 : Nat, ((n2 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False))) → (((((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False)) → ((((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)) → False)) → False)) → (((((((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False)) → ((((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)) → False)) → False) → (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((∀ n3 : Nat, ((n2 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False)))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) → (((∀ n2 : Nat, ((((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))) → (∃ n3 : Nat, (n2 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))))) → (((∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∃ n2 : Nat, (n0 = (n2 + n2)))) ∧ ((∃ n2 : Nat, (n0 = (n2 + n2))) → (∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))))))) ∧ ((((∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∃ n2 : Nat, (n0 = (n2 + n2)))) ∧ ((∃ n2 : Nat, (n0 = (n2 + n2))) → (∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))))) → (∀ n2 : Nat, ((((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))) → (∃ n3 : Nat, (n2 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))))))))))) :=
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
