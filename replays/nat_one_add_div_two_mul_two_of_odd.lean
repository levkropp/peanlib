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
= 4 1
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
* 3 0
+ 26 4
v n2
= 27 28
imp 29 8
imp 25 30
imp 31 8
imp 32 8
all 33
imp 34 8
imp 19 35
imp 36 8
imp 14 37
imp 38 8
* 4 3
+ 2 40
= 41 0
imp 39 42
all 43
imp 11 44
all 45"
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
= 1 111
imp 264 265
= 215 111
imp 267 83
all 268
imp 269 83
* 111 1
+ 271 5
= 272 126
imp 273 83
all 274
imp 275 83
imp 276 83
imp 249 277
imp 278 83
imp 270 279
imp 280 83
imp 266 281
imp 282 83
imp 254 283
all 284
all 285
all 286
all 287
= 5 0
= 1 17
imp 289 290
= 215 17
imp 292 83
all 293
imp 294 83
= 7 17
imp 296 83
all 297
imp 298 83
+ 70 5
= 300 111
imp 301 83
all 302
imp 303 83
imp 304 83
imp 299 305
imp 306 83
imp 295 307
imp 308 83
imp 291 309
imp 310 83
imp 311 83
all 312
imp 313 83
all 314
all 315
imp 172 107
all 317
all 318
s 51
= 320 0
= 1 5
imp 321 322
= 215 320
imp 324 83
all 325
imp 326 83
= 7 320
imp 328 83
all 329
imp 330 83
* 320 1
+ 332 5
= 333 17
imp 334 83
all 335
imp 336 83
imp 337 83
imp 331 338
imp 339 83
imp 327 340
imp 341 83
imp 323 342
imp 343 83
= 1 51
imp 191 345
imp 344 346
all 347
all 348
+ 1 1
= 5 350
imp 351 83
all 352
imp 353 83
= 332 5
imp 355 83
all 356
imp 357 83
imp 354 358
imp 358 354
imp 360 83
imp 359 361
imp 362 83
all 363
= 8 0
imp 365 83
all 366
imp 367 83
imp 368 190
all 369
= 271 17
imp 371 83
all 372
imp 373 83
= 271 18
imp 375 83
all 376
imp 377 83
= 271 5
imp 379 83
all 380
imp 381 83
imp 378 382
imp 374 383
all 384
all 385
all 386
imp 378 374
imp 382 388
all 389
all 390
all 391
+ 17 147
+ 0 271
= 393 394
imp 395 83
all 396
imp 397 83
imp 398 83
all 399
imp 400 83
= 70 5
imp 402 83
all 403
imp 404 83
imp 401 405
all 406
all 407
* 126 5
+ 111 409
* 126 1
+ 17 411
= 410 412
imp 413 83
all 414
imp 415 83
imp 416 83
all 417
imp 418 83
+ 17 409
+ 111 411
= 420 421
imp 422 83
all 423
imp 424 83
imp 425 83
all 426
imp 427 83
imp 419 428
all 429
all 430
all 431
imp 264 289
= 7 126
imp 434 83
all 435
imp 436 83
* 111 17
+ 438 1
= 439 126
imp 440 83
imp 437 441
imp 442 83
imp 443 83
all 444
imp 445 83
imp 270 446
imp 447 83
imp 433 448
imp 449 83
imp 254 450
all 451
all 452
all 453
all 454
imp 289 190
imp 295 257
imp 457 83
imp 456 458
imp 459 83
imp 460 83
all 461
imp 462 83
all 463
all 464
imp 199 299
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
+ 409 1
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
imp 283 254
imp 450 525
imp 270 526
all 527
all 528
all 529
all 530
imp 283 251
imp 450 532
all 533
all 534
all 535
all 536
+ 126 271
= 393 538
imp 539 83
all 540
imp 541 83
imp 542 83
all 543
imp 544 83
imp 311 545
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
imp 405 557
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
imp 405 401
all 593
all 594
+ 111 17
+ 596 411
= 410 597
imp 598 83
all 599
imp 600 83
imp 601 83
all 602
imp 603 83
imp 604 382
imp 382 604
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
imp 419 618
all 619
all 620
all 621
+ 5 111
= 168 623
imp 624 83
all 625
imp 626 83
imp 627 107
imp 419 628
all 629
all 630
all 631
= 168 111
imp 633 83
all 634
imp 635 83
imp 249 103
imp 636 637
imp 419 638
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
+ 17 271
= 393 665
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
imp 692 290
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
+ 271 17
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
imp 283 103
imp 764 765
all 766
all 767
all 768
all 769
= 300 0
imp 771 83
all 772
imp 773 83
imp 774 83
imp 299 775
imp 776 83
imp 295 777
imp 778 83
imp 456 779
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
imp 311 793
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
imp 289 265
= 300 126
imp 808 83
all 809
imp 810 83
imp 811 83
imp 299 812
imp 813 83
imp 295 814
imp 815 83
imp 807 816
imp 817 83
imp 818 290
all 819
imp 185 820
imp 806 821
all 822
all 823
all 824
imp 344 190
all 826
imp 354 827
imp 827 354
imp 829 83
imp 828 830
imp 831 83
all 832
imp 354 83
imp 344 345
all 835
imp 834 836
imp 836 834
imp 838 83
imp 837 839
imp 840 83
all 841
* 320 5
+ 843 51
= 332 844
imp 845 83
all 846
all 847
imp 847 83
imp 849 83
all 850
= 844 350
imp 852 83
all 853
imp 854 83
imp 855 83
all 856
+ 332 51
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
* 5 320
+ 51 869
= 870 1
imp 321 290
= 333 111
imp 873 83
all 874
imp 875 83
imp 876 83
imp 331 877
imp 878 83
imp 327 879
imp 880 83
imp 872 881
imp 882 83
imp 883 83
all 884
imp 818 83
all 886
imp 887 83
hyp
spec 315 5 889
spec 888 320 890
= 844 17
* 320 17
+ 893 51
= 894 1
+ 843 1
imp 321 289
+ 893 1
= 898 111
imp 899 83
imp 331 900
imp 901 83
imp 902 83
all 903
imp 904 83
imp 327 905
imp 906 83
imp 897 907
imp 908 83
imp 321 264
* 320 111
+ 911 1
= 912 126
imp 913 83
imp 331 914
imp 915 83
imp 916 83
all 917
imp 918 83
imp 327 919
imp 920 83
imp 910 921
imp 922 83
imp 321 265
= 333 126
imp 925 83
all 926
imp 927 83
imp 928 83
imp 331 929
imp 930 83
imp 327 931
imp 932 83
imp 924 933
imp 934 83
imp 935 899
imp 923 936
= 898 471
imp 938 83
imp 331 939
imp 940 83
imp 941 83
all 942
imp 943 83
imp 327 944
imp 945 83
imp 897 946
imp 947 83
= 1 126
imp 321 949
= 333 471
imp 951 83
all 952
imp 953 83
imp 954 83
imp 331 955
imp 956 83
imp 327 957
imp 958 83
imp 950 959
imp 960 83
= 896 126
imp 961 962
imp 948 963
all 964
= 439 728
imp 966 83
imp 437 967
imp 968 83
imp 969 83
all 970
imp 971 83
imp 270 972
imp 973 83
imp 433 974
imp 975 83
= 1 471
imp 264 977
= 272 728
imp 979 83
all 980
imp 981 83
imp 982 83
imp 249 983
imp 984 83
imp 270 985
imp 986 83
imp 978 987
imp 988 83
= 250 471
imp 989 990
imp 976 991
all 992
all 993
spec 536 17 889
spec 994 320 995
spec 965 5 996
spec 937 1 997
mp 909 998 889
mp 883 999 889
= 894 898
imp 935 345
= 111 350
imp 1003 83
all 1004
imp 1005 83
imp 1006 83
all 1002
imp 1007 1008
imp 1008 1007
imp 1010 83
imp 1009 1011
spec 841 17 889
mp 1009 889 889
intro 1014
intro 1015
mp 1012 1013 1016
intro 1017
dne 1018
= 111 858
imp 1020 83
all 1021
imp 1022 83
imp 1007 1023
imp 1023 1007
imp 1025 83
imp 1024 1026
spec 867 17 889
mp 1025 889 889
intro 1029
intro 1030
mp 1027 1028 1031
intro 1032
dne 1033
mp 1023 1034 889
mp 1007 1019 1035
spec 1002 1 1036
mp 883 1037 889
refl 1
law 1039
subst 322 1 51 1038 1040
refl 844
law 1042
subst 1001 51 1 1041 1043
subst 895 896 17 1000 1044
mp 892 889 1045
intro 1046
gen 1047
mp 885 891 1048
intro 1049
dne 1050
+ 51 350
= 1 844
= 844 1
+ 350 51
+ 5 5
+ 1056 51
= 1057 1
+ 1 215
+ 5 215
+ 51 8
= 1060 1061
spec 34 1 889
spec 33 51 1063
spec 1062 1 1064
+ 1 51
+ 1 1066
+ 5 51
+ 5 1068
= 1069 8
spec 15 1 889
spec 14 51 1071
refl 1067
law 1073
subst 1070 1066 215 1072 1074
+ 1056 1
+ 5 8
= 1076 1077
spec 23 1 889
spec 22 1 1079
spec 1078 51 1080
subst 1058 1067 1059 1075 1081
subst 1058 1059 1052 1065 1082
= 844 1066
= 843 1
+ 51 51
* 1086 1
* 1086 5
= 1088 1
+ 55 55
* 51 5
+ 1091 1091
= 1092 1
+ 1 55
+ 5 1091
= 1095 8
spec 56 1 889
refl 1094
law 1098
subst 1096 55 1 1097 1099
+ 1 1091
= 1092 1101
refl 1090
law 1103
subst 1102 55 1 1097 1104
subst 1093 1094 350 1100 1105
= 1087 1090
+ 51 5
* 1108 1
+ 55 59
= 1109 1110
all 1111
spec 80 51 889
spec 1112 51 1113
spec 1107 1 1114
subst 1089 1090 350 1106 1115
= 843 64
= 1 1086
= 1086 1
+ 51 0
s 1120
= 1121 192
add0 51
law 1123
refl 1121
law 1125
subst 1122 1120 51 1124 1126
addS 51 0
law 1128
subst 1119 1121 320 1127 1129
refl 1086
law 1131
subst 1118 1086 320 1130 1132
refl 332
law 1134
subst 1117 320 1086 1133 1135
subst 1085 1087 350 1116 1136
refl 858
law 1138
subst 1084 332 350 1137 1139
subst 1054 1055 1052 1083 1140
subst 1053 858 1052 1141 1139
= 870 215
* 1 320
= 869 1
* 1 1086
* 5 1086
= 1147 1
+ 52 52
* 5 51
+ 1150 1150
= 1151 1
+ 1 52
+ 5 1150
= 1154 8
spec 53 1 889
refl 1153
law 1157
subst 1155 52 1 1156 1158
+ 1 1150
= 1151 1160
refl 1149
law 1162
subst 1161 52 1 1156 1163
subst 1152 1153 350 1159 1164
* 5 215
+ 1150 59
= 1166 1167
spec 74 1 889
spec 73 51 1169
spec 1168 51 1170
subst 1148 1149 350 1165 1171
= 869 59
refl 1144
law 1174
subst 1173 320 1086 1133 1175
subst 1145 1146 350 1172 1176
+ 51 1144
refl 1178
law 1179
subst 1143 1144 350 1177 1180
subst 871 1052 858 1142 1181
subst 871 858 5 1051 1182
intro 1183
gen 1184
intro 1185
gen 1186
intro 1187
imp 321 190
= 896 17
imp 1190 83
imp 331 1191
imp 1192 83
imp 1193 83
all 1194
imp 1195 83
imp 327 1196
imp 1197 83
imp 1189 1198
imp 1199 83
imp 1200 83
all 1201
spec 464 1 889
spec 463 320 1203
= 17 858
imp 1205 83
all 1206
imp 1207 83
= 17 844
spec 1021 5 889
= 1 894
mp 1007 1019 889
spec 1002 1 1212
mp 883 1213 889
subst 322 1 51 1214 1040
subst 1001 51 1 1215 1043
subst 895 896 17 1000 1216
subst 1211 844 17 1217 1043
mp 1209 1210 1218
intro 1219
mp 1023 889 1220
intro 1221
gen 1222
mp 885 891 1223
intro 1224
dne 1225
mp 1208 889 1226
intro 1227
gen 1228
mp 1202 1204 1229
intro 1230
dne 1231
intro 1232
mp 863 889 1233
= 17 350
imp 1235 83
all 1236
imp 1237 83
imp 1238 83
refl 5
law 1240
subst 290 5 858 889 1241
spec 856 1 889
subst 834 858 5 1242 1243
mp 1239 889 1244
intro 1245
gen 1246
mp 861 889 1247
intro 1248
dne 1249
intro 1250
mp 864 1234 1251
intro 1252
gen 1253
mp 868 1188 1254
intro 1255
spec 850 1 889
imp 855 849
imp 849 855
imp 1259 83
imp 1258 1260
spec 363 858 889
mp 1258 889 889
intro 1263
intro 1264
mp 1261 1262 1265
intro 1266
dne 1267
mp 855 1268 889
mp 849 1257 1269
intro 1270
gen 1271
mp 857 1256 1272
intro 1273
= 332 894
imp 1275 83
spec 847 5 889
spec 1276 1 1277
mp 845 1278 889
mp 83 889 1279
intro 1280
gen 1281
mp 847 889 1282
intro 1283
dne 1284
intro 1285
gen 1286
mp 851 1274 1287
intro 1288
imp 203 83
s 894
+ 1291 1
= 1292 894
imp 1293 83
all 1294
imp 1295 83
spec 180 844 889
+ 894 1
= 1298 894
imp 1299 83
all 1300
imp 1301 83
+ 911 51
s 1303
+ 1304 1
= 1305 1303
imp 1306 83
all 1307
imp 1308 83
+ 1303 1
= 1310 5
imp 1311 83
all 1312
imp 1313 83
= 1305 5
imp 1315 83
all 1316
imp 1317 83
imp 1314 1318
imp 1309 1319
* 320 126
+ 1321 51
s 1322
+ 1323 1
= 1324 17
imp 1325 83
all 1326
imp 1327 83
= 1324 5
imp 1329 83
all 1330
imp 1331 83
imp 107 1332
imp 1328 1333
all 1334
s 844
spec 124 1336 889
spec 1335 844 1337
spec 1320 844 1338
* 320 167
+ 1340 1
= 1341 894
imp 1342 83
all 1343
imp 1344 83
= 1292 1340
imp 1346 83
all 1347
imp 1348 83
* 320 227
= 1305 1350
imp 1351 83
all 1352
imp 1353 83
+ 1350 1
= 1355 5
imp 1356 83
all 1357
imp 1358 83
imp 1359 1318
imp 1354 1360
* 320 6
spec 1335 1362 1337
spec 1361 844 1363
= 1336 1362
= 1291 1
imp 1366 1318
spec 109 1336 889
spec 1367 1362 1368
+ 51 1056
+ 51 1370
= 1 1340
= 1340 1
* 1086 1108
+ 51 17
* 1086 1375
= 1376 1
+ 1108 1108
+ 1375 1375
= 1379 1
+ 5 1108
+ 51 1381
+ 17 1375
+ 51 1383
= 1384 215
+ 17 215
+ 51 25
= 1386 1387
+ 111 8
+ 5 112
= 1389 1390
all 1391
spec 34 5 889
spec 1392 51 1393
spec 1388 5 1394
refl 1382
law 1396
subst 1385 1381 1370 1395 1397
+ 1375 1
= 1399 1387
+ 1108 1
= 1401 1061
all 1402
spec 23 51 889
spec 1403 5 1404
spec 1400 1108 1405
subst 1380 1382 1371 1398 1406
* 51 1108
+ 1408 1408
* 51 1375
+ 1410 1410
= 1411 1
+ 1108 1408
+ 1375 1410
= 1414 1399
= 1410 1
* 51 51
+ 1417 1091
* 51 17
+ 1417 1419
= 1420 1
+ 51 1091
+ 51 1419
= 1423 215
spec 56 5 889
refl 1422
law 1426
subst 1424 1091 5 1425 1427
+ 1 1419
= 1420 1429
spec 56 51 889
refl 1418
law 1432
subst 1430 1417 51 1431 1433
subst 1421 1422 1108 1428 1434
* 51 215
+ 1417 55
= 1436 1437
* 51 8
+ 1091 55
= 1439 1440
all 1441
spec 74 51 889
spec 1442 51 1443
spec 1438 5 1444
subst 1416 1418 1108 1435 1445
refl 1413
law 1447
subst 1415 1408 1108 1446 1448
+ 1 1410
= 1411 1450
refl 1409
law 1452
subst 1451 1408 1108 1446 1453
subst 1412 1413 1378 1449 1454
spec 1107 1108 1114
subst 1377 1409 1378 1455 1456
subst 1377 1378 1371 1407 1457
* 1086 6
* 1086 167
= 1460 1087
= 167 1
= 25 42
spec 15 5 889
spec 1463 51 1464
+ 17 51
= 1 1466
= 1466 1
+ 5 0
s 1469
+ 17 0
s 1471
= 1472 192
add0 5
law 1474
refl 1470
law 1476
subst 1473 1469 5 1475 1477
addS 5 0
law 1479
subst 1468 1470 6 1478 1480
refl 1068
law 1482
subst 1467 1068 6 1481 1483
subst 1462 1068 1108 1465 1484
refl 1459
law 1486
subst 1461 6 1108 1485 1487
* 1 167
= 1340 1489
refl 1362
law 1491
subst 1490 320 1086 1133 1492
subst 1373 1459 1374 1488 1493
subst 1373 1374 1371 1458 1494
subst 1372 1362 1371 1495 1492
+ 1370 51
+ 17 17
+ 51 1498
+ 1499 51
= 1500 1
+ 51 1057
+ 1498 51
+ 51 1503
= 1504 215
= 1503 1
+ 17 1466
= 1507 25
refl 1069
law 1509
subst 1508 1068 1108 1465 1510
+ 1498 1
+ 17 25
= 1512 1513
= 158 1389
all 1515
spec 23 5 889
spec 1516 5 1517
spec 1514 51 1518
subst 1506 1069 1381 1511 1519
subst 1506 1381 1370 1395 1520
refl 1502
law 1522
subst 1505 1057 1370 1521 1523
+ 1499 1
+ 51 1512
= 1525 1526
spec 1403 1056 1404
spec 1527 51 1528
subst 1501 1502 1371 1524 1529
s 1370
= 1 1500
+ 1370 0
s 1533
+ 1499 0
s 1535
= 1536 192
add0 1370
law 1538
refl 1534
law 1540
subst 1537 1533 1370 1539 1541
addS 1370 0
law 1543
subst 1501 1534 1531 1542 1544
refl 1497
law 1546
subst 1532 1497 1531 1545 1547
= 1291 192
= 894 1066
= 893 1
* 1086 17
= 1552 1
+ 1419 1419
= 1554 1
+ 17 1419
= 1556 25
refl 1095
law 1558
subst 1557 1091 5 1425 1559
= 1554 1429
refl 1092
law 1562
subst 1561 1091 5 1425 1563
subst 1555 1095 1056 1560 1564
spec 1107 5 1114
subst 1553 1092 1056 1565 1566
* 1 17
= 893 1568
refl 843
law 1570
subst 1569 320 1086 1133 1571
subst 1551 1088 1056 1567 1572
subst 1550 843 1056 1573 1043
subst 895 1057 1370 1521 1574
refl 1336
law 1576
subst 1549 844 1370 1575 1577
subst 1366 1531 1497 1548 1578
subst 1366 1497 1371 1530 1579
subst 1366 1371 1362 1496 1580
mp 1365 1369 1581
mp 1349 1364 1582
= 896 894
imp 1584 83
all 1585
imp 1586 83
= 1341 843
imp 1588 83
all 1589
imp 1590 83
= 1355 893
imp 1592 83
all 1593
imp 1594 83
= 898 5
imp 1596 83
all 1597
imp 1598 83
imp 1599 1359
imp 1595 1600
* 320 469
+ 1602 1
= 1603 17
imp 1604 83
all 1605
imp 1606 83
= 1603 5
imp 1608 83
all 1609
imp 1610 83
imp 107 1611
imp 1607 1612
all 1613
spec 124 1362 889
spec 1614 332 1615
spec 1601 844 1616
+ 320 1
= 1618 320
imp 1619 83
all 1620
imp 1621 83
= 492 5
imp 1623 83
all 1624
imp 1625 83
= 1355 843
imp 1627 83
all 1628
imp 1629 83
imp 1626 1630
imp 1622 1631
= 898 843
imp 1633 83
all 1634
imp 1635 83
imp 107 1636
imp 1622 1637
all 1638
= 1618 111
imp 1640 83
all 1641
imp 1642 83
= 898 147
imp 1644 83
all 1645
imp 1646 83
imp 107 1647
imp 1643 1648
all 1649
all 1650
spec 156 320 889
spec 1651 320 1652
spec 1639 6 1653
spec 1632 1 1654
spec 91 320 889
mp 1622 1655 1656
spec 467 1 889
spec 466 5 1658
mp 1290 1659 889
mp 185 1657 1660
mp 1591 1617 1661
imp 1085 1599
spec 109 332 889
spec 1663 844 1664
mp 845 1665 889
mp 1587 1662 1666
mp 1345 1583 1667
mp 1296 1339 1668
spec 91 844 889
mp 1302 1669 1670
mp 1296 1297 1671
mp 83 889 1672
intro 1673
s 893
+ 1675 1
= 1676 893
imp 1677 83
all 1678
imp 1679 83
spec 180 843 889
= 898 893
imp 1682 83
all 1683
imp 1684 83
s 911
+ 1686 1
= 1687 911
imp 1688 83
all 1689
imp 1690 83
= 912 5
imp 1692 83
all 1693
imp 1694 83
= 1687 5
imp 1696 83
all 1697
imp 1698 83
imp 1695 1699
imp 1691 1700
s 1321
+ 1702 1
= 1703 17
imp 1704 83
all 1705
imp 1706 83
= 1703 5
imp 1708 83
all 1709
imp 1710 83
imp 107 1711
imp 1707 1712
all 1713
s 843
spec 124 1715 889
spec 1714 843 1716
spec 1701 843 1717
= 896 893
imp 1719 83
all 1720
imp 1721 83
= 1676 843
imp 1723 83
all 1724
imp 1725 83
= 1687 893
imp 1727 83
all 1728
imp 1729 83
imp 1599 1699
imp 1730 1731
spec 1714 332 1716
spec 1732 843 1733
= 1715 332
= 1675 1
imp 1736 1699
spec 109 1715 889
spec 1737 332 1738
= 1 843
subst 1740 332 844 889 1135
subst 1211 844 1370 1575 1043
s 1056
= 1 1503
+ 1056 0
s 1745
+ 1498 0
s 1747
= 1748 192
add0 1056
law 1750
refl 1746
law 1752
subst 1749 1745 1056 1751 1753
addS 1056 0
law 1755
subst 1506 1746 1743 1754 1756
refl 1057
law 1758
subst 1744 1057 1743 1757 1759
= 1675 192
refl 1715
law 1762
subst 1761 843 1056 1573 1763
subst 1736 1743 1057 1760 1764
subst 1736 1057 1370 1521 1765
subst 1736 1370 844 1742 1766
subst 1736 844 332 1741 1767
mp 1735 1739 1768
mp 1726 1734 1769
spec 1639 1 1653
spec 1638 5 1771
mp 1622 1772 1656
mp 203 1773 889
mp 1722 1770 1774
mp 1680 1718 1775
spec 91 843 889
mp 1685 1776 1777
mp 1680 1681 1778
mp 83 889 1779
intro 1780
mp 1290 1674 1781
intro 1782
dne 1783
intro 1784
gen 1785
gen 1786
mp 848 1289 1787
intro 1788
imp 883 346
spec 348 5 889
spec 1790 1 1791
mp 344 1792 889
= 332 17
imp 1794 83
all 1795
imp 1796 83
imp 1238 1797
imp 1797 1238
imp 1799 83
imp 1798 1800
spec 363 5 889
mp 1799 889 889
intro 1803
intro 1804
mp 1801 1802 1805
intro 1806
dne 1807
imp 190 1797
imp 1797 190
imp 1810 83
imp 1809 1811
= 332 111
imp 1813 83
all 1814
imp 1815 83
imp 190 1816
imp 1816 190
imp 1818 83
imp 1817 1819
imp 1820 83
imp 883 1821
= 70 126
imp 1823 83
all 1824
imp 1825 83
imp 190 1826
imp 1826 190
imp 1828 83
imp 1827 1829
imp 1830 83
imp 818 1831
all 1832
spec 796 5 889
spec 1833 320 1834
spec 1822 1 1835
mp 344 1836 889
mp 1809 889 889
intro 1838
intro 1839
mp 1812 1837 1840
intro 1841
dne 1842
mp 190 1843 889
mp 1797 1808 1844
mp 1238 889 1845
intro 1846
mp 191 1793 1847
intro 1848
gen 1849
intro 1850
mp 837 889 1851
imp 344 83
all 1853
spec 315 1 889
spec 314 320 1855
= 0 51
= 215 51
imp 1858 83
all 1859
imp 1860 83
= 0 1
imp 1862 83
imp 219 1863
spec 188 0 889
spec 1864 51 1865
spec 225 0 889
mp 1861 1866 1867
imp 883 345
spec 1869 1 889
mp 344 1870 889
imp 883 190
all 1872
imp 1238 1873
imp 1873 1238
imp 1875 83
imp 1874 1876
spec 832 5 889
mp 1874 889 889
intro 1879
intro 1880
mp 1877 1878 1881
intro 1882
dne 1883
mp 1238 1884 889
spec 1872 1 1885
mp 344 1886 889
subst 322 1 0 1887 1040
subst 1862 1 51 1871 1888
mp 1857 1868 1889
mp 83 889 1890
intro 1891
gen 1892
mp 1854 1856 1893
intro 1894
dne 1895
intro 1896
intro 1897
mp 838 1852 1898
intro 1899
gen 1900
mp 842 1789 1901
intro 1902
+ 17 843
+ 0 332
= 1904 1905
imp 1906 83
all 1907
imp 1908 83
imp 1909 83
all 1910
imp 1911 83
+ 111 69
+ 0 70
= 1913 1914
imp 1915 83
all 1916
imp 1917 83
imp 1918 83
all 1919
imp 1920 83
imp 311 190
all 1922
imp 219 1923
imp 1921 1924
spec 824 1 889
spec 823 0 1926
spec 1925 320 1927
imp 358 1912
spec 594 320 889
spec 1929 1 1930
spec 363 1 889
mp 359 889 889
intro 1933
intro 1934
mp 362 1932 1935
intro 1936
dne 1937
mp 354 1938 889
mp 358 1931 1939
mp 1912 1928 1940
= 1086 320
spec 325 51 889
= 1 320
refl 320
law 1945
subst 1944 320 1086 1133 1946
mp 1942 1943 1947
intro 1948
mp 327 1941 1949
intro 1950
mp 828 889 1951
mp 360 889 889
intro 1953
intro 1954
mp 362 1932 1955
intro 1956
dne 1957
imp 1912 358
spec 407 320 889
spec 1959 1 1960
+ 111 843
= 1962 1905
imp 1963 83
all 1964
imp 1965 83
imp 1966 83
all 1967
imp 1968 83
+ 126 843
+ 17 332
= 1970 1971
imp 1972 83
all 1973
imp 1974 83
imp 1975 83
all 1976
imp 1977 83
spec 1872 1 889
mp 344 1979 889
+ 111 332
= 1904 1981
imp 1982 83
all 1983
imp 1984 83
imp 1985 83
all 1986
imp 1987 83
= 1962 1971
imp 1989 83
all 1990
imp 1991 83
imp 1992 83
all 1993
imp 1994 83
imp 1995 1988
all 1996
spec 431 320 889
spec 1997 1 1998
spec 1996 5 1999
+ 126 332
= 1904 2001
imp 2002 83
all 2003
imp 2004 83
imp 2005 83
all 2006
imp 2007 83
imp 883 2008
+ 471 271
= 393 2010
imp 2011 83
all 2012
imp 2013 83
imp 2014 83
all 2015
imp 2016 83
imp 818 2017
all 2018
spec 548 5 889
spec 2019 320 2020
spec 2009 1 2021
mp 344 2022 889
mp 1988 2000 2023
subst 1978 1 0 1980 2024
mp 1969 889 2025
intro 2026
gen 2027
mp 1854 1856 2028
intro 2029
dne 2030
mp 1912 1961 2031
mp 358 1958 2032
intro 2033
mp 829 1952 2034
intro 2035
gen 2036
mp 833 1903 2037
intro 2038
= 492 17
imp 2040 83
all 2041
imp 2042 83
= 168 126
imp 2044 83
all 2045
imp 2046 83
imp 437 103
imp 2047 2048
imp 651 2049
all 2050
spec 641 5 889
spec 2051 1 2052
spec 639 17 2053
+ 471 147
= 2055 538
imp 2056 83
all 2057
imp 2058 83
imp 2059 83
all 2060
imp 2061 83
+ 728 411
= 410 2063
imp 2064 83
all 2065
imp 2066 83
imp 2067 83
all 2068
imp 2069 83
+ 728 409
= 2071 412
imp 2072 83
all 2073
imp 2074 83
imp 2075 83
all 2076
imp 2077 83
imp 2078 419
imp 2070 2079
+ 126 729
+ 111 731
= 2081 2082
imp 2083 83
all 2084
imp 2085 83
imp 2086 83
all 2087
imp 2088 83
+ 111 729
+ 17 731
= 2090 2091
imp 2092 83
all 2093
imp 2094 83
imp 2095 83
all 2096
imp 2097 83
= 2081 2091
imp 2099 83
all 2100
imp 2101 83
imp 2102 83
all 2103
imp 2104 83
imp 2098 2105
imp 2089 2106
all 2107
all 2108
spec 663 5 889
spec 2109 1 2110
spec 661 111 2111
spec 2080 17 2112
imp 264 949
= 272 471
imp 2115 83
all 2116
imp 2117 83
imp 2118 83
imp 249 2119
imp 2120 83
imp 270 2121
imp 2122 83
imp 2114 2123
imp 2124 83
= 420 2063
imp 2126 83
all 2127
imp 2128 83
imp 2129 83
all 2130
imp 2131 83
imp 2125 2132
imp 289 977
= 300 728
imp 2135 83
all 2136
imp 2137 83
imp 2138 83
imp 299 2139
imp 2140 83
imp 295 2141
imp 2142 83
imp 2134 2143
imp 2144 83
v n7
+ 2146 271
= 393 2147
imp 2148 83
all 2149
imp 2150 83
imp 2151 83
all 2152
imp 2153 83
imp 2145 2154
all 2155
spec 548 111 889
spec 2156 5 2157
spec 2133 1 2158
mp 818 2159 889
mp 2017 2113 2160
mp 2062 2161 889
mp 545 2054 2162
mp 815 889 889
intro 2164
intro 2165
mp 817 889 2166
intro 2167
dne 2168
= 215 227
imp 2170 83
all 2171
imp 2172 83
= 215 469
imp 2174 83
all 2175
imp 2176 83
= 470 5
imp 2178 83
all 2179
imp 2180 83
imp 2181 219
imp 2177 2182
imp 107 219
imp 295 2184
all 2185
spec 124 51 889
spec 2186 167 2187
spec 2183 5 2188
= 2 111
imp 2190 83
all 2191
imp 2192 83
imp 96 225
spec 174 0 889
spec 2194 17 2195
spec 96 17 889
mp 2193 2196 2197
mp 2173 2189 2198
mp 2043 2199 889
mp 295 2169 2200
mp 299 889 889
intro 2202
intro 2203
mp 813 2201 2204
intro 2205
dne 2206
mp 299 2163 2207
mp 2043 2208 889
intro 2209
gen 2210
intro 2211
intro 2212
gen 2213
gen 2214
gen 2215
mp 825 2039 2216
intro 2217
+ 126 147
= 2219 394
imp 2220 83
all 2221
imp 2222 83
imp 2223 83
all 2224
imp 2225 83
+ 0 411
= 420 2227
imp 2228 83
all 2229
imp 2230 83
imp 2231 83
all 2232
imp 2233 83
imp 2234 382
spec 407 5 889
spec 2235 17 2236
+ 471 409
= 2238 412
imp 2239 83
all 2240
imp 2241 83
imp 2242 83
all 2243
imp 2244 83
+ 17 562
= 2246 575
imp 2247 83
all 2248
imp 2249 83
imp 2250 83
all 2251
imp 2252 83
imp 651 2253
all 2254
spec 431 5 889
spec 2255 1 2256
spec 429 17 2257
+ 471 411
= 420 2259
imp 2260 83
all 2261
imp 2262 83
imp 2263 83
all 2264
imp 2265 83
imp 283 2266
imp 289 949
= 300 471
imp 2269 83
all 2270
imp 2271 83
imp 2272 83
imp 299 2273
imp 2274 83
imp 295 2275
imp 2276 83
imp 2268 2277
imp 2278 83
+ 728 271
= 393 2280
imp 2281 83
all 2282
imp 2283 83
imp 2284 83
all 2285
imp 2286 83
imp 2279 2287
all 2288
spec 548 17 889
spec 2289 5 2290
spec 2267 1 2291
mp 311 2292 889
mp 545 2258 2293
subst 2245 1 0 889 2294
mp 2226 2237 2295
intro 2296
mp 789 889 2297
imp 264 190
= 272 0
imp 2300 83
all 2301
imp 2302 83
imp 2303 83
imp 249 2304
imp 2305 83
imp 270 2306
imp 2307 83
imp 2299 2308
imp 2309 83
imp 2310 83
all 2311
imp 781 83
all 2313
imp 2314 83
spec 315 0 889
spec 2315 5 2316
= 111 0
imp 2318 190
= 215 126
imp 2320 83
all 2321
imp 2322 83
+ 411 5
= 2324 0
imp 2325 83
all 2326
imp 2327 83
imp 2328 83
imp 437 2329
imp 2330 83
imp 2323 2331
imp 2332 83
imp 2319 2333
imp 2334 83
imp 2335 190
spec 783 17 889
spec 2336 1 2337
mp 2310 2338 889
= 2238 2227
imp 2340 83
all 2341
imp 2342 83
imp 2343 83
all 2344
imp 2345 83
imp 2346 103
imp 103 2346
imp 2348 83
imp 2347 2349
= 17 126
imp 2318 2351
= 492 126
imp 2353 83
all 2354
imp 2355 83
+ 411 111
= 2357 471
imp 2358 83
all 2359
imp 2360 83
imp 2361 83
imp 2356 2362
imp 2363 83
imp 2323 2364
imp 2365 83
imp 2352 2366
imp 2367 83
+ 728 562
+ 0 565
= 2369 2370
imp 2371 83
all 2372
imp 2373 83
imp 2374 83
all 2375
imp 2376 83
imp 2377 513
imp 513 2377
imp 2379 83
imp 2378 2380
imp 2381 83
imp 2335 2382
imp 2368 2383
= 5 471
imp 692 2385
= 703 728
imp 2387 83
all 2388
imp 2389 83
imp 2390 83
imp 702 2391
imp 2392 83
imp 698 2393
imp 2394 83
imp 2386 2395
imp 2396 83
imp 692 190
= 716 0
imp 2399 83
all 2400
imp 2401 83
imp 2402 83
imp 506 2403
imp 2404 83
imp 698 2405
imp 2406 83
imp 2398 2407
imp 2408 83
+ 2146 729
+ 0 731
= 2410 2411
imp 2412 83
all 2413
imp 2414 83
imp 2415 83
all 2416
imp 2417 83
imp 2418 103
imp 103 2418
imp 2420 83
imp 2419 2421
imp 2422 83
imp 2409 2423
imp 2397 2424
all 2425
= 471 0
= 5 728
imp 2427 2428
= 215 728
imp 2430 83
all 2431
imp 2432 83
= 168 728
imp 2434 83
all 2435
imp 2436 83
+ 731 17
= 2438 2146
imp 2439 83
all 2440
imp 2441 83
imp 2442 83
imp 2437 2443
imp 2444 83
imp 2433 2445
imp 2446 83
imp 2429 2447
imp 2448 83
imp 2427 290
= 7 728
imp 2451 83
all 2452
imp 2453 83
+ 731 5
= 2455 111
imp 2456 83
all 2457
imp 2458 83
imp 2459 83
imp 2454 2460
imp 2461 83
imp 2433 2462
imp 2463 83
imp 2450 2464
imp 2465 83
v n8
* 2146 5
+ 2467 2468
* 2146 1
+ 126 2470
= 2469 2471
imp 2472 83
all 2473
imp 2474 83
imp 2475 83
all 2476
imp 2477 83
imp 2478 103
imp 103 2478
imp 2480 83
imp 2479 2481
imp 2482 83
imp 2466 2483
imp 2449 2484
all 2485
all 2486
= 728 0
imp 2488 693
= 215 2146
imp 2490 83
all 2491
imp 2492 83
= 168 2146
imp 2494 83
all 2495
imp 2496 83
+ 2470 17
= 2498 126
imp 2499 83
all 2500
imp 2501 83
imp 2502 83
imp 2497 2503
imp 2504 83
imp 2493 2505
imp 2506 83
imp 2489 2507
imp 2508 83
imp 2488 290
= 7 2146
imp 2511 83
all 2512
imp 2513 83
+ 2470 5
= 2515 111
imp 2516 83
all 2517
imp 2518 83
imp 2519 83
imp 2514 2520
imp 2521 83
imp 2493 2522
imp 2523 83
imp 2510 2524
imp 2525 83
* 2467 5
+ 471 2527
* 2467 1
+ 126 2529
= 2528 2530
imp 2531 83
all 2532
imp 2533 83
imp 2534 83
all 2535
imp 2536 83
imp 2537 103
imp 103 2537
imp 2539 83
imp 2538 2540
imp 2541 83
imp 2526 2542
imp 2509 2543
all 2544
all 2545
all 2546
spec 750 17 889
spec 2547 111 2548
spec 2487 0 2549
spec 2426 5 2550
spec 2384 1 2551
mp 764 2552 889
mp 2310 2553 889
mp 2347 889 889
intro 2555
intro 2556
mp 2350 2554 2557
intro 2558
dne 2559
= 271 126
imp 2561 83
all 2562
imp 2563 83
= 411 5
imp 2565 83
all 2566
imp 2567 83
= 2246 2370
imp 2569 83
all 2570
imp 2571 83
imp 2572 83
all 2573
imp 2574 83
imp 2568 2575
spec 594 17 889
spec 2576 111 2577
mp 2564 2578 889
mp 2346 2560 2579
subst 513 1 0 2339 2580
mp 289 889 2581
intro 2582
gen 2583
mp 2312 2317 2584
intro 2585
dne 2586
intro 2587
mp 790 2298 2588
intro 2589
intro 2590
gen 2591
gen 2592
gen 2593
mp 797 2218 2594
intro 2595
= 0 0
imp 289 2597
+ 70 0
= 2599 0
imp 2600 83
all 2601
imp 2602 83
imp 2603 83
imp 295 2604
imp 2605 83
imp 295 2606
imp 2607 83
imp 2598 2608
imp 2609 83
= 753 0
imp 2611 83
all 2612
imp 2613 83
imp 2614 83
imp 636 2615
imp 2616 83
imp 270 2617
imp 2618 83
imp 433 2619
imp 2620 83
imp 2310 103
imp 2621 2622
imp 2318 289
+ 411 17
= 2625 0
imp 2626 83
all 2627
imp 2628 83
imp 2629 83
imp 2047 2630
imp 2631 83
imp 2323 2632
imp 2633 83
imp 2624 2634
imp 2635 83
imp 2335 103
imp 2636 2637
all 2638
all 2623
all 2640
spec 769 0 889
spec 2641 5 2642
spec 2639 1 2643
spec 2623 0 2644
mp 781 2645 889
refl 0
law 2647
intro 2648
mp 2598 889 2649
mp 295 889 889
* 5 0
+ 2652 0
= 2653 0
spec 2601 0 889
* 17 0
+ 2656 0
= 2657 1
+ 0 0
add0 0
law 2660
+ 1 0
= 2657 2662
mul0 5
law 2664
refl 2653
law 2666
subst 2663 2652 0 2665 2667
subst 2658 2659 0 2661 2668
mp 2654 2655 2669
intro 2670
mp 2603 2651 2671
intro 2672
intro 2673
mp 2607 2650 2674
intro 2675
mp 2610 2646 2676
intro 2677
gen 2678
gen 2679
mp 784 2596 2680
intro 2681
imp 264 83
imp 2356 755
imp 2684 83
= 2625 471
imp 2686 83
all 2687
imp 2688 83
imp 2689 83
imp 2047 2690
imp 2691 83
= 111 17
imp 496 2687
imp 2694 83
imp 2693 83
imp 103 2696
= 470 471
imp 2698 83
all 2699
imp 2700 83
+ 409 111
= 2702 471
imp 2703 83
imp 2701 2704
imp 2705 83
+ 472 1
= 2707 728
imp 2708 83
all 2709
imp 2710 83
* 471 17
+ 2712 126
= 2713 728
imp 2714 83
imp 2711 2715
imp 2716 83
+ 562 1
= 2718 728
imp 2719 83
imp 2454 2720
imp 2721 83
= 126 1
imp 2723 83
imp 37 2724
imp 2725 83
imp 2722 2726
imp 2717 2727
s 728
+ 2729 1
= 2730 2146
imp 2731 83
all 2732
imp 2733 83
* 728 111
+ 2735 471
= 2736 2146
imp 2737 83
imp 2734 2738
imp 2739 83
+ 729 1
= 2741 2146
imp 2742 83
imp 2514 2743
imp 2744 83
= 471 1
imp 2746 83
imp 512 2747
imp 2748 83
imp 2745 2749
imp 2740 2750
all 2751
= 492 2467
imp 2753 83
all 2754
imp 2755 83
* 2146 126
+ 2757 17
= 2758 2467
imp 2759 83
imp 2756 2760
imp 2761 83
= 7 2467
imp 2763 83
all 2764
imp 2765 83
+ 2468 1
= 2767 2467
imp 2768 83
imp 2766 2769
imp 2770 83
= 126 5
imp 2772 514
imp 2773 83
imp 2771 2774
imp 2762 2775
all 2776
all 2777
v n9
= 492 2779
imp 2780 83
all 2781
imp 2782 83
* 2467 111
+ 2784 17
= 2785 2779
imp 2786 83
imp 2783 2787
imp 2788 83
= 7 2779
imp 2790 83
all 2791
imp 2792 83
+ 2527 1
= 2794 2779
imp 2795 83
imp 2793 2796
imp 2797 83
imp 2798 516
imp 2789 2799
all 2800
all 2801
all 2802
v n10
= 498 2804
imp 2805 83
imp 496 2806
imp 2807 83
= 507 2804
imp 2809 83
imp 506 2810
imp 2811 83
imp 2812 516
imp 2808 2813
all 2814
all 2815
all 2816
all 2817
spec 523 471 889
spec 2818 126 2819
spec 2803 5 2820
spec 2778 111 2821
spec 2752 1 2822
spec 2728 17 2823
mp 2706 2824 889
mp 2695 2825 889
mp 2693 889 889
intro 2827
intro 2828
mp 2697 2826 2829
intro 2830
dne 2831
intro 2832
mp 496 889 889
mp 2686 2834 889
intro 2835
mp 2695 2833 2836
mp 2693 889 2837
intro 2838
gen 2839
mp 2688 889 2840
intro 2841
dne 2842
intro 2843
mp 2689 889 889
intro 2845
intro 2846
mp 2691 889 2847
intro 2848
dne 2849
mp 2689 2844 2850
intro 2851
mp 2047 889 889
intro 2853
intro 2854
mp 2691 889 2855
intro 2856
dne 2857
mp 2047 2852 2858
intro 2859
= 5 126
imp 2318 2861
imp 2323 2692
imp 2863 83
imp 2862 2864
mp 2863 889 889
intro 2866
intro 2867
mp 2865 889 2868
intro 2869
dne 2870
= 0 111
imp 2872 83
= 2 126
imp 2874 83
all 2875
imp 2876 83
imp 1863 219
imp 96 2878
spec 209 0 889
spec 2879 111 2880
spec 96 111 889
mp 2877 2881 2882
subst 190 0 111 889 2648
mp 2318 889 2884
intro 2885
mp 2873 2883 2886
mp 2323 2871 2887
mp 2692 2860 2888
intro 2889
mp 2356 889 889
mp 754 2891 889
intro 2892
mp 2685 2890 2893
mp 37 889 2894
intro 2895
gen 2896
mp 756 889 2897
intro 2898
dne 2899
intro 2900
mp 757 889 889
intro 2902
intro 2903
mp 759 889 2904
intro 2905
dne 2906
mp 757 2901 2907
intro 2908
mp 636 889 889
intro 2910
intro 2911
mp 759 889 2912
intro 2913
dne 2914
mp 636 2909 2915
intro 2916
mp 761 889 889
intro 2918
intro 2919
mp 763 889 2920
intro 2921
dne 2922
= 0 17
imp 2924 83
spec 2879 17 2880
mp 2193 2926 2197
subst 190 0 17 889 2648
mp 264 889 2928
intro 2929
mp 2925 2927 2930
mp 270 2923 2931
mp 760 2917 2932
mp 103 889 2933
intro 2934
mp 266 889 889
intro 2936
intro 2937
mp 282 889 2938
intro 2939
dne 2940
mp 264 2941 889
subst 322 1 111 2942 1040
mp 752 889 889
intro 2944
intro 2945
mp 763 889 2946
intro 2947
dne 2948
mp 264 2949 889
subst 513 111 1 2943 2950
mp 103 889 2951
intro 2952
mp 2683 2935 2953
intro 2954
dne 2955
intro 2956
intro 2957
gen 2958
gen 2959
gen 2960
gen 2961
mp 770 2682 2962
intro 2963
imp 692 83
+ 126 2468
+ 17 2470
= 2966 2967
imp 2968 83
all 2969
imp 2970 83
imp 2971 83
all 2972
imp 2973 83
= 492 728
imp 2975 83
all 2976
imp 2977 83
imp 2454 513
imp 2978 2979
imp 2974 2980
+ 111 2527
+ 17 2529
= 2982 2983
imp 2984 83
all 2985
imp 2986 83
imp 2987 83
all 2988
imp 2989 83
imp 2514 103
imp 2497 2991
imp 2990 2992
all 2993
spec 641 126 889
spec 2994 5 2995
spec 2981 1 2996
= 730 2091
imp 2998 83
all 2999
imp 3000 83
imp 3001 83
all 3002
imp 3003 83
+ 471 731
= 2090 3005
imp 3006 83
all 3007
imp 3008 83
imp 3009 83
all 3010
imp 3011 83
+ 728 2470
= 2966 3013
imp 3014 83
all 3015
imp 3016 83
imp 3017 83
all 3018
imp 3019 83
+ 728 2468
= 3021 2967
imp 3022 83
all 3023
imp 3024 83
imp 3025 83
all 3026
imp 3027 83
imp 3028 2974
imp 3020 3029
+ 111 2529
= 2528 3031
imp 3032 83
all 3033
imp 3034 83
imp 3035 83
all 3036
imp 3037 83
= 2528 2983
imp 3039 83
all 3040
imp 3041 83
imp 3042 83
all 3043
imp 3044 83
imp 2990 3045
imp 3038 3046
all 3047
* 2779 5
+ 126 3049
* 2779 1
+ 111 3051
= 3050 3052
imp 3053 83
all 3054
imp 3055 83
imp 3056 83
all 3057
imp 3058 83
+ 111 3049
+ 17 3051
= 3060 3061
imp 3062 83
all 3063
imp 3064 83
imp 3065 83
all 3066
imp 3067 83
= 3050 3061
imp 3069 83
all 3070
imp 3071 83
imp 3072 83
all 3073
imp 3074 83
imp 3068 3075
imp 3059 3076
all 3077
all 3078
spec 663 126 889
spec 3079 5 3080
spec 3048 111 3081
spec 3030 1 3082
imp 2427 949
= 2455 471
imp 3085 83
all 3086
imp 3087 83
imp 3088 83
imp 2454 3089
imp 3090 83
imp 2433 3091
imp 3092 83
imp 3084 3093
imp 3094 83
+ 17 2468
= 3096 3013
imp 3097 83
all 3098
imp 3099 83
imp 3100 83
all 3101
imp 3102 83
imp 3095 3103
spec 2156 126 2157
spec 3104 5 3105
mp 714 3106 889
mp 3012 3083 3107
+ 471 2470
= 3021 3109
imp 3110 83
all 3111
imp 3112 83
imp 3113 83
all 3114
imp 3115 83
+ 471 2468
= 3117 2967
imp 3118 83
all 3119
imp 3120 83
imp 3121 83
all 3122
imp 3123 83
imp 3124 3028
imp 3116 3125
+ 2146 2527
= 3127 3031
imp 3128 83
all 3129
imp 3130 83
imp 3131 83
all 3132
imp 3133 83
= 3127 2983
imp 3135 83
all 3136
imp 3137 83
imp 3138 83
all 3139
imp 3140 83
imp 2990 3141
imp 3134 3142
all 3143
spec 3079 111 3080
spec 3144 17 3145
spec 3126 1 3146
mp 739 3147 889
+ 17 729
= 3149 732
imp 3150 83
all 3151
imp 3152 83
imp 3153 83
all 3154
imp 3155 83
+ 111 2468
= 3157 2967
imp 3158 83
all 3159
imp 3160 83
imp 3161 83
all 3162
imp 3163 83
+ 111 2470
= 3096 3165
imp 3166 83
all 3167
imp 3168 83
imp 3169 83
all 3170
imp 3171 83
imp 3164 3172
+ 17 2527
= 3174 3031
imp 3175 83
all 3176
imp 3177 83
imp 3178 83
all 3179
imp 3180 83
imp 2990 3181
all 3182
spec 431 126 889
spec 3183 1 3184
spec 3173 17 3185
imp 2427 265
= 2455 126
imp 3188 83
all 3189
imp 3190 83
imp 3191 83
imp 2454 3192
imp 3193 83
imp 2433 3194
imp 3195 83
imp 3187 3196
imp 3197 83
= 3096 3109
imp 3199 83
all 3200
imp 3201 83
imp 3202 83
all 3203
imp 3204 83
imp 3198 3205
spec 2289 126 2290
spec 3206 1 3207
mp 727 3208 889
mp 3156 3186 3209
mp 2105 3148 3210
mp 3004 3108 3211
mp 2098 2997 3212
mp 711 889 889
intro 3214
intro 3215
mp 713 889 3216
intro 3217
dne 3218
= 0 126
imp 3220 83
= 2 471
imp 3222 83
all 3223
imp 3224 83
spec 2879 126 2880
spec 96 126 889
mp 3225 3226 3227
subst 190 0 126 889 2648
mp 692 889 3229
intro 3230
mp 3221 3228 3231
mp 698 3219 3232
mp 702 889 889
intro 3234
intro 3235
mp 709 3233 3236
intro 3237
dne 3238
mp 702 3213 3239
mp 724 889 889
intro 3241
intro 3242
mp 726 889 3243
intro 3244
dne 3245
mp 698 3246 3232
mp 506 889 889
intro 3248
intro 3249
mp 722 3247 3250
intro 3251
dne 3252
mp 506 3240 3253
mp 103 889 3254
intro 3255
mp 715 889 889
intro 3257
intro 3258
mp 726 889 3259
intro 3260
dne 3261
mp 692 3262 889
subst 322 1 17 3263 1040
+ 471 675
+ 126 48
= 3265 3266
imp 3267 83
all 3268
imp 3269 83
imp 3270 83
all 3271
imp 3272 83
imp 3273 2693
imp 2693 3273
imp 3275 83
imp 3274 3276
+ 728 675
= 3278 677
imp 3279 83
all 3280
imp 3281 83
imp 3282 83
all 3283
imp 3284 83
imp 3285 2723
imp 2723 3285
imp 3287 83
imp 3286 3288
imp 3289 83
spec 690 111 889
spec 3290 17 3291
mp 3274 889 889
intro 3293
intro 3294
mp 3277 3292 3295
intro 3296
dne 3297
+ 728 69
+ 471 70
= 3299 3300
imp 3301 83
all 3302
imp 3303 83
imp 3304 83
all 3305
imp 3306 83
subst 3307 126 0 889 889
mp 3273 3298 3308
subst 2723 17 1 3264 3309
mp 694 889 889
intro 3311
intro 3312
mp 713 889 3313
intro 3314
dne 3315
mp 692 3316 889
subst 513 111 1 3310 3317
mp 103 889 3318
intro 3319
mp 2965 3256 3320
intro 3321
dne 3322
intro 3323
mp 740 889 3324
= 2090 732
imp 3326 83
all 3327
imp 3328 83
imp 3329 83
all 3330
imp 3331 83
= 730 2082
imp 3333 83
all 3334
imp 3335 83
imp 3336 83
all 3337
imp 3338 83
= 3021 2471
imp 3340 83
all 3341
imp 3342 83
imp 3343 83
all 3344
imp 3345 83
imp 2974 3028
imp 3346 3347
spec 3144 5 3145
spec 3348 17 3349
= 3096 2471
imp 3351 83
all 3352
imp 3353 83
imp 3354 83
all 3355
imp 3356 83
imp 2974 3357
spec 3183 5 3184
spec 3358 111 3359
mp 3012 3360 3107
mp 3339 3350 3361
subst 290 5 1 889 1241
subst 3205 1 5 3363 3209
mp 3332 3362 3364
intro 3365
mp 741 3325 3366
intro 3367
intro 3368
intro 3369
gen 3370
gen 3371
gen 3372
gen 3373
gen 3374
mp 751 2964 3375
intro 3376
* 0 17
+ 126 3378
= 3379 1
= 676 1
add0 17
law 3382
= 676 112
spec 49 1 889
refl 677
law 3386
subst 3384 48 0 3385 3387
subst 3381 1471 17 3383 3388
subst 3380 677 17 3389 889
= 1 3379
+ 111 0
add0 111
law 3393
= 3379 127
spec 49 5 889
refl 676
law 3397
subst 3395 675 0 3396 3398
subst 3380 3392 111 3394 3399
subst 3391 676 111 3400 3398
subst 2723 676 17 3390 3401
mp 2693 889 3402
intro 3403
gen 3404
mp 680 889 3405
intro 3406
dne 3407
mp 37 889 3408
intro 3409
gen 3410
mp 683 889 3411
intro 3412
dne 3413
intro 3414
mp 685 889 3415
+ 126 675
= 3417 677
imp 3418 83
all 3419
imp 3420 83
imp 3421 83
all 3422
imp 3423 83
+ 17 675
= 3425 677
imp 3426 83
all 3427
imp 3428 83
imp 3429 83
all 3430
imp 3431 83
spec 673 0 889
spec 3432 5 3433
subst 3424 5 1 889 3434
intro 3435
mp 686 3416 3436
intro 3437
gen 3438
gen 3439
mp 691 3377 3440
intro 3441
+ 5 2656
+ 5 70
= 3443 3444
imp 3445 83
all 3446
imp 3447 83
spec 670 0 889
+ 1 2652
= 3450 3450
spec 3446 0 889
refl 3450
law 3453
mp 3451 3452 3454
intro 3455
mp 3448 3449 3456
intro 3457
gen 3458
gen 3459
mp 674 3442 3460
intro 3461
= 3117 2471
imp 3463 83
all 3464
imp 3465 83
imp 3466 83
all 3467
+ 471 2529
= 3127 3469
imp 3470 83
all 3471
imp 3472 83
imp 3473 83
all 3474
imp 3475 83
+ 2467 3049
+ 728 3051
= 3477 3478
imp 3479 83
all 3480
imp 3481 83
imp 3482 83
all 3483
imp 3484 83
* 2467 132
+ 2146 3486
= 3487 3469
imp 3488 83
all 3489
imp 3490 83
spec 3483 134 889
* 2146 134
+ 728 3493
* 2146 25
+ 126 3495
= 3494 3496
spec 3489 25 889
= 3487 1
* 2146 111
+ 728 3500
+ 3501 2468
* 2467 126
+ 2146 3503
* 2467 17
+ 3504 3505
= 3506 1
* 2146 17
+ 471 3508
+ 3509 2468
+ 728 2784
+ 3511 3505
= 3512 1
+ 3117 3508
+ 728 3505
+ 3515 2784
= 3516 1
+ 2471 3508
+ 2528 2784
= 3519 1
* 1 2146
* 17 2146
+ 3522 126
+ 3521 3523
* 2467 134
+ 471 3525
= 1 3526
= 3526 1
+ 3521 3522
+ 126 3529
* 5 2467
* 111 2467
+ 3531 3532
+ 471 3533
= 3534 1
+ 126 3522
+ 3521 3536
+ 471 3532
+ 3531 3538
+ 3531 1
= 3539 3540
+ 471 1
+ 1 471
= 3542 3543
spec 15 126 889
spec 3544 3522 3545
refl 3537
law 3547
subst 3541 3536 3523 3546 3548
+ 471 3540
+ 3531 3542
= 3550 3551
+ 728 8
+ 728 1
+ 5 3554
= 3553 3555
all 3556
spec 34 126 889
spec 3557 3521 3558
spec 3552 3522 3559
subst 3535 3537 3524 3549 3560
= 3526 3542
= 3525 1
* 2146 42
* 2467 623
= 3565 1
+ 2470 3508
+ 2527 2784
= 3568 1
+ 3521 3508
+ 3531 2784
= 3571 3540
* 1 2467
= 2529 3573
spec 66 2146 889
spec 3574 17 3575
refl 3570
law 3577
subst 3572 3508 3522 3576 3578
+ 1 2784
= 3568 3580
spec 3574 1 3575
refl 3567
law 3583
subst 3581 2470 3521 3582 3584
subst 3569 3570 3529 3579 3585
* 2467 8
+ 2527 2529
= 3587 3588
* 2779 8
+ 3049 3051
= 3590 3591
all 3592
spec 74 2146 889
spec 3593 1 3594
spec 3589 17 3595
subst 3566 3567 3529 3586 3596
= 3525 2529
+ 1 111
= 112 3599
spec 15 17 889
spec 3600 1 3601
refl 3495
law 3603
subst 3598 25 42 3602 3604
subst 3563 3564 3529 3597 3605
refl 3496
law 3607
subst 3562 3495 3529 3606 3608
subst 3528 3530 3524 3561 3609
subst 3527 3496 3524 3610 3608
+ 3521 126
+ 3612 3522
+ 3531 471
+ 3614 3532
= 3615 1
+ 3614 1
= 3617 3551
* 17 2779
+ 3619 5
+ 3620 1
+ 3619 8
= 3621 3622
all 3623
spec 23 3521 889
spec 3624 126 3625
spec 3618 3522 3626
subst 3616 3537 3524 3549 3627
+ 3612 3508
+ 3614 2784
= 3630 3617
refl 3629
law 3632
subst 3631 3508 3522 3576 3633
= 3519 3580
= 2528 1
+ 126 3521
spec 3544 3521 3545
= 2528 3542
refl 2471
law 3640
subst 3639 2470 3521 3582 3641
subst 3636 3637 3612 3638 3642
refl 3518
law 3644
subst 3635 2471 3612 3643 3645
subst 3520 3629 3613 3634 3646
subst 3520 3613 3524 3628 3647
subst 3520 3524 3496 3611 3648
= 3516 3580
refl 3514
law 3651
subst 3650 3117 2471 889 3652
subst 3517 3518 3496 3649 3653
* 5 2146
+ 3522 471
+ 3655 3656
= 1 3516
+ 3655 471
+ 3659 3522
* 17 2467
+ 3661 728
+ 3662 3532
= 3663 1
+ 471 3522
+ 3655 3665
+ 728 3532
+ 3661 3667
+ 3661 1
= 3668 3669
+ 1 728
= 3554 3671
spec 15 471 889
spec 3672 3522 3673
refl 3666
law 3675
subst 3670 3665 3656 3674 3676
+ 3662 1
+ 3661 3554
= 3678 3679
* 111 2779
+ 3681 5
+ 3682 1
+ 3681 8
= 3683 3684
all 3685
spec 23 3655 889
spec 3686 471 3687
spec 3680 3522 3688
subst 3664 3666 3657 3677 3689
+ 3659 3508
+ 3662 2784
= 3692 3678
refl 3691
law 3694
subst 3693 3508 3522 3576 3695
= 3515 1
+ 471 3655
spec 3672 3655 3673
= 3515 3554
spec 3574 5 3575
refl 3117
law 3702
subst 3700 2468 3655 3701 3703
subst 3697 3698 3659 3699 3704
subst 3650 3117 3659 3705 3652
subst 3517 3691 3660 3696 3706
subst 3517 3660 3657 3690 3707
subst 3658 3514 3657 3708 3652
+ 3656 3655
+ 3532 728
+ 3711 3661
= 3712 1
+ 3522 3659
+ 3532 3669
+ 3532 1
+ 3661 3716
= 3715 3717
* 126 2779
+ 3719 8
+ 3719 1
+ 5 3721
= 3720 3722
all 3723
spec 34 3522 889
spec 3724 3655 3725
spec 3718 471 3726
+ 3522 3698
+ 728 3661
+ 3532 3729
= 3730 3716
refl 3728
law 3732
subst 3731 3698 3659 3699 3733
+ 3711 1
+ 3532 3554
= 3735 3736
+ 3719 5
+ 3738 1
= 3739 3720
all 3740
spec 23 3522 889
spec 3741 471 3742
spec 3737 3655 3743
subst 3713 3728 3714 3734 3744
subst 3713 3714 3657 3727 3745
+ 3656 2468
+ 3711 3505
= 3748 3735
refl 3747
law 3750
subst 3749 2468 3655 3701 3751
+ 1 3505
= 3512 3753
= 3511 1
= 3511 3554
refl 3509
law 3757
subst 3756 3508 3522 3576 3758
subst 3755 3665 3656 3674 3759
refl 3510
law 3761
subst 3754 3509 3656 3760 3762
subst 3513 3747 3710 3752 3763
subst 3513 3710 3657 3746 3764
subst 3513 3657 3514 3709 3765
subst 3513 3514 3496 3654 3766
= 3506 3753
refl 3502
law 3769
subst 3768 3501 3509 889 3770
subst 3507 3510 3496 3767 3771
* 111 2146
+ 3773 728
+ 3655 3774
= 1 3506
+ 3774 3655
* 126 2467
+ 3778 2146
+ 3779 3661
= 3780 1
+ 3655 728
+ 3773 3782
+ 3778 3669
+ 3778 1
+ 3661 3785
= 3784 3786
* 471 2779
+ 3788 8
+ 3788 1
+ 5 3790
= 3789 3791
all 3792
spec 34 3773 889
spec 3793 3655 3794
spec 3787 728 3795
+ 728 3655
+ 3773 3797
+ 2146 3661
+ 3778 3799
= 3800 3785
+ 2146 1
+ 1 2146
= 3802 3803
spec 15 728 889
spec 3804 3655 3805
refl 3798
law 3807
subst 3801 3797 3782 3806 3808
+ 3779 1
+ 3778 3802
= 3810 3811
+ 3788 5
+ 3813 1
= 3814 3789
all 3815
spec 23 3773 889
spec 3816 728 3817
spec 3812 3655 3818
subst 3781 3798 3783 3809 3819
subst 3781 3783 3775 3796 3820
+ 3774 2468
+ 3779 3505
= 3823 3810
refl 3822
law 3825
subst 3824 2468 3655 3701 3826
= 3504 1
+ 728 3773
spec 3804 3773 3805
= 3504 3802
spec 3574 111 3575
refl 3501
law 3833
subst 3831 3500 3773 3832 3834
subst 3828 3829 3774 3830 3835
subst 3768 3501 3774 3836 3770
subst 3507 3822 3777 3827 3837
subst 3507 3777 3775 3821 3838
subst 3776 3502 3775 3839 3770
+ 3655 3773
+ 728 3841
+ 3661 3778
+ 2146 3843
= 3844 1
+ 3655 3829
+ 2146 3778
+ 3661 3847
= 3848 3669
refl 3846
law 3850
subst 3849 3829 3774 3830 3851
+ 2146 3669
+ 3661 3802
= 3853 3854
+ 2467 8
+ 2467 1
+ 5 3857
= 3856 3858
all 3859
spec 34 728 889
spec 3860 3655 3861
spec 3855 3773 3862
subst 3845 3846 3775 3852 3863
= 3487 3802
= 3486 1
* 2146 623
* 2467 561
= 3868 1
+ 2468 3500
+ 3505 3503
= 3871 1
+ 3655 3500
+ 3661 3503
= 3874 3669
refl 3873
law 3876
subst 3875 3500 3773 3832 3877
+ 1 3503
= 3871 3879
refl 3870
law 3881
subst 3880 2468 3655 3701 3882
subst 3872 3873 3841 3878 3883
* 2467 25
+ 3505 2529
= 3885 3886
spec 3593 5 3594
spec 3887 111 3888
subst 3869 3870 3841 3884 3889
= 3486 2529
+ 1 126
= 127 3892
spec 15 111 889
spec 3893 5 3894
refl 3493
law 3896
subst 3891 134 623 3895 3897
subst 3866 3867 3841 3890 3898
refl 3494
law 3900
subst 3865 3493 3841 3899 3901
subst 3499 3842 3775 3864 3902
subst 3499 3775 3502 3840 3903
subst 3499 3502 3496 3772 3904
mp 3497 3498 3905
intro 3906
mp 3491 3492 3907
intro 3908
mp 3485 889 3909
intro 3910
gen 3911
mp 3465 889 3912
intro 3913
dne 3914
mp 3476 889 3915
intro 3916
gen 3917
mp 3468 889 3918
intro 3919
dne 3920
mp 3346 889 3921
intro 3922
gen 3923
mp 578 889 3924
intro 3925
dne 3926
mp 3339 889 3927
intro 3928
gen 3929
mp 581 889 3930
intro 3931
dne 3932
intro 3933
intro 3934
gen 3935
gen 3936
gen 3937
gen 3938
mp 664 3462 3939
intro 3940
= 8 111
imp 3942 83
all 3943
imp 3944 83
imp 3945 513
imp 120 3946
spec 213 5 889
spec 3947 1 3948
+ 5 126
= 492 3950
imp 3951 83
all 3952
imp 3953 83
imp 3954 120
imp 658 3955
+ 5 471
= 168 3957
imp 3958 83
all 3959
imp 3960 83
imp 3961 107
imp 2098 3962
all 3963
spec 631 17 889
spec 3964 5 3965
spec 3956 1 3966
mp 419 3967 889
= 112 623
imp 3969 83
all 3970
imp 3971 83
= 127 5
imp 3973 83
all 3974
imp 3975 83
imp 3976 1626
imp 2356 3977
= 470 17
imp 3979 83
all 3980
imp 3981 83
imp 107 2181
imp 3982 3983
all 3984
spec 124 6 889
spec 3985 17 3986
spec 3978 42 3987
mp 636 3988 889
spec 3970 1 889
mp 1463 3990 3602
intro 3991
mp 3972 3989 3992
mp 627 3968 3993
mp 107 3949 3994
= 7 564
imp 3996 83
all 3997
imp 3998 83
= 168 3950
imp 4000 83
all 4001
imp 4002 83
imp 4003 107
imp 651 4004
spec 3964 1 3965
spec 4005 5 4006
+ 126 565
= 2246 4008
imp 4009 83
all 4010
imp 4011 83
imp 4012 83
all 4013
imp 4014 83
imp 658 4015
= 3149 2082
imp 4017 83
all 4018
imp 4019 83
imp 4020 83
all 4021
imp 4022 83
imp 2098 4023
all 4024
spec 431 17 889
spec 4025 5 4026
spec 4016 1 4027
mp 419 4028 889
mp 428 4007 4029
= 112 564
imp 4031 83
all 4032
imp 4033 83
imp 3976 185
imp 2047 4035
+ 5 17
imp 107 1626
imp 2043 4038
all 4039
spec 124 192 889
spec 4040 17 4041
spec 4036 4037 4042
mp 249 4043 889
= 18 4037
spec 4032 5 889
spec 3600 5 3601
mp 4045 4046 4047
intro 4048
mp 4034 4044 4049
mp 3999 4030 4050
mp 203 3995 4051
intro 4052
intro 4053
intro 4054
gen 4055
gen 4056
gen 4057
mp 642 3941 4058
intro 4059
= 168 17
imp 4061 83
all 4062
imp 4063 83
spec 180 5 889
+ 623 1
= 4066 17
imp 4067 83
all 4068
imp 4069 83
= 492 561
imp 4071 83
all 4072
imp 4073 83
+ 561 1
= 4075 5
imp 4076 83
all 4077
imp 4078 83
imp 4079 1626
imp 4074 4080
spec 3985 42 3986
spec 4081 5 4082
mp 627 4083 889
imp 185 4079
imp 651 4085
+ 17 471
+ 4087 1
= 4088 5
imp 4089 83
all 4090
imp 4091 83
imp 185 4092
imp 2098 4093
all 4094
spec 621 17 889
spec 4095 1 4096
spec 4086 5 4097
mp 428 4098 4029
imp 120 83
imp 4100 249
spec 467 5 889
spec 4101 1 4102
mp 199 4103 889
mp 299 4099 4104
mp 4070 4084 4105
mp 4064 4065 4106
intro 4107
dne 4108
intro 4109
intro 4110
gen 4111
gen 4112
gen 4113
mp 632 4060 4114
intro 4115
= 25 167
imp 4117 83
all 4118
imp 4119 83
= 112 227
imp 4121 83
all 4122
imp 4123 83
imp 1626 120
imp 4124 4125
= 127 17
imp 4127 83
all 4128
imp 4129 83
imp 107 3976
imp 4130 4131
all 4132
spec 124 5 889
spec 4133 6 4134
spec 4126 1 4135
spec 101 5 889
mp 4120 4136 4137
mp 185 4138 889
+ 111 126
+ 4140 1
= 4141 17
imp 4142 83
all 4143
imp 4144 83
= 158 17
imp 4146 83
all 4147
imp 4148 83
= 4141 134
imp 4150 83
all 4151
imp 4152 83
+ 126 471
+ 4154 1
= 4155 132
imp 4156 83
all 4157
imp 4158 83
= 133 5
imp 4160 83
all 4161
imp 4162 83
= 4155 5
imp 4164 83
all 4165
imp 4166 83
imp 4163 4167
imp 4159 4168
+ 471 728
+ 4170 1
= 4171 17
imp 4172 83
all 4173
imp 4174 83
= 4171 5
imp 4176 83
all 4177
imp 4178 83
imp 107 4179
imp 4175 4180
all 4181
spec 124 564 889
spec 4182 25 4183
spec 4169 5 4184
= 112 111
imp 4186 83
all 4187
imp 4188 83
= 127 126
imp 4190 83
all 4191
imp 4192 83
= 3542 5
imp 4194 83
all 4195
imp 4196 83
+ 126 5
= 4155 4198
imp 4199 83
all 4200
imp 4201 83
imp 4197 4202
imp 4193 4203
= 3542 471
imp 4205 83
all 4206
imp 4207 83
+ 471 17
+ 4209 1
+ 471 5
= 4210 4211
imp 4212 83
all 4213
imp 4214 83
imp 107 4215
imp 4208 4216
all 4217
= 3554 111
imp 4219 83
all 4220
imp 4221 83
+ 728 17
+ 4223 1
= 4224 134
imp 4225 83
all 4226
imp 4227 83
imp 107 4228
imp 4222 4229
all 4230
all 4231
spec 143 17 889
spec 4232 17 4233
spec 4218 111 4234
spec 4204 1 4235
spec 91 17 889
mp 4189 4236 4237
= 565 5
imp 4239 83
all 4240
imp 4241 83
imp 191 4197
imp 4242 4243
spec 559 111 889
spec 4244 1 4245
+ 132 565
= 574 4247
imp 4248 83
all 4249
imp 4250 83
imp 4251 83
all 4252
imp 4253 83
imp 4254 2568
imp 2568 4254
imp 4256 83
imp 4255 4257
+ 4209 731
= 730 4259
imp 4260 83
all 4261
imp 4262 83
imp 4263 83
all 4264
imp 4265 83
imp 4266 4242
imp 4242 4266
imp 4268 83
imp 4267 4269
imp 4270 83
+ 596 2470
= 3157 4272
imp 4273 83
all 4274
imp 4275 83
imp 4276 83
all 4277
imp 4278 83
= 731 5
imp 4280 83
all 4281
imp 4282 83
imp 4279 4283
imp 4283 4279
imp 4285 83
imp 4284 4286
imp 4287 83
all 4288
spec 611 111 889
spec 4289 17 4290
spec 4271 1 4291
mp 4255 889 889
intro 4293
intro 4294
mp 4258 4292 4295
intro 4296
dne 4297
= 1 134
refl 25
law 4300
subst 4299 25 5 889 4301
subst 3004 5 25 4302 889
mp 4254 4298 4303
mp 2568 4246 4304
mp 191 4305 889
mp 3976 4238 4306
mp 4153 4185 4307
= 134 1
imp 4309 4163
spec 109 25 889
spec 4310 5 4311
mp 104 4312 889
mp 4149 4308 4313
intro 4314
= 111 1
imp 4316 83
imp 2181 4317
spec 188 17 889
spec 4318 5 4319
mp 2043 4320 889
= 3392 1
= 3392 112
subst 322 1 0 889 1040
refl 1471
law 4325
subst 4323 0 1 4324 4326
subst 4322 25 5 889 4327
= 1 3392
subst 4329 1471 17 3383 4326
subst 4316 1471 5 4328 4330
mp 37 4321 4331
intro 4332
mp 191 4315 4333
mp 4145 889 4334
intro 4335
gen 4336
mp 106 4139 4337
intro 4338
dne 4339
intro 4340
intro 4341
gen 4342
gen 4343
gen 4344
mp 622 4116 4345
intro 4346
imp 2575 2568
spec 407 17 889
spec 4348 1 4349
+ 596 409
+ 3392 411
= 4351 4352
imp 4353 83
all 4354
imp 4355 83
imp 4356 83
all 4357
imp 4358 83
+ 564 562
+ 1471 565
= 4360 4361
imp 4362 83
all 4363
imp 4364 83
imp 4365 83
all 4366
imp 4367 83
= 643 2370
imp 4369 83
all 4370
imp 4371 83
imp 4372 83
all 4373
imp 4374 83
imp 4368 4375
+ 561 729
+ 564 731
= 4377 4378
imp 4379 83
all 4380
imp 4381 83
imp 4382 83
all 4383
imp 4384 83
imp 4385 2089
all 4386
+ 561 2468
+ 564 2470
= 4388 4389
imp 4390 83
all 4391
imp 4392 83
imp 4393 83
all 4394
imp 4395 83
= 2966 3165
imp 4397 83
all 4398
imp 4399 83
imp 4400 83
all 4401
imp 4402 83
imp 4396 4403
all 4404
all 4405
spec 586 17 889
spec 4406 1 4407
spec 4387 0 4408
spec 4376 5 4409
+ 126 111
+ 4411 562
= 4412 644
imp 4413 83
all 4414
imp 4415 83
imp 4416 83
all 4417
imp 4418 83
= 1 1471
refl 1469
law 4421
subst 4420 1469 5 1475 4422
refl 8
law 4424
spec 4016 8 4027
mp 604 4426 889
subst 4015 8 8 4425 4427
subst 4419 5 1469 4423 4428
mp 4359 4410 4429
mp 2234 4350 4430
intro 4431
mp 605 889 4432
= 4351 421
imp 4434 83
all 4435
imp 4436 83
imp 4437 83
all 4438
imp 4439 83
+ 4411 565
= 2246 4441
imp 4442 83
all 4443
imp 4444 83
imp 4445 83
all 4446
imp 4447 83
imp 4419 4448
spec 4025 8 4026
spec 4449 5 4450
+ 126 0
+ 4452 565
= 2246 4453
imp 4454 83
all 4455
imp 4456 83
imp 4457 83
all 4458
imp 4459 83
imp 4375 4368
imp 2089 4385
all 4462
imp 4403 4396
all 4464
all 4465
spec 591 17 889
spec 4466 1 4467
spec 4463 0 4468
spec 4461 5 4469
spec 2576 1 2577
mp 382 4471 889
mp 2234 4470 4472
subst 4460 8 8 4425 4473
subst 4419 1469 5 1475 4474
mp 4440 4451 4475
intro 4476
mp 606 4433 4477
intro 4478
gen 4479
gen 4480
gen 4481
mp 612 4347 4482
intro 4483
= 410 2227
imp 4485 83
all 4486
imp 4487 83
imp 4488 83
all 4489
imp 4490 83
* 111 0
+ 17 4492
= 4493 394
imp 4494 83
all 4495
imp 4496 83
spec 4489 0 889
= 3443 1914
spec 4495 1 889
= 4493 1
= 147 1
+ 0 147
= 1 4503
= 4503 1
+ 0 1568
spec 3 1568 889
= 4503 2
* 1 111
= 271 4509
spec 66 17 889
spec 4510 1 4511
refl 1914
law 4513
subst 4508 70 1568 4512 4514
subst 4505 4506 1568 4507 4515
subst 4504 1914 1568 4516 4514
subst 4502 1568 1914 4517 4512
= 1 147
refl 70
law 4520
subst 4519 70 5 889 4521
subst 513 70 1914 4518 4522
= 4493 25
mul0 17
law 4525
refl 3443
law 4527
subst 4524 2656 0 4526 4528
subst 4501 1469 5 1475 4529
subst 4501 5 1914 4523 4530
mp 4499 4500 4531
intro 4532
mp 4497 4498 4533
intro 4534
mp 4491 889 4535
intro 4536
gen 4537
mp 404 889 4538
intro 4539
dne 4540
intro 4541
gen 4542
gen 4543
mp 595 4484 4544
intro 4545
+ 111 471
+ 4547 729
+ 4140 731
= 4548 4549
imp 4550 83
all 4551
imp 4552 83
imp 4553 83
all 4554
imp 4555 83
+ 126 728
+ 4557 2468
+ 4154 2470
= 4558 4559
imp 4560 83
all 4561
imp 4562 83
imp 4563 83
all 4564
imp 4565 83
* 728 17
+ 4547 4567
= 4568 4549
imp 4569 83
all 4570
imp 4571 83
spec 4564 5 889
spec 4570 1 889
= 4568 1
+ 17 574
+ 471 4567
+ 111 4577
= 4578 1
+ 17 575
+ 111 2081
= 4581 1
* 1 471
+ 4583 564
+ 4140 729
= 1 4585
= 4585 1
+ 564 4583
* 5 728
+ 4140 4589
= 4590 1
+ 4583 111
+ 17 4592
+ 4589 1
+ 111 4594
+ 4589 112
= 4595 4596
+ 126 8
+ 5 127
= 4598 4599
all 4600
spec 34 17 889
spec 4601 4583 4602
spec 4597 111 4603
+ 111 4583
+ 17 4605
+ 126 4589
+ 111 4607
= 4608 112
spec 3893 4583 3894
refl 4606
law 4611
subst 4609 4605 4592 4610 4612
+ 111 127
= 4141 4614
+ 4198 1
= 4616 4598
all 4617
spec 23 17 889
spec 4618 111 4619
spec 4615 4583 4620
subst 4591 4606 4593 4613 4621
subst 4591 4593 4584 4604 4622
= 4585 4141
* 1 728
= 731 4625
spec 66 471 889
spec 4626 1 4627
refl 566
law 4629
subst 4624 565 4583 4628 4630
subst 4587 4588 4584 4623 4631
subst 4586 566 4584 4632 4630
= 4581 112
= 2081 1
= 2081 127
refl 575
law 4637
subst 4636 565 4583 4628 4638
subst 4635 4605 4592 4610 4639
refl 4580
law 4641
subst 4634 575 4592 4640 4642
subst 4582 4593 4584 4604 4643
subst 4582 4584 566 4633 4644
= 4578 112
refl 4576
law 4647
subst 4646 574 575 889 4648
subst 4579 4580 566 4645 4649
* 5 471
+ 4651 561
= 1 4578
+ 4651 126
+ 17 4654
* 17 728
+ 4656 1
+ 111 4657
+ 4656 112
= 4658 4659
spec 4601 4651 4602
spec 4660 126 4661
= 4577 1
+ 126 4651
spec 3544 4651 3545
= 4577 3542
spec 4626 5 4627
refl 574
law 4668
subst 4666 562 4651 4667 4669
subst 4663 4664 4654 4665 4670
subst 4646 574 4654 4671 4648
subst 4579 4655 4652 4662 4672
subst 4653 4576 4652 4673 4648
+ 561 4651
+ 4547 4656
= 4676 1
+ 17 4664
+ 471 4656
+ 111 4679
= 4680 112
refl 4678
law 4682
subst 4681 4664 4654 4665 4683
+ 4547 1
+ 111 3542
= 4685 4686
spec 4618 126 4619
spec 4687 4651 4688
subst 4677 4678 4655 4684 4689
subst 4677 4655 4652 4662 4690
= 4568 4685
refl 563
law 4693
subst 4692 562 4651 4667 4694
subst 4575 4675 4652 4691 4695
subst 4575 4652 4576 4674 4696
subst 4575 4576 566 4650 4697
mp 567 4574 4698
intro 4699
mp 4572 4573 4700
intro 4701
mp 4566 889 4702
intro 4703
gen 4704
mp 578 889 4705
intro 4706
dne 4707
mp 4556 889 4708
intro 4709
gen 4710
mp 581 889 4711
intro 4712
dne 4713
intro 4714
gen 4715
gen 4716
gen 4717
gen 4718
mp 592 4546 4719
intro 4720
= 4577 732
imp 4722 83
all 4723
imp 4724 83
spec 3114 5 889
spec 4723 1 889
= 4576 4580
+ 1 4577
+ 1 2081
= 4729 4730
= 4577 2081
imp 4731 4732
+ 1 3501
= 4734 13
= 3501 5
imp 4735 4736
all 4737
spec 46 574 889
spec 4738 575 4739
spec 4733 17 4740
= 1 4581
subst 4742 4580 4584 4644 4642
subst 4587 4584 4580 4743 4632
subst 4575 566 4580 4744 889
= 1 4568
subst 4746 563 4652 4696 4694
subst 4579 4652 563 4747 4673
subst 4579 563 4580 4745 4748
mp 4728 4741 4749
mp 576 4727 4750
intro 4751
mp 4725 4726 4752
intro 4753
mp 3116 889 4754
intro 4755
gen 4756
mp 569 889 4757
intro 4758
dne 4759
mp 739 889 4760
intro 4761
gen 4762
mp 572 889 4763
intro 4764
dne 4765
intro 4766
gen 4767
gen 4768
gen 4769
gen 4770
mp 587 4721 4771
intro 4772
+ 147 1
= 4774 17
imp 4775 83
all 4776
imp 4777 83
= 112 147
imp 4779 83
all 4780
imp 4781 83
= 127 145
imp 4783 83
all 4784
imp 4785 83
= 146 5
imp 4787 83
all 4788
imp 4789 83
imp 4790 3976
imp 4786 4791
= 3542 17
imp 4793 83
all 4794
imp 4795 83
imp 107 4197
imp 4796 4797
all 4798
spec 124 17 889
spec 4799 70 4800
spec 4792 5 4801
= 127 409
imp 4803 83
all 4804
imp 4805 83
imp 219 4806
spec 555 17 889
spec 4807 1 4808
spec 2879 1 2880
spec 96 1 889
mp 96 4810 4811
subst 190 0 1 889 2648
mp 190 889 4813
intro 4814
mp 1863 4812 4815
mp 219 4809 4816
mp 4782 4802 4817
imp 4502 4790
spec 109 70 889
spec 4819 5 4820
mp 402 4821 889
mp 4778 4818 4822
intro 4823
= 147 271
subst 4825 1 0 889 4521
subst 4502 2656 0 4526 4826
subst 513 70 0 4827 4522
mp 289 889 4828
intro 4829
mp 191 4824 4830
mp 116 889 4831
intro 4832
gen 4833
mp 404 889 4834
intro 4835
dne 4836
intro 4837
intro 4838
gen 4839
gen 4840
mp 560 4773 4841
intro 4842
* 17 51
+ 4844 1
= 4845 69
imp 4846 83
all 4847
imp 4848 83
= 25 4844
imp 4850 83
all 4851
imp 4852 83
* 111 51
= 112 4854
imp 4855 83
all 4856
imp 4857 83
+ 4854 1
= 4859 5
imp 4860 83
all 4861
imp 4862 83
imp 4863 120
imp 4858 4864
spec 4133 1150 4134
spec 4865 59 4866
= 5 1150
imp 513 120
spec 109 5 889
spec 4869 1150 4870
= 1 4844
spec 53 5 889
refl 1150
law 4874
subst 4872 1150 5 4873 4875
mp 4868 4871 4876
mp 4853 4867 4877
= 25 17
imp 4879 83
all 4880
imp 4881 83
= 4859 147
imp 4883 83
all 4884
imp 4885 83
imp 219 4886
imp 4189 4887
= 146 409
imp 4889 83
all 4890
imp 4891 83
imp 107 4892
imp 4193 4893
all 4894
= 3542 111
imp 4896 83
all 4897
imp 4898 83
+ 2712 1
= 4900 147
imp 4901 83
all 4902
imp 4903 83
imp 107 4904
imp 4899 4905
all 4906
all 4907
spec 156 5 889
spec 4908 5 4909
spec 4895 51 4910
spec 4888 1 4911
spec 91 5 889
mp 4882 4912 4913
mp 219 4914 889
mp 4849 4878 4915
intro 4916
gen 4917
gen 4918
mp 556 4843 4919
intro 4920
= 4774 126
imp 4922 83
imp 437 4923
imp 4924 83
imp 4925 83
all 4926
imp 4927 83
imp 270 4928
imp 4929 83
imp 2299 4930
imp 4931 83
imp 4932 83
all 4933
imp 990 83
imp 249 4935
imp 4936 83
imp 4937 83
all 4938
imp 4939 83
imp 295 4940
imp 4941 83
imp 456 4942
imp 4943 83
imp 4944 83
all 4945
imp 4946 83
spec 464 17 889
spec 4947 5 4948
= 410 2259
imp 4950 83
all 4951
imp 4952 83
imp 4953 83
all 4954
imp 4955 83
spec 4954 1 889
+ 111 2656
= 3444 4958
spec 540 0 889
= 393 1
+ 147 17
= 4962 1
+ 126 4492
= 1 4964
= 4964 1
= 4964 127
refl 4958
law 4968
subst 4967 2656 0 4526 4969
subst 4966 3392 111 3394 4970
subst 4965 4958 111 4971 4969
= 146 471
imp 4973 83
imp 506 4974
imp 4975 83
imp 4976 83
all 4977
imp 4978 83
imp 2323 4979
imp 4980 83
imp 2624 4981
imp 4982 83
imp 2318 949
= 2324 471
imp 4985 83
all 4986
imp 4987 83
imp 4988 83
imp 437 4989
imp 4990 83
imp 2323 4991
imp 4992 83
imp 4984 4993
imp 4994 83
imp 4995 4922
imp 4983 4996
imp 692 289
= 4900 728
imp 4999 83
imp 2454 5000
imp 5001 83
imp 5002 83
all 5003
imp 5004 83
imp 698 5005
imp 5006 83
imp 4998 5007
imp 5008 83
imp 692 977
= 716 728
imp 5011 83
all 5012
imp 5013 83
imp 5014 83
imp 506 5015
imp 5016 83
imp 698 5017
imp 5018 83
imp 5010 5019
imp 5020 83
imp 5021 508
imp 5009 5022
all 5023
= 439 2146
imp 5025 83
imp 437 5026
imp 5027 83
imp 5028 83
all 5029
imp 5030 83
imp 270 5031
imp 5032 83
imp 433 5033
imp 5034 83
= 1 728
imp 264 5036
= 272 2146
imp 5038 83
all 5039
imp 5040 83
imp 5041 83
imp 249 5042
imp 5043 83
imp 270 5044
imp 5045 83
imp 5037 5046
imp 5047 83
= 250 728
imp 5048 5049
imp 5035 5050
all 5051
all 5052
spec 536 111 889
spec 5053 17 5054
spec 5024 1 5055
spec 4997 5 5056
mp 4932 5057 889
mp 764 5058 889
subst 4963 111 4958 4972 5059
+ 1568 5
= 1 4962
= 4962 42
refl 300
law 5064
subst 5063 70 1568 4512 5065
subst 5062 300 5061 5066 5065
+ 5 1568
spec 1463 1568 1464
= 393 25
refl 3444
law 5071
subst 5070 70 1568 4512 5072
subst 4961 5068 5061 5069 5073
subst 4961 5061 300 5067 5074
subst 4961 300 4958 5060 5075
mp 4959 4960 5076
intro 5077
mp 542 4957 5078
intro 5079
mp 4956 889 5080
intro 5081
gen 5082
mp 4934 4949 5083
intro 5084
dne 5085
intro 5086
gen 5087
gen 5088
gen 5089
mp 549 4921 5090
intro 5091
imp 2318 264
+ 497 1
= 5094 471
imp 5095 83
imp 506 5096
imp 5097 83
imp 5098 83
all 5099
imp 5100 83
imp 2323 5101
imp 5102 83
imp 5093 5103
imp 5104 83
imp 4995 443
imp 5105 5106
imp 2323 5107
imp 5021 511
imp 5009 5109
imp 698 5110
all 5111
imp 5049 83
imp 249 5113
imp 5114 83
imp 5048 5115
imp 5035 5116
imp 270 5117
all 5118
all 5119
spec 530 111 889
spec 5120 17 5121
spec 5112 5 5122
spec 5108 1 5123
mp 270 5124 2931
mp 450 5125 889
mp 283 5126 889
mp 251 889 889
intro 5128
intro 5129
mp 253 5127 5130
intro 5131
dne 5132
mp 251 889 5133
intro 5134
+ 438 5
= 5136 1
spec 3 1 889
= 5136 13
= 438 1
= 438 1568
refl 69
law 5142
subst 5141 17 0 889 5143
subst 5140 675 0 3396 5144
refl 250
law 5146
subst 5139 69 0 5145 5147
subst 5137 2 1 5138 5148
subst 5137 1 111 2942 5149
mp 251 889 5150
intro 5151
mp 2683 5135 5152
intro 5153
dne 5154
intro 5155
intro 5156
gen 5157
gen 5158
gen 5159
gen 5160
mp 537 5092 5161
intro 5162
mp 447 889 889
intro 5164
intro 5165
mp 449 889 5166
intro 5167
dne 5168
mp 270 5169 889
= 5136 126
imp 5171 83
imp 2047 5172
imp 5173 83
* 471 126
+ 5175 1
= 5176 728
imp 5177 83
imp 2454 5178
imp 5179 83
= 5 17
imp 5181 83
imp 4316 5182
+ 497 5
= 5184 471
imp 5185 83
imp 702 5186
imp 5187 83
+ 5175 17
= 5189 728
imp 5190 83
imp 2978 5191
imp 5192 83
imp 2722 2774
imp 5193 5194
= 470 2146
imp 5196 83
all 5197
imp 5198 83
* 728 471
+ 5200 111
= 5201 2146
imp 5202 83
imp 5199 5203
imp 5204 83
= 471 5
imp 5206 4317
imp 5207 83
imp 2745 5208
imp 5205 5209
all 5210
* 2146 728
+ 5212 17
= 5213 2467
imp 5214 83
imp 2756 5215
imp 5216 83
= 728 5
imp 5218 514
imp 5219 83
imp 2771 5220
imp 5217 5221
all 5222
all 5223
spec 2803 111 2820
spec 5224 5 5225
spec 5211 1 5226
spec 5195 17 5227
mp 5188 5228 889
mp 2695 5229 889
mp 5181 889 889
intro 5231
intro 5232
mp 5183 5230 5233
intro 5234
dne 5235
subst 5180 5 17 5236 889
intro 5237
mp 2695 5238 2836
mp 502 889 5239
intro 5240
gen 5241
mp 2688 889 5242
intro 5243
dne 5244
intro 5245
mp 2689 5246 2850
intro 5247
mp 2047 5248 2858
intro 5249
mp 2323 2871 889
mp 2692 5250 5251
intro 5252
mp 440 889 889
intro 5254
intro 5255
mp 442 889 5256
intro 5257
dne 5258
mp 440 5253 5259
intro 5260
mp 437 889 889
intro 5262
intro 5263
mp 442 889 5264
intro 5265
dne 5266
mp 437 5261 5267
intro 5268
mp 443 5269 889
mp 5174 889 5270
intro 5271
gen 5272
mp 445 5170 5273
intro 5274
dne 5275
intro 5276
intro 5277
intro 5278
gen 5279
gen 5280
gen 5281
gen 5282
mp 531 5163 5283
intro 5284
= 471 192
imp 5286 83
all 5287
spec 220 126 889
spec 2183 126 2188
mp 2173 5290 2198
intro 2834
intro 5292
mp 501 889 5293
intro 5294
dne 5295
mp 496 5291 5296
mp 698 5289 5297
= 126 17
imp 512 83
imp 5299 5300
imp 5301 83
= 470 6
imp 5303 83
all 5304
imp 5305 83
* 192 126
+ 5307 111
= 5308 728
imp 5309 83
imp 5306 5310
imp 5311 83
* 192 17
+ 5313 5
= 5314 728
imp 5315 83
imp 172 5316
imp 5317 83
= 112 471
imp 5319 83
all 5320
imp 5321 83
= 3554 5
imp 5323 83
all 5324
imp 5325 83
= 8 728
imp 5327 83
all 5328
imp 5329 83
imp 5330 2746
imp 5326 5331
spec 213 126 889
spec 5332 17 5333
= 492 167
imp 5335 83
all 5336
imp 5337 83
* 6 111
+ 5339 17
= 5340 2146
+ 58 126
= 5342 2146
= 8 126
imp 5344 83
all 5345
imp 5346 83
imp 5343 5347
imp 5341 5348
imp 5338 5349
= 470 227
imp 5351 83
all 5352
imp 5353 83
* 167 5
+ 5355 111
= 5356 2467
* 167 1
+ 5358 471
= 5359 2467
imp 5360 203
imp 5357 5361
imp 5354 5362
all 5363
= 2707 469
imp 5365 83
all 5366
imp 5367 83
* 227 5
+ 5369 126
= 5370 2779
+ 232 17
= 5372 2779
imp 5373 203
imp 5371 5374
imp 5368 5375
all 5376
all 5377
= 478 2804
= 481 2804
imp 5380 203
imp 5379 5381
imp 476 5382
all 5383
all 5384
all 5385
v n11
= 478 5387
= 481 5387
imp 5389 203
imp 5388 5390
imp 476 5391
all 5392
all 5393
all 5394
all 5395
spec 490 728 889
spec 5396 1 5397
spec 5386 5 5398
spec 5378 111 5399
spec 5364 17 5400
spec 5350 126 5401
mp 172 5402 889
mp 5315 5403 889
mp 5309 5404 889
mp 4899 5334 5405
= 2707 167
imp 5407 83
all 5408
imp 5409 83
* 6 471
+ 5411 126
= 5412 2146
+ 58 17
= 5414 2146
imp 5415 5330
imp 5413 5416
imp 5410 5417
= 2730 227
imp 5419 83
all 5420
imp 5421 83
+ 5355 471
= 5423 2467
+ 5358 111
= 5425 2467
imp 5426 203
imp 5424 5427
imp 5422 5428
all 5429
s 2146
+ 5431 1
= 5432 469
imp 5433 83
all 5434
imp 5435 83
+ 5369 728
= 5437 2779
imp 5438 5374
imp 5436 5439
all 5440
all 5441
spec 5386 111 5398
spec 5442 5 5443
spec 5430 126 5444
spec 5418 17 5445
mp 5306 5446 889
mp 5309 5447 889
mp 5315 5448 889
mp 5322 5406 5449
mp 5299 889 5450
+ 5307 5
= 5308 5452
= 3892 42
imp 5454 5299
= 3543 13
imp 5456 5206
all 5457
spec 46 111 889
spec 5458 5 5459
spec 5455 5307 5460
= 5412 1
= 2146 1
= 5340 5414
refl 126
law 5465
subst 977 126 17 5450 5466
refl 5314
law 5468
subst 5464 17 126 5467 5469
= 1 5340
subst 5471 5314 728 889 5469
subst 5463 5314 5452 5470 5472
subst 5462 728 5452 5473 889
mp 5453 5461 5474
mp 512 5451 5475
intro 5476
intro 5477
mp 5315 889 889
intro 5479
intro 5480
mp 5317 889 5481
intro 5482
dne 5483
mp 5315 5478 5484
intro 5485
mp 172 889 889
intro 5487
intro 5488
mp 5317 889 5489
intro 5490
dne 5491
mp 172 5486 5492
intro 5493
+ 4509 17
= 5495 2146
imp 5496 83
imp 1626 5497
imp 5498 83
subst 5499 471 192 889 889
mp 5318 5494 5500
intro 5501
mp 5309 889 889
intro 5503
intro 5504
mp 5311 889 5505
intro 5506
dne 5507
mp 5309 5502 5508
intro 5509
mp 5306 889 889
intro 5511
intro 5512
mp 5311 889 5513
intro 5514
dne 5515
mp 5306 5510 5516
intro 5517
= 2707 5
imp 5519 83
all 5520
imp 5521 83
+ 4583 126
= 5523 2146
imp 5524 83
imp 5522 5525
imp 5526 83
subst 5527 471 192 889 889
mp 5312 5518 5528
mp 5302 889 5529
intro 5530
gen 5531
mp 5288 5298 5532
intro 5533
dne 5534
intro 5535
intro 5536
gen 5537
gen 5538
gen 5539
gen 5540
gen 5541
gen 5542
mp 524 5285 5543
intro 5544
* 472 17
+ 5546 126
s 5547
+ 5548 1
= 5549 5547
imp 5550 83
all 5551
imp 5552 83
spec 180 478 889
* 472 5
+ 5555 111
+ 5556 1
= 5557 5547
imp 5558 83
all 5559
imp 5560 83
= 5549 5556
imp 5562 83
all 5563
imp 5564 83
* 2729 111
+ 5566 471
s 5567
+ 5568 1
* 2729 17
+ 5570 126
= 5569 5571
imp 5572 83
all 5573
imp 5574 83
+ 5571 1
= 5576 5
imp 5577 83
all 5578
imp 5579 83
= 5569 5
imp 5581 83
all 5582
imp 5583 83
imp 5580 5584
imp 5575 5585
* 5431 126
+ 5587 728
s 5588
+ 5589 1
= 5590 17
imp 5591 83
all 5592
imp 5593 83
= 5590 5
imp 5595 83
all 5596
imp 5597 83
imp 107 5598
imp 5594 5599
all 5600
s 478
spec 124 5602 889
spec 5601 481 5603
spec 5586 478 5604
+ 5546 472
+ 5606 1
= 5607 5556
imp 5608 83
all 5609
imp 5610 83
= 5549 5606
imp 5612 83
all 5613
imp 5614 83
+ 5566 2729
= 5569 5616
imp 5617 83
all 5618
imp 5619 83
+ 5616 1
= 5621 5
imp 5622 83
all 5623
imp 5624 83
imp 5625 5584
imp 5620 5626
+ 477 469
spec 5601 5628 5603
spec 5627 481 5629
+ 5546 469
+ 5631 1
= 5632 5606
imp 5633 83
all 5634
imp 5635 83
= 5549 5631
imp 5637 83
all 5638
imp 5639 83
+ 5566 472
= 5569 5641
imp 5642 83
all 5643
imp 5644 83
+ 5641 1
= 5646 5
imp 5647 83
all 5648
imp 5649 83
imp 5650 5584
imp 5645 5651
+ 477 227
spec 5601 5653 5603
spec 5652 5628 5654
= 5602 5653
= 5548 1
imp 5657 5584
spec 109 5602 889
spec 5658 5653 5659
= 1 5631
addS 477 111
law 5662
refl 5653
law 5664
subst 5661 5653 5602 5663 5665
mp 5656 5660 5666
mp 5640 5655 5667
+ 5546 1
= 5669 5546
imp 5670 83
all 5671
imp 5672 83
+ 5566 1
= 5674 5566
imp 5675 83
all 5676
imp 5677 83
+ 5566 5
= 5646 5679
imp 5680 83
all 5681
imp 5682 83
imp 5522 5683
imp 5678 5684
+ 5587 1
= 5686 5587
imp 5687 83
all 5688
imp 5689 83
+ 5587 17
+ 5691 1
+ 5587 5
= 5692 5693
imp 5694 83
all 5695
imp 5696 83
imp 107 5697
imp 5690 5698
all 5699
s 2467
* 5701 471
+ 5702 1
= 5703 111
imp 5704 83
all 5705
imp 5706 83
+ 5702 17
+ 5708 1
= 5709 134
imp 5710 83
all 5711
imp 5712 83
imp 107 5713
imp 5707 5714
all 5715
all 5716
spec 143 477 889
spec 5717 477 5718
spec 5700 227 5719
spec 5685 469 5720
spec 91 477 889
mp 5673 5721 5722
mp 476 5723 889
mp 5636 5668 5724
mp 5615 5630 5725
+ 5555 1
= 5727 5556
imp 5728 83
all 5729
imp 5730 83
= 5607 5555
imp 5732 83
all 5733
imp 5734 83
= 5621 5570
imp 5736 83
all 5737
imp 5738 83
+ 5570 1
= 5740 5
imp 5741 83
all 5742
imp 5743 83
imp 5744 5625
imp 5739 5745
+ 5587 5431
+ 5747 1
= 5748 17
imp 5749 83
all 5750
imp 5751 83
= 5748 5
imp 5753 83
all 5754
imp 5755 83
imp 107 5756
imp 5752 5757
all 5758
spec 124 5628 889
spec 5759 480 5760
spec 5746 481 5761
* 472 167
+ 5763 1
= 5764 5555
imp 5765 83
all 5766
imp 5767 83
= 5607 5763
imp 5769 83
all 5770
imp 5771 83
* 2729 227
= 5621 5773
imp 5774 83
all 5775
imp 5776 83
+ 5773 1
= 5778 5
imp 5779 83
all 5780
imp 5781 83
imp 5782 5625
imp 5777 5783
* 469 6
spec 5759 5785 5760
spec 5784 480 5786
= 5628 5785
= 5606 1
imp 5789 5625
spec 109 5628 889
spec 5790 5785 5791
= 1 5763
mulS 469 5
law 5794
refl 5785
law 5796
subst 5793 5785 5628 5795 5797
mp 5788 5792 5798
mp 5772 5787 5799
= 2707 472
imp 5801 83
all 5802
imp 5803 83
= 2730 2729
imp 5805 83
all 5806
imp 5807 83
* 2729 5
= 5778 5809
imp 5810 83
all 5811
imp 5812 83
imp 1626 5813
imp 5808 5814
= 5432 5431
imp 5816 83
all 5817
imp 5818 83
* 5431 17
+ 5820 1
* 5431 5
= 5821 5822
imp 5823 83
all 5824
imp 5825 83
imp 107 5826
imp 5819 5827
all 5828
+ 5701 1
= 5830 111
imp 5831 83
all 5832
imp 5833 83
* 5701 17
+ 5835 1
= 5836 147
imp 5837 83
all 5838
imp 5839 83
imp 107 5840
imp 5834 5841
all 5842
all 5843
spec 156 469 889
spec 5844 469 5845
spec 5829 6 5846
spec 5815 1 5847
spec 91 469 889
mp 5804 5848 5849
mp 185 5850 889
mp 5768 5800 5851
mp 5735 5762 5852
= 481 481
spec 5729 17 889
refl 481
law 5856
mp 5854 5855 5857
intro 5858
mp 5731 5853 5859
mp 5611 5726 5860
mp 5565 5605 5861
= 481 478
= 5556 1
imp 5864 5580
spec 109 481 889
spec 5865 478 5866
= 1 5547
refl 478
law 5869
subst 5868 478 471 889 5870
subst 5864 471 478 5871 889
mp 5863 5867 5872
mp 5561 5862 5873
mp 5553 5554 5874
intro 5875
mp 185 5876 1660
intro 5877
dne 5878
intro 5879
intro 5880
intro 5881
gen 5882
gen 5883
gen 5884
gen 5885
gen 5886
gen 5887
mp 491 5545 5888
intro 5889
imp 322 83
spec 209 1 889
spec 208 5 5892
imp 4100 3945
spec 205 5 889
spec 5894 1 5895
mp 199 5896 889
mp 203 5893 5897
spec 4869 1 4870
subst 322 1 5 889 1040
mp 103 5899 5900
mp 107 889 5901
intro 5902
mp 5891 5898 5903
intro 5904
gen 5905
gen 5906
mp 468 5890 5907
intro 5908
= 250 126
imp 5910 83
imp 249 5911
imp 5912 83
imp 5913 83
all 5914
imp 5915 83
imp 5916 83
all 5917
imp 5918 83
imp 219 5919
spec 262 5 889
spec 5920 1 5921
mp 219 5922 4816
imp 4934 83
imp 511 83
all 5925
imp 5926 83
imp 2323 5927
imp 5928 83
imp 2319 5929
imp 5930 83
imp 5931 83
all 5932
imp 5933 83
spec 5932 5 889
imp 443 5105
imp 511 5009
all 5937
imp 5115 5035
all 5939
all 5940
spec 454 111 889
spec 5941 17 5942
spec 5938 5 5943
spec 5936 1 5944
mp 254 5945 889
mp 450 5935 5946
intro 5947
mp 5934 889 5948
intro 5949
gen 5950
mp 256 889 5951
intro 5952
dne 5953
mp 5924 889 5954
intro 5955
gen 5956
mp 259 5923 5957
intro 5958
dne 5959
mp 463 889 5960
intro 5961
imp 190 2597
+ 2652 1
= 5964 17
imp 5965 83
imp 299 5966
imp 5967 83
imp 5968 83
all 5969
imp 5970 83
imp 219 5971
imp 5972 83
imp 5963 5973
imp 5974 83
spec 461 0 889
mp 5963 889 2649
spec 1864 1 1865
mp 219 5978 889
mp 1862 5979 4324
intro 5980
dne 5981
intro 5982
mp 5972 5977 5983
intro 5984
mp 5975 5976 5985
intro 5986
mp 463 889 5987
intro 5988
mp 191 5962 5989
intro 5990
dne 5991
gen 5992
gen 5993
mp 465 5909 5994
intro 5995
spec 1864 17 1865
= 215 167
imp 5998 83
all 5999
imp 6000 83
imp 185 219
imp 6001 6002
spec 2186 192 2187
spec 6003 17 6004
spec 2194 1 2195
mp 96 6006 4811
mp 225 6005 6007
mp 249 889 889
intro 6009
intro 6010
mp 253 889 6011
intro 6012
dne 6013
mp 249 6008 6014
mp 270 5997 6015
refl 17
law 6017
subst 265 17 0 889 6018
mp 2924 6016 6019
intro 6020
dne 6021
intro 6022
mp 433 889 6023
spec 444 1 889
mp 254 6025 889
intro 6026
intro 6027
mp 447 6024 6028
intro 6029
intro 6030
gen 6031
gen 6032
gen 6033
gen 6034
mp 455 5996 6035
intro 6036
= 643 4008
imp 6038 83
all 6039
imp 6040 83
imp 6041 83
all 6042
imp 6043 83
= 2081 3005
imp 6045 83
all 6046
imp 6047 83
imp 6048 83
all 6049
imp 6050 83
spec 6049 1 889
= 412 410
spec 6039 5 889
+ 126 2712
= 1 6055
refl 410
law 6057
subst 6056 410 412 889 6058
mp 6053 6054 6059
intro 6060
mp 6041 6052 6061
intro 6062
mp 6051 889 6063
intro 6064
gen 6065
mp 415 889 6066
intro 6067
dne 6068
mp 6044 889 6069
intro 6070
gen 6071
mp 418 889 6072
intro 6073
dne 6074
intro 6075
gen 6076
gen 6077
gen 6078
mp 432 6037 6079
intro 6080
= 411 111
imp 6082 83
all 6083
imp 6084 83
+ 111 145
= 411 6086
imp 6087 83
all 6088
imp 6089 83
= 411 145
imp 6091 83
all 6092
imp 6093 83
= 565 4198
imp 6095 83
all 6096
imp 6097 83
= 565 126
imp 6099 83
all 6100
imp 6101 83
imp 6098 6102
imp 4242 6103
= 731 18
imp 6105 83
all 6106
imp 6107 83
= 731 17
imp 6109 83
all 6110
imp 6111 83
imp 6108 6112
imp 4283 6113
all 6114
spec 391 111 889
spec 6115 17 6116
spec 6104 147 6117
= 147 147
spec 6092 5 889
refl 147
law 6121
mp 6119 6120 6122
intro 6123
mp 6094 6118 6124
= 271 393
spec 6088 1 889
= 409 1
= 1 6086
refl 393
law 6130
subst 6129 393 394 889 6131
+ 0 409
= 1 6133
= 6133 1
+ 0 4509
spec 3 4509 889
= 6133 2
* 1 126
= 411 6139
spec 66 111 889
spec 6140 1 6141
refl 394
law 6143
subst 6138 271 4509 6142 6144
subst 6135 6136 4509 6137 6145
subst 6134 394 4509 6146 6144
subst 6128 4509 394 6147 6142
subst 6128 394 393 6132 6148
mp 6126 6127 6149
intro 6150
mp 6090 6125 6151
mp 6085 889 6152
intro 6153
gen 6154
mp 397 889 6155
intro 6156
dne 6157
mp 374 889 6158
intro 6159
gen 6160
mp 400 889 6161
intro 6162
dne 6163
intro 6164
gen 6165
gen 6166
mp 408 6081 6167
intro 6168
= 271 4037
imp 6170 83
all 6171
imp 6172 83
= 411 17
imp 6174 83
all 6175
imp 6176 83
= 411 18
imp 6178 83
all 6179
imp 6180 83
imp 6181 2568
imp 6177 6182
= 565 17
imp 6184 83
all 6185
imp 6186 83
= 565 18
imp 6188 83
all 6189
imp 6190 83
imp 6191 4242
imp 6187 6192
all 6193
spec 386 17 889
spec 6194 1 6195
spec 6183 5 6196
mp 382 6197 889
spec 1463 1 1464
subst 2568 8 13 6199 889
mp 6173 6198 6200
intro 6201
intro 6202
gen 6203
gen 6204
gen 6205
mp 392 6169 6206
intro 6207
= 411 596
imp 6209 83
all 6210
= 565 111
imp 6212 83
all 6213
imp 6214 83
+ 4411 1
= 6216 126
imp 6217 83
all 6218
imp 6219 83
spec 86 126 889
subst 4283 0 17 6019 6221
intro 6222
= 112 0
imp 6224 83
all 6225
imp 6226 83
spec 369 17 889
+ 0 126
= 4141 6229
imp 6230 83
all 6231
imp 6232 83
+ 0 5
= 4616 6234
imp 6235 83
all 6236
imp 6237 83
= 127 0
imp 6239 83
all 6240
imp 6241 83
imp 6238 6242
+ 4211 1
= 6244 18
imp 6245 83
all 6246
imp 6247 83
imp 6248 4796
all 6249
spec 165 17 889
spec 6250 0 6251
spec 6243 111 6252
= 6216 6229
imp 6254 83
all 6255
imp 6256 83
= 4141 4411
imp 6258 83
all 6259
imp 6260 83
+ 471 126
= 4155 6262
imp 6263 83
all 6264
imp 6265 83
+ 6262 1
= 6267 5
imp 6268 83
all 6269
imp 6270 83
imp 6271 4167
imp 6266 6272
+ 0 111
spec 4182 596 4183
spec 6273 6274 6275
= 564 596
= 4140 1
imp 6278 4167
spec 109 564 889
spec 6279 596 6280
= 1 4411
spec 3893 17 3894
refl 596
law 6284
subst 6282 596 564 6283 6285
mp 6277 6281 6286
mp 6261 6276 6287
= 127 6229
imp 6289 83
all 6290
imp 6291 83
= 6267 471
imp 6293 83
all 6294
imp 6295 83
imp 4197 6271
imp 6296 6297
+ 728 471
+ 6299 1
= 6300 17
imp 6301 83
all 6302
imp 6303 83
= 6300 5
imp 6305 83
all 6306
imp 6307 83
imp 107 6308
imp 6304 6309
all 6310
spec 124 596 889
spec 6311 111 6312
spec 6298 6274 6313
mp 6220 6314 889
= 111 6274
imp 2723 4197
spec 109 111 889
spec 6317 6274 6318
= 1 6229
spec 3 111 889
refl 6274
law 6322
subst 6320 6274 111 6321 6323
mp 6316 6319 6324
mp 6292 6315 6325
mp 6257 6288 6326
mp 6233 6253 6327
mp 6227 6228 6328
mp 264 6223 6329
intro 6330
= 2718 126
imp 6332 83
all 6333
imp 6334 83
= 6216 562
imp 6336 83
all 6337
imp 6338 83
= 6267 4567
imp 6340 83
all 6341
imp 6342 83
+ 4567 1
= 6344 5
imp 6345 83
all 6346
imp 6347 83
imp 6348 6271
imp 6343 6349
spec 6311 411 6312
spec 6350 111 6351
= 596 411
= 4411 1
imp 6354 6271
spec 109 596 889
spec 6355 411 6356
= 1 562
refl 411
law 6359
subst 6358 411 596 889 6360
mp 6353 6357 6361
mp 6339 6352 6362
= 4900 126
imp 6364 83
all 6365
imp 6366 83
= 2718 2712
imp 6368 83
all 6369
imp 6370 83
= 6344 2735
imp 6372 83
all 6373
imp 6374 83
+ 2735 1
= 6376 5
imp 6377 83
all 6378
imp 6379 83
imp 6380 6348
imp 6375 6381
+ 3500 1
= 6383 17
imp 6384 83
all 6385
imp 6386 83
= 6383 5
imp 6388 83
all 6389
imp 6390 83
imp 107 6391
imp 6387 6392
all 6393
spec 124 411 889
spec 6394 409 6395
spec 6382 111 6396
= 3554 728
imp 6398 83
all 6399
imp 6400 83
= 6344 729
imp 6402 83
all 6403
imp 6404 83
imp 107 6405
imp 6401 6406
= 3802 2146
imp 6408 83
all 6409
imp 6410 83
+ 3508 1
= 6412 2468
imp 6413 83
all 6414
imp 6415 83
imp 107 6416
imp 6411 6417
all 6418
= 3857 111
imp 6420 83
all 6421
imp 6422 83
+ 3505 1
= 6424 147
imp 6425 83
all 6426
imp 6427 83
imp 107 6428
imp 6423 6429
all 6430
all 6431
spec 156 126 889
spec 6432 126 6433
spec 6419 1 6434
spec 6407 5 6435
spec 91 126 889
mp 4208 6436 6437
mp 203 6438 5897
mp 6371 6397 6439
= 409 111
= 2712 1
imp 6442 6380
spec 109 409 889
spec 6443 111 6444
mp 6441 6445 889
mp 6367 6440 6446
mp 6335 6363 6447
mp 6220 6331 6448
mp 6215 889 6449
intro 6450
= 731 126
imp 6452 83
all 6453
imp 6454 83
spec 6453 1 889
= 4008 4411
+ 1 729
= 6458 3892
= 729 126
imp 6459 6460
+ 1 3508
= 6462 13
= 3508 5
imp 6463 6464
all 6465
spec 46 565 889
spec 6466 111 6467
spec 6461 126 6468
= 730 1
+ 2712 565
+ 2735 729
= 6472 1
* 471 25
* 728 134
= 6475 1
= 6475 731
refl 6474
law 6478
subst 6477 25 5 889 6479
subst 6476 562 4411 889 6480
= 1 6475
* 728 112
+ 2735 731
= 6483 6484
* 2146 8
+ 2468 2470
= 6486 6487
all 6488
spec 74 471 889
spec 6489 17 6490
spec 6485 1 6491
subst 6482 6474 6471 6492 6479
subst 6473 6474 4411 6481 6493
= 730 6458
= 1 2735
refl 2712
law 6497
subst 6496 2712 126 889 6498
refl 4008
law 6500
subst 6495 126 2712 6499 6501
subst 6470 6471 4411 6494 6502
mp 6457 6469 6503
mp 6212 6456 6504
intro 6505
mp 6455 889 6506
intro 6507
gen 6508
mp 106 889 6509
intro 6510
dne 6511
mp 6215 889 6512
intro 6513
mp 199 6451 6514
intro 6515
dne 6516
mp 6215 889 6517
intro 6518
gen 6519
mp 6211 889 6520
intro 6521
dne 6522
mp 6177 889 6523
intro 6524
gen 6525
mp 373 889 6526
intro 6527
dne 6528
intro 6529
intro 6530
gen 6531
gen 6532
gen 6533
mp 387 6208 6534
intro 6535
spec 213 1 889
spec 212 0 6537
mp 368 6538 889
mp 96 6539 4811
intro 6540
gen 6541
mp 370 6536 6542
intro 6543
spec 1795 1 889
subst 290 5 350 889 1241
subst 1085 350 5 6546 1137
mp 355 6545 6547
intro 6548
mp 1797 889 6549
intro 6550
gen 6551
mp 353 889 6552
intro 6553
dne 6554
intro 6555
mp 359 889 6556
spec 1236 1 889
subst 1740 332 5 889 1135
subst 513 332 350 1137 6559
mp 351 6558 6560
intro 6561
mp 1238 889 6562
intro 6563
gen 6564
mp 357 889 6565
intro 6566
dne 6567
intro 6568
mp 360 6557 6569
intro 6570
gen 6571
mp 364 6544 6572
intro 6573
= 8 51
imp 6575 83
all 6576
imp 6577 83
spec 212 51 6537
spec 318 1 889
spec 317 51 6580
mp 341 889 889
intro 6582
intro 6583
mp 343 889 6584
intro 6585
dne 6586
spec 225 51 889
mp 327 6587 6588
mp 331 889 889
intro 6590
intro 6591
mp 339 6589 6592
intro 6593
dne 6594
mp 331 6581 6595
mp 6578 6579 6596
mp 219 6597 4816
intro 6598
intro 6599
gen 6600
gen 6601
mp 349 6574 6602
intro 6603
+ 1466 1
= 6605 1068
imp 6606 83
all 6607
imp 6608 83
= 4616 18
imp 6610 83
all 6611
imp 6612 83
imp 6613 4130
all 6614
spec 165 5 889
spec 6615 1 6616
spec 163 51 6617
= 168 1068
imp 6619 83
all 6620
imp 6621 83
= 6605 167
imp 6623 83
all 6624
imp 6625 83
+ 111 51
+ 6627 1
= 6628 227
imp 6629 83
all 6630
imp 6631 83
= 6628 5
imp 6633 83
all 6634
imp 6635 83
imp 1626 6636
imp 6632 6637
+ 126 51
+ 6639 1
= 6640 17
imp 6641 83
all 6642
imp 6643 83
= 6640 5
imp 6645 83
all 6646
imp 6647 83
imp 107 6648
imp 6644 6649
all 6650
spec 124 1068 889
spec 6651 6 6652
spec 6638 1066 6653
= 1068 6
imp 1468 6636
spec 109 1068 889
spec 6656 6 6657
= 1 167
refl 6
law 6660
subst 6659 6 1108 1485 6661
subst 1468 1108 6 6662 1465
mp 6655 6658 6663
mp 6626 6654 6664
= 7 1068
imp 6666 83
all 6667
imp 6668 83
imp 185 1626
imp 5338 6670
spec 3985 192 3986
spec 6671 1066 6672
mp 172 6673 889
= 192 1066
= 6 1
imp 6676 185
spec 109 192 889
spec 6677 1066 6678
= 1 1068
refl 1066
law 6681
subst 6680 1066 215 1072 6682
= 1068 1
s 2662
= 1470 192
add0 1
law 6687
refl 6685
law 6689
subst 6686 2662 1 6688 6690
addS 1 0
law 6692
subst 6684 6685 192 6691 6693
subst 6680 1066 192 6694 6682
subst 6676 1066 215 1072 6695
subst 6676 215 1066 6683 6696
mp 6675 6679 6697
mp 6669 6674 6698
mp 6622 6665 6699
mp 6609 6618 6700
intro 6701
gen 6702
gen 6703
mp 319 6604 6704
intro 6705
imp 283 83
all 6707
imp 6708 83
imp 4995 83
all 6710
imp 6711 83
spec 6710 1 889
imp 443 4995
imp 511 5021
all 6715
imp 5115 5048
all 6717
all 6718
spec 287 111 889
spec 6719 17 6720
spec 6716 5 6721
spec 6714 1 6722
mp 254 6723 889
mp 283 6713 6724
intro 6725
mp 6712 889 6726
intro 6727
gen 6728
mp 256 889 6729
intro 6730
dne 6731
mp 6709 889 6732
intro 6733
gen 6734
mp 259 5923 6735
intro 6736
dne 6737
mp 314 889 6738
intro 6739
= 5 5
imp 190 6741
+ 59 17
= 6743 17
imp 6744 83
all 6745
imp 6746 83
imp 6747 83
imp 185 6748
imp 6749 83
imp 219 6750
imp 6751 83
imp 6742 6752
imp 6753 83
spec 312 5 889
intro 1241
mp 6742 889 6756
mp 6751 6757 5983
intro 6758
mp 6754 6755 6759
intro 6760
mp 314 889 6761
intro 6762
mp 191 6740 6763
intro 6764
dne 6765
gen 6766
gen 6767
mp 316 6706 6768
intro 6769
mp 266 889 6023
mp 249 889 6014
spec 274 5 889
mp 253 889 5130
intro 6774
dne 6775
mp 251 6773 6776
intro 6777
mp 276 6772 6778
intro 6779
intro 6780
mp 280 6771 6781
intro 6782
intro 6783
gen 6784
gen 6785
gen 6786
gen 6787
mp 288 6770 6788
intro 6789
spec 220 1 889
mp 219 6791 889
imp 4928 83
all 6793
imp 6794 83
imp 4940 83
all 6796
imp 6797 83
subst 290 5 192 889 1241
= 7 167
imp 6800 83
all 6801
imp 6802 83
+ 5358 5
= 6804 126
imp 6805 83
all 6806
imp 6807 83
imp 6808 83
imp 6803 6809
imp 6810 83
imp 6811 83
all 6812
spec 244 1 889
spec 243 17 6814
= 7 469
imp 6816 83
all 6817
imp 6818 83
+ 5369 1
= 6820 471
imp 6821 83
imp 6819 6822
imp 6823 83
imp 6824 83
all 6825
imp 6826 83
imp 6827 83
all 6828
imp 6829 83
= 7 472
imp 6831 83
all 6832
imp 6833 83
+ 477 1
= 6835 728
imp 6836 83
imp 6834 6837
imp 6838 83
imp 6839 83
all 6840
imp 6841 83
imp 6842 83
all 6843
imp 6844 83
spec 6843 1 889
= 168 227
imp 6847 83
all 6848
imp 6849 83
imp 6850 6806
imp 6851 83
spec 6825 5 889
mp 6850 889 889
mp 6805 6854 889
intro 6855
mp 6852 6853 6856
intro 6857
mp 6827 6846 6858
intro 6859
mp 6845 889 6860
intro 6861
gen 6862
mp 6807 889 6863
intro 6864
dne 6865
intro 6866
mp 6808 889 889
intro 6868
intro 6869
mp 6810 889 6870
intro 6871
dne 6872
mp 6808 6867 6873
intro 6874
mp 6803 889 889
intro 6876
intro 6877
mp 6810 889 6878
intro 6879
dne 6880
mp 6803 6875 6881
intro 6882
mp 6811 6883 889
mp 6830 889 6884
intro 6885
gen 6886
mp 6813 6815 6887
intro 6888
dne 6889
subst 6798 192 5 6799 6890
mp 6795 889 6891
intro 6892
gen 6893
mp 195 6792 6894
intro 6895
dne 6896
intro 6897
gen 6898
gen 6899
mp 263 6790 6900
intro 6901
= 233 167
imp 6903 83
all 6904
imp 6905 83
imp 6906 83
imp 231 6907
imp 6908 83
imp 6909 83
all 6910
imp 6911 83
imp 243 6912
all 6913
= 6804 0
imp 6915 83
all 6916
imp 6917 83
imp 6918 83
imp 6803 6919
imp 6920 83
imp 6921 83
all 6922
imp 6923 83
ind 243
+ 58 0
= 6926 0
imp 6927 83
all 6928
imp 6929 83
imp 6930 83
imp 225 6931
imp 6932 83
spec 6922 0 889
spec 225 1 889
mp 225 889 6935
* 192 0
+ 6937 0
= 6938 0
spec 6928 0 889
* 6 0
+ 6941 0
= 6942 1
mul0 192
law 6944
add0 6937
law 6946
subst 6943 6937 0 6945 6947
mp 6939 6940 6948
intro 6949
mp 6930 6936 6950
intro 6951
mp 6933 6934 6952
intro 6953
mp 6924 6925 6954
+ 480 5
= 6956 227
imp 6957 83
all 6958
imp 6959 83
imp 6960 83
imp 6819 6961
imp 6962 83
imp 6963 83
all 6964
imp 6965 83
mp 237 889 889
intro 6967
intro 6968
mp 239 889 6969
intro 6970
dne 6971
* 472 1
+ 6973 5
= 6974 469
imp 6975 83
all 6976
imp 6977 83
imp 6978 83
imp 6834 6979
imp 6980 83
imp 6981 83
all 6982
imp 6983 83
= 6 227
imp 6985 83
s 167
+ 6987 1
= 6988 469
imp 6989 83
all 6990
imp 6991 83
+ 480 167
= 6993 227
imp 6994 83
all 6995
imp 6996 83
imp 6997 83
imp 6992 6998
imp 6999 83
spec 6982 6 889
= 168 469
imp 7002 83
all 7003
imp 7004 83
imp 1462 83
s 227
+ 7007 1
= 7008 5
imp 7009 83
all 7010
imp 7011 83
imp 7006 7012
imp 1626 7013
spec 209 6 889
spec 7014 227 7015
mp 7005 7016 889
mp 6986 7017 889
mp 6992 889 7018
+ 232 6
= 7020 167
spec 6995 1 889
+ 477 167
= 7023 1
s 233
+ 477 17
s 7026
= 7027 192
refl 7025
law 7029
subst 7028 233 17 889 7030
addS 232 5
law 7032
subst 7024 7025 167 7031 7033
mp 7021 7022 7034
intro 7035
mp 6997 7019 7036
intro 7037
mp 7000 7001 7038
intro 7039
mp 6984 889 7040
intro 7041
+ 480 0
= 7043 227
imp 7044 83
all 7045
imp 7046 83
imp 7047 83
imp 2177 7048
imp 7049 83
spec 6982 0 889
spec 225 111 889
mp 2177 889 7052
* 227 192
+ 7054 0
= 7055 167
spec 7045 192 889
+ 5785 0
= 7058 1
+ 232 227
= 5628 1
+ 64 1
+ 64 167
= 7062 7063
= 1 469
subst 6659 6 227 889 6661
refl 227
law 7067
subst 7065 227 6 7066 7068
+ 58 6
refl 7070
law 7071
subst 7064 6 227 7069 7072
subst 7061 7020 167 7034 7073
mulS 227 1
law 7075
add0 7054
law 7077
subst 7059 7054 7060 7076 7078
subst 7059 7060 167 7074 7079
mp 7056 7057 7080
intro 7081
mp 7047 7053 7082
intro 7083
mp 7050 7051 7084
intro 7085
mp 6984 889 7086
intro 7087
mp 6986 7042 7088
intro 7089
dne 7090
mp 6984 889 7091
intro 7092
gen 7093
mp 236 6972 7094
intro 7095
dne 7096
intro 7097
mp 231 889 889
intro 7099
intro 7100
mp 239 889 7101
intro 7102
dne 7103
mp 231 7098 7104
mp 6966 889 7105
intro 7106
gen 7107
mp 242 889 7108
intro 7109
dne 7110
intro 7111
gen 7112
mp 6914 6955 7113
gen 7114
mp 245 6902 7115
intro 7116
gen 6007
mp 226 7117 7118
intro 7119
spec 197 1 889
mp 191 7121 5981
intro 7122
gen 7123
mp 221 7120 7124
intro 7125
spec 3985 1 3986
spec 4039 5 7127
imp 514 1626
imp 120 7129
spec 209 5 889
spec 7130 1 7131
mp 107 7132 889
mp 186 7133 889
mp 185 7128 7134
mp 203 7135 889
mp 4064 4065 7136
intro 7137
dne 7138
intro 7139
intro 7140
gen 7141
gen 7142
mp 214 7126 7143
intro 7144
mp 191 7121 889
= 470 111
imp 7147 83
all 7148
imp 7149 83
spec 7148 1 889
+ 469 5
= 7152 1
= 1 132
refl 134
law 7155
subst 7154 134 17 889 7156
subst 265 17 134 7157 6018
= 7152 127
+ 51 3599
+ 111 192
+ 126 6
= 1 7162
= 7162 1
+ 111 215
+ 126 1108
= 7166 1
+ 51 112
+ 51 4198
= 7169 215
spec 3893 1 3894
refl 7168
law 7172
subst 7170 112 3599 7171 7173
+ 126 215
+ 51 127
= 7175 7176
+ 471 8
+ 5 3542
= 7178 7179
all 7180
spec 34 111 889
spec 7181 51 7182
spec 7177 1 7183
subst 7167 7168 7160 7174 7184
= 7162 127
refl 7161
law 7187
subst 7186 192 215 6696 7188
subst 7164 7165 7160 7185 7189
subst 7163 7161 7160 7190 7188
+ 51 111
+ 7192 1
+ 51 126
+ 7194 5
= 7195 1
+ 7194 1
= 7197 7176
spec 1403 111 1404
spec 7198 1 7199
subst 7196 7168 7160 7174 7200
= 7152 13
= 469 1
spec 3893 51 3894
= 1 6639
= 6639 1
s 3392
s 4452
= 7208 192
refl 7207
law 7210
subst 7209 3392 111 3394 7211
addS 111 0
law 7213
subst 7206 7207 227 7212 7214
refl 6627
law 7216
subst 7205 6627 227 7215 7217
subst 7203 6627 7192 7204 7218
refl 492
law 7220
subst 7202 227 7192 7219 7221
subst 7153 7193 7160 7201 7222
subst 7153 7160 7161 7191 7223
subst 7159 192 5 6799 7224
subst 7153 134 17 7158 7225
mp 2040 7151 7226
intro 7227
mp 7150 889 7228
intro 7229
gen 7230
mp 195 7146 7231
intro 7232
dne 7233
mp 2043 889 7234
intro 7235
= 111 112
subst 7237 0 1 4324 4330
subst 4316 25 5 889 7238
mp 37 889 7239
intro 7240
dne 7241
mp 2043 889 7242
intro 7243
mp 191 7236 7244
intro 7245
dne 7246
mp 2043 889 7247
intro 7248
gen 7249
mp 106 889 7250
intro 7251
dne 7252
intro 7253
intro 7254
gen 7255
gen 7256
mp 210 7145 7257
intro 7258
imp 185 83
= 8 167
imp 7261 83
all 7262
imp 7263 83
imp 7260 7264
all 7265
imp 205 7266
all 7267
imp 96 83
imp 7269 368
all 7270
ind 205
mp 96 889 4811
intro 7273
dne 7274
intro 7275
gen 7276
mp 7271 7272 7277
= 25 227
imp 7279 83
all 7280
imp 7281 83
= 8 469
imp 7283 83
all 7284
imp 7285 83
spec 174 1 889
spec 173 17 7287
imp 3976 83
imp 7289 5347
spec 7290 1 889
imp 3976 5306
spec 174 17 889
spec 7292 1 7293
mp 120 7294 889
subst 2181 192 5 6799 7295
mp 2043 889 7296
intro 7297
mp 4100 7291 7298
mp 3945 7288 7299
subst 7286 192 5 6799 7300
mp 7282 889 7301
intro 7302
gen 7303
mp 195 7146 7304
intro 7305
dne 7306
mp 7264 889 7307
intro 7308
= 8 227
imp 7310 83
all 7311
imp 7312 83
spec 96 6 889
subst 7313 0 1 4324 7314
mp 7264 889 7315
intro 7316
mp 191 7309 7317
intro 7318
dne 7319
intro 7320
gen 7321
intro 7322
gen 7323
mp 7268 7278 7324
mp 206 7259 7325
intro 7326
= 192 0
imp 7328 83
= 6 192
imp 7330 83
all 7331
imp 7332 83
imp 7329 7333
imp 197 7334
all 7335
imp 2597 83
= 0 192
imp 7338 83
all 7339
imp 7340 83
imp 7337 7341
ind 197
mp 2597 889 2648
intro 7344
dne 7345
intro 7346
mp 7342 7343 7347
= 192 192
spec 7331 1 889
refl 192
law 7351
mp 7349 7350 7352
intro 7353
intro 7354
intro 7355
gen 7356
mp 7336 7348 7357
mp 198 7327 7358
intro 7359
mp 185 7128 889
spec 109 1 889
spec 108 5 7362
mp 322 7363 3363
mp 203 7361 7364
mp 4064 4065 7365
intro 7366
intro 7367
gen 7368
gen 7369
mp 189 7360 7370
intro 7371
nz 1
law 7373
+ 5 192
= 7375 1469
+ 1 6
= 7377 2662
= 6 0
imp 7378 7379
+ 1 167
= 7381 13
= 167 5
imp 7382 7383
all 7384
spec 46 192 889
spec 7385 0 7386
spec 7380 5 7387
+ 17 6
= 7389 1
+ 167 5
= 7391 1
subst 7392 5 1469 4423 889
+ 51 13
= 1 7391
+ 1375 5
= 7396 1
+ 51 18
= 7398 215
refl 1061
law 7400
subst 7399 8 13 6199 7401
spec 1400 1 1405
subst 7397 1061 7394 7402 7403
= 7391 13
refl 7
law 7406
subst 7405 6 1108 1485 7407
subst 7392 1401 7394 7404 7408
subst 7395 7 7394 7409 7407
+ 17 1108
= 7411 1
spec 1388 1 1394
subst 7412 1061 7394 7402 7413
= 7389 25
refl 7375
law 7416
subst 7415 192 215 6696 7417
subst 7390 1060 7394 7414 7418
subst 7390 7394 7 7410 7419
subst 7390 7 1469 7393 7420
mp 7376 7388 7421
mp 7328 7374 7422
mp 83 889 7423
intro 7424
gen 7425
mp 178 889 7426
intro 7427
dne 7428
intro 7429
gen 7430
mp 181 7372 7431
intro 7432
spec 5336 1 889
+ 227 5
= 7435 192
subst 290 5 25 4302 1241
= 7435 1
+ 51 42
s 25
s 134
= 1 7441
= 7441 1
+ 42 51
+ 623 51
= 7445 1
+ 1 1375
spec 1062 17 1064
+ 1 1466
+ 5 6627
= 7450 8
spec 3600 51 3601
refl 7449
law 7453
subst 7451 1466 1375 7452 7454
= 4066 1390
spec 22 17 1079
spec 7456 51 7457
subst 7446 7449 7447 7455 7458
subst 7446 7447 7439 7448 7459
s 42
= 1 7445
+ 42 0
s 7463
+ 623 0
s 7465
= 7466 192
add0 42
law 7468
refl 7464
law 7470
subst 7467 7463 42 7469 7471
addS 42 0
law 7473
subst 7446 7464 7461 7472 7474
refl 7444
law 7476
subst 7462 7444 7461 7475 7477
= 7441 192
refl 7440
law 7480
subst 7479 25 42 3602 7481
subst 7443 7461 7444 7478 7482
subst 7443 7444 7439 7460 7483
subst 7442 7440 7439 7484 7481
+ 7192 5
= 7486 1
+ 51 134
= 7488 215
refl 1387
law 7490
subst 7489 25 42 3602 7491
= 7193 7168
spec 1403 17 1404
spec 7493 1 7494
subst 7487 1387 7439 7492 7495
= 7435 13
= 227 1
= 1 6627
= 6627 1
= 7207 192
refl 1472
law 7502
subst 7501 1471 17 3383 7503
addS 17 0
law 7505
subst 7500 1472 167 7504 7506
refl 1466
law 7508
subst 7499 1466 167 7507 7509
subst 7498 1466 1375 7452 7510
refl 168
law 7512
subst 7497 167 1375 7511 7513
subst 7438 1399 7439 7496 7514
subst 7438 7439 7440 7485 7515
subst 7436 25 5 7437 7516
mp 169 7434 7517
intro 7518
mp 5338 889 7519
intro 7520
gen 7521
mp 106 889 7522
intro 7523
dne 7524
intro 7525
gen 7526
gen 7527
mp 175 7433 7528
intro 7529
spec 129 1 889
+ 112 5
= 7532 18
= 4616 112
= 4198 111
imp 7534 7535
= 4210 8
= 4209 5
imp 7537 7538
all 7539
spec 40 112 889
spec 7540 17 7541
spec 7536 5 7542
+ 4198 17
= 7544 1
+ 1 623
+ 132 5
= 1 7547
= 7547 1
+ 561 5
= 7550 1
+ 5 3599
spec 1392 1 1393
spec 32 111 7553
+ 17 4198
= 7555 25
refl 1390
law 7557
subst 7556 112 3599 7171 7558
+ 17 127
= 4075 7560
spec 1516 111 1517
spec 7561 1 7562
subst 7551 1390 7552 7559 7563
subst 7551 7552 7546 7554 7564
= 7547 13
refl 158
law 7567
subst 7566 134 623 3895 7568
subst 7549 4066 7546 7565 7569
subst 7548 158 7546 7570 7568
+ 3599 5
+ 3950 17
= 7573 1
+ 1 134
+ 5 132
= 7576 8
refl 7575
law 7578
subst 7577 134 623 3895 7579
+ 3950 1
= 7581 4599
spec 22 111 1079
spec 7582 5 7583
subst 7574 7575 7546 7580 7584
= 7544 42
refl 7532
law 7587
subst 7586 112 3599 7171 7588
subst 7545 7572 7546 7585 7589
subst 7545 7546 158 7571 7590
subst 7545 158 18 889 7591
mp 7533 7543 7592
mp 113 7531 7593
intro 7594
mp 131 889 7595
intro 7596
gen 7597
mp 161 889 7598
intro 7599
dne 7600
intro 7601
gen 7602
gen 7603
gen 7604
mp 166 7530 7605
intro 7606
* 471 111
+ 7608 1
= 7609 145
imp 7610 83
all 7611
imp 7612 83
* 728 126
+ 7614 1
= 7615 7608
imp 7616 83
all 7617
imp 7618 83
* 5 111
+ 7620 411
+ 7608 7621
= 7622 145
spec 7617 7621 889
* 17 126
+ 7625 64
+ 7614 7626
= 7627 4509
= 1 4223
refl 4211
law 7630
subst 7629 4211 126 889 7631
subst 977 126 4211 7632 5466
* 4223 5
+ 7625 7634
+ 7614 7635
* 4223 1
= 7636 7637
= 1 4198
refl 112
law 7640
subst 7639 112 17 889 7641
subst 265 17 112 7642 6018
= 7636 1
* 111 471
+ 7620 7645
+ 4583 7646
+ 64 7647
* 4211 112
* 4223 4198
= 1 7650
= 7650 1
* 3957 3599
+ 17 728
* 7654 3950
= 7655 1
+ 64 7620
+ 4583 7645
+ 7657 7658
* 5 17
+ 7660 7625
* 126 728
+ 4589 7662
+ 7661 7663
= 7664 1
+ 7620 7658
+ 64 7666
+ 7625 7663
+ 7660 7668
+ 7660 1
= 7669 7670
+ 7625 4594
+ 7625 1
+ 4589 7673
= 7672 7674
+ 7645 8
+ 7645 1
+ 5 7677
= 7676 7678
all 7679
spec 34 7620 889
spec 7680 4583 7681
spec 7675 7645 7682
refl 7667
law 7684
subst 7671 7666 7647 7683 7685
+ 7661 1
+ 7660 7673
= 7687 7688
* 17 111
+ 7690 5
+ 7691 1
+ 7690 8
= 7692 7693
all 7694
spec 23 64 889
spec 7695 7620 7696
spec 7689 7658 7697
subst 7665 7667 7648 7686 7698
* 5 3599
* 471 3599
+ 7700 7701
* 17 3950
* 728 3950
+ 7703 7704
= 7705 1
+ 7657 7701
+ 7661 7704
= 7708 7687
= 7704 1
+ 565 7608
+ 729 7614
= 7712 1
+ 4583 7608
+ 4589 7614
= 7715 4594
spec 4626 111 4627
refl 7714
law 7718
subst 7716 7608 7645 7717 7719
+ 1 7614
= 7712 7721
refl 7711
law 7723
subst 7722 565 4583 4628 7724
subst 7713 7714 7658 7720 7725
* 728 8
+ 729 731
= 7727 7728
spec 6489 1 6490
spec 7729 111 7730
subst 7710 7711 7658 7726 7731
refl 7707
law 7733
subst 7709 7701 7658 7732 7734
+ 1 7704
= 7705 7736
= 7703 1
+ 59 7620
+ 69 7625
+ 1 7625
= 7740 7741
= 70 1568
spec 66 5 889
spec 7743 1 7744
refl 7739
law 7746
subst 7742 59 64 7745 7747
* 111 8
+ 147 271
= 7749 7750
all 7751
spec 74 5 889
spec 7752 1 7753
spec 72 111 7754
subst 7738 7739 7657 7748 7755
refl 7702
law 7757
subst 7737 7700 7657 7756 7758
subst 7706 7707 7659 7735 7759
* 7654 1
+ 70 731
= 7761 7762
* 134 1
+ 271 59
= 7764 7765
all 7766
spec 80 5 889
spec 7767 471 7768
spec 7763 3599 7769
subst 7656 7702 7659 7760 7770
subst 7656 7659 7648 7699 7771
* 3957 112
* 7654 4198
= 7774 7761
refl 7773
law 7776
subst 7775 112 3599 7171 7777
* 1 4198
= 7650 7779
spec 3672 5 3673
refl 7649
law 7782
subst 7780 4211 3957 7781 7783
subst 7652 7773 7653 7778 7784
subst 7652 7653 7648 7772 7785
subst 7651 7649 7648 7786 7783
+ 4583 7620
+ 64 7788
+ 7645 7789
+ 4589 7625
+ 7660 7791
+ 7662 7792
= 7793 1
+ 7645 7788
+ 64 7795
+ 7662 7791
+ 7660 7797
= 7798 7670
= 7797 1
+ 7645 7620
+ 4583 7801
+ 7662 7625
+ 4589 7803
= 7804 4594
+ 7662 1
+ 1 7662
= 7806 7807
spec 15 7645 889
spec 7808 7620 7809
refl 7802
law 7811
subst 7805 7801 7646 7810 7812
+ 7662 4594
+ 4589 7806
= 7814 7815
* 471 2146
+ 7817 8
+ 7817 1
+ 5 7819
= 7818 7820
all 7821
spec 34 7645 889
spec 7822 4583 7823
spec 7816 7620 7824
subst 7800 7802 7647 7813 7825
refl 7796
law 7827
subst 7799 7795 7647 7826 7828
+ 7662 7670
+ 7660 7806
= 7830 7831
spec 7822 64 7823
spec 7832 7788 7833
subst 7794 7796 7648 7829 7834
* 4211 1
+ 7620 7836
+ 7645 7837
+ 7662 7635
= 7839 7806
= 7635 1
+ 64 4583
+ 7620 7842
+ 7660 4589
+ 7625 7844
= 7845 1
+ 7620 4583
+ 64 7847
+ 7625 4589
+ 7660 7849
= 7850 7670
= 7673 7741
spec 15 7620 889
spec 7852 4583 7853
refl 7848
law 7855
subst 7851 7847 7788 7854 7856
+ 7625 7670
= 7858 7688
spec 7680 64 7681
spec 7859 4583 7860
subst 7846 7848 7789 7857 7861
= 7635 7673
= 7634 1
* 3957 1
* 7654 5
= 7866 1
+ 59 565
+ 69 729
= 7869 1
+ 64 565
+ 7660 729
= 7872 7670
refl 7871
law 7874
subst 7873 565 4583 4628 7875
= 7869 6458
refl 7868
law 7878
subst 7877 59 64 7745 7879
subst 7870 7871 7842 7876 7880
spec 7763 1 7769
subst 7867 7868 7842 7881 7882
= 7634 64
refl 7836
law 7885
subst 7884 4211 3957 7781 7886
subst 7864 7865 7842 7883 7887
refl 7837
law 7889
subst 7863 7836 7842 7888 7890
subst 7841 7843 7789 7862 7891
refl 7838
law 7893
subst 7840 7837 7789 7892 7894
+ 1 7635
= 7636 7896
+ 7608 7837
refl 7898
law 7899
subst 7897 7608 7645 7717 7900
subst 7644 7838 7790 7895 7901
subst 7644 7790 7648 7835 7902
subst 7644 7648 7649 7787 7903
subst 7638 112 17 7643 7904
subst 7628 4211 126 7633 7905
mp 7623 7624 7906
intro 7907
mp 7619 889 7908
intro 7909
gen 7910
mp 115 889 7911
intro 7912
dne 7913
mp 7613 889 7914
intro 7915
gen 7916
mp 130 889 7917
intro 7918
dne 7919
intro 7920
intro 7921
gen 7922
gen 7923
gen 7924
gen 7925
mp 157 7607 7926
intro 7927
+ 471 111
+ 7929 1
= 7930 132
imp 7931 83
all 7932
imp 7933 83
+ 728 126
+ 7935 1
= 7936 7929
imp 7937 83
all 7938
imp 7939 83
+ 7929 8
= 7941 132
spec 7938 8 889
+ 7935 18
= 7944 3599
= 7944 4224
= 7944 1
+ 5 4547
+ 1 7948
+ 4211 112
+ 4223 4198
= 1 7951
= 7951 1
+ 3957 3599
+ 7654 3950
= 7955 1
+ 1 4547
+ 5 7957
spec 32 4547 7553
+ 471 3599
+ 5 7960
+ 728 3950
+ 17 7962
= 7963 25
= 7962 1
+ 1 7929
+ 5 7935
= 7967 8
spec 3672 111 3673
refl 7966
law 7970
subst 7968 7929 4547 7969 7971
+ 2146 8
+ 5 3802
= 7973 7974
all 7975
spec 34 471 889
spec 7976 1 7977
spec 3556 111 7978
subst 7965 7966 7957 7972 7979
refl 7961
law 7981
subst 7964 7960 7957 7980 7982
+ 7654 1
+ 17 3554
= 7984 7985
spec 1516 471 1517
spec 7986 3599 7987
subst 7956 7961 7958 7983 7988
subst 7956 7958 7949 7959 7989
+ 3957 112
+ 7654 4198
= 7992 7984
refl 7991
law 7994
subst 7993 112 3599 7171 7995
+ 1 4198
= 7951 7997
refl 7950
law 7999
subst 7998 4211 3957 7781 8000
subst 7953 7991 7954 7996 8001
subst 7953 7954 7949 7990 8002
subst 7952 7950 7949 8003 8000
+ 4547 13
+ 4557 4037
= 8006 1
+ 1 3957
+ 111 8008
+ 5 7654
+ 126 8010
= 8011 1
+ 111 3957
+ 1 8013
+ 126 7654
+ 5 8015
= 8016 8
+ 126 25
= 8018 7560
spec 7181 5 7182
spec 8019 471 8020
refl 8014
law 8022
subst 8017 8013 7948 8021 8023
spec 7181 1 7182
spec 4600 3957 8025
subst 8012 8014 7949 8024 8026
+ 471 13
+ 111 8028
+ 728 4037
+ 126 8030
= 8031 127
= 8030 1
+ 1 4211
+ 5 4223
= 8035 8
refl 8034
law 8037
subst 8036 4211 3957 7781 8038
spec 3556 5 7978
subst 8033 8034 8008 8039 8040
refl 8029
law 8042
subst 8032 8028 8008 8041 8043
+ 4557 1
+ 126 3554
= 8045 8046
= 6244 7178
all 8048
spec 23 111 889
spec 8049 471 8050
spec 8047 13 8051
subst 8007 8029 8009 8044 8052
subst 8007 8009 7949 8027 8053
+ 4547 8
+ 4557 18
= 8056 8045
refl 8055
law 8058
subst 8057 8 13 6199 8059
+ 1 18
= 7944 8061
refl 7941
law 8063
subst 8062 7929 4547 7969 8064
subst 7947 8055 8005 8060 8065
subst 7947 8005 7949 8054 8066
subst 7947 7949 7950 8004 8067
subst 7946 112 17 7643 8068
subst 7945 4211 126 7633 8069
mp 7942 7943 8070
intro 8071
mp 7940 889 8072
intro 8073
gen 8074
mp 115 889 8075
intro 8076
dne 8077
mp 7934 889 8078
intro 8079
gen 8080
mp 130 889 8081
intro 8082
dne 8083
intro 8084
intro 8085
gen 8086
gen 8087
gen 8088
gen 8089
mp 144 7928 8090
intro 8091
= 4598 17
spec 4897 8 889
+ 471 18
= 8095 1
= 8095 13
= 1 4209
refl 4198
law 8099
subst 8098 4198 111 889 8100
refl 111
law 8102
subst 949 111 4198 8101 8103
+ 1 3950
+ 4209 5
= 1 8106
= 8106 1
+ 4087 5
= 8109 1
+ 5 3892
spec 32 126 7553
+ 17 4211
= 8113 25
spec 3544 1 3545
refl 4599
law 8116
subst 8114 127 3892 8115 8117
+ 17 3542
= 4088 8119
spec 1516 126 1517
spec 8120 1 8121
subst 8110 4599 8111 8118 8122
subst 8110 8111 8105 8112 8123
= 8106 13
spec 3544 5 3545
refl 4616
law 8127
subst 8125 4198 3950 8126 8128
subst 8108 7581 8105 8124 8129
subst 8107 4616 8105 8130 8128
+ 126 13
+ 471 4037
= 8133 1
+ 5 4209
= 8135 8
refl 7997
law 8137
subst 8136 4198 3950 8126 8138
spec 3557 1 3558
spec 7180 5 8140
subst 8134 7997 8105 8139 8141
= 8095 3542
refl 4598
law 8144
subst 8143 8 13 6199 8145
subst 8096 8132 8105 8142 8146
subst 8096 8105 4616 8131 8147
subst 8097 4198 111 8104 8148
subst 8096 112 17 7643 8149
mp 8093 8094 8150
intro 8151
mp 4899 889 8152
intro 8153
gen 8154
mp 115 889 8155
intro 8156
dne 8157
mp 4130 889 8158
intro 8159
gen 8160
mp 115 889 8161
intro 8162
dne 8163
intro 8164
intro 8165
gen 8166
gen 8167
gen 8168
mp 125 8092 8169
intro 8170
= 1469 1
spec 105 0 889
= 1471 1
subst 8174 5 1 889 1475
mp 8172 8173 8175
intro 8176
intro 8177
gen 8178
gen 8179
mp 110 8171 8180
intro 8181
= 1066 192
spec 99 51 889
= 1 6
subst 8185 192 215 6696 7352
subst 6684 215 192 8186 1072
mp 8183 8184 8187
intro 8188
gen 8189
mp 102 8182 8190
intro 8191
spec 94 1 889
mp 3 8193 5138
intro 8194
gen 8195
mp 97 8192 8196
intro 8197
= 2662 1
spec 89 0 889
mp 8199 8200 6688
intro 8201
gen 8202
mp 92 8198 8203
intro 8204
* 1 0
= 8206 0
spec 84 0 889
mul0 1
law 8209
mp 8207 8208 8210
intro 8211
gen 8212
mp 87 8205 8213
intro 8214
* 596 5
= 8216 1
* 1 18
* 5 596
= 8219 1
+ 1568 64
+ 7620 7660
= 8222 1
+ 70 64
+ 147 7660
= 8225 4774
spec 66 1 889
spec 65 5 8227
refl 8224
law 8229
subst 8226 64 59 8228 8230
+ 1 7660
= 8222 8232
spec 65 17 8227
refl 8221
law 8235
subst 8233 1568 70 8234 8236
subst 8223 8224 77 8231 8237
* 5 112
+ 7620 59
= 8239 8240
spec 73 17 1169
spec 8241 5 8242
subst 8220 8221 77 8238 8243
* 596 1
* 1 596
= 8245 8246
spec 66 18 889
spec 8247 1 8248
subst 8217 8218 77 8244 8249
gen 8250
gen 8251
gen 8252
mp 81 8215 8253
intro 8254
* 17 7375
* 17 192
+ 69 8257
= 8256 8258
imp 72 8259
all 8260
* 5 2662
+ 59 2652
= 8262 8263
ind 72
* 17 1469
= 8266 1
= 69 1
+ 59 0
+ 69 0
= 8270 250
= 1 2656
refl 2652
law 8273
subst 8272 2652 0 2665 8274
refl 8269
law 8276
subst 8271 0 2652 8275 8277
= 1 8270
add0 59
law 8280
subst 8279 8269 59 8281 8277
subst 8268 8269 8263 8278 8282
= 8266 70
refl 8262
law 8285
subst 8284 2662 1 6688 8286
subst 8267 59 8263 8283 8287
mp 8264 8265 8288
* 111 7389
= 8290 1
* 17 9
s 18
* 111 8293
= 8294 1
+ 68 17
* 111 18
+ 8297 111
= 8298 1
+ 71 17
+ 438 147
+ 8301 111
= 8302 1
+ 70 17
+ 69 8304
+ 147 111
+ 438 8306
= 8307 439
* 111 6
= 1 8309
mulS 17 1
law 8311
refl 8257
law 8313
subst 8310 8257 8304 8312 8314
refl 8305
law 8316
subst 8308 8304 8257 8315 8317
+ 8301 1
+ 438 4774
= 8319 8320
+ 5184 1
+ 497 8
= 8322 8323
all 8324
spec 23 69 889
spec 8325 70 8326
spec 8321 17 8327
subst 8303 8305 8258 8318 8328
= 8298 3599
refl 8296
law 8331
subst 8330 68 71 889 8332
subst 8299 8300 8258 8329 8333
mulS 17 8
law 8335
subst 8295 8296 8258 8334 8336
= 8290 271
addS 5 1
law 8339
refl 8256
law 8341
subst 8338 7375 9 8340 8342
subst 8291 8292 8258 8337 8343
intro 8344
gen 8345
mp 8261 8289 8346
gen 8347
gen 8348
mp 75 8255 8349
intro 8350
* 5 192
* 192 5
= 8352 8353
imp 65 8354
all 8355
= 8206 48
ind 65
= 2652 1
= 1 675
refl 48
law 8361
subst 8360 48 0 3385 8362
subst 8359 0 48 8363 8210
mp 8357 8358 8364
* 17 6
= 8366 1
+ 59 5
+ 69 17
= 8369 1
+ 64 5
* 6 17
= 1 8372
spec 62 1 889
spec 61 5 8374
refl 8353
law 8376
subst 8373 8353 8371 8375 8377
= 8369 42
refl 8368
law 8380
subst 8379 59 64 889 8381
subst 8370 8371 8353 8378 8382
mulS 5 1
law 8384
subst 8367 8368 8353 8383 8385
intro 8386
gen 8387
mp 8356 8365 8388
gen 8389
mp 67 8351 8390
intro 8391
* 6 192
+ 8352 192
= 8393 8394
imp 61 8395
all 8396
+ 8206 0
= 6937 8398
ind 61
= 6941 1
= 1 2653
add0 8206
law 8403
refl 8398
law 8405
subst 8402 8398 8206 8404 8406
= 1 2652
refl 8206
law 8409
subst 8408 8206 0 8210 8410
subst 1862 8206 8398 8407 8411
subst 8401 0 8398 8412 6945
mp 8399 8400 8413
* 167 6
= 8415 1
+ 5355 167
= 8417 1
+ 60 6
+ 69 5
+ 8420 167
= 8421 1
+ 60 5
s 8423
+ 8420 17
s 8425
= 8426 1
+ 8368 1
s 8428
+ 8369 5
s 8430
= 8431 1
+ 8368 192
+ 8369 6
= 8434 7377
= 1 8366
refl 8352
law 8437
subst 8436 8352 8368 8385 8438
refl 8433
law 8440
subst 8435 8368 8352 8439 8441
= 1 8434
addS 8368 1
law 8444
subst 8443 8433 8429 8445 8441
subst 8432 8433 8394 8442 8446
= 8426 192
+ 8420 1
+ 250 5
= 8449 8450
+ 5136 1
+ 439 5
= 8452 8453
all 8454
spec 29 59 889
spec 8455 1 8456
spec 8451 5 8457
refl 8424
law 8459
subst 8448 8423 8428 8458 8460
subst 8427 8429 8394 8447 8461
addS 60 5
law 8463
subst 8422 8424 8394 8462 8464
= 8417 7381
subst 8466 58 60 889 7072
subst 8418 8419 8394 8465 8467
mulS 6 1
law 8469
subst 8416 7070 8394 8468 8470
intro 8471
gen 8472
mp 8397 8414 8473
gen 8474
mp 63 8392 8475
intro 8476
* 51 192
= 8478 192
imp 56 8479
all 8480
* 51 0
= 8482 0
ind 56
mul0 51
law 8485
mp 8483 8484 8486
* 51 6
= 8488 1
+ 55 51
+ 1091 51
= 8491 1
+ 55 0
s 8493
+ 1091 0
s 8495
= 8496 1
s 55
s 1091
= 8499 192
refl 8498
law 8501
subst 8500 55 1 889 8502
= 8496 192
add0 55
law 8505
refl 8494
law 8507
subst 8504 8493 55 8506 8508
subst 8497 8498 192 8503 8509
addS 55 0
law 8511
subst 8492 8494 192 8510 8512
mulS 51 1
law 8514
subst 8489 8490 192 8513 8515
intro 8516
gen 8517
mp 8481 8487 8518
mp 57 8477 8519
intro 8520
= 1150 1
+ 8206 1
+ 2652 5
= 8524 1
= 8524 13
refl 8523
law 8527
subst 8526 8206 0 8210 8528
subst 8525 2 1 5138 8529
mulS 1 0
law 8531
subst 8522 8523 1 8530 8532
gen 8533
mp 54 8521 8534
intro 8535
* 0 192
= 8537 0
imp 49 8538
all 8539
* 0 0
= 8541 0
ind 49
mul0 0
law 8544
mp 8542 8543 8545
* 0 6
= 8547 1
+ 48 0
+ 675 0
= 8550 1
add0 48
law 8552
subst 8551 48 0 889 8553
mulS 0 1
law 8555
subst 8548 8549 0 8554 8556
intro 8557
gen 8558
mp 8540 8546 8559
mp 50 8536 8560
intro 8561
= 112 25
imp 8563 2693
= 127 8
imp 8565 2772
all 8566
spec 40 17 889
spec 8567 5 8568
spec 8564 1 8569
= 623 1
spec 14 5 1071
subst 8571 13 8 8572 889
subst 4309 42 8 8573 3602
mp 36 8570 8574
intro 8575
gen 8576
gen 8577
gen 8578
mp 47 8562 8579
intro 8580
+ 17 192
= 8582 7375
imp 8583 37
imp 38 8584
all 8585
= 1469 2662
imp 8587 103
ind 38
subst 8174 2662 1 6688 889
subst 513 1469 1 8590 4423
intro 8591
mp 8588 8589 8592
= 7440 9
inj 25 8
law 8595
+ 111 6
= 8597 1
subst 8598 7375 9 8340 889
= 1 8597
addS 17 1
law 8601
refl 8582
law 8603
subst 8600 8582 7440 8602 8604
subst 7443 8582 9 8599 8605
mp 8594 8596 8606
mp 36 889 8607
intro 8608
intro 8609
gen 8610
mp 8586 8593 8611
gen 8612
gen 8613
mp 41 8581 8614
intro 8615
+ 111 18
= 8617 1
+ 596 5
= 8619 1
+ 4037 1
+ 17 112
= 613 8622
spec 1516 17 1517
spec 8623 1 8624
= 8619 13
refl 19
law 8627
subst 8626 18 4037 4047 8628
subst 8620 8621 31 8625 8629
= 1 8619
+ 596 1
+ 111 25
= 8632 8633
spec 4618 5 4619
spec 8634 1 8635
subst 8631 19 20 8636 8628
subst 8618 19 31 8630 8637
gen 8638
gen 8639
gen 8640
mp 35 8616 8641
intro 8642
+ 17 13
+ 134 17
= 1 8645
spec 4618 1 4619
spec 1515 5 8647
refl 26
law 8649
subst 8646 26 8644 8648 8650
= 8617 112
refl 20
law 8653
subst 8652 8 13 6199 8654
subst 8618 8644 26 8651 8655
subst 8620 20 26 8656 8636
gen 8657
gen 8658
gen 8659
mp 30 8643 8660
intro 8661
+ 18 192
+ 17 7375
= 8663 8664
imp 21 8665
all 8666
+ 8 0
+ 5 2662
= 8668 8669
ind 21
+ 18 0
= 8672 1
= 18 25
= 1 1469
refl 2662
law 8676
subst 8675 2662 1 6688 8677
subst 8674 1 2662 8678 4425
add0 8
law 8680
subst 8673 8 8669 8679 8681
mp 8670 8671 8682
+ 596 6
= 8684 1
s 19
s 8619
= 8687 1
s 20
s 8617
= 8690 1
+ 17 9
+ 111 8293
= 8693 112
= 1 7389
subst 8695 7375 9 8340 7417
refl 8692
law 8697
subst 8694 9 7375 8696 8698
= 1 8693
addS 17 8
law 8701
subst 8700 8692 8689 8702 8698
subst 8691 8692 8664 8699 8703
= 8687 192
refl 8686
law 8706
subst 8705 19 20 889 8707
subst 8688 8689 8664 8704 8708
addS 18 1
law 8710
subst 8685 8686 8664 8709 8711
intro 8712
gen 8713
mp 8667 8683 8714
gen 8715
gen 8716
mp 24 8662 8717
intro 8718
+ 192 5
= 7375 8720
imp 14 8721
all 8722
= 2662 2
ind 14
= 1 6234
refl 2
law 8727
subst 8726 2 1 5138 8728
subst 8172 1 2 8729 6688
mp 8724 8725 8730
= 8293 1
s 13
+ 6 17
= 1 8734
spec 11 1 889
spec 10 5 8736
refl 8720
law 8738
subst 8735 8720 8733 8737 8739
= 8293 192
refl 9
law 8742
subst 8741 8 13 889 8743
subst 8732 8733 8720 8740 8744
subst 7390 9 8720 8745 8340
intro 8746
gen 8747
mp 8723 8731 8748
gen 8749
mp 16 8719 8750
intro 8751
+ 6 192
s 7375
= 8753 8754
imp 10 8755
all 8756
+ 192 0
= 8758 6685
ind 10
+ 6 0
= 8761 1
subst 7330 1 2662 8678 7352
add0 192
law 8764
subst 8762 192 6685 8763 8765
mp 8759 8760 8766
+ 167 6
= 8768 1
s 7
s 7391
= 8771 1
s 9
s 8293
= 8774 192
refl 8773
law 8776
subst 8775 9 7375 8696 8777
= 8771 192
refl 8770
law 8780
subst 8779 7 9 889 8781
subst 8772 8773 8754 8778 8782
addS 6 1
law 8784
subst 8769 8770 8754 8783 8785
intro 8786
gen 8787
mp 8757 8767 8788
gen 8789
mp 12 8752 8790
intro 8791
+ 0 192
= 8793 192
imp 3 8794
all 8795
= 2659 0
ind 3
mp 8797 8798 2661
+ 0 6
= 8800 1
s 2
s 6234
= 8803 192
refl 8802
law 8805
subst 8804 2 1 889 8806
addS 0 1
law 8808
subst 8801 8802 192 8807 8809
intro 8810
gen 8811
mp 8796 8799 8812
mp 4 8792 8813"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 6
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 4 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((Nat.succ 0) + (n1 * (Nat.succ (Nat.succ 0)))) = n0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n1) + n2) = n0))))) → (((Nat.succ 0) + (n1 * (Nat.succ (Nat.succ 0)))) = n0))))) :=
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
